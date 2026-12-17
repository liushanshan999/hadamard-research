"""Independent verification of a four-word square certificate, default parameter 213."""
from hashlib import sha256
from pathlib import Path


def verify(raw, n=213):
    if n < 2 or 4*n*n >= 1 << 24:
        raise ValueError("Parameter outside the 24-bit convolution range")
    words = raw.splitlines()
    if len(words) != 4:
        raise ValueError("Expected four sign words")
    # A digit holds one coefficient of a 2D convolution. Even the sum over
    # the four words is at most 4*n*n < 2^24, so there can be no carry.
    stride = 2*n-1
    total = 0
    for word in words:
        if len(word) != n*n or set(word) != {43, 45}:
            raise ValueError("Wrong alphabet or length")
        if word.count(b"+")-word.count(b"-") != n:
            raise ValueError("Wrong sum")

        def pack(w):
            data = bytearray(3*stride*n)
            for i, c in enumerate(w):
                x, y = divmod(i, n)
                data[3*(stride*x+y)] = int(c == 45)
            return int.from_bytes(data, "little")

        total += pack(word)*pack(word[::-1])
    coeff = total.to_bytes(3*stride**2, "little")
    hits = [0]*(n*n)
    for i in range(stride**2):
        x, y = divmod(i, stride)
        j = ((x-n+1) % n)*n+(y-n+1) % n
        hits[j] += int.from_bytes(coeff[3*i:3*i+3], "little")
    weight = 2*(n*n-n)
    for i, value in enumerate(hits):
        corr = 4*(n*n-weight+value)
        if corr != (4*n*n if i == 0 else 0):
            raise ValueError(f"Bad correlation at {divmod(i,n)}: {corr}")
    return len(hits), hits[0], min(hits[1:]), max(hits[1:])


if __name__ == "__main__":
    import sys
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 213
    raw = Path(__file__).with_name(f"regular{n}.txt").read_bytes()
    print("SHA256", sha256(raw).hexdigest())
    print("shifts, zero hits, min and max off-zero hits:", verify(raw, n))
