"""Reproduce the nonzero binary-offset quotient audit for the fixed 1728-core."""
from hashlib import sha256
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[2]
TMP = ROOT / "tmp"
sys.path.insert(0, str(TMP))

import plane_joint
import plane_top_audit
from plane_joint import Small, rows


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def main():
    plane_top_audit.audit_planes()
    verified = plane_top_audit.verified_input()
    _, families = plane_top_audit.enumerate_families(verified=verified)
    exact_span = plane_top_audit.projection_statistics(families)
    assert exact_span

    quotient_solutions = sum(1 << len(kernel)
                             for _, _, _, kernel in families)
    zero_g_pairs = sum(g == 0 for _, g, _, _ in families)
    assert (len(families), quotient_solutions, zero_g_pairs) == (
        718, 270110513, 198
    )

    candidates = [c | (g << 27) for c, g, _, _ in families]
    powers, stable_space, blocks = Small((1, 19, 0, 0, 0, 0)).run(candidates)
    stable_rank = len(rows(stable_space))
    block_ranks = [len(rows(block)) for block in blocks]
    terminal_rank = len(rows(powers))
    terminal_g = sorted({key >> 27 for key in powers})
    assert (len(powers), stable_rank, block_ranks, terminal_rank) == (
        93, 33, [11, 11, 11, 11], 11
    )

    sources = [
        ROOT / "hadamard/checks/direct27nonzero.py",
        ROOT / "hadamard/checks/direct27audit.py",
        ROOT / "hadamard/checks/core432.py",
        TMP / "plane_joint.py",
        TMP / "plane_top_audit.py",
        TMP / "plane_top_audit.cpp",
        TMP / "plane_top_audit.exe",
        TMP / "plane_tri.py",
        TMP / "plane_equation.py",
    ]
    report = {
        "command": "python -B hadamard/checks/direct27nonzero.py",
        "exitCode": 0,
        "case": {
            "core": "fixed 1728-square core",
            "timeOffsets": [0, 19, 19, 0],
            "binaryOffsets": [0, 0, 0, 1],
            "delta": 1,
            "side": 0,
            "walshClass": 0,
        },
        "quotientEnumeration": {
            "evenFourthMomentsTested": 1 << 26,
            "compatiblePairs": len(families),
            "pairsWithZeroFourthMoment": zero_g_pairs,
            "distinctFourthMoments": len({g for _, g, _, _ in families}),
            "affineSolutions": quotient_solutions,
            "jointSpanRank": 94,
            "exactSpanDescription": (
                "a,b arbitrary; c even; g satisfies the 13 relations printed "
                "by plane_top_audit.projection_statistics"
            ),
        },
        "projectionAndCarrySieve": {
            "firstJointInputRank": 120,
            "stableJointRank": stable_rank,
            "terminalQuotientCandidates": len(powers),
            "terminalDistinctFourthMoments": len(terminal_g),
            "fourBlockRanks": block_ranks,
            "rankOfTerminalQuotientFamily": terminal_rank,
            "status": "necessary-condition sieve; no exclusion of the original branch",
        },
        "projectionIdentityChecks": {
            "exactMatrixIdentities": [
                "all 324 ker(P) directions for N,R,S and three translations",
                "weighted-gradient identities and symmetry",
                "rank 108 for the projected lift operator",
                "rank 216 for each pair of weighted u directions",
                "all 108 quotient-direction Jacobian differences",
                "all 16 local Walsh sign-column Gram values",
            ],
            "randomIntegerLiftSamples": 16,
            "limitation": (
                "random lifts do not establish the carry identity for every "
                "432-bit lift or solve the remaining first-moment compatibility"
            ),
        },
        "sources": {
            str(path.relative_to(ROOT)).replace("\\", "/"): digest(path)
            for path in sources
        },
    }
    out = Path(__file__).with_suffix(".json")
    out.write_text(json.dumps(report, indent=2) + "\n", encoding="utf8")
    print(f"wrote {out.relative_to(ROOT)}")


if __name__ == "__main__":
    assert __debug__
    main()
