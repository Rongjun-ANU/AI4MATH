"""Compare the six Lean matrix exports with the independent marked calculations.
Gemini 4 Neon, GPT 6.3 Astra and Igniz

The input directory is the working directory printed by reproduce.sh w4.
The optional --stream argument selects a different Lean export.
"""
import argparse
import hashlib
import json
from pathlib import Path

import closed_polynomials as poly

SHIFT = (1, 1, 2, 1)


def check(label, computed, reference, width):
    if len(computed) != len(reference):
        raise ValueError(f"{label} matrix count mismatch")
    bits = 0
    for j, (a, b) in enumerate(zip(computed, reference)):
        if len(a) != len(b):
            raise ValueError(f"{label} input size mismatch at {j}")
        bad = sum((x ^ y).bit_count() for x, y in zip(a, b))
        if bad:
            raise ValueError(f"{label} at {j} differs in {bad} bits")
        if any(x < 0 or x.bit_length() > width[j] for x in a):
            raise ValueError(f"{label} oversized integer")
        bits += len(a) * width[j]
    print(label, bits, "bits agree")
    return bits


def apply(cols, x):
    assert 0 <= x < (1 << len(cols))
    value = 0
    for i, col in enumerate(cols):
        if x & (1 << i):
            value ^= col
    return value


def rank(cols):
    pivots = {}
    for x in cols:
        while x:
            bit = x & -x
            if bit not in pivots:
                pivots[bit] = x
                break
            x ^= pivots[bit]
    return len(pivots)


def solve(gram, images):
    # Row operations on [G | P] give [I | D].
    n = len(gram)
    rows = [sum(((v >> i) & 1) << j for j, v in enumerate(gram + images)) for i in range(n)]
    for i in range(n):
        t = next(k for k in range(i, n) if rows[k] & (1 << i))
        rows[t], rows[i] = rows[i], rows[t]
        for k in range(n):
            if k != i and rows[k] & (1 << i):
                rows[k] ^= rows[i]
    d = [sum(((r >> (n+j)) & 1) << i for i, r in enumerate(rows)) for j in range(len(images))]
    assert [apply(gram, x) for x in d] == images
    return d


def verify(label, deg, maps, expected):
    out = []
    for j in range(4):
        k = (j+1) % 4
        assert len(maps[j]) == len(deg[j])
        for a, v in zip(deg[j], maps[j]):
            assert not apply(maps[k], v)
            assert all(b == a + SHIFT[j] for i,b in enumerate(deg[k]) if v & (1 << i))
        profile = []
        for d in sorted(set(deg[j])):
            image = [v for a,v in zip(deg[j-1], maps[j-1]) if a+SHIFT[j-1] == d]
            leaving = [v for a,v in zip(deg[j], maps[j]) if a == d]
            h = len(leaving) - rank(leaving) - rank(image)
            assert h >= 0
            profile.extend([d]*h)
        out.append(profile)
    print(label, "ranks", list(map(rank, maps)), "degrees", out)
    assert out == expected


def specialize(deg, wunit):
    result = []
    for j in range(4):
        # A nonzero coefficient from a to b is E^((a + shift - b) / 6).
        # Only exponent zero survives specialization.
        cols = []
        for a, v in zip(deg[j], wunit[j], strict=True):
            mask = 0
            for k, b in enumerate(deg[(j + 1) % 4]):
                if v & (1 << k):
                    delta = a + SHIFT[j] - b
                    assert delta >= 0 and delta % 6 == 0
                    if delta == 0:
                        mask |= 1 << k
            cols.append(mask)
        result.append(cols)
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path, help="directory with closed_ranks.json and native_w4.json")
    parser.add_argument("--stream", type=Path, default=Path(__file__).resolve().parents[1] /
                        "lean/.lake/build/marked.jsonl", help="CheckFinite export")
    args = parser.parse_args()
    stream = args.stream.read_bytes()
    g, p, gw, d, block, minor = map(json.loads, stream.splitlines())
    c = json.loads((args.directory / "closed_ranks.json").read_text())["C30#2"]
    w = json.loads((args.directory / "native_w4.json").read_text())
    n = check("C30 Gram", g, c["gram"], [132, 222, 204, 114])
    n += check("C30 image", p, c["transfer"], [222, 204, 114, 132])
    n += check("W4 unit Gram", gw, w["gram"], [180, 168, 72, 84])
    n += check("W4 unit maps", d, w["maps"], [168, 72, 84, 180])
    # The JSON indexes entries[test][source]. Lean packs a column per source.
    packed = [sum(b << i for i, b in enumerate(col)) for col in zip(*w["minor"]["entries"])]
    n += check("W4 minor", [minor], [packed], [4])
    full = poly.block()
    n += check("W4 degree block", [block], [full], [432])
    print("Total checked bits", n)
    reference = (c["gram"], c["transfer"], w["gram"], w["maps"], full, packed)
    encoded = "".join(json.dumps(x) + "\n" for x in reference).encode("ascii")
    if stream != encoded or n != 510568:
        raise ValueError("The regenerated and exported streams differ")
    digest = hashlib.sha256(encoded).hexdigest()
    assert digest == "92871759e1de68004a80b6162c8c4559ce3512aa67cdee5c7a105858226deb98"
    print("Reference SHA-256", digest)
    cgram, cpair, wgram, wunit = g, p, gw, d
    cdeg, wdeg = c["degrees"], w["degrees"]
    cd = [solve(cgram[(j+1)%4], cpair[j]) for j in range(4)]
    verify("C30#2", cdeg, cd, [[],[3,4],[-2,-1,0,1],[-4,-3]])
    assert [rank(g) for g in wgram] == [180,168,72,84]
    wd = specialize(wdeg, wunit)
    # Columns 127 and 178 generate the radical at zero in the disk basis.
    gram0 = [sum(1 << k for k, b in enumerate(wdeg[0]) if a+b == 0) & col
             for a, col in zip(wdeg[0], wgram[0], strict=True)]
    assert rank(gram0) == 178 and gram0[127] == gram0[178] == 0
    keep = [i for i in range(180) if i not in (127,178)]
    assert wd[0][127] == wd[0][178] == 0
    wd[0] = [wd[0][i] for i in keep]
    wd[3] = [sum(((v >> i) & 1) << j for j,i in enumerate(keep)) for v in wd[3]]
    assert list(map(rank, wd)) == [107, 60, 12, 71]
    verify("W4 quotient", [[wdeg[0][i] for i in keep]] + wdeg[1:], wd, [[],[-4],[],[4]])
    assert wdeg[0][127] == 1
    wdeg[0][127] -= 6
    verify("W4 hypothetical enlargement", wdeg, specialize(wdeg, wunit), [[],[],[],[]])


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable Python assertions")
    main()
