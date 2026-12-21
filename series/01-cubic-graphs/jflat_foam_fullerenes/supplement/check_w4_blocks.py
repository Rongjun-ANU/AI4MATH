"""Standalone binary check of the W4 data in w4_blocks.jsonl.
Project by Gemini 4 Neon, GPT 6.3 Astra and Igniz.
Uses only the exported columns, without any module from the foam engine.
"""
import json
from pathlib import Path


def rank(cols):
    # Row operations on supports of columns over the binary field.
    rows = [set(row) for row in cols]
    r = 0
    while any(rows):
        rows.sort(key=len)
        col = rows.pop()
        i = min(col)
        for row in rows:
            if i in row:
                row.symmetric_difference_update(col)
        r += 1
    return r


def test(block):
    e = block['edge']
    p = block['pivot']
    assert p == 112 and e in (3, 4)
    assert block['F0_deg1'] == list(range(108, 128))
    assert block['K1_deg0'] == list(range(40, 44))
    inc, dep, red = (block[a] for a in ('d3', 'd0_at_1', 'd0_at_0'))
    assert set(dep) == set(red) == set(map(str, block['F0_deg1']))
    assert set(inc) == set(map(str, block['K1_deg0']))
    w = set(block['separator'])
    assert p in w
    small = {112, 118} if e == 3 else {112}
    assert p in small
    for incoming in inc.values():
        assert not len(small.intersection(incoming)) % 2
        assert len(w.intersection(incoming)) % 2 == 0
        for mat in (dep, red):
            total = set()
            for i in incoming:
                total.symmetric_difference_update(mat[str(i)])
            assert total == set()
    assert red[str(p)] == []
    assert dep[str(p)] == {3: [2, 3, 7], 4: [4, 5, 9]}[e]
    for col in dep:
        assert set(red[col]) <= set(dep[col])
    d = (rank(inc.values()), rank(list(inc.values())+[[p]]),
         20-rank(dep.values()), 20-rank(red.values()))
    assert d == (4, 5, 4, 5)
    print("edge", e, "incoming, augmented, integral kernel, fiber kernel", d)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit("Enable assertions")
    blocks = [json.loads(s) for s in Path('w4_blocks.jsonl').read_text().splitlines()]
    assert [b['edge'] for b in blocks] == [3, 4]
    for item in blocks:
        test(item)
