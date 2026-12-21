"""Exact W4 comparisons over F2[E] for the three possible graded lattices.

Gemini 4 Neon, GPT 6.3 Astra and Igniz
A column is a set of (row, exponent) pairs. Symmetric difference adds
coefficients in characteristic two. All products retain every exponent.
"""

from native_w4 import SHIFT, support


def lift(columns, source, target, shift=0):
    assert len(columns) == len(source)
    result = []
    for bits, degree in zip(columns, source):
        assert 0 <= bits < 1 << len(target)
        terms = set()
        for row in support(bits):
            power, remainder = divmod(degree + shift - target[row], 6)
            assert remainder == 0 and power >= 0, (degree, shift, target[row])
            terms.add((row, power))
        result.append(terms)
    return result


def product(left, right):
    result = []
    for column in right:
        terms = set()
        for k, b in column:
            terms.symmetric_difference_update((i, a + b) for i, a in left[k])
        result.append(terms)
    return result


def transpose(matrix, rows):
    result = [set() for _ in range(rows)]
    for j, col in enumerate(matrix):
        for i, power in col:
            result[i].add((j, power))
    return result


def model(degrees, gram, maps, pivot):
    deg = [list(row) for row in degrees]
    if pivot is not None:
        deg[0][pivot] -= 6
    forms, arrows = [], []
    for i, shift in enumerate(SHIFT):
        forms.append(lift(gram[i], deg[i], [-d for d in deg[i]]))
        arrows.append(lift(maps[i], deg[i], deg[(i + 1) % 4], shift))
    for i, arrow in enumerate(arrows):
        assert not any(product(arrows[(i + 1) % 4], arrow))
    return deg, forms, arrows


def verify(edge, certificate, engine_degrees, engine_gram, engine_maps, forward, reverse):
    """Compare two choices of generators, both ways and at every corner."""
    assert len(forward) == len(reverse) == 4
    for degree, engine_pivot in ((None, None), (1, 112), (5, 178)):
        disk_pivot = None if degree is None else certificate['radical'][str(degree)]
        if degree is not None:
            assert certificate['degrees'][0][disk_pivot] == engine_degrees[0][engine_pivot] == degree
        ds, gs, a = model(certificate['degrees'], certificate['gram'],
                          certificate['maps'], disk_pivot)
        dt, gt, b = model(engine_degrees, engine_gram, engine_maps, engine_pivot)
        x = [lift(forward[i], ds[i], dt[i]) for i in range(4)]
        y = [lift(reverse[i], dt[i], ds[i]) for i in range(4)]
        for i in range(4):
            j = (i + 1) % 4
            identity = [{(k, 0)} for k in range(len(ds[i]))]
            assert len(ds[i]) == len(dt[i])
            assert product(x[i], y[i]) == product(y[i], x[i]) == identity
            assert product(transpose(x[i], len(dt[i])), product(gt[i], x[i])) == gs[i]
            assert product(x[j], a[i]) == product(b[i], x[i])
            assert product(y[j], b[i]) == product(a[i], y[i])
        label = 'raw' if degree is None else f'divide r{degree} by E'
        print(f'edge {edge}, {label}, F2[E] inverses, forms, four arrows and composites verified')
