"""Run selected checks on deliberately incorrect in-memory copies.
KIMI K3.1 Pro, GEMINI 4 Neon, GPT Astra 6.3 and Igniz · 23 December 2026.

The source and recorded results on disk are never changed. Each mutation
must trigger the intended assertion. A crash elsewhere counts as a failure.
"""
import contextlib
import io
from pathlib import Path

path=Path(__file__).with_name('rerun.py')
source=path.read_text(encoding='utf-8')
faults=[
    ('inversion_and_lower_bound', 'rhs = N*sum', 'rhs = (N-1)*sum', 'interval Parseval'),
    ('inversion_and_lower_bound', 't in common)/N', 't in common)/p', 'common-character mean square'),
    ('distance_and_cubic_checks', 'a)/L+1-2*abs(x)', 'a)/L+1-1.95*abs(x)', 'phase-minimised distance'),
    ('distance_and_cubic_checks', '+eps**3*ys[0]', '-eps**3*ys[0]', 'cubic expansion'),
    ('distance_and_cubic_checks', 'predicted_phase = g*chi(ell,h)', 'predicted_phase = g*chi(ell,h).conjugate()', 'twisted Gauss phase'),
    ('distance_and_cubic_checks', 'predicted_phase*math.prod(zs)', 'predicted_phase**3*math.prod(zs)', 'single central phase'),
    ('centred_energy_checks', 'for bh in BH]', 'for bh in BH]\n                physical[-1] += 0.1', 'completed dual at n='),
    ('centred_energy_checks', '+2*abs(A0)**2/(N*L**4)', '+abs(A0)**2/(N*L**4)', 'centred off-diagonal identity'),
    ('subgroup_and_lattice_checks', 'if n in Iset else 0j for n in range(p)', 'for n in range(p)', 'interval support'),
    ('subgroup_and_lattice_checks', 'pa=project(a,H,p)', 'pa=[x if i in Iset else 0j for i,x in enumerate(project(a,H,p))]', 'projection idempotence')
]
for i,(fn,old,new,reason) in enumerate(faults,1):
    if source.count(old)!=1:
        raise RuntimeError(f'Expected one substitution for case {i}')
    env={'__name__':'probe'}
    exec(compile(source.replace(old,new),'<deliberate fault>', 'exec'),env)
    try:
        with contextlib.redirect_stdout(io.StringIO()):
            env[fn]()
    except AssertionError as exc:
        if not str(exc).startswith(reason):
            raise
        print(f'{i:2d}  Detected by {reason.rstrip("=")}')
    else:
        raise AssertionError(f'Undetected fault {i}')
print(f'All {len(faults)} deliberately introduced faults detected.')
