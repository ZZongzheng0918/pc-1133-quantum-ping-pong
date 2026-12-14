"""Assemble the single-file PC-1133 proof against an authorized challenge."""
from pathlib import Path
import argparse
import hashlib
import re

HERE = Path(__file__).resolve().parent
MODULES = (
    ('Profile', 'A smooth decaying field and a threshold profile'),
    ('Flux', 'Scalar energy and flux inequalities'),
    ('Exclusion', 'Absence of real classical square-integrable modes'),
    ('Weak', 'From weak derivatives to continuous representatives on the line'),
    ('RealMode', 'Absence of real weak modes'),
    ('Chart', 'Testing a complex distribution in the one-dimensional chart'),
    ('Frozen', 'No frozen eigenstates on the stated Sobolev domain'),
    ('Localization', 'Strong convergence implies uniform localization'),
    ('Volterra', 'Contraction for a backward integral equation'),
    ('Split', 'Splitting an absolutely convergent future integral'),
    ('Mult', 'Bounded multipliers and the free evolution group'),
    ('Flow', 'The backward integral operator for this potential'),
    ('Mode', 'The threshold profile and its distributional Laplacian'),
    ('Symbol', 'The Fourier symbol of the Laplacian'),
    ('Generator', 'Testing the free evolution and integrating its generator'),
    ('Source', 'The source, correction, nonzero initial state and limit'),
    ('Equation', 'The Duhamel identity'),
    ('Finish', 'Normalization and existence')
)
TARGET = 'exists_quantum_ping_pong'

def build(challenge: str) -> str:
    prefix, end = challenge.split("open QuantumPingPong in\n")
    assert end.endswith(":= by sorry\n") and f"theorem {TARGET} :" in end
    assert prefix.startswith('import Mathlib\n')
    out = [prefix.rstrip(), 'end']
    seen = {'Base', 'Mathlib'}
    for i, (module, title) in enumerate(MODULES, 1):
        source = (HERE / f'{module}.lean').read_text(encoding='utf-8')
        imports = set(re.findall(r'^import (\w+)$', source, re.M))
        assert imports and imports <= seen, (module, imports-seen)
        seen.add(module)
        body = re.sub(r'^import \w+\s*$', '', source, flags=re.M).strip()
        assert body.startswith('noncomputable section') and body.endswith('end Ping')
        out.extend([f'/- {i}. {title} -/', body + '\nend'])
    out.append('noncomputable section\n\nopen QuantumPingPong in\n' +
               end[:-len('by sorry\n')] + 'by\n  exact Ping.full\n\nend\n')
    solution = '\n\n'.join(out)
    assert solution.startswith(prefix.rstrip())
    assert solution.count('import Mathlib') == 1
    assert not re.search(r'\b(sorry|admit|sorryAx|native_decide|axiom|unsafe|implemented_by|extern)\b', solution)
    return solution

if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('challenge', type=Path)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    data = build(args.challenge.read_text(encoding='utf-8')).encode()
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_bytes(data)
    print(hashlib.sha256(data).hexdigest(), len(data), args.output.name)
