# PC-1133 · Localization without frozen eigenstates

**Zongzheng Zhang · Tsinghua University · 14 December 2026**

[Two-page proof](output/pdf/threshold.pdf) · [Lean submission](submission/Solution.lean) · [Proof map](research/formalization.md) · [中文推导](research/volterra-zh.md) · [Research log](log.md) · [Development record](trace/README.md)

**Yes.** The [registered question](https://openrsi.foundation/openrsi-physics/#commons/p/PC-1133) allows a witness in dimension one. Put $y(x)=(1+x^2)^{-1}$ and use the smooth potential

$$V(t,x)=(6+e^{-32t})y(x)-8y(x)^2,\qquad t\ge0.$$

The limiting Hamiltonian has a zero mode $y$. At every finite time the positive perturbation rules out nonpositive eigenvalues, and a weighted flux rules out positive eigenvalues. A backward integral equation gives a solution converging in $L^2$ to a nonzero multiple of $y$. After normalization the wave packet stays uniformly localized for all positive times.

**Local check.** The unmodified registered checker returned [valid, A, L4, 1/1](check_output.txt) for `exists_quantum_ping_pong`. The [axiom audit](records/axioms.txt) and [separate kernel replay](records/comparator.txt) are included. This records a local verification. Project review is independent.

## Reproduce the submitted theorem

1. Verify the files with `sha256sum -c SHA256SUMS` in a fresh checkout. The only input in `submission/` is `Solution.lean`.
2. Obtain the [registered task](https://huggingface.co/datasets/OpenPhysics-Bench/physics-commons-tasks/tree/main/tasks/PC-001133) with authorized access. The verifier and toolchain are excluded from this repository. Follow the [build instructions](formal/README.md) for the pinned Lean 4.35.0 environment and optional reassembly from 18 modules.
3. With the supplied checker at `/task/check.py` and the submitted directory mounted at `/task/submission`, run `python3 -I -B /task/check.py /task/submission`. Check the JSON verdict. [File hashes and library revisions](records/provenance.json) identify the local run.

The problem is motivated by [A. Soffer, §14.2](https://doi.org/10.1186/s13662-024-03831-6). The witness is sign-changing, nonperiodic and decays algebraically in space. The simultaneous nonnegativity, fixed compact support and three-dimensional requirements of [AIM 445](https://github.com/MColbrook/AIM/blob/main/problems/445-positive-time-dependent-potential-localization.md) remain outside the claim.

## Supplementary research

The [earlier manuscript](output/pdf/quantum-ping-pong.pdf) and [Chinese overview](research/guide-zh.md) discuss an alternative amplitude-and-phase construction and periodic variants. These are separate analytical investigations. Only the one-dimensional threshold construction above is submitted for formal credit. OpenAI Codex assisted with the mathematics, programs, proof and writing.

### Supplementary checks

From the repository root run the following commands with assertions enabled.

```sh
python -I -B verification/margins.py
python -I -B verification/identities.py
python -I -B verification/line.py
python -I -B verification/phase.py
```

The symbolic identities use SymPy. The remaining three tests use standard Python. The release run used Python 3.7.3 and SymPy 1.3. The [replay log](trace/replay.jsonl) gives the exact selected commands, exit codes and normalized output. The [records](records) contain the individual logs. Small floating-point differences across platforms are expected. Only the manuscript supplies the analysis for arbitrary times, distances and angular momenta.

For the short proof, compile the standalone file [threshold.tex](src/threshold.tex) twice with pdfLaTeX. For the longer paper, from [src](src) run `pdflatex -interaction=nonstopmode -halt-on-error main.tex` three times. The bibliography and chart are included. To regenerate the chart use `python -I -B verification/figure.py` with ReportLab and its bundled Vera fonts. A rebuilt PDF can differ in metadata. Check the released files before rebuilding with `sha256sum -c SHA256SUMS` or an equivalent utility.
