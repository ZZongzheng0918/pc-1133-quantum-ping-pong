# PC-1133 · Lean proof and reproduction

**Local result on 14 December 2026.** The registered, unmodified task checker returned **valid, A, L4, 1/1** for `exists_quantum_ping_pong` in 268 seconds. The registered test has one target. The [JSON line](../records/verdict.json) is the output of that local run. This is a machine check of the formal statement. See the Physics Commons issue for the separate project verdict.

The [two-page note](../output/pdf/threshold.pdf) is the mathematical companion to these sources. See the [proof map](../research/formalization.md) for the correspondence with individual Lean lemmas. The theorem allows any positive dimension. The proof supplies dimension one.

## Reproduce

Obtain the authorized task for PC-001133 from the [Physics Commons task dataset](https://huggingface.co/datasets/OpenPhysics-Bench/physics-commons-tasks). The task files and checker are excluded from this repository. Use an LF checkout for the source files. From the repository root, with the authorized files under `task/`, run

```sh
python3 -I -B formal/assemble.py task/files/lean/Challenge.lean submission/Solution.lean
sha256sum submission/Solution.lean
```

The expected answer hash is `e69778f220354aae572f44988d02cc24032d3c4f89c27778927255a0879f7b80`. The file is 67,614 bytes and has one import, `Mathlib`. The assembler preserves the definitions and original target, orders the 18 source fragments, removes their development imports, and fills the proof with `exact Ping.full`. The development import `Base` denotes the supplied definitions before the final theorem. The generated file is self-contained relative to the stated library.

Run the following in the task's prepared Linux environment, with the verifier and the submission at the indicated paths.

```sh
python3 -I -B /task/check.py /task/submission
```

The location of the checker can also be `verifier/check.py` in a downloaded package. It expects its own fixed Lean project and the dependencies mounted under `/opt/lean-env`. Read the JSON field `valid` as well as the score. The checker's process exit code alone does not establish acceptance.

## Evidence and limits

The check used Lean 4.35.0 and the exact pinned sources. Standard Linux Bubblewrap mounted the toolchain and dependency tree read-only for the verification run. The toolchain, libraries and mounts were prepared locally. The original task's `check.py`, `Challenge.lean`, Lake configuration, manifest and toolchain files were used unchanged. See the [hashes](../records/provenance.json). This run built the submission from its source and used the default comparator in the task checker.

A separate replay used Lean's bundled exporter on both modules with the comparator's full target list. The [comparator log](../records/comparator.txt) records a successful default-kernel replay. The [axiom audit](../records/axioms.txt) contains only `propext`, `Classical.choice` and `Quot.sound`. No additional axioms, admitted steps, custom elaboration commands or native decision procedures are needed.

The time-dependent perturbation is positive at every finite time and tends to zero. The total potential changes sign and has an algebraic tail. The result leaves the joint requirements of nonnegativity and fixed compact support in three dimensions open.
