# lean-quantum-information

[![Lean](https://github.com/richardsondx/lean-quantum-information/actions/workflows/lean.yml/badge.svg)](https://github.com/richardsondx/lean-quantum-information/actions/workflows/lean.yml)
[![Lean 4](https://img.shields.io/badge/Lean-v4.36.0-blue)](https://github.com/leanprover/lean4/releases/tag/v4.36.0)
[![License: MIT](https://img.shields.io/badge/License-MIT-yellow.svg)](https://opensource.org/licenses/MIT)


Quantum information in Lean. The library builds the finite diagonal class: states diagonal in a fixed basis, recorded as probability vectors over a finite type. For that class it defines the entropy, the fidelity, the relative entropy, and the mutual information, and it proves the first theorems of the class. It states the general density matrix problem class as recorded schema forms with named parameters: the Uhlmann fidelity class, a warm-up class of the bench task lean-qi-fidelity-v2, the general von Neumann entropy class, and the Holevo bound class. The bench task lean-qi-fidelity-v2 is the quantitative universal recovery task. The recovery theorem itself is the G7 gap in GAP.md. Each schema form is labelled as such. The density matrix layer itself, namely matrix square roots and the trace log in Lean, is the GAP step. Lean checks every theorem.

## Part of Physics in Lean

This project is part of [Physics in Lean](https://github.com/richardsondx/physics-in-lean). Physics in Lean builds the Lean libraries that physics needs. Lean checks every definition in the program.

## Where it sits

| **UPSTREAM** · [Mathlib](https://github.com/leanprover-community/mathlib4) ↑ |
| --- |
| Mathlib gives the base: manifolds, analysis, and algebra. This project builds on that base. |
| **THIS PROJECT** |
| A Tier 1 pilot. It builds on Mathlib v4.36.0. It proves its theorems in the finite diagonal class, and it states the general density matrix class as recorded schema forms. |
| **ADJACENT** · [Physlib](https://github.com/leanprover-community/physlib) → · [CSLib](https://github.com/leanprover/cslib) → |
| Physlib is the community physics library in Lean. CSLib is the community computer science library in Lean. This project is separate from both. Physlib holds a start in this field: its ProbabilisticTheory folder holds channels, states, and effects, and its QuantumMechanics folder holds Qubit basics. Physlib holds zero files for density matrices, von Neumann entropy, relative entropy, mutual information, error correction, and quantum capacity. This project does not rebuild the Physlib start. |

## Status

Pilot done. Tier 1, 2 Dec 2026, independent checker verdict v01.

Audit, 2 Dec 2026: DensityMatrix 0 files in Physlib, 0 in Mathlib. Fidelity 0 and 0. Mutual information 0 and 0. Relative entropy 0 and 0. Petz 0 and 0. Holevo 0 and 0. Quantum capacity 0 and 0. Entropy 8 and 8: the Physlib hits are thermodynamics and statistical mechanics files, and the Mathlib hits are binary entropy, a log helper, and dynamical entropy. None of them holds a quantum entropy.

## What Lean has checked

Nine named theorems, all inside the axiom allowlist. Each one depends on exactly these axioms: propext, Classical.choice, Quot.sound.

- `prob_le_one` in [lean/QuantumInformation.lean](lean/QuantumInformation.lean): each probability value of a distribution in the diagonal class is at most 1.
- `entropy_nonneg` in [lean/QuantumInformation.lean](lean/QuantumInformation.lean): the entropy of a diagonal state is nonnegative.
- `entropy_delta` in [lean/QuantumInformation.lean](lean/QuantumInformation.lean): the entropy of a pure diagonal state, the delta distribution, is 0.
- `entropy_uniform` in [lean/QuantumInformation.lean](lean/QuantumInformation.lean): the entropy of the uniform diagonal state on a nonempty finite type is the log of the size of the type.
- `fidelity_self` in [lean/QuantumInformation.lean](lean/QuantumInformation.lean): the fidelity of a diagonal state with itself is 1.
- `fidelity_symm` in [lean/QuantumInformation.lean](lean/QuantumInformation.lean): the fidelity of diagonal states is symmetric.
- `fidelity_nonneg` in [lean/QuantumInformation.lean](lean/QuantumInformation.lean): the fidelity of diagonal states is nonnegative.
- `fidelity_le_one` in [lean/QuantumInformation.lean](lean/QuantumInformation.lean): the fidelity of diagonal states is at most 1, by Cauchy-Schwarz for finsets.
- `relativeEntropy_nonneg` in [lean/QuantumInformation.lean](lean/QuantumInformation.lean): Gibbs in the diagonal class: the relative entropy is nonnegative, under the support hypothesis that q_i > 0 wherever p_i > 0.

Three statements sit in the same file, stated and not proved:

- `UhlmannFidelityStatement`: a recorded schema form of the Uhlmann fidelity class, a warm-up class of the bench task lean-qi-fidelity-v2. The bench task itself is the quantitative universal recovery task. The recovery theorem itself is the G7 gap in GAP.md. `State` and `F` are parameters. The schema says the fidelity of two general states lies in [0, 1], is symmetric, and equals 1 only for equal states. The density matrix layer itself is the GAP step.
- `VonNeumannEntropyStatement`: a recorded schema form of the general von Neumann entropy class. `State`, `S`, `logDim`, `IsPure`, and `IsMaxMixed` are parameters. The schema says the entropy S(ρ) = -tr ρ log ρ is nonnegative, is 0 on pure states, and is logDim on maximally mixed states. The trace log layer is the GAP step.
- `HolevoBoundStatement`: a recorded schema form of the Holevo bound class, Holevo 1973. `Ensemble`, `accInfo`, and `holevoChi` are parameters. The schema says the accessible information of each ensemble is at most its Holevo quantity.

Lean exits 0, no sorry, no admit.

## What this project covers

- Probability distributions over a finite type, as the records of diagonal states.
- The entropy of a diagonal state, with its nonnegativity, its pure state value 0, and its uniform value log n.
- The fidelity of diagonal states, with its symmetry, its value 1 on equal states, and its bounds in [0, 1].
- The relative entropy in the diagonal class, with Gibbs in that class under a support hypothesis.
- The mutual information of a joint distribution in the diagonal class, as a definition from the two marginals.
- Recorded schema forms, in Lean, of the Uhlmann fidelity class, the general von Neumann entropy class, and the Holevo bound class.

## What this project does not claim

- It does not solve lean-qi-fidelity-v2. It states that class as a recorded schema form and proves the fidelity bounds in the diagonal class only.
- It does not build density matrices, matrix square roots, or the trace log in Lean. GAP.md names those steps.
- It does not prove the Holevo bound or any quantum capacity result. It states the Holevo bound class as a recorded schema form only.
- It does not claim any open problem as proved.

Those items stay open. See [GAP.md](GAP.md).

## How to build and check it

Baseline: Lean v4.36.0, Mathlib v4.36.0.

```bash
lake build QuantumInformation
```

Exit 0, no sorry. The check script in the expansion kit compiles lean/QuantumInformation.lean against the pinned Mathlib and prints the axioms.

Every file must pass with exit 0. Every file must have no sorry. Every file may use only three axioms: propext, Classical.choice, and Quot.sound.

## The rules

- Every item needs Lean exit 0, no sorry, and only three axioms: propext, Classical.choice, and Quot.sound.
- A definition with no theorem is a definition. We label a theorem about algebra as algebra.
- We claim no proof unless Lean checks it. Each gap file lists every hypothesis with no Lean proof. For each one, it names the paper and theorem that prove it in mathematics. If no paper proves it, the file says `open`.
- AI tools draft the Lean code. Lean checks every claim. An independent judge pass checks each claim against the files. A human approves each push.

## Prior work

Physlib holds a start in this field, and this project does not rebuild it. Its ProbabilisticTheory folder holds Basic.lean and the folders CStarAlgebra, Channel, Classical, Effect, LocalNet, OrderUnit, State, and Weight: channels, states, and effects at the general probabilistic theory level. Its QuantumMechanics/HilbertSpaces/Qubit folder holds Basic.lean and Gates (Hadamard, Pauli, Phase): Qubit basics. Physlib holds zero files for density matrices, von Neumann entropy, relative entropy, mutual information, error correction, and quantum capacity. Mathlib holds zero files for those terms as well. Its entropy files are binary entropy, a log helper, and dynamical entropy. No Physlib or Mathlib library in the audit builds the diagonal class or states the general density matrix class. The audit is in the expansion run workspace, file evidence/audit-v1.txt.

## Citing the project

To cite this library, use:

```bibtex
@misc{lean-quantum-information,
  author = {Dackam, Richardson and the Physics in Lean community},
  title = {lean-quantum-information: Quantum information in Lean},
  year = {2026},
  publisher = {GitHub},
  journal = {GitHub repository},
  howpublished = {\url{https://github.com/richardsondx/lean-quantum-information}},
}
```

Cite the hub for the program as a whole. Cite this repo for this library only.

## Author

Richardson Dackam, independent researcher, Toronto, Canada.
LinkedIn: https://linkedin.com/in/richardsondx
X: https://x.com/RichardsonDx

## License

MIT. See LICENSE.
