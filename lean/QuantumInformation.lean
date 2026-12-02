import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# lean-quantum-information, Tier 1 pilot

This library builds the finite diagonal class of quantum
information in Lean, and states the general density matrix
problem class as recorded schema forms in the same file.

The proved layer is the diagonal class: states diagonal in a
fixed basis, recorded as probability vectors over a finite
type. For that class this file defines the Shannon entropy
form of the von Neumann entropy, the fidelity, the relative
entropy, and the mutual information, and proves the first
results: entropy is nonnegative, a pure diagonal state has
entropy 0, the uniform diagonal state has entropy log n, the
fidelity is symmetric, equals 1 on equal states, and lies in
[0, 1], and the relative entropy is nonnegative under a
support hypothesis (Gibbs, in the diagonal class).

The stated layer is the general density matrix class. The
Uhlmann fidelity class, a warm-up class of the bench task
lean-qi-fidelity-v2, the general von Neumann entropy class,
and the Holevo bound class are stated as recorded schema
forms with named parameters. Each one is labelled a recorded schema form in
its docstring. The density matrix layer itself, namely
matrix square roots and the trace log in Lean, is the GAP
step. This file does not prove the schema forms.

Physlib holds a start in this field. Its ProbabilisticTheory
folder holds channels, states, and effects, and its
QuantumMechanics folder holds Qubit basics. Physlib holds
zero files for DensityMatrix, relative entropy, mutual
information, error correction, and quantum capacity. This
library does not rebuild the Physlib start. The audit is in
the expansion run workspace, file evidence/audit-v1.txt.

The OpenRSI problem class this library records: quantum
information, 54 Commons problems, 14 of 50 bench problems,
per the OpenRSI data files tasks.json and
commons_founding.json, with the bench task
lean-qi-fidelity-v2 as the named bench item. That bench
task is the quantitative universal recovery task: the
Fawzi-Renner bound and the universal recovery map of Junge
et al. This library states the Uhlmann fidelity class as a
warm-up class of that task. The recovery theorem itself is
the G7 gap in GAP.md. Codes, entropy, recovery, channels,
and capacity are the field areas named in the audit notes.

This file proves the first theorems of the diagonal class.
It states recorded schema forms of the general classes. It
does not prove them. GAP.md names each gap.
-/

namespace QuantumInformation

/-- A probability distribution over a finite type: a function
`prob` with nonnegative values that sum to 1. In the diagonal
class, a state diagonal in a fixed basis is recorded as one
of these: the diagonal entries of the density matrix. -/
structure ProbDist (ι : Type*) [Fintype ι] where
  /-- The probability values. -/
  prob : ι → ℝ
  /-- Each value is nonnegative. -/
  nonneg : ∀ i, 0 ≤ prob i
  /-- The values sum to 1. -/
  sum_one : ∑ i, prob i = 1

/-- The entropy of a diagonal state: S(p) = -sum_i p_i log p_i,
with the convention 0 log 0 = 0, which `Real.negMulLog`
carries. For a diagonal state this is the von Neumann entropy
of the state. This is a definition in the diagonal class. -/
noncomputable def shannonEntropy {ι : Type*} [Fintype ι]
    (p : ProbDist ι) : ℝ :=
  ∑ i, Real.negMulLog (p.prob i)

/-- The fidelity of two diagonal states:
F(p, q) = (sum_i sqrt (p_i q_i))^2, the squared Bhattacharyya
coefficient. For diagonal states this equals the Uhlmann
fidelity of the two states. This is a definition in the
diagonal class. -/
noncomputable def fidelity {ι : Type*} [Fintype ι]
    (p q : ProbDist ι) : ℝ :=
  (∑ i, Real.sqrt (p.prob i * q.prob i)) ^ 2

/-- The relative entropy in the diagonal class:
D(p || q) = sum_i p_i log (p_i / q_i). Terms with p_i = 0
contribute 0. Lean division and log give the term value 0
when q_i = 0 and p_i is above 0. The standard relative
entropy value there is plus infinity. So this definition
matches the standard one only under the support condition.
This is a definition in the diagonal class. -/
noncomputable def relativeEntropy {ι : Type*} [Fintype ι]
    (p q : ProbDist ι) : ℝ :=
  ∑ i, p.prob i * Real.log (p.prob i / q.prob i)

/-- The first marginal of a joint distribution on `ι × κ`. -/
def margFirst {ι κ : Type*} [Fintype ι] [Fintype κ]
    (r : ProbDist (ι × κ)) : ProbDist ι where
  prob i := ∑ k, r.prob (i, k)
  nonneg i := Finset.sum_nonneg (fun k _ => r.nonneg (i, k))
  sum_one := by
    rw [← Fintype.sum_prod_type]
    exact r.sum_one

/-- The second marginal of a joint distribution on `ι × κ`. -/
def margSecond {ι κ : Type*} [Fintype ι] [Fintype κ]
    (r : ProbDist (ι × κ)) : ProbDist κ where
  prob k := ∑ i, r.prob (i, k)
  nonneg k := Finset.sum_nonneg (fun i _ => r.nonneg (i, k))
  sum_one := by
    rw [Finset.sum_comm, ← Fintype.sum_prod_type]
    exact r.sum_one

/-- The mutual information of a joint distribution, in the
diagonal class: I = S(first marginal) + S(second marginal)
- S(joint). This is a definition in the diagonal class. -/
noncomputable def mutualInformation {ι κ : Type*} [Fintype ι]
    [Fintype κ] (r : ProbDist (ι × κ)) : ℝ :=
  shannonEntropy (margFirst r) + shannonEntropy (margSecond r)
    - shannonEntropy r

/-- The delta distribution at `i0`: the pure diagonal state
with all mass at one basis element. -/
def deltaDist {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i0 : ι) : ProbDist ι where
  prob i := if i = i0 then 1 else 0
  nonneg i := by split <;> norm_num
  sum_one := by
    have h := Finset.sum_eq_single i0
      (s := Finset.univ)
      (f := fun i => if i = i0 then (1 : ℝ) else 0)
      (fun b _ hb => by simp [hb]) (by simp)
    rw [h]
    simp

/-- The uniform distribution on a nonempty finite type: the
maximally mixed diagonal state. -/
noncomputable def uniformDist (ι : Type*) [Fintype ι]
    [Nonempty ι] : ProbDist ι where
  prob _ := (Fintype.card ι : ℝ)⁻¹
  nonneg _ :=
    inv_nonneg.mpr (Nat.cast_nonneg _)
  sum_one := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀
      (Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr
        inferInstance).ne')

/-- A recorded schema form of the Uhlmann fidelity class, a
warm-up class of the bench task lean-qi-fidelity-v2. The
bench task itself is the quantitative universal recovery
task, and the recovery theorem itself is the G7 gap in
GAP.md. `State` is a parameter,
the type of general density matrices, and `F` is a parameter,
the Uhlmann fidelity function on that type. The schema says
the fidelity of two states lies in [0, 1], is symmetric, and
equals 1 only for equal states. The density matrix layer
itself, namely the matrix square root and the trace in
F(ρ, σ) = (tr sqrt (sqrt ρ σ sqrt ρ))^2, is not built here.
That layer is the GAP step. This file does not prove this
statement. Source: Uhlmann, The "transition probability" in
the state space of a *-algebra, Reports on Mathematical
Physics 9 (1976). -/
def UhlmannFidelityStatement (State : Type)
    (F : State → State → ℝ) : Prop :=
  ∀ ρ σ : State, 0 ≤ F ρ σ ∧ F ρ σ ≤ 1 ∧ F ρ σ = F σ ρ
    ∧ (F ρ σ = 1 → ρ = σ)

/-- A recorded schema form of the general von Neumann entropy
class. `State` is a parameter, the type of general density
matrices. `S` is a parameter, the von Neumann entropy
S(ρ) = -tr ρ log ρ on that type. `IsPure` and `IsMaxMixed`
are parameters, and `logDim` is a parameter that records the
log of the dimension. The schema says the entropy is
nonnegative, is 0 on pure states, and is logDim on maximally
mixed states. The density matrix layer itself, namely the
trace log in Lean, is not built here. That layer is the GAP
step. This file does not prove this statement. -/
def VonNeumannEntropyStatement (State : Type)
    (S logDim : State → ℝ) (IsPure IsMaxMixed : State → Prop) :
    Prop :=
  ∀ ρ : State, 0 ≤ S ρ ∧ (IsPure ρ → S ρ = 0)
    ∧ (IsMaxMixed ρ → S ρ = logDim ρ)

/-- A recorded schema form of the Holevo bound class.
`Ensemble` is a parameter, the type of signal ensembles.
`accInfo` is a parameter, the accessible information of an
ensemble, and `holevoChi` is a parameter, the Holevo quantity
χ of the ensemble. The schema says the accessible information
of each ensemble is at most its Holevo quantity. The density
matrix layer this bound rests on is not built here. That
layer is the GAP step. This file does not prove this
statement. Source: Holevo, Bounds for the quantity of
information transmitted by a quantum communication channel,
Problems of Information Transmission 9 (1973). -/
def HolevoBoundStatement (Ensemble : Type)
    (accInfo holevoChi : Ensemble → ℝ) : Prop :=
  ∀ e : Ensemble, accInfo e ≤ holevoChi e

/-- Each probability value is at most 1. -/
theorem prob_le_one {ι : Type*} [Fintype ι] (p : ProbDist ι)
    (i : ι) : p.prob i ≤ 1 := by
  calc p.prob i ≤ ∑ j, p.prob j :=
        Finset.single_le_sum (fun j _ => p.nonneg j)
          (Finset.mem_univ i)
    _ = 1 := p.sum_one

/-- The entropy of a diagonal state is nonnegative. -/
theorem entropy_nonneg {ι : Type*} [Fintype ι]
    (p : ProbDist ι) : 0 ≤ shannonEntropy p :=
  Finset.sum_nonneg (fun i _ =>
    Real.negMulLog_nonneg (p.nonneg i) (prob_le_one p i))

/-- The entropy of a pure diagonal state, the delta
distribution, is 0. -/
theorem entropy_delta {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i0 : ι) : shannonEntropy (deltaDist i0) = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  by_cases h : i = i0
  · simp [deltaDist, h]
  · simp [deltaDist, h]

/-- The entropy of the uniform diagonal state on a nonempty
finite type is the log of the size of the type, the maximally
mixed value in the diagonal class. -/
theorem entropy_uniform (ι : Type*) [Fintype ι] [Nonempty ι] :
    shannonEntropy (uniformDist ι) = Real.log (Fintype.card ι) := by
  have hn : (Fintype.card ι : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr
      inferInstance).ne'
  have h1 : shannonEntropy (uniformDist ι)
      = (Fintype.card ι : ℝ)
        * Real.negMulLog (Fintype.card ι : ℝ)⁻¹ := by
    simp [shannonEntropy, uniformDist, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
  rw [h1]
  unfold Real.negMulLog
  rw [Real.log_inv]
  have h2 : (Fintype.card ι : ℝ)
      * (-(Fintype.card ι : ℝ)⁻¹ * -Real.log (Fintype.card ι))
      = ((Fintype.card ι : ℝ) * (Fintype.card ι : ℝ)⁻¹)
        * Real.log (Fintype.card ι) := by ring
  rw [h2, mul_inv_cancel₀ hn, one_mul]

/-- The fidelity of a diagonal state with itself is 1. -/
theorem fidelity_self {ι : Type*} [Fintype ι] (p : ProbDist ι) :
    fidelity p p = 1 := by
  have h : ∀ i : ι, Real.sqrt (p.prob i * p.prob i) = p.prob i :=
    fun i => by
      rw [← sq, Real.sqrt_sq (p.nonneg i)]
  unfold fidelity
  rw [Finset.sum_congr rfl (fun i _ => h i), p.sum_one]
  norm_num

/-- The fidelity of diagonal states is symmetric. -/
theorem fidelity_symm {ι : Type*} [Fintype ι] (p q : ProbDist ι) :
    fidelity p q = fidelity q p := by
  unfold fidelity
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_comm]

/-- The fidelity of diagonal states is nonnegative. -/
theorem fidelity_nonneg {ι : Type*} [Fintype ι]
    (p q : ProbDist ι) : 0 ≤ fidelity p q := by
  unfold fidelity
  positivity

/-- The fidelity of diagonal states is at most 1. The route is
Cauchy-Schwarz for finsets, `Finset.sum_mul_sq_le_sq_mul_sq`,
with the square roots of the two distributions as the two
families. -/
theorem fidelity_le_one {ι : Type*} [Fintype ι]
    (p q : ProbDist ι) : fidelity p q ≤ 1 := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i => Real.sqrt (p.prob i)) (fun i => Real.sqrt (q.prob i))
  have hsum : (∑ i, Real.sqrt (p.prob i) * Real.sqrt (q.prob i))
      = ∑ i, Real.sqrt (p.prob i * q.prob i) :=
    Finset.sum_congr rfl (fun i _ =>
      (Real.sqrt_mul (p.nonneg i) _).symm)
  have hp : (∑ i, Real.sqrt (p.prob i) ^ 2) = 1 := by
    rw [Finset.sum_congr rfl
      (fun i _ => Real.sq_sqrt (p.nonneg i))]
    exact p.sum_one
  have hq : (∑ i, Real.sqrt (q.prob i) ^ 2) = 1 := by
    rw [Finset.sum_congr rfl
      (fun i _ => Real.sq_sqrt (q.nonneg i))]
    exact q.sum_one
  unfold fidelity
  rw [← hsum]
  rw [hp, hq, mul_one] at hcs
  exact hcs

/-- Gibbs in the diagonal class: the relative entropy is
nonnegative, under the support hypothesis that q_i > 0
wherever p_i > 0. The route is log x ≤ x - 1, applied to
x = q_i / p_i. In mathematics this is Klein's inequality in
the diagonal case. Source: Cover and Thomas, Elements of
Information Theory, Theorem 2.6.3. -/
theorem relativeEntropy_nonneg {ι : Type*} [Fintype ι]
    (p q : ProbDist ι)
    (hsupp : ∀ i, p.prob i ≠ 0 → 0 < q.prob i) :
    0 ≤ relativeEntropy p q := by
  have hterm : ∀ i : ι,
      -(p.prob i * Real.log (p.prob i / q.prob i))
        ≤ q.prob i - p.prob i := by
    intro i
    by_cases hpi : p.prob i = 0
    · rw [hpi]
      simp [q.nonneg i]
    · have hp : 0 < p.prob i :=
        lt_of_le_of_ne (p.nonneg i) (Ne.symm hpi)
      have hq : 0 < q.prob i := hsupp i hpi
      have hlog : Real.log (q.prob i / p.prob i)
          ≤ q.prob i / p.prob i - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hq hp)
      have hmul : p.prob i * Real.log (q.prob i / p.prob i)
          ≤ p.prob i * (q.prob i / p.prob i - 1) :=
        mul_le_mul_of_nonneg_left hlog (le_of_lt hp)
      have heq1 : p.prob i * (q.prob i / p.prob i - 1)
          = q.prob i - p.prob i := by
        field_simp
      have heq2 : -(p.prob i
            * Real.log (p.prob i / q.prob i))
          = p.prob i * Real.log (q.prob i / p.prob i) := by
        rw [Real.log_div hpi hq.ne', Real.log_div hq.ne' hpi]
        ring
      rw [heq2]
      linarith [hmul, heq1]
  have hsum : ∑ i, -(p.prob i
        * Real.log (p.prob i / q.prob i)) ≤ 0 := by
    calc ∑ i, -(p.prob i * Real.log (p.prob i / q.prob i))
        ≤ ∑ i, (q.prob i - p.prob i) :=
          Finset.sum_le_sum (fun i _ => hterm i)
      _ = 0 := by
          rw [Finset.sum_sub_distrib, q.sum_one, p.sum_one]
          norm_num
  unfold relativeEntropy
  rw [Finset.sum_neg_distrib] at hsum
  linarith

end QuantumInformation

#print axioms QuantumInformation.prob_le_one
#print axioms QuantumInformation.entropy_nonneg
#print axioms QuantumInformation.entropy_delta
#print axioms QuantumInformation.entropy_uniform
#print axioms QuantumInformation.fidelity_self
#print axioms QuantumInformation.fidelity_symm
#print axioms QuantumInformation.fidelity_nonneg
#print axioms QuantumInformation.fidelity_le_one
#print axioms QuantumInformation.relativeEntropy_nonneg
