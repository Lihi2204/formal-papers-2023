module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sahay Harshvardhan, Sanil Jain, James E.
   McClure, Caleb McIrvin, Ngoc Quy Tran, "Simulating Noisy Quantum Circuits for Cryptographic
   Algorithms", arXiv:2306.02111, https://arxiv.org/abs/2306.02111. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_02111.HiddenShift
public import CslibFrontier.Foundations.Quantum.Pauli
public import CslibFrontier.Foundations.Quantum.Clifford
public import CslibFrontier.Foundations.Quantum.PauliTwirl
public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Depolarizing Noise Channels and Noisy Quantum Circuit Evolution (`arXiv:2306.02111`, §3.4 & §4)

This module formalizes the Pauli-matrix noise model, single-qubit and `n`-qubit depolarizing
channels, time-sliced noisy circuit evolution, and analytical recovery-probability decay for the
Hidden Shift circuit discussed in Section 3.4 (`sec:noise`, `main.tex:362–385`) and Section 4
(`main.tex:413–423`) of `arXiv:2306.02111`.

All constructions build directly on `CslibFrontier` carriers (`Cslib.Quantum.pauliX`, `pauliY`,
`pauliZ`, `pauliString`, `sum_pauliTwirl`, `sum_pauliTwirl_kronecker_one`, `IsDensityMatrix`,
`pureState`, `partialTraceLeft`).

## Main definitions

* `Papers.arxiv_2306_02111.depolarizing1`: the single-qubit depolarizing channel
  `(1 - p) ρ + (p / 3) (X ρ X + Y ρ Y + Z ρ Z)` (`main.tex:382`).
* `Papers.arxiv_2306_02111.depolarizingChannel`: the `n`-qubit depolarizing channel averaging
  over all `4 ^ n - 1` non-identity Pauli strings (`main.tex:368–370`).
* `Papers.arxiv_2306_02111.depolarizingChannelWithRef`: extension `D_p ⊗ id_κ` acting alongside
  an arbitrary reference system `κ`.
* `Papers.arxiv_2306_02111.depolFactor`: the depolarizing contraction factor
  `1 - (4 ^ n / (4 ^ n - 1)) * p`.
* `Papers.arxiv_2306_02111.evalNoisySlices`, `hiddenShiftSlices`: time-sliced noisy circuit
  evolution inserting `depolarizingChannel p` after each unitary layer (`main.tex:384`), and the
  5-slice decomposition of `hiddenShiftCircuit m s`.
* `Papers.arxiv_2306_02111.noisySuccessProb`: exact recovery probability
  `2⁻¹ ^ n + (1 - 2⁻¹ ^ n) * depolFactor n p ^ d`.
* `Papers.arxiv_2306_02111.singleQubitDepolarizing`, `localDepolarizing`: per-qubit independent
  depolarizing noise channel modeling wire-wise `cirq.depolarize(p)`.

## Main results

* `Papers.arxiv_2306_02111.pauli_entries`: exact matrix entries for `σ_X`, `σ_Y`, `σ_Z`
  (`main.tex:376–380`).
* `Papers.arxiv_2306_02111.depolarizingChannel_eq_convex`,
  `depolarizingChannel_fin1_eq_depolarizing1`: Pauli-twirl reduction and exact `n = 1` agreement.
* `Papers.arxiv_2306_02111.trace_depolarizingChannel`,
  `isDensityMatrix_depolarizingChannel`, `isDensityMatrix_depolarizingChannelWithRef`: CPTP
  density-matrix preservation for `0 ≤ p ≤ 1`.
* `Papers.arxiv_2306_02111.depolarizingChannel_zero`,
  `depolarizingChannel_completely_depolarizing`, `depolarizing1_one_ket_false_ne_maxMixed`,
  `literal_eq4_not_trace_preserving`: exact boundary analysis and Formalization Notes witnesses
  (`main.tex:369, 373`).
* `Papers.arxiv_2306_02111.depolarizingChannel_conj_unitary`, `evalNoisySlices_eq`,
  `noisyHiddenShift_successProb`: unitary covariance, closed-form multi-slice evolution, and exact
  noisy Hidden Shift recovery probability.
* `Papers.arxiv_2306_02111.noisySuccessProb_antitone_p`, `noisySuccessProb_strictAnti_d`,
  `tendsto_noisySuccessProb_atTop`, `noisySuccessProb_one_strictAnti_n`: analytical monotonicity
  and decay laws in noise `p`, depth `d`, and qubit count `n` (`main.tex:413–423`).
* `Papers.arxiv_2306_02111.isDensityMatrix_localDepolarizing`,
  `localDepolarizing_pureState_ket_diag`, `localDepolarizing_survival_strictAnti_n`,
  `localDepolarizing_survival_strictAnti_p`: wire-wise local depolarizing CPTP and `(1 - 2p/3)^n`
  survival decay.
-/

public section

namespace Papers.arxiv_2306_02111

open Cslib.Quantum Cslib.BitString Matrix Finset Filter
open scoped Kronecker Topology ComplexOrder

/-! ### Pauli Matrices (`main.tex:376–380`) -/

/-- Explicit matrix entries of the Pauli matrices `σ_X`, `σ_Y`, `σ_Z` matching `main.tex:376–380`,
reusing `Cslib.Quantum.pauliX`, `Cslib.Quantum.pauliY`, and `Cslib.Quantum.pauliZ`. -/
theorem pauli_entries :
    (pauliX false false = 0 ∧ pauliX false true = 1 ∧
      pauliX true false = 1 ∧ pauliX true true = 0) ∧
    (pauliY false false = 0 ∧ pauliY false true = -Complex.I ∧
      pauliY true false = Complex.I ∧ pauliY true true = 0) ∧
    (pauliZ false false = 1 ∧ pauliZ false true = 0 ∧
      pauliZ true false = 0 ∧ pauliZ true true = -1) := by
  simp [pauliX_apply, pauliY_apply, pauliZ_apply]

/-- All three non-identity Pauli matrices are Hermitian, involutive, and unitary. -/
theorem pauli_unitary_and_hermitian :
    (pauliX.IsHermitian ∧ pauliX * pauliX = 1 ∧ pauliX ∈ unitaryGroup Bool ℂ) ∧
    (pauliY.IsHermitian ∧ pauliY * pauliY = 1 ∧ pauliY ∈ unitaryGroup Bool ℂ) ∧
    (pauliZ.IsHermitian ∧ pauliZ * pauliZ = 1 ∧ pauliZ ∈ unitaryGroup Bool ℂ) :=
  ⟨⟨pauliX_isHermitian, pauliX_mul_self, pauliX_mem_unitaryGroup⟩,
    ⟨pauliY_isHermitian, pauliY_mul_self, pauliY_mem_unitaryGroup⟩,
    ⟨pauliZ_isHermitian, pauliZ_mul_self, pauliZ_mem_unitaryGroup⟩⟩

/-! ### Single-Qubit and General `n`-Qubit Depolarizing Channels (`main.tex:368–382`) -/

/-- The single-qubit depolarizing channel (`main.tex:382`): applies `I` with probability `1 - p`
and each of `σ_X`, `σ_Y`, `σ_Z` with probability `p / 3`. -/
noncomputable def depolarizing1 (p : ℝ) (ρ : Matrix Bool Bool ℂ) : Matrix Bool Bool ℂ :=
  ((1 - p : ℝ) : ℂ) • ρ +
    ((p / 3 : ℝ) : ℂ) • (pauliX * ρ * pauliX + pauliY * ρ * pauliY + pauliZ * ρ * pauliZ)

/-- Closed-form expression for the sum of single-qubit Pauli conjugations:
`X ρ X + Y ρ Y + Z ρ Z = 2 (tr ρ) I - ρ`. -/
theorem sum_pauli1_conj (ρ : Matrix Bool Bool ℂ) :
    pauliX * ρ * pauliX + pauliY * ρ * pauliY + pauliZ * ρ * pauliZ =
      (2 * ρ.trace) • (1 : Matrix Bool Bool ℂ) - ρ := by
  ext a b
  cases a <;> cases b <;>
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply,
      Matrix.trace, Matrix.diag_apply, Matrix.one_apply, pauliX_apply, pauliY_apply,
      pauliZ_apply, Fintype.sum_bool, smul_eq_mul, Bool.not_true, Bool.not_false,
      Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, zero_mul, mul_zero, one_mul, mul_one,
      zero_add, add_zero, neg_mul, mul_neg, neg_neg] <;>
    · ring_nf
      simp only [Complex.I_sq]
      ring

/-- Convex / affine form of the single-qubit depolarizing channel:
`D_p(ρ) = (1 - 4p/3) ρ + (2p/3) (tr ρ) I`. -/
theorem depolarizing1_eq_convex (p : ℝ) (ρ : Matrix Bool Bool ℂ) :
    depolarizing1 p ρ =
      ((1 - 4 * p / 3 : ℝ) : ℂ) • ρ +
        ((2 * p / 3 : ℝ) : ℂ) • (ρ.trace • (1 : Matrix Bool Bool ℂ)) := by
  rw [depolarizing1, sum_pauli1_conj]
  ext a b
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  push_cast
  ring

/-- The depolarizing contraction factor `λ_n(p) = 1 - (4 ^ n / (4 ^ n - 1)) * p` on `n` qubits. -/
noncomputable def depolFactor (n : ℕ) (p : ℝ) : ℝ :=
  1 - ((4 : ℝ) ^ n / ((4 : ℝ) ^ n - 1)) * p

/-- The `n`-qubit depolarizing channel (`main.tex:368–370`, corrected to sum over all `4 ^ n - 1`
non-identity `n`-qubit Pauli strings `X^a Z^b`, `(a, b) ≠ (0, 0)`). -/
noncomputable def depolarizingChannel {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ℝ) (ρ : Matrix (ι → Bool) (ι → Bool) ℂ) : Matrix (ι → Bool) (ι → Bool) ℂ :=
  ((1 - p : ℝ) : ℂ) • ρ +
    ((p / ((4 : ℝ) ^ Fintype.card ι - 1) : ℝ) : ℂ) •
      ∑ q ∈ (Finset.univ : Finset ((ι → Bool) × (ι → Bool))).erase (0, 0),
        pauliString q.1 q.2 * ρ * (pauliString q.1 q.2)ᴴ

/-- Extension `D_p ⊗ id_κ` of the `n`-qubit depolarizing channel acting alongside a reference
system `κ`, witnessing complete positivity. -/
noncomputable def depolarizingChannelWithRef {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (p : ℝ)
    (ρ : Matrix ((ι → Bool) × κ) ((ι → Bool) × κ) ℂ) :
    Matrix ((ι → Bool) × κ) ((ι → Bool) × κ) ℂ :=
  ((1 - p : ℝ) : ℂ) • ρ +
    ((p / ((4 : ℝ) ^ Fintype.card ι - 1) : ℝ) : ℂ) •
      ∑ q ∈ (Finset.univ : Finset ((ι → Bool) × (ι → Bool))).erase (0, 0),
        (pauliString q.1 q.2 ⊗ₖ (1 : Matrix κ κ ℂ)) * ρ *
          (pauliString q.1 q.2 ⊗ₖ (1 : Matrix κ κ ℂ))ᴴ

private theorem four_pow_sub_one_pos {n : ℕ} (hn : 1 ≤ n) :
    (0 : ℝ) < (4 : ℝ) ^ n - 1 := by
  have h4 : (4 : ℝ) ^ 1 ≤ (4 : ℝ) ^ n :=
    pow_le_pow_right₀ (by norm_num) hn
  linarith

private theorem posSemidef_sum {α m : Type*} (s : Finset α)
    (f : α → Matrix m m ℂ) (hf : ∀ a ∈ s, (f a).PosSemidef) :
    (∑ a ∈ s, f a).PosSemidef := by
  classical
  refine Finset.induction_on s ?_ ?_ hf
  · intro _; simp [Matrix.PosSemidef.zero]
  · intro a s has ih h
    rw [Finset.sum_insert has]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

private theorem posSemidef_ofReal_smul {m : Type*} {r : ℝ} (hr : 0 ≤ r)
    {M : Matrix m m ℂ} (hM : M.PosSemidef) : (((r : ℝ) : ℂ) • M).PosSemidef := by
  have hcoe : ((r : ℝ) : ℂ) • M = r • M := by
    ext i j; simp [Complex.real_smul]
  rw [hcoe]
  exact hM.smul hr

private theorem pauliString_zero_zero {ι : Type*} [Fintype ι] [DecidableEq ι] :
    pauliString (0 : ι → Bool) (0 : ι → Bool) = 1 := by
  rw [pauliString, pauliXPow_zero, pauliZPow_zero, mul_one]

/-- **Pauli-twirl closed form** for the `n`-qubit depolarizing channel (`n ≥ 1`):
`D_p(ρ) = λ_n(p) ρ + ((1 - λ_n(p)) / 2^n) (tr ρ) I`. -/
theorem depolarizingChannel_eq_convex {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (p : ℝ) (ρ : Matrix (ι → Bool) (ι → Bool) ℂ) :
    depolarizingChannel p ρ =
      ((depolFactor (Fintype.card ι) p : ℝ) : ℂ) • ρ +
        (((1 - depolFactor (Fintype.card ι) p) / (2 : ℝ) ^ Fintype.card ι : ℝ) : ℂ) •
          (ρ.trace • (1 : Matrix (ι → Bool) (ι → Bool) ℂ)) := by
  have hsum_all :
      ∑ q : (ι → Bool) × (ι → Bool), pauliString q.1 q.2 * ρ * (pauliString q.1 q.2)ᴴ =
        (2 ^ Fintype.card ι * ρ.trace) • (1 : Matrix (ι → Bool) (ι → Bool) ℂ) := by
    rw [Fintype.sum_prod_type]
    exact sum_pauliTwirl ρ
  have herase :
      ∑ q ∈ (Finset.univ : Finset ((ι → Bool) × (ι → Bool))).erase (0, 0),
          pauliString q.1 q.2 * ρ * (pauliString q.1 q.2)ᴴ =
        (2 ^ Fintype.card ι * ρ.trace) • (1 : Matrix (ι → Bool) (ι → Bool) ℂ) - ρ := by
    have hadd := Finset.add_sum_erase Finset.univ
      (fun q : (ι → Bool) × (ι → Bool) => pauliString q.1 q.2 * ρ * (pauliString q.1 q.2)ᴴ)
      (Finset.mem_univ (0, 0))
    rw [hsum_all, pauliString_zero_zero, conjTranspose_one, one_mul, mul_one] at hadd
    exact eq_sub_of_add_eq' hadd
  have hpos : (0 : ℝ) < (4 : ℝ) ^ Fintype.card ι - 1 :=
    four_pow_sub_one_pos Fintype.card_pos
  have hne : ((4 : ℂ) ^ Fintype.card ι - 1) ≠ 0 := by exact_mod_cast hpos.ne'
  have h2ne : ((2 : ℂ) ^ Fintype.card ι) ≠ 0 := by
    exact_mod_cast (show (2 : ℝ) ^ Fintype.card ι ≠ 0 by positivity)
  have h4eq : ((4 : ℂ) ^ Fintype.card ι) = ((2 : ℂ) ^ Fintype.card ι) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  rw [depolarizingChannel, herase, depolFactor]
  ext y y'
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  push_cast
  field_simp [hne, h2ne]
  rw [h4eq]
  ring

/-- For `n = 1` (`ι = Fin 1`), `depolarizingChannel p` coincides entry-for-entry with
`depolarizing1 p` (`main.tex:369, 382`). -/
theorem depolarizingChannel_fin1_eq_depolarizing1 (p : ℝ) (ρ : Matrix Bool Bool ℂ) :
    depolarizingChannel p
        (ρ.submatrix (Equiv.funUnique (Fin 1) Bool) (Equiv.funUnique (Fin 1) Bool)) =
      (depolarizing1 p ρ).submatrix
        (Equiv.funUnique (Fin 1) Bool) (Equiv.funUnique (Fin 1) Bool) := by
  have htr :
      (ρ.submatrix (Equiv.funUnique (Fin 1) Bool) (Equiv.funUnique (Fin 1) Bool)).trace =
        ρ.trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply]
    exact (Equiv.funUnique (Fin 1) Bool).sum_comp (fun b => ρ b b)
  rw [depolarizingChannel_eq_convex, depolarizing1_eq_convex, htr, depolFactor]
  ext y y'
  simp only [Matrix.submatrix_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul, Fintype.card_fin, Equiv.apply_eq_iff_eq]
  push_cast
  ring

/-- The `n`-qubit depolarizing channel is trace-preserving for every `p : ℝ` (`n ≥ 1`). -/
theorem trace_depolarizingChannel {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (p : ℝ) (ρ : Matrix (ι → Bool) (ι → Bool) ℂ) :
    (depolarizingChannel p ρ).trace = ρ.trace := by
  rw [depolarizingChannel_eq_convex, trace_add, trace_smul, trace_smul, trace_smul, trace_one]
  have hcard : (Fintype.card (ι → Bool) : ℂ) = ((2 : ℂ) ^ Fintype.card ι) := by
    simp
  have h2ne : ((2 : ℂ) ^ Fintype.card ι) ≠ 0 := by
    exact_mod_cast (show (2 : ℝ) ^ Fintype.card ι ≠ 0 by positivity)
  rw [hcard]
  simp only [smul_eq_mul]
  push_cast
  field_simp [h2ne]
  ring

/-- For `0 ≤ p ≤ 1`, the `n`-qubit depolarizing channel preserves positive semidefiniteness. -/
theorem posSemidef_depolarizingChannel {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {ρ : Matrix (ι → Bool) (ι → Bool) ℂ} (hρ : ρ.PosSemidef) :
    (depolarizingChannel p ρ).PosSemidef := by
  rw [depolarizingChannel]
  have hpos : (0 : ℝ) < (4 : ℝ) ^ Fintype.card ι - 1 :=
    four_pow_sub_one_pos Fintype.card_pos
  refine (posSemidef_ofReal_smul (by linarith) hρ).add ?_
  refine posSemidef_ofReal_smul (div_nonneg hp0 hpos.le) ?_
  refine posSemidef_sum _ _ fun q _ => ?_
  exact hρ.mul_mul_conjTranspose_same (pauliString q.1 q.2)

/-- **Density-matrix preservation**: for `0 ≤ p ≤ 1` and `n ≥ 1`, `depolarizingChannel p` maps
density matrices to density matrices (`main.tex:368–370`). -/
theorem isDensityMatrix_depolarizingChannel {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {ρ : Matrix (ι → Bool) (ι → Bool) ℂ} (hρ : IsDensityMatrix ρ) :
    IsDensityMatrix (depolarizingChannel p ρ) :=
  ⟨posSemidef_depolarizingChannel hp0 hp1 hρ.posSemidef,
    (trace_depolarizingChannel p ρ).trans hρ.trace_eq_one⟩

/-- **Complete positivity with an arbitrary reference system `κ`**: for `0 ≤ p ≤ 1` and `n ≥ 1`,
`D_p ⊗ id_κ` preserves density matrices. -/
theorem isDensityMatrix_depolarizingChannelWithRef {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] [Fintype κ] [DecidableEq κ] {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {ρ : Matrix ((ι → Bool) × κ) ((ι → Bool) × κ) ℂ} (hρ : IsDensityMatrix ρ) :
    IsDensityMatrix (depolarizingChannelWithRef p ρ) := by
  have hpos : (0 : ℝ) < (4 : ℝ) ^ Fintype.card ι - 1 :=
    four_pow_sub_one_pos Fintype.card_pos
  have hpsd : (depolarizingChannelWithRef p ρ).PosSemidef := by
    rw [depolarizingChannelWithRef]
    refine (posSemidef_ofReal_smul (by linarith) hρ.posSemidef).add ?_
    refine posSemidef_ofReal_smul (div_nonneg hp0 hpos.le) ?_
    refine posSemidef_sum _ _ fun q _ => ?_
    exact hρ.posSemidef.mul_mul_conjTranspose_same (pauliString q.1 q.2 ⊗ₖ (1 : Matrix κ κ ℂ))
  have htr : (depolarizingChannelWithRef p ρ).trace = 1 := by
    have hsum_all :
        ∑ q : (ι → Bool) × (ι → Bool),
            (pauliString q.1 q.2 ⊗ₖ (1 : Matrix κ κ ℂ)) * ρ *
              (pauliString q.1 q.2 ⊗ₖ (1 : Matrix κ κ ℂ))ᴴ =
          ((2 : ℂ) ^ Fintype.card ι) •
            ((1 : Matrix (ι → Bool) (ι → Bool) ℂ) ⊗ₖ partialTraceLeft ρ) := by
      rw [Fintype.sum_prod_type]
      exact sum_pauliTwirl_kronecker_one ρ
    have herase :
        ∑ q ∈ (Finset.univ : Finset ((ι → Bool) × (ι → Bool))).erase (0, 0),
            (pauliString q.1 q.2 ⊗ₖ (1 : Matrix κ κ ℂ)) * ρ *
              (pauliString q.1 q.2 ⊗ₖ (1 : Matrix κ κ ℂ))ᴴ =
          ((2 : ℂ) ^ Fintype.card ι) •
            ((1 : Matrix (ι → Bool) (ι → Bool) ℂ) ⊗ₖ partialTraceLeft ρ) - ρ := by
      have hadd := Finset.add_sum_erase Finset.univ
        (fun q : (ι → Bool) × (ι → Bool) =>
          (pauliString q.1 q.2 ⊗ₖ (1 : Matrix κ κ ℂ)) * ρ *
            (pauliString q.1 q.2 ⊗ₖ (1 : Matrix κ κ ℂ))ᴴ)
        (Finset.mem_univ (0, 0))
      rw [hsum_all, pauliString_zero_zero, one_kronecker_one, conjTranspose_one, one_mul,
        mul_one] at hadd
      exact eq_sub_of_add_eq' hadd
    rw [depolarizingChannelWithRef, herase, trace_add, trace_smul, trace_smul, trace_sub,
      trace_smul, trace_kronecker, trace_one, trace_partialTraceLeft, hρ.trace_eq_one]
    have hcard : (Fintype.card (ι → Bool) : ℂ) = ((2 : ℂ) ^ Fintype.card ι) := by simp
    have hne : ((4 : ℂ) ^ Fintype.card ι - 1) ≠ 0 := by exact_mod_cast hpos.ne'
    have h4eq : ((4 : ℂ) ^ Fintype.card ι) = ((2 : ℂ) ^ Fintype.card ι) ^ 2 := by
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    rw [hcard]
    simp only [smul_eq_mul, mul_one]
    push_cast
    field_simp [hne]
    rw [h4eq]
    ring
  exact ⟨hpsd, htr⟩

/-! ### Boundary Behavior and Formalization Note Witnesses (`main.tex:369, 373`) -/

/-- At `p = 0`, the depolarizing channel is the identity (noise-free circuit, `main.tex:373`). -/
theorem depolarizingChannel_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : Matrix (ι → Bool) (ι → Bool) ℂ) :
    depolarizingChannel 0 ρ = ρ := by
  simp [depolarizingChannel]

/-- The maximally mixed state `2⁻ⁿ I` is a fixed point of `depolarizingChannel p` for all `p`. -/
theorem depolarizingChannel_maxMixed_fixed {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (p : ℝ) :
    depolarizingChannel p ((((2 : ℝ) ^ Fintype.card ι)⁻¹ : ℝ) • (1 : Matrix (ι → Bool) _ ℂ)) =
      (((2 : ℝ) ^ Fintype.card ι)⁻¹ : ℝ) • (1 : Matrix (ι → Bool) _ ℂ) := by
  have htr :
      (((((2 : ℝ) ^ Fintype.card ι)⁻¹ : ℝ) • (1 : Matrix (ι → Bool) _ ℂ)).trace) = 1 := by
    rw [trace_smul, trace_one]
    have hcard : (Fintype.card (ι → Bool) : ℂ) = ((2 : ℂ) ^ Fintype.card ι) := by simp
    have h2ne : ((2 : ℂ) ^ Fintype.card ι) ≠ 0 := by
      exact_mod_cast (show (2 : ℝ) ^ Fintype.card ι ≠ 0 by positivity)
    rw [hcard, Complex.real_smul]
    push_cast
    exact inv_mul_cancel₀ h2ne
  rw [depolarizingChannel_eq_convex, htr, one_smul]
  ext y y'
  simp only [Matrix.add_apply, Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
  push_cast
  ring

/-- **Completely depolarizing point**: at `p = (4^n - 1) / 4^n` (`3/4` for `n = 1`), every density
matrix is mapped to the maximally mixed state `2⁻ⁿ I` (`main.tex:373`). -/
theorem depolarizingChannel_completely_depolarizing {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {ρ : Matrix (ι → Bool) (ι → Bool) ℂ} (hρ : IsDensityMatrix ρ) :
    depolarizingChannel (((4 : ℝ) ^ Fintype.card ι - 1) / (4 : ℝ) ^ Fintype.card ι) ρ =
      ((((2 : ℝ) ^ Fintype.card ι)⁻¹ : ℝ) : ℂ) • (1 : Matrix (ι → Bool) (ι → Bool) ℂ) := by
  have hpos : (0 : ℝ) < (4 : ℝ) ^ Fintype.card ι - 1 :=
    four_pow_sub_one_pos Fintype.card_pos
  have h4pos : (0 : ℝ) < (4 : ℝ) ^ Fintype.card ι := by positivity
  have hfac :
      depolFactor (Fintype.card ι)
        (((4 : ℝ) ^ Fintype.card ι - 1) / (4 : ℝ) ^ Fintype.card ι) = 0 := by
    rw [depolFactor]
    field_simp [hpos.ne', h4pos.ne']
    ring
  rw [depolarizingChannel_eq_convex, hfac, hρ.trace_eq_one]
  simp [one_div]

/-- Formalization Note witness (`main.tex:373`): at `p = 1` (as opposed to `p = 3/4`), the
single-qubit depolarizing channel maps `|0⟩⟨0|` to `diag(1/3, 2/3) ≠ (1/2) I`, so the output
still depends on the input state. -/
theorem depolarizing1_one_ket_false_ne_maxMixed :
    depolarizing1 1 (pureState (ket false)) false false = (3⁻¹ : ℂ) ∧
    depolarizing1 1 (pureState (ket false)) true true = (2 / 3 : ℂ) ∧
    depolarizing1 1 (pureState (ket false)) ≠ (2⁻¹ : ℂ) • (1 : Matrix Bool Bool ℂ) := by
  have htr : (pureState (ket false)).trace = 1 :=
    (isDensityMatrix_pureState (norm_ket false)).trace_eq_one
  have hf : depolarizing1 1 (pureState (ket false)) false false = (3⁻¹ : ℂ) := by
    rw [depolarizing1_eq_convex, htr]
    simp only [Matrix.add_apply, Matrix.smul_apply, pureState_apply, ket_apply, Matrix.one_apply,
      ↓reduceIte, star_one, mul_one, smul_eq_mul]
    norm_num
  have ht : depolarizing1 1 (pureState (ket false)) true true = (2 / 3 : ℂ) := by
    rw [depolarizing1_eq_convex, htr]
    simp only [Matrix.add_apply, Matrix.smul_apply, pureState_apply, ket_apply, Matrix.one_apply,
      Bool.true_eq_false, ↓reduceIte, smul_eq_mul, mul_one]
    norm_num
  refine ⟨hf, ht, ?_⟩
  intro heq
  have h00 := congrArg (fun M : Matrix Bool Bool ℂ => M false false) heq
  rw [hf] at h00
  simp only [Matrix.smul_apply, Matrix.one_apply, ↓reduceIte, smul_eq_mul, mul_one] at h00
  norm_num at h00

/-- Formalization Note witness (`main.tex:369`): taking the literal single-term upper summation
limit `∑_{i=0}^{n-1}` at `n = 1` with denominator `4^1 - 1 = 3` fails trace preservation for every
`p ≠ 0`, confirming that the intended sum runs over all `4^n - 1` non-identity Pauli strings. -/
theorem literal_eq4_not_trace_preserving {p : ℝ} (hp : p ≠ 0)
    {ρ : Matrix Bool Bool ℂ} (hρ : IsDensityMatrix ρ) :
    (((1 - p : ℝ) : ℂ) • ρ + ((p / 3 : ℝ) : ℂ) • (pauliX * ρ * pauliX)).trace ≠ 1 := by
  have htrX : (pauliX * ρ * pauliX).trace = 1 := by
    rw [trace_mul_cycle, pauliX_mul_self, one_mul, hρ.trace_eq_one]
  rw [trace_add, trace_smul, trace_smul, hρ.trace_eq_one, htrX]
  simp only [smul_eq_mul, mul_one]
  intro h
  have hre := congrArg Complex.re h
  simp only [Complex.add_re, Complex.ofReal_re, Complex.one_re] at hre
  exact hp (by linarith)

/-! ### Unitary Covariance and Multi-Slice Noisy Circuit Evolution (`main.tex:384`) -/

/-- **Unitary covariance**: the `n`-qubit depolarizing channel commutes with every `n`-qubit
unitary gate `U`. -/
theorem depolarizingChannel_conj_unitary {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (p : ℝ) (U : unitaryGroup (ι → Bool) ℂ) (ρ : Matrix (ι → Bool) (ι → Bool) ℂ) :
    depolarizingChannel p ((U : Matrix _ _ ℂ) * ρ * (U : Matrix _ _ ℂ)ᴴ) =
      (U : Matrix _ _ ℂ) * depolarizingChannel p ρ * (U : Matrix _ _ ℂ)ᴴ := by
  have hUU : (U : Matrix (ι → Bool) (ι → Bool) ℂ) * (U : Matrix (ι → Bool) (ι → Bool) ℂ)ᴴ = 1 := by
    simpa only [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp U.2
  have hU'U : (U : Matrix (ι → Bool) (ι → Bool) ℂ)ᴴ * (U : Matrix (ι → Bool) (ι → Bool) ℂ) = 1 := by
    simpa only [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp U.2
  have htr : ((U : Matrix _ _ ℂ) * ρ * (U : Matrix _ _ ℂ)ᴴ).trace = ρ.trace := by
    rw [trace_mul_cycle, hU'U, one_mul]
  rw [depolarizingChannel_eq_convex, depolarizingChannel_eq_convex, htr,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one, hUU]

/-- Composition of two `n`-qubit depolarizing channels multiplies their contraction factors. -/
theorem depolarizingChannel_comp {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (p q : ℝ) {ρ : Matrix (ι → Bool) (ι → Bool) ℂ} (hρ : ρ.trace = 1) :
    depolarizingChannel p (depolarizingChannel q ρ) =
      ((depolFactor (Fintype.card ι) p * depolFactor (Fintype.card ι) q : ℝ) : ℂ) • ρ +
        (((1 - depolFactor (Fintype.card ι) p * depolFactor (Fintype.card ι) q) /
            (2 : ℝ) ^ Fintype.card ι : ℝ) : ℂ) •
          (1 : Matrix (ι → Bool) (ι → Bool) ℂ) := by
  have htrq : (depolarizingChannel q ρ).trace = 1 := (trace_depolarizingChannel q ρ).trans hρ
  rw [depolarizingChannel_eq_convex p (depolarizingChannel q ρ), htrq, one_smul,
    depolarizingChannel_eq_convex q ρ, hρ, one_smul]
  ext y y'
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  push_cast
  ring

/-- Product unitary `U_d ⋯ U_1` of a list of circuit time slices (applied head-first). -/
noncomputable def slicesUnitary {ι : Type*} [Fintype ι] [DecidableEq ι] :
    List (unitaryGroup (ι → Bool) ℂ) → unitaryGroup (ι → Bool) ℂ
  | [] => 1
  | U :: Us => slicesUnitary Us * U

/-- Time-sliced noisy circuit evolution (`main.tex:384`): applies each unitary slice `U_t`
followed immediately by `depolarizingChannel p`. -/
noncomputable def evalNoisySlices {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ℝ) :
    List (unitaryGroup (ι → Bool) ℂ) →
      Matrix (ι → Bool) (ι → Bool) ℂ → Matrix (ι → Bool) (ι → Bool) ℂ
  | [], ρ => ρ
  | U :: Us, ρ =>
      evalNoisySlices p Us (depolarizingChannel p ((U : Matrix _ _ ℂ) * ρ * (U : Matrix _ _ ℂ)ᴴ))

/-- Every noisy slice sequence preserves density matrices for `0 ≤ p ≤ 1` (`n ≥ 1`). -/
theorem isDensityMatrix_evalNoisySlices {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (slices : List (unitaryGroup (ι → Bool) ℂ))
    {ρ : Matrix (ι → Bool) (ι → Bool) ℂ} (hρ : IsDensityMatrix ρ) :
    IsDensityMatrix (evalNoisySlices p slices ρ) := by
  induction slices generalizing ρ with
  | nil => exact hρ
  | cons U Us ih =>
    exact ih (isDensityMatrix_depolarizingChannel hp0 hp1 (hρ.conj_unitary U.2))

/-- **Exact closed form for `d`-slice noisy circuit evolution** (`main.tex:384`):
interleaving `depolarizingChannel p` after each of `d` unitary slices yields a convex mixture of
the ideal final state `U_tot ρ U_totᴴ` with weight `λ_n(p)^d` and the maximally mixed state
`2⁻ⁿ I` with weight `1 - λ_n(p)^d`. -/
theorem evalNoisySlices_eq {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (p : ℝ) (slices : List (unitaryGroup (ι → Bool) ℂ))
    {ρ : Matrix (ι → Bool) (ι → Bool) ℂ} (hρ : ρ.trace = 1) :
    evalNoisySlices p slices ρ =
      ((depolFactor (Fintype.card ι) p ^ slices.length : ℝ) : ℂ) •
          ((slicesUnitary slices : Matrix _ _ ℂ) * ρ * (slicesUnitary slices : Matrix _ _ ℂ)ᴴ) +
        (((1 - depolFactor (Fintype.card ι) p ^ slices.length) /
            (2 : ℝ) ^ Fintype.card ι : ℝ) : ℂ) •
          (1 : Matrix (ι → Bool) (ι → Bool) ℂ) := by
  induction slices generalizing ρ with
  | nil =>
    simp [evalNoisySlices, slicesUnitary]
  | cons U Us ih =>
    have htrU : ((U : Matrix _ _ ℂ) * ρ * (U : Matrix _ _ ℂ)ᴴ).trace = 1 := by
      have hU'U :
          (U : Matrix (ι → Bool) (ι → Bool) ℂ)ᴴ * (U : Matrix (ι → Bool) (ι → Bool) ℂ) = 1 := by
        simpa only [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp U.2
      rw [trace_mul_cycle, hU'U, one_mul, hρ]
    have htrD : (depolarizingChannel p ((U : Matrix _ _ ℂ) * ρ * (U : Matrix _ _ ℂ)ᴴ)).trace = 1 :=
      (trace_depolarizingChannel p _).trans htrU
    rw [evalNoisySlices, ih htrD, depolarizingChannel_eq_convex p _, htrU, one_smul]
    have hUsUs :
        (slicesUnitary Us : Matrix (ι → Bool) (ι → Bool) ℂ) *
            (slicesUnitary Us : Matrix (ι → Bool) (ι → Bool) ℂ)ᴴ = 1 := by
      simpa only [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp (slicesUnitary Us).2
    have hprod :
        ((slicesUnitary (U :: Us) : Matrix _ _ ℂ) * ρ * (slicesUnitary (U :: Us) : Matrix _ _ ℂ)ᴴ) =
          (slicesUnitary Us : Matrix _ _ ℂ) *
            ((U : Matrix _ _ ℂ) * ρ * (U : Matrix _ _ ℂ)ᴴ) *
            (slicesUnitary Us : Matrix _ _ ℂ)ᴴ := by
      simp only [slicesUnitary, Submonoid.coe_mul, conjTranspose_mul, Matrix.mul_assoc]
    rw [hprod, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.smul_mul, mul_one, hUsUs, List.length_cons, pow_succ]
    ext y y'
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast
    ring

/-! ### Exact Noisy Hidden Shift Accuracy and Analytical Decay Laws (`main.tex:413–423`) -/

/-- Exact recovery probability `2⁻ⁿ + (1 - 2⁻ⁿ) λ_n(p)^d` for an `n`-qubit, `d`-slice noisy
circuit that ideally prepares a target computational basis state. -/
noncomputable def noisySuccessProb (n : ℕ) (p : ℝ) (d : ℕ) : ℝ :=
  (2 : ℝ)⁻¹ ^ n + (1 - (2 : ℝ)⁻¹ ^ n) * depolFactor n p ^ d

/-- The 5-slice unitary decomposition of `hiddenShiftCircuit m s`:
`[H^{⊗ 2m}, O_f, H^{⊗ 2m}, O_g, H^{⊗ 2m}]` (`main.tex:351–360, 384`). -/
noncomputable def hiddenShiftSlices (m : ℕ) (s : Fin (2 * m) → Bool) :
    List (unitaryGroup (Fin (2 * m) → Bool) ℂ) :=
  [(hadamardLayer (2 * m)).matrix,
    (shiftedOracleCircuit m s).matrix,
    (hadamardLayer (2 * m)).matrix,
    (innerProductOracleCircuit m).matrix,
    (hadamardLayer (2 * m)).matrix]

/-- The 5 slices compose to the exact unitary of `hiddenShiftCircuit m s`. -/
theorem slicesUnitary_hiddenShiftSlices (m : ℕ) (s : Fin (2 * m) → Bool) :
    slicesUnitary (hiddenShiftSlices m s) = (hiddenShiftCircuit m s).matrix := by
  simp only [hiddenShiftSlices, slicesUnitary, one_mul, hiddenShiftCircuit_matrix, mul_assoc]

private theorem pureState_unitaryEquiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : unitaryGroup ι ℂ) (ψ : EuclideanSpace ℂ ι) :
    pureState (unitaryEquiv U ψ) =
      (U : Matrix ι ι ℂ) * pureState ψ * (U : Matrix ι ι ℂ)ᴴ := by
  ext i j
  simp only [pureState_apply, unitaryEquiv_apply, Matrix.mul_apply, mulVec, dotProduct,
    conjTranspose_apply, star_sum, star_mul']
  rw [Finset.sum_mul]
  have hswap :
      ∑ k : ι, ∑ l : ι, (U : Matrix ι ι ℂ) i k * ψ.ofLp k *
          (star ((U : Matrix ι ι ℂ) j l) * star (ψ.ofLp l)) =
        ∑ l : ι, ∑ k : ι, (U : Matrix ι ι ℂ) i k * (ψ.ofLp k * star (ψ.ofLp l)) *
          star ((U : Matrix ι ι ℂ) j l) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => by ring
  calc
    ∑ k : ι, (U : Matrix ι ι ℂ) i k * ψ.ofLp k *
        ∑ l : ι, star ((U : Matrix ι ι ℂ) j l) * star (ψ.ofLp l)
      = ∑ k : ι, ∑ l : ι, (U : Matrix ι ι ℂ) i k * ψ.ofLp k *
          (star ((U : Matrix ι ι ℂ) j l) * star (ψ.ofLp l)) := by
        refine Finset.sum_congr rfl fun k _ => Finset.mul_sum _ _ _
    _ = ∑ l : ι, ∑ k : ι, (U : Matrix ι ι ℂ) i k * (ψ.ofLp k * star (ψ.ofLp l)) *
          star ((U : Matrix ι ι ℂ) j l) := hswap
    _ = ∑ l : ι, (∑ k : ι, (U : Matrix ι ι ℂ) i k * (ψ.ofLp k * star (ψ.ofLp l))) *
          star ((U : Matrix ι ι ℂ) j l) := by
        refine Finset.sum_congr rfl fun l _ => (Finset.sum_mul _ _ _).symm

/-- **Exact noisy Hidden Shift recovery probability** (`main.tex:384, 413–423`):
under global `2m`-qubit depolarizing noise `p` after each of the 5 slices of
`hiddenShiftCircuit m s` (`m ≥ 1`), the diagonal probability of measuring the hidden shift `s` is
exactly `noisySuccessProb (2 * m) p 5 = 2⁻²ᵐ + (1 - 2⁻²ᵐ) λ_{2m}(p)^5`. -/
theorem noisyHiddenShift_successProb {m : ℕ} (hm : 1 ≤ m) (s : Fin (2 * m) → Bool) (p : ℝ) :
    ((evalNoisySlices p (hiddenShiftSlices m s) (pureState (ket 0))) s s).re =
      noisySuccessProb (2 * m) p 5 := by
  have _ : Nonempty (Fin (2 * m)) := ⟨⟨0, by omega⟩⟩
  have htr0 : (pureState (ket (0 : Fin (2 * m) → Bool))).trace = 1 :=
    (isDensityMatrix_pureState (norm_ket 0)).trace_eq_one
  rw [evalNoisySlices_eq p (hiddenShiftSlices m s) htr0, slicesUnitary_hiddenShiftSlices,
    ← pureState_unitaryEquiv]
  have hrun : unitaryEquiv (hiddenShiftCircuit m s).matrix (ket 0) =
      (hiddenShiftCircuit m s).run 0 :=
    rfl
  rw [hrun, run_hiddenShiftCircuit m s]
  have hlen : (hiddenShiftSlices m s).length = 5 := rfl
  rw [hlen, Fintype.card_fin]
  simp only [Matrix.add_apply, Matrix.smul_apply, pureState_apply, ket_apply, Matrix.one_apply,
    ↓reduceIte, star_one, mul_one, smul_eq_mul, Complex.add_re, Complex.ofReal_re,
    noisySuccessProb, inv_pow]
  ring

/-- `depolFactor n p` lies in `[0, 1]` on the physical contraction range
`0 ≤ p ≤ (4^n - 1) / 4^n`. -/
theorem depolFactor_mem_Icc {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ ((4 : ℝ) ^ n - 1) / (4 : ℝ) ^ n) :
    0 ≤ depolFactor n p ∧ depolFactor n p ≤ 1 := by
  have hpos : (0 : ℝ) < (4 : ℝ) ^ n - 1 := four_pow_sub_one_pos hn
  have h4pos : (0 : ℝ) < (4 : ℝ) ^ n := by positivity
  rw [depolFactor]
  constructor
  · have hmul : ((4 : ℝ) ^ n / ((4 : ℝ) ^ n - 1)) * p ≤ 1 := by
      have h := mul_le_mul_of_nonneg_left hp1 (div_nonneg h4pos.le hpos.le)
      have hcancel :
          ((4 : ℝ) ^ n / ((4 : ℝ) ^ n - 1)) * (((4 : ℝ) ^ n - 1) / (4 : ℝ) ^ n) = 1 := by
        field_simp [hpos.ne', h4pos.ne']
      linarith
    linarith
  · have hnonneg : 0 ≤ ((4 : ℝ) ^ n / ((4 : ℝ) ^ n - 1)) * p :=
      mul_nonneg (div_nonneg h4pos.le hpos.le) hp0
    linarith

/-- **Noise monotonicity** (`main.tex:423`): for fixed qubit count `n ≥ 1` and depth `d`, higher
noise `p₁ ≤ p₂` within `[0, (4^n - 1) / 4^n]` yields lower or equal recovery probability (strictly
lower when `p₁ < p₂` and `1 ≤ d`). -/
theorem noisySuccessProb_antitone_p {n d : ℕ} (hn : 1 ≤ n) {p₁ p₂ : ℝ}
    (hp1 : 0 ≤ p₁) (hle : p₁ ≤ p₂) (hp2 : p₂ ≤ ((4 : ℝ) ^ n - 1) / (4 : ℝ) ^ n) :
    noisySuccessProb n p₂ d ≤ noisySuccessProb n p₁ d := by
  have hpos : (0 : ℝ) < (4 : ℝ) ^ n - 1 := four_pow_sub_one_pos hn
  have h4pos : (0 : ℝ) < (4 : ℝ) ^ n := by positivity
  have hfac2 : 0 ≤ depolFactor n p₂ := (depolFactor_mem_Icc hn (le_trans hp1 hle) hp2).1
  have hfac_le : depolFactor n p₂ ≤ depolFactor n p₁ := by
    rw [depolFactor, depolFactor]
    have := mul_le_mul_of_nonneg_left hle (div_nonneg h4pos.le hpos.le)
    linarith
  have hpow : depolFactor n p₂ ^ d ≤ depolFactor n p₁ ^ d :=
    pow_le_pow_left₀ hfac2 hfac_le d
  have hcoeff : 0 ≤ 1 - (2 : ℝ)⁻¹ ^ n := by
    have hinv : (2 : ℝ)⁻¹ ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  unfold noisySuccessProb
  linarith [mul_le_mul_of_nonneg_left hpow hcoeff]

/-- **Depth monotonicity**: for `0 ≤ p ≤ (4^n - 1) / 4^n`, adding noisy time slices never increases
recovery accuracy (`main.tex:384, 413`). -/
theorem noisySuccessProb_antitone_d {n d₁ d₂ : ℕ} (hn : 1 ≤ n) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ ((4 : ℝ) ^ n - 1) / (4 : ℝ) ^ n) (hd : d₁ ≤ d₂) :
    noisySuccessProb n p d₂ ≤ noisySuccessProb n p d₁ := by
  have hmem := depolFactor_mem_Icc hn hp0 hp1
  have hpow : depolFactor n p ^ d₂ ≤ depolFactor n p ^ d₁ :=
    pow_le_pow_of_le_one hmem.1 hmem.2 hd
  have hcoeff : 0 ≤ 1 - (2 : ℝ)⁻¹ ^ n := by
    have hinv : (2 : ℝ)⁻¹ ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  unfold noisySuccessProb
  linarith [mul_le_mul_of_nonneg_left hpow hcoeff]

/-- **Strict decay with circuit depth** (`main.tex:384, 413`): for strictly intermediate noise
`0 < p < (4^n - 1) / 4^n`, adding time slices strictly lowers recovery accuracy. -/
theorem noisySuccessProb_strictAnti_d {n d₁ d₂ : ℕ} (hn : 1 ≤ n) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < ((4 : ℝ) ^ n - 1) / (4 : ℝ) ^ n) (hd : d₁ < d₂) :
    noisySuccessProb n p d₂ < noisySuccessProb n p d₁ := by
  have hpos : (0 : ℝ) < (4 : ℝ) ^ n - 1 := four_pow_sub_one_pos hn
  have h4pos : (0 : ℝ) < (4 : ℝ) ^ n := by positivity
  have hfac0 : 0 < depolFactor n p := by
    rw [depolFactor]
    have hmul : ((4 : ℝ) ^ n / ((4 : ℝ) ^ n - 1)) * p < 1 := by
      have h := mul_lt_mul_of_pos_left hp1 (div_pos h4pos hpos)
      have hcancel :
          ((4 : ℝ) ^ n / ((4 : ℝ) ^ n - 1)) * (((4 : ℝ) ^ n - 1) / (4 : ℝ) ^ n) = 1 := by
        field_simp [hpos.ne', h4pos.ne']
      linarith
    linarith
  have hfac_lt : depolFactor n p < 1 := by
    rw [depolFactor]
    have hmul : 0 < ((4 : ℝ) ^ n / ((4 : ℝ) ^ n - 1)) * p :=
      mul_pos (div_pos h4pos hpos) hp0
    linarith
  have hpow : depolFactor n p ^ d₂ < depolFactor n p ^ d₁ :=
    pow_lt_pow_right_of_lt_one₀ hfac0 hfac_lt hd
  have hcoeff : 0 < 1 - (2 : ℝ)⁻¹ ^ n := by
    have hinv : (2 : ℝ)⁻¹ ^ n < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
    linarith
  unfold noisySuccessProb
  linarith [mul_lt_mul_of_pos_left hpow hcoeff]

/-- **Asymptotic noise floor** (`main.tex:423`): for `0 < p ≤ (4^n - 1) / 4^n`, as the number of
noisy time slices `d → ∞`, recovery accuracy converges to the uniform random-guess probability
`2⁻ⁿ`. -/
theorem tendsto_noisySuccessProb_atTop {n : ℕ} (hn : 1 ≤ n) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ ((4 : ℝ) ^ n - 1) / (4 : ℝ) ^ n) :
    Tendsto (fun d : ℕ => noisySuccessProb n p d) atTop (𝓝 ((2 : ℝ)⁻¹ ^ n)) := by
  have hpos : (0 : ℝ) < (4 : ℝ) ^ n - 1 := four_pow_sub_one_pos hn
  have h4pos : (0 : ℝ) < (4 : ℝ) ^ n := by positivity
  have hfac0 : 0 ≤ depolFactor n p := (depolFactor_mem_Icc hn hp0.le hp1).1
  have hfac_lt : depolFactor n p < 1 := by
    rw [depolFactor]
    have hmul : 0 < ((4 : ℝ) ^ n / ((4 : ℝ) ^ n - 1)) * p :=
      mul_pos (div_pos h4pos hpos) hp0
    linarith
  have hpow : Tendsto (fun d : ℕ => depolFactor n p ^ d) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hfac0 hfac_lt
  have hlim :
      Tendsto (fun d : ℕ => (2 : ℝ)⁻¹ ^ n + (1 - (2 : ℝ)⁻¹ ^ n) * depolFactor n p ^ d)
        atTop (𝓝 ((2 : ℝ)⁻¹ ^ n + (1 - (2 : ℝ)⁻¹ ^ n) * 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul hpow)
  simpa [noisySuccessProb] using hlim

/-- Single-slice exact simplification: `noisySuccessProb n p 1 = 1 - (2^n / (2^n + 1)) * p`. -/
theorem noisySuccessProb_one_eq {n : ℕ} (hn : 1 ≤ n) (p : ℝ) :
    noisySuccessProb n p 1 = 1 - ((2 : ℝ) ^ n / ((2 : ℝ) ^ n + 1)) * p := by
  have hpos : (0 : ℝ) < (4 : ℝ) ^ n - 1 := four_pow_sub_one_pos hn
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have h2p1 : (0 : ℝ) < (2 : ℝ) ^ n + 1 := by positivity
  have h4eq : (4 : ℝ) ^ n = ((2 : ℝ) ^ n) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [noisySuccessProb, depolFactor, pow_one, inv_pow]
  field_simp [hpos.ne', h2pos.ne', h2p1.ne']
  rw [h4eq]
  ring

/-- For any `p > 0`, single-slice global depolarizing accuracy is strictly decreasing in the
number of qubits `n` (`main.tex:413, 423`). -/
theorem noisySuccessProb_one_strictAnti_n {n₁ n₂ : ℕ} (hn1 : 1 ≤ n₁) (h : n₁ < n₂)
    {p : ℝ} (hp : 0 < p) :
    noisySuccessProb n₂ p 1 < noisySuccessProb n₁ p 1 := by
  rw [noisySuccessProb_one_eq hn1, noisySuccessProb_one_eq (le_trans hn1 h.le)]
  have hlt : (2 : ℝ) ^ n₁ < (2 : ℝ) ^ n₂ := pow_lt_pow_right₀ (by norm_num) h
  have h1 : (0 : ℝ) < (2 : ℝ) ^ n₁ + 1 := by positivity
  have h2 : (0 : ℝ) < (2 : ℝ) ^ n₂ + 1 := by positivity
  have hfrac : (2 : ℝ) ^ n₁ / ((2 : ℝ) ^ n₁ + 1) < (2 : ℝ) ^ n₂ / ((2 : ℝ) ^ n₂ + 1) := by
    rw [div_lt_div_iff₀ h1 h2]
    nlinarith
  nlinarith

/-! ### Wire-Wise Local Depolarizing Noise (`cirq.depolarize`, `main.tex:382–384, 413–423`) -/

/-- Single-qubit depolarizing noise applied to wire `i` of an `n`-qubit register, acting as the
identity on all other wires (`cirq.depolarize(p)` on wire `i`). -/
noncomputable def singleQubitDepolarizing {n : ℕ} (i : Fin n) (p : ℝ)
    (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  let e : Fin n → Bool := Pi.single i true
  ((1 - p : ℝ) : ℂ) • ρ +
    ((p / 3 : ℝ) : ℂ) •
      (pauliString e 0 * ρ * (pauliString e 0)ᴴ +
        pauliString e e * ρ * (pauliString e e)ᴴ +
        pauliString 0 e * ρ * (pauliString 0 e)ᴴ)

/-- Single-wire depolarizing noise preserves density matrices for `0 ≤ p ≤ 1`. -/
theorem isDensityMatrix_singleQubitDepolarizing {n : ℕ} (i : Fin n) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hρ : IsDensityMatrix ρ) :
    IsDensityMatrix (singleQubitDepolarizing i p ρ) := by
  let e : Fin n → Bool := Pi.single i true
  have hpsd : (singleQubitDepolarizing i p ρ).PosSemidef := by
    rw [singleQubitDepolarizing]
    refine (posSemidef_ofReal_smul (by linarith) hρ.posSemidef).add ?_
    refine posSemidef_ofReal_smul (by linarith) ?_
    exact ((hρ.posSemidef.mul_mul_conjTranspose_same (pauliString e 0)).add
      (hρ.posSemidef.mul_mul_conjTranspose_same (pauliString e e))).add
      (hρ.posSemidef.mul_mul_conjTranspose_same (pauliString 0 e))
  have htr : (singleQubitDepolarizing i p ρ).trace = 1 := by
    have htrU : ∀ a b : Fin n → Bool, (pauliString a b * ρ * (pauliString a b)ᴴ).trace = 1 := by
      intro a b
      exact (hρ.conj_unitary (pauliString_mem_unitaryGroup a b)).trace_eq_one
    rw [singleQubitDepolarizing, trace_add, trace_smul, trace_smul, trace_add, trace_add,
      hρ.trace_eq_one, htrU, htrU, htrU]
    simp only [smul_eq_mul, mul_one]
    push_cast
    ring
  exact ⟨hpsd, htr⟩

/-- Prefix applying independent single-qubit depolarizing noise `p` to wires `0, ..., k - 1`. -/
noncomputable def localDepolarizingPrefix (n : ℕ) (p : ℝ) :
    (k : ℕ) → k ≤ n →
      Matrix (Fin n → Bool) (Fin n → Bool) ℂ → Matrix (Fin n → Bool) (Fin n → Bool) ℂ
  | 0, _, ρ => ρ
  | k + 1, hk, ρ =>
      singleQubitDepolarizing ⟨k, hk⟩ p (localDepolarizingPrefix n p k (Nat.le_of_succ_le hk) ρ)

/-- Full wire-wise local depolarizing channel `D_p^{(1) ⊗ n}` applying `cirq.depolarize(p)`
independently to each of the `n` qubits (`main.tex:382–384`). -/
noncomputable def localDepolarizing (n : ℕ) (p : ℝ)
    (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  localDepolarizingPrefix n p n (le_refl n) ρ

/-- Wire-wise local depolarizing noise preserves density matrices for `0 ≤ p ≤ 1`. -/
theorem isDensityMatrix_localDepolarizing (n : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hρ : IsDensityMatrix ρ) :
    IsDensityMatrix (localDepolarizing n p ρ) := by
  have hpref : ∀ (k : ℕ) (hk : k ≤ n), IsDensityMatrix (localDepolarizingPrefix n p k hk ρ) := by
    intro k hk
    induction k with
    | zero => exact hρ
    | succ r ih =>
      exact isDensityMatrix_singleQubitDepolarizing ⟨r, hk⟩ hp0 hp1 (ih (Nat.le_of_succ_le hk))
  exact hpref n (le_refl n)

private theorem singleQubitDepolarizing_diagonal {n : ℕ} (i : Fin n) (p : ℝ)
    (d : (Fin n → Bool) → ℂ) :
    singleQubitDepolarizing i p (Matrix.diagonal d) =
      Matrix.diagonal (fun y =>
        ((1 - 2 * p / 3 : ℝ) : ℂ) * d y +
          ((2 * p / 3 : ℝ) : ℂ) * d (y + Pi.single i true)) := by
  ext y y'
  rw [singleQubitDepolarizing]
  simp only [Matrix.add_apply, Matrix.smul_apply, pauliString_mul_mul_conjTranspose_apply,
    Matrix.diagonal_apply, smul_eq_mul, add_zero, zero_dotProduct, Bool.zero_eq_false,
    signVal_false, Complex.ofReal_one, one_mul, mul_one]
  by_cases hy : y = y'
  · subst hy
    have hsq : ((signVal (Pi.single i true ⬝ᵥ (y + Pi.single i true)) : ℝ) : ℂ) *
        ((signVal (Pi.single i true ⬝ᵥ (y + Pi.single i true)) : ℝ) : ℂ) = 1 := by
      exact_mod_cast signVal_mul_self _
    have hsq' : ((signVal (Pi.single i true ⬝ᵥ y) : ℝ) : ℂ) *
        ((signVal (Pi.single i true ⬝ᵥ y) : ℝ) : ℂ) = 1 := by
      exact_mod_cast signVal_mul_self _
    simp only [↓reduceIte]
    have h1 :
        ((signVal (Pi.single i true ⬝ᵥ (y + Pi.single i true)) : ℝ) : ℂ) *
            d (y + Pi.single i true) *
            ((signVal (Pi.single i true ⬝ᵥ (y + Pi.single i true)) : ℝ) : ℂ) =
          d (y + Pi.single i true) := by
      calc
        _ = d (y + Pi.single i true) *
              (((signVal (Pi.single i true ⬝ᵥ (y + Pi.single i true)) : ℝ) : ℂ) *
                ((signVal (Pi.single i true ⬝ᵥ (y + Pi.single i true)) : ℝ) : ℂ)) := by ring
        _ = d (y + Pi.single i true) := by rw [hsq, mul_one]
    have h2 :
        ((signVal (Pi.single i true ⬝ᵥ y) : ℝ) : ℂ) * d y *
            ((signVal (Pi.single i true ⬝ᵥ y) : ℝ) : ℂ) = d y := by
      calc
        _ = d y * (((signVal (Pi.single i true ⬝ᵥ y) : ℝ) : ℂ) *
              ((signVal (Pi.single i true ⬝ᵥ y) : ℝ) : ℂ)) := by ring
        _ = d y := by rw [hsq', mul_one]
    rw [h1, h2]
    push_cast
    ring
  · have hy' : y + Pi.single i true ≠ y' + Pi.single i true := fun h =>
      hy (by simpa [Cslib.BitString.add_cancel_right] using
        congrArg (· + (Pi.single i true : Fin n → Bool)) h)
    simp [hy, hy']

private theorem localDepolarizingPrefix_pureState_ket (n : ℕ) (p : ℝ) (s : Fin n → Bool)
    (k : ℕ) (hk : k ≤ n) :
    localDepolarizingPrefix n p k hk (pureState (ket s)) =
      Matrix.diagonal (fun y =>
        if ∀ j : Fin n, k ≤ j.val → y j = s j then
          ∏ j : Fin k,
            if y ⟨j.val, by omega⟩ = s ⟨j.val, by omega⟩ then
              ((1 - 2 * p / 3 : ℝ) : ℂ)
            else ((2 * p / 3 : ℝ) : ℂ)
        else 0) := by
  induction k with
  | zero =>
    rw [localDepolarizingPrefix]
    ext y y'
    simp only [pureState_apply, ket_apply, Matrix.diagonal_apply, Finset.univ_eq_empty,
      Finset.prod_empty]
    by_cases hy : y = y'
    · subst hy
      have hiff : y = s ↔ ∀ j : Fin n, 0 ≤ j.val → y j = s j :=
        ⟨fun h j _ => congrFun h j, fun h => funext fun j => h j (Nat.zero_le _)⟩
      simp only [↓reduceIte, hiff]
      by_cases hs : ∀ j : Fin n, 0 ≤ j.val → y j = s j
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hs)]; simp
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hs)]; simp
    · simp only [hy, ↓reduceIte]
      by_cases h1 : y = s
      · subst h1; simp [Ne.symm hy]
      · simp [h1]
  | succ r ih =>
    rw [localDepolarizingPrefix, ih (Nat.le_of_succ_le hk), singleQubitDepolarizing_diagonal]
    congr 1
    funext y
    set idx : Fin n := ⟨r, hk⟩
    set e : Fin n → Bool := Pi.single idx true
    have hflip : ∀ j : Fin n, (y + e) j = if j = idx then !y j else y j := by
      intro j
      by_cases hj : j = idx
      · subst hj
        simp only [↓reduceIte]
        change (y idx ^^ e idx) = !y idx
        simp [e]
      · simp only [hj, ↓reduceIte]
        change (y j ^^ e j) = y j
        simp [e, Pi.single_eq_of_ne hj, Bool.zero_eq_false]
    have hcond0 :
        (∀ j : Fin n, r ≤ j.val → y j = s j) ↔
          (∀ j : Fin n, r + 1 ≤ j.val → y j = s j) ∧ y idx = s idx := by
      constructor
      · intro h; exact ⟨fun j hj => h j (by omega), h idx (le_refl r)⟩
      · rintro ⟨hgt, hidx⟩ j hj
        by_cases hji : j = idx
        · subst hji; exact hidx
        · have hne : j.val ≠ r := fun hv => hji (Fin.ext hv)
          exact hgt j (by omega)
    have hcond1 :
        (∀ j : Fin n, r ≤ j.val → (y + e) j = s j) ↔
          (∀ j : Fin n, r + 1 ≤ j.val → y j = s j) ∧ y idx ≠ s idx := by
      constructor
      · intro h
        refine ⟨fun j hj => ?_, ?_⟩
        · have hne : j ≠ idx := fun heq => by
            have := congrArg Fin.val heq; simp [idx] at this; omega
          simpa [hflip j, hne] using h j (by omega)
        · have hidx := h idx (le_refl r)
          simp only [hflip idx, ↓reduceIte] at hidx
          cases hyi : y idx <;> cases hsi : s idx <;> simp_all
      · rintro ⟨hgt, hneq⟩ j hj
        by_cases hji : j = idx
        · subst hji
          simp only [hflip idx, ↓reduceIte]
          cases hyi : y idx <;> cases hsi : s idx <;> simp_all
        · have hne : j.val ≠ r := fun hv => hji (Fin.ext hv)
          simpa [hflip j, hji] using hgt j (by omega)
    have hprod_flip :
        ∏ j : Fin r,
            (if (y + e) ⟨j.val, by omega⟩ = s ⟨j.val, by omega⟩ then
              ((1 - 2 * p / 3 : ℝ) : ℂ) else ((2 * p / 3 : ℝ) : ℂ)) =
          ∏ j : Fin r,
            (if y ⟨j.val, by omega⟩ = s ⟨j.val, by omega⟩ then
              ((1 - 2 * p / 3 : ℝ) : ℂ) else ((2 * p / 3 : ℝ) : ℂ)) := by
      refine Finset.prod_congr rfl fun j _ => ?_
      have hne : (⟨j.val, by omega⟩ : Fin n) ≠ idx := fun heq => by
        have := congrArg Fin.val heq; simp [idx] at this; omega
      rw [hflip ⟨j.val, by omega⟩, ite_eq_right_of_eq_false _ _ (eq_false hne)]
    change ((1 - 2 * p / 3 : ℝ) : ℂ) *
        (if ∀ j : Fin n, r ≤ j.val → y j = s j then _ else 0) +
      ((2 * p / 3 : ℝ) : ℂ) *
        (if ∀ j : Fin n, r ≤ j.val → (y + e) j = s j then _ else 0) = _
    simp only [hcond0, hcond1, hprod_flip]
    by_cases hgt : ∀ j : Fin n, r + 1 ≤ j.val → y j = s j
    · have hl : ((∀ j : Fin n, r + 1 ≤ j.val → y j = s j) ∧ y idx = s idx) ↔ y idx = s idx :=
        and_iff_right hgt
      have hr : ((∀ j : Fin n, r + 1 ≤ j.val → y j = s j) ∧ y idx ≠ s idx) ↔ y idx ≠ s idx :=
        and_iff_right hgt
      rw [ite_eq_left_of_eq_true _ _ (eq_true hgt), Fin.prod_univ_castSucc]
      simp only [hl, hr]
      by_cases hys : y idx = s idx
      · simp [hys, idx, mul_comm]
      · simp [hys, idx, mul_comm]
    · have hl : ¬((∀ j : Fin n, r + 1 ≤ j.val → y j = s j) ∧ y idx = s idx) := fun q => hgt q.1
      have hr : ¬((∀ j : Fin n, r + 1 ≤ j.val → y j = s j) ∧ y idx ≠ s idx) := fun q => hgt q.1
      rw [ite_eq_right_of_eq_false _ _ (eq_false hgt),
        ite_eq_right_of_eq_false _ _ (eq_false hl),
        ite_eq_right_of_eq_false _ _ (eq_false hr)]
      simp

/-- **Exact wire-wise survival probability** (`main.tex:382–384, 413–423`):
under independent single-qubit depolarizing noise `p` on all `n` qubits applied to a target basis
state `|s⟩⟨s|`, the probability of measuring `s` is exactly `(1 - 2p/3)^n`. -/
theorem localDepolarizing_pureState_ket_diag (n : ℕ) (p : ℝ) (s : Fin n → Bool) :
    ((localDepolarizing n p (pureState (ket s))) s s).re = (1 - 2 * p / 3) ^ n := by
  rw [localDepolarizing, localDepolarizingPrefix_pureState_ket n p s n (le_refl n)]
  simp only [Matrix.diagonal_apply, ↓reduceIte, imp_true_iff,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  norm_cast

/-- For positive noise `0 < p ≤ 1`, wire-wise survival probability `(1 - 2p/3)^n` strictly decreases
with the number of qubits `n` (`main.tex:413, 423`). -/
theorem localDepolarizing_survival_strictAnti_n {n₁ n₂ : ℕ} (h : n₁ < n₂)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    (1 - 2 * p / 3) ^ n₂ < (1 - 2 * p / 3) ^ n₁ :=
  pow_lt_pow_right_of_lt_one₀ (by linarith) (by linarith) h

/-- For `n ≥ 1`, wire-wise survival probability `(1 - 2p/3)^n` strictly decreases with noise level
`p₁ < p₂ ≤ 1` (`main.tex:423`). -/
theorem localDepolarizing_survival_strictAnti_p {n : ℕ} (hn : 1 ≤ n)
    {p₁ p₂ : ℝ} (hlt : p₁ < p₂) (hp2 : p₂ ≤ 1) :
    (1 - 2 * p₂ / 3) ^ n < (1 - 2 * p₁ / 3) ^ n :=
  pow_lt_pow_left₀ (by linarith) (by linarith) (by omega)

end Papers.arxiv_2306_02111
