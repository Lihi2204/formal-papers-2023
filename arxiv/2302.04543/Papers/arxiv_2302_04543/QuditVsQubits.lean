module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Denis Janković, Jean-Gabriel Hartmann,
   Mario Ruben, Paul-Antoine Hervieux, "Noisy Qudit vs Multiple Qubits : Conditions on Gate
   Efficiency for Enhancing Fidelity", arXiv:2302.04543 (v1), https://arxiv.org/abs/2302.04543,
   DOI: https://doi.org/10.1038/s41534-024-00829-6. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_04543.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Multi-Qudit and Multi-Qubit Average Gate Infidelity and Critical Coherence-Time Ratio

Formalization of Sections 2.3, 3.4, Table 1, and Appendix A.3 of `arXiv:2302.04543v1`
(Janković, Hartmann, Ruben, Hervieux, *Noisy Qudit vs Multiple Qubits : Conditions on Gate
Efficiency for Enhancing Fidelity*) inside `Papers.arxiv_2302_04543` under standard Lean axioms.

## Main declarations

* `trace_quditLocalOp`, `trace_quditLocalOp_conjTranspose_mul`,
  `trace_quditLocalOp_conjTranspose_mul_ne`: exact multipartite trace and orthogonality identities
  for subsystem-lifted local collapse operators `quditLocalOp`, specialized to
  `qubitDephasingOp` (`trace_qubitDephasingOp`, `trace_qubitDephasingOp_conjTranspose_mul_self`,
  `trace_qubitDephasingOp_conjTranspose_mul_ne`).
* `multiTiltedKrausOps`, `sum_conjTranspose_mul_multiKrausOps`,
  `krausChannel_multiTiltedKrausOps_eq`: multi-channel first-order Kraus family, `O((γ t)^2)`
  trace-preservation defect, and Lindblad operator-sum expansion.
* `one_sub_averageGateFidelity_multiTiltedKrausOps`,
  `hasDerivWithinAt_infidelity_multiTiltedKrausOps`,
  `hasDerivWithinAt_infidelity_multiTiltedKrausOps_qudits`,
  `hasDerivAt_infidelity_expMultiLindbladPropagator_zero_ham`,
  `hasDerivAt_infidelity_expMultiLindbladPropagator_zero_ham_qudits`: first-order average gate
  infidelity derivatives for both the Kraus approximation and the exact trace-preserving
  multi-channel Lindblad semigroup (`H = 0`), yielding `quditsInhomogAGISlope`.
* `quditsInhomogAGISlope_const`, `quditsHomogAGISlope_spinJz`, `quditsHomogAGISlope_qubits`,
  `quditsHomogAGISlope_one`: homogeneous, pure-dephasing, multi-qubit, and single-qudit
  specializations.
* `spinJzAGISlope_div_qubitsAGISlope`, `qudit_advantage_iff_criticalTauRatio`,
  `quditsHomogAGISlope_spinJz_div_qubitsAGISlope`, `qudits_advantage_iff_criticalTauRatio`,
  `qudit_advantage_scaling_conserved`, `criticalTauRatio_two`, `criticalTauRatio_four`,
  `criticalTauRatio_eight`, `criticalTauRatio_sixtyFour`, `criticalTauRatio_lt_sq_div_three_logb`:
  critical coherence-time efficiency ratio `(d^2 - 1) / (3 \log_2 d)`, multi-qudit scaling
  conservation, Table 1 exact values, and upper bounds.
-/

public section

noncomputable section

open MeasureTheory NormedSpace
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder

namespace Papers.arxiv_2302_04543

/-! ### 1. Multipartite subsystem-lift traces and site orthogonality -/

section MultipartiteTraces

theorem quditLocalOp_conjTranspose (N d : ℕ) (k : Fin N) (A : Matrix (Fin d) (Fin d) ℂ) :
    (quditLocalOp N d k A)ᴴ = quditLocalOp N d k Aᴴ := by
  rw [quditLocalOp_def, quditLocalOp_def, Matrix.subsystemLift_conjTranspose]

theorem quditLocalOp_mul (N d : ℕ) (k : Fin N) (A B : Matrix (Fin d) (Fin d) ℂ) :
    quditLocalOp N d k A * quditLocalOp N d k B = quditLocalOp N d k (A * B) := by
  rw [quditLocalOp_def, quditLocalOp_def, quditLocalOp_def, Matrix.subsystemLift_mul]

theorem qubitDephasingOp_eq_quditLocalOp (n : ℕ) (k : Fin n) :
    qubitDephasingOp n k = quditLocalOp n 2 k (spinJz 2) := by
  rw [qubitDephasingOp_def, quditLocalOp_def]

private lemma card_ne_fin (N : ℕ) (k : Fin N) :
    Fintype.card {j : Fin N // j ≠ k} = N - 1 := by
  have h := Fintype.card_subtype_compl (fun j : Fin N ↦ j = k)
  rw [Fintype.card_fin, Fintype.card_subtype_eq] at h
  exact h

/-- Trace of a single-site lifted operator `quditLocalOp N d k L`:
`\mathrm{Tr}(I^{\otimes k} \otimes L \otimes I^{\otimes (N - 1 - k)}) = d^{N - 1} \mathrm{Tr}(L)`.
-/
theorem trace_quditLocalOp (N d : ℕ) (k : Fin N) (L : Matrix (Fin d) (Fin d) ℂ) :
    (quditLocalOp N d k L).trace = (d : ℂ) ^ (N - 1) * L.trace := by
  rw [quditLocalOp_def, ← Matrix.trace_sitePerm k, Matrix.sitePerm_subsystemLift_self,
    Matrix.trace_kronecker, Matrix.trace_one, Fintype.card_fun, Fintype.card_fin, card_ne_fin]
  norm_cast

/-- Same-site trace inner product:
`\mathrm{Tr}((L_k(A))^\dagger L_k(B)) = d^{N - 1} \mathrm{Tr}(A^\dagger B)`. -/
theorem trace_quditLocalOp_conjTranspose_mul (N d : ℕ) (k : Fin N)
    (A B : Matrix (Fin d) (Fin d) ℂ) :
    ((quditLocalOp N d k A)ᴴ * quditLocalOp N d k B).trace =
      (d : ℂ) ^ (N - 1) * (Aᴴ * B).trace := by
  rw [quditLocalOp_conjTranspose, quditLocalOp_mul, trace_quditLocalOp]

private lemma trace_quditLocalOp_mul_ne (N d : ℕ) {j k : Fin N} (hjk : j ≠ k)
    (A B : Matrix (Fin d) (Fin d) ℂ) :
    (quditLocalOp N d j A * quditLocalOp N d k B).trace =
      (d : ℂ) ^ (N - 2) * A.trace * B.trace := by
  have htrace : (quditLocalOp N d j A * quditLocalOp N d k B).trace =
      ∑ σ : Fin N → Fin d, A (σ j) (σ j) * B (σ k) (σ k) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Finset.sum_eq_single σ]
    · simp [quditLocalOp_apply]
    · intro τ _ hτσ
      by_cases hj : ∀ m, m ≠ j → σ m = τ m
      · have hk : ¬ ∀ m, m ≠ k → τ m = σ m := fun hk ↦ hτσ <| funext fun m ↦
          if hm : m = j then hm.symm ▸ hk j hjk else (hj m hm).symm
        simp [quditLocalOp_apply, eq_false hk]
      · simp [quditLocalOp_apply, eq_false hj]
    · simp
  let f : Fin N → Fin d → ℂ := fun m x ↦
    if m = j then A x x else if m = k then B x x else 1
  have hprod : (∑ σ : Fin N → Fin d, A (σ j) (σ j) * B (σ k) (σ k)) =
      ∑ σ : Fin N → Fin d, ∏ m : Fin N, f m (σ m) := by
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
      ← Finset.mul_prod_erase (Finset.univ.erase j) _
        (Finset.mem_erase.mpr ⟨hjk.symm, Finset.mem_univ k⟩)]
    have hrest : (∏ m ∈ (Finset.univ.erase j).erase k, f m (σ m)) = 1 :=
      Finset.prod_eq_one fun m hm ↦ by
        have hmk : m ≠ k := Finset.ne_of_mem_erase hm
        have hmj : m ≠ j := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hm)
        simp [f, hmj, hmk]
    simp [f, hjk.symm, hrest]
  rw [htrace, hprod, ← Fintype.prod_sum]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase (Finset.univ.erase j) _
      (Finset.mem_erase.mpr ⟨hjk.symm, Finset.mem_univ k⟩)]
  have hsum_j : (∑ x : Fin d, f j x) = A.trace := by
    simp [f, Matrix.trace, Matrix.diag_apply]
  have hsum_k : (∑ x : Fin d, f k x) = B.trace := by
    simp [f, hjk.symm, Matrix.trace, Matrix.diag_apply]
  have hsum_rest : (∏ m ∈ (Finset.univ.erase j).erase k, ∑ x : Fin d, f m x) =
      (d : ℂ) ^ (N - 2) := by
    have hconst : ∀ m ∈ (Finset.univ.erase j).erase k, (∑ x : Fin d, f m x) = (d : ℂ) := by
      intro m hm
      have hmk : m ≠ k := Finset.ne_of_mem_erase hm
      have hmj : m ≠ j := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hm)
      simp [f, hmj, hmk]
    rw [Finset.prod_congr rfl hconst, Finset.prod_const]
    have hcard : ((Finset.univ.erase j).erase k).card = N - 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hjk.symm, Finset.mem_univ k⟩),
        Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin]
      omega
    rw [hcard]
  rw [hsum_j, hsum_k, hsum_rest]
  ring

/-- Distinct-site trace inner product: for `j ≠ k`,
`\mathrm{Tr}((L_j(A))^\dagger L_k(B)) = d^{N - 2} \mathrm{Tr}(A^\dagger)\,\mathrm{Tr}(B)`. -/
theorem trace_quditLocalOp_conjTranspose_mul_ne (N d : ℕ) {j k : Fin N} (hjk : j ≠ k)
    (A B : Matrix (Fin d) (Fin d) ℂ) :
    ((quditLocalOp N d j A)ᴴ * quditLocalOp N d k B).trace =
      (d : ℂ) ^ (N - 2) * Aᴴ.trace * B.trace := by
  rw [quditLocalOp_conjTranspose]
  exact trace_quditLocalOp_mul_ne N d hjk Aᴴ B

/-- Distinct-site orthogonality whenever either collapse operator is traceless. -/
theorem trace_quditLocalOp_conjTranspose_mul_ne_eq_zero (N d : ℕ) {j k : Fin N} (hjk : j ≠ k)
    {A B : Matrix (Fin d) (Fin d) ℂ} (hAB : A.trace = 0 ∨ B.trace = 0) :
    ((quditLocalOp N d j A)ᴴ * quditLocalOp N d k B).trace = 0 := by
  rw [trace_quditLocalOp_conjTranspose_mul_ne N d hjk A B]
  rcases hAB with hA | hB
  · rw [Matrix.trace_conjTranspose, hA, star_zero, mul_zero, zero_mul]
  · rw [hB, mul_zero]

private lemma sum_range_natCast_id (d : ℕ) :
    (∑ k ∈ Finset.range d, (k : ℂ)) = (d : ℂ) * ((d : ℂ) - 1) / 2 := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

private lemma sum_range_natCast_sq (d : ℕ) :
    (∑ k ∈ Finset.range d, (k : ℂ) ^ 2) =
      (d : ℂ) * ((d : ℂ) - 1) * (2 * (d : ℂ) - 1) / 6 := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

private lemma spinJz_trace (d : ℕ) : (spinJz d).trace = 0 := by
  simp only [spinJz_def, Matrix.trace_diagonal]
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ ((d : ℂ) - 1 - 2 * (k : ℂ)) / 2)]
  have hsplit : (∑ k ∈ Finset.range d, ((d : ℂ) - 1 - 2 * (k : ℂ)) / 2) =
      ((∑ _k ∈ Finset.range d, ((d : ℂ) - 1)) -
        2 * ∑ k ∈ Finset.range d, (k : ℂ)) / 2 := by
    rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hsplit, Finset.sum_const, Finset.card_range, nsmul_eq_mul, sum_range_natCast_id]
  ring

private lemma spinJz_sq_trace (d : ℕ) :
    (spinJz d * spinJz d).trace = (d : ℂ) * ((d : ℂ) ^ 2 - 1) / 12 := by
  rw [spinJz_def, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ (((d : ℂ) - 1 - 2 * (k : ℂ)) / 2) *
    (((d : ℂ) - 1 - 2 * (k : ℂ)) / 2))]
  have hexpand : ∀ k : ℕ,
      (((d : ℂ) - 1 - 2 * (k : ℂ)) / 2) * (((d : ℂ) - 1 - 2 * (k : ℂ)) / 2) =
        (((d : ℂ) - 1) ^ 2 - 4 * ((d : ℂ) - 1) * (k : ℂ) + 4 * (k : ℂ) ^ 2) / 4 :=
    fun k ↦ by ring
  simp_rw [hexpand]
  rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum, sum_range_natCast_id,
    sum_range_natCast_sq]
  ring

/-- For a single qubit (`d = 2`), `\mathrm{Tr}(S_z^2) = 1 / 2`. -/
theorem trace_spinJz_two_sq : (spinJz 2 * spinJz 2).trace = (1 / 2 : ℂ) := by
  rw [spinJz_sq_trace]
  norm_num

/-- Each qubit dephasing collapse operator `qubitDephasingOp n k` is traceless. -/
@[simp]
theorem trace_qubitDephasingOp (n : ℕ) (k : Fin n) :
    (qubitDephasingOp n k).trace = 0 := by
  rw [qubitDephasingOp_eq_quditLocalOp, trace_quditLocalOp, spinJz_trace, mul_zero]

/-- Same-site norm square of `qubitDephasingOp n k`:
`\mathrm{Tr}(L_k^\dagger L_k) = 2^n / 4`. -/
theorem trace_qubitDephasingOp_conjTranspose_mul_self (n : ℕ) (k : Fin n) :
    ((qubitDephasingOp n k)ᴴ * qubitDephasingOp n k).trace = (2 : ℂ) ^ n / 4 := by
  have hn : 1 ≤ n := k.pos
  rw [qubitDephasingOp_eq_quditLocalOp, trace_quditLocalOp_conjTranspose_mul,
    (isHermitian_spinJz 2).eq, trace_spinJz_two_sq]
  have hpow : (2 : ℂ) ^ n = (2 : ℂ) ^ (n - 1) * 2 := by
    conv_lhs => rw [show n = n - 1 + 1 by omega, pow_succ]
  rw [hpow]
  ring

/-- Distinct qubit dephasing collapse operators are Hilbert--Schmidt orthogonal. -/
theorem trace_qubitDephasingOp_conjTranspose_mul_ne (n : ℕ) {j k : Fin n} (hjk : j ≠ k) :
    ((qubitDephasingOp n j)ᴴ * qubitDephasingOp n k).trace = 0 := by
  rw [qubitDephasingOp_eq_quditLocalOp, qubitDephasingOp_eq_quditLocalOp]
  exact trace_quditLocalOp_conjTranspose_mul_ne_eq_zero n 2 hjk (Or.inl (spinJz_trace 2))

end MultipartiteTraces

/-! ### 2. Multi-channel Kraus maps and first-order AGI slopes -/

section MultiChannelAGI

/-- Target-unitary-tilted multi-channel first-order Kraus family `\tilde{E}_x = E_x U`. -/
def multiTiltedKrausOps {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι]
    (γ : ι → ℝ) (t : ℝ) (L : ι → Matrix α α ℂ) (U : Matrix.unitaryGroup α ℂ) :
    Option ι → Matrix α α ℂ :=
  fun x ↦ multiKrausOps γ t L x * (U : Matrix α α ℂ)

/-- Definitional expansion of `multiTiltedKrausOps`. -/
theorem multiTiltedKrausOps_def {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι]
    (γ : ι → ℝ) (t : ℝ) (L : ι → Matrix α α ℂ) (U : Matrix.unitaryGroup α ℂ) :
    multiTiltedKrausOps γ t L U = fun x ↦ multiKrausOps γ t L x * (U : Matrix α α ℂ) := by rfl

/-- Evaluation of `multiTiltedKrausOps`. -/
@[simp]
theorem multiTiltedKrausOps_apply {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι]
    (γ : ι → ℝ) (t : ℝ) (L : ι → Matrix α α ℂ) (U : Matrix.unitaryGroup α ℂ)
    (x : Option ι) :
    multiTiltedKrausOps γ t L U x = multiKrausOps γ t L x * (U : Matrix α α ℂ) := by rfl

private lemma isHermitian_sum_smul_conjTranspose_mul {α ι : Type*} [Fintype α] [Fintype ι]
    (γ : ι → ℝ) (L : ι → Matrix α α ℂ) :
    (∑ k : ι, (γ k : ℂ) • ((L k)ᴴ * L k)).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Complex.star_def, Complex.conj_ofReal]

/-- Trace-preservation defect of `multiKrausOps` is `O(t^2)` whenever `0 ≤ γ k * t`. -/
theorem sum_conjTranspose_mul_multiKrausOps {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι]
    {γ : ι → ℝ} {t : ℝ} (hγt : ∀ k, 0 ≤ γ k * t) (L : ι → Matrix α α ℂ) :
    (∑ x : Option ι, (multiKrausOps γ t L x)ᴴ * multiKrausOps γ t L x) =
      (1 : Matrix α α ℂ) +
        ((t / 2 : ℝ) ^ 2 : ℂ) • (∑ k : ι, (γ k : ℂ) • ((L k)ᴴ * L k)) ^ 2 := by
  let A : Matrix α α ℂ := ∑ k : ι, (γ k : ℂ) • ((L k)ᴴ * L k)
  have hA : A.IsHermitian := isHermitian_sum_smul_conjTranspose_mul γ L
  have hc_star : star ((t / 2 : ℝ) : ℂ) = ((t / 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal]
  have hnone_ct : (multiKrausOps γ t L none)ᴴ = (1 : Matrix α α ℂ) - ((t / 2 : ℝ) : ℂ) • A := by
    rw [multiKrausOps_none, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
      Matrix.conjTranspose_smul, hc_star, show (∑ k : ι, (γ k : ℂ) • ((L k)ᴴ * L k))ᴴ = A from
        hA.eq]
  have hnone : (multiKrausOps γ t L none)ᴴ * multiKrausOps γ t L none =
      (1 : Matrix α α ℂ) - (t : ℂ) • A + ((t / 2 : ℝ) ^ 2 : ℂ) • (A * A) := by
    rw [hnone_ct, multiKrausOps_none]
    change (1 - ((t / 2 : ℝ) : ℂ) • A) * (1 - ((t / 2 : ℝ) : ℂ) • A) = _
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.mul_smul, smul_sub, smul_smul]
    rw [show (t : ℂ) = ((t / 2 : ℝ) : ℂ) + ((t / 2 : ℝ) : ℂ) by push_cast; ring,
      show ((t / 2 : ℝ) ^ 2 : ℂ) = ((t / 2 : ℝ) : ℂ) * ((t / 2 : ℝ) : ℂ) by push_cast; ring]
    module
  have hsome : (∑ k : ι, (multiKrausOps γ t L (some k))ᴴ * multiKrausOps γ t L (some k)) =
      (t : ℂ) • A := by
    simp only [multiKrausOps_some, Matrix.conjTranspose_smul, Complex.star_def,
      Complex.conj_ofReal, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have hterm (k : ι) :
        ((Real.sqrt (γ k * t) : ℂ) * (Real.sqrt (γ k * t) : ℂ)) • ((L k)ᴴ * L k) =
          (t : ℂ) • ((γ k : ℂ) • ((L k)ᴴ * L k)) := by
      rw [← Complex.ofReal_mul, ← sq, Real.sq_sqrt (hγt k), Complex.ofReal_mul, smul_smul,
        mul_comm (γ k : ℂ) (t : ℂ)]
    simp_rw [hterm, ← Finset.smul_sum]
    rfl
  rw [Fintype.sum_option, hnone, hsome]
  simp only [A, sq]
  abel

/-- First-order multi-channel Kraus operator-sum expansion relative to `σ = U ρ₀ U^\dagger`. -/
theorem krausChannel_multiTiltedKrausOps_eq {α ι : Type*} [Fintype α] [DecidableEq α]
    [Fintype ι] {γ : ι → ℝ} {t : ℝ} (hγt : ∀ k, 0 ≤ γ k * t) (L : ι → Matrix α α ℂ)
    (U : Matrix.unitaryGroup α ℂ) (ρ₀ : Matrix α α ℂ) :
    Matrix.krausChannel (multiTiltedKrausOps γ t L U) ρ₀ =
      ((U : Matrix α α ℂ) * ρ₀ * (U : Matrix α α ℂ)ᴴ) +
        (t : ℂ) • ∑ k : ι, (γ k : ℂ) • dissipatorTerm (L k)
          ((U : Matrix α α ℂ) * ρ₀ * (U : Matrix α α ℂ)ᴴ) +
        ((t / 2 : ℝ) ^ 2 : ℂ) • ((∑ k : ι, (γ k : ℂ) • ((L k)ᴴ * L k)) *
          ((U : Matrix α α ℂ) * ρ₀ * (U : Matrix α α ℂ)ᴴ) *
            (∑ k : ι, (γ k : ℂ) • ((L k)ᴴ * L k))) := by
  let σ : Matrix α α ℂ := (U : Matrix α α ℂ) * ρ₀ * (U : Matrix α α ℂ)ᴴ
  let A : Matrix α α ℂ := ∑ k : ι, (γ k : ℂ) • ((L k)ᴴ * L k)
  have hA : A.IsHermitian := isHermitian_sum_smul_conjTranspose_mul γ L
  have hc_star : star ((t / 2 : ℝ) : ℂ) = ((t / 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal]
  have hterm (x : Option ι) :
      multiTiltedKrausOps γ t L U x * ρ₀ * (multiTiltedKrausOps γ t L U x)ᴴ =
        multiKrausOps γ t L x * σ * (multiKrausOps γ t L x)ᴴ := by
    simp only [multiTiltedKrausOps_apply, Matrix.conjTranspose_mul, Matrix.mul_assoc, σ]
  rw [Matrix.krausChannel_apply]
  simp_rw [hterm, Fintype.sum_option]
  have hnone_ct : (multiKrausOps γ t L none)ᴴ = (1 : Matrix α α ℂ) - ((t / 2 : ℝ) : ℂ) • A := by
    rw [multiKrausOps_none, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
      Matrix.conjTranspose_smul, hc_star, show (∑ k : ι, (γ k : ℂ) • ((L k)ᴴ * L k))ᴴ = A from
        hA.eq]
  have hnone : multiKrausOps γ t L none * σ * (multiKrausOps γ t L none)ᴴ =
      σ - ((t / 2 : ℝ) : ℂ) • (A * σ + σ * A) + ((t / 2 : ℝ) ^ 2 : ℂ) • (A * σ * A) := by
    rw [hnone_ct, multiKrausOps_none]
    change (1 - ((t / 2 : ℝ) : ℂ) • A) * σ * (1 - ((t / 2 : ℝ) : ℂ) • A) = _
    simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one,
      Matrix.smul_mul, Matrix.mul_smul, smul_sub, smul_smul, Matrix.mul_assoc]
    rw [show ((t / 2 : ℝ) ^ 2 : ℂ) = ((t / 2 : ℝ) : ℂ) * ((t / 2 : ℝ) : ℂ) by push_cast; ring]
    module
  have hsome :
      (∑ k : ι, multiKrausOps γ t L (some k) * σ * (multiKrausOps γ t L (some k))ᴴ) =
        (t : ℂ) • ∑ k : ι, (γ k : ℂ) • (L k * σ * (L k)ᴴ) := by
    simp only [multiKrausOps_some, Matrix.conjTranspose_smul, Complex.star_def,
      Complex.conj_ofReal, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have hsk (k : ι) :
        ((Real.sqrt (γ k * t) : ℂ) * (Real.sqrt (γ k * t) : ℂ)) • (L k * σ * (L k)ᴴ) =
          (t : ℂ) • ((γ k : ℂ) • (L k * σ * (L k)ᴴ)) := by
      rw [← Complex.ofReal_mul, ← sq, Real.sq_sqrt (hγt k), Complex.ofReal_mul, smul_smul,
        mul_comm (γ k : ℂ) (t : ℂ)]
    simp_rw [hsk, ← Finset.smul_sum]
  have hdiss : (t : ℂ) • ∑ k : ι, (γ k : ℂ) • dissipatorTerm (L k) σ =
      (t : ℂ) • ∑ k : ι, (γ k : ℂ) • (L k * σ * (L k)ᴴ) -
        ((t / 2 : ℝ) : ℂ) • (A * σ + σ * A) := by
    have hsum_diss :
        (∑ k : ι, (γ k : ℂ) • dissipatorTerm (L k) σ) =
          (∑ k : ι, (γ k : ℂ) • (L k * σ * (L k)ᴴ)) - (1 / 2 : ℂ) • (A * σ + σ * A) := by
      have hsub (k : ι) : (γ k : ℂ) • dissipatorTerm (L k) σ =
          (γ k : ℂ) • (L k * σ * (L k)ᴴ) -
            (1 / 2 : ℂ) • ((γ k : ℂ) • ((L k)ᴴ * L k) * σ +
              σ * ((γ k : ℂ) • ((L k)ᴴ * L k))) := by
        rw [dissipatorTerm_def, smul_sub, smul_comm (γ k : ℂ) (1 / 2 : ℂ)]
        congr 2
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_add]
      simp only [hsub, Finset.sum_sub_distrib, ← Finset.smul_sum, Finset.sum_add_distrib,
        ← Finset.sum_mul, ← Finset.mul_sum]
      rfl
    rw [hsum_diss, smul_sub, smul_smul,
      show (t : ℂ) * (1 / 2 : ℂ) = ((t / 2 : ℝ) : ℂ) by push_cast; ring]
  rw [hnone, hsome, hdiss]
  change _ = σ + _ + _
  abel

private lemma re_trace_isHermitian_eq {α : Type*} [Fintype α] {H : Matrix α α ℂ}
    (hH : H.IsHermitian) :
    (RCLike.re H.trace : ℂ) = H.trace := by
  have hstar : star H.trace = H.trace := by
    rw [← Matrix.trace_conjTranspose, hH.eq]
  apply Complex.ext
  · rfl
  · have him := congrArg Complex.im hstar
    simp only [Complex.star_def, Complex.conj_im] at him
    simpa using (by linarith : H.trace.im = 0).symm

/-- Exact closed-form infidelity of `multiTiltedKrausOps` for all `s ≥ 0`, `0 ≤ γ k`, `0 ≤ t`,
independent of the target unitary `U`. -/
theorem one_sub_averageGateFidelity_multiTiltedKrausOps {α ι : Type*} [Fintype α] [DecidableEq α]
    [Nonempty α] [Fintype ι] {γ : ι → ℝ} (hγ : ∀ k, 0 ≤ γ k) {t : ℝ} (ht : 0 ≤ t)
    {s : ℝ} (hs : 0 ≤ s) (L : ι → Matrix α α ℂ) (U : Matrix.unitaryGroup α ℂ) :
    1 - Matrix.averageGateFidelity
        (Matrix.krausChannel (multiTiltedKrausOps (fun k ↦ s * γ k) t L U)) U =
      s * (t * ∑ k : ι, γ k * quditAGISlope (L k)) -
        s ^ 2 * (((Fintype.card α : ℝ) * ((Fintype.card α : ℝ) + 1))⁻¹ *
          ((t / 2) ^ 2 *
            RCLike.re ((∑ k : ι, (γ k : ℂ) • ((L k)ᴴ * L k)) *
              (∑ k : ι, (γ k : ℂ) • ((L k)ᴴ * L k))).trace +
          (t / 2 * RCLike.re (∑ k : ι, (γ k : ℂ) • ((L k)ᴴ * L k)).trace) ^ 2)) := by
  let A : Matrix α α ℂ := ∑ k : ι, (γ k : ℂ) • ((L k)ᴴ * L k)
  let As : Matrix α α ℂ := ∑ k : ι, ((s * γ k : ℝ) : ℂ) • ((L k)ᴴ * L k)
  have hA : A.IsHermitian := isHermitian_sum_smul_conjTranspose_mul γ L
  have hAs_eq : As = (s : ℂ) • A := by
    simp only [As, A, Complex.ofReal_mul, ← smul_smul, ← Finset.smul_sum]
  have hγst : ∀ k, 0 ≤ s * γ k * t := fun k ↦ mul_nonneg (mul_nonneg hs (hγ k)) ht
  have hUU : (U : Matrix α α ℂ) * (U : Matrix α α ℂ)ᴴ = 1 := by
    rw [← Matrix.star_eq_conjTranspose, Unitary.mul_star_self_of_mem U.2]
  have htr1 :
      (Matrix.krausChannel (multiTiltedKrausOps (fun k ↦ s * γ k) t L U) 1).trace =
        (Fintype.card α : ℂ) + s ^ 2 * ((t / 2 : ℝ) ^ 2 : ℂ) * (A * A).trace := by
    rw [Matrix.krausChannel_apply, Matrix.trace_sum]
    have hterm (x : Option ι) :
        (multiTiltedKrausOps (fun k ↦ s * γ k) t L U x * 1 *
          (multiTiltedKrausOps (fun k ↦ s * γ k) t L U x)ᴴ).trace =
          ((multiKrausOps (fun k ↦ s * γ k) t L x)ᴴ *
            multiKrausOps (fun k ↦ s * γ k) t L x).trace := by
      simp only [multiTiltedKrausOps_apply, Matrix.mul_one, Matrix.conjTranspose_mul]
      rw [Matrix.mul_assoc (multiKrausOps (fun k ↦ s * γ k) t L x),
        ← Matrix.mul_assoc (U : Matrix α α ℂ), hUU, Matrix.one_mul, Matrix.trace_mul_comm]
    simp_rw [hterm, ← Matrix.trace_sum, sum_conjTranspose_mul_multiKrausOps hγst L]
    change ((1 : Matrix α α ℂ) + ((t / 2 : ℝ) ^ 2 : ℂ) • (As ^ 2)).trace = _
    rw [hAs_eq, smul_pow, sq A, Matrix.trace_add, Matrix.trace_one, Matrix.trace_smul, smul_eq_mul,
      Matrix.trace_smul, smul_eq_mul]
    push_cast
    ring
  have hre1 :
      RCLike.re (Matrix.krausChannel (multiTiltedKrausOps (fun k ↦ s * γ k) t L U) 1).trace =
        (Fintype.card α : ℝ) +
          s ^ 2 * ((t / 2) ^ 2 * RCLike.re (A * A).trace) := by
    rw [htr1]
    have hreAA : (RCLike.re (A * A).trace : ℂ) = (A * A).trace :=
      re_trace_isHermitian_eq (by rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, hA.eq])
    conv_lhs => rw [← hreAA]
    rw [RCLike.re_to_complex]
    simp only [← Complex.ofReal_pow, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
      ← Complex.ofReal_add, Complex.ofReal_re]
    ring
  have hproc :
      (Fintype.card α : ℝ) ^ 2 * Matrix.processFidelity
          (Matrix.krausChannel (multiTiltedKrausOps (fun k ↦ s * γ k) t L U)) U =
        ((Fintype.card α : ℝ) - s * (t / 2 * RCLike.re A.trace)) ^ 2 +
          s * t * ∑ k : ι, γ k * ‖(L k).trace‖ ^ 2 := by
    rw [Matrix.processFidelity_krausChannel]
    have hd2 : (Fintype.card α : ℝ) ^ 2 ≠ 0 :=
      pow_ne_zero 2 (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    rw [mul_inv_cancel_left₀ hd2]
    have htrU (x : Option ι) :
        ((U : Matrix α α ℂ)ᴴ * multiTiltedKrausOps (fun k ↦ s * γ k) t L U x).trace =
          (multiKrausOps (fun k ↦ s * γ k) t L x).trace := by
      rw [multiTiltedKrausOps_apply, Matrix.trace_mul_comm, Matrix.mul_assoc, hUU, Matrix.mul_one]
    simp_rw [htrU, Fintype.sum_option]
    have hnone_tr :
        (multiKrausOps (fun k ↦ s * γ k) t L none).trace =
          (((Fintype.card α : ℝ) - s * (t / 2 * RCLike.re A.trace) : ℝ) : ℂ) := by
      rw [multiKrausOps_none, Matrix.trace_sub, Matrix.trace_one, Matrix.trace_smul, smul_eq_mul]
      change (Fintype.card α : ℂ) - ((t / 2 : ℝ) : ℂ) * As.trace = _
      rw [hAs_eq, Matrix.trace_smul, smul_eq_mul]
      conv_lhs => rw [← re_trace_isHermitian_eq hA]
      simp only [RCLike.re_to_complex]
      push_cast
      ring
    have hnone_norm :
        ‖(multiKrausOps (fun k ↦ s * γ k) t L none).trace‖ ^ 2 =
          ((Fintype.card α : ℝ) - s * (t / 2 * RCLike.re A.trace)) ^ 2 := by
      rw [hnone_tr, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hsome_norm :
        (∑ k : ι, ‖(multiKrausOps (fun k ↦ s * γ k) t L (some k)).trace‖ ^ 2) =
          s * t * ∑ k : ι, γ k * ‖(L k).trace‖ ^ 2 := by
      simp only [multiKrausOps_some, Matrix.trace_smul, smul_eq_mul, norm_mul, mul_pow,
        Complex.norm_real, Real.norm_eq_abs, sq_abs]
      have hterm (k : ι) :
          (Real.sqrt (s * γ k * t)) ^ 2 * ‖(L k).trace‖ ^ 2 =
            s * t * (γ k * ‖(L k).trace‖ ^ 2) := by
        rw [Real.sq_sqrt (hγst k)]
        ring
      simp_rw [hterm, ← Finset.mul_sum]
    rw [hnone_norm, hsome_norm]
  have htrA : RCLike.re A.trace = ∑ k : ι, γ k * RCLike.re ((L k)ᴴ * L k).trace := by
    simp only [A, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, map_sum,
      RCLike.re_to_complex, Complex.re_ofReal_mul]
  have hd : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hdp1 : (Fintype.card α : ℝ) + 1 ≠ 0 := by positivity
  rw [Matrix.averageGateFidelity_eq_processFidelity, hre1, hproc, htrA]
  have hslope_sum :
      ∑ k : ι, γ k * quditAGISlope (L k) =
        ((Fintype.card α : ℝ) * ((Fintype.card α : ℝ) + 1))⁻¹ *
          ((Fintype.card α : ℝ) * ∑ k : ι, γ k * RCLike.re ((L k)ᴴ * L k).trace -
            ∑ k : ι, γ k * ‖(L k).trace‖ ^ 2) := by
    simp_rw [quditAGISlope_def]
    rw [mul_sub, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    field_simp [hd, hdp1]
  rw [hslope_sum]
  field_simp [hd, hdp1]
  ring

/-- General multi-channel Kraus first-order AGI derivative at `s = 0` (`Set.Ici 0`). -/
theorem hasDerivWithinAt_infidelity_multiTiltedKrausOps {α ι : Type*} [Fintype α] [DecidableEq α]
    [Nonempty α] [Fintype ι] {γ : ι → ℝ} (hγ : ∀ k, 0 ≤ γ k) {t : ℝ} (ht : 0 ≤ t)
    (L : ι → Matrix α α ℂ) (U : Matrix.unitaryGroup α ℂ) :
    HasDerivWithinAt
      (fun s : ℝ ↦ 1 - Matrix.averageGateFidelity
        (Matrix.krausChannel (multiTiltedKrausOps (fun k ↦ s * γ k) t L U)) U)
      (t * ∑ k : ι, γ k * quditAGISlope (L k)) (Set.Ici 0) 0 := by
  let A : Matrix α α ℂ := ∑ k : ι, (γ k : ℂ) • ((L k)ᴴ * L k)
  let c₁ : ℝ := t * ∑ k : ι, γ k * quditAGISlope (L k)
  let c₂ : ℝ := ((Fintype.card α : ℝ) * ((Fintype.card α : ℝ) + 1))⁻¹ *
    ((t / 2) ^ 2 * RCLike.re (A * A).trace + (t / 2 * RCLike.re A.trace) ^ 2)
  have hpoly : HasDerivAt (fun s : ℝ ↦ s * c₁ - s ^ 2 * c₂) c₁ 0 := by
    have h1 : HasDerivAt (fun s : ℝ ↦ s * c₁) (1 * c₁) 0 := (hasDerivAt_id 0).mul_const c₁
    have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 2 * c₂) (((2 : ℕ) * (0 : ℝ) ^ 1) * c₂) 0 :=
      (hasDerivAt_pow 2 (0 : ℝ)).mul_const c₂
    simpa using h1.fun_sub h2
  refine hpoly.hasDerivWithinAt.congr (fun s hs ↦ ?_) ?_
  · exact one_sub_averageGateFidelity_multiTiltedKrausOps hγ ht hs L U
  · exact one_sub_averageGateFidelity_multiTiltedKrausOps hγ ht le_rfl L U

/-- Exact single-site AGI slope of `quditLocalOp N d k L`:
`quditAGISlope (quditLocalOp N d k L) =`
`(d^{N - 1} / (d^N + 1)) (\mathrm{Re}\,\mathrm{Tr}(L^\dagger L) - d^{-1} |\mathrm{Tr}(L)|^2)`.
-/
theorem quditAGISlope_quditLocalOp {N d : ℕ} (hd : 1 ≤ d) (k : Fin N)
    (L : Matrix (Fin d) (Fin d) ℂ) :
    quditAGISlope (quditLocalOp N d k L) =
      ((d : ℝ) ^ (N - 1) / ((d : ℝ) ^ N + 1)) *
        (RCLike.re (Lᴴ * L).trace - (d : ℝ)⁻¹ * ‖L.trace‖ ^ 2) := by
  have hN : 1 ≤ N := k.pos
  have hcard : Fintype.card (Fin N → Fin d) = d ^ N := by simp
  have h1 : RCLike.re ((quditLocalOp N d k L)ᴴ * quditLocalOp N d k L).trace =
      (d : ℝ) ^ (N - 1) * RCLike.re (Lᴴ * L).trace := by
    rw [trace_quditLocalOp_conjTranspose_mul]
    rw [show (d : ℂ) ^ (N - 1) = (((d : ℝ) ^ (N - 1) : ℝ) : ℂ) by push_cast; rfl]
    rw [RCLike.re_to_complex, Complex.re_ofReal_mul, RCLike.re_to_complex]
  have h2 : ‖(quditLocalOp N d k L).trace‖ ^ 2 =
      ((d : ℝ) ^ (N - 1)) ^ 2 * ‖L.trace‖ ^ 2 := by
    rw [trace_quditLocalOp, norm_mul, mul_pow, norm_pow]
    simp
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpow_eq : (d : ℝ) ^ N = (d : ℝ) ^ (N - 1) * (d : ℝ) := by
    conv_lhs => rw [show N = N - 1 + 1 by omega, pow_succ]
  rw [quditAGISlope_def, hcard, h1, h2]
  push_cast
  rw [hpow_eq]
  have hdm1 : (d : ℝ) ^ (N - 1) ≠ 0 := pow_ne_zero _ hd_ne
  field_simp [hd_ne, hdm1]

/-- Sum of site slopes equals `quditsInhomogAGISlope N d γ L`. -/
theorem sum_quditAGISlope_quditLocalOp {N d : ℕ} (hd : 1 ≤ d) (γ : Fin N → ℝ)
    (L : Fin N → Matrix (Fin d) (Fin d) ℂ) :
    (∑ k : Fin N, γ k * quditAGISlope (quditLocalOp N d k (L k))) =
      quditsInhomogAGISlope N d γ L := by
  rw [quditsInhomogAGISlope_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [quditAGISlope_quditLocalOp hd k (L k)]
  ring

/-- Multi-qudit inhomogeneous Kraus first-order AGI derivative (`L397`, `eq:d^Ngene`). -/
theorem hasDerivWithinAt_infidelity_multiTiltedKrausOps_qudits {N d : ℕ} (hd : 1 ≤ d)
    {γ : Fin N → ℝ} (hγ : ∀ k, 0 ≤ γ k) {t : ℝ} (ht : 0 ≤ t)
    (L : Fin N → Matrix (Fin d) (Fin d) ℂ) (U : Matrix.unitaryGroup (Fin N → Fin d) ℂ) :
    HasDerivWithinAt
      (fun s : ℝ ↦ 1 - Matrix.averageGateFidelity
        (Matrix.krausChannel
          (multiTiltedKrausOps (fun k ↦ s * γ k) t (fun k ↦ quditLocalOp N d k (L k)) U)) U)
      (t * quditsInhomogAGISlope N d γ L) (Set.Ici 0) 0 := by
  have : Nonempty (Fin N → Fin d) := ⟨fun _ ↦ ⟨0, hd⟩⟩
  simpa only [sum_quditAGISlope_quditLocalOp hd γ L] using
    hasDerivWithinAt_infidelity_multiTiltedKrausOps hγ ht (fun k ↦ quditLocalOp N d k (L k)) U

private lemma mul_single_mul_apply {m : Type*} [Fintype m] [DecidableEq m]
    (A B : Matrix m m ℂ) (i j : m) :
    (A * Matrix.single i j (1 : ℂ) * B) i j = A i i * B j j := by
  have hL (y : m) : (A * Matrix.single i j (1 : ℂ)) i y = if j = y then A i i else 0 := by
    simp only [Matrix.mul_apply, Matrix.single_apply, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single i]
    · by_cases hjy : j = y <;> simp [hjy]
    · intro x _ hx; simp [hx.symm]
    · simp
  simp only [Matrix.mul_apply, hL, ite_mul, zero_mul]
  rw [Finset.sum_eq_single j]
  · simp
  · intro y _ hy; simp [Ne.symm hy]
  · simp

private lemma sum_sum_dissipatorTerm_single_apply {α : Type*} [Fintype α] [DecidableEq α]
    (L : Matrix α α ℂ) :
    (∑ i : α, ∑ j : α, dissipatorTerm L (Matrix.single i j (1 : ℂ)) i j) =
      (‖L.trace‖ ^ 2 : ℂ) - (Fintype.card α : ℂ) * (Lᴴ * L).trace := by
  have hterm (i j : α) :
      dissipatorTerm L (Matrix.single i j (1 : ℂ)) i j =
        L i i * star (L j j) -
          (1 / 2 : ℂ) * ((Lᴴ * L) i i + (Lᴴ * L) j j) := by
    simp only [dissipatorTerm_def, Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply,
      smul_eq_mul]
    rw [mul_single_mul_apply L Lᴴ i j, Matrix.conjTranspose_apply]
    have h1 : (Lᴴ * L * Matrix.single i j (1 : ℂ)) i j = (Lᴴ * L) i i := by
      have h := mul_single_mul_apply (Lᴴ * L) (1 : Matrix α α ℂ) i j
      simp only [Matrix.one_apply_eq, mul_one] at h
      exact h
    have h2 : (Matrix.single i j (1 : ℂ) * (Lᴴ * L)) i j = (Lᴴ * L) j j := by
      have h := mul_single_mul_apply (1 : Matrix α α ℂ) (Lᴴ * L) i j
      simp only [Matrix.one_apply_eq, one_mul] at h
      exact h
    rw [h1, h2]
  have h1 : (∑ i : α, ∑ j : α, L i i * star (L j j)) = (‖L.trace‖ ^ 2 : ℂ) := by
    have hmul : (∑ i : α, ∑ j : α, L i i * star (L j j)) = L.trace * star L.trace := by
      simp only [Matrix.trace, Matrix.diag_apply, star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
    rw [hmul, Complex.star_def, Complex.mul_conj']
  have h2 : (∑ _i : α, ∑ j : α, (Lᴴ * L) j j) = (Fintype.card α : ℂ) * (Lᴴ * L).trace := by
    rw [Finset.sum_comm]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum,
      Matrix.trace, Matrix.diag_apply]
  have h3 : (∑ i : α, ∑ _j : α, (Lᴴ * L) i i) = (Fintype.card α : ℂ) * (Lᴴ * L).trace := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum,
      Matrix.trace, Matrix.diag_apply]
  have hhalf :
      (∑ i : α, ∑ j : α, (1 / 2 : ℂ) * ((Lᴴ * L) i i + (Lᴴ * L) j j)) =
        (Fintype.card α : ℂ) * (Lᴴ * L).trace := by
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [h3, h2]
    ring
  simp_rw [hterm, Finset.sum_sub_distrib]
  rw [h1, hhalf]

private lemma hasDerivAt_expMultiLindbladPropagator_zero_ham_noise {α ι : Type*}
    [Fintype α] [DecidableEq α] [Fintype ι] (γ : ι → ℝ) (L : ι → Matrix α α ℂ)
    (t : ℝ) (ρ : Matrix α α ℂ) :
    HasDerivAt
      (fun s : ℝ ↦ expMultiLindbladPropagator 0 (fun k ↦ s * γ k) L t ρ)
      ((t • multiLindbladGenerator 0 γ L) ρ) 0 := by
  have hlin : ∀ s : ℝ,
      expMultiLindbladPropagator 0 (fun k ↦ s * γ k) L t ρ =
        expLinearMap (0 + s • (t • multiLindbladGenerator 0 γ L)) ρ := fun s ↦ by
    rw [expMultiLindbladPropagator_def, zero_add]
    congr 2
    ext1 X
    simp only [LinearMap.smul_apply, multiLindbladGenerator_apply, hamiltonianMap_zero,
      LinearMap.zero_apply, zero_add]
    have hsum : (∑ k : ι, ((s * γ k : ℝ) : ℂ) • dissipatorTerm (L k) X) =
        s • ∑ k : ι, (γ k : ℂ) • dissipatorTerm (L k) X := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ext i j
      simp [Complex.real_smul, mul_assoc]
    rw [hsum, smul_comm t s]
  have hd := hasDerivAt_expLinearMap_perturbation (0 : Matrix α α ℂ →ₗ[ℂ] Matrix α α ℂ)
    (t • multiLindbladGenerator 0 γ L) ρ
  have hint :
      (∫ u in (0 : ℝ)..1,
        expLinearMap ((1 - u) • (0 : Matrix α α ℂ →ₗ[ℂ] Matrix α α ℂ))
          ((t • multiLindbladGenerator 0 γ L)
            (expLinearMap (u • (0 : Matrix α α ℂ →ₗ[ℂ] Matrix α α ℂ)) ρ))) =
        (t • multiLindbladGenerator 0 γ L) ρ := by
    simp_rw [smul_zero, expLinearMap_zero, LinearMap.id_apply]
    rw [intervalIntegral.integral_const, sub_zero, one_smul]
  rw [hint] at hd
  exact hd.congr_of_eventuallyEq (Filter.Eventually.of_forall hlin)

/-- Exact trace-preserving multi-channel Lindblad semigroup (`H = 0`) AGI derivative at `s = 0`.
-/
theorem hasDerivAt_infidelity_expMultiLindbladPropagator_zero_ham {α ι : Type*}
    [Fintype α] [DecidableEq α] [Nonempty α] [Fintype ι] (γ : ι → ℝ)
    (L : ι → Matrix α α ℂ) (t : ℝ) :
    HasDerivAt
      (fun s : ℝ ↦ 1 - Matrix.averageGateFidelity
        (expMultiLindbladPropagator 0 (fun k ↦ s * γ k) L t) 1)
      (t * ∑ k : ι, γ k * quditAGISlope (L k)) 0 := by
  let hd_ne : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let hdp1_ne : (Fintype.card α : ℝ) + 1 ≠ 0 := by positivity
  let Φ : ℝ → (Matrix α α ℂ →ₗ[ℂ] Matrix α α ℂ) :=
    fun s ↦ expMultiLindbladPropagator 0 (fun k ↦ s * γ k) L t
  have heq_fun : ∀ s : ℝ,
      1 - Matrix.averageGateFidelity (Φ s) 1 =
        (Fintype.card α : ℝ) / ((Fintype.card α : ℝ) + 1) -
          ((Fintype.card α : ℝ) * ((Fintype.card α : ℝ) + 1))⁻¹ *
            ∑ i : α, ∑ j : α, Complex.re (Φ s (Matrix.single i j 1) i j) := by
    intro s
    have htp : Matrix.IsTracePreservingMap (Φ s) :=
      isTracePreservingMap_expMultiLindbladPropagator 0 (fun k ↦ s * γ k) L t
    have hhor := htp.horodecki_averageGateFidelity (1 : Matrix.unitaryGroup α ℂ)
    have hproc : Matrix.processFidelity (Φ s) 1 =
        ((Fintype.card α : ℝ) ^ 2)⁻¹ *
          ∑ i : α, ∑ j : α, Complex.re (Φ s (Matrix.single i j 1) i j) := by
      rw [Matrix.processFidelity_def]
      congr 1
      simp only [OneMemClass.coe_one, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one,
        RCLike.re_to_complex, Complex.re_sum]
    have h1 : 1 - Matrix.averageGateFidelity (Φ s) 1 =
        (Fintype.card α : ℝ) / ((Fintype.card α : ℝ) + 1) *
          (1 - Matrix.processFidelity (Φ s) 1) := by
      field_simp [hdp1_ne]
      linarith [hhor]
    rw [h1, hproc]
    field_simp [hd_ne, hdp1_ne]
  let entryReCLM (i j : α) : Matrix α α ℂ →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M ↦ Complex.re (M i j)
        map_add' := fun M N ↦ by simp
        map_smul' := fun c M ↦ by simp }
  have hentry (i j : α) :
      HasDerivAt (fun s : ℝ ↦ Complex.re (Φ s (Matrix.single i j 1) i j))
        (Complex.re (((t • multiLindbladGenerator 0 γ L) (Matrix.single i j 1)) i j)) 0 :=
    (entryReCLM i j).hasFDerivAt.comp_hasDerivAt 0
      (hasDerivAt_expMultiLindbladPropagator_zero_ham_noise γ L t (Matrix.single i j 1))
  have hsum :
      HasDerivAt (fun s : ℝ ↦ ∑ i : α, ∑ j : α, Complex.re (Φ s (Matrix.single i j 1) i j))
        (∑ i : α, ∑ j : α,
          Complex.re (((t • multiLindbladGenerator 0 γ L) (Matrix.single i j 1)) i j)) 0 :=
    HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦ hentry i j
  have hderiv_val :
      -((Fintype.card α : ℝ) * ((Fintype.card α : ℝ) + 1))⁻¹ *
          (∑ i : α, ∑ j : α,
            Complex.re (((t • multiLindbladGenerator 0 γ L) (Matrix.single i j 1)) i j)) =
        t * ∑ k : ι, γ k * quditAGISlope (L k) := by
    have hterm (i j : α) :
        Complex.re (((t • multiLindbladGenerator 0 γ L) (Matrix.single i j 1)) i j) =
          t * ∑ k : ι, γ k *
            Complex.re (dissipatorTerm (L k) (Matrix.single i j 1) i j) := by
      simp only [LinearMap.smul_apply, multiLindbladGenerator_apply, hamiltonianMap_zero,
        LinearMap.zero_apply, zero_add, Matrix.smul_apply, Matrix.sum_apply, Complex.real_smul,
        smul_eq_mul, Complex.re_ofReal_mul, Complex.re_sum]
    have hswap1 (i : α) :
        (∑ j : α, ∑ k : ι, γ k * Complex.re (dissipatorTerm (L k) (Matrix.single i j 1) i j)) =
          ∑ k : ι, γ k * ∑ j : α, Complex.re (dissipatorTerm (L k) (Matrix.single i j 1) i j) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.mul_sum]
    have hre_sum :
        (∑ i : α, ∑ j : α,
            Complex.re (((t • multiLindbladGenerator 0 γ L) (Matrix.single i j 1)) i j)) =
          t * ∑ k : ι, γ k *
            (‖(L k).trace‖ ^ 2 - (Fintype.card α : ℝ) * RCLike.re ((L k)ᴴ * L k).trace) := by
      simp_rw [hterm, ← Finset.mul_sum, hswap1]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Finset.mul_sum]
      congr 1
      have hre_k :
          (∑ i : α, ∑ j : α, Complex.re (dissipatorTerm (L k) (Matrix.single i j 1) i j)) =
            Complex.re (∑ i : α, ∑ j : α, dissipatorTerm (L k) (Matrix.single i j 1) i j) := by
        simp only [Complex.re_sum]
      rw [hre_k, sum_sum_dissipatorTerm_single_apply, Complex.sub_re, ← Complex.ofReal_pow,
        Complex.ofReal_re, ← Complex.ofReal_natCast, Complex.re_ofReal_mul, RCLike.re_to_complex]
    rw [hre_sum]
    have hslope_k (k : ι) :
        -((Fintype.card α : ℝ) * ((Fintype.card α : ℝ) + 1))⁻¹ *
            (γ k * (‖(L k).trace‖ ^ 2 - (Fintype.card α : ℝ) * RCLike.re ((L k)ᴴ * L k).trace)) =
          γ k * quditAGISlope (L k) := by
      rw [quditAGISlope_def]
      field_simp [hd_ne, hdp1_ne]
      ring
    rw [← mul_assoc, mul_comm (-((Fintype.card α : ℝ) * ((Fintype.card α : ℝ) + 1))⁻¹) t,
      mul_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ hslope_k k
  have hfull := (hsum.const_mul (-((Fintype.card α : ℝ) * ((Fintype.card α : ℝ) + 1))⁻¹)).const_add
    ((Fintype.card α : ℝ) / ((Fintype.card α : ℝ) + 1))
  rw [hderiv_val] at hfull
  refine hfull.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)
  change 1 - Matrix.averageGateFidelity (Φ s) 1 = _
  rw [heq_fun s]
  ring

/-- Exact trace-preserving multi-qudit Lindblad semigroup (`H = 0`) AGI derivative (`L397`). -/
theorem hasDerivAt_infidelity_expMultiLindbladPropagator_zero_ham_qudits {N d : ℕ} (hd : 1 ≤ d)
    (γ : Fin N → ℝ) (L : Fin N → Matrix (Fin d) (Fin d) ℂ) (t : ℝ) :
    HasDerivAt
      (fun s : ℝ ↦ 1 - Matrix.averageGateFidelity
        (expMultiLindbladPropagator 0 (fun k ↦ s * γ k) (fun k ↦ quditLocalOp N d k (L k)) t) 1)
      (t * quditsInhomogAGISlope N d γ L) 0 := by
  have : Nonempty (Fin N → Fin d) := ⟨fun _ ↦ ⟨0, hd⟩⟩
  simpa only [sum_quditAGISlope_quditLocalOp hd γ L] using
    hasDerivAt_infidelity_expMultiLindbladPropagator_zero_ham γ
      (fun k ↦ quditLocalOp N d k (L k)) t

/-- Appendix A.3 (`apdx:agiqubits`): trace of the no-jump Kraus operator `E₀` for `n` dephasing
qubits is `2^n - n (\gamma t / 8) 2^n`. -/
theorem trace_multiKrausOps_none_qubitDephasing (n : ℕ) (γ t : ℝ) :
    (multiKrausOps (fun _ : Fin n ↦ γ) t (qubitDephasingOp n) none).trace =
      (2 : ℂ) ^ n - ((n : ℂ) * ((γ * t / 8 : ℝ) : ℂ)) * (2 : ℂ) ^ n := by
  rw [multiKrausOps_none, Matrix.trace_sub, Matrix.trace_one, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin, Matrix.trace_smul, smul_eq_mul, Matrix.trace_sum]
  simp only [Matrix.trace_smul, smul_eq_mul, trace_qubitDephasingOp_conjTranspose_mul_self,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

/-- Appendix A.3 (`eq:TrE0qubits`): exact squared trace `|\mathrm{Tr}(E₀)|^2` for `n` dephasing
qubits. -/
theorem normSq_trace_multiKrausOps_none_qubitDephasing (n : ℕ) (γ t : ℝ) :
    ‖(multiKrausOps (fun _ : Fin n ↦ γ) t (qubitDephasingOp n) none).trace‖ ^ 2 =
      (2 : ℝ) ^ (2 * n) - (γ * t / 4) * (n : ℝ) * (2 : ℝ) ^ (2 * n) +
        ((n : ℝ) * (γ * t / 8) * (2 : ℝ) ^ n) ^ 2 := by
  rw [trace_multiKrausOps_none_qubitDephasing]
  have heq :
      (2 : ℂ) ^ n - ((n : ℂ) * ((γ * t / 8 : ℝ) : ℂ)) * (2 : ℂ) ^ n =
        (((2 : ℝ) ^ n - (n : ℝ) * (γ * t / 8) * (2 : ℝ) ^ n : ℝ) : ℂ) := by
    push_cast
    ring
  rw [heq, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    show (2 : ℝ) ^ (2 * n) = ((2 : ℝ) ^ n) ^ 2 by rw [mul_comm, pow_mul]]
  ring

/-- Homogeneous specialization `γ k = 1`, `L k = L` (`eq:d^Ngene`). -/
theorem quditsInhomogAGISlope_const (N d : ℕ) (L : Matrix (Fin d) (Fin d) ℂ) :
    quditsInhomogAGISlope N d (fun _ ↦ 1) (fun _ ↦ L) = quditsHomogAGISlope N d L := by
  rw [quditsInhomogAGISlope_def, quditsHomogAGISlope_def]
  simp only [one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Homogeneous pure-dephasing (`L = J_z`) multi-qudit AGI slope (`eq:d^N`). -/
theorem quditsHomogAGISlope_spinJz (N d : ℕ) :
    quditsHomogAGISlope N d (spinJz d) =
      (N : ℝ) * (d : ℝ) ^ N / ((d : ℝ) ^ N + 1) * (((d : ℝ) ^ 2 - 1) / 12) := by
  have htr : (spinJz d).trace = 0 := spinJz_trace d
  have hsq : RCLike.re ((spinJz d)ᴴ * spinJz d).trace =
      (d : ℝ) * ((d : ℝ) ^ 2 - 1) / 12 := by
    rw [(isHermitian_spinJz d).eq, spinJz_sq_trace]
    have heq : (d : ℂ) * ((d : ℂ) ^ 2 - 1) / 12 =
        (((d : ℝ) * ((d : ℝ) ^ 2 - 1) / 12 : ℝ) : ℂ) := by
      push_cast
      ring
    rw [heq, RCLike.re_to_complex, Complex.ofReal_re]
  rw [quditsHomogAGISlope_def, htr, norm_zero, sq, mul_zero, mul_zero, sub_zero, hsq]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · have hpow : (d : ℝ) ^ (N - 1) * (d : ℝ) = (d : ℝ) ^ N := by
      conv_rhs => rw [show N = N - 1 + 1 by omega, pow_succ]
    calc
      (N : ℝ) * ((d : ℝ) ^ (N - 1) / ((d : ℝ) ^ N + 1)) * ((d : ℝ) * ((d : ℝ) ^ 2 - 1) / 12)
        = (N : ℝ) * ((d : ℝ) ^ (N - 1) * (d : ℝ)) / ((d : ℝ) ^ N + 1) *
            (((d : ℝ) ^ 2 - 1) / 12) := by ring
      _ = (N : ℝ) * (d : ℝ) ^ N / ((d : ℝ) ^ N + 1) * (((d : ℝ) ^ 2 - 1) / 12) := by
            rw [hpow]

/-- Multi-qubit pure-dephasing specialization (`d = 2`) recovers `qubitsAGISlope n`
(`eq:avEqubits`). -/
theorem quditsHomogAGISlope_qubits (n : ℕ) :
    quditsHomogAGISlope n 2 (spinJz 2) = qubitsAGISlope n := by
  rw [quditsHomogAGISlope_spinJz, qubitsAGISlope_def]
  have hpos : (2 : ℝ) ^ n + 1 ≠ 0 := by positivity
  norm_num
  field_simp [hpos]

/-- Logarithmic Hilbert-space dimension form of `qubitsAGISlope n` (`eq:avEqubits`). -/
theorem qubitsAGISlope_eq_logb (n : ℕ) :
    qubitsAGISlope n = Real.logb 2 ((2 : ℝ) ^ n) * (2 : ℝ) ^ n / (4 * ((2 : ℝ) ^ n + 1)) := by
  have hlog : Real.logb 2 ((2 : ℝ) ^ n) = (n : ℝ) := by
    rw [← Real.rpow_natCast, Real.logb_rpow (by norm_num) (by norm_num)]
  rw [qubitsAGISlope_def, hlog]

/-- Single-qudit specialization (`N = 1`) recovers `quditAGISlope L` (`eq:avEquditsL`). -/
theorem quditsHomogAGISlope_one (d : ℕ) (L : Matrix (Fin d) (Fin d) ℂ) :
    quditsHomogAGISlope 1 d L = quditAGISlope L := by
  rw [quditsHomogAGISlope_def, quditAGISlope_def, Fintype.card_fin]
  simp

/-- Multi-qubit Kraus first-order AGI derivative (`eq:krausopqubits`, `eq:avEqubits`). -/
theorem hasDerivWithinAt_infidelity_multiTiltedKrausOps_qubits (n : ℕ) {γ t : ℝ}
    (hγ : 0 ≤ γ) (ht : 0 ≤ t) (U : Matrix.unitaryGroup (Fin n → Fin 2) ℂ) :
    HasDerivWithinAt
      (fun s : ℝ ↦ 1 - Matrix.averageGateFidelity
        (Matrix.krausChannel
          (multiTiltedKrausOps (fun _ : Fin n ↦ s * γ) t (qubitDephasingOp n) U)) U)
      (t * γ * qubitsAGISlope n) (Set.Ici 0) 0 := by
  have hqu := hasDerivWithinAt_infidelity_multiTiltedKrausOps_qudits (N := n) (d := 2)
    (by norm_num) (fun _ ↦ hγ) ht (fun _ ↦ spinJz 2) U
  have hslope : quditsInhomogAGISlope n 2 (fun _ ↦ γ) (fun _ ↦ spinJz 2) =
      γ * qubitsAGISlope n := by
    have heq : quditsInhomogAGISlope n 2 (fun _ ↦ γ) (fun _ ↦ spinJz 2) =
        γ * quditsInhomogAGISlope n 2 (fun _ ↦ 1) (fun _ ↦ spinJz 2) := by
      simp only [quditsInhomogAGISlope_def, one_mul, ← Finset.mul_sum]
      ring
    rw [heq, quditsInhomogAGISlope_const, quditsHomogAGISlope_qubits]
  rw [hslope, ← mul_assoc] at hqu
  have hfun : (fun k : Fin n ↦ quditLocalOp n 2 k (spinJz 2)) = qubitDephasingOp n :=
    funext fun k ↦ (qubitDephasingOp_eq_quditLocalOp n k).symm
  rwa [← hfun]

/-- Exact trace-preserving multi-qubit Lindblad semigroup (`H = 0`) AGI derivative (`eq:avEqubits`).
-/
theorem hasDerivAt_infidelity_expMultiLindbladPropagator_zero_ham_qubits (n : ℕ)
    (γ t : ℝ) :
    HasDerivAt
      (fun s : ℝ ↦ 1 - Matrix.averageGateFidelity
        (expMultiLindbladPropagator 0 (fun _ : Fin n ↦ s * γ) (qubitDephasingOp n) t) 1)
      (t * γ * qubitsAGISlope n) 0 := by
  have hqu := hasDerivAt_infidelity_expMultiLindbladPropagator_zero_ham_qudits (N := n) (d := 2)
    (by norm_num) (fun _ ↦ γ) (fun _ ↦ spinJz 2) t
  have hslope : quditsInhomogAGISlope n 2 (fun _ ↦ γ) (fun _ ↦ spinJz 2) =
      γ * qubitsAGISlope n := by
    have heq : quditsInhomogAGISlope n 2 (fun _ ↦ γ) (fun _ ↦ spinJz 2) =
        γ * quditsInhomogAGISlope n 2 (fun _ ↦ 1) (fun _ ↦ spinJz 2) := by
      simp only [quditsInhomogAGISlope_def, one_mul, ← Finset.mul_sum]
      ring
    rw [heq, quditsInhomogAGISlope_const, quditsHomogAGISlope_qubits]
  rw [hslope, ← mul_assoc] at hqu
  have hfun : (fun k : Fin n ↦ quditLocalOp n 2 k (spinJz 2)) = qubitDephasingOp n :=
    funext fun k ↦ (qubitDephasingOp_eq_quditLocalOp n k).symm
  rwa [← hfun]

end MultiChannelAGI

/-! ### 3. Critical coherence-time efficiency ratio, scaling conservation, and Table 1 -/

section CriticalTauRatio

/-- Exact formula `criticalTauRatio (2^n) = (4^n - 1) / (3 n)` (`eq:conditionT2`). -/
theorem criticalTauRatio_pow_two (n : ℕ) :
    criticalTauRatio (2 ^ n) = ((4 : ℝ) ^ n - 1) / (3 * (n : ℝ)) := by
  have hlog : Real.logb 2 ((2 ^ n : ℕ) : ℝ) = (n : ℝ) := by
    push_cast
    rw [← Real.rpow_natCast, Real.logb_rpow (by norm_num) (by norm_num)]
  have hnum : ((2 ^ n : ℕ) : ℝ) ^ 2 - 1 = (4 : ℝ) ^ n - 1 := by
    push_cast
    rw [← pow_mul, mul_comm n 2, pow_mul]
    norm_num
  rw [criticalTauRatio_def, hlog, hnum]

private lemma qubitsAGISlope_pos {n : ℕ} (hn : 1 ≤ n) : 0 < qubitsAGISlope n := by
  rw [qubitsAGISlope_def]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  positivity

/-- Ratio of single-qudit (`d = 2^n`) and `n`-qubit pure-dephasing AGI slopes equals
`criticalTauRatio (2^n)` (`eq:conditionT2`). -/
theorem spinJzAGISlope_div_qubitsAGISlope {n : ℕ} (hn : 1 ≤ n) :
    spinJzAGISlope (2 ^ n) / qubitsAGISlope n = criticalTauRatio (2 ^ n) := by
  rw [spinJzAGISlope_def, qubitsAGISlope_def, criticalTauRatio_pow_two n]
  push_cast
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2n_ne : (2 : ℝ) ^ n ≠ 0 := by positivity
  have h2np1_ne : (2 : ℝ) ^ n + 1 ≠ 0 := by positivity
  have h4n : (4 : ℝ) ^ n = ((2 : ℝ) ^ n) ^ 2 := by
    rw [← pow_mul, mul_comm n 2, pow_mul]
    norm_num
  rw [h4n]
  field_simp [hn_ne, h2n_ne, h2np1_ne]
  ring

/-- First-order AGI ratio in terms of dimensionless coherence figures of merit
`\tau = t / T_2` (`eq:ratioE`). -/
theorem spinJzAGISlope_mul_div_qubitsAGISlope_mul {n : ℕ} (hn : 1 ≤ n) {τ_d τ_b : ℝ}
    (hτd : 0 < τ_d) (hτb : 0 < τ_b) :
    (spinJzAGISlope (2 ^ n) * τ_d) / (qubitsAGISlope n * τ_b) =
      criticalTauRatio (2 ^ n) / (τ_b / τ_d) := by
  rw [← spinJzAGISlope_div_qubitsAGISlope hn]
  have hq : qubitsAGISlope n ≠ 0 := (qubitsAGISlope_pos hn).ne'
  field_simp [hτd.ne', hτb.ne', hq]

/-- Critical coherence-time advantage condition for a single qudit (`d = 2^n`) vs. `n` qubits
(`eq:conditionT2`). -/
theorem qudit_advantage_iff_criticalTauRatio {n : ℕ} (hn : 1 ≤ n) {τ_d τ_b : ℝ}
    (hτd : 0 < τ_d) (hτb : 0 < τ_b) :
    spinJzAGISlope (2 ^ n) * τ_d < qubitsAGISlope n * τ_b ↔
      criticalTauRatio (2 ^ n) < τ_b / τ_d := by
  have hden1 : 0 < qubitsAGISlope n * τ_b := mul_pos (qubitsAGISlope_pos hn) hτb
  have hden2 : 0 < τ_b / τ_d := div_pos hτb hτd
  rw [← div_lt_one hden1, spinJzAGISlope_mul_div_qubitsAGISlope_mul hn hτd hτb, div_lt_one hden2]

/-- Multi-qudit vs. multi-qubit AGI slope ratio under matched Hilbert-space dimension
`d^N = 2^n` is independent of `N` and equals `criticalTauRatio d` (`eq:conditionT2d^N`). -/
theorem quditsHomogAGISlope_spinJz_div_qubitsAGISlope {N d n : ℕ} (hN : 1 ≤ N) (hd : 2 ≤ d)
    (hn : 1 ≤ n) (hdim : d ^ N = 2 ^ n) :
    quditsHomogAGISlope N d (spinJz d) / qubitsAGISlope n = criticalTauRatio d := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hd1 : (1 : ℝ) < d := by exact_mod_cast hd
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogd_pos : 0 < Real.log (d : ℝ) := Real.log_pos hd1
  have hlogb_pos : 0 < Real.logb 2 (d : ℝ) := by
    rw [Real.logb]
    exact div_pos hlogd_pos hlog2_pos
  have hdimR : (d : ℝ) ^ N = (2 : ℝ) ^ n := by exact_mod_cast hdim
  have hNlog : (N : ℝ) * Real.logb 2 (d : ℝ) = (n : ℝ) := by
    have hlog_eq : Real.logb 2 ((d : ℝ) ^ N) = Real.logb 2 ((2 : ℝ) ^ n) := by rw [hdimR]
    rw [Real.logb, Real.log_pow, Real.logb, Real.log_pow] at hlog_eq
    have h2 : (Real.log 2) ≠ 0 := hlog2_pos.ne'
    calc
      (N : ℝ) * Real.logb 2 (d : ℝ) = ((N : ℝ) * Real.log (d : ℝ)) / Real.log 2 := by
        rw [Real.logb]
        ring
      _ = ((n : ℝ) * Real.log 2) / Real.log 2 := hlog_eq
      _ = (n : ℝ) := by field_simp [h2]
  rw [quditsHomogAGISlope_spinJz, hdimR, qubitsAGISlope_def, criticalTauRatio_def]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2n_ne : (2 : ℝ) ^ n ≠ 0 := by positivity
  have h2np1_ne : (2 : ℝ) ^ n + 1 ≠ 0 := by positivity
  have hlogb_ne : Real.logb 2 (d : ℝ) ≠ 0 := hlogb_pos.ne'
  rw [← hNlog]
  field_simp [hn_ne, h2n_ne, h2np1_ne, hlogb_ne]
  ring

/-- Multi-qudit advantage criterion (`d^N = 2^n`) via `criticalTauRatio d` (`eq:conditionT2d^N`).
-/
theorem qudits_advantage_iff_criticalTauRatio {N d n : ℕ} (hN : 1 ≤ N) (hd : 2 ≤ d) (hn : 1 ≤ n)
    (hdim : d ^ N = 2 ^ n) {τ_d τ_b : ℝ} (hτd : 0 < τ_d) (hτb : 0 < τ_b) :
    quditsHomogAGISlope N d (spinJz d) * τ_d < qubitsAGISlope n * τ_b ↔
      criticalTauRatio d < τ_b / τ_d := by
  have hq : 0 < qubitsAGISlope n := qubitsAGISlope_pos hn
  have hden1 : 0 < qubitsAGISlope n * τ_b := mul_pos hq hτb
  have hden2 : 0 < τ_b / τ_d := div_pos hτb hτd
  have hdiv :
      (quditsHomogAGISlope N d (spinJz d) * τ_d) / (qubitsAGISlope n * τ_b) =
        criticalTauRatio d / (τ_b / τ_d) := by
    rw [← quditsHomogAGISlope_spinJz_div_qubitsAGISlope hN hd hn hdim]
    field_simp [hτd.ne', hτb.ne', hq.ne']
  rw [← div_lt_one hden1, hdiv, div_lt_one hden2]

/-- Conservation of qudit advantage under system scaling (`L577`): if a single qudit outperforms
`\log_2 d` qubits and the `N`-qudit figure of merit scales no faster than the multi-qubit one,
`N` qudits outperform `N \log_2 d` qubits. -/
theorem qudit_advantage_scaling_conserved {d : ℕ} {τ_d1 τ_b1 τ_dN τ_bn : ℝ}
    (hτd1 : 0 < τ_d1) (hτb1 : 0 < τ_b1) (hτdN : 0 < τ_dN)
    (hadv : criticalTauRatio d < τ_b1 / τ_d1) (hscale : τ_dN / τ_d1 ≤ τ_bn / τ_b1) :
    criticalTauRatio d < τ_bn / τ_dN := by
  have hratio : τ_b1 / τ_d1 ≤ τ_bn / τ_dN := by
    rw [div_le_div_iff₀ hτd1 hτdN]
    have hmul : τ_dN / τ_d1 * (τ_d1 * τ_b1) ≤ τ_bn / τ_b1 * (τ_d1 * τ_b1) :=
      mul_le_mul_of_nonneg_right hscale (mul_pos hτd1 hτb1).le
    have hL : τ_dN / τ_d1 * (τ_d1 * τ_b1) = τ_b1 * τ_dN := by
      field_simp [hτd1.ne']
    have hR : τ_bn / τ_b1 * (τ_d1 * τ_b1) = τ_bn * τ_d1 := by
      field_simp [hτb1.ne']
    linarith [hL, hR]
  exact lt_of_lt_of_le hadv hratio

/-- Slope-level conservation of qudit advantage under scaling from `1` qudit (`d = 2^n`) to `N`
qudits vs. `N n` qubits (`L577`). -/
theorem qudit_advantage_scaling_conserved_slopes {N n : ℕ} (hN : 1 ≤ N) (hn : 1 ≤ n)
    {τ_d1 τ_b1 τ_dN τ_bn : ℝ} (hτd1 : 0 < τ_d1) (hτb1 : 0 < τ_b1) (hτdN : 0 < τ_dN)
    (hτbn : 0 < τ_bn)
    (hsingle : spinJzAGISlope (2 ^ n) * τ_d1 < qubitsAGISlope n * τ_b1)
    (hscale : τ_dN / τ_d1 ≤ τ_bn / τ_b1) :
    quditsHomogAGISlope N (2 ^ n) (spinJz (2 ^ n)) * τ_dN < qubitsAGISlope (N * n) * τ_bn := by
  have hadv1 : criticalTauRatio (2 ^ n) < τ_b1 / τ_d1 :=
    (qudit_advantage_iff_criticalTauRatio hn hτd1 hτb1).mp hsingle
  have hadvN : criticalTauRatio (2 ^ n) < τ_bn / τ_dN :=
    qudit_advantage_scaling_conserved hτd1 hτb1 hτdN hadv1 hscale
  have hd2 : 2 ≤ 2 ^ n := by
    have : 2 ^ 1 ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
    simpa using this
  have hNn : 1 ≤ N * n := Nat.mul_pos hN hn
  have hdim : (2 ^ n) ^ N = 2 ^ (N * n) := by
    rw [← pow_mul, mul_comm n N]
  exact (qudits_advantage_iff_criticalTauRatio hN hd2 hNn hdim hτdN hτbn).mpr hadvN

/-- Table 1 (`tab:specdvb`): critical ratio at `d = 2` (`n = 1`) is `1`. -/
theorem criticalTauRatio_two : criticalTauRatio 2 = 1 := by
  have h := criticalTauRatio_pow_two 1
  norm_num at h
  exact h

/-- Table 1 (`tab:specdvb`): critical ratio at `d = 4` (`n = 2`) is `5 / 2`. -/
theorem criticalTauRatio_four : criticalTauRatio 4 = 5 / 2 := by
  have h := criticalTauRatio_pow_two 2
  norm_num at h
  exact h

/-- Table 1 (`tab:specdvb`): critical ratio at `d = 8` (`n = 3`) is `7`. -/
theorem criticalTauRatio_eight : criticalTauRatio 8 = 7 := by
  have h := criticalTauRatio_pow_two 3
  norm_num at h
  exact h

/-- Table 1 (`tab:specdvb`): critical ratio at `d = 64` (`n = 6`) is `455 / 2` (`227.5`). -/
theorem criticalTauRatio_sixtyFour : criticalTauRatio 64 = 455 / 2 := by
  have h := criticalTauRatio_pow_two 6
  norm_num at h
  exact h

/-- Tight upper bound `(d^2 - 1) / (3 \log_2 d) < d^2 / (3 \log_2 d)` for `d ≥ 2` (`L366`). -/
theorem criticalTauRatio_lt_sq_div_three_logb {d : ℕ} (hd : 2 ≤ d) :
    criticalTauRatio d < (d : ℝ) ^ 2 / (3 * Real.logb 2 (d : ℝ)) := by
  have hd1 : (1 : ℝ) < d := by exact_mod_cast hd
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogd : 0 < Real.log (d : ℝ) := Real.log_pos hd1
  have hden : 0 < 3 * Real.logb 2 (d : ℝ) := by
    rw [Real.logb]
    positivity
  rw [criticalTauRatio_def]
  exact div_lt_div_of_pos_right (by linarith) hden

/-- Numerical separation at `d = 8`: the exact critical ratio `7` is strictly below `64 / 3`
(`L522`). -/
theorem criticalTauRatio_eight_lt : criticalTauRatio 8 < 64 / 3 := by
  rw [criticalTauRatio_eight]
  norm_num

end CriticalTauRatio

end Papers.arxiv_2302_04543
