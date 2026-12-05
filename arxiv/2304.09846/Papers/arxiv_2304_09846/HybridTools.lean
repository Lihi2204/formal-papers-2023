module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Bartusek, Dakshita Khurana, Giulio
   Malavolta, Alexander Poremba, Michael Walter, "Weakening Assumptions for Publicly-Verifiable
   Deletion", arXiv:2304.09846, https://arxiv.org/abs/2304.09846. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_09846.DSReverse
public import Cslib.Crypto.Negligible
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shared Hybrid-Argument and Trace-Norm Tools

This module collects the reusable negligiblity wrappers, reference-register slicing inequalities,
subnormalized gentle-measurement lemma, purification projection identities, input-relabeling laws,
and distinct-pair counting bounds shared across the OWF (`MainTheorem.lean`), PKE
(`PKEFromOWF.lean`), and OWSG (`OWSG.lean`) security proofs of `arXiv:2304.09846`.

## Main definitions

* `Papers.arxiv_2304_09846.sliceLeft`: extracts the `(b, ·)` diagonal block of a bipartite
  matrix on `Bool × α`.
* `Papers.arxiv_2304_09846.distinctPairs`: set of ordered distinct pairs `x₀ ≠ x₁` in `{0,1}^n`.
* `Papers.arxiv_2304_09846.pickBit`: deterministic selector `decide (y ≠ y₀)` for `y ∈ {y₀, y₁}`.

## Main results

* `Papers.arxiv_2304_09846.traceNorm_sliceLeft_le`: `‖sliceLeft b Δ‖₁ ≤ ‖Δ‖₁`.
* `Papers.arxiv_2304_09846.gentle_measurement_posSemidef`:
  `‖σ - P σ P‖₁ ≤ 2 √(Tr(σ) · Tr((1 - P) σ))` for any positive semidefinite `σ`.
* `Papers.arxiv_2304_09846.sliceLeft_hadamardProj_indep`: Hadamard collapse invariance used in
  `claim:hyb2` (`main.tex:916`).
* `Papers.arxiv_2304_09846.projComp_purifiedDeletionState` &
  `projHadamard_purifiedDeletionState`: exact computational and Hadamard projections of
  `purifiedDeletionState`.
* `Papers.arxiv_2304_09846.evalBranch_relabelIn` & `evalChannel_relabelIn`: exact relabeling
  semantics for `QCircuit.relabelIn`.
-/

public section

namespace Papers.arxiv_2304_09846

open Cslib Cslib.Crypto Cslib.Quantum Matrix Finset
open scoped MatrixOrder ComplexOrder Kronecker BigOperators NNReal

/-! ### Negligibility helpers on `ℝ` via `Real.toNNReal` -/

/-- Monotonicity of `Cslib.Crypto.Negligible` for real sequences lifted via `Real.toNNReal`. -/
theorem negligible_toNNReal_of_le {f g : ℕ → ℝ}
    (hg : Negligible fun k ↦ Real.toNNReal (g k)) (hle : ∀ k, f k ≤ g k) :
    Negligible fun k ↦ Real.toNNReal (f k) :=
  negligible_of_le hg fun k ↦ Real.toNNReal_le_toNNReal (hle k)

/-- Additivity of `Negligible` on nonnegative real-valued sequences. -/
theorem negligible_toNNReal_add {f g : ℕ → ℝ}
    (hf : Negligible fun k ↦ Real.toNNReal (f k))
    (hg : Negligible fun k ↦ Real.toNNReal (g k)) :
    Negligible fun k ↦ Real.toNNReal (f k + g k) :=
  negligible_of_le (hf.add hg) fun _ ↦ Real.toNNReal_add_le

/-- Constant nonnegative scalar multiple of a negligible real sequence is negligible. -/
theorem negligible_toNNReal_const_mul {f : ℕ → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hf : Negligible fun k ↦ Real.toNNReal (f k)) :
    Negligible fun k ↦ Real.toNNReal (c * f k) := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, c ≤ m := exists_nat_ge c
  refine negligible_of_le (hf.polynomiallyBounded_mul (PolynomiallyBounded.const m)) fun k ↦ ?_
  rw [Real.toNNReal_mul hc]
  exact mul_le_mul_of_nonneg_right
    (by rw [← NNReal.coe_le_coe, Real.coe_toNNReal c hc]; exact hm) zero_le

/-- Square root of a negligible real sequence is negligible (`Cslib.Crypto.Negligible.sqrt`). -/
theorem negligible_toNNReal_sqrt {f : ℕ → ℝ}
    (hf : Negligible fun k ↦ Real.toNNReal (f k)) :
    Negligible fun k ↦ Real.toNNReal (Real.sqrt (f k)) := by
  refine negligible_of_le hf.sqrt fun k ↦ ?_
  rw [← NNReal.coe_le_coe]
  have hsq : ((NNReal.sqrt (Real.toNNReal (f k)) : ℝ)) ^ 2 = (Real.toNNReal (f k) : ℝ) := by
    rw [← NNReal.coe_pow, NNReal.sq_sqrt]
  have hsqrt_coe : (NNReal.sqrt (Real.toNNReal (f k)) : ℝ) = Real.sqrt (Real.toNNReal (f k)) := by
    rw [← Real.sqrt_sq (NNReal.coe_nonneg _), hsq]
  rw [hsqrt_coe]
  by_cases h : 0 ≤ f k
  · rw [Real.coe_toNNReal _ (Real.sqrt_nonneg _), Real.coe_toNNReal _ h]
  · have hlt : f k ≤ 0 := le_of_not_ge h
    rw [Real.sqrt_eq_zero_of_nonpos hlt, Real.toNNReal_zero, NNReal.coe_zero]
    exact Real.sqrt_nonneg _

/-! ### Trace-norm, reference-slice, and subnormalized gentle-measurement tools -/

/-- For any square complex matrix `X`, `|Re(Tr X)| ≤ ‖X‖₁`. -/
theorem abs_re_trace_le_traceNorm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X : Matrix ι ι ℂ) : |X.trace.re| ≤ X.traceNorm := by
  rcases Matrix.traceNorm_eq_max_re_trace X with ⟨U, _, hUeq, hUmax⟩
  have h1 : (1 : Matrix ι ι ℂ) ∈ unitaryGroup ι ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]; simp
  have hm1 : (-1 : Matrix ι ι ℂ) ∈ unitaryGroup ι ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]; simp
  have hpos := hUmax 1 h1
  have hneg := hUmax (-1) hm1
  rw [hUeq, conjTranspose_one, Matrix.one_mul] at hpos
  rw [hUeq, conjTranspose_neg, conjTranspose_one, Matrix.neg_mul, Matrix.one_mul,
    Matrix.trace_neg, Complex.neg_re] at hneg
  exact abs_le.mpr ⟨by linarith, hpos⟩

/-- The `b`-diagonal block of a bipartite matrix on `Bool × α`:
`(sliceLeft b M) q₁ q₂ = M (b, q₁) (b, q₂)`. -/
def sliceLeft {α : Type*} (b : Bool) (M : Matrix (Bool × α) (Bool × α) ℂ) : Matrix α α ℂ :=
  fun q₁ q₂ ↦ M (b, q₁) (b, q₂)

@[simp] theorem sliceLeft_apply {α : Type*} (b : Bool) (M : Matrix (Bool × α) (Bool × α) ℂ)
    (q₁ q₂ : α) : sliceLeft b M q₁ q₂ = M (b, q₁) (b, q₂) := by rfl

theorem sliceLeft_add {α : Type*} (b : Bool) (A B : Matrix (Bool × α) (Bool × α) ℂ) :
    sliceLeft b (A + B) = sliceLeft b A + sliceLeft b B := by rfl

theorem sliceLeft_sub {α : Type*} (b : Bool) (A B : Matrix (Bool × α) (Bool × α) ℂ) :
    sliceLeft b (A - B) = sliceLeft b A - sliceLeft b B := by rfl

theorem sliceLeft_smul {α : Type*} (b : Bool) (c : ℂ) (M : Matrix (Bool × α) (Bool × α) ℂ) :
    sliceLeft b (c • M) = c • sliceLeft b M := by rfl

theorem sliceLeft_sum {α β : Type*} (b : Bool) (s : Finset β)
    (f : β → Matrix (Bool × α) (Bool × α) ℂ) :
    sliceLeft b (∑ x ∈ s, f x) = ∑ x ∈ s, sliceLeft b (f x) := by
  ext q₁ q₂; simp [sliceLeft]

theorem sliceLeft_posSemidef {α : Type*} (b : Bool)
    {M : Matrix (Bool × α) (Bool × α) ℂ} (hM : M.PosSemidef) :
    (sliceLeft b M).PosSemidef :=
  hM.submatrix fun q ↦ (b, q)

/-- `sliceLeft b` equals the partial trace after projecting the `Bool` qubit onto `|b⟩⟨b|`. -/
theorem sliceLeft_eq_partialTraceLeft {α : Type*} [Fintype α] [DecidableEq α] (b : Bool)
    (M : Matrix (Bool × α) (Bool × α) ℂ) :
    sliceLeft b M =
      partialTraceLeft
        ((pureState (ket b) ⊗ₖ (1 : Matrix α α ℂ)) * M *
          (pureState (ket b) ⊗ₖ (1 : Matrix α α ℂ))) := by
  ext q₁ q₂
  simp only [sliceLeft, partialTraceLeft_apply, Matrix.mul_apply, kroneckerMap_apply,
    pureState_apply, ket_apply, Matrix.one_apply, Fintype.sum_prod_type]
  rw [Fintype.sum_eq_single b (fun c hc ↦ by
    refine Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun y _ ↦ ?_
    simp [hc])]
  rw [Fintype.sum_eq_single b (fun c hc ↦ by
    refine Finset.sum_eq_zero fun y _ ↦ ?_
    simp [hc])]
  rw [Fintype.sum_eq_single q₂ (fun q hq ↦ by simp [hq])]
  rw [Fintype.sum_eq_single b (fun c hc ↦ by
    refine Finset.sum_eq_zero fun y _ ↦ ?_
    simp [hc])]
  rw [Fintype.sum_eq_single q₁ (fun q hq ↦ by simp [Ne.symm hq])]
  simp

/-- Contractivity of `sliceLeft b` in trace norm: `‖sliceLeft b Δ‖₁ ≤ ‖Δ‖₁`. -/
theorem traceNorm_sliceLeft_le {α : Type*} [Fintype α] [DecidableEq α] (b : Bool)
    (Δ : Matrix (Bool × α) (Bool × α) ℂ) :
    (sliceLeft b Δ).traceNorm ≤ Δ.traceNorm := by
  let P (c : Bool) : Matrix (Bool × α) (Bool × α) ℂ :=
    pureState (ket c) ⊗ₖ (1 : Matrix α α ℂ)
  have hP_herm (c : Bool) : (P c)ᴴ = P c :=
    ((IsProjector.pureState (norm_ket c)).kronecker IsProjector.one).isHermitian.eq
  have hP_sum : ∑ c : Bool, (P c)ᴴ * P c = 1 := by
    rw [Fintype.sum_bool]
    ext ⟨a₁, q₁⟩ ⟨a₂, q₂⟩
    simp only [hP_herm, P, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.add_apply,
      kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq]
    have hmul (c : Bool) : pureState (ket c) * pureState (ket c) = pureState (ket c) :=
      (IsProjector.pureState (norm_ket c)).mul_self
    rw [hmul false, hmul true]
    cases a₁ <;> cases a₂ <;> simp [pureState_apply, ket_apply]
  let M : Matrix (Bool × α) (Bool × α) ℂ := ∑ c : Bool, P c * Δ * (P c)ᴴ
  have hM_le : M.traceNorm ≤ Δ.traceNorm := traceNorm_kraus_le Finset.univ P hP_sum Δ
  have hM_entry (c₁ c₂ : Bool) (q₁ q₂ : α) :
      M (c₁, q₁) (c₂, q₂) = if c₁ = c₂ then Δ (c₁, q₁) (c₁, q₂) else 0 := by
    simp only [M, hP_herm, P, Matrix.sum_apply, Matrix.mul_apply, kroneckerMap_apply,
      pureState_apply, ket_apply, Matrix.one_apply, Fintype.sum_prod_type]
    rw [Fintype.sum_bool]
    cases c₁ <;> cases c₂ <;> simp
  rcases Matrix.traceNorm_eq_max_re_trace (sliceLeft b Δ) with ⟨U_b, hU_b, hUb_eq, _⟩
  rcases Matrix.traceNorm_eq_max_re_trace (sliceLeft (!b) Δ) with ⟨U_nb, hU_nb, hUnb_eq, _⟩
  rcases Matrix.traceNorm_eq_max_re_trace M with ⟨W, _, hWeq, hWmax⟩
  let V : Matrix (Bool × α) (Bool × α) ℂ := fun p₁ p₂ ↦
    if p₁.1 = p₂.1 then (if p₁.1 = b then U_b else U_nb) p₁.2 p₂.2 else 0
  have hV_mem : V ∈ unitaryGroup (Bool × α) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    ext ⟨a₁, q₁⟩ ⟨a₂, q₂⟩
    simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, conjTranspose_apply,
      Matrix.one_apply, Prod.mk.injEq, Fintype.sum_prod_type]
    by_cases ha : a₁ = a₂
    · subst ha
      rw [Fintype.sum_eq_single a₁ (fun c hc ↦
        Finset.sum_eq_zero fun q _ ↦ by simp [V, Ne.symm hc])]
      simp only [↓reduceIte, true_and, V]
      by_cases hab : a₁ = b
      · subst hab
        simp only [↓reduceIte]
        have hu : U_b * U_bᴴ = 1 := by
          simpa only [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff).mp hU_b
        simpa [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply] using
          congrFun (congrFun hu q₁) q₂
      · simp only [hab, ↓reduceIte]
        have hu : U_nb * U_nbᴴ = 1 := by
          simpa only [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff).mp hU_nb
        simpa [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply] using
          congrFun (congrFun hu q₁) q₂
    · simp only [ha, false_and, ↓reduceIte]
      refine Finset.sum_eq_zero fun c _ ↦ Finset.sum_eq_zero fun q _ ↦ ?_
      by_cases hc : a₁ = c
      · subst hc; simp [V, Ne.symm ha]
      · simp [V, hc]
  have hV_tr : (Vᴴ * M).trace.re = (sliceLeft b Δ).traceNorm + (sliceLeft (!b) Δ).traceNorm := by
    have htr :
        (Vᴴ * M).trace =
          (U_bᴴ * sliceLeft b Δ).trace + (U_nbᴴ * sliceLeft (!b) Δ).trace := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, conjTranspose_apply,
        Fintype.sum_prod_type]
      rw [Fintype.sum_bool]
      have hblk (c : Bool) :
          (∑ q₁ : α, ∑ c₂ : Bool, ∑ q₂ : α, star (V (c₂, q₂) (c, q₁)) * M (c₂, q₂) (c, q₁)) =
            ∑ q₁ : α, ∑ q₂ : α,
              star ((if c = b then U_b else U_nb) q₂ q₁) * sliceLeft c Δ q₂ q₁ := by
        refine Finset.sum_congr rfl fun q₁ _ ↦ ?_
        rw [Fintype.sum_eq_single c (fun c₂ hc₂ ↦
          Finset.sum_eq_zero fun q₂ _ ↦ by simp [V, hc₂])]
        refine Finset.sum_congr rfl fun q₂ _ ↦ ?_
        simp [V, hM_entry, sliceLeft]
      rw [hblk false, hblk true]
      cases b <;> simp [add_comm]
    rw [htr, Complex.add_re, hUb_eq, hUnb_eq]
  have hbound : (Vᴴ * M).trace.re ≤ M.traceNorm := by
    rw [← hWeq]; exact hWmax V hV_mem
  have hnn : 0 ≤ (sliceLeft (!b) Δ).traceNorm := Matrix.traceNorm_nonneg _
  linarith

/-- **Subnormalized Gentle Measurement** for an arbitrary positive semidefinite matrix `σ`
(not necessarily trace `1`): `‖σ - P σ P‖₁ ≤ 2 √(Tr(σ) · Tr((1 - P) σ))`. -/
theorem gentle_measurement_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {σ P : Matrix ι ι ℂ} (hσ : σ.PosSemidef) (hP : IsProjector P) :
    (σ - P * σ * P).traceNorm ≤ 2 * Real.sqrt (σ.trace.re * ((1 - P) * σ).trace.re) := by
  set t : ℝ := σ.trace.re
  have ht_nn : 0 ≤ t := (Complex.nonneg_iff.mp hσ.trace_nonneg).1
  by_cases ht0 : t = 0
  · have hσ0 : σ = 0 := by
      rw [← Matrix.traceNorm_eq_zero_iff, traceNorm_posSemidef hσ]
      exact ht0
    simp [hσ0, Matrix.traceNorm_zero]
  · let ρ : Matrix ι ι ℂ := ((t : ℂ)⁻¹) • σ
    have hρ_psd : ρ.PosSemidef := by
      have hinv : 0 ≤ (t⁻¹ : ℝ) := inv_nonneg.mpr ht_nn
      have hcast : ρ = (t⁻¹ : ℝ) • σ := by
        ext i j; simp [ρ, Complex.real_smul]
      rw [hcast]
      exact hσ.smul hinv
    have hσ_im : σ.trace.im = 0 := (Complex.nonneg_iff.mp hσ.trace_nonneg).2.symm
    have hσ_tr : σ.trace = (t : ℂ) := Complex.ext rfl (by simp [hσ_im])
    have hρ : IsDensityMatrix ρ := by
      refine ⟨hρ_psd, ?_⟩
      simp only [ρ, Matrix.trace_smul, smul_eq_mul, hσ_tr]
      exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr ht0)
    have hsub := gentle_measurement_subnormalized hρ hP (δ := ((1 - P) * ρ).trace.re) (by
      have h1 : ((1 - P) * ρ).trace = 1 - (P * ρ).trace := by
        rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, hρ.trace_eq_one]
      have hre := congrArg Complex.re h1
      simp only [Complex.sub_re, Complex.one_re] at hre
      linarith)
    have hdiff_eq : σ - P * σ * P = (t : ℂ) • (ρ - P * ρ * P) := by
      simp only [ρ, Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, smul_smul,
        mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr ht0), one_smul]
    have ha_eq : ((1 - P) * ρ).trace.re = t⁻¹ * ((1 - P) * σ).trace.re := by
      simp only [ρ, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, ← Complex.ofReal_inv,
        Complex.re_ofReal_mul]
    rw [hdiff_eq, Matrix.traceNorm_smul, Complex.norm_real, Real.norm_of_nonneg ht_nn]
    rw [ha_eq] at hsub
    have hprod : t * Real.sqrt (t⁻¹ * ((1 - P) * σ).trace.re) =
        Real.sqrt (t * ((1 - P) * σ).trace.re) := by
      have ha_nn : 0 ≤ ((1 - P) * σ).trace.re := by
        have h1 : ((1 - P) * σ * (1 - P)).PosSemidef := by
          have h1mP : (1 - P)ᴴ = 1 - P := hP.one_sub.isHermitian.eq
          have h := hσ.mul_mul_conjTranspose_same (1 - P)
          rwa [h1mP] at h
        have htr : ((1 - P) * σ * (1 - P)).trace = ((1 - P) * σ).trace := by
          rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hP.one_sub.mul_self]
        rw [← htr]
        exact (Complex.nonneg_iff.mp h1.trace_nonneg).1
      have hsq : (t * Real.sqrt (t⁻¹ * ((1 - P) * σ).trace.re)) ^ 2 =
          t * ((1 - P) * σ).trace.re := by
        rw [mul_pow, Real.sq_sqrt (mul_nonneg (inv_nonneg.mpr ht_nn) ha_nn)]
        field_simp [ht0]
      have hnn : 0 ≤ t * Real.sqrt (t⁻¹ * ((1 - P) * σ).trace.re) :=
        mul_nonneg ht_nn (Real.sqrt_nonneg _)
      rw [← Real.sqrt_sq hnn, hsq]
    nlinarith

/-- **Key Hadamard-collapse invariance (`claim:hyb2`, `main.tex:916`)**: after projecting the
reference qubit `C` onto either Hadamard basis state `hadamardProj c`, measuring `C` in the
computational basis (`sliceLeft b`) yields a matrix completely independent of `b ∈ Bool`. -/
theorem sliceLeft_hadamardProj_indep {α : Type*} [Fintype α] [DecidableEq α] (c : Bool)
    (σ : Matrix (Bool × α) (Bool × α) ℂ) :
    sliceLeft false
        ((hadamardProj c ⊗ₖ (1 : Matrix α α ℂ)) * σ *
          (hadamardProj c ⊗ₖ (1 : Matrix α α ℂ))) =
      sliceLeft true
        ((hadamardProj c ⊗ₖ (1 : Matrix α α ℂ)) * σ *
          (hadamardProj c ⊗ₖ (1 : Matrix α α ℂ))) := by
  ext q₁ q₂
  simp only [sliceLeft, Matrix.mul_apply, kroneckerMap_apply, Matrix.one_apply,
    Fintype.sum_prod_type]
  have hsum (b : Bool) :
      (∑ x : Bool, ∑ y : α,
          (∑ x₁ : Bool, ∑ y₁ : α,
            hadamardProj c b x₁ * (if q₁ = y₁ then (1 : ℂ) else 0) * σ (x₁, y₁) (x, y)) *
          (hadamardProj c x b * (if y = q₂ then (1 : ℂ) else 0))) =
        ∑ x : Bool, ∑ x₁ : Bool,
          (hadamardProj c b x₁ * hadamardProj c x b) * σ (x₁, q₁) (x, q₂) := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Fintype.sum_eq_single q₂ (fun y hy ↦ by simp [hy])]
    simp only [↓reduceIte, mul_one, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
    rw [Fintype.sum_eq_single q₁ (fun y₁ hy₁ ↦ by simp [Ne.symm hy₁])]
    simp only [↓reduceIte, mul_one]
    ring
  rw [hsum false, hsum true]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun x₁ _ ↦ ?_
  congr 1
  cases c <;> cases x <;> cases x₁ <;>
    simp [hadamardProj_apply]

/-- Computational-basis projection of `purifiedDeletionState x₀ x₁` extracts
`(1/2) • (|b⟩⟨b| ⊗ |ψ_{x₀,x₁,b}⟩⟨ψ_{x₀,x₁,b}|)`. -/
theorem projComp_purifiedDeletionState {n : ℕ} (x₀ x₁ : Fin n → Bool) (b : Bool) :
    (pureState (ket b) ⊗ₖ (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) *
        pureState (purifiedDeletionState x₀ x₁) *
        (pureState (ket b) ⊗ₖ (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) =
      ((1 / 2 : ℝ) : ℂ) • (pureState (ket b) ⊗ₖ pureState (deletionState x₀ x₁ b)) := by
  ext ⟨a₁, y₁⟩ ⟨a₂, y₂⟩
  simp only [Matrix.mul_apply, kroneckerMap_apply, pureState_apply, ket_apply, Matrix.one_apply,
    Matrix.smul_apply, smul_eq_mul, Fintype.sum_prod_type]
  rw [Fintype.sum_eq_single b (fun c hc ↦ Finset.sum_eq_zero fun y _ ↦ by simp [hc]),
    Fintype.sum_eq_single y₂ (fun y hy ↦ by simp [hy]),
    Fintype.sum_eq_single b (fun c hc ↦ Finset.sum_eq_zero fun y _ ↦ by simp [hc]),
    Fintype.sum_eq_single y₁ (fun y hy ↦ by simp [Ne.symm hy])]
  by_cases h1 : a₁ = b <;> by_cases h2 : a₂ = b
  · subst h1 h2
    simp only [↓reduceIte, mul_one, one_mul, star_one, purifiedDeletionState_apply, star_mul']
    have hsq :
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * star (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← mul_inv,
        Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]
    rw [← hsq]
    ring
  · simp [h1, h2]
  · simp [h1, h2]
  · simp [h1, h2]

/-- Hadamard-basis projection of `purifiedDeletionState x₀ x₁` extracts
`(1/2) • (hadamardProj c ⊗ |x_c⟩⟨x_c|)` (`main.tex:937`). -/
theorem projHadamard_purifiedDeletionState {n : ℕ} (x₀ x₁ : Fin n → Bool) (c : Bool) :
    (hadamardProj c ⊗ₖ (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) *
        pureState (purifiedDeletionState x₀ x₁) *
        (hadamardProj c ⊗ₖ (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) =
      ((1 / 2 : ℝ) : ℂ) •
        (hadamardProj c ⊗ₖ pureState (ket (if c then x₁ else x₀))) := by
  have hvec (b : Bool) (y : Fin n → Bool) :
      (∑ x₁' : Bool, hadamardProj c b x₁' * (purifiedDeletionState x₀ x₁).ofLp (x₁', y)) =
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (ketHadamard c).ofLp b *
          (ket (if c then x₁ else x₀)).ofLp y := by
    rw [purifiedDeletionState_eq_hadamard]
    simp only [WithLp.ofLp_smul, WithLp.ofLp_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
      prodState_apply, Fintype.sum_bool]
    have hcoeff (d : Bool) :
        hadamardProj c b false * (ketHadamard d).ofLp false +
          hadamardProj c b true * (ketHadamard d).ofLp true =
        if d = c then (ketHadamard c).ofLp b else 0 := by
      cases c <;> cases d <;> cases b <;>
        simp [hadamardProj_apply, ketHadamard_apply] <;> ring
    have h0 := hcoeff false
    have h1 := hcoeff true
    cases c
    · simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte] at h0 h1 ⊢
      calc
        _ = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
              ((hadamardProj false b false * (ketHadamard false).ofLp false +
                hadamardProj false b true * (ketHadamard false).ofLp true) * (ket x₀).ofLp y +
               (hadamardProj false b false * (ketHadamard true).ofLp false +
                hadamardProj false b true * (ketHadamard true).ofLp true) * (ket x₁).ofLp y) := by
          ring
        _ = _ := by rw [h0, h1]; ring
    · simp only [↓reduceIte, Bool.false_eq_true] at h0 h1 ⊢
      calc
        _ = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
              ((hadamardProj true b false * (ketHadamard false).ofLp false +
                hadamardProj true b true * (ketHadamard false).ofLp true) * (ket x₀).ofLp y +
               (hadamardProj true b false * (ketHadamard true).ofLp false +
                hadamardProj true b true * (ketHadamard true).ofLp true) * (ket x₁).ofLp y) := by
          ring
        _ = _ := by rw [h0, h1]; ring
  ext ⟨a₁, y₁⟩ ⟨a₂, y₂⟩
  simp only [Matrix.mul_apply, kroneckerMap_apply, Matrix.one_apply, Matrix.smul_apply,
    smul_eq_mul, pureState_apply, Fintype.sum_prod_type]
  have hL :
      (∑ x : Bool, ∑ y : Fin n → Bool,
          (∑ x₁' : Bool, ∑ y₁' : Fin n → Bool,
            hadamardProj c a₁ x₁' * (if y₁ = y₁' then (1 : ℂ) else 0) *
              ((purifiedDeletionState x₀ x₁).ofLp (x₁', y₁') *
                star ((purifiedDeletionState x₀ x₁).ofLp (x, y)))) *
          (hadamardProj c x a₂ * (if y = y₂ then (1 : ℂ) else 0))) =
        (∑ x₁' : Bool, hadamardProj c a₁ x₁' * (purifiedDeletionState x₀ x₁).ofLp (x₁', y₁)) *
          star (∑ x : Bool, hadamardProj c a₂ x * (purifiedDeletionState x₀ x₁).ofLp (x, y₂)) := by
    have hH_herm : ∀ u v, hadamardProj c u v = star (hadamardProj c v u) := fun u v ↦ by
      have h := congrFun (congrFun (isProjector_hadamardProj c).isHermitian.eq u) v
      simpa [conjTranspose_apply] using h.symm
    rw [star_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Fintype.sum_eq_single y₂ (fun y hy ↦ by simp [hy])]
    simp only [↓reduceIte, mul_one, Finset.sum_mul, star_mul']
    refine Finset.sum_congr rfl fun x₁' _ ↦ ?_
    rw [Fintype.sum_eq_single y₁ (fun y₁' hy₁' ↦ by simp [Ne.symm hy₁'])]
    simp only [↓reduceIte, mul_one]
    rw [hH_herm x a₂]
    ring
  rw [hL, hvec a₁ y₁, hvec a₂ y₂]
  have hsq :
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * star (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← mul_inv,
      Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]
  have hhad : (ketHadamard c).ofLp a₁ * star ((ketHadamard c).ofLp a₂) = hadamardProj c a₁ a₂ := by
    cases c <;> cases a₁ <;> cases a₂ <;>
      simp only [hadamardProj_apply, ketHadamard_apply, phaseSign_false, phaseSign_true,
        Bool.false_eq_true, ↓reduceIte, mul_one, star_neg, Complex.star_def, Complex.conj_ofReal,
        neg_mul, mul_neg, neg_neg] <;>
      simpa [Complex.star_def] using hsq
  rw [← hsq, ← hhad]
  simp only [star_mul]
  ring

/-! ### Input-relabeling & 0-qubit `tensorBits` helpers -/

/-- Exact branch semantics of `QCircuit.relabelIn`: permutes input coordinates by `e`. -/
theorem evalBranch_relabelIn {inW inW' outC outQ : ℕ} (C : QCircuit inW outC outQ)
    (e : Fin inW' ≃ Fin inW) (ρ : Matrix (Fin inW' → Bool) (Fin inW' → Bool) ℂ)
    (x' : Fin outC → Bool) :
    (C.relabelIn e).evalBranch ρ x' =
      C.evalBranch (Matrix.of fun u v ↦ ρ (u ∘ e) (v ∘ e)) x' := by
  let eBits : (Fin inW' → Bool) ≃ (Fin inW → Bool) := Equiv.arrowCongr e (Equiv.refl Bool)
  have hkraus (g : (C.relabelIn e).Garbage → Bool) (q : Fin outQ → Bool) (x : Fin inW' → Bool) :
      (C.relabelIn e).krausOp x' g q x = C.krausOp x' g q (eBits x) := by
    let g' : C.Garbage → Bool := g
    change (C.relabelIn e).krausOp x' g q x = C.krausOp x' g' q (eBits x)
    rw [QCircuit.krausOp_apply, QCircuit.isometry_apply, QCircuit.krausOp_apply,
      QCircuit.isometry_apply]
    have hU : (C.relabelIn e).unitary.1 = C.unitary.1 := by
      rw [QCircuit.unitary_eq_matrix, QCircuit.unitary_eq_matrix]
      rfl
    have hglue : glue (C.relabelIn e).inWires x (bitZero (C.relabelIn e).width) =
        glue C.inWires (eBits x) (bitZero C.width) := by
      funext w
      by_cases h : ∃ i : Fin inW, C.inWires i = w
      · rcases h with ⟨i, rfl⟩
        have h1 := glue_apply_emb (C.relabelIn e).inWires x (bitZero C.width) (e.symm i)
        have h2 := glue_apply_emb C.inWires (eBits x) (bitZero C.width) i
        have hw : (C.relabelIn e).inWires (e.symm i) = C.inWires i :=
          congrArg C.inWires (e.apply_symm_apply i)
        rw [hw] at h1
        exact h1.trans (h2.symm ▸ rfl)
      · have h1 := glue_of_not (C.relabelIn e).inWires x (bitZero C.width) fun i hi ↦
          h ⟨e i, hi⟩
        have h2 := glue_of_not C.inWires (eBits x) (bitZero C.width) fun i hi ↦ h ⟨i, hi⟩
        exact h1.trans h2.symm
    exact congrArg₂ (fun f a ↦ f ((C.relabelIn e).outSplitEquiv.symm ((x', q), g)) a) hU hglue
  rw [QCircuit.evalBranch_eq_sum, QCircuit.evalBranch_eq_sum]
  ext q₁ q₂
  simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [← Equiv.sum_comp eBits.symm]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [← Equiv.sum_comp eBits.symm]
  have hsymm (u : Fin inW → Bool) : eBits (eBits.symm u) = u := eBits.apply_symm_apply u
  simp_rw [hkraus, hsymm]
  rfl

/-- Exact channel semantics of `QCircuit.relabelIn`. -/
theorem evalChannel_relabelIn {inW inW' outQ : ℕ} (C : QCircuit inW 0 outQ)
    (e : Fin inW' ≃ Fin inW) (ρ : Matrix (Fin inW' → Bool) (Fin inW' → Bool) ℂ) :
    (C.relabelIn e).evalChannel ρ =
      C.evalChannel (Matrix.of fun u v ↦ ρ (u ∘ e) (v ∘ e)) := by
  rw [QCircuit.evalChannel_eq_evalBranch, QCircuit.evalChannel_eq_evalBranch]
  exact evalBranch_relabelIn C e ρ Fin.elim0

/-- Exact outcome probabilities of `QCircuit.relabelIn`. -/
theorem outcomeProb_relabelIn {inW inW' outC outQ : ℕ} (C : QCircuit inW outC outQ)
    (e : Fin inW' ≃ Fin inW) (ρ : Matrix (Fin inW' → Bool) (Fin inW' → Bool) ℂ)
    (x' : Fin outC → Bool) :
    (C.relabelIn e).outcomeProb ρ x' =
      C.outcomeProb (Matrix.of fun u v ↦ ρ (u ∘ e) (v ∘ e)) x' := by
  rw [QCircuit.outcomeProb_eq_re_trace, QCircuit.outcomeProb_eq_re_trace, evalBranch_relabelIn]

/-- `tensorBits` with the `0`-qubit matrix `1` on the left acts by `finCongr`. -/
theorem tensorBits_one_left {k : ℕ} (ρ : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) :
    tensorBits (1 : Matrix (Fin 0 → Bool) (Fin 0 → Bool) ℂ) ρ =
      Matrix.of fun u v ↦
        ρ (u ∘ finCongr (Nat.zero_add k).symm) (v ∘ finCongr (Nat.zero_add k).symm) := by
  ext u v
  simp only [tensorBits_apply, Matrix.one_apply, Matrix.of_apply]
  have h0 : (splitBits 0 k u).1 = (splitBits 0 k v).1 := funext fun i ↦ Fin.elim0 i
  rw [ite_eq_left h0, one_mul]
  have hu : (splitBits 0 k u).2 = u ∘ finCongr (Nat.zero_add k).symm :=
    funext fun i ↦ congrArg u (Fin.ext (by simp [finCongr]))
  have hv : (splitBits 0 k v).2 = v ∘ finCongr (Nat.zero_add k).symm :=
    funext fun i ↦ congrArg v (Fin.ext (by simp [finCongr]))
  rw [hu, hv]

/-- `tensorBits` with the `0`-qubit matrix `1` on the right acts by `finCongr`. -/
theorem tensorBits_one_right {k : ℕ} (ρ : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) :
    tensorBits ρ (1 : Matrix (Fin 0 → Bool) (Fin 0 → Bool) ℂ) =
      Matrix.of fun u v ↦
        ρ (u ∘ finCongr (Nat.add_zero k).symm) (v ∘ finCongr (Nat.add_zero k).symm) := by
  ext u v
  simp only [tensorBits_apply, Matrix.one_apply, Matrix.of_apply]
  have h0 : (splitBits k 0 u).2 = (splitBits k 0 v).2 := funext fun i ↦ Fin.elim0 i
  rw [ite_eq_left h0, mul_one]
  congr 1

/-! ### Distinct-pair counting and deterministic selector `pickBit` -/

/-- Set of ordered distinct pairs `(x₀, x₁)` with `x₀ ≠ x₁` in `{0,1}^n`. -/
def distinctPairs (n : ℕ) : Finset ((Fin n → Bool) × (Fin n → Bool)) :=
  Finset.univ.filter fun p ↦ p.1 ≠ p.2

theorem mem_distinctPairs {n : ℕ} {p : (Fin n → Bool) × (Fin n → Bool)} :
    p ∈ distinctPairs n ↔ p.1 ≠ p.2 := by
  simp [distinctPairs]

theorem card_distinctPairs {n : ℕ} (hn : 0 < n) :
    0 < (distinctPairs n).card ∧
      ((distinctPairs n).card : ℝ)⁻¹ ≤ 2 / ((2 : ℝ) ^ n * (2 : ℝ) ^ n) := by
  have hcard : (distinctPairs n).card = 2 ^ n * (2 ^ n - 1) := by
    have hsplit :
        (distinctPairs n).card +
          (Finset.univ.filter fun p : (Fin n → Bool) × (Fin n → Bool) ↦ ¬(p.1 ≠ p.2)).card =
        (Finset.univ : Finset ((Fin n → Bool) × (Fin n → Bool))).card :=
      Finset.card_filter_add_card_filter_not _
    have hdiag :
        (Finset.univ.filter fun p : (Fin n → Bool) × (Fin n → Bool) ↦ ¬(p.1 ≠ p.2)).card =
          2 ^ n := by
      have heq :
          (Finset.univ.filter fun p : (Fin n → Bool) × (Fin n → Bool) ↦ ¬(p.1 ≠ p.2)) =
            Finset.univ.image (fun x : Fin n → Bool ↦ (x, x)) := by
        ext ⟨a, b⟩
        simp [eq_comm]
      rw [heq, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1)]
      simp
    have huniv : (Finset.univ : Finset ((Fin n → Bool) × (Fin n → Bool))).card = 2 ^ n * 2 ^ n := by
      simp [Fintype.card_prod]
    rw [huniv, hdiag] at hsplit
    have hmul : 2 ^ n * (2 ^ n - 1) + 2 ^ n = 2 ^ n * 2 ^ n := by
      rw [Nat.mul_sub_left_distrib, Nat.mul_one, Nat.sub_add_cancel]
      exact Nat.le_mul_self (2 ^ n)
    omega
  have h2ge : 2 ≤ 2 ^ n := by
    have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hn
    simpa using this
  have hpos : 0 < (distinctPairs n).card := by
    rw [hcard]
    exact Nat.mul_pos (by positivity) (by omega)
  refine ⟨hpos, ?_⟩
  rw [hcard]
  have hcast : ((2 ^ n * (2 ^ n - 1) : ℕ) : ℝ) = (2 : ℝ) ^ n * ((2 : ℝ) ^ n - 1) := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ 2 ^ n)]
    simp
  have h2R : (2 : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast h2ge
  rw [hcast, inv_eq_one_div,
    div_le_div_iff₀ (by nlinarith : (0 : ℝ) < (2 : ℝ) ^ n * ((2 : ℝ) ^ n - 1))
      (by positivity : (0 : ℝ) < (2 : ℝ) ^ n * (2 : ℝ) ^ n)]
  nlinarith

/-- Deterministic selector `c' ∈ Bool` given `(y₀, y₁)` and `y`: returns `false` if `y = y₀` and
`true` otherwise (so whenever `y ∈ {y₀, y₁}`, `y = if pickBit y₀ y₁ y then y₁ else y₀`). -/
def pickBit {m : ℕ} (y₀ _y₁ y : Fin m → Bool) : Bool :=
  decide (y ≠ y₀)

theorem pickBit_eq_true {m : ℕ} {y₀ y₁ y : Fin m → Bool} :
    pickBit y₀ y₁ y = true ↔ y ≠ y₀ := by
  simp [pickBit]

theorem pickBit_eq_false {m : ℕ} {y₀ y₁ y : Fin m → Bool} :
    pickBit y₀ y₁ y = false ↔ y = y₀ := by
  simp [pickBit]

theorem pickBit_spec {m : ℕ} {y₀ y₁ y : Fin m → Bool} (h : y = y₀ ∨ y = y₁) :
    y = if pickBit y₀ y₁ y then y₁ else y₀ := by
  by_cases hy0 : y = y₀
  · simp [pickBit, hy0]
  · have hy1 : y = y₁ := h.resolve_left hy0
    simp [pickBit, hy1]

end Papers.arxiv_2304_09846
