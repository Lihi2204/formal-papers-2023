module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aadil Oufkir, "Sample-Optimal Quantum
   Process Tomography with Non-Adaptive Incoherent Measurements", arXiv:2301.12925,
   https://arxiv.org/abs/2301.12925, DOI: https://doi.org/10.1109/ISIT54713.2023.10206538.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_12925.LowerBoundFamily
public import Papers.arxiv_2301_12925.UpperBound

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sample-Complexity Lower Bound for Non-Adaptive Quantum Process Tomography

This module completes Section 2 (`main.tex:255-578`) of Oufkir (2023):

1. **Deterministic seed extraction**: `exists_good_seed_for_family` — extracts a deterministic
   strategy from any `1/3`-correct randomized non-adaptive algorithm on any finite channel family.
2. **Small-dimension (`D < 900`) chi-square lower bound**: `smallDim_lower_bound` — two-channel
   constant-output construction giving `N ≥ 1 / (65 ε²)`.
3. **Theorem 2.1 (`thm:lb`, `main.tex:257-263`)**: `lower_bound_diamond_randomized` and
   `lower_bound_diamond` — every `1/3`-correct randomized or deterministic non-adaptive
   ancilla-assisted algorithm requires `N ≥ c · din³ dout³ / ε²` measurements for `1 ≤ din`,
   `4 ≤ dout`, `0 < ε ≤ 1/16`, together with the joint non-vacuity witness
   `processTomography_bounds_nonvacuous` instantiating both `upper_bound_diamond` and
   `lower_bound_diamond_randomized` on `processTomographyAlg` at `din = 2, dout = 4, ε = 1/16`.
-/

public section

namespace Papers.arxiv_2301_12925

open Matrix Finset MeasureTheory Filter Topology ProbabilityTheory Cslib.Quantum
open scoped BigOperators ENNReal NNReal Real Kronecker ComplexOrder MatrixOrder
open scoped Matrix.Norms.L2Operator

section DeterministicExtraction

/-- **Averaging extraction**: given any randomized non-adaptive algorithm `alg` that is
`1/3`-correct at precision `ε` and any nonempty finite family `ch : Fin M → QuantumChannel din
dout`,
there exists a deterministic seed `ω₀ : alg.Seed` whose deterministic strategy `alg.strategy ω₀`
achieves average success probability at least `2 / 3` over `ch`. -/
private theorem exists_good_seed_for_family {din dout M : ℕ} (hM : 0 < M)
    {ε : ℝ} (alg : RandomizedNonAdaptiveAncillaAlg din dout) (hcorr : alg.IsCorrect ε)
    (ch : Fin M → QuantumChannel din dout) :
    ∃ ω₀ : alg.Seed,
      (2 / 3 : ℝ) ≤ (M : ℝ)⁻¹ * ∑ x : Fin M,
        (((alg.strategy ω₀).transcriptPMF (ch x)).toOuterMeasure
          {I | diamondDist (ch x) ((alg.strategy ω₀).estimate I) ≤ ε}).toReal := by
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  let f : Fin M → alg.Seed → ℝ := fun x ω ↦
    (((alg.strategy ω).transcriptPMF (ch x)).toOuterMeasure
      {I | diamondDist (ch x) ((alg.strategy ω).estimate I) ≤ ε}).toReal
  have hf_int : ∀ x : Fin M, Integrable (f x) alg.seedLaw := fun x ↦ (hcorr (ch x)).1
  have hf_ge : ∀ x : Fin M, (2 / 3 : ℝ) ≤ ∫ ω, f x ω ∂alg.seedLaw := fun x ↦ (hcorr (ch x)).2
  let avg : alg.Seed → ℝ := fun ω ↦ (M : ℝ)⁻¹ * ∑ x : Fin M, f x ω
  have havg_int : Integrable avg alg.seedLaw :=
    (integrable_finsetSum univ fun x _ ↦ hf_int x).const_mul _
  have havg_ge : (2 / 3 : ℝ) ≤ ∫ ω, avg ω ∂alg.seedLaw := by
    rw [integral_const_mul, integral_finsetSum univ fun x _ ↦ hf_int x]
    have hsum : (M : ℝ) * (2 / 3 : ℝ) ≤ ∑ x : Fin M, ∫ ω, f x ω ∂alg.seedLaw := by
      calc (M : ℝ) * (2 / 3 : ℝ) = ∑ _x : Fin M, (2 / 3 : ℝ) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ ∑ x : Fin M, ∫ ω, f x ω ∂alg.seedLaw := Finset.sum_le_sum fun x _ ↦ hf_ge x
    have := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hMpos.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hMpos.ne', one_mul] at this
  by_contra hnone
  push Not at hnone
  have hlt : ∫ ω, avg ω ∂alg.seedLaw < 2 / 3 := by
    have hdiff_int : Integrable (fun ω ↦ (2 / 3 : ℝ) - avg ω) alg.seedLaw :=
      (integrable_const _).sub havg_int
    have hpos : ∀ ω, 0 < (2 / 3 : ℝ) - avg ω := fun ω ↦ sub_pos.mpr (hnone ω)
    have hint_pos : 0 < ∫ ω, ((2 / 3 : ℝ) - avg ω) ∂alg.seedLaw := by
      have hne : (∫ ω, ((2 / 3 : ℝ) - avg ω) ∂alg.seedLaw) ≠ 0 := by
        intro h0
        have hae := (integral_eq_zero_iff_of_nonneg (fun ω ↦ (hpos ω).le) hdiff_int).mp h0
        have hne_ae : (∀ᵐ ω ∂alg.seedLaw, (2 / 3 : ℝ) - avg ω = 0) → False := fun h ↦ by
          have : ∀ᵐ ω ∂alg.seedLaw, False := h.mono fun ω hω ↦ (hpos ω).ne' hω
          have h0m : alg.seedLaw Set.univ = 0 := by
            have := ae_iff.mp this
            simp at this
          rw [measure_univ] at h0m
          exact one_ne_zero h0m
        exact hne_ae hae
      exact lt_of_le_of_ne (integral_nonneg fun ω ↦ (hpos ω).le) (Ne.symm hne)
    rw [integral_sub (integrable_const _) havg_int, integral_const, smul_eq_mul] at hint_pos
    simp only [Measure.real_def, measure_univ, ENNReal.toReal_one, one_mul] at hint_pos
    linarith only [hint_pos]
  linarith only [havg_ge, hlt]

end DeterministicExtraction

section SmallDimensionLowerBound

/-- Balanced sign vector on `Fin dout`: `+1` on the first `dout / 2` coordinates, `-1` on the
next `dout / 2`, and `0` on the last coordinate if `dout` is odd. -/
private def balancedSign (dout : ℕ) (y : Fin dout) : ℝ :=
  if y.1 < dout / 2 then 1
  else if y.1 < 2 * (dout / 2) then -1
  else 0

private theorem balancedSign_abs_le_one (dout : ℕ) (y : Fin dout) :
    |balancedSign dout y| ≤ 1 := by
  unfold balancedSign
  split_ifs <;> norm_num

private theorem sum_balancedSign (dout : ℕ) : ∑ y : Fin dout, balancedSign dout y = 0 := by
  let k := dout / 2
  have hk : 2 * k ≤ dout := Nat.mul_div_le dout 2
  have hpart : (Finset.univ : Finset (Fin dout)) =
      (Finset.univ.filter (fun y : Fin dout ↦ y.1 < k)) ∪
      ((Finset.univ.filter (fun y : Fin dout ↦ k ≤ y.1 ∧ y.1 < 2 * k)) ∪
       (Finset.univ.filter (fun y : Fin dout ↦ 2 * k ≤ y.1))) := by
    ext y; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
    omega
  have hd1 : Disjoint (Finset.univ.filter (fun y : Fin dout ↦ y.1 < k))
      ((Finset.univ.filter (fun y : Fin dout ↦ k ≤ y.1 ∧ y.1 < 2 * k)) ∪
       (Finset.univ.filter (fun y : Fin dout ↦ 2 * k ≤ y.1))) := by
    rw [Finset.disjoint_left]; intro y h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at h1 h2; omega
  have hd2 : Disjoint (Finset.univ.filter (fun y : Fin dout ↦ k ≤ y.1 ∧ y.1 < 2 * k))
      (Finset.univ.filter (fun y : Fin dout ↦ 2 * k ≤ y.1)) := by
    rw [Finset.disjoint_left]; intro y h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
  rw [hpart, Finset.sum_union hd1, Finset.sum_union hd2]
  have h1 : ∑ y ∈ Finset.univ.filter (fun y : Fin dout ↦ y.1 < k), balancedSign dout y = k := by
    have hval : ∀ y ∈ Finset.univ.filter (fun y : Fin dout ↦ y.1 < k),
        balancedSign dout y = 1 := fun y hy ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      simp [balancedSign, k, hy]
    rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcard : (Finset.univ.filter (fun y : Fin dout ↦ y.1 < k)).card = k := by
      refine (Finset.card_nbij (fun y : Fin dout ↦ y.1)
        (fun y hy ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hy).2)
        (fun y₁ _ y₂ _ h ↦ Fin.ext h)
        (fun m hm ↦ ⟨⟨m, lt_of_lt_of_le (Finset.mem_range.mp hm) (by omega)⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩)).trans
        (Finset.card_range k)
    exact congrArg Nat.cast hcard
  have h2 : ∑ y ∈ Finset.univ.filter (fun y : Fin dout ↦ k ≤ y.1 ∧ y.1 < 2 * k),
      balancedSign dout y = -(k : ℝ) := by
    have hval : ∀ y ∈ Finset.univ.filter (fun y : Fin dout ↦ k ≤ y.1 ∧ y.1 < 2 * k),
        balancedSign dout y = -1 := fun y hy ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      have hnot : ¬ y.1 < k := by omega
      simp [balancedSign, k, hnot, hy.2]
    rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul, mul_neg_one]
    have hcard : (Finset.univ.filter (fun y : Fin dout ↦ k ≤ y.1 ∧ y.1 < 2 * k)).card = k := by
      refine (Finset.card_nbij (fun y : Fin dout ↦ y.1 - k)
        (fun y hy ↦ Finset.mem_range.mpr (by
          have hy' := (Finset.mem_filter.mp hy).2; dsimp only; omega))
        (fun y₁ hy₁ y₂ hy₂ h ↦ by
          have h1 := (Finset.mem_filter.mp hy₁).2
          have h2 := (Finset.mem_filter.mp hy₂).2
          dsimp only at h
          exact Fin.ext (by omega))
        (fun m hm ↦ ⟨⟨m + k, by have := Finset.mem_range.mp hm; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            have := Finset.mem_range.mp hm; dsimp only; omega⟩,
          by dsimp only; omega⟩)).trans (Finset.card_range k)
    rw [hcard]
  have h3 : ∑ y ∈ Finset.univ.filter (fun y : Fin dout ↦ 2 * k ≤ y.1), balancedSign dout y = 0 :=
    Finset.sum_eq_zero fun y hy ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      have h1 : ¬ y.1 < k := by omega
      have h2 : ¬ y.1 < 2 * k := by omega
      simp [balancedSign, k, h1, h2]
  rw [h1, h2, h3]; ring

/-- Diagonal constant-output channel `N_s(ρ) = Tr(ρ) · (1/dout) diag(1 + α · balancedSign(y))`
for `|α| ≤ 1`. -/
private noncomputable def smallDimChoiState (din dout : ℕ) (α : ℝ) :
    Matrix (Fin din × Fin dout) (Fin din × Fin dout) ℂ :=
  (((din : ℂ)⁻¹) • (1 : Matrix (Fin din) (Fin din) ℂ)) ⊗ₖ
    Matrix.diagonal (fun y : Fin dout ↦ (((dout : ℝ)⁻¹ * (1 + α * balancedSign dout y) : ℝ) : ℂ))

private theorem isChoiState_smallDimChoiState {din dout : ℕ} (hdout : 0 < dout)
    {α : ℝ} (hα : |α| ≤ 1) :
    IsChoiState din dout (smallDimChoiState din dout α) := by
  refine ⟨?_, ?_⟩
  · have h1 : (((din : ℝ)⁻¹ : ℝ) • (1 : Matrix (Fin din) (Fin din) ℂ)).PosSemidef :=
      Matrix.PosSemidef.one.smul (by positivity)
    have h2 : (Matrix.diagonal (fun y : Fin dout ↦
        (((dout : ℝ)⁻¹ * (1 + α * balancedSign dout y) : ℝ) : ℂ))).PosSemidef := by
      rw [Matrix.posSemidef_diagonal_iff]
      intro y
      rw [Complex.nonneg_iff]
      refine ⟨?_, rfl⟩
      have hb := balancedSign_abs_le_one dout y
      have hprod : -1 ≤ α * balancedSign dout y := by
        have hle : |α * balancedSign dout y| ≤ 1 := by
          rw [abs_mul]; nlinarith only [hα, hb, abs_nonneg α, abs_nonneg (balancedSign dout y)]
        exact (abs_le.mp hle).1
      exact mul_nonneg (by positivity) (by linarith only [hprod])
    have heq : (((din : ℝ)⁻¹ : ℝ) • (1 : Matrix (Fin din) (Fin din) ℂ)) =
        (((din : ℂ)⁻¹) • (1 : Matrix (Fin din) (Fin din) ℂ)) := by
      ext i j; simp [Complex.real_smul]
    rw [smallDimChoiState, ← heq]
    exact h1.kronecker h2
  · ext i j
    simp only [smallDimChoiState, partialTraceRight_apply, kroneckerMap_apply, Matrix.smul_apply,
      Matrix.one_apply, Matrix.diagonal_apply, ite_true, smul_eq_mul, ← Finset.mul_sum]
    have hsum : ∑ y : Fin dout,
        (((dout : ℝ)⁻¹ * (1 + α * balancedSign dout y) : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_sum]
      have hR : ∑ y : Fin dout, (dout : ℝ)⁻¹ * (1 + α * balancedSign dout y) = 1 := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, mul_one, ← Finset.mul_sum, sum_balancedSign, mul_zero,
          add_zero]
        exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hdout.ne')
      rw [hR, Complex.ofReal_one]
    rw [hsum, mul_one]

/-- Small-dimension lower bound (`1 ≤ din`, `4 ≤ dout`, `0 < ε ≤ 1/16`): every `1/3`-correct
randomized non-adaptive ancilla-assisted algorithm uses at least `1 / (65 ε²)` measurements. -/
theorem smallDim_lower_bound {din dout : ℕ} (hdin : 1 ≤ din) (hdout : 4 ≤ dout)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 16)
    (alg : RandomizedNonAdaptiveAncillaAlg din dout) (hcorr : alg.IsCorrect ε) :
    1 / (65 * ε ^ 2) ≤ (alg.numMeasurements : ℝ) := by
  have hdin_pos : 0 < din := by omega
  have hdout_pos : 0 < dout := by omega
  have hdin_r : (0 : ℝ) < din := Nat.cast_pos.mpr hdin_pos
  have hdout_r : (0 : ℝ) < dout := Nat.cast_pos.mpr hdout_pos
  have h2ε_le : |2 * ε| ≤ 1 := by rw [abs_of_pos (by linarith only [hε0])]; linarith only [hε1]
  have hneg_le : |-(2 * ε)| ≤ 1 := by rwa [abs_neg]
  let Np := QuantumChannel.ofChoiState hdin_pos (smallDimChoiState din dout (2 * ε))
    (isChoiState_smallDimChoiState hdout_pos h2ε_le)
  let Nm := QuantumChannel.ofChoiState hdin_pos (smallDimChoiState din dout (-(2 * ε)))
    (isChoiState_smallDimChoiState hdout_pos hneg_le)
  let dep := depolarizingChannel din dout hdout_pos
  -- Step 1: `2 * ε < diamondDist Np Nm`
  have hsep : 2 * ε < diamondDist Np Nm := by
    have htr_le := choiState_traceNorm_le_diamondDist hdin_pos Np Nm
    rw [choiState_ofChoiState, choiState_ofChoiState] at htr_le
    have hdiff_diag : smallDimChoiState din dout (2 * ε) -
        smallDimChoiState din dout (-(2 * ε)) =
        Matrix.diagonal (fun p : Fin din × Fin dout ↦
          (((4 * ε / ((din * dout : ℕ) : ℝ) * balancedSign dout p.2) : ℝ) : ℂ)) := by
      ext ⟨i, y⟩ ⟨j, y'⟩
      simp only [Matrix.sub_apply, smallDimChoiState, kroneckerMap_apply, Matrix.smul_apply,
        Matrix.one_apply, Matrix.diagonal_apply, smul_eq_mul, Prod.mk.injEq]
      by_cases hij : i = j <;> by_cases hy : y = y'
      · subst hij; subst hy
        simp only [ite_true, and_self, mul_one, Nat.cast_mul]
        push_cast; field_simp [hdin_r.ne', hdout_r.ne']; ring
      · simp [hij, hy]
      · simp [hij, hy]
      · simp [hij, hy]
    have htr_eq : (smallDimChoiState din dout (2 * ε) -
        smallDimChoiState din dout (-(2 * ε))).traceNorm =
        ∑ p : Fin din × Fin dout,
          |4 * ε / ((din * dout : ℕ) : ℝ) * balancedSign dout p.2| := by
      rw [hdiff_diag]
      -- Compute `traceNorm` of real diagonal matrix directly from `CFC.sqrt (Dᴴ * D)`
      let f : Fin din × Fin dout → ℝ := fun p ↦
        4 * ε / ((din * dout : ℕ) : ℝ) * balancedSign dout p.2
      have hsq : (Matrix.diagonal (fun p ↦ (f p : ℂ)))ᴴ * Matrix.diagonal (fun p ↦ (f p : ℂ)) =
          Matrix.diagonal (fun p ↦ ((|f p| ^ 2 : ℝ) : ℂ)) := by
        ext a b
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
        by_cases hab : a = b
        · subst hab
          rw [Finset.sum_eq_single a (fun c _ hca ↦ by simp [hca]) (by simp)]
          simp only [ite_true, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
          congr 1
          rw [← sq, sq_abs]
        · simp only [hab, ite_false]
          exact Finset.sum_eq_zero fun c _ ↦ by
            by_cases hca : c = a
            · subst hca; simp [hab]
            · simp [hca]
      have hsqrt_diag : CFC.sqrt ((Matrix.diagonal (fun p ↦ (f p : ℂ)))ᴴ *
          Matrix.diagonal (fun p ↦ (f p : ℂ))) =
          Matrix.diagonal (fun p ↦ ((|f p| : ℝ) : ℂ)) := by
        rw [hsq]
        have hps : (Matrix.diagonal (fun p ↦ ((|f p| : ℝ) : ℂ))).PosSemidef := by
          rw [Matrix.posSemidef_diagonal_iff]
          intro p; rw [Complex.nonneg_iff]; exact ⟨abs_nonneg _, rfl⟩
        have hmul : Matrix.diagonal (fun p ↦ ((|f p| : ℝ) : ℂ)) *
            Matrix.diagonal (fun p ↦ ((|f p| : ℝ) : ℂ)) =
            Matrix.diagonal (fun p ↦ ((|f p| ^ 2 : ℝ) : ℂ)) := by
          ext a b
          simp only [Matrix.mul_apply, Matrix.diagonal_apply]
          by_cases hab : a = b
          · subst hab
            rw [Finset.sum_eq_single a (fun c _ hca ↦ by simp [hca]) (by simp)]
            simp only [ite_true, ← Complex.ofReal_mul, sq]
          · simp only [hab, ite_false]
            exact Finset.sum_eq_zero fun c _ ↦ by
              by_cases hac : a = c
              · subst hac; simp [hab]
              · simp [hac]
        rw [← hmul]
        exact CFC.sqrt_mul_self _ hps.nonneg
      change (CFC.sqrt ((Matrix.diagonal (fun p ↦ (f p : ℂ)))ᴴ *
          Matrix.diagonal (fun p ↦ (f p : ℂ)))).trace.re = _
      rw [hsqrt_diag, Matrix.trace_diagonal, Complex.re_sum]
      exact Finset.sum_congr rfl fun p _ ↦ Complex.ofReal_re _
    have htr_ge : 2 * ε < ∑ p : Fin din × Fin dout,
        |4 * ε / ((din * dout : ℕ) : ℝ) * balancedSign dout p.2| := by
      have hD_pos : (0 : ℝ) < (din * dout : ℕ) := Nat.cast_pos.mpr (Nat.mul_pos hdin_pos hdout_pos)
      have hc_pos : 0 < 4 * ε / ((din * dout : ℕ) : ℝ) := div_pos (by linarith only [hε0]) hD_pos
      rw [Fintype.sum_prod_type]
      simp_rw [abs_mul, abs_of_pos hc_pos, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hsum_abs : (2 * ((dout / 2 : ℕ) : ℝ)) ≤ ∑ y : Fin dout, |balancedSign dout y| := by
        let k := dout / 2
        have hsub : Finset.univ.filter (fun y : Fin dout ↦ y.1 < 2 * k) ⊆ Finset.univ :=
          Finset.filter_subset _ _
        calc (2 * ((dout / 2 : ℕ) : ℝ))
            = ((Finset.univ.filter (fun y : Fin dout ↦ y.1 < 2 * k)).card : ℝ) := by
              have hcard : (Finset.univ.filter (fun y : Fin dout ↦ y.1 < 2 * k)).card = 2 * k := by
                refine (Finset.card_nbij (fun y : Fin dout ↦ y.1)
                  (fun y hy ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hy).2)
                  (fun y₁ _ y₂ _ h ↦ Fin.ext h)
                  (fun m hm ↦ ⟨⟨m, lt_of_lt_of_le (Finset.mem_range.mp hm) (Nat.mul_div_le dout 2)⟩,
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩)).trans
                  (Finset.card_range (2 * k))
              rw [hcard]; push_cast; rfl
          _ = ∑ y ∈ Finset.univ.filter (fun y : Fin dout ↦ y.1 < 2 * k),
                |balancedSign dout y| := by
              have h1 : ∀ y ∈ Finset.univ.filter (fun y : Fin dout ↦ y.1 < 2 * k),
                  |balancedSign dout y| = 1 := fun y hy ↦ by
                have hlt := (Finset.mem_filter.mp hy).2
                unfold balancedSign
                by_cases h1 : y.1 < k
                · simp [k, h1]
                · simp [k, h1, hlt]
              rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
          _ ≤ ∑ y : Fin dout, |balancedSign dout y| :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ abs_nonneg _
      have hdout_half : (3 : ℝ) * (dout : ℝ) / 4 ≤ 2 * (dout / 2 : ℕ) := by
        have hnat : 3 * dout ≤ 4 * (2 * (dout / 2)) := by omega
        have hcast : (3 * dout : ℝ) ≤ (4 * (2 * (dout / 2)) : ℕ) := by exact_mod_cast hnat
        push_cast at hcast; linarith only [hcast]
      have hmul_ge : (din : ℝ) * ((4 * ε / ((din * dout : ℕ) : ℝ)) *
          ((3 : ℝ) * (dout : ℝ) / 4)) ≤
          (din : ℝ) * ((4 * ε / ((din * dout : ℕ) : ℝ)) *
            ∑ y : Fin dout, |balancedSign dout y|) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hdout_half.trans hsum_abs) (by positivity)) hdin_r.le
      have heq3 : (din : ℝ) * ((4 * ε / ((din * dout : ℕ) : ℝ)) *
          ((3 : ℝ) * (dout : ℝ) / 4)) = 3 * ε := by
        rw [Nat.cast_mul]; field_simp [hdin_r.ne', hdout_r.ne']
      linarith only [hmul_ge, heq3, hε0]
    exact htr_ge.trans_le (htr_eq ▸ htr_le)
  -- Step 2: Extract a deterministic seed `ω₀` with average success ≥ 2/3 on `{Np, Nm}`
  let pair : Fin 2 → QuantumChannel din dout := ![Np, Nm]
  obtain ⟨ω₀, hω₀⟩ := exists_good_seed_for_family (by norm_num : 0 < 2) alg hcorr pair
  let det := alg.strategy ω₀
  have hN_eq : det.numMeasurements = alg.numMeasurements := alg.numMeasurements_eq ω₀
  let P₀ := det.transcriptPMF Np
  let P₁ := det.transcriptPMF Nm
  let E : Set (∀ t : Fin det.numMeasurements, (det.step t).Outcome) :=
    {I | diamondDist Np (det.estimate I) ≤ ε}
  let Em : Set (∀ t : Fin det.numMeasurements, (det.step t).Outcome) :=
    {I | diamondDist Nm (det.estimate I) ≤ ε}
  classical
  -- Step 3: `P₀(E) - P₁(E) ≥ 1 / 3`
  have hdisj : Disjoint E Em := Set.disjoint_left.mpr fun I h1 h2 ↦ by
    dsimp only [E, Em, Set.mem_ofPred_eq] at h1 h2
    have htri := diamondDist_triangle Np (det.estimate I) Nm
    rw [diamondDist_comm (det.estimate I) Nm] at htri
    linarith only [hsep, htri, h1, h2]
  have hP0_sum : (P₀.toOuterMeasure E).toReal = ∑ I : _, if I ∈ E then (P₀ I).toReal else 0 := by
    rw [PMF.toOuterMeasure_apply, tsum_fintype,
      ENNReal.toReal_sum (fun I _ ↦ by
        by_cases h : I ∈ E <;> simp [Set.indicator, h, PMF.apply_ne_top])]
    exact Finset.sum_congr rfl fun I _ ↦ by
      by_cases h : I ∈ E <;> simp [Set.indicator, h]
  have hP1_sum : (P₁.toOuterMeasure Em).toReal = ∑ I : _, if I ∈ Em then (P₁ I).toReal else 0 := by
    rw [PMF.toOuterMeasure_apply, tsum_fintype,
      ENNReal.toReal_sum (fun I _ ↦ by
        by_cases h : I ∈ Em <;> simp [Set.indicator, h, PMF.apply_ne_top])]
    exact Finset.sum_congr rfl fun I _ ↦ by
      by_cases h : I ∈ Em <;> simp [Set.indicator, h]
  have hP1_all :
      ∑ I : (∀ t : Fin det.numMeasurements, (det.step t).Outcome), (P₁ I).toReal = 1 := by
    have hts := P₁.tsum_coe
    rw [tsum_fintype] at hts
    rw [← ENNReal.toReal_sum (fun I _ ↦ PMF.apply_ne_top P₁ I), hts, ENNReal.toReal_one]
  have hP0_all :
      ∑ I : (∀ t : Fin det.numMeasurements, (det.step t).Outcome), (P₀ I).toReal = 1 := by
    have hts := P₀.tsum_coe
    rw [tsum_fintype] at hts
    rw [← ENNReal.toReal_sum (fun I _ ↦ PMF.apply_ne_top P₀ I), hts, ENNReal.toReal_one]
  have hgap : (1 / 3 : ℝ) ≤ (∑ I, if I ∈ E then (P₀ I).toReal else 0) -
      (∑ I, if I ∈ E then (P₁ I).toReal else 0) := by
    have havg : (4 / 3 : ℝ) ≤ (P₀.toOuterMeasure E).toReal + (P₁.toOuterMeasure Em).toReal := by
      simp only [Fin.sum_univ_two, pair, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Nat.cast_ofNat] at hω₀
      linarith only [hω₀]
    have hEm_le : (∑ I, if I ∈ Em then (P₁ I).toReal else 0) +
        (∑ I, if I ∈ E then (P₁ I).toReal else 0) ≤ 1 := by
      rw [← Finset.sum_add_distrib, ← hP1_all]
      refine Finset.sum_le_sum fun I _ ↦ ?_
      by_cases h1 : I ∈ E <;> by_cases h2 : I ∈ Em
      · exact False.elim (Set.disjoint_left.mp hdisj h1 h2)
      · simp [h1, h2]
      · simp [h1, h2]
      · simp [h1, h2, ENNReal.toReal_nonneg]
    rw [hP0_sum, hP1_sum] at havg
    linarith only [havg, hEm_le]
  -- Step 4: Per-step perturbation and chi-square bound `≤ exp(20 ε²)`
  have hstep_pert : ∀ (t : Fin det.numMeasurements) (i : (det.step t).Outcome),
      let step := det.step t
      let q := ((step.outcomePMF dep) i).toReal
      let p0 := ((step.outcomePMF Np) i).toReal
      let p1 := ((step.outcomePMF Nm) i).toReal
      p0 + p1 = 2 * q ∧ |p0 - q| ≤ 2 * ε * q := fun t i ↦ by
    intro step q p0 p1
    have hprob : ∀ N : QuantumChannel din dout,
        ((step.outcomePMF N) i).toReal =
          (step.povm.effect i * tensorIdMap (Fin step.ancillaDim) N.toLinearMap
            step.inputState).trace.re := fun N ↦ by
      rw [AncillaMeasurementStep.outcomePMF_apply_toReal]
      rfl
    dsimp only [p0, p1, q]
    rw [hprob Np, hprob Nm, hprob dep]
    -- Decompose `step.povm.effect i` spectrally into rank-1 vectors `φ_k`
    have hH := (step.povm.posSemidef i).isHermitian
    have htr_spec : ∀ L : Matrix (Fin din) (Fin din) ℂ →ₗ[ℂ] Matrix (Fin dout) (Fin dout) ℂ,
        (step.povm.effect i * tensorIdMap (Fin step.ancillaDim) L step.inputState).trace.re =
        ∑ k : Fin step.ancillaDim × Fin dout, hH.eigenvalues k *
          (star (hH.eigenvectorBasis k).ofLp ⬝ᵥ
            (tensorIdMap (Fin step.ancillaDim) L step.inputState).mulVec
              (hH.eigenvectorBasis k).ofLp).re := fun L ↦ by
      have hE : step.povm.effect i = ∑ k : Fin step.ancillaDim × Fin dout,
          (hH.eigenvalues k : ℝ) • pureState (hH.eigenvectorBasis k) := by
        ext a b
        have hs := congrFun (congrFun hH.spectral_theorem a) b
        rw [Unitary.conjStarAlgAut_apply] at hs
        rw [Matrix.sum_apply, hs]
        simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.star_apply,
          pureState_apply, Complex.real_smul, mul_ite, mul_zero, Finset.sum_ite_eq',
          Finset.mem_univ, ite_true]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [hH.eigenvectorUnitary_apply a k, hH.eigenvectorUnitary_apply b k]
        simp only [Function.comp_apply, RCLike.ofReal_eq_complex_ofReal]
        ring
      conv_lhs => rw [hE]
      rw [Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Matrix.smul_mul, Matrix.trace_smul, Complex.real_smul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      congr 1
      have htr : (pureState (hH.eigenvectorBasis k) *
          tensorIdMap (Fin step.ancillaDim) L step.inputState).trace =
          star (hH.eigenvectorBasis k).ofLp ⬝ᵥ
            (tensorIdMap (Fin step.ancillaDim) L step.inputState).mulVec
              (hH.eigenvectorBasis k).ofLp := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, pureState_apply,
          dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
      rw [htr]
    rw [htr_spec Np.toLinearMap, htr_spec Nm.toLinearMap, htr_spec dep.toLinearMap]
    have hsum_choi : choiState Np + choiState Nm = (2 : ℂ) • choiState dep := by
      rw [choiState_ofChoiState, choiState_ofChoiState, choiState_depolarizingChannel hdout_pos]
      ext ⟨a, y⟩ ⟨b, y'⟩
      simp only [Matrix.add_apply, smallDimChoiState, kroneckerMap_apply, Matrix.smul_apply,
        Matrix.one_apply, Matrix.diagonal_apply, smul_eq_mul, Prod.mk.injEq]
      by_cases hab : a = b <;> by_cases hy : y = y'
      · subst hab; subst hy; simp only [ite_true, and_self, mul_one]
        push_cast; field_simp [hdin_r.ne', hdout_r.ne']; ring
      · simp [hab, hy]
      · simp [hab, hy]
      · simp [hab, hy]
    have hloew : ((2 * ε : ℝ) • choiState dep + (choiState Np - choiState dep)).PosSemidef ∧
        ((2 * ε : ℝ) • choiState dep - (choiState Np - choiState dep)).PosSemidef := by
      rw [choiState_ofChoiState, choiState_depolarizingChannel hdout_pos]
      have hdiag : ∀ s : ℝ, |s| = 1 →
          ((2 * ε : ℝ) • (((din : ℂ) * (dout : ℂ))⁻¹ •
              (1 : Matrix (Fin din × Fin dout) (Fin din × Fin dout) ℂ)) +
            s • (smallDimChoiState din dout (2 * ε) -
              ((din : ℂ) * (dout : ℂ))⁻¹ •
                (1 : Matrix (Fin din × Fin dout) (Fin din × Fin dout) ℂ))).PosSemidef :=
        fun s hs ↦ by
          have heq : (2 * ε : ℝ) • (((din : ℂ) * (dout : ℂ))⁻¹ •
                (1 : Matrix (Fin din × Fin dout) (Fin din × Fin dout) ℂ)) +
              s • (smallDimChoiState din dout (2 * ε) -
                ((din : ℂ) * (dout : ℂ))⁻¹ •
                  (1 : Matrix (Fin din × Fin dout) (Fin din × Fin dout) ℂ)) =
              Matrix.diagonal (fun p : Fin din × Fin dout ↦
                (((2 * ε / ((din * dout : ℕ) : ℝ) *
                  (1 + s * balancedSign dout p.2)) : ℝ) : ℂ)) := by
            ext ⟨a, y⟩ ⟨b, y'⟩
            simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
              smallDimChoiState, kroneckerMap_apply, Matrix.diagonal_apply, Complex.real_smul,
              smul_eq_mul, Prod.mk.injEq]
            by_cases hab : a = b <;> by_cases hy : y = y'
            · subst hab; subst hy
              simp only [ite_true, and_self, mul_one, Nat.cast_mul]
              push_cast; field_simp [hdin_r.ne', hdout_r.ne']; ring
            · simp [hab, hy]
            · simp [hab, hy]
            · simp [hab, hy]
          rw [heq, Matrix.posSemidef_diagonal_iff]
          intro p; rw [Complex.nonneg_iff]; refine ⟨?_, rfl⟩
          have hb := balancedSign_abs_le_one dout p.2
          have hprod : -1 ≤ s * balancedSign dout p.2 := by
            have hle : |s * balancedSign dout p.2| ≤ 1 := by
              rw [abs_mul, hs, one_mul]; exact hb
            exact (abs_le.mp hle).1
          exact mul_nonneg (by positivity) (by linarith only [hprod])
      refine ⟨by simpa using hdiag 1 (by norm_num), ?_⟩
      have hneg := hdiag (-1) (by norm_num)
      rwa [neg_one_smul, ← sub_eq_add_neg] at hneg
    refine ⟨?_, ?_⟩
    · rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      let φ := (hH.eigenvectorBasis k).ofLp
      have h1 : (star φ ⬝ᵥ (tensorIdMap (Fin step.ancillaDim) Np.toLinearMap
            step.inputState).mulVec φ).re +
          (star φ ⬝ᵥ (tensorIdMap (Fin step.ancillaDim) Nm.toLinearMap
            step.inputState).mulVec φ).re =
          2 * (star φ ⬝ᵥ (tensorIdMap (Fin step.ancillaDim) dep.toLinearMap
            step.inputState).mulVec φ).re := by
        rw [quadForm_tensorIdMap_eq_trace_probeChoiMat hdin_pos,
          quadForm_tensorIdMap_eq_trace_probeChoiMat hdin_pos,
          quadForm_tensorIdMap_eq_trace_probeChoiMat hdin_pos,
          ← choiState_eq_choiMatrix, ← choiState_eq_choiMatrix, ← choiState_eq_choiMatrix,
          ← Complex.add_re, ← Matrix.trace_add, ← Matrix.add_mul, hsum_choi,
          Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
          Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
      change hH.eigenvalues k * _ + hH.eigenvalues k * _ = 2 * (hH.eigenvalues k * _)
      rw [← mul_add, h1]; ring
    · rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
      let φ := (hH.eigenvectorBasis k).ofLp
      have heig_nn : 0 ≤ hH.eigenvalues k := (step.povm.posSemidef i).eigenvalues_nonneg k
      have hsub_k : hH.eigenvalues k * (star φ ⬝ᵥ (tensorIdMap (Fin step.ancillaDim)
            Np.toLinearMap step.inputState).mulVec φ).re -
          hH.eigenvalues k * (star φ ⬝ᵥ (tensorIdMap (Fin step.ancillaDim)
            dep.toLinearMap step.inputState).mulVec φ).re =
          hH.eigenvalues k * (((choiState Np - choiState dep) *
            probeChoiMat step.inputState φ).trace.re) := by
        rw [quadForm_tensorIdMap_eq_trace_probeChoiMat hdin_pos,
          quadForm_tensorIdMap_eq_trace_probeChoiMat hdin_pos,
          ← choiState_eq_choiMatrix, ← choiState_eq_choiMatrix,
          Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re]
        ring
      rw [hsub_k, abs_mul, abs_of_nonneg heig_nn]
      have hS := probeChoiMat_posSemidef step.isDensityMatrix_input.posSemidef φ
      have hlo := posSemidef_trace_mul_nonneg hloew.1 hS
      have hhi := posSemidef_trace_mul_nonneg hloew.2 hS
      rw [Matrix.add_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul,
        Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero] at hlo
      rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.trace_sub, Matrix.trace_smul,
        Complex.sub_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero] at hhi
      have habs_tr : |((choiState Np - choiState dep) * probeChoiMat step.inputState φ).trace.re| ≤
          (2 * ε) * (choiState dep * probeChoiMat step.inputState φ).trace.re :=
        abs_le.mpr ⟨by linarith only [hlo], by linarith only [hhi]⟩
      rw [quadForm_tensorIdMap_eq_trace_probeChoiMat hdin_pos, ← choiState_eq_choiMatrix]
      have := mul_le_mul_of_nonneg_left habs_tr heig_nn
      linarith only [this]
  -- Per-step chi-square bound `∑ i, p0^2 / p1 ≤ exp(20 ε²)` and absolute continuity
  have hstep_chi : ∀ t : Fin det.numMeasurements,
      (∀ i, (((det.step t).outcomePMF Nm) i).toReal = 0 →
        (((det.step t).outcomePMF Np) i).toReal = 0) ∧
      ∑ i : (det.step t).Outcome,
        (((det.step t).outcomePMF Np) i).toReal ^ 2 /
          (((det.step t).outcomePMF Nm) i).toReal ≤ Real.exp (20 * ε ^ 2) := fun t ↦ by
    let step := det.step t
    let q : step.Outcome → ℝ := fun i ↦ ((step.outcomePMF dep) i).toReal
    let p0 : step.Outcome → ℝ := fun i ↦ ((step.outcomePMF Np) i).toReal
    let p1 : step.Outcome → ℝ := fun i ↦ ((step.outcomePMF Nm) i).toReal
    have hq_nn : ∀ i, 0 ≤ q i := fun _ ↦ ENNReal.toReal_nonneg
    have hq_sum : ∑ i, q i = 1 := by
      have hts := (step.outcomePMF dep).tsum_coe; rw [tsum_fintype] at hts
      rw [← ENNReal.toReal_sum (fun i _ ↦ PMF.apply_ne_top _ i), hts, ENNReal.toReal_one]
    have hp0_sum : ∑ i, p0 i = 1 := by
      have hts := (step.outcomePMF Np).tsum_coe; rw [tsum_fintype] at hts
      rw [← ENNReal.toReal_sum (fun i _ ↦ PMF.apply_ne_top _ i), hts, ENNReal.toReal_one]
    refine ⟨fun i hp1_0 ↦ ?_, ?_⟩
    · obtain ⟨hadd, hbd⟩ := hstep_pert t i
      change p0 i + p1 i = 2 * q i at hadd
      change |p0 i - q i| ≤ 2 * ε * q i at hbd
      have hq0 : q i = 0 := by
        have h1 : p1 i = q i - (p0 i - q i) := by linarith only [hadd]
        have h2 : p0 i - q i ≤ 2 * ε * q i := (abs_le.mp hbd).2
        nlinarith only [hp1_0, h1, h2, hq_nn i, hε1]
      rw [hq0, mul_zero] at hbd
      have := abs_nonpos_iff.mp hbd
      linarith only [this, hq0]
    · have hterm : ∀ i : step.Outcome,
          p0 i ^ 2 / p1 i ≤ q i + 3 * (p0 i - q i) + 20 * ε ^ 2 * q i := fun i ↦ by
        obtain ⟨hadd, hbd⟩ := hstep_pert t i
        change p0 i + p1 i = 2 * q i at hadd
        change |p0 i - q i| ≤ 2 * ε * q i at hbd
        rcases eq_or_lt_of_le (hq_nn i) with hq0 | hq_pos
        · rw [← hq0, mul_zero] at hbd
          have ha0 : p0 i - 0 = 0 := abs_nonpos_iff.mp hbd
          have hp00 : p0 i = 0 := by linarith only [ha0]
          rw [hp00, ← hq0]; norm_num
        · let a := p0 i - q i
          have hp0_eq : p0 i = q i + a := by dsimp only [a]; ring
          have hp1_eq : p1 i = q i - a := by dsimp only [a]; linarith only [hadd]
          have ha_le : |a| ≤ (1 / 8 : ℝ) * q i := by
            have := hbd; nlinarith only [this, hε1, hq_pos]
          have hp1_pos : (7 / 8 : ℝ) * q i ≤ p1 i := by
            have := (abs_le.mp ha_le).2; linarith only [hp1_eq, this]
          have hp1_gt0 : 0 < p1 i := by nlinarith only [hp1_pos, hq_pos]
          rw [div_le_iff₀ hp1_gt0]
          have ha_sq : a ^ 2 ≤ 4 * ε ^ 2 * (q i) ^ 2 := by
            have h1 : |a| ^ 2 ≤ (2 * ε * q i) ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg a) hbd 2
            rw [sq_abs] at h1; linarith only [h1]
          have hsimp : (q i + 3 * a + 20 * ε ^ 2 * q i) * p1 i - p0 i ^ 2 =
              20 * ε ^ 2 * q i * p1 i - 4 * a ^ 2 := by
            rw [hp0_eq, hp1_eq]; ring
          have hpos_diff : 0 ≤ 20 * ε ^ 2 * q i * p1 i - 4 * a ^ 2 := by
            have h1 : (7 / 8 : ℝ) * (20 * ε ^ 2 * q i ^ 2) ≤ 20 * ε ^ 2 * q i * p1 i := by
              have hc : 0 ≤ 20 * ε ^ 2 * q i := by positivity
              calc (7 / 8 : ℝ) * (20 * ε ^ 2 * q i ^ 2)
                  = (20 * ε ^ 2 * q i) * ((7 / 8 : ℝ) * q i) := by ring
                _ ≤ (20 * ε ^ 2 * q i) * p1 i := mul_le_mul_of_nonneg_left hp1_pos hc
            nlinarith only [h1, ha_sq]
          linarith only [hsimp, hpos_diff]
      calc ∑ i : step.Outcome, p0 i ^ 2 / p1 i
          ≤ ∑ i : step.Outcome, (q i + 3 * (p0 i - q i) + 20 * ε ^ 2 * q i) :=
            Finset.sum_le_sum fun i _ ↦ hterm i
        _ = 1 + 20 * ε ^ 2 := by
            simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
              hq_sum, hp0_sum]
            ring
        _ ≤ Real.exp (20 * ε ^ 2) := by linarith only [Real.add_one_le_exp (20 * ε ^ 2)]
  -- Step 5: Product chi-square bound and Cauchy–Schwarz
  have hac : ∀ I : (∀ t : Fin det.numMeasurements, (det.step t).Outcome),
      (P₁ I).toReal = 0 → (P₀ I).toReal = 0 := fun I hI1 ↦ by
    have hP1_prod : (P₁ I).toReal =
        ∏ t : Fin det.numMeasurements, (((det.step t).outcomePMF Nm) (I t)).toReal := by
      simp only [P₁, NonAdaptiveAncillaAlg.transcriptPMF_apply, ENNReal.toReal_prod]
    have hP0_prod : (P₀ I).toReal =
        ∏ t : Fin det.numMeasurements, (((det.step t).outcomePMF Np) (I t)).toReal := by
      simp only [P₀, NonAdaptiveAncillaAlg.transcriptPMF_apply, ENNReal.toReal_prod]
    rw [hP1_prod, Finset.prod_eq_zero_iff] at hI1
    rcases hI1 with ⟨t, _, ht0⟩
    rw [hP0_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ t) ((hstep_chi t).1 (I t) ht0)
  have hchi_prod : ∑ I : (∀ t : Fin det.numMeasurements, (det.step t).Outcome),
      (P₀ I).toReal ^ 2 / (P₁ I).toReal ≤
      Real.exp (20 * (det.numMeasurements : ℝ) * ε ^ 2) := by
    have hfac : ∑ I : (∀ t : Fin det.numMeasurements, (det.step t).Outcome),
        (P₀ I).toReal ^ 2 / (P₁ I).toReal =
        ∏ t : Fin det.numMeasurements, ∑ i : (det.step t).Outcome,
          (((det.step t).outcomePMF Np) i).toReal ^ 2 /
            (((det.step t).outcomePMF Nm) i).toReal := by
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun I _ ↦ ?_
      simp only [P₀, P₁, NonAdaptiveAncillaAlg.transcriptPMF_apply,
        ENNReal.toReal_prod, Finset.prod_pow, Finset.prod_div_distrib]
    rw [hfac]
    calc ∏ t : Fin det.numMeasurements, ∑ i : (det.step t).Outcome,
            (((det.step t).outcomePMF Np) i).toReal ^ 2 /
              (((det.step t).outcomePMF Nm) i).toReal
        ≤ ∏ _t : Fin det.numMeasurements, Real.exp (20 * ε ^ 2) := by
          have hprod_le : ∀ (s : Finset (Fin det.numMeasurements)),
              ∏ t ∈ s, ∑ i : (det.step t).Outcome,
                (((det.step t).outcomePMF Np) i).toReal ^ 2 /
                  (((det.step t).outcomePMF Nm) i).toReal ≤
              ∏ _t ∈ s, Real.exp (20 * ε ^ 2) := by
            intro s
            induction s using Finset.induction_on with
            | empty => simp
            | @insert t s ht ih =>
              rw [Finset.prod_insert ht, Finset.prod_insert ht]
              exact mul_le_mul (hstep_chi t).2 ih
                (Finset.prod_nonneg fun u _ ↦ Finset.sum_nonneg fun i _ ↦
                  div_nonneg (sq_nonneg _) ENNReal.toReal_nonneg)
                (Real.exp_pos _).le
          exact hprod_le Finset.univ
      _ = Real.exp (20 * (det.numMeasurements : ℝ) * ε ^ 2) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]
          congr 1; ring
  -- Cauchy–Schwarz: `(2 * (P₀(E) - P₁(E)))² ≤ (∑_I |P₀ I - P₁ I|)² ≤ χ²(P₀ ‖ P₁) - 1`
  have hL1_ge : (2 / 3 : ℝ) ≤
      ∑ I : (∀ t : Fin det.numMeasurements, (det.step t).Outcome),
        |(P₀ I).toReal - (P₁ I).toReal| := by
    have hcompl_gap : (∑ I, if I ∉ E then (P₁ I).toReal else 0) -
        (∑ I, if I ∉ E then (P₀ I).toReal else 0) =
        (∑ I, if I ∈ E then (P₀ I).toReal else 0) -
          (∑ I, if I ∈ E then (P₁ I).toReal else 0) := by
      have h0 : (∑ I, if I ∈ E then (P₀ I).toReal else 0) +
          (∑ I, if I ∉ E then (P₀ I).toReal else 0) = 1 := by
        rw [← Finset.sum_add_distrib, ← hP0_all]
        exact Finset.sum_congr rfl fun I _ ↦ by by_cases h : I ∈ E <;> simp [h]
      have h1 : (∑ I, if I ∈ E then (P₁ I).toReal else 0) +
          (∑ I, if I ∉ E then (P₁ I).toReal else 0) = 1 := by
        rw [← Finset.sum_add_distrib, ← hP1_all]
        exact Finset.sum_congr rfl fun I _ ↦ by by_cases h : I ∈ E <;> simp [h]
      linarith only [h0, h1]
    have hsplit : ∑ I : (∀ t : Fin det.numMeasurements, (det.step t).Outcome),
        |(P₀ I).toReal - (P₁ I).toReal| =
        (∑ I, if I ∈ E then |(P₀ I).toReal - (P₁ I).toReal| else 0) +
        (∑ I, if I ∉ E then |(P₀ I).toReal - (P₁ I).toReal| else 0) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun I _ ↦ by by_cases h : I ∈ E <;> simp [h]
    have h1 : (∑ I, if I ∈ E then (P₀ I).toReal else 0) -
        (∑ I, if I ∈ E then (P₁ I).toReal else 0) ≤
        ∑ I, if I ∈ E then |(P₀ I).toReal - (P₁ I).toReal| else 0 := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun I _ ↦ by
        by_cases h : I ∈ E
        · simp only [h, ite_true]; exact le_abs_self _
        · simp [h]
    have h2 : (∑ I, if I ∉ E then (P₁ I).toReal else 0) -
        (∑ I, if I ∉ E then (P₀ I).toReal else 0) ≤
        ∑ I, if I ∉ E then |(P₀ I).toReal - (P₁ I).toReal| else 0 := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun I _ ↦ by
        by_cases h : I ∈ E
        · simp [h]
        · simp only [h, not_false_eq_true, ite_true]
          rw [abs_sub_comm]
          exact le_abs_self _
    linarith only [hgap, hcompl_gap, hsplit, h1, h2]
  have hcs : (∑ I : (∀ t : Fin det.numMeasurements, (det.step t).Outcome),
        |(P₀ I).toReal - (P₁ I).toReal|) ^ 2 ≤
      (∑ I, (P₀ I).toReal ^ 2 / (P₁ I).toReal) - 1 := by
    let f : (∀ t : Fin det.numMeasurements, (det.step t).Outcome) → ℝ := fun I ↦
      |(P₀ I).toReal - (P₁ I).toReal| / Real.sqrt (P₁ I).toReal
    let g : (∀ t : Fin det.numMeasurements, (det.step t).Outcome) → ℝ := fun I ↦
      Real.sqrt (P₁ I).toReal
    have hprod_eq : ∀ I, f I * g I = |(P₀ I).toReal - (P₁ I).toReal| := fun I ↦ by
      dsimp only [f, g]
      rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := P₁ I)) with h0 | hpos
      · have hp0 := hac I h0.symm
        rw [← h0, hp0, sub_self, abs_zero, zero_div, zero_mul]
      · exact div_mul_cancel₀ _ (Real.sqrt_pos.mpr hpos).ne'
    have hsq_f : ∑ I, f I ^ 2 = (∑ I, (P₀ I).toReal ^ 2 / (P₁ I).toReal) - 1 := by
      have hterm : ∀ I, f I ^ 2 =
          (P₀ I).toReal ^ 2 / (P₁ I).toReal - 2 * (P₀ I).toReal + (P₁ I).toReal := fun I ↦ by
        dsimp only [f]
        rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := P₁ I)) with h0 | hpos
        · have hp0 := hac I h0.symm
          rw [← h0, hp0]; norm_num
        · rw [div_pow, sq_abs, Real.sq_sqrt hpos.le]
          field_simp [hpos.ne']; ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        hP0_all, hP1_all]
      ring
    have hsq_g : ∑ I, g I ^ 2 = 1 := by
      simp_rw [g, Real.sq_sqrt ENNReal.toReal_nonneg]
      exact hP1_all
    have hbound := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f g
    simp_rw [hprod_eq] at hbound
    rw [hsq_f, hsq_g, mul_one] at hbound
    exact hbound
  have hexp_ge : (13 / 9 : ℝ) ≤ Real.exp (20 * (det.numMeasurements : ℝ) * ε ^ 2) := by
    have hsq : (4 / 9 : ℝ) ≤ (∑ I, |(P₀ I).toReal - (P₁ I).toReal|) ^ 2 := by
      nlinarith only [hL1_ge]
    linarith only [hsq, hcs, hchi_prod]
  -- Finish via `1 - x ≤ exp (-x) ≤ 9 / 13 ⇒ x ≥ 4 / 13`
  let x : ℝ := 20 * (det.numMeasurements : ℝ) * ε ^ 2
  have h1mx : 1 - x ≤ 9 / 13 := by
    calc 1 - x ≤ Real.exp (-x) := by linarith only [Real.add_one_le_exp (-x)]
      _ = (Real.exp x)⁻¹ := Real.exp_neg x
      _ ≤ (13 / 9 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hexp_ge
      _ = 9 / 13 := by norm_num
  have h413 : (4 / 13 : ℝ) ≤ 20 * (alg.numMeasurements : ℝ) * ε ^ 2 := by
    dsimp only [x] at h1mx; rw [hN_eq] at h1mx; linarith only [h1mx]
  rw [div_le_iff₀ (by positivity)]
  linarith only [h413]

end SmallDimensionLowerBound

section MainTheorem

/-- **Theorem 2.1 (`thm:lb`, `main.tex:257-263`) — randomized non-adaptive ancilla-assisted
lower bound**: there exists an absolute constant `c > 0` (explicitly `c = 1 / 50000000000`)
such that for all `1 ≤ din`, `4 ≤ dout`, and `0 < ε ≤ 1/16`, every `1/3`-correct randomized
non-adaptive ancilla-assisted process tomography algorithm in diamond distance requires at least
`c * din³ * dout³ / ε²` incoherent measurements. -/
theorem lower_bound_diamond_randomized :
    ∃ c : ℝ, 0 < c ∧ ∀ {din dout : ℕ}, 1 ≤ din → 4 ≤ dout →
      ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 / 16 →
        ∀ (alg : RandomizedNonAdaptiveAncillaAlg din dout),
          alg.IsCorrect ε →
            c * (din : ℝ) ^ 3 * (dout : ℝ) ^ 3 / ε ^ 2 ≤ (alg.numMeasurements : ℝ) := by
  refine ⟨1 / 50000000000, by norm_num, ?_⟩
  intro din dout hdin hdout ε hε0 hε1 alg hcorr
  let D : ℕ := din * dout
  have hD_cast : (D : ℝ) = (din : ℝ) * (dout : ℝ) := Nat.cast_mul din dout
  have hD3 : (din : ℝ) ^ 3 * (dout : ℝ) ^ 3 = (D : ℝ) ^ 3 := by rw [hD_cast]; ring
  by_cases hD900 : 900 ≤ D
  · -- Large-dimension regime (`D ≥ 900`): universal clamped-GUE family + Fano + Lemma 2.4
    have hdin_pos : 0 < din := by omega
    have hdout_pos : 0 < dout := by omega
    have hD_pos : (0 : ℝ) < D := Nat.cast_pos.mpr (by omega)
    have hD900_r : (900 : ℝ) ≤ D := by exact_mod_cast hD900
    let M : ℕ := Nat.floor (Real.exp ((D : ℝ) ^ 2 / 15000))
    let dep := depolarizingChannel din dout hdout_pos
    obtain ⟨hM_ge, hM1, ch, hsep, hpert, hmom⟩ :=
      exists_universal_clampedGUE_family hdin hdout hD900 hε0 hε1
    have hM_pos_nat : 0 < M := Nat.lt_of_lt_of_le Nat.zero_lt_one hM1
    have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM_pos_nat
    -- Step 1: Extract a deterministic seed `ω₀` with average success ≥ 2/3 on `ch`
    obtain ⟨ω₀, hω₀⟩ := exists_good_seed_for_family hM_pos_nat alg hcorr ch
    let det := alg.strategy ω₀
    have hN_eq : det.numMeasurements = alg.numMeasurements := alg.numMeasurements_eq ω₀
    classical
    -- Minimum-diamond-distance decoder `g(I)` recovering `x` whenever `d_◇(ch x, est I) ≤ ε`
    let g : (∀ t : Fin det.numMeasurements, (det.step t).Outcome) → Fin M := fun I ↦
      if h : ∃ x : Fin M, diamondDist (ch x) (det.estimate I) ≤ ε
      then Classical.choose h else ⟨0, hM_pos_nat⟩
    have hg_rec : ∀ (x : Fin M) (I : ∀ t : Fin det.numMeasurements, (det.step t).Outcome),
        diamondDist (ch x) (det.estimate I) ≤ ε → g I = x := fun x I hx ↦ by
      have hex : ∃ y : Fin M, diamondDist (ch y) (det.estimate I) ≤ ε := ⟨x, hx⟩
      dsimp only [g]
      simp only [hex, ↓reduceDIte]
      by_contra hne
      have hspec := Classical.choose_spec hex
      have htri := diamondDist_triangle (ch (Classical.choose hex)) (det.estimate I) (ch x)
      rw [diamondDist_comm (det.estimate I) (ch x)] at htri
      have hgt := hsep (Classical.choose hex) x hne
      linarith only [hspec, hx, htri, hgt]
    -- Step 2: Fano's inequality lower bound `(2/3) log M - log 2 ≤ I(X : I)`
    let joint := channelTranscriptJoint hM_pos_nat ch det
    have hpmf_le_one : ∀ {α : Type} (p : PMF α) (s : Set α), p.toOuterMeasure s ≤ 1 := by
      intro α p s
      calc p.toOuterMeasure s ≤ p.toOuterMeasure Set.univ :=
            p.toOuterMeasure.mono (Set.subset_univ s)
        _ = 1 := by simp [PMF.toOuterMeasure_apply, p.tsum_coe]
    have hdec_err : (joint.toOuterMeasure {z | g z.2 ≠ z.1}).toReal ≤ 1 / 3 := by
      have hsucc : (2 / 3 : ℝ) ≤ (joint.toOuterMeasure {z | g z.2 = z.1}).toReal := by
        have hprob : joint.toOuterMeasure {z | g z.2 = z.1} =
            ((M : ℝ≥0∞)⁻¹) * ∑ x : Fin M,
              (det.transcriptPMF (ch x)).toOuterMeasure {I | g I = x} := by
          rw [PMF.toOuterMeasure_apply, tsum_fintype, Fintype.sum_prod_type]
          simp_rw [PMF.toOuterMeasure_apply, tsum_fintype, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          refine Finset.sum_congr rfl fun I _ ↦ ?_
          by_cases h : g I = x
          · simp [h, joint, channelTranscriptJoint_apply]
          · simp [h]
        have hLHS_eq : (joint.toOuterMeasure {z | g z.2 = z.1}).toReal =
            (M : ℝ)⁻¹ * ∑ x : Fin M,
              ((det.transcriptPMF (ch x)).toOuterMeasure {I | g I = x}).toReal := by
          rw [hprob, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
            ENNReal.toReal_sum (fun x _ ↦
              ne_top_of_le_ne_top ENNReal.one_ne_top (hpmf_le_one _ _))]
        rw [hLHS_eq]
        refine hω₀.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ ↦ ?_)
          (inv_nonneg.mpr hM_pos.le))
        exact ENNReal.toReal_mono
          (ne_top_of_le_ne_top ENNReal.one_ne_top (hpmf_le_one _ _))
          ((det.transcriptPMF (ch x)).toOuterMeasure.mono fun I hI ↦ hg_rec x I hI)
      have hcompl : (joint.toOuterMeasure {z | g z.2 ≠ z.1}).toReal +
          (joint.toOuterMeasure {z | g z.2 = z.1}).toReal = 1 := by
        have h1 : joint.toOuterMeasure {z | g z.2 ≠ z.1} +
            joint.toOuterMeasure {z | g z.2 = z.1} = 1 := by
          simp only [PMF.toOuterMeasure_apply, tsum_fintype]
          rw [← Finset.sum_add_distrib]
          have hsum1 : ∑ z, joint z = 1 := by
            have := joint.tsum_coe; rwa [tsum_fintype] at this
          rw [← hsum1]
          exact Finset.sum_congr rfl fun z _ ↦ by
            by_cases h : g z.2 = z.1 <;> simp [h]
        have hfin1 := ne_top_of_le_ne_top ENNReal.one_ne_top
          (hpmf_le_one joint {z | g z.2 ≠ z.1})
        have hfin2 := ne_top_of_le_ne_top ENNReal.one_ne_top
          (hpmf_le_one joint {z | g z.2 = z.1})
        rw [← ENNReal.toReal_add hfin1 hfin2, h1, ENNReal.toReal_one]
      linarith only [hsucc, hcompl]
    have hfano : (2 / 3 : ℝ) * Real.log M - Real.log 2 ≤ mutualInfoNats joint :=
      fano_mutualInfoNats_one_third hM_pos_nat joint
        (channelTranscriptJoint_map_fst hM_pos_nat ch det) g hdec_err
    -- Step 3: Upper bound `mutualInfoNats joint ≤ 972 * N * ε² / D` via Lemma 2.4
    have hI_upper : mutualInfoNats joint ≤
        972 * (det.numMeasurements : ℝ) * ε ^ 2 / (D : ℝ) := by
      calc mutualInfoNats joint
          ≤ mutualInfoNats (channelTranscriptJoint hM_pos_nat ch det.refineRankOne) :=
            mutualInfoNats_le_refineRankOne hM_pos_nat ch det
        _ = ∑ t : Fin det.numMeasurements,
              condMutualInfoNats (stepCondJoint hM_pos_nat ch det.refineRankOne t) :=
            mutualInfoNats_channelTranscriptJoint_eq_sum_cond hM_pos_nat ch det.refineRankOne
        _ ≤ ∑ _t : Fin det.numMeasurements, 972 * ε ^ 2 / (D : ℝ) := by
            refine Finset.sum_le_sum fun t _ ↦ ?_
            let step := det.step t
            have hstep := condMutualInfoNats_step_refineRankOne_le_six hM_pos_nat hdout_pos ch det t
              (fun x φ ↦ hpert step.isDensityMatrix_input.posSemidef x φ)
            refine hstep.trans ?_
            let lam : step.Outcome × (Fin step.ancillaDim × Fin dout) → ℝ := fun p ↦
              step.refineRankOne.povm.densityProb
                (tensorIdMap (Fin step.ancillaDim) dep.toLinearMap step.inputState) p
            let Phi : Fin M → step.Outcome × (Fin step.ancillaDim × Fin dout) → ℝ := fun x p ↦
              let φ := ((step.povm.posSemidef p.1).isHermitian.eigenvectorBasis p.2).ofLp
              (star φ ⬝ᵥ (tensorIdMap (Fin step.ancillaDim) ((ch x).toLinearMap - dep.toLinearMap)
                  step.inputState).mulVec φ).re /
              (star φ ⬝ᵥ (tensorIdMap (Fin step.ancillaDim) dep.toLinearMap
                  step.inputState).mulVec φ).re
            have hlam_nn : ∀ p, 0 ≤ lam p := fun p ↦
              POVM.densityProb_nonneg _
                (dep.isDensityMatrix_tensorIdMap step.isDensityMatrix_input).posSemidef p
            have hlam_sum : ∑ p, lam p = 1 :=
              (POVM.sum_densityProb step.refineRankOne.povm
                (tensorIdMap (Fin step.refineRankOne.ancillaDim) dep.toLinearMap
                  step.refineRankOne.inputState)).trans
                (by rw [(dep.isDensityMatrix_tensorIdMap
                  step.refineRankOne.isDensityMatrix_input).trace_eq_one, Complex.one_re])
            have hPhi_avg : ∀ p, (M : ℝ)⁻¹ * ∑ x : Fin M, (Phi x p) ^ 2 ≤
                162 * ε ^ 2 / (D : ℝ) := by
              intro p
              rcases p with ⟨o, k⟩
              let φ := ((step.povm.posSemidef o).isHermitian.eigenvectorBasis k).ofLp
              have hd_nn : 0 ≤ (star φ ⬝ᵥ (tensorIdMap (Fin step.ancillaDim) dep.toLinearMap
                  step.inputState).mulVec φ).re :=
                (Complex.nonneg_iff.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp
                  (dep.isDensityMatrix_tensorIdMap step.isDensityMatrix_input).posSemidef).2 φ)).1
              change (M : ℝ)⁻¹ * ∑ x : Fin M,
                  ((star φ ⬝ᵥ (tensorIdMap (Fin step.ancillaDim)
                    ((ch x).toLinearMap - dep.toLinearMap) step.inputState).mulVec φ).re /
                  (star φ ⬝ᵥ (tensorIdMap (Fin step.ancillaDim) dep.toLinearMap
                    step.inputState).mulVec φ).re) ^ 2 ≤ _
              rcases eq_or_lt_of_le hd_nn with hd0 | hd_pos
              · simp only [← hd0, div_zero, zero_pow two_ne_zero, Finset.sum_const_zero, mul_zero]
                positivity
              · simp_rw [div_pow, ← Finset.sum_div, ← mul_div_assoc]
                rw [div_le_iff₀ (sq_pos_of_pos hd_pos)]
                exact hmom step.isDensityMatrix_input.posSemidef φ
            change 6 * ((M : ℝ)⁻¹ * ∑ x : Fin M, ∑ p, lam p * (Phi x p) ^ 2) ≤ _
            rw [Finset.sum_comm, Finset.mul_sum]
            calc 6 * ∑ p, (M : ℝ)⁻¹ * ∑ x : Fin M, lam p * (Phi x p) ^ 2
                = 6 * ∑ p, lam p * ((M : ℝ)⁻¹ * ∑ x : Fin M, (Phi x p) ^ 2) := by
                  congr 1; refine Finset.sum_congr rfl fun p _ ↦ by
                    rw [← Finset.mul_sum]; ring
              _ ≤ 6 * ∑ p, lam p * (162 * ε ^ 2 / (D : ℝ)) :=
                  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ ↦
                    mul_le_mul_of_nonneg_left (hPhi_avg p) (hlam_nn p)) (by norm_num)
              _ = 972 * ε ^ 2 / (D : ℝ) := by
                  rw [← Finset.sum_mul, hlam_sum, one_mul]; ring
        _ = 972 * (det.numMeasurements : ℝ) * ε ^ 2 / (D : ℝ) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    -- Step 4: Combine `(2/3) log M - log 2 ≥ D² / 30000` with `≤ 972 N ε² / D`
    have hlogM : (D : ℝ) ^ 2 / 30000 ≤ (2 / 3 : ℝ) * Real.log M - Real.log 2 := by
      have hfl : Real.exp ((D : ℝ) ^ 2 / 15000) / 2 ≤ (M : ℝ) := by
        have h1 := Nat.sub_one_lt_floor (Real.exp ((D : ℝ) ^ 2 / 15000))
        have h2 : (2 : ℝ) ≤ Real.exp ((D : ℝ) ^ 2 / 15000) := by
          have : (54 : ℝ) ≤ (D : ℝ) ^ 2 / 15000 := by nlinarith only [hD900_r]
          linarith only [Real.add_one_le_exp ((D : ℝ) ^ 2 / 15000), this]
        linarith only [h1, h2]
      have hlog_ge : (D : ℝ) ^ 2 / 15000 - Real.log 2 ≤ Real.log M := by
        have h1 := Real.log_le_log (by positivity) hfl
        rw [Real.log_div (Real.exp_pos _).ne' (by norm_num), Real.log_exp] at h1
        exact h1
      have hlog2_lt : Real.log 2 < 1 := by
        have h1 : (2 : ℝ) < Real.exp 1 := by
          linarith only [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
        have := Real.log_lt_log (by norm_num) h1
        rwa [Real.log_exp] at this
      nlinarith only [hlog_ge, hlog2_lt, hD900_r]
    have hcomb : (D : ℝ) ^ 2 / 30000 ≤ 972 * (alg.numMeasurements : ℝ) * ε ^ 2 / (D : ℝ) := by
      rw [← hN_eq]; exact hlogM.trans (hfano.trans hI_upper)
    rw [div_le_div_iff₀ (by norm_num) hD_pos] at hcomb
    rw [mul_assoc, hD3, div_le_iff₀ (sq_pos_of_pos hε0)]
    nlinarith only [hcomb, sq_nonneg ε, hD_pos]
  · -- Small-dimension regime (`D < 900`): `1 / (65 ε²) ≥ D³ / (50000000000 ε²)`
    have hD_lt : (D : ℝ) < 900 := by exact_mod_cast (not_le.mp hD900)
    have hD_nn : (0 : ℝ) ≤ D := Nat.cast_nonneg D
    have hsmall := smallDim_lower_bound hdin hdout hε0 hε1 alg hcorr
    have hD3_le : (D : ℝ) ^ 3 ≤ 900 ^ 3 := pow_le_pow_left₀ hD_nn hD_lt.le 3
    refine le_trans ?_ hsmall
    rw [mul_assoc, hD3, show (1 : ℝ) / (65 * ε ^ 2) = (1 / 65 : ℝ) / ε ^ 2 by ring]
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg ε)
    have hnum : (1 / 50000000000 : ℝ) * (900 : ℝ) ^ 3 ≤ 1 / 65 := by norm_num
    have hmul : (1 / 50000000000 : ℝ) * (D : ℝ) ^ 3 ≤ (1 / 50000000000 : ℝ) * 900 ^ 3 :=
      mul_le_mul_of_nonneg_left hD3_le (by norm_num)
    linarith only [hmul, hnum]

/-- **Theorem 2.1 (`thm:lb`, `main.tex:257-263`) — deterministic non-adaptive ancilla-assisted
lower bound**: immediate corollary of `lower_bound_diamond_randomized` via
`NonAdaptiveAncillaAlg.toRandomized`. -/
theorem lower_bound_diamond :
    ∃ c : ℝ, 0 < c ∧ ∀ {din dout : ℕ}, 1 ≤ din → 4 ≤ dout →
      ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 / 16 →
        ∀ (alg : NonAdaptiveAncillaAlg din dout),
          alg.IsCorrect ε →
            c * (din : ℝ) ^ 3 * (dout : ℝ) ^ 3 / ε ^ 2 ≤ (alg.numMeasurements : ℝ) := by
  rcases lower_bound_diamond_randomized with ⟨c, hc, hlb⟩
  exact ⟨c, hc, fun {din dout} hdin hdout {ε} hε0 hε1 alg hcorr ↦
    hlb hdin hdout hε0 hε1 alg.toRandomized (alg.isCorrect_toRandomized hcorr)⟩

/-- **Joint non-vacuity witness** on non-degenerate intended-domain dimensions
(`din = 2`, `dout = 4`, `ε = 1 / 16`): `processTomographyAlg` is ancilla-free and `1/3`-correct,
and simultaneously satisfies BOTH the upper bound (`upper_bound_diamond`) AND the lower bound
(`lower_bound_diamond_randomized`). -/
theorem processTomography_bounds_nonvacuous :
    ∃ (alg : RandomizedNonAdaptiveAncillaAlg 2 4) (c : ℝ),
      0 < c ∧
      alg.IsAncillaFree ∧
      alg.IsCorrect (1 / 16) ∧
      c * (2 : ℝ) ^ 3 * (4 : ℝ) ^ 3 / (1 / 16 : ℝ) ^ 2 ≤ (alg.numMeasurements : ℝ) ∧
      (alg.numMeasurements : ℝ) ≤
        9000 * (2 : ℝ) ^ 3 * (4 : ℝ) ^ 3 * Real.log ((2 : ℝ) * 4) / (1 / 16 : ℝ) ^ 2 := by
  obtain ⟨alg, hfree, hcorr, hupper⟩ :=
    upper_bound_diamond (din := 2) (dout := 4) (by norm_num) (by norm_num)
      (ε := 1 / 16) (by norm_num)
  obtain ⟨c, hc, hlb⟩ := lower_bound_diamond_randomized
  exact ⟨alg, c, hc, hfree, hcorr,
    hlb (by norm_num) (by norm_num) (by norm_num) (by norm_num) alg hcorr, hupper⟩

end MainTheorem

end Papers.arxiv_2301_12925
