module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mitchell Rimerman, Nate Strawn, "Numerical
   Approximation of Andrews Plots with Optimal Spatial-Spectral Smoothing", arXiv:2304.13239,
   https://arxiv.org/abs/2304.13239. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_13239.IsometryOptimality
public import Papers.arxiv_2304_13239.SpatialSpectralForm

/-!
# Minimum Mean Quadratic Variation Andrews Plots (`corMMQV`)

This module formalizes Section 2 (`Corollary 1`, `corMMQV`) of Rimerman and Strawn,
*Numerical Approximation of Andrews Plots with Optimal Spatial-Spectral Smoothing*
(`arXiv:2304.13239`, `numericalAndrews.tex`), using standard Lean axioms:

1. **Fourier-multiplier operator `mmqvDiagOp`**: the diagonal operator `A_{k,k} = 4π² k²` on
   `ℓ²(ℤ; ℂ)` corresponding to `-d²/dt²`, its self-adjointness, compact resolvent, ordered discrete
   eigenbasis, and Parseval–Plancherel identity `norm_derivCLM_sq_eq_quadForm`.
2. **Andrews trigonometric modes**: `andrewsConst1`, `andrewsCos1`, `andrewsSin1` and their `L²`
   orthonormality relations on `AddCircle 1`.
3. **Corollary 1 (`corMMQV_lower_bound`, `corMMQV_attained`, `corMMQV_attained_of_pairs`,
   `corMMQV_unique_minimizer`)**: characterization of optimal `L²`-isometries
   `Φ : ℝ^d → AddCircle.Sobolev 1 1` minimizing mean quadratic variation for all `d` (even and odd)
   and `n`, via Fourier sequence embedding into `ℓ²(ℤ; ℂ)` and Andrews trigonometric bases.
-/

public section

noncomputable section

namespace Papers.arxiv_2304_13239

open Complex Filter MeasureTheory Topology
open scoped InnerProductSpace LinearPMap Real

/-- Local real inner-product space structure induced from a complex inner-product space. -/
local instance (priority := low) instAndrewsMMQVComplexToReal {G : Type*}
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] : InnerProductSpace ℝ G :=
  InnerProductSpace.complexToReal

private local instance instAndrewsMMQVFactZeroLtOne : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

section AndrewsMMQV

/-- The Fourier-multiplier operator `A_{k,k} = 4π² k²` on `ℓ²(ℤ; ℂ)` corresponding to
`-d²/dt²`. -/
def mmqvDiagOp : lp (fun _ : ℤ ↦ ℂ) 2 →ₗ.[ℂ] lp (fun _ : ℤ ↦ ℂ) 2 :=
  diagLpZOp (fun k : ℤ ↦ 4 * Real.pi ^ 2 * (k : ℝ) ^ 2)

/-- Definitional expansion of `mmqvDiagOp`. -/
theorem mmqvDiagOp_def :
    mmqvDiagOp = diagLpZOp (fun k : ℤ ↦ 4 * Real.pi ^ 2 * (k : ℝ) ^ 2) := by
  unfold mmqvDiagOp; rfl

theorem mmqvDiagOp_apply (ψ : mmqvDiagOp.domain) (k : ℤ) :
    mmqvDiagOp ψ k = ((4 * Real.pi ^ 2 * (k : ℝ) ^ 2 : ℝ) : ℂ) * (ψ : lp (fun _ : ℤ ↦ ℂ) 2) k := by
  have hmem : (ψ : lp (fun _ : ℤ ↦ ℂ) 2) ∈
      (diagLpZOp (fun k : ℤ ↦ 4 * Real.pi ^ 2 * (k : ℝ) ^ 2)).domain := by
    simpa only [mmqvDiagOp_def] using ψ.2
  have heq : (mmqvDiagOp ψ : lp (fun _ : ℤ ↦ ℂ) 2) =
      diagLpZOp (fun k : ℤ ↦ 4 * Real.pi ^ 2 * (k : ℝ) ^ 2) ⟨ψ.1, hmem⟩ := by
    unfold mmqvDiagOp; rfl
  rw [heq, diagLpZOp_apply]

theorem isFormalAdjoint_mmqvDiagOp : mmqvDiagOp.IsFormalAdjoint mmqvDiagOp :=
  isFormalAdjoint_diagLpZOp _

theorem isSelfAdjoint_mmqvDiagOp : IsSelfAdjoint mmqvDiagOp :=
  isSelfAdjoint_diagLpZOp _

private lemma mmqvEigenvalues_eq (m : ℕ) :
    ((fun k : ℤ ↦ 4 * Real.pi ^ 2 * (k : ℝ) ^ 2) ∘ intEquivNat.symm) m =
      4 * Real.pi ^ 2 * (((m + 1) / 2 : ℕ) : ℝ) ^ 2 := by
  simp only [Function.comp_apply]
  congr 1
  have h : (intEquivNat.symm m : ℝ) ^ 2 = ((intEquivNat.symm m).natAbs : ℝ) ^ 2 := by
    rw [← Int.cast_pow, ← Int.natAbs_sq, Int.cast_pow, Int.cast_natCast]
  rw [h, natAbs_intEquivNat_symm]

private lemma mmqvEigenvalues_mono :
    Monotone ((fun k : ℤ ↦ 4 * Real.pi ^ 2 * (k : ℝ) ^ 2) ∘ intEquivNat.symm) := by
  intro a b hab
  rw [mmqvEigenvalues_eq a, mmqvEigenvalues_eq b]
  have hdiv : ((a + 1) / 2 : ℕ) ≤ (b + 1) / 2 := Nat.div_le_div_right (Nat.add_le_add_right hab 1)
  have hcast : (((a + 1) / 2 : ℕ) : ℝ) ≤ ((b + 1) / 2 : ℕ) := Nat.cast_le.mpr hdiv
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hcast 2) (by positivity)

private lemma mmqvEigenvalues_tendsto :
    Tendsto ((fun k : ℤ ↦ 4 * Real.pi ^ 2 * (k : ℝ) ^ 2) ∘ intEquivNat.symm) atTop atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro B
  obtain ⟨K, hK⟩ := exists_nat_gt (max B 0)
  refine ⟨2 * K, fun m hm ↦ ?_⟩
  rw [mmqvEigenvalues_eq m]
  have hdiv : K ≤ (m + 1) / 2 := by omega
  have hcast : (K : ℝ) ≤ ((m + 1) / 2 : ℕ) := Nat.cast_le.mpr hdiv
  have hsq : (K : ℝ) ^ 2 ≤ (((m + 1) / 2 : ℕ) : ℝ) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg K) hcast 2
  have hK1 : (1 : ℝ) ≤ (K : ℝ) := by
    have : 1 ≤ K := by
      by_contra h0
      have : K = 0 := by omega
      subst this; simp at hK
    exact_mod_cast this
  have hK_sq : (K : ℝ) ≤ (K : ℝ) ^ 2 := by nlinarith
  have hpi : (1 : ℝ) ≤ 4 * Real.pi ^ 2 := by nlinarith [Real.two_le_pi]
  have hB : B < (K : ℝ) := lt_of_le_of_lt (le_max_left B 0) hK
  nlinarith

theorem hasCompactResolvent_mmqvDiagOp : mmqvDiagOp.HasCompactResolvent :=
  hasCompactResolvent_diagLpZOp_of_tendsto mmqvEigenvalues_tendsto

theorem isOrderedEigenbasis_mmqvDiagOp :
    mmqvDiagOp.IsOrderedEigenbasis lpZBasisZigzag
      (fun m ↦ 4 * Real.pi ^ 2 * (((m + 1) / 2 : ℕ) : ℝ) ^ 2) := by
  have heq : ((fun k : ℤ ↦ 4 * Real.pi ^ 2 * (k : ℝ) ^ 2) ∘ intEquivNat.symm) =
      fun m ↦ 4 * Real.pi ^ 2 * (((m + 1) / 2 : ℕ) : ℝ) ^ 2 :=
    funext mmqvEigenvalues_eq
  rw [mmqvDiagOp_def, ← heq]
  exact isOrderedEigenbasis_diagLpZOp_zigzag mmqvEigenvalues_mono mmqvEigenvalues_tendsto

theorem sortedEigenvalue_mmqvDiagOp (m : ℕ) :
    mmqvDiagOp.sortedEigenvalue m = 4 * Real.pi ^ 2 * (((m + 1) / 2 : ℕ) : ℝ) ^ 2 :=
  congrFun (isOrderedEigenbasis_mmqvDiagOp.sortedEigenvalue_eq isFormalAdjoint_mmqvDiagOp) m

theorem memQuadFormDomain_fourierSeqCLM (f : AddCircle.Sobolev 1 1) :
    Summable (fun m : ℕ ↦
      |4 * Real.pi ^ 2 * (((m + 1) / 2 : ℕ) : ℝ) ^ 2| *
        ‖lpZBasisZigzag.repr
          (fourierSeqCLM (AddCircle.Sobolev.inclusion (Nat.zero_le 1) f)) m‖ ^ 2) := by
  have hderiv := AddCircle.Sobolev.hasSum_norm_sq (AddCircle.Sobolev.derivCLM 1 f)
  simp only [AddCircle.Sobolev.derivWeightSq_zero_order, mul_one, one_mul,
    AddCircle.Sobolev.coeff_derivCLM, Complex.ofReal_one, div_one] at hderiv
  have h2pi : ‖(2 : ℂ) * (Real.pi : ℂ)‖ = 2 * Real.pi := by
    rw [show (2 : ℂ) * (Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hnorm_sq : ∀ k : ℤ,
      ‖2 * (Real.pi : ℂ) * Complex.I * (k : ℤ)‖ ^ 2 = 4 * Real.pi ^ 2 * (k : ℝ) ^ 2 :=
    fun k ↦ by
      rw [norm_mul, norm_mul, h2pi, Complex.norm_I, mul_one, Complex.norm_intCast, mul_pow,
        sq_abs]
      ring
  have hsumm_z : Summable (fun k : ℤ ↦ 4 * Real.pi ^ 2 * (k : ℝ) ^ 2 * ‖f.coeff k‖ ^ 2) := by
    refine hderiv.summable.congr fun k ↦ ?_
    rw [norm_mul, mul_pow, hnorm_sq k]
  refine ((intEquivNat.symm.summable_iff).mpr hsumm_z).congr fun m ↦ ?_
  rw [lpZBasisZigzag_repr, fourierSeqCLM_apply, AddCircle.Sobolev.coeff_inclusion,
    abs_of_nonneg (by positivity)]
  have hm := mmqvEigenvalues_eq m
  simp only [Function.comp_apply] at hm ⊢
  rw [hm]

/-- **Parseval–Plancherel identity for `D f`**: `‖toLp 1 0 (derivCLM 1 f)‖²` equals
`mmqvDiagOp.spectralQuadForm (fourierSeqCLM (inclusion _ f))` for every
`f : AddCircle.Sobolev 1 1`. -/
theorem norm_derivCLM_sq_eq_quadForm (f : AddCircle.Sobolev 1 1) :
    ‖AddCircle.Sobolev.toLp 1 0 (AddCircle.Sobolev.derivCLM 1 f)‖ ^ 2 =
      mmqvDiagOp.spectralQuadForm
        (fourierSeqCLM (AddCircle.Sobolev.inclusion (Nat.zero_le 1) f)) := by
  have hq : mmqvDiagOp.MemQuadFormDomain
      (fourierSeqCLM (AddCircle.Sobolev.inclusion (Nat.zero_le 1) f)) :=
    LinearPMap.memQuadFormDomain_of_isOrderedEigenbasis isOrderedEigenbasis_mmqvDiagOp
      (memQuadFormDomain_fourierSeqCLM f)
  rw [mmqvDiagOp.spectralQuadForm_eq_tsum_of_isOrderedEigenbasis isFormalAdjoint_mmqvDiagOp
    isOrderedEigenbasis_mmqvDiagOp hq]
  have htoLp : ‖AddCircle.Sobolev.toLp 1 0 (AddCircle.Sobolev.derivCLM 1 f)‖ =
      ‖AddCircle.Sobolev.derivCLM 1 f‖ := by
    rw [AddCircle.Sobolev.toLp_zero 1, (AddCircle.Sobolev.equivLpZero 1).norm_map]
  rw [htoLp, AddCircle.Sobolev.norm_sq_eq_tsum]
  simp only [AddCircle.Sobolev.derivWeightSq_zero_order, mul_one, one_mul,
    AddCircle.Sobolev.coeff_derivCLM, Complex.ofReal_one, div_one]
  rw [← intEquivNat.symm.tsum_eq]
  refine tsum_congr fun m ↦ ?_
  rw [lpZBasisZigzag_repr, fourierSeqCLM_apply, AddCircle.Sobolev.coeff_inclusion]
  have hm := mmqvEigenvalues_eq m
  simp only [Function.comp_apply] at hm
  rw [← hm, norm_mul, mul_pow]
  have hnorm_pi : ‖(2 : ℂ) * (Real.pi : ℂ) * Complex.I * (intEquivNat.symm m : ℤ)‖ ^ 2 =
      4 * Real.pi ^ 2 * (intEquivNat.symm m : ℝ) ^ 2 := by
    have h2pi : ‖(2 : ℂ) * (Real.pi : ℂ)‖ = 2 * Real.pi := by
      rw [show (2 : ℂ) * (Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [norm_mul, norm_mul, h2pi, Complex.norm_I, mul_one, Complex.norm_intCast, mul_pow, sq_abs]
    ring
  rw [hnorm_pi]

/-- When `fourierSeqCLM (inclusion (Nat.zero_le 1) f)` also lies in `mmqvDiagOp.domain` (for
instance when `f` has `H^2` regularity), the quadratic form agrees with
`RCLike.re ⟪mmqvDiagOp ⟨..., hmem⟩, ...⟫_ℂ`. -/
theorem norm_derivCLM_sq_eq_re_inner (f : AddCircle.Sobolev 1 1)
    (hmem : fourierSeqCLM (AddCircle.Sobolev.inclusion (Nat.zero_le 1) f) ∈ mmqvDiagOp.domain) :
    ‖AddCircle.Sobolev.toLp 1 0 (AddCircle.Sobolev.derivCLM 1 f)‖ ^ 2 =
      RCLike.re
        ⟪mmqvDiagOp ⟨fourierSeqCLM (AddCircle.Sobolev.inclusion (Nat.zero_le 1) f), hmem⟩,
          fourierSeqCLM (AddCircle.Sobolev.inclusion (Nat.zero_le 1) f)⟫_ℂ := by
  rw [norm_derivCLM_sq_eq_quadForm,
    mmqvDiagOp.spectralQuadForm_eq_re_inner isFormalAdjoint_mmqvDiagOp
      isOrderedEigenbasis_mmqvDiagOp hmem,
    isFormalAdjoint_mmqvDiagOp ⟨_, hmem⟩ ⟨_, hmem⟩]

/-- Unit constant mode `1 ∈ AddCircle.Sobolev 1 1`. -/
def andrewsConst1 : AddCircle.Sobolev 1 1 := AddCircle.Sobolev.constCLM 1 1 1

/-- Definitional expansion of `andrewsConst1`. -/
theorem andrewsConst1_def : andrewsConst1 = AddCircle.Sobolev.constCLM 1 1 1 := by
  unfold andrewsConst1; rfl

/-- Unit-`L²` cosine mode `√2 cos(2π j t) ∈ AddCircle.Sobolev 1 1`. -/
def andrewsCos1 (j : ℕ) : AddCircle.Sobolev 1 1 :=
  Real.sqrt 2 • AddCircle.Sobolev.cosMode 1 1 j

/-- Definitional expansion of `andrewsCos1`. -/
theorem andrewsCos1_def (j : ℕ) :
    andrewsCos1 j = Real.sqrt 2 • AddCircle.Sobolev.cosMode 1 1 j := by
  unfold andrewsCos1; rfl

/-- Unit-`L²` sine mode `√2 sin(2π j t) ∈ AddCircle.Sobolev 1 1`. -/
def andrewsSin1 (j : ℕ) : AddCircle.Sobolev 1 1 :=
  Real.sqrt 2 • AddCircle.Sobolev.sinMode 1 1 j

/-- Definitional expansion of `andrewsSin1`. -/
theorem andrewsSin1_def (j : ℕ) :
    andrewsSin1 j = Real.sqrt 2 • AddCircle.Sobolev.sinMode 1 1 j := by
  unfold andrewsSin1; rfl

private lemma inner_toLp_eq_inclusion (u v : AddCircle.Sobolev 1 1) :
    ⟪AddCircle.Sobolev.toLp 1 1 u, AddCircle.Sobolev.toLp 1 1 v⟫_ℝ =
      ⟪AddCircle.Sobolev.inclusion (Nat.zero_le 1) u,
        AddCircle.Sobolev.inclusion (Nat.zero_le 1) v⟫_ℝ := by
  rw [← AddCircle.Sobolev.toLp_inclusion 1 (Nat.zero_le 1) u,
    ← AddCircle.Sobolev.toLp_inclusion 1 (Nat.zero_le 1) v,
    AddCircle.Sobolev.toLp_zero 1, AddCircle.Sobolev.toLp_zero 1,
    (AddCircle.Sobolev.equivLpZero 1).inner_map_map]

theorem inner_toLp_andrewsConst1 :
    ⟪AddCircle.Sobolev.toLp 1 1 andrewsConst1, AddCircle.Sobolev.toLp 1 1 andrewsConst1⟫_ℝ = 1 := by
  rw [inner_toLp_eq_inclusion, andrewsConst1_def, AddCircle.Sobolev.inclusion_constCLM,
    AddCircle.Sobolev.inner_constCLM_left, AddCircle.Sobolev.meanCLM_constCLM]
  norm_num

@[simp]
theorem norm_toLp_andrewsConst1 : ‖AddCircle.Sobolev.toLp 1 1 andrewsConst1‖ = 1 := by
  have hsq : ‖AddCircle.Sobolev.toLp 1 1 andrewsConst1‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_toLp_andrewsConst1]
  nlinarith [norm_nonneg (AddCircle.Sobolev.toLp 1 1 andrewsConst1)]

theorem inner_toLp_andrewsCos1_andrewsCos1 {j k : ℕ} (hj : 1 ≤ j) :
    ⟪AddCircle.Sobolev.toLp 1 1 (andrewsCos1 j),
        AddCircle.Sobolev.toLp 1 1 (andrewsCos1 k)⟫_ℝ =
      if j = k then 1 else 0 := by
  rw [inner_toLp_eq_inclusion, andrewsCos1_def, andrewsCos1_def, map_smul, map_smul,
    AddCircle.Sobolev.inclusion_cosMode, AddCircle.Sobolev.inclusion_cosMode,
    real_inner_smul_left, real_inner_smul_right, AddCircle.Sobolev.inner_cosMode_cosMode]
  have hj0 : j ≠ 0 := by omega
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
  simp only [hj0, ↓reduceIte, AddCircle.Sobolev.derivWeightSq_zero_order, mul_one]
  split_ifs with hjk
  · nlinarith
  · simp

theorem inner_toLp_andrewsSin1_andrewsSin1 {j k : ℕ} (hj : 1 ≤ j) :
    ⟪AddCircle.Sobolev.toLp 1 1 (andrewsSin1 j),
        AddCircle.Sobolev.toLp 1 1 (andrewsSin1 k)⟫_ℝ =
      if j = k then 1 else 0 := by
  rw [inner_toLp_eq_inclusion, andrewsSin1_def, andrewsSin1_def, map_smul, map_smul,
    AddCircle.Sobolev.inclusion_sinMode, AddCircle.Sobolev.inclusion_sinMode,
    real_inner_smul_left, real_inner_smul_right, AddCircle.Sobolev.inner_sinMode_sinMode]
  have hj0 : j ≠ 0 := by omega
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
  simp only [hj0, ↓reduceIte, AddCircle.Sobolev.derivWeightSq_zero_order, mul_one]
  split_ifs with hjk
  · nlinarith
  · simp

theorem inner_toLp_andrewsCos1_andrewsSin1 (j k : ℕ) :
    ⟪AddCircle.Sobolev.toLp 1 1 (andrewsCos1 j),
        AddCircle.Sobolev.toLp 1 1 (andrewsSin1 k)⟫_ℝ =
      0 := by
  rw [inner_toLp_eq_inclusion, andrewsCos1_def, andrewsSin1_def, map_smul, map_smul,
    AddCircle.Sobolev.inclusion_cosMode, AddCircle.Sobolev.inclusion_sinMode,
    inner_smul_left, inner_smul_right, AddCircle.Sobolev.inner_cosMode_sinMode]
  simp

theorem inner_toLp_andrewsConst1_andrewsCos1 {j : ℕ} (hj : 1 ≤ j) :
    ⟪AddCircle.Sobolev.toLp 1 1 andrewsConst1, AddCircle.Sobolev.toLp 1 1 (andrewsCos1 j)⟫_ℝ =
      0 := by
  rw [inner_toLp_eq_inclusion, andrewsConst1_def, andrewsCos1_def, map_smul,
    AddCircle.Sobolev.inclusion_constCLM, AddCircle.Sobolev.inclusion_cosMode,
    ← AddCircle.Sobolev.cosMode_zero 1 0, inner_smul_right,
    AddCircle.Sobolev.inner_cosMode_cosMode]
  have hj0 : (0 : ℕ) ≠ j := by omega
  simp [hj0]

theorem inner_toLp_andrewsConst1_andrewsSin1 (j : ℕ) :
    ⟪AddCircle.Sobolev.toLp 1 1 andrewsConst1, AddCircle.Sobolev.toLp 1 1 (andrewsSin1 j)⟫_ℝ =
      0 := by
  rw [inner_toLp_eq_inclusion, andrewsConst1_def, andrewsSin1_def, map_smul,
    AddCircle.Sobolev.inclusion_constCLM, AddCircle.Sobolev.inclusion_sinMode,
    ← AddCircle.Sobolev.cosMode_zero 1 0, inner_smul_right,
    AddCircle.Sobolev.inner_cosMode_sinMode]
  simp

private def toFourierIso {d : ℕ} (Φ : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] AddCircle.Sobolev 1 1)
    (hiso : ∀ y : EuclideanSpace ℝ (Fin d), ‖AddCircle.Sobolev.toLp 1 1 (Φ y)‖ = ‖y‖) :
    EuclideanSpace ℝ (Fin d) →ₗᵢ[ℝ] lp (fun _ : ℤ ↦ ℂ) 2 where
  toLinearMap :=
    fourierSeqCLM.toLinearMap.comp
      ((AddCircle.Sobolev.inclusion (Nat.zero_le 1)).toLinearMap.comp Φ)
  norm_map' y := by
    change ‖fourierSeqCLM (AddCircle.Sobolev.inclusion (Nat.zero_le 1) (Φ y))‖ = ‖y‖
    rw [fourierSeqCLM.norm_map, ← (AddCircle.Sobolev.equivLpZero 1).norm_map,
      ← AddCircle.Sobolev.toLp_zero 1, AddCircle.Sobolev.toLp_inclusion 1 (Nat.zero_le 1),
      hiso y]

private lemma toFourierIso_apply {d : ℕ}
    (Φ : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] AddCircle.Sobolev 1 1)
    (hiso : ∀ y : EuclideanSpace ℝ (Fin d), ‖AddCircle.Sobolev.toLp 1 1 (Φ y)‖ = ‖y‖)
    (y : EuclideanSpace ℝ (Fin d)) :
    toFourierIso Φ hiso y = fourierSeqCLM (AddCircle.Sobolev.inclusion (Nat.zero_le 1) (Φ y)) :=
  rfl

/-- **Corollary 1 (`corMMQV` lower bound)**: for every `n ≥ 1`, `L²`-isometric
`Φ : ℝ^d → H^1`, and data `x_0, …, x_{n-1} ∈ ℝ^d`, the mean quadratic variation is bounded below
by `n⁻¹ ∑_{k < d} 4π² ⌊(k+1)/2⌋² σ_k(X)²`. -/
theorem corMMQV_lower_bound {d n : ℕ} (hn : 0 < n)
    (Φ : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] AddCircle.Sobolev 1 1)
    (hiso : ∀ y : EuclideanSpace ℝ (Fin d), ‖AddCircle.Sobolev.toLp 1 1 (Φ y)‖ = ‖y‖)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    (n : ℝ)⁻¹ * ∑ k : Fin d, 4 * Real.pi ^ 2 * (((k.1 + 1) / 2 : ℕ) : ℝ) ^ 2 *
        sigmaPad (dataMatrix x) k ^ 2 ≤
      (n : ℝ)⁻¹ * ∑ i : Fin n,
        ‖AddCircle.Sobolev.toLp 1 0 (AddCircle.Sobolev.derivCLM 1 (Φ (x i)))‖ ^ 2 := by
  let Ψ := toFourierIso Φ hiso
  have hsum : ∀ i : Fin n, Summable (fun m : ℕ ↦
      |4 * Real.pi ^ 2 * (((m + 1) / 2 : ℕ) : ℝ) ^ 2| *
        ‖lpZBasisZigzag.repr (Ψ (x i)) m‖ ^ 2) := fun i ↦
    memQuadFormDomain_fourierSeqCLM (Φ (x i))
  have hherm : ∀ y k, Ψ y (-k) = star (Ψ y k) := fun y k ↦
    fourierSeqCLM_neg _ k
  have hlb := thm1_quadForm_hermitian_l2Z isFormalAdjoint_mmqvDiagOp
    isOrderedEigenbasis_mmqvDiagOp Ψ x hsum hherm
  dsimp only [Ψ] at hlb
  simp_rw [toFourierIso_apply, sortedEigenvalue_mmqvDiagOp, ← norm_derivCLM_sq_eq_quadForm] at hlb
  exact mul_le_mul_of_nonneg_left hlb (inv_pos.mpr (Nat.cast_pos.mpr hn)).le

private lemma mem_eigenspace_mmqvDiagOp_iff {f : AddCircle.Sobolev 1 1} {k : ℕ}
    (hf_norm : ‖AddCircle.Sobolev.toLp 1 1 f‖ = 1) :
    (∃ hmem :
        fourierSeqCLM (AddCircle.Sobolev.inclusion (Nat.zero_le 1) f) ∈ mmqvDiagOp.domain,
      mmqvDiagOp ⟨fourierSeqCLM (AddCircle.Sobolev.inclusion (Nat.zero_le 1) f), hmem⟩ =
        (mmqvDiagOp.sortedEigenvalue k : ℂ) •
          fourierSeqCLM (AddCircle.Sobolev.inclusion (Nat.zero_le 1) f)) ↔
      (if k = 0 then (f = andrewsConst1 ∨ f = -andrewsConst1)
        else f ∈ Submodule.span ℝ
          {andrewsCos1 ((k + 1) / 2), andrewsSin1 ((k + 1) / 2)}) := by
  let j : ℕ := (k + 1) / 2
  have hsort : mmqvDiagOp.sortedEigenvalue k = 4 * Real.pi ^ 2 * (j : ℝ) ^ 2 :=
    sortedEigenvalue_mmqvDiagOp k
  constructor
  · rintro ⟨hmem, heig⟩
    rw [hsort] at heig
    have hcoeff : ∀ n : ℤ,
        ((4 * Real.pi ^ 2 * (n : ℝ) ^ 2 : ℝ) : ℂ) * f.coeff n =
          ((4 * Real.pi ^ 2 * (j : ℝ) ^ 2 : ℝ) : ℂ) * f.coeff n := fun n ↦ by
      have h := congrFun (congrArg (fun (w : lp (fun _ : ℤ ↦ ℂ) 2) ↦ (w : ℤ → ℂ)) heig) n
      simpa [mmqvDiagOp_apply, fourierSeqCLM_apply] using h
    have hvanish : ∀ n : ℤ, n ≠ (j : ℤ) → n ≠ -(j : ℤ) → f.coeff n = 0 := fun n hn1 hn2 ↦ by
      have hsub :
          ((4 * Real.pi ^ 2 * ((n : ℝ) ^ 2 - (j : ℝ) ^ 2) : ℝ) : ℂ) * f.coeff n = 0 := by
        have := hcoeff n; push_cast at this ⊢; linear_combination this
      rcases mul_eq_zero.mp hsub with hzero | hfz
      · have hreal : 4 * Real.pi ^ 2 * ((n : ℝ) ^ 2 - (j : ℝ) ^ 2) = 0 :=
          Complex.ofReal_eq_zero.mp hzero
        have hsq : (n : ℝ) ^ 2 = (j : ℝ) ^ 2 := by
          have hpi : 4 * Real.pi ^ 2 ≠ 0 := by positivity
          linarith [(mul_eq_zero.mp hreal).resolve_left hpi]
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
        · exact absurd (Int.cast_injective h) hn1
        · exact absurd (Int.cast_injective (by simpa using h)) hn2
      · exact hfz
    by_cases hk : k = 0
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hk h]
      have hj0 : j = 0 := by simp [j, hk]
      have hf_const : f = (f.coeff 0).re • andrewsConst1 := by
        apply AddCircle.Sobolev.ext_coeff
        intro n
        by_cases hn : n = 0
        · subst hn
          simp [andrewsConst1_def, AddCircle.Sobolev.coeff_constCLM,
            AddCircle.Sobolev.ofReal_re_coeff_zero]
        · rw [hvanish n (by simpa [hj0] using hn) (by simpa [hj0] using hn)]
          simp [andrewsConst1_def, AddCircle.Sobolev.coeff_constCLM, hn]
      have habs : |(f.coeff 0).re| = 1 := by
        have h1 := hf_norm
        rw [hf_const, map_smul, norm_smul, Real.norm_eq_abs, norm_toLp_andrewsConst1,
          mul_one] at h1
        exact h1
      rcases abs_eq zero_le_one |>.mp habs with h1 | h1
      · left; rw [hf_const, h1, one_smul]
      · right; rw [hf_const, h1, neg_one_smul]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk]
      have hj_pos : 1 ≤ j := by simp [j]; omega
      let a : ℝ := Real.sqrt 2 * (f.coeff (j : ℤ)).re
      let b : ℝ := -(Real.sqrt 2 * (f.coeff (j : ℤ)).im)
      have hf_eq : f = a • andrewsCos1 j + b • andrewsSin1 j := by
        apply AddCircle.Sobolev.ext_coeff
        intro n
        rw [AddCircle.Sobolev.coeff_add, AddCircle.Sobolev.coeff_smul,
          AddCircle.Sobolev.coeff_smul, andrewsCos1_def, andrewsSin1_def,
          AddCircle.Sobolev.coeff_smul, AddCircle.Sobolev.coeff_smul,
          AddCircle.Sobolev.coeff_cosMode, AddCircle.Sobolev.coeff_sinMode]
        have hsq2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
          rw [sq, ← Complex.ofReal_mul, Real.mul_self_sqrt zero_le_two]; norm_num
        have hsq2_mul : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
          rw [← sq, hsq2]
        have hinvI : (1 : ℂ) / (2 * Complex.I) = -(Complex.I / 2) := by
          rw [div_eq_iff (mul_ne_zero two_ne_zero Complex.I_ne_zero)]
          calc (1 : ℂ) = -Complex.I ^ 2 := by rw [Complex.I_sq]; norm_num
            _ = -(Complex.I / 2) * (2 * Complex.I) := by ring
        have hne : (j : ℤ) ≠ -(j : ℤ) := by omega
        by_cases hnj : n = (j : ℤ)
        · subst hnj
          simp only [↓reduceIte, hne, add_zero, sub_zero, Complex.real_smul, Complex.ofReal_mul,
            Complex.ofReal_neg, a, b, hinvI]
          conv_lhs => rw [← Complex.re_add_im (f.coeff (j : ℤ))]
          calc ((f.coeff (j : ℤ)).re : ℂ) + ((f.coeff (j : ℤ)).im : ℂ) * Complex.I
              = ((Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ)) * ((f.coeff (j : ℤ)).re : ℂ) / 2 +
                  ((Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ)) *
                    ((f.coeff (j : ℤ)).im : ℂ) * Complex.I / 2 := by
                rw [hsq2_mul]; ring
            _ = _ := by ring
        · by_cases hnj' : n = -(j : ℤ)
          · subst hnj'
            simp only [hne.symm, ↓reduceIte, zero_add, zero_sub, Complex.real_smul,
              Complex.ofReal_mul, Complex.ofReal_neg, a, b, hinvI]
            rw [f.coeff_neg_index (j : ℤ), RCLike.star_def]
            conv_lhs =>
              rw [← Complex.re_add_im (f.coeff (j : ℤ)), map_add, Complex.conj_ofReal, map_mul,
                Complex.conj_ofReal, Complex.conj_I]
            calc ((f.coeff (j : ℤ)).re : ℂ) + ((f.coeff (j : ℤ)).im : ℂ) * (-Complex.I)
                = ((Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ)) * ((f.coeff (j : ℤ)).re : ℂ) / 2 -
                    ((Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ)) *
                      ((f.coeff (j : ℤ)).im : ℂ) * Complex.I / 2 := by
                  rw [hsq2_mul]; ring
              _ = _ := by ring
          · rw [hvanish n hnj hnj']
            simp [hnj, hnj']
      rw [hf_eq]
      dsimp only [j]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  · intro hsp
    have hcoeff_vanish : ∀ n : ℤ, n ≠ (j : ℤ) → n ≠ -(j : ℤ) → f.coeff n = 0 := by
      by_cases hk : k = 0
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hk h] at hsp
        have hj0 : j = 0 := by simp [j, hk]
        intro n hn1 _
        rcases hsp with rfl | rfl
        · simp [andrewsConst1_def, AddCircle.Sobolev.coeff_constCLM,
            show n ≠ 0 by simpa [hj0] using hn1]
        · simp [andrewsConst1_def, AddCircle.Sobolev.coeff_constCLM,
            show n ≠ 0 by simpa [hj0] using hn1]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk] at hsp
        refine Submodule.span_induction (p := fun g _ ↦ ∀ n : ℤ, n ≠ (j : ℤ) → n ≠ -(j : ℤ) →
          g.coeff n = 0) ?_ (fun n _ _ ↦ by simp)
          (fun u v _ _ hu hv n hn1 hn2 ↦ by simp [hu n hn1 hn2, hv n hn1 hn2])
          (fun r u _ hu n hn1 hn2 ↦ by simp [hu n hn1 hn2]) hsp
        rintro _ (rfl | rfl) n hn1 hn2
        · have h1 : n ≠ (((k + 1) / 2 : ℕ) : ℤ) := hn1
          have h2 : n ≠ -(((k + 1) / 2 : ℕ) : ℤ) := hn2
          simp only [andrewsCos1_def, AddCircle.Sobolev.coeff_smul,
            AddCircle.Sobolev.coeff_cosMode, h1, h2, ↓reduceIte, add_zero, mul_zero, smul_zero]
        · have h1 : n ≠ (((k + 1) / 2 : ℕ) : ℤ) := hn1
          have h2 : n ≠ -(((k + 1) / 2 : ℕ) : ℤ) := hn2
          simp only [andrewsSin1_def, AddCircle.Sobolev.coeff_smul,
            AddCircle.Sobolev.coeff_sinMode, h1, h2, ↓reduceIte, sub_self, mul_zero, smul_zero]
    have hmem :
        fourierSeqCLM (AddCircle.Sobolev.inclusion (Nat.zero_le 1) f) ∈ mmqvDiagOp.domain := by
      rw [mmqvDiagOp_def, mem_diagLpZOp_domain, memℓp_gen_iff (by norm_num)]
      refine summable_of_ne_finset_zero (s := {(j : ℤ), -(j : ℤ)}) fun n hn ↦ ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      simp [fourierSeqCLM_apply, hcoeff_vanish n hn.1 hn.2]
    refine ⟨hmem, lp.ext (funext fun n ↦ ?_)⟩
    rw [hsort, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mmqvDiagOp_apply, fourierSeqCLM_apply,
      AddCircle.Sobolev.coeff_inclusion]
    by_cases hn1 : n = (j : ℤ)
    · subst hn1; push_cast; ring
    · by_cases hn2 : n = -(j : ℤ)
      · subst hn2; push_cast; ring
      · rw [hcoeff_vanish n hn1 hn2, mul_zero, mul_zero]

/-- **Corollary 1 (`corMMQV` attainment)**: any `L²`-orthonormal family `(φ_k)_{k < d}` in
`AddCircle.Sobolev 1 1` with `φ_0 = ± 1` and `φ_k ∈ span {√2 cos(2π j t), √2 sin(2π j t)}` for
`j = ⌊(k+1)/2⌋` (`k ≥ 1`, covering BOTH even and odd `d`) induces a minimizer `Φ`. -/
theorem corMMQV_attained {d n : ℕ} (hn : 0 < n) (x : Fin n → EuclideanSpace ℝ (Fin d))
    (φ : Fin d → AddCircle.Sobolev 1 1)
    (hφ : Orthonormal ℝ (fun k ↦ AddCircle.Sobolev.toLp 1 1 (φ k)))
    (hsp : ∀ k : Fin d,
      if k.1 = 0 then (φ k = andrewsConst1 ∨ φ k = -andrewsConst1)
      else φ k ∈ Submodule.span ℝ
        {andrewsCos1 ((k.1 + 1) / 2), andrewsSin1 ((k.1 + 1) / 2)}) :
    let u := leftSingularBasis (dataMatrix x)
    let Φ : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] AddCircle.Sobolev 1 1 :=
      { toFun y := ∑ k : Fin d, ⟪u k, y⟫_ℝ • φ k
        map_add' y z := by simp only [inner_add_right, add_smul, Finset.sum_add_distrib]
        map_smul' r y := by simp only [inner_smul_right, RingHom.id_apply, smul_smul,
          Finset.smul_sum] }
    (∀ y : EuclideanSpace ℝ (Fin d), ‖AddCircle.Sobolev.toLp 1 1 (Φ y)‖ = ‖y‖) ∧
      (n : ℝ)⁻¹ * ∑ i : Fin n,
          ‖AddCircle.Sobolev.toLp 1 0 (AddCircle.Sobolev.derivCLM 1 (Φ (x i)))‖ ^ 2 =
        (n : ℝ)⁻¹ * ∑ k : Fin d, 4 * Real.pi ^ 2 * (((k.1 + 1) / 2 : ℕ) : ℝ) ^ 2 *
          sigmaPad (dataMatrix x) k ^ 2 := by
  intro u Φ
  have hiso : ∀ y : EuclideanSpace ℝ (Fin d), ‖AddCircle.Sobolev.toLp 1 1 (Φ y)‖ = ‖y‖ := fun y ↦ by
    have htoLp : AddCircle.Sobolev.toLp 1 1 (Φ y) =
        isoOfBasis u (fun k ↦ AddCircle.Sobolev.toLp 1 1 (φ k)) hφ y := by
      simp [Φ, map_sum, map_smul, isoOfBasis_apply]
    rw [htoLp, (isoOfBasis u (fun k ↦ AddCircle.Sobolev.toLp 1 1 (φ k)) hφ).norm_map]
  refine ⟨hiso, ?_⟩
  let Ψ := toFourierIso Φ hiso
  let ψ : Fin d → lp (fun _ : ℤ ↦ ℂ) 2 := fun k ↦ Ψ (u k)
  have hψ_eq : ∀ k : Fin d,
      ψ k = fourierSeqCLM (AddCircle.Sobolev.inclusion (Nat.zero_le 1) (φ k)) := fun k ↦ by
    have hΦu : Φ (u k) = φ k := by
      simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Finset.sum_eq_single k]
      · rw [orthonormal_iff_ite.mp u.orthonormal k k,
          ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), one_smul]
      · intro l _ hlk
        rw [orthonormal_iff_ite.mp u.orthonormal l k,
          ite_eq_right_iff.mpr (fun h ↦ absurd h hlk), zero_smul]
      · intro hk; exact absurd (Finset.mem_univ _) hk
    simp [ψ, Ψ, toFourierIso, hΦu]
  have hψ_ortho : Orthonormal ℂ ψ :=
    lemIsoFac_complex Ψ u (inner_im_zero_of_hermitian_l2Z Ψ (fun y k ↦ fourierSeqCLM_neg _ k))
  have heig : ∀ k : Fin d, ∃ hk : ψ k ∈ mmqvDiagOp.domain,
      mmqvDiagOp ⟨ψ k, hk⟩ = (mmqvDiagOp.sortedEigenvalue k : ℂ) • ψ k := fun k ↦ by
    rw [hψ_eq k]
    exact (mem_eigenspace_mmqvDiagOp_iff (hφ.1 k)).mpr (hsp k)
  have hΨ_x : ∀ i : Fin n, Ψ (x i) = ∑ k : Fin d, ⟪u k, x i⟫_ℝ • ψ k :=
    fun i ↦ (lemIsoFac Ψ u).2 (x i)
  have hA_term : ∀ i : Fin n,
      ‖AddCircle.Sobolev.toLp 1 0 (AddCircle.Sobolev.derivCLM 1 (Φ (x i)))‖ ^ 2 =
        ∑ k : Fin d, mmqvDiagOp.sortedEigenvalue k * ⟪u k, x i⟫_ℝ ^ 2 := fun i ↦ by
    rw [norm_derivCLM_sq_eq_quadForm]
    have hdom_x : Ψ (x i) ∈ mmqvDiagOp.domain := by
      rw [hΨ_x i]
      refine Submodule.sum_mem _ fun k _ ↦ ?_
      change ((⟪u k, x i⟫_ℝ : ℂ) • ψ k) ∈ mmqvDiagOp.domain
      exact mmqvDiagOp.domain.smul_mem _ (heig k).1
    rw [← toFourierIso_apply Φ hiso (x i)]
    change mmqvDiagOp.spectralQuadForm (Ψ (x i)) = _
    rw [mmqvDiagOp.spectralQuadForm_eq_re_inner isFormalAdjoint_mmqvDiagOp
        isOrderedEigenbasis_mmqvDiagOp hdom_x,
      ← (isFormalAdjoint_mmqvDiagOp ⟨Ψ (x i), hdom_x⟩ ⟨Ψ (x i), hdom_x⟩)]
    have hAx : (mmqvDiagOp ⟨Ψ (x i), hdom_x⟩ : lp (fun _ : ℤ ↦ ℂ) 2) =
        ∑ k : Fin d, ((⟪u k, x i⟫_ℝ * mmqvDiagOp.sortedEigenvalue k : ℝ) : ℂ) • ψ k := by
      have h1 : (⟨Ψ (x i), hdom_x⟩ : mmqvDiagOp.domain) =
          ∑ k : Fin d, (⟪u k, x i⟫_ℝ : ℂ) • ⟨ψ k, (heig k).1⟩ := by
        ext1
        rw [Submodule.coe_sum]
        simp only [SetLike.val_smul]
        exact (hΨ_x i).trans (Finset.sum_congr rfl fun k _ ↦ rfl)
      have h2 := congrArg (fun z : mmqvDiagOp.domain ↦
        (mmqvDiagOp.toFun z : lp (fun _ : ℤ ↦ ℂ) 2)) h1
      rw [map_sum] at h2
      change (mmqvDiagOp ⟨Ψ (x i), hdom_x⟩ : lp (fun _ : ℤ ↦ ℂ) 2) = _ at h2
      rw [h2]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      change (mmqvDiagOp ((⟪u k, x i⟫_ℝ : ℂ) • ⟨ψ k, (heig k).1⟩) :
          lp (fun _ : ℤ ↦ ℂ) 2) = _
      rw [LinearPMap.map_smul, (heig k).2, smul_smul, ← Complex.ofReal_mul, mul_comm]
    have hΨ_xC : Ψ (x i) = ∑ k : Fin d, (⟪u k, x i⟫_ℝ : ℂ) • ψ k :=
      (hΨ_x i).trans (Finset.sum_congr rfl fun k _ ↦ rfl)
    change RCLike.re ⟪(mmqvDiagOp ⟨Ψ (x i), hdom_x⟩ : lp (fun _ : ℤ ↦ ℂ) 2), Ψ (x i)⟫_ℂ = _
    rw [hAx, hΨ_xC]
    simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right,
      Complex.conj_ofReal, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_eq_single k]
    · rw [orthonormal_iff_ite.mp hψ_ortho k k, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
        mul_one, ← Complex.ofReal_mul, RCLike.re_to_complex, Complex.ofReal_re]
      ring
    · intro l _ hlk
      simp [orthonormal_iff_ite.mp hψ_ortho l k, hlk]
    · intro hk; exact absurd (Finset.mem_univ _) hk
  have hn0 : (n : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr hn.ne')
  simp_rw [hA_term]
  rw [Finset.sum_comm, mul_right_inj' hn0]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.mul_sum, sortedEigenvalue_mmqvDiagOp]
  have hsq := sum_inner_leftSingularVec_mul x k k
  simp only [← sq, ← leftSingularBasis_apply] at hsq
  rw [hsq]
  simp

/-- **Corollary 1 pair construction**: given `ε ∈ {1, -1}` and `L²`-orthonormal pairs
`(b₀ j, b₁ j)` in `span ℝ {√2 cos(2π j t), √2 sin(2π j t)}` for all `j ≥ 1`, produces an
optimal `L²`-isometric Andrews-plot embedding for EVERY dimension `d` (both even and odd). -/
theorem corMMQV_attained_of_pairs {d n : ℕ} (hn : 0 < n) (x : Fin n → EuclideanSpace ℝ (Fin d))
    (ε : ℝ) (hε : ε = 1 ∨ ε = -1)
    (b₀ b₁ : ℕ → AddCircle.Sobolev 1 1)
    (hb_span : ∀ j : ℕ, 1 ≤ j →
      b₀ j ∈ Submodule.span ℝ {andrewsCos1 j, andrewsSin1 j} ∧
      b₁ j ∈ Submodule.span ℝ {andrewsCos1 j, andrewsSin1 j})
    (hb_ortho : ∀ j : ℕ, 1 ≤ j →
      ‖AddCircle.Sobolev.toLp 1 1 (b₀ j)‖ = 1 ∧
      ‖AddCircle.Sobolev.toLp 1 1 (b₁ j)‖ = 1 ∧
      ⟪AddCircle.Sobolev.toLp 1 1 (b₀ j), AddCircle.Sobolev.toLp 1 1 (b₁ j)⟫_ℝ = 0) :
    let φ : Fin d → AddCircle.Sobolev 1 1 := fun k ↦
      if k.1 = 0 then ε • andrewsConst1
      else if k.1 % 2 = 1 then b₀ ((k.1 + 1) / 2) else b₁ ((k.1 + 1) / 2)
    let u := leftSingularBasis (dataMatrix x)
    let Φ : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] AddCircle.Sobolev 1 1 :=
      { toFun y := ∑ k : Fin d, ⟪u k, y⟫_ℝ • φ k
        map_add' y z := by simp only [inner_add_right, add_smul, Finset.sum_add_distrib]
        map_smul' r y := by simp only [inner_smul_right, RingHom.id_apply, smul_smul,
          Finset.smul_sum] }
    (∀ y : EuclideanSpace ℝ (Fin d), ‖AddCircle.Sobolev.toLp 1 1 (Φ y)‖ = ‖y‖) ∧
      (n : ℝ)⁻¹ * ∑ i : Fin n,
          ‖AddCircle.Sobolev.toLp 1 0 (AddCircle.Sobolev.derivCLM 1 (Φ (x i)))‖ ^ 2 =
        (n : ℝ)⁻¹ * ∑ k : Fin d, 4 * Real.pi ^ 2 * (((k.1 + 1) / 2 : ℕ) : ℝ) ^ 2 *
          sigmaPad (dataMatrix x) k ^ 2 := by
  intro φ u Φ
  have hfreq_orth : ∀ {j l : ℕ} {f g : AddCircle.Sobolev 1 1}, 1 ≤ j → 1 ≤ l → j ≠ l →
      f ∈ Submodule.span ℝ {andrewsCos1 j, andrewsSin1 j} →
      g ∈ Submodule.span ℝ {andrewsCos1 l, andrewsSin1 l} →
      ⟪AddCircle.Sobolev.toLp 1 1 f, AddCircle.Sobolev.toLp 1 1 g⟫_ℝ = 0 := by
    intro j l f g hj hl hjl hf hg
    refine Submodule.span_induction (p := fun u _ ↦
      ⟪AddCircle.Sobolev.toLp 1 1 u, AddCircle.Sobolev.toLp 1 1 g⟫_ℝ = 0) ?_
      (by simp) (fun a b _ _ ha hb ↦ by simp [map_add, inner_add_left, ha, hb])
      (fun r a _ ha ↦ by simp [map_smul, inner_smul_left, ha]) hf
    rintro _ (rfl | rfl)
    · refine Submodule.span_induction (p := fun v _ ↦
        ⟪AddCircle.Sobolev.toLp 1 1 (andrewsCos1 j), AddCircle.Sobolev.toLp 1 1 v⟫_ℝ = 0) ?_
        (by simp) (fun a b _ _ ha hb ↦ by simp [map_add, inner_add_right, ha, hb])
        (fun r a _ ha ↦ by simp [map_smul, inner_smul_right, ha]) hg
      rintro _ (rfl | rfl)
      · exact (inner_toLp_andrewsCos1_andrewsCos1 hj).trans
          (ite_eq_right_iff.mpr fun h ↦ absurd h hjl)
      · exact inner_toLp_andrewsCos1_andrewsSin1 j l
    · refine Submodule.span_induction (p := fun v _ ↦
        ⟪AddCircle.Sobolev.toLp 1 1 (andrewsSin1 j), AddCircle.Sobolev.toLp 1 1 v⟫_ℝ = 0) ?_
        (by simp) (fun a b _ _ ha hb ↦ by simp [map_add, inner_add_right, ha, hb])
        (fun r a _ ha ↦ by simp [map_smul, inner_smul_right, ha]) hg
      rintro _ (rfl | rfl)
      · rw [real_inner_comm]
        exact inner_toLp_andrewsCos1_andrewsSin1 l j
      · exact (inner_toLp_andrewsSin1_andrewsSin1 hj).trans
          (ite_eq_right_iff.mpr fun h ↦ absurd h hjl)
  have hconst_orth : ∀ {j : ℕ} {g : AddCircle.Sobolev 1 1}, 1 ≤ j →
      g ∈ Submodule.span ℝ {andrewsCos1 j, andrewsSin1 j} →
      ⟪AddCircle.Sobolev.toLp 1 1 andrewsConst1, AddCircle.Sobolev.toLp 1 1 g⟫_ℝ = 0 := by
    intro j g hj hg
    refine Submodule.span_induction (p := fun v _ ↦
      ⟪AddCircle.Sobolev.toLp 1 1 andrewsConst1, AddCircle.Sobolev.toLp 1 1 v⟫_ℝ = 0) ?_
      (by simp) (fun a b _ _ ha hb ↦ by simp [map_add, inner_add_right, ha, hb])
      (fun r a _ ha ↦ by simp [map_smul, inner_smul_right, ha]) hg
    rintro _ (rfl | rfl)
    · exact inner_toLp_andrewsConst1_andrewsCos1 hj
    · exact inner_toLp_andrewsConst1_andrewsSin1 j
  have hφ_ortho : Orthonormal ℝ (fun k ↦ AddCircle.Sobolev.toLp 1 1 (φ k)) := by
    rw [orthonormal_iff_ite]
    intro k₁ k₂
    by_cases h12 : k₁ = k₂
    · subst h12; rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), real_inner_self_eq_norm_sq]
      by_cases hk : k₁.1 = 0
      · simp only [φ, hk, ↓reduceIte, map_smul, norm_smul, Real.norm_eq_abs,
          norm_toLp_andrewsConst1, mul_one]
        rcases hε with rfl | rfl <;> norm_num
      · have hj : 1 ≤ (k₁.1 + 1) / 2 := by omega
        by_cases hmod : k₁.1 % 2 = 1
        · simp only [φ, hk, ↓reduceIte, hmod, (hb_ortho _ hj).1, one_pow]
        · simp only [φ, hk, ↓reduceIte, hmod, (hb_ortho _ hj).2.1, one_pow]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h12)]
      by_cases hk₁ : k₁.1 = 0 <;> by_cases hk₂ : k₂.1 = 0
      · exact absurd (Fin.ext (hk₁.trans hk₂.symm)) h12
      · have hj₂ : 1 ≤ (k₂.1 + 1) / 2 := by omega
        simp only [φ, hk₁, hk₂, ↓reduceIte, map_smul, inner_smul_left]
        by_cases hmod₂ : k₂.1 % 2 = 1
        · simp only [hmod₂, ↓reduceIte]
          rw [hconst_orth hj₂ (hb_span _ hj₂).1, mul_zero]
        · simp only [hmod₂, ↓reduceIte]
          rw [hconst_orth hj₂ (hb_span _ hj₂).2, mul_zero]
      · have hj₁ : 1 ≤ (k₁.1 + 1) / 2 := by omega
        simp only [φ, hk₁, hk₂, ↓reduceIte, map_smul, inner_smul_right]
        rw [real_inner_comm]
        by_cases hmod₁ : k₁.1 % 2 = 1
        · simp only [hmod₁, ↓reduceIte]
          rw [hconst_orth hj₁ (hb_span _ hj₁).1, mul_zero]
        · simp only [hmod₁, ↓reduceIte]
          rw [hconst_orth hj₁ (hb_span _ hj₁).2, mul_zero]
      · have hj₁ : 1 ≤ (k₁.1 + 1) / 2 := by omega
        have hj₂ : 1 ≤ (k₂.1 + 1) / 2 := by omega
        by_cases hfreq : (k₁.1 + 1) / 2 = (k₂.1 + 1) / 2
        · have hmod_ne : k₁.1 % 2 ≠ k₂.1 % 2 := fun h ↦ h12 (Fin.ext (by omega))
          by_cases hmod₁ : k₁.1 % 2 = 1
          · have hmod₂ : k₂.1 % 2 ≠ 1 := by omega
            simp only [φ, hk₁, hk₂, hmod₁, hmod₂, ↓reduceIte, hfreq]
            exact (hb_ortho _ hj₂).2.2
          · have hmod₂ : k₂.1 % 2 = 1 := by omega
            simp only [φ, hk₁, hk₂, hmod₁, hmod₂, ↓reduceIte, hfreq, real_inner_comm]
            exact (hb_ortho _ hj₂).2.2
        · simp only [φ, hk₁, hk₂, ↓reduceIte]
          split_ifs
          · exact hfreq_orth hj₁ hj₂ hfreq (hb_span _ hj₁).1 (hb_span _ hj₂).1
          · exact hfreq_orth hj₁ hj₂ hfreq (hb_span _ hj₁).1 (hb_span _ hj₂).2
          · exact hfreq_orth hj₁ hj₂ hfreq (hb_span _ hj₁).2 (hb_span _ hj₂).1
          · exact hfreq_orth hj₁ hj₂ hfreq (hb_span _ hj₁).2 (hb_span _ hj₂).2
  have hφ_sp : ∀ k : Fin d,
      if k.1 = 0 then (φ k = andrewsConst1 ∨ φ k = -andrewsConst1)
      else φ k ∈ Submodule.span ℝ
        {andrewsCos1 ((k.1 + 1) / 2), andrewsSin1 ((k.1 + 1) / 2)} := by
    intro k
    by_cases hk : k.1 = 0
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hk h]
      simp only [φ, hk, ↓reduceIte]
      rcases hε with rfl | rfl
      · left; simp
      · right; simp
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk]
      simp only [φ, hk, ↓reduceIte]
      have hj : 1 ≤ (k.1 + 1) / 2 := by omega
      split_ifs
      · exact (hb_span _ hj).1
      · exact (hb_span _ hj).2
  exact corMMQV_attained hn x φ hφ_ortho hφ_sp

/-- **Corollary 1 (`corMMQV` uniqueness)**: when the singular values of `X` are distinct and
positive, an `L²`-isometric `Φ : ℝ^d → AddCircle.Sobolev 1 1` minimizes mean quadratic variation
if and only if each `Φ (u_k)` lies in the corresponding Andrews trigonometric eigenspace (for
both even and odd `d`). -/
theorem corMMQV_unique_minimizer {d n : ℕ} (hn : 0 < n)
    (Φ : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] AddCircle.Sobolev 1 1)
    (hiso : ∀ y : EuclideanSpace ℝ (Fin d), ‖AddCircle.Sobolev.toLp 1 1 (Φ y)‖ = ‖y‖)
    (x : Fin n → EuclideanSpace ℝ (Fin d))
    (hstrict : StrictAnti (sigmaPad (dataMatrix x)))
    (hpos : ∀ k : Fin d, 0 < sigmaPad (dataMatrix x) k) :
    ((n : ℝ)⁻¹ * ∑ i : Fin n,
        ‖AddCircle.Sobolev.toLp 1 0 (AddCircle.Sobolev.derivCLM 1 (Φ (x i)))‖ ^ 2 =
      (n : ℝ)⁻¹ * ∑ k : Fin d, 4 * Real.pi ^ 2 * (((k.1 + 1) / 2 : ℕ) : ℝ) ^ 2 *
        sigmaPad (dataMatrix x) k ^ 2) ↔
      ∀ k : Fin d,
        let φk := Φ (leftSingularVec (dataMatrix x) k)
        if k.1 = 0 then (φk = andrewsConst1 ∨ φk = -andrewsConst1)
        else φk ∈ Submodule.span ℝ
          {andrewsCos1 ((k.1 + 1) / 2), andrewsSin1 ((k.1 + 1) / 2)} := by
  have hn_inv : (n : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr hn.ne')
  by_cases hd : d = 0
  · subst hd
    rw [mul_right_inj' hn_inv]
    constructor
    · intro _ k; exact Fin.elim0 k
    · intro _
      have hx0 : ∀ i : Fin n, x i = 0 := fun i ↦ Subsingleton.elim _ _
      simp [hx0, map_zero]
  · let Ψ := toFourierIso Φ hiso
    have hsum : ∀ i : Fin n, Summable (fun m : ℕ ↦
        |4 * Real.pi ^ 2 * (((m + 1) / 2 : ℕ) : ℝ) ^ 2| *
          ‖lpZBasisZigzag.repr (Ψ (x i)) m‖ ^ 2) := fun i ↦
      memQuadFormDomain_fourierSeqCLM (Φ (x i))
    have him := inner_im_zero_of_hermitian_l2Z Ψ (fun y k ↦ fourierSeqCLM_neg _ k)
    have heq := thm1_quadForm_unique_minimizer isFormalAdjoint_mmqvDiagOp
      isOrderedEigenbasis_mmqvDiagOp Ψ x hsum him hstrict hpos
    dsimp only [Ψ] at heq
    change (∑ i : Fin n, mmqvDiagOp.spectralQuadForm
        (fourierSeqCLM (AddCircle.Sobolev.inclusion (Nat.zero_le 1) (Φ (x i))))) =
      ∑ j : Fin d, mmqvDiagOp.sortedEigenvalue j * sigmaPad (dataMatrix x) j ^ 2 ↔
      ∀ j : Fin d,
        ∃ hj : fourierSeqCLM (AddCircle.Sobolev.inclusion (Nat.zero_le 1)
          (Φ (leftSingularVec (dataMatrix x) j))) ∈ mmqvDiagOp.domain,
          mmqvDiagOp ⟨fourierSeqCLM (AddCircle.Sobolev.inclusion (Nat.zero_le 1)
            (Φ (leftSingularVec (dataMatrix x) j))), hj⟩ =
            (mmqvDiagOp.sortedEigenvalue j : ℂ) •
              fourierSeqCLM (AddCircle.Sobolev.inclusion (Nat.zero_le 1)
                (Φ (leftSingularVec (dataMatrix x) j))) at heq
    simp_rw [← norm_derivCLM_sq_eq_quadForm] at heq
    have hsum_eig :
        ∑ j : Fin d, mmqvDiagOp.sortedEigenvalue j * sigmaPad (dataMatrix x) j ^ 2 =
          ∑ k : Fin d, 4 * Real.pi ^ 2 * (((k.1 + 1) / 2 : ℕ) : ℝ) ^ 2 *
            sigmaPad (dataMatrix x) k ^ 2 :=
      Finset.sum_congr rfl fun j _ ↦ by rw [sortedEigenvalue_mmqvDiagOp]
    rw [hsum_eig] at heq
    rw [mul_right_inj' hn_inv, heq]
    refine forall_congr' fun k ↦ ?_
    have hnorm_k : ‖AddCircle.Sobolev.toLp 1 1 (Φ (leftSingularVec (dataMatrix x) k))‖ = 1 := by
      rw [hiso, (orthonormal_leftSingularVec (dataMatrix x)).1 k]
    exact mem_eigenspace_mmqvDiagOp_iff hnorm_k

end AndrewsMMQV

end Papers.arxiv_2304_13239
