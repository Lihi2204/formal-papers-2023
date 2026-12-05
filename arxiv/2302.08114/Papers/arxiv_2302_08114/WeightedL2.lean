/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryo Ikehata, Xiaoyan Li, "Energy decay for
   wave equations with a potential and a localized damping", arXiv:2302.08114,
   https://arxiv.org/abs/2302.08114, DOI: https://doi.org/10.1007/s00030-023-00906-3. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_08114.Defs

/-!
# Weighted `L²(ℝ, w)` Spaces and Initial-Data Norms

Defines the potential weight `w(x) = 1 + V(x)⁻¹`, the weighted `L²(ℝ, w)` membership predicate
and norm, the inverse-potential initial-data norm `‖(u₁ + a u₀) / √V‖`, and the combined
initial-data norm `I₀^μ`.

## Main declarations

* `weightedWeight`, `MemWeightedL2`, `weightedL2Norm`, `weightedL2Norm_add_le`.
* `invSqrtPotIntegrand`, `invSqrtPotNormSq`, `invSqrtPotNorm`, `invSqrtPotNorm_le`.
* `initialDataNorm`, `initialDataNorm_one`, `initialDataNorm_two_sq`,
  `initialDataNorm_two_le_one`, `initialDataNorm_one_le_sqrt_three_mul_two`.

## Source correspondence

From `main.tex` (`arXiv:2302.08114`, compiled lines 154–175):

* Section 1 (`L²(ℝ, w)` space and `I₀^μ`): `weightedWeight`, `MemWeightedL2`, `weightedL2Norm`,
  `invSqrtPotNorm`, `initialDataNorm`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2302_08114

/-! ### Weighted `L²(ℝ, w)` and initial-data norms -/

/-- Weight function `w(x) = 1 + V(x)⁻¹` defining `L²(ℝ, w)`. -/
def weightedWeight (V : ℝ → ℝ) (x : ℝ) : ℝ := 1 + (V x)⁻¹

theorem weightedWeight_def (V : ℝ → ℝ) (x : ℝ) : weightedWeight V x = 1 + (V x)⁻¹ := (rfl)

/-- Lower bound `1 ≤ w(x)` when `0 ≤ V(x)`. -/
theorem one_le_weightedWeight {V : ℝ → ℝ} (hV_nonneg : ∀ x : ℝ, 0 ≤ V x) (x : ℝ) :
    1 ≤ weightedWeight V x := le_add_of_nonneg_right (inv_nonneg.mpr (hV_nonneg x))

/-- Strict positivity `0 < w(x)` when `0 ≤ V(x)`. -/
theorem weightedWeight_pos {V : ℝ → ℝ} (hV_nonneg : ∀ x : ℝ, 0 ≤ V x) (x : ℝ) :
    0 < weightedWeight V x := lt_of_lt_of_le zero_lt_one (one_le_weightedWeight hV_nonneg x)

/-- Nonnegativity `0 ≤ w(x)` when `0 ≤ V(x)`. -/
theorem weightedWeight_nonneg {V : ℝ → ℝ} (hV_nonneg : ∀ x : ℝ, 0 ≤ V x) (x : ℝ) :
    0 ≤ weightedWeight V x := (weightedWeight_pos hV_nonneg x).le

/-- Membership predicate `f ∈ L²(ℝ, w)` for `f ∈ L²(ℝ)`. -/
def MemWeightedL2 (V : ℝ → ℝ) (f : Lp ℝ 2 (volume : Measure ℝ)) : Prop :=
  Integrable (fun x : ℝ ↦ weightedWeight V x * (f x) ^ 2) volume

theorem memWeightedL2_def (V : ℝ → ℝ) (f : Lp ℝ 2 (volume : Measure ℝ)) :
    MemWeightedL2 V f ↔ Integrable (fun x : ℝ ↦ weightedWeight V x * (f x) ^ 2) volume := Iff.rfl

@[simp, grind =]
theorem memWeightedL2_iff (V : ℝ → ℝ) (f : Lp ℝ 2 (volume : Measure ℝ)) :
    MemWeightedL2 V f ↔ Integrable (fun x : ℝ ↦ weightedWeight V x * (f x) ^ 2) volume := Iff.rfl

/-- The zero function belongs to `L²(ℝ, w)`. -/
theorem memWeightedL2_zero (V : ℝ → ℝ) : MemWeightedL2 V 0 := by
  rw [memWeightedL2_iff]
  refine (integrable_zero ℝ ℝ volume).congr ?_
  filter_upwards [Lp.coeFn_zero ℝ 2 (volume : Measure ℝ)] with x hx
  rw [hx, Pi.zero_apply]; ring

/-- `L²(ℝ, w)` is closed under negation. -/
theorem MemWeightedL2.neg {V : ℝ → ℝ} {f : Lp ℝ 2 (volume : Measure ℝ)}
    (hf : MemWeightedL2 V f) : MemWeightedL2 V (-f) := by
  rw [memWeightedL2_iff] at hf ⊢
  exact hf.congr (by filter_upwards [Lp.coeFn_neg f] with x hx; rw [hx, Pi.neg_apply, neg_sq])

/-- `L²(ℝ, w)` is closed under scalar multiplication. -/
theorem MemWeightedL2.smul {V : ℝ → ℝ} {f : Lp ℝ 2 (volume : Measure ℝ)} (c : ℝ)
    (hf : MemWeightedL2 V f) : MemWeightedL2 V (c • f) := by
  rw [memWeightedL2_iff] at hf ⊢
  refine (hf.const_mul (c ^ 2)).congr ?_
  filter_upwards [Lp.coeFn_smul c f] with x hx
  rw [hx, Pi.smul_apply, smul_eq_mul, mul_pow]; ring

private lemma aestronglyMeasurable_weighted_mul {V : ℝ → ℝ} {f : Lp ℝ 2 (volume : Measure ℝ)}
    (hf : Integrable (fun x : ℝ ↦ weightedWeight V x * (f x) ^ 2) volume)
    (h1 h2 : ℝ → ℝ) (hm1 : AEStronglyMeasurable h1 volume) (hm2 : AEStronglyMeasurable h2 volume)
    (hg1 : ∀ x : ℝ, f x = 0 → weightedWeight V x * h1 x = h2 x) :
    AEStronglyMeasurable (fun x : ℝ ↦ weightedWeight V x * h1 x) volume := by
  classical
  obtain ⟨f₀, hf₀m, hf₀ae⟩ := Lp.aestronglyMeasurable f
  let s : Set ℝ := f₀ ⁻¹' {0}
  have hs : NullMeasurableSet s volume :=
    (hf₀m.measurable (measurableSet_singleton 0)).nullMeasurableSet
  have hinv_m : AEStronglyMeasurable (fun x : ℝ ↦ (f x ^ 2)⁻¹) volume :=
    ((Lp.aestronglyMeasurable f).pow 2).aemeasurable.inv.aestronglyMeasurable
  have hprod_m : AEStronglyMeasurable (fun x : ℝ ↦ h1 x * (f x ^ 2)⁻¹) volume :=
    hm1.mul hinv_m
  have hHm : AEStronglyMeasurable
      (s.piecewise h2 (fun x ↦ (weightedWeight V x * (f x) ^ 2) * (h1 x * (f x ^ 2)⁻¹))) volume :=
    AEStronglyMeasurable.piecewise hs hm2.restrict
      (hf.aestronglyMeasurable.mul hprod_m).restrict
  refine hHm.congr ?_
  filter_upwards [hf₀ae] with x hx
  by_cases hfx : f x = 0
  · have hxs : x ∈ s := by simp [s, ← hx, hfx]
    rw [Set.piecewise_eq_of_mem _ _ _ hxs, hg1 x hfx]
  · have hxs : x ∉ s := by simp [s, ← hx, hfx]
    rw [Set.piecewise_eq_of_notMem _ _ _ hxs]
    field_simp [pow_ne_zero 2 hfx]

/-- `L²(ℝ, w)` is closed under addition. -/
theorem MemWeightedL2.add {V : ℝ → ℝ} {f g : Lp ℝ 2 (volume : Measure ℝ)}
    (hf : MemWeightedL2 V f) (hg : MemWeightedL2 V g) : MemWeightedL2 V (f + g) := by
  rw [memWeightedL2_iff] at hf hg ⊢
  have hm : AEStronglyMeasurable (fun x : ℝ ↦ weightedWeight V x * (f x + g x) ^ 2) volume :=
    aestronglyMeasurable_weighted_mul hf (fun x ↦ (f x + g x) ^ 2)
      (fun x ↦ weightedWeight V x * (g x) ^ 2)
      (((Lp.aestronglyMeasurable f).add (Lp.aestronglyMeasurable g)).pow 2)
      hg.aestronglyMeasurable fun x hfx ↦ by simp [hfx]
  have hsq : Integrable (fun x : ℝ ↦ weightedWeight V x * (f x + g x) ^ 2) volume := by
    refine ((hf.norm.add hg.norm).const_mul 2).mono' hm (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_sq]
    have h2 : (f x + g x) ^ 2 ≤ 2 * ((f x) ^ 2 + (g x) ^ 2) := by nlinarith [sq_nonneg (f x - g x)]
    calc
      |weightedWeight V x| * (f x + g x) ^ 2
          ≤ |weightedWeight V x| * (2 * ((f x) ^ 2 + (g x) ^ 2)) :=
            mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
      _ = 2 * (‖weightedWeight V x * (f x) ^ 2‖ + ‖weightedWeight V x * (g x) ^ 2‖) := by
            simp only [Real.norm_eq_abs, abs_mul, abs_sq]; ring
  refine hsq.congr ?_
  filter_upwards [Lp.coeFn_add f g] with x hx
  rw [hx, Pi.add_apply]

/-- `L²(ℝ, w)` is closed under subtraction. -/
theorem MemWeightedL2.sub {V : ℝ → ℝ} {f g : Lp ℝ 2 (volume : Measure ℝ)}
    (hf : MemWeightedL2 V f) (hg : MemWeightedL2 V g) : MemWeightedL2 V (f - g) := by
  rw [sub_eq_add_neg]; exact hf.add hg.neg

/-- Integrability of `V(x)⁻¹ * (f x)^2` for `f ∈ L²(ℝ, w)`. -/
theorem MemWeightedL2.integrable_inv_mul_sq {V : ℝ → ℝ}
    {f : Lp ℝ 2 (volume : Measure ℝ)} (hf : MemWeightedL2 V f) :
    Integrable (fun x : ℝ ↦ (V x)⁻¹ * (f x) ^ 2) volume := by
  rw [memWeightedL2_iff] at hf
  refine (hf.sub (Lp.memLp f).integrable_sq).congr (Eventually.of_forall fun x ↦ ?_)
  simp only [Pi.sub_apply, weightedWeight_def]; ring

/-- Weighted `L²(ℝ, w)` norm `‖f‖_{L²(ℝ, w)} = (∫ w(x) (f x)² dx)^{1/2}`. -/
def weightedL2Norm (V : ℝ → ℝ) (f : Lp ℝ 2 (volume : Measure ℝ)) : ℝ :=
  Real.sqrt (∫ x : ℝ, weightedWeight V x * (f x) ^ 2)

theorem weightedL2Norm_def (V : ℝ → ℝ) (f : Lp ℝ 2 (volume : Measure ℝ)) :
    weightedL2Norm V f = Real.sqrt (∫ x : ℝ, weightedWeight V x * (f x) ^ 2) := (rfl)

/-- Nonnegativity of `weightedL2Norm`. -/
theorem weightedL2Norm_nonneg (V : ℝ → ℝ) (f : Lp ℝ 2 (volume : Measure ℝ)) :
    0 ≤ weightedL2Norm V f := Real.sqrt_nonneg _

@[simp, grind =]
theorem weightedL2Norm_zero (V : ℝ → ℝ) : weightedL2Norm V 0 = 0 := by
  rw [weightedL2Norm_def]
  have hae : (fun x : ℝ ↦ weightedWeight V x * ((0 : Lp ℝ 2 (volume : Measure ℝ)) x) ^ 2) =ᵐ[volume]
      0 := by
    filter_upwards [Lp.coeFn_zero ℝ 2 (volume : Measure ℝ)] with x hx
    rw [hx, Pi.zero_apply]; ring
  rw [integral_congr_ae hae]
  simp only [Pi.zero_apply, integral_zero, Real.sqrt_zero]

/-- Invariance of `weightedL2Norm` under negation. -/
theorem weightedL2Norm_neg (V : ℝ → ℝ) (f : Lp ℝ 2 (volume : Measure ℝ)) :
    weightedL2Norm V (-f) = weightedL2Norm V f := by
  rw [weightedL2Norm_def, weightedL2Norm_def]
  exact congrArg Real.sqrt (integral_congr_ae (by
    filter_upwards [Lp.coeFn_neg f] with x hx; rw [hx, Pi.neg_apply, neg_sq]))

/-- Squared weighted `L²(ℝ, w)` norm identity when `V > 0`. -/
theorem weightedL2Norm_sq {V : ℝ → ℝ} (hV_pos : ∀ x : ℝ, 0 < V x)
    (f : Lp ℝ 2 (volume : Measure ℝ)) :
    weightedL2Norm V f ^ 2 = ∫ x : ℝ, weightedWeight V x * (f x) ^ 2 :=
  Real.sq_sqrt (integral_nonneg fun x ↦
    mul_nonneg (weightedWeight_nonneg (fun y ↦ (hV_pos y).le) x) (sq_nonneg _))

/-- Homogeneous scaling of `weightedL2Norm`. -/
theorem weightedL2Norm_smul {V : ℝ → ℝ} (c : ℝ)
    (f : Lp ℝ 2 (volume : Measure ℝ)) :
    weightedL2Norm V (c • f) = |c| * weightedL2Norm V f := by
  rw [weightedL2Norm_def, weightedL2Norm_def]
  have hae : (fun x : ℝ ↦ weightedWeight V x * ((c • f) x) ^ 2) =ᵐ[volume]
      fun x ↦ c ^ 2 * (weightedWeight V x * (f x) ^ 2) := by
    filter_upwards [Lp.coeFn_smul c f] with x hx; rw [hx, Pi.smul_apply, smul_eq_mul, mul_pow]; ring
  rw [integral_congr_ae hae, integral_const_mul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

private lemma memLp_weighted_sqrt_mul {V : ℝ → ℝ} (hV_pos : ∀ x : ℝ, 0 < V x)
    {f : Lp ℝ 2 (volume : Measure ℝ)} (hf : MemWeightedL2 V f) :
    MemLp (fun x : ℝ ↦ Real.sqrt (weightedWeight V x) * f x) 2 (volume : Measure ℝ) := by
  classical
  have hf_int := memWeightedL2_iff V f |>.mp hf
  have hnonneg : ∀ x : ℝ, 0 ≤ weightedWeight V x := fun x ↦
    weightedWeight_nonneg (fun y ↦ (hV_pos y).le) x
  have hm : AEStronglyMeasurable (fun x : ℝ ↦ Real.sqrt (weightedWeight V x) * f x) volume := by
    obtain ⟨f₀, hf₀m, hf₀ae⟩ := Lp.aestronglyMeasurable f
    let s : Set ℝ := f₀ ⁻¹' Set.Ici 0
    have hs : NullMeasurableSet s volume := (hf₀m.measurable measurableSet_Ici).nullMeasurableSet
    have hsqrt_m : AEStronglyMeasurable
        (fun x : ℝ ↦ Real.sqrt (weightedWeight V x * (f x) ^ 2)) volume :=
      Real.continuous_sqrt.comp_aestronglyMeasurable hf_int.aestronglyMeasurable
    have hGm : AEStronglyMeasurable (s.piecewise
        (fun x ↦ Real.sqrt (weightedWeight V x * (f x) ^ 2))
        (fun x ↦ -Real.sqrt (weightedWeight V x * (f x) ^ 2))) volume :=
      AEStronglyMeasurable.piecewise hs hsqrt_m.restrict hsqrt_m.neg.restrict
    refine hGm.congr ?_
    filter_upwards [hf₀ae] with x hx
    by_cases hfx : 0 ≤ f x
    · have hxs : x ∈ s := by simpa [s, ← hx] using hfx
      rw [Set.piecewise_eq_of_mem _ _ _ hxs, Real.sqrt_mul (hnonneg x), Real.sqrt_sq_eq_abs,
        abs_of_nonneg hfx]
    · have hxs : x ∉ s := by simpa [s, ← hx] using hfx
      rw [Set.piecewise_eq_of_notMem _ _ _ hxs, Real.sqrt_mul (hnonneg x), Real.sqrt_sq_eq_abs,
        abs_of_neg (not_le.mp hfx)]; ring
  refine (memLp_two_iff_integrable_sq hm).mpr (hf_int.congr (Eventually.of_forall fun x ↦ ?_))
  dsimp only; rw [mul_pow, Real.sq_sqrt (hnonneg x)]

private lemma norm_toLp_eq_sqrt_integral {h : ℝ → ℝ} (hh : MemLp h 2 (volume : Measure ℝ)) :
    ‖hh.toLp h‖ = Real.sqrt (∫ x : ℝ, (h x) ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg (hh.toLp h)), ← real_inner_self_eq_norm_sq, L2.inner_def]
  exact congrArg Real.sqrt (integral_congr_ae (by
    filter_upwards [hh.coeFn_toLp] with x hx; simp [hx, sq]))

private lemma sqrt_integral_add_sq_le {f g : ℝ → ℝ} (hf : MemLp f 2 (volume : Measure ℝ))
    (hg : MemLp g 2 (volume : Measure ℝ)) :
    Real.sqrt (∫ x : ℝ, (f x + g x) ^ 2) ≤
      Real.sqrt (∫ x : ℝ, (f x) ^ 2) + Real.sqrt (∫ x : ℝ, (g x) ^ 2) := by
  have hfg := hf.add hg
  have heq : hfg.toLp (f + g) = hf.toLp f + hg.toLp g := by
    apply Lp.ext
    filter_upwards [hfg.coeFn_toLp, Lp.coeFn_add (hf.toLp f) (hg.toLp g),
      hf.coeFn_toLp, hg.coeFn_toLp] with x h1 h2 h3 h4
    rw [h1, h2, Pi.add_apply, Pi.add_apply, h3, h4]
  have hrew : (∫ x : ℝ, (f x + g x) ^ 2) = ∫ x : ℝ, ((f + g) x) ^ 2 := rfl
  rw [hrew, ← norm_toLp_eq_sqrt_integral hf, ← norm_toLp_eq_sqrt_integral hg,
    ← norm_toLp_eq_sqrt_integral hfg, heq]
  exact norm_add_le _ _

/-- Minkowski triangle inequality on `L²(ℝ, w)` when `V > 0`. -/
theorem weightedL2Norm_add_le {V : ℝ → ℝ} (hV_pos : ∀ x : ℝ, 0 < V x)
    {f g : Lp ℝ 2 (volume : Measure ℝ)} (hf : MemWeightedL2 V f) (hg : MemWeightedL2 V g) :
    weightedL2Norm V (f + g) ≤ weightedL2Norm V f + weightedL2Norm V g := by
  have hnonneg : ∀ x : ℝ, 0 ≤ weightedWeight V x := fun x ↦
    weightedWeight_nonneg (fun y ↦ (hV_pos y).le) x
  have hm := sqrt_integral_add_sq_le
    (memLp_weighted_sqrt_mul hV_pos hf) (memLp_weighted_sqrt_mul hV_pos hg)
  have hlhs : ∫ x : ℝ, (Real.sqrt (weightedWeight V x) * f x +
      Real.sqrt (weightedWeight V x) * g x) ^ 2 =
      ∫ x : ℝ, weightedWeight V x * ((f + g) x) ^ 2 := by
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_add f g] with x hx
    rw [hx, Pi.add_apply, ← mul_add, mul_pow, Real.sq_sqrt (hnonneg x)]
  have hrf : ∫ x : ℝ, (Real.sqrt (weightedWeight V x) * f x) ^ 2 =
      ∫ x : ℝ, weightedWeight V x * (f x) ^ 2 := integral_congr_ae (Eventually.of_forall fun x ↦ by
    dsimp only; rw [mul_pow, Real.sq_sqrt (hnonneg x)])
  have hrg : ∫ x : ℝ, (Real.sqrt (weightedWeight V x) * g x) ^ 2 =
      ∫ x : ℝ, weightedWeight V x * (g x) ^ 2 := integral_congr_ae (Eventually.of_forall fun x ↦ by
    dsimp only; rw [mul_pow, Real.sq_sqrt (hnonneg x)])
  rw [hlhs, hrf, hrg] at hm; exact hm

/-- Pointwise integrand `(u₁(x) + a(x) u₀(x))² / V(x)` for the weighted initial-data term. -/
def invSqrtPotIntegrand (a V : ℝ → ℝ) (u₀ : TauCeti.W1p (volume : Measure ℝ) ⊤ 2)
    (u₁ : Lp ℝ 2 (volume : Measure ℝ)) (x : ℝ) : ℝ :=
  (u₁ x + a x * TauCeti.h1ValueL u₀ x) ^ 2 / V x

theorem invSqrtPotIntegrand_def (a V : ℝ → ℝ) (u₀ : TauCeti.W1p (volume : Measure ℝ) ⊤ 2)
    (u₁ : Lp ℝ 2 (volume : Measure ℝ)) (x : ℝ) :
    invSqrtPotIntegrand a V u₀ u₁ x = (u₁ x + a x * TauCeti.h1ValueL u₀ x) ^ 2 / V x := (rfl)

/-- Pointwise nonnegativity of `invSqrtPotIntegrand` when `V ≥ 0`. -/
theorem invSqrtPotIntegrand_nonneg {a V : ℝ → ℝ} (hV_nonneg : ∀ x : ℝ, 0 ≤ V x)
    (u₀ : TauCeti.W1p (volume : Measure ℝ) ⊤ 2) (u₁ : Lp ℝ 2 (volume : Measure ℝ)) (x : ℝ) :
    0 ≤ invSqrtPotIntegrand a V u₀ u₁ x := div_nonneg (sq_nonneg _) (hV_nonneg x)

/-- Squared weighted initial-data integral `∫ (u₁(x) + a(x) u₀(x))² / V(x) dx`. -/
def invSqrtPotNormSq (a V : ℝ → ℝ) (u₀ : TauCeti.W1p (volume : Measure ℝ) ⊤ 2)
    (u₁ : Lp ℝ 2 (volume : Measure ℝ)) : ℝ :=
  ∫ x : ℝ, invSqrtPotIntegrand a V u₀ u₁ x

theorem invSqrtPotNormSq_def (a V : ℝ → ℝ) (u₀ : TauCeti.W1p (volume : Measure ℝ) ⊤ 2)
    (u₁ : Lp ℝ 2 (volume : Measure ℝ)) :
    invSqrtPotNormSq a V u₀ u₁ = ∫ x : ℝ, invSqrtPotIntegrand a V u₀ u₁ x := (rfl)

/-- Nonnegativity of `invSqrtPotNormSq` when `V ≥ 0`. -/
theorem invSqrtPotNormSq_nonneg {a V : ℝ → ℝ} (hV_nonneg : ∀ x : ℝ, 0 ≤ V x)
    (u₀ : TauCeti.W1p (volume : Measure ℝ) ⊤ 2) (u₁ : Lp ℝ 2 (volume : Measure ℝ)) :
    0 ≤ invSqrtPotNormSq a V u₀ u₁ := integral_nonneg (invSqrtPotIntegrand_nonneg hV_nonneg u₀ u₁)

@[simp, grind =]
theorem invSqrtPotNormSq_zero (a V : ℝ → ℝ) : invSqrtPotNormSq a V 0 0 = 0 := by
  rw [invSqrtPotNormSq_def]
  have hae : invSqrtPotIntegrand a V 0 0 =ᵐ[volume] 0 := by
    filter_upwards [Lp.coeFn_zero ℝ 2 (volume : Measure ℝ)] with x hx
    rw [invSqrtPotIntegrand_def, map_zero, hx, Pi.zero_apply]; simp
  rw [integral_congr_ae hae]; simp only [Pi.zero_apply, integral_zero]

/-- Weighted initial-data `L²` norm `‖(u₁ + a u₀) / √V‖`. -/
def invSqrtPotNorm (a V : ℝ → ℝ) (u₀ : TauCeti.W1p (volume : Measure ℝ) ⊤ 2)
    (u₁ : Lp ℝ 2 (volume : Measure ℝ)) : ℝ := Real.sqrt (invSqrtPotNormSq a V u₀ u₁)

theorem invSqrtPotNorm_def (a V : ℝ → ℝ) (u₀ : TauCeti.W1p (volume : Measure ℝ) ⊤ 2)
    (u₁ : Lp ℝ 2 (volume : Measure ℝ)) :
    invSqrtPotNorm a V u₀ u₁ = Real.sqrt (invSqrtPotNormSq a V u₀ u₁) := (rfl)

/-- Nonnegativity of `invSqrtPotNorm`. -/
theorem invSqrtPotNorm_nonneg (a V : ℝ → ℝ) (u₀ : TauCeti.W1p (volume : Measure ℝ) ⊤ 2)
    (u₁ : Lp ℝ 2 (volume : Measure ℝ)) : 0 ≤ invSqrtPotNorm a V u₀ u₁ := Real.sqrt_nonneg _

/-- Squared norm identity `invSqrtPotNorm a V u₀ u₁ ^ 2 = invSqrtPotNormSq a V u₀ u₁` for
nonnegative `V`. -/
theorem invSqrtPotNorm_sq {a V : ℝ → ℝ} (hV_nonneg : ∀ x : ℝ, 0 ≤ V x)
    (u₀ : TauCeti.W1p (volume : Measure ℝ) ⊤ 2) (u₁ : Lp ℝ 2 (volume : Measure ℝ)) :
    invSqrtPotNorm a V u₀ u₁ ^ 2 = invSqrtPotNormSq a V u₀ u₁ :=
  Real.sq_sqrt (invSqrtPotNormSq_nonneg hV_nonneg u₀ u₁)

@[simp, grind =]
theorem invSqrtPotNorm_zero (a V : ℝ → ℝ) : invSqrtPotNorm a V 0 0 = 0 := by
  simp [invSqrtPotNorm_def]

private lemma invSqrt_aestronglyMeasurable {V : ℝ → ℝ} (hV : IsPotentialV1 V) :
    AEStronglyMeasurable (fun x : ℝ ↦ (Real.sqrt (V x))⁻¹) volume :=
  (hV.isBC.continuous.sqrt.inv₀ fun x ↦
    (Real.sqrt_pos.mpr (hV.pos x)).ne').measurable.aestronglyMeasurable

private lemma memLp_invSqrt_term1 {V : ℝ → ℝ} (hV : IsPotentialV1 V)
    {u₁ : Lp ℝ 2 (volume : Measure ℝ)} (hu₁ : MemWeightedL2 V u₁) :
    MemLp (fun x : ℝ ↦ u₁ x / Real.sqrt (V x)) 2 (volume : Measure ℝ) := by
  have hm : AEStronglyMeasurable (fun x : ℝ ↦ u₁ x / Real.sqrt (V x)) volume := by
    rw [show (fun x : ℝ ↦ u₁ x / Real.sqrt (V x)) =
      (u₁ : ℝ → ℝ) * (fun x : ℝ ↦ (Real.sqrt (V x))⁻¹) from
      funext fun _ ↦ div_eq_mul_inv _ _]
    exact (Lp.aestronglyMeasurable u₁).mul (invSqrt_aestronglyMeasurable hV)
  refine (memLp_two_iff_integrable_sq hm).mpr
    (hu₁.integrable_inv_mul_sq.congr (Eventually.of_forall fun x ↦ ?_))
  dsimp only; rw [div_pow, Real.sq_sqrt (hV.nonneg x)]; ring

private lemma memLp_invSqrt_term2 {a V : ℝ → ℝ} (ha : IsDampingA1 a) (hV : IsPotentialV1 V)
    {u₀ : TauCeti.W1p (volume : Measure ℝ) ⊤ 2} (hu₀ : MemWeightedL2 V (TauCeti.h1ValueL u₀)) :
    MemLp (fun x : ℝ ↦ a x * TauCeti.h1ValueL u₀ x / Real.sqrt (V x)) 2 (volume : Measure ℝ) := by
  have hm : AEStronglyMeasurable
      (fun x : ℝ ↦ a x * TauCeti.h1ValueL u₀ x / Real.sqrt (V x)) volume := by
    rw [show (fun x : ℝ ↦ a x * TauCeti.h1ValueL u₀ x / Real.sqrt (V x)) =
      (a * (TauCeti.h1ValueL u₀ : ℝ → ℝ)) * (fun x : ℝ ↦ (Real.sqrt (V x))⁻¹) from
      funext fun _ ↦ div_eq_mul_inv _ _]
    exact (ha.isBC.continuous.measurable.aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable (TauCeti.h1ValueL u₀))).mul (invSqrt_aestronglyMeasurable hV)
  refine (memLp_two_iff_integrable_sq hm).mpr
    ((hu₀.integrable_inv_mul_sq.const_mul (ha.isBC.linftyNorm ^ 2)).mono' (hm.pow 2)
      (Eventually.of_forall fun x ↦ ?_))
  rw [Real.norm_eq_abs, abs_sq, div_pow, mul_pow, Real.sq_sqrt (hV.nonneg x)]
  have ha2 : (a x) ^ 2 ≤ ha.isBC.linftyNorm ^ 2 := by
    rw [← sq_abs (a x)]
    exact pow_le_pow_left₀ (abs_nonneg _) (ha.isBC.abs_le_linftyNorm x) 2
  rw [show a x ^ 2 * TauCeti.h1ValueL u₀ x ^ 2 / V x =
    a x ^ 2 * ((V x)⁻¹ * TauCeti.h1ValueL u₀ x ^ 2) by ring]
  exact mul_le_mul_of_nonneg_right ha2 (mul_nonneg (inv_nonneg.mpr (hV.nonneg x)) (sq_nonneg _))

private lemma memLp_invSqrt_sum {a V : ℝ → ℝ} (ha : IsDampingA1 a) (hV : IsPotentialV1 V)
    {u₀ : TauCeti.W1p (volume : Measure ℝ) ⊤ 2} {u₁ : Lp ℝ 2 (volume : Measure ℝ)}
    (hu₀ : MemWeightedL2 V (TauCeti.h1ValueL u₀)) (hu₁ : MemWeightedL2 V u₁) :
    MemLp (fun x : ℝ ↦ (u₁ x + a x * TauCeti.h1ValueL u₀ x) / Real.sqrt (V x)) 2
      (volume : Measure ℝ) :=
  ((memLp_invSqrt_term1 hV hu₁).add (memLp_invSqrt_term2 ha hV hu₀)).ae_eq
    (Eventually.of_forall fun x ↦ by simp only [Pi.add_apply]; ring)

/-- Integrability of `(u₁(x) + a(x) u₀(x))² / V(x)` for initial data in
`(H¹(ℝ) ∩ L²(ℝ, w)) × L²(ℝ, w)`. -/
theorem integrable_invSqrtPotIntegrand {a V : ℝ → ℝ} (ha : IsDampingA1 a) (hV : IsPotentialV1 V)
    {u₀ : TauCeti.W1p (volume : Measure ℝ) ⊤ 2} {u₁ : Lp ℝ 2 (volume : Measure ℝ)}
    (hu₀ : MemWeightedL2 V (TauCeti.h1ValueL u₀)) (hu₁ : MemWeightedL2 V u₁) :
    Integrable (invSqrtPotIntegrand a V u₀ u₁) volume := by
  refine (memLp_invSqrt_sum ha hV hu₀ hu₁).integrable_sq.congr (Eventually.of_forall fun x ↦ ?_)
  dsimp only; rw [invSqrtPotIntegrand_def, div_pow, Real.sq_sqrt (hV.nonneg x)]

private lemma invSqrtPotNorm_eq_sqrt_integral {a V : ℝ → ℝ} (hV : IsPotentialV1 V)
    (u₀ : TauCeti.W1p (volume : Measure ℝ) ⊤ 2) (u₁ : Lp ℝ 2 (volume : Measure ℝ)) :
    invSqrtPotNorm a V u₀ u₁ =
      Real.sqrt (∫ x : ℝ, ((u₁ x + a x * TauCeti.h1ValueL u₀ x) / Real.sqrt (V x)) ^ 2) := by
  rw [invSqrtPotNorm_def, invSqrtPotNormSq_def]
  congr 1
  exact integral_congr_ae (Eventually.of_forall fun x ↦ by
    dsimp only; rw [invSqrtPotIntegrand_def, div_pow, Real.sq_sqrt (hV.nonneg x)])

/-- Triangle inequality for `invSqrtPotNorm` under addition. -/
theorem invSqrtPotNorm_add_le {a V : ℝ → ℝ} (ha : IsDampingA1 a) (hV : IsPotentialV1 V)
    {u₀₁ u₀₂ : TauCeti.W1p (volume : Measure ℝ) ⊤ 2} {u₁₁ u₁₂ : Lp ℝ 2 (volume : Measure ℝ)}
    (hu₀₁ : MemWeightedL2 V (TauCeti.h1ValueL u₀₁)) (hu₁₁ : MemWeightedL2 V u₁₁)
    (hu₀₂ : MemWeightedL2 V (TauCeti.h1ValueL u₀₂)) (hu₁₂ : MemWeightedL2 V u₁₂) :
    invSqrtPotNorm a V (u₀₁ + u₀₂) (u₁₁ + u₁₂) ≤
      invSqrtPotNorm a V u₀₁ u₁₁ + invSqrtPotNorm a V u₀₂ u₁₂ := by
  have hm := sqrt_integral_add_sq_le
    (memLp_invSqrt_sum ha hV hu₀₁ hu₁₁) (memLp_invSqrt_sum ha hV hu₀₂ hu₁₂)
  have hlhs : ∫ x : ℝ,
      ((u₁₁ x + a x * TauCeti.h1ValueL u₀₁ x) / Real.sqrt (V x) +
        (u₁₂ x + a x * TauCeti.h1ValueL u₀₂ x) / Real.sqrt (V x)) ^ 2 =
      invSqrtPotNormSq a V (u₀₁ + u₀₂) (u₁₁ + u₁₂) := by
    rw [invSqrtPotNormSq_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_add u₁₁ u₁₂,
      Lp.coeFn_add (TauCeti.h1ValueL u₀₁) (TauCeti.h1ValueL u₀₂)] with x h1 h0
    rw [invSqrtPotIntegrand_def, map_add, h1, h0, Pi.add_apply, Pi.add_apply, ← add_div, div_pow,
      Real.sq_sqrt (hV.nonneg x)]
    ring_nf
  rw [invSqrtPotNorm_eq_sqrt_integral hV u₀₁ u₁₁, invSqrtPotNorm_eq_sqrt_integral hV u₀₂ u₁₂,
    invSqrtPotNorm_def, ← hlhs]
  exact hm

/-- Triangle inequality for `invSqrtPotNorm` under subtraction. -/
theorem invSqrtPotNorm_sub_le {a V : ℝ → ℝ} (ha : IsDampingA1 a) (hV : IsPotentialV1 V)
    {u₀₁ u₀₂ : TauCeti.W1p (volume : Measure ℝ) ⊤ 2} {u₁₁ u₁₂ : Lp ℝ 2 (volume : Measure ℝ)}
    (hu₀₁ : MemWeightedL2 V (TauCeti.h1ValueL u₀₁)) (hu₁₁ : MemWeightedL2 V u₁₁)
    (hu₀₂ : MemWeightedL2 V (TauCeti.h1ValueL u₀₂)) (hu₁₂ : MemWeightedL2 V u₁₂) :
    invSqrtPotNorm a V (u₀₁ - u₀₂) (u₁₁ - u₁₂) ≤
      invSqrtPotNorm a V u₀₁ u₁₁ + invSqrtPotNorm a V u₀₂ u₁₂ := by
  have hneg : invSqrtPotNorm a V (-u₀₂) (-u₁₂) = invSqrtPotNorm a V u₀₂ u₁₂ := by
    rw [invSqrtPotNorm_def, invSqrtPotNorm_def, invSqrtPotNormSq_def, invSqrtPotNormSq_def]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_neg u₁₂, Lp.coeFn_neg (TauCeti.h1ValueL u₀₂)] with x h1 h0
    simp only [invSqrtPotIntegrand_def, map_neg, h1, h0, Pi.neg_apply]; ring_nf
  rw [sub_eq_add_neg, sub_eq_add_neg, ← hneg]
  exact invSqrtPotNorm_add_le ha hV hu₀₁ hu₁₁ (by rw [map_neg]; exact hu₀₂.neg) hu₁₂.neg

/-- Upper bound on `invSqrtPotNorm` in terms of `weightedL2Norm` of `u₁` and `u₀`. -/
theorem invSqrtPotNorm_le {a V : ℝ → ℝ} (ha : IsDampingA1 a) (hV : IsPotentialV1 V)
    {u₀ : TauCeti.W1p (volume : Measure ℝ) ⊤ 2} {u₁ : Lp ℝ 2 (volume : Measure ℝ)}
    (hu₀ : MemWeightedL2 V (TauCeti.h1ValueL u₀)) (hu₁ : MemWeightedL2 V u₁) :
    invSqrtPotNorm a V u₀ u₁ ≤
      weightedL2Norm V u₁ + ha.isBC.linftyNorm * weightedL2Norm V (TauCeti.h1ValueL u₀) := by
  have hm := sqrt_integral_add_sq_le
    (memLp_invSqrt_term1 hV hu₁) (memLp_invSqrt_term2 ha hV hu₀)
  have hlhs : ∫ x : ℝ, (u₁ x / Real.sqrt (V x) +
      a x * TauCeti.h1ValueL u₀ x / Real.sqrt (V x)) ^ 2 = invSqrtPotNormSq a V u₀ u₁ := by
    rw [invSqrtPotNormSq_def]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by
      dsimp only; rw [invSqrtPotIntegrand_def, ← add_div, div_pow, Real.sq_sqrt (hV.nonneg x)])
  have ht1 : ∫ x : ℝ, (u₁ x / Real.sqrt (V x)) ^ 2 ≤
      ∫ x : ℝ, weightedWeight V x * (u₁ x) ^ 2 := by
    refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (memWeightedL2_iff V u₁ |>.mp hu₁) (Eventually.of_forall fun x ↦ ?_)
    dsimp only; rw [div_pow, Real.sq_sqrt (hV.nonneg x), div_eq_inv_mul, weightedWeight_def]
    nlinarith [sq_nonneg (u₁ x)]
  have ht2 : ∫ x : ℝ, (a x * TauCeti.h1ValueL u₀ x / Real.sqrt (V x)) ^ 2 ≤
      ha.isBC.linftyNorm ^ 2 * ∫ x : ℝ, weightedWeight V x * (TauCeti.h1ValueL u₀ x) ^ 2 := by
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _)
      ((memWeightedL2_iff V (TauCeti.h1ValueL u₀) |>.mp hu₀).const_mul _)
      (Eventually.of_forall fun x ↦ ?_)
    dsimp only; rw [div_pow, mul_pow, Real.sq_sqrt (hV.nonneg x), weightedWeight_def]
    have ha2 : (a x) ^ 2 ≤ ha.isBC.linftyNorm ^ 2 := by
      rw [← sq_abs (a x)]; exact pow_le_pow_left₀ (abs_nonneg _) (ha.isBC.abs_le_linftyNorm x) 2
    have hinv : (V x)⁻¹ * TauCeti.h1ValueL u₀ x ^ 2 ≤
        (1 + (V x)⁻¹) * TauCeti.h1ValueL u₀ x ^ 2 := by
      nlinarith [sq_nonneg (TauCeti.h1ValueL u₀ x)]
    rw [show a x ^ 2 * TauCeti.h1ValueL u₀ x ^ 2 / V x =
      a x ^ 2 * ((V x)⁻¹ * TauCeti.h1ValueL u₀ x ^ 2) by ring]
    exact (mul_le_mul_of_nonneg_right ha2
      (mul_nonneg (inv_nonneg.mpr (hV.nonneg x)) (sq_nonneg _))).trans
      (mul_le_mul_of_nonneg_left hinv (sq_nonneg _))
  have hs2 : Real.sqrt (∫ x : ℝ, (a x * TauCeti.h1ValueL u₀ x / Real.sqrt (V x)) ^ 2) ≤
      ha.isBC.linftyNorm * weightedL2Norm V (TauCeti.h1ValueL u₀) :=
    (Real.sqrt_le_sqrt ht2).trans_eq (by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq ha.isBC.linftyNorm_nonneg, weightedL2Norm_def])
  rw [invSqrtPotNorm_def, ← hlhs]
  exact hm.trans (add_le_add (Real.sqrt_le_sqrt ht1) hs2)

/-- Quadratic upper bound on `invSqrtPotNormSq` in terms of `weightedL2Norm` of `u₁` and `u₀`. -/
theorem invSqrtPotNormSq_le {a V : ℝ → ℝ} (ha : IsDampingA1 a) (hV : IsPotentialV1 V)
    {u₀ : TauCeti.W1p (volume : Measure ℝ) ⊤ 2} {u₁ : Lp ℝ 2 (volume : Measure ℝ)}
    (hu₀ : MemWeightedL2 V (TauCeti.h1ValueL u₀)) (hu₁ : MemWeightedL2 V u₁) :
    invSqrtPotNormSq a V u₀ u₁ ≤
      2 * (weightedL2Norm V u₁ ^ 2 +
        ha.isBC.linftyNorm ^ 2 * weightedL2Norm V (TauCeti.h1ValueL u₀) ^ 2) := by
  have hsq : invSqrtPotNorm a V u₀ u₁ ^ 2 ≤
      (weightedL2Norm V u₁ + ha.isBC.linftyNorm * weightedL2Norm V (TauCeti.h1ValueL u₀)) ^ 2 :=
    pow_le_pow_left₀ (invSqrtPotNorm_nonneg a V u₀ u₁) (invSqrtPotNorm_le ha hV hu₀ hu₁) 2
  rw [invSqrtPotNorm_sq hV.nonneg u₀ u₁] at hsq
  nlinarith [sq_nonneg
    (weightedL2Norm V u₁ - ha.isBC.linftyNorm * weightedL2Norm V (TauCeti.h1ValueL u₀))]

/-- Combined initial-data norm `I_0` of order `μ`:
`(‖u₀‖_{H¹}^μ + ‖u₁‖_{L²}^μ + ‖(u₁ + a u₀) / √V‖_{L²}^μ)^{1/μ}`. -/
def initialDataNorm (μ : ℕ) (a V : ℝ → ℝ) (u₀ : TauCeti.W1p (volume : Measure ℝ) ⊤ 2)
    (u₁ : Lp ℝ 2 (volume : Measure ℝ)) : ℝ :=
  (‖u₀‖ ^ μ + ‖u₁‖ ^ μ + invSqrtPotNorm a V u₀ u₁ ^ μ) ^ ((μ : ℝ)⁻¹)

theorem initialDataNorm_def (μ : ℕ) (a V : ℝ → ℝ) (u₀ : TauCeti.W1p (volume : Measure ℝ) ⊤ 2)
    (u₁ : Lp ℝ 2 (volume : Measure ℝ)) :
    initialDataNorm μ a V u₀ u₁ =
      (‖u₀‖ ^ μ + ‖u₁‖ ^ μ + invSqrtPotNorm a V u₀ u₁ ^ μ) ^ ((μ : ℝ)⁻¹) := (rfl)

/-- Nonnegativity of `initialDataNorm`. -/
theorem initialDataNorm_nonneg (μ : ℕ) (a V : ℝ → ℝ) (u₀ : TauCeti.W1p (volume : Measure ℝ) ⊤ 2)
    (u₁ : Lp ℝ 2 (volume : Measure ℝ)) : 0 ≤ initialDataNorm μ a V u₀ u₁ := by
  rw [initialDataNorm_def]
  exact Real.rpow_nonneg (by positivity [invSqrtPotNorm_nonneg a V u₀ u₁]) _

@[simp, grind =]
theorem initialDataNorm_one (a V : ℝ → ℝ) (u₀ : TauCeti.W1p (volume : Measure ℝ) ⊤ 2)
    (u₁ : Lp ℝ 2 (volume : Measure ℝ)) :
    initialDataNorm 1 a V u₀ u₁ = ‖u₀‖ + ‖u₁‖ + invSqrtPotNorm a V u₀ u₁ := by
  simp [initialDataNorm_def]

/-- Squared initial-data norm identity for `μ = 2` when `0 ≤ invSqrtPotNormSq a V u₀ u₁`. -/
theorem initialDataNorm_two_sq {a V : ℝ → ℝ} {u₀ : TauCeti.W1p (volume : Measure ℝ) ⊤ 2}
    {u₁ : Lp ℝ 2 (volume : Measure ℝ)} (h_nonneg : 0 ≤ invSqrtPotNormSq a V u₀ u₁) :
    initialDataNorm 2 a V u₀ u₁ ^ 2 = ‖u₀‖ ^ 2 + ‖u₁‖ ^ 2 + invSqrtPotNormSq a V u₀ u₁ := by
  rw [initialDataNorm_def, Nat.cast_ofNat, ← one_div, ← Real.sqrt_eq_rpow]
  have hsum : 0 ≤ ‖u₀‖ ^ 2 + ‖u₁‖ ^ 2 + invSqrtPotNorm a V u₀ u₁ ^ 2 := by positivity
  rw [Real.sq_sqrt hsum, invSqrtPotNorm_def, Real.sq_sqrt h_nonneg]

/-- Comparison `I_0^{(2)} ≤ I_0^{(1)}`. -/
theorem initialDataNorm_two_le_one (a V : ℝ → ℝ) (u₀ : TauCeti.W1p (volume : Measure ℝ) ⊤ 2)
    (u₁ : Lp ℝ 2 (volume : Measure ℝ)) :
    initialDataNorm 2 a V u₀ u₁ ≤ initialDataNorm 1 a V u₀ u₁ := by
  rw [initialDataNorm_def, initialDataNorm_one, Nat.cast_ofNat, ← one_div, ← Real.sqrt_eq_rpow]
  refine Real.sqrt_le_iff.mpr ⟨by positivity [invSqrtPotNorm_nonneg a V u₀ u₁], ?_⟩
  nlinarith [norm_nonneg u₀, norm_nonneg u₁, invSqrtPotNorm_nonneg a V u₀ u₁]

/-- Comparison `I_0^{(1)} ≤ √3 I_0^{(2)}`. -/
theorem initialDataNorm_one_le_sqrt_three_mul_two (a V : ℝ → ℝ)
    (u₀ : TauCeti.W1p (volume : Measure ℝ) ⊤ 2) (u₁ : Lp ℝ 2 (volume : Measure ℝ)) :
    initialDataNorm 1 a V u₀ u₁ ≤ Real.sqrt 3 * initialDataNorm 2 a V u₀ u₁ := by
  rw [initialDataNorm_one, initialDataNorm_def, Nat.cast_ofNat, ← one_div, ← Real.sqrt_eq_rpow]
  have hsq : (‖u₀‖ + ‖u₁‖ + invSqrtPotNorm a V u₀ u₁) ^ 2 ≤
      3 * (‖u₀‖ ^ 2 + ‖u₁‖ ^ 2 + invSqrtPotNorm a V u₀ u₁ ^ 2) := by
    nlinarith [sq_nonneg (‖u₀‖ - ‖u₁‖), sq_nonneg (‖u₁‖ - invSqrtPotNorm a V u₀ u₁),
      sq_nonneg (invSqrtPotNorm a V u₀ u₁ - ‖u₀‖)]
  have hsqrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (by positivity [invSqrtPotNorm_nonneg a V u₀ u₁]),
    Real.sqrt_mul (by norm_num)] at hsqrt


end Papers.arxiv_2302_08114
