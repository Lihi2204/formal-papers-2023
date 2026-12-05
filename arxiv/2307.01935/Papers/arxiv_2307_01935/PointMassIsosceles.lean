module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jodin Morey, "Relative Equilibria of
   Dumbbells Orbiting in a Planar Newtonian Gravitational System", arXiv:2307.01935v1,
   https://arxiv.org/abs/2307.01935. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Topology.Order.LocalExtr
public import Papers.arxiv_2307_01935.PointMassDumbbell
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Topology.Order.IntermediateValue
/-! # Planar Dumbbell and Point-Mass Problem: Isosceles Triangle Relative Equilibria
Section 4.3.2 (lines 766–863) of Jodin Morey, *Relative Equilibria of Dumbbells Orbiting in a Planar
Newtonian Gravitational System* (`arXiv:2307.01935v1`), under standard Lean axioms:
`PointMassDumbbell.isosceles_bifurcation_classification`, Erratum 3 angle interval repair,
Erratum 4 saddle vs. sub-bifurcation local-maximum dichotomy, linear stability witness, and
super-threshold linear instability. -/
@[expose] public section
namespace Papers.arxiv_2307_01935
open Filter Set Matrix Polynomial
open scoped Topology
/-! ### 1. Elementary Power, Derivative, and Directional Extremum Helpers -/
private lemma rpow_one_fourth_pow_four {z : ℝ} (hz : 0 ≤ z) : (z ^ (1 / 4 : ℝ)) ^ 4 = z := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hz]; norm_num
private lemma rpow_three_fourths_sq {z : ℝ} (hz : 0 ≤ z) :
    (z ^ (3 / 4 : ℝ)) ^ 2 = (Real.sqrt z) ^ 3 := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast _ 2, ← Real.rpow_natCast _ 3, ← Real.rpow_mul hz,
    ← Real.rpow_mul hz]; norm_num
private lemma hasDerivAt_grav_term {d : ℝ → ℝ} {a c r : ℝ} (x : ℝ) (hd_pos : 0 < d r)
    (hd_nn : ∀ r', 0 ≤ d r') (hd_sq : ∀ r', (d r') ^ 2 = (r' + a) ^ 2 + c) :
    HasDerivAt (fun r' ↦ x * (r' + a) / (d r') ^ 3)
      (x / (d r) ^ 3 - 3 * x * (r + a) ^ 2 / (d r) ^ 5) r := by
  have hd_eq : ∀ r', d r' = Real.sqrt ((r' + a) ^ 2 + c) := fun r' ↦ by
    rw [← hd_sq r', Real.sqrt_sq (hd_nn r')]
  have hdSq : HasDerivAt (fun r' ↦ (r' + a) ^ 2 + c) (2 * (r + a)) r := by
    simpa using (((hasDerivAt_id' r).add_const a).fun_pow 2).add_const c
  have hp : HasDerivAt (fun r' ↦ (d r') ^ 3) (3 * (d r) ^ 2 * (2 * (r + a) / (2 * d r))) r :=
    (((hdSq.sqrt (hd_sq r ▸ sq_pos_of_pos hd_pos).ne').fun_pow 3).congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ by dsimp; rw [hd_eq t])).congr_deriv (by rw [← hd_eq r]; ring)
  have hinv : HasDerivAt (fun r' ↦ 1 / (d r') ^ 3) (-3 * (r + a) / (d r) ^ 5) r :=
    ((hp.inv (pow_ne_zero 3 hd_pos.ne')).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ one_div _)).congr_deriv (by field_simp [hd_pos.ne'])
  exact (((((hasDerivAt_id' r).add_const a).const_mul x).fun_mul hinv).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ div_eq_mul_one_div _ _)).congr_deriv
    (by field_simp [hd_pos.ne']; ring)
private lemma not_isLocalMax_of_deriv_pos {g : ℝ → ℝ} {t₀ : ℝ} (hg : ContDiffAt ℝ 2 g t₀)
    (h1 : deriv g t₀ = 0) (h2 : 0 < deriv (deriv g) t₀) : ¬ IsLocalMax g t₀ := fun hmax ↦ by
  have hs := (Optimization.isStrictLocalMinOn_iff g univ t₀).1
    (isStrictLocalMinOn_of_deriv_deriv_pos (mem_univ t₀) hg h1 h2)
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.1
    (hs.2.and (show ∀ᶠ t in 𝓝 t₀, g t ≤ g t₀ from hmax))
  have hh := hb (y := t₀ + ε / 2)
    (by rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hε)]; exact half_lt_self hε)
  linarith [hh.1 trivial (by linarith [half_pos hε]), hh.2]
private lemma not_isLocalMin_of_deriv_neg {f : ℝ → ℝ} {x₀ : ℝ} (hf : ContDiffAt ℝ 2 f x₀)
    (h1 : deriv f x₀ = 0) (h2 : deriv (deriv f) x₀ < 0) : ¬ IsLocalMin f x₀ := fun hmin ↦
  not_isLocalMax_of_deriv_pos (g := -f) hf.neg (by rw [deriv.neg']; dsimp; rw [h1, neg_zero])
    (by rw [deriv.neg', show (fun x ↦ -deriv f x) = -deriv f from rfl, deriv.neg']; dsimp; linarith)
    ((show ∀ᶠ u in 𝓝 x₀, f x₀ ≤ f u from hmin).mono fun _ hu ↦ neg_le_neg hu)
private lemma not_isLocalMaxOn_of_quad_pos {V : (Fin 2 → ℝ) → ℝ} {Ω : Set (Fin 2 → ℝ)}
    {q₀ w : Fin 2 → ℝ} (hΩ : IsOpen Ω) (hq₀ : q₀ ∈ Ω) (hV : ContDiffAt ℝ 2 V q₀)
    (hcrit : fderiv ℝ V q₀ = 0) (hw : 0 < w ⬝ᵥ (coordHessian V q₀ *ᵥ w)) :
    ¬ IsLocalMaxOn V Ω q₀ := fun hmax ↦ by
  let γ : ℝ → Fin 2 → ℝ := fun t ↦ q₀ + t • w; have h0 : γ 0 = q₀ := by simp [γ]
  have hγ : ContDiff ℝ 2 γ := contDiff_const.add (contDiff_id.smul contDiff_const)
  have hγ_d : ∀ s : ℝ, HasDerivAt γ w s := fun s ↦
    (((hasDerivAt_id' s).smul_const w).const_add q₀).congr_deriv (by simp)
  have hev : deriv (V ∘ γ) =ᶠ[𝓝 (0 : ℝ)] fun s ↦ fderiv ℝ V (γ s) w := by
    filter_upwards [hγ.continuous.continuousAt.eventually
      (h0 ▸ (hV.eventually (by norm_num)).mono fun _ hq ↦ hq.differentiableAt (by norm_num))]
      with s hs using (hs.hasFDerivAt.comp_hasDerivAt s (hγ_d s)).deriv
  have hd2 : HasFDerivAt (fderiv ℝ V) (fderiv ℝ (fderiv ℝ V) q₀) (γ 0) :=
    h0 ▸ ((hV.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have hdd : deriv (deriv (V ∘ γ)) 0 = w ⬝ᵥ (coordHessian V q₀ *ᵥ w) := by
    rw [hev.deriv_eq, show (fun s ↦ (fderiv ℝ V (γ s)) w) =
      ((ContinuousLinearMap.apply ℝ ℝ w) ∘ (fderiv ℝ V ∘ γ)) from rfl,
      ((ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp_hasDerivAt 0
        (hd2.comp_hasDerivAt 0 (hγ_d 0))).deriv]
    simp [ContinuousLinearMap.apply_apply, fderiv_fderiv_pi_eq_dotProduct_mulVec]
  have hf0 : HasFDerivAt V (0 : (Fin 2 → ℝ) →L[ℝ] ℝ) (γ 0) :=
    h0.symm ▸ (hcrit ▸ (hV.differentiableAt (by norm_num)).hasFDerivAt)
  exact not_isLocalMax_of_deriv_pos ((h0.symm ▸ hV).comp 0 hγ.contDiffAt)
    (((hf0.comp_hasDerivAt 0 (hγ_d 0)).congr_deriv (by simp)).deriv) (hdd.symm ▸ hw)
    ((hγ.continuous.continuousAt.eventually
      (h0.symm ▸ hmax.isLocalMax (hΩ.mem_nhds hq₀))).mono fun _ ht ↦ by simpa [h0] using ht)
/-! ### 2. Beletskii–Ponomareva Isosceles Relation, Minimum Radius & Angular Momentum Curve -/
namespace PointMassDumbbell
variable (P : PointMassDumbbell)
/-- Minimum isosceles radius `r_min = |x₂ - x₁| / 2` (line 782). -/
noncomputable def isoscelesMinRadius : ℝ := |P.x₂ - P.x₁| / 2
private lemma isoscelesMinRadius_def : P.isoscelesMinRadius = |P.x₂ - P.x₁| / 2 := rfl
/-- Non-negativity `0 ≤ isoscelesMinRadius`. -/
theorem isoscelesMinRadius_nonneg : 0 ≤ P.isoscelesMinRadius :=
  div_nonneg (abs_nonneg _) zero_le_two
private lemma sq_isoscelesMinRadius : P.isoscelesMinRadius ^ 2 = (P.x₂ - P.x₁) ^ 2 / 4 := by
  rw [isoscelesMinRadius, div_pow, sq_abs]; norm_num
private lemma isoscelesMinRadius_eq_zero_iff_eq : P.isoscelesMinRadius = 0 ↔ P.x₁ = P.x₂ := by
  rw [isoscelesMinRadius, div_eq_zero_iff, or_iff_left two_ne_zero, abs_eq_zero, sub_eq_zero,
    eq_comm]
/-- `isoscelesMinRadius = 0` iff the dumbbell masses are equal (`x₁ = 1 / 2`). -/
theorem isoscelesMinRadius_eq_zero_iff : P.isoscelesMinRadius = 0 ↔ P.x₁ = 1 / 2 :=
  P.isoscelesMinRadius_eq_zero_iff_eq.trans ⟨fun _ ↦ by linarith [P.hx_sum],
    fun _ ↦ by linarith [P.hx_sum]⟩
private lemma isoscelesMinRadius_pos_iff : 0 < P.isoscelesMinRadius ↔ P.x₁ ≠ P.x₂ :=
  ⟨fun h heq ↦ h.ne' (P.isoscelesMinRadius_eq_zero_iff_eq.2 heq), fun hne ↦ lt_of_le_of_ne
    P.isoscelesMinRadius_nonneg (Ne.symm (mt P.isoscelesMinRadius_eq_zero_iff_eq.1 hne))⟩
/-- Canonical isosceles angle `θ(r) = arccos ((x₂ - x₁) / (2 * r)) ∈ [0, π]` (line 780). -/
noncomputable def isoscelesAngle (r : ℝ) : ℝ := Real.arccos ((P.x₂ - P.x₁) / (2 * r))
/-- Symmetric-dumbbell (`x₁ = x₂`) isosceles angle `isoscelesAngle r = π / 2` (line 781). -/
theorem isoscelesAngle_eq_pi_div_two_of_eq (h : P.x₁ = P.x₂) (r : ℝ) :
    P.isoscelesAngle r = Real.pi / 2 := by simp [isoscelesAngle, h]
/-- **Beletskii–Ponomareva Isosceles Relation** (`\label{eq:1DB_Isosceles_Relation}`, line 780). -/
theorem dist₁_eq_dist₂_iff {r θ : ℝ} (hr : 0 < r) :
    P.dist₁ r θ = P.dist₂ r θ ↔ Real.cos θ = (P.x₂ - P.x₁) / (2 * r) := by
  rw [← sq_eq_sq₀ (P.dist₁_nonneg r θ) (P.dist₂_nonneg r θ), P.sq_dist₁, P.sq_dist₂,
    eq_div_iff (mul_ne_zero two_ne_zero hr.ne')]
  have hdiff : P.distSq₂ r θ - P.distSq₁ r θ = 2 * r * Real.cos θ - (P.x₂ - P.x₁) := by
    rw [P.distSq₁_eq_add_sq, P.distSq₂_eq_add_sq]
    linear_combination (P.x₁ ^ 2 - P.x₂ ^ 2) * Real.cos_sq_add_sin_sq θ +
      (2 * r * Real.cos θ + P.x₁ - P.x₂) * P.hx_sum
  exact ⟨fun _ ↦ by linarith, fun _ ↦ by linarith⟩
private lemma cos_isoscelesAngle {r : ℝ} (hr : 0 < r) (hmin : P.isoscelesMinRadius ≤ r) :
    Real.cos (P.isoscelesAngle r) = (P.x₂ - P.x₁) / (2 * r) := by
  have habs : |(P.x₂ - P.x₁) / (2 * r)| ≤ 1 := by
    rw [abs_div, abs_of_pos (mul_pos zero_lt_two hr), div_le_one (mul_pos zero_lt_two hr)]
    linarith [P.isoscelesMinRadius_def]
  exact Real.cos_arccos (abs_le.mp habs).1 (abs_le.mp habs).2
private lemma dist₁_eq_dist₂_isoscelesAngle {r : ℝ} (hr : 0 < r) (hmin : P.isoscelesMinRadius ≤ r) :
    P.dist₁ r (P.isoscelesAngle r) = P.dist₂ r (P.isoscelesAngle r) :=
  (P.dist₁_eq_dist₂_iff hr).2 (P.cos_isoscelesAngle hr hmin)
private lemma isoscelesAngle_mem_Ioo {r : ℝ} (hmin : P.isoscelesMinRadius < r) :
    P.isoscelesAngle r ∈ Set.Ioo 0 Real.pi := by
  have hr : 0 < r := lt_of_le_of_lt P.isoscelesMinRadius_nonneg hmin
  have habs : |(P.x₂ - P.x₁) / (2 * r)| < 1 := by
    rw [abs_div, abs_of_pos (mul_pos zero_lt_two hr), div_lt_one (mul_pos zero_lt_two hr)]
    linarith [P.isoscelesMinRadius_def]
  rw [Set.mem_Ioo, isoscelesAngle, Real.arccos_pos, Real.arccos_lt_pi]
  exact ⟨(abs_lt.mp habs).2, (abs_lt.mp habs).1⟩
/-- Existence of an isosceles angle (`θ : ℝ` vs. `θ ∈ (0, π)`) vs. `isoscelesMinRadius` (782). -/
theorem exists_dist₁_eq_dist₂_iff {r : ℝ} (hr : 0 < r) :
    ((∃ θ : ℝ, P.dist₁ r θ = P.dist₂ r θ) ↔ P.isoscelesMinRadius ≤ r) ∧
      ((∃ θ ∈ Set.Ioo 0 Real.pi, P.dist₁ r θ = P.dist₂ r θ) ↔ P.isoscelesMinRadius < r) := by
  refine ⟨⟨fun ⟨θ, hθ⟩ ↦ ?_, fun hm ↦ ⟨P.isoscelesAngle r, P.dist₁_eq_dist₂_isoscelesAngle hr hm⟩⟩,
    ⟨fun ⟨θ, hθm, hθ⟩ ↦ ?_, fun hm ↦ ⟨P.isoscelesAngle r, P.isoscelesAngle_mem_Ioo hm,
      P.dist₁_eq_dist₂_isoscelesAngle hr hm.le⟩⟩⟩
  · have habs : |P.x₂ - P.x₁| / (2 * r) ≤ 1 := by
      rw [← abs_of_pos (mul_pos zero_lt_two hr), ← abs_div, ← (P.dist₁_eq_dist₂_iff hr).1 hθ]
      exact Real.abs_cos_le_one θ
    have := (div_le_one (mul_pos zero_lt_two hr)).1 habs; rw [isoscelesMinRadius]; linarith
  · have hlt : |Real.cos θ| < 1 := by
      rw [← sq_lt_sq₀ (abs_nonneg _) zero_le_one, sq_abs]
      nlinarith [Real.cos_sq_add_sin_sq θ, sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi hθm.1 hθm.2)]
    rw [(P.dist₁_eq_dist₂_iff hr).1 hθ, abs_div, abs_of_pos (mul_pos zero_lt_two hr),
      div_lt_one (mul_pos zero_lt_two hr)] at hlt; rw [isoscelesMinRadius]; linarith
/-- Bijections of `isoscelesAngle` on `[isoscelesMinRadius, ∞)` (lines 782 & 822). -/
theorem bijOn_isoscelesAngle :
    (P.x₁ < P.x₂ → BijOn P.isoscelesAngle (Ici P.isoscelesMinRadius) (Ico 0 (Real.pi / 2))) ∧
    (P.x₂ < P.x₁ → BijOn P.isoscelesAngle (Ici P.isoscelesMinRadius) (Ioc (Real.pi / 2) Real.pi)) :=
  by
  have hinj : ∀ hne : P.x₁ ≠ P.x₂, Set.InjOn P.isoscelesAngle (Set.Ici P.isoscelesMinRadius) :=
    fun hne r₁ hr₁ r₂ hr₂ heq ↦ by
      have h : ∀ {r}, P.isoscelesMinRadius ≤ r →
          (P.x₂ - P.x₁) / (2 * Real.cos (P.isoscelesAngle r)) = r := fun {r} hr ↦ by
        have hrp := lt_of_lt_of_le (P.isoscelesMinRadius_pos_iff.2 hne) hr
        rw [P.cos_isoscelesAngle hrp hr]; field_simp [sub_ne_zero.mpr hne.symm, hrp.ne']
      rw [← h hr₁, ← h hr₂, heq]
  have hrinv : ∀ hne : P.x₁ ≠ P.x₂, ∀ {θ : ℝ}, 0 ≤ θ → θ ≤ Real.pi → Real.cos θ ≠ 0 →
      P.isoscelesAngle ((P.x₂ - P.x₁) / (2 * Real.cos θ)) = θ := fun hne {θ} h0 hπ hcos ↦ by
    rw [isoscelesAngle, show (P.x₂ - P.x₁) / (2 * ((P.x₂ - P.x₁) / (2 * Real.cos θ))) =
      Real.cos θ by field_simp [sub_ne_zero.mpr hne.symm, hcos], Real.arccos_cos h0 hπ]
  refine ⟨fun h ↦ ⟨fun r (hr : P.isoscelesMinRadius ≤ r) ↦ ?_, hinj h.ne, fun θ hθ ↦ ?_⟩,
    fun h ↦ ⟨fun r (hr : P.isoscelesMinRadius ≤ r) ↦ ?_, hinj h.ne', fun θ hθ ↦ ?_⟩⟩
  · have hm : P.isoscelesMinRadius = (P.x₂ - P.x₁) / 2 := by
      rw [isoscelesMinRadius, abs_of_pos (sub_pos.mpr h)]
    have hrp : 0 < r := lt_of_lt_of_le (by rw [hm]; linarith) hr
    exact ⟨Real.arccos_nonneg _, Real.arccos_zero ▸ Real.arccos_lt_arccos (by norm_num)
      (div_pos (sub_pos.mpr h) (mul_pos zero_lt_two hrp))
      ((div_le_one (mul_pos zero_lt_two hrp)).2 (by linarith))⟩
  · have hc := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
    refine ⟨(P.x₂ - P.x₁) / (2 * Real.cos θ), ?_,
      hrinv h.ne hθ.1 (by linarith [hθ.2, Real.pi_pos]) hc.ne'⟩
    rw [Set.mem_Ici, isoscelesMinRadius, abs_of_pos (sub_pos.mpr h)]
    exact div_le_div_of_nonneg_left (sub_pos.mpr h).le (mul_pos zero_lt_two hc)
      (by linarith [Real.cos_le_one θ])
  · have hm : P.isoscelesMinRadius = (P.x₁ - P.x₂) / 2 := by
      rw [isoscelesMinRadius, abs_of_neg (sub_neg.mpr h), neg_sub]
    have hrp : 0 < r := lt_of_lt_of_le (by rw [hm]; linarith) hr
    exact ⟨Real.arccos_zero ▸ Real.arccos_lt_arccos
      (by rw [le_div_iff₀ (mul_pos zero_lt_two hrp)]; linarith)
      (div_neg_of_neg_of_pos (sub_neg.mpr h) (mul_pos zero_lt_two hrp)) (by norm_num),
      Real.arccos_le_pi _⟩
  · have hc : Real.cos θ < 0 := Real.cos_pi_div_two ▸ Real.strictAntiOn_cos
      ⟨by positivity, by linarith [Real.pi_pos]⟩ ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩ hθ.1
    refine ⟨(P.x₂ - P.x₁) / (2 * Real.cos θ), ?_,
      hrinv h.ne' (by linarith [hθ.1, Real.pi_pos]) hθ.2 hc.ne⟩
    rw [Set.mem_Ici, isoscelesMinRadius, abs_of_neg (sub_neg.mpr h), neg_sub,
      show (P.x₂ - P.x₁) / (2 * Real.cos θ) = (P.x₁ - P.x₂) / (2 * -Real.cos θ) by ring]
    exact div_le_div_of_nonneg_left (sub_pos.mpr h).le (by linarith)
      (by linarith [Real.neg_one_le_cos θ])
/-- **Erratum 3 Repair** (Section 4.3.2, lines 778–782): when `x₂ < x₁` and `r > 0`, every angle
`θ ∈ (-π / 2, 0]` has `0 < cos θ` and strictly fails `dist₁ r θ = dist₂ r θ`. -/
theorem dist₁_lt_dist₂_of_x₂_lt_x₁ (hx : P.x₂ < P.x₁) {r θ : ℝ} (hr : 0 < r)
    (hθ : θ ∈ Set.Ioc (-Real.pi / 2) 0) :
    0 < Real.cos θ ∧ P.dist₁ r θ < P.dist₂ r θ ∧ P.dist₁ r θ ≠ P.dist₂ r θ := by
  have hcos : 0 < Real.cos θ := by
    rw [← Real.cos_neg]
    exact Real.cos_pos_of_mem_Ioo
      ⟨by linarith [hθ.1, hθ.2], by linarith [hθ.1, show -(Real.pi / 2) = -Real.pi / 2 by ring]⟩
  have hsq : P.distSq₁ r θ < P.distSq₂ r θ := by
    have hdiff : P.distSq₂ r θ - P.distSq₁ r θ = 2 * r * Real.cos θ - (P.x₂ - P.x₁) := by
      rw [P.distSq₁_eq_add_sq, P.distSq₂_eq_add_sq]
      linear_combination (P.x₁ ^ 2 - P.x₂ ^ 2) * Real.cos_sq_add_sin_sq θ +
        (2 * r * Real.cos θ + P.x₁ - P.x₂) * P.hx_sum
    linarith [mul_pos (mul_pos zero_lt_two hr) hcos, hx]
  have hlt : P.dist₁ r θ < P.dist₂ r θ := by
    rw [← sq_lt_sq₀ (P.dist₁_nonneg r θ) (P.dist₂_nonneg r θ), P.sq_dist₁, P.sq_dist₂]
    exact hsq
  exact ⟨hcos, hlt, hlt.ne⟩
private lemma isoscelesDistSq_pos (r : ℝ) : 0 < r ^ 2 + P.M₁ * P.moi := by
  linarith [sq_nonneg r, P.M₁_mul_moi, P.x₁_mul_x₂_pos]
/-- Squared distance `r^2 + M₁ * moi`, `dist₁`, and collision-freeness along `dist₁ = dist₂`. -/
theorem distSq₁_of_isosceles {r θ : ℝ} (hr : 0 < r) (hiso : P.dist₁ r θ = P.dist₂ r θ) :
    P.distSq₁ r θ = r ^ 2 + P.M₁ * P.moi ∧ P.dist₁ r θ = Real.sqrt (r ^ 2 + P.M₁ * P.moi) ∧
      ![r, θ] ∈ P.collisionFreeSet1DB := by
  have hcos : 2 * r * Real.cos θ = P.x₂ - P.x₁ := by
    have := (P.dist₁_eq_dist₂_iff hr).1 hiso; field_simp [hr.ne'] at this; linarith
  have hsq : P.distSq₁ r θ = r ^ 2 + P.M₁ * P.moi := by
    rw [P.distSq₁_eq_add_sq, P.M₁_mul_moi]
    linear_combination P.x₂ ^ 2 * Real.cos_sq_add_sin_sq θ - P.x₂ * hcos
  have hd₁ : P.dist₁ r θ = Real.sqrt (r ^ 2 + P.M₁ * P.moi) := by
    rw [← Real.sqrt_sq (P.dist₁_nonneg r θ), P.sq_dist₁, hsq]
  have hp : 0 < P.dist₁ r θ := hd₁ ▸ Real.sqrt_pos.mpr (P.isoscelesDistSq_pos r)
  exact ⟨hsq, hd₁, hr, hp, hiso ▸ hp⟩
private lemma dist₁_pos_of_isosceles {r θ : ℝ} (hr : 0 < r) (hiso : P.dist₁ r θ = P.dist₂ r θ) :
    0 < P.dist₁ r θ := (P.distSq₁_of_isosceles hr hiso).2.2.2.1
private lemma r_sq_mul_sin_sq_of_isosceles {r θ : ℝ} (hr : 0 < r)
    (hiso : P.dist₁ r θ = P.dist₂ r θ) :
    r ^ 2 * (Real.sin θ) ^ 2 = r ^ 2 - P.isoscelesMinRadius ^ 2 := by
  have hcos : 2 * r * Real.cos θ = P.x₂ - P.x₁ := by
    have := (P.dist₁_eq_dist₂_iff hr).1 hiso; field_simp [hr.ne'] at this; linarith
  rw [P.sq_isoscelesMinRadius]
  linear_combination r ^ 2 * Real.cos_sq_add_sin_sq θ -
    ((2 * r * Real.cos θ + P.x₂ - P.x₁) / 4) * hcos
private lemma sin_ne_zero_iff_isoscelesMinRadius_lt {r θ : ℝ} (hr : 0 < r)
    (hiso : P.dist₁ r θ = P.dist₂ r θ) : Real.sin θ ≠ 0 ↔ P.isoscelesMinRadius < r := by
  have hid := P.r_sq_mul_sin_sq_of_isosceles hr hiso
  refine ⟨fun hsin ↦ ?_, fun hlt hsin ↦ ?_⟩
  · nlinarith [P.isoscelesMinRadius_nonneg, show 0 < r ^ 2 - P.isoscelesMinRadius ^ 2 from
      hid ▸ mul_pos (sq_pos_of_pos hr) (sq_pos_of_ne_zero hsin)]
  · rw [hsin] at hid; nlinarith [(sq_lt_sq₀ P.isoscelesMinRadius_nonneg hr.le).2 hlt]
/-- Squared angular momentum `L^2(r) = (r^2 + B)^2 / (sqrt (r^2 + M₁ B))^3` (line 786). -/
noncomputable def isoscelesAngMomSq1DB (r : ℝ) : ℝ :=
  (r ^ 2 + P.moi) ^ 2 / (Real.sqrt (r ^ 2 + P.M₁ * P.moi)) ^ 3
private lemma isoscelesAngMomSq1DB_pos (r : ℝ) : 0 < P.isoscelesAngMomSq1DB r :=
  div_pos (pow_pos (P.rotInertia_pos r) 2) (pow_pos (Real.sqrt_pos.mpr (P.isoscelesDistSq_pos r)) 3)
/-- Along `dist₁ = dist₂`, `angMomSq1DB` equals `isoscelesAngMomSq1DB` and its `3/2`-rpow (786). -/
theorem angMomSq1DB_eq_isoscelesAngMomSq1DB {r θ : ℝ} (hr : 0 < r)
    (hiso : P.dist₁ r θ = P.dist₂ r θ) :
    P.angMomSq1DB r θ = P.isoscelesAngMomSq1DB r ∧
      P.isoscelesAngMomSq1DB r = (r ^ 2 + P.moi) ^ 2 / (r ^ 2 + P.M₁ * P.moi) ^ (3 / 2 : ℝ) := by
  refine ⟨?_, ?_⟩
  · rw [P.angMomSq1DB_def, ← hiso, (P.distSq₁_of_isosceles hr hiso).2.1, isoscelesAngMomSq1DB,
      ← add_div, show P.x₁ * (r - P.x₂ * Real.cos θ) + P.x₂ * (r + P.x₁ * Real.cos θ) = r by
        linear_combination r * P.hx_sum]; field_simp [hr.ne']
  · rw [isoscelesAngMomSq1DB, Real.sqrt_eq_rpow, ← Real.rpow_natCast _ 3,
      ← Real.rpow_mul (P.isoscelesDistSq_pos r).le]; norm_num
/-- Kepler-type rotation speed relation `ω^2 = 1 / dist₁^3` at any isosceles radial RE (784). -/
theorem rotationSpeed_sq_of_isosceles_re {L r θ : ℝ} (hr : 0 < r)
    (hiso : P.dist₁ r θ = P.dist₂ r θ) (hre : L ^ 2 = P.angMomSq1DB r θ) :
    (L / (r ^ 2 + P.moi)) ^ 2 = 1 / (P.dist₁ r θ) ^ 3 := by
  rw [div_pow, hre, (P.angMomSq1DB_eq_isoscelesAngMomSq1DB hr hiso).1, isoscelesAngMomSq1DB,
    ← (P.distSq₁_of_isosceles hr hiso).2.1]
  field_simp [(P.rotInertia_pos r).ne', (P.dist₁_pos_of_isosceles hr hiso).ne']
/-- Relative equilibrium characterization along any isosceles configuration `dist₁ = dist₂`. -/
theorem isRelativeEquilibrium_of_isosceles_iff {L r θ ω : ℝ} (hiso : P.dist₁ r θ = P.dist₂ r θ) :
    P.cyclicLagrangian1DB.IsRelativeEquilibrium P.collisionFreeSet1DB L ![r, θ] ω ↔
      0 < r ∧ ω = L / (r ^ 2 + P.moi) ∧ L ^ 2 = P.isoscelesAngMomSq1DB r := by
  rw [P.isRelativeEquilibrium_1DB_iff]
  refine ⟨fun ⟨hr, _, _, hω, _, hL⟩ ↦
    ⟨hr, hω, hL.trans (P.angMomSq1DB_eq_isoscelesAngMomSq1DB hr hiso).1⟩, fun ⟨hr, hω, hL⟩ ↦ ?_⟩
  have hd₁ := P.dist₁_pos_of_isosceles hr hiso
  exact ⟨hr, hd₁, hiso ▸ hd₁, hω, .inr hiso,
    hL.trans (P.angMomSq1DB_eq_isoscelesAngMomSq1DB hr hiso).1.symm⟩
/-- Exact characterization of strictly non-collinear relative equilibria on `θ ∈ (0, π)`. -/
theorem isRelativeEquilibrium_Ioo_iff_isosceles {L r θ ω : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    P.cyclicLagrangian1DB.IsRelativeEquilibrium P.collisionFreeSet1DB L ![r, θ] ω ↔
      P.isoscelesMinRadius < r ∧ θ = P.isoscelesAngle r ∧
        ω = L / (r ^ 2 + P.moi) ∧ L ^ 2 = P.isoscelesAngMomSq1DB r := by
  have hsin_ne : Real.sin θ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne'
  refine ⟨fun hre ↦ ?_, fun ⟨hlt, hθ_eq, hω, hL⟩ ↦ ?_⟩
  · rw [P.isRelativeEquilibrium_1DB_iff] at hre; obtain ⟨hr, _, _, hω, hcol_or_iso, hL⟩ := hre
    have hiso := hcol_or_iso.resolve_left hsin_ne
    exact ⟨(P.sin_ne_zero_iff_isoscelesMinRadius_lt hr hiso).1 hsin_ne,
      by rw [isoscelesAngle, ← (P.dist₁_eq_dist₂_iff hr).1 hiso, Real.arccos_cos hθ.1.le hθ.2.le],
      hω, hL.trans (P.angMomSq1DB_eq_isoscelesAngMomSq1DB hr hiso).1⟩
  · subst hθ_eq; have hr := lt_of_le_of_lt P.isoscelesMinRadius_nonneg hlt
    exact (P.isRelativeEquilibrium_of_isosceles_iff
      (P.dist₁_eq_dist₂_isoscelesAngle hr hlt.le)).2 ⟨hr, hω, hL⟩
/-- Strictly non-collinear relative equilibrium (`θ ∈ (0, π)`) at angular momentum `L` and `r`. -/
def NoncollinearRE (L r : ℝ) : Prop :=
  ∃ θ ∈ Set.Ioo 0 Real.pi, P.cyclicLagrangian1DB.IsRelativeEquilibrium P.collisionFreeSet1DB L
    ![r, θ] (L / (r ^ 2 + P.moi))
/-- Reduction of `NoncollinearRE L r` to `isoscelesMinRadius < r ∧ isoscelesAngMomSq1DB r = L^2`. -/
theorem noncollinearRE_iff (L r : ℝ) :
    P.NoncollinearRE L r ↔ P.isoscelesMinRadius < r ∧ P.isoscelesAngMomSq1DB r = L ^ 2 :=
  ⟨fun ⟨_, hθ, hre⟩ ↦
    let ⟨hlt, _, _, hL⟩ := (P.isRelativeEquilibrium_Ioo_iff_isosceles hθ).1 hre; ⟨hlt, hL.symm⟩,
   fun ⟨hlt, hL⟩ ↦ ⟨P.isoscelesAngle r, P.isoscelesAngle_mem_Ioo hlt,
     (P.isRelativeEquilibrium_Ioo_iff_isosceles (P.isoscelesAngle_mem_Ioo hlt)).2
       ⟨hlt, rfl, rfl, hL.symm⟩⟩⟩
/-! ### 3. Bifurcation Parameters, Derivatives & RE Classification (lines 784–837) -/
/-- Critical mass threshold `12 x₁ x₂ / ((x₁ - x₂)^2 + 16 x₁ x₂)` (line 807). -/
noncomputable def isoscelesMassThreshold : ℝ :=
  12 * P.x₁ * P.x₂ / ((P.x₁ - P.x₂) ^ 2 + 16 * P.x₁ * P.x₂)
private lemma isoscelesMassThreshold_denom_pos : 0 < (P.x₁ - P.x₂) ^ 2 + 16 * P.x₁ * P.x₂ := by
  nlinarith [sq_nonneg (P.x₁ - P.x₂), P.x₁_mul_x₂_pos]
/-- Range `isoscelesMassThreshold ∈ (0, 3 / 4]`, attaining `3 / 4` iff `x₁ = x₂` (line 807). -/
theorem isoscelesMassThreshold_bounds :
    0 < P.isoscelesMassThreshold ∧ P.isoscelesMassThreshold ≤ 3 / 4 ∧
      (P.isoscelesMassThreshold = 3 / 4 ↔ P.x₁ = P.x₂) := by
  refine ⟨div_pos (by linarith [P.x₁_mul_x₂_pos]) P.isoscelesMassThreshold_denom_pos, ?_, ?_⟩
  · rw [isoscelesMassThreshold, div_le_iff₀ P.isoscelesMassThreshold_denom_pos]
    nlinarith [sq_nonneg (P.x₁ - P.x₂)]
  · rw [isoscelesMassThreshold, div_eq_iff P.isoscelesMassThreshold_denom_pos.ne']
    exact ⟨fun _ ↦ sub_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith)), fun h ↦ by rw [h]; ring⟩
/-- Bifurcation radius `r_b = sqrt (moi * (3 - 4 * M₁))` (lines 791 & 807). -/
noncomputable def isoscelesBifRadius : ℝ := Real.sqrt (P.moi * (3 - 4 * P.M₁))
private lemma isoscelesBifRadius_nonneg : 0 ≤ P.isoscelesBifRadius := Real.sqrt_nonneg _
private lemma isoscelesBifRadius_pos {hM : P.M₁ < 3 / 4} : 0 < P.isoscelesBifRadius :=
  Real.sqrt_pos.mpr (mul_pos P.moi_pos (by linarith))
private lemma sq_isoscelesBifRadius (hM : P.M₁ ≤ 3 / 4) :
    P.isoscelesBifRadius ^ 2 = P.moi * (3 - 4 * P.M₁) :=
  Real.sq_sqrt (mul_nonneg P.moi_pos.le (by linarith))
/-- Equivalence `isoscelesMinRadius < isoscelesBifRadius ↔ M₁ < isoscelesMassThreshold` (807). -/
theorem isoscelesMinRadius_lt_isoscelesBifRadius_iff :
    P.isoscelesMinRadius < P.isoscelesBifRadius ↔ P.M₁ < P.isoscelesMassThreshold := by
  by_cases hM34 : P.M₁ ≤ 3 / 4
  · rw [← sq_lt_sq₀ P.isoscelesMinRadius_nonneg P.isoscelesBifRadius_nonneg,
      P.sq_isoscelesMinRadius, P.sq_isoscelesBifRadius hM34, moi_def,
      show P.x₁ * P.x₂ / P.M₁ * (3 - 4 * P.M₁) = P.x₁ * P.x₂ * (3 - 4 * P.M₁) / P.M₁ by ring,
      lt_div_iff₀ P.hM₁, isoscelesMassThreshold, lt_div_iff₀ P.isoscelesMassThreshold_denom_pos]
    exact ⟨fun _ ↦ by linarith, fun _ ↦ by linarith⟩
  · rw [isoscelesBifRadius, Real.sqrt_eq_zero_of_nonpos (by nlinarith [P.moi_pos])]
    exact ⟨fun h ↦ absurd h (not_lt_of_ge P.isoscelesMinRadius_nonneg),
      fun h ↦ absurd (h.trans_le P.isoscelesMassThreshold_bounds.2.1).le hM34⟩
/-- Bifurcation angular momentum `L_b = ((256 / 27) * moi * M₂) ^ (1 / 4)` (lines 791 & 808). -/
noncomputable def isoscelesBifAngMom : ℝ := ((256 / 27 : ℝ) * P.moi * P.M₂) ^ (1 / 4 : ℝ)
private lemma isoscelesBifAngMom_pos : 0 < P.isoscelesBifAngMom :=
  Real.rpow_pos_of_pos (by positivity [P.moi_pos, P.hM₂]) _
/-- Identity `isoscelesBifAngMom ^ 2 = isoscelesAngMomSq1DB isoscelesBifRadius` (`M₁ ≤ 3 / 4`). -/
theorem sq_isoscelesBifAngMom (hM : P.M₁ ≤ 3 / 4) :
    P.isoscelesBifAngMom ^ 2 = P.isoscelesAngMomSq1DB P.isoscelesBifRadius := by
  have hM₂ : P.M₂ = 1 - P.M₁ := by linarith [P.hM_sum]
  rw [← sq_eq_sq₀ (sq_nonneg _) (P.isoscelesAngMomSq1DB_pos _).le,
    show (P.isoscelesBifAngMom ^ 2) ^ 2 = P.isoscelesBifAngMom ^ 4 by ring, isoscelesBifAngMom,
    rpow_one_fourth_pow_four (by positivity [P.moi_pos, P.hM₂]), isoscelesAngMomSq1DB, div_pow,
    show (Real.sqrt (P.isoscelesBifRadius ^ 2 + P.M₁ * P.moi) ^ 3) ^ 2 =
      (Real.sqrt (P.isoscelesBifRadius ^ 2 + P.M₁ * P.moi) ^ 2) ^ 3 by ring,
    Real.sq_sqrt (P.isoscelesDistSq_pos _).le, P.sq_isoscelesBifRadius hM,
    show P.moi * (3 - 4 * P.M₁) + P.M₁ * P.moi = 3 * P.moi * P.M₂ by rw [hM₂]; ring,
    eq_div_iff (pow_ne_zero 3 (by positivity [P.moi_pos, P.hM₂])), hM₂]; ring
/-- Boundary angular momentum `L_{r_min}` at `r = isoscelesMinRadius` (line 809). -/
noncomputable def isoscelesMinAngMom : ℝ := ((P.x₂ - P.x₁) ^ 2 + 4 * P.moi) /
  (Real.sqrt 2 * ((P.x₂ - P.x₁) ^ 2 + 4 * P.M₁ * P.moi) ^ (3 / 4 : ℝ))
private lemma isoscelesMinAngMom_pos : 0 < P.isoscelesMinAngMom :=
  div_pos (by linarith [sq_nonneg (P.x₂ - P.x₁), P.moi_pos]) <| mul_pos (Real.sqrt_pos.mpr
    zero_lt_two) (Real.rpow_pos_of_pos (by linarith [sq_nonneg (P.x₂ - P.x₁), P.M₁_mul_moi,
      P.x₁_mul_x₂_pos]) _)
/-- Boundary angular momentum square and symmetric-mass limit `L₀ = (moi / M₁^3)^(1 / 4)` (809). -/
theorem sq_isoscelesMinAngMom :
    P.isoscelesMinAngMom ^ 2 = P.isoscelesAngMomSq1DB P.isoscelesMinRadius ∧
      (P.x₁ = P.x₂ → P.isoscelesMinAngMom = (P.moi / P.M₁ ^ 3) ^ (1 / 4 : ℝ)) := by
  have hsq : P.isoscelesMinAngMom ^ 2 = P.isoscelesAngMomSq1DB P.isoscelesMinRadius := by
    have hA : 0 < (P.x₂ - P.x₁) ^ 2 + 4 * P.M₁ * P.moi := by
      linarith [sq_nonneg (P.x₂ - P.x₁), P.M₁_mul_moi, P.x₁_mul_x₂_pos]
    rw [isoscelesMinAngMom, div_pow, mul_pow, Real.sq_sqrt zero_le_two, rpow_three_fourths_sq hA.le,
      isoscelesAngMomSq1DB, P.sq_isoscelesMinRadius, show (P.x₂ - P.x₁) ^ 2 / 4 + P.M₁ * P.moi =
        ((P.x₂ - P.x₁) ^ 2 + 4 * P.M₁ * P.moi) / 4 by ring, Real.sqrt_div hA.le,
      show Real.sqrt 4 = (2 : ℝ) by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]]
    field_simp [(Real.sqrt_pos.mpr hA).ne']; ring
  refine ⟨hsq, fun h ↦ ?_⟩
  have hbase : 0 < P.moi / P.M₁ ^ 3 := div_pos P.moi_pos (pow_pos P.hM₁ 3)
  rw [← pow_left_inj₀ P.isoscelesMinAngMom_pos.le (Real.rpow_pos_of_pos hbase _).le
    (by norm_num : 4 ≠ 0), rpow_one_fourth_pow_four hbase.le,
    show P.isoscelesMinAngMom ^ 4 = (P.isoscelesMinAngMom ^ 2) ^ 2 by ring, hsq,
    P.isoscelesMinRadius_eq_zero_iff_eq.2 h, isoscelesAngMomSq1DB, div_pow,
    show (Real.sqrt (0 ^ 2 + P.M₁ * P.moi) ^ 3) ^ 2 =
      (Real.sqrt (0 ^ 2 + P.M₁ * P.moi) ^ 2) ^ 3 by ring, Real.sq_sqrt (P.isoscelesDistSq_pos 0).le]
  field_simp [P.hM₁.ne', P.moi_ne_zero]; ring
private lemma continuous_isoscelesAngMomSq1DB : Continuous P.isoscelesAngMomSq1DB :=
  (((continuous_id.pow 2).add continuous_const).pow 2).div
    ((((continuous_id.pow 2).add continuous_const).sqrt).pow 3)
    fun r ↦ pow_ne_zero 3 (Real.sqrt_pos.mpr (P.isoscelesDistSq_pos r)).ne'
private lemma hasDerivAt_isoscelesAngMomSq1DB (r : ℝ) :
    HasDerivAt P.isoscelesAngMomSq1DB (r * (r ^ 2 + P.moi) * (r ^ 2 - P.moi * (3 - 4 * P.M₁)) /
      (Real.sqrt (r ^ 2 + P.M₁ * P.moi)) ^ 5) r := by
  have hu := P.isoscelesDistSq_pos r; have hs := Real.sqrt_pos.mpr hu
  have hnum : HasDerivAt (fun x : ℝ ↦ (x ^ 2 + P.moi) ^ 2) (4 * r * (r ^ 2 + P.moi)) r := by
    simpa [mul_assoc] using (((hasDerivAt_pow 2 r).add_const P.moi).fun_pow 2).congr_deriv (by ring)
  have hp3 : HasDerivAt (fun x : ℝ ↦ (Real.sqrt (x ^ 2 + P.M₁ * P.moi)) ^ 3)
      (3 * (Real.sqrt (r ^ 2 + P.M₁ * P.moi)) ^ 2 *
        (2 * r / (2 * Real.sqrt (r ^ 2 + P.M₁ * P.moi)))) r :=
    ((((hasDerivAt_pow 2 r).add_const (P.M₁ * P.moi)).sqrt hu.ne').fun_pow 3).congr_deriv (by ring)
  have hinv : HasDerivAt (fun x : ℝ ↦ 1 / (Real.sqrt (x ^ 2 + P.M₁ * P.moi)) ^ 3)
      (-3 * r / (Real.sqrt (r ^ 2 + P.M₁ * P.moi)) ^ 5) r :=
    ((hp3.inv (pow_ne_zero 3 hs.ne')).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ one_div _)).congr_deriv (by field_simp [hs.ne'])
  refine ((hnum.fun_mul hinv).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ div_eq_mul_one_div _ _)).congr_deriv ?_
  have hsq := Real.sq_sqrt hu.le; set s := Real.sqrt (r ^ 2 + P.M₁ * P.moi)
  have hs0 : s ≠ 0 := hs.ne'; field_simp [hs0]; linear_combination 4 * r * (r ^ 2 + P.moi) * hsq
/-- Exact first derivative of `isoscelesAngMomSq1DB` for all `r : ℝ` (line 807). -/
theorem deriv_isoscelesAngMomSq1DB (r : ℝ) :
    deriv P.isoscelesAngMomSq1DB r = r * (r ^ 2 + P.moi) * (r ^ 2 - P.moi * (3 - 4 * P.M₁)) /
      (Real.sqrt (r ^ 2 + P.M₁ * P.moi)) ^ 5 :=
  (P.hasDerivAt_isoscelesAngMomSq1DB r).deriv
/-- Positive second derivative `(L^2)''(r_b)` at `isoscelesBifRadius` when `M₁ < 3 / 4` (809). -/
theorem deriv_deriv_isoscelesAngMomSq1DB_bifRadius (hM : P.M₁ < 3 / 4) :
    deriv (deriv P.isoscelesAngMomSq1DB) P.isoscelesBifRadius =
      8 * Real.sqrt 3 * (3 - 4 * P.M₁) / (27 * P.M₂ * Real.sqrt (P.moi * P.M₂)) ∧
      0 < deriv (deriv P.isoscelesAngMomSq1DB) P.isoscelesBifRadius := by
  let rb := P.isoscelesBifRadius; have hrb_sq := P.sq_isoscelesBifRadius hM.le
  let g : ℝ → ℝ := fun r ↦ r * (r ^ 2 + P.moi) / (Real.sqrt (r ^ 2 + P.M₁ * P.moi)) ^ 5
  have hg_diff : DifferentiableAt ℝ g rb :=
    ((hasDerivAt_id' rb).differentiableAt.mul
      (((hasDerivAt_pow 2 rb).add_const P.moi).differentiableAt)).div
      ((((hasDerivAt_pow 2 rb).add_const (P.M₁ * P.moi)).differentiableAt.sqrt
        (P.isoscelesDistSq_pos rb).ne').pow 5)
      (pow_ne_zero 5 (Real.sqrt_pos.mpr (P.isoscelesDistSq_pos rb)).ne')
  have hquad : HasDerivAt (fun r : ℝ ↦ r ^ 2 - P.moi * (3 - 4 * P.M₁)) (2 * rb) rb :=
    ((hasDerivAt_pow 2 rb).sub_const (P.moi * (3 - 4 * P.M₁))).congr_deriv (by ring)
  have hprod := (hg_diff.hasDerivAt.fun_mul hquad).congr_deriv
    (show _ = g rb * (2 * rb) by rw [hrb_sq]; ring)
  have hrhs_pos : 0 < 8 * Real.sqrt 3 * (3 - 4 * P.M₁) / (27 * P.M₂ * Real.sqrt (P.moi * P.M₂)) :=
    div_pos (mul_pos (mul_pos (by norm_num) (Real.sqrt_pos.mpr (by norm_num))) (by linarith))
      (mul_pos (mul_pos (by norm_num) P.hM₂) (Real.sqrt_pos.mpr (mul_pos P.moi_pos P.hM₂)))
  have hd2 : deriv (deriv P.isoscelesAngMomSq1DB) rb =
      8 * Real.sqrt 3 * (3 - 4 * P.M₁) / (27 * P.M₂ * Real.sqrt (P.moi * P.M₂)) := by
    rw [show deriv P.isoscelesAngMomSq1DB = fun r ↦ g r * (r ^ 2 - P.moi * (3 - 4 * P.M₁)) by
      ext r; rw [P.deriv_isoscelesAngMomSq1DB]; dsimp [g]; ring, hprod.deriv]; dsimp [g]
    set s := Real.sqrt (rb ^ 2 + P.M₁ * P.moi); set s3 := Real.sqrt 3
    set sB := Real.sqrt (P.moi * P.M₂); have hrb0 : 0 ≤ rb := P.isoscelesBifRadius_nonneg
    have hs2 : s ^ 2 = rb ^ 2 + P.M₁ * P.moi := Real.sq_sqrt (P.isoscelesDistSq_pos rb).le
    have hs3_2 : s3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hsB_2 : sB ^ 2 = P.moi * P.M₂ := Real.sq_sqrt (mul_pos P.moi_pos P.hM₂).le
    have hM₁ : P.M₁ = 1 - P.M₂ := by linarith [P.hM_sum]
    rw [← sq_eq_sq₀ (mul_nonneg (div_nonneg (mul_nonneg hrb0 (P.rotInertia_pos rb).le)
      (pow_nonneg (Real.sqrt_nonneg _) 5)) (mul_nonneg zero_le_two hrb0)) hrhs_pos.le,
      show (rb * (rb ^ 2 + P.moi) / s ^ 5 * (2 * rb)) ^ 2 =
        4 * (rb ^ 2) ^ 2 * (rb ^ 2 + P.moi) ^ 2 / (s ^ 2) ^ 5 by ring,
      show (8 * s3 * (3 - 4 * P.M₁) / (27 * P.M₂ * sB)) ^ 2 =
        64 * s3 ^ 2 * (3 - 4 * P.M₁) ^ 2 / (729 * P.M₂ ^ 2 * sB ^ 2) by ring,
      hs2, hs3_2, hsB_2, hrb_sq, hM₁,
      show P.moi * (3 - 4 * (1 - P.M₂)) + (1 - P.M₂) * P.moi = 3 * P.moi * P.M₂ by ring]
    field_simp [P.moi_ne_zero, P.hM₂.ne']; ring
  exact ⟨hd2, hd2 ▸ hrhs_pos⟩
/-- Exact sign characterization `0 < deriv isoscelesAngMomSq1DB r ↔ isoscelesBifRadius < r`. -/
theorem deriv_isoscelesAngMomSq1DB_pos_iff {r : ℝ} (hr : 0 < r) :
    0 < deriv P.isoscelesAngMomSq1DB r ↔ P.isoscelesBifRadius < r := by
  rw [P.deriv_isoscelesAngMomSq1DB, div_pos_iff_of_pos_right
    (pow_pos (Real.sqrt_pos.mpr (P.isoscelesDistSq_pos r)) 5),
    mul_pos_iff_of_pos_left (mul_pos hr (P.rotInertia_pos r)), sub_pos]
  by_cases hM34 : P.M₁ ≤ 3 / 4
  · rw [← P.sq_isoscelesBifRadius hM34, sq_lt_sq₀ P.isoscelesBifRadius_nonneg hr.le]
  · rw [isoscelesBifRadius, Real.sqrt_eq_zero_of_nonpos (by nlinarith [P.moi_pos])]
    exact ⟨fun _ ↦ hr, fun _ ↦ by nlinarith [P.moi_pos, sq_pos_of_pos hr]⟩
private lemma deriv_isoscelesAngMomSq1DB_pos_of_massThreshold_le
    (hM : P.isoscelesMassThreshold ≤ P.M₁) {r : ℝ} (hr : P.isoscelesMinRadius < r) :
    0 < deriv P.isoscelesAngMomSq1DB r :=
  (P.deriv_isoscelesAngMomSq1DB_pos_iff (lt_of_le_of_lt P.isoscelesMinRadius_nonneg hr)).2
    (lt_of_le_of_lt (le_of_not_gt (mt P.isoscelesMinRadius_lt_isoscelesBifRadius_iff.1
      (not_lt.mpr hM))) hr)
private lemma self_le_isoscelesAngMomSq1DB {r : ℝ} (hr : 0 ≤ r) : r ≤ P.isoscelesAngMomSq1DB r := by
  have hu := P.isoscelesDistSq_pos r; have hI := P.rotInertia_pos r
  have hpow := pow_le_pow_left₀ (Real.sqrt_nonneg _)
    (Real.sqrt_le_sqrt (show r ^ 2 + P.M₁ * P.moi ≤ r ^ 2 + P.moi by
      nlinarith [P.M₁_lt_one, P.moi_pos])) 3
  have hdiv : Real.sqrt (r ^ 2 + P.moi) ≤ P.isoscelesAngMomSq1DB r := by
    rw [isoscelesAngMomSq1DB, le_div_iff₀ (pow_pos (Real.sqrt_pos.mpr hu) 3)]
    have h4 : Real.sqrt (r ^ 2 + P.moi) * (Real.sqrt (r ^ 2 + P.moi)) ^ 3 = (r ^ 2 + P.moi) ^ 2 :=
      (by ring : _ = ((Real.sqrt (r ^ 2 + P.moi)) ^ 2) ^ 2).trans (by rw [Real.sq_sqrt hI.le])
    nlinarith [mul_le_mul_of_nonneg_left hpow (Real.sqrt_pos.mpr hI).le]
  exact (Real.sqrt_sq hr).symm.trans_le ((Real.sqrt_le_sqrt (by linarith [P.moi_pos])).trans hdiv)
/-- Monotonicity and `+∞` growth of `isoscelesAngMomSq1DB` across parameter regimes (807–811). -/
theorem isoscelesAngMomSq1DB_monotonicity_and_tendsto :
    (P.M₁ < 3 / 4 → StrictAntiOn P.isoscelesAngMomSq1DB (Set.Icc 0 P.isoscelesBifRadius)) ∧
      StrictMonoOn P.isoscelesAngMomSq1DB (Set.Ici P.isoscelesBifRadius) ∧
      (P.isoscelesMassThreshold ≤ P.M₁ →
        StrictMonoOn P.isoscelesAngMomSq1DB (Set.Ici P.isoscelesMinRadius)) ∧
      Tendsto P.isoscelesAngMomSq1DB atTop atTop := by
  refine ⟨fun hM ↦ strictAntiOn_of_deriv_neg (convex_Icc 0 _)
      P.continuous_isoscelesAngMomSq1DB.continuousOn fun r hr ↦ ?_,
    strictMonoOn_of_deriv_pos (convex_Ici _) P.continuous_isoscelesAngMomSq1DB.continuousOn
      fun r hr ↦ ?_,
    fun hM ↦ strictMonoOn_of_deriv_pos (convex_Ici _) P.continuous_isoscelesAngMomSq1DB.continuousOn
      fun _ hr ↦ P.deriv_isoscelesAngMomSq1DB_pos_of_massThreshold_le hM
        (by simpa [interior_Ici] using hr),
    tendsto_atTop_mono' atTop
      ((eventually_ge_atTop (0 : ℝ)).mono fun _ hr ↦ P.self_le_isoscelesAngMomSq1DB hr) tendsto_id⟩
  · rw [interior_Icc] at hr; rw [P.deriv_isoscelesAngMomSq1DB]
    have hrb : r ^ 2 < P.moi * (3 - 4 * P.M₁) := P.sq_isoscelesBifRadius hM.le ▸
      (sq_lt_sq₀ hr.1.le (P.isoscelesBifRadius_pos (hM := hM)).le).2 hr.2
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (mul_pos hr.1 (P.rotInertia_pos r))
      (by linarith)) (pow_pos (Real.sqrt_pos.mpr (P.isoscelesDistSq_pos r)) 5)
  · rw [interior_Ici, Set.mem_Ioi] at hr
    exact (P.deriv_isoscelesAngMomSq1DB_pos_iff
      (lt_of_le_of_lt P.isoscelesBifRadius_nonneg hr)).2 hr
private lemma exists_unique_Ioi_of_strictMonoOn {r₀ y : ℝ} (hr₀ : 0 ≤ r₀)
    (hmono : StrictMonoOn P.isoscelesAngMomSq1DB (Set.Ici r₀))
    (hy : P.isoscelesAngMomSq1DB r₀ < y) : ∃! r : ℝ, r₀ < r ∧ P.isoscelesAngMomSq1DB r = y := by
  have hr₀R : r₀ ≤ max (r₀ + 1) y := (le_add_of_nonneg_right zero_le_one).trans (le_max_left _ _)
  obtain ⟨r, hr_mem, hfr⟩ := intermediate_value_Icc hr₀R
    P.continuous_isoscelesAngMomSq1DB.continuousOn
    ⟨hy.le, (le_max_right _ _).trans (P.self_le_isoscelesAngMomSq1DB (hr₀.trans hr₀R))⟩
  exact ⟨r, ⟨lt_of_le_of_ne hr_mem.1 fun heq ↦ by rw [heq] at hy; linarith, hfr⟩,
    fun r' ⟨hr', hfr'⟩ ↦ hmono.injOn hr'.le hr_mem.1 (hfr'.trans hfr.symm)⟩
/-- Collinear boundary RE at `r = isoscelesMinRadius` for `x₁ ≠ x₂`, `L = isoscelesMinAngMom`. -/
theorem isosceles_boundary_collinear_re (hne : P.x₁ ≠ P.x₂) :
    let r₀ := P.isoscelesMinRadius; let θ₀ := P.isoscelesAngle r₀; let L₀ := P.isoscelesMinAngMom
    Real.sin θ₀ = 0 ∧ P.dist₁ r₀ θ₀ = P.dist₂ r₀ θ₀ ∧
      P.cyclicLagrangian1DB.IsRelativeEquilibrium P.collisionFreeSet1DB L₀ ![r₀, θ₀]
        (L₀ / (r₀ ^ 2 + P.moi)) := by
  intro r₀ θ₀ L₀; have hr₀ : 0 < r₀ := P.isoscelesMinRadius_pos_iff.2 hne
  have hiso := P.dist₁_eq_dist₂_isoscelesAngle hr₀ le_rfl
  exact ⟨not_ne_iff.1 fun hs ↦ lt_irrefl r₀ ((P.sin_ne_zero_iff_isoscelesMinRadius_lt hr₀ hiso).1
    hs), hiso, (P.isRelativeEquilibrium_of_isosceles_iff hiso).2
      ⟨hr₀, rfl, P.sq_isoscelesMinAngMom.1⟩⟩
/-- Complete bifurcation classification of `NoncollinearRE L r` (lines 790–811). -/
theorem isosceles_bifurcation_classification :
    (P.M₁ < P.isoscelesMassThreshold →
      P.isoscelesBifAngMom < P.isoscelesMinAngMom ∧
      (∀ L : ℝ, 0 ≤ L → L < P.isoscelesBifAngMom → ¬ ∃ r : ℝ, P.NoncollinearRE L r) ∧
      (∃! r : ℝ, P.NoncollinearRE P.isoscelesBifAngMom r) ∧
      (∀ L : ℝ, P.isoscelesBifAngMom < L → L < P.isoscelesMinAngMom →
        ∃ r₁ r₂ : ℝ, P.isoscelesMinRadius < r₁ ∧ r₁ < P.isoscelesBifRadius ∧
          P.isoscelesBifRadius < r₂ ∧ ∀ r : ℝ, P.NoncollinearRE L r ↔ r = r₁ ∨ r = r₂) ∧
      (∀ L : ℝ, P.isoscelesMinAngMom ≤ L → ∃! r : ℝ, P.NoncollinearRE L r)) ∧
    (P.isoscelesMassThreshold ≤ P.M₁ →
      (∀ L : ℝ, 0 ≤ L → L ≤ P.isoscelesMinAngMom → ¬ ∃ r : ℝ, P.NoncollinearRE L r) ∧
      (∀ L : ℝ, P.isoscelesMinAngMom < L → ∃! r : ℝ, P.NoncollinearRE L r)) := by
  obtain ⟨hanti_fn, hmono_b, hmono_th, _⟩ := P.isoscelesAngMomSq1DB_monotonicity_and_tendsto
  simp_rw [P.noncollinearRE_iff]; refine ⟨fun hM ↦ ?_, fun hM ↦ ?_⟩
  · have hM34 := lt_of_lt_of_le hM P.isoscelesMassThreshold_bounds.2.1
    have hlt_r := P.isoscelesMinRadius_lt_isoscelesBifRadius_iff.2 hM
    have hanti := hanti_fn hM34
    have hLb_sq := P.sq_isoscelesBifAngMom hM34.le; have hLmin_sq := P.sq_isoscelesMinAngMom.1
    have hLb_lt_min : P.isoscelesBifAngMom < P.isoscelesMinAngMom :=
      (sq_lt_sq₀ P.isoscelesBifAngMom_pos.le P.isoscelesMinAngMom_pos.le).1 <|
        hLb_sq.trans_lt <| hLmin_sq.symm ▸ hanti ⟨P.isoscelesMinRadius_nonneg, hlt_r.le⟩
          ⟨(P.isoscelesBifRadius_pos (hM := hM34)).le, le_rfl⟩ hlt_r
    have hbif_min : ∀ {r : ℝ}, 0 ≤ r → r ≠ P.isoscelesBifRadius →
        P.isoscelesBifAngMom ^ 2 < P.isoscelesAngMomSq1DB r := fun {r} hr hne ↦ by
      rw [hLb_sq]; rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hanti ⟨hr, hlt.le⟩ ⟨(P.isoscelesBifRadius_pos (hM := hM34)).le, le_rfl⟩ hlt
      · exact hmono_b le_rfl hgt.le hgt
    have hupper : ∀ L > P.isoscelesBifAngMom,
        ∃! r : ℝ, P.isoscelesBifRadius < r ∧ P.isoscelesAngMomSq1DB r = L ^ 2 := fun L hLb_lt ↦
      P.exists_unique_Ioi_of_strictMonoOn P.isoscelesBifRadius_nonneg hmono_b
        (hLb_sq ▸ (sq_lt_sq₀ P.isoscelesBifAngMom_pos.le
          (P.isoscelesBifAngMom_pos.trans hLb_lt).le).2 hLb_lt)
    refine ⟨hLb_lt_min, fun L hL0 hL_lt ⟨r, hr, hfr⟩ ↦ ?_,
      ⟨P.isoscelesBifRadius, ⟨hlt_r, hLb_sq.symm⟩, fun r ⟨hr, hfr⟩ ↦ not_ne_iff.1 fun hne ↦
        (hbif_min (P.isoscelesMinRadius_nonneg.trans hr.le) hne).ne' hfr⟩, ?_, ?_⟩
    · by_cases heq : r = P.isoscelesBifRadius
      · subst heq; linarith [(sq_lt_sq₀ hL0 P.isoscelesBifAngMom_pos.le).2 hL_lt, hLb_sq]
      · linarith [(sq_lt_sq₀ hL0 P.isoscelesBifAngMom_pos.le).2 hL_lt,
          hbif_min (P.isoscelesMinRadius_nonneg.trans hr.le) heq]
    · intro L hLb_lt hL_lt; have hL0 := P.isoscelesBifAngMom_pos.trans hLb_lt
      have h1 : P.isoscelesAngMomSq1DB P.isoscelesBifRadius < L ^ 2 :=
        hLb_sq ▸ (sq_lt_sq₀ P.isoscelesBifAngMom_pos.le hL0.le).2 hLb_lt
      have h2 : L ^ 2 < P.isoscelesAngMomSq1DB P.isoscelesMinRadius :=
        hLmin_sq ▸ (sq_lt_sq₀ hL0.le P.isoscelesMinAngMom_pos.le).2 hL_lt
      obtain ⟨r₁, hr₁_m, hr₁_eq⟩ := intermediate_value_Icc' hlt_r.le
        P.continuous_isoscelesAngMomSq1DB.continuousOn ⟨h1.le, h2.le⟩
      obtain ⟨r₂, ⟨hr₂_gt, hr₂_eq⟩, hr₂_u⟩ := hupper L hLb_lt
      have hr₁_gt : P.isoscelesMinRadius < r₁ :=
        lt_of_le_of_ne hr₁_m.1 fun heq ↦ by rw [heq] at h2; linarith
      refine ⟨r₁, r₂, hr₁_gt, lt_of_le_of_ne hr₁_m.2 fun heq ↦ by rw [← heq] at h1; linarith,
        hr₂_gt, fun r ↦ ⟨fun ⟨hr, hfr⟩ ↦ ?_, fun hor ↦
          hor.elim (fun h ↦ h ▸ ⟨hr₁_gt, hr₁_eq⟩) fun h ↦ h ▸ ⟨hlt_r.trans hr₂_gt, hr₂_eq⟩⟩⟩
      rcases le_or_gt r P.isoscelesBifRadius with hle | hgt
      · exact .inl (hanti.injOn ⟨P.isoscelesMinRadius_nonneg.trans hr.le, hle⟩
          ⟨P.isoscelesMinRadius_nonneg.trans hr₁_m.1, hr₁_m.2⟩ (hfr.trans hr₁_eq.symm))
      · exact .inr (hr₂_u r ⟨hgt, hfr⟩)
    · intro L hL_ge; obtain ⟨r₂, ⟨hr₂_gt, hr₂_eq⟩, hr₂_u⟩ := hupper L (hLb_lt_min.trans_le hL_ge)
      refine ⟨r₂, ⟨hlt_r.trans hr₂_gt, hr₂_eq⟩, fun r ⟨hr, hfr⟩ ↦ ?_⟩
      rcases le_or_gt r P.isoscelesBifRadius with hle | hgt
      · linarith [hanti ⟨P.isoscelesMinRadius_nonneg, hlt_r.le⟩
          ⟨P.isoscelesMinRadius_nonneg.trans hr.le, hle⟩ hr, hLmin_sq ▸
          (sq_le_sq₀ P.isoscelesMinAngMom_pos.le
            (P.isoscelesMinAngMom_pos.trans_le hL_ge).le).2 hL_ge]
      · exact hr₂_u r ⟨hgt, hfr⟩
  · have hmono := hmono_th hM
    exact ⟨fun L hL0 hL_le ⟨r, hr, hfr⟩ ↦ by
      linarith [hmono le_rfl hr.le hr,
        P.sq_isoscelesMinAngMom.1 ▸ (sq_le_sq₀ hL0 P.isoscelesMinAngMom_pos.le).2 hL_le],
      fun L hL_gt ↦ P.exists_unique_Ioi_of_strictMonoOn P.isoscelesMinRadius_nonneg hmono
        (P.sq_isoscelesMinAngMom.1 ▸ (sq_lt_sq₀ P.isoscelesMinAngMom_pos.le
          (P.isoscelesMinAngMom_pos.trans hL_gt).le).2 hL_gt)⟩
/-! ### 4. Energetic Instability & Saddle vs. Maximum Discrepancy (Erratum 4) -/
/-- Angular `(1, 1)` entry `∂_θ^2 V < 0` of `coordHessian` at non-collinear isosceles points. -/
theorem coordHessian_isosceles_one_one (L : ℝ) {r θ : ℝ} (hr : 0 < r)
    (hiso : P.dist₁ r θ = P.dist₂ r θ) :
    coordHessian (P.cyclicLagrangian1DB.amendedPotential L) ![r, θ] 1 1 =
      -3 * P.x₁ * P.x₂ * r ^ 2 * (Real.sin θ) ^ 2 / (P.dist₁ r θ) ^ 5 ∧
      (Real.sin θ ≠ 0 →
        coordHessian (P.cyclicLagrangian1DB.amendedPotential L) ![r, θ] 1 1 < 0) := by
  have hd₁ := P.dist₁_pos_of_isosceles hr hiso
  have heq : coordHessian (P.cyclicLagrangian1DB.amendedPotential L) ![r, θ] 1 1 =
      -3 * P.x₁ * P.x₂ * r ^ 2 * (Real.sin θ) ^ 2 / (P.dist₁ r θ) ^ 5 := by
    rw [P.coordHessian_amendedPotential1DB_one_one L hr hd₁ (hiso ▸ hd₁), ← hiso, sub_self,
      mul_zero, zero_sub, ← add_div, add_comm P.x₂ P.x₁, P.hx_sum]; ring
  refine ⟨heq, fun hsin ↦ heq ▸ div_neg_of_neg_of_pos ?_ (pow_pos hd₁ 5)⟩
  nlinarith [mul_pos P.x₁_mul_x₂_pos (mul_pos (sq_pos_of_pos hr) (sq_pos_of_ne_zero hsin))]
/-- Mixed `(0, 1)` entry `∂_{r, θ}^2 V` of `coordHessian` at any isosceles configuration. -/
theorem coordHessian_isosceles_zero_one (L : ℝ) {r θ : ℝ} (hr : 0 < r)
    (hiso : P.dist₁ r θ = P.dist₂ r θ) :
    coordHessian (P.cyclicLagrangian1DB.amendedPotential L) ![r, θ] 0 1 =
      3 * P.x₁ * P.x₂ * r * Real.sin θ * Real.cos θ / (P.dist₁ r θ) ^ 5 := by
  have hd₁ := P.dist₁_pos_of_isosceles hr hiso
  rw [P.coordHessian_amendedPotential1DB_zero_one L hr hd₁ (hiso ▸ hd₁), ← hiso, sub_self, mul_zero,
    zero_add, ← sub_div, show r + P.x₁ * Real.cos θ - (r - P.x₂ * Real.cos θ) = Real.cos θ by
      linear_combination Real.cos θ * P.hx_sum]; ring
/-- Radial `(0, 0)` entry `∂_r^2 V` of `coordHessian` at any isosceles radial RE. -/
theorem coordHessian_isosceles_zero_zero (L : ℝ) {r θ : ℝ} (hr : 0 < r)
    (hiso : P.dist₁ r θ = P.dist₂ r θ) (hre : L ^ 2 = P.isoscelesAngMomSq1DB r) :
    coordHessian (P.cyclicLagrangian1DB.amendedPotential L) ![r, θ] 0 0 =
      r ^ 2 * (r ^ 2 - P.moi * (3 - 4 * P.M₁)) / ((r ^ 2 + P.moi) * (P.dist₁ r θ) ^ 5) -
        3 * P.x₁ * P.x₂ * (Real.cos θ) ^ 2 / (P.dist₁ r θ) ^ 5 := by
  have hd₁ := P.dist₁_pos_of_isosceles hr hiso; have hd₂ : 0 < P.dist₂ r θ := hiso ▸ hd₁
  rw [P.coordHessian_amendedPotential1DB_zero_zero_of_radial_re L hr hd₁ hd₂
    (hre.trans (P.angMomSq1DB_eq_isoscelesAngMomSq1DB hr hiso).1.symm)]
  have hfac1 : HasDerivAt (fun r' : ℝ ↦ (r' ^ 2 + P.moi) ^ 2 / r')
      ((r ^ 2 + P.moi) * (3 * r ^ 2 - P.moi) / r ^ 2) r :=
    ((((hasDerivAt_pow 2 r).add_const P.moi).fun_pow 2).div (hasDerivAt_id' r) hr.ne').congr_deriv
      (by field_simp [hr.ne']; ring)
  have ht₁ : HasDerivAt (fun r' ↦ P.x₁ * (r' - P.x₂ * Real.cos θ) / (P.dist₁ r' θ) ^ 3)
      (P.x₁ / (P.dist₁ r θ) ^ 3 - 3 * P.x₁ * (r - P.x₂ * Real.cos θ) ^ 2 / (P.dist₁ r θ) ^ 5) r :=
    ((hasDerivAt_grav_term (d := fun r' ↦ P.dist₁ r' θ) (a := -(P.x₂ * Real.cos θ))
      (c := (P.x₂ * Real.sin θ) ^ 2) P.x₁ hd₁ (fun r' ↦ P.dist₁_nonneg r' θ) fun r' ↦ by
        rw [P.sq_dist₁, P.distSq₁_eq_add_sq]; ring).congr_of_eventuallyEq
      (Eventually.of_forall fun r' ↦ by dsimp; ring)).congr_deriv (by ring)
  have ht₂ := hasDerivAt_grav_term (d := fun r' ↦ P.dist₂ r' θ) (a := P.x₁ * Real.cos θ)
    (c := (P.x₁ * Real.sin θ) ^ 2) (r := r) P.x₂ hd₂ (fun r' ↦ P.dist₂_nonneg r' θ) fun r' ↦
      (P.sq_dist₂ r' θ).trans (P.distSq₂_eq_add_sq r' θ)
  have hang : HasDerivAt (fun r' ↦ P.angMomSq1DB r' θ) _ r :=
    (hfac1.fun_mul (ht₁.fun_add ht₂)).congr_of_eventuallyEq
      (Eventually.of_forall fun r' ↦ by dsimp; rw [P.angMomSq1DB_def])
  rw [hang.deriv, ← hiso]
  set d := P.dist₁ r θ; have hd_sq : d ^ 2 = r ^ 2 + P.M₁ * P.moi :=
    (P.sq_dist₁ r θ).trans (P.distSq₁_of_isosceles hr hiso).1
  have hd35 : ∀ a : ℝ, a / d ^ 3 = a * (r ^ 2 + P.M₁ * P.moi) / d ^ 5 := fun a ↦ by
    rw [← hd_sq, div_eq_div_iff (pow_ne_zero 3 hd₁.ne') (pow_ne_zero 5 hd₁.ne')]; ring
  have hsum1 : P.x₁ * (r - P.x₂ * Real.cos θ) / d ^ 3 + P.x₂ * (r + P.x₁ * Real.cos θ) / d ^ 3 =
      r * (r ^ 2 + P.M₁ * P.moi) / d ^ 5 := by
    rw [← add_div, hd35]; congr 1; linear_combination r * (r ^ 2 + P.M₁ * P.moi) * P.hx_sum
  have hsum2 : P.x₁ / d ^ 3 - 3 * P.x₁ * (r - P.x₂ * Real.cos θ) ^ 2 / d ^ 5 +
      (P.x₂ / d ^ 3 - 3 * P.x₂ * (r + P.x₁ * Real.cos θ) ^ 2 / d ^ 5) =
      (r ^ 2 + P.M₁ * P.moi - 3 * r ^ 2 - 3 * P.x₁ * P.x₂ * (Real.cos θ) ^ 2) / d ^ 5 := by
    rw [hd35 P.x₁, hd35 P.x₂, ← sub_div, ← sub_div, ← add_div]; congr 1
    linear_combination (r ^ 2 + P.M₁ * P.moi - 3 * r ^ 2 -
      3 * P.x₁ * P.x₂ * (Real.cos θ) ^ 2) * P.hx_sum
  rw [hsum1, hsum2]; field_simp [hr.ne', hd₁.ne', (P.rotInertia_pos r).ne']; ring
/-- Exact Hessian determinant identity at any isosceles radial RE (`det H = H 1 1 * ...`). -/
theorem det_coordHessian_isosceles (L : ℝ) {r θ : ℝ} (hr : 0 < r)
    (hiso : P.dist₁ r θ = P.dist₂ r θ) (hre : L ^ 2 = P.isoscelesAngMomSq1DB r) :
    (coordHessian (P.cyclicLagrangian1DB.amendedPotential L) ![r, θ]).det =
      coordHessian (P.cyclicLagrangian1DB.amendedPotential L) ![r, θ] 1 1 *
        (r / (r ^ 2 + P.moi) ^ 2) * deriv P.isoscelesAngMomSq1DB r := by
  have hd₁ := P.dist₁_pos_of_isosceles hr hiso
  rw [Matrix.det_fin_two, P.coordHessian_amendedPotential1DB_one_zero L hr hd₁ (hiso ▸ hd₁),
    P.coordHessian_isosceles_zero_zero L hr hiso hre,
    (P.coordHessian_isosceles_one_one L hr hiso).1, P.coordHessian_isosceles_zero_one L hr hiso,
    P.deriv_isoscelesAngMomSq1DB, ← (P.distSq₁_of_isosceles hr hiso).2.1]
  set d := P.dist₁ r θ; field_simp [hd₁.ne', (P.rotInertia_pos r).ne']; ring
/-- **Complete Energetic Instability of Non-Collinear Isosceles Configurations** (lines 840–842). -/
theorem not_isLocalMinOn_amendedPotential_of_isosceles (L : ℝ) {r θ : ℝ} (hr : 0 < r)
    (hiso : P.dist₁ r θ = P.dist₂ r θ) (hsin : Real.sin θ ≠ 0) :
    ¬ IsLocalMinOn (P.cyclicLagrangian1DB.amendedPotential L) P.collisionFreeSet1DB ![r, θ] ∧
      ¬ Optimization.IsStrictLocalMinOn (P.cyclicLagrangian1DB.amendedPotential L)
        P.collisionFreeSet1DB ![r, θ] := by
  have hn : ¬ IsLocalMinOn (P.cyclicLagrangian1DB.amendedPotential L)
      P.collisionFreeSet1DB ![r, θ] := fun hmin ↦ by
    have hq := (P.distSq₁_of_isosceles hr hiso).2.2; have hd₁ := P.dist₁_pos_of_isosceles hr hiso
    let f : ℝ → ℝ := fun u ↦ P.cyclicLagrangian1DB.amendedPotential L (Function.update ![r, θ] 1 u)
    have hu : ∀ u, Function.update (![r, θ] : Fin 2 → ℝ) 1 u = ![r, u] := fun u ↦ by
      ext i; fin_cases i <;> rfl
    have hf_eq : f = fun u ↦ P.amendedPotential1DB L r u := funext fun u ↦ by
      dsimp only [f]; rw [hu u]; simp
    have hupd : ContDiff ℝ 2 (fun u : ℝ ↦ (![r, u] : Fin 2 → ℝ)) :=
      contDiff_pi.2 fun i ↦ by fin_cases i; exacts [contDiff_const, contDiff_id]
    have hH := (P.coordHessian_isosceles_one_one L hr hiso).2 hsin
    rw [coordHessian_diag_eq_deriv_deriv (P.contDiffAt_amendedPotential1DB L hq) 1,
      Matrix.cons_val_one, Matrix.cons_val_zero] at hH
    exact not_isLocalMin_of_deriv_neg (f := f)
      (((P.contDiffAt_amendedPotential1DB L hq).comp θ hupd.contDiffAt).congr_of_eventuallyEq
        (Eventually.of_forall fun u ↦ by dsimp [f]; rw [hu u]))
      (by rw [hf_eq, P.deriv_amendedPotential1DB_θ L hd₁ (hiso ▸ hd₁), ← hiso]; ring) hH
      ((hupd.continuous.continuousAt.eventually
        (hmin.isLocalMin (P.isOpen_collisionFreeSet1DB.mem_nhds hq))).mono fun u hle ↦ by
          dsimp only [f]; rw [hu θ, hu u]; exact hle)
  exact ⟨hn, fun h ↦ hn h.isLocalMinOn⟩
/-- Every non-collinear isosceles configuration is a strict saddle on `reducedEnergy L` (842). -/
theorem reducedEnergy_saddle_of_isosceles (L : ℝ) {r θ : ℝ} (hr : 0 < r)
    (hiso : P.dist₁ r θ = P.dist₂ r θ) (hsin : Real.sin θ ≠ 0) :
    (∀ dq : Fin 2 → ℝ, dq ≠ 0 → P.cyclicLagrangian1DB.reducedEnergy L ![r, θ] 0 <
      P.cyclicLagrangian1DB.reducedEnergy L ![r, θ] dq) ∧
    ¬ IsLocalMinOn (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦
      P.cyclicLagrangian1DB.reducedEnergy L p.1 p.2) (P.collisionFreeSet1DB ×ˢ Set.univ)
      (![r, θ], 0) ∧
    ¬ IsLocalMaxOn (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦
      P.cyclicLagrangian1DB.reducedEnergy L p.1 p.2) (P.collisionFreeSet1DB ×ˢ Set.univ)
      (![r, θ], 0) := by
  have hnhds : P.collisionFreeSet1DB ×ˢ Set.univ ∈ 𝓝 (![r, θ], (0 : Fin 2 → ℝ)) :=
    (P.isOpen_collisionFreeSet1DB.prod isOpen_univ).mem_nhds
      ⟨(P.distSq₁_of_isosceles hr hiso).2.2, trivial⟩
  have hvel : ∀ dq : Fin 2 → ℝ, dq ≠ 0 → P.cyclicLagrangian1DB.reducedEnergy L ![r, θ] 0 <
      P.cyclicLagrangian1DB.reducedEnergy L ![r, θ] dq := fun dq hdq ↦ by
    rw [CyclicLagrangian.reducedEnergy_zero, CyclicLagrangian.reducedEnergy_def]
    linarith [P.reducedKinetic_pos (q := ![r, θ]) hr hdq]
  refine ⟨hvel, fun hmin ↦ ?_, fun hmax ↦ ?_⟩
  · have hmin_un : IsLocalMin (P.cyclicLagrangian1DB.amendedPotential L) ![r, θ] :=
      ((continuous_id.prodMk (continuous_const (y := (0 : Fin 2 → ℝ)))).continuousAt.eventually
        (hmin.isLocalMin hnhds)).mono fun _ hq_le ↦ by simpa using hq_le
    exact (P.not_isLocalMinOn_amendedPotential_of_isosceles L hr hiso hsin).1
      (hmin_un.filter_mono nhdsWithin_le_nhds)
  · have h0 : (![(0 : ℝ), 0] : Fin 2 → ℝ) = 0 := by ext i; fin_cases i <;> rfl
    have hvec : Continuous fun t : ℝ ↦ (![t, 0] : Fin 2 → ℝ) :=
      continuous_pi fun i ↦ by fin_cases i; exacts [continuous_id, continuous_const]
    obtain ⟨ε, hε, hle⟩ := Metric.eventually_nhds_iff.1 ((continuousAt_const.prodMk
      hvec.continuousAt).eventually (show ∀ᶠ p : (Fin 2 → ℝ) × (Fin 2 → ℝ) in
        𝓝 (![r, θ], ![(0 : ℝ), 0]), P.cyclicLagrangian1DB.reducedEnergy L p.1 p.2 ≤
          P.cyclicLagrangian1DB.reducedEnergy L ![r, θ] 0 from h0.symm ▸ hmax.isLocalMax hnhds))
    linarith [hle (y := ε / 2) (by rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
                                   exact half_lt_self hε),
      hvel ![ε / 2, 0] fun hc ↦ (half_pos hε).ne' (congr_fun hc 0)]
/-- **Erratum 4 Repair**: above `isoscelesBifRadius`, non-collinear isosceles REs are saddles. -/
theorem isosceles_amendedPotential_saddle_of_bifRadius_lt {L r θ : ℝ}
    (hr_min : P.isoscelesMinRadius < r) (hr_bif : P.isoscelesBifRadius < r)
    (hiso : P.dist₁ r θ = P.dist₂ r θ) (hre : L ^ 2 = P.isoscelesAngMomSq1DB r) :
    (coordHessian (P.cyclicLagrangian1DB.amendedPotential L) ![r, θ]).det < 0 ∧
      ¬ IsLocalMinOn (P.cyclicLagrangian1DB.amendedPotential L) P.collisionFreeSet1DB ![r, θ] ∧
      ¬ IsLocalMaxOn (P.cyclicLagrangian1DB.amendedPotential L) P.collisionFreeSet1DB ![r, θ] := by
  have hr_pos := lt_of_le_of_lt P.isoscelesMinRadius_nonneg hr_min
  have hderiv := (P.deriv_isoscelesAngMomSq1DB_pos_iff hr_pos).2 hr_bif
  have hsin := (P.sin_ne_zero_iff_isoscelesMinRadius_lt hr_pos hiso).2 hr_min
  have hq := (P.distSq₁_of_isosceles hr_pos hiso).2.2
  let H := coordHessian (P.cyclicLagrangian1DB.amendedPotential L) ![r, θ]
  have hH11 : H 1 1 < 0 := (P.coordHessian_isosceles_one_one L hr_pos hiso).2 hsin
  have hdet : H.det < 0 := (P.det_coordHessian_isosceles L hr_pos hiso hre).symm ▸
    mul_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos hH11 (div_pos hr_pos (pow_pos (P.rotInertia_pos r) 2))) hderiv
  have hI : DifferentiableAt ℝ P.cyclicLagrangian1DB.rotInertia ![r, θ] :=
    ((differentiableAt_apply 0 ![r, θ]).pow 2).add (differentiableAt_const P.moi)
  have hU := (P.contDiffOn_potential1DB (n := 1).contDiffAt
    (P.isOpen_collisionFreeSet1DB.mem_nhds hq)).differentiableAt one_ne_zero
  have hcrit := ((P.cyclicLagrangian1DB.isRelativeEquilibrium_iff_fderiv_amendedPotential_eq_zero L
    hI hU (P.rotInertia_pos r).ne').1
    ((P.isRelativeEquilibrium_of_isosceles_iff hiso).2 ⟨hr_pos, rfl, hre⟩)).2.2
  have h10 : H 1 0 = H 0 1 := P.coordHessian_amendedPotential1DB_one_zero L hr_pos hq.2.1 hq.2.2
  have hw_pos : 0 < ![-H 1 1, H 0 1] ⬝ᵥ (H *ᵥ ![-H 1 1, H 0 1]) :=
    (show ![-H 1 1, H 0 1] ⬝ᵥ (H *ᵥ ![-H 1 1, H 0 1]) = H 1 1 * H.det by
      rw [Matrix.det_fin_two, h10]; simp [Fin.sum_univ_two, dotProduct, mulVec, h10]; ring) ▸
      mul_pos_of_neg_of_neg hH11 hdet
  exact ⟨hdet, (P.not_isLocalMinOn_amendedPotential_of_isosceles L hr_pos hiso hsin).1,
    not_isLocalMaxOn_of_quad_pos P.isOpen_collisionFreeSet1DB hq
      (P.contDiffAt_amendedPotential1DB L hq) hcrit hw_pos⟩
/-- **Erratum 4 Sharp Repair**: in the sub-bifurcation range
`isoscelesMinRadius < r < isoscelesBifRadius` (with `M₁ < isoscelesMassThreshold`), non-collinear
isosceles REs genuinely maximize `V` (`(-coordHessian V).PosDef` and `IsLocalMaxOn V`). -/
theorem isosceles_isLocalMaxOn_of_lt_bifRadius {L r θ : ℝ}
    (hr_min : P.isoscelesMinRadius < r) (hr_bif : r < P.isoscelesBifRadius)
    (hiso : P.dist₁ r θ = P.dist₂ r θ) (hre : L ^ 2 = P.isoscelesAngMomSq1DB r) :
    P.M₁ < P.isoscelesMassThreshold ∧
      0 < (coordHessian (P.cyclicLagrangian1DB.amendedPotential L) ![r, θ]).det ∧
      (-coordHessian (P.cyclicLagrangian1DB.amendedPotential L) ![r, θ]).PosDef ∧
      Optimization.IsStrictLocalMinOn (-P.cyclicLagrangian1DB.amendedPotential L)
        P.collisionFreeSet1DB ![r, θ] ∧
      IsLocalMaxOn (P.cyclicLagrangian1DB.amendedPotential L) P.collisionFreeSet1DB ![r, θ] := by
  have hM : P.M₁ < P.isoscelesMassThreshold :=
    P.isoscelesMinRadius_lt_isoscelesBifRadius_iff.1 (hr_min.trans hr_bif)
  have hM34 : P.M₁ < 3 / 4 := lt_of_lt_of_le hM P.isoscelesMassThreshold_bounds.2.1
  have hr_pos : 0 < r := lt_of_le_of_lt P.isoscelesMinRadius_nonneg hr_min
  have hsin : Real.sin θ ≠ 0 := (P.sin_ne_zero_iff_isoscelesMinRadius_lt hr_pos hiso).2 hr_min
  have hq : ![r, θ] ∈ P.collisionFreeSet1DB := (P.distSq₁_of_isosceles hr_pos hiso).2.2
  have hV2 : ContDiffAt ℝ 2 (P.cyclicLagrangian1DB.amendedPotential L) ![r, θ] :=
    P.contDiffAt_amendedPotential1DB L hq
  have hderiv : deriv P.isoscelesAngMomSq1DB r < 0 := by
    rw [P.deriv_isoscelesAngMomSq1DB]
    have hrb_sq : r ^ 2 < P.moi * (3 - 4 * P.M₁) := P.sq_isoscelesBifRadius hM34.le ▸
      (sq_lt_sq₀ hr_pos.le P.isoscelesBifRadius_nonneg).2 hr_bif
    exact div_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg (mul_pos hr_pos (P.rotInertia_pos r)) (by linarith))
      (pow_pos (Real.sqrt_pos.mpr (P.isoscelesDistSq_pos r)) 5)
  let H := coordHessian (P.cyclicLagrangian1DB.amendedPotential L) ![r, θ]
  have hH11 : H 1 1 < 0 := (P.coordHessian_isosceles_one_one L hr_pos hiso).2 hsin
  have hdet : 0 < H.det := (P.det_coordHessian_isosceles L hr_pos hiso hre).symm ▸
    mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos hH11
      (div_pos hr_pos (pow_pos (P.rotInertia_pos r) 2))) hderiv
  have hSymm : H.IsSymm := coordHessian_isSymm hV2
  have h10 : H 1 0 = H 0 1 := P.coordHessian_amendedPotential1DB_one_zero L hr_pos hq.2.1 hq.2.2
  have hMdet : 0 < (-H).det := by
    rwa [Matrix.det_fin_two, Matrix.neg_apply, Matrix.neg_apply, Matrix.neg_apply,
      Matrix.neg_apply, neg_mul_neg, neg_mul_neg, ← Matrix.det_fin_two]
  have hM11 : 0 < (-H) 1 1 := by simp [hH11]
  have hM00 : 0 < (-H) 0 0 := by
    have heq : (-H) 0 0 * (-H) 1 1 = (-H).det + ((-H) 0 1) ^ 2 := by
      rw [Matrix.det_fin_two, show (-H) 1 0 = (-H) 0 1 by simp [h10]]; ring
    exact pos_of_mul_pos_left (by linarith [sq_nonneg ((-H) 0 1)]) hM11.le
  have hpd : (-H).PosDef := (posDef_fin2_iff hSymm.neg).2 ⟨hM00, hMdet⟩
  have hI : DifferentiableAt ℝ P.cyclicLagrangian1DB.rotInertia ![r, θ] :=
    ((differentiableAt_apply 0 ![r, θ]).pow 2).add (differentiableAt_const P.moi)
  have hU := (P.contDiffOn_potential1DB (n := 1).contDiffAt
    (P.isOpen_collisionFreeSet1DB.mem_nhds hq)).differentiableAt one_ne_zero
  have hcrit := ((P.cyclicLagrangian1DB.isRelativeEquilibrium_iff_fderiv_amendedPotential_eq_zero L
    hI hU (P.rotInertia_pos r).ne').1
    ((P.isRelativeEquilibrium_of_isosceles_iff hiso).2 ⟨hr_pos, rfl, hre⟩)).2.2
  exact ⟨hM, hdet, hpd, isLocalMaxOn_of_neg_posDef_coordHessian hq hV2 hcrit hpd⟩
/-! ### 5. Linear Stability & Instability of Isosceles Relative Equilibria -/
private lemma charPolyC0_1DB_eq (B r Vrr Vrθ Vθθ : ℝ) :
    charPolyC0_1DB B r Vrr Vrθ Vθθ = (r ^ 2 + B) / (B * r ^ 2) * (Vθθ * Vrr - Vrθ ^ 2) := rfl
private lemma charPolyC1_1DB_eq (B r L Vrr Vθθ : ℝ) :
    charPolyC1_1DB B r L Vrr Vθθ =
      Vrr + 4 * B * L ^ 2 / (r ^ 2 + B) ^ 3 + (r ^ 2 + B) / (B * r ^ 2) * Vθθ := rfl
/-- Exact closed-form formula for `charPolyC0_1DB` at any isosceles radial RE. -/
theorem charPolyC0_isosceles (L : ℝ) {r θ : ℝ} (hr : 0 < r)
    (hiso : P.dist₁ r θ = P.dist₂ r θ) (hre : L ^ 2 = P.isoscelesAngMomSq1DB r) :
    let H := coordHessian (P.cyclicLagrangian1DB.amendedPotential L) ![r, θ]
    charPolyC0_1DB P.moi r (H 0 0) (H 0 1) (H 1 1) =
      3 * P.M₁ * (r ^ 2 - P.isoscelesMinRadius ^ 2) * (P.moi * (3 - 4 * P.M₁) - r ^ 2) /
        (P.dist₁ r θ) ^ 10 := by
  intro H; have hd₁ := P.dist₁_pos_of_isosceles hr hiso
  have h10 : H 1 0 = H 0 1 := P.coordHessian_amendedPotential1DB_one_zero L hr hd₁ (hiso ▸ hd₁)
  have hdet : H 1 1 * H 0 0 - (H 0 1) ^ 2 = H.det := by rw [Matrix.det_fin_two, h10]; ring
  have hsin_term : -3 * P.x₁ * P.x₂ * r ^ 2 * (Real.sin θ) ^ 2 =
      -3 * P.M₁ * P.moi * (r ^ 2 - P.isoscelesMinRadius ^ 2) := by
    linear_combination -3 * P.x₁ * P.x₂ * P.r_sq_mul_sin_sq_of_isosceles hr hiso +
      3 * (r ^ 2 - P.isoscelesMinRadius ^ 2) * P.M₁_mul_moi
  rw [charPolyC0_1DB_eq, hdet, P.det_coordHessian_isosceles L hr hiso hre,
    (P.coordHessian_isosceles_one_one L hr hiso).1, hsin_term, P.deriv_isoscelesAngMomSq1DB,
    ← (P.distSq₁_of_isosceles hr hiso).2.1]
  set d := P.dist₁ r θ; field_simp [P.moi_ne_zero, hr.ne', (P.rotInertia_pos r).ne', hd₁.ne']; ring
/-- **Linear Instability above the Bifurcation Curve** (`0 < deriv isoscelesAngMomSq1DB r`, 844). -/
theorem isosceles_linearlyUnstable_of_deriv_pos {L r θ : ℝ} (hr : P.isoscelesMinRadius < r)
    (hiso : P.dist₁ r θ = P.dist₂ r θ) (hre : L ^ 2 = P.isoscelesAngMomSq1DB r)
    (hderiv : 0 < deriv P.isoscelesAngMomSq1DB r) :
    let H := coordHessian (P.cyclicLagrangian1DB.amendedPotential L) ![r, θ]
    charPolyC0_1DB P.moi r (H 0 0) (H 0 1) (H 1 1) < 0 ∧ ∃ z : ℂ,
      aeval z (linearizedMatrix1DB P.moi r L (H 0 0) (H 0 1) (H 1 1)).charpoly = 0 ∧ 0 < z.re := by
  intro H; have hr_pos := lt_of_le_of_lt P.isoscelesMinRadius_nonneg hr
  rw [P.deriv_isoscelesAngMomSq1DB, div_pos_iff_of_pos_right
    (pow_pos (Real.sqrt_pos.mpr (P.isoscelesDistSq_pos r)) 5),
    mul_pos_iff_of_pos_left (mul_pos hr_pos (P.rotInertia_pos r)), sub_pos] at hderiv
  have hc0 : charPolyC0_1DB P.moi r (H 0 0) (H 0 1) (H 1 1) < 0 :=
    (P.charPolyC0_isosceles L hr_pos hiso hre).symm ▸ div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg
      (mul_pos (by linarith [P.hM₁])
        (by linarith [(sq_lt_sq₀ P.isoscelesMinRadius_nonneg hr_pos.le).2 hr])) (by linarith))
      (pow_pos (P.dist₁_pos_of_isosceles hr_pos hiso) 10)
  have hnot : ¬ ∀ z : ℂ,
      aeval z (linearizedMatrix1DB P.moi r L (H 0 0) (H 0 1) (H 1 1)).charpoly = 0 → z.re = 0 :=
    (linearizedMatrix1DB_purelyImaginary_eigenvalues_iff L (H 0 0) (H 0 1) (H 1 1)
      P.moi_ne_zero hr_pos.ne' (P.rotInertia_pos r).ne').not.mpr fun ⟨_, _, hnn⟩ ↦ by linarith
  push Not at hnot; obtain ⟨z₀, hz₀, hre_ne⟩ := hnot
  rcases lt_or_gt_of_ne hre_ne with hneg | hpos
  · refine ⟨hc0, -z₀, ?_, Complex.neg_re z₀ ▸ neg_pos.mpr hneg⟩
    rw [charpoly_linearizedMatrix1DB L (H 0 0) (H 0 1) (H 1 1) P.moi_ne_zero hr_pos.ne'
      (P.rotInertia_pos r).ne'] at hz₀ ⊢
    simp only [aeval_def, eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C] at hz₀ ⊢
    linear_combination hz₀
  · exact ⟨hc0, z₀, hz₀, hpos⟩
/-- **Impossibility of Linear Stability in the Super-Threshold Regime** (lines 844 & 859). -/
theorem isosceles_linearlyUnstable_of_massThreshold_le (hM : P.isoscelesMassThreshold ≤ P.M₁)
    {L r θ : ℝ} (hr : P.isoscelesMinRadius < r) (hiso : P.dist₁ r θ = P.dist₂ r θ)
    (hre : L ^ 2 = P.isoscelesAngMomSq1DB r) :
    let H := coordHessian (P.cyclicLagrangian1DB.amendedPotential L) ![r, θ]
    charPolyC0_1DB P.moi r (H 0 0) (H 0 1) (H 1 1) < 0 ∧ ∃ z : ℂ,
      aeval z (linearizedMatrix1DB P.moi r L (H 0 0) (H 0 1) (H 1 1)).charpoly = 0 ∧ 0 < z.re :=
  P.isosceles_linearlyUnstable_of_deriv_pos hr hiso hre
    (P.deriv_isoscelesAngMomSq1DB_pos_of_massThreshold_le hM hr)
end PointMassDumbbell
/-! ### 6. Concrete Parameter-Free Saddle Counterexample & Linear Stability Witness -/
private lemma ofRatios_half_props :
    let P := PointMassDumbbell.ofRatios (1 / 2) (1 / 2) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    P.x₂ = 1 / 2 ∧ P.moi = 1 / 2 ∧ P.isoscelesMinRadius = 0 ∧
      ∀ r > 0, P.dist₁ r (Real.pi / 2) = P.dist₂ r (Real.pi / 2) := by
  intro P; have hx₂ : P.x₂ = 1 / 2 := by change (1 : ℝ) - 1 / 2 = 1 / 2; norm_num
  exact ⟨hx₂, by rw [P.moi_def]; change (1 / 2 : ℝ) * P.x₂ / (1 / 2) = 1 / 2; rw [hx₂]; norm_num,
    by rw [P.isoscelesMinRadius_def, hx₂]; change |(1 / 2 : ℝ) - 1 / 2| / 2 = 0; norm_num,
    fun r hr ↦ (P.dist₁_eq_dist₂_iff hr).2 (by
      rw [Real.cos_pi_div_two, hx₂]; change (0 : ℝ) = ((1 / 2 : ℝ) - 1 / 2) / (2 * r); norm_num)⟩
/-- **Erratum 4 Counterexample** (`M₁ = x₁ = 1 / 2`, `r = 2`, `θ = π / 2`): strict saddle of `V`. -/
theorem isosceles_amendedPotential_saddle_counterexample :
    let P := PointMassDumbbell.ofRatios (1 / 2) (1 / 2) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    let L := Real.sqrt (P.isoscelesAngMomSq1DB 2)
    let V := P.cyclicLagrangian1DB.amendedPotential L; let H := coordHessian V ![2, Real.pi / 2]
    0 < L ∧ P.cyclicLagrangian1DB.IsRelativeEquilibrium P.collisionFreeSet1DB L ![2, Real.pi / 2]
        (L / (2 ^ 2 + P.moi)) ∧ 0 < H 0 0 ∧ H 1 1 < 0 ∧ H.det < 0 ∧
      ¬ IsLocalMinOn V P.collisionFreeSet1DB ![2, Real.pi / 2] ∧
      ¬ IsLocalMaxOn V P.collisionFreeSet1DB ![2, Real.pi / 2] := by
  intro P L V H; obtain ⟨_, hB, hmin, hiso_fn⟩ := ofRatios_half_props
  have hiso := hiso_fn 2 zero_lt_two
  have hLsq : L ^ 2 = P.isoscelesAngMomSq1DB 2 := Real.sq_sqrt (P.isoscelesAngMomSq1DB_pos 2).le
  have hrb_lt : P.isoscelesBifRadius < 2 := calc
    P.isoscelesBifRadius = Real.sqrt (1 / 2) := by
      rw [PointMassDumbbell.isoscelesBifRadius, hB, show P.M₁ = 1 / 2 from rfl]; norm_num
    _ < Real.sqrt (2 ^ 2) := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    _ = 2 := Real.sqrt_sq zero_le_two
  obtain ⟨hdet, hnmin, hnmax⟩ := P.isosceles_amendedPotential_saddle_of_bifRadius_lt
    (by linarith) hrb_lt hiso hLsq
  have hH00 : 0 < H 0 0 := by
    dsimp only [H, V]; rw [P.coordHessian_isosceles_zero_zero L zero_lt_two hiso hLsq,
      Real.cos_pi_div_two, hB, show P.M₁ = 1 / 2 from rfl,
      show 3 * P.x₁ * P.x₂ * (0 : ℝ) ^ 2 / (P.dist₁ 2 (Real.pi / 2)) ^ 5 = 0 by ring, sub_zero]
    exact div_pos (by norm_num) (mul_pos (by norm_num)
      (pow_pos (P.dist₁_pos_of_isosceles zero_lt_two hiso) 5))
  exact ⟨Real.sqrt_pos.mpr (P.isoscelesAngMomSq1DB_pos 2),
    (P.isRelativeEquilibrium_of_isosceles_iff hiso).2 ⟨zero_lt_two, rfl, hLsq⟩, hH00,
    (P.coordHessian_isosceles_one_one L zero_lt_two hiso).2 (by simp), hdet, hnmin, hnmax⟩
/-- **Linearly Stable Isosceles RE Witness** (`M₁ = x₁ = 1 / 2`, `r = 9 / 80`,
`\label{fig:Isos_M1_0p5}`). -/
theorem isosceles_linearlyStable_witness :
    let P := PointMassDumbbell.ofRatios (1 / 2) (1 / 2) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    let r : ℝ := 9 / 80; let L := Real.sqrt (P.isoscelesAngMomSq1DB r)
    let H := coordHessian (P.cyclicLagrangian1DB.amendedPotential L) ![r, Real.pi / 2]
    let c₁ := charPolyC1_1DB P.moi r L (H 0 0) (H 1 1)
    let c₀ := charPolyC0_1DB P.moi r (H 0 0) (H 0 1) (H 1 1)
    0 < L ∧ P.cyclicLagrangian1DB.IsRelativeEquilibrium P.collisionFreeSet1DB L ![r, Real.pi / 2]
        (L / (r ^ 2 + P.moi)) ∧ 4 * c₀ < c₁ ^ 2 ∧ 0 < c₁ ∧ 0 < c₀ ∧
      ∃ ω₁ ω₂ : ℝ, 0 < ω₁ ∧ ω₁ < ω₂ ∧
        ∀ z : ℂ, aeval z (linearizedMatrix1DB P.moi r L (H 0 0) (H 0 1) (H 1 1)).charpoly = 0 ↔
          z = Complex.I * ω₁ ∨ z = -(Complex.I * ω₁) ∨
            z = Complex.I * ω₂ ∨ z = -(Complex.I * ω₂) := by
  intro P r L H c₁ c₀; have hr : 0 < r := by norm_num [r]
  obtain ⟨hx₂, hB, hmin, hiso_fn⟩ := ofRatios_half_props; have hiso := hiso_fn r hr
  have hd : P.dist₁ r (Real.pi / 2) = 41 / 80 := by
    rw [(P.distSq₁_of_isosceles hr hiso).2.1, hB, show P.M₁ = 1 / 2 from rfl,
      show r ^ 2 + 1 / 2 * (1 / 2) = (41 / 80) ^ 2 by norm_num [r], Real.sqrt_sq (by norm_num)]
  have hLsq : L ^ 2 = P.isoscelesAngMomSq1DB r := Real.sq_sqrt (P.isoscelesAngMomSq1DB_pos r).le
  have hcrit : 4 * c₀ < c₁ ^ 2 ∧ 0 < c₁ ∧ 0 < c₀ := by
    dsimp only [c₁, c₀, H]; rw [PointMassDumbbell.charPolyC1_1DB_eq,
      P.charPolyC0_isosceles L hr hiso hLsq, P.coordHessian_isosceles_zero_zero L hr hiso hLsq,
      (P.coordHessian_isosceles_one_one L hr hiso).1, hLsq,
      PointMassDumbbell.isoscelesAngMomSq1DB, ← (P.distSq₁_of_isosceles hr hiso).2.1,
      Real.cos_pi_div_two, Real.sin_pi_div_two, hd, hB, hmin, hx₂, show P.x₁ = 1 / 2 from rfl,
      show P.M₁ = 1 / 2 from rfl]; norm_num [r]
  obtain ⟨ω₁, ω₂, hω₁, hω₂, hiff⟩ := (biquadratic_distinct_imaginary_roots_iff c₁ c₀).mpr hcrit
  refine ⟨Real.sqrt_pos.mpr (P.isoscelesAngMomSq1DB_pos r),
    (P.isRelativeEquilibrium_of_isosceles_iff hiso).2 ⟨hr, rfl, hLsq⟩, hcrit.1, hcrit.2.1,
    hcrit.2.2, ω₁, ω₂, hω₁, hω₂, fun z ↦ ?_⟩
  rw [charpoly_linearizedMatrix1DB L (H 0 0) (H 0 1) (H 1 1) P.moi_ne_zero hr.ne'
    (P.rotInertia_pos r).ne', ← hiff z]
  simp [c₁, c₀, aeval_def, eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C]
/-- **Erratum 3 Counterexample** (`M₁ = 9 / 20`, `x₁ = 3 / 4`, `r = 1 / 2`, `θ = 2 π / 3`):
every `θ' ∈ (-π / 2, 0]` has `dist₁ < dist₂`, whereas `2 π / 3 ∈ (π / 2, π]` gives a true RE. -/
theorem isosceles_angle_interval_paper_counterexample :
    let P := PointMassDumbbell.ofRatios (9 / 20) (3 / 4) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    let r : ℝ := 1 / 2; let θ : ℝ := 2 * Real.pi / 3
    let L := Real.sqrt (P.isoscelesAngMomSq1DB r)
    P.x₂ < P.x₁ ∧ P.isoscelesMinRadius < r ∧ θ ∈ Set.Ioc (Real.pi / 2) Real.pi ∧
      θ ∉ Set.Ioc (-Real.pi / 2) 0 ∧ P.dist₁ r θ = P.dist₂ r θ ∧ 0 < L ∧
      P.cyclicLagrangian1DB.IsRelativeEquilibrium P.collisionFreeSet1DB L ![r, θ]
        (L / (r ^ 2 + P.moi)) ∧
      ∀ θ' ∈ Set.Ioc (-Real.pi / 2) 0, P.dist₁ r θ' < P.dist₂ r θ' ∧
        P.dist₁ r θ' ≠ P.dist₂ r θ' := by
  intro P r θ L
  have hx₂₁ : P.x₂ < P.x₁ := by simp [P]; norm_num
  have hmin : P.isoscelesMinRadius < r := by
    rw [PointMassDumbbell.isoscelesMinRadius_def]; simp [P, r]; norm_num
  have hcos : Real.cos θ = -1 / 2 := by
    dsimp [θ]; rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]; ring
  have hiso : P.dist₁ r θ = P.dist₂ r θ := (P.dist₁_eq_dist₂_iff (by norm_num : 0 < r)).2 <| by
    rw [hcos]; simp [P, r]; norm_num
  have hLsq : L ^ 2 = P.isoscelesAngMomSq1DB r := Real.sq_sqrt (P.isoscelesAngMomSq1DB_pos r).le
  exact ⟨hx₂₁, hmin, ⟨by dsimp [θ]; linarith [Real.pi_pos], by dsimp [θ]; linarith [Real.pi_pos]⟩,
    fun ⟨_, hle⟩ ↦ by dsimp [θ] at hle; linarith [Real.pi_pos],
    hiso, Real.sqrt_pos.mpr (P.isoscelesAngMomSq1DB_pos r),
    (P.isRelativeEquilibrium_of_isosceles_iff hiso).2 ⟨by norm_num, rfl, hLsq⟩,
    fun θ' hθ' ↦ (P.dist₁_lt_dist₂_of_x₂_lt_x₁ hx₂₁ (by norm_num) hθ').2⟩
end Papers.arxiv_2307_01935
