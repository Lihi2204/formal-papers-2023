module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianjiao Li, Guanghui Lan, "A simple
   uniformly optimal method without line search for convex optimization", arXiv:2310.10082,
   https://arxiv.org/abs/2310.10082, DOI: https://doi.org/10.1007/s10107-025-02250-z. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.FirstOrder.HolderSmoothness
public import Papers.arxiv_2310_10082.Defs

import Papers.arxiv_2310_10082.HolderLemma

/-!
# Smooth AC-FGM Convergence: Smoothness Equivalence, Recursive Energy, and Iterate Bounds

Section 2 core convergence analysis for the Auto-Conditioned Fast Gradient Method (AC-FGM) on
smooth and locally smooth convex composite optimization problems over a real inner product space `H`
(`arXiv:2310.10082`, source `arxiv_20240816.tex`).

## Main declarations

- **Smoothness, Baillon–Haddad co-coercive equivalence & local smoothness bridges**:
  `isSubgradOn_of_convexOn_hasLipschitzGrad`, `cocoercive_of_convexOn_hasLipschitzGrad`,
  `cocoercive_div_of_convexOn_hasLipschitzGrad`,
  `bregmanRes_eq_zero_iff_grad_eq_of_hasLipschitzGrad`, `bregmanRes_eq_div_two_mul_smoothLocalLip`,
  `smoothLocalLip_le_of_hasLipschitzGrad`, `convexOn_and_hasLipschitzGrad_iff_cocoercive_sandwich`,
  `isSubgradOn_of_locally_smooth`, `exists_lipschitz_and_cocoercive_on_bounded_of_locally_smooth`,
  `bregmanRes_eq_zero_iff_grad_eq_of_locally_smooth`.
- **Recursive energy inequality (Proposition 1)**: `acfgmSmoothDelta`, `acfgmSmoothDelta_def`,
  `acfgmSmoothDelta_two`, `acfgm_smooth_prop1`.
- **Smooth & locally smooth convergence and iterate boundedness (Theorem 1)**:
  `acfgm_smooth_energy_ineq`, `acfgm_smooth_bracket_nonneg`, `acfgm_smooth_last_iterate_le`,
  `acfgm_smooth_avg_iterate_le`, `acfgm_smooth_norm_z_sq_le`, `acfgm_smooth_seq_bounded`,
  `acfgm_smooth_locally_smooth_bracket_nonneg`, `acfgm_smooth_locally_smooth_last_iterate_le`,
  `acfgm_smooth_locally_smooth_avg_iterate_le`, `acfgm_smooth_locally_smooth_seq_bounded`.

## Source correspondence

Read against `arxiv_20240816.tex` (`arXiv:2310.10082`):
- `\eqref{eq:smooth_1}`, `\eqref{eq:smooth_2}`, `\eqref{def_L_1}`–`\eqref{def_L_t}`
  (lines 311–313, 395–402, 509–518):
  `cocoercive_div_of_convexOn_hasLipschitzGrad`, `bregmanRes_eq_div_two_mul_smoothLocalLip`,
  `convexOn_and_hasLipschitzGrad_iff_cocoercive_sandwich`, `smoothLocalLip_le_of_hasLipschitzGrad`,
  `exists_lipschitz_and_cocoercive_on_bounded_of_locally_smooth`.
- `\label{prop_1}`, `\eqref{eq9_3}` (lines 534–643):
  `acfgmSmoothDelta`, `acfgmSmoothDelta_def`, `acfgmSmoothDelta_two`, `acfgm_smooth_prop1`.
- `\label{main_theorem}`, `\eqref{eq12}`, `\eqref{main_thm_eq1}`, `\eqref{main_thm_eq2}`,
  and locally smooth remark (lines 648–722, 849): `acfgm_smooth_energy_ineq`,
  `acfgm_smooth_bracket_nonneg`, `acfgm_smooth_last_iterate_le`, `acfgm_smooth_avg_iterate_le`,
  `acfgm_smooth_norm_z_sq_le`, `acfgm_smooth_seq_bounded`,
  `acfgm_smooth_locally_smooth_bracket_nonneg`, `acfgm_smooth_locally_smooth_last_iterate_le`,
  `acfgm_smooth_locally_smooth_avg_iterate_le`, `acfgm_smooth_locally_smooth_seq_bounded`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Finset
open scoped InnerProductSpace

namespace Papers.arxiv_2310_10082

/-! ### Smoothness and Baillon–Haddad co-coercive equivalence -/

section SmoothEquivalence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Every convex function `f : H → ℝ` with an `L`-Lipschitz gradient field `g` admits `g` as a
first-order subgradient oracle on any subset `X : Set H`. -/
theorem isSubgradOn_of_convexOn_hasLipschitzGrad {L : ℝ} {f : H → ℝ} {g : H → H} {X : Set H}
    (hf : ConvexOn ℝ Set.univ f) (hsmooth : TauCeti.HasLipschitzGrad L f g) :
    IsSubgradOn f g X :=
  isSubgradOn_iff.mpr fun x _ y _ ↦ hf.add_inner_le_of_hasFDerivAt (hsmooth.hasFDerivAt x) y

/-- Baillon–Haddad co-coercivity in product form (`‖g y - g x‖ ^ 2 ≤ 2 * L * r`), valid for all
`L` (including `L = 0`), when `f` is convex on `H` and `TauCeti.HasLipschitzGrad L f g`. -/
theorem cocoercive_of_convexOn_hasLipschitzGrad {L : ℝ} {f : H → ℝ} {g : H → H}
    (hf : ConvexOn ℝ Set.univ f) (hsmooth : TauCeti.HasLipschitzGrad L f g) (x y : H) :
    ‖g y - g x‖ ^ 2 ≤ 2 * L * (f y - f x - ⟪g x, y - x⟫_ℝ) := by
  rcases hsmooth.nonneg.eq_or_lt with hL0 | hLpos
  · have hlip := hsmooth.lipschitz y x
    rw [← hL0, zero_mul, norm_le_zero_iff] at hlip
    simp [hlip, ← hL0]
  · set d : H := g y - g x
    set z : H := y - L⁻¹ • d
    have hlow := hf.add_inner_le_of_hasFDerivAt (hsmooth.hasFDerivAt x) z
    have hup := hsmooth.apply_le_add_inner_add_div_norm_sq y z
    have hzy : z - y = -(L⁻¹ • d) := by simp [z]
    have hzx : z - x = (y - x) - L⁻¹ • d := by simp only [z]; abel
    rw [hzx, inner_sub_right, real_inner_smul_right] at hlow
    rw [hzy, inner_neg_right, real_inner_smul_right, norm_neg, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hLpos.le), mul_pow] at hup
    have hdd : ⟪g y, d⟫_ℝ - ⟪g x, d⟫_ℝ = ‖d‖ ^ 2 := by
      rw [← inner_sub_left, show g y - g x = d from rfl, real_inner_self_eq_norm_sq]
    have hquad : L / 2 * ((L⁻¹) ^ 2 * ‖d‖ ^ 2) = ‖d‖ ^ 2 / (2 * L) := by
      field_simp [hLpos.ne']
    have hstep : L⁻¹ * ‖d‖ ^ 2 - ‖d‖ ^ 2 / (2 * L) ≤ f y - f x - ⟪g x, y - x⟫_ℝ := by
      linarith [hlow, hup, show L⁻¹ * ⟪g y, d⟫_ℝ - L⁻¹ * ⟪g x, d⟫_ℝ = L⁻¹ * ‖d‖ ^ 2 by
        rw [← mul_sub, hdd], hquad]
    have hhalf : L⁻¹ * ‖d‖ ^ 2 - ‖d‖ ^ 2 / (2 * L) = ‖d‖ ^ 2 / (2 * L) := by
      field_simp [hLpos.ne']; ring
    rw [hhalf] at hstep
    have hmul := (div_le_iff₀ (by positivity : 0 < 2 * L)).mp hstep
    simpa only [d, mul_comm _ (2 * L)] using hmul

/-- Baillon–Haddad co-coercive lower bound `‖g y - g x‖ ^ 2 / (2 * L) ≤ f y - f x - ⟪g x, y - x⟫_ℝ`
for convex `L`-smooth functions on `H` (valid for all `L`, including `L = 0`). -/
theorem cocoercive_div_of_convexOn_hasLipschitzGrad {L : ℝ} {f : H → ℝ} {g : H → H}
    (hf : ConvexOn ℝ Set.univ f) (hsmooth : TauCeti.HasLipschitzGrad L f g) (x y : H) :
    ‖g y - g x‖ ^ 2 / (2 * L) ≤ f y - f x - ⟪g x, y - x⟫_ℝ := by
  rcases hsmooth.nonneg.eq_or_lt with hL0 | hLpos
  · rw [← hL0, mul_zero, div_zero]
    linarith [hf.add_inner_le_of_hasFDerivAt (hsmooth.hasFDerivAt x) y]
  · rw [div_le_iff₀ (by positivity : 0 < 2 * L)]
    linarith [cocoercive_of_convexOn_hasLipschitzGrad hf hsmooth x y]

/-- For a convex `L`-smooth function on `H`, the first-order Bregman residual
`f y - f x - ⟪g x, y - x⟫_ℝ` vanishes if and only if `g x = g y`. -/
theorem bregmanRes_eq_zero_iff_grad_eq_of_hasLipschitzGrad {L : ℝ} {f : H → ℝ} {g : H → H}
    (hf : ConvexOn ℝ Set.univ f) (hsmooth : TauCeti.HasLipschitzGrad L f g) (x y : H) :
    f y - f x - ⟪g x, y - x⟫_ℝ = 0 ↔ g x = g y := by
  have hg : IsSubgradOn f g Set.univ := isSubgradOn_of_convexOn_hasLipschitzGrad hf hsmooth
  refine ⟨fun h0 ↦ ?_, fun hEq ↦ hg.bregmanRes_eq_zero_of_grad_eq (Set.mem_univ x)
    (Set.mem_univ y) hEq⟩
  have hcoc := cocoercive_of_convexOn_hasLipschitzGrad hf hsmooth x y
  rw [h0, mul_zero] at hcoc
  exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
    (le_antisymm hcoc (sq_nonneg _))))).symm

private lemma bregmanRes_eq_div_two_mul_smoothLocalLip_aux {f : H → ℝ} {g : H → H} {x : ℕ → H}
    {t : ℕ} (ht : 2 ≤ t)
    (hzero : f (x (t - 1)) - f (x t) - ⟪g (x t), x (t - 1) - x t⟫_ℝ = 0 → g (x t) = g (x (t - 1)))
    (hgrad : f (x (t - 1)) - f (x t) - ⟪g (x t), x (t - 1) - x t⟫_ℝ ≠ 0 →
      g (x t) ≠ g (x (t - 1))) :
    f (x (t - 1)) - f (x t) - ⟪g (x t), x (t - 1) - x t⟫_ℝ =
      ‖g (x t) - g (x (t - 1))‖ ^ 2 / (2 * smoothLocalLip f g x t) := by
  rw [smoothLocalLip_of_two_le f g x ht]
  split_ifs with hr
  · rw [hr, hzero hr]; simp
  · have hgnz : ‖g (x t) - g (x (t - 1))‖ ≠ 0 :=
      norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hgrad hr))
    field_simp [hr, hgnz]

/-- For a convex `L`-smooth function on `H`, the first-order Bregman residual along `x` at step
`t ≥ 2` satisfies
`f (x (t - 1)) - f (x t) - ⟪g (x t), x (t - 1) - x t⟫_ℝ =
  ‖g (x t) - g (x (t - 1))‖ ^ 2 / (2 * smoothLocalLip f g x t)`. -/
theorem bregmanRes_eq_div_two_mul_smoothLocalLip {L : ℝ} {f : H → ℝ} {g : H → H}
    (hf : ConvexOn ℝ Set.univ f) (hsmooth : TauCeti.HasLipschitzGrad L f g)
    (x : ℕ → H) {t : ℕ} (ht : 2 ≤ t) :
    f (x (t - 1)) - f (x t) - ⟪g (x t), x (t - 1) - x t⟫_ℝ =
      ‖g (x t) - g (x (t - 1))‖ ^ 2 / (2 * smoothLocalLip f g x t) := by
  have hiff := bregmanRes_eq_zero_iff_grad_eq_of_hasLipschitzGrad hf hsmooth (x t) (x (t - 1))
  exact bregmanRes_eq_div_two_mul_smoothLocalLip_aux ht hiff.mp (mt hiff.mpr)

/-- For a convex `L`-smooth function on `H`, the local smoothness estimator `smoothLocalLip f g x t`
is bounded above by `L` at every iteration `t ≥ 1`. -/
theorem smoothLocalLip_le_of_hasLipschitzGrad {L : ℝ} {f : H → ℝ} {g : H → H}
    (hf : ConvexOn ℝ Set.univ f) (hsmooth : TauCeti.HasLipschitzGrad L f g)
    (x : ℕ → H) {t : ℕ} (ht : 1 ≤ t) :
    smoothLocalLip f g x t ≤ L := by
  rcases eq_or_lt_of_le ht with rfl | ht2
  · rw [smoothLocalLip_one]
    by_cases h0 : ‖x 1 - x 0‖ = 0
    · rw [h0, div_zero]; exact hsmooth.nonneg
    · exact (div_le_iff₀ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))).mpr
        (hsmooth.lipschitz (x 1) (x 0))
  · have hg : IsSubgradOn f g Set.univ := isSubgradOn_of_convexOn_hasLipschitzGrad hf hsmooth
    exact smoothLocalLip_le_of_cocoercive ht2 hsmooth.nonneg
      (hg.bregmanRes_nonneg (Set.mem_univ _) (Set.mem_univ _))
      (by simpa only [norm_sub_rev] using
        cocoercive_of_convexOn_hasLipschitzGrad hf hsmooth (x t) (x (t - 1)))

/-- Exact equivalence (`0 < L`) between convexity plus `L`-Lipschitz gradient smoothness
(`ConvexOn ℝ Set.univ f ∧ TauCeti.HasLipschitzGrad L f g`) and the two-sided co-coercive
quadratic sandwich `‖g y - g x‖ ^ 2 / (2 * L) ≤ f y - f x - ⟪g x, y - x⟫_ℝ ≤ (L / 2) * ‖y - x‖ ^ 2`
for all `x, y : H`. -/
theorem convexOn_and_hasLipschitzGrad_iff_cocoercive_sandwich {L : ℝ} {f : H → ℝ} {g : H → H}
    (hL : 0 < L) :
    (ConvexOn ℝ Set.univ f ∧ TauCeti.HasLipschitzGrad L f g) ↔
      ∀ x y : H, ‖g y - g x‖ ^ 2 / (2 * L) ≤ f y - f x - ⟪g x, y - x⟫_ℝ ∧
        f y - f x - ⟪g x, y - x⟫_ℝ ≤ (L / 2) * ‖y - x‖ ^ 2 := by
  refine ⟨fun ⟨hf, hsmooth⟩ x y ↦ ⟨cocoercive_div_of_convexOn_hasLipschitzGrad hf hsmooth x y,
    by linarith [hsmooth.apply_le_add_inner_add_div_norm_sq x y]⟩, fun hsand ↦ ?_⟩
  have hsub : IsSubgradOn f g Set.univ := isSubgradOn_iff.mpr fun x _ y _ ↦ by
    have hnn : 0 ≤ ‖g y - g x‖ ^ 2 / (2 * L) := div_nonneg (sq_nonneg _) (by positivity)
    linarith [(hsand x y).1]
  have hlip : ∀ x y : H, ‖g x - g y‖ ≤ L * ‖x - y‖ := fun x y ↦ by
    have h1 := (hsand x y).1
    have h2 := (hsand y x).1
    rw [norm_sub_rev (g x) (g y)] at h2
    have hsum : ‖g y - g x‖ ^ 2 / L ≤ ⟪g y - g x, y - x⟫_ℝ := by
      have hinner : ⟪g x, y - x⟫_ℝ + ⟪g y, x - y⟫_ℝ = -⟪g y - g x, y - x⟫_ℝ := by
        rw [show x - y = -(y - x) by abel, inner_neg_right, inner_sub_left]; ring
      linarith [show ‖g y - g x‖ ^ 2 / (2 * L) + ‖g y - g x‖ ^ 2 / (2 * L) =
        ‖g y - g x‖ ^ 2 / L by ring]
    have hcs : ⟪g y - g x, y - x⟫_ℝ ≤ ‖g y - g x‖ * ‖y - x‖ := real_inner_le_norm _ _
    have hmul : ‖g y - g x‖ ^ 2 ≤ L * (‖g y - g x‖ * ‖y - x‖) := by
      have := (div_le_iff₀ hL).mp (hsum.trans hcs); linarith
    rw [norm_sub_rev (g x) (g y), norm_sub_rev x y]
    by_cases h0 : ‖g y - g x‖ = 0
    · rw [h0]; positivity
    · have hpos : 0 < ‖g y - g x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      exact le_of_mul_le_mul_right (by nlinarith) hpos
  have hhold : HasSubgradHolder 1 L f g := hasSubgradHolder_iff.mpr
    ⟨zero_le_one, le_rfl, hL.le, isSubgradOn_univ_iff_mem_subdifferential.mp hsub,
      fun x y ↦ by simpa only [Real.rpow_one] using hlip x y⟩
  exact ⟨hhold.convexOn_univ, ⟨hL.le, hhold.hasFDerivAt zero_lt_one, hlip⟩⟩

/-- Every convex function `f : H → ℝ` whose gradient `g` is locally Lipschitz on bounded subsets
of `H` admits `g` as a first-order subgradient oracle on any subset `X : Set H`. -/
theorem isSubgradOn_of_locally_smooth {f : H → ℝ} {g : H → H} {X : Set H}
    (hf : ConvexOn ℝ Set.univ f)
    (hloc : ∀ s : Set H, Bornology.IsBounded s → ∃ L, Optimization.HasHolderGradOn 1 L f g s) :
    IsSubgradOn f g X :=
  isSubgradOn_iff.mpr fun u _ v _ ↦ by
    obtain ⟨_, hL⟩ := hloc {u} Bornology.isBounded_singleton
    exact hf.add_inner_le_of_hasFDerivAt (hL.hasFDerivAt (Set.mem_singleton u)) v

/-- On any bounded subset `s : Set H`, a globally convex function `f : H → ℝ` whose gradient `g`
is locally Lipschitz on bounded sets admits a uniform positive constant `L > 0` satisfying both
gradient Lipschitz continuity and Baillon–Haddad co-coercivity on `s`. -/
theorem exists_lipschitz_and_cocoercive_on_bounded_of_locally_smooth {f : H → ℝ} {g : H → H}
    {s : Set H} (hf : ConvexOn ℝ Set.univ f)
    (hloc : ∀ t : Set H, Bornology.IsBounded t → ∃ L, Optimization.HasHolderGradOn 1 L f g t)
    (hs : Bornology.IsBounded s) :
    ∃ L > 0, (∀ u ∈ s, ∀ v ∈ s, ‖g u - g v‖ ≤ L * ‖u - v‖) ∧
      (∀ u ∈ s, ∀ v ∈ s, ‖g u - g v‖ ^ 2 ≤ 2 * L * (f v - f u - ⟪g u, v - u⟫_ℝ)) := by
  obtain ⟨R₀, hR₀⟩ := isBounded_iff_forall_norm_le.mp hs
  set R : ℝ := max R₀ 0
  have hR_nn : 0 ≤ R := le_max_right R₀ 0
  have hs_sub : ∀ w ∈ s, w ∈ Metric.closedBall (0 : H) R := fun w hw ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (hR₀ w hw).trans (le_max_left R₀ 0)
  obtain ⟨L₀, hB₀⟩ := hloc (Metric.closedBall (0 : H) R) Metric.isBounded_closedBall
  have hL₀_nn : 0 ≤ L₀ := hB₀.nonneg
  have hg_bound : ∀ u ∈ s, ∀ v ∈ s, ‖g v - g u‖ ≤ 2 * L₀ * R := fun u hu v hv ↦ by
    have hlip : ‖g v - g u‖ ≤ L₀ * ‖v - u‖ := by
      simpa only [Real.rpow_one] using hB₀.norm_sub_le (hs_sub u hu) (hs_sub v hv)
    have hvu : ‖v - u‖ ≤ 2 * R := by
      have hvR : ‖v‖ ≤ R := (hR₀ v hv).trans (le_max_left R₀ 0)
      have huR : ‖u‖ ≤ R := (hR₀ u hu).trans (le_max_left R₀ 0)
      calc ‖v - u‖ ≤ ‖v‖ + ‖u‖ := norm_sub_le v u
        _ ≤ 2 * R := by linarith
    exact hlip.trans ((mul_le_mul_of_nonneg_left hvu hL₀_nn).trans_eq (by ring))
  set B₁ : Set H := Metric.closedBall (0 : H) (R + 2 * L₀ * R)
  obtain ⟨L₁, hB₁⟩ := hloc B₁ Metric.isBounded_closedBall
  set L' : ℝ := max (max L₁ L₀) 1
  have hL'_ge_one : 1 ≤ L' := le_max_right _ _
  have hL'_pos : 0 < L' := lt_of_lt_of_le zero_lt_one hL'_ge_one
  have hL₀_le : L₀ ≤ L' := (le_max_right L₁ L₀).trans (le_max_left _ 1)
  have hL₁_le : L₁ ≤ L' := (le_max_left L₁ L₀).trans (le_max_left _ 1)
  have hcurv : Optimization.HasHolderCurvatureOn 1 L' f g B₁ :=
    (hB₁.mono_const hL₁_le).hasHolderCurvatureOn (convex_closedBall 0 (R + 2 * L₀ * R))
  have hsub : IsSubgradOn f g Set.univ := isSubgradOn_of_locally_smooth hf hloc
  refine ⟨L', hL'_pos, fun u hu v hv ↦ ?_, fun u hu v hv ↦ ?_⟩
  · have hlip : ‖g u - g v‖ ≤ L₀ * ‖u - v‖ := by
      simpa only [Real.rpow_one] using hB₀.norm_sub_le (hs_sub v hv) (hs_sub u hu)
    exact hlip.trans (mul_le_mul_of_nonneg_right hL₀_le (norm_nonneg _))
  · set d : H := g v - g u
    set z : H := v - L'⁻¹ • d
    have hvR : ‖v‖ ≤ R := (hR₀ v hv).trans (le_max_left R₀ 0)
    have hvB₁ : v ∈ B₁ := by
      rw [Metric.mem_closedBall, dist_zero_right]
      linarith [mul_nonneg (mul_nonneg zero_le_two hL₀_nn) hR_nn]
    have hzB₁ : z ∈ B₁ := by
      rw [Metric.mem_closedBall, dist_zero_right]
      have hinv_le : L'⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hL'_ge_one
      have hd_le : ‖d‖ ≤ 2 * L₀ * R := hg_bound u hu v hv
      calc ‖v - L'⁻¹ • d‖ ≤ ‖v‖ + ‖L'⁻¹ • d‖ := norm_sub_le _ _
        _ = ‖v‖ + L'⁻¹ * ‖d‖ := by
            rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hL'_pos.le)]
        _ ≤ R + 1 * (2 * L₀ * R) :=
            add_le_add hvR (mul_le_mul hinv_le hd_le (norm_nonneg d) zero_le_one)
        _ = R + 2 * L₀ * R := by ring
    have hlow := hsub.apply_le (Set.mem_univ u) (Set.mem_univ z)
    have hup := hcurv.apply_le hvB₁ hzB₁
    have hzy : z - v = -(L'⁻¹ • d) := by simp [z]
    have hzv_norm : ‖v - z‖ ^ (1 + (1 : ℝ)) = (L'⁻¹) ^ 2 * ‖d‖ ^ 2 := by
      rw [show (1 : ℝ) + 1 = 2 by norm_num, Real.rpow_two, norm_sub_rev v z, hzy, norm_neg,
        norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hL'_pos.le), mul_pow]
    have hzx : z - u = (v - u) - L'⁻¹ • d := by simp only [z]; abel
    rw [hzx, inner_sub_right, real_inner_smul_right] at hlow
    rw [hzy, inner_neg_right, real_inner_smul_right, hzv_norm] at hup
    have hdd : ⟪g v, d⟫_ℝ - ⟪g u, d⟫_ℝ = ‖d‖ ^ 2 := by
      rw [← inner_sub_left, show g v - g u = d from rfl, real_inner_self_eq_norm_sq]
    have hquad : L' / (1 + 1) * ((L'⁻¹) ^ 2 * ‖d‖ ^ 2) = ‖d‖ ^ 2 / (2 * L') := by
      field_simp [hL'_pos.ne']; ring
    have hstep : L'⁻¹ * ‖d‖ ^ 2 - ‖d‖ ^ 2 / (2 * L') ≤ f v - f u - ⟪g u, v - u⟫_ℝ := by
      linarith [hlow, hup, show L'⁻¹ * ⟪g v, d⟫_ℝ - L'⁻¹ * ⟪g u, d⟫_ℝ = L'⁻¹ * ‖d‖ ^ 2 by
        rw [← mul_sub, hdd], hquad]
    have hhalf : L'⁻¹ * ‖d‖ ^ 2 - ‖d‖ ^ 2 / (2 * L') = ‖d‖ ^ 2 / (2 * L') := by
      field_simp [hL'_pos.ne']; ring
    rw [hhalf] at hstep
    have hmul := (div_le_iff₀ (by positivity : 0 < 2 * L')).mp hstep
    rw [norm_sub_rev (g u) (g v)]
    simpa only [d, mul_comm _ (2 * L')] using hmul

/-- For a globally convex function `f : H → ℝ` whose gradient `g` is locally Lipschitz on bounded
sets, the first-order Bregman residual `f y - f x - ⟪g x, y - x⟫_ℝ` vanishes if and only if
`g x = g y`. -/
theorem bregmanRes_eq_zero_iff_grad_eq_of_locally_smooth {f : H → ℝ} {g : H → H}
    (hf : ConvexOn ℝ Set.univ f)
    (hloc : ∀ s : Set H, Bornology.IsBounded s → ∃ L, Optimization.HasHolderGradOn 1 L f g s)
    (x y : H) :
    f y - f x - ⟪g x, y - x⟫_ℝ = 0 ↔ g x = g y := by
  have hg : IsSubgradOn f g Set.univ := isSubgradOn_of_locally_smooth hf hloc
  refine ⟨fun h0 ↦ ?_, fun hEq ↦
    hg.bregmanRes_eq_zero_of_grad_eq (Set.mem_univ x) (Set.mem_univ y) hEq⟩
  obtain ⟨L, _, _, hcoc⟩ := exists_lipschitz_and_cocoercive_on_bounded_of_locally_smooth
    hf hloc ((Bornology.isBounded_singleton (x := y)).insert x)
  have hc := hcoc x (Set.mem_insert x {y}) y (Set.mem_insert_of_mem x (Set.mem_singleton y))
  rw [h0, mul_zero] at hc
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hc (sq_nonneg _))))

end SmoothEquivalence

/-! ### Proposition 1: Recursive energy inequality -/

section SmoothProp1

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Residual term $\Delta_t$ in the smooth AC-FGM recursive energy inequality:
$\eta_t \langle g(x_{t-1}) - g(x_{t-2}), z_{t-1} - z_t \rangle -
\eta_t \tau_{t-1} \|g(x_{t-1}) - g(x_{t-2})\|^2 / (2 L_{t-1}) - \|z_t - y_{t-1}\|^2 / 2$. -/
def acfgmSmoothDelta (f : H → ℝ) (g : H → H) (η τ : ℕ → ℝ) (x y z : ℕ → H) (t : ℕ) : ℝ :=
  η t * ⟪g (x (t - 1)) - g (x (t - 2)), z (t - 1) - z t⟫_ℝ -
    (η t * τ (t - 1) * ‖g (x (t - 1)) - g (x (t - 2))‖ ^ 2) / (2 * smoothLocalLip f g x (t - 1)) -
    ‖z t - y (t - 1)‖ ^ 2 / 2
/-- Definitional unfolding of `acfgmSmoothDelta`. -/
theorem acfgmSmoothDelta_def (f : H → ℝ) (g : H → H) (η τ : ℕ → ℝ) (x y z : ℕ → H) (t : ℕ) :
    acfgmSmoothDelta f g η τ x y z t =
      η t * ⟪g (x (t - 1)) - g (x (t - 2)), z (t - 1) - z t⟫_ℝ -
        (η t * τ (t - 1) * ‖g (x (t - 1)) - g (x (t - 2))‖ ^ 2) /
          (2 * smoothLocalLip f g x (t - 1)) -
        ‖z t - y (t - 1)‖ ^ 2 / 2 := rfl
/-- Evaluation of `acfgmSmoothDelta` at `t = 2` when `τ 1 = 0`. -/
theorem acfgmSmoothDelta_two (f : H → ℝ) (g : H → H) (η : ℕ → ℝ) {τ : ℕ → ℝ} (hτ1 : τ 1 = 0)
    (x y z : ℕ → H) :
    acfgmSmoothDelta f g η τ x y z 2 =
      η 2 * ⟪g (x 1) - g (x 0), z 1 - z 2⟫_ℝ - ‖z 2 - y 1‖ ^ 2 / 2 := by
  simp [acfgmSmoothDelta_def, hτ1]

private lemma icc_succ_eq_insert {a b : ℕ} (h : a ≤ b + 1) :
    Finset.Icc a (b + 1) = insert (b + 1) (Finset.Icc a b) := by
  ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega

private lemma tau_nonneg_of_le {τ : ℕ → ℝ} {k : ℕ} (hτ1 : τ 1 = 0)
    (hτ : ∀ s, 2 ≤ s → s ≤ k → 0 ≤ τ s) {s : ℕ} (hs1 : 1 ≤ s) (hsk : s ≤ k) : 0 ≤ τ s := by
  rcases eq_or_lt_of_le hs1 with rfl | hs2
  · exact hτ1.ge
  · exact hτ s hs2 hsk

private lemma x_mem_of_le {X : Set H} {h : H → ℝ} {g : H → H} {β η τ : ℕ → ℝ} {x y z : ℕ → H}
    (hseq : IsACFGMSeq X h g β η τ x y z) (hX : Convex ℝ X) {k : ℕ}
    (hτ1 : τ 1 = 0) (hτ : ∀ s, 2 ≤ s → s ≤ k → 0 ≤ τ s) : ∀ s ≤ k, x s ∈ X := by
  intro s hs
  induction s with
  | zero => rw [hseq.x_zero]; exact hseq.z_zero_mem
  | succ m ih =>
    have hm1 : 1 ≤ m + 1 := Nat.succ_le_succ (Nat.zero_le m)
    have hτ0 : 0 ≤ τ (m + 1) := tau_nonneg_of_le hτ1 hτ hm1 hs
    have hden : 0 < 1 + τ (m + 1) := by linarith
    rw [hseq.x_step hm1, Nat.add_sub_cancel, smul_add, smul_smul]
    exact hX (hseq.z_mem hm1) (ih (Nat.le_of_succ_le hs)) (inv_nonneg.mpr hden.le)
      (mul_nonneg (inv_nonneg.mpr hden.le) hτ0) (by field_simp [hden.ne'])

private lemma acfgm_smooth_prop1_step {X : Set H} {h f : H → ℝ} {g : H → H}
    {β η τ : ℕ → ℝ} {x y z : ℕ → H} {zStar : H} {βStar : ℝ}
    (hzStar : zStar ∈ X) (hseq : IsACFGMSeq X h g β η τ x y z) (hh : ConvexOn ℝ X h)
    (hg : IsSubgradOn f g X) (hβ_pos : 0 < βStar) (hβ_lt : βStar < 1)
    {t : ℕ} (ht : 3 ≤ t) (hτp : 0 ≤ τ (t - 1)) (hβt : β t = βStar) (hβp : β (t - 1) = βStar)
    (hηt : 0 < η t) (hηp : 0 < η (t - 1)) (hη_step : η t ≤ 2 * (1 - βStar) ^ 2 * η (t - 1))
    (hxp : x (t - 2) ∈ X) (hxc : x (t - 1) ∈ X)
    (hzero : f (x (t - 2)) - f (x (t - 1)) - ⟪g (x (t - 1)), x (t - 2) - x (t - 1)⟫_ℝ = 0 →
      g (x (t - 1)) = g (x (t - 2))) :
    η t * (τ (t - 1) * f (x (t - 1)) + ⟪g (x (t - 1)), x (t - 1) - zStar⟫_ℝ -
        τ (t - 1) * f (x (t - 2)) + h (z (t - 1)) - h zStar) ≤
      (1 / (2 * βStar)) * ‖y (t - 1) - zStar‖ ^ 2 - (1 / (2 * βStar)) * ‖y t - zStar‖ ^ 2 +
        acfgmSmoothDelta f g η τ x y z t := by
  have hstep := acfgm_step_ineq_ge_three hseq hh ht hβ_pos hβ_lt hβt hβp hηt.le hηp hη_step hzStar
  have hsub2 : t - 1 - 1 = t - 2 := by omega
  have hinner_eq : ⟪g (x (t - 1)), z (t - 1) - zStar⟫_ℝ = ⟪g (x (t - 1)), x (t - 1) - zStar⟫_ℝ -
      τ (t - 1) * ⟪g (x (t - 1)), x (t - 2) - x (t - 1)⟫_ℝ := by
    have hxs := hseq.x_step (by omega : 1 ≤ t - 1); rw [hsub2] at hxs
    have hmul := congrArg (fun v : H ↦ (1 + τ (t - 1)) • v) hxs
    rw [smul_smul, mul_inv_cancel₀ (by linarith), one_smul] at hmul
    have hzx : z (t - 1) - zStar = (x (t - 1) - zStar) - τ (t - 1) • (x (t - 2) - x (t - 1)) := by
      have h1 : z (t - 1) = (1 + τ (t - 1)) • x (t - 1) - τ (t - 1) • x (t - 2) := by
        rw [hmul]; abel
      rw [h1, add_smul, one_smul, smul_sub]; abel
    rw [hzx, inner_sub_right, real_inner_smul_right]
  have hbreg : f (x (t - 2)) - f (x (t - 1)) - ⟪g (x (t - 1)), x (t - 2) - x (t - 1)⟫_ℝ =
      ‖g (x (t - 1)) - g (x (t - 2))‖ ^ 2 / (2 * smoothLocalLip f g x (t - 1)) := by
    have h := bregmanRes_eq_div_two_mul_smoothLocalLip_aux (f := f) (g := g) (x := x) (t := t - 1)
      (by omega) (by rw [hsub2]; exact hzero) (by
        rw [hsub2]; exact fun hne heq ↦ hne (hg.bregmanRes_eq_zero_of_grad_eq hxc hxp heq))
    rwa [hsub2] at h
  have hmulη : η t * (τ (t - 1) * f (x (t - 1)) + ⟪g (x (t - 1)), x (t - 1) - zStar⟫_ℝ -
      τ (t - 1) * f (x (t - 2))) = η t * ⟪g (x (t - 1)), z (t - 1) - zStar⟫_ℝ -
      (η t * τ (t - 1) * ‖g (x (t - 1)) - g (x (t - 2))‖ ^ 2) /
        (2 * smoothLocalLip f g x (t - 1)) := by
    linear_combination η t * (-τ (t - 1) * hbreg - hinner_eq)
  rw [show (2 * βStar)⁻¹ = 1 / (2 * βStar) from (one_div _).symm] at hstep
  rw [acfgmSmoothDelta_def]
  linarith [show η t * (τ (t - 1) * f (x (t - 1)) + ⟪g (x (t - 1)), x (t - 1) - zStar⟫_ℝ -
      τ (t - 1) * f (x (t - 2)) + h (z (t - 1)) - h zStar) =
    η t * (τ (t - 1) * f (x (t - 1)) + ⟪g (x (t - 1)), x (t - 1) - zStar⟫_ℝ -
      τ (t - 1) * f (x (t - 2))) + η t * (h (z (t - 1)) - h zStar) by ring]

private theorem acfgm_smooth_prop1_of_bregman {X : Set H} {h f : H → ℝ} {g : H → H}
    {β η τ : ℕ → ℝ} {x y z : ℕ → H} {zStar : H} {βStar : ℝ} {k : ℕ}
    (hzStar : zStar ∈ X) (hk : 1 ≤ k) (hseq : IsACFGMSeq X h g β η τ x y z)
    (hX : Convex ℝ X) (hh : ConvexOn ℝ X h) (hg : IsSubgradOn f g X)
    (hzero : ∀ t, 2 ≤ t → t ≤ k →
      f (x (t - 1)) - f (x t) - ⟪g (x t), x (t - 1) - x t⟫_ℝ = 0 → g (x t) = g (x (t - 1)))
    (hβ_pos : 0 < βStar) (hβ_lt : βStar < 1) (hτ1 : τ 1 = 0)
    (hτ_nn : ∀ t, 2 ≤ t → t ≤ k → 0 ≤ τ t) (hβ1 : β 1 = 0)
    (hβ_eq : ∀ t, 2 ≤ t → t ≤ k + 1 → β t = βStar)
    (hη_pos : ∀ t, 1 ≤ t → t ≤ k + 1 → 0 < η t) (hη2_step : η 2 ≤ (1 - βStar) * η 1)
    (hη_step : ∀ t, 3 ≤ t → t ≤ k + 1 → η t ≤ 2 * (1 - βStar) ^ 2 * η (t - 1)) :
    (∑ t ∈ Finset.Icc 1 k, η (t + 1) * (τ t * f (x t) + ⟪g (x t), x t - zStar⟫_ℝ -
        τ t * f (x (t - 1)) + h (z t) - h zStar)) +
      (η 2 / (2 * η 1)) * (‖z 1 - y 1‖ ^ 2 + ‖z 2 - z 1‖ ^ 2) ≤
      (1 / (2 * βStar)) * ‖y 1 - zStar‖ ^ 2 - (1 / (2 * βStar)) * ‖y (k + 1) - zStar‖ ^ 2 +
        ∑ t ∈ Finset.Icc 2 (k + 1), acfgmSmoothDelta f g η τ x y z t := by
  have hxmem : ∀ s ≤ k, x s ∈ X := x_mem_of_le hseq hX hτ1 hτ_nn
  suffices hgen : ∀ m, 1 ≤ m → m ≤ k →
      (∑ t ∈ Finset.Icc 1 m, η (t + 1) * (τ t * f (x t) + ⟪g (x t), x t - zStar⟫_ℝ -
          τ t * f (x (t - 1)) + h (z t) - h zStar)) +
        (η 2 / (2 * η 1)) * (‖z 1 - y 1‖ ^ 2 + ‖z 2 - z 1‖ ^ 2) ≤
        (1 / (2 * βStar)) * ‖y 1 - zStar‖ ^ 2 - (1 / (2 * βStar)) * ‖y (m + 1) - zStar‖ ^ 2 +
          ∑ t ∈ Finset.Icc 2 (m + 1), acfgmSmoothDelta f g η τ x y z t from hgen k hk le_rfl
  intro m hm hmk
  induction m, hm using Nat.le_induction with
  | base =>
    have h2 := acfgm_step_ineq_two hseq hh hβ_pos hβ1 (hβ_eq 2 le_rfl (by omega)) hτ1
      (hη_pos 1 le_rfl (by omega)) (hη_pos 2 (by omega) (by omega)).le hη2_step hzStar
    rw [show (2 * βStar)⁻¹ = 1 / (2 * βStar) from (one_div _).symm] at h2
    simp only [Finset.Icc_self, Finset.sum_singleton, hτ1, zero_mul, zero_add, sub_zero]
    rw [acfgmSmoothDelta_two f g η hτ1 x y z]; linarith
  | succ m hm ih =>
    have hih := ih (Nat.le_of_succ_le hmk)
    have hstep := acfgm_smooth_prop1_step (f := f) (g := g) (β := β) (η := η) (τ := τ)
      (x := x) (y := y) (z := z) hzStar hseq hh hg hβ_pos hβ_lt (t := m + 2) (by omega)
      (by simpa [Nat.add_sub_cancel] using hτ_nn (m + 1) (by omega) hmk)
      (hβ_eq (m + 2) (by omega) (by omega))
      (by simpa [Nat.add_sub_cancel] using hβ_eq (m + 1) (by omega) (by omega))
      (hη_pos (m + 2) (by omega) (by omega))
      (by simpa [Nat.add_sub_cancel] using hη_pos (m + 1) (by omega) (by omega))
      (by simpa [Nat.add_sub_cancel] using hη_step (m + 2) (by omega) (by omega))
      (hxmem (m + 2 - 2) (by omega)) (hxmem (m + 2 - 1) (by omega))
      (by simpa [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega,
        show m + 1 - 1 = m by omega] using hzero (m + 1) (by omega) hmk)
    rw [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega] at hstep
    rw [icc_succ_eq_insert (by omega), Finset.sum_insert (by simp),
      icc_succ_eq_insert (by omega), Finset.sum_insert (by simp), show m + 1 - 1 = m by omega,
      show m + 1 + 1 = m + 2 by omega]
    linarith

/-- Recursive energy inequality for smooth AC-FGM on a convex `L`-smooth objective `f`, relating
the weighted first-order composite sum over `1 ≤ t ≤ k` to the prox-center potential difference and
the residual sum `∑ t ∈ Finset.Icc 2 (k + 1), acfgmSmoothDelta f g η τ x y z t`. -/
theorem acfgm_smooth_prop1 {X : Set H} {h f : H → ℝ} {g : H → H} {β η τ : ℕ → ℝ}
    {x y z : ℕ → H} {zStar : H} {L βStar : ℝ} {k : ℕ}
    (hzStar : zStar ∈ X) (hk : 1 ≤ k) (hseq : IsACFGMSeq X h g β η τ x y z)
    (hX : Convex ℝ X) (hh : ConvexOn ℝ X h)
    (hf : ConvexOn ℝ Set.univ f) (hsmooth : TauCeti.HasLipschitzGrad L f g)
    (hβ_pos : 0 < βStar) (hβ_lt : βStar < 1) (hτ1 : τ 1 = 0)
    (hτ_nn : ∀ t, 2 ≤ t → t ≤ k → 0 ≤ τ t) (hβ1 : β 1 = 0)
    (hβ_eq : ∀ t, 2 ≤ t → t ≤ k + 1 → β t = βStar)
    (hη_pos : ∀ t, 1 ≤ t → t ≤ k + 1 → 0 < η t) (hη2_step : η 2 ≤ (1 - βStar) * η 1)
    (hη_step : ∀ t, 3 ≤ t → t ≤ k + 1 → η t ≤ 2 * (1 - βStar) ^ 2 * η (t - 1)) :
    (∑ t ∈ Finset.Icc 1 k, η (t + 1) * (τ t * f (x t) + ⟪g (x t), x t - zStar⟫_ℝ -
        τ t * f (x (t - 1)) + h (z t) - h zStar)) +
      (η 2 / (2 * η 1)) * (‖z 1 - y 1‖ ^ 2 + ‖z 2 - z 1‖ ^ 2) ≤
      (1 / (2 * βStar)) * ‖y 1 - zStar‖ ^ 2 - (1 / (2 * βStar)) * ‖y (k + 1) - zStar‖ ^ 2 +
        ∑ t ∈ Finset.Icc 2 (k + 1), acfgmSmoothDelta f g η τ x y z t :=
  acfgm_smooth_prop1_of_bregman hzStar hk hseq hX hh
    (isSubgradOn_of_convexOn_hasLipschitzGrad hf hsmooth)
    (fun t _ _ ↦
      (bregmanRes_eq_zero_iff_grad_eq_of_hasLipschitzGrad hf hsmooth (x t) (x (t - 1))).mp)
    hβ_pos hβ_lt hτ1 hτ_nn hβ1 hβ_eq hη_pos hη2_step hη_step

end SmoothProp1

/-! ### Theorem 1: Energy inequality, objective bounds, and iterate boundedness -/

section SmoothTheorem1

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma young_mul_le_sq_div {a b c : ℝ} (hc : 0 < c) :
    a * b ≤ a ^ 2 / (2 * c) + (c / 2) * b ^ 2 := by
  have hdiv : 0 ≤ (a - c * b) ^ 2 / (2 * c) := div_nonneg (sq_nonneg _) (by linarith)
  have hid : (a - c * b) ^ 2 / (2 * c) = a ^ 2 / (2 * c) + (c / 2) * b ^ 2 - a * b := by
    field_simp [hc.ne']; ring
  linarith

private lemma acfgmSmoothDelta_two_le {X : Set H} {h f : H → ℝ} {g : H → H} {β η τ : ℕ → ℝ}
    {x y z : ℕ → H} (hseq : IsACFGMSeq X h g β η τ x y z)
    (hτ1 : τ 1 = 0) (hβ1 : β 1 = 0) (hη2 : 0 < η 2)
    (hη2_lip : 4 * smoothLocalLip f g x 1 * η 2 ≤ 1) :
    acfgmSmoothDelta f g η τ x y z 2 ≤
      (5 * η 2 * smoothLocalLip f g x 1 / 4) * ‖z 1 - z 0‖ ^ 2 - (1 / 4) * ‖z 2 - y 1‖ ^ 2 := by
  rw [acfgmSmoothDelta_two f g η hτ1 x y z, hseq.y_one_of_beta_one_zero hβ1]
  set L₁ : ℝ := smoothLocalLip f g x 1
  have hL1_nn : 0 ≤ L₁ := by
    rw [show L₁ = smoothLocalLip f g x 1 from rfl, smoothLocalLip_one]; positivity
  have hgrad : ‖g (x 1) - g (x 0)‖ ≤ L₁ * ‖z 1 - z 0‖ := by
    rw [← hseq.x_one_of_tau_one_zero hτ1, ← hseq.x_zero]
    by_cases hne : x 1 = x 0
    · simp [hne]
    · exact norm_grad_sub_le_smoothLocalLip_one hne
  have htri : ‖z 1 - z 2‖ ≤ ‖z 1 - z 0‖ + ‖z 2 - z 0‖ := by
    rw [show z 1 - z 2 = (z 1 - z 0) + (z 0 - z 2) by abel]
    exact (norm_add_le _ _).trans_eq (by rw [norm_sub_rev (z 0) (z 2)])
  have hmul_tri : ⟪g (x 1) - g (x 0), z 1 - z 2⟫_ℝ ≤
      L₁ * ‖z 1 - z 0‖ * (‖z 1 - z 0‖ + ‖z 2 - z 0‖) :=
    (real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_right hgrad (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left htri (mul_nonneg hL1_nn (norm_nonneg _))))
  have hyoung : ‖z 1 - z 0‖ * ‖z 2 - z 0‖ ≤ (1 / 4) * ‖z 1 - z 0‖ ^ 2 + ‖z 2 - z 0‖ ^ 2 := by
    nlinarith [sq_nonneg (‖z 1 - z 0‖ / 2 - ‖z 2 - z 0‖)]
  have hmulη := mul_le_mul_of_nonneg_left (by
    linarith [hmul_tri, mul_le_mul_of_nonneg_left hyoung hL1_nn] :
    ⟪g (x 1) - g (x 0), z 1 - z 2⟫_ℝ ≤ (5 * L₁ / 4) * ‖z 1 - z 0‖ ^ 2 + L₁ * ‖z 2 - z 0‖ ^ 2)
    hη2.le
  linarith [mul_le_mul_of_nonneg_right (by linarith : η 2 * L₁ ≤ 1 / 4) (sq_nonneg ‖z 2 - z 0‖)]

private lemma acfgmSmoothDelta_ge_three_le {X : Set H} {h f : H → ℝ} {g : H → H}
    {β η τ : ℕ → ℝ} {x y z : ℕ → H} {βStar : ℝ} {t : ℕ}
    (ht : 3 ≤ t) (hseq : IsACFGMSeq X h g β η τ x y z) (hg : IsSubgradOn f g X)
    (hβ_pos : 0 < βStar) (hβ_lt : βStar < 1) (hβp : β (t - 1) = βStar)
    (hηt : 0 < η t) (hη_lip : 4 * smoothLocalLip f g x (t - 1) * η t ≤ τ (t - 1))
    (hxp : x (t - 2) ∈ X) (hxc : x (t - 1) ∈ X)
    (hzero : f (x (t - 2)) - f (x (t - 1)) - ⟪g (x (t - 1)), x (t - 2) - x (t - 1)⟫_ℝ = 0 →
      g (x (t - 1)) = g (x (t - 2))) :
    acfgmSmoothDelta f g η τ x y z t ≤
      (1 / 4) * ‖z (t - 1) - y (t - 2)‖ ^ 2 - (1 / 4) * ‖z t - y (t - 1)‖ ^ 2 := by
  set Lprev : ℝ := smoothLocalLip f g x (t - 1)
  have hsub2 : t - 1 - 1 = t - 2 := by omega
  have hL_nn : 0 ≤ Lprev := smoothLocalLip_nonneg hg hxc (by simpa [hsub2] using hxp)
  rcases hL_nn.eq_or_lt with hL0 | hLpos
  · have hgeq : g (x (t - 1)) = g (x (t - 2)) := by
      have hL := hL0.symm
      rw [show Lprev = smoothLocalLip f g x (t - 1) from rfl,
        smoothLocalLip_of_two_le f g x (by omega), hsub2] at hL
      split_ifs at hL with hr
      · exact hzero hr
      · have hpos : 0 < 2 * (f (x (t - 2)) - f (x (t - 1)) -
            ⟪g (x (t - 1)), x (t - 2) - x (t - 1)⟫_ℝ) :=
          mul_pos zero_lt_two (lt_of_le_of_ne (hg.bregmanRes_nonneg hxc hxp) (Ne.symm hr))
        rcases div_eq_zero_iff.mp hL with hnum | hden
        · exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnum))
        · exact absurd hden hpos.ne'
    rw [acfgmSmoothDelta_def, hgeq, sub_self, inner_zero_left, mul_zero, norm_zero,
      zero_pow two_ne_zero, mul_zero, zero_div, sub_zero, zero_sub]
    linarith [sq_nonneg ‖z (t - 1) - y (t - 2)‖, sq_nonneg ‖z t - y (t - 1)‖]
  · have hτp : 0 < τ (t - 1) := by
      have : 0 < 4 * Lprev * η t := by positivity
      linarith
    have hyoung := young_mul_le_sq_div (a := ‖g (x (t - 1)) - g (x (t - 2))‖)
      (b := ‖z (t - 1) - z t‖) (div_pos hLpos hτp)
    rw [show ‖g (x (t - 1)) - g (x (t - 2))‖ ^ 2 / (2 * (Lprev / τ (t - 1))) =
        (τ (t - 1) * ‖g (x (t - 1)) - g (x (t - 2))‖ ^ 2) / (2 * Lprev) by
      field_simp [hLpos.ne', hτp.ne'], show Lprev / τ (t - 1) / 2 = Lprev / (2 * τ (t - 1)) by ring]
      at hyoung
    have hcs := real_inner_le_norm (g (x (t - 1)) - g (x (t - 2))) (z (t - 1) - z t)
    have hmulη := mul_le_mul_of_nonneg_left (by linarith [hcs, hyoung] :
      ⟪g (x (t - 1)) - g (x (t - 2)), z (t - 1) - z t⟫_ℝ -
        (τ (t - 1) * ‖g (x (t - 1)) - g (x (t - 2))‖ ^ 2) / (2 * Lprev) ≤
      (Lprev / (2 * τ (t - 1))) * ‖z (t - 1) - z t‖ ^ 2) hηt.le
    have hnorm_sq : ‖z (t - 1) - z t‖ ^ 2 ≤
        2 * (1 - βStar) ^ 2 * ‖z (t - 1) - y (t - 2)‖ ^ 2 + 2 * ‖z t - y (t - 1)‖ ^ 2 := by
      have hy := hseq.y_step (by omega : 1 ≤ t - 1); rw [hsub2, hβp] at hy
      have hzy : z (t - 1) - y (t - 1) = (1 - βStar) • (z (t - 1) - y (t - 2)) := by
        rw [hy, smul_sub, sub_smul, sub_smul]; simp only [one_smul]; abel
      rw [show z (t - 1) - z t = (1 - βStar) • (z (t - 1) - y (t - 2)) + (y (t - 1) - z t) by
        rw [← hzy]; abel]
      have htri := norm_add_le ((1 - βStar) • (z (t - 1) - y (t - 2))) (y (t - 1) - z t)
      rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hβ_lt.le),
        norm_sub_rev (y (t - 1)) (z t)] at htri
      nlinarith [pow_le_pow_left₀ (norm_nonneg _) htri 2,
        sq_nonneg ((1 - βStar) * ‖z (t - 1) - y (t - 2)‖ - ‖z t - y (t - 1)‖)]
    have hcoef_le : η t * Lprev / τ (t - 1) ≤ 1 / 4 := (div_le_iff₀ hτp).mpr (by linarith)
    have hcoef1 : η t * Lprev * (1 - βStar) ^ 2 / τ (t - 1) ≤ 1 / 4 := by
      rw [show η t * Lprev * (1 - βStar) ^ 2 / τ (t - 1) =
        (η t * Lprev / τ (t - 1)) * (1 - βStar) ^ 2 by ring]
      nlinarith [mul_nonneg (div_nonneg (mul_nonneg hηt.le hL_nn) hτp.le) (sq_nonneg (1 - βStar)),
        show (1 - βStar) ^ 2 ≤ 1 by nlinarith]
    have hcomb := mul_le_mul_of_nonneg_left hnorm_sq
      (by positivity : 0 ≤ η t * (Lprev / (2 * τ (t - 1))))
    have heq1 : η t * (Lprev / (2 * τ (t - 1))) *
          (2 * (1 - βStar) ^ 2 * ‖z (t - 1) - y (t - 2)‖ ^ 2 + 2 * ‖z t - y (t - 1)‖ ^ 2) =
        (η t * Lprev * (1 - βStar) ^ 2 / τ (t - 1)) * ‖z (t - 1) - y (t - 2)‖ ^ 2 +
          (η t * Lprev / τ (t - 1)) * ‖z t - y (t - 1)‖ ^ 2 := by field_simp [hτp.ne']
    have hle1 := mul_le_mul_of_nonneg_right hcoef1 (sq_nonneg ‖z (t - 1) - y (t - 2)‖)
    have hle2 := mul_le_mul_of_nonneg_right hcoef_le (sq_nonneg ‖z t - y (t - 1)‖)
    rw [acfgmSmoothDelta_def]
    change η t * ⟪g (x (t - 1)) - g (x (t - 2)), z (t - 1) - z t⟫_ℝ -
        η t * τ (t - 1) * ‖g (x (t - 1)) - g (x (t - 2))‖ ^ 2 / (2 * Lprev) -
        ‖z t - y (t - 1)‖ ^ 2 / 2 ≤ _
    linarith [show η t * ⟪g (x (t - 1)) - g (x (t - 2)), z (t - 1) - z t⟫_ℝ -
        η t * τ (t - 1) * ‖g (x (t - 1)) - g (x (t - 2))‖ ^ 2 / (2 * Lprev) =
      η t * (⟪g (x (t - 1)) - g (x (t - 2)), z (t - 1) - z t⟫_ℝ -
        (τ (t - 1) * ‖g (x (t - 1)) - g (x (t - 2))‖ ^ 2) / (2 * Lprev)) by ring]

private lemma acfgm_smooth_delta_sum_le {X : Set H} {h f : H → ℝ} {g : H → H}
    {β η τ : ℕ → ℝ} {x y z : ℕ → H} {βStar : ℝ} {k : ℕ}
    (hk : 1 ≤ k) (hseq : IsACFGMSeq X h g β η τ x y z) (hX : Convex ℝ X)
    (hg : IsSubgradOn f g X)
    (hzero : ∀ t, 2 ≤ t → t ≤ k →
      f (x (t - 1)) - f (x t) - ⟪g (x t), x (t - 1) - x t⟫_ℝ = 0 → g (x t) = g (x (t - 1)))
    (hβ_pos : 0 < βStar) (hβ_lt : βStar < 1) (hτ1 : τ 1 = 0)
    (hτ_nn : ∀ t, 2 ≤ t → t ≤ k → 0 ≤ τ t) (hβ1 : β 1 = 0)
    (hβ_eq : ∀ t, 2 ≤ t → t ≤ k + 1 → β t = βStar)
    (hη_pos : ∀ t, 1 ≤ t → t ≤ k + 1 → 0 < η t)
    (hη2_lip : 4 * smoothLocalLip f g x 1 * η 2 ≤ 1)
    (hη_lip : ∀ t, 3 ≤ t → t ≤ k + 1 → 4 * smoothLocalLip f g x (t - 1) * η t ≤ τ (t - 1)) :
    ∑ t ∈ Finset.Icc 2 (k + 1), acfgmSmoothDelta f g η τ x y z t ≤
      (5 * η 2 * smoothLocalLip f g x 1 / 4) * ‖z 1 - z 0‖ ^ 2 - ‖z (k + 1) - y k‖ ^ 2 / 4 := by
  have hxmem : ∀ s ≤ k, x s ∈ X := x_mem_of_le hseq hX hτ1 hτ_nn
  suffices hgen : ∀ m, 1 ≤ m → m ≤ k →
      ∑ t ∈ Finset.Icc 2 (m + 1), acfgmSmoothDelta f g η τ x y z t ≤
        (5 * η 2 * smoothLocalLip f g x 1 / 4) * ‖z 1 - z 0‖ ^ 2 - ‖z (m + 1) - y m‖ ^ 2 / 4 from
    hgen k hk le_rfl
  intro m hm hmk
  induction m, hm using Nat.le_induction with
  | base =>
    have h2 := acfgmSmoothDelta_two_le (f := f) (g := g) hseq hτ1 hβ1
      (hη_pos 2 (by omega) (by omega)) hη2_lip
    simp only [Finset.Icc_self, Finset.sum_singleton]; linarith
  | succ m hm ih =>
    have hih := ih (Nat.le_of_succ_le hmk)
    have hstep := acfgmSmoothDelta_ge_three_le (f := f) (g := g) (β := β) (η := η) (τ := τ)
      (x := x) (y := y) (z := z) (βStar := βStar) (t := m + 2) (by omega) hseq hg hβ_pos hβ_lt
      (by simpa [Nat.add_sub_cancel] using hβ_eq (m + 1) (by omega) (by omega))
      (hη_pos (m + 2) (by omega) (by omega)) (hη_lip (m + 2) (by omega) (by omega))
      (hxmem (m + 2 - 2) (by omega)) (hxmem (m + 2 - 1) (by omega))
      (by simpa [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega,
        show m + 1 - 1 = m by omega] using hzero (m + 1) (by omega) hmk)
    rw [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega] at hstep
    rw [icc_succ_eq_insert (by omega), Finset.sum_insert (by simp),
      show m + 1 + 1 = m + 2 by omega]
    linarith

private lemma acfgm_energy_telescope_sum (η τ : ℕ → ℝ) (a : ℕ → ℝ) (hτ1 : τ 1 = 0)
    {k : ℕ} (hk : 1 ≤ k) :
    ∑ t ∈ Finset.Icc 1 k, (η (t + 1) * (τ t + 1) * a t - η (t + 1) * τ t * a (t - 1)) =
      (∑ t ∈ Finset.Icc 1 (k - 1), ((τ t + 1) * η (t + 1) - τ (t + 1) * η (t + 2)) * a t) +
        (τ k + 1) * η (k + 1) * a k := by
  induction k, hk using Nat.le_induction with
  | base => simp [hτ1]
  | succ m hm ih =>
    have hm1 : Finset.Icc 1 m = insert m (Finset.Icc 1 (m - 1)) := by
      simpa [Nat.sub_add_cancel hm] using icc_succ_eq_insert (a := 1) (b := m - 1) (by omega)
    rw [icc_succ_eq_insert (by omega), Finset.sum_insert (by simp), ih,
      show m + 1 - 1 = m by omega, hm1, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega),
      show m + 1 + 1 = m + 2 by omega]
    ring

private theorem acfgm_smooth_energy_ineq_of_bregman {X : Set H} {h f : H → ℝ} {g : H → H}
    {β η τ : ℕ → ℝ} {x y z : ℕ → H} {xStar : H} {βStar : ℝ} {k : ℕ}
    (hxStar : xStar ∈ X) (hk : 1 ≤ k) (hseq : IsACFGMSeq X h g β η τ x y z)
    (hX : Convex ℝ X) (hh : ConvexOn ℝ X h) (hg : IsSubgradOn f g X)
    (hzero : ∀ t, 2 ≤ t → t ≤ k →
      f (x (t - 1)) - f (x t) - ⟪g (x t), x (t - 1) - x t⟫_ℝ = 0 → g (x t) = g (x (t - 1)))
    (hβ_pos : 0 < βStar) (hβ_lt : βStar < 1) (hτ1 : τ 1 = 0)
    (hτ_nn : ∀ t, 2 ≤ t → t ≤ k → 0 ≤ τ t) (hβ1 : β 1 = 0)
    (hβ_eq : ∀ t, 2 ≤ t → t ≤ k + 1 → β t = βStar)
    (hη_pos : ∀ t, 1 ≤ t → t ≤ k + 1 → 0 < η t) (hη2_step : η 2 ≤ (1 - βStar) * η 1)
    (hη2_lip : 4 * smoothLocalLip f g x 1 * η 2 ≤ 1)
    (hη_step : ∀ t, 3 ≤ t → t ≤ k + 1 → η t ≤ 2 * (1 - βStar) ^ 2 * η (t - 1))
    (hη_lip : ∀ t, 3 ≤ t → t ≤ k + 1 → 4 * smoothLocalLip f g x (t - 1) * η t ≤ τ (t - 1)) :
    (∑ t ∈ Finset.Icc 1 (k - 1), ((τ t + 1) * η (t + 1) - τ (t + 1) * η (t + 2)) *
        (acfgmCompositeObj f h (x t) - acfgmCompositeObj f h xStar)) +
      (τ k + 1) * η (k + 1) * (acfgmCompositeObj f h (x k) - acfgmCompositeObj f h xStar) ≤
      (1 / (2 * βStar)) * ‖z 0 - xStar‖ ^ 2 +
        (5 * η 2 * smoothLocalLip f g x 1 / 4 - η 2 / (2 * η 1)) * ‖z 1 - z 0‖ ^ 2 -
        (1 / (2 * βStar)) * ‖y (k + 1) - xStar‖ ^ 2 - ‖z (k + 1) - y k‖ ^ 2 / 4 := by
  have hxmem : ∀ s ≤ k, x s ∈ X := x_mem_of_le hseq hX hτ1 hτ_nn
  have hprop := acfgm_smooth_prop1_of_bregman hxStar hk hseq hX hh hg hzero hβ_pos hβ_lt hτ1 hτ_nn
    hβ1 hβ_eq hη_pos hη2_step hη_step
  have hdelta := acfgm_smooth_delta_sum_le hk hseq hX hg hzero hβ_pos hβ_lt hτ1 hτ_nn hβ1 hβ_eq
    hη_pos hη2_lip hη_lip
  have hsum_le : ∑ t ∈ Finset.Icc 1 k, (η (t + 1) * (τ t + 1) *
        (acfgmCompositeObj f h (x t) - acfgmCompositeObj f h xStar) -
        η (t + 1) * τ t * (acfgmCompositeObj f h (x (t - 1)) - acfgmCompositeObj f h xStar)) ≤
      ∑ t ∈ Finset.Icc 1 k, η (t + 1) * (τ t * f (x t) + ⟪g (x t), x t - xStar⟫_ℝ -
        τ t * f (x (t - 1)) + h (z t) - h xStar) :=
    Finset.sum_le_sum fun t ht ↦ by
      obtain ⟨ht1, htk⟩ := Finset.mem_Icc.mp ht
      have hη_nn : 0 ≤ η (t + 1) := (hη_pos (t + 1) (by omega) (by omega)).le
      have hτt : 0 ≤ τ t := tau_nonneg_of_le hτ1 hτ_nn ht1 htk
      have hsub := hg.apply_le (hxmem t htk) hxStar
      rw [show xStar - x t = -(x t - xStar) by abel, inner_neg_right] at hsub
      have hh_step := acfgm_convex_h_step hseq hh ht1 hτt hη_nn (hxmem (t - 1) (by omega)) xStar
      have hf_step := mul_le_mul_of_nonneg_left
        (by linarith : f (x t) - f xStar ≤ ⟪g (x t), x t - xStar⟫_ℝ) hη_nn
      simp only [acfgmCompositeObj_apply]; linarith
  rw [acfgm_energy_telescope_sum η τ
    (fun s ↦ acfgmCompositeObj f h (x s) - acfgmCompositeObj f h xStar) hτ1 hk] at hsum_le
  have hnn_z2 : 0 ≤ (η 2 / (2 * η 1)) * ‖z 2 - z 1‖ ^ 2 :=
    mul_nonneg (div_nonneg (hη_pos 2 (by omega) (by omega)).le
      (by linarith [hη_pos 1 le_rfl (by omega)])) (sq_nonneg _)
  rw [hseq.y_one_of_beta_one_zero hβ1] at hprop; linarith

private theorem acfgm_smooth_bracket_nonneg_of_bregman {X : Set H} {h f : H → ℝ} {g : H → H}
    {β η τ : ℕ → ℝ} {x y z : ℕ → H} {xStar : H} {βStar : ℝ}
    (hxStar : xStar ∈ X) (hmin : IsMinOn (acfgmCompositeObj f h) X xStar)
    (hseq : IsACFGMSeq X h g β η τ x y z) (hX : Convex ℝ X) (hh : ConvexOn ℝ X h)
    (hg : IsSubgradOn f g X) (hβ_pos : 0 < βStar) (hβ_lt : βStar < 1)
    (hτ1 : τ 1 = 0) (hβ1 : β 1 = 0) (hβ2 : β 2 = βStar)
    (hη1 : 0 < η 1) (hη2 : 0 < η 2) (hη2_step : η 2 ≤ (1 - βStar) * η 1)
    (hη2_lip : 4 * smoothLocalLip f g x 1 * η 2 ≤ 1) :
    0 ≤ (1 / (2 * βStar)) * ‖z 0 - xStar‖ ^ 2 +
      (5 * η 2 * smoothLocalLip f g x 1 / 4 - η 2 / (2 * η 1)) * ‖z 1 - z 0‖ ^ 2 := by
  have henergy := acfgm_smooth_energy_ineq_of_bregman (k := 1) hxStar le_rfl hseq hX hh hg
    (fun _ ht1 ht2 ↦ by omega) hβ_pos hβ_lt hτ1 (fun _ ht1 ht2 ↦ by omega) hβ1
    (fun t ht1 ht2 ↦ (by omega : t = 2) ▸ hβ2)
    (fun t ht1 ht2 ↦ by rcases (by omega : t = 1 ∨ t = 2) with rfl | rfl <;> assumption)
    hη2_step hη2_lip (fun _ ht1 ht2 ↦ by omega) (fun _ ht1 ht2 ↦ by omega)
  have hx1_mem : x 1 ∈ X := by rw [hseq.x_one_of_tau_one_zero hτ1]; exact hseq.z_mem le_rfl
  have hnn_lhs : 0 ≤ (τ 1 + 1) * η 2 *
      (acfgmCompositeObj f h (x 1) - acfgmCompositeObj f h xStar) :=
    mul_nonneg (by rw [hτ1]; linarith) (sub_nonneg.mpr (hmin hx1_mem))
  simp only [Nat.sub_self, show Finset.Icc 1 0 = ∅ by decide, Finset.sum_empty, zero_add] at henergy
  linarith [show 0 ≤ (1 / (2 * βStar)) * ‖y 2 - xStar‖ ^ 2 by positivity,
    show 0 ≤ ‖z 2 - y 1‖ ^ 2 / 4 by positivity]

private theorem acfgm_smooth_last_iterate_le_of_bregman {X : Set H} {h f : H → ℝ} {g : H → H}
    {β η τ : ℕ → ℝ} {x y z : ℕ → H} {xStar : H} {βStar : ℝ} {k : ℕ}
    (hxStar : xStar ∈ X) (hmin : IsMinOn (acfgmCompositeObj f h) X xStar)
    (hk : 1 ≤ k) (hseq : IsACFGMSeq X h g β η τ x y z)
    (hX : Convex ℝ X) (hh : ConvexOn ℝ X h) (hg : IsSubgradOn f g X)
    (hzero : ∀ t, 2 ≤ t → t ≤ k →
      f (x (t - 1)) - f (x t) - ⟪g (x t), x (t - 1) - x t⟫_ℝ = 0 → g (x t) = g (x (t - 1)))
    (hβ_pos : 0 < βStar) (hβ_lt : βStar < 1) (hτ1 : τ 1 = 0)
    (hτ_nn : ∀ t, 2 ≤ t → t ≤ k → 0 ≤ τ t) (hβ1 : β 1 = 0)
    (hβ_eq : ∀ t, 2 ≤ t → t ≤ k + 1 → β t = βStar)
    (hη_pos : ∀ t, 1 ≤ t → t ≤ k + 1 → 0 < η t) (hη2_step : η 2 ≤ (1 - βStar) * η 1)
    (hη2_lip : 4 * smoothLocalLip f g x 1 * η 2 ≤ 1)
    (hη_step : ∀ t, 3 ≤ t → t ≤ k + 1 → η t ≤ 2 * (1 - βStar) ^ 2 * η (t - 1))
    (hη_lip : ∀ t, 3 ≤ t → t ≤ k + 1 → 4 * smoothLocalLip f g x (t - 1) * η t ≤ τ (t - 1))
    (hτ_step : ∀ t, 3 ≤ t → t ≤ k + 1 → τ (t - 1) * η t ≤ (τ (t - 2) + 1) * η (t - 1)) :
    acfgmCompositeObj f h (x k) - acfgmCompositeObj f h xStar ≤
      ((τ k + 1) * η (k + 1))⁻¹ *
        ((1 / (2 * βStar)) * ‖z 0 - xStar‖ ^ 2 +
          (5 * η 2 * smoothLocalLip f g x 1 / 4 - η 2 / (2 * η 1)) * ‖z 1 - z 0‖ ^ 2) := by
  have hxmem : ∀ s ≤ k, x s ∈ X := x_mem_of_le hseq hX hτ1 hτ_nn
  have henergy := acfgm_smooth_energy_ineq_of_bregman hxStar hk hseq hX hh hg hzero hβ_pos hβ_lt
    hτ1 hτ_nn hβ1 hβ_eq hη_pos hη2_step hη2_lip hη_step hη_lip
  have hsum_nn : 0 ≤ ∑ t ∈ Finset.Icc 1 (k - 1),
      ((τ t + 1) * η (t + 1) - τ (t + 1) * η (t + 2)) *
        (acfgmCompositeObj f h (x t) - acfgmCompositeObj f h xStar) :=
    Finset.sum_nonneg fun t ht ↦ by
      obtain ⟨ht1, htk⟩ := Finset.mem_Icc.mp ht
      have hst := hτ_step (t + 2) (by omega) (by omega)
      rw [show t + 2 - 1 = t + 1 by omega, show t + 2 - 2 = t by omega] at hst
      exact mul_nonneg (by linarith) (sub_nonneg.mpr (hmin (hxmem t (by omega))))
  have hτk : 0 ≤ τ k := tau_nonneg_of_le hτ1 hτ_nn hk le_rfl
  have hden_pos : 0 < (τ k + 1) * η (k + 1) :=
    mul_pos (by linarith) (hη_pos (k + 1) (by omega) le_rfl)
  have hmul : (τ k + 1) * η (k + 1) *
      (acfgmCompositeObj f h (x k) - acfgmCompositeObj f h xStar) ≤
      (1 / (2 * βStar)) * ‖z 0 - xStar‖ ^ 2 +
        (5 * η 2 * smoothLocalLip f g x 1 / 4 - η 2 / (2 * η 1)) * ‖z 1 - z 0‖ ^ 2 := by
    linarith [show 0 ≤ (1 / (2 * βStar)) * ‖y (k + 1) - xStar‖ ^ 2 by positivity,
      show 0 ≤ ‖z (k + 1) - y k‖ ^ 2 / 4 by positivity]
  rw [← inv_mul_cancel_left₀ hden_pos.ne'
    (acfgmCompositeObj f h (x k) - acfgmCompositeObj f h xStar)]
  exact mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hden_pos.le)

private theorem acfgm_smooth_avg_iterate_le_of_bregman {X : Set H} {h f : H → ℝ} {g : H → H}
    {β η τ : ℕ → ℝ} {x y z : ℕ → H} {xStar : H} {βStar : ℝ} {k : ℕ}
    (hxStar : xStar ∈ X) (hk : 1 ≤ k) (hseq : IsACFGMSeq X h g β η τ x y z)
    (hX : Convex ℝ X) (hh : ConvexOn ℝ X h) (hg : IsSubgradOn f g X)
    (hzero : ∀ t, 2 ≤ t → t ≤ k →
      f (x (t - 1)) - f (x t) - ⟪g (x t), x (t - 1) - x t⟫_ℝ = 0 → g (x t) = g (x (t - 1)))
    (hβ_pos : 0 < βStar) (hβ_lt : βStar < 1) (hτ1 : τ 1 = 0)
    (hτ_nn : ∀ t, 2 ≤ t → t ≤ k → 0 ≤ τ t) (hβ1 : β 1 = 0)
    (hβ_eq : ∀ t, 2 ≤ t → t ≤ k + 1 → β t = βStar)
    (hη_pos : ∀ t, 1 ≤ t → t ≤ k + 1 → 0 < η t) (hη2_step : η 2 ≤ (1 - βStar) * η 1)
    (hη2_lip : 4 * smoothLocalLip f g x 1 * η 2 ≤ 1)
    (hη_step : ∀ t, 3 ≤ t → t ≤ k + 1 → η t ≤ 2 * (1 - βStar) ^ 2 * η (t - 1))
    (hη_lip : ∀ t, 3 ≤ t → t ≤ k + 1 → 4 * smoothLocalLip f g x (t - 1) * η t ≤ τ (t - 1))
    (hτ_step : ∀ t, 3 ≤ t → t ≤ k + 1 → τ (t - 1) * η t ≤ (τ (t - 2) + 1) * η (t - 1)) :
    acfgmCompositeObj f h (acfgmAvgIterate η τ x k) - acfgmCompositeObj f h xStar ≤
      (∑ t ∈ Finset.Icc 2 (k + 1), η t)⁻¹ *
        ((1 / (2 * βStar)) * ‖z 0 - xStar‖ ^ 2 +
          (5 * η 2 * smoothLocalLip f g x 1 / 4 - η 2 / (2 * η 1)) * ‖z 1 - z 0‖ ^ 2) := by
  have hxmem : ∀ s ≤ k, x s ∈ X := x_mem_of_le hseq hX hτ1 hτ_nn
  set S : ℝ := ∑ t ∈ Finset.Icc 2 (k + 1), η t
  have hS_pos : 0 < S := Finset.sum_pos
    (fun t ht ↦ hη_pos t (by have := (Finset.mem_Icc.mp ht).1; omega) (Finset.mem_Icc.mp ht).2)
    ⟨2, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  have hw_mid : ∀ t ∈ Finset.Icc 1 (k - 1),
      0 ≤ (τ t + 1) * η (t + 1) - τ (t + 1) * η (t + 2) := fun t ht ↦ by
    obtain ⟨ht1, htk⟩ := Finset.mem_Icc.mp ht
    have hst := hτ_step (t + 2) (by omega) (by omega)
    rw [show t + 2 - 1 = t + 1 by omega, show t + 2 - 2 = t by omega] at hst; linarith
  have hτk : 0 ≤ τ k := tau_nonneg_of_le hτ1 hτ_nn hk le_rfl
  have hj := acfgmAvgIterate_jensen (convexOn_acfgmCompositeObj (hg.convexOn hX) hh) hτ1 hk
    (fun t ht ↦ hxmem t (Finset.mem_Icc.mp ht).2) hw_mid
    (mul_nonneg (by linarith) (hη_pos (k + 1) (by omega) le_rfl).le) hS_pos
  have hshift :
      (∑ t ∈ Finset.Icc 1 (k - 1), ((τ t + 1) * η (t + 1) - τ (t + 1) * η (t + 2)) *
          acfgmCompositeObj f h (x t)) +
        (τ k + 1) * η (k + 1) * acfgmCompositeObj f h (x k) - S * acfgmCompositeObj f h xStar =
      (∑ t ∈ Finset.Icc 1 (k - 1), ((τ t + 1) * η (t + 1) - τ (t + 1) * η (t + 2)) *
          (acfgmCompositeObj f h (x t) - acfgmCompositeObj f h xStar)) +
        (τ k + 1) * η (k + 1) * (acfgmCompositeObj f h (x k) - acfgmCompositeObj f h xStar) := by
    have hmul_sum :
        ∑ t ∈ Finset.Icc 1 (k - 1), ((τ t + 1) * η (t + 1) - τ (t + 1) * η (t + 2)) *
            (acfgmCompositeObj f h (x t) - acfgmCompositeObj f h xStar) =
        (∑ t ∈ Finset.Icc 1 (k - 1), ((τ t + 1) * η (t + 1) - τ (t + 1) * η (t + 2)) *
            acfgmCompositeObj f h (x t)) -
          (∑ t ∈ Finset.Icc 1 (k - 1), ((τ t + 1) * η (t + 1) - τ (t + 1) * η (t + 2))) *
            acfgmCompositeObj f h xStar := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hmul_sum, show S = ∑ t ∈ Finset.Icc 2 (k + 1), η t from rfl,
      ← acfgmAvgWeight_sum (η := η) hτ1 hk]; ring
  have henergy := acfgm_smooth_energy_ineq_of_bregman hxStar hk hseq hX hh hg hzero hβ_pos hβ_lt
    hτ1 hτ_nn hβ1 hβ_eq hη_pos hη2_step hη2_lip hη_step hη_lip
  have hle_num :
      (∑ t ∈ Finset.Icc 1 (k - 1), ((τ t + 1) * η (t + 1) - τ (t + 1) * η (t + 2)) *
          (acfgmCompositeObj f h (x t) - acfgmCompositeObj f h xStar)) +
        (τ k + 1) * η (k + 1) * (acfgmCompositeObj f h (x k) - acfgmCompositeObj f h xStar) ≤
      (1 / (2 * βStar)) * ‖z 0 - xStar‖ ^ 2 +
        (5 * η 2 * smoothLocalLip f g x 1 / 4 - η 2 / (2 * η 1)) * ‖z 1 - z 0‖ ^ 2 := by
    linarith [show 0 ≤ (1 / (2 * βStar)) * ‖y (k + 1) - xStar‖ ^ 2 by positivity,
      show 0 ≤ ‖z (k + 1) - y k‖ ^ 2 / 4 by positivity]
  have hj_sub : acfgmCompositeObj f h (acfgmAvgIterate η τ x k) - acfgmCompositeObj f h xStar ≤
      S⁻¹ * ((∑ t ∈ Finset.Icc 1 (k - 1), ((τ t + 1) * η (t + 1) - τ (t + 1) * η (t + 2)) *
          (acfgmCompositeObj f h (x t) - acfgmCompositeObj f h xStar)) +
        (τ k + 1) * η (k + 1) * (acfgmCompositeObj f h (x k) - acfgmCompositeObj f h xStar)) := by
    rw [← hshift, mul_sub, inv_mul_cancel_left₀ hS_pos.ne']; linarith [hj]
  exact hj_sub.trans (mul_le_mul_of_nonneg_left hle_num (inv_nonneg.mpr hS_pos.le))

private theorem acfgm_smooth_norm_z_sq_le_of_bregman {X : Set H} {h f : H → ℝ} {g : H → H}
    {β η τ : ℕ → ℝ} {x y z : ℕ → H} {xStar : H} {βStar : ℝ} {k : ℕ}
    (hxStar : xStar ∈ X) (hmin : IsMinOn (acfgmCompositeObj f h) X xStar)
    (hk : 1 ≤ k) (hseq : IsACFGMSeq X h g β η τ x y z)
    (hX : Convex ℝ X) (hh : ConvexOn ℝ X h) (hg : IsSubgradOn f g X)
    (hzero : ∀ t, 2 ≤ t → t ≤ k →
      f (x (t - 1)) - f (x t) - ⟪g (x t), x (t - 1) - x t⟫_ℝ = 0 → g (x t) = g (x (t - 1)))
    (hβ_pos : 0 < βStar) (hβ_lt : βStar < 1) (hτ1 : τ 1 = 0)
    (hτ_nn : ∀ t, 2 ≤ t → t ≤ k → 0 ≤ τ t) (hβ1 : β 1 = 0)
    (hβ_eq : ∀ t, 2 ≤ t → t ≤ k + 1 → β t = βStar)
    (hη_pos : ∀ t, 1 ≤ t → t ≤ k + 1 → 0 < η t) (hη2_step : η 2 ≤ (1 - βStar) * η 1)
    (hη2_lip : 4 * smoothLocalLip f g x 1 * η 2 ≤ 1)
    (hη_step : ∀ t, 3 ≤ t → t ≤ k + 1 → η t ≤ 2 * (1 - βStar) ^ 2 * η (t - 1))
    (hη_lip : ∀ t, 3 ≤ t → t ≤ k + 1 → 4 * smoothLocalLip f g x (t - 1) * η t ≤ τ (t - 1))
    (hτ_step : ∀ t, 3 ≤ t → t ≤ k + 1 → τ (t - 1) * η t ≤ (τ (t - 2) + 1) * η (t - 1)) :
    ‖z (k + 1) - xStar‖ ^ 2 ≤
      (min (1 / (4 * (1 - βStar))) (1 / 2))⁻¹ *
        ((1 / (2 * βStar)) * ‖z 0 - xStar‖ ^ 2 +
          (5 * η 2 * smoothLocalLip f g x 1 / 4 - η 2 / (2 * η 1)) * ‖z 1 - z 0‖ ^ 2) := by
  have hxmem : ∀ s ≤ k, x s ∈ X := x_mem_of_le hseq hX hτ1 hτ_nn
  have henergy := acfgm_smooth_energy_ineq_of_bregman hxStar hk hseq hX hh hg hzero hβ_pos hβ_lt
    hτ1 hτ_nn hβ1 hβ_eq hη_pos hη2_step hη2_lip hη_step hη_lip
  have hsum_nn : 0 ≤ ∑ t ∈ Finset.Icc 1 (k - 1),
      ((τ t + 1) * η (t + 1) - τ (t + 1) * η (t + 2)) *
        (acfgmCompositeObj f h (x t) - acfgmCompositeObj f h xStar) :=
    Finset.sum_nonneg fun t ht ↦ by
      obtain ⟨ht1, htk⟩ := Finset.mem_Icc.mp ht
      have hst := hτ_step (t + 2) (by omega) (by omega)
      rw [show t + 2 - 1 = t + 1 by omega, show t + 2 - 2 = t by omega] at hst
      exact mul_nonneg (by linarith) (sub_nonneg.mpr (hmin (hxmem t (by omega))))
  have hτk : 0 ≤ τ k := tau_nonneg_of_le hτ1 hτ_nn hk le_rfl
  have hlast_nn : 0 ≤ (τ k + 1) * η (k + 1) *
      (acfgmCompositeObj f h (x k) - acfgmCompositeObj f h xStar) :=
    mul_nonneg (mul_nonneg (by linarith) (hη_pos (k + 1) (by omega) le_rfl).le)
      (sub_nonneg.mpr (hmin (hxmem k le_rfl)))
  have h1mβ : 0 < 1 - βStar := sub_pos.mpr hβ_lt
  set c : ℝ := min (1 / (4 * (1 - βStar))) (1 / 2)
  have hc_pos : 0 < c := lt_min (by positivity) (by norm_num)
  have hc_le1 : c * (1 / βStar) ≤ 1 / (2 * βStar) := by
    have := mul_le_mul_of_nonneg_right (min_le_right _ _ : c ≤ 1 / 2)
      (by positivity : 0 ≤ 1 / βStar)
    linarith [show (1 / 2 : ℝ) * (1 / βStar) = 1 / (2 * βStar) by ring]
  have hc_le2 : c * (1 - βStar) ≤ 1 / 4 := by
    have := mul_le_mul_of_nonneg_right (min_le_left _ _ : c ≤ 1 / (4 * (1 - βStar))) h1mβ.le
    linarith [show (1 / (4 * (1 - βStar))) * (1 - βStar) = 1 / 4 by field_simp [h1mβ.ne']]
  have hy_step : y (k + 1) = (1 - βStar) • y k + βStar • z (k + 1) := by
    have hy := hseq.y_step (t := k + 1) (by omega)
    rwa [Nat.add_sub_cancel, hβ_eq (k + 1) (by omega) le_rfl] at hy
  have hnorm_y := norm_z_sub_sq_eq_y (z := xStar) hβ_pos.ne' hy_step
  have hident : (1 / βStar) * ‖y (k + 1) - xStar‖ ^ 2 + (1 - βStar) * ‖z (k + 1) - y k‖ ^ 2 =
      ‖z (k + 1) - xStar‖ ^ 2 + ((1 - βStar) / βStar) * ‖y k - xStar‖ ^ 2 := by
    rw [one_div]; linarith
  have hlower : c * ‖z (k + 1) - xStar‖ ^ 2 ≤
      (1 / (2 * βStar)) * ‖y (k + 1) - xStar‖ ^ 2 + ‖z (k + 1) - y k‖ ^ 2 / 4 := by
    have hnn_yk : 0 ≤ ((1 - βStar) / βStar) * ‖y k - xStar‖ ^ 2 := by positivity
    have h1 : c * ‖z (k + 1) - xStar‖ ^ 2 ≤
        c * ((1 / βStar) * ‖y (k + 1) - xStar‖ ^ 2 + (1 - βStar) * ‖z (k + 1) - y k‖ ^ 2) := by
      rw [hident]; nlinarith
    have h3 := mul_le_mul_of_nonneg_right hc_le1 (sq_nonneg ‖y (k + 1) - xStar‖)
    have h4 := mul_le_mul_of_nonneg_right hc_le2 (sq_nonneg ‖z (k + 1) - y k‖)
    linarith
  rw [← inv_mul_cancel_left₀ hc_pos.ne' (‖z (k + 1) - xStar‖ ^ 2)]
  exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hc_pos.le)

private theorem acfgm_smooth_seq_bounded_of_bregman {X : Set H} {h f : H → ℝ} {g : H → H}
    {β η τ : ℕ → ℝ} {x y z : ℕ → H} {xStar : H} {βStar : ℝ}
    (hxStar : xStar ∈ X) (hmin : IsMinOn (acfgmCompositeObj f h) X xStar)
    (hseq : IsACFGMSeq X h g β η τ x y z) (hX : Convex ℝ X) (hh : ConvexOn ℝ X h)
    (hg : IsSubgradOn f g X)
    (hzero : ∀ t, 2 ≤ t →
      f (x (t - 1)) - f (x t) - ⟪g (x t), x (t - 1) - x t⟫_ℝ = 0 → g (x t) = g (x (t - 1)))
    (hβ_pos : 0 < βStar) (hβ_lt : βStar < 1) (hτ1 : τ 1 = 0)
    (hτ_nn : ∀ t, 2 ≤ t → 0 ≤ τ t) (hβ1 : β 1 = 0)
    (hβ_eq : ∀ t, 2 ≤ t → β t = βStar)
    (hη_pos : ∀ t, 1 ≤ t → 0 < η t) (hη2_step : η 2 ≤ (1 - βStar) * η 1)
    (hη2_lip : 4 * smoothLocalLip f g x 1 * η 2 ≤ 1)
    (hη_step : ∀ t, 3 ≤ t → η t ≤ 2 * (1 - βStar) ^ 2 * η (t - 1))
    (hη_lip : ∀ t, 3 ≤ t → 4 * smoothLocalLip f g x (t - 1) * η t ≤ τ (t - 1))
    (hτ_step : ∀ t, 3 ≤ t → τ (t - 1) * η t ≤ (τ (t - 2) + 1) * η (t - 1)) :
    Bornology.IsBounded (Set.range z) ∧ Bornology.IsBounded (Set.range y) ∧
      Bornology.IsBounded (Set.range x) := by
  set B : ℝ := (min (1 / (4 * (1 - βStar))) (1 / 2))⁻¹ *
    ((1 / (2 * βStar)) * ‖z 0 - xStar‖ ^ 2 +
      (5 * η 2 * smoothLocalLip f g x 1 / 4 - η 2 / (2 * η 1)) * ‖z 1 - z 0‖ ^ 2)
  set M : ℝ := max (max ‖z 0 - xStar‖ ‖z 1 - xStar‖) (Real.sqrt B)
  have hz_bd : Bornology.IsBounded (Set.range z) := by
    rw [isBounded_iff_forall_norm_le]
    refine ⟨M + ‖xStar‖, ?_⟩
    rintro _ ⟨t, rfl⟩
    have hdist : ‖z t - xStar‖ ≤ M := match t with
      | 0 => le_trans (le_max_left _ _) (le_max_left _ _)
      | 1 => le_trans (le_max_right _ _) (le_max_left _ _)
      | k + 2 => (Real.le_sqrt_of_sq_le (acfgm_smooth_norm_z_sq_le_of_bregman hxStar hmin
          (k := k + 1) (by omega) hseq hX hh hg (fun s hs _ ↦ hzero s hs) hβ_pos hβ_lt hτ1
          (fun s hs _ ↦ hτ_nn s hs) hβ1 (fun s hs _ ↦ hβ_eq s hs) (fun s hs _ ↦ hη_pos s hs)
          hη2_step hη2_lip (fun s hs _ ↦ hη_step s hs) (fun s hs _ ↦ hη_lip s hs)
          (fun s hs _ ↦ hτ_step s hs))).trans (le_max_right _ _)
    have htri : ‖z t‖ ≤ ‖z t - xStar‖ + ‖xStar‖ := by
      simpa only [sub_add_cancel] using norm_add_le (z t - xStar) xStar
    exact htri.trans (add_le_add hdist le_rfl)
  exact ⟨hz_bd, hseq.isBounded_y_and_x_of_isBounded_z
    (fun t ht ↦ by
      rcases eq_or_lt_of_le ht with rfl | ht2
      · rw [hβ1]; exact ⟨le_rfl, zero_le_one⟩
      · rw [hβ_eq t ht2]; exact ⟨hβ_pos.le, hβ_lt.le⟩)
    (fun t ht ↦ tau_nonneg_of_le hτ1 (fun s hs _ ↦ hτ_nn s hs) ht le_rfl) hz_bd⟩

/-- Weighted energy inequality for smooth AC-FGM on a convex `L`-smooth objective `f`, retaining
the negative terminal potential terms `-(1 / (2 * βStar)) * ‖y (k + 1) - xStar‖ ^ 2` and
`-‖z (k + 1) - y k‖ ^ 2 / 4`. -/
theorem acfgm_smooth_energy_ineq {X : Set H} {h f : H → ℝ} {g : H → H} {β η τ : ℕ → ℝ}
    {x y z : ℕ → H} {xStar : H} {L βStar : ℝ} {k : ℕ}
    (hxStar : xStar ∈ X) (hk : 1 ≤ k) (hseq : IsACFGMSeq X h g β η τ x y z)
    (hX : Convex ℝ X) (hh : ConvexOn ℝ X h)
    (hf : ConvexOn ℝ Set.univ f) (hsmooth : TauCeti.HasLipschitzGrad L f g)
    (hβ_pos : 0 < βStar) (hβ_lt : βStar < 1) (hτ1 : τ 1 = 0)
    (hτ_nn : ∀ t, 2 ≤ t → t ≤ k → 0 ≤ τ t) (hβ1 : β 1 = 0)
    (hβ_eq : ∀ t, 2 ≤ t → t ≤ k + 1 → β t = βStar)
    (hη_pos : ∀ t, 1 ≤ t → t ≤ k + 1 → 0 < η t) (hη2_step : η 2 ≤ (1 - βStar) * η 1)
    (hη2_lip : 4 * smoothLocalLip f g x 1 * η 2 ≤ 1)
    (hη_step : ∀ t, 3 ≤ t → t ≤ k + 1 → η t ≤ 2 * (1 - βStar) ^ 2 * η (t - 1))
    (hη_lip : ∀ t, 3 ≤ t → t ≤ k + 1 → 4 * smoothLocalLip f g x (t - 1) * η t ≤ τ (t - 1)) :
    (∑ t ∈ Finset.Icc 1 (k - 1), ((τ t + 1) * η (t + 1) - τ (t + 1) * η (t + 2)) *
        (acfgmCompositeObj f h (x t) - acfgmCompositeObj f h xStar)) +
      (τ k + 1) * η (k + 1) * (acfgmCompositeObj f h (x k) - acfgmCompositeObj f h xStar) ≤
      (1 / (2 * βStar)) * ‖z 0 - xStar‖ ^ 2 +
        (5 * η 2 * smoothLocalLip f g x 1 / 4 - η 2 / (2 * η 1)) * ‖z 1 - z 0‖ ^ 2 -
        (1 / (2 * βStar)) * ‖y (k + 1) - xStar‖ ^ 2 - ‖z (k + 1) - y k‖ ^ 2 / 4 :=
  acfgm_smooth_energy_ineq_of_bregman hxStar hk hseq hX hh
    (isSubgradOn_of_convexOn_hasLipschitzGrad hf hsmooth)
    (fun t _ _ ↦
      (bregmanRes_eq_zero_iff_grad_eq_of_hasLipschitzGrad hf hsmooth (x t) (x (t - 1))).mp)
    hβ_pos hβ_lt hτ1 hτ_nn hβ1 hβ_eq hη_pos hη2_step hη2_lip hη_step hη_lip

/-- Nonnegativity of the initial energy bracket in smooth AC-FGM on a convex `L`-smooth objective
`f` whenever `xStar ∈ X` minimizes `acfgmCompositeObj f h` on `X`. -/
theorem acfgm_smooth_bracket_nonneg {X : Set H} {h f : H → ℝ} {g : H → H} {β η τ : ℕ → ℝ}
    {x y z : ℕ → H} {xStar : H} {L βStar : ℝ}
    (hxStar : xStar ∈ X) (hmin : IsMinOn (acfgmCompositeObj f h) X xStar)
    (hseq : IsACFGMSeq X h g β η τ x y z) (hX : Convex ℝ X) (hh : ConvexOn ℝ X h)
    (hf : ConvexOn ℝ Set.univ f) (hsmooth : TauCeti.HasLipschitzGrad L f g)
    (hβ_pos : 0 < βStar) (hβ_lt : βStar < 1)
    (hτ1 : τ 1 = 0) (hβ1 : β 1 = 0) (hβ2 : β 2 = βStar)
    (hη1 : 0 < η 1) (hη2 : 0 < η 2) (hη2_step : η 2 ≤ (1 - βStar) * η 1)
    (hη2_lip : 4 * smoothLocalLip f g x 1 * η 2 ≤ 1) :
    0 ≤ (1 / (2 * βStar)) * ‖z 0 - xStar‖ ^ 2 +
      (5 * η 2 * smoothLocalLip f g x 1 / 4 - η 2 / (2 * η 1)) * ‖z 1 - z 0‖ ^ 2 :=
  acfgm_smooth_bracket_nonneg_of_bregman hxStar hmin hseq hX hh
    (isSubgradOn_of_convexOn_hasLipschitzGrad hf hsmooth)
    hβ_pos hβ_lt hτ1 hβ1 hβ2 hη1 hη2 hη2_step hη2_lip

/-- Last-iterate composite optimality bound for smooth AC-FGM on a convex `L`-smooth objective `f`.
-/
theorem acfgm_smooth_last_iterate_le {X : Set H} {h f : H → ℝ} {g : H → H} {β η τ : ℕ → ℝ}
    {x y z : ℕ → H} {xStar : H} {L βStar : ℝ} {k : ℕ}
    (hxStar : xStar ∈ X) (hmin : IsMinOn (acfgmCompositeObj f h) X xStar)
    (hk : 1 ≤ k) (hseq : IsACFGMSeq X h g β η τ x y z)
    (hX : Convex ℝ X) (hh : ConvexOn ℝ X h)
    (hf : ConvexOn ℝ Set.univ f) (hsmooth : TauCeti.HasLipschitzGrad L f g)
    (hβ_pos : 0 < βStar) (hβ_lt : βStar < 1) (hτ1 : τ 1 = 0)
    (hτ_nn : ∀ t, 2 ≤ t → t ≤ k → 0 ≤ τ t) (hβ1 : β 1 = 0)
    (hβ_eq : ∀ t, 2 ≤ t → t ≤ k + 1 → β t = βStar)
    (hη_pos : ∀ t, 1 ≤ t → t ≤ k + 1 → 0 < η t) (hη2_step : η 2 ≤ (1 - βStar) * η 1)
    (hη2_lip : 4 * smoothLocalLip f g x 1 * η 2 ≤ 1)
    (hη_step : ∀ t, 3 ≤ t → t ≤ k + 1 → η t ≤ 2 * (1 - βStar) ^ 2 * η (t - 1))
    (hη_lip : ∀ t, 3 ≤ t → t ≤ k + 1 → 4 * smoothLocalLip f g x (t - 1) * η t ≤ τ (t - 1))
    (hτ_step : ∀ t, 3 ≤ t → t ≤ k + 1 → τ (t - 1) * η t ≤ (τ (t - 2) + 1) * η (t - 1)) :
    acfgmCompositeObj f h (x k) - acfgmCompositeObj f h xStar ≤
      ((τ k + 1) * η (k + 1))⁻¹ *
        ((1 / (2 * βStar)) * ‖z 0 - xStar‖ ^ 2 +
          (5 * η 2 * smoothLocalLip f g x 1 / 4 - η 2 / (2 * η 1)) * ‖z 1 - z 0‖ ^ 2) :=
  acfgm_smooth_last_iterate_le_of_bregman hxStar hmin hk hseq hX hh
    (isSubgradOn_of_convexOn_hasLipschitzGrad hf hsmooth)
    (fun t _ _ ↦
      (bregmanRes_eq_zero_iff_grad_eq_of_hasLipschitzGrad hf hsmooth (x t) (x (t - 1))).mp)
    hβ_pos hβ_lt hτ1 hτ_nn hβ1 hβ_eq hη_pos hη2_step hη2_lip hη_step hη_lip hτ_step

/-- Averaged-iterate composite optimality bound for smooth AC-FGM on a convex `L`-smooth objective
`f`. -/
theorem acfgm_smooth_avg_iterate_le {X : Set H} {h f : H → ℝ} {g : H → H} {β η τ : ℕ → ℝ}
    {x y z : ℕ → H} {xStar : H} {L βStar : ℝ} {k : ℕ}
    (hxStar : xStar ∈ X) (hk : 1 ≤ k) (hseq : IsACFGMSeq X h g β η τ x y z)
    (hX : Convex ℝ X) (hh : ConvexOn ℝ X h)
    (hf : ConvexOn ℝ Set.univ f) (hsmooth : TauCeti.HasLipschitzGrad L f g)
    (hβ_pos : 0 < βStar) (hβ_lt : βStar < 1) (hτ1 : τ 1 = 0)
    (hτ_nn : ∀ t, 2 ≤ t → t ≤ k → 0 ≤ τ t) (hβ1 : β 1 = 0)
    (hβ_eq : ∀ t, 2 ≤ t → t ≤ k + 1 → β t = βStar)
    (hη_pos : ∀ t, 1 ≤ t → t ≤ k + 1 → 0 < η t) (hη2_step : η 2 ≤ (1 - βStar) * η 1)
    (hη2_lip : 4 * smoothLocalLip f g x 1 * η 2 ≤ 1)
    (hη_step : ∀ t, 3 ≤ t → t ≤ k + 1 → η t ≤ 2 * (1 - βStar) ^ 2 * η (t - 1))
    (hη_lip : ∀ t, 3 ≤ t → t ≤ k + 1 → 4 * smoothLocalLip f g x (t - 1) * η t ≤ τ (t - 1))
    (hτ_step : ∀ t, 3 ≤ t → t ≤ k + 1 → τ (t - 1) * η t ≤ (τ (t - 2) + 1) * η (t - 1)) :
    acfgmCompositeObj f h (acfgmAvgIterate η τ x k) - acfgmCompositeObj f h xStar ≤
      (∑ t ∈ Finset.Icc 2 (k + 1), η t)⁻¹ *
        ((1 / (2 * βStar)) * ‖z 0 - xStar‖ ^ 2 +
          (5 * η 2 * smoothLocalLip f g x 1 / 4 - η 2 / (2 * η 1)) * ‖z 1 - z 0‖ ^ 2) :=
  acfgm_smooth_avg_iterate_le_of_bregman hxStar hk hseq hX hh
    (isSubgradOn_of_convexOn_hasLipschitzGrad hf hsmooth)
    (fun t _ _ ↦
      (bregmanRes_eq_zero_iff_grad_eq_of_hasLipschitzGrad hf hsmooth (x t) (x (t - 1))).mp)
    hβ_pos hβ_lt hτ1 hτ_nn hβ1 hβ_eq hη_pos hη2_step hη2_lip hη_step hη_lip hτ_step

/-- Uniform squared-distance bound for `z (k + 1)` from an optimal solution `xStar ∈ X` on a
convex `L`-smooth objective `f`. -/
theorem acfgm_smooth_norm_z_sq_le {X : Set H} {h f : H → ℝ} {g : H → H} {β η τ : ℕ → ℝ}
    {x y z : ℕ → H} {xStar : H} {L βStar : ℝ} {k : ℕ}
    (hxStar : xStar ∈ X) (hmin : IsMinOn (acfgmCompositeObj f h) X xStar)
    (hk : 1 ≤ k) (hseq : IsACFGMSeq X h g β η τ x y z)
    (hX : Convex ℝ X) (hh : ConvexOn ℝ X h)
    (hf : ConvexOn ℝ Set.univ f) (hsmooth : TauCeti.HasLipschitzGrad L f g)
    (hβ_pos : 0 < βStar) (hβ_lt : βStar < 1) (hτ1 : τ 1 = 0)
    (hτ_nn : ∀ t, 2 ≤ t → t ≤ k → 0 ≤ τ t) (hβ1 : β 1 = 0)
    (hβ_eq : ∀ t, 2 ≤ t → t ≤ k + 1 → β t = βStar)
    (hη_pos : ∀ t, 1 ≤ t → t ≤ k + 1 → 0 < η t) (hη2_step : η 2 ≤ (1 - βStar) * η 1)
    (hη2_lip : 4 * smoothLocalLip f g x 1 * η 2 ≤ 1)
    (hη_step : ∀ t, 3 ≤ t → t ≤ k + 1 → η t ≤ 2 * (1 - βStar) ^ 2 * η (t - 1))
    (hη_lip : ∀ t, 3 ≤ t → t ≤ k + 1 → 4 * smoothLocalLip f g x (t - 1) * η t ≤ τ (t - 1))
    (hτ_step : ∀ t, 3 ≤ t → t ≤ k + 1 → τ (t - 1) * η t ≤ (τ (t - 2) + 1) * η (t - 1)) :
    ‖z (k + 1) - xStar‖ ^ 2 ≤
      (min (1 / (4 * (1 - βStar))) (1 / 2))⁻¹ *
        ((1 / (2 * βStar)) * ‖z 0 - xStar‖ ^ 2 +
          (5 * η 2 * smoothLocalLip f g x 1 / 4 - η 2 / (2 * η 1)) * ‖z 1 - z 0‖ ^ 2) :=
  acfgm_smooth_norm_z_sq_le_of_bregman hxStar hmin hk hseq hX hh
    (isSubgradOn_of_convexOn_hasLipschitzGrad hf hsmooth)
    (fun t _ _ ↦
      (bregmanRes_eq_zero_iff_grad_eq_of_hasLipschitzGrad hf hsmooth (x t) (x (t - 1))).mp)
    hβ_pos hβ_lt hτ1 hτ_nn hβ1 hβ_eq hη_pos hη2_step hη2_lip hη_step hη_lip hτ_step

/-- Boundedness of the three AC-FGM iterate sequences `{z t}`, `{y t}`, and `{x t}` on a convex
`L`-smooth objective `f` when the smooth stepsize conditions hold for all iterations. -/
theorem acfgm_smooth_seq_bounded {X : Set H} {h f : H → ℝ} {g : H → H} {β η τ : ℕ → ℝ}
    {x y z : ℕ → H} {xStar : H} {L βStar : ℝ}
    (hxStar : xStar ∈ X) (hmin : IsMinOn (acfgmCompositeObj f h) X xStar)
    (hseq : IsACFGMSeq X h g β η τ x y z) (hX : Convex ℝ X) (hh : ConvexOn ℝ X h)
    (hf : ConvexOn ℝ Set.univ f) (hsmooth : TauCeti.HasLipschitzGrad L f g)
    (hβ_pos : 0 < βStar) (hβ_lt : βStar < 1) (hτ1 : τ 1 = 0)
    (hτ_nn : ∀ t, 2 ≤ t → 0 ≤ τ t) (hβ1 : β 1 = 0)
    (hβ_eq : ∀ t, 2 ≤ t → β t = βStar)
    (hη_pos : ∀ t, 1 ≤ t → 0 < η t) (hη2_step : η 2 ≤ (1 - βStar) * η 1)
    (hη2_lip : 4 * smoothLocalLip f g x 1 * η 2 ≤ 1)
    (hη_step : ∀ t, 3 ≤ t → η t ≤ 2 * (1 - βStar) ^ 2 * η (t - 1))
    (hη_lip : ∀ t, 3 ≤ t → 4 * smoothLocalLip f g x (t - 1) * η t ≤ τ (t - 1))
    (hτ_step : ∀ t, 3 ≤ t → τ (t - 1) * η t ≤ (τ (t - 2) + 1) * η (t - 1)) :
    Bornology.IsBounded (Set.range z) ∧ Bornology.IsBounded (Set.range y) ∧
      Bornology.IsBounded (Set.range x) :=
  acfgm_smooth_seq_bounded_of_bregman hxStar hmin hseq hX hh
    (isSubgradOn_of_convexOn_hasLipschitzGrad hf hsmooth)
    (fun t _ ↦
      (bregmanRes_eq_zero_iff_grad_eq_of_hasLipschitzGrad hf hsmooth (x t) (x (t - 1))).mp)
    hβ_pos hβ_lt hτ1 hτ_nn hβ1 hβ_eq hη_pos hη2_step hη2_lip hη_step hη_lip hτ_step

/-- Nonnegativity of the initial energy bracket in smooth AC-FGM on a convex locally smooth
objective `f` whenever `xStar ∈ X` minimizes `acfgmCompositeObj f h` on `X`. -/
theorem acfgm_smooth_locally_smooth_bracket_nonneg {X : Set H} {h f : H → ℝ} {g : H → H}
    {β η τ : ℕ → ℝ} {x y z : ℕ → H} {xStar : H} {βStar : ℝ}
    (hxStar : xStar ∈ X) (hmin : IsMinOn (acfgmCompositeObj f h) X xStar)
    (hseq : IsACFGMSeq X h g β η τ x y z) (hX : Convex ℝ X) (hh : ConvexOn ℝ X h)
    (hf : ConvexOn ℝ Set.univ f)
    (hloc : ∀ s : Set H, Bornology.IsBounded s → ∃ L, Optimization.HasHolderGradOn 1 L f g s)
    (hβ_pos : 0 < βStar) (hβ_lt : βStar < 1)
    (hτ1 : τ 1 = 0) (hβ1 : β 1 = 0) (hβ2 : β 2 = βStar)
    (hη1 : 0 < η 1) (hη2 : 0 < η 2) (hη2_step : η 2 ≤ (1 - βStar) * η 1)
    (hη2_lip : 4 * smoothLocalLip f g x 1 * η 2 ≤ 1) :
    0 ≤ (1 / (2 * βStar)) * ‖z 0 - xStar‖ ^ 2 +
      (5 * η 2 * smoothLocalLip f g x 1 / 4 - η 2 / (2 * η 1)) * ‖z 1 - z 0‖ ^ 2 :=
  acfgm_smooth_bracket_nonneg_of_bregman hxStar hmin hseq hX hh
    (isSubgradOn_of_locally_smooth hf hloc) hβ_pos hβ_lt hτ1 hβ1 hβ2 hη1 hη2 hη2_step hη2_lip

/-- Last-iterate composite optimality bound for smooth AC-FGM on a convex locally smooth objective
`f`. -/
theorem acfgm_smooth_locally_smooth_last_iterate_le {X : Set H} {h f : H → ℝ} {g : H → H}
    {β η τ : ℕ → ℝ} {x y z : ℕ → H} {xStar : H} {βStar : ℝ} {k : ℕ}
    (hxStar : xStar ∈ X) (hmin : IsMinOn (acfgmCompositeObj f h) X xStar)
    (hk : 1 ≤ k) (hseq : IsACFGMSeq X h g β η τ x y z)
    (hX : Convex ℝ X) (hh : ConvexOn ℝ X h)
    (hf : ConvexOn ℝ Set.univ f)
    (hloc : ∀ s : Set H, Bornology.IsBounded s → ∃ L, Optimization.HasHolderGradOn 1 L f g s)
    (hβ_pos : 0 < βStar) (hβ_lt : βStar < 1) (hτ1 : τ 1 = 0)
    (hτ_nn : ∀ t, 2 ≤ t → t ≤ k → 0 ≤ τ t) (hβ1 : β 1 = 0)
    (hβ_eq : ∀ t, 2 ≤ t → t ≤ k + 1 → β t = βStar)
    (hη_pos : ∀ t, 1 ≤ t → t ≤ k + 1 → 0 < η t) (hη2_step : η 2 ≤ (1 - βStar) * η 1)
    (hη2_lip : 4 * smoothLocalLip f g x 1 * η 2 ≤ 1)
    (hη_step : ∀ t, 3 ≤ t → t ≤ k + 1 → η t ≤ 2 * (1 - βStar) ^ 2 * η (t - 1))
    (hη_lip : ∀ t, 3 ≤ t → t ≤ k + 1 → 4 * smoothLocalLip f g x (t - 1) * η t ≤ τ (t - 1))
    (hτ_step : ∀ t, 3 ≤ t → t ≤ k + 1 → τ (t - 1) * η t ≤ (τ (t - 2) + 1) * η (t - 1)) :
    acfgmCompositeObj f h (x k) - acfgmCompositeObj f h xStar ≤
      ((τ k + 1) * η (k + 1))⁻¹ *
        ((1 / (2 * βStar)) * ‖z 0 - xStar‖ ^ 2 +
          (5 * η 2 * smoothLocalLip f g x 1 / 4 - η 2 / (2 * η 1)) * ‖z 1 - z 0‖ ^ 2) :=
  acfgm_smooth_last_iterate_le_of_bregman hxStar hmin hk hseq hX hh
    (isSubgradOn_of_locally_smooth hf hloc)
    (fun t _ _ ↦
      (bregmanRes_eq_zero_iff_grad_eq_of_locally_smooth hf hloc (x t) (x (t - 1))).mp)
    hβ_pos hβ_lt hτ1 hτ_nn hβ1 hβ_eq hη_pos hη2_step hη2_lip hη_step hη_lip hτ_step

/-- Averaged-iterate composite optimality bound for smooth AC-FGM on a convex locally smooth
objective `f`. -/
theorem acfgm_smooth_locally_smooth_avg_iterate_le {X : Set H} {h f : H → ℝ} {g : H → H}
    {β η τ : ℕ → ℝ} {x y z : ℕ → H} {xStar : H} {βStar : ℝ} {k : ℕ}
    (hxStar : xStar ∈ X) (hk : 1 ≤ k) (hseq : IsACFGMSeq X h g β η τ x y z)
    (hX : Convex ℝ X) (hh : ConvexOn ℝ X h)
    (hf : ConvexOn ℝ Set.univ f)
    (hloc : ∀ s : Set H, Bornology.IsBounded s → ∃ L, Optimization.HasHolderGradOn 1 L f g s)
    (hβ_pos : 0 < βStar) (hβ_lt : βStar < 1) (hτ1 : τ 1 = 0)
    (hτ_nn : ∀ t, 2 ≤ t → t ≤ k → 0 ≤ τ t) (hβ1 : β 1 = 0)
    (hβ_eq : ∀ t, 2 ≤ t → t ≤ k + 1 → β t = βStar)
    (hη_pos : ∀ t, 1 ≤ t → t ≤ k + 1 → 0 < η t) (hη2_step : η 2 ≤ (1 - βStar) * η 1)
    (hη2_lip : 4 * smoothLocalLip f g x 1 * η 2 ≤ 1)
    (hη_step : ∀ t, 3 ≤ t → t ≤ k + 1 → η t ≤ 2 * (1 - βStar) ^ 2 * η (t - 1))
    (hη_lip : ∀ t, 3 ≤ t → t ≤ k + 1 → 4 * smoothLocalLip f g x (t - 1) * η t ≤ τ (t - 1))
    (hτ_step : ∀ t, 3 ≤ t → t ≤ k + 1 → τ (t - 1) * η t ≤ (τ (t - 2) + 1) * η (t - 1)) :
    acfgmCompositeObj f h (acfgmAvgIterate η τ x k) - acfgmCompositeObj f h xStar ≤
      (∑ t ∈ Finset.Icc 2 (k + 1), η t)⁻¹ *
        ((1 / (2 * βStar)) * ‖z 0 - xStar‖ ^ 2 +
          (5 * η 2 * smoothLocalLip f g x 1 / 4 - η 2 / (2 * η 1)) * ‖z 1 - z 0‖ ^ 2) :=
  acfgm_smooth_avg_iterate_le_of_bregman hxStar hk hseq hX hh
    (isSubgradOn_of_locally_smooth hf hloc)
    (fun t _ _ ↦
      (bregmanRes_eq_zero_iff_grad_eq_of_locally_smooth hf hloc (x t) (x (t - 1))).mp)
    hβ_pos hβ_lt hτ1 hτ_nn hβ1 hβ_eq hη_pos hη2_step hη2_lip hη_step hη_lip hτ_step

/-- Boundedness of the three AC-FGM iterate sequences `{z t}`, `{y t}`, and `{x t}` on a convex
locally smooth objective `f` when the smooth stepsize conditions hold for all iterations. -/
theorem acfgm_smooth_locally_smooth_seq_bounded {X : Set H} {h f : H → ℝ} {g : H → H}
    {β η τ : ℕ → ℝ} {x y z : ℕ → H} {xStar : H} {βStar : ℝ}
    (hxStar : xStar ∈ X) (hmin : IsMinOn (acfgmCompositeObj f h) X xStar)
    (hseq : IsACFGMSeq X h g β η τ x y z) (hX : Convex ℝ X) (hh : ConvexOn ℝ X h)
    (hf : ConvexOn ℝ Set.univ f)
    (hloc : ∀ s : Set H, Bornology.IsBounded s → ∃ L, Optimization.HasHolderGradOn 1 L f g s)
    (hβ_pos : 0 < βStar) (hβ_lt : βStar < 1) (hτ1 : τ 1 = 0)
    (hτ_nn : ∀ t, 2 ≤ t → 0 ≤ τ t) (hβ1 : β 1 = 0)
    (hβ_eq : ∀ t, 2 ≤ t → β t = βStar)
    (hη_pos : ∀ t, 1 ≤ t → 0 < η t) (hη2_step : η 2 ≤ (1 - βStar) * η 1)
    (hη2_lip : 4 * smoothLocalLip f g x 1 * η 2 ≤ 1)
    (hη_step : ∀ t, 3 ≤ t → η t ≤ 2 * (1 - βStar) ^ 2 * η (t - 1))
    (hη_lip : ∀ t, 3 ≤ t → 4 * smoothLocalLip f g x (t - 1) * η t ≤ τ (t - 1))
    (hτ_step : ∀ t, 3 ≤ t → τ (t - 1) * η t ≤ (τ (t - 2) + 1) * η (t - 1)) :
    Bornology.IsBounded (Set.range z) ∧ Bornology.IsBounded (Set.range y) ∧
      Bornology.IsBounded (Set.range x) :=
  acfgm_smooth_seq_bounded_of_bregman hxStar hmin hseq hX hh
    (isSubgradOn_of_locally_smooth hf hloc)
    (fun t _ ↦
      (bregmanRes_eq_zero_iff_grad_eq_of_locally_smooth hf hloc (x t) (x (t - 1))).mp)
    hβ_pos hβ_lt hτ1 hτ_nn hβ1 hβ_eq hη_pos hη2_step hη2_lip hη_step hη_lip hτ_step

end SmoothTheorem1

end Papers.arxiv_2310_10082

end
