module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aniket Banerjee, Urvashi Verma, Satyam
   Narayan Srivastava, Rana D. Parshad, "An \"adaptive\" approach to control explosive aphid
   populations", arXiv:2310.03058 (v2), https://arxiv.org/abs/2310.03058v2. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_03058.Defs

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Global Solutions for the Classical Kindlmann Model (`eq:cl1`, `model:part2`)

This module formalizes global existence, positivity, conservation law, uniform boundedness,
uniqueness, and shifted-start solutions on $[t_0, \infty)$ for the classical Kindlmann boom-bust
ODE system (`eq:cl1` and `model:part2` of `arXiv:2310.03058v2`).

## Main declarations

* `kindlmannClassicalH`, `kindlmannClassicalX`: closed-form exponential solution of `eq:cl1`
  valid for all $a > 0$, $x_0 > 0$, and arbitrary $r \in \mathbb{R}$.
* `kindlmannClassical_conservation`, `kindlmannClassical_unique`,
  `kindlmann_classical_global_solution`: conservation invariant, uniqueness, and global existence
  for `eq:cl1`.
* `kindlmannSolFrom_exists_unique_bounded`: global existence, positivity, uniform boundedness,
  explicit closed form, and uniqueness for `IsKindlmannSolFrom` (`model:part2`).

## Source correspondence

* `sn-article.tex` (`arXiv:2310.03058v2`): Section 2.1 Equation
  `eq:cl1` (lines 154–160) and Section 3 Equation `model:part2` (lines 617–622).
-/

public section

open Filter Set
open scoped Topology NNReal

namespace Papers.arxiv_2310_03058

/-! ### Closed-Form Solution of the Classical Kindlmann Model (`eq:cl1`, `model:part2`) -/

/-- Closed-form cumulative population density $h(t)$ for the classical Kindlmann model
(`eq:cl1`) with $\omega = \sqrt{r^2 + 2 a x_0}$ (valid for all $r \in \mathbb{R}$ when
$a > 0$ and $x_0 > 0$). -/
@[expose] noncomputable def kindlmannClassicalH (a r x0 t : ℝ) : ℝ :=
  let ω := Real.sqrt (r ^ 2 + 2 * a * x0)
  let c := (ω - r) / (ω + r)
  (ω - r) * (Real.exp (ω * t) - 1) / (1 + c * Real.exp (ω * t))

/-- Unfolding lemma for `kindlmannClassicalH`. -/
theorem kindlmannClassicalH_def (a r x0 t : ℝ) :
    kindlmannClassicalH a r x0 t =
      let ω := Real.sqrt (r ^ 2 + 2 * a * x0)
      let c := (ω - r) / (ω + r)
      (ω - r) * (Real.exp (ω * t) - 1) / (1 + c * Real.exp (ω * t)) := rfl

/-- Closed-form population density $x(t) = x_0 + (r h(t) - h(t)^2/2)/a$ for the classical
Kindlmann model (`eq:cl1`). -/
@[expose] noncomputable def kindlmannClassicalX (a r x0 t : ℝ) : ℝ :=
  x0 + (r * kindlmannClassicalH a r x0 t - kindlmannClassicalH a r x0 t ^ 2 / 2) / a

/-- Unfolding lemma for `kindlmannClassicalX`. -/
theorem kindlmannClassicalX_def (a r x0 t : ℝ) :
    kindlmannClassicalX a r x0 t =
      x0 + (r * kindlmannClassicalH a r x0 t - kindlmannClassicalH a r x0 t ^ 2 / 2) / a := rfl

private lemma hasDerivWithinAt_Ici_of_Ici_le {f : ℝ → ℝ} {f' t0 t : ℝ} (ht : t0 ≤ t)
    (hd : HasDerivWithinAt f f' (Ici t0) t) : HasDerivWithinAt f f' (Ici t) t :=
  hd.mono (Ici_subset_Ici.mpr ht)

/-- Conservation law $a x(t) = a x_0 + r h(t) - h(t)^2 / 2$ along any classical Kindlmann
solution on $[0, T)$. -/
theorem kindlmannClassical_conservation {a r x0 T : ℝ} {h x : ℝ → ℝ}
    (hsol : IsKindlmannClassicalSol a r x0 h x T) {t : ℝ} (ht : t ∈ Ico 0 T) :
    a * x t = a * x0 + r * h t - h t ^ 2 / 2 := by
  obtain ⟨_, hh0, hx0, hch, hcx, hderiv⟩ := (isKindlmannClassicalSol_def a r x0 h x T).mp hsol
  let invFn : ℝ → ℝ := fun s ↦ a * x s - (a * x0 + r * h s - h s ^ 2 / 2)
  have hcont : ContinuousOn invFn (Icc 0 t) := by
    have hsub : Icc 0 t ⊆ Ico 0 T := Icc_subset_Ico_right ht.2
    have h1 : ContinuousOn (fun s ↦ a * x s) (Icc 0 t) := continuousOn_const.mul (hcx.mono hsub)
    have h2 : ContinuousOn (fun s ↦ r * h s) (Icc 0 t) := continuousOn_const.mul (hch.mono hsub)
    have h3 : ContinuousOn (fun s ↦ h s ^ 2 / 2) (Icc 0 t) :=
      ((hch.mono hsub).pow 2).div_const 2
    exact h1.sub ((continuousOn_const.add h2).sub h3)
  have hd : ∀ s ∈ Ico 0 t,
      HasDerivWithinAt invFn ((fun _ _ ↦ (0 : ℝ)) s (invFn s)) (Ici s) s := by
    intro s hs
    obtain ⟨dh, dx⟩ := hderiv s ⟨hs.1, lt_trans hs.2 ht.2⟩
    have dh' : HasDerivWithinAt h (a * x s) (Ici s) s := hasDerivWithinAt_Ici_of_Ici_le hs.1 dh
    have dx' : HasDerivWithinAt x ((r - h s) * x s) (Ici s) s :=
      hasDerivWithinAt_Ici_of_Ici_le hs.1 dx
    have hsq : HasDerivWithinAt (fun u ↦ h u ^ 2) (2 * h s * (a * x s)) (Ici s) s := by
      convert dh'.mul dh' using 1
      · ext u; exact sq _
      · ring
    have hcomb : HasDerivWithinAt invFn
        (a * ((r - h s) * x s) - (0 + r * (a * x s) - 2 * h s * (a * x s) / 2)) (Ici s) s :=
      (dx'.const_mul a).sub (((hasDerivWithinAt_const s (Ici s) (a * x0)).add
        (dh'.const_mul r)).sub (hsq.div_const 2))
    convert hcomb using 1
    ring
  have heq : EqOn invFn (fun _ ↦ 0) (Icc 0 t) :=
    ODE_solution_unique_of_mem_Icc_right
      (v := fun _ _ ↦ (0 : ℝ)) (s := fun _ ↦ Set.univ) (K := 0)
      (fun _ _ ↦ lipschitzOnWith_iff_dist_le_mul.mpr (by simp))
      hcont hd (fun _ _ ↦ trivial)
      continuousOn_const (fun s _ ↦ hasDerivWithinAt_const s (Ici s) 0) (fun _ _ ↦ trivial)
      (by simp [invFn, hh0, hx0])
  have hzero : invFn t = 0 := heq ⟨ht.1, le_rfl⟩
  dsimp [invFn] at hzero
  linarith

/-- Uniqueness of classical Kindlmann solutions on $[0, T)$ when $a > 0$. -/
theorem kindlmannClassical_unique {a r x0 T : ℝ} (ha : 0 < a) {h₁ x₁ h₂ x₂ : ℝ → ℝ}
    (hsol₁ : IsKindlmannClassicalSol a r x0 h₁ x₁ T)
    (hsol₂ : IsKindlmannClassicalSol a r x0 h₂ x₂ T) {t : ℝ} (ht : t ∈ Ico 0 T) :
    h₁ t = h₂ t ∧ x₁ t = x₂ t := by
  obtain ⟨_, hh0₁, _, hch₁_all, _, hderiv₁⟩ := (isKindlmannClassicalSol_def a r x0 h₁ x₁ T).mp hsol₁
  obtain ⟨_, hh0₂, _, hch₂_all, _, hderiv₂⟩ := (isKindlmannClassicalSol_def a r x0 h₂ x₂ T).mp hsol₂
  have hsub : Icc 0 t ⊆ Ico 0 T := Icc_subset_Ico_right ht.2
  have hch₁ : ContinuousOn h₁ (Icc 0 t) := hch₁_all.mono hsub
  have hch₂ : ContinuousOn h₂ (Icc 0 t) := hch₂_all.mono hsub
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hch₁
  obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hch₂
  let M : ℝ := max (max M₁ M₂) 0
  have hM0 : 0 ≤ M := le_max_right _ _
  let K : ℝ≥0 := ⟨|r| + M, by positivity⟩
  let v : ℝ → ℝ → ℝ := fun _ u ↦ a * x0 + r * u - u ^ 2 / 2
  have hv : ∀ s ∈ Ico 0 t, LipschitzOnWith K (v s) (Icc (-M) M) := by
    intro _ _
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro u₁ hu₁ u₂ hu₂
    rw [Real.dist_eq, Real.dist_eq]
    have hdiff : v 0 u₁ - v 0 u₂ = (r - (u₁ + u₂) / 2) * (u₁ - u₂) := by
      dsimp [v]; ring
    have habs1 : |u₁| ≤ M := abs_le.mpr hu₁
    have habs2 : |u₂| ≤ M := abs_le.mpr hu₂
    have hbound : |r - (u₁ + u₂) / 2| ≤ (K : ℝ) := by
      calc |r - (u₁ + u₂) / 2|
          ≤ |r| + |(u₁ + u₂) / 2| := abs_sub _ _
        _ ≤ |r| + (|u₁| + |u₂|) / 2 := by
            gcongr
            rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            exact div_le_div_of_nonneg_right (abs_add_le u₁ u₂) (by norm_num)
        _ ≤ |r| + (M + M) / 2 := by gcongr
        _ = |r| + M := by ring
        _ = (K : ℝ) := rfl
    calc |v 0 u₁ - v 0 u₂|
        = |r - (u₁ + u₂) / 2| * |u₁ - u₂| := by rw [hdiff, abs_mul]
      _ ≤ (K : ℝ) * |u₁ - u₂| := mul_le_mul_of_nonneg_right hbound (abs_nonneg _)
  have hd₁ : ∀ s ∈ Ico 0 t, HasDerivWithinAt h₁ (v s (h₁ s)) (Ici s) s := by
    intro s hs
    have hsT : s ∈ Ico 0 T := ⟨hs.1, lt_trans hs.2 ht.2⟩
    have dh := hasDerivWithinAt_Ici_of_Ici_le hs.1 (hderiv₁ s hsT).1
    have hcons := kindlmannClassical_conservation hsol₁ hsT
    convert dh using 1; dsimp [v]; linarith
  have hd₂ : ∀ s ∈ Ico 0 t, HasDerivWithinAt h₂ (v s (h₂ s)) (Ici s) s := by
    intro s hs
    have hsT : s ∈ Ico 0 T := ⟨hs.1, lt_trans hs.2 ht.2⟩
    have dh := hasDerivWithinAt_Ici_of_Ici_le hs.1 (hderiv₂ s hsT).1
    have hcons := kindlmannClassical_conservation hsol₂ hsT
    convert dh using 1; dsimp [v]; linarith
  have hmem₁ : ∀ s ∈ Ico 0 t, h₁ s ∈ Icc (-M) M := by
    intro s hs
    have hb : |h₁ s| ≤ M :=
      le_trans (by simpa [Real.norm_eq_abs] using hM₁ s ⟨hs.1, le_of_lt hs.2⟩)
        (le_trans (le_max_left _ _) (le_max_left _ _))
    exact abs_le.mp hb
  have hmem₂ : ∀ s ∈ Ico 0 t, h₂ s ∈ Icc (-M) M := by
    intro s hs
    have hb : |h₂ s| ≤ M :=
      le_trans (by simpa [Real.norm_eq_abs] using hM₂ s ⟨hs.1, le_of_lt hs.2⟩)
        (le_trans (le_max_right _ _) (le_max_left _ _))
    exact abs_le.mp hb
  have heq : EqOn h₁ h₂ (Icc 0 t) :=
    ODE_solution_unique_of_mem_Icc_right hv hch₁ hd₁ hmem₁ hch₂ hd₂ hmem₂ (hh0₁.trans hh0₂.symm)
  have hh_eq : h₁ t = h₂ t := heq ⟨ht.1, le_rfl⟩
  have hc₁ := kindlmannClassical_conservation hsol₁ ht
  have hc₂ := kindlmannClassical_conservation hsol₂ ht
  have hx_eq : x₁ t = x₂ t := by
    apply mul_left_cancel₀ (ne_of_gt ha)
    rw [hc₁, hc₂, hh_eq]
  exact ⟨hh_eq, hx_eq⟩

private lemma omega_bounds {a r x0 : ℝ} (ha : 0 < a) (hx0 : 0 < x0) :
    let ω := Real.sqrt (r ^ 2 + 2 * a * x0)
    ω ^ 2 = r ^ 2 + 2 * a * x0 ∧ r < ω ∧ -r < ω ∧ 0 < ω := by
  dsimp only
  have hsq : Real.sqrt (r ^ 2 + 2 * a * x0) ^ 2 = r ^ 2 + 2 * a * x0 :=
    Real.sq_sqrt (by positivity)
  have hnn : 0 ≤ Real.sqrt (r ^ 2 + 2 * a * x0) := Real.sqrt_nonneg _
  have hax : 0 < 2 * a * x0 := by positivity
  refine ⟨hsq, by nlinarith, by nlinarith, by nlinarith⟩

private lemma kindlmann_alg_id {a r x0 ω E : ℝ} (ha : a ≠ 0) (hωr : ω + r ≠ 0)
    (hax0 : a * x0 = (ω ^ 2 - r ^ 2) / 2)
    (hd : 1 + (ω - r) / (ω + r) * E ≠ 0) :
    let c := (ω - r) / (ω + r)
    let H := (ω - r) * (E - 1) / (1 + c * E)
    a * (x0 + (r * H - H ^ 2 / 2) / a) = 2 * ω ^ 2 * c * E / (1 + c * E) ^ 2 := by
  dsimp only
  set c : ℝ := (ω - r) / (ω + r)
  set D : ℝ := 1 + c * E
  have hc : c * (ω + r) = ω - r := div_mul_cancel₀ _ hωr
  have hD : D ≠ 0 := hd
  have hstep1 : a * (x0 + (r * ((ω - r) * (E - 1) / D) -
      ((ω - r) * (E - 1) / D) ^ 2 / 2) / a) =
      a * x0 + r * ((ω - r) * (E - 1) / D) - ((ω - r) * (E - 1) / D) ^ 2 / 2 := by
    rw [mul_add, mul_div_cancel₀ _ ha]; ring
  rw [hstep1, hax0]
  apply mul_right_cancel₀ (pow_ne_zero 2 hD)
  have h1 : (r * ((ω - r) * (E - 1) / D)) * D ^ 2 = r * ((ω - r) * (E - 1)) * D := by
    rw [sq, ← mul_assoc, mul_assoc r, div_mul_cancel₀ _ hD]
  have h2 : (((ω - r) * (E - 1) / D) ^ 2 / 2) * D ^ 2 = ((ω - r) * (E - 1)) ^ 2 / 2 := by
    rw [div_pow, div_div, mul_comm (D ^ 2) 2, ← div_div, div_mul_cancel₀ _ (pow_ne_zero 2 hD)]
  have h3 : (2 * ω ^ 2 * c * E / D ^ 2) * D ^ 2 = 2 * ω ^ 2 * c * E :=
    div_mul_cancel₀ _ (pow_ne_zero 2 hD)
  rw [sub_mul, add_mul, h1, h2, h3]
  apply mul_right_cancel₀ (pow_ne_zero 2 hωr)
  have hDω : D * (ω + r) = (ω + r) + (ω - r) * E := by
    dsimp [D]; linear_combination E * hc
  have hD2 : D ^ 2 * (ω + r) ^ 2 = ((ω + r) + (ω - r) * E) ^ 2 := by
    rw [← mul_pow, hDω]
  linear_combination ((ω ^ 2 - r ^ 2) / 2) * hD2 +
    r * ((ω - r) * (E - 1)) * (ω + r) * hDω - 2 * ω ^ 2 * E * (ω + r) * hc

private lemma kindlmannClassical_explicit_hasDerivAt {a r x0 : ℝ} (ha : 0 < a) (hx0 : 0 < x0)
    (t : ℝ) :
    HasDerivAt (kindlmannClassicalH a r x0) (a * kindlmannClassicalX a r x0 t) t ∧
      HasDerivAt (kindlmannClassicalX a r x0)
        ((r - kindlmannClassicalH a r x0 t) * kindlmannClassicalX a r x0 t) t := by
  set ω : ℝ := Real.sqrt (r ^ 2 + 2 * a * x0)
  obtain ⟨hω_sq, hω_gt_r, hω_gt_neg_r, hω_pos⟩ := omega_bounds (r := r) ha hx0
  have hωr_pos : 0 < ω + r := by linarith
  set c : ℝ := (ω - r) / (ω + r)
  have hc_pos : 0 < c := div_pos (sub_pos.mpr hω_gt_r) hωr_pos
  have hdenom_pos : ∀ s : ℝ, 0 < 1 + c * Real.exp (ω * s) := fun s ↦ by
    have : 0 < c * Real.exp (ω * s) := mul_pos hc_pos (Real.exp_pos _)
    linarith
  have hdenom_ne : ∀ s : ℝ, 1 + c * Real.exp (ω * s) ≠ 0 := fun s ↦ ne_of_gt (hdenom_pos s)
  have hh_deriv : HasDerivAt (kindlmannClassicalH a r x0) (a * kindlmannClassicalX a r x0 t) t := by
    have hexp : HasDerivAt (fun s ↦ Real.exp (ω * s)) (ω * Real.exp (ω * t)) t := by
      have hm : HasDerivAt (fun s ↦ ω * s) ω t := by
        simpa using (hasDerivAt_id t).const_mul ω
      simpa [Function.comp_def, mul_comm] using (Real.hasDerivAt_exp (ω * t)).comp t hm
    have hnum : HasDerivAt (fun s ↦ (ω - r) * (Real.exp (ω * s) - 1))
        ((ω - r) * (ω * Real.exp (ω * t))) t :=
      (hexp.sub_const 1).const_mul (ω - r)
    have hden : HasDerivAt (fun s ↦ 1 + c * Real.exp (ω * s))
        (c * (ω * Real.exp (ω * t))) t :=
      (hexp.const_mul c).const_add 1
    have hquot := hnum.div hden (hdenom_ne t)
    have hfun : ((fun s ↦ (ω - r) * (Real.exp (ω * s) - 1)) /
        fun s ↦ 1 + c * Real.exp (ω * s)) = kindlmannClassicalH a r x0 := by
      ext s; simp [kindlmannClassicalH_def, ω, c]
    rw [hfun] at hquot
    convert hquot using 1
    have hq_val : kindlmannClassicalH a r x0 t =
        (ω - r) * (Real.exp (ω * t) - 1) / (1 + c * Real.exp (ω * t)) := by
      simp [kindlmannClassicalH_def, ω, c]
    rw [kindlmannClassicalX_def, hq_val]
    have hd_ne := hdenom_ne t
    have ha_ne := ne_of_gt ha
    have hωr_ne : ω + r ≠ 0 := ne_of_gt hωr_pos
    have hax0 : a * x0 = (ω ^ 2 - r ^ 2) / 2 := by linarith
    have hid := kindlmann_alg_id ha_ne hωr_ne hax0 hd_ne
    rw [hid]
    apply mul_right_cancel₀ (pow_ne_zero 2 hd_ne)
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 hd_ne), div_mul_cancel₀ _ (pow_ne_zero 2 hd_ne)]
    have hc_mul : c * (ω + r) = ω - r := div_mul_cancel₀ _ hωr_ne
    apply mul_right_cancel₀ hωr_ne
    linear_combination (2 * ω ^ 2 * Real.exp (ω * t) - (ω - r) * (ω * Real.exp (ω * t))) * hc_mul
  have hx_deriv : HasDerivAt (kindlmannClassicalX a r x0)
      ((r - kindlmannClassicalH a r x0 t) * kindlmannClassicalX a r x0 t) t := by
    have hsq : HasDerivAt (fun s ↦ kindlmannClassicalH a r x0 s ^ 2)
        (2 * kindlmannClassicalH a r x0 t * (a * kindlmannClassicalX a r x0 t)) t := by
      convert hh_deriv.mul hh_deriv using 1
      · ext s; exact sq _
      · ring
    have hcomb : HasDerivAt (kindlmannClassicalX a r x0)
        (0 + (r * (a * kindlmannClassicalX a r x0 t) -
          2 * kindlmannClassicalH a r x0 t * (a * kindlmannClassicalX a r x0 t) / 2) / a) t := by
      unfold kindlmannClassicalX
      exact (hasDerivAt_const t x0).add
        (((hh_deriv.const_mul r).sub (hsq.div_const 2)).div_const a)
    convert hcomb using 1
    have ha_ne := ne_of_gt ha
    field_simp
    ring
  exact ⟨hh_deriv, hx_deriv⟩

/-- Explicit closed-form solution properties of `(kindlmannClassicalH, kindlmannClassicalX)` for
$a > 0$, $x_0 > 0$, and arbitrary $r \in \mathbb{R}$, including uniform forward bounds on
$[0, \infty)$. -/
theorem kindlmannClassical_explicit_isSol {a r x0 T : ℝ} (ha : 0 < a) (hx0 : 0 < x0)
    (hT : 0 < T) :
    IsKindlmannClassicalSol a r x0 (kindlmannClassicalH a r x0) (kindlmannClassicalX a r x0) T ∧
      (∀ t ≥ 0, 0 < kindlmannClassicalX a r x0 t ∧ 0 ≤ kindlmannClassicalH a r x0 t ∧
        kindlmannClassicalH a r x0 t ≤ Real.sqrt (r ^ 2 + 2 * a * x0) + r ∧
        kindlmannClassicalX a r x0 t ≤ x0 + r ^ 2 / (2 * a)) := by
  have hd := kindlmannClassical_explicit_hasDerivAt (r := r) ha hx0
  have hh_cont : Continuous (kindlmannClassicalH a r x0) :=
    continuous_iff_continuousAt.mpr fun t ↦ (hd t).1.continuousAt
  have hx_cont : Continuous (kindlmannClassicalX a r x0) :=
    continuous_iff_continuousAt.mpr fun t ↦ (hd t).2.continuousAt
  have hh0 : kindlmannClassicalH a r x0 0 = 0 := by simp [kindlmannClassicalH_def]
  have hx0' : kindlmannClassicalX a r x0 0 = x0 := by simp [kindlmannClassicalX_def, hh0]
  have hsol : IsKindlmannClassicalSol a r x0 (kindlmannClassicalH a r x0)
      (kindlmannClassicalX a r x0) T :=
    (isKindlmannClassicalSol_def _ _ _ _ _ _).mpr
      ⟨hT, hh0, hx0', hh_cont.continuousOn, hx_cont.continuousOn,
        fun t _ ↦ ⟨(hd t).1.hasDerivWithinAt, (hd t).2.hasDerivWithinAt⟩⟩
  refine ⟨hsol, fun t ht ↦ ?_⟩
  set ω : ℝ := Real.sqrt (r ^ 2 + 2 * a * x0)
  obtain ⟨hω_sq, hω_gt_r, hω_gt_neg_r, hω_pos⟩ := omega_bounds (r := r) ha hx0
  have hωr_pos : 0 < ω + r := by linarith
  set c : ℝ := (ω - r) / (ω + r)
  have hc_pos : 0 < c := div_pos (sub_pos.mpr hω_gt_r) hωr_pos
  set E : ℝ := Real.exp (ω * t)
  have hE_ge : 1 ≤ E := Real.one_le_exp (mul_nonneg (le_of_lt hω_pos) ht)
  have hE_pos : 0 < E := Real.exp_pos _
  have hd_pos : 0 < 1 + c * E := by
    have : 0 < c * E := mul_pos hc_pos hE_pos
    linarith
  have hd_ne : 1 + c * E ≠ 0 := ne_of_gt hd_pos
  have hq_val : kindlmannClassicalH a r x0 t = (ω - r) * (E - 1) / (1 + c * E) := by
    simp [kindlmannClassicalH_def, ω, c, E]
  have hh_nonneg : 0 ≤ kindlmannClassicalH a r x0 t := by
    rw [hq_val]
    exact div_nonneg (mul_nonneg (sub_nonneg.mpr (le_of_lt hω_gt_r)) (sub_nonneg.mpr hE_ge))
      (le_of_lt hd_pos)
  have hh_le : kindlmannClassicalH a r x0 t ≤ ω + r := by
    rw [hq_val, div_le_iff₀ hd_pos]
    have hc_mul : (ω + r) * c = ω - r := by
      dsimp [c]; field_simp [ne_of_gt hωr_pos]
    nlinarith [hc_mul, hωr_pos, hω_gt_r]
  have hx_pos : 0 < kindlmannClassicalX a r x0 t := by
    have hax_pos : 0 < a * kindlmannClassicalX a r x0 t := by
      rw [kindlmannClassicalX_def, hq_val]
      have ha_ne := ne_of_gt ha
      have hωr_ne : ω + r ≠ 0 := ne_of_gt hωr_pos
      have hax0 : a * x0 = (ω ^ 2 - r ^ 2) / 2 := by linarith
      have hnum_pos : 0 < 2 * ω ^ 2 * c * E := by positivity
      rw [kindlmann_alg_id ha_ne hωr_ne hax0 hd_ne]
      exact div_pos hnum_pos (sq_pos_of_pos hd_pos)
    exact pos_of_mul_pos_right hax_pos (le_of_lt ha)
  have hx_le : kindlmannClassicalX a r x0 t ≤ x0 + r ^ 2 / (2 * a) := by
    rw [kindlmannClassicalX_def]
    have hsq : 0 ≤ (kindlmannClassicalH a r x0 t - r) ^ 2 := sq_nonneg _
    have hquad : r * kindlmannClassicalH a r x0 t - kindlmannClassicalH a r x0 t ^ 2 / 2 ≤
        r ^ 2 / 2 := by linarith
    have hdiv : (r * kindlmannClassicalH a r x0 t - kindlmannClassicalH a r x0 t ^ 2 / 2) / a ≤
        (r ^ 2 / 2) / a := div_le_div_of_nonneg_right hquad (le_of_lt ha)
    have hrw : (r ^ 2 / 2) / a = r ^ 2 / (2 * a) := by rw [div_div]
    linarith
  exact ⟨hx_pos, hh_nonneg, hh_le, hx_le⟩

/-- Global existence, positivity/non-negativity, and uniqueness on $[0, \infty)$ for the classical
Kindlmann boom-bust ODE system (`eq:cl1`, `sn-article.tex:154-160`), valid for arbitrary
$r \in \mathbb{R}$ whenever $a > 0$ and $x_0 > 0$. -/
theorem kindlmann_classical_global_solution {a r x0 : ℝ} (ha : 0 < a) (hx0 : 0 < x0) :
    ∃ h x : ℝ → ℝ,
      (∀ T > 0, IsKindlmannClassicalSol a r x0 h x T) ∧
      (∀ t ≥ 0, 0 < x t ∧ 0 ≤ h t) ∧
      (∀ T > 0, ∀ h' x', IsKindlmannClassicalSol a r x0 h' x' T →
        ∀ t ∈ Ico 0 T, h' t = h t ∧ x' t = x t) := by
  refine ⟨kindlmannClassicalH a r x0, kindlmannClassicalX a r x0, ?_, ?_, ?_⟩
  · intro T hT
    exact (kindlmannClassical_explicit_isSol (r := r) ha hx0 hT).1
  · intro t ht
    have hb := (kindlmannClassical_explicit_isSol (r := r) ha hx0 zero_lt_one).2 t ht
    exact ⟨hb.1, hb.2.1⟩
  · intro T hT h' x' hsol' t ht
    exact kindlmannClassical_unique ha hsol'
      (kindlmannClassical_explicit_isSol (r := r) ha hx0 hT).1 ht

/-! ### Shifted-Start Classical Kindlmann Solutions (`model:part2`) -/

/-- Shifted-start global existence, positivity, uniform boundedness, explicit closed form, and
uniqueness on $[t_0, \infty)$ for `IsKindlmannSolFrom` (`model:part2`, `sn-article.tex:617-622`),
valid for arbitrary $r, h_0, t_0 \in \mathbb{R}$ whenever $a > 0$ and $x_0 > 0$. -/
theorem kindlmannSolFrom_exists_unique_bounded {a r t0 h0 x0 : ℝ} (ha : 0 < a) (hx0 : 0 < x0) :
    let h := fun t ↦ h0 + kindlmannClassicalH a (r - h0) x0 (t - t0)
    let x := fun t ↦ kindlmannClassicalX a (r - h0) x0 (t - t0)
    IsKindlmannSolFrom a r t0 h0 x0 h x ∧
      (∀ t ≥ t0, 0 < x t ∧ h0 ≤ h t ∧
        h t ≤ h0 + Real.sqrt ((r - h0) ^ 2 + 2 * a * x0) + (r - h0) ∧
        x t ≤ x0 + (r - h0) ^ 2 / (2 * a)) ∧
      (∀ h' x', IsKindlmannSolFrom a r t0 h0 x0 h' x' →
        ∀ t ≥ t0, h' t = h t ∧ x' t = x t) := by
  dsimp only
  set h : ℝ → ℝ := fun t ↦ h0 + kindlmannClassicalH a (r - h0) x0 (t - t0)
  set x : ℝ → ℝ := fun t ↦ kindlmannClassicalX a (r - h0) x0 (t - t0)
  have hd_shift : ∀ t : ℝ, HasDerivAt h (a * x t) t ∧ HasDerivAt x ((r - h t) * x t) t := by
    intro t
    have hsub : HasDerivAt (fun s : ℝ ↦ s - t0) 1 t := (hasDerivAt_id t).sub_const t0
    obtain ⟨dh0, dx0⟩ := kindlmannClassical_explicit_hasDerivAt (r := r - h0) ha hx0 (t - t0)
    have dh1 : HasDerivAt (fun s ↦ kindlmannClassicalH a (r - h0) x0 (s - t0)) (a * x t) t := by
      have hcomp := dh0.comp t hsub
      simpa [Function.comp_def, x] using hcomp
    have dh : HasDerivAt h (a * x t) t := by
      simpa [h] using dh1.const_add h0
    have dx : HasDerivAt x ((r - h t) * x t) t := by
      have dx1 : HasDerivAt x ((r - h0 - kindlmannClassicalH a (r - h0) x0 (t - t0)) * x t) t := by
        have hcomp := dx0.comp t hsub
        simpa [Function.comp_def, x] using hcomp
      exact dx1.congr_deriv (by dsimp [h, x]; ring)
    exact ⟨dh, dx⟩
  have hsol : IsKindlmannSolFrom a r t0 h0 x0 h x := by
    rw [isKindlmannSolFrom_def]
    have hh_cont : Continuous h :=
      continuous_iff_continuousAt.mpr fun t ↦ (hd_shift t).1.continuousAt
    have hx_cont : Continuous x :=
      continuous_iff_continuousAt.mpr fun t ↦ (hd_shift t).2.continuousAt
    have hh_t0 : h t0 = h0 := by simp [h, kindlmannClassicalH_def]
    have hx_t0 : x t0 = x0 := by simp [x, kindlmannClassicalX_def, kindlmannClassicalH_def]
    exact ⟨hh_t0, hx_t0, hh_cont.continuousOn, hx_cont.continuousOn,
      fun t _ ↦ ⟨(hd_shift t).1.hasDerivWithinAt, (hd_shift t).2.hasDerivWithinAt⟩⟩
  have hbounds : ∀ t ≥ t0, 0 < x t ∧ h0 ≤ h t ∧
      h t ≤ h0 + Real.sqrt ((r - h0) ^ 2 + 2 * a * x0) + (r - h0) ∧
      x t ≤ x0 + (r - h0) ^ 2 / (2 * a) := by
    intro t ht
    have hb := (kindlmannClassical_explicit_isSol (r := r - h0) ha hx0 zero_lt_one).2
      (t - t0) (sub_nonneg.mpr ht)
    exact ⟨hb.1, by dsimp [h]; linarith [hb.2.1], by dsimp [h]; linarith [hb.2.2.1], hb.2.2.2⟩
  have huniq : ∀ h' x', IsKindlmannSolFrom a r t0 h0 x0 h' x' →
      ∀ t ≥ t0, h' t = h t ∧ x' t = x t := by
    intro h' x' hsol' t ht
    obtain ⟨hh0', hx0', hch', hcx', hderiv'⟩ := (isKindlmannSolFrom_def a r t0 h0 x0 h' x').mp hsol'
    let H' : ℝ → ℝ := fun s ↦ h' (t0 + s) - h0
    let X' : ℝ → ℝ := fun s ↦ x' (t0 + s)
    let T : ℝ := (t - t0) + 1
    have hT : 0 < T := by linarith
    have hsol_shift : IsKindlmannClassicalSol a (r - h0) x0 H' X' T := by
      rw [isKindlmannClassicalSol_def]
      have hmap : MapsTo (fun s : ℝ ↦ t0 + s) (Ico 0 T) (Ici t0) :=
        fun s hs ↦ mem_Ici.mpr (by linarith [hs.1])
      have hcont_add : ContinuousOn (fun s : ℝ ↦ t0 + s) (Ico 0 T) :=
        (continuous_const.add continuous_id).continuousOn
      refine ⟨hT, by simp [H', hh0'], by simp [X', hx0'],
        (hch'.comp hcont_add hmap).sub continuousOn_const, hcx'.comp hcont_add hmap,
        fun s hs ↦ ?_⟩
      obtain ⟨dh', dx'⟩ := hderiv' (t0 + s) (by linarith [hs.1])
      have hadd : HasDerivWithinAt (fun u : ℝ ↦ t0 + u) 1 (Ici 0) s := by
        simpa using (hasDerivWithinAt_id s (Ici 0)).const_add t0
      have hmap_ici : MapsTo (fun u : ℝ ↦ t0 + u) (Ici 0) (Ici t0) :=
        fun u hu ↦ mem_Ici.mpr (by linarith [mem_Ici.mp hu])
      have dh_comp : HasDerivWithinAt H' (a * X' s) (Ici 0) s := by
        have hcomp := (dh'.comp s hadd hmap_ici).sub_const h0
        simpa [Function.comp_def, H', X'] using hcomp
      have dx_comp : HasDerivWithinAt X' (((r - h0) - H' s) * X' s) (Ici 0) s := by
        have hcomp := dx'.comp s hadd hmap_ici
        have hdx : HasDerivWithinAt X' ((r - h' (t0 + s)) * x' (t0 + s)) (Ici 0) s := by
          simpa [Function.comp_def, X'] using hcomp
        exact hdx.congr_deriv (by dsimp [H', X']; ring)
      exact ⟨dh_comp, dx_comp⟩
    have heq := kindlmannClassical_unique ha hsol_shift
      (kindlmannClassical_explicit_isSol (r := r - h0) ha hx0 hT).1
      (t := t - t0) ⟨sub_nonneg.mpr ht, by dsimp [T]; linarith⟩
    have hh_eq : h' t = h t := by
      have h1 := heq.1
      dsimp [H', h] at h1 ⊢
      have hadd : t0 + (t - t0) = t := by ring
      rw [hadd] at h1
      linarith
    have hx_eq : x' t = x t := by
      have h2 := heq.2
      dsimp [X', x] at h2 ⊢
      have hadd : t0 + (t - t0) = t := by ring
      rwa [hadd] at h2
    exact ⟨hh_eq, hx_eq⟩
  exact ⟨hsol, hbounds, huniq⟩

end Papers.arxiv_2310_03058
