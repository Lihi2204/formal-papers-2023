module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Y. Mohamed, A. Ahmedou, M. S. B. Elemine Vall,
"Stability analysis of SIR and SIRS models with non monotone incidence function and various
mortality rates", arXiv:2304.12864 (v1), https://arxiv.org/abs/2304.12864v1. Original paper
copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2304_12864/README.md.
-/

public import PaperLib.Analysis.ODE.Bendixson
public import Papers.arxiv_2304_12864.SimplexWellPosedness

import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Dulac Multiplier and Bendixson–Dulac Curve Exclusion (`arXiv:2304.12864v1`)

Dulac multiplier $B(S, I) = \frac{1 + \alpha I^2}{\beta S I}$, exact divergence identity, strict
negativity on $\{S > 0,\; 0 < I < 1\}$, and Bendixson–Dulac exclusion of simple closed curves,
$C^1$ integral loops, and forward limit cycles in the biological simplex $D$ for the normalized
planar SIR model with non-monotone incidence $\frac{\beta S I}{1 + \alpha I^2}$ and differential
mortality rates $\mu_2, \mu_3$.

## Main declarations

* **Dulac multiplier**: `sirDulacMultiplier`, `sirDulacMultiplier_def`,
  `sirDulacMultiplier_zero_fst`, `sirDulacMultiplier_zero_snd`, `sirDulacMultiplier_pos`.
* **Planar divergence identities and negativity**: `planarDivergence_sirDulacMultiplier_eq`,
  `planarDivergence_sirDulacMultiplier_neg`,
  `planarDivergence_sirDulacMultiplier_neg_of_mem_sirBiologicalDomain`.
* **Bendixson–Dulac exclusion of closed curves and forward trajectories**:
  `not_simpleClosed_tangent_sirPlanarField`,
  `not_simpleClosed_tangent_sirPlanarField_of_mem_sirBiologicalDomain`,
  `not_simpleClosed_hasDerivAt_sirPlanarField`,
  `not_simpleClosed_isGlobalForwardODESol_sirPlanarField`.

## Source correspondence

* Source file: `Stability_Analysis_2023.tex` (`arXiv:2304.12864v1`).
* Section 6, Subsection 6.1: Dulac multiplier
  $B(S, I) = \frac{1 + \alpha I^2}{\beta S I}$, exact planar divergence identity
  $\frac{\partial (B f_1)}{\partial S} + \frac{\partial (B f_2)}{\partial I}$, strict negativity
  on $\{S > 0,\; 0 < I < 1\}$, and exclusion of simple closed tangent curves and periodic
  trajectories in $D$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2304_12864

open Filter Matrix MeasureTheory Metric ODE Set TauCeti Topology
open scoped NNReal

/-! ### Dulac Multiplier and Planar Divergence -/

/-- Dulac multiplier $B(S, I) = \frac{1 + \alpha I^2}{\beta S I}$ for the planar SIR vector field
on the positive quadrant. -/
noncomputable def sirDulacMultiplier (β α : ℝ) (p : ℝ × ℝ) : ℝ :=
  (1 + α * p.2 ^ 2) / (β * p.1 * p.2)

theorem sirDulacMultiplier_def (β α : ℝ) (p : ℝ × ℝ) :
    sirDulacMultiplier β α p = (1 + α * p.2 ^ 2) / (β * p.1 * p.2) := by rfl

@[simp, grind =] theorem sirDulacMultiplier_zero_fst (β α I : ℝ) :
    sirDulacMultiplier β α (0, I) = 0 := by
  simp [sirDulacMultiplier_def]

@[simp, grind =] theorem sirDulacMultiplier_zero_snd (β α S : ℝ) :
    sirDulacMultiplier β α (S, 0) = 0 := by
  simp [sirDulacMultiplier_def]

/-- Strict positivity of `sirDulacMultiplier` when $\beta > 0$, $\alpha > 0$, $S > 0$, and
$I > 0$. -/
theorem sirDulacMultiplier_pos {β α : ℝ} {p : ℝ × ℝ}
    (hβ : 0 < β) (hα : 0 < α) (hS : 0 < p.1) (hI : 0 < p.2) :
    0 < sirDulacMultiplier β α p := by
  rw [sirDulacMultiplier_def]
  exact div_pos (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hα.le (sq_nonneg p.2)))
    (mul_pos (mul_pos hβ hS) hI)

private lemma hasDerivAt_sirDulacMultiplier_fst {μ₂ μ₃ γ β α S I : ℝ}
    (hβ : β ≠ 0) (hα : 0 < α) (hS : S ≠ 0) (hI : I ≠ 0) :
    HasDerivAt
      (fun s ↦ sirDulacMultiplier β α (s, I) * (sirPlanarField μ₂ μ₃ γ β α (s, I)).1)
      (-μ₂ * (1 + α * I ^ 2) / (β * S ^ 2) +
        μ₃ * (1 + α * I ^ 2) / (β * S ^ 2) * (1 - 1 / I)) S := by
  have hden : 1 + α * I ^ 2 ≠ 0 :=
    (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hα.le (sq_nonneg I))).ne'
  let A : ℝ := (1 + α * I ^ 2) * (μ₃ + (μ₂ - μ₃) * I) / (β * I)
  let C : ℝ := -μ₃ * (1 + α * I ^ 2) / (β * I) - 1
  have hbase : HasDerivAt (fun s : ℝ ↦ A * s⁻¹ + C) (-A / S ^ 2) S :=
    (((hasDerivAt_inv hS).const_mul A).add_const C).congr_deriv (by ring)
  have hev : (fun s ↦ sirDulacMultiplier β α (s, I) * (sirPlanarField μ₂ μ₃ γ β α (s, I)).1) =ᶠ[𝓝 S]
      (fun s : ℝ ↦ A * s⁻¹ + C) := by
    filter_upwards [compl_singleton_mem_nhds hS] with s hs
    have hs0 : s ≠ 0 := hs
    rw [sirDulacMultiplier_def, sirPlanarField_fst]
    dsimp [A, C]
    field_simp [hβ, hs0, hI, hden]
    ring
  refine (hbase.congr_of_eventuallyEq hev).congr_deriv ?_
  dsimp [A]
  field_simp [hβ, hS, hI]
  ring

private lemma hasDerivAt_sirDulacMultiplier_snd {μ₂ μ₃ γ β α S I : ℝ}
    (hβ : β ≠ 0) (hα : 0 < α) (hS : S ≠ 0) (hI : I ≠ 0) :
    HasDerivAt
      (fun i ↦ sirDulacMultiplier β α (S, i) * (sirPlanarField μ₂ μ₃ γ β α (S, i)).2)
      (-2 * α * I * (μ₂ + γ) / (β * S)) I := by
  have hsq : HasDerivAt (fun i : ℝ ↦ i ^ 2) (2 * I) I := by
    simpa using (hasDerivAt_pow 2 I).congr_deriv (by ring)
  have hpoly : HasDerivAt (fun i : ℝ ↦ 1 - (μ₂ + γ) * (1 + α * i ^ 2) / (β * S))
      (-2 * α * I * (μ₂ + γ) / (β * S)) I := by
    have h1 := ((hsq.const_mul α).const_add 1).const_mul (μ₂ + γ)
    have h2 := (h1.div_const (β * S)).const_sub 1
    exact h2.congr_deriv (by ring)
  have hev : (fun i ↦ sirDulacMultiplier β α (S, i) * (sirPlanarField μ₂ μ₃ γ β α (S, i)).2) =ᶠ[𝓝 I]
      (fun i : ℝ ↦ 1 - (μ₂ + γ) * (1 + α * i ^ 2) / (β * S)) := by
    filter_upwards [compl_singleton_mem_nhds hI] with i hi
    have hi0 : i ≠ 0 := hi
    have hden : 1 + α * i ^ 2 ≠ 0 :=
      (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hα.le (sq_nonneg i))).ne'
    rw [sirDulacMultiplier_def, sirPlanarField_snd]
    field_simp [hβ, hS, hi0, hden]
  exact hpoly.congr_of_eventuallyEq hev

/-- Exact Dulac divergence identity for `sirDulacMultiplier` and `sirPlanarField` when
$\beta \ne 0$, $\alpha > 0$, $S \ne 0$, and $I \ne 0$:
$$\frac{\partial (B f_1)}{\partial S}(S, I) + \frac{\partial (B f_2)}{\partial I}(S, I)
  = -\frac{\mu_2 (1 + \alpha I^2)}{\beta S^2} - \frac{2 \alpha I (\mu_2 + \gamma)}{\beta S}
    + \frac{\mu_3 (1 + \alpha I^2)}{\beta S^2}\left(1 - \frac{1}{I}\right).$$ -/
theorem planarDivergence_sirDulacMultiplier_eq {μ₂ μ₃ γ β α S I : ℝ}
    (hβ : β ≠ 0) (hα : 0 < α) (hS : S ≠ 0) (hI : I ≠ 0) :
    planarDivergence
      (fun s i ↦ sirDulacMultiplier β α (s, i) * (sirPlanarField μ₂ μ₃ γ β α (s, i)).1)
      (fun s i ↦ sirDulacMultiplier β α (s, i) * (sirPlanarField μ₂ μ₃ γ β α (s, i)).2)
      S I =
      -μ₂ * (1 + α * I ^ 2) / (β * S ^ 2) - 2 * α * I * (μ₂ + γ) / (β * S) +
        μ₃ * (1 + α * I ^ 2) / (β * S ^ 2) * (1 - 1 / I) := by
  rw [planarDivergence_eq_add
    (hasDerivAt_sirDulacMultiplier_fst hβ hα hS hI)
    (hasDerivAt_sirDulacMultiplier_snd hβ hα hS hI)]
  ring

/-- Strict negativity of the Dulac divergence on the strip $\{S > 0,\; 0 < I < 1\}$ for
$\mu_2 \ge 0$, $\mu_3 > 0$, $\gamma \ge 0$, $\beta > 0$, and $\alpha > 0$. -/
theorem planarDivergence_sirDulacMultiplier_neg {μ₂ μ₃ γ β α S I : ℝ}
    (hμ₂ : 0 ≤ μ₂) (hμ₃ : 0 < μ₃) (hγ : 0 ≤ γ) (hβ : 0 < β) (hα : 0 < α)
    (hS : 0 < S) (hI : 0 < I) (hI1 : I < 1) :
    planarDivergence
      (fun s i ↦ sirDulacMultiplier β α (s, i) * (sirPlanarField μ₂ μ₃ γ β α (s, i)).1)
      (fun s i ↦ sirDulacMultiplier β α (s, i) * (sirPlanarField μ₂ μ₃ γ β α (s, i)).2)
      S I < 0 := by
  rw [planarDivergence_sirDulacMultiplier_eq hβ.ne' hα hS.ne' hI.ne']
  have hden1 : 0 < 1 + α * I ^ 2 :=
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hα.le (sq_nonneg I))
  have ht1 : -μ₂ * (1 + α * I ^ 2) / (β * S ^ 2) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hμ₂) hden1.le) (by positivity)
  have ht2 : 0 ≤ 2 * α * I * (μ₂ + γ) / (β * S) := by positivity
  have hinv : 1 < 1 / I := one_lt_one_div hI hI1
  have ht3 : μ₃ * (1 + α * I ^ 2) / (β * S ^ 2) * (1 - 1 / I) < 0 :=
    mul_neg_of_pos_of_neg (by positivity) (by linarith)
  linarith

/-- Strict negativity of the Dulac divergence at every point $p = (S, I)$ in the biological simplex
$D$ with $S > 0$ and $I > 0$ (for $\mu_2 \ge 0$, $\mu_3 > 0$, $\gamma \ge 0$, $\beta > 0$, and
$\alpha > 0$). -/
theorem planarDivergence_sirDulacMultiplier_neg_of_mem_sirBiologicalDomain
    {μ₂ μ₃ γ β α : ℝ} {p : ℝ × ℝ}
    (hμ₂ : 0 ≤ μ₂) (hμ₃ : 0 < μ₃) (hγ : 0 ≤ γ) (hβ : 0 < β) (hα : 0 < α)
    (hp : p ∈ sirBiologicalDomain) (hS : 0 < p.1) (hI : 0 < p.2) :
    planarDivergence
      (fun s i ↦ sirDulacMultiplier β α (s, i) * (sirPlanarField μ₂ μ₃ γ β α (s, i)).1)
      (fun s i ↦ sirDulacMultiplier β α (s, i) * (sirPlanarField μ₂ μ₃ γ β α (s, i)).2)
      p.1 p.2 < 0 := by
  have hp_sum : p.1 + p.2 ≤ 1 := (mem_sirBiologicalDomain_iff.mp hp).2.2
  exact planarDivergence_sirDulacMultiplier_neg hμ₂ hμ₃ hγ hβ hα hS hI (by linarith)

/-! ### Bendixson–Dulac Exclusion of Simple Closed Curves and Forward Trajectories -/

private lemma fderiv_complex_one_eq_deriv_re {F : ℂ → ℝ} {z : ℂ} (hF : DifferentiableAt ℝ F z) :
    fderiv ℝ F z 1 = deriv (fun s : ℝ ↦ F ((s : ℂ) + (z.im : ℂ) * Complex.I)) z.re := by
  have hι : HasDerivAt (fun s : ℝ ↦ (s : ℂ) + (z.im : ℂ) * Complex.I) 1 z.re := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := z.re)).add_const ((z.im : ℂ) * Complex.I)
  have hFz : HasFDerivAt F (fderiv ℝ F z) ((z.re : ℂ) + (z.im : ℂ) * Complex.I) := by
    rw [Complex.re_add_im]
    exact hF.hasFDerivAt
  exact (hFz.comp_hasDerivAt z.re hι).deriv.symm

private lemma fderiv_complex_I_eq_deriv_im {F : ℂ → ℝ} {z : ℂ} (hF : DifferentiableAt ℝ F z) :
    fderiv ℝ F z Complex.I = deriv (fun i : ℝ ↦ F ((z.re : ℂ) + (i : ℂ) * Complex.I)) z.im := by
  have hι : HasDerivAt (fun i : ℝ ↦ (z.re : ℂ) + (i : ℂ) * Complex.I) Complex.I z.im := by
    simpa using
      ((Complex.ofRealCLM.hasDerivAt (x := z.im)).mul_const Complex.I).const_add (z.re : ℂ)
  have hFz : HasFDerivAt F (fderiv ℝ F z) ((z.re : ℂ) + (z.im : ℂ) * Complex.I) := by
    rw [Complex.re_add_im]
    exact hF.hasFDerivAt
  exact (hFz.comp_hasDerivAt z.im hι).deriv.symm

/-- **Bendixson–Dulac Jordan curve exclusion for `sirPlanarField`**: for $\mu_2 \ge 0$,
$\mu_3 > 0$, $\gamma \ge 0$, $\beta > 0$, and $\alpha > 0$, no simple closed absolutely continuous
planar curve $c : \mathbb{R} \to \mathbb{C}$ on $[a, b]$ ($a < b$) whose filled hull lies in the
open strip $\{z \in \mathbb{C} \mid 0 < \mathrm{Re}(z) \land 0 < \mathrm{Im}(z) \land
\mathrm{Im}(z) < 1\}$ is tangent to `sirPlanarField` almost everywhere on $(a, b)$. -/
theorem not_simpleClosed_tangent_sirPlanarField
    {μ₂ μ₃ γ β α a b : ℝ} {c : ℝ → ℂ}
    (hμ₂ : 0 ≤ μ₂) (hμ₃ : 0 < μ₃) (hγ : 0 ≤ γ) (hβ : 0 < β) (hα : 0 < α)
    (hab : a < b) (hc : AbsolutelyContinuousOnInterval c a b)
    (hclosed : c a = c b) (hinj : InjOn c (Ico a b))
    (hregion : filledHull (c '' uIcc a b) ⊆ {z : ℂ | 0 < z.re ∧ 0 < z.im ∧ z.im < 1}) :
    ¬ (∀ᵐ t ∂volume.restrict (Ioo a b),
        (sirPlanarField μ₂ μ₃ γ β α ((c t).re, (c t).im)).1 * (deriv c t).im -
          (sirPlanarField μ₂ μ₃ γ β α ((c t).re, (c t).im)).2 * (deriv c t).re = 0) := by
  let U : Set ℂ := {z : ℂ | 0 < z.re ∧ 0 < z.im ∧ z.im < 1}
  have hU : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      ((isOpen_lt continuous_const Complex.continuous_im).inter
        (isOpen_lt Complex.continuous_im continuous_const))
  let pairCLM : ℂ →L[ℝ] (ℝ × ℝ) := Complex.reCLM.prod Complex.imCLM
  have hfield_smooth : ContDiff ℝ ⊤ (fun z : ℂ ↦ sirPlanarField μ₂ μ₃ γ β α (z.re, z.im)) :=
    (contDiff_sirPlanarField hα).comp pairCLM.contDiff
  let B : ℂ → ℝ := fun z ↦ sirDulacMultiplier β α (z.re, z.im)
  let X : ℂ → ℝ := fun z ↦ (sirPlanarField μ₂ μ₃ γ β α (z.re, z.im)).1
  let Y : ℂ → ℝ := fun z ↦ (sirPlanarField μ₂ μ₃ γ β α (z.re, z.im)).2
  have hX : ContDiffOn ℝ 1 X U :=
    ((contDiff_fst.comp hfield_smooth).of_le le_top).contDiffOn
  have hY : ContDiffOn ℝ 1 Y U :=
    ((contDiff_snd.comp hfield_smooth).of_le le_top).contDiffOn
  have hB : ContDiffOn ℝ 1 B U := by
    have heq : B = fun z : ℂ ↦ (1 + α * z.im ^ 2) / (β * z.re * z.im) := by
      ext z; exact sirDulacMultiplier_def β α (z.re, z.im)
    rw [heq]
    exact (contDiffOn_const.add
      (contDiffOn_const.mul (Complex.imCLM.contDiff.contDiffOn.pow 2))).div
      ((contDiffOn_const.mul Complex.reCLM.contDiff.contDiffOn).mul
        Complex.imCLM.contDiff.contDiffOn)
      fun z hz ↦ (mul_pos (mul_pos hβ hz.1) hz.2.1).ne'
  refine not_simpleClosed_tangent_of_mul_div_neg hU hB hX hY (fun z hz ↦ ?_)
    hab hc hclosed hinj hregion
  have hdBX : DifferentiableAt ℝ (fun w ↦ B w * X w) z :=
    ((hB.mul hX).contDiffAt (hU.mem_nhds hz)).differentiableAt one_ne_zero
  have hdBY : DifferentiableAt ℝ (fun w ↦ B w * Y w) z :=
    ((hB.mul hY).contDiffAt (hU.mem_nhds hz)).differentiableAt one_ne_zero
  rw [fderiv_complex_one_eq_deriv_re hdBX, fderiv_complex_I_eq_deriv_im hdBY]
  have heq1 : (fun s : ℝ ↦ B ((s : ℂ) + (z.im : ℂ) * Complex.I) *
        X ((s : ℂ) + (z.im : ℂ) * Complex.I)) =
      (fun s : ℝ ↦ sirDulacMultiplier β α (s, z.im) *
        (sirPlanarField μ₂ μ₃ γ β α (s, z.im)).1) := by
    ext s; simp [B, X]
  have heq2 : (fun i : ℝ ↦ B ((z.re : ℂ) + (i : ℂ) * Complex.I) *
        Y ((z.re : ℂ) + (i : ℂ) * Complex.I)) =
      (fun i : ℝ ↦ sirDulacMultiplier β α (z.re, i) *
        (sirPlanarField μ₂ μ₃ γ β α (z.re, i)).2) := by
    ext i; simp [B, Y]
  rw [heq1, heq2, ← planarDivergence_def
    (fun s i ↦ sirDulacMultiplier β α (s, i) * (sirPlanarField μ₂ μ₃ γ β α (s, i)).1)
    (fun s i ↦ sirDulacMultiplier β α (s, i) * (sirPlanarField μ₂ μ₃ γ β α (s, i)).2) z.re z.im]
  exact planarDivergence_sirDulacMultiplier_neg hμ₂ hμ₃ hγ hβ hα hz.1 hz.2.1 hz.2.2

private lemma filledHull_subset_strip_of_continuousOn {a b : ℝ} {c : ℝ → ℂ}
    (hc_cont : ContinuousOn c (uIcc a b))
    (htrace : ∀ t ∈ uIcc a b, 0 < (c t).re ∧ 0 < (c t).im ∧ (c t).im < 1) :
    filledHull (c '' uIcc a b) ⊆ {z : ℂ | 0 < z.re ∧ 0 < z.im ∧ z.im < 1} := by
  let K : Set ℂ := c '' uIcc a b
  have hK_ne : K.Nonempty := ⟨c a, a, left_mem_uIcc, rfl⟩
  have hK_cpt : IsCompact K := isCompact_uIcc.image_of_continuousOn hc_cont
  obtain ⟨_, ⟨t₁, ht₁, rfl⟩, hz₁_min⟩ :=
    hK_cpt.exists_isMinOn hK_ne Complex.continuous_re.continuousOn
  obtain ⟨_, ⟨t₂, ht₂, rfl⟩, hz₂_min⟩ :=
    hK_cpt.exists_isMinOn hK_ne Complex.continuous_im.continuousOn
  obtain ⟨_, ⟨t₃, ht₃, rfl⟩, hz₃_max⟩ :=
    hK_cpt.exists_isMaxOn hK_ne Complex.continuous_im.continuousOn
  let S : Set ℂ := {z : ℂ | (c t₁).re ≤ z.re ∧ (c t₂).im ≤ z.im ∧ z.im ≤ (c t₃).im}
  have hKS : K ⊆ S := fun z hz ↦
    ⟨isMinOn_iff.mp hz₁_min z hz, isMinOn_iff.mp hz₂_min z hz, isMaxOn_iff.mp hz₃_max z hz⟩
  have hS_closed : IsClosed S :=
    (isClosed_le continuous_const Complex.continuous_re).inter
      ((isClosed_le continuous_const Complex.continuous_im).inter
        (isClosed_le Complex.continuous_im continuous_const))
  have hS_conv : Convex ℝ S := by
    rintro u ⟨hu1, hu2, hu3⟩ v ⟨hv1, hv2, hv3⟩ p q hp hq hpq
    change (c t₁).re ≤ (p • u + q • v).re ∧ (c t₂).im ≤ (p • u + q • v).im ∧
      (p • u + q • v).im ≤ (c t₃).im
    simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.mul_im, add_zero]
    exact ⟨by calc (c t₁).re = (p + q) * (c t₁).re := by rw [hpq, one_mul]
        _ = p * (c t₁).re + q * (c t₁).re := add_mul p q _
        _ ≤ p * u.re + q * v.re :=
          add_le_add (mul_le_mul_of_nonneg_left hu1 hp) (mul_le_mul_of_nonneg_left hv1 hq),
      by calc (c t₂).im = (p + q) * (c t₂).im := by rw [hpq, one_mul]
        _ = p * (c t₂).im + q * (c t₂).im := add_mul p q _
        _ ≤ p * u.im + q * v.im :=
          add_le_add (mul_le_mul_of_nonneg_left hu2 hp) (mul_le_mul_of_nonneg_left hv2 hq),
      by calc p * u.im + q * v.im ≤ p * (c t₃).im + q * (c t₃).im :=
          add_le_add (mul_le_mul_of_nonneg_left hu3 hp) (mul_le_mul_of_nonneg_left hv3 hq)
        _ = (p + q) * (c t₃).im := (add_mul p q _).symm
        _ = (c t₃).im := by rw [hpq, one_mul]⟩
  have hsub : filledHull K ⊆ S :=
    (filledHull_subset_closedConvexHull hK_ne).trans (closedConvexHull_min hKS hS_conv hS_closed)
  have hre_pos : 0 < (c t₁).re := (htrace t₁ ht₁).1
  have him_pos : 0 < (c t₂).im := (htrace t₂ ht₂).2.1
  have him_lt : (c t₃).im < 1 := (htrace t₃ ht₃).2.2
  exact hsub.trans fun z ⟨hz1, hz2, hz3⟩ ↦
    ⟨hre_pos.trans_le hz1, him_pos.trans_le hz2, hz3.trans_lt him_lt⟩

/-- **Bendixson–Dulac exclusion in the positive biological region**: if a simple closed absolutely
continuous curve $c : \mathbb{R} \to \mathbb{C}$ on $[a, b]$ ($a < b$) has trace inside
$D \cap \{\mathrm{Re}(z) > 0,\; \mathrm{Im}(z) > 0\}$, then $c$ cannot be tangent to
`sirPlanarField` almost everywhere on $(a, b)$. -/
theorem not_simpleClosed_tangent_sirPlanarField_of_mem_sirBiologicalDomain
    {μ₂ μ₃ γ β α a b : ℝ} {c : ℝ → ℂ}
    (hμ₂ : 0 ≤ μ₂) (hμ₃ : 0 < μ₃) (hγ : 0 ≤ γ) (hβ : 0 < β) (hα : 0 < α)
    (hab : a < b) (hc : AbsolutelyContinuousOnInterval c a b)
    (hclosed : c a = c b) (hinj : InjOn c (Ico a b))
    (hmem : ∀ t ∈ uIcc a b,
      ((c t).re, (c t).im) ∈ sirBiologicalDomain ∧ 0 < (c t).re ∧ 0 < (c t).im) :
    ¬ (∀ᵐ t ∂volume.restrict (Ioo a b),
        (sirPlanarField μ₂ μ₃ γ β α ((c t).re, (c t).im)).1 * (deriv c t).im -
          (sirPlanarField μ₂ μ₃ γ β α ((c t).re, (c t).im)).2 * (deriv c t).re = 0) :=
  not_simpleClosed_tangent_sirPlanarField hμ₂ hμ₃ hγ hβ hα hab hc hclosed hinj
    (filledHull_subset_strip_of_continuousOn hc.continuousOn fun t ht ↦ by
      obtain ⟨hD, hre, him⟩ := hmem t ht
      have hsum : (c t).re + (c t).im ≤ 1 := (mem_sirBiologicalDomain_iff.mp hD).2.2
      exact ⟨hre, him, by linarith⟩)

private lemma ofReal_add_mul_I_eq_mk (a b : ℝ) : (a : ℂ) + (b : ℂ) * Complex.I = ⟨a, b⟩ := by
  apply Complex.ext <;> simp

private lemma hasDerivAt_pairComplex {v : ℝ × ℝ} {f : ℝ → ℝ × ℝ} {t : ℝ}
    (hf : HasDerivAt f v t) :
    HasDerivAt (fun s ↦ (⟨(f s).1, (f s).2⟩ : ℂ)) ⟨v.1, v.2⟩ t := by
  have hd1 := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hf
  have hd2 := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hf
  have hsum : HasDerivAt (fun s ↦ ((f s).1 : ℂ) + ((f s).2 : ℂ) * Complex.I)
      ((v.1 : ℂ) + (v.2 : ℂ) * Complex.I) t :=
    (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hd1).add
      ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hd2).mul_const Complex.I)
  simpa only [ofReal_add_mul_I_eq_mk] using hsum

private lemma hasDerivWithinAt_pairComplex {v : ℝ × ℝ} {f : ℝ → ℝ × ℝ} {s : Set ℝ} {t : ℝ}
    (hf : HasDerivWithinAt f v s t) :
    HasDerivWithinAt (fun r ↦ (⟨(f r).1, (f r).2⟩ : ℂ)) ⟨v.1, v.2⟩ s t := by
  have hd1 := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t hf
  have hd2 := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t hf
  have hsum : HasDerivWithinAt (fun r ↦ ((f r).1 : ℂ) + ((f r).2 : ℂ) * Complex.I)
      ((v.1 : ℂ) + (v.2 : ℂ) * Complex.I) s t :=
    (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivWithinAt t hd1).add
      ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivWithinAt t hd2).mul_const Complex.I)
  simpa only [ofReal_add_mul_I_eq_mk] using hsum

/-- **Closed $C^1$ integral curve exclusion in the positive biological region**: no simple closed
trajectory $(S, I)$ on $[a, b]$ ($a < b$) lying in $D$ with $S(t) > 0$ and $I(t) > 0$ can satisfy
$(S'(t), I'(t)) = f(S(t), I(t))$ on $[a, b]$. -/
theorem not_simpleClosed_hasDerivAt_sirPlanarField
    {μ₂ μ₃ γ β α a b : ℝ} {x : ℝ → ℝ × ℝ}
    (hμ₂ : 0 ≤ μ₂) (hμ₃ : 0 < μ₃) (hγ : 0 ≤ γ) (hβ : 0 < β) (hα : 0 < α)
    (hab : a < b) (hclosed : x a = x b) (hinj : InjOn x (Ico a b))
    (hmem : ∀ t ∈ Icc a b, x t ∈ sirBiologicalDomain ∧ 0 < (x t).1 ∧ 0 < (x t).2) :
    ¬ (∀ t ∈ Icc a b, HasDerivAt x (sirPlanarField μ₂ μ₃ γ β α (x t)) t) := by
  intro hderiv
  have hcont_x : ContinuousOn x (Icc a b) :=
    fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt
  have hcont_f : ContinuousOn (fun t ↦ sirPlanarField μ₂ μ₃ γ β α (x t)) (Icc a b) :=
    (contDiff_sirPlanarField hα).continuous.comp_continuousOn hcont_x
  have hcoord : ∀ t ∈ Icc a b,
      HasDerivAt (fun s ↦ (x s).1) (sirPlanarField μ₂ μ₃ γ β α (x t)).1 t ∧
      HasDerivAt (fun s ↦ (x s).2) (sirPlanarField μ₂ μ₃ γ β α (x t)).2 t := fun t ht ↦
    ⟨(ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hderiv t ht),
     (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hderiv t ht)⟩
  let c : ℝ → ℂ := fun t ↦ ⟨(x t).1, (x t).2⟩
  have hc : AbsolutelyContinuousOnInterval c a b :=
    absolutelyContinuousOnInterval_mk_complex_of_hasDerivAt hab.le hcoord
      (continuous_fst.comp_continuousOn hcont_f) (continuous_snd.comp_continuousOn hcont_f)
  refine not_simpleClosed_tangent_sirPlanarField_of_mem_sirBiologicalDomain
    hμ₂ hμ₃ hγ hβ hα hab hc
    (Complex.ext (congrArg Prod.fst hclosed) (congrArg Prod.snd hclosed))
    (fun s hs t ht heq ↦ hinj hs ht (Prod.ext (congrArg Complex.re heq) (congrArg Complex.im heq)))
    (fun t ht ↦ by rw [uIcc_of_le hab.le] at ht; exact hmem t ht) ?_
  rw [ae_restrict_iff' measurableSet_Ioo]
  refine Eventually.of_forall fun t ht ↦ ?_
  rw [(hasDerivAt_pairComplex (hderiv t (Ioo_subset_Icc_self ht))).deriv]
  dsimp [c]
  ring

private lemma pos_fst_and_pos_snd_of_closed_isGlobalForwardODESol
    {μ₂ μ₃ γ β α a b : ℝ} {x₀ : ℝ × ℝ} {x : ℝ → ℝ × ℝ}
    (hμ₂ : 0 ≤ μ₂) (hμ₃ : 0 < μ₃) (hγ : 0 ≤ γ) (hβ : 0 < β) (hα : 0 < α)
    (hx₀ : x₀ ∈ sirBiologicalDomain)
    (hx : IsGlobalForwardODESol (sirPlanarField μ₂ μ₃ γ β α) univ x₀ x)
    (ha : 0 ≤ a) (hab : a < b) (hclosed : x a = x b) (hinj : InjOn x (Ico a b)) :
    ∀ t ∈ Icc a b, x t ∈ sirBiologicalDomain ∧ 0 < (x t).1 ∧ 0 < (x t).2 := by
  have hx' : IsGlobalForwardODESol (sirPlanarField μ₂ μ₃ γ β α) univ (x 0) x := by
    rwa [hx.apply_zero]
  have hD : ∀ t ≥ 0, x t ∈ sirBiologicalDomain :=
    isPositivelyInvariant_sirBiologicalDomain hμ₂ hμ₃.le hγ hβ.le hα x hx'
      (by rw [hx.apply_zero]; exact hx₀)
  have hx₀_pos : 0 < x₀.2 := by
    rcases eq_or_lt_of_le (mem_sirBiologicalDomain_iff.mp hx₀).2.1 with h0 | hpos
    · exfalso
      have hx₀_pair : x₀ = (x₀.1, 0) := Prod.ext rfl h0.symm
      have htraj : IsGlobalForwardODESol (sirPlanarField μ₂ μ₃ γ β α) univ x₀
          (sirDiseaseFreeTrajectory μ₃ x₀.1) :=
        hx₀_pair ▸ isGlobalForwardODESol_sirDiseaseFreeTrajectory μ₂ μ₃ γ β α x₀.1
      have heq := eqOn_Ici_of_isGlobalForwardODESol_sirPlanarField hα hx htraj
      have hxa : x a = sirDiseaseFreeTrajectory μ₃ x₀.1 a := heq ha
      have hxb : x b = sirDiseaseFreeTrajectory μ₃ x₀.1 b := heq (ha.trans hab.le)
      have hexp_ne : Real.exp (-μ₃ * a) ≠ Real.exp (-μ₃ * b) :=
        (Real.exp_strictMono (by nlinarith : -μ₃ * b < -μ₃ * a)).ne'
      have hx₀1 : x₀.1 = 1 := by
        have h1 := congrArg Prod.fst (hxa.symm.trans (hclosed.trans hxb))
        rw [sirDiseaseFreeTrajectory_def, sirDiseaseFreeTrajectory_def] at h1
        dsimp at h1
        have hmul : (x₀.1 - 1) * (Real.exp (-μ₃ * a) - Real.exp (-μ₃ * b)) = 0 := by linarith
        linarith [(mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hexp_ne)]
      let m : ℝ := (a + b) / 2
      have hm_mem : m ∈ Ico a b := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
      have ha_mem : a ∈ Ico a b := ⟨le_rfl, hab⟩
      have hxm : x m = sirDiseaseFreeTrajectory μ₃ x₀.1 m := heq (ha.trans hm_mem.1)
      have heq_am : x a = x m := by
        rw [hxa, hxm, sirDiseaseFreeTrajectory_def, sirDiseaseFreeTrajectory_def, hx₀1]
        simp
      have ham := hinj ha_mem hm_mem heq_am
      dsimp [m] at ham
      linarith
    · exact hpos
  have hI_pos : ∀ t ≥ 0, 0 < (x t).2 :=
    pos_snd_of_isGlobalForwardODESol_sirPlanarField hα hx hx₀_pos
  have hshift_pos : ∀ t ∈ Icc a b, ∃ t₁ : ℝ, 0 < t₁ ∧ x t₁ = x t := fun t ht ↦ by
    by_cases hta : t = a
    · exact ⟨b, ha.trans_lt hab, hta ▸ hclosed.symm⟩
    · exact ⟨t, ha.trans_lt (lt_of_le_of_ne ht.1 (Ne.symm hta)), rfl⟩
  have hI_lt_one : ∀ t ∈ Icc a b, (x t).2 < 1 := fun t ht ↦ by
    have hle : (x t).2 ≤ 1 := by
      obtain ⟨h1, _, h3⟩ := mem_sirBiologicalDomain_iff.mp (hD t (ha.trans ht.1))
      linarith
    rcases eq_or_lt_of_le hle with heq1 | hlt1
    · exfalso
      have hs0 : (x t).1 = 0 := by
        obtain ⟨h1, _, h3⟩ := mem_sirBiologicalDomain_iff.mp (hD t (ha.trans ht.1))
        linarith
      have hxt : x t = (0, 1) := Prod.ext hs0 heq1
      rcases eq_or_lt_of_le (add_nonneg hμ₂ hγ) with hμγ0 | hμγ_pos
      · have hμ₂0 : μ₂ = 0 := by linarith
        have hγ0 : γ = 0 := by linarith
        let t₀ : ℝ := if t = b then a else t
        have ht₀_mem : t₀ ∈ Ico a b := by
          dsimp [t₀]; split_ifs with htb
          · exact ⟨le_rfl, hab⟩
          · exact ⟨ht.1, lt_of_le_of_ne ht.2 htb⟩
        have hxt₀ : x t₀ = (0, 1) := by
          dsimp [t₀]; split_ifs with htb
          · rw [hclosed, ← htb, hxt]
          · exact hxt
        have hshift_sol : IsGlobalForwardODESol (sirPlanarField μ₂ μ₃ γ β α) univ (0, 1)
            (fun s ↦ x (s + t₀)) := hxt₀ ▸ hx.shift (ha.trans ht₀_mem.1)
        have hconst_sol : IsGlobalForwardODESol (sirPlanarField μ₂ μ₃ γ β α) univ (0, 1)
            (fun _ ↦ (0, 1)) :=
          ⟨rfl, fun _ _ ↦ mem_univ _, fun s _ ↦ by
            refine (hasDerivWithinAt_const s (Ici 0) ((0, 1) : ℝ × ℝ)).congr_deriv ?_
            rw [sirPlanarField_def, hμ₂0, hγ0]
            ext <;> simp⟩
        have hconst := eqOn_Ici_of_isGlobalForwardODESol_sirPlanarField hα hshift_sol hconst_sol
        let m : ℝ := (t₀ + b) / 2
        have hm_mem : m ∈ Ico a b :=
          ⟨ht₀_mem.1.trans (by dsimp [m]; linarith [ht₀_mem.2]),
           by dsimp [m]; linarith [ht₀_mem.2]⟩
        have hxm : x m = (0, 1) := by
          have := hconst (show 0 ≤ m - t₀ by dsimp [m]; linarith [ht₀_mem.2])
          simpa [sub_add_cancel] using this
        have heq_tm := hinj ht₀_mem hm_mem (hxt₀.trans hxm.symm)
        dsimp [m] at heq_tm
        linarith [ht₀_mem.2]
      · obtain ⟨t₁, ht₁_pos, hxt₁⟩ := hshift_pos t ht
        have hd : HasDerivAt (fun s ↦ (x s).2) (sirPlanarField μ₂ μ₃ γ β α (x t₁)).2 t₁ :=
          (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t₁ (hx.hasDerivAt ht₁_pos)
        have hmax : IsLocalMax (fun s ↦ (x s).2) t₁ := by
          filter_upwards [Ici_mem_nhds ht₁_pos] with s hs
          obtain ⟨h1, _, h3⟩ := mem_sirBiologicalDomain_iff.mp (hD s hs)
          rw [hxt₁, heq1]
          linarith
        have hd0 := hmax.hasDerivAt_eq_zero hd
        rw [hxt₁, hxt, sirPlanarField_snd] at hd0
        simp only [mul_zero, zero_div, mul_one, zero_sub] at hd0
        linarith
    · exact hlt1
  intro t ht
  refine ⟨hD t (ha.trans ht.1), ?_, hI_pos t (ha.trans ht.1)⟩
  rcases eq_or_lt_of_le (mem_sirBiologicalDomain_iff.mp (hD t (ha.trans ht.1))).1 with hs0 | hsp
  · exfalso
    obtain ⟨t₁, ht₁_pos, hxt₁⟩ := hshift_pos t ht
    have hd : HasDerivAt (fun s ↦ (x s).1) (sirPlanarField μ₂ μ₃ γ β α (x t₁)).1 t₁ :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t₁ (hx.hasDerivAt ht₁_pos)
    have hmin : IsLocalMin (fun s ↦ (x s).1) t₁ := by
      filter_upwards [Ici_mem_nhds ht₁_pos] with s hs
      rw [hxt₁, ← hs0]
      exact (mem_sirBiologicalDomain_iff.mp (hD s hs)).1
    have hd0 := hmin.hasDerivAt_eq_zero hd
    rw [hxt₁, sirPlanarField_fst, ← hs0] at hd0
    simp only [mul_zero, zero_mul, zero_div, sub_zero] at hd0
    have hIt_pos : 0 < (x t).2 := hI_pos t (ha.trans ht.1)
    have hIt_lt : (x t).2 < 1 := hI_lt_one t ht
    have hpos : 0 < μ₃ * (1 - (x t).2) + μ₂ * (x t).2 :=
      add_pos_of_pos_of_nonneg (mul_pos hμ₃ (sub_pos.mpr hIt_lt)) (mul_nonneg hμ₂ hIt_pos.le)
    linarith
  · exact hsp

/-- **Exclusion of simple closed forward trajectories (limit cycles) in the biological simplex
$D$**: for $\mu_2 \ge 0$, $\mu_3 > 0$, $\gamma \ge 0$, $\beta > 0$, and $\alpha > 0$, no global
forward trajectory of `sirPlanarField` starting in $D$ admits a simple closed loop on $[a, b]$
($0 \le a < b$). -/
theorem not_simpleClosed_isGlobalForwardODESol_sirPlanarField
    {μ₂ μ₃ γ β α : ℝ} {x₀ : ℝ × ℝ} {x : ℝ → ℝ × ℝ}
    (hμ₂ : 0 ≤ μ₂) (hμ₃ : 0 < μ₃) (hγ : 0 ≤ γ) (hβ : 0 < β) (hα : 0 < α)
    (hx₀ : x₀ ∈ sirBiologicalDomain)
    (hx : IsGlobalForwardODESol (sirPlanarField μ₂ μ₃ γ β α) univ x₀ x) :
    ¬ ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ x a = x b ∧ InjOn x (Ico a b) := by
  rintro ⟨a, b, ha, hab, hclosed, hinj⟩
  have hmem := pos_fst_and_pos_snd_of_closed_isGlobalForwardODESol
    hμ₂ hμ₃ hγ hβ hα hx₀ hx ha hab hclosed hinj
  have hcont_x : ContinuousOn x (Icc a b) :=
    hx.continuousOn.mono fun s hs ↦ ha.trans hs.1
  have hcont_f : ContinuousOn (fun t ↦ sirPlanarField μ₂ μ₃ γ β α (x t)) (Icc a b) :=
    (contDiff_sirPlanarField hα).continuous.comp_continuousOn hcont_x
  let c : ℝ → ℂ := fun t ↦ ⟨(x t).1, (x t).2⟩
  let v : ℝ → ℂ := fun t ↦ ⟨(sirPlanarField μ₂ μ₃ γ β α (x t)).1,
    (sirPlanarField μ₂ μ₃ γ β α (x t)).2⟩
  have hv_cont : ContinuousOn v (Icc a b) := by
    rw [show v = fun t ↦ ((sirPlanarField μ₂ μ₃ γ β α (x t)).1 : ℂ) +
        ((sirPlanarField μ₂ μ₃ γ β α (x t)).2 : ℂ) * Complex.I by
      funext t; exact (ofReal_add_mul_I_eq_mk _ _).symm]
    exact (Complex.continuous_ofReal.comp_continuousOn
      (continuous_fst.comp_continuousOn hcont_f)).add
      ((Complex.continuous_ofReal.comp_continuousOn
        (continuous_snd.comp_continuousOn hcont_f)).mul continuousOn_const)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hv_cont
  let K : ℝ≥0 := Real.toNNReal (max M 0)
  have hlip : LipschitzOnWith K c (uIcc a b) := by
    rw [uIcc_of_le hab.le]
    refine Convex.lipschitzOnWith_of_nnNorm_hasDerivWithin_le (convex_Icc a b)
      (fun t ht ↦ hasDerivWithinAt_pairComplex
        ((hx.hasDerivWithinAt (ha.trans ht.1)).mono fun s hs ↦ ha.trans hs.1))
      fun t ht ↦ ?_
    change ‖v t‖ ≤ (K : ℝ)
    exact (hM t ht).trans
      ((le_max_left M 0).trans_eq (Real.coe_toNNReal _ (le_max_right M 0)).symm)
  refine not_simpleClosed_tangent_sirPlanarField_of_mem_sirBiologicalDomain
    hμ₂ hμ₃ hγ hβ hα hab hlip.absolutelyContinuousOnInterval
    (Complex.ext (congrArg Prod.fst hclosed) (congrArg Prod.snd hclosed))
    (fun s hs t ht heq ↦ hinj hs ht (Prod.ext (congrArg Complex.re heq) (congrArg Complex.im heq)))
    (fun t ht ↦ by rw [uIcc_of_le hab.le] at ht; exact hmem t ht) ?_
  rw [ae_restrict_iff' measurableSet_Ioo]
  refine Eventually.of_forall fun t ht ↦ ?_
  rw [(hasDerivAt_pairComplex (hx.hasDerivAt (ha.trans_lt ht.1))).deriv]
  dsimp [c, v]
  ring

end Papers.arxiv_2304_12864

end
