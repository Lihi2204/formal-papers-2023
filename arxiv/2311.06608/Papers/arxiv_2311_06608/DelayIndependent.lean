module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hanaa Zitane, Delfim F. M. Torres, "Finite
   time stability of tempered fractional systems with time delays", arXiv:2311.06608,
   https://arxiv.org/abs/2311.06608, DOI: https://doi.org/10.1016/j.chaos.2023.114265. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_06608.Existence
public import Papers.arxiv_2311_06608.Preliminaries

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup

/-!
# Delay-Independent Finite-Time Stability Criteria via the Tempered Bellman–Gronwall Inequality

Formalizes the delay-independent Mittag–Leffler finite-time stability theory of Section 3.2 of
Hanaa Zitane and Delfim F. M. Torres, *Finite time stability of tempered fractional systems with
time delays* (`arXiv:2311.06608v1`, `Zitane_Torres-rv3.tex`).

Using the running-supremum Bellman–Gronwall approach on mild trajectories, we establish the
pointwise and running-supremum Mittag–Leffler trajectory envelope bounds on arbitrary real normed
spaces, deduce delay-independent finite-time stability criteria on general normed spaces, on
`EuclideanSpace ℝ (Fin n)` in terms of largest singular values, and on `Fin n → ℝ` in terms of
induced maximum-norm operator norms and absolute row sums, derive the homogeneous and untempered
Caputo ($\rho = 0$) specializations, and exhibit explicit counterexamples showing that the unscaled
singular-value envelope fails in the vector maximum norm.

## Main declarations

- `Papers.arxiv_2311_06608.delayIndepBound`, `Papers.arxiv_2311_06608.delayIndepBound_def`,
  `Papers.arxiv_2311_06608.delayIndepBound_zero_Lf`,
  `Papers.arxiv_2311_06608.delayIndepBound_zero_t`,
  `Papers.arxiv_2311_06608.one_le_delayIndepBound`,
  `Papers.arxiv_2311_06608.delayIndepBound_pos`,
  `Papers.arxiv_2311_06608.monotoneOn_delayIndepBound_Ici`,
  `Papers.arxiv_2311_06608.forall_Icc_delayIndepBound_le_iff_at_right`,
  `Papers.arxiv_2311_06608.delayIndepBound_mono_params`: the delay-independent Mittag–Leffler
  stability
  envelope and its evaluation, positivity, time-monotonicity, right-endpoint reduction, and
  parameter-monotonicity properties.
- `Papers.arxiv_2311_06608.sSup_norm_le_delayIndepBound_mul_norm_history`,
  `Papers.arxiv_2311_06608.norm_le_delayIndepBound_mul_norm_history`: running-supremum and
  pointwise
  Mittag–Leffler trajectory bounds for mild solutions on arbitrary real normed spaces.
- `Papers.arxiv_2311_06608.xi_le_eps_of_delayIndepBound_le`,
  `Papers.arxiv_2311_06608.isFiniteTimeStable_of_delayIndepBound_le`,
  `Papers.arxiv_2311_06608.isFiniteTimeStable_euclidean_of_delayIndepBound_le`,
  `Papers.arxiv_2311_06608.isFiniteTimeStable_maxNorm_of_delayIndepBound_le`,
  `Papers.arxiv_2311_06608.isFiniteTimeStable_maxNorm_of_row_sum_delayIndepBound_le`: threshold
  monotonicity
  $\xi \le \varepsilon$ and delay-independent finite-time stability on general normed spaces,
  Euclidean space (via largest singular values), and $\ell^\infty$ (via induced maximum-norm
  operator norms and row-sum upper bounds).
- `Papers.arxiv_2311_06608.isFiniteTimeStable_homogeneous_of_delayIndepBound_le`,
  `Papers.arxiv_2311_06608.isFiniteTimeStable_homogeneous_euclidean_of_delayIndepBound_le`,
  `Papers.arxiv_2311_06608.isFiniteTimeStable_homogeneous_maxNorm_of_delayIndepBound_le`,
  `Papers.arxiv_2311_06608.isFiniteTimeStable_caputo_homogeneous_of_delayIndepBound_le`,
  `Papers.arxiv_2311_06608.isFiniteTimeStable_caputo_homogeneous_euclidean_of_delayIndepBound_le`,
  `Papers.arxiv_2311_06608.isFiniteTimeStable_caputo_homogeneous_maxNorm_of_delayIndepBound_le`,
  `Papers.arxiv_2311_06608.norm_lt_caputo_homogeneous_of_delayIndepBound_le`,
  `Papers.arxiv_2311_06608.norm_lt_caputo_homogeneous_euclidean_of_delayIndepBound_le`:
  homogeneous and
  untempered Caputo ($\rho = 0$) specializations, together with transfer to classical
  $C^1([0, T]; E)$ solutions when $0 < \alpha < 1$.
-
  `exists_not_isFiniteTimeStable_homogeneous_maxNorm_singularValues_delayIndep`,
  `Papers.arxiv_2311_06608.exists_not_isFiniteTimeStable_maxNorm_singularValues_delayIndep`:
  explicit
  counterexamples in dimension $n = 100$ showing that replacing the $\ell^\infty$ operator norms by
  largest singular values invalidates the delay-independent stability criterion in the vector
  maximum norm, both in the homogeneous setting and under all standing assumptions of Section 3.

## Source correspondence

- Section 3.2, Theorem 2 (`\label{theob}`, lines 644–771, with `\label{cnd1}`):
  `delayIndepBound`, `delayIndepBound_def`, `one_le_delayIndepBound`,
  `monotoneOn_delayIndepBound_Ici`, `forall_Icc_delayIndepBound_le_iff_at_right`,
  `sSup_norm_le_delayIndepBound_mul_norm_history`, `norm_le_delayIndepBound_mul_norm_history`,
  `xi_le_eps_of_delayIndepBound_le`, `isFiniteTimeStable_of_delayIndepBound_le`,
  `isFiniteTimeStable_euclidean_of_delayIndepBound_le`,
  `exists_not_isFiniteTimeStable_maxNorm_singularValues_delayIndep`.
- Section 3.2, Remark 6 (lines 773–782, operator-norm form $\|A\| + \|B\|$ of `\eqref{cnd1}`):
  `isFiniteTimeStable_of_delayIndepBound_le`, `isFiniteTimeStable_maxNorm_of_delayIndepBound_le`,
  `isFiniteTimeStable_maxNorm_of_row_sum_delayIndepBound_le`, `delayIndepBound_mono_params`.
- Section 3.2, Corollary 2 (`\label{Cor1}`, lines 786–797, with `\label{cnd1c}`):
  `delayIndepBound_zero_Lf`, `isFiniteTimeStable_homogeneous_of_delayIndepBound_le`,
  `isFiniteTimeStable_homogeneous_euclidean_of_delayIndepBound_le`,
  `isFiniteTimeStable_homogeneous_maxNorm_of_delayIndepBound_le`,
  `exists_not_isFiniteTimeStable_homogeneous_maxNorm_singularValues_delayIndep`.
- Section 3.2, Remark 7 (lines 799–820, untempered Caputo homogeneous case $\rho = 0$):
  `isFiniteTimeStable_caputo_homogeneous_of_delayIndepBound_le`,
  `isFiniteTimeStable_caputo_homogeneous_euclidean_of_delayIndepBound_le`,
  `isFiniteTimeStable_caputo_homogeneous_maxNorm_of_delayIndepBound_le`,
  `norm_lt_caputo_homogeneous_of_delayIndepBound_le`,
  `norm_lt_caputo_homogeneous_euclidean_of_delayIndepBound_le`.

## Formalization Notes

- **Vector maximum norm vs. largest singular values in Theorem 2 and Corollary 2**: Section 3
  equips $\mathbb{R}^n$ with the coordinate maximum norm while
  defining $\lambda_{\max}(A)$ and $\lambda_{\max}(B)$ as the largest singular values of $A$ and
  $B$, and line 678 bounds $\|A y(s)\|$ and $\|B y(s - \tau)\|$ using $\lambda_{\max}(A)$ and
  $\lambda_{\max}(B)$; by contrast, Remark 6 (lines 773–782) writes the condition in terms of the
  induced operator norms $\|A\| + \|B\|$. Because the largest singular value equals the Euclidean
  ($\ell^2$) operator norm rather than the maximum-norm ($\ell^\infty$) operator norm, the unscaled
  singular-value envelope does not ensure maximum-norm finite-time stability
  (`exists_not_isFiniteTimeStable_maxNorm_singularValues_delayIndep`,
  `exists_not_isFiniteTimeStable_homogeneous_maxNorm_singularValues_delayIndep`). Both consistent
  formulations are formalized here: on arbitrary real normed spaces with operator norms $\|A\| +
  \|B\|$ (`isFiniteTimeStable_of_delayIndepBound_le`, matching Remark 6), specialized to
  `EuclideanSpace ℝ (Fin n)` with largest singular values
  (`isFiniteTimeStable_euclidean_of_delayIndepBound_le`) and to `Fin n → ℝ` with induced
  maximum-norm operator norms (`isFiniteTimeStable_maxNorm_of_delayIndepBound_le`,
  `isFiniteTimeStable_maxNorm_of_row_sum_delayIndepBound_le`).
- **Minor typographical slips in the proof of Theorem 2**: Line 668 writes
  $A(s) y(s) + B(s) y(s - \tau)$ for the constant matrices $A$ and $B$, and line 678 omits an
  opening parenthesis in `+\lambda_{\max}(B)+L_{f})`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Real Topology

namespace Papers.arxiv_2311_06608

/-! ### 1. Delay-Independent Mittag–Leffler Envelope Function -/

section Envelope

/-- Delay-independent Mittag–Leffler stability envelope
$\left(1 + \frac{(\lambda_S + 2 L_f)\,t^\alpha}{\Gamma(\alpha + 1)}\right)
E_\alpha((\lambda_S + 2 L_f)\,t^\alpha)$. -/
noncomputable def delayIndepBound (α lamS Lf t : ℝ) : ℝ :=
  (1 + (lamS + 2 * Lf) * t ^ α / Real.Gamma (α + 1)) *
    Real.mittagLefflerOne α ((lamS + 2 * Lf) * t ^ α)

/-- Definitional unfolding of `Papers.arxiv_2311_06608.delayIndepBound`. -/
lemma delayIndepBound_def (α lamS Lf t : ℝ) :
    delayIndepBound α lamS Lf t =
      (1 + (lamS + 2 * Lf) * t ^ α / Real.Gamma (α + 1)) *
        Real.mittagLefflerOne α ((lamS + 2 * Lf) * t ^ α) :=
  rfl

/-- At vanishing Lipschitz constant $L_f = 0$, `delayIndepBound` reduces to the homogeneous
Mittag–Leffler envelope
$\left(1 + \frac{\lambda_S\,t^\alpha}{\Gamma(\alpha + 1)}\right) E_\alpha(\lambda_S\,t^\alpha)$. -/
theorem delayIndepBound_zero_Lf (α lamS t : ℝ) :
    delayIndepBound α lamS 0 t =
      (1 + lamS * t ^ α / Real.Gamma (α + 1)) * Real.mittagLefflerOne α (lamS * t ^ α) := by
  simp [delayIndepBound_def]

/-- For $\alpha > 0$, `delayIndepBound α lamS Lf 0 = 1`. -/
theorem delayIndepBound_zero_t {α : ℝ} (hα : 0 < α) (lamS Lf : ℝ) :
    delayIndepBound α lamS Lf 0 = 1 := by
  rw [delayIndepBound_def, Real.zero_rpow hα.ne', mul_zero, zero_div, add_zero,
    Real.mittagLefflerOne_zero, mul_one]

private lemma mittagLefflerOne_mono_of_nonneg {α x y : ℝ}
    (hα : 0 < α) (hx : 0 ≤ x) (hxy : x ≤ y) :
    Real.mittagLefflerOne α x ≤ Real.mittagLefflerOne α y := by
  rw [Real.mittagLefflerOne_def, Real.mittagLefflerOne_def]
  exact MeasureTheory.mittagLeffler_mono_of_nonneg hα zero_lt_one hx hxy

/-- Lower bound `1 ≤ delayIndepBound α lamS Lf t` for $\alpha > 0$, $\lambda_S + 2 L_f \ge 0$,
and $t \ge 0$. -/
theorem one_le_delayIndepBound {α lamS Lf t : ℝ}
    (hα : 0 < α) (hlam : 0 ≤ lamS + 2 * Lf) (ht : 0 ≤ t) :
    1 ≤ delayIndepBound α lamS Lf t := by
  rw [delayIndepBound_def]
  have hz : 0 ≤ (lamS + 2 * Lf) * t ^ α := mul_nonneg hlam (Real.rpow_nonneg ht α)
  have hG : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by linarith)
  have h1 : 1 ≤ 1 + (lamS + 2 * Lf) * t ^ α / Real.Gamma (α + 1) :=
    le_add_of_nonneg_right (div_nonneg hz hG.le)
  have h2 : 1 ≤ Real.mittagLefflerOne α ((lamS + 2 * Lf) * t ^ α) := by
    simpa only [Real.mittagLefflerOne_zero] using
      mittagLefflerOne_mono_of_nonneg hα le_rfl hz
  simpa only [one_mul] using mul_le_mul h1 h2 zero_le_one (zero_le_one.trans h1)

/-- Strict positivity of `delayIndepBound α lamS Lf t` for $\alpha > 0$, $\lambda_S + 2 L_f \ge 0$,
and $t \ge 0$. -/
theorem delayIndepBound_pos {α lamS Lf t : ℝ}
    (hα : 0 < α) (hlam : 0 ≤ lamS + 2 * Lf) (ht : 0 ≤ t) :
    0 < delayIndepBound α lamS Lf t :=
  zero_lt_one.trans_le (one_le_delayIndepBound hα hlam ht)

/-- For $\alpha > 0$ and $\lambda_S + 2 L_f \ge 0$, `delayIndepBound α lamS Lf` is nondecreasing
on $[0, \infty)$. -/
theorem monotoneOn_delayIndepBound_Ici {α lamS Lf : ℝ}
    (hα : 0 < α) (hlam : 0 ≤ lamS + 2 * Lf) :
    MonotoneOn (delayIndepBound α lamS Lf) (Ici 0) := by
  intro t₁ ht₁ t₂ _ ht₁₂
  rw [delayIndepBound_def, delayIndepBound_def]
  have hz₁ : 0 ≤ (lamS + 2 * Lf) * t₁ ^ α := mul_nonneg hlam (Real.rpow_nonneg ht₁ α)
  have hz₁₂ : (lamS + 2 * Lf) * t₁ ^ α ≤ (lamS + 2 * Lf) * t₂ ^ α :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht₁ ht₁₂ hα.le) hlam
  have hG : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hfac₁ : 1 + (lamS + 2 * Lf) * t₁ ^ α / Real.Gamma (α + 1) ≤
      1 + (lamS + 2 * Lf) * t₂ ^ α / Real.Gamma (α + 1) :=
    add_le_add_right (div_le_div_of_nonneg_right hz₁₂ hG.le) 1
  have hfac₂ : Real.mittagLefflerOne α ((lamS + 2 * Lf) * t₁ ^ α) ≤
      Real.mittagLefflerOne α ((lamS + 2 * Lf) * t₂ ^ α) :=
    mittagLefflerOne_mono_of_nonneg hα hz₁ hz₁₂
  exact mul_le_mul hfac₁ hfac₂ (Real.mittagLefflerOne_pos hα hz₁).le
    ((zero_le_one.trans (le_add_of_nonneg_right (div_nonneg hz₁ hG.le))).trans hfac₁)

/-- Because `delayIndepBound α lamS Lf` is nondecreasing on $[0, \infty)$ when $\alpha > 0$ and
$\lambda_S + 2 L_f \ge 0$, bounding it uniformly on $[0, T]$ ($T \ge 0$) is equivalent to bounding
it at the right endpoint $t = T$. -/
theorem forall_Icc_delayIndepBound_le_iff_at_right {α lamS Lf T C : ℝ}
    (hα : 0 < α) (hT : 0 ≤ T) (hlam : 0 ≤ lamS + 2 * Lf) :
    (∀ t ∈ Icc 0 T, delayIndepBound α lamS Lf t ≤ C) ↔
      delayIndepBound α lamS Lf T ≤ C :=
  ⟨fun h ↦ h T ⟨hT, le_rfl⟩, fun h _ ht ↦
    (monotoneOn_delayIndepBound_Ici hα hlam ht.1 hT ht.2).trans h⟩

/-- Monotonicity of `delayIndepBound α lamS Lf t` in the spectral/norm parameter `lamS` and the
Lipschitz parameter `Lf` for $\alpha > 0$, $t \ge 0$, and $\lambda_{S, 1} + 2 L_{f, 1} \ge 0$. -/
theorem delayIndepBound_mono_params {α lamS₁ lamS₂ Lf₁ Lf₂ t : ℝ}
    (hα : 0 < α) (ht : 0 ≤ t) (hlam₁ : 0 ≤ lamS₁ + 2 * Lf₁)
    (hlam : lamS₁ ≤ lamS₂) (hLf : Lf₁ ≤ Lf₂) :
    delayIndepBound α lamS₁ Lf₁ t ≤ delayIndepBound α lamS₂ Lf₂ t := by
  rw [delayIndepBound_def, delayIndepBound_def]
  have ht_rpow : 0 ≤ t ^ α := Real.rpow_nonneg ht α
  have hz₁ : 0 ≤ (lamS₁ + 2 * Lf₁) * t ^ α := mul_nonneg hlam₁ ht_rpow
  have hz₁₂ : (lamS₁ + 2 * Lf₁) * t ^ α ≤ (lamS₂ + 2 * Lf₂) * t ^ α :=
    mul_le_mul_of_nonneg_right (by linarith) ht_rpow
  have hG : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hfac₁ : 1 + (lamS₁ + 2 * Lf₁) * t ^ α / Real.Gamma (α + 1) ≤
      1 + (lamS₂ + 2 * Lf₂) * t ^ α / Real.Gamma (α + 1) :=
    add_le_add_right (div_le_div_of_nonneg_right hz₁₂ hG.le) 1
  have hfac₂ : Real.mittagLefflerOne α ((lamS₁ + 2 * Lf₁) * t ^ α) ≤
      Real.mittagLefflerOne α ((lamS₂ + 2 * Lf₂) * t ^ α) :=
    mittagLefflerOne_mono_of_nonneg hα hz₁ hz₁₂
  exact mul_le_mul hfac₁ hfac₂ (Real.mittagLefflerOne_pos hα hz₁).le
    ((zero_le_one.trans (le_add_of_nonneg_right (div_nonneg hz₁ hG.le))).trans hfac₁)

end Envelope

/-! ### 2. Running-Supremum Tempered Gronwall Trajectory Estimate -/

section TrajectoryEstimate

private lemma continuousOn_runningSup_Icc {T : ℝ} {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc 0 T)) :
    ContinuousOn (fun r ↦ sSup (φ '' Icc 0 r)) (Icc 0 T) := by
  have huc := Metric.uniformContinuousOn_iff.mp (isCompact_Icc.uniformContinuousOn_of_continuous hφ)
  rw [Metric.continuousOn_iff]
  intro r₁ hr₁ ε hε
  obtain ⟨δ, hδ, hmod⟩ := huc (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun r₂ hr₂ hdist ↦ ?_⟩
  have hbdd : ∀ r ∈ Icc 0 T, BddAbove (φ '' Icc 0 r) := fun r hr ↦
    (isCompact_Icc.image_of_continuousOn (hφ.mono (Icc_subset_Icc_right hr.2))).bddAbove
  have hstep : ∀ a ∈ Icc 0 T, ∀ b ∈ Icc 0 T, dist a b < δ →
      sSup (φ '' Icc 0 a) ≤ sSup (φ '' Icc 0 b) + ε / 2 := by
    intro a ha b hb hab
    refine csSup_le ((nonempty_Icc.mpr ha.1).image φ) ?_
    rintro _ ⟨u, hu, rfl⟩
    let v : ℝ := min u b
    have hv_b : v ∈ Icc 0 b := ⟨le_min hu.1 hb.1, min_le_right _ _⟩
    have huv : dist u v < δ := by
      rcases le_total u b with hub | hbu
      · simp [v, min_eq_left hub, hδ]
      · rw [Real.dist_eq] at hab ⊢
        simp only [v, min_eq_right hbu]
        exact (abs_of_nonneg (sub_nonneg.mpr hbu)).trans_lt <|
          (sub_le_sub_right hu.2 b).trans_lt <| (le_abs_self _).trans_lt hab
    have hclose := hmod u ⟨hu.1, hu.2.trans ha.2⟩ v ⟨hv_b.1, hv_b.2.trans hb.2⟩ huv
    have hfv_le : φ v ≤ sSup (φ '' Icc 0 b) := le_csSup (hbdd b hb) ⟨v, hv_b, rfl⟩
    rw [Real.dist_eq] at hclose
    linarith [(abs_lt.mp hclose).2]
  have h1 := hstep r₁ hr₁ r₂ hr₂ (by rwa [dist_comm])
  have h2 := hstep r₂ hr₂ r₁ hr₁ hdist
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

private lemma integral_exp_neg_sub_rpow_mul_mono {α ρ T ζ r : ℝ} {d : ℝ → ℝ} (hα : 0 < α)
    (hd_cont : ContinuousOn d (Icc 0 T)) (hd_nn : ∀ s ∈ Icc 0 T, 0 ≤ d s)
    (hd_mono : MonotoneOn d (Icc 0 T)) (hζ_pos : 0 < ζ) (hζr : ζ ≤ r) (hrT : r ≤ T) :
    (∫ s in (0 : ℝ)..ζ, Real.exp (-ρ * (ζ - s)) * (ζ - s) ^ (α - 1) * d s) ≤
      ∫ s in (0 : ℝ)..r, Real.exp (-ρ * (r - s)) * (r - s) ^ (α - 1) * d s := by
  have hG_pos : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
  have hswap : ∀ u ∈ Ioc 0 T,
      (∫ s in (0 : ℝ)..u, Real.exp (-ρ * (u - s)) * (u - s) ^ (α - 1) * d s) =
        ∫ x in Ioo 0 u, Real.exp (-ρ * x) * x ^ (α - 1) * d (u - x) ∧
      IntegrableOn (fun x ↦ Real.exp (-ρ * x) * x ^ (α - 1) * d (u - x)) (Ioo 0 u) := by
    intro u hu
    have hc := intervalIntegral.integral_comp_sub_left
      (fun x ↦ Real.exp (-ρ * x) * x ^ (α - 1) * d (u - x)) u (a := 0) (b := u)
    simp only [sub_self, sub_zero, sub_sub_cancel] at hc
    have h2 := MeasureTheory.temperedRLIntegrable_iff.mp <|
      MeasureTheory.ContinuousOn.temperedRLIntegrable (ρ := ρ) hα
        (hd_cont.mono (Icc_subset_Icc_right hu.2))
    have h3 : IntegrableOn
        (fun s ↦ Real.exp (-ρ * (u - s)) * (u - s) ^ (α - 1) * d s) (Ioo 0 u) :=
      IntegrableOn.congr_fun (h2.smul (Real.Gamma α)) (fun s _ ↦ by
        simp only [Pi.smul_apply, smul_eq_mul]; field_simp [hG_pos.ne']) measurableSet_Ioo
    have h1 := (intervalIntegrable_iff_integrableOn_Ioo_of_le hu.1.le).mpr h3
    have h4 : IntervalIntegrable
        (fun x ↦ Real.exp (-ρ * x) * x ^ (α - 1) * d (u - x)) volume 0 u := by
      simpa [sub_self, sub_sub_cancel] using (h1.comp_sub_left u).symm
    exact ⟨by rw [hc, intervalIntegral.integral_of_le hu.1.le, integral_Ioc_eq_integral_Ioo],
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hu.1.le).mp h4⟩
  obtain ⟨hsub_ζ, hint_x_ζ⟩ := hswap ζ ⟨hζ_pos, hζr.trans hrT⟩
  obtain ⟨hsub_r, hint_x_r⟩ := hswap r ⟨hζ_pos.trans_le hζr, hrT⟩
  rw [hsub_ζ, hsub_r]
  calc (∫ x in Ioo 0 ζ, Real.exp (-ρ * x) * x ^ (α - 1) * d (ζ - x))
      ≤ ∫ x in Ioo 0 ζ, Real.exp (-ρ * x) * x ^ (α - 1) * d (r - x) :=
        setIntegral_mono_on hint_x_ζ (hint_x_r.mono_set (Ioo_subset_Ioo_right hζr))
          measurableSet_Ioo fun x hx ↦ mul_le_mul_of_nonneg_left
            (hd_mono ⟨by linarith [hx.2], by linarith [hx.1, hζr, hrT]⟩
              ⟨by linarith [hx.2, hζr], by linarith [hx.1, hrT]⟩ (by linarith))
            (mul_nonneg (Real.exp_nonneg _) (Real.rpow_nonneg hx.1.le _))
    _ ≤ ∫ x in Ioo 0 r, Real.exp (-ρ * x) * x ^ (α - 1) * d (r - x) := by
        refine setIntegral_mono_set hint_x_r ?_ (Eventually.of_forall (Ioo_subset_Ioo_right hζr))
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
        exact mul_nonneg (mul_nonneg (Real.exp_nonneg _) (Real.rpow_nonneg hx.1.le _))
          (hd_nn (r - x) ⟨by linarith [hx.2], by linarith [hx.1, hrT]⟩)

private lemma temperedRLIntegral_const_le_of_nonneg_rho {α ρ ζ c : ℝ}
    (hα : 0 < α) (hρ : 0 ≤ ρ) (hζ : 0 ≤ ζ) (hc : 0 ≤ c) :
    MeasureTheory.temperedRLIntegral α ρ 0 (fun _ : ℝ ↦ c) ζ ≤
      c * ζ ^ α / Real.Gamma (α + 1) := by
  have hint₁ : IntegrableOn
      (fun s ↦ (Real.exp (-ρ * (ζ - s)) * (ζ - s) ^ (α - 1) / Real.Gamma α) • c) (Ioo 0 ζ) :=
    MeasureTheory.temperedRLIntegrable_iff.mp
      (MeasureTheory.ContinuousOn.temperedRLIntegrable hα continuousOn_const)
  have hint₂ : IntegrableOn
      (fun s ↦ ((ζ - s) ^ (α - 1) / Real.Gamma α) • c) (Ioo 0 ζ) :=
    MeasureTheory.riemannLiouvilleIntegrable_iff.mp
      (MeasureTheory.ContinuousOn.riemannLiouvilleIntegrable hα continuousOn_const)
  have hG : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
  calc MeasureTheory.temperedRLIntegral α ρ 0 (fun _ : ℝ ↦ c) ζ
      ≤ MeasureTheory.riemannLiouvilleIntegral α 0 (fun _ : ℝ ↦ c) ζ := by
        rw [MeasureTheory.temperedRLIntegral_def, MeasureTheory.riemannLiouvilleIntegral_def]
        refine setIntegral_mono_on hint₁ hint₂ measurableSet_Ioo fun s hs ↦ ?_
        have hζs : 0 < ζ - s := sub_pos.mpr hs.2
        have hexp : Real.exp (-ρ * (ζ - s)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith)
        simp only [smul_eq_mul]
        have hker : Real.exp (-ρ * (ζ - s)) * (ζ - s) ^ (α - 1) / Real.Gamma α ≤
            (ζ - s) ^ (α - 1) / Real.Gamma α := by
          refine div_le_div_of_nonneg_right ?_ hG.le
          simpa only [one_mul] using
            mul_le_mul_of_nonneg_right hexp (Real.rpow_nonneg hζs.le _)
        exact mul_le_mul_of_nonneg_right hker hc
    _ = c * ζ ^ α / Real.Gamma (α + 1) := by
        rw [MeasureTheory.riemannLiouvilleIntegral_const hα hζ c, sub_zero, smul_eq_mul]
        ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Running-supremum Mittag–Leffler trajectory bound for mild solutions**: on any real normed
space $E$, for $\alpha > 0$, $\rho \ge 0$, $\tau \ge 0$, $T \ge 0$, $L_f \ge 0$, continuous $f$
with $f(t, 0, 0) = 0$ on $[0, T]$ satisfying `IsTrajectoryLipschitz τ T Lf f`, and any mild
solution $y$ starting from $\omega \in C([-\tau, 0], E)$, the running supremum
$\sup_{\zeta \in [0, t]} \|y(\zeta)\|$ is bounded by
`delayIndepBound α (‖A‖ + ‖B‖) Lf t * ‖ω‖` for every $t \in [0, T]$. -/
theorem sSup_norm_le_delayIndepBound_mul_norm_history
    {α ρ τ T Lf : ℝ} {A B : E →L[ℝ] E} {f : ℝ → E → E → E}
    {ω : C(Icc (-τ) 0, E)} {y : ℝ → E}
    (hα : 0 < α) (hρ : 0 ≤ ρ) (hτ : 0 ≤ τ) (hT : 0 ≤ T) (hLf : 0 ≤ Lf)
    (hf : ContinuousOn (fun p : ℝ × E × E ↦ f p.1 p.2.1 p.2.2) (Icc 0 T ×ˢ univ ×ˢ univ))
    (hf0 : ∀ t ∈ Icc 0 T, f t 0 0 = 0)
    (hlip : IsTrajectoryLipschitz τ T Lf f)
    (hy : IsMildSolution α ρ τ T A B f ω y)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    sSup ((fun ζ ↦ ‖y ζ‖) '' Icc 0 t) ≤ delayIndepBound α (‖A‖ + ‖B‖) Lf t * ‖ω‖ := by
  have hy_parts := isMildSolution_iff.mp hy
  let φ : ℝ → ℝ := fun ζ ↦ ‖y ζ‖
  have hφ_cont : ContinuousOn φ (Icc 0 T) :=
    (hy_parts.1.mono (Icc_subset_Icc_left (by linarith))).norm
  let Υ : ℝ → ℝ := fun r ↦ sSup (φ '' Icc 0 r)
  have hΥ_cont : ContinuousOn Υ (Icc 0 T) := continuousOn_runningSup_Icc hφ_cont
  have hΥ_bdd : ∀ r ∈ Icc 0 T, BddAbove (φ '' Icc 0 r) := fun r hr ↦
    (isCompact_Icc.image_of_continuousOn (hφ_cont.mono (Icc_subset_Icc_right hr.2))).bddAbove
  have hφ_le_Υ : ∀ r ∈ Icc 0 T, ∀ s ∈ Icc 0 r, φ s ≤ Υ r := fun r hr s hs ↦
    le_csSup (hΥ_bdd r hr) ⟨s, hs, rfl⟩
  have hy0_le : ‖y 0‖ ≤ ‖ω‖ := by
    rw [hy_parts.2.1 0 ⟨by linarith, le_rfl⟩]
    exact norm_history_zero_le hτ ω
  have hΥ_zero : Υ 0 = ‖y 0‖ := by simp [Υ, φ]
  have hΥ_nn : ∀ r ∈ Icc 0 T, 0 ≤ Υ r := fun r hr ↦
    (norm_nonneg (y 0)).trans (hφ_le_Υ r hr 0 ⟨le_rfl, hr.1⟩)
  have hΥ_mono : MonotoneOn Υ (Icc 0 T) := fun r₁ hr₁ r₂ hr₂ hr₁₂ ↦
    csSup_le_csSup (hΥ_bdd r₂ hr₂) ((nonempty_Icc.mpr hr₁.1).image φ)
      (image_mono (Icc_subset_Icc_right hr₁₂))
  have hdel_le : ∀ s ∈ Icc 0 T, ‖y (s - τ)‖ ≤ Υ s + ‖ω‖ := by
    intro s hs
    rcases le_or_gt (s - τ) 0 with hdel0 | hdel_pos
    · rw [hy_parts.2.1 (s - τ) ⟨by linarith [hs.1], hdel0⟩]
      linarith [norm_history_apply_le ω ⟨s - τ, ⟨by linarith [hs.1], hdel0⟩⟩, hΥ_nn s hs]
    · exact (hφ_le_Υ s hs (s - τ) ⟨hdel_pos.le, by linarith⟩).trans
        (le_add_of_nonneg_right (norm_nonneg ω))
  let K : ℝ := ‖A‖ + ‖B‖ + 2 * Lf
  have hK_nn : 0 ≤ K := by positivity
  have hG_pos : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
  have hG1_pos : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by linarith)
  let F : ℝ → ℝ := fun r ↦ (1 + K * r ^ α / Real.Gamma (α + 1)) * ‖ω‖
  let H : ℝ → ℝ := fun _ ↦ K / Real.Gamma α
  have hF_nn : ∀ s ∈ Icc 0 T, 0 ≤ F s := fun s hs ↦ by
    dsimp only [F]
    have hrp : 0 ≤ s ^ α := Real.rpow_nonneg hs.1 α
    positivity
  have hF_mono : MonotoneOn F (Icc 0 T) := fun s₁ hs₁ s₂ _ hs₁₂ ↦ by
    dsimp only [F]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg ω)
    refine add_le_add_right (div_le_div_of_nonneg_right ?_ hG1_pos.le) 1
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hs₁.1 hs₁₂ hα.le) hK_nn
  have hF0 : Υ 0 ≤ F 0 := by
    dsimp only [F]
    rw [hΥ_zero, Real.zero_rpow hα.ne', mul_zero, zero_div, add_zero, one_mul]
    exact hy0_le
  have hstep : ∀ r ∈ Ioc 0 T,
      Υ r ≤ F r + H r *
        ∫ s in (0 : ℝ)..r, Real.exp (-ρ * (r - s)) * (r - s) ^ (α - 1) * Υ s := by
    intro r hr
    refine csSup_le ((nonempty_Icc.mpr hr.1.le).image φ) ?_
    rintro _ ⟨ζ, hζ, rfl⟩
    have hr_cc : r ∈ Icc 0 T := ⟨hr.1.le, hr.2⟩
    rcases eq_or_lt_of_le hζ.1 with rfl | hζ_pos
    · have hint_nn : 0 ≤ H r *
          ∫ s in (0 : ℝ)..r, Real.exp (-ρ * (r - s)) * (r - s) ^ (α - 1) * Υ s := by
        refine mul_nonneg (by dsimp [H]; positivity)
          (intervalIntegral.integral_nonneg hr.1.le fun s hs ↦ ?_)
        exact mul_nonneg (mul_nonneg (Real.exp_nonneg _)
          (Real.rpow_nonneg (sub_nonneg.mpr hs.2) _)) (hΥ_nn s ⟨hs.1, hs.2.trans hr.2⟩)
      have hF0_le_Fr : F 0 ≤ F r := hF_mono ⟨le_rfl, hT⟩ hr_cc hr.1.le
      have hφ0_le_F0 : φ 0 ≤ F 0 := by simpa only [hΥ_zero] using hF0
      linarith
    · have hζ_cc : ζ ∈ Icc 0 T := ⟨hζ.1, hζ.2.trans hr.2⟩
      have hy_ζ := hy.eq_exp_smul_add_temperedRLIntegral hτ hζ_cc
      have hexp_ζ : Real.exp (-ρ * ζ) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hζ.1])
      have hinit_le : ‖Real.exp (-ρ * ζ) • ω ⟨0, ⟨by linarith, le_rfl⟩⟩‖ ≤ ‖ω‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact (mul_le_mul hexp_ζ (norm_history_zero_le hτ ω) (norm_nonneg _) zero_le_one).trans_eq
          (one_mul _)
      have hF_maj : ∀ s ∈ Ioo 0 ζ,
          ‖Real.exp (-ρ * s) • tfsForcing A B f τ y s‖ ≤ K * Υ s + K * ‖ω‖ := by
        intro s hs
        have hs_cc : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.le.trans hζ_cc.2⟩
        have hexp_s : Real.exp (-ρ * s) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hs.1])
        have hy_s : ‖y s‖ ≤ Υ s + ‖ω‖ :=
          (hφ_le_Υ s hs_cc s ⟨hs.1.le, le_rfl⟩).trans (le_add_of_nonneg_right (norm_nonneg ω))
        have hy_del_s : ‖y (s - τ)‖ ≤ Υ s + ‖ω‖ := hdel_le s hs_cc
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        calc Real.exp (-ρ * s) * ‖tfsForcing A B f τ y s‖
            ≤ 1 * ‖tfsForcing A B f τ y s‖ :=
              mul_le_mul_of_nonneg_right hexp_s (norm_nonneg _)
          _ = ‖tfsForcing A B f τ y s‖ := one_mul _
          _ ≤ (‖A‖ + Lf) * ‖y s‖ + (‖B‖ + Lf) * ‖y (s - τ)‖ :=
              norm_tfsForcing_le hlip hf0 y hs_cc
          _ ≤ (‖A‖ + Lf) * (Υ s + ‖ω‖) + (‖B‖ + Lf) * (Υ s + ‖ω‖) := by gcongr
          _ = K * Υ s + K * ‖ω‖ := by dsimp only [K]; ring
      have hv_int : MeasureTheory.TemperedRLIntegrable α ρ 0
          (fun s ↦ Real.exp (-ρ * s) • tfsForcing A B f τ y s) ζ :=
        MeasureTheory.ContinuousOn.temperedRLIntegrable hα
          (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.smul
            (continuousOn_tfsForcing hτ hf hy_parts.1)).mono (Icc_subset_Icc_right hζ_cc.2))
      have hint_Υ : MeasureTheory.TemperedRLIntegrable α ρ 0 (fun s ↦ K * Υ s) ζ :=
        MeasureTheory.ContinuousOn.temperedRLIntegrable hα
          (continuousOn_const.mul (hΥ_cont.mono (Icc_subset_Icc_right hζ_cc.2)))
      have hint_c : MeasureTheory.TemperedRLIntegrable α ρ 0 (fun _ ↦ K * ‖ω‖) ζ :=
        MeasureTheory.ContinuousOn.temperedRLIntegrable hα continuousOn_const
      have htrl_le : ‖MeasureTheory.temperedRLIntegral α ρ 0
          (fun s ↦ Real.exp (-ρ * s) • tfsForcing A B f τ y s) ζ‖ ≤
          MeasureTheory.temperedRLIntegral α ρ 0 ((fun s ↦ K * Υ s) + fun _ ↦ K * ‖ω‖) ζ := by
        refine (MeasureTheory.norm_temperedRLIntegral_le hα hv_int).trans ?_
        rw [MeasureTheory.temperedRLIntegral_def]
        refine setIntegral_mono_on (MeasureTheory.temperedRLIntegrable_iff.mp (hv_int.norm hα))
          (MeasureTheory.temperedRLIntegrable_iff.mp (hint_Υ.add hint_c))
          measurableSet_Ioo fun s hs ↦ ?_
        have hpos : 0 ≤ Real.exp (-ρ * (ζ - s)) * (ζ - s) ^ (α - 1) / Real.Gamma α :=
          div_nonneg (mul_nonneg (Real.exp_nonneg _)
            (Real.rpow_nonneg (sub_pos.mpr hs.2).le _)) hG_pos.le
        simpa only [smul_eq_mul, Pi.add_apply] using mul_le_mul_of_nonneg_left (hF_maj s hs) hpos
      have hsplit := MeasureTheory.temperedRLIntegral_add hint_Υ hint_c
      have hΥ_int_eq : MeasureTheory.temperedRLIntegral α ρ 0 (fun s ↦ K * Υ s) ζ =
          H r * ∫ s in (0 : ℝ)..ζ, Real.exp (-ρ * (ζ - s)) * (ζ - s) ^ (α - 1) * Υ s := by
        rw [MeasureTheory.temperedRLIntegral_def, ← integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le hζ_pos.le, ← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun s _ ↦ by dsimp only [H]; rw [smul_eq_mul]; ring
      have hc_le : MeasureTheory.temperedRLIntegral α ρ 0 (fun _ ↦ K * ‖ω‖) ζ ≤
          (K * ζ ^ α / Real.Gamma (α + 1)) * ‖ω‖ := by
        refine (temperedRLIntegral_const_le_of_nonneg_rho hα hρ hζ.1 (by positivity)).trans_eq ?_
        ring
      have hFζ_le_Fr : F ζ ≤ F r := hF_mono hζ_cc hr_cc hζ.2
      have hconv_mono := integral_exp_neg_sub_rpow_mul_mono (ρ := ρ) hα hΥ_cont hΥ_nn hΥ_mono
        hζ_pos hζ.2 hr.2
      have hφζ_le : φ ζ ≤ F ζ + H r *
          ∫ s in (0 : ℝ)..ζ, Real.exp (-ρ * (ζ - s)) * (ζ - s) ^ (α - 1) * Υ s := by
        dsimp only [φ]
        rw [hy_ζ]
        calc ‖Real.exp (-ρ * ζ) • ω ⟨0, ⟨by linarith, le_rfl⟩⟩ +
              MeasureTheory.temperedRLIntegral α ρ 0
                (fun s ↦ Real.exp (-ρ * s) • tfsForcing A B f τ y s) ζ‖
            ≤ ‖Real.exp (-ρ * ζ) • ω ⟨0, ⟨by linarith, le_rfl⟩⟩‖ +
                ‖MeasureTheory.temperedRLIntegral α ρ 0
                  (fun s ↦ Real.exp (-ρ * s) • tfsForcing A B f τ y s) ζ‖ := norm_add_le _ _
          _ ≤ ‖ω‖ + (MeasureTheory.temperedRLIntegral α ρ 0 (fun s ↦ K * Υ s) ζ +
                MeasureTheory.temperedRLIntegral α ρ 0 (fun _ ↦ K * ‖ω‖) ζ) :=
              add_le_add hinit_le (htrl_le.trans_eq hsplit)
          _ ≤ ‖ω‖ + ((H r * ∫ s in (0 : ℝ)..ζ, Real.exp (-ρ * (ζ - s)) * (ζ - s) ^ (α - 1) * Υ s) +
                (K * ζ ^ α / Real.Gamma (α + 1)) * ‖ω‖) := by
              rw [hΥ_int_eq]; gcongr
          _ = F ζ + H r *
                ∫ s in (0 : ℝ)..ζ, Real.exp (-ρ * (ζ - s)) * (ζ - s) ^ (α - 1) * Υ s := by
              change ‖ω‖ + ((H r * _) + (K * ζ ^ α / Real.Gamma (α + 1)) * ‖ω‖) =
                (1 + K * ζ ^ α / Real.Gamma (α + 1)) * ‖ω‖ + H r * _
              ring
      exact hφζ_le.trans (add_le_add hFζ_le_Fr
        (mul_le_mul_of_nonneg_left hconv_mono (div_nonneg hK_nn hG_pos.le)))
  have hgron := MeasureTheory.tempered_fractional_gronwall_mittagLeffler_Icc
    hα hρ (fun s hs ↦ hΥ_nn s (Ioc_subset_Icc_self hs))
    (hΥ_cont.intervalIntegrable_of_Icc hT)
    hF_nn hF_mono (fun _ _ ↦ div_nonneg hK_nn hG_pos.le) monotoneOn_const hF0 hstep ht
  refine hgron.trans_eq ?_
  have hH_arg : H t * Real.Gamma α * t ^ α = (‖A‖ + ‖B‖ + 2 * Lf) * t ^ α := by
    change K / Real.Gamma α * Real.Gamma α * t ^ α = _
    rw [div_mul_cancel₀ _ hG_pos.ne']
  rw [hH_arg, delayIndepBound_def]
  change (1 + K * t ^ α / Real.Gamma (α + 1)) * ‖ω‖ * _ = _
  dsimp only [K]
  ring

/-- **Pointwise Mittag–Leffler trajectory bound for mild solutions**: on any real normed space $E$,
under the hypotheses of `sSup_norm_le_delayIndepBound_mul_norm_history`, every mild solution $y$
satisfies `‖y t‖ ≤ delayIndepBound α (‖A‖ + ‖B‖) Lf t * ‖ω‖` for all $t \in [0, T]$. -/
theorem norm_le_delayIndepBound_mul_norm_history
    {α ρ τ T Lf : ℝ} {A B : E →L[ℝ] E} {f : ℝ → E → E → E}
    {ω : C(Icc (-τ) 0, E)} {y : ℝ → E}
    (hα : 0 < α) (hρ : 0 ≤ ρ) (hτ : 0 ≤ τ) (hT : 0 ≤ T) (hLf : 0 ≤ Lf)
    (hf : ContinuousOn (fun p : ℝ × E × E ↦ f p.1 p.2.1 p.2.2) (Icc 0 T ×ˢ univ ×ˢ univ))
    (hf0 : ∀ t ∈ Icc 0 T, f t 0 0 = 0)
    (hlip : IsTrajectoryLipschitz τ T Lf f)
    (hy : IsMildSolution α ρ τ T A B f ω y)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖y t‖ ≤ delayIndepBound α (‖A‖ + ‖B‖) Lf t * ‖ω‖ := by
  have hy_cont : ContinuousOn (fun ζ ↦ ‖y ζ‖) (Icc 0 t) :=
    ((isMildSolution_iff.mp hy).1.mono
      (Icc_subset_Icc (by linarith) ht.2)).norm
  have hbdd : BddAbove ((fun ζ ↦ ‖y ζ‖) '' Icc 0 t) :=
    (isCompact_Icc.image_of_continuousOn hy_cont).bddAbove
  exact (le_csSup hbdd ⟨t, ⟨ht.1, le_rfl⟩, rfl⟩).trans
    (sSup_norm_le_delayIndepBound_mul_norm_history hα hρ hτ hT hLf hf hf0 hlip hy ht)

end TrajectoryEstimate

/-! ### 3. Delay-Independent Finite-Time Stability Criteria -/

section StabilityCriteria

/-- Evaluating `delayIndepBound α lamS Lf t ≤ ε / ξ` at $t = 0 \in [0, T]$ ($T \ge 0$) with
$\alpha > 0$ and $\xi > 0$ automatically yields $\xi \le \varepsilon$. -/
theorem xi_le_eps_of_delayIndepBound_le {α lamS Lf T ξ ε : ℝ}
    (hα : 0 < α) (hT : 0 ≤ T) (hξ : 0 < ξ)
    (hcnd : ∀ t ∈ Icc 0 T, delayIndepBound α lamS Lf t ≤ ε / ξ) :
    ξ ≤ ε := by
  have h0 : (1 : ℝ) ≤ ε / ξ := by
    simpa only [delayIndepBound_zero_t hα] using hcnd 0 ⟨le_rfl, hT⟩
  have h1 := (le_div_iff₀ hξ).mp h0
  linarith

/-- **Delay-independent finite-time stability on general real normed spaces**: if $\alpha > 0$,
$\rho \ge 0$, $\tau \ge 0$, $T \ge 0$, $\xi > 0$, $L_f \ge 0$, $f$ is continuous on
$[0, T] \times E \times E$ with $f(t, 0, 0) = 0$ and satisfies `IsTrajectoryLipschitz τ T Lf f`,
and `delayIndepBound α (‖A‖ + ‖B‖) Lf t ≤ ε / ξ` for all $t \in [0, T]$, then the delayed
tempered fractional system is finite-time stable with respect to $(\xi, \varepsilon, [0, T])$. -/
theorem isFiniteTimeStable_of_delayIndepBound_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α ρ τ T ξ ε Lf : ℝ} {A B : E →L[ℝ] E} {f : ℝ → E → E → E}
    (hα : 0 < α) (hρ : 0 ≤ ρ) (hτ : 0 ≤ τ) (hT : 0 ≤ T) (hξ : 0 < ξ) (hLf : 0 ≤ Lf)
    (hf : ContinuousOn (fun p : ℝ × E × E ↦ f p.1 p.2.1 p.2.2) (Icc 0 T ×ˢ univ ×ˢ univ))
    (hf0 : ∀ t ∈ Icc 0 T, f t 0 0 = 0)
    (hlip : IsTrajectoryLipschitz τ T Lf f)
    (hcnd : ∀ t ∈ Icc 0 T, delayIndepBound α (‖A‖ + ‖B‖) Lf t ≤ ε / ξ) :
    IsFiniteTimeStable α ρ τ T ξ ε A B f := by
  rw [isFiniteTimeStable_iff]
  intro ω hω y hy t ht
  have hpos : 0 < delayIndepBound α (‖A‖ + ‖B‖) Lf t :=
    delayIndepBound_pos hα (by positivity) ht.1
  have hy_le := norm_le_delayIndepBound_mul_norm_history hα hρ hτ hT hLf hf hf0 hlip hy ht
  have hlt : delayIndepBound α (‖A‖ + ‖B‖) Lf t * ‖ω‖ <
      delayIndepBound α (‖A‖ + ‖B‖) Lf t * ξ :=
    mul_lt_mul_of_pos_left hω hpos
  exact hy_le.trans_lt (hlt.trans_le ((le_div_iff₀ hξ).mp (hcnd t ht)))

/-- **Euclidean largest-singular-value delay-independent finite-time stability**: on
`EuclideanSpace ℝ (Fin n)`, if `delayIndepBound α (σ₀(A) + σ₀(B)) Lf t ≤ ε / ξ` on $[0, T]$
where $\sigma_0(A)$ and $\sigma_0(B)$ are the largest singular values of $A$ and $B$, then the
delayed tempered fractional system is finite-time stable with respect to
$(\xi, \varepsilon, [0, T])$. -/
theorem isFiniteTimeStable_euclidean_of_delayIndepBound_le
    {n : ℕ} {α ρ τ T ξ ε Lf : ℝ} (A B : Matrix (Fin n) (Fin n) ℝ)
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hα : 0 < α) (hρ : 0 ≤ ρ) (hτ : 0 ≤ τ) (hT : 0 ≤ T) (hξ : 0 < ξ) (hLf : 0 ≤ Lf)
    (hf : ContinuousOn
      (fun p : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ f p.1 p.2.1 p.2.2)
      (Icc 0 T ×ˢ univ ×ˢ univ))
    (hf0 : ∀ t ∈ Icc 0 T, f t 0 0 = 0)
    (hlip : IsTrajectoryLipschitz τ T Lf f)
    (hcnd : ∀ t ∈ Icc 0 T,
      delayIndepBound α
        ((Matrix.toEuclideanLin A).singularValues 0 +
          (Matrix.toEuclideanLin B).singularValues 0) Lf t ≤ ε / ξ) :
    IsFiniteTimeStable α ρ τ T ξ ε (euclideanMatrixCLM A) (euclideanMatrixCLM B) f := by
  refine isFiniteTimeStable_of_delayIndepBound_le hα hρ hτ hT hξ hLf hf hf0 hlip fun t ht ↦ ?_
  rw [norm_euclideanMatrixCLM_eq_singularValues_zero A,
    norm_euclideanMatrixCLM_eq_singularValues_zero B]
  exact hcnd t ht

/-- **Maximum-norm induced-operator-norm delay-independent finite-time stability**: on `Fin n → ℝ`
equipped with the coordinate maximum norm, if
`delayIndepBound α (‖maxNormMatrixCLM A‖ + ‖maxNormMatrixCLM B‖) Lf t ≤ ε / ξ` on $[0, T]$, then
the delayed tempered fractional system is finite-time stable with respect to
$(\xi, \varepsilon, [0, T])$. -/
theorem isFiniteTimeStable_maxNorm_of_delayIndepBound_le
    {n : ℕ} {α ρ τ T ξ ε Lf : ℝ} (A B : Matrix (Fin n) (Fin n) ℝ)
    {f : ℝ → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (hα : 0 < α) (hρ : 0 ≤ ρ) (hτ : 0 ≤ τ) (hT : 0 ≤ T) (hξ : 0 < ξ) (hLf : 0 ≤ Lf)
    (hf : ContinuousOn
      (fun p : ℝ × (Fin n → ℝ) × (Fin n → ℝ) ↦ f p.1 p.2.1 p.2.2)
      (Icc 0 T ×ˢ univ ×ˢ univ))
    (hf0 : ∀ t ∈ Icc 0 T, f t 0 0 = 0)
    (hlip : IsTrajectoryLipschitz τ T Lf f)
    (hcnd : ∀ t ∈ Icc 0 T,
      delayIndepBound α (‖maxNormMatrixCLM A‖ + ‖maxNormMatrixCLM B‖) Lf t ≤ ε / ξ) :
    IsFiniteTimeStable α ρ τ T ξ ε (maxNormMatrixCLM A) (maxNormMatrixCLM B) f :=
  isFiniteTimeStable_of_delayIndepBound_le hα hρ hτ hT hξ hLf hf hf0 hlip hcnd

/-- **Maximum-norm row-sum delay-independent finite-time stability**: if every absolute row sum of
$A$ and $B$ is bounded above by $C_A \ge 0$ and $C_B \ge 0$, respectively, and
`delayIndepBound α (C_A + C_B) Lf t ≤ ε / ξ` on $[0, T]$, then the maximum-norm delayed tempered
fractional system on `Fin n → ℝ` is finite-time stable with respect to
$(\xi, \varepsilon, [0, T])$. -/
theorem isFiniteTimeStable_maxNorm_of_row_sum_delayIndepBound_le
    {n : ℕ} {α ρ τ T ξ ε Lf CA CB : ℝ} (A B : Matrix (Fin n) (Fin n) ℝ)
    {f : ℝ → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (hα : 0 < α) (hρ : 0 ≤ ρ) (hτ : 0 ≤ τ) (hT : 0 ≤ T) (hξ : 0 < ξ) (hLf : 0 ≤ Lf)
    (hCA : 0 ≤ CA) (hCB : 0 ≤ CB)
    (hrowA : ∀ i : Fin n, ∑ j : Fin n, |A i j| ≤ CA)
    (hrowB : ∀ i : Fin n, ∑ j : Fin n, |B i j| ≤ CB)
    (hf : ContinuousOn
      (fun p : ℝ × (Fin n → ℝ) × (Fin n → ℝ) ↦ f p.1 p.2.1 p.2.2)
      (Icc 0 T ×ˢ univ ×ˢ univ))
    (hf0 : ∀ t ∈ Icc 0 T, f t 0 0 = 0)
    (hlip : IsTrajectoryLipschitz τ T Lf f)
    (hcnd : ∀ t ∈ Icc 0 T, delayIndepBound α (CA + CB) Lf t ≤ ε / ξ) :
    IsFiniteTimeStable α ρ τ T ξ ε (maxNormMatrixCLM A) (maxNormMatrixCLM B) f := by
  have hnormA : ‖maxNormMatrixCLM A‖ ≤ CA := norm_maxNormMatrixCLM_le_of_row_sum_le A hCA hrowA
  have hnormB : ‖maxNormMatrixCLM B‖ ≤ CB := norm_maxNormMatrixCLM_le_of_row_sum_le B hCB hrowB
  refine isFiniteTimeStable_maxNorm_of_delayIndepBound_le A B hα hρ hτ hT hξ hLf hf hf0 hlip
    fun t ht ↦ ?_
  exact (delayIndepBound_mono_params hα ht.1 (by positivity) (add_le_add hnormA hnormB) le_rfl
    ).trans (hcnd t ht)

/-- **Homogeneous delay-independent finite-time stability on general real normed spaces**: if
$\alpha > 0$, $\rho \ge 0$, $\tau \ge 0$, $T \ge 0$, $\xi > 0$, and
`delayIndepBound α (‖A‖ + ‖B‖) 0 t ≤ ε / ξ` on $[0, T]$, then the homogeneous delayed tempered
fractional system ($f = 0$) is finite-time stable with respect to $(\xi, \varepsilon, [0, T])$. -/
theorem isFiniteTimeStable_homogeneous_of_delayIndepBound_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α ρ τ T ξ ε : ℝ} {A B : E →L[ℝ] E}
    (hα : 0 < α) (hρ : 0 ≤ ρ) (hτ : 0 ≤ τ) (hT : 0 ≤ T) (hξ : 0 < ξ)
    (hcnd : ∀ t ∈ Icc 0 T, delayIndepBound α (‖A‖ + ‖B‖) 0 t ≤ ε / ξ) :
    IsFiniteTimeStable α ρ τ T ξ ε A B 0 :=
  isFiniteTimeStable_of_delayIndepBound_le hα hρ hτ hT hξ le_rfl continuousOn_const
    (fun _ _ ↦ rfl) (isTrajectoryLipschitz_zero le_rfl) hcnd

/-- **Homogeneous Euclidean largest-singular-value delay-independent finite-time stability**: on
`EuclideanSpace ℝ (Fin n)`, if `delayIndepBound α (σ₀(A) + σ₀(B)) 0 t ≤ ε / ξ` on $[0, T]$, then
the homogeneous delayed tempered fractional system is finite-time stable with respect to
$(\xi, \varepsilon, [0, T])$. -/
theorem isFiniteTimeStable_homogeneous_euclidean_of_delayIndepBound_le
    {n : ℕ} {α ρ τ T ξ ε : ℝ} (A B : Matrix (Fin n) (Fin n) ℝ)
    (hα : 0 < α) (hρ : 0 ≤ ρ) (hτ : 0 ≤ τ) (hT : 0 ≤ T) (hξ : 0 < ξ)
    (hcnd : ∀ t ∈ Icc 0 T,
      delayIndepBound α
        ((Matrix.toEuclideanLin A).singularValues 0 +
          (Matrix.toEuclideanLin B).singularValues 0) 0 t ≤ ε / ξ) :
    IsFiniteTimeStable α ρ τ T ξ ε (euclideanMatrixCLM A) (euclideanMatrixCLM B) 0 :=
  isFiniteTimeStable_euclidean_of_delayIndepBound_le A B hα hρ hτ hT hξ le_rfl continuousOn_const
    (fun _ _ ↦ rfl) (isTrajectoryLipschitz_zero le_rfl) hcnd

/-- **Homogeneous maximum-norm delay-independent finite-time stability**: on `Fin n → ℝ`, if
`delayIndepBound α (‖maxNormMatrixCLM A‖ + ‖maxNormMatrixCLM B‖) 0 t ≤ ε / ξ` on $[0, T]$, then
the homogeneous delayed tempered fractional system is finite-time stable with respect to
$(\xi, \varepsilon, [0, T])$. -/
theorem isFiniteTimeStable_homogeneous_maxNorm_of_delayIndepBound_le
    {n : ℕ} {α ρ τ T ξ ε : ℝ} (A B : Matrix (Fin n) (Fin n) ℝ)
    (hα : 0 < α) (hρ : 0 ≤ ρ) (hτ : 0 ≤ τ) (hT : 0 ≤ T) (hξ : 0 < ξ)
    (hcnd : ∀ t ∈ Icc 0 T,
      delayIndepBound α (‖maxNormMatrixCLM A‖ + ‖maxNormMatrixCLM B‖) 0 t ≤ ε / ξ) :
    IsFiniteTimeStable α ρ τ T ξ ε (maxNormMatrixCLM A) (maxNormMatrixCLM B) 0 :=
  isFiniteTimeStable_maxNorm_of_delayIndepBound_le A B hα hρ hτ hT hξ le_rfl continuousOn_const
    (fun _ _ ↦ rfl) (isTrajectoryLipschitz_zero le_rfl) hcnd

/-- **Untempered Caputo ($\rho = 0$) homogeneous delay-independent finite-time stability** on
arbitrary real normed spaces: if $\alpha > 0$, $\tau \ge 0$, $T \ge 0$, $\xi > 0$, and
`delayIndepBound α (‖A‖ + ‖B‖) 0 t ≤ ε / ξ` on $[0, T]$, then `IsFiniteTimeStable α 0 τ T ξ ε A B 0`
holds. -/
theorem isFiniteTimeStable_caputo_homogeneous_of_delayIndepBound_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α τ T ξ ε : ℝ} {A B : E →L[ℝ] E}
    (hα : 0 < α) (hτ : 0 ≤ τ) (hT : 0 ≤ T) (hξ : 0 < ξ)
    (hcnd : ∀ t ∈ Icc 0 T, delayIndepBound α (‖A‖ + ‖B‖) 0 t ≤ ε / ξ) :
    IsFiniteTimeStable α 0 τ T ξ ε A B 0 :=
  isFiniteTimeStable_homogeneous_of_delayIndepBound_le hα le_rfl hτ hT hξ hcnd

/-- **Untempered Caputo ($\rho = 0$) homogeneous Euclidean largest-singular-value finite-time
stability** on `EuclideanSpace ℝ (Fin n)`. -/
theorem isFiniteTimeStable_caputo_homogeneous_euclidean_of_delayIndepBound_le
    {n : ℕ} {α τ T ξ ε : ℝ} (A B : Matrix (Fin n) (Fin n) ℝ)
    (hα : 0 < α) (hτ : 0 ≤ τ) (hT : 0 ≤ T) (hξ : 0 < ξ)
    (hcnd : ∀ t ∈ Icc 0 T,
      delayIndepBound α
        ((Matrix.toEuclideanLin A).singularValues 0 +
          (Matrix.toEuclideanLin B).singularValues 0) 0 t ≤ ε / ξ) :
    IsFiniteTimeStable α 0 τ T ξ ε (euclideanMatrixCLM A) (euclideanMatrixCLM B) 0 :=
  isFiniteTimeStable_homogeneous_euclidean_of_delayIndepBound_le A B hα le_rfl hτ hT hξ hcnd

/-- **Untempered Caputo ($\rho = 0$) homogeneous maximum-norm finite-time stability** on
`Fin n → ℝ`. -/
theorem isFiniteTimeStable_caputo_homogeneous_maxNorm_of_delayIndepBound_le
    {n : ℕ} {α τ T ξ ε : ℝ} (A B : Matrix (Fin n) (Fin n) ℝ)
    (hα : 0 < α) (hτ : 0 ≤ τ) (hT : 0 ≤ T) (hξ : 0 < ξ)
    (hcnd : ∀ t ∈ Icc 0 T,
      delayIndepBound α (‖maxNormMatrixCLM A‖ + ‖maxNormMatrixCLM B‖) 0 t ≤ ε / ξ) :
    IsFiniteTimeStable α 0 τ T ξ ε (maxNormMatrixCLM A) (maxNormMatrixCLM B) 0 :=
  isFiniteTimeStable_homogeneous_maxNorm_of_delayIndepBound_le A B hα le_rfl hτ hT hξ hcnd

/-- Classical-solution trajectory bound for the untempered Caputo ($\rho = 0$) homogeneous delayed
fractional system on a real Banach space $E$ when $0 < \alpha < 1$: under
`delayIndepBound α (‖A‖ + ‖B‖) 0 s ≤ ε / ξ` on $[0, T]$, every classical solution $y$ starting from
$\omega$ with $\|\omega\| < \xi$ satisfies $\|y(t)\| < \varepsilon$ on $[0, T]$. -/
theorem norm_lt_caputo_homogeneous_of_delayIndepBound_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {α τ T ξ ε : ℝ} {A B : E →L[ℝ] E} {ω : C(Icc (-τ) 0, E)} {y : ℝ → E}
    (hα0 : 0 < α) (hα1 : α < 1) (hτ : 0 ≤ τ) (hT : 0 ≤ T) (hξ : 0 < ξ)
    (hcnd : ∀ s ∈ Icc 0 T, delayIndepBound α (‖A‖ + ‖B‖) 0 s ≤ ε / ξ)
    (hω : ‖ω‖ < ξ) (hy : IsClassicalSolution α 0 τ T A B 0 ω y)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖y t‖ < ε :=
  (isFiniteTimeStable_caputo_homogeneous_of_delayIndepBound_le hα0 hτ hT hξ hcnd
    ).norm_lt_of_isClassicalSolution hα0 hα1 hω hy ht

/-- Classical-solution trajectory bound for the untempered Caputo ($\rho = 0$) homogeneous delayed
fractional system on `EuclideanSpace ℝ (Fin n)` when $0 < \alpha < 1$ under the largest-singular-
value envelope condition. -/
theorem norm_lt_caputo_homogeneous_euclidean_of_delayIndepBound_le
    {n : ℕ} {α τ T ξ ε : ℝ} (A B : Matrix (Fin n) (Fin n) ℝ)
    {ω : C(Icc (-τ) 0, EuclideanSpace ℝ (Fin n))}
    {y : ℝ → EuclideanSpace ℝ (Fin n)}
    (hα0 : 0 < α) (hα1 : α < 1) (hτ : 0 ≤ τ) (hT : 0 ≤ T) (hξ : 0 < ξ)
    (hcnd : ∀ s ∈ Icc 0 T,
      delayIndepBound α
        ((Matrix.toEuclideanLin A).singularValues 0 +
          (Matrix.toEuclideanLin B).singularValues 0) 0 s ≤ ε / ξ)
    (hω : ‖ω‖ < ξ)
    (hy : IsClassicalSolution α 0 τ T (euclideanMatrixCLM A) (euclideanMatrixCLM B) 0 ω y)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖y t‖ < ε :=
  (isFiniteTimeStable_caputo_homogeneous_euclidean_of_delayIndepBound_le A B hα0 hτ hT hξ hcnd
    ).norm_lt_of_isClassicalSolution hα0 hα1 hω hy ht

end StabilityCriteria

/-! ### 4. Counterexamples to Unscaled Singular-Value Envelopes in the Maximum Norm -/

section Counterexamples

private lemma three_quarters_le_gamma_half_mul_add_one (k : ℕ) :
    (3 / 4 : ℝ) ≤ Real.Gamma ((1 / 2 : ℝ) * (k : ℝ) + 1) := by
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have harg : (1 / 2 : ℝ) * (((m + m : ℕ) : ℝ)) + 1 = (m : ℝ) + 1 := by push_cast; ring
    rw [harg, Real.Gamma_nat_eq_factorial]
    have hfac : (1 : ℝ) ≤ (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
    linarith
  · have harg : (1 / 2 : ℝ) * (((2 * m + 1 : ℕ) : ℝ)) + 1 = (m : ℝ) + 3 / 2 := by
      push_cast; ring
    rw [harg]
    clear harg
    induction m with
    | zero =>
      rw [Nat.cast_zero, zero_add, show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num,
        Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
      have hsqrt : (3 / 2 : ℝ) ≤ √π := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]
        exact Real.sqrt_le_sqrt (by linarith [Real.pi_gt_three])
      linarith
    | succ m ih =>
      rw [Nat.cast_succ, show (m : ℝ) + 1 + 3 / 2 = ((m : ℝ) + 3 / 2) + 1 by ring]
      have hx1 : (1 : ℝ) ≤ (m : ℝ) + 3 / 2 := by linarith [Nat.cast_nonneg (α := ℝ) m]
      rw [Real.Gamma_add_one (by positivity)]
      nlinarith

private lemma mittagLefflerOne_half_le_of_nonneg_of_lt_one {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    Real.mittagLefflerOne (1 / 2) z ≤ (4 / 3 : ℝ) / (1 - z) := by
  have hsum1 := Real.hasSum_mittagLeffler (by norm_num : (0 : ℝ) < 1 / 2) 1 z
  have hsum2 := (hasSum_geometric_of_lt_one hz0 hz1).mul_left (4 / 3 : ℝ)
  rw [Real.mittagLefflerOne_def, ← hsum1.tsum_eq,
    show (4 / 3 : ℝ) / (1 - z) = (4 / 3 : ℝ) * (1 - z)⁻¹ from div_eq_mul_inv _ _,
    ← hsum2.tsum_eq]
  refine hsum1.summable.tsum_le_tsum (fun k ↦ ?_) hsum2.summable
  have hG := three_quarters_le_gamma_half_mul_add_one k
  calc z ^ k / Real.Gamma ((1 / 2 : ℝ) * (k : ℝ) + 1)
      ≤ z ^ k / (3 / 4 : ℝ) :=
        div_le_div_of_nonneg_left (pow_nonneg hz0 k) (by norm_num) hG
    _ = (4 / 3 : ℝ) * z ^ k := by ring

private lemma delayIndepBound_counterexample_lt {Lf : ℝ} (hLf0 : 0 ≤ Lf)
    (hLf1 : Lf ≤ 1 / 1000) :
    delayIndepBound (1 / 2) 10 Lf (1 / 400) < 59 / 10 := by
  have hrpow : (1 / 400 : ℝ) ^ (1 / 2 : ℝ) = 1 / 20 := by
    rw [show (1 / 400 : ℝ) = (1 / 20 : ℝ) ^ (2 : ℝ) by norm_num,
      ← Real.rpow_mul (by positivity)]
    norm_num
  rw [delayIndepBound_def, hrpow]
  let z : ℝ := (10 + 2 * Lf) * (1 / 20 : ℝ)
  change (1 + z / Real.Gamma (1 / 2 + 1)) * Real.mittagLefflerOne (1 / 2) z < 59 / 10
  have hz0 : 0 ≤ z := by dsimp [z]; linarith
  have hz_le : z ≤ 11 / 20 := by dsimp [z]; linarith
  have hml : Real.mittagLefflerOne (1 / 2) z ≤ 80 / 27 := by
    calc Real.mittagLefflerOne (1 / 2) z
        ≤ (4 / 3 : ℝ) / (1 - z) := mittagLefflerOne_half_le_of_nonneg_of_lt_one hz0 (by linarith)
      _ ≤ (4 / 3 : ℝ) / (9 / 20 : ℝ) :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
      _ = 80 / 27 := by norm_num
  have hG32 : (3 / 4 : ℝ) ≤ Real.Gamma (1 / 2 + 1) := by
    simpa using three_quarters_le_gamma_half_mul_add_one 1
  have hfac1 : 1 + z / Real.Gamma (1 / 2 + 1) ≤ 26 / 15 := by
    have := div_le_div₀ (by norm_num) hz_le (by norm_num) hG32; linarith
  have hprod : (1 + z / Real.Gamma (1 / 2 + 1)) * Real.mittagLefflerOne (1 / 2) z ≤
      (26 / 15 : ℝ) * (80 / 27 : ℝ) :=
    mul_le_mul hfac1 hml (Real.mittagLefflerOne_pos (by norm_num) hz0).le (by positivity)
  linarith

private lemma singularValues_zero_add_firstRowConstMatrix_hundred :
    (Matrix.toEuclideanLin (0 : Matrix (Fin 100) (Fin 100) ℝ)).singularValues 0 +
      (Matrix.toEuclideanLin (firstRowConstMatrix 100 1)).singularValues 0 = 10 := by
  have hA : (Matrix.toEuclideanLin (0 : Matrix (Fin 100) (Fin 100) ℝ)).singularValues 0 = 0 := by
    rw [← norm_euclideanMatrixCLM_eq_singularValues_zero]
    have hz : euclideanMatrixCLM (0 : Matrix (Fin 100) (Fin 100) ℝ) = 0 := by
      ext x i; simp [euclideanMatrixCLM_apply]
    rw [hz, norm_zero]
  have hB : (Matrix.toEuclideanLin (firstRowConstMatrix 100 1)).singularValues 0 = 10 := by
    rw [singularValues_zero_firstRowConstMatrix (by norm_num) zero_le_one, one_mul, Nat.cast_ofNat,
      show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by positivity)]
  rw [hA, hB, zero_add]

private lemma not_isFiniteTimeStable_counterexample_of_lt {ε : ℝ} (hε : ε < 59 / 10) :
    ¬ IsFiniteTimeStable (1 / 2) (1 / 100) 1 (1 / 400) 1 ε
      (maxNormMatrixCLM (0 : Matrix (Fin 100) (Fin 100) ℝ))
      (maxNormMatrixCLM (firstRowConstMatrix 100 1)) 0 := by
  intro hstab
  let c : ℝ := 99 / 100
  let B : Matrix (Fin 100) (Fin 100) ℝ := firstRowConstMatrix 100 1
  let ω : C(Icc (-1 : ℝ) 0, Fin 100 → ℝ) :=
    ContinuousMap.const (Icc (-1 : ℝ) 0) (fun _ : Fin 100 ↦ c)
  have hω_lt : ‖ω‖ < 1 := by
    rw [ContinuousMap.norm_lt_iff ω zero_lt_one]; intro s
    have hle : ‖ω s‖ ≤ 99 / 100 := by
      rw [pi_norm_le_iff_of_nonneg (by positivity)]; intro i
      simp only [ω, ContinuousMap.const_apply, c, Real.norm_eq_abs]; norm_num
    linarith
  let y : ℝ → (Fin 100 → ℝ) := fun t i ↦
    if t ≤ 0 then c
    else if i.val = 0 then
      c * Real.exp (-(1 / 100 : ℝ) * t) * (1 + 100 * Real.sqrt t / Real.Gamma (3 / 2 : ℝ))
    else c * Real.exp (-(1 / 100 : ℝ) * t)
  have hy_cont : Continuous y := by
    refine continuous_pi fun i ↦ ?_
    refine continuous_if_le continuous_id continuous_const continuousOn_const ?_ fun t ht ↦ ?_
    · by_cases hi : i.val = 0
      · simp only [hi, ↓reduceIte]
        exact ((continuous_const.mul
          (Real.continuous_exp.comp (continuous_const.mul continuous_id))).mul
          (continuous_const.add ((continuous_const.mul Real.continuous_sqrt).div_const _))
          ).continuousOn
      · simp only [hi, ↓reduceIte]
        exact (continuous_const.mul
          (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousOn
    · subst ht
      split_ifs <;> simp
  have hy_mild : IsMildSolution (1 / 2) (1 / 100) 1 (1 / 400)
      (maxNormMatrixCLM (0 : Matrix (Fin 100) (Fin 100) ℝ))
      (maxNormMatrixCLM B) 0 ω y := by
    rw [isMildSolution_iff]
    refine ⟨hy_cont.continuousOn, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · ext i; simp [y, ht.2, ω]
    · rw [MeasureTheory.temperedRLIntegral_exp_neg_smul]
      let v₀ : Fin 100 → ℝ := fun i ↦ if i.val = 0 then (100 : ℝ) * 1 * c else 0
      have hcongr : MeasureTheory.riemannLiouvilleIntegral (1 / 2) 0
          (tfsForcing (maxNormMatrixCLM 0) (maxNormMatrixCLM B) 0 1 y) t =
          MeasureTheory.riemannLiouvilleIntegral (1 / 2) 0 (fun _ : ℝ ↦ v₀) t := by
        refine MeasureTheory.riemannLiouvilleIntegral_congr fun s hs ↦ ?_
        have hs1 : s - 1 ≤ 0 := by linarith [hs.2, ht.2]
        have hy_del : y (s - 1) = fun _ : Fin 100 ↦ c := by ext i; simp [y, hs1]
        rw [tfsForcing_zero_nonlinearity, maxNormMatrixCLM_apply, Matrix.zero_mulVec, zero_add,
          maxNormMatrixCLM_apply, hy_del]
        simpa only [B, v₀, Nat.cast_ofNat] using mulVec_firstRowConstMatrix_ones (n := 100) 1 c
      rw [hcongr, MeasureTheory.riemannLiouvilleIntegral_const (by norm_num) ht.1 v₀]
      have hy0 : y 0 = fun _ : Fin 100 ↦ c := by ext i; simp [y]
      rw [hy0]
      rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
      · ext i; simp [y]
      · ext i
        have hnot : ¬ t ≤ 0 := not_le.mpr ht_pos
        simp only [y, hnot, ↓reduceIte, sub_zero, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num, ← Real.sqrt_eq_rpow]
        by_cases hi : i.val = 0
        · simp only [v₀, hi, ↓reduceIte]; ring
        · simp only [v₀, hi, ↓reduceIte, mul_zero, add_zero]; ring
  have hy_lt : ‖y (1 / 400)‖ < ε :=
    (isFiniteTimeStable_iff.mp hstab) ω hω_lt y hy_mild (1 / 400) ⟨by norm_num, le_rfl⟩
  let i₀ : Fin 100 := ⟨0, by norm_num⟩
  have hsqrt : Real.sqrt (1 / 400 : ℝ) = 1 / 20 := by
    rw [show (1 / 400 : ℝ) = (1 / 20 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by positivity)]
  have hexp_lb : (39999 / 40000 : ℝ) ≤ Real.exp (-(1 / 100 : ℝ) * (1 / 400 : ℝ)) := by
    have h := Real.add_one_le_exp (-(1 / 40000 : ℝ))
    rw [show -(1 / 100 : ℝ) * (1 / 400 : ℝ) = -(1 / 40000 : ℝ) by norm_num]; linarith
  have hG_pos : 0 < Real.Gamma (3 / 2 : ℝ) := Real.Gamma_pos_of_pos (by norm_num)
  have hG_lt : Real.Gamma (3 / 2 : ℝ) < 1 := Real.Gamma_three_div_two_lt_one
  have hfac_lb : (6 : ℝ) ≤ 1 + 100 * Real.sqrt (1 / 400 : ℝ) / Real.Gamma (3 / 2 : ℝ) := by
    rw [hsqrt, show (100 : ℝ) * (1 / 20 : ℝ) = 5 by norm_num]
    have h5 : (5 : ℝ) / 1 < 5 / Real.Gamma (3 / 2 : ℝ) :=
      div_lt_div_of_pos_left (by norm_num) hG_pos hG_lt
    linarith
  have hy_i₀ : (59 / 10 : ℝ) < y (1 / 400) i₀ := by
    have hnot : ¬ (1 / 400 : ℝ) ≤ 0 := by norm_num
    simp only [y, hnot, ↓reduceIte, i₀, c]
    have hprod1 : (99 / 100 : ℝ) * (39999 / 40000 : ℝ) ≤
        (99 / 100 : ℝ) * Real.exp (-(1 / 100 : ℝ) * (1 / 400 : ℝ)) :=
      mul_le_mul_of_nonneg_left hexp_lb (by norm_num)
    have hprod2 : ((99 / 100 : ℝ) * (39999 / 40000 : ℝ)) * 6 ≤
        ((99 / 100 : ℝ) * Real.exp (-(1 / 100 : ℝ) * (1 / 400 : ℝ))) *
          (1 + 100 * Real.sqrt (1 / 400 : ℝ) / Real.Gamma (3 / 2 : ℝ)) :=
      mul_le_mul hprod1 hfac_lb (by norm_num) (by positivity)
    linarith
  have hy_norm_lb : (59 / 10 : ℝ) < ‖y (1 / 400)‖ :=
    hy_i₀.trans_le ((le_abs_self _).trans
      (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm (y (1 / 400)) i₀))
  linarith

/-- **Counterexample to the unscaled singular-value homogeneous delay-independent criterion in the
vector maximum norm**: there exist $n > 0$, $\alpha \in (0, 1)$, $\rho \in (0, 1]$, $\tau > 0$,
$T > 0$, $\xi > 0$, $\varepsilon \ge \xi$, and $n \times n$ matrices $A, B$ such that
`delayIndepBound α (σ₀(A) + σ₀(B)) 0 t ≤ ε / ξ` holds on $[0, T]$, yet the homogeneous system on
`Fin n → ℝ` (with the coordinate maximum norm) is **not** finite-time stable with respect to
$(\xi, \varepsilon, [0, T])$. -/
theorem exists_not_isFiniteTimeStable_homogeneous_maxNorm_singularValues_delayIndep :
    ∃ (n : ℕ) (α ρ τ T ξ ε : ℝ) (A B : Matrix (Fin n) (Fin n) ℝ),
      0 < n ∧ 0 < α ∧ α < 1 ∧ 0 < ρ ∧ ρ ≤ 1 ∧ 0 < τ ∧ 0 < T ∧
      0 < ξ ∧ 0 < ε ∧ ξ ≤ ε ∧
      (∀ t ∈ Icc 0 T,
        delayIndepBound α
          ((Matrix.toEuclideanLin A).singularValues 0 +
            (Matrix.toEuclideanLin B).singularValues 0) 0 t ≤ ε / ξ) ∧
      ¬ IsFiniteTimeStable α ρ τ T ξ ε (maxNormMatrixCLM A) (maxNormMatrixCLM B) 0 := by
  let A : Matrix (Fin 100) (Fin 100) ℝ := 0
  let B : Matrix (Fin 100) (Fin 100) ℝ := firstRowConstMatrix 100 1
  let ε : ℝ := delayIndepBound (1 / 2) 10 0 (1 / 400)
  have h1_le_ε : 1 ≤ ε := one_le_delayIndepBound (by norm_num) (by norm_num) (by norm_num)
  refine ⟨100, 1 / 2, 1 / 100, 1, 1 / 400, 1, ε, A, B,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    zero_lt_one, zero_lt_one.trans_le h1_le_ε, h1_le_ε, ?_, ?_⟩
  · rw [singularValues_zero_add_firstRowConstMatrix_hundred, div_one,
      forall_Icc_delayIndepBound_le_iff_at_right (by norm_num) (by norm_num) (by norm_num)]
  · exact not_isFiniteTimeStable_counterexample_of_lt
      (delayIndepBound_counterexample_lt le_rfl (by norm_num))

/-- **Counterexample to the unscaled singular-value delay-independent criterion in the vector
maximum norm under all standing assumptions**: there exist $n > 0$, $\alpha \in (0, 1)$,
$\rho \in (0, 1]$, $\tau > 0$, $T > 0$, $L_f > 0$, $\xi > 0$, $\varepsilon \ge \xi$, $n \times n$
matrices $A, B$, and continuous $f$ with $f(t, 0, 0) = 0$ satisfying
`IsTrajectoryLipschitz τ T Lf f` and `delayIndepBound α (σ₀(A) + σ₀(B)) Lf t ≤ ε / ξ` on $[0, T]$,
yet the system on `Fin n → ℝ` (with the coordinate maximum norm) is **not** finite-time stable with
respect to $(\xi, \varepsilon, [0, T])$. -/
theorem exists_not_isFiniteTimeStable_maxNorm_singularValues_delayIndep :
    ∃ (n : ℕ) (α ρ τ T ξ ε Lf : ℝ) (A B : Matrix (Fin n) (Fin n) ℝ)
      (f : ℝ → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)),
      0 < n ∧ 0 < α ∧ α < 1 ∧ 0 < ρ ∧ ρ ≤ 1 ∧ 0 < τ ∧ 0 < T ∧ 0 < Lf ∧
      0 < ξ ∧ 0 < ε ∧ ξ ≤ ε ∧
      ContinuousOn
        (fun p : ℝ × (Fin n → ℝ) × (Fin n → ℝ) ↦ f p.1 p.2.1 p.2.2)
        (Icc 0 T ×ˢ univ ×ˢ univ) ∧
      (∀ t ∈ Icc 0 T, f t 0 0 = 0) ∧
      IsTrajectoryLipschitz τ T Lf f ∧
      (∀ t ∈ Icc 0 T,
        delayIndepBound α
          ((Matrix.toEuclideanLin A).singularValues 0 +
            (Matrix.toEuclideanLin B).singularValues 0) Lf t ≤ ε / ξ) ∧
      ¬ IsFiniteTimeStable α ρ τ T ξ ε (maxNormMatrixCLM A) (maxNormMatrixCLM B) f := by
  let A : Matrix (Fin 100) (Fin 100) ℝ := 0
  let B : Matrix (Fin 100) (Fin 100) ℝ := firstRowConstMatrix 100 1
  let Lf : ℝ := 1 / 1000
  let ε : ℝ := delayIndepBound (1 / 2) 10 Lf (1 / 400)
  have h1_le_ε : 1 ≤ ε := one_le_delayIndepBound (by norm_num) (by norm_num) (by norm_num)
  refine ⟨100, 1 / 2, 1 / 100, 1, 1 / 400, 1, ε, Lf, A, B, 0,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num,
    zero_lt_one, zero_lt_one.trans_le h1_le_ε, h1_le_ε,
    continuousOn_const, fun _ _ ↦ rfl, isTrajectoryLipschitz_zero (by norm_num), ?_, ?_⟩
  · rw [singularValues_zero_add_firstRowConstMatrix_hundred, div_one,
      forall_Icc_delayIndepBound_le_iff_at_right (by norm_num) (by norm_num) (by norm_num)]
  · exact not_isFiniteTimeStable_counterexample_of_lt
      (delayIndepBound_counterexample_lt (by norm_num) le_rfl)

end Counterexamples

end Papers.arxiv_2311_06608
