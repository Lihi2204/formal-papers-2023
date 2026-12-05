module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chami Kariyapperuma, Kushani De Silva,
   "Bilingualism beyond a transitional state and its societal stability", arXiv:2306.09041
   (v1), https://arxiv.org/abs/2306.09041v1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_09041.CoexistenceInvariantBox

import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Global Phase-Portrait Stability of Coexistence ($\alpha - \beta < 1$)

This module proves the global coexistence-stability theorems of Sections 4.1–4.3 of
C. Kariyapperuma and K. De Silva, *Bilingualism beyond a transitional state and its societal
stability* (`arXiv:2306.09041v1`), for the unique global forward solutions
$x(t) = (m_1(t), m_2(t), b(t))$ of $\dot x = \mathrm{vecField}\, p\, x$ in $\Delta_2^\circ$:

Using the convex detailed-balance Lyapunov function (`lyapunovV`)
$$V(m_1, m_2, b) = \frac{1}{c+1}\left(\frac{m_1^{c+1}}{r_1^c} + \frac{m_2^{c+1}}{r_2^c} +
  b^{c+1}\right), \qquad c = \beta + 1 - \alpha > 0,$$
on the positively invariant compact interior box $K(\eta, M) \subset \Delta_2^\circ$ from
`CoexistenceInvariantBox`, we prove $V(x(t)) - V(E_7)$ satisfies a linear differential
dissipation inequality $\frac{d}{dt}(V(x(t)) - V(E_7)) \le -\kappa (V(x(t)) - V(E_7))$ with
$\kappa > 0$, yielding **global asymptotic stability** of $E_7$ on $\Delta_2^\circ$ for
**every** $\alpha - \beta < 1$ (`tendsto_eqE7_of_lt`, `exists_globalSol_tendsto_eqE7_of_lt`,
`isGloballyAsymptoticallyStableIn_openSimplex_eqE7`).

## Main declarations

- `Papers.arxiv_2306_09041.lyapunovV`, `Papers.arxiv_2306_09041.lyapunovV_def`.
- `Papers.arxiv_2306_09041.tendsto_eqE7_of_lt`,
  `Papers.arxiv_2306_09041.exists_globalSol_tendsto_eqE7_of_lt`,
  `Papers.arxiv_2306_09041.isGloballyAsymptoticallyStableIn_openSimplex_eqE7`.

## Source correspondence

- `LD_preprint.tex` (`arXiv:2306.09041v1`), Sections 4.1–4.3
  (Fig. 2 , Fig. 3 , Figs. 4–7).

## Formalization notes

- Sections 4.1–4.3 and 5 (`LD_preprint.tex`, lines 326, 355, 371, 399, 432–449) infer from
  finite-time numerical integration that $E_7$ is globally stable only for $\alpha - \beta < d$
  with $d \approx 0.75 \pm 0.15 \in (0.5, 0.9)$ and that solutions converge to $E_6, E_4$, or
  $E_3$ for $\alpha - \beta \in (d, 1)$. Theorems `tendsto_eqE7_of_lt` and
  `isGloballyAsymptoticallyStableIn_openSimplex_eqE7` establish global asymptotic stability of
  $E_7$ on $\Delta_2^\circ$ for **all** $\alpha - \beta < 1$; see `CoexistenceWitnesses` for
  the figure trajectory witnesses.
-/

public section

namespace Papers.arxiv_2306_09041

open Filter Set
open scoped Topology

section GlobalSimplexHelpers

private lemma continuousOn_coord {n : ℕ} {D : Set ℝ} {x : ℝ → Fin n → ℝ}
    (hx : ContinuousOn x D) (i : Fin n) : ContinuousOn (fun t ↦ x t i) D :=
  (continuous_apply i).comp_continuousOn hx

private lemma hasDerivWithinAt_coord {n : ℕ} {D : Set ℝ} {x : ℝ → Fin n → ℝ} {v : Fin n → ℝ}
    {t : ℝ} (hx : HasDerivWithinAt x v D t) (i : Fin n) :
    HasDerivWithinAt (fun u ↦ x u i) (v i) D t :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).hasFDerivAt.comp_hasDerivWithinAt
    t hx

private lemma antitoneOn_Icc_of_deriv_nonpos {f f' : ℝ → ℝ} {a b : ℝ}
    (hf : ContinuousOn f (Icc a b)) (hd : ∀ s ∈ Ioo a b, HasDerivAt f (f' s) s)
    (hle : ∀ s ∈ Ioo a b, f' s ≤ 0) : AntitoneOn f (Icc a b) :=
  antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b) hf
    (fun s hs ↦ (hd s ((interior_Icc (a := a) (b := b)).symm ▸ hs)).hasDerivWithinAt)
    (fun s hs ↦ hle s ((interior_Icc (a := a) (b := b)).symm ▸ hs))

private lemma monotoneOn_Icc_of_deriv_nonneg {f f' : ℝ → ℝ} {a b : ℝ}
    (hf : ContinuousOn f (Icc a b)) (hd : ∀ s ∈ Ioo a b, HasDerivAt f (f' s) s)
    (hge : ∀ s ∈ Ioo a b, 0 ≤ f' s) : MonotoneOn f (Icc a b) :=
  monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b) hf
    (fun s hs ↦ (hd s ((interior_Icc (a := a) (b := b)).symm ▸ hs)).hasDerivWithinAt)
    (fun s hs ↦ hge s ((interior_Icc (a := a) (b := b)).symm ▸ hs))

end GlobalSimplexHelpers

section GlobalCoexistence

/-- The convex detailed-balance Lyapunov function for $\alpha - \beta < 1$ ($c = \beta + 1 - \alpha
> 0$):
$$V(m_1, m_2, b) = \frac{1}{c+1}\left(\frac{m_1^{c+1}}{r_1^c} + \frac{m_2^{c+1}}{r_2^c} +
b^{c+1}\right),$$
whose unique minimizer on $\Delta_2$ is $E_7$. -/
noncomputable def lyapunovV (p : ModelParams) (x : Fin 3 → ℝ) : ℝ :=
  let c := p.beta + 1 - p.alpha
  let r₁ := (p.sM1 / p.sB) ^ deltaExp p
  let r₂ := (p.sM2 / p.sB) ^ deltaExp p
  (x 0 ^ (c + 1) / r₁ ^ c + x 1 ^ (c + 1) / r₂ ^ c + x 2 ^ (c + 1)) / (c + 1)

theorem lyapunovV_def (p : ModelParams) (x : Fin 3 → ℝ) :
    lyapunovV p x =
      (x 0 ^ (p.beta + 1 - p.alpha + 1) / ((p.sM1 / p.sB) ^ deltaExp p) ^
          (p.beta + 1 - p.alpha) +
        x 1 ^ (p.beta + 1 - p.alpha + 1) / ((p.sM2 / p.sB) ^ deltaExp p) ^
          (p.beta + 1 - p.alpha) +
        x 2 ^ (p.beta + 1 - p.alpha + 1)) / (p.beta + 1 - p.alpha + 1) := by
  rfl

private lemma rpow_slope_bounds {p₀ a b : ℝ} (hp₀ : 0 < p₀) (ha : 0 < a)
    {u v : ℝ} (hu : a ≤ u) (hv' : v ≤ b) (huv : u < v) :
    p₀ * min (a ^ (p₀ - 1)) (b ^ (p₀ - 1)) * (v - u) ≤ v ^ p₀ - u ^ p₀ ∧
    v ^ p₀ - u ^ p₀ ≤ p₀ * max (a ^ (p₀ - 1)) (b ^ (p₀ - 1)) * (v - u) := by
  have hu_pos : 0 < u := ha.trans_le hu
  have hcont : ContinuousOn (fun s : ℝ ↦ s ^ p₀) (Icc u v) :=
    continuousOn_id.rpow_const fun s (hs : s ∈ Icc u v) ↦ Or.inl (hu_pos.trans_le hs.1).ne'
  have hderiv : ∀ s ∈ Ioo u v, HasDerivAt (fun t : ℝ ↦ t ^ p₀) (p₀ * s ^ (p₀ - 1)) s :=
    fun s hs ↦ Real.hasDerivAt_rpow_const (x := s) (p := p₀) (Or.inl (hu_pos.trans hs.1).ne')
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ p₀)
    (fun s ↦ p₀ * s ^ (p₀ - 1)) huv hcont hderiv
  have hξ_pos : 0 < ξ := hu_pos.trans hξ.1
  have hξa : a ≤ ξ := hu.trans hξ.1.le
  have hξb : ξ ≤ b := hξ.2.le.trans hv'
  have hdiff : v ^ p₀ - u ^ p₀ = p₀ * ξ ^ (p₀ - 1) * (v - u) :=
    ((eq_div_iff (sub_pos.mpr huv).ne').mp hslope).symm
  have hbounds : min (a ^ (p₀ - 1)) (b ^ (p₀ - 1)) ≤ ξ ^ (p₀ - 1) ∧
      ξ ^ (p₀ - 1) ≤ max (a ^ (p₀ - 1)) (b ^ (p₀ - 1)) := by
    rcases le_or_gt 1 p₀ with hge1 | hlt1
    · exact ⟨(min_le_left _ _).trans (Real.rpow_le_rpow ha.le hξa (by linarith)),
        (Real.rpow_le_rpow hξ_pos.le hξb (by linarith)).trans (le_max_right _ _)⟩
    · have h1 : b ^ (p₀ - 1) ≤ ξ ^ (p₀ - 1) :=
        Real.rpow_le_rpow_of_nonpos hξ_pos hξb (by linarith)
      have h2 : ξ ^ (p₀ - 1) ≤ a ^ (p₀ - 1) :=
        Real.rpow_le_rpow_of_nonpos ha hξa (by linarith)
      exact ⟨(min_le_right _ _).trans h1, h2.trans (le_max_left _ _)⟩
  rw [hdiff]
  have hvu : 0 ≤ v - u := (sub_pos.mpr huv).le
  exact ⟨mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbounds.1 hp₀.le) hvu,
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbounds.2 hp₀.le) hvu⟩

private lemma rpow_diff_sq_ge {c a b : ℝ} (hc : 0 < c) (ha : 0 < a)
    {u v : ℝ} (hu : a ≤ u) (hu' : u ≤ b) (hv : a ≤ v) (hv' : v ≤ b) :
    (c * min (a ^ (c - 1)) (b ^ (c - 1))) ^ 2 * (u - v) ^ 2 ≤ (u ^ c - v ^ c) ^ 2 := by
  have hK : 0 ≤ c * min (a ^ (c - 1)) (b ^ (c - 1)) :=
    mul_nonneg hc.le
      (le_min (Real.rpow_nonneg ha.le _) (Real.rpow_nonneg (ha.le.trans (hu.trans hu')) _))
  rcases lt_trichotomy u v with huv | rfl | hvu
  · have hbd := (rpow_slope_bounds hc ha hu hv' huv).1
    have hnn : 0 ≤ c * min (a ^ (c - 1)) (b ^ (c - 1)) * (v - u) :=
      mul_nonneg hK (sub_pos.mpr huv).le
    have hsq := mul_self_le_mul_self hnn hbd
    nlinarith
  · simp
  · have hbd := (rpow_slope_bounds hc ha hv hu' hvu).1
    have hnn : 0 ≤ c * min (a ^ (c - 1)) (b ^ (c - 1)) * (u - v) :=
      mul_nonneg hK (sub_pos.mpr hvu).le
    have hsq := mul_self_le_mul_self hnn hbd
    nlinarith

private lemma convex_rpow_quad_bounds {q a b : ℝ} (hq : 1 < q) (ha : 0 < a)
    {x y : ℝ} (hx : a ≤ x) (hx' : x ≤ b) (hy : a ≤ y) (hy' : y ≤ b) :
    q * (q - 1) / 2 * min (a ^ (q - 2)) (b ^ (q - 2)) * (x - y) ^ 2 ≤
      x ^ q - y ^ q - q * y ^ (q - 1) * (x - y) ∧
    x ^ q - y ^ q - q * y ^ (q - 1) * (x - y) ≤
      q * (q - 1) / 2 * max (a ^ (q - 2)) (b ^ (q - 2)) * (x - y) ^ 2 := by
  have hq1 : 0 < q - 1 := by linarith
  have hexp : q - 1 - 1 = q - 2 := by ring
  let m := q * (q - 1) * min (a ^ (q - 2)) (b ^ (q - 2))
  let M := q * (q - 1) * max (a ^ (q - 2)) (b ^ (q - 2))
  let φ₁ : ℝ → ℝ := fun t ↦ t ^ q - y ^ q - q * y ^ (q - 1) * (t - y) - m / 2 * (t - y) ^ 2
  let φ₂ : ℝ → ℝ := fun t ↦ M / 2 * (t - y) ^ 2 - (t ^ q - y ^ q - q * y ^ (q - 1) * (t - y))
  have hφ_deriv : ∀ C : ℝ, ∀ z : ℝ, 0 < z →
      HasDerivAt (fun t : ℝ ↦ t ^ q - y ^ q - q * y ^ (q - 1) * (t - y) - C / 2 * (t - y) ^ 2)
        (q * (z ^ (q - 1) - y ^ (q - 1)) - C * (z - y)) z := fun C z hz ↦ by
    have d1 := (Real.hasDerivAt_rpow_const (x := z) (p := q) (Or.inl hz.ne')).sub_const (y ^ q)
    have d2 : HasDerivAt (fun t : ℝ ↦ q * y ^ (q - 1) * (t - y)) (q * y ^ (q - 1)) z :=
      (((hasDerivAt_id' z).sub_const y).const_mul (q * y ^ (q - 1))).congr_deriv (by ring)
    have d3 : HasDerivAt (fun t : ℝ ↦ C / 2 * (t - y) ^ 2) (C * (z - y)) z :=
      ((((hasDerivAt_id' z).sub_const y).pow 2).const_mul (C / 2)).congr_deriv
        (by norm_num; ring)
    exact ((d1.sub d2).sub d3).congr_deriv (by ring)
  have hφ₂_deriv : ∀ z : ℝ, 0 < z →
      HasDerivAt φ₂ (M * (z - y) - q * (z ^ (q - 1) - y ^ (q - 1))) z := fun z hz ↦ by
    have hd := (hφ_deriv M z hz).neg
    have hfun : (fun t ↦ -(t ^ q - y ^ q - q * y ^ (q - 1) * (t - y) - M / 2 * (t - y) ^ 2)) =
        φ₂ := by ext t; dsimp only [φ₂]; ring
    exact (hd.congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ (congrFun hfun t).symm)).congr_deriv (by ring)
  have hmin_pos : 0 < min x y := ha.trans_le (le_min hx hy)
  have hφ₁_cont : ContinuousOn φ₁ (Icc (min x y) (max x y)) := by
    refine (((continuousOn_id.rpow_const fun s (hs : s ∈ Icc (min x y) (max x y)) ↦
      Or.inl (hmin_pos.trans_le hs.1).ne').sub continuousOn_const).sub
      (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))).sub
      (continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).pow 2))
  have hφ₂_cont : ContinuousOn φ₂ (Icc (min x y) (max x y)) := by
    exact (continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).pow 2)).sub
      (((continuousOn_id.rpow_const fun s (hs : s ∈ Icc (min x y) (max x y)) ↦
        Or.inl (hmin_pos.trans_le hs.1).ne').sub continuousOn_const).sub
        (continuousOn_const.mul (continuousOn_id.sub continuousOn_const)))
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · rw [min_eq_left hxy.le, max_eq_right hxy.le] at hφ₁_cont hφ₂_cont
    have h1 : φ₁ y ≤ φ₁ x :=
      antitoneOn_Icc_of_deriv_nonpos hφ₁_cont
        (fun z hz ↦ hφ_deriv m z (ha.trans_le (hx.trans hz.1.le)))
        (fun z hz ↦ by
          have hbd := rpow_slope_bounds hq1 ha (hx.trans hz.1.le) hy' hz.2
          rw [hexp] at hbd
          have hmul := mul_le_mul_of_nonneg_left hbd.1 (by linarith : 0 ≤ q)
          dsimp only [m]; linarith)
        ⟨le_rfl, hxy.le⟩ ⟨hxy.le, le_rfl⟩ hxy.le
    have h2 : φ₂ y ≤ φ₂ x :=
      antitoneOn_Icc_of_deriv_nonpos hφ₂_cont
        (fun z hz ↦ hφ₂_deriv z (ha.trans_le (hx.trans hz.1.le)))
        (fun z hz ↦ by
          have hbd := rpow_slope_bounds hq1 ha (hx.trans hz.1.le) hy' hz.2
          rw [hexp] at hbd
          have hmul := mul_le_mul_of_nonneg_left hbd.2 (by linarith : 0 ≤ q)
          dsimp only [M]; linarith)
        ⟨le_rfl, hxy.le⟩ ⟨hxy.le, le_rfl⟩ hxy.le
    have hφ₁y : φ₁ y = 0 := by dsimp only [φ₁]; ring
    have hφ₂y : φ₂ y = 0 := by dsimp only [φ₂]; ring
    rw [hφ₁y] at h1; rw [hφ₂y] at h2
    dsimp only [φ₁, φ₂, m, M] at h1 h2
    exact ⟨by linarith, by linarith⟩
  · simp
  · rw [min_eq_right hyx.le, max_eq_left hyx.le] at hφ₁_cont hφ₂_cont
    have h1 : φ₁ y ≤ φ₁ x :=
      monotoneOn_Icc_of_deriv_nonneg hφ₁_cont
        (fun z hz ↦ hφ_deriv m z (ha.trans_le (hy.trans hz.1.le)))
        (fun z hz ↦ by
          have hbd := rpow_slope_bounds hq1 ha hy (hz.2.le.trans hx') hz.1
          rw [hexp] at hbd
          have hmul := mul_le_mul_of_nonneg_left hbd.1 (by linarith : 0 ≤ q)
          dsimp only [m]; linarith)
        ⟨le_rfl, hyx.le⟩ ⟨hyx.le, le_rfl⟩ hyx.le
    have h2 : φ₂ y ≤ φ₂ x :=
      monotoneOn_Icc_of_deriv_nonneg hφ₂_cont
        (fun z hz ↦ hφ₂_deriv z (ha.trans_le (hy.trans hz.1.le)))
        (fun z hz ↦ by
          have hbd := rpow_slope_bounds hq1 ha hy (hz.2.le.trans hx') hz.1
          rw [hexp] at hbd
          have hmul := mul_le_mul_of_nonneg_left hbd.2 (by linarith : 0 ≤ q)
          dsimp only [M]; linarith)
        ⟨le_rfl, hyx.le⟩ ⟨hyx.le, le_rfl⟩ hyx.le
    have hφ₁y : φ₁ y = 0 := by dsimp only [φ₁]; ring
    have hφ₂y : φ₂ y = 0 := by dsimp only [φ₂]; ring
    rw [hφ₁y] at h1; rw [hφ₂y] at h2
    dsimp only [φ₁, φ₂, m, M] at h1 h2
    exact ⟨by linarith, by linarith⟩

private lemma lyapunovV_quad_bounds {p : ModelParams} (hαβ : p.alpha - p.beta < 1)
    {η M : ℝ} (hη : 0 < η)
    {x : Fin 3 → ℝ} (hxsum : x 0 + x 1 + x 2 = 1)
    (hx0_lo : η * (p.sM1 / p.sB) ^ deltaExp p ≤ x 0)
    (hx0_hi : x 0 ≤ M * (p.sM1 / p.sB) ^ deltaExp p)
    (hx1_lo : η * (p.sM2 / p.sB) ^ deltaExp p ≤ x 1)
    (hx1_hi : x 1 ≤ M * (p.sM2 / p.sB) ^ deltaExp p)
    (hx2_lo : η ≤ x 2) (hx2_hi : x 2 ≤ M) :
    let c := p.beta + 1 - p.alpha
    let r₁ := (p.sM1 / p.sB) ^ deltaExp p
    let r₂ := (p.sM2 / p.sB) ^ deltaExp p
    let η₀ := min η (eqE7 p 2)
    let M₀ := max M (eqE7 p 2)
    let μ := c / 2 * min (η₀ ^ (c - 1)) (M₀ ^ (c - 1))
    let L := c / 2 * max (η₀ ^ (c - 1)) (M₀ ^ (c - 1))
    μ * (r₁ * (x 0 / r₁ - eqE7 p 2) ^ 2 + r₂ * (x 1 / r₂ - eqE7 p 2) ^ 2 +
        (x 2 - eqE7 p 2) ^ 2) ≤ lyapunovV p x - lyapunovV p (eqE7 p) ∧
    lyapunovV p x - lyapunovV p (eqE7 p) ≤
      L * (r₁ * (x 0 / r₁ - eqE7 p 2) ^ 2 + r₂ * (x 1 / r₂ - eqE7 p 2) ^ 2 +
        (x 2 - eqE7 p 2) ^ 2) := by
  intro c r₁ r₂ η₀ M₀ μ L
  have hc_pos : 0 < c := by dsimp only [c]; linarith
  have hc1_gt : 1 < c + 1 := by linarith
  have hr₁ : 0 < r₁ := Real.rpow_pos_of_pos (div_pos p.sM1_pos p.sB_pos) _
  have hr₂ : 0 < r₂ := Real.rpow_pos_of_pos (div_pos p.sM2_pos p.sB_pos) _
  obtain ⟨he0_pos, he1_pos, hb7_pos, h7sum⟩ := mem_openSimplex_iff.mp (eqE7_mem_openSimplex p)
  have hη₀_pos : 0 < η₀ := lt_min hη hb7_pos
  have he7_0_mul : eqE7 p 0 = r₁ * eqE7 p 2 := by
    simp only [eqE7_def, Matrix.cons_val_zero, Matrix.cons_val]; dsimp only [r₁]; ring
  have he7_1_mul : eqE7 p 1 = r₂ * eqE7 p 2 := by
    simp only [eqE7_def, Matrix.cons_val_one, Matrix.cons_val]; dsimp only [r₂]; ring
  have he7_0 : eqE7 p 0 / r₁ = eqE7 p 2 := (div_eq_iff hr₁.ne').mpr (by linarith)
  have he7_1 : eqE7 p 1 / r₂ = eqE7 p 2 := (div_eq_iff hr₂.ne').mpr (by linarith)
  have hscale : ∀ {u r : ℝ}, 0 ≤ u → 0 < r →
      u ^ (c + 1) / r ^ c = r * (u / r) ^ (c + 1) := fun {u r} hu hr ↦ by
    rw [Real.div_rpow hu hr.le, Real.rpow_add_one hr.ne']
    have hrc : r ^ c ≠ 0 := (Real.rpow_pos_of_pos hr _).ne'
    field_simp [hrc, hr.ne']
  have hx0_nn : 0 ≤ x 0 := (mul_pos hη hr₁).le.trans hx0_lo
  have hx1_nn : 0 ≤ x 1 := (mul_pos hη hr₂).le.trans hx1_lo
  have hVdiff : lyapunovV p x - lyapunovV p (eqE7 p) =
      (r₁ * ((x 0 / r₁) ^ (c + 1) - (eqE7 p 2) ^ (c + 1) -
          (c + 1) * (eqE7 p 2) ^ c * (x 0 / r₁ - eqE7 p 2)) +
        r₂ * ((x 1 / r₂) ^ (c + 1) - (eqE7 p 2) ^ (c + 1) -
          (c + 1) * (eqE7 p 2) ^ c * (x 1 / r₂ - eqE7 p 2)) +
        ((x 2) ^ (c + 1) - (eqE7 p 2) ^ (c + 1) -
          (c + 1) * (eqE7 p 2) ^ c * (x 2 - eqE7 p 2))) / (c + 1) := by
    change (x 0 ^ (c + 1) / r₁ ^ c + x 1 ^ (c + 1) / r₂ ^ c + x 2 ^ (c + 1)) / (c + 1) -
        (eqE7 p 0 ^ (c + 1) / r₁ ^ c + eqE7 p 1 ^ (c + 1) / r₂ ^ c +
          eqE7 p 2 ^ (c + 1)) / (c + 1) = _
    rw [hscale hx0_nn hr₁, hscale hx1_nn hr₂, hscale he0_pos.le hr₁, hscale he1_pos.le hr₂,
      he7_0, he7_1]
    have hlin : r₁ * (x 0 / r₁ - eqE7 p 2) + r₂ * (x 1 / r₂ - eqE7 p 2) +
        (x 2 - eqE7 p 2) = 0 := by
      have h0 : r₁ * (x 0 / r₁) = x 0 := mul_div_cancel₀ _ hr₁.ne'
      have h1 : r₂ * (x 1 / r₂) = x 1 := mul_div_cancel₀ _ hr₂.ne'
      linarith
    rw [← sub_div]
    congr 1
    have hc_eq : (c + 1) * (eqE7 p 2) ^ c * (r₁ * (x 0 / r₁ - eqE7 p 2) +
        r₂ * (x 1 / r₂ - eqE7 p 2) + (x 2 - eqE7 p 2)) = 0 := by rw [hlin, mul_zero]
    linarith
  have hb0 := convex_rpow_quad_bounds hc1_gt hη₀_pos (b := M₀)
    ((min_le_left _ _).trans ((le_div_iff₀ hr₁).mpr hx0_lo))
    (((div_le_iff₀ hr₁).mpr hx0_hi).trans (le_max_left _ _))
    (min_le_right _ _) (le_max_right _ _)
  have hb1 := convex_rpow_quad_bounds hc1_gt hη₀_pos (b := M₀)
    ((min_le_left _ _).trans ((le_div_iff₀ hr₂).mpr hx1_lo))
    (((div_le_iff₀ hr₂).mpr hx1_hi).trans (le_max_left _ _))
    (min_le_right _ _) (le_max_right _ _)
  have hb2 := convex_rpow_quad_bounds hc1_gt hη₀_pos (b := M₀)
    ((min_le_left _ _).trans hx2_lo) (hx2_hi.trans (le_max_left _ _))
    (min_le_right _ _) (le_max_right _ _)
  have hexp1 : c + 1 - 1 = c := by ring
  have hexp2 : c + 1 - 2 = c - 1 := by ring
  rw [hexp1, hexp2] at hb0 hb1 hb2
  rw [hVdiff]
  have hc1_pos : 0 < c + 1 := by linarith
  have hKmin : (c + 1) * (c / 2) * min (η₀ ^ (c - 1)) (M₀ ^ (c - 1)) = (c + 1) * μ := by
    dsimp only [μ]; ring
  have hKmax : (c + 1) * (c / 2) * max (η₀ ^ (c - 1)) (M₀ ^ (c - 1)) = (c + 1) * L := by
    dsimp only [L]; ring
  constructor
  · rw [le_div_iff₀ hc1_pos]
    have t0 := mul_le_mul_of_nonneg_left hb0.1 hr₁.le
    have t1 := mul_le_mul_of_nonneg_left hb1.1 hr₂.le
    have t2 := hb2.1
    have hsum_lo := add_le_add (add_le_add t0 t1) t2
    refine le_trans ?_ hsum_lo
    linear_combination (r₁ * (x 0 / r₁ - eqE7 p 2) ^ 2 + r₂ * (x 1 / r₂ - eqE7 p 2) ^ 2 +
      (x 2 - eqE7 p 2) ^ 2) * hKmin.symm
  · rw [div_le_iff₀ hc1_pos]
    have t0 := mul_le_mul_of_nonneg_left hb0.2 hr₁.le
    have t1 := mul_le_mul_of_nonneg_left hb1.2 hr₂.le
    have t2 := hb2.2
    have hsum_hi := add_le_add (add_le_add t0 t1) t2
    refine hsum_hi.trans ?_
    linear_combination (r₁ * (x 0 / r₁ - eqE7 p 2) ^ 2 + r₂ * (x 1 / r₂ - eqE7 p 2) ^ 2 +
      (x 2 - eqE7 p 2) ^ 2) * hKmax

private lemma simplex_quad_le_diff_sq {r₁ r₂ d₁ d₂ d₃ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hsum : r₁ * d₁ + r₂ * d₂ + d₃ = 0) :
    r₁ * d₁ ^ 2 + r₂ * d₂ ^ 2 + d₃ ^ 2 ≤
      (4 * r₁ + 4 * r₂ + 1) * ((d₁ - d₃) ^ 2 + (d₂ - d₃) ^ 2) := by
  set u := d₁ - d₃
  set v := d₂ - d₃
  have hD : 0 < 1 + r₁ + r₂ := by positivity
  have hd₃_eq : (1 + r₁ + r₂) * d₃ = -(r₁ * u + r₂ * v) := by
    dsimp only [u, v]; linarith
  have hd₃_sq : d₃ ^ 2 ≤ u ^ 2 + v ^ 2 := by
    have h1 : (1 + r₁ + r₂) ^ 2 * d₃ ^ 2 = (r₁ * u + r₂ * v) ^ 2 := by
      linear_combination (1 + r₁ + r₂) * d₃ * hd₃_eq - (r₁ * u + r₂ * v) * hd₃_eq
    have hcs : (r₁ * u + r₂ * v) ^ 2 ≤ (r₁ ^ 2 + r₂ ^ 2) * (u ^ 2 + v ^ 2) := by
      have : 0 ≤ (r₁ * v - r₂ * u) ^ 2 := sq_nonneg _
      linarith
    have hD_gt : r₁ ^ 2 + r₂ ^ 2 ≤ (1 + r₁ + r₂) ^ 2 := by nlinarith
    have hle : (1 + r₁ + r₂) ^ 2 * d₃ ^ 2 ≤ (1 + r₁ + r₂) ^ 2 * (u ^ 2 + v ^ 2) := by
      calc
        (1 + r₁ + r₂) ^ 2 * d₃ ^ 2 = (r₁ * u + r₂ * v) ^ 2 := h1
        _ ≤ (r₁ ^ 2 + r₂ ^ 2) * (u ^ 2 + v ^ 2) := hcs
        _ ≤ (1 + r₁ + r₂) ^ 2 * (u ^ 2 + v ^ 2) :=
            mul_le_mul_of_nonneg_right hD_gt (by positivity)
    exact le_of_mul_le_mul_left hle (sq_pos_of_pos hD)
  have hd₁_sq : d₁ ^ 2 ≤ 4 * (u ^ 2 + v ^ 2) := by
    have heq : d₁ = u + d₃ := by dsimp only [u]; ring
    have h2 : (u + d₃) ^ 2 ≤ 2 * u ^ 2 + 2 * d₃ ^ 2 := by
      have : 0 ≤ (u - d₃) ^ 2 := sq_nonneg _; linarith
    rw [heq]; nlinarith [sq_nonneg v]
  have hd₂_sq : d₂ ^ 2 ≤ 4 * (u ^ 2 + v ^ 2) := by
    have heq : d₂ = v + d₃ := by dsimp only [v]; ring
    have h2 : (v + d₃) ^ 2 ≤ 2 * v ^ 2 + 2 * d₃ ^ 2 := by
      have : 0 ≤ (v - d₃) ^ 2 := sq_nonneg _; linarith
    rw [heq]; nlinarith [sq_nonneg u]
  have m1 := mul_le_mul_of_nonneg_left hd₁_sq hr₁.le
  have m2 := mul_le_mul_of_nonneg_left hd₂_sq hr₂.le
  linarith

/-- Global asymptotic stability of $E_7$ for all $\alpha - \beta < 1$:
for every parameter vector `p` with $\alpha - \beta < 1$ and every initial state
`x₀ ∈ openSimplex`, any global forward ODE solution `x` of `vecField p` starting at `x₀`
converges to the interior coexistence equilibrium `eqE7 p` as $t \to \infty$ (with exponential
decay of `lyapunovV p (x t) - lyapunovV p (eqE7 p)`). -/
theorem tendsto_eqE7_of_lt {p : ModelParams} (hαβ : p.alpha - p.beta < 1)
    {x₀ : Fin 3 → ℝ} (hx₀ : x₀ ∈ openSimplex) {x : ℝ → Fin 3 → ℝ}
    (hx : ODE.IsGlobalForwardODESol (vecField p) univ x₀ x) :
    Tendsto x atTop (𝓝 (eqE7 p)) := by
  set c := p.beta + 1 - p.alpha
  have hc_pos : 0 < c := by dsimp only [c]; linarith
  set r₁ := (p.sM1 / p.sB) ^ deltaExp p
  set r₂ := (p.sM2 / p.sB) ^ deltaExp p
  have hr₁ : 0 < r₁ := Real.rpow_pos_of_pos (div_pos p.sM1_pos p.sB_pos) _
  have hr₂ : 0 < r₂ := Real.rpow_pos_of_pos (div_pos p.sM2_pos p.sB_pos) _
  set η := min (x₀ 0 / r₁) (min (x₀ 1 / r₂) (x₀ 2))
  set M := max (x₀ 0 / r₁) (max (x₀ 1 / r₂) (x₀ 2))
  obtain ⟨hη_pos, hbox⟩ := globalSol_mem_invariantBox_of_lt hαβ hx₀ hx
  have hM_ge : η ≤ M := (min_le_left _ _).trans (le_max_left _ _)
  have hM_pos : 0 < M := hη_pos.trans_le hM_ge
  obtain ⟨he0_pos, he1_pos, hb7_pos, h7sum⟩ := mem_openSimplex_iff.mp (eqE7_mem_openSimplex p)
  set η₀ := min η (eqE7 p 2)
  set M₀ := max M (eqE7 p 2)
  have hη₀_pos : 0 < η₀ := lt_min hη_pos hb7_pos
  have hM₀_pos : 0 < M₀ := lt_max_of_lt_left hM_pos
  set μ := c / 2 * min (η₀ ^ (c - 1)) (M₀ ^ (c - 1))
  set L := c / 2 * max (η₀ ^ (c - 1)) (M₀ ^ (c - 1))
  have hμ_pos : 0 < μ := mul_pos (half_pos hc_pos)
    (lt_min (Real.rpow_pos_of_pos hη₀_pos _) (Real.rpow_pos_of_pos hM₀_pos _))
  have hL_pos : 0 < L := mul_pos (half_pos hc_pos)
    (lt_max_of_lt_left (Real.rpow_pos_of_pos hη₀_pos _))
  set γ₁ := p.rate * p.sB * (η * r₁) ^ p.alpha * η ^ p.alpha * r₁ ^ c *
    (c * min (η ^ (c - 1)) (M ^ (c - 1))) ^ 2
  set γ₂ := p.rate * p.sB * (η * r₂) ^ p.alpha * η ^ p.alpha * r₂ ^ c *
    (c * min (η ^ (c - 1)) (M ^ (c - 1))) ^ 2
  have hmin_c : 0 < c * min (η ^ (c - 1)) (M ^ (c - 1)) :=
    mul_pos hc_pos (lt_min (Real.rpow_pos_of_pos hη_pos _) (Real.rpow_pos_of_pos hM_pos _))
  have hγ₁_pos : 0 < γ₁ := by
    dsimp only [γ₁]
    have : 0 < (η * r₁) ^ p.alpha := Real.rpow_pos_of_pos (mul_pos hη_pos hr₁) _
    have : 0 < η ^ p.alpha := Real.rpow_pos_of_pos hη_pos _
    have : 0 < r₁ ^ c := Real.rpow_pos_of_pos hr₁ _
    positivity [p.rate_pos, p.sB_pos]
  have hγ₂_pos : 0 < γ₂ := by
    dsimp only [γ₂]
    have : 0 < (η * r₂) ^ p.alpha := Real.rpow_pos_of_pos (mul_pos hη_pos hr₂) _
    have : 0 < η ^ p.alpha := Real.rpow_pos_of_pos hη_pos _
    have : 0 < r₂ ^ c := Real.rpow_pos_of_pos hr₂ _
    positivity [p.rate_pos, p.sB_pos]
  set γ := min γ₁ γ₂
  have hγ_pos : 0 < γ := lt_min hγ₁_pos hγ₂_pos
  set C_alg := 4 * r₁ + 4 * r₂ + 1
  have hC_alg_pos : 0 < C_alg := by dsimp only [C_alg]; positivity
  set κ := γ / (L * C_alg)
  have hκ_pos : 0 < κ := div_pos hγ_pos (mul_pos hL_pos hC_alg_pos)
  let W : ℝ → ℝ := fun t ↦ lyapunovV p (x t) - lyapunovV p (eqE7 p)
  let W' : ℝ → ℝ := fun t ↦
    ((x t 0 / r₁) ^ c - (x t 2) ^ c) * vecField p (x t) 0 +
      ((x t 1 / r₂) ^ c - (x t 2) ^ c) * vecField p (x t) 1
  have hW_cont : ContinuousOn W (Ici 0) := by
    have hc0 := continuousOn_coord hx.continuousOn 0
    have hc1 := continuousOn_coord hx.continuousOn 1
    have hc2 := continuousOn_coord hx.continuousOn 2
    have hV : ContinuousOn (fun t ↦ lyapunovV p (x t)) (Ici 0) := by
      dsimp only [lyapunovV]
      exact ((((hc0.rpow_const fun _ _ ↦ Or.inr (by linarith)).div_const _).add
        ((hc1.rpow_const fun _ _ ↦ Or.inr (by linarith)).div_const _)).add
        (hc2.rpow_const fun _ _ ↦ Or.inr (by linarith))).div_const _
    exact hV.sub continuousOn_const
  have hW_deriv : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt W (W' s) (Ici s) s := fun s hs ↦ by
    obtain ⟨hs0_lo, _, hs1_lo, _, hs2_lo, _⟩ := hbox s hs
    have hx0_pos : 0 < x s 0 := (mul_pos hη_pos hr₁).trans_le hs0_lo
    have hx1_pos : 0 < x s 1 := (mul_pos hη_pos hr₂).trans_le hs1_lo
    have hx2_pos : 0 < x s 2 := hη_pos.trans_le hs2_lo
    have hds := hx.hasDerivWithinAt_Ici hs
    have hsub_c : c + 1 - 1 = c := by ring
    have d0 : HasDerivWithinAt (fun u ↦ (x u 0) ^ (c + 1) / r₁ ^ c)
        ((c + 1) * (x s 0 / r₁) ^ c * vecField p (x s) 0) (Ici s) s := by
      have hp := ((Real.hasDerivAt_rpow_const (x := x s 0) (p := c + 1)
        (Or.inl hx0_pos.ne')).comp_hasDerivWithinAt s (hasDerivWithinAt_coord hds 0)).div_const
        (r₁ ^ c)
      refine hp.congr_deriv ?_
      rw [hsub_c, Real.div_rpow hx0_pos.le hr₁.le]; ring
    have d1 : HasDerivWithinAt (fun u ↦ (x u 1) ^ (c + 1) / r₂ ^ c)
        ((c + 1) * (x s 1 / r₂) ^ c * vecField p (x s) 1) (Ici s) s := by
      have hp := ((Real.hasDerivAt_rpow_const (x := x s 1) (p := c + 1)
        (Or.inl hx1_pos.ne')).comp_hasDerivWithinAt s (hasDerivWithinAt_coord hds 1)).div_const
        (r₂ ^ c)
      refine hp.congr_deriv ?_
      rw [hsub_c, Real.div_rpow hx1_pos.le hr₂.le]; ring
    have d2 : HasDerivWithinAt (fun u ↦ (x u 2) ^ (c + 1))
        ((c + 1) * (x s 2) ^ c * vecField p (x s) 2) (Ici s) s := by
      have hp := (Real.hasDerivAt_rpow_const (x := x s 2) (p := c + 1)
        (Or.inl hx2_pos.ne')).comp_hasDerivWithinAt s (hasDerivWithinAt_coord hds 2)
      refine hp.congr_deriv ?_
      rw [hsub_c]
    have hsum_d := (((d0.add d1).add d2).div_const (c + 1)).sub_const (lyapunovV p (eqE7 p))
    refine hsum_d.congr_deriv ?_
    have hc1_ne : c + 1 ≠ 0 := by linarith
    have hvsum := vecField_sum_zero p (x s)
    dsimp only [W']
    field_simp [hc1_ne]
    linear_combination (x s 2) ^ c * hvsum
  have hW_ineq : ∀ s ∈ Ici (0 : ℝ), W' s ≤ -κ * W s := fun s hs ↦ by
    obtain ⟨hs0_lo, hs0_hi, hs1_lo, hs1_hi, hs2_lo, hs2_hi⟩ := hbox s hs
    have hsum_s := globalSol_sum_one hx (mem_openSimplex_iff.mp hx₀).2.2.2 hs
    have hq_bds := lyapunovV_quad_bounds hαβ hη_pos hsum_s hs0_lo hs0_hi hs1_lo hs1_hi
      hs2_lo hs2_hi
    have hterm_diss : ∀ {sM m b r γ_i : ℝ}, 0 < sM → 0 < r →
        η * r ≤ m → m ≤ M * r → η ≤ b → b ≤ M →
        r = (sM / p.sB) ^ deltaExp p →
        γ_i = p.rate * p.sB * (η * r) ^ p.alpha * η ^ p.alpha * r ^ c *
          (c * min (η ^ (c - 1)) (M ^ (c - 1))) ^ 2 →
        ((m / r) ^ c - b ^ c) *
          (b * transitionProb p sM m b - m * transitionProb p p.sB b m) ≤
          -γ_i * (m / r - b) ^ 2 := by
      intro sM m b r γ_i hsM hr_p hm_lo hm_hi hb_lo hb_hi hr_eq hγ_eq
      have hm_pos : 0 < m := (mul_pos hη_pos hr_p).trans_le hm_lo
      have hb_pos : 0 < b := hη_pos.trans_le hb_lo
      rw [hr_eq, flow_eq_factor_of_lt hαβ hsM hm_pos.le hb_pos.le]
      rw [← hr_eq]
      have hpre : p.rate * p.sB * (η * r) ^ p.alpha * η ^ p.alpha * r ^ c ≤
          p.rate * p.sB * m ^ p.alpha * b ^ p.alpha * r ^ c := by
        have hma : (η * r) ^ p.alpha ≤ m ^ p.alpha :=
          Real.rpow_le_rpow (mul_pos hη_pos hr_p).le hm_lo (by linarith [p.one_le_alpha])
        have hba : η ^ p.alpha ≤ b ^ p.alpha :=
          Real.rpow_le_rpow hη_pos.le hb_lo (by linarith [p.one_le_alpha])
        have hrc_nn : 0 ≤ r ^ c := Real.rpow_nonneg hr_p.le _
        have hps : 0 ≤ p.rate * p.sB := mul_nonneg p.rate_pos.le p.sB_pos.le
        have hmb : (η * r) ^ p.alpha * η ^ p.alpha ≤ m ^ p.alpha * b ^ p.alpha :=
          mul_le_mul hma hba (Real.rpow_nonneg hη_pos.le _) (Real.rpow_nonneg hm_pos.le _)
        calc
          p.rate * p.sB * (η * r) ^ p.alpha * η ^ p.alpha * r ^ c
              = p.rate * p.sB * ((η * r) ^ p.alpha * η ^ p.alpha) * r ^ c := by ring
          _ ≤ p.rate * p.sB * (m ^ p.alpha * b ^ p.alpha) * r ^ c :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmb hps) hrc_nn
          _ = p.rate * p.sB * m ^ p.alpha * b ^ p.alpha * r ^ c := by ring
      have hpre_nn : 0 ≤ p.rate * p.sB * (η * r) ^ p.alpha * η ^ p.alpha * r ^ c := by
        have : 0 ≤ (η * r) ^ p.alpha := Real.rpow_nonneg (mul_pos hη_pos hr_p).le _
        have : 0 ≤ η ^ p.alpha := Real.rpow_nonneg hη_pos.le _
        have : 0 ≤ r ^ c := Real.rpow_nonneg hr_p.le _
        positivity [p.rate_pos, p.sB_pos]
      have hsq_ge := rpow_diff_sq_ge hc_pos hη_pos
        ((le_div_iff₀ hr_p).mpr hm_lo) ((div_le_iff₀ hr_p).mpr hm_hi) hb_lo hb_hi
      have hprod_ge :
          (p.rate * p.sB * (η * r) ^ p.alpha * η ^ p.alpha * r ^ c) *
              ((c * min (η ^ (c - 1)) (M ^ (c - 1))) ^ 2 * (m / r - b) ^ 2) ≤
            (p.rate * p.sB * m ^ p.alpha * b ^ p.alpha * r ^ c) * ((m / r) ^ c - b ^ c) ^ 2 :=
        mul_le_mul hpre hsq_ge (by positivity) (hpre_nn.trans hpre)
      rw [hγ_eq]
      have hid1 : ((m / r) ^ c - b ^ c) *
          (p.rate * p.sB * m ^ p.alpha * b ^ p.alpha * r ^ c * (b ^ c - (m / r) ^ c)) =
          -((p.rate * p.sB * m ^ p.alpha * b ^ p.alpha * r ^ c) * ((m / r) ^ c - b ^ c) ^ 2) := by
        ring
      have hid2 : -(p.rate * p.sB * (η * r) ^ p.alpha * η ^ p.alpha * r ^ c *
            (c * min (η ^ (c - 1)) (M ^ (c - 1))) ^ 2) * (m / r - b) ^ 2 =
          -((p.rate * p.sB * (η * r) ^ p.alpha * η ^ p.alpha * r ^ c) *
            ((c * min (η ^ (c - 1)) (M ^ (c - 1))) ^ 2 * (m / r - b) ^ 2)) := by
        ring
      rw [hid1, hid2]
      exact neg_le_neg hprod_ge
    have td1 := hterm_diss p.sM1_pos hr₁ hs0_lo hs0_hi hs2_lo hs2_hi rfl rfl
    have td2 := hterm_diss p.sM2_pos hr₂ hs1_lo hs1_hi hs2_lo hs2_hi rfl rfl
    have hW'_le : W' s ≤ -γ * ((x s 0 / r₁ - x s 2) ^ 2 + (x s 1 / r₂ - x s 2) ^ 2) := by
      dsimp only [W']
      simp only [vecField_zero, vecField_one, rhsM1_def, rhsM2_def]
      have h1 : -γ₁ * (x s 0 / r₁ - x s 2) ^ 2 ≤ -γ * (x s 0 / r₁ - x s 2) ^ 2 :=
        mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) (sq_nonneg _)
      have h2 : -γ₂ * (x s 1 / r₂ - x s 2) ^ 2 ≤ -γ * (x s 1 / r₂ - x s 2) ^ 2 :=
        mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right _ _)) (sq_nonneg _)
      linarith
    have he7_0_mul : eqE7 p 0 = r₁ * eqE7 p 2 := by
      simp only [eqE7_def, Matrix.cons_val_zero, Matrix.cons_val]; dsimp only [r₁]; ring
    have he7_1_mul : eqE7 p 1 = r₂ * eqE7 p 2 := by
      simp only [eqE7_def, Matrix.cons_val_one, Matrix.cons_val]; dsimp only [r₂]; ring
    have hsum_d : r₁ * (x s 0 / r₁ - eqE7 p 2) + r₂ * (x s 1 / r₂ - eqE7 p 2) +
        (x s 2 - eqE7 p 2) = 0 := by
      have m0 : r₁ * (x s 0 / r₁) = x s 0 := mul_div_cancel₀ _ hr₁.ne'
      have m1 : r₂ * (x s 1 / r₂) = x s 1 := mul_div_cancel₀ _ hr₂.ne'
      linarith
    have halg := simplex_quad_le_diff_sq hr₁ hr₂ hsum_d
    have hsub0 : (x s 0 / r₁ - eqE7 p 2) - (x s 2 - eqE7 p 2) = x s 0 / r₁ - x s 2 := by ring
    have hsub1 : (x s 1 / r₂ - eqE7 p 2) - (x s 2 - eqE7 p 2) = x s 1 / r₂ - x s 2 := by ring
    rw [hsub0, hsub1] at halg
    have hW_up : W s ≤ L * C_alg * ((x s 0 / r₁ - x s 2) ^ 2 + (x s 1 / r₂ - x s 2) ^ 2) := by
      calc
        W s ≤ L * (r₁ * (x s 0 / r₁ - eqE7 p 2) ^ 2 + r₂ * (x s 1 / r₂ - eqE7 p 2) ^ 2 +
              (x s 2 - eqE7 p 2) ^ 2) := hq_bds.2
        _ ≤ L * (C_alg * ((x s 0 / r₁ - x s 2) ^ 2 + (x s 1 / r₂ - x s 2) ^ 2)) :=
            mul_le_mul_of_nonneg_left halg hL_pos.le
        _ = L * C_alg * ((x s 0 / r₁ - x s 2) ^ 2 + (x s 1 / r₂ - x s 2) ^ 2) := by ring
    have hκW : κ * W s ≤ γ * ((x s 0 / r₁ - x s 2) ^ 2 + (x s 1 / r₂ - x s 2) ^ 2) := by
      have hm := mul_le_mul_of_nonneg_left hW_up hκ_pos.le
      have hκL : κ * (L * C_alg) = γ := div_mul_cancel₀ γ (mul_pos hL_pos hC_alg_pos).ne'
      calc
        κ * W s ≤ κ * (L * C_alg * ((x s 0 / r₁ - x s 2) ^ 2 + (x s 1 / r₂ - x s 2) ^ 2)) := hm
        _ = (κ * (L * C_alg)) * ((x s 0 / r₁ - x s 2) ^ 2 + (x s 1 / r₂ - x s 2) ^ 2) := by ring
        _ = γ * ((x s 0 / r₁ - x s 2) ^ 2 + (x s 1 / r₂ - x s 2) ^ 2) := by rw [hκL]
    linarith
  have hW_exp : ∀ t ≥ 0, W t ≤ W 0 * Real.exp (-κ * t) := fun t ht ↦ by
    have h := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul hW_cont hW_deriv hW_ineq ht
    simpa only [sub_zero] using h
  have hW_tendsto : Tendsto (fun t ↦ W 0 * Real.exp (-κ * t)) atTop (𝓝 0) := by
    have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-κ * t)) atTop (𝓝 0) := by
      have hlin : Tendsto (fun t : ℝ ↦ κ * t) atTop atTop :=
        Tendsto.const_mul_atTop hκ_pos tendsto_id
      have hneg : Tendsto (fun t : ℝ ↦ -(κ * t)) atTop atBot := tendsto_neg_atTop_atBot.comp hlin
      exact (Real.tendsto_exp_atBot.comp hneg).congr fun t ↦ by simp [neg_mul]
    simpa only [mul_zero] using hexp.const_mul (W 0)
  have hQ_tendsto : Tendsto (fun t ↦
      r₁ * (x t 0 / r₁ - eqE7 p 2) ^ 2 + r₂ * (x t 1 / r₂ - eqE7 p 2) ^ 2 +
        (x t 2 - eqE7 p 2) ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero' (eventually_ge_atTop (0 : ℝ) |>.mono fun t _ ↦ by positivity)
      (eventually_ge_atTop (0 : ℝ) |>.mono fun t ht ↦ ?_)
      (by simpa only [zero_div] using hW_tendsto.div_const μ)
    obtain ⟨hs0_lo, hs0_hi, hs1_lo, hs1_hi, hs2_lo, hs2_hi⟩ := hbox t ht
    have hsum_t := globalSol_sum_one hx (mem_openSimplex_iff.mp hx₀).2.2.2 ht
    have hq_lo := (lyapunovV_quad_bounds hαβ hη_pos hsum_t hs0_lo hs0_hi hs1_lo hs1_hi
      hs2_lo hs2_hi).1
    exact (le_div_iff₀' hμ_pos).mpr (hq_lo.trans (hW_exp t ht))
  have he7_0_mul : eqE7 p 0 = r₁ * eqE7 p 2 := by
    simp only [eqE7_def, Matrix.cons_val_zero, Matrix.cons_val]; dsimp only [r₁]; ring
  have he7_1_mul : eqE7 p 1 = r₂ * eqE7 p 2 := by
    simp only [eqE7_def, Matrix.cons_val_one, Matrix.cons_val]; dsimp only [r₂]; ring
  have hsq_tendsto_zero : ∀ {g : ℝ → ℝ},
      Tendsto (fun t ↦ g t ^ 2) atTop (𝓝 0) → Tendsto g atTop (𝓝 0) := by
    intro g hg
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hg
    rw [Real.sqrt_zero] at hsqrt
    have habs : Tendsto (fun t ↦ |g t|) atTop (𝓝 0) := by
      refine hsqrt.congr fun t ↦ ?_
      simp [Real.sqrt_sq_eq_abs]
    exact (tendsto_zero_iff_abs_tendsto_zero g).2 habs
  have ht2_sq : Tendsto (fun t ↦ (x t 2 - eqE7 p 2) ^ 2) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (Eventually.of_forall fun t ↦ by
        have : 0 ≤ r₁ * (x t 0 / r₁ - eqE7 p 2) ^ 2 := by positivity
        have : 0 ≤ r₂ * (x t 1 / r₂ - eqE7 p 2) ^ 2 := by positivity
        linarith)
      hQ_tendsto
  have ht0_sq : Tendsto (fun t ↦ (x t 0 / r₁ - eqE7 p 2) ^ 2) atTop (𝓝 0) := by
    have hlim : Tendsto (fun t ↦
        (r₁ * (x t 0 / r₁ - eqE7 p 2) ^ 2 + r₂ * (x t 1 / r₂ - eqE7 p 2) ^ 2 +
          (x t 2 - eqE7 p 2) ^ 2) / r₁) atTop (𝓝 0) := by
      simpa only [zero_div] using hQ_tendsto.div_const r₁
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (Eventually.of_forall fun t ↦ (le_div_iff₀ hr₁).mpr ?_) hlim
    have h1 : 0 ≤ r₂ * (x t 1 / r₂ - eqE7 p 2) ^ 2 := by positivity
    have h2 : 0 ≤ (x t 2 - eqE7 p 2) ^ 2 := sq_nonneg _
    linarith [mul_comm ((x t 0 / r₁ - eqE7 p 2) ^ 2) r₁]
  have ht1_sq : Tendsto (fun t ↦ (x t 1 / r₂ - eqE7 p 2) ^ 2) atTop (𝓝 0) := by
    have hlim : Tendsto (fun t ↦
        (r₁ * (x t 0 / r₁ - eqE7 p 2) ^ 2 + r₂ * (x t 1 / r₂ - eqE7 p 2) ^ 2 +
          (x t 2 - eqE7 p 2) ^ 2) / r₂) atTop (𝓝 0) := by
      simpa only [zero_div] using hQ_tendsto.div_const r₂
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (Eventually.of_forall fun t ↦ (le_div_iff₀ hr₂).mpr ?_) hlim
    have h1 : 0 ≤ r₁ * (x t 0 / r₁ - eqE7 p 2) ^ 2 := by positivity
    have h2 : 0 ≤ (x t 2 - eqE7 p 2) ^ 2 := sq_nonneg _
    linarith [mul_comm ((x t 1 / r₂ - eqE7 p 2) ^ 2) r₂]
  have ht2 := hsq_tendsto_zero ht2_sq
  have ht0 := hsq_tendsto_zero ht0_sq
  have ht1 := hsq_tendsto_zero ht1_sq
  rw [tendsto_pi_nhds]
  intro i
  fin_cases i
  · have hm := (ht0.const_mul r₁).add (tendsto_const_nhds (x := eqE7 p 0))
    rw [mul_zero, zero_add] at hm
    refine hm.congr fun t ↦ ?_
    have : r₁ * (x t 0 / r₁) = x t 0 := mul_div_cancel₀ _ hr₁.ne'
    change r₁ * (x t 0 / r₁ - eqE7 p 2) + eqE7 p 0 = x t 0
    linarith
  · have hm := (ht1.const_mul r₂).add (tendsto_const_nhds (x := eqE7 p 1))
    rw [mul_zero, zero_add] at hm
    refine hm.congr fun t ↦ ?_
    have : r₂ * (x t 1 / r₂) = x t 1 := mul_div_cancel₀ _ hr₂.ne'
    change r₂ * (x t 1 / r₂ - eqE7 p 2) + eqE7 p 1 = x t 1
    linarith
  · have hm := ht2.add (tendsto_const_nhds (x := eqE7 p 2))
    rw [zero_add] at hm
    exact hm.congr fun t ↦ by change x t 2 - eqE7 p 2 + eqE7 p 2 = x t 2; ring

/-- Unconditional global coexistence: for every parameter tuple `p` with $\alpha - \beta < 1$
and every initial state `x₀ ∈ openSimplex`, there exists a unique global forward ODE solution
`x` starting at `x₀`, staying in `openSimplex`, and converging to `eqE7 p` as $t \to \infty$. -/
theorem exists_globalSol_tendsto_eqE7_of_lt {p : ModelParams} (hαβ : p.alpha - p.beta < 1)
    {x₀ : Fin 3 → ℝ} (hx₀ : x₀ ∈ openSimplex) :
    ∃ x : ℝ → Fin 3 → ℝ,
      ODE.IsGlobalForwardODESol (vecField p) univ x₀ x ∧
      (∀ t ≥ 0, x t ∈ openSimplex) ∧
      Tendsto x atTop (𝓝 (eqE7 p)) ∧
      ∀ y : ℝ → Fin 3 → ℝ, ODE.IsGlobalForwardODESol (vecField p) univ x₀ y → EqOn y x (Ici 0) := by
  obtain ⟨x, hx, hopen, huniq⟩ := existsUnique_globalForwardODESol_openSimplex p hx₀
  exact ⟨x, hx, hopen, tendsto_eqE7_of_lt hαβ hx₀ hx, huniq⟩

/-- Global asymptotic stability of the interior coexistence equilibrium `eqE7 p` on
`openSimplex` for all $\alpha - \beta < 1$. -/
theorem isGloballyAsymptoticallyStableIn_openSimplex_eqE7 {p : ModelParams}
    (hαβ : p.alpha - p.beta < 1) :
    ODE.IsGloballyAsymptoticallyStableIn (vecField p) openSimplex (eqE7 p) :=
  ODE.isGloballyAsymptoticallyStableIn_iff.mpr
    ⟨eqE7_mem_openSimplex p, isLyapunovStable_vecField_eqE7 hαβ,
      fun _ hx hx0 ↦ tendsto_eqE7_of_lt hαβ hx0 hx⟩

end GlobalCoexistence

end Papers.arxiv_2306_09041
