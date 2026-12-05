module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Zhengyang Tang and Shuqiang Zhu,
"Perturbing Masses: A Study of Centered Co-Circular Configurations in Power-Law n-Body Problems",
arXiv:2310.20313 (v1), https://arxiv.org/abs/2310.20313.
Original paper copyright (c) 2023 Zhengyang Tang and Shuqiang Zhu, licensed under Creative Commons
Attribution 4.0 International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv-2310.20313/README.md.
-/

public import Mathlib.Geometry.Euclidean.Sphere.Ptolemy
public import Papers.arxiv_2310_20313.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Power-Law Chord Inequalities for Cyclic Polygons and Alternating-Support Quadratic Forms

This module formalizes the geometric power-law chord inequalities for cyclic quadrilaterals, cyclic
hexagons, and general cyclic $2k$-gons, together with the alternating-support quadratic-form bridge
for $H_{\mathbf{m}}$, from Zhengyang Tang and Shuqiang Zhu, *Perturbing Masses: A Study of Centered
Co-Circular Configurations in Power-Law n-Body Problems* (`arXiv:2310.20313v1`), in Lean with
standard axioms.

## Main declarations

- Cyclic quadrilateral power-law inequality and Ptolemy proof:
  `Papers.arxiv_2310_20313.sin_rpow_quad_sub_neg`,
  `Papers.arxiv_2310_20313.chordDist_quadrilateral_rpow_sub_neg`,
  `Papers.arxiv_2310_20313.circle_quadrilateral_rpow_sub_neg`,
  `Papers.arxiv_2310_20313.cospherical_quadrilateral_rpow_sub_neg_of_le_one`.
- Cyclic quadrilateral and cyclic $2k$-gon invariants $S$ and $R$:
  `Papers.arxiv_2310_20313.cyclicQuadCrossTerm`,
  `Papers.arxiv_2310_20313.cyclicQuadCrossTerm_neg`,
  `Papers.arxiv_2310_20313.cyclicEvenGonAltSum`,
  `Papers.arxiv_2310_20313.subEvenGonAltSum`,
  `Papers.arxiv_2310_20313.circleEvenGonAltSum`,
  `Papers.arxiv_2310_20313.circleEvenGonAltSum_eq_mul_cyclicEvenGonAltSum`,
  `Papers.arxiv_2310_20313.cyclicEvenGonAltSum_one`,
  `Papers.arxiv_2310_20313.cyclicEvenGonAltSum_two`,
  `Papers.arxiv_2310_20313.cyclicEvenGonAltSum_two_neg`,
  `Papers.arxiv_2310_20313.cyclicEvenGonAltSum_succ_decomp`.
- Cyclic hexagon and general cyclic $2k$-gon negativity:
  `Papers.arxiv_2310_20313.cyclicEvenGonAltSum_three_decomp`,
  `Papers.arxiv_2310_20313.cyclicEvenGonAltSum_three`,
  `Papers.arxiv_2310_20313.cyclicEvenGonAltSum_three_neg`,
  `Papers.arxiv_2310_20313.cyclicEvenGonAltSum_neg`,
  `Papers.arxiv_2310_20313.circleEvenGonAltSum_neg`,
  `Papers.arxiv_2310_20313.subEvenGonAltSum_neg`.
- Alternating-support and two-entry bridges for `invDistPowQuadForm`:
  `Papers.arxiv_2310_20313.invDistPowQuadForm_eq_two_mul_subEvenGonAltSum`,
  `Papers.arxiv_2310_20313.invDistPowQuadForm_neg_of_alternating_support`,
  `Papers.arxiv_2310_20313.invDistPowQuadForm_eq_of_two_opposite`,
  `Papers.arxiv_2310_20313.invDistPowQuadForm_neg_of_two_opposite`.

## Source correspondence

Corresponds to `CC0-with_Tang-4.tex` (`arXiv:2310.20313v1`),
Section 2 (`\label{lemma:keyquadri}`, lines 280–318) and Section 3 (lines 364–464, 520–570):

- Cyclic quadrilateral inequality `\label{lemma:keyquadri}` (lines 285–318):
  `Papers.arxiv_2310_20313.sin_rpow_quad_sub_neg`,
  `Papers.arxiv_2310_20313.circle_quadrilateral_rpow_sub_neg`,
  `Papers.arxiv_2310_20313.chordDist_quadrilateral_rpow_sub_neg`.
- Alternative Ptolemy proof for $0 < \alpha \le 1$ in Subsection 3.1 (lines 383–389):
  `Papers.arxiv_2310_20313.cospherical_quadrilateral_rpow_sub_neg_of_le_one`.
- Cyclic polygon invariants $R(G\{1,\dots,2k\})$ and $S(G\{i_1,i_2,i_3,i_4\})$ and cyclic hexagon
  inequality `\label{lemma:hexagon}` (lines 410–464):
  `Papers.arxiv_2310_20313.cyclicQuadCrossTerm`, `Papers.arxiv_2310_20313.cyclicEvenGonAltSum`,
  `Papers.arxiv_2310_20313.subEvenGonAltSum`, `Papers.arxiv_2310_20313.circleEvenGonAltSum`,
  `Papers.arxiv_2310_20313.cyclicEvenGonAltSum_three_decomp`,
  `Papers.arxiv_2310_20313.cyclicEvenGonAltSum_three`,
  `Papers.arxiv_2310_20313.cyclicEvenGonAltSum_three_neg`.
- General cyclic $2k$-gon inductive decomposition and inequality `\label{lem:decomposition}`
  (lines 524–550):
  `Papers.arxiv_2310_20313.cyclicEvenGonAltSum_succ_decomp`,
  `Papers.arxiv_2310_20313.cyclicEvenGonAltSum_neg`,
  `Papers.arxiv_2310_20313.circleEvenGonAltSum_neg`,
  `Papers.arxiv_2310_20313.subEvenGonAltSum_neg`.
- Quadratic-form evaluations $H_{\mathbf{m}}(g\mathbf{m} - \mathbf{m}) = 2(m - 1)^2 R(G\{\dots\})$
  and two-entry opposite-sign evaluations (lines 339, 356, 365, 485, 501, 515, 565):
  `Papers.arxiv_2310_20313.invDistPowQuadForm_eq_two_mul_subEvenGonAltSum`,
  `Papers.arxiv_2310_20313.invDistPowQuadForm_neg_of_alternating_support`,
  `Papers.arxiv_2310_20313.invDistPowQuadForm_eq_of_two_opposite`,
  `Papers.arxiv_2310_20313.invDistPowQuadForm_neg_of_two_opposite`.
-/

public section

namespace Papers.arxiv_2310_20313

/-! ### Cyclic quadrilateral power-law inequality and Ptolemy proof -/

private lemma hasDerivAt_cos_div_sin_rpow {α t : ℝ} (ht : t ∈ Set.Ioo 0 Real.pi) :
    HasDerivAt (fun x ↦ Real.cos x / Real.sin x ^ (α + 1))
      (-(1 + α * Real.cos t ^ 2) / Real.sin t ^ (α + 2)) t := by
  have hs : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2
  have hcos := Real.hasDerivAt_cos t
  have hsin := (Real.hasDerivAt_sin t).rpow_const (p := α + 1) (Or.inl hs.ne')
  have hdiv := hcos.div hsin (Real.rpow_pos_of_pos hs (α + 1)).ne'
  refine hdiv.congr_deriv ?_
  have hpow1 : Real.sin t ^ (α + 1) = Real.sin t ^ α * Real.sin t :=
    Real.rpow_add_one hs.ne' α
  have hpow_sub : Real.sin t ^ (α + 1 - 1) = Real.sin t ^ α := by rw [add_sub_cancel_right]
  have hpow_sq : (Real.sin t ^ (α + 1)) ^ 2 = Real.sin t ^ α * Real.sin t ^ (α + 2) := by
    rw [sq, ← Real.rpow_add hs, show α + 1 + (α + 1) = α + (α + 2) by ring, Real.rpow_add hs]
  have hsa_ne : Real.sin t ^ α ≠ 0 := (Real.rpow_pos_of_pos hs α).ne'
  have hs2_ne : Real.sin t ^ (α + 2) ≠ 0 := (Real.rpow_pos_of_pos hs (α + 2)).ne'
  rw [hpow_sq, hpow_sub, hpow1]
  have htrig : -(Real.sin t ^ 2) - (α + 1) * Real.cos t ^ 2 = -(1 + α * Real.cos t ^ 2) := by
    linear_combination -Real.sin_sq_add_cos_sq t
  calc
    (-Real.sin t * (Real.sin t ^ α * Real.sin t) -
        Real.cos t * (Real.cos t * (α + 1) * Real.sin t ^ α)) /
        (Real.sin t ^ α * Real.sin t ^ (α + 2))
      = Real.sin t ^ α * (-(Real.sin t ^ 2) - (α + 1) * Real.cos t ^ 2) /
          (Real.sin t ^ α * Real.sin t ^ (α + 2)) := by ring
    _ = Real.sin t ^ α * (-(1 + α * Real.cos t ^ 2)) /
          (Real.sin t ^ α * Real.sin t ^ (α + 2)) := by rw [htrig]
    _ = -(1 + α * Real.cos t ^ 2) / Real.sin t ^ (α + 2) := by field_simp [hsa_ne, hs2_ne]

private lemma strictAntiOn_cos_div_sin_rpow {α : ℝ} (hα : 0 < α) :
    StrictAntiOn (fun x ↦ Real.cos x / Real.sin x ^ (α + 1)) (Set.Ioo 0 Real.pi) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioo 0 Real.pi)
    (fun t ht ↦ (hasDerivAt_cos_div_sin_rpow ht).continuousAt.continuousWithinAt) ?_
  intro t ht
  rw [interior_Ioo] at ht
  rw [(hasDerivAt_cos_div_sin_rpow ht).deriv]
  have hs : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2
  exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (by positivity)) (Real.rpow_pos_of_pos hs (α + 2))

private lemma hasDerivAt_one_div_sin_rpow {α t : ℝ} (ht : t ∈ Set.Ioo 0 Real.pi) :
    HasDerivAt (fun x ↦ 1 / Real.sin x ^ α)
      (-α * (Real.cos t / Real.sin t ^ (α + 1))) t := by
  have hs : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2
  have hsin := ((Real.hasDerivAt_sin t).rpow_const (p := α) (Or.inl hs.ne')).inv
    (Real.rpow_pos_of_pos hs α).ne'
  have hfun : (fun x ↦ Real.sin x ^ α)⁻¹ = fun x ↦ 1 / Real.sin x ^ α := by
    ext x; simp [one_div]
  rw [hfun] at hsin
  refine hsin.congr_deriv ?_
  have hpow_sq : (Real.sin t ^ α) ^ 2 = Real.sin t ^ (α - 1) * Real.sin t ^ (α + 1) := by
    rw [sq, ← Real.rpow_add hs, show α + α = α - 1 + (α + 1) by ring, Real.rpow_add hs]
  have h1_ne : Real.sin t ^ (α - 1) ≠ 0 := (Real.rpow_pos_of_pos hs (α - 1)).ne'
  have h2_ne : Real.sin t ^ (α + 1) ≠ 0 := (Real.rpow_pos_of_pos hs (α + 1)).ne'
  rw [hpow_sq]
  field_simp [h1_ne, h2_ne]

/-- Inscribed-angle power-law sine inequality: for $0 < \alpha$, $0 < \beta < \delta$, $0 < \gamma$,
and $\delta + \gamma < \pi$,
$\sin^{-\alpha} \delta + \sin^{-\alpha}(\beta + \gamma) -
(\sin^{-\alpha}(\delta + \gamma) + \sin^{-\alpha} \beta) < 0$. -/
theorem sin_rpow_quad_sub_neg {α β δ γ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hβδ : β < δ)
    (hγ : 0 < γ) (hδγ : δ + γ < Real.pi) :
    1 / Real.sin δ ^ α + 1 / Real.sin (β + γ) ^ α -
      (1 / Real.sin (δ + γ) ^ α + 1 / Real.sin β ^ α) < 0 := by
  let ψ : ℝ → ℝ := fun x ↦ 1 / Real.sin x ^ α
  let f : ℝ → ℝ := fun x ↦ Real.cos x / Real.sin x ^ (α + 1)
  let h : ℝ → ℝ := fun x ↦ ψ (δ + x) - ψ (β + x)
  have hδ_mem : ∀ x ∈ Set.Icc 0 γ, δ + x ∈ Set.Ioo 0 Real.pi := fun x hx ↦
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hβ_mem : ∀ x ∈ Set.Icc 0 γ, β + x ∈ Set.Ioo 0 Real.pi := fun x hx ↦
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hh_deriv : ∀ x ∈ Set.Icc 0 γ,
      HasDerivAt h (α * (f (β + x) - f (δ + x))) x := fun x hx ↦ by
    have hd1 := (hasDerivAt_one_div_sin_rpow (α := α) (hδ_mem x hx)).comp x
      ((hasDerivAt_id' x).const_add δ)
    have hd2 := (hasDerivAt_one_div_sin_rpow (α := α) (hβ_mem x hx)).comp x
      ((hasDerivAt_id' x).const_add β)
    exact (hd1.sub hd2).congr_deriv (by dsimp [f]; ring)
  have hmono : StrictMonoOn h (Set.Icc 0 γ) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 γ)
      (fun x hx ↦ (hh_deriv x hx).continuousAt.continuousWithinAt) ?_
    intro x hx
    rw [interior_Icc] at hx
    have hx_cc : x ∈ Set.Icc 0 γ := Set.Ioo_subset_Icc_self hx
    rw [(hh_deriv x hx_cc).deriv]
    have hlt : f (δ + x) < f (β + x) :=
      strictAntiOn_cos_div_sin_rpow hα (hβ_mem x hx_cc) (hδ_mem x hx_cc) (by linarith)
    exact mul_pos hα (sub_pos.mpr hlt)
  have h0γ : h 0 < h γ :=
    hmono ⟨le_rfl, hγ.le⟩ ⟨hγ.le, le_rfl⟩ hγ
  dsimp [h, ψ] at h0γ
  rw [add_zero, add_zero] at h0γ
  linarith

/-- Unit-circle chord power-law inequality for four counterclockwise-ordered angles
$\theta_1 < \theta_2 < \theta_3 < \theta_4$ spanning strictly less than $2\pi$. -/
theorem chordDist_quadrilateral_rpow_sub_neg {α θ₁ θ₂ θ₃ θ₄ : ℝ} (hα : 0 < α)
    (h12 : θ₁ < θ₂) (h23 : θ₂ < θ₃) (h34 : θ₃ < θ₄) (hspan : θ₄ - θ₁ < 2 * Real.pi) :
    1 / chordDist θ₁ θ₃ ^ α + 1 / chordDist θ₂ θ₄ ^ α -
      (1 / chordDist θ₁ θ₄ ^ α + 1 / chordDist θ₂ θ₃ ^ α) < 0 := by
  let β := (θ₃ - θ₂) / 2
  let δ := (θ₃ - θ₁) / 2
  let γ := (θ₄ - θ₃) / 2
  have hβ : β = (θ₃ - θ₂) / 2 := rfl
  have hδ : δ = (θ₃ - θ₁) / 2 := rfl
  have hγ : γ = (θ₄ - θ₃) / 2 := rfl
  have hsin := sin_rpow_quad_sub_neg (β := β) (δ := δ) (γ := γ) hα (by linarith) (by linarith)
    (by linarith) (by linarith)
  have hc13 : chordDist θ₁ θ₃ = 2 * Real.sin δ :=
    chordDist_eq_two_mul_sin_of_le (by linarith) (by linarith)
  have hc24 : chordDist θ₂ θ₄ = 2 * Real.sin (β + γ) := by
    rw [chordDist_eq_two_mul_sin_of_le (by linarith) (by linarith)]
    congr 2; ring
  have hc14 : chordDist θ₁ θ₄ = 2 * Real.sin (δ + γ) := by
    rw [chordDist_eq_two_mul_sin_of_le (by linarith) (by linarith)]
    congr 2; ring
  have hc23 : chordDist θ₂ θ₃ = 2 * Real.sin β :=
    chordDist_eq_two_mul_sin_of_le (by linarith) (by linarith)
  have hscale : ∀ {s : ℝ}, 0 ≤ s → 1 / (2 * s) ^ α = (1 / 2 ^ α) * (1 / s ^ α) := fun hs ↦ by
    rw [Real.mul_rpow (by norm_num) hs]; ring
  have hsδ : 0 ≤ Real.sin δ :=
    (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).le
  have hsβγ : 0 ≤ Real.sin (β + γ) :=
    (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).le
  have hsδγ : 0 ≤ Real.sin (δ + γ) :=
    (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).le
  have hsβ : 0 ≤ Real.sin β :=
    (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).le
  rw [hc13, hc24, hc14, hc23, hscale hsδ, hscale hsβγ, hscale hsδγ, hscale hsβ]
  have h2pos : (0 : ℝ) < 1 / 2 ^ α := by positivity
  have hfactor : 1 / 2 ^ α * (1 / Real.sin δ ^ α) + 1 / 2 ^ α * (1 / Real.sin (β + γ) ^ α) -
      (1 / 2 ^ α * (1 / Real.sin (δ + γ) ^ α) + 1 / 2 ^ α * (1 / Real.sin β ^ α)) =
      (1 / 2 ^ α) * (1 / Real.sin δ ^ α + 1 / Real.sin (β + γ) ^ α -
        (1 / Real.sin (δ + γ) ^ α + 1 / Real.sin β ^ α)) := by ring
  rw [hfactor]
  exact mul_neg_of_pos_of_neg h2pos hsin

private lemma dist_circlePoint_eq_mul_chordDist (c₀ : ℂ) {R : ℝ} (hR : 0 ≤ R) (s t : ℝ) :
    dist (c₀ + R • unitCirclePoint s) (c₀ + R • unitCirclePoint t) = R * chordDist s t := by
  rw [dist_eq_norm, add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_of_nonneg hR,
    chordDist_eq_norm_sub]

/-- Counterclockwise cyclic quadrilateral inequality on a circle of center $c_0 \in \mathbb{C}$ and
radius $R > 0$: for $\alpha > 0$ and $\theta_1 < \theta_2 < \theta_3 < \theta_4$ with
$\theta_4 - \theta_1 < 2\pi$, the diagonals $AC, BD$ and opposite sides $AD, BC$ satisfy
$AC^{-\alpha} + BD^{-\alpha} - (AD^{-\alpha} + BC^{-\alpha}) < 0$. -/
theorem circle_quadrilateral_rpow_sub_neg (c₀ : ℂ) {R α θ₁ θ₂ θ₃ θ₄ : ℝ} (hR : 0 < R)
    (hα : 0 < α) (h12 : θ₁ < θ₂) (h23 : θ₂ < θ₃) (h34 : θ₃ < θ₄)
    (hspan : θ₄ - θ₁ < 2 * Real.pi) :
    let p : ℝ → ℂ := fun t ↦ c₀ + R • unitCirclePoint t
    1 / dist (p θ₁) (p θ₃) ^ α + 1 / dist (p θ₂) (p θ₄) ^ α -
      (1 / dist (p θ₁) (p θ₄) ^ α + 1 / dist (p θ₂) (p θ₃) ^ α) < 0 := by
  dsimp only
  simp_rw [dist_circlePoint_eq_mul_chordDist c₀ hR.le]
  have hscale : ∀ s t : ℝ, 1 / (R * chordDist s t) ^ α =
      (1 / R ^ α) * (1 / chordDist s t ^ α) := fun s t ↦ by
    rw [Real.mul_rpow hR.le (chordDist_nonneg s t)]; ring
  rw [hscale, hscale, hscale, hscale]
  have hfactor : 1 / R ^ α * (1 / chordDist θ₁ θ₃ ^ α) + 1 / R ^ α * (1 / chordDist θ₂ θ₄ ^ α) -
      (1 / R ^ α * (1 / chordDist θ₁ θ₄ ^ α) + 1 / R ^ α * (1 / chordDist θ₂ θ₃ ^ α)) =
      (1 / R ^ α) * (1 / chordDist θ₁ θ₃ ^ α + 1 / chordDist θ₂ θ₄ ^ α -
        (1 / chordDist θ₁ θ₄ ^ α + 1 / chordDist θ₂ θ₃ ^ α)) := by ring
  rw [hfactor]
  exact mul_neg_of_pos_of_neg (by positivity)
    (chordDist_quadrilateral_rpow_sub_neg hα h12 h23 h34 hspan)

private lemma add_rpow_le_rpow_add {x y α : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hα₀ : 0 < α) (hα₁ : α ≤ 1) : (x + y) ^ α ≤ x ^ α + y ^ α := by
  rcases eq_or_lt_of_le (add_nonneg hx hy) with h0 | hpos
  · have hx0 : x = 0 := by linarith
    have hy0 : y = 0 := by linarith
    subst hx0 hy0; simp [Real.zero_rpow hα₀.ne']
  · have hunit : ∀ {u : ℝ}, 0 ≤ u → u ≤ 1 → u ≤ u ^ α := fun {u} hu0 hu1 ↦ by
      rcases eq_or_lt_of_le hu0 with rfl | hupos
      · simp [Real.zero_rpow hα₀.ne']
      · simpa using Real.rpow_le_rpow_of_exponent_ge hupos hu1 hα₁
    have ht : x / (x + y) ≤ (x / (x + y)) ^ α :=
      hunit (div_nonneg hx hpos.le) (div_le_one_of_le₀ (by linarith) hpos.le)
    have hs : y / (x + y) ≤ (y / (x + y)) ^ α :=
      hunit (div_nonneg hy hpos.le) (div_le_one_of_le₀ (by linarith) hpos.le)
    have hsum : (1 : ℝ) ≤ (x ^ α + y ^ α) / (x + y) ^ α := by
      have h1 : x / (x + y) + y / (x + y) = 1 := by rw [← add_div, div_self hpos.ne']
      rw [Real.div_rpow hx hpos.le] at ht
      rw [Real.div_rpow hy hpos.le] at hs
      linarith [add_div (x ^ α) (y ^ α) ((x + y) ^ α)]
    have hw_pos : 0 < (x + y) ^ α := Real.rpow_pos_of_pos hpos α
    exact (le_div_iff₀ hw_pos).mp hsum |>.trans_eq' (one_mul _)

/-- Ptolemy's-theorem proof of the cyclic quadrilateral two-diagonals-minus-four-sides inequality
for $0 < \alpha \le 1$ in any real inner-product torsor: if $\{a, b, c, d\}$ is cospherical with
crossing diagonals at $p$ ($\angle apc = \pi$, $\angle bpd = \pi$) and nonzero side lengths, then
$ac^{-\alpha} + bd^{-\alpha} - (ab^{-\alpha} + bc^{-\alpha} + cd^{-\alpha} + da^{-\alpha}) < 0$. -/
theorem cospherical_quadrilateral_rpow_sub_neg_of_le_one
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {P : Type*} [MetricSpace P] [NormedAddTorsor V P]
    {a b c d p : P} {α : ℝ}
    (hcosph : EuclideanGeometry.Cospherical ({a, b, c, d} : Set P))
    (hapc : EuclideanGeometry.angle a p c = Real.pi)
    (hbpd : EuclideanGeometry.angle b p d = Real.pi)
    (hab : a ≠ b) (hbc : b ≠ c) (hcd : c ≠ d) (hda : d ≠ a)
    (hα₀ : 0 < α) (hα₁ : α ≤ 1) :
    1 / dist a c ^ α + 1 / dist b d ^ α -
      (1 / dist a b ^ α + 1 / dist b c ^ α + 1 / dist c d ^ α + 1 / dist d a ^ α) < 0 := by
  let s₁ := dist a b
  let s₂ := dist b c
  let s₃ := dist c d
  let s₄ := dist d a
  let e := dist a c
  let f := dist b d
  have hs₁ : 0 < s₁ := dist_pos.mpr hab
  have hs₂ : 0 < s₂ := dist_pos.mpr hbc
  have hs₃ : 0 < s₃ := dist_pos.mpr hcd
  have hs₄ : 0 < s₄ := dist_pos.mpr hda
  have hptolemy : s₁ * s₃ + s₂ * s₄ = e * f :=
    EuclideanGeometry.mul_dist_add_mul_dist_eq_mul_dist_of_cospherical hcosph hapc hbpd
  have hef_pos : 0 < e * f := by linarith [mul_pos hs₁ hs₃, mul_pos hs₂ hs₄]
  have he : 0 < e := pos_of_mul_pos_left hef_pos dist_nonneg
  have hf : 0 < f := pos_of_mul_pos_right hef_pos dist_nonneg
  have htri_le : ∀ {u x y : ℝ}, 0 ≤ u → 0 ≤ x → 0 ≤ y → u ≤ x + y →
      u ^ α ≤ x ^ α + y ^ α := fun hu hx hy hle ↦
    (Real.rpow_le_rpow hu hle hα₀.le).trans (add_rpow_le_rpow_add hx hy hα₀ hα₁)
  have he1 : e ^ α ≤ s₁ ^ α + s₂ ^ α :=
    htri_le he.le hs₁.le hs₂.le (dist_triangle a b c)
  have he2 : e ^ α ≤ s₄ ^ α + s₃ ^ α :=
    htri_le he.le hs₄.le hs₃.le (by simpa [s₄, s₃, dist_comm] using dist_triangle a d c)
  have hf1 : f ^ α ≤ s₂ ^ α + s₃ ^ α :=
    htri_le hf.le hs₂.le hs₃.le (dist_triangle b c d)
  have hf2 : f ^ α ≤ s₁ ^ α + s₄ ^ α :=
    htri_le hf.le hs₁.le hs₄.le (by simpa [s₁, s₄, dist_comm] using dist_triangle b a d)
  have hnum_le : e ^ α + f ^ α ≤ s₁ ^ α + s₂ ^ α + s₃ ^ α + s₄ ^ α := by linarith
  have hpair : ∀ {x y : ℝ}, 0 < x → 0 < y → 1 / x ^ α + 1 / y ^ α = (x ^ α + y ^ α) / (x * y) ^ α :=
    fun {x y} hx hy ↦ by
      rw [Real.mul_rpow hx.le hy.le]
      have hxne := (Real.rpow_pos_of_pos hx α).ne'
      have hyne := (Real.rpow_pos_of_pos hy α).ne'
      field_simp [hxne, hyne]; ring
  have hstep1 : 1 / e ^ α + 1 / f ^ α ≤
      (s₁ ^ α + s₂ ^ α + s₃ ^ α + s₄ ^ α) / (s₁ * s₃ + s₂ * s₄) ^ α := by
    rw [hpair he hf, ← hptolemy]
    exact div_le_div_of_nonneg_right hnum_le (Real.rpow_pos_of_pos (hptolemy ▸ hef_pos) α).le
  have hlt1 : 1 / (s₁ * s₃ + s₂ * s₄) ^ α - 1 / (s₁ * s₃) ^ α < 0 := by
    have hlt_pow : (s₁ * s₃) ^ α < (s₁ * s₃ + s₂ * s₄) ^ α :=
      Real.rpow_lt_rpow (mul_pos hs₁ hs₃).le (by linarith [mul_pos hs₂ hs₄]) hα₀
    exact sub_neg.mpr (one_div_lt_one_div_of_lt (Real.rpow_pos_of_pos (mul_pos hs₁ hs₃) α) hlt_pow)
  have hlt2 : 1 / (s₁ * s₃ + s₂ * s₄) ^ α - 1 / (s₂ * s₄) ^ α < 0 := by
    have hlt_pow : (s₂ * s₄) ^ α < (s₁ * s₃ + s₂ * s₄) ^ α :=
      Real.rpow_lt_rpow (mul_pos hs₂ hs₄).le (by linarith [mul_pos hs₁ hs₃]) hα₀
    exact sub_neg.mpr (one_div_lt_one_div_of_lt (Real.rpow_pos_of_pos (mul_pos hs₂ hs₄) α) hlt_pow)
  have hrearr : 1 / s₁ ^ α + 1 / s₂ ^ α + 1 / s₃ ^ α + 1 / s₄ ^ α =
      (s₁ ^ α + s₃ ^ α) / (s₁ * s₃) ^ α + (s₂ ^ α + s₄ ^ α) / (s₂ * s₄) ^ α := by
    rw [← hpair hs₁ hs₃, ← hpair hs₂ hs₄]; ring
  have hsplit : (s₁ ^ α + s₂ ^ α + s₃ ^ α + s₄ ^ α) / (s₁ * s₃ + s₂ * s₄) ^ α -
      ((s₁ ^ α + s₃ ^ α) / (s₁ * s₃) ^ α + (s₂ ^ α + s₄ ^ α) / (s₂ * s₄) ^ α) =
      (s₁ ^ α + s₃ ^ α) * (1 / (s₁ * s₃ + s₂ * s₄) ^ α - 1 / (s₁ * s₃) ^ α) +
      (s₂ ^ α + s₄ ^ α) * (1 / (s₁ * s₃ + s₂ * s₄) ^ α - 1 / (s₂ * s₄) ^ α) := by ring
  have hneg1 := mul_neg_of_pos_of_neg
    (add_pos (Real.rpow_pos_of_pos hs₁ α) (Real.rpow_pos_of_pos hs₃ α)) hlt1
  have hneg2 := mul_neg_of_pos_of_neg
    (add_pos (Real.rpow_pos_of_pos hs₂ α) (Real.rpow_pos_of_pos hs₄ α)) hlt2
  change 1 / e ^ α + 1 / f ^ α - (1 / s₁ ^ α + 1 / s₂ ^ α + 1 / s₃ ^ α + 1 / s₄ ^ α) < 0
  rw [hrearr]
  linarith

/-! ### Cyclic $2k$-gon invariants $S$ and $R$, hexagon lemma, and general decomposition -/

/-- Cyclic quadrilateral cross-difference invariant
$S(G\{\vartheta_0, \vartheta_1, \vartheta_2, \vartheta_3\}) =
r_{02}^{-\alpha} + r_{13}^{-\alpha} - (r_{12}^{-\alpha} + r_{03}^{-\alpha})$. -/
noncomputable def cyclicQuadCrossTerm (α : ℝ) (ϑ : Fin 4 → ℝ) : ℝ :=
  1 / chordDist (ϑ 0) (ϑ 2) ^ α + 1 / chordDist (ϑ 1) (ϑ 3) ^ α -
    (1 / chordDist (ϑ 1) (ϑ 2) ^ α + 1 / chordDist (ϑ 0) (ϑ 3) ^ α)

theorem cyclicQuadCrossTerm_def (α : ℝ) (ϑ : Fin 4 → ℝ) :
    cyclicQuadCrossTerm α ϑ =
      1 / chordDist (ϑ 0) (ϑ 2) ^ α + 1 / chordDist (ϑ 1) (ϑ 3) ^ α -
        (1 / chordDist (ϑ 1) (ϑ 2) ^ α + 1 / chordDist (ϑ 0) (ϑ 3) ^ α) := by rfl

/-- For $\alpha > 0$ and strictly increasing angles spanning strictly less than $2\pi$,
`cyclicQuadCrossTerm α ϑ < 0`. -/
theorem cyclicQuadCrossTerm_neg {α : ℝ} {ϑ : Fin 4 → ℝ} (hα : 0 < α) (hmono : StrictMono ϑ)
    (hspan : ϑ 3 - ϑ 0 < 2 * Real.pi) : cyclicQuadCrossTerm α ϑ < 0 := by
  rw [cyclicQuadCrossTerm_def, add_comm (1 / chordDist (ϑ 1) (ϑ 2) ^ α)]
  exact chordDist_quadrilateral_rpow_sub_neg hα
    (hmono (by decide)) (hmono (by decide)) (hmono (by decide)) hspan

/-- Alternating parity inverse-distance sum $R(G\{1,\dots,2k\}) =
\sum_{p < s,\, p \equiv s \pmod 2} r_{ps}^{-\alpha} -
\sum_{p < s,\, p \not\equiv s \pmod 2} r_{ps}^{-\alpha}$ on the unit circle. -/
noncomputable def cyclicEvenGonAltSum {k : ℕ} (α : ℝ) (ϑ : Fin (2 * k) → ℝ) : ℝ :=
  (∑ p ∈ Finset.univ.filter
      (fun p : Fin (2 * k) × Fin (2 * k) ↦ p.1 < p.2 ∧ p.1.val % 2 = p.2.val % 2),
    1 / chordDist (ϑ p.1) (ϑ p.2) ^ α) -
  (∑ p ∈ Finset.univ.filter
      (fun p : Fin (2 * k) × Fin (2 * k) ↦ p.1 < p.2 ∧ p.1.val % 2 ≠ p.2.val % 2),
    1 / chordDist (ϑ p.1) (ϑ p.2) ^ α)

theorem cyclicEvenGonAltSum_def {k : ℕ} (α : ℝ) (ϑ : Fin (2 * k) → ℝ) :
    cyclicEvenGonAltSum α ϑ =
      (∑ p ∈ Finset.univ.filter
          (fun p : Fin (2 * k) × Fin (2 * k) ↦ p.1 < p.2 ∧ p.1.val % 2 = p.2.val % 2),
        1 / chordDist (ϑ p.1) (ϑ p.2) ^ α) -
      (∑ p ∈ Finset.univ.filter
          (fun p : Fin (2 * k) × Fin (2 * k) ↦ p.1 < p.2 ∧ p.1.val % 2 ≠ p.2.val % 2),
        1 / chordDist (ϑ p.1) (ϑ p.2) ^ α) := by rfl

/-- Alternating parity inverse-distance sum $R(G\{i_1,\dots,i_{2k}\})$ for a $2k$-vertex
sub-polygon indexed by $\iota : \mathrm{Fin}(2k) \to \mathrm{Fin}\, n$ inside $\theta$. -/
noncomputable def subEvenGonAltSum {n k : ℕ} (α : ℝ) (θ : Fin n → ℝ)
    (ι : Fin (2 * k) → Fin n) : ℝ :=
  cyclicEvenGonAltSum α (θ ∘ ι)

theorem subEvenGonAltSum_def {n k : ℕ} (α : ℝ) (θ : Fin n → ℝ) (ι : Fin (2 * k) → Fin n) :
    subEvenGonAltSum α θ ι = cyclicEvenGonAltSum α (θ ∘ ι) := by rfl

/-- Alternating parity inverse-distance sum on a general circle of center $c_0 \in \mathbb{C}$ and
radius $R$. -/
noncomputable def circleEvenGonAltSum {k : ℕ} (α : ℝ) (c₀ : ℂ) (R : ℝ)
    (ϑ : Fin (2 * k) → ℝ) : ℝ :=
  let q : Fin (2 * k) → ℂ := fun i ↦ c₀ + R • unitCirclePoint (ϑ i)
  (∑ p ∈ Finset.univ.filter
      (fun p : Fin (2 * k) × Fin (2 * k) ↦ p.1 < p.2 ∧ p.1.val % 2 = p.2.val % 2),
    1 / dist (q p.1) (q p.2) ^ α) -
  (∑ p ∈ Finset.univ.filter
      (fun p : Fin (2 * k) × Fin (2 * k) ↦ p.1 < p.2 ∧ p.1.val % 2 ≠ p.2.val % 2),
    1 / dist (q p.1) (q p.2) ^ α)

theorem circleEvenGonAltSum_def {k : ℕ} (α : ℝ) (c₀ : ℂ) (R : ℝ) (ϑ : Fin (2 * k) → ℝ) :
    circleEvenGonAltSum α c₀ R ϑ =
      let q : Fin (2 * k) → ℂ := fun i ↦ c₀ + R • unitCirclePoint (ϑ i)
      (∑ p ∈ Finset.univ.filter
          (fun p : Fin (2 * k) × Fin (2 * k) ↦ p.1 < p.2 ∧ p.1.val % 2 = p.2.val % 2),
        1 / dist (q p.1) (q p.2) ^ α) -
      (∑ p ∈ Finset.univ.filter
          (fun p : Fin (2 * k) × Fin (2 * k) ↦ p.1 < p.2 ∧ p.1.val % 2 ≠ p.2.val % 2),
        1 / dist (q p.1) (q p.2) ^ α) := by rfl

/-- Scaling identity relating `circleEvenGonAltSum` on a circle of radius $R > 0$ to
`cyclicEvenGonAltSum` on the unit circle. -/
theorem circleEvenGonAltSum_eq_mul_cyclicEvenGonAltSum {k : ℕ} (α : ℝ) (c₀ : ℂ) {R : ℝ}
    (hR : 0 < R) (ϑ : Fin (2 * k) → ℝ) :
    circleEvenGonAltSum α c₀ R ϑ = R ^ (-α) * cyclicEvenGonAltSum α ϑ := by
  rw [circleEvenGonAltSum_def, cyclicEvenGonAltSum_def]
  dsimp only
  have hterm : ∀ i j : Fin (2 * k),
      1 / dist (c₀ + R • unitCirclePoint (ϑ i)) (c₀ + R • unitCirclePoint (ϑ j)) ^ α =
        R ^ (-α) * (1 / chordDist (ϑ i) (ϑ j) ^ α) := fun i j ↦ by
    rw [dist_circlePoint_eq_mul_chordDist c₀ hR.le, Real.mul_rpow hR.le (chordDist_nonneg _ _),
      Real.rpow_neg hR.le]
    ring
  simp_rw [hterm, ← Finset.mul_sum, mul_sub]

private lemma neg_one_pow_mod_two (m : ℕ) :
    (-1 : ℝ) ^ m = if m % 2 = 0 then 1 else -1 := by
  rcases Nat.mod_two_eq_zero_or_one m with h0 | h1
  · rw [ite_eq_left h0, ← Nat.div_add_mod m 2, h0, add_zero, pow_mul]; norm_num
  · rw [ite_eq_right (by omega), ← Nat.div_add_mod m 2, h1, pow_add, pow_mul]; norm_num

/-- Single-sum representation of `cyclicEvenGonAltSum` with parity signs
$(-1)^{p_1} (-1)^{p_2}$. -/
theorem cyclicEvenGonAltSum_eq_signed_sum {k : ℕ} (α : ℝ) (ϑ : Fin (2 * k) → ℝ) :
    cyclicEvenGonAltSum α ϑ =
      ∑ p ∈ Finset.univ.filter (fun p : Fin (2 * k) × Fin (2 * k) ↦ p.1 < p.2),
        ((-1 : ℝ) ^ p.1.val * (-1 : ℝ) ^ p.2.val) / chordDist (ϑ p.1) (ϑ p.2) ^ α := by
  let S := Finset.univ.filter (fun p : Fin (2 * k) × Fin (2 * k) ↦ p.1 < p.2)
  rw [ ← Finset.sum_filter_add_sum_filter_not S (fun p ↦ p.1.val % 2 = p.2.val % 2)]
  rw [cyclicEvenGonAltSum_def, Finset.filter_filter, Finset.filter_filter, sub_eq_add_neg,
    ← Finset.sum_neg_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun p hp ↦ ?_
    have heq := (Finset.mem_filter.mp hp).2.2
    rw [← pow_add, neg_one_pow_mod_two, ite_eq_left (by omega)]
  · refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hne := (Finset.mem_filter.mp hp).2.2
    have hm1 := Nat.mod_lt p.1.val (by decide : 0 < 2)
    have hm2 := Nat.mod_lt p.2.val (by decide : 0 < 2)
    rw [← pow_add, neg_one_pow_mod_two, ite_eq_right (by omega)]; ring

/-- Evaluation of `cyclicEvenGonAltSum` for $k = 1$ (two vertices). -/
theorem cyclicEvenGonAltSum_one (α : ℝ) (ϑ : Fin (2 * 1) → ℝ) :
    cyclicEvenGonAltSum α ϑ = -(1 / chordDist (ϑ 0) (ϑ 1) ^ α) := by
  rw [cyclicEvenGonAltSum_eq_signed_sum]
  have hset : Finset.univ.filter (fun p : Fin (2 * 1) × Fin (2 * 1) ↦ p.1 < p.2) = {(0, 1)} := by
    decide
  rw [hset, Finset.sum_singleton]
  norm_num; ring

/-- General inductive decomposition of `cyclicEvenGonAltSum` peeling off the first two vertices
$\vartheta_0, \vartheta_1$ and $k$ cyclic quadrilateral cross-terms. -/
theorem cyclicEvenGonAltSum_succ_decomp {k : ℕ} (α : ℝ) (ϑ : Fin (2 * (k + 1)) → ℝ) :
    cyclicEvenGonAltSum α ϑ =
      cyclicEvenGonAltSum α (fun i : Fin (2 * k) ↦ ϑ ⟨i.val + 2, by omega⟩) +
        (∑ t : Fin k, cyclicQuadCrossTerm α
          ![ϑ ⟨0, by omega⟩, ϑ ⟨1, by omega⟩,
            ϑ ⟨2 * t.val + 2, by omega⟩, ϑ ⟨2 * t.val + 3, by omega⟩]) -
        1 / chordDist (ϑ ⟨0, by omega⟩) (ϑ ⟨1, by omega⟩) ^ α := by
  let g : Fin (2 * (k + 1)) × Fin (2 * (k + 1)) → ℝ := fun p ↦
    ((-1 : ℝ) ^ p.1.val * (-1 : ℝ) ^ p.2.val) / chordDist (ϑ p.1) (ϑ p.2) ^ α
  let S := Finset.univ.filter (fun p : Fin (2 * (k + 1)) × Fin (2 * (k + 1)) ↦ p.1 < p.2)
  let S_tail := Finset.univ.filter
    (fun p : Fin (2 * (k + 1)) × Fin (2 * (k + 1)) ↦ p.1 < p.2 ∧ 2 ≤ p.1.val)
  let S_cross := Finset.univ.filter
    (fun p : Fin (2 * (k + 1)) × Fin (2 * (k + 1)) ↦ p.1 < p.2 ∧ p.1.val < 2 ∧ 2 ≤ p.2.val)
  let S_pair := Finset.univ.filter
    (fun p : Fin (2 * (k + 1)) × Fin (2 * (k + 1)) ↦ p.1 < p.2 ∧ p.1.val < 2 ∧ p.2.val < 2)
  have hdisj1 : Disjoint S_tail S_cross :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
  have hdisj2 : Disjoint (S_tail ∪ S_cross) S_pair := by
    rw [Finset.disjoint_union_left]
    refine ⟨Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega,
      Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega⟩
  have hunion : S = (S_tail ∪ S_cross) ∪ S_pair := by
    ext p
    simp only [S, S_tail, S_cross, S_pair, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, Fin.lt_def]
    omega
  rw [cyclicEvenGonAltSum_eq_signed_sum α ϑ]
  change (∑ p ∈ S, g p) = _
  rw [hunion, Finset.sum_union hdisj2, Finset.sum_union hdisj1]
  have htail : (∑ p ∈ S_tail, g p) =
      cyclicEvenGonAltSum α (fun i : Fin (2 * k) ↦ ϑ ⟨i.val + 2, by omega⟩) := by
    rw [cyclicEvenGonAltSum_eq_signed_sum]
    symm
    refine Finset.sum_bij (fun q _ ↦ (⟨q.1.val + 2, by omega⟩, ⟨q.2.val + 2, by omega⟩))
      (fun q hq ↦ by
        have hlt := (Finset.mem_filter.mp hq).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.mk_lt_mk.mpr (by omega), by simp⟩)
      (fun q₁ _ q₂ _ h ↦ by
        injection h with h1 h2
        have v1 := congrArg Fin.val h1; have v2 := congrArg Fin.val h2
        ext <;> dsimp at v1 v2 ⊢ <;> omega)
      (fun p hp ↦ by
        obtain ⟨_, hlt, hge⟩ := Finset.mem_filter.mp hp
        have hp2 : 2 ≤ p.2.val := by have := Fin.lt_def.mp hlt; omega
        refine ⟨(⟨p.1.val - 2, by omega⟩, ⟨p.2.val - 2, by omega⟩),
          Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, Fin.mk_lt_mk.mpr (by have := Fin.lt_def.mp hlt; omega)⟩,
          Prod.ext (Fin.ext (by simp; omega)) (Fin.ext (by simp; omega))⟩)
      fun q _ ↦ by
        dsimp [g]
        have hp1 : (-1 : ℝ) ^ (q.1.val + 2) = (-1 : ℝ) ^ q.1.val := by rw [pow_add]; norm_num
        have hp2 : (-1 : ℝ) ^ (q.2.val + 2) = (-1 : ℝ) ^ q.2.val := by rw [pow_add]; norm_num
        rw [hp1, hp2]
  have hpair : (∑ p ∈ S_pair, g p) = -(1 / chordDist (ϑ ⟨0, by omega⟩) (ϑ ⟨1, by omega⟩) ^ α) := by
    have hset : S_pair = {(⟨0, by omega⟩, ⟨1, by omega⟩)} := by
      ext ⟨a, b⟩
      simp only [S_pair, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Prod.mk.injEq, Fin.lt_def, Fin.ext_iff]
      omega
    rw [hset, Finset.sum_singleton]
    simp only [g]; norm_num; ring
  have hcross : (∑ p ∈ S_cross, g p) =
      ∑ t : Fin k, cyclicQuadCrossTerm α
        ![ϑ ⟨0, by omega⟩, ϑ ⟨1, by omega⟩,
          ϑ ⟨2 * t.val + 2, by omega⟩, ϑ ⟨2 * t.val + 3, by omega⟩] := by
    have hbij : (∑ p ∈ S_cross, g p) =
        ∑ x : Fin 2 × Fin k × Fin 2,
          g (⟨x.1.val, by omega⟩, ⟨2 * x.2.1.val + 2 + x.2.2.val, by omega⟩) := by
      symm
      refine Finset.sum_bij
        (fun x _ ↦ (⟨x.1.val, by omega⟩, ⟨2 * x.2.1.val + 2 + x.2.2.val, by omega⟩))
        (fun x _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.mk_lt_mk.mpr (by omega),
          by simp [x.1.isLt], by dsimp; omega⟩)
        (fun x₁ _ x₂ _ h ↦ by
          injection h with h1 h2
          have v1 := congrArg Fin.val h1; have v2 := congrArg Fin.val h2
          dsimp at v1 v2
          have := x₁.2.2.isLt; have := x₂.2.2.isLt
          ext <;> omega)
        (fun p hp ↦ by
          obtain ⟨_, _, hp1, hp2⟩ := Finset.mem_filter.mp hp
          refine ⟨(⟨p.1.val, hp1⟩, ⟨(p.2.val - 2) / 2, by omega⟩, ⟨(p.2.val - 2) % 2, by omega⟩),
            Finset.mem_univ _,
            Prod.ext (Fin.ext rfl) (Fin.ext (by simp; omega))⟩)
        fun _ _ ↦ rfl
    rw [hbij, ← Finset.univ_product_univ, Finset.sum_product, Finset.sum_comm]
    simp_rw [← Finset.univ_product_univ, Finset.sum_product]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, cyclicQuadCrossTerm_def]
    simp only [g, Fin.val_zero, Fin.val_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    have heven : (-1 : ℝ) ^ (2 * t.val + 2 + 0) = 1 := by
      rw [show 2 * t.val + 2 + 0 = 2 * (t.val + 1) by ring, pow_mul]; norm_num
    have hodd : (-1 : ℝ) ^ (2 * t.val + 2 + 1) = -1 := by
      rw [show 2 * t.val + 2 + 1 = 2 * (t.val + 1) + 1 by ring, pow_add, pow_mul]; norm_num
    have h20 : (⟨2 * t.val + 2 + 0, by omega⟩ : Fin (2 * (k + 1))) = ⟨2 * t.val + 2, by omega⟩ :=
      Fin.ext (by simp)
    have h21 : (⟨2 * t.val + 2 + 1, by omega⟩ : Fin (2 * (k + 1))) = ⟨2 * t.val + 3, by omega⟩ :=
      Fin.ext (by simp)
    rw [h20, h21, heven, hodd]
    norm_num; ring
  rw [htail, hcross, hpair]; ring

/-- Explicit two-diagonals-minus-four-sides expansion of `cyclicEvenGonAltSum` for $k = 2$. -/
theorem cyclicEvenGonAltSum_two (α : ℝ) (ϑ : Fin (2 * 2) → ℝ) :
    cyclicEvenGonAltSum α ϑ =
      1 / chordDist (ϑ 0) (ϑ 2) ^ α + 1 / chordDist (ϑ 1) (ϑ 3) ^ α -
        (1 / chordDist (ϑ 0) (ϑ 1) ^ α + 1 / chordDist (ϑ 0) (ϑ 3) ^ α +
          1 / chordDist (ϑ 1) (ϑ 2) ^ α + 1 / chordDist (ϑ 2) (ϑ 3) ^ α) := by
  rw [cyclicEvenGonAltSum_succ_decomp (k := 1) α ϑ, cyclicEvenGonAltSum_one, Fin.sum_univ_one,
    cyclicQuadCrossTerm_def]
  simp only [Fin.val_zero, mul_zero, zero_add, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  have h0 : (⟨0, by omega⟩ : Fin (2 * 2)) = 0 := rfl
  have h1 : (⟨1, by omega⟩ : Fin (2 * 2)) = 1 := rfl
  have h2 : (⟨2, by omega⟩ : Fin (2 * 2)) = 2 := rfl
  have h3 : (⟨3, by omega⟩ : Fin (2 * 2)) = 3 := rfl
  have h3' : (⟨(1 : Fin (2 * 1)).val + 2, by omega⟩ : Fin (2 * 2)) = 3 := rfl
  rw [h0, h1, h2, h3, h3']; ring

/-- Decomposition $R(G\{1,2,3,4,5,6\}) = R(G\{3,4,5,6\}) + S(G\{1,2,3,4\}) + S(G\{1,2,5,6\}) -
r_{12}^{-\alpha}$ for a cyclic hexagon ($k = 3$). -/
theorem cyclicEvenGonAltSum_three_decomp (α : ℝ) (ϑ : Fin (2 * 3) → ℝ) :
    cyclicEvenGonAltSum α ϑ =
      cyclicEvenGonAltSum α (fun i : Fin (2 * 2) ↦ ϑ ⟨i.val + 2, by omega⟩) +
        cyclicQuadCrossTerm α ![ϑ 0, ϑ 1, ϑ 2, ϑ 3] +
        cyclicQuadCrossTerm α ![ϑ 0, ϑ 1, ϑ 4, ϑ 5] -
        1 / chordDist (ϑ 0) (ϑ 1) ^ α := by
  rw [cyclicEvenGonAltSum_succ_decomp (k := 2) α ϑ, Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one]
  have h0 : (⟨0, by omega⟩ : Fin (2 * 3)) = 0 := rfl
  have h1 : (⟨1, by omega⟩ : Fin (2 * 3)) = 1 := rfl
  have h2 : (⟨2 * 0 + 2, by omega⟩ : Fin (2 * 3)) = 2 := rfl
  have h3 : (⟨2 * 0 + 3, by omega⟩ : Fin (2 * 3)) = 3 := rfl
  have h4 : (⟨2 * 1 + 2, by omega⟩ : Fin (2 * 3)) = 4 := rfl
  have h5 : (⟨2 * 1 + 3, by omega⟩ : Fin (2 * 3)) = 5 := rfl
  rw [h0, h1, h2, h3, h4, h5, add_assoc]

/-- Explicit $6$-minus-$9$ expansion of `cyclicEvenGonAltSum` for a cyclic hexagon ($k = 3$). -/
theorem cyclicEvenGonAltSum_three (α : ℝ) (ϑ : Fin (2 * 3) → ℝ) :
    cyclicEvenGonAltSum α ϑ =
      1 / chordDist (ϑ 0) (ϑ 2) ^ α + 1 / chordDist (ϑ 0) (ϑ 4) ^ α +
        1 / chordDist (ϑ 1) (ϑ 3) ^ α + 1 / chordDist (ϑ 1) (ϑ 5) ^ α +
        1 / chordDist (ϑ 2) (ϑ 4) ^ α + 1 / chordDist (ϑ 3) (ϑ 5) ^ α -
      (1 / chordDist (ϑ 0) (ϑ 1) ^ α + 1 / chordDist (ϑ 0) (ϑ 3) ^ α +
        1 / chordDist (ϑ 0) (ϑ 5) ^ α + 1 / chordDist (ϑ 1) (ϑ 2) ^ α +
        1 / chordDist (ϑ 1) (ϑ 4) ^ α + 1 / chordDist (ϑ 2) (ϑ 3) ^ α +
        1 / chordDist (ϑ 2) (ϑ 5) ^ α + 1 / chordDist (ϑ 3) (ϑ 4) ^ α +
        1 / chordDist (ϑ 4) (ϑ 5) ^ α) := by
  rw [cyclicEvenGonAltSum_three_decomp, cyclicEvenGonAltSum_two, cyclicQuadCrossTerm_def,
    cyclicQuadCrossTerm_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have h2 : (⟨(0 : Fin 4).val + 2, by omega⟩ : Fin (2 * 3)) = 2 := rfl
  have h3 : (⟨(1 : Fin 4).val + 2, by omega⟩ : Fin (2 * 3)) = 3 := rfl
  have h4 : (⟨(2 : Fin 4).val + 2, by omega⟩ : Fin (2 * 3)) = 4 := rfl
  have h5 : (⟨(3 : Fin 4).val + 2, by omega⟩ : Fin (2 * 3)) = 5 := rfl
  rw [h2, h3, h4, h5]; ring

/-- General cyclic $2k$-gon negativity: for $k \ge 1$, $\alpha > 0$, and strictly increasing angles
$\vartheta : \mathrm{Fin}(2k) \to \mathbb{R}$ with $\vartheta_{2k - 1} - \vartheta_0 < 2\pi$,
`cyclicEvenGonAltSum α ϑ < 0`. -/
theorem cyclicEvenGonAltSum_neg {k : ℕ} (hk : 1 ≤ k) {α : ℝ} (hα : 0 < α)
    {ϑ : Fin (2 * k) → ℝ} (hmono : StrictMono ϑ)
    (hspan : ϑ ⟨2 * k - 1, by omega⟩ - ϑ ⟨0, by omega⟩ < 2 * Real.pi) :
    cyclicEvenGonAltSum α ϑ < 0 := by
  revert ϑ
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction m with
  | zero =>
    intro ϑ hmono hspan
    have h0 : (⟨0, by omega⟩ : Fin (2 * 1)) = 0 := rfl
    have h1 : (⟨2 * 1 - 1, by omega⟩ : Fin (2 * 1)) = 1 := rfl
    rw [h0, h1] at hspan
    have h01 : ϑ 0 < ϑ 1 := hmono (by decide)
    have hd : 0 < chordDist (ϑ 0) (ϑ 1) := chordDist_pos_of_sub_mem_Ioo
      ⟨abs_pos.mpr (sub_ne_zero.mpr h01.ne), abs_lt.mpr ⟨by linarith, by linarith⟩⟩
    rw [cyclicEvenGonAltSum_one]
    exact neg_neg_of_pos (div_pos one_pos (Real.rpow_pos_of_pos hd α))
  | succ m ih =>
    intro ϑ hmono hspan
    rw [cyclicEvenGonAltSum_succ_decomp α ϑ]
    let ϑ_tail : Fin (2 * (m + 1)) → ℝ := fun i ↦ ϑ ⟨i.val + 2, by omega⟩
    have hmono_tail : StrictMono ϑ_tail := fun i j hij ↦
      hmono (Fin.mk_lt_mk.mpr (by have := Fin.lt_def.mp hij; omega))
    have hspan_tail : ϑ_tail ⟨2 * (m + 1) - 1, by omega⟩ - ϑ_tail ⟨0, by omega⟩ < 2 * Real.pi := by
      dsimp [ϑ_tail]
      have hle1 : ϑ ⟨2 * (m + 1) - 1 + 2, by omega⟩ ≤ ϑ ⟨2 * (m + 1 + 1) - 1, by omega⟩ :=
        hmono.monotone (Fin.mk_le_mk.mpr (by omega))
      have hlt0 : ϑ ⟨0, by omega⟩ < ϑ ⟨0 + 2, by omega⟩ := hmono (Fin.mk_lt_mk.mpr (by omega))
      linarith
    have htail_neg : cyclicEvenGonAltSum α ϑ_tail < 0 := ih (by omega) hmono_tail hspan_tail
    have hcross_nonpos : (∑ t : Fin (m + 1), cyclicQuadCrossTerm α
        ![ϑ ⟨0, by omega⟩, ϑ ⟨1, by omega⟩,
          ϑ ⟨2 * t.val + 2, by omega⟩, ϑ ⟨2 * t.val + 3, by omega⟩]) ≤ 0 := by
      refine Finset.sum_nonpos fun t _ ↦ (cyclicQuadCrossTerm_neg hα ?_ ?_).le
      · refine Fin.strictMono_iff_lt_succ.mpr fun i ↦ ?_
        fin_cases i
        · exact hmono (Fin.mk_lt_mk.mpr (by omega))
        · exact hmono (Fin.mk_lt_mk.mpr (by omega))
        · exact hmono (Fin.mk_lt_mk.mpr (by omega))
      · simp only [Matrix.cons_val_zero, Matrix.cons_val]
        have hle : ϑ ⟨2 * t.val + 3, by omega⟩ ≤ ϑ ⟨2 * (m + 1 + 1) - 1, by omega⟩ :=
          hmono.monotone (Fin.mk_le_mk.mpr (by omega))
        linarith
    have h01 : ϑ ⟨0, by omega⟩ < ϑ ⟨1, by omega⟩ := hmono (Fin.mk_lt_mk.mpr (by omega))
    have h1_le : ϑ ⟨1, by omega⟩ ≤ ϑ ⟨2 * (m + 1 + 1) - 1, by omega⟩ :=
      hmono.monotone (Fin.mk_le_mk.mpr (by omega))
    have hd01 : 0 < chordDist (ϑ ⟨0, by omega⟩) (ϑ ⟨1, by omega⟩) :=
      chordDist_pos_of_sub_mem_Ioo
        ⟨abs_pos.mpr (sub_ne_zero.mpr h01.ne), abs_lt.mpr ⟨by linarith, by linarith⟩⟩
    have hp01 : 0 < 1 / chordDist (ϑ ⟨0, by omega⟩) (ϑ ⟨1, by omega⟩) ^ α :=
      div_pos one_pos (Real.rpow_pos_of_pos hd01 α)
    linarith

/-- For $\alpha > 0$ and strictly increasing angles spanning strictly less than $2\pi$, the
cyclic quadrilateral sum `cyclicEvenGonAltSum α ϑ` ($k = 2$) is strictly negative. -/
theorem cyclicEvenGonAltSum_two_neg {α : ℝ} {ϑ : Fin (2 * 2) → ℝ} (hα : 0 < α)
    (hmono : StrictMono ϑ) (hspan : ϑ 3 - ϑ 0 < 2 * Real.pi) :
    cyclicEvenGonAltSum α ϑ < 0 :=
  cyclicEvenGonAltSum_neg (by decide) hα hmono hspan

/-- Cyclic hexagon negativity ($k = 3$): for $\alpha > 0$, strictly increasing angles
$\vartheta : \mathrm{Fin}\, 6 \to \mathbb{R}$, and $\vartheta_5 - \vartheta_0 < 2\pi$,
`cyclicEvenGonAltSum α ϑ < 0`. -/
theorem cyclicEvenGonAltSum_three_neg {α : ℝ} {ϑ : Fin (2 * 3) → ℝ} (hα : 0 < α)
    (hmono : StrictMono ϑ) (hspan : ϑ 5 - ϑ 0 < 2 * Real.pi) :
    cyclicEvenGonAltSum α ϑ < 0 :=
  cyclicEvenGonAltSum_neg (by decide) hα hmono hspan

/-- General radius-$R$ cyclic $2k$-gon negativity for $k \ge 1$, $\alpha > 0$, and $R > 0$. -/
theorem circleEvenGonAltSum_neg {k : ℕ} (hk : 1 ≤ k) {α R : ℝ} (hα : 0 < α) (hR : 0 < R)
    (c₀ : ℂ) {ϑ : Fin (2 * k) → ℝ} (hmono : StrictMono ϑ)
    (hspan : ϑ ⟨2 * k - 1, by omega⟩ - ϑ ⟨0, by omega⟩ < 2 * Real.pi) :
    circleEvenGonAltSum α c₀ R ϑ < 0 := by
  rw [circleEvenGonAltSum_eq_mul_cyclicEvenGonAltSum α c₀ hR ϑ]
  exact mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos hR (-α))
    (cyclicEvenGonAltSum_neg hk hα hmono hspan)

/-- Any strictly increasing $2k$-element sub-polygon ($k \ge 1$) of an angular configuration
$\theta \in \mathcal{K}_0$ satisfies `subEvenGonAltSum α θ ι < 0` for $\alpha > 0$. -/
theorem subEvenGonAltSum_neg {n k : ℕ} (hk : 1 ≤ k) {α : ℝ} (hα : 0 < α)
    {θ : Fin n → ℝ} (hθ : θ ∈ angularSimplex n)
    {ι : Fin (2 * k) → Fin n} (hι : StrictMono ι) :
    subEvenGonAltSum α θ ι < 0 := by
  rw [subEvenGonAltSum_def]
  have hmono : StrictMono (θ ∘ ι) := (strictMono_of_mem_angularSimplex hθ).comp hι
  have h0 : 0 < (θ ∘ ι) ⟨0, by omega⟩ := pos_of_mem_angularSimplex hθ _
  have hlast : (θ ∘ ι) ⟨2 * k - 1, by omega⟩ ≤ 2 * Real.pi :=
    le_two_pi_of_mem_angularSimplex hθ _
  exact cyclicEvenGonAltSum_neg hk hα hmono (by linarith)

/-! ### Alternating-support and two-entry bridges for `invDistPowQuadForm` -/

/-- When a vector $x \in \mathbb{R}^n$ takes alternating values $(-1)^p c$ along a strictly
increasing $2k$-tuple $\iota$ of indices and vanishes outside $\mathrm{range}\,\iota$, its
inverse-distance quadratic form equals $2 c^2 R(G\{\iota_0,\dots,\iota_{2k-1}\})$. -/
theorem invDistPowQuadForm_eq_two_mul_subEvenGonAltSum {n k : ℕ} (α : ℝ) (θ x : Fin n → ℝ)
    {ι : Fin (2 * k) → Fin n} (hι : StrictMono ι) {c : ℝ}
    (hx_on : ∀ p : Fin (2 * k), x (ι p) = (-1 : ℝ) ^ p.val * c)
    (hx_off : ∀ u : Fin n, u ∉ Set.range ι → x u = 0) :
    invDistPowQuadForm α θ x = 2 * c ^ 2 * subEvenGonAltSum α θ ι := by
  rw [← two_mul_coCircularPotential_eq_invDistPowQuadForm α x θ, coCircularPotential_def,
    subEvenGonAltSum_def, cyclicEvenGonAltSum_eq_signed_sum]
  let S_sub := Finset.univ.filter (fun p : Fin (2 * k) × Fin (2 * k) ↦ p.1 < p.2)
  let S_all := Finset.univ.filter (fun q : Fin n × Fin n ↦ q.1 < q.2)
  let φ : Fin (2 * k) × Fin (2 * k) → Fin n × Fin n := fun p ↦ (ι p.1, ι p.2)
  have hφ_inj : Function.Injective φ := fun p₁ p₂ h ↦ by
    injection h with h1 h2
    exact Prod.ext (hι.injective h1) (hι.injective h2)
  have hsub : S_sub.image φ ⊆ S_all := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hι (Finset.mem_filter.mp hp).2⟩
  have hzero : ∀ q ∈ S_all, q ∉ S_sub.image φ →
      x q.1 * x q.2 / chordDist (θ q.1) (θ q.2) ^ α = 0 := fun q hq hnot ↦ by
    by_cases h1 : q.1 ∈ Set.range ι
    · by_cases h2 : q.2 ∈ Set.range ι
      · obtain ⟨a, ha⟩ := h1
        obtain ⟨b, hb⟩ := h2
        have hab : a < b := hι.lt_iff_lt.mp (ha.symm ▸ hb.symm ▸ (Finset.mem_filter.mp hq).2)
        exfalso; apply hnot
        exact Finset.mem_image.mpr ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩,
          Prod.ext ha hb⟩
      · simp [hx_off q.2 h2]
    · simp [hx_off q.1 h1]
  have hpot : (∑ q ∈ S_all, x q.1 * x q.2 / chordDist (θ q.1) (θ q.2) ^ α) =
      c ^ 2 * ∑ p ∈ S_sub,
        ((-1 : ℝ) ^ p.1.val * (-1 : ℝ) ^ p.2.val) /
          chordDist ((θ ∘ ι) p.1) ((θ ∘ ι) p.2) ^ α := by
    rw [← Finset.sum_subset hsub hzero, Finset.sum_image (fun p₁ _ p₂ _ h ↦ hφ_inj h),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    dsimp [φ]
    rw [hx_on p.1, hx_on p.2]
    ring
  change 2 * (∑ q ∈ S_all, x q.1 * x q.2 / chordDist (θ q.1) (θ q.2) ^ α) = _
  rw [hpot, mul_assoc]

/-- If $x \in \mathbb{R}^n$ has nonzero alternating entries $(-1)^p c$ ($c \ne 0$) along a strictly
increasing $2k$-tuple $\iota$ ($k \ge 1$) and vanishes elsewhere, then
`invDistPowQuadForm α θ x < 0` for every $\alpha > 0$ and $\theta \in \mathcal{K}_0$. -/
theorem invDistPowQuadForm_neg_of_alternating_support {n k : ℕ} (hk : 1 ≤ k) {α : ℝ}
    (hα : 0 < α) {θ x : Fin n → ℝ} (hθ : θ ∈ angularSimplex n)
    {ι : Fin (2 * k) → Fin n} (hι : StrictMono ι) {c : ℝ} (hc : c ≠ 0)
    (hx_on : ∀ p : Fin (2 * k), x (ι p) = (-1 : ℝ) ^ p.val * c)
    (hx_off : ∀ u : Fin n, u ∉ Set.range ι → x u = 0) :
    invDistPowQuadForm α θ x < 0 := by
  rw [invDistPowQuadForm_eq_two_mul_subEvenGonAltSum α θ x hι hx_on hx_off]
  exact mul_neg_of_pos_of_neg (by positivity) (subEvenGonAltSum_neg hk hα hθ hι)

private lemma two_opposite_support_spec {n : ℕ} {x : Fin n → ℝ} {i j : Fin n} (hij : i ≠ j)
    {c : ℝ} (hxi : x i = c) (hxj : x j = -c) (hx_off : ∀ u : Fin n, u ≠ i → u ≠ j → x u = 0) :
    let ι : Fin (2 * 1) → Fin n := ![min i j, max i j]
    let c' : ℝ := if i < j then c else -c
    StrictMono ι ∧ (∀ p : Fin (2 * 1), x (ι p) = (-1 : ℝ) ^ p.val * c') ∧
      (∀ u : Fin n, u ∉ Set.range ι → x u = 0) := by
  refine ⟨fun a b hab ↦ ?_, fun p ↦ ?_, fun u hu ↦ ?_⟩
  · fin_cases a <;> fin_cases b <;> simp [hij.symm] at hab ⊢
  · rcases lt_or_gt_of_ne hij with hlt | hgt
    · fin_cases p <;> simp [hlt, min_eq_left hlt.le, max_eq_right hlt.le, hxi, hxj]
    · have hnot : ¬ i < j := hgt.not_gt
      fin_cases p <;> simp [hnot, min_eq_right hgt.le, max_eq_left hgt.le, hxi, hxj]
  · refine hx_off u (fun h ↦ hu ?_) (fun h ↦ hu ?_)
    · subst h
      rcases le_total u j with hle | hge
      · exact ⟨0, by simp [min_eq_left hle]⟩
      · exact ⟨1, by simp [max_eq_left hge]⟩
    · subst h
      rcases le_total i u with hle | hge
      · exact ⟨1, by simp [max_eq_right hle]⟩
      · exact ⟨0, by simp [min_eq_right hge]⟩

/-- Exact evaluation of `invDistPowQuadForm` on a vector supported on two distinct indices $i \ne j$
with opposite values $x_i = c$ and $x_j = -c$. -/
theorem invDistPowQuadForm_eq_of_two_opposite {n : ℕ} (α : ℝ) (θ x : Fin n → ℝ)
    {i j : Fin n} (hij : i ≠ j) {c : ℝ} (hxi : x i = c) (hxj : x j = -c)
    (hx_off : ∀ u : Fin n, u ≠ i → u ≠ j → x u = 0) :
    invDistPowQuadForm α θ x = -(2 * c ^ 2 / chordDist (θ i) (θ j) ^ α) := by
  obtain ⟨hι, hx_on, hx_range⟩ := two_opposite_support_spec hij hxi hxj hx_off
  have hc_sq : (if i < j then c else -c) ^ 2 = c ^ 2 := by split_ifs <;> ring
  have hd_eq : chordDist (θ (min i j)) (θ (max i j)) = chordDist (θ i) (θ j) := by
    rcases le_total i j with hle | hge
    · rw [min_eq_left hle, max_eq_right hle]
    · rw [min_eq_right hge, max_eq_left hge, chordDist_comm]
  rw [invDistPowQuadForm_eq_two_mul_subEvenGonAltSum α θ x hι hx_on hx_range,
    subEvenGonAltSum_def, cyclicEvenGonAltSum_one]
  simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hc_sq, hd_eq]
  ring

/-- Any vector supported on two distinct indices $i \ne j$ with nonzero opposite entries $x_i = c$
and $x_j = -c$ ($c \ne 0$) satisfies `invDistPowQuadForm α θ x < 0` for $\alpha > 0$ and
$\theta \in \mathcal{K}_0$. -/
theorem invDistPowQuadForm_neg_of_two_opposite {n : ℕ} {α : ℝ} (hα : 0 < α)
    {θ x : Fin n → ℝ} (hθ : θ ∈ angularSimplex n) {i j : Fin n} (hij : i ≠ j)
    {c : ℝ} (hc : c ≠ 0) (hxi : x i = c) (hxj : x j = -c)
    (hx_off : ∀ u : Fin n, u ≠ i → u ≠ j → x u = 0) :
    invDistPowQuadForm α θ x < 0 := by
  obtain ⟨hι, hx_on, hx_range⟩ := two_opposite_support_spec hij hxi hxj hx_off
  have hc' : (if i < j then c else -c) ≠ 0 := by split_ifs <;> simp [hc]
  exact invDistPowQuadForm_neg_of_alternating_support (by decide) hα hθ hι hc' hx_on hx_range

end Papers.arxiv_2310_20313
