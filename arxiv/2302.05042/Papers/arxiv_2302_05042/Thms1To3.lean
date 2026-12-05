module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Senping Luo, Juncheng Wei, "On lattice
   hexagonal crystallization for non-monotone potentials", arXiv:2302.05042,
   https://arxiv.org/abs/2302.05042, DOI: https://doi.org/10.1063/5.0200485. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_05042.Defs
public import Papers.arxiv_2302_05042.HorizontalExpansions
public import Papers.arxiv_2302_05042.HorizontalMonotonicity
public import Papers.arxiv_2302_05042.VerticalLineRa

import PaperLib.NumberTheory.ModularForms.JacobiTheta.LatticeThetaMinimal
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Main Crystallization Theorems (Theorems 30a, 30, 1, 2, 3, and Corollary 2)

This module proves the global hexagonal crystallization and non-crystallization theorems of
`arXiv:2302.05042` under standard Lean axioms by combining the horizontal monotonicity reduction on
$\mathcal{D}_{\mathcal{G}}$ (`HorizontalMonotonicity`) and the vertical-ray monotonicity on
$\Gamma$ (`VerticalLineRa`):

- `thm30a`, `thm30a_strict`, `thm30a_sInf`: global hexagonal optimality of
  $\mathcal{W}_{1/(2\pi)}(\alpha; \cdot)$ for $\alpha \ge 1$.
- `lemma1_comp`, `lemma1_comp_strict`: comparison principle lowering the parameter $b \le b_0$ via
  Montgomery's minimal theta theorem.
- `thm30_le`, `thm30_strict`, `thm30_tendsto_atBot`, `thm30_gt_not_bddBelow`, `thm30_gt_no_min`:
  full phase dichotomy for $\mathcal{W}_b(\alpha; \cdot)$ across $b \le 1/(2\pi)$ versus
  $b > 1/(2\pi)$.
- `thm1`, `thm1_strict`, `thm1_gt_not_bddBelow`, `thm1_no_min`, `thm2_coro`, `thm2_coro_strict`:
  unit-covolume $2$-dimensional Euclidean lattice crystallization and non-existence of ground
  states for polynomial-Gaussian potentials $r \mapsto (r - b/\alpha) e^{-\pi \alpha r}$ and
  $r \mapsto r e^{-\pi \alpha r}$.
- `latticeTheta_sub_sqrt_mul_latticeTheta_eq_integral`, `thm3_upper`, `thm3_upper_strict`,
  `thm3_tendsto_atBot`, `thm3_gt_not_bddBelow`, `thm3_lattice`, `thm3_lattice_strict`:
  Gaussian-difference crystallization and unboundedness below for
  $r \mapsto e^{-\pi \alpha r} - b e^{-\pi a \alpha r}$ ($\alpha \ge 1$, $a > 1$).
- `coro2_upper`, `coro2_strict`, `coro2_gt_not_bddBelow`: dual small-$\alpha$, small-$a$
  Gaussian-difference regime obtained via modular theta inversion.

## Source correspondence

- `Lattice-Hex-2023-02-09.tex` (`arXiv:2302.05042v1`):
  - `\label{Th30a}` (`thm30a`, `thm30a_strict`, `thm30a_sInf`)
  - `\label{Lemma1}` (`lemma1_comp`, `lemma1_comp_strict`)
  - `\label{Th30}` (`thm30_le`, `thm30_strict`, `thm30_tendsto_atBot`, `thm30_gt_not_bddBelow`,
    `thm30_gt_no_min`)
  - `\label{Th1}` (`thm1`, `thm1_strict`, `thm1_gt_not_bddBelow`, `thm1_no_min`)
  - `\label{Th2}` (`thm2_coro`, `thm2_coro_strict`)
  - `\label{Th3}` (`latticeTheta_sub_sqrt_mul_latticeTheta_eq_integral`, `thm3_upper`,
    `thm3_upper_strict`, `thm3_tendsto_atBot`, `thm3_gt_not_bddBelow`, `thm3_lattice`,
    `thm3_lattice_strict`)
  - `\label{Coro2}` (`coro2_upper`, `coro2_strict`, `coro2_gt_not_bddBelow`).
-/

public section

noncomputable section

namespace Papers.arxiv_2302_05042

open Complex Filter Set Topology
open scoped MatrixGroups Real UpperHalfPlane

/-! ### 1. Borderline Global Minimality (Theorem 30a) and Parameter Comparison (Lemma 1) -/

/-- Global minimality of the hexagonal point for the borderline reduced functional
$\mathcal{W}_{1/(2\pi)}(\alpha; \cdot)$ ($\alpha \ge 1$). -/
theorem thm30a {α : ℝ} (hα : 1 ≤ α) (z : ℍ) :
    W (1 / (2 * Real.pi)) α UpperHalfPlane.hexagonalPoint ≤ W (1 / (2 * Real.pi)) α z := by
  obtain ⟨w, hw, hwz⟩ := thm31_pointwise hα z
  exact (thm41 hα hw).trans hwz

/-- Strict global minimality at the hexagonal point for $\mathcal{W}_{1/(2\pi)}(\alpha; \cdot)$
($\alpha > 1$) outside the $\mathcal{G}$-orbit of `UpperHalfPlane.hexagonalPoint`. -/
theorem thm30a_strict {α : ℝ} (hα : 1 < α) {z : ℍ}
    (hz : ¬ ∃ g : SL(2, ℤ),
      g • z = UpperHalfPlane.hexagonalPoint ∨
        g • (UpperHalfPlane.J • z) = UpperHalfPlane.hexagonalPoint) :
    W (1 / (2 * Real.pi)) α UpperHalfPlane.hexagonalPoint < W (1 / (2 * Real.pi)) α z := by
  have hα_pos : 0 < α := zero_lt_one.trans hα
  by_cases hline : ∃ g ∈ groupG, g • z ∈ verticalLine
  · obtain ⟨g, hg, hw⟩ := hline
    have hne : g • z ≠ UpperHalfPlane.hexagonalPoint := by
      intro heq
      apply hz
      rcases (mem_groupG_iff g).mp hg with ⟨γ, rfl⟩ | ⟨γ, rfl⟩
      · exact ⟨γ, Or.inl (by simpa only [ModularGroup.sl_moeb] using heq)⟩
      · refine ⟨γ, Or.inr ?_⟩
        simpa only [mul_smul, ModularGroup.sl_moeb] using heq
    have hlt := thm41_strict hα hw hne
    rwa [W_groupG_smul hα_pos (1 / (2 * Real.pi)) hg z] at hlt
  · push Not at hline
    obtain ⟨w, hw, hlt⟩ := thm31_pointwise_strict hα hline
    exact (thm41 hα.le hw).trans_lt hlt

/-- Exact infimum characterization of $\mathcal{W}_{1/(2\pi)}(\alpha; \cdot)$ on $\mathbb{H}$
for every $\alpha \ge 1$. -/
theorem thm30a_sInf {α : ℝ} (hα : 1 ≤ α) :
    sInf (W (1 / (2 * Real.pi)) α '' Set.univ) =
      W (1 / (2 * Real.pi)) α UpperHalfPlane.hexagonalPoint := by
  apply le_antisymm
  · exact csInf_le (bddBelow_W_borderline_univ hα) (Set.mem_image_of_mem _ (Set.mem_univ _))
  · refine le_csInf (Set.image_nonempty.mpr Set.univ_nonempty) ?_
    rintro _ ⟨z, -, rfl⟩
    exact thm30a hα z

/-- Parameter comparison lemma (`Lemma1`): if $z_0$ minimizes $\mathcal{W}_{b_0}(\alpha; \cdot)$
over $\mathbb{H}$ ($\alpha > 0$) and $b \le b_0$, then $z_0$ also minimizes
$\mathcal{W}_b(\alpha; \cdot)$. -/
theorem lemma1_comp {α : ℝ} (hα : 0 < α) {b b₀ : ℝ} (hb : b ≤ b₀)
    (hmin : ∀ z : ℍ, W b₀ α UpperHalfPlane.hexagonalPoint ≤ W b₀ α z) (z : ℍ) :
    W b α UpperHalfPlane.hexagonalPoint ≤ W b α z := by
  rw [W_eq_add_latticeTheta hα b b₀ UpperHalfPlane.hexagonalPoint, W_eq_add_latticeTheta hα b b₀ z]
  have hW := hmin z
  have hθ := Real.latticeTheta_hexagonalPoint_le hα z
  have hc : 0 ≤ (b₀ - b) / α := div_nonneg (sub_nonneg.mpr hb) hα.le
  nlinarith

/-- Strict parameter comparison lemma: if $z_0$ minimizes $\mathcal{W}_{b_0}(\alpha; \cdot)$
($\alpha > 0$) and $b < b_0$, then strict inequality holds outside the $\mathcal{G}$-orbit of
$z_0$. -/
theorem lemma1_comp_strict {α : ℝ} (hα : 0 < α) {b b₀ : ℝ} (hb : b < b₀)
    (hmin : ∀ z : ℍ, W b₀ α UpperHalfPlane.hexagonalPoint ≤ W b₀ α z) {z : ℍ}
    (hz : ¬ ∃ g : SL(2, ℤ),
      g • z = UpperHalfPlane.hexagonalPoint ∨
        g • (UpperHalfPlane.J • z) = UpperHalfPlane.hexagonalPoint) :
    W b α UpperHalfPlane.hexagonalPoint < W b α z := by
  rw [W_eq_add_latticeTheta hα b b₀ UpperHalfPlane.hexagonalPoint, W_eq_add_latticeTheta hα b b₀ z]
  have hW := hmin z
  have hθ := Real.latticeTheta_hexagonalPoint_lt_of_not_orbit hα hz
  have hc : 0 < (b₀ - b) / α := div_pos (sub_pos.mpr hb) hα
  exact add_lt_add_of_le_of_lt hW (mul_lt_mul_of_pos_left hθ hc)

/-! ### 2. Full Phase Dichotomy for $\mathcal{W}_b(\alpha; z)$ (Theorem 30) -/

/-- Global minimality of `UpperHalfPlane.hexagonalPoint` for $\mathcal{W}_b(\alpha; \cdot)$ in
the regime $\alpha \ge 1$ and $b \le 1/(2\pi)$. -/
theorem thm30_le {α b : ℝ} (hα : 1 ≤ α) (hb : b ≤ 1 / (2 * Real.pi)) (z : ℍ) :
    W b α UpperHalfPlane.hexagonalPoint ≤ W b α z :=
  lemma1_comp (zero_lt_one.trans_le hα) hb (thm30a hα) z

/-- Strict global minimality of `UpperHalfPlane.hexagonalPoint` for
$\mathcal{W}_b(\alpha; \cdot)$ when $\alpha \ge 1$, $b \le 1/(2\pi)$, and $(\alpha, b) \neq
(1, 1/(2\pi))$, outside the $\mathcal{G}$-orbit of `UpperHalfPlane.hexagonalPoint`. -/
theorem thm30_strict {α b : ℝ} (hα : 1 ≤ α) (hb : b ≤ 1 / (2 * Real.pi))
    (hstrict : 1 < α ∨ b < 1 / (2 * Real.pi)) {z : ℍ}
    (hz : ¬ ∃ g : SL(2, ℤ),
      g • z = UpperHalfPlane.hexagonalPoint ∨
        g • (UpperHalfPlane.J • z) = UpperHalfPlane.hexagonalPoint) :
    W b α UpperHalfPlane.hexagonalPoint < W b α z := by
  have hα_pos : 0 < α := zero_lt_one.trans_le hα
  rcases hstrict with hα1 | hb1
  · rw [W_eq_add_latticeTheta hα_pos b (1 / (2 * Real.pi)) UpperHalfPlane.hexagonalPoint,
      W_eq_add_latticeTheta hα_pos b (1 / (2 * Real.pi)) z]
    have hW := thm30a_strict hα1 hz
    have hθ := Real.latticeTheta_hexagonalPoint_le hα_pos z
    have hc : 0 ≤ (1 / (2 * Real.pi) - b) / α := div_nonneg (sub_nonneg.mpr hb) hα_pos.le
    exact add_lt_add_of_lt_of_le hW (mul_le_mul_of_nonneg_left hθ hc)
  · exact lemma1_comp_strict hα_pos hb1 (thm30a hα) hz

private lemma ofComplex_mul_I_re {y : ℝ} (hy : 0 < y) :
    (UpperHalfPlane.ofComplex ((y : ℂ) * Complex.I)).re = 0 := by
  have him : 0 < ((y : ℂ) * Complex.I).im := by simpa using hy
  simp [UpperHalfPlane.ofComplex_apply_of_im_pos him]

private lemma ofComplex_mul_I_im {y : ℝ} (hy : 0 < y) :
    (UpperHalfPlane.ofComplex ((y : ℂ) * Complex.I)).im = y := by
  have him : 0 < ((y : ℂ) * Complex.I).im := by simpa using hy
  simp [UpperHalfPlane.ofComplex_apply_of_im_pos him]

private lemma jacobiTheta₂Cos_zero_ge_one {X : ℝ} (hX : 0 < X) :
    1 ≤ Real.jacobiTheta₂Cos X 0 := by
  rw [Real.jacobiTheta₂Cos_eq_one_add_two_mul_tsum hX]
  have hnonneg : 0 ≤ ∑' n : ℕ, Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * X) *
      Real.cos (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * 0) :=
    tsum_nonneg fun n ↦ by
      simp only [mul_zero, Real.cos_zero, mul_one]
      exact (Real.exp_pos _).le
  linarith

private lemma jacobiTheta₂Cos_zero_le_at_one {X : ℝ} (hX : 1 ≤ X) :
    Real.jacobiTheta₂Cos X 0 ≤ Real.jacobiTheta₂Cos 1 0 := by
  have hX0 : 0 < X := zero_lt_one.trans_le hX
  rw [Real.jacobiTheta₂Cos_eq_one_add_two_mul_tsum hX0,
    Real.jacobiTheta₂Cos_eq_one_add_two_mul_tsum zero_lt_one]
  gcongr 1 + 2 * ?_
  have hsumX : Summable fun n : ℕ ↦
      Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * X) *
        Real.cos (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * 0) := by
    simpa only [mul_zero, Real.cos_zero, mul_one] using Real.summable_exp_neg_pi_mul_sq_nat hX0
  have hsum1 : Summable fun n : ℕ ↦
      Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * 1) *
        Real.cos (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * 0) := by
    simpa only [mul_zero, Real.cos_zero, mul_one] using
      Real.summable_exp_neg_pi_mul_sq_nat zero_lt_one
  refine Summable.tsum_le_tsum (fun n ↦ ?_) hsumX hsum1
  simp only [mul_zero, Real.cos_zero, mul_one]
  exact Real.exp_le_exp.mpr
    (by nlinarith [mul_nonneg Real.pi_pos.le (sq_nonneg ((n + 1 : ℕ) : ℝ))])

private lemma tsum_exp_neg_mul_succ_sq_le {c y : ℝ} (hc : 0 < c) (hy : 1 ≤ y) :
    (∑' k : ℕ, Real.exp (-c * ((k + 1 : ℕ) : ℝ) ^ 2 * y)) ≤
      Real.exp (-c * (y - 1)) * ∑' k : ℕ, Real.exp (-c * ((k + 1 : ℕ) : ℝ) ^ 2) := by
  have hsum_y : Summable fun k : ℕ ↦ Real.exp (-c * ((k + 1 : ℕ) : ℝ) ^ 2 * y) := by
    refine (Real.summable_exp_neg_pi_mul_sq_nat (mul_pos (div_pos hc Real.pi_pos)
      (zero_lt_one.trans_le hy))).congr fun k ↦ ?_
    congr 1
    field_simp [Real.pi_ne_zero]
  have hsum_1 : Summable fun k : ℕ ↦ Real.exp (-c * ((k + 1 : ℕ) : ℝ) ^ 2) := by
    refine (Real.summable_exp_neg_pi_mul_sq_nat (div_pos hc Real.pi_pos)).congr fun k ↦ ?_
    congr 1
    field_simp [Real.pi_ne_zero]
  rw [← tsum_mul_left]
  refine Summable.tsum_le_tsum (fun k ↦ ?_) hsum_y (hsum_1.mul_left _)
  rw [← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hk : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ (k + 1 : ℕ) := by exact_mod_cast Nat.succ_pos k
    nlinarith
  have hmul : y - 1 ≤ (y - 1) * ((k + 1 : ℕ) : ℝ) ^ 2 :=
    le_mul_of_one_le_right (sub_nonneg.mpr hy) hk
  have hstep : y - 1 + ((k + 1 : ℕ) : ℝ) ^ 2 ≤ ((k + 1 : ℕ) : ℝ) ^ 2 * y := by linarith
  linarith [mul_le_mul_of_nonneg_left hstep hc.le]

private lemma deriv_fst_jacobiTheta₂Cos_zero_nonpos {X : ℝ} (hX : 0 < X) :
    deriv (fun t ↦ Real.jacobiTheta₂Cos t 0) X ≤ 0 := by
  rw [Real.deriv_jacobiTheta₂Cos_left hX 0]
  have hnonneg : 0 ≤ ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ 2 *
      Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * X) *
        Real.cos (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * 0) :=
    tsum_nonneg fun n ↦ by
      simp only [mul_zero, Real.cos_zero, mul_one]
      positivity
  nlinarith [Real.pi_pos]

private lemma int_sq_exp_le_of_one_le {c y : ℝ} (hc : 0 < c) (hy : 1 ≤ y) (n : ℤ) :
    (n : ℝ) ^ 2 * Real.exp (-c * y * (n : ℝ) ^ 2) ≤
      Real.exp (-c * (y - 1)) * ((n : ℝ) ^ 2 * Real.exp (-c * (n : ℝ) ^ 2)) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hnsq : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by
      have habs : (1 : ℤ) ≤ |n| := Int.one_le_abs hn
      have habsR : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast habs
      nlinarith [sq_abs (n : ℝ)]
    rw [mul_left_comm, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (sq_nonneg _)
    have hmul : y - 1 ≤ (y - 1) * (n : ℝ) ^ 2 := le_mul_of_one_le_right (sub_nonneg.mpr hy) hnsq
    have hstep : y - 1 + (n : ℝ) ^ 2 ≤ y * (n : ℝ) ^ 2 := by linarith
    linarith [mul_le_mul_of_nonneg_left hstep hc.le]

/-- Divergence $\mathcal{W}_b(\alpha; i y) \to -\infty$ as $y \to +\infty$ whenever
$\alpha > 0$ and $b > 1/(2\pi)$. -/
theorem thm30_tendsto_atBot {α b : ℝ} (hα : 0 < α) (hb : 1 / (2 * Real.pi) < b) :
    Tendsto (fun y : ℝ ↦ W b α (UpperHalfPlane.ofComplex ((y : ℂ) * Complex.I)))
      atTop atBot := by
  let c₀ : ℝ := (1 / Real.pi) * α ^ (-(5 / 2 : ℝ))
  let c₁ : ℝ := c₀ * ((1 / 2) * (2 * Real.pi * b - 1) * α)
  have hc₀_pos : 0 < c₀ := by positivity
  have h2pb : 0 < 2 * Real.pi * b - 1 := by
    have : 1 < 2 * Real.pi * b := by
      nlinarith [Real.pi_pos, mul_div_cancel₀ (1 : ℝ) (by positivity : (2 * Real.pi) ≠ 0)]
    linarith
  have hc₁_pos : 0 < c₁ := by positivity
  let C₂ : ℝ := ∑' n : ℤ, (n : ℝ) ^ 2 * Real.exp (-(α * Real.pi) * (n : ℝ) ^ 2)
  let C₀ : ℝ := Real.jacobiTheta₂Cos 1 0
  let M : ℝ := c₀ * (Real.pi * α ^ 2 * (C₂ * C₀)) * Real.exp (α * Real.pi)
  have hmain : Tendsto (fun y : ℝ ↦ -c₁ * y ^ (1 / 2 : ℝ) +
      M * (y ^ (3 / 2 : ℝ) * Real.exp (-(α * Real.pi) * y))) atTop atBot := by
    have h1 : Tendsto (fun y : ℝ ↦ -c₁ * y ^ (1 / 2 : ℝ)) atTop atBot :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).const_mul_atTop_of_neg
        (neg_lt_zero.mpr hc₁_pos)
    have h2 : Tendsto (fun y : ℝ ↦ M * (y ^ (3 / 2 : ℝ) * Real.exp (-(α * Real.pi) * y)))
        atTop (𝓝 0) := by
      simpa using (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (3 / 2 : ℝ) (α * Real.pi)
        (by positivity)).const_mul M
    exact h1.atBot_add h2
  refine tendsto_atBot_mono' _ ?_ hmain
  filter_upwards [eventually_ge_atTop (max α 1)] with y hy
  have hy_α : α ≤ y := (le_max_left α 1).trans hy
  have hy1 : 1 ≤ y := (le_max_right α 1).trans hy
  have hy_pos : 0 < y := zero_lt_one.trans_le hy1
  have hyα : 1 ≤ y / α := (one_le_div hα).mpr hy_α
  have hyα_pos : 0 < y / α := div_pos hy_pos hα
  let z := UpperHalfPlane.ofComplex ((y : ℂ) * Complex.I)
  have hzre : z.re = 0 := ofComplex_mul_I_re hy_pos
  have hzim : z.im = y := ofComplex_mul_I_im hy_pos
  rw [lemma32 hα b z, hzre, hzim]
  simp only [mul_zero]
  let S₀ : ℝ := ∑' n : ℤ, Real.exp (-α * Real.pi * y * (n : ℝ) ^ 2) *
    Real.jacobiTheta₂Cos (y / α) 0
  let S₂ : ℝ := ∑' n : ℤ, (n : ℝ) ^ 2 * Real.exp (-α * Real.pi * y * (n : ℝ) ^ 2) *
    Real.jacobiTheta₂Cos (y / α) 0
  let Sd : ℝ := ∑' n : ℤ, Real.exp (-α * Real.pi * y * (n : ℝ) ^ 2) *
    deriv (fun t ↦ Real.jacobiTheta₂Cos t 0) (y / α)
  have hθ_ge : 1 ≤ Real.jacobiTheta₂Cos (y / α) 0 := jacobiTheta₂Cos_zero_ge_one hyα_pos
  have hθ_le : Real.jacobiTheta₂Cos (y / α) 0 ≤ C₀ := jacobiTheta₂Cos_zero_le_at_one hyα
  have hθ_nonneg : 0 ≤ Real.jacobiTheta₂Cos (y / α) 0 := zero_le_one.trans hθ_ge
  have hS₀_sum : Summable fun n : ℤ ↦
      Real.exp (-α * Real.pi * y * (n : ℝ) ^ 2) * Real.jacobiTheta₂Cos (y / α) 0 := by
    have hs := Real.summable_exp_neg_pi_mul_sq_int (mul_pos hα hy_pos)
    refine (hs.mul_right (Real.jacobiTheta₂Cos (y / α) 0)).congr fun n ↦ ?_
    congr 1; ring_nf
  have hS₀_ge : 1 ≤ S₀ := by
    have hterm0 : Real.jacobiTheta₂Cos (y / α) 0 ≤ S₀ := by
      have h0 : Real.exp (-α * Real.pi * y * ((0 : ℤ) : ℝ) ^ 2) *
          Real.jacobiTheta₂Cos (y / α) 0 = Real.jacobiTheta₂Cos (y / α) 0 := by simp
      simpa only [h0] using hS₀_sum.le_tsum (0 : ℤ) fun n _ ↦ by positivity
    exact hθ_ge.trans hterm0
  have hSd_le : Sd ≤ 0 := by
    have hdn : deriv (fun t ↦ Real.jacobiTheta₂Cos t 0) (y / α) ≤ 0 :=
      deriv_fst_jacobiTheta₂Cos_zero_nonpos hyα_pos
    exact tsum_nonpos fun n ↦ mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hdn
  have hsum_n2 : Summable fun n : ℤ ↦ (n : ℝ) ^ 2 * Real.exp (-(α * Real.pi) * (n : ℝ) ^ 2) := by
    refine (Real.summable_abs_pow_mul_exp_neg_pi_mul_sq_int 2 hα).congr fun n ↦ ?_
    rw [sq_abs]; congr 1; ring_nf
  have hsum_n2y :
      Summable fun n : ℤ ↦ (n : ℝ) ^ 2 * Real.exp (-α * Real.pi * y * (n : ℝ) ^ 2) := by
    refine (Real.summable_abs_pow_mul_exp_neg_pi_mul_sq_int 2 (mul_pos hα hy_pos)).congr
      fun n ↦ ?_
    rw [sq_abs]; congr 1; ring_nf
  have hS₂_le : S₂ ≤ Real.exp (-α * Real.pi * (y - 1)) * (C₂ * C₀) := by
    have htsum_eq : S₂ = (∑' n : ℤ, (n : ℝ) ^ 2 * Real.exp (-α * Real.pi * y * (n : ℝ) ^ 2)) *
        Real.jacobiTheta₂Cos (y / α) 0 := tsum_mul_right
    rw [htsum_eq]
    have hle1 : (∑' n : ℤ, (n : ℝ) ^ 2 * Real.exp (-α * Real.pi * y * (n : ℝ) ^ 2)) ≤
        Real.exp (-α * Real.pi * (y - 1)) * C₂ := by
      dsimp only [C₂]
      rw [← tsum_mul_left]
      refine Summable.tsum_le_tsum (fun n ↦ ?_) hsum_n2y (hsum_n2.mul_left _)
      simpa only [neg_mul] using int_sq_exp_le_of_one_le (mul_pos hα Real.pi_pos) hy1 n
    have hC₂_nonneg : 0 ≤ C₂ := tsum_nonneg fun n ↦ by positivity
    have hC₀_nonneg : 0 ≤ C₀ := zero_le_one.trans (jacobiTheta₂Cos_zero_ge_one zero_lt_one)
    calc
      (∑' n : ℤ, (n : ℝ) ^ 2 * Real.exp (-α * Real.pi * y * (n : ℝ) ^ 2)) *
          Real.jacobiTheta₂Cos (y / α) 0
          ≤ (Real.exp (-α * Real.pi * (y - 1)) * C₂) * C₀ :=
        mul_le_mul hle1 hθ_le hθ_nonneg (mul_nonneg (Real.exp_pos _).le hC₂_nonneg)
      _ = Real.exp (-α * Real.pi * (y - 1)) * (C₂ * C₀) := by ring
  have hterm1 : c₀ * y ^ (3 / 2 : ℝ) * ((1 / 2) * (1 - 2 * Real.pi * b) * (α / y) * S₀) ≤
      -c₁ * y ^ (1 / 2 : ℝ) := by
    have hneg_coeff : (1 / 2) * (1 - 2 * Real.pi * b) * (α / y) < 0 := by
      have : 1 - 2 * Real.pi * b < 0 := by linarith
      exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num) this) (div_pos hα hy_pos)
    have h1 : (1 / 2) * (1 - 2 * Real.pi * b) * (α / y) * S₀ ≤
        (1 / 2) * (1 - 2 * Real.pi * b) * (α / y) * 1 :=
      mul_le_mul_of_nonpos_left hS₀_ge hneg_coeff.le
    have hy_rpow : y ^ (3 / 2 : ℝ) / y = y ^ (1 / 2 : ℝ) := by
      calc
        y ^ (3 / 2 : ℝ) / y = y ^ (3 / 2 : ℝ) / y ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = y ^ (3 / 2 - 1 : ℝ) := (Real.rpow_sub hy_pos _ _).symm
        _ = y ^ (1 / 2 : ℝ) := by norm_num
    calc
      c₀ * y ^ (3 / 2 : ℝ) * ((1 / 2) * (1 - 2 * Real.pi * b) * (α / y) * S₀)
          ≤ c₀ * y ^ (3 / 2 : ℝ) * ((1 / 2) * (1 - 2 * Real.pi * b) * (α / y) * 1) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = -c₁ * (y ^ (3 / 2 : ℝ) / y) := by
        dsimp only [c₁]
        ring
      _ = -c₁ * y ^ (1 / 2 : ℝ) := by rw [hy_rpow]
  have hterm2 : c₀ * y ^ (3 / 2 : ℝ) * (Real.pi * α ^ 2 * S₂) ≤
      M * (y ^ (3 / 2 : ℝ) * Real.exp (-(α * Real.pi) * y)) := by
    have hexp_eq : Real.exp (-α * Real.pi * (y - 1)) =
        Real.exp (α * Real.pi) * Real.exp (-(α * Real.pi) * y) := by
      rw [← Real.exp_add]; congr 1; ring
    calc
      c₀ * y ^ (3 / 2 : ℝ) * (Real.pi * α ^ 2 * S₂)
          ≤ c₀ * y ^ (3 / 2 : ℝ) * (Real.pi * α ^ 2 * (Real.exp (-α * Real.pi * (y - 1)) *
            (C₂ * C₀))) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hS₂_le (by positivity))
          (by positivity)
      _ = M * (y ^ (3 / 2 : ℝ) * Real.exp (-(α * Real.pi) * y)) := by
        dsimp only [M]
        rw [hexp_eq]
        ring
  have hterm3 : c₀ * y ^ (3 / 2 : ℝ) * Sd ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) hSd_le
  have hsplit : (1 / Real.pi) * α ^ (-(5 / 2 : ℝ)) * y ^ (3 / 2 : ℝ) *
      ((1 / 2) * (1 - 2 * Real.pi * b) * (α / y) * S₀ + Real.pi * α ^ 2 * S₂ + Sd) =
      c₀ * y ^ (3 / 2 : ℝ) * ((1 / 2) * (1 - 2 * Real.pi * b) * (α / y) * S₀) +
        c₀ * y ^ (3 / 2 : ℝ) * (Real.pi * α ^ 2 * S₂) + c₀ * y ^ (3 / 2 : ℝ) * Sd := by
    dsimp only [c₀]; ring
  rw [hsplit]
  linarith

/-- Unboundedness below of $\mathcal{W}_b(\alpha; \cdot)$ on $\mathbb{H}$ when $\alpha > 0$
and $b > 1/(2\pi)$. -/
theorem thm30_gt_not_bddBelow {α b : ℝ} (hα : 0 < α) (hb : 1 / (2 * Real.pi) < b) :
    ¬ BddBelow (Set.range fun z : ℍ ↦ W b α z) := by
  rintro ⟨M, hM⟩
  obtain ⟨y, hy⟩ := (tendsto_atBot.mp (thm30_tendsto_atBot hα hb) (M - 1)).exists
  have hle : M ≤ W b α (UpperHalfPlane.ofComplex ((y : ℂ) * Complex.I)) :=
    hM (Set.mem_range_self _)
  linarith

/-- Non-existence of a global minimizer on $\mathbb{H}$ for $\mathcal{W}_b(\alpha; \cdot)$ when
$\alpha > 0$ and $b > 1/(2\pi)$. -/
theorem thm30_gt_no_min {α b : ℝ} (hα : 0 < α) (hb : 1 / (2 * Real.pi) < b) (z₀ : ℍ) :
    ∃ z : ℍ, W b α z < W b α z₀ := by
  obtain ⟨y, hy⟩ := (tendsto_atBot.mp (thm30_tendsto_atBot hα hb) (W b α z₀ - 1)).exists
  exact ⟨UpperHalfPlane.ofComplex ((y : ℂ) * Complex.I), by linarith⟩

/-! ### 3. Polynomial-Gaussian Lattice Crystallization (Theorems 1 and 2) -/

/-- Every non-hexagonal unit-covolume $2$-dimensional lattice is the isometric pullback of
`z.toUnitLattice` for some $z \in \mathbb{H}$ outside the $\mathcal{G}$-orbit of
`UpperHalfPlane.hexagonalPoint`. -/
lemma exists_comap_toUnitLattice_not_orbit {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hdim : Module.finrank ℝ E = 2) (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (hcov : ZLattice.covolume L = 1) (hne : ¬ IsUnitHexagonalLattice L) :
    ∃ (z : ℍ) (e : E ≃ₗᵢ[ℝ] ℂ),
      ZLattice.comap ℝ z.toUnitLattice e.toLinearEquiv.toLinearMap = L ∧
        ¬ ∃ g : SL(2, ℤ),
          g • z = UpperHalfPlane.hexagonalPoint ∨
            g • (UpperHalfPlane.J • z) = UpperHalfPlane.hexagonalPoint := by
  obtain ⟨z, e, hz_cl, he⟩ := exists_closure_fdG_comap_toUnitLattice hdim L hcov
  have hz_mem := (mem_closure_fdG_iff_mem_fd_and_re_nonneg z).mp hz_cl
  have hzne : z ≠ UpperHalfPlane.hexagonalPoint := fun h ↦
    hne ((isUnitHexagonalLattice_iff L).mpr ⟨e, h ▸ he⟩)
  have hnot : ¬ ∃ g : SL(2, ℤ),
      g • z = UpperHalfPlane.hexagonalPoint ∨
        g • (UpperHalfPlane.J • z) = UpperHalfPlane.hexagonalPoint := by
    intro horb
    have hlt := Real.latticeTheta_hexagonalPoint_lt_of_mem_fd zero_lt_one hz_mem.1 hz_mem.2 hzne
    have heq := (Real.latticeTheta_eq_hexagonalPoint_iff zero_lt_one z).mpr horb
    linarith
  exact ⟨z, e, he, hnot⟩

private lemma exists_unit_lattice_of_upperHalfPlane {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hdim : Module.finrank ℝ E = 2) (z : ℍ) :
    ∃ (L : Submodule ℤ E) (_ : DiscreteTopology L) (_ : IsZLattice ℝ L) (e : E ≃ₗᵢ[ℝ] ℂ),
      ZLattice.covolume L = 1 ∧
        ZLattice.comap ℝ z.toUnitLattice e.toLinearEquiv.toLinearMap = L := by
  obtain ⟨_, _, _, _, hhex⟩ := exists_unitHexagonalLattice hdim
  obtain ⟨e, _⟩ := (isUnitHexagonalLattice_iff _).mp hhex
  let L : Submodule ℤ E :=
    ZLattice.comap ℝ z.toUnitLattice e.toContinuousLinearEquiv.toLinearMap
  have hdisc : DiscreteTopology L := inferInstance
  have hlat : IsZLattice ℝ L := inferInstance
  have hcov : ZLattice.covolume L = 1 := by
    have hdet : ZLattice.covolume L MeasureTheory.volume ^ 2 = 1 := by
      have h := ZLattice.det_comap z.toUnitLattice e
      rw [ZLattice.det_def, ZLattice.det_def, UpperHalfPlane.covolume_toUnitLattice, one_pow] at h
      exact h
    have hpos : 0 ≤ ZLattice.covolume L MeasureTheory.volume :=
      (ZLattice.covolume_pos L MeasureTheory.volume).le
    nlinarith
  exact ⟨L, hdisc, hlat, e, hcov, rfl⟩

/-- Theorem 1 (crystallization regime): for $\alpha \ge 1$ and $b \le 1/(2\pi)$, any unit-covolume
hexagonal lattice $L_0$ minimizes `latticeEnergy (polyGaussPotential b α)` among all unit-covolume
lattices $L$ in any $2$-dimensional Euclidean space. -/
theorem thm1 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (hdim : Module.finrank ℝ E = 2) {α b : ℝ}
    (hα : 1 ≤ α) (hb : b ≤ 1 / (2 * Real.pi)) {L₀ L : Submodule ℤ E} [DiscreteTopology L]
    [IsZLattice ℝ L] (hL₀ : IsUnitHexagonalLattice L₀) (hcov : ZLattice.covolume L = 1) :
    latticeEnergy (polyGaussPotential b α) L₀ ≤ latticeEnergy (polyGaussPotential b α) L := by
  have hα_pos : 0 < α := zero_lt_one.trans_le hα
  obtain ⟨z, e, _, he⟩ := exists_closure_fdG_comap_toUnitLattice hdim L hcov
  rw [hL₀.latticeEnergy_eq, latticeEnergy_polyGaussPotential_toUnitLattice hα_pos b,
    latticeEnergy_polyGaussPotential_eq_W_add hα_pos b e he]
  linarith [thm30_le hα hb z]

/-- Theorem 1 (strict uniqueness): when $\alpha \ge 1$, $b \le 1/(2\pi)$, and $(\alpha, b) \neq
(1, 1/(2\pi))$, every non-hexagonal unit-covolume lattice has strictly larger
`polyGaussPotential b α` energy than a unit-covolume hexagonal lattice. -/
theorem thm1_strict {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (hdim : Module.finrank ℝ E = 2)
    {α b : ℝ} (hα : 1 ≤ α) (hb : b ≤ 1 / (2 * Real.pi)) (hstrict : 1 < α ∨ b < 1 / (2 * Real.pi))
    {L₀ L : Submodule ℤ E} [DiscreteTopology L] [IsZLattice ℝ L]
    (hL₀ : IsUnitHexagonalLattice L₀) (hcov : ZLattice.covolume L = 1)
    (hne : ¬ IsUnitHexagonalLattice L) :
    latticeEnergy (polyGaussPotential b α) L₀ < latticeEnergy (polyGaussPotential b α) L := by
  have hα_pos : 0 < α := zero_lt_one.trans_le hα
  obtain ⟨z, e, he, hnot⟩ := exists_comap_toUnitLattice_not_orbit hdim L hcov hne
  rw [hL₀.latticeEnergy_eq, latticeEnergy_polyGaussPotential_toUnitLattice hα_pos b,
    latticeEnergy_polyGaussPotential_eq_W_add hα_pos b e he]
  linarith [thm30_strict hα hb hstrict hnot]

/-- Theorem 1 (unboundedness below for $b > 1/(2\pi)$): the set of `polyGaussPotential b α`
energies over unit-covolume $2$-dimensional lattices is not bounded below when $\alpha > 0$ and
$b > 1/(2\pi)$. -/
theorem thm1_gt_not_bddBelow {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (hdim : Module.finrank ℝ E = 2)
    {α b : ℝ} (hα : 0 < α) (hb : 1 / (2 * Real.pi) < b) :
    ¬ BddBelow {val : ℝ | ∃ (L : Submodule ℤ E) (_ : DiscreteTopology L) (_ : IsZLattice ℝ L),
      ZLattice.covolume L = 1 ∧ latticeEnergy (polyGaussPotential b α) L = val} := by
  rintro ⟨M, hM⟩
  obtain ⟨y, hy⟩ := (tendsto_atBot.mp (thm30_tendsto_atBot hα hb) (M - b / α - 1)).exists
  obtain ⟨L, hdisc, hlat, e, hcov, he⟩ :=
    exists_unit_lattice_of_upperHalfPlane hdim (UpperHalfPlane.ofComplex ((y : ℂ) * Complex.I))
  have hmem : latticeEnergy (polyGaussPotential b α) L ∈
      {val : ℝ | ∃ (L' : Submodule ℤ E) (_ : DiscreteTopology L') (_ : IsZLattice ℝ L'),
        ZLattice.covolume L' = 1 ∧ latticeEnergy (polyGaussPotential b α) L' = val} :=
    ⟨L, hdisc, hlat, hcov, rfl⟩
  have hle : M ≤ latticeEnergy (polyGaussPotential b α) L := hM hmem
  rw [latticeEnergy_polyGaussPotential_eq_W_add hα b e he] at hle
  linarith

/-- Theorem 1 (non-existence of ground states for $b > 1/(2\pi)$): for any lattice $L_0$, there
exists a unit-covolume lattice $L$ with strictly smaller `polyGaussPotential b α` energy. -/
theorem thm1_no_min {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (hdim : Module.finrank ℝ E = 2)
    {α b : ℝ} (hα : 0 < α) (hb : 1 / (2 * Real.pi) < b) (L₀ : Submodule ℤ E) :
    ∃ (L : Submodule ℤ E) (_ : DiscreteTopology L) (_ : IsZLattice ℝ L),
      ZLattice.covolume L = 1 ∧
        latticeEnergy (polyGaussPotential b α) L < latticeEnergy (polyGaussPotential b α) L₀ := by
  obtain ⟨y, hy⟩ := (tendsto_atBot.mp (thm30_tendsto_atBot hα hb)
    (latticeEnergy (polyGaussPotential b α) L₀ - b / α - 1)).exists
  obtain ⟨L, hdisc, hlat, e, hcov, he⟩ :=
    exists_unit_lattice_of_upperHalfPlane hdim (UpperHalfPlane.ofComplex ((y : ℂ) * Complex.I))
  refine ⟨L, hdisc, hlat, hcov, ?_⟩
  rw [latticeEnergy_polyGaussPotential_eq_W_add hα b e he]
  linarith

/-- Theorem 2 (`\label{Th2}`): for every $\alpha \ge 1$, any unit-covolume hexagonal lattice $L_0$
minimizes `latticeEnergy (purePolyGaussPotential α)` among all unit-covolume $2$-dimensional
lattices. -/
theorem thm2_coro {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (hdim : Module.finrank ℝ E = 2)
    {α : ℝ} (hα : 1 ≤ α) {L₀ L : Submodule ℤ E} [DiscreteTopology L] [IsZLattice ℝ L]
    (hL₀ : IsUnitHexagonalLattice L₀) (hcov : ZLattice.covolume L = 1) :
    latticeEnergy (purePolyGaussPotential α) L₀ ≤ latticeEnergy (purePolyGaussPotential α) L := by
  rw [← polyGaussPotential_zero α]
  exact thm1 hdim hα (by positivity) hL₀ hcov

/-- Theorem 2 (`\label{Th2}`, strict uniqueness): for every $\alpha \ge 1$, every non-hexagonal
unit-covolume $2$-dimensional lattice has strictly greater `purePolyGaussPotential α` energy than
$L_0$. -/
theorem thm2_coro_strict {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (hdim : Module.finrank ℝ E = 2)
    {α : ℝ} (hα : 1 ≤ α) {L₀ L : Submodule ℤ E} [DiscreteTopology L] [IsZLattice ℝ L]
    (hL₀ : IsUnitHexagonalLattice L₀) (hcov : ZLattice.covolume L = 1)
    (hne : ¬ IsUnitHexagonalLattice L) :
    latticeEnergy (purePolyGaussPotential α) L₀ < latticeEnergy (purePolyGaussPotential α) L := by
  rw [← polyGaussPotential_zero α]
  exact thm1_strict hdim hα (by positivity) (Or.inr (by positivity)) hL₀ hcov hne

/-! ### 4. Difference of Gaussians (Theorem 3 and Corollary 2) -/

/-- Fundamental theorem of calculus representation relating the Gaussian-difference functional at
$b = \sqrt{a}$ to $\mathcal{W}_{1/(2\pi)}$:
$\theta(\alpha; z) - \sqrt{a}\,\theta(a\alpha; z) =
\int_1^a \pi \alpha \sqrt{t}\,\mathcal{W}_{1/(2\pi)}(t\alpha; z)\,dt$
for all $\alpha > 0$, $a > 0$, and $z \in \mathbb{H}$. -/
theorem latticeTheta_sub_sqrt_mul_latticeTheta_eq_integral {α a : ℝ} (hα : 0 < α) (ha : 0 < a)
    (z : ℍ) :
    Real.latticeTheta α z - Real.sqrt a * Real.latticeTheta (a * α) z =
      ∫ t in (1 : ℝ)..a, Real.pi * α * Real.sqrt t * W (1 / (2 * Real.pi)) (t * α) z := by
  let F : ℝ → ℝ := fun t ↦ -Real.sqrt t * Real.latticeTheta (t * α) z
  let f : ℝ → ℝ := fun t ↦ Real.pi * α * Real.sqrt t * W (1 / (2 * Real.pi)) (t * α) z
  have hu : ∀ t ∈ Set.uIcc (1 : ℝ) a, 0 < t := fun t ht ↦
    lt_of_lt_of_le (lt_min zero_lt_one ha) ht.1
  have hderiv : ∀ t ∈ Set.uIcc (1 : ℝ) a, HasDerivAt F (f t) t := by
    intro t ht
    have ht_pos : 0 < t := hu t ht
    have hsqrt : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt t)) t :=
      Real.hasDerivAt_sqrt ht_pos.ne'
    have hθ_base : HasDerivAt (fun u ↦ Real.latticeTheta u z)
        (deriv (fun u ↦ Real.latticeTheta u z) (t * α)) (t * α) :=
      (Real.hasDerivAt_latticeTheta_fst (mul_pos ht_pos hα) z).differentiableAt.hasDerivAt
    have hlin : HasDerivAt (fun s : ℝ ↦ s * α) α t := by
      simpa using (hasDerivAt_id t).mul_const α
    have hθ : HasDerivAt (fun s ↦ Real.latticeTheta (s * α) z)
        (deriv (fun u ↦ Real.latticeTheta u z) (t * α) * α) t := by
      simpa [Function.comp_def] using hθ_base.comp t hlin
    have hprod := hsqrt.neg.mul hθ
    refine hprod.congr_deriv ?_
    dsimp only [f]
    rw [W_eq_neg_one_div_pi_mul_deriv_sub (mul_pos ht_pos hα) (1 / (2 * Real.pi)) z]
    simp only [Pi.neg_apply]
    have hsqrt_ne : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht_pos).ne'
    field_simp [Real.pi_ne_zero, hα.ne', ht_pos.ne', hsqrt_ne]
    rw [show (Real.sqrt t) ^ 2 = t from Real.sq_sqrt ht_pos.le]
    ring
  have hcont : ContinuousOn f (Set.uIcc (1 : ℝ) a) := by
    have hW : ContinuousOn (fun t ↦ W (1 / (2 * Real.pi)) (t * α) z) (Set.uIcc (1 : ℝ) a) :=
      ((contDiffOn_W_fst (1 / (2 * Real.pi)) z).continuousOn.comp
        (continuous_id.mul continuous_const).continuousOn
        fun t ht ↦ mul_pos (hu t ht) hα)
    exact ((continuousOn_const.mul Real.continuous_sqrt.continuousOn).mul hW)
  have hint : IntervalIntegrable f MeasureTheory.volume 1 a := hcont.intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [hftc]
  dsimp only [F]
  simp only [Real.sqrt_one, one_mul, neg_mul]
  ring

/-- Theorem 3 (crystallization regime): for $\alpha \ge 1$, $a > 1$, and $b \le \sqrt{a}$, the
hexagonal point globally minimizes $\theta(\alpha; z) - b\,\theta(a\alpha; z)$ on $\mathbb{H}$. -/
theorem thm3_upper {α a b : ℝ} (hα : 1 ≤ α) (ha : 1 < a) (hb : b ≤ Real.sqrt a) (z : ℍ) :
    Real.latticeTheta α UpperHalfPlane.hexagonalPoint -
        b * Real.latticeTheta (a * α) UpperHalfPlane.hexagonalPoint ≤
      Real.latticeTheta α z - b * Real.latticeTheta (a * α) z := by
  have hα_pos : 0 < α := zero_lt_one.trans_le hα
  have ha_pos : 0 < a := zero_lt_one.trans ha
  have hcont : ∀ z' : ℍ, ContinuousOn
      (fun t ↦ Real.pi * α * Real.sqrt t * W (1 / (2 * Real.pi)) (t * α) z') (Set.Icc 1 a) :=
    fun z' ↦ (continuousOn_const.mul Real.continuous_sqrt.continuousOn).mul
      ((contDiffOn_W_fst (1 / (2 * Real.pi)) z').continuousOn.comp
        (continuous_id.mul continuous_const).continuousOn
        fun t ht ↦ mul_pos (lt_of_lt_of_le zero_lt_one ht.1) hα_pos)
  have hsqrt_le :
      Real.latticeTheta α UpperHalfPlane.hexagonalPoint -
          Real.sqrt a * Real.latticeTheta (a * α) UpperHalfPlane.hexagonalPoint ≤
        Real.latticeTheta α z - Real.sqrt a * Real.latticeTheta (a * α) z := by
    rw [latticeTheta_sub_sqrt_mul_latticeTheta_eq_integral hα_pos ha_pos,
      latticeTheta_sub_sqrt_mul_latticeTheta_eq_integral hα_pos ha_pos]
    refine intervalIntegral.integral_mono_on ha.le ((hcont _).intervalIntegrable_of_Icc ha.le)
      ((hcont _).intervalIntegrable_of_Icc ha.le) fun t ht ↦ ?_
    have ht1 : 1 ≤ t := ht.1
    have hcoeff : 0 ≤ Real.pi * α * Real.sqrt t := by positivity
    exact mul_le_mul_of_nonneg_left (thm30a (by nlinarith) z) hcoeff
  have hθa := Real.latticeTheta_hexagonalPoint_le (mul_pos ha_pos hα_pos) z
  have hsub : 0 ≤ Real.sqrt a - b := sub_nonneg.mpr hb
  nlinarith

/-- Theorem 3 (strict uniqueness): for $\alpha \ge 1$, $a > 1$, and $b \le \sqrt{a}$, strict
inequality holds in $\theta(\alpha; z) - b\,\theta(a\alpha; z)$ for every $z \in \mathbb{H}$
outside the $\mathcal{G}$-orbit of `UpperHalfPlane.hexagonalPoint`. -/
theorem thm3_upper_strict {α a b : ℝ} (hα : 1 ≤ α) (ha : 1 < a) (hb : b ≤ Real.sqrt a) {z : ℍ}
    (hz : ¬ ∃ g : SL(2, ℤ),
      g • z = UpperHalfPlane.hexagonalPoint ∨
        g • (UpperHalfPlane.J • z) = UpperHalfPlane.hexagonalPoint) :
    Real.latticeTheta α UpperHalfPlane.hexagonalPoint -
        b * Real.latticeTheta (a * α) UpperHalfPlane.hexagonalPoint <
      Real.latticeTheta α z - b * Real.latticeTheta (a * α) z := by
  have hα_pos : 0 < α := zero_lt_one.trans_le hα
  have ha_pos : 0 < a := zero_lt_one.trans ha
  have hcont : ∀ z' : ℍ, ContinuousOn
      (fun t ↦ Real.pi * α * Real.sqrt t * W (1 / (2 * Real.pi)) (t * α) z') (Set.Icc 1 a) :=
    fun z' ↦ (continuousOn_const.mul Real.continuous_sqrt.continuousOn).mul
      ((contDiffOn_W_fst (1 / (2 * Real.pi)) z').continuousOn.comp
        (continuous_id.mul continuous_const).continuousOn
        fun t ht ↦ mul_pos (lt_of_lt_of_le zero_lt_one ht.1) hα_pos)
  have hsqrt_lt :
      Real.latticeTheta α UpperHalfPlane.hexagonalPoint -
          Real.sqrt a * Real.latticeTheta (a * α) UpperHalfPlane.hexagonalPoint <
        Real.latticeTheta α z - Real.latticeTheta (a * α) z * Real.sqrt a := by
    rw [mul_comm (Real.latticeTheta (a * α) z) (Real.sqrt a),
      latticeTheta_sub_sqrt_mul_latticeTheta_eq_integral hα_pos ha_pos,
      latticeTheta_sub_sqrt_mul_latticeTheta_eq_integral hα_pos ha_pos]
    refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt ha
      (hcont _) (hcont _) (fun t ht ↦ ?_) ?_
    · have ht1 : 1 ≤ t := ht.1.le
      exact mul_le_mul_of_nonneg_left (thm30a (by nlinarith) z) (by positivity)
    · refine ⟨(1 + a) / 2, ⟨by linarith, by linarith⟩, ?_⟩
      have hmid_gt : 1 < (1 + a) / 2 := by linarith
      have hmid_α : 1 < ((1 + a) / 2) * α := by nlinarith
      exact mul_lt_mul_of_pos_left (thm30a_strict hmid_α hz) (by positivity)
  have hθa := Real.latticeTheta_hexagonalPoint_le (mul_pos ha_pos hα_pos) z
  have hsub : 0 ≤ Real.sqrt a - b := sub_nonneg.mpr hb
  nlinarith

/-- Asymptotic divergence $\theta(\alpha; i y) - b\,\theta(a\alpha; i y) \to -\infty$ as
$y \to +\infty$ whenever $\alpha > 0$, $a > 1$, and $b > \sqrt{a}$. -/
theorem thm3_tendsto_atBot {α a b : ℝ} (hα : 0 < α) (ha : 1 < a) (hb : Real.sqrt a < b) :
    Tendsto (fun y : ℝ ↦
        Real.latticeTheta α (UpperHalfPlane.ofComplex ((y : ℂ) * Complex.I)) -
          b * Real.latticeTheta (a * α) (UpperHalfPlane.ofComplex ((y : ℂ) * Complex.I)))
      atTop atBot := by
  have ha_pos : 0 < a := zero_lt_one.trans ha
  let ε : ℝ := (b / Real.sqrt a - 1) / 2
  have hε_pos : 0 < ε := by
    have : 1 < b / Real.sqrt a := (one_lt_div (Real.sqrt_pos.mpr ha_pos)).mpr hb
    dsimp only [ε]
    linarith
  let coeff : ℝ := (1 + ε - b / Real.sqrt a) / Real.sqrt α
  have hcoeff_neg : coeff < 0 := by
    dsimp only [coeff, ε]
    have hnum : 1 + (b / Real.sqrt a - 1) / 2 - b / Real.sqrt a < 0 := by
      have : 1 < b / Real.sqrt a := (one_lt_div (Real.sqrt_pos.mpr ha_pos)).mpr hb
      linarith
    exact div_neg_of_neg_of_pos hnum (Real.sqrt_pos.mpr hα)
  have hmain : Tendsto (fun y : ℝ ↦ coeff * Real.sqrt y) atTop atBot :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).congr
      fun y ↦ by rw [Real.sqrt_eq_rpow]).const_mul_atTop_of_neg hcoeff_neg
  let C₁ : ℝ := ∑' k : ℕ, Real.exp (-Real.pi * ((k + 1 : ℕ) : ℝ) ^ 2)
  let C₂ : ℝ := ∑' n : ℕ, Real.exp (-(α * Real.pi) * ((n + 1 : ℕ) : ℝ) ^ 2)
  let C₀ : ℝ := Real.jacobiTheta₂Cos 1 0
  have hrem_tend : Tendsto (fun y : ℝ ↦
      2 * (Real.exp (-Real.pi * (y / α - 1)) * C₁) +
        2 * (Real.exp (-(α * Real.pi) * (y - 1)) * C₂ * C₀)) atTop (𝓝 0) := by
    have hA : Tendsto (fun y : ℝ ↦ Real.exp (-Real.pi * (y / α - 1)) * C₁) atTop (𝓝 0) := by
      have hlin : Tendsto (fun y : ℝ ↦ -Real.pi * (y / α - 1)) atTop atBot := by
        have : Tendsto (fun y : ℝ ↦ y / α - 1) atTop atTop :=
          (tendsto_id.atTop_div_const hα).atTop_add tendsto_const_nhds
        exact this.const_mul_atTop_of_neg (neg_lt_zero.mpr Real.pi_pos)
      simpa using (Real.tendsto_exp_atBot.comp hlin).mul_const C₁
    have hB : Tendsto (fun y : ℝ ↦ Real.exp (-(α * Real.pi) * (y - 1)) * C₂ * C₀) atTop (𝓝 0) := by
      have hlin : Tendsto (fun y : ℝ ↦ -(α * Real.pi) * (y - 1)) atTop atBot :=
        (tendsto_id.atTop_add tendsto_const_nhds).const_mul_atTop_of_neg
          (neg_lt_zero.mpr (mul_pos hα Real.pi_pos))
      simpa using ((Real.tendsto_exp_atBot.comp hlin).mul_const C₂).mul_const C₀
    simpa using (hA.const_mul 2).add (hB.const_mul 2)
  refine tendsto_atBot_mono' _ ?_ hmain
  filter_upwards [eventually_ge_atTop (max α 1),
    hrem_tend.eventually (Iic_mem_nhds hε_pos)] with y hy hy_eps
  have hy_α : α ≤ y := (le_max_left α 1).trans hy
  have hy1 : 1 ≤ y := (le_max_right α 1).trans hy
  have hy_pos : 0 < y := zero_lt_one.trans_le hy1
  have hyα : 1 ≤ y / α := (one_le_div hα).mpr hy_α
  have hyα_pos : 0 < y / α := div_pos hy_pos hα
  let z := UpperHalfPlane.ofComplex ((y : ℂ) * Complex.I)
  have hzre : z.re = 0 := ofComplex_mul_I_re hy_pos
  have hzim : z.im = y := ofComplex_mul_I_im hy_pos
  have hθ₁ : Real.latticeTheta α z ≤
      (Real.sqrt y / Real.sqrt α) * (1 + 2 * (Real.exp (-Real.pi * (y / α - 1)) * C₁) +
        2 * (Real.exp (-(α * Real.pi) * (y - 1)) * C₂ * C₀)) := by
    have hlat := Real.latticeTheta_eq_add_tsum_nat hα z
    rw [hzre, hzim] at hlat
    simp only [mul_zero] at hlat
    have hθ0_le : Real.jacobiTheta₂Cos (y / α) 0 ≤
        1 + 2 * (Real.exp (-Real.pi * (y / α - 1)) * C₁) := by
      rw [Real.jacobiTheta₂Cos_eq_one_add_two_mul_tsum hyα_pos]
      simp only [mul_zero, Real.cos_zero, mul_one]
      gcongr 1 + 2 * ?_
      dsimp only [C₁]
      simpa only [neg_mul] using tsum_exp_neg_mul_succ_sq_le Real.pi_pos hyα
    have htail : (∑' n : ℕ, Real.exp (-α * Real.pi * y * ((n + 1 : ℕ) : ℝ) ^ 2) *
          Real.jacobiTheta₂Cos (y / α) 0) ≤
        Real.exp (-(α * Real.pi) * (y - 1)) * C₂ * C₀ := by
      rw [tsum_mul_right]
      have h1 : (∑' n : ℕ, Real.exp (-α * Real.pi * y * ((n + 1 : ℕ) : ℝ) ^ 2)) ≤
          Real.exp (-(α * Real.pi) * (y - 1)) * C₂ := by
        dsimp only [C₂]
        have heq : (fun n : ℕ ↦ Real.exp (-α * Real.pi * y * ((n + 1 : ℕ) : ℝ) ^ 2)) =
            fun n : ℕ ↦ Real.exp (-(α * Real.pi) * ((n + 1 : ℕ) : ℝ) ^ 2 * y) := by
          ext n; congr 1; ring
        rw [heq]
        simpa only [neg_mul] using
          tsum_exp_neg_mul_succ_sq_le (mul_pos hα Real.pi_pos) hy1
      exact mul_le_mul h1 (jacobiTheta₂Cos_zero_le_at_one hyα)
        (zero_le_one.trans (jacobiTheta₂Cos_zero_ge_one hyα_pos))
        (mul_nonneg (Real.exp_pos _).le (tsum_nonneg fun n ↦ (Real.exp_pos _).le))
    have hdiv_nonneg : 0 ≤ Real.sqrt y / Real.sqrt α := by positivity
    calc
      Real.latticeTheta α z
          = Real.sqrt (y / α) * Real.jacobiTheta₂Cos (y / α) 0 +
              2 * Real.sqrt (y / α) *
                ∑' n : ℕ, Real.exp (-α * Real.pi * y * ((n + 1 : ℕ) : ℝ) ^ 2) *
                  Real.jacobiTheta₂Cos (y / α) 0 := hlat
      _ = (Real.sqrt y / Real.sqrt α) * (Real.jacobiTheta₂Cos (y / α) 0 +
            2 * ∑' n : ℕ, Real.exp (-α * Real.pi * y * ((n + 1 : ℕ) : ℝ) ^ 2) *
              Real.jacobiTheta₂Cos (y / α) 0) := by
          rw [Real.sqrt_div hy_pos.le]; ring
      _ ≤ (Real.sqrt y / Real.sqrt α) * (1 + 2 * (Real.exp (-Real.pi * (y / α - 1)) * C₁) +
            2 * (Real.exp (-(α * Real.pi) * (y - 1)) * C₂ * C₀)) := by
          refine mul_le_mul_of_nonneg_left ?_ hdiv_nonneg
          linarith [hθ0_le, htail]
  have hθ₁_eps : Real.latticeTheta α z ≤ (Real.sqrt y / Real.sqrt α) * (1 + ε) := by
    refine hθ₁.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    linarith [hy_eps]
  have hθ₂ : Real.sqrt y / (Real.sqrt a * Real.sqrt α) ≤ Real.latticeTheta (a * α) z := by
    have hlat := Real.latticeTheta_eq_add_tsum_nat (mul_pos ha_pos hα) z
    rw [hzre, hzim] at hlat
    simp only [mul_zero] at hlat
    have hJ : 1 ≤ Real.jacobiTheta₂Cos (y / (a * α)) 0 :=
      jacobiTheta₂Cos_zero_ge_one (div_pos hy_pos (mul_pos ha_pos hα))
    have htail : 0 ≤ 2 * Real.sqrt (y / (a * α)) *
        ∑' n : ℕ, Real.exp (-(a * α) * Real.pi * y * ((n + 1 : ℕ) : ℝ) ^ 2) *
          Real.jacobiTheta₂Cos (y / (a * α)) 0 :=
      mul_nonneg (by positivity) (tsum_nonneg fun n ↦ mul_nonneg (Real.exp_pos _).le
        (zero_le_one.trans hJ))
    have hsq : Real.sqrt (y / (a * α)) = Real.sqrt y / (Real.sqrt a * Real.sqrt α) := by
      rw [Real.sqrt_div hy_pos.le, Real.sqrt_mul ha_pos.le]
    have h1 : Real.sqrt (y / (a * α)) ≤
        Real.sqrt (y / (a * α)) * Real.jacobiTheta₂Cos (y / (a * α)) 0 :=
      le_mul_of_one_le_right (Real.sqrt_nonneg _) hJ
    rw [hlat, ← hsq]
    linarith
  have hb_nonneg : 0 ≤ b := (Real.sqrt_nonneg a).trans hb.le
  calc
    Real.latticeTheta α z - b * Real.latticeTheta (a * α) z
        ≤ (Real.sqrt y / Real.sqrt α) * (1 + ε) -
          b * (Real.sqrt y / (Real.sqrt a * Real.sqrt α)) :=
      sub_le_sub hθ₁_eps (mul_le_mul_of_nonneg_left hθ₂ hb_nonneg)
    _ = coeff * Real.sqrt y := by
      dsimp only [coeff]
      field_simp [(Real.sqrt_pos.mpr ha_pos).ne', (Real.sqrt_pos.mpr hα).ne']

/-- Theorem 3 (unboundedness below for $b > \sqrt{a}$): when $\alpha > 0$, $a > 1$, and
$b > \sqrt{a}$, the functional $z \mapsto \theta(\alpha; z) - b\,\theta(a\alpha; z)$ is not bounded
below on $\mathbb{H}$. -/
theorem thm3_gt_not_bddBelow {α a b : ℝ} (hα : 0 < α) (ha : 1 < a) (hb : Real.sqrt a < b) :
    ¬ BddBelow (Set.range fun z : ℍ ↦
      Real.latticeTheta α z - b * Real.latticeTheta (a * α) z) := by
  rintro ⟨M, hM⟩
  obtain ⟨y, hy⟩ := (tendsto_atBot.mp (thm3_tendsto_atBot hα ha hb) (M - 1)).exists
  have hle : M ≤ Real.latticeTheta α (UpperHalfPlane.ofComplex ((y : ℂ) * Complex.I)) -
      b * Real.latticeTheta (a * α) (UpperHalfPlane.ofComplex ((y : ℂ) * Complex.I)) :=
    hM (Set.mem_range_self _)
  linarith

/-- Theorem 3 (lattice form): for $\alpha \ge 1$, $a > 1$, and $b \le \sqrt{a}$, any
unit-covolume hexagonal lattice $L_0$ minimizes `latticeEnergy (diffGaussPotential a b α)` among
all unit-covolume $2$-dimensional lattices. -/
theorem thm3_lattice {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (hdim : Module.finrank ℝ E = 2)
    {α a b : ℝ} (hα : 1 ≤ α) (ha : 1 < a) (hb : b ≤ Real.sqrt a)
    {L₀ L : Submodule ℤ E} [DiscreteTopology L] [IsZLattice ℝ L]
    (hL₀ : IsUnitHexagonalLattice L₀) (hcov : ZLattice.covolume L = 1) :
    latticeEnergy (diffGaussPotential a b α) L₀ ≤ latticeEnergy (diffGaussPotential a b α) L := by
  have hα_pos : 0 < α := zero_lt_one.trans_le hα
  have ha_pos : 0 < a := zero_lt_one.trans ha
  obtain ⟨z, e, _, he⟩ := exists_closure_fdG_comap_toUnitLattice hdim L hcov
  rw [hL₀.latticeEnergy_eq,
    latticeEnergy_diffGaussPotential_toUnitLattice ha_pos hα_pos b,
    latticeEnergy_diffGaussPotential_eq ha_pos hα_pos b e he]
  linarith [thm3_upper hα ha hb z]

/-- Theorem 3 (lattice strict uniqueness): for $\alpha \ge 1$, $a > 1$, and $b \le \sqrt{a}$, every
non-hexagonal unit-covolume $2$-dimensional lattice has strictly greater
`diffGaussPotential a b α` energy than $L_0$. -/
theorem thm3_lattice_strict {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (hdim : Module.finrank ℝ E = 2)
    {α a b : ℝ} (hα : 1 ≤ α) (ha : 1 < a) (hb : b ≤ Real.sqrt a)
    {L₀ L : Submodule ℤ E} [DiscreteTopology L] [IsZLattice ℝ L]
    (hL₀ : IsUnitHexagonalLattice L₀) (hcov : ZLattice.covolume L = 1)
    (hne : ¬ IsUnitHexagonalLattice L) :
    latticeEnergy (diffGaussPotential a b α) L₀ < latticeEnergy (diffGaussPotential a b α) L := by
  have hα_pos : 0 < α := zero_lt_one.trans_le hα
  have ha_pos : 0 < a := zero_lt_one.trans ha
  obtain ⟨z, e, he, hnot⟩ := exists_comap_toUnitLattice_not_orbit hdim L hcov hne
  rw [hL₀.latticeEnergy_eq,
    latticeEnergy_diffGaussPotential_toUnitLattice ha_pos hα_pos b,
    latticeEnergy_diffGaussPotential_eq ha_pos hα_pos b e he]
  linarith [thm3_upper_strict hα ha hb hnot]

private lemma latticeTheta_sub_eq_inv {lam β b : ℝ} (hlam : 0 < lam) (hβ : 0 < β) (z : ℍ) :
    Real.latticeTheta lam z - b * Real.latticeTheta (β * lam) z =
      lam⁻¹ * (Real.latticeTheta lam⁻¹ z - (b / β) * Real.latticeTheta (β⁻¹ * lam⁻¹) z) := by
  have h1 : Real.latticeTheta lam⁻¹ z = lam * Real.latticeTheta lam z :=
    Real.latticeTheta_inv hlam z
  have h2 : Real.latticeTheta (β⁻¹ * lam⁻¹) z = (β * lam) * Real.latticeTheta (β * lam) z := by
    rw [show β⁻¹ * lam⁻¹ = (β * lam)⁻¹ by ring]
    exact Real.latticeTheta_inv (mul_pos hβ hlam) z
  rw [h1, h2]
  field_simp [hlam.ne', hβ.ne']

/-- Corollary 2 (crystallization regime): for $0 < \lambda \le 1$, $0 < \beta < 1$, and
$b \le \sqrt{\beta}$, the hexagonal point globally minimizes
$\theta(\lambda; z) - b\,\theta(\beta\lambda; z)$ on $\mathbb{H}$. -/
theorem coro2_upper {lam β b : ℝ} (hlam : 0 < lam) (hlam1 : lam ≤ 1) (hβ0 : 0 < β)
    (hβ1 : β < 1) (hb : b ≤ Real.sqrt β) (z : ℍ) :
    Real.latticeTheta lam UpperHalfPlane.hexagonalPoint -
        b * Real.latticeTheta (β * lam) UpperHalfPlane.hexagonalPoint ≤
      Real.latticeTheta lam z - b * Real.latticeTheta (β * lam) z := by
  rw [latticeTheta_sub_eq_inv hlam hβ0, latticeTheta_sub_eq_inv hlam hβ0]
  have hinv_lam : 1 ≤ lam⁻¹ := by
    rw [inv_eq_one_div]
    exact (one_le_div hlam).mpr hlam1
  have hinv_β : 1 < β⁻¹ := by
    rw [inv_eq_one_div]
    exact (one_lt_div hβ0).mpr hβ1
  have hb' : b / β ≤ Real.sqrt β⁻¹ := by
    rw [Real.sqrt_inv, inv_eq_one_div, div_le_div_iff₀ hβ0 (Real.sqrt_pos.mpr hβ0)]
    have hsq : Real.sqrt β * Real.sqrt β = β := Real.mul_self_sqrt hβ0.le
    nlinarith [Real.sqrt_nonneg β]
  exact mul_le_mul_of_nonneg_left (thm3_upper hinv_lam hinv_β hb' z) (inv_pos.mpr hlam).le

/-- Corollary 2 (strict uniqueness): for $0 < \lambda \le 1$, $0 < \beta < 1$, and
$b \le \sqrt{\beta}$, strict inequality holds in $\theta(\lambda; z) - b\,\theta(\beta\lambda; z)$
outside the $\mathcal{G}$-orbit of `UpperHalfPlane.hexagonalPoint`. -/
theorem coro2_strict {lam β b : ℝ} (hlam : 0 < lam) (hlam1 : lam ≤ 1) (hβ0 : 0 < β)
    (hβ1 : β < 1) (hb : b ≤ Real.sqrt β) {z : ℍ}
    (hz : ¬ ∃ g : SL(2, ℤ),
      g • z = UpperHalfPlane.hexagonalPoint ∨
        g • (UpperHalfPlane.J • z) = UpperHalfPlane.hexagonalPoint) :
    Real.latticeTheta lam UpperHalfPlane.hexagonalPoint -
        b * Real.latticeTheta (β * lam) UpperHalfPlane.hexagonalPoint <
      Real.latticeTheta lam z - b * Real.latticeTheta (β * lam) z := by
  rw [latticeTheta_sub_eq_inv hlam hβ0, latticeTheta_sub_eq_inv hlam hβ0]
  have hinv_lam : 1 ≤ lam⁻¹ := by
    rw [inv_eq_one_div]
    exact (one_le_div hlam).mpr hlam1
  have hinv_β : 1 < β⁻¹ := by
    rw [inv_eq_one_div]
    exact (one_lt_div hβ0).mpr hβ1
  have hb' : b / β ≤ Real.sqrt β⁻¹ := by
    rw [Real.sqrt_inv, inv_eq_one_div, div_le_div_iff₀ hβ0 (Real.sqrt_pos.mpr hβ0)]
    have hsq : Real.sqrt β * Real.sqrt β = β := Real.mul_self_sqrt hβ0.le
    nlinarith [Real.sqrt_nonneg β]
  exact mul_lt_mul_of_pos_left (thm3_upper_strict hinv_lam hinv_β hb' hz) (inv_pos.mpr hlam)

/-- Corollary 2 (unboundedness below): when $0 < \lambda$ (and in particular $0 < \lambda \le 1$),
$0 < \beta < 1$, and $b > \sqrt{\beta}$, $z \mapsto \theta(\lambda; z) - b\,\theta(\beta\lambda; z)$
is not bounded below on $\mathbb{H}$. -/
theorem coro2_gt_not_bddBelow {lam β b : ℝ} (hlam : 0 < lam) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hb : Real.sqrt β < b) :
    ¬ BddBelow (Set.range fun z : ℍ ↦
      Real.latticeTheta lam z - b * Real.latticeTheta (β * lam) z) := by
  have hinv_lam : 0 < lam⁻¹ := inv_pos.mpr hlam
  have hinv_β : 1 < β⁻¹ := by
    rw [inv_eq_one_div]
    exact (one_lt_div hβ0).mpr hβ1
  have hb' : Real.sqrt β⁻¹ < b / β := by
    rw [Real.sqrt_inv, inv_eq_one_div, div_lt_div_iff₀ (Real.sqrt_pos.mpr hβ0) hβ0]
    have hsq : Real.sqrt β * Real.sqrt β = β := Real.mul_self_sqrt hβ0.le
    nlinarith [Real.sqrt_pos.mpr hβ0]
  have hnot := thm3_gt_not_bddBelow hinv_lam hinv_β hb'
  rintro ⟨M, hM⟩
  apply hnot
  refine ⟨lam * M, ?_⟩
  rintro _ ⟨z, rfl⟩
  have hle : M ≤ Real.latticeTheta lam z - b * Real.latticeTheta (β * lam) z :=
    hM (Set.mem_range_self z)
  rw [latticeTheta_sub_eq_inv hlam hβ0] at hle
  have hmul := mul_le_mul_of_nonneg_left hle hlam.le
  rwa [← mul_assoc, mul_inv_cancel₀ hlam.ne', one_mul] at hmul

end Papers.arxiv_2302_05042
