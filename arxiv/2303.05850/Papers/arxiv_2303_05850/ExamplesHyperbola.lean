module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasil Zhelinski, Boyan Zlatanov, "On the UC
   and UC* properties and the existence of best proximity points in metric spaces",
   arXiv:2303.05850 (v2), https://arxiv.org/abs/2303.05850. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.PiLp
public import Papers.arxiv_2303_05850.ConvexityCharacterization
public import Papers.arxiv_2303_05850.Defs

import Mathlib.Topology.Order.IntermediateValue
import Papers.arxiv_2303_05850.ProximityTheorems

/-!
# Hyperbolic Sets in $(\mathbb{R}^2, \|\cdot\|_\infty)$: $BUC$ Without $UC$ and Cyclic Contractions

This module formalizes Examples 39, 41, 43, and 49 of Zhelinski and Zlatanov
(`arXiv:2303.05850v2`) in the two-dimensional $\ell^\infty$ plane
`PlanarInfty = PiLp ⊤ (fun _ : Fin 2 ↦ ℝ)` under standard Lean axioms.

## Main declarations

- `PlanarInfty`, `hyperbolaUpperSet`, `hyperbolaGauge`, `hyperbolaLowerBranch`,
  `hyperbolaHalfPlane`, `hyperbolaLowerSet`, `hyperbolaUpperCurve`, `hyperbolaLowerCurve`:
  the hyperbolic regions $A = \{(x, y) : 1/x \le y, x > 0\}$,
  $B_1 = \{(x, y) : 1/(x + 1) - 1 \ge y, x > -1\}$, $B_2 = \{(x, y) : x \le -1\}$,
  $B = B_1 \cup B_2$, their bounding hyperbolas $\overline{A}, \overline{B}$, and the gauge
  $\phi(p, \varepsilon) = \varepsilon^2 / (320 + 5\varepsilon^2 + 5\|p\|_\infty^3)$.
- `hasPositivePropertyAbout_hyperbolaUpperSet`: $\phi$ has the positive property about $A$
  (Example 39).
- `isUniformlyConvexSetAbout_hyperbolaUpperSet`: $A$ is uniformly convex about $\phi$
  (Example 41).
- `hasBUC_hyperbolaUpper_lowerBranch`, `setDist_hyperbolaUpper_lowerBranch`,
  `not_hasUC_hyperbolaUpper_lowerBranch`, `hasRUCStar_hyperbolaUpper_lowerBranch`,
  `not_forall_hasRUCStar_imp_hasUCStar`, `not_forall_hasBUC_imp_hasUCStar`: $(A, B_1)$ has
  $\mathrm{dist}(A, B_1) = 1$, satisfies properties $BUC$ and $RUC^*$, and fails properties
  $UC$ and $UC^*$, separating $RUC^*$ and $BUC$ from $UC^*$ (Example 43).
- `example49Map`, `isClosed_hyperbolaUpperSet`, `isClosed_hyperbolaLowerSet`,
  `isCyclicPairMap_example49Map`, `setDist_hyperbolaUpper_lowerSet`,
  `infDist_add_setDist_add_infDist_le_dist`, `isCyclicContraction_example49Map`,
  `hasBUC_hyperbolaUpper_lowerSet`, `not_hasUC_hyperbolaUpper_lowerSet`,
  `isBestProximityPt_example49Map`, `unique_bestProximityPt_example49Map`: the cyclic contraction
  $T$ with constant $1/2$ on the closed $BUC$ (non-$UC$) pair $(A, B)$ and its unique best
  proximity point $(1, 1) \in A$ (Example 49).

## Source correspondence

- `Annual_FMI_Zhelinski-Zlatanov-revised.tex` (`arXiv:2303.05850v2`):
  - `\label{Example:39}` (lines 714–738): `hyperbolaUpperSet`, `hyperbolaGauge`,
    `hasPositivePropertyAbout_hyperbolaUpperSet`.
  - `\label{Example:41}` (lines 746–794): `isUniformlyConvexSetAbout_hyperbolaUpperSet`.
  - `\label{Example:43}` (lines 836–860): `hyperbolaLowerBranch`,
    `hasBUC_hyperbolaUpper_lowerBranch`, `setDist_hyperbolaUpper_lowerBranch`,
    `not_hasUC_hyperbolaUpper_lowerBranch`, `hasRUCStar_hyperbolaUpper_lowerBranch`,
    `not_forall_hasRUCStar_imp_hasUCStar`, `not_forall_hasBUC_imp_hasUCStar`.
  - `\label{Example:49}` (lines 992–1068): `hyperbolaHalfPlane`, `hyperbolaLowerSet`,
    `hyperbolaUpperCurve`, `hyperbolaLowerCurve`, `example49Map`,
    `isClosed_hyperbolaUpperSet`, `isClosed_hyperbolaLowerSet`,
    `isCyclicPairMap_example49Map`, `setDist_hyperbolaUpper_lowerSet`,
    `infDist_add_setDist_add_infDist_le_dist`, `isCyclicContraction_example49Map`,
    `hasBUC_hyperbolaUpper_lowerSet`, `not_hasUC_hyperbolaUpper_lowerSet`,
    `isBestProximityPt_example49Map`, `unique_bestProximityPt_example49Map`.
-/

@[expose] public section

namespace Papers.arxiv_2303_05850

open Filter Metric Set
open scoped Topology ENNReal

section Definitions

/-- The two-dimensional Euclidean plane equipped with the $\ell^\infty$ (supremum) norm. -/
abbrev PlanarInfty := PiLp ⊤ (fun _ : Fin 2 ↦ ℝ)

/-- The upper hyperbolic region $A = \{(x, y) \in \mathbb{R}^2 : x > 0 \text{ and } 1/x \le y\}$. -/
def hyperbolaUpperSet : Set PlanarInfty :=
  {p | 0 < p.ofLp 0 ∧ (p.ofLp 0)⁻¹ ≤ p.ofLp 1}

/-- The modulus-like gauge function
$\phi(p, \varepsilon) = \frac{\varepsilon^2}{320 + 5\varepsilon^2 + 5\|p\|_\infty^3}$. -/
noncomputable def hyperbolaGauge (p : PlanarInfty) (ε : ℝ) : ℝ :=
  ε ^ 2 / (320 + 5 * ε ^ 2 + 5 * ‖p‖ ^ 3)

/-- The shifted lower hyperbolic branch
$B_1 = \{(x, y) \in \mathbb{R}^2 : x > -1 \text{ and } y \le \frac{1}{x + 1} - 1\}$. -/
def hyperbolaLowerBranch : Set PlanarInfty :=
  {p | -1 < p.ofLp 0 ∧ p.ofLp 1 ≤ (p.ofLp 0 + 1)⁻¹ - 1}

/-- The closed left half-plane $B_2 = \{(x, y) \in \mathbb{R}^2 : x \le -1\}$. -/
def hyperbolaHalfPlane : Set PlanarInfty :=
  {p | p.ofLp 0 ≤ -1}

/-- The combined lower region $B = B_1 \cup B_2$. -/
def hyperbolaLowerSet : Set PlanarInfty :=
  hyperbolaLowerBranch ∪ hyperbolaHalfPlane

/-- The upper bounding hyperbola $\overline{A} = \{(x, y) \in \mathbb{R}^2 : x > 0, y = 1/x\}$. -/
def hyperbolaUpperCurve : Set PlanarInfty :=
  {p | 0 < p.ofLp 0 ∧ p.ofLp 1 = (p.ofLp 0)⁻¹}

/-- The lower bounding hyperbola
$\overline{B} = \{(x, y) \in \mathbb{R}^2 : x > -1, y = \frac{1}{x + 1} - 1\}$. -/
def hyperbolaLowerCurve : Set PlanarInfty :=
  {p | -1 < p.ofLp 0 ∧ p.ofLp 1 = (p.ofLp 0 + 1)⁻¹ - 1}

/-- The cyclic map $T : (\mathbb{R}^2, \|\cdot\|_\infty) \to (\mathbb{R}^2, \|\cdot\|_\infty)$ of
Example 49 sending $z \in A$ to
$(-\mathrm{dist}(z, \overline{A})/2, -\mathrm{dist}(z, \overline{A})/2)$ and $z \notin A$ to
$(1 + \mathrm{dist}(z, \overline{B})/2, 1 + \mathrm{dist}(z, \overline{B})/2)$. -/
noncomputable def example49Map (z : PlanarInfty) : PlanarInfty := by
  classical
  exact if z ∈ hyperbolaUpperSet then
    WithLp.toLp ⊤ ![-(infDist z hyperbolaUpperCurve / 2), -(infDist z hyperbolaUpperCurve / 2)]
  else
    WithLp.toLp ⊤ ![1 + infDist z hyperbolaLowerCurve / 2, 1 + infDist z hyperbolaLowerCurve / 2]

end Definitions

section PlanarHelpers

private lemma planarInfty_norm_eq (p : PlanarInfty) :
    ‖p‖ = max |p.ofLp 0| |p.ofLp 1| := by
  rw [PiLp.norm_eq_ciSup]
  apply le_antisymm
  · refine ciSup_le fun i ↦ ?_
    fin_cases i
    · exact le_max_left _ _
    · exact le_max_right _ _
  · refine max_le ?_ ?_
    · simpa [Real.norm_eq_abs] using
        le_ciSup (f := fun i : Fin 2 ↦ ‖p.ofLp i‖) (Set.toFinite _).bddAbove 0
    · simpa [Real.norm_eq_abs] using
        le_ciSup (f := fun i : Fin 2 ↦ ‖p.ofLp i‖) (Set.toFinite _).bddAbove 1

private lemma planarInfty_dist_eq (p q : PlanarInfty) :
    dist p q = max |p.ofLp 0 - q.ofLp 0| |p.ofLp 1 - q.ofLp 1| := by
  rw [dist_eq_norm, planarInfty_norm_eq]
  rfl

private lemma planarInfty_ext {p q : PlanarInfty}
    (h0 : p.ofLp 0 = q.ofLp 0) (h1 : p.ofLp 1 = q.ofLp 1) : p = q := by
  apply WithLp.ofLp_injective ⊤
  ext i
  fin_cases i
  · exact h0
  · exact h1

private lemma continuous_planarInfty_zero : Continuous (fun p : PlanarInfty ↦ p.ofLp 0) :=
  (continuous_apply 0).comp (PiLp.continuous_ofLp ⊤ _)

private lemma continuous_planarInfty_one : Continuous (fun p : PlanarInfty ↦ p.ofLp 1) :=
  (continuous_apply 1).comp (PiLp.continuous_ofLp ⊤ _)

private lemma inv_le_iff_one_le_mul_of_pos {x y : ℝ} (hx : 0 < x) :
    x⁻¹ ≤ y ↔ 1 ≤ x * y := by
  constructor
  · intro h
    calc (1 : ℝ) = x * x⁻¹ := (mul_inv_cancel₀ hx.ne').symm
      _ ≤ x * y := mul_le_mul_of_nonneg_left h hx.le
  · intro h
    calc x⁻¹ = x⁻¹ * 1 := (mul_one _).symm
      _ ≤ x⁻¹ * (x * y) := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hx.le)
      _ = y := inv_mul_cancel_left₀ hx.ne' y

private lemma mem_hyperbolaUpperSet_iff_mul {p : PlanarInfty} :
    p ∈ hyperbolaUpperSet ↔ 0 < p.ofLp 0 ∧ 1 ≤ p.ofLp 0 * p.ofLp 1 := by
  simp only [hyperbolaUpperSet, mem_ofPred_eq]
  exact and_congr_right fun hx ↦ inv_le_iff_one_le_mul_of_pos hx

private lemma mem_hyperbolaLowerBranch_iff_mul {p : PlanarInfty} :
    p ∈ hyperbolaLowerBranch ↔ -1 < p.ofLp 0 ∧ (p.ofLp 0 + 1) * (p.ofLp 1 + 1) ≤ 1 := by
  simp only [hyperbolaLowerBranch, mem_ofPred_eq]
  refine and_congr_right fun hx ↦ ?_
  have hx1 : 0 < p.ofLp 0 + 1 := by linarith
  constructor
  · intro hy
    calc (p.ofLp 0 + 1) * (p.ofLp 1 + 1)
        ≤ (p.ofLp 0 + 1) * (p.ofLp 0 + 1)⁻¹ :=
          mul_le_mul_of_nonneg_left (by linarith) hx1.le
      _ = 1 := mul_inv_cancel₀ hx1.ne'
  · intro hmul
    have hy1 : p.ofLp 1 + 1 ≤ (p.ofLp 0 + 1)⁻¹ := by
      calc p.ofLp 1 + 1 = (p.ofLp 0 + 1)⁻¹ * ((p.ofLp 0 + 1) * (p.ofLp 1 + 1)) :=
            (inv_mul_cancel_left₀ hx1.ne' _).symm
        _ ≤ (p.ofLp 0 + 1)⁻¹ * 1 := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hx1.le)
        _ = (p.ofLp 0 + 1)⁻¹ := mul_one _
    linarith

private lemma one_one_mem_hyperbolaUpperCurve :
    WithLp.toLp ⊤ ![(1 : ℝ), 1] ∈ hyperbolaUpperCurve := by
  simp [hyperbolaUpperCurve]

private lemma one_one_mem_hyperbolaUpperSet :
    WithLp.toLp ⊤ ![(1 : ℝ), 1] ∈ hyperbolaUpperSet := by
  simp [hyperbolaUpperSet]

private lemma zero_zero_mem_hyperbolaLowerBranch :
    WithLp.toLp ⊤ ![(0 : ℝ), 0] ∈ hyperbolaLowerBranch := by
  simp [hyperbolaLowerBranch]

private lemma hyperbolaUpperSet_nonempty : hyperbolaUpperSet.Nonempty :=
  ⟨_, one_one_mem_hyperbolaUpperSet⟩

private lemma hyperbolaLowerBranch_nonempty : hyperbolaLowerBranch.Nonempty :=
  ⟨_, zero_zero_mem_hyperbolaLowerBranch⟩

private lemma hyperbolaLowerSet_nonempty : hyperbolaLowerSet.Nonempty :=
  ⟨_, Or.inl zero_zero_mem_hyperbolaLowerBranch⟩

end PlanarHelpers

section Example39And41

private lemma hyperbolaGauge_denom_pos (p : PlanarInfty) (ε : ℝ) :
    0 < 320 + 5 * ε ^ 2 + 5 * ‖p‖ ^ 3 := by
  linarith [sq_nonneg ε, pow_nonneg (norm_nonneg p) 3]

private lemma hyperbolaGauge_pos (p : PlanarInfty) {ε : ℝ} (hε : 0 < ε) :
    0 < hyperbolaGauge p ε :=
  div_pos (sq_pos_of_pos hε) (hyperbolaGauge_denom_pos p ε)

/-- **Example 39**: the gauge
$\phi(p, \varepsilon) = \frac{\varepsilon^2}{320 + 5\varepsilon^2 + 5\|p\|_\infty^3}$ has the
positive property about $A = \{(x, y) \in \mathbb{R}^2 : 1/x \le y, x > 0\}$. -/
theorem hasPositivePropertyAbout_hyperbolaUpperSet :
    HasPositivePropertyAbout hyperbolaUpperSet hyperbolaGauge := by
  refine ⟨fun p _ ε hε ↦ hyperbolaGauge_pos p hε, fun A' _ hA' ε₀ hε₀ ↦ ?_⟩
  rw [isBounded_iff_forall_norm_le] at hA'
  obtain ⟨R, hR⟩ := hA'
  set R₁ : ℝ := max R 0
  have hR₁_nonneg : 0 ≤ R₁ := le_max_right R 0
  have hdenom_pos : 0 < 320 + 5 * ε₀ ^ 2 + 5 * R₁ ^ 3 := by
    linarith [sq_nonneg ε₀, pow_nonneg hR₁_nonneg 3]
  refine ⟨ε₀ ^ 2 / (320 + 5 * ε₀ ^ 2 + 5 * R₁ ^ 3), div_pos (sq_pos_of_pos hε₀) hdenom_pos, ?_⟩
  intro p hp ε hε
  have hp_pow : ‖p‖ ^ 3 ≤ R₁ ^ 3 :=
    pow_le_pow_left₀ (norm_nonneg p) ((hR p hp).trans (le_max_left R 0)) 3
  have hε_sq : ε₀ ^ 2 ≤ ε ^ 2 := sq_le_sq.mpr (by
    rw [abs_of_pos hε₀, abs_of_pos (hε₀.trans_le hε)]
    exact hε)
  rw [hyperbolaGauge, div_le_div_iff₀ hdenom_pos (hyperbolaGauge_denom_pos p ε)]
  nlinarith [sq_nonneg ε₀, sq_nonneg ε, pow_nonneg (norm_nonneg p) 3, pow_nonneg hR₁_nonneg 3]

private lemma hyperbolaGauge_mono_eps (p : PlanarInfty) {ε₁ ε₂ : ℝ}
    (hε₁ : 0 < ε₁) (h : ε₁ ≤ ε₂) :
    hyperbolaGauge p ε₁ ≤ hyperbolaGauge p ε₂ := by
  rw [hyperbolaGauge, hyperbolaGauge,
    div_le_div_iff₀ (hyperbolaGauge_denom_pos p ε₁) (hyperbolaGauge_denom_pos p ε₂)]
  have hsq : ε₁ ^ 2 ≤ ε₂ ^ 2 := sq_le_sq.mpr (by
    rw [abs_of_pos hε₁, abs_of_pos (hε₁.trans_le h)]
    exact h)
  nlinarith [pow_nonneg (norm_nonneg p) 3]

private lemma hyperbola_midpoint_radius_bound {x₁ y₁ x₂ y₂ ε₀ M : ℝ}
    (hx₁ : 0 < x₁) (hxy₁ : 1 ≤ x₁ * y₁) (hx₂ : 0 < x₂) (hxy₂ : 1 ≤ x₂ * y₂)
    (hε₀ : 0 < ε₀) (hdiff : |x₁ - x₂| = ε₀)
    (hM : max |(x₁ + x₂) / 2| |(y₁ + y₂) / 2| ≤ M) :
    let x := (x₁ + x₂) / 2
    let y := (y₁ + y₂) / 2
    let r := ε₀ ^ 2 / (320 + 5 * ε₀ ^ 2 + 5 * M ^ 3)
    r < x ∧ 1 ≤ (x - r) * (y - r) := by
  intro x y r
  have hx_pos : 0 < x := by dsimp [x]; linarith
  have hdiff_sq : (x₁ - x₂) ^ 2 = ε₀ ^ 2 := by rw [← sq_abs, hdiff]
  have hprod_x : x₁ * x₂ = x ^ 2 - ε₀ ^ 2 / 4 := by
    dsimp [x]
    linarith [show x₁ * x₂ = ((x₁ + x₂) / 2) ^ 2 - ((x₁ - x₂) / 2) ^ 2 by ring,
      show ((x₁ - x₂) / 2) ^ 2 = (x₁ - x₂) ^ 2 / 4 by ring]
  have hquad_pos : 0 < x ^ 2 - ε₀ ^ 2 / 4 := by rw [← hprod_x]; exact mul_pos hx₁ hx₂
  have hy₁ : x₁⁻¹ ≤ y₁ := (inv_le_iff_one_le_mul_of_pos hx₁).mpr hxy₁
  have hy₂ : x₂⁻¹ ≤ y₂ := (inv_le_iff_one_le_mul_of_pos hx₂).mpr hxy₂
  set y₀ : ℝ := x / (x ^ 2 - ε₀ ^ 2 / 4)
  have hy₀_le : y₀ ≤ y := by
    have hsum_inv : x₁⁻¹ + x₂⁻¹ = (2 * x) / (x ^ 2 - ε₀ ^ 2 / 4) := by
      rw [inv_add_inv hx₁.ne' hx₂.ne', hprod_x]; dsimp [x]; ring
    calc y₀ = ((2 * x) / (x ^ 2 - ε₀ ^ 2 / 4)) / 2 := by dsimp [y₀]; ring
      _ = (x₁⁻¹ + x₂⁻¹) / 2 := by rw [hsum_inv]
      _ ≤ (y₁ + y₂) / 2 := by linarith
  have hx_le_M : x ≤ M := (le_abs_self x).trans ((le_max_left _ _).trans hM)
  have hM_nonneg : 0 ≤ M := hx_pos.le.trans hx_le_M
  set D : ℝ := 320 + 5 * ε₀ ^ 2 + 5 * M ^ 3
  have hD_pos : 0 < D := by dsimp [D]; linarith [sq_nonneg ε₀, pow_nonneg hM_nonneg 3]
  have hpoly : 4 * x ^ 3 + 4 * x ≤ D := by
    have hx_pow : x ^ 3 ≤ M ^ 3 := pow_le_pow_left₀ hx_pos.le hx_le_M 3
    have hcubic : 4 * x ^ 3 + 4 * x ≤ 320 + 5 * x ^ 3 := by
      by_cases hx2 : x ≤ 2
      · nlinarith [pow_nonneg hx_pos.le 3]
      · push Not at hx2; nlinarith [sq_nonneg x]
    dsimp [D]; linarith [sq_nonneg ε₀]
  have hr_lt_x : r < x := by
    change ε₀ ^ 2 / D < x
    rw [div_lt_iff₀ hD_pos]
    by_cases hx1_le : x ≤ 1
    · nlinarith [pow_nonneg hM_nonneg 3]
    · push Not at hx1_le; nlinarith
  refine ⟨hr_lt_x, ?_⟩
  have h_gap : x * y₀ - 1 = ε₀ ^ 2 / (4 * (x ^ 2 - ε₀ ^ 2 / 4)) := by
    dsimp [y₀]
    rw [mul_div_assoc', ← sq, div_sub_one hquad_pos.ne']
    have hnum : x ^ 2 - (x ^ 2 - ε₀ ^ 2 / 4) = ε₀ ^ 2 / 4 := by ring
    rw [hnum, div_div]
  have h_sum_le : x + y₀ ≤ (x ^ 3 + x) / (x ^ 2 - ε₀ ^ 2 / 4) := by
    rw [le_div_iff₀ hquad_pos]
    have hx_mul : (x + y₀) * (x ^ 2 - ε₀ ^ 2 / 4) = x * (x ^ 2 - ε₀ ^ 2 / 4) + x := by
      dsimp [y₀]; rw [add_mul, div_mul_cancel₀ _ hquad_pos.ne']
    nlinarith [sq_pos_of_pos hε₀]
  have hr_sum_le : r * (x + y₀) ≤ ε₀ ^ 2 / (4 * (x ^ 2 - ε₀ ^ 2 / 4)) := by
    have hx3_pos : 0 < 4 * (x ^ 3 + x) := by positivity
    calc r * (x + y₀)
        ≤ (ε₀ ^ 2 / (4 * (x ^ 3 + x))) * ((x ^ 3 + x) / (x ^ 2 - ε₀ ^ 2 / 4)) := by
          refine mul_le_mul ?_ h_sum_le (by dsimp [y₀]; positivity) (by positivity)
          change ε₀ ^ 2 / D ≤ ε₀ ^ 2 / (4 * (x ^ 3 + x))
          rw [div_le_div_iff₀ hD_pos hx3_pos]
          nlinarith [sq_nonneg ε₀]
      _ = ε₀ ^ 2 / (4 * (x ^ 2 - ε₀ ^ 2 / 4)) := by
          field_simp [hx3_pos.ne', hquad_pos.ne']
  have h_y₀_bound : 1 ≤ (x - r) * (y₀ - r) := by nlinarith [sq_nonneg r]
  exact h_y₀_bound.trans
    (mul_le_mul_of_nonneg_left (sub_le_sub_right hy₀_le r) (sub_pos.mpr hr_lt_x).le)

/-- **Example 41**: $A = \{(x, y) \in \mathbb{R}^2 : 1/x \le y, x > 0\}$ is uniformly convex about
$\phi(p, \varepsilon) = \frac{\varepsilon^2}{320 + 5\varepsilon^2 + 5\|p\|_\infty^3}$. -/
theorem isUniformlyConvexSetAbout_hyperbolaUpperSet :
    IsUniformlyConvexSetAbout hyperbolaUpperSet hyperbolaGauge := by
  refine ⟨hasPositivePropertyAbout_hyperbolaUpperSet,
    fun ε hε p₁ hp₁ p₂ hp₂ hsep ↦ ⟨hyperbolaGauge_pos _ hε, ?_⟩⟩
  rw [mem_hyperbolaUpperSet_iff_mul] at hp₁ hp₂
  set ε₀ : ℝ := ‖p₁ - p₂‖
  have hε₀_pos : 0 < ε₀ := hε.trans_le hsep
  set p : PlanarInfty := (2 : ℝ)⁻¹ • (p₁ + p₂)
  refine (Metric.ball_subset_ball (hyperbolaGauge_mono_eps p hε hsep)).trans fun q hq ↦ ?_
  rw [Metric.mem_ball, planarInfty_dist_eq] at hq
  rw [mem_hyperbolaUpperSet_iff_mul]
  have hp0 : p.ofLp 0 = (p₁.ofLp 0 + p₂.ofLp 0) / 2 := by
    change (2 : ℝ)⁻¹ * (p₁.ofLp 0 + p₂.ofLp 0) = _; ring
  have hp1 : p.ofLp 1 = (p₁.ofLp 1 + p₂.ofLp 1) / 2 := by
    change (2 : ℝ)⁻¹ * (p₁.ofLp 1 + p₂.ofLp 1) = _; ring
  have hM : max |(p₁.ofLp 0 + p₂.ofLp 0) / 2| |(p₁.ofLp 1 + p₂.ofLp 1) / 2| ≤ ‖p‖ := by
    rw [← hp0, ← hp1, ← planarInfty_norm_eq]
  have hε₀_max : ε₀ = max |p₁.ofLp 0 - p₂.ofLp 0| |p₁.ofLp 1 - p₂.ofLp 1| := by
    dsimp [ε₀]; rw [planarInfty_norm_eq]; rfl
  have hr_eq : hyperbolaGauge p ε₀ = ε₀ ^ 2 / (320 + 5 * ε₀ ^ 2 + 5 * ‖p‖ ^ 3) := rfl
  have hbound : hyperbolaGauge p ε₀ < p.ofLp 0 ∧
      1 ≤ (p.ofLp 0 - hyperbolaGauge p ε₀) * (p.ofLp 1 - hyperbolaGauge p ε₀) := by
    rcases max_cases |p₁.ofLp 0 - p₂.ofLp 0| |p₁.ofLp 1 - p₂.ofLp 1| with ⟨hmax, _⟩ | ⟨hmax, _⟩
    · have hdiff : |p₁.ofLp 0 - p₂.ofLp 0| = ε₀ := hmax.symm.trans hε₀_max.symm
      simpa only [hp0, hp1, hr_eq] using
        hyperbola_midpoint_radius_bound hp₁.1 hp₁.2 hp₂.1 hp₂.2 hε₀_pos hdiff hM
    · have hdiff : |p₁.ofLp 1 - p₂.ofLp 1| = ε₀ := hmax.symm.trans hε₀_max.symm
      have hM' : max |(p₁.ofLp 1 + p₂.ofLp 1) / 2| |(p₁.ofLp 0 + p₂.ofLp 0) / 2| ≤ ‖p‖ := by
        rwa [max_comm]
      have hy₁_pos : 0 < p₁.ofLp 1 := by nlinarith [hp₁.1, hp₁.2]
      have hy₂_pos : 0 < p₂.ofLp 1 := by nlinarith [hp₂.1, hp₂.2]
      have hsym := hyperbola_midpoint_radius_bound
        hy₁_pos (by simpa [mul_comm] using hp₁.2)
        hy₂_pos (by simpa [mul_comm] using hp₂.2) hε₀_pos hdiff hM'
      rw [hp0, hp1, hr_eq]
      refine ⟨?_, by simpa [mul_comm] using hsym.2⟩
      have hy_sub_pos : 0 < (p₁.ofLp 1 + p₂.ofLp 1) / 2 -
          ε₀ ^ 2 / (320 + 5 * ε₀ ^ 2 + 5 * ‖p‖ ^ 3) := sub_pos.mpr hsym.1
      nlinarith [hsym.2]
  have hq0_abs : |q.ofLp 0 - p.ofLp 0| < hyperbolaGauge p ε₀ := (le_max_left _ _).trans_lt hq
  have hq1_abs : |q.ofLp 1 - p.ofLp 1| < hyperbolaGauge p ε₀ := (le_max_right _ _).trans_lt hq
  have hq0_gt : p.ofLp 0 - hyperbolaGauge p ε₀ < q.ofLp 0 := by linarith [(abs_lt.mp hq0_abs).1]
  have hq1_gt : p.ofLp 1 - hyperbolaGauge p ε₀ < q.ofLp 1 := by linarith [(abs_lt.mp hq1_abs).1]
  have hx_sub_pos : 0 < p.ofLp 0 - hyperbolaGauge p ε₀ := sub_pos.mpr hbound.1
  have hy_sub_pos : 0 < p.ofLp 1 - hyperbolaGauge p ε₀ := by nlinarith [hbound.2]
  exact ⟨hx_sub_pos.trans hq0_gt, hbound.2.trans (mul_le_mul hq0_gt.le hq1_gt.le
    hy_sub_pos.le (hx_sub_pos.trans hq0_gt).le)⟩

end Example39And41

section Example43And49

private lemma one_le_dist_of_mem_hyperbola_sets {a b : PlanarInfty}
    (ha : a ∈ hyperbolaUpperSet) (hb : b ∈ hyperbolaLowerSet) :
    1 ≤ dist a b := by
  rw [mem_hyperbolaUpperSet_iff_mul] at ha
  rcases hb with hb1 | hb2
  · rw [mem_hyperbolaLowerBranch_iff_mul] at hb1
    by_contra! hlt
    rw [planarInfty_dist_eq] at hlt
    have hx_lt : a.ofLp 0 < b.ofLp 0 + 1 := by
      linarith [(abs_lt.mp ((le_max_left _ _).trans_lt hlt)).2]
    have hy_lt : a.ofLp 1 < b.ofLp 1 + 1 := by
      linarith [(abs_lt.mp ((le_max_right _ _).trans_lt hlt)).2]
    have ha1_pos : 0 < a.ofLp 1 := by nlinarith [ha.1, ha.2]
    nlinarith [ha.1, ha.2, hb1.2]
  · change b.ofLp 0 ≤ -1 at hb2
    rw [planarInfty_dist_eq]
    exact le_max_of_le_left ((by linarith [ha.1] : (1 : ℝ) ≤ a.ofLp 0 - b.ofLp 0).trans
      (le_abs_self _))

/-- **Example 43 (part 1)**: $(A, B_1)$ satisfies the bounded $UC$ ($BUC$) property. -/
theorem hasBUC_hyperbolaUpper_lowerBranch :
    HasBUC hyperbolaUpperSet hyperbolaLowerBranch :=
  isUniformlyConvexSetAbout_hyperbolaUpperSet.hasBUC
    hyperbolaUpperSet_nonempty hyperbolaLowerBranch_nonempty

/-- **Example 43 (part 2)**: $\mathrm{dist}(A, B_1) = 1$. -/
theorem setDist_hyperbolaUpper_lowerBranch :
    setDist hyperbolaUpperSet hyperbolaLowerBranch = 1 := by
  apply le_antisymm
  · have hd : dist (WithLp.toLp ⊤ ![(1 : ℝ), 1]) (WithLp.toLp ⊤ ![(0 : ℝ), 0]) = 1 := by
      rw [planarInfty_dist_eq]; simp
    exact (setDist_le_dist one_one_mem_hyperbolaUpperSet
      zero_zero_mem_hyperbolaLowerBranch).trans_eq hd
  · rw [le_setDist_iff hyperbolaUpperSet_nonempty hyperbolaLowerBranch_nonempty]
    exact fun a ha b hb ↦ one_le_dist_of_mem_hyperbola_sets ha (Or.inl hb)

/-- **Example 49 (set distance)**: $\mathrm{dist}(A, B) = 1$ for $B = B_1 \cup B_2$. -/
theorem setDist_hyperbolaUpper_lowerSet :
    setDist hyperbolaUpperSet hyperbolaLowerSet = 1 := by
  apply le_antisymm
  · rw [← setDist_hyperbolaUpper_lowerBranch]
    exact setDist_le_setDist_of_subset hyperbolaUpperSet_nonempty hyperbolaLowerBranch_nonempty
      Subset.rfl subset_union_left
  · rw [le_setDist_iff hyperbolaUpperSet_nonempty hyperbolaLowerSet_nonempty]
    exact fun a ha b hb ↦ one_le_dist_of_mem_hyperbola_sets ha hb

private noncomputable def example43SeqA (n : ℕ) : PlanarInfty :=
  WithLp.toLp ⊤ ![(n : ℝ) + 1, ((n : ℝ) + 1)⁻¹]

private noncomputable def example43SeqB (n : ℕ) : PlanarInfty :=
  WithLp.toLp ⊤ ![(n : ℝ) + 2, ((n : ℝ) + 2)⁻¹]

private noncomputable def example43SeqC (n : ℕ) : PlanarInfty :=
  WithLp.toLp ⊤ ![(n : ℝ) + 1, ((n : ℝ) + 2)⁻¹ - 1]

private lemma example43SeqA_mem (n : ℕ) : example43SeqA n ∈ hyperbolaUpperSet := by
  simp only [example43SeqA, hyperbolaUpperSet, mem_ofPred_eq, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  exact ⟨by positivity, le_rfl⟩

private lemma example43SeqB_mem (n : ℕ) : example43SeqB n ∈ hyperbolaUpperSet := by
  simp only [example43SeqB, hyperbolaUpperSet, mem_ofPred_eq, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  exact ⟨by positivity, le_rfl⟩

private lemma example43SeqC_mem (n : ℕ) : example43SeqC n ∈ hyperbolaLowerBranch := by
  simp only [example43SeqC, hyperbolaLowerBranch, mem_ofPred_eq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  refine ⟨by linarith [Nat.cast_nonneg (α := ℝ) n], ?_⟩
  ring_nf; exact le_rfl

private lemma tendsto_dist_example43SeqA_seqC :
    Tendsto (fun n ↦ dist (example43SeqA n) (example43SeqC n)) atTop (𝓝 1) := by
  have heq : (fun n : ℕ ↦ dist (example43SeqA n) (example43SeqC n)) =
      fun n : ℕ ↦ 1 + ((n : ℝ) + 1)⁻¹ - ((n : ℝ) + 2)⁻¹ := by
    ext n
    rw [planarInfty_dist_eq]
    simp only [example43SeqA, example43SeqC, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, sub_self, abs_zero]
    have hinv_le : ((n : ℝ) + 2)⁻¹ ≤ ((n : ℝ) + 1)⁻¹ :=
      inv_anti₀ (by positivity) (by linarith)
    have hval : ((n : ℝ) + 1)⁻¹ - (((n : ℝ) + 2)⁻¹ - 1) =
        1 + ((n : ℝ) + 1)⁻¹ - ((n : ℝ) + 2)⁻¹ := by ring
    rw [hval, abs_of_nonneg (by linarith), max_eq_right (by linarith)]
  rw [heq]
  have h1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have h2 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) := by
    have hshift : (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) = fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) + 1)⁻¹ := by
      ext n; push_cast; ring_nf
    rw [hshift]; exact h1.comp (tendsto_add_atTop_nat 1)
  simpa using (tendsto_const_nhds (x := (1 : ℝ)).add h1).sub h2

private lemma tendsto_dist_example43SeqB_seqC :
    Tendsto (fun n ↦ dist (example43SeqB n) (example43SeqC n)) atTop (𝓝 1) := by
  have heq : (fun n : ℕ ↦ dist (example43SeqB n) (example43SeqC n)) = fun _ ↦ (1 : ℝ) := by
    ext n
    rw [planarInfty_dist_eq]
    simp only [example43SeqB, example43SeqC, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hx : (n : ℝ) + 2 - ((n : ℝ) + 1) = 1 := by ring
    have hy : ((n : ℝ) + 2)⁻¹ - (((n : ℝ) + 2)⁻¹ - 1) = 1 := by ring
    rw [hx, hy]; norm_num
  rw [heq]; exact tendsto_const_nhds

private lemma not_hasUC_of_subset_lowerSet {B : Set PlanarInfty}
    (hBC : ∀ n, example43SeqC n ∈ B) (hd : setDist hyperbolaUpperSet B = 1) :
    ¬ HasUC hyperbolaUpperSet B := by
  intro huc
  have hlim := huc.2.2 example43SeqA example43SeqB example43SeqC
    example43SeqA_mem example43SeqB_mem hBC
    (hd ▸ tendsto_dist_example43SeqA_seqC) (hd ▸ tendsto_dist_example43SeqB_seqC)
  have hge : ∀ n : ℕ, 1 ≤ dist (example43SeqA n) (example43SeqB n) := by
    intro n
    rw [planarInfty_dist_eq]
    simp only [example43SeqA, example43SeqB, Matrix.cons_val_zero]
    have hx : |(n : ℝ) + 1 - ((n : ℝ) + 2)| = 1 := by
      have : (n : ℝ) + 1 - ((n : ℝ) + 2) = -1 := by ring
      rw [this, abs_neg, abs_one]
    rw [hx]; exact le_max_left _ _
  linarith [ge_of_tendsto' hlim hge]

/-- **Example 43 (part 3)**: $(A, B_1)$ fails property $UC$. -/
theorem not_hasUC_hyperbolaUpper_lowerBranch :
    ¬ HasUC hyperbolaUpperSet hyperbolaLowerBranch :=
  not_hasUC_of_subset_lowerSet example43SeqC_mem setDist_hyperbolaUpper_lowerBranch

/-- **Example 43 ($RUC^*$ property)**: $(A, B_1)$ satisfies restricted property $UC^*$
(Definition 19a and Theorem 30 in `arXiv:2303.05850v2`). -/
theorem hasRUCStar_hyperbolaUpper_lowerBranch :
    HasRUCStar hyperbolaUpperSet hyperbolaLowerBranch :=
  hasBUC_hyperbolaUpper_lowerBranch.hasRUCStar

/-- Separation of $RUC^*$ (and $BUC$) from $UC^*$: $(A, B_1)$ satisfies $RUC^*$ and $BUC$
without satisfying $UC^*$, motivating Definition 19a in `arXiv:2303.05850v2`. -/
theorem not_forall_hasRUCStar_imp_hasUCStar :
    HasRUCStar hyperbolaUpperSet hyperbolaLowerBranch ∧
      ¬ HasUCStar hyperbolaUpperSet hyperbolaLowerBranch :=
  ⟨hasRUCStar_hyperbolaUpper_lowerBranch, fun h ↦ not_hasUC_hyperbolaUpper_lowerBranch h.hasUC⟩

/-- Separation of $BUC$ from $UC^*$: $(A, B_1)$ satisfies $BUC$ without satisfying $UC^*$. -/
theorem not_forall_hasBUC_imp_hasUCStar :
    HasBUC hyperbolaUpperSet hyperbolaLowerBranch ∧
      ¬ HasUCStar hyperbolaUpperSet hyperbolaLowerBranch :=
  ⟨hasBUC_hyperbolaUpper_lowerBranch, fun h ↦ not_hasUC_hyperbolaUpper_lowerBranch h.hasUC⟩

/-- **Example 49 (non-$UC$ property)**: $(A, B)$ fails property $UC$. -/
theorem not_hasUC_hyperbolaUpper_lowerSet :
    ¬ HasUC hyperbolaUpperSet hyperbolaLowerSet :=
  not_hasUC_of_subset_lowerSet (fun n ↦ Or.inl (example43SeqC_mem n))
    setDist_hyperbolaUpper_lowerSet

/-- **Example 49 ($BUC$ property)**: $(A, B)$ satisfies property $BUC$. -/
theorem hasBUC_hyperbolaUpper_lowerSet :
    HasBUC hyperbolaUpperSet hyperbolaLowerSet :=
  isUniformlyConvexSetAbout_hyperbolaUpperSet.hasBUC
    hyperbolaUpperSet_nonempty hyperbolaLowerSet_nonempty

/-- **Example 49 (closedness of $A$)**: $A$ is closed in $(\mathbb{R}^2, \|\cdot\|_\infty)$. -/
theorem isClosed_hyperbolaUpperSet : IsClosed hyperbolaUpperSet := by
  have heq : hyperbolaUpperSet =
      {p : PlanarInfty | 0 ≤ p.ofLp 0} ∩ {p : PlanarInfty | 1 ≤ p.ofLp 0 * p.ofLp 1} := by
    ext p
    rw [mem_hyperbolaUpperSet_iff_mul, mem_inter_iff, mem_ofPred_eq, mem_ofPred_eq]
    refine ⟨fun ⟨hx, hxy⟩ ↦ ⟨hx.le, hxy⟩, fun ⟨hx, hxy⟩ ↦ ⟨?_, hxy⟩⟩
    refine lt_of_le_of_ne hx fun hx0 ↦ ?_
    rw [← hx0, zero_mul] at hxy; linarith
  rw [heq]
  exact (isClosed_le continuous_const continuous_planarInfty_zero).inter
    (isClosed_le continuous_const (continuous_planarInfty_zero.mul continuous_planarInfty_one))

/-- **Example 49 (closedness of $B$)**: $B = B_1 \cup B_2$ is closed in
$(\mathbb{R}^2, \|\cdot\|_\infty)$. -/
theorem isClosed_hyperbolaLowerSet : IsClosed hyperbolaLowerSet := by
  have heq : hyperbolaLowerSet = hyperbolaHalfPlane ∪
      ({p : PlanarInfty | -1 ≤ p.ofLp 0} ∩
        {p : PlanarInfty | (p.ofLp 0 + 1) * (p.ofLp 1 + 1) ≤ 1}) := by
    ext p
    simp only [hyperbolaLowerSet, hyperbolaHalfPlane, mem_union, mem_inter_iff, mem_ofPred_eq]
    rw [mem_hyperbolaLowerBranch_iff_mul]
    constructor
    · rintro (⟨hx, hxy⟩ | hx)
      · exact Or.inr ⟨hx.le, hxy⟩
      · exact Or.inl hx
    · rintro (hx | ⟨hx, hxy⟩)
      · exact Or.inr hx
      · rcases eq_or_lt_of_le hx with hx_eq | hx_lt
        · exact Or.inr (by linarith)
        · exact Or.inl ⟨hx_lt, hxy⟩
  rw [heq]
  refine (isClosed_le continuous_planarInfty_zero continuous_const).union ?_
  refine (isClosed_le continuous_const continuous_planarInfty_zero).inter ?_
  exact isClosed_le
    ((continuous_planarInfty_zero.add continuous_const).mul
      (continuous_planarInfty_one.add continuous_const))
    continuous_const

private lemma disjoint_hyperbolaUpper_lowerSet :
    Disjoint hyperbolaUpperSet hyperbolaLowerSet := by
  rw [Set.disjoint_left]
  intro z hzA hzB
  have hd := one_le_dist_of_mem_hyperbola_sets hzA hzB
  rw [dist_self] at hd; linarith

private lemma example49Map_of_mem_upper {z : PlanarInfty} (hz : z ∈ hyperbolaUpperSet) :
    example49Map z = WithLp.toLp ⊤
      ![-(infDist z hyperbolaUpperCurve / 2), -(infDist z hyperbolaUpperCurve / 2)] := by
  classical
  change (if z ∈ hyperbolaUpperSet then _ else _) = _
  exact ite_eq_left_iff.mpr fun hnot ↦ (hnot hz).elim

private lemma example49Map_of_mem_lower {z : PlanarInfty} (hz : z ∈ hyperbolaLowerSet) :
    example49Map z = WithLp.toLp ⊤
      ![1 + infDist z hyperbolaLowerCurve / 2, 1 + infDist z hyperbolaLowerCurve / 2] := by
  classical
  have hnot : z ∉ hyperbolaUpperSet :=
    Set.disjoint_right.mp disjoint_hyperbolaUpper_lowerSet hz
  change (if z ∈ hyperbolaUpperSet then _ else _) = _
  exact ite_eq_right_iff.mpr fun hmem ↦ (hnot hmem).elim

/-- **Example 49 (cyclic property)**: $T(A) \subseteq B$ and $T(B) \subseteq A$. -/
theorem isCyclicPairMap_example49Map :
    IsCyclicPairMap hyperbolaUpperSet hyperbolaLowerSet example49Map := by
  refine ⟨fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · rw [example49Map_of_mem_upper hz]
    have hd : 0 ≤ infDist z hyperbolaUpperCurve := infDist_nonneg
    by_cases hle : -(infDist z hyperbolaUpperCurve / 2) ≤ -1
    · exact Or.inr hle
    · push Not at hle
      refine Or.inl (mem_hyperbolaLowerBranch_iff_mul.mpr ⟨?_, ?_⟩)
      · simp only [Matrix.cons_val_zero]; exact hle
      · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; nlinarith
  · rw [example49Map_of_mem_lower hz]
    have hd : 0 ≤ infDist z hyperbolaLowerCurve := infDist_nonneg
    refine mem_hyperbolaUpperSet_iff_mul.mpr ⟨?_, ?_⟩
    · simp only [Matrix.cons_val_zero]; linarith
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; nlinarith

private lemma exists_upperCurve_witness {a : PlanarInfty} (ha : a ∈ hyperbolaUpperSet) :
    ∃ t : ℝ, 0 ≤ t ∧
      WithLp.toLp ⊤ ![a.ofLp 0 - t, a.ofLp 1 - t] ∈ hyperbolaUpperCurve ∧
      infDist a hyperbolaUpperCurve ≤ t := by
  rw [mem_hyperbolaUpperSet_iff_mul] at ha
  set xa : ℝ := a.ofLp 0
  set ya : ℝ := a.ofLp 1
  have hya : 0 < ya := by nlinarith [ha.1, ha.2]
  set tmax : ℝ := min xa ya
  have htmax_nonneg : 0 ≤ tmax := le_min ha.1.le hya.le
  let f : ℝ → ℝ := fun t ↦ (xa - t) * (ya - t) - 1
  have hf_cont : ContinuousOn f (Icc 0 tmax) :=
    ((continuous_const.sub continuous_id).mul (continuous_const.sub continuous_id)).sub
      continuous_const |>.continuousOn
  have hf_tmax : f tmax ≤ 0 := by
    dsimp [f, tmax]
    rcases min_cases xa ya with ⟨hmin, _⟩ | ⟨hmin, _⟩
    · rw [hmin, sub_self, zero_mul]; norm_num
    · rw [hmin, sub_self, mul_zero]; norm_num
  obtain ⟨t, ht_mem, ht_eq⟩ :=
    intermediate_value_Icc' htmax_nonneg hf_cont ⟨hf_tmax, by dsimp [f]; linarith [ha.2]⟩
  have hprod : (xa - t) * (ya - t) = 1 := by dsimp [f] at ht_eq; linarith
  have hxa_t_nonneg : 0 ≤ xa - t := sub_nonneg.mpr (ht_mem.2.trans (min_le_left _ _))
  have hxa_t_pos : 0 < xa - t := lt_of_le_of_ne hxa_t_nonneg fun h0 ↦ by
    rw [← h0, zero_mul] at hprod; norm_num at hprod
  set a' : PlanarInfty := WithLp.toLp ⊤ ![xa - t, ya - t]
  have ha'_mem : a' ∈ hyperbolaUpperCurve := by
    simp only [a', hyperbolaUpperCurve, mem_ofPred_eq, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    refine ⟨hxa_t_pos, ?_⟩
    calc ya - t = (xa - t)⁻¹ * ((xa - t) * (ya - t)) :=
          (inv_mul_cancel_left₀ hxa_t_pos.ne' _).symm
      _ = (xa - t)⁻¹ := by rw [hprod, mul_one]
  have hdist_aa' : dist a a' = t := by
    rw [planarInfty_dist_eq]
    simp only [a', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hx : a.ofLp 0 - (xa - t) = t := by dsimp [xa]; ring
    have hy : a.ofLp 1 - (ya - t) = t := by dsimp [ya]; ring
    rw [hx, hy, abs_of_nonneg ht_mem.1, max_self]
  exact ⟨t, ht_mem.1, ha'_mem, (infDist_le_dist_of_mem ha'_mem).trans_eq hdist_aa'⟩

private lemma exists_lowerCurve_witness {b : PlanarInfty} (hb : b ∈ hyperbolaLowerSet) :
    ∃ s : ℝ, 0 ≤ s ∧
      WithLp.toLp ⊤ ![b.ofLp 0 + s, b.ofLp 1 + s] ∈ hyperbolaLowerCurve ∧
      infDist b hyperbolaLowerCurve ≤ s := by
  set xb : ℝ := b.ofLp 0
  set yb : ℝ := b.ofLp 1
  set s₀ : ℝ := max 0 (-(xb + 1))
  set s₁ : ℝ := s₀ + |xb| + |yb| + 2
  have hs₀_nonneg : 0 ≤ s₀ := le_max_left _ _
  have hs₀_le_s₁ : s₀ ≤ s₁ := by dsimp [s₁]; linarith [abs_nonneg xb, abs_nonneg yb]
  let g : ℝ → ℝ := fun s ↦ (xb + s + 1) * (yb + s + 1) - 1
  have hg_cont : ContinuousOn g (Icc s₀ s₁) :=
    (((continuous_const.add continuous_id).add continuous_const).mul
      ((continuous_const.add continuous_id).add continuous_const)).sub
      continuous_const |>.continuousOn
  have hg_s₀ : g s₀ ≤ 0 := by
    dsimp [g, s₀]
    rcases max_cases (0 : ℝ) (-(xb + 1)) with ⟨hs₀, _⟩ | ⟨hs₀, _⟩
    · rw [hs₀, add_zero]
      rcases hb with hb1 | hb2
      · rw [mem_hyperbolaLowerBranch_iff_mul] at hb1; linarith [hb1.2]
      · change xb ≤ -1 at hb2
        rw [show xb + 1 = 0 by linarith, zero_mul]; norm_num
    · rw [hs₀, show xb + -(xb + 1) + 1 = 0 by ring, zero_mul]; norm_num
  have hg_s₁ : 0 ≤ g s₁ := by
    dsimp [g, s₁]
    have hx_ge : 1 ≤ xb + (s₀ + |xb| + |yb| + 2) + 1 := by linarith [neg_abs_le xb, abs_nonneg yb]
    have hy_ge : 1 ≤ yb + (s₀ + |xb| + |yb| + 2) + 1 := by linarith [neg_abs_le yb, abs_nonneg xb]
    nlinarith
  obtain ⟨s, hs_mem, hs_eq⟩ := intermediate_value_Icc hs₀_le_s₁ hg_cont ⟨hg_s₀, hg_s₁⟩
  have hs_nonneg : 0 ≤ s := hs₀_nonneg.trans hs_mem.1
  have hprod : (xb + s + 1) * (yb + s + 1) = 1 := by dsimp [g] at hs_eq; linarith
  have hxb_s_nonneg : 0 ≤ xb + s + 1 := by
    linarith [le_max_right (0 : ℝ) (-(xb + 1)), hs_mem.1]
  have hxb_s_pos : 0 < xb + s + 1 := lt_of_le_of_ne hxb_s_nonneg fun h0 ↦ by
    rw [← h0, zero_mul] at hprod; norm_num at hprod
  set b' : PlanarInfty := WithLp.toLp ⊤ ![xb + s, yb + s]
  have hb'_mem : b' ∈ hyperbolaLowerCurve := by
    simp only [b', hyperbolaLowerCurve, mem_ofPred_eq, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    refine ⟨by linarith, ?_⟩
    have hyb1 : yb + s + 1 = (xb + s + 1)⁻¹ := by
      calc yb + s + 1 = (xb + s + 1)⁻¹ * ((xb + s + 1) * (yb + s + 1)) :=
            (inv_mul_cancel_left₀ hxb_s_pos.ne' _).symm
        _ = (xb + s + 1)⁻¹ := by rw [hprod, mul_one]
    linarith
  have hdist_bb' : dist b b' = s := by
    rw [planarInfty_dist_eq]
    simp only [b', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hx : b.ofLp 0 - (xb + s) = -s := by dsimp [xb]; ring
    have hy : b.ofLp 1 - (yb + s) = -s := by dsimp [yb]; ring
    rw [hx, hy, abs_neg, abs_of_nonneg hs_nonneg, max_self]
  exact ⟨s, hs_nonneg, hb'_mem, (infDist_le_dist_of_mem hb'_mem).trans_eq hdist_bb'⟩

/-- **Example 49 (key distance inequality, equation (993))**: for all $a \in A$ and $b \in B$,
$\mathrm{dist}(a, \overline{A}) + \mathrm{dist}(A, B) + \mathrm{dist}(b, \overline{B}) \le
\|a - b\|_\infty$. -/
theorem infDist_add_setDist_add_infDist_le_dist {a b : PlanarInfty}
    (ha : a ∈ hyperbolaUpperSet) (hb : b ∈ hyperbolaLowerSet) :
    infDist a hyperbolaUpperCurve + setDist hyperbolaUpperSet hyperbolaLowerSet +
      infDist b hyperbolaLowerCurve ≤ dist a b := by
  obtain ⟨t, ht_nonneg, ha'_curve, hda⟩ := exists_upperCurve_witness ha
  obtain ⟨s, hs_nonneg, hb'_curve, hdb⟩ := exists_lowerCurve_witness hb
  rcases ha'_curve with ⟨hxa_t_pos, hya_t_eq⟩
  rcases hb'_curve with ⟨hxb_s_gt, hyb_s_eq⟩
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] at hxa_t_pos hya_t_eq hxb_s_gt hyb_s_eq
  have hprod_a : (a.ofLp 0 - t) * (a.ofLp 1 - t) = 1 := by
    rw [hya_t_eq, mul_inv_cancel₀ hxa_t_pos.ne']
  have hxb_s_pos : 0 < b.ofLp 0 + s + 1 := by linarith
  have hprod_b : (b.ofLp 0 + s + 1) * (b.ofLp 1 + s + 1) = 1 := by
    rw [show b.ofLp 1 + s + 1 = (b.ofLp 0 + s + 1)⁻¹ by linarith, mul_inv_cancel₀ hxb_s_pos.ne']
  have hts_dist : t + 1 + s ≤ dist a b := by
    rw [planarInfty_dist_eq]
    by_cases hx_gap : 1 ≤ (a.ofLp 0 - t) - (b.ofLp 0 + s)
    · refine le_max_of_le_left ?_
      rw [abs_of_nonneg (by linarith)]; linarith
    · push Not at hx_gap
      have hya_t_pos : 0 < a.ofLp 1 - t := by nlinarith
      have hy_gap : 1 ≤ (a.ofLp 1 - t) - (b.ofLp 1 + s) := by nlinarith
      refine le_max_of_le_right ?_
      rw [abs_of_nonneg (by linarith)]; linarith
  rw [setDist_hyperbolaUpper_lowerSet]; linarith

/-- **Example 49 (cyclic contraction)**: $T$ is a cyclic contraction on $(A, B)$ with
contraction factor $k = 1/2$. -/
theorem isCyclicContraction_example49Map :
    IsCyclicContraction hyperbolaUpperSet hyperbolaLowerSet (1 / 2) example49Map := by
  refine ⟨isCyclicPairMap_example49Map, by norm_num, by norm_num, fun a ha b hb ↦ ?_⟩
  rw [example49Map_of_mem_upper ha, example49Map_of_mem_lower hb, planarInfty_dist_eq]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, max_self]
  have hda : 0 ≤ infDist a hyperbolaUpperCurve := infDist_nonneg
  have hdb : 0 ≤ infDist b hyperbolaLowerCurve := infDist_nonneg
  have hneg : -(infDist a hyperbolaUpperCurve / 2) - (1 + infDist b hyperbolaLowerCurve / 2) =
      -(1 + infDist a hyperbolaUpperCurve / 2 + infDist b hyperbolaLowerCurve / 2) := by ring
  rw [hneg, abs_neg, abs_of_nonneg (by linarith)]
  have hkey := infDist_add_setDist_add_infDist_le_dist ha hb
  rw [setDist_hyperbolaUpper_lowerSet] at hkey ⊢
  linarith

/-- **Example 49 (best proximity point)**: $(1, 1) \in A$ is a best proximity point of $T$ with
respect to $(A, B)$. -/
theorem isBestProximityPt_example49Map :
    IsBestProximityPt hyperbolaUpperSet hyperbolaLowerSet example49Map
      (WithLp.toLp ⊤ ![(1 : ℝ), 1]) := by
  refine ⟨one_one_mem_hyperbolaUpperSet, ?_⟩
  rw [example49Map_of_mem_upper one_one_mem_hyperbolaUpperSet,
    infDist_zero_of_mem one_one_mem_hyperbolaUpperCurve, setDist_hyperbolaUpper_lowerSet,
    planarInfty_dist_eq]
  simp

/-- **Example 49 (uniqueness of best proximity point)**: $(1, 1) \in A$ is the unique best
proximity point of $T$ with respect to $(A, B)$. -/
theorem unique_bestProximityPt_example49Map {z : PlanarInfty}
    (hz : IsBestProximityPt hyperbolaUpperSet hyperbolaLowerSet example49Map z) :
    z = WithLp.toLp ⊤ ![(1 : ℝ), 1] := by
  rcases hz with ⟨hzA, hdist⟩
  rw [example49Map_of_mem_upper hzA, setDist_hyperbolaUpper_lowerSet, planarInfty_dist_eq] at hdist
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, sub_neg_eq_add] at hdist
  have hd : 0 ≤ infDist z hyperbolaUpperCurve := infDist_nonneg
  have hzA' := mem_hyperbolaUpperSet_iff_mul.mp hzA
  have hz1_pos : 0 < z.ofLp 1 := by nlinarith [hzA'.1, hzA'.2]
  have h0_le : z.ofLp 0 + infDist z hyperbolaUpperCurve / 2 ≤ 1 := by
    have h := (le_max_left _ _).trans_eq hdist
    rwa [abs_of_nonneg (by linarith)] at h
  have h1_le : z.ofLp 1 + infDist z hyperbolaUpperCurve / 2 ≤ 1 := by
    have h := (le_max_right _ _).trans_eq hdist
    rwa [abs_of_nonneg (by linarith)] at h
  have hz0_le1 : z.ofLp 0 ≤ 1 := by linarith
  have hz1_le1 : z.ofLp 1 ≤ 1 := by linarith
  have hz0_eq1 : z.ofLp 0 = 1 := by nlinarith [hzA'.1, hzA'.2]
  have hz1_eq1 : z.ofLp 1 = 1 := by nlinarith [hzA'.1, hzA'.2]
  exact planarInfty_ext hz0_eq1 hz1_eq1

end Example43And49

end Papers.arxiv_2303_05850
