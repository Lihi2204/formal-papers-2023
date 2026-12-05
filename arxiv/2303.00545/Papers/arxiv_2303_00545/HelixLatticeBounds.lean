module

/- Source paper attribution (adapted work): Jack Dalton and Ognian Trifonov,
"Lattice Points Close to a Helix", arXiv:2303.00545 (2023-03-01),
https://arxiv.org/abs/2303.00545. Copyright (c) 2023 Jack Dalton and Ognian Trifonov.
Licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
https://creativecommons.org/licenses/by/4.0/legalcode). Provided without warranties (Section 5).
Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
No endorsement by the original authors or licensors is implied. -/

public import PaperLib.Geometry.DifferentialGeometry.FundamentalTheorem
public import PaperLib.GroupTheory.ArithmeticLattice.EuclideanLattice
public import Papers.arxiv_2303_00545.AffineLattice

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Helix Lattice-Point Lower Bounds

This module formalizes Section 3 of Dalton and Trifonov, *Lattice Points Close to a Helix*
(`arXiv:2303.00545`): the lower bounds on three affine-lattice points on a helix
(Theorem `\ref{on}`), the specialization to the standard integer lattice $\mathbb{Z}^3$
(Corollary `\ref{cor:1}`), and the repaired form of the main theorem for lattice points within
$\delta$ of a helix (Theorem `\ref{main}`).

## Main declarations

- `Papers.arxiv_2303_00545.infDist_range_helix_le_iff`: metric equivalence between
  `Metric.infDist p (Set.range γ) ≤ δ` and `∃ s : ℝ, dist p (γ s) ≤ δ` for a unit-speed helix
  with nonzero torsion (using `InnerProductGeometry.IsUnitSpeedHelix.isClosed_range`).
- `Papers.arxiv_2303_00545.helix_on_affineLattice_lower_bound`: Theorem `\ref{on}` (chord and
  arclength lower bounds for three affine-lattice points lying on a helix of curvature $\kappa > 0$
  and torsion $\tau > 0$).
- `Papers.arxiv_2303_00545.helix_on_stdIntLattice_lower_bound`: Corollary `\ref{cor:1}` (lower
  bound $1.1\kappa^{-1/3}$ on the maximal pairwise distance of three $\mathbb{Z}^3$-lattice points
  on a helix satisfying $\tau\kappa^{1/3} \ge 0.4(\kappa^2 + \tau^2)$).
- `Papers.arxiv_2303_00545.helix_close_affineLattice_lower_bound`,
  `Papers.arxiv_2303_00545.helix_close_affineLattice_lower_bound_of_exists`,
  `Papers.arxiv_2303_00545.helix_close_stdIntLattice_lower_bound`: repaired Theorem `\ref{main}`
  with the dimensionally consistent middle $\delta$-threshold
  $\frac{4\mathcal{D}_{\mathcal{L}}^2\kappa^2}{11\pi^3\sqrt{\kappa^2+\tau^2}}$.

## Source correspondence

- `main.tex`:
  - Theorem `\ref{on}` (lines 488–597):
    `Papers.arxiv_2303_00545.helix_on_affineLattice_lower_bound`.
  - Corollary `\ref{cor:1}` (lines 186–190, 600–606):
    `Papers.arxiv_2303_00545.helix_on_stdIntLattice_lower_bound`.
  - Theorem `\ref{main}` (lines 177–182, 610–755, repaired middle $\delta$-bound):
    `Papers.arxiv_2303_00545.helix_close_affineLattice_lower_bound`,
    `Papers.arxiv_2303_00545.helix_close_affineLattice_lower_bound_of_exists`,
    `Papers.arxiv_2303_00545.helix_close_stdIntLattice_lower_bound`.

## Formalization Notes

In `main.tex`, Theorem `\ref{main}` (lines 177–182) states the
middle upper bound on $\delta$ as $\frac{\mathcal{D}_{\mathcal{L}}^2}{11\pi^3}(\kappa^2 + \tau^2)$,
which omits the factor $a^4$ at line 652 and inverts $(a^2 + b^2)^{1/2}$ at line 679. The
formalization proves the sharp repaired bound with middle term
$\frac{4\mathcal{D}_{\mathcal{L}}^2\kappa^2}{11\pi^3\sqrt{\kappa^2 + \tau^2}}$; explicit
counterexamples to the un-repaired statement are formalized in `MainTheoremErrata.lean`.
-/

public section

namespace Papers.arxiv_2303_00545

open InnerProductGeometry PaperLib Set WithLp
open scoped EuclideanSpace RealInnerProductSpace

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### Metric Distance to a Closed Helix and Shared Analytic Helpers -/

/-- Because the image of a unit-speed helix $\gamma$ with torsion $\tau \neq 0$ is closed and
nonempty in $\mathbb{R}^3$, `Metric.infDist p (Set.range γ) ≤ δ` holds if and only if some point
`γ s` lies within distance `δ` of `p`. -/
theorem infDist_range_helix_le_iff {γ : ℝ → ℝ³} {κ τ δ : ℝ}
    (hγ : IsUnitSpeedHelix γ κ τ) (hτ : τ ≠ 0) (p : ℝ³) :
    Metric.infDist p (Set.range γ) ≤ δ ↔ ∃ s : ℝ, dist p (γ s) ≤ δ := by
  constructor
  · intro hinf
    obtain ⟨q, ⟨s, rfl⟩, hq⟩ :=
      (hγ.isClosed_range hτ).exists_infDist_eq_dist (Set.range_nonempty γ) p
    exact ⟨s, hq ▸ hinf⟩
  · rintro ⟨s, hs⟩
    exact (Metric.infDist_le_dist_of_mem (Set.mem_range_self s)).trans hs

private lemma exists_ordered_triple_of_ne {A₀ A₁ A₂ : ℝ³} {t₀ t₁ t₂ : ℝ}
    (h01 : t₀ ≠ t₁) (h12 : t₁ ≠ t₂) (h02 : t₀ ≠ t₂) :
    ∃ (P₀ P₁ P₂ : ℝ³) (s₀ s₁ s₂ : ℝ),
      s₀ < s₁ ∧ s₁ < s₂ ∧
      ((P₀ = A₀ ∧ s₀ = t₀) ∨ (P₀ = A₁ ∧ s₀ = t₁) ∨ (P₀ = A₂ ∧ s₀ = t₂)) ∧
      ((P₁ = A₀ ∧ s₁ = t₀) ∨ (P₁ = A₁ ∧ s₁ = t₁) ∨ (P₁ = A₂ ∧ s₁ = t₂)) ∧
      ((P₂ = A₀ ∧ s₂ = t₀) ∨ (P₂ = A₁ ∧ s₂ = t₁) ∨ (P₂ = A₂ ∧ s₂ = t₂)) ∧
      dist P₀ P₂ ≤ max (dist A₀ A₁) (max (dist A₁ A₂) (dist A₀ A₂)) := by
  rcases lt_or_gt_of_ne h01 with ht01 | ht10
  · rcases lt_or_gt_of_ne h12 with ht12 | ht21
    · exact ⟨A₀, A₁, A₂, t₀, t₁, t₂, ht01, ht12, .inl ⟨rfl, rfl⟩,
        .inr (.inl ⟨rfl, rfl⟩), .inr (.inr ⟨rfl, rfl⟩), le_max_of_le_right (le_max_right _ _)⟩
    · rcases lt_or_gt_of_ne h02 with ht02 | ht20
      · exact ⟨A₀, A₂, A₁, t₀, t₂, t₁, ht02, ht21, .inl ⟨rfl, rfl⟩,
          .inr (.inr ⟨rfl, rfl⟩), .inr (.inl ⟨rfl, rfl⟩), le_max_left _ _⟩
      · exact ⟨A₂, A₀, A₁, t₂, t₀, t₁, ht20, ht01, .inr (.inr ⟨rfl, rfl⟩),
          .inl ⟨rfl, rfl⟩, .inr (.inl ⟨rfl, rfl⟩),
          by rw [dist_comm A₂ A₁]; exact le_max_of_le_right (le_max_left _ _)⟩
  · rcases lt_or_gt_of_ne h02 with ht02 | ht20
    · exact ⟨A₁, A₀, A₂, t₁, t₀, t₂, ht10, ht02, .inr (.inl ⟨rfl, rfl⟩),
        .inl ⟨rfl, rfl⟩, .inr (.inr ⟨rfl, rfl⟩), le_max_of_le_right (le_max_left _ _)⟩
    · rcases lt_or_gt_of_ne h12 with ht12 | ht21
      · exact ⟨A₁, A₂, A₀, t₁, t₂, t₀, ht12, ht20, .inr (.inl ⟨rfl, rfl⟩),
          .inr (.inr ⟨rfl, rfl⟩), .inl ⟨rfl, rfl⟩,
          by rw [dist_comm A₁ A₀]; exact le_max_left _ _⟩
      · exact ⟨A₂, A₁, A₀, t₂, t₁, t₀, ht21, ht10, .inr (.inr ⟨rfl, rfl⟩),
          .inr (.inl ⟨rfl, rfl⟩), .inl ⟨rfl, rfl⟩,
          by rw [dist_comm A₂ A₀]; exact le_max_of_le_right (le_max_right _ _)⟩

private lemma helix_param_inv {κ τ : ℝ} (hkt : 0 < κ ^ 2 + τ ^ 2) :
    (κ / (κ ^ 2 + τ ^ 2)) ^ 2 + (τ / (κ ^ 2 + τ ^ 2)) ^ 2 = (κ ^ 2 + τ ^ 2)⁻¹ ∧
      √((κ / (κ ^ 2 + τ ^ 2)) ^ 2 + (τ / (κ ^ 2 + τ ^ 2)) ^ 2) = (√(κ ^ 2 + τ ^ 2))⁻¹ := by
  have hab_sq : (κ / (κ ^ 2 + τ ^ 2)) ^ 2 + (τ / (κ ^ 2 + τ ^ 2)) ^ 2 = (κ ^ 2 + τ ^ 2)⁻¹ := by
    field_simp [hkt.ne']
  exact ⟨hab_sq, by rw [hab_sq, Real.sqrt_inv]⟩

private lemma helix_steps_pos {κ τ s₀ s₁ s₂ : ℝ} (hkt : 0 < κ ^ 2 + τ ^ 2)
    (hs₀₁ : s₀ < s₁) (hs₁₂ : s₁ < s₂) :
    let r := √((κ / (κ ^ 2 + τ ^ 2)) ^ 2 + (τ / (κ ^ 2 + τ ^ 2)) ^ 2)
    let h₁ := s₁ / r - s₀ / r
    let h₂ := s₂ / r - s₁ / r
    0 < h₁ ∧ 0 < h₂ ∧ h₁ + h₂ = (s₂ - s₀) * √(κ ^ 2 + τ ^ 2) := by
  intro r h₁ h₂
  obtain ⟨_, hsqrt_ab⟩ := helix_param_inv hkt
  have hr_pos : 0 < r := by dsimp [r]; rw [hsqrt_ab]; positivity
  refine ⟨?_, ?_, ?_⟩
  · change 0 < s₁ / r - s₀ / r
    rw [← sub_div]
    exact div_pos (sub_pos.mpr hs₀₁) hr_pos
  · change 0 < s₂ / r - s₁ / r
    rw [← sub_div]
    exact div_pos (sub_pos.mpr hs₁₂) hr_pos
  · change (s₁ / r - s₀ / r) + (s₂ / r - s₁ / r) = (s₂ - s₀) * √(κ ^ 2 + τ ^ 2)
    have hr_inv : r = (√(κ ^ 2 + τ ^ 2))⁻¹ := hsqrt_ab
    rw [hr_inv, div_inv_eq_mul, div_inv_eq_mul, div_inv_eq_mul]
    ring

private lemma two_div_pi_mul_arclength_le_dist {γ : ℝ → ℝ³} {κ τ s₀ s₂ : ℝ}
    (hγ : IsUnitSpeedHelix γ κ τ) (hs₀₂ : s₀ < s₂)
    (hle : (s₂ - s₀) * √(κ ^ 2 + τ ^ 2) ≤ Real.pi) :
    2 / Real.pi * (s₂ - s₀) ≤ dist (γ s₀) (γ s₂) := by
  have hκ := (isUnitSpeedHelix_iff.mp hγ).1
  have hkt : 0 < κ ^ 2 + τ ^ 2 := by positivity
  let a := κ / (κ ^ 2 + τ ^ 2)
  let b := τ / (κ ^ 2 + τ ^ 2)
  obtain ⟨hab_sq, hsqrt_ab⟩ := helix_param_inv hkt
  obtain ⟨_, _, hd02⟩ := helix_dist_sq_eq (s₀ := s₀) (s₁ := s₀) (s₂ := s₂) hγ
  let t₀ := s₀ / √(a ^ 2 + b ^ 2)
  let t₂ := s₂ / √(a ^ 2 + b ^ 2)
  let h := t₂ - t₀
  have hh_eq : h = (s₂ - s₀) * √(κ ^ 2 + τ ^ 2) := by
    change s₂ / √(a ^ 2 + b ^ 2) - s₀ / √(a ^ 2 + b ^ 2) = _
    dsimp [a, b]
    rw [← sub_div, hsqrt_ab, div_inv_eq_mul]
  have hh_pos : 0 < h := by
    rw [hh_eq]
    exact mul_pos (sub_pos.mpr hs₀₂) (Real.sqrt_pos.mpr hkt)
  have hh_le : h ≤ Real.pi := hh_eq ▸ hle
  have hsin : h / Real.pi ≤ Real.sin (h / 2) := by
    have hs := two_div_pi_mul_le_sin (x := h / 2) (by linarith) (by linarith)
    linarith [show 2 / Real.pi * (h / 2) = h / Real.pi by ring]
  have hsin_sq : (h / Real.pi) ^ 2 ≤ Real.sin (h / 2) ^ 2 := by
    exact sq_le_sq' (by linarith [div_nonneg hh_pos.le Real.pi_pos.le]) hsin
  have hpi4 : 4 / Real.pi ^ 2 ≤ 1 := by
    rw [div_le_one (pow_pos Real.pi_pos 2)]
    nlinarith [Real.two_le_pi]
  have hd_eq : dist (γ s₀) (γ s₂) ^ 2 = 4 * a ^ 2 * Real.sin (h / 2) ^ 2 + b ^ 2 * h ^ 2 := by
    simpa [a, b, t₀, t₂, h] using hd02
  have hsq_le : (2 / Real.pi * (s₂ - s₀)) ^ 2 ≤ dist (γ s₀) (γ s₂) ^ 2 := by
    have hs_eq : (s₂ - s₀) ^ 2 = (a ^ 2 + b ^ 2) * h ^ 2 := by
      have hs' : s₂ - s₀ = h / √(κ ^ 2 + τ ^ 2) := by
        rw [hh_eq, mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr hkt).ne']
      dsimp [a, b]
      rw [hs', div_pow, Real.sq_sqrt hkt.le, hab_sq]
      ring
    have h4a : 4 * a ^ 2 * (h / Real.pi) ^ 2 ≤ 4 * a ^ 2 * Real.sin (h / 2) ^ 2 :=
      mul_le_mul_of_nonneg_left hsin_sq (by positivity)
    have h4b : 4 / Real.pi ^ 2 * (b ^ 2 * h ^ 2) ≤ 1 * (b ^ 2 * h ^ 2) :=
      mul_le_mul_of_nonneg_right hpi4 (by positivity)
    calc
      (2 / Real.pi * (s₂ - s₀)) ^ 2 = 4 / Real.pi ^ 2 * ((a ^ 2 + b ^ 2) * h ^ 2) := by
        rw [mul_pow, hs_eq]
        ring
      _ = 4 * a ^ 2 * (h / Real.pi) ^ 2 + 4 / Real.pi ^ 2 * (b ^ 2 * h ^ 2) := by ring
      _ ≤ 4 * a ^ 2 * Real.sin (h / 2) ^ 2 + b ^ 2 * h ^ 2 := by linarith
      _ = dist (γ s₀) (γ s₂) ^ 2 := hd_eq.symm
  exact (sq_le_sq₀ (by positivity) dist_nonneg).mp hsq_le

private lemma helix_terms_sum_lt {a b h₁ h₂ : ℝ} (ha_pos : 0 < a) (hb_pos : 0 < b)
    (hh₁_pos : 0 < h₁) (hh₂_pos : 0 < h₂) (hh_lt : h₁ + h₂ < Real.pi) :
    let T₁ := 16 * a ^ 4 * Real.sin (h₁ / 2) ^ 2 * Real.sin (h₂ / 2) ^ 2 *
      Real.sin ((h₁ + h₂) / 2) ^ 2
    let T₂ := a ^ 2 * b ^ 2 * h₁ ^ 2 * h₂ ^ 2 *
      (Real.sin (h₂ / 2) / (h₂ / 2) - Real.sin (h₁ / 2) / (h₁ / 2)) ^ 2
    let T₃ := 16 * a ^ 2 * b ^ 2 * h₁ * h₂ * Real.sin (h₁ / 2) * Real.sin (h₂ / 2) *
      Real.sin ((h₁ + h₂) / 4) ^ 2
    0 < T₁ ∧ 0 ≤ T₂ ∧ 0 < T₃ ∧ T₁ + T₂ + T₃ < (h₁ + h₂) ^ 6 * a ^ 2 * ((a ^ 2 + b ^ 2) / 50) := by
  intro T₁ T₂ T₃
  have hh_pos : 0 < h₁ + h₂ := add_pos hh₁_pos hh₂_pos
  have hsin1_pos : 0 < Real.sin (h₁ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hsin2_pos : 0 < Real.sin (h₂ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hsin12_pos : 0 < Real.sin ((h₁ + h₂) / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hsinq_pos : 0 < Real.sin ((h₁ + h₂) / 4) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hT1_pos : 0 < T₁ := by dsimp [T₁]; positivity
  have hT2_nonneg : 0 ≤ T₂ := by dsimp [T₂]; positivity
  have hT3_pos : 0 < T₃ := by dsimp [T₃]; positivity
  have hprod_le : 16 * h₁ ^ 2 * h₂ ^ 2 ≤ (h₁ + h₂) ^ 4 := by
    have h4 : 4 * (h₁ * h₂) ≤ (h₁ + h₂) ^ 2 := by nlinarith [sq_nonneg (h₁ - h₂)]
    have hsq : (4 * (h₁ * h₂)) ^ 2 ≤ ((h₁ + h₂) ^ 2) ^ 2 :=
      sq_le_sq' (by linarith [mul_nonneg hh₁_pos.le hh₂_pos.le]) h4
    linarith
  have hsin_sq_le : ∀ x : ℝ, Real.sin x ^ 2 ≤ x ^ 2 := fun x ↦ by
    rw [← sq_abs (Real.sin x), ← sq_abs x]
    exact sq_le_sq' (by linarith [abs_nonneg (Real.sin x), Real.abs_sin_le_abs (x := x)])
      (Real.abs_sin_le_abs (x := x))
  have hT1_le : T₁ ≤ a ^ 4 * (h₁ + h₂) ^ 6 / 64 := by
    have hs1 : Real.sin (h₁ / 2) ^ 2 ≤ (h₁ / 2) ^ 2 := hsin_sq_le (h₁ / 2)
    have hs2 : Real.sin (h₂ / 2) ^ 2 ≤ (h₂ / 2) ^ 2 := hsin_sq_le (h₂ / 2)
    have hs12 : Real.sin ((h₁ + h₂) / 2) ^ 2 ≤ ((h₁ + h₂) / 2) ^ 2 :=
      hsin_sq_le ((h₁ + h₂) / 2)
    have hm1 : 16 * a ^ 4 * (Real.sin (h₁ / 2) ^ 2 * Real.sin (h₂ / 2) ^ 2) ≤
        16 * a ^ 4 * ((h₁ / 2) ^ 2 * (h₂ / 2) ^ 2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hs1 hs2 (sq_nonneg _) (sq_nonneg _)) (by positivity)
    have hm2 : T₁ ≤ 16 * a ^ 4 * ((h₁ / 2) ^ 2 * (h₂ / 2) ^ 2) * ((h₁ + h₂) / 2) ^ 2 := by
      dsimp [T₁]
      rw [mul_assoc (16 * a ^ 4)]
      exact mul_le_mul hm1 hs12 (sq_nonneg _) (by positivity)
    have hm4 : a ^ 4 * (16 * h₁ ^ 2 * h₂ ^ 2) * (h₁ + h₂) ^ 2 / 64 ≤
        a ^ 4 * (h₁ + h₂) ^ 4 * (h₁ + h₂) ^ 2 / 64 :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hprod_le (pow_nonneg ha_pos.le 4)) (sq_nonneg _))
        (by norm_num)
    linarith [show 16 * a ^ 4 * ((h₁ / 2) ^ 2 * (h₂ / 2) ^ 2) * ((h₁ + h₂) / 2) ^ 2 =
      a ^ 4 * (16 * h₁ ^ 2 * h₂ ^ 2) * (h₁ + h₂) ^ 2 / 64 by ring,
      show a ^ 4 * (h₁ + h₂) ^ 4 * (h₁ + h₂) ^ 2 / 64 = a ^ 4 * (h₁ + h₂) ^ 6 / 64 by ring]
  have hT2_le : T₂ ≤ a ^ 2 * b ^ 2 * Real.pi ^ 2 * (h₁ + h₂) ^ 6 / 2304 := by
    have hsinc := sinc_half_sub_sq_le ⟨hh₁_pos, by linarith⟩ ⟨hh₂_pos, by linarith⟩
    have hmax_le : max h₁ h₂ ≤ h₁ + h₂ := max_le (by linarith) (by linarith)
    have hmax_sq : (max h₁ h₂) ^ 2 ≤ (h₁ + h₂) ^ 2 :=
      sq_le_sq' (by linarith [le_max_left h₁ h₂]) hmax_le
    have hdiff_sq : (h₁ - h₂) ^ 2 ≤ (h₁ + h₂) ^ 2 := by
      have h0 : 0 ≤ 4 * h₁ * h₂ := by positivity
      linarith [show (h₁ + h₂) ^ 2 - (h₁ - h₂) ^ 2 = 4 * h₁ * h₂ by ring]
    have hsinc' :
        (Real.sin (h₂ / 2) / (h₂ / 2) - Real.sin (h₁ / 2) / (h₁ / 2)) ^ 2 ≤
          (h₁ + h₂) ^ 4 / 144 := by
      have : (max h₁ h₂) ^ 2 / 144 * (h₁ - h₂) ^ 2 ≤ (h₁ + h₂) ^ 2 / 144 * (h₁ + h₂) ^ 2 :=
        mul_le_mul (div_le_div_of_nonneg_right hmax_sq (by norm_num)) hdiff_sq
          (sq_nonneg _) (by positivity)
      linarith
    have hm1 : T₂ ≤ a ^ 2 * b ^ 2 * h₁ ^ 2 * h₂ ^ 2 * ((h₁ + h₂) ^ 4 / 144) :=
      mul_le_mul_of_nonneg_left hsinc' (by positivity)
    have hm3 : a ^ 2 * b ^ 2 * (16 * h₁ ^ 2 * h₂ ^ 2) * (h₁ + h₂) ^ 4 / 2304 ≤
        a ^ 2 * b ^ 2 * (h₁ + h₂) ^ 4 * (h₁ + h₂) ^ 4 / 2304 := by
      have h16 := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hprod_le (pow_nonneg hh_pos.le 4))
        (show 0 ≤ a ^ 2 * b ^ 2 by positivity)
      linarith
    have hpi_sq : (h₁ + h₂) ^ 2 ≤ Real.pi ^ 2 :=
      sq_le_sq' (by linarith [Real.pi_pos]) hh_lt.le
    have hpow8 : (h₁ + h₂) ^ 8 ≤ Real.pi ^ 2 * (h₁ + h₂) ^ 6 := by
      have := mul_le_mul_of_nonneg_right hpi_sq (pow_nonneg hh_pos.le 6)
      linarith [show (h₁ + h₂) ^ 2 * (h₁ + h₂) ^ 6 = (h₁ + h₂) ^ 8 by ring]
    have hm4 := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hpow8 (show 0 ≤ a ^ 2 * b ^ 2 by positivity))
      (by norm_num : (0 : ℝ) ≤ 2304)
    linarith [show a ^ 2 * b ^ 2 * h₁ ^ 2 * h₂ ^ 2 * ((h₁ + h₂) ^ 4 / 144) =
      a ^ 2 * b ^ 2 * (16 * h₁ ^ 2 * h₂ ^ 2) * (h₁ + h₂) ^ 4 / 2304 by ring,
      show (h₁ + h₂) ^ 4 * (h₁ + h₂) ^ 4 = (h₁ + h₂) ^ 8 by ring]
  have hT3_le : T₃ ≤ a ^ 2 * b ^ 2 * (h₁ + h₂) ^ 6 / 64 := by
    have hs1 : Real.sin (h₁ / 2) ≤ h₁ / 2 := (Real.sin_lt (by linarith)).le
    have hs2 : Real.sin (h₂ / 2) ≤ h₂ / 2 := (Real.sin_lt (by linarith)).le
    have hsq : Real.sin ((h₁ + h₂) / 4) ^ 2 ≤ ((h₁ + h₂) / 4) ^ 2 :=
      hsin_sq_le ((h₁ + h₂) / 4)
    have hm1 : Real.sin (h₁ / 2) * Real.sin (h₂ / 2) ≤ (h₁ / 2) * (h₂ / 2) :=
      mul_le_mul hs1 hs2 hsin2_pos.le (by positivity)
    have hm2 : 16 * a ^ 2 * b ^ 2 * h₁ * h₂ * (Real.sin (h₁ / 2) * Real.sin (h₂ / 2)) ≤
        16 * a ^ 2 * b ^ 2 * h₁ * h₂ * ((h₁ / 2) * (h₂ / 2)) :=
      mul_le_mul_of_nonneg_left hm1 (by positivity)
    have hm3 := mul_le_mul hm2 hsq (sq_nonneg _) (by positivity)
    have hm5 : a ^ 2 * b ^ 2 * (16 * h₁ ^ 2 * h₂ ^ 2) * (h₁ + h₂) ^ 2 / 64 ≤
        a ^ 2 * b ^ 2 * (h₁ + h₂) ^ 4 * (h₁ + h₂) ^ 2 / 64 := by
      have h16 := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hprod_le (sq_nonneg (h₁ + h₂)))
        (show 0 ≤ a ^ 2 * b ^ 2 by positivity)
      linarith
    have hm_alg : T₃ ≤ 16 * a ^ 2 * b ^ 2 * h₁ * h₂ * (Real.sin (h₁ / 2) * Real.sin (h₂ / 2)) *
        Real.sin ((h₁ + h₂) / 4) ^ 2 := by dsimp [T₃]; linarith
    linarith [show 16 * a ^ 2 * b ^ 2 * h₁ * h₂ * ((h₁ / 2) * (h₂ / 2)) * ((h₁ + h₂) / 4) ^ 2 =
      a ^ 2 * b ^ 2 * (16 * h₁ ^ 2 * h₂ ^ 2) * (h₁ + h₂) ^ 2 / 64 by ring,
      show a ^ 2 * b ^ 2 * (h₁ + h₂) ^ 4 * (h₁ + h₂) ^ 2 / 64 =
      a ^ 2 * b ^ 2 * (h₁ + h₂) ^ 6 / 64 by ring]
  have hpi_const : (1 / 64 : ℝ) + Real.pi ^ 2 / 2304 < 1 / 50 := by
    nlinarith [Real.pi_lt_d2]
  have hsum_le :
      T₁ + T₂ + T₃ ≤
        (h₁ + h₂) ^ 6 * a ^ 2 * (a ^ 2 / 64 + b ^ 2 * (1 / 64 + Real.pi ^ 2 / 2304)) := by
    calc
      T₁ + T₂ + T₃ ≤ a ^ 4 * (h₁ + h₂) ^ 6 / 64 +
            a ^ 2 * b ^ 2 * Real.pi ^ 2 * (h₁ + h₂) ^ 6 / 2304 +
            a ^ 2 * b ^ 2 * (h₁ + h₂) ^ 6 / 64 := add_le_add (add_le_add hT1_le hT2_le) hT3_le
      _ = (h₁ + h₂) ^ 6 * a ^ 2 * (a ^ 2 / 64 + b ^ 2 * (1 / 64 + Real.pi ^ 2 / 2304)) := by ring
  have hcoeff_lt :
      a ^ 2 / 64 + b ^ 2 * (1 / 64 + Real.pi ^ 2 / 2304) < (a ^ 2 + b ^ 2) / 50 := by
    have hb2_lt : b ^ 2 * (1 / 64 + Real.pi ^ 2 / 2304) < b ^ 2 * (1 / 50) :=
      mul_lt_mul_of_pos_left hpi_const (sq_pos_of_pos hb_pos)
    have ha2_lt : a ^ 2 / 64 < a ^ 2 * (1 / 50) := by
      have : 0 < a ^ 2 := sq_pos_of_pos ha_pos
      linarith
    linarith
  have h4s_lt := hsum_le.trans_lt
    (mul_lt_mul_of_pos_left hcoeff_lt (mul_pos (pow_pos hh_pos 6) (sq_pos_of_pos ha_pos)))
  exact ⟨hT1_pos, hT2_nonneg, hT3_pos, h4s_lt⟩

private lemma helix_area_sq_lt_mul_arclength_pow_six {γ : ℝ → ℝ³} {κ τ s₀ s₁ s₂ : ℝ}
    (hγ : IsUnitSpeedHelix γ κ τ) (hτ : 0 < τ) (hs₀₁ : s₀ < s₁) (hs₁₂ : s₁ < s₂)
    (hlt : (s₂ - s₀) * √(κ ^ 2 + τ ^ 2) < Real.pi) :
    0 < triangleArea (γ s₀) (γ s₁) (γ s₂) ∧
      200 * triangleArea (γ s₀) (γ s₁) (γ s₂) ^ 2 < κ ^ 2 * (s₂ - s₀) ^ 6 := by
  have hκ := (isUnitSpeedHelix_iff.mp hγ).1
  have hkt : 0 < κ ^ 2 + τ ^ 2 := by positivity
  let a := κ / (κ ^ 2 + τ ^ 2)
  let b := τ / (κ ^ 2 + τ ^ 2)
  have ha_pos : 0 < a := div_pos hκ hkt
  have hb_pos : 0 < b := div_pos hτ hkt
  obtain ⟨hab_sq, _⟩ := helix_param_inv hkt
  let r := √(a ^ 2 + b ^ 2)
  let h₁ := s₁ / r - s₀ / r
  let h₂ := s₂ / r - s₁ / r
  obtain ⟨hh₁_pos, hh₂_pos, hh_eq⟩ := helix_steps_pos hkt hs₀₁ hs₁₂
  have hh_lt : h₁ + h₂ < Real.pi := hh_eq ▸ hlt
  have harea_eq := helix_triangleArea_sq_eq hγ hs₀₁ hs₁₂
  obtain ⟨hT1_pos, hT2_nonneg, hT3_pos, h4s_lt⟩ :=
    helix_terms_sum_lt ha_pos hb_pos hh₁_pos hh₂_pos hh_lt
  have h4s_eq : 4 * triangleArea (γ s₀) (γ s₁) (γ s₂) ^ 2 =
      16 * a ^ 4 * Real.sin (h₁ / 2) ^ 2 * Real.sin (h₂ / 2) ^ 2 *
          Real.sin ((h₁ + h₂) / 2) ^ 2 +
        a ^ 2 * b ^ 2 * h₁ ^ 2 * h₂ ^ 2 *
          (Real.sin (h₂ / 2) / (h₂ / 2) - Real.sin (h₁ / 2) / (h₁ / 2)) ^ 2 +
        16 * a ^ 2 * b ^ 2 * h₁ * h₂ * Real.sin (h₁ / 2) * Real.sin (h₂ / 2) *
          Real.sin ((h₁ + h₂) / 4) ^ 2 := by
    dsimp only at harea_eq
    change triangleArea (γ s₀) (γ s₁) (γ s₂) ^ 2 = _ / 4 at harea_eq
    linarith
  have harea_pos : 0 < triangleArea (γ s₀) (γ s₁) (γ s₂) := by
    have hsq_pos : 0 < triangleArea (γ s₀) (γ s₁) (γ s₂) ^ 2 := by linarith
    rcases lt_or_gt_of_ne (sq_pos_iff.mp hsq_pos).symm with hpos | hneg
    · exact hpos
    · linarith [triangleArea_nonneg (γ s₀) (γ s₁) (γ s₂)]
  have hrhs_eq :
      (h₁ + h₂) ^ 6 * a ^ 2 * ((a ^ 2 + b ^ 2) / 50) = κ ^ 2 * (s₂ - s₀) ^ 6 / 50 := by
    have hpow6 : (h₁ + h₂) ^ 6 = (s₂ - s₀) ^ 6 * (κ ^ 2 + τ ^ 2) ^ 3 := by
      rw [hh_eq, mul_pow]
      have hsq : √(κ ^ 2 + τ ^ 2) ^ 6 = (κ ^ 2 + τ ^ 2) ^ 3 := by
        rw [show √(κ ^ 2 + τ ^ 2) ^ 6 = (√(κ ^ 2 + τ ^ 2) ^ 2) ^ 3 by ring, Real.sq_sqrt hkt.le]
      rw [hsq]
    dsimp [a, b]
    rw [hpow6, hab_sq]
    field_simp [hkt.ne']
  exact ⟨harea_pos, by linarith⟩

private lemma mul_rpow_one_third_lt {c A κ y : ℝ} (hc : 0 ≤ c) (hA : 0 < A) (hκ : 0 < κ)
    (hy : 0 ≤ y) (hpow : c ^ 6 * A ^ 2 < κ ^ 2 * y ^ 6) :
    c * A ^ ((1 : ℝ) / 3) * κ ^ (-(1 : ℝ) / 3) < y := by
  have hA6 : (A ^ ((1 : ℝ) / 3)) ^ 6 = A ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hA.le]
    norm_num
  have hκ6 : (κ ^ (-(1 : ℝ) / 3)) ^ 6 = (κ ^ 2)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hκ.le]
    norm_num [Real.rpow_neg hκ.le]
  have hlt : (c * A ^ ((1 : ℝ) / 3) * κ ^ (-(1 : ℝ) / 3)) ^ 6 < y ^ 6 := by
    rw [mul_pow, mul_pow, hA6, hκ6]
    rw [← div_eq_mul_inv, div_lt_iff₀ (pow_pos hκ 2)]
    linarith
  exact (pow_lt_pow_iff_left₀ (by positivity) hy (by norm_num : 6 ≠ 0)).mp hlt

private lemma case_one_arclength_and_chord_ge {γ : ℝ → ℝ³} {κ τ s₀ s₂ : ℝ}
    (hγ : IsUnitSpeedHelix γ κ τ) (hτ : 0 < τ) (hcase : Real.pi ≤ (s₂ - s₀) * √(κ ^ 2 + τ ^ 2)) :
    Real.pi * τ / (κ ^ 2 + τ ^ 2) ≤ dist (γ s₀) (γ s₂) ∧
      Real.pi / √(κ ^ 2 + τ ^ 2) ≤ s₂ - s₀ := by
  have hkt : 0 < κ ^ 2 + τ ^ 2 := by positivity
  have harc : Real.pi / √(κ ^ 2 + τ ^ 2) ≤ s₂ - s₀ :=
    (div_le_iff₀ (Real.sqrt_pos.mpr hkt)).mpr hcase
  obtain ⟨_, _, hd02⟩ := helix_dist_sq_eq (s₀ := s₀) (s₁ := s₀) (s₂ := s₂) hγ
  let a := κ / (κ ^ 2 + τ ^ 2)
  let b := τ / (κ ^ 2 + τ ^ 2)
  obtain ⟨hab_sq, hsqrt_ab⟩ := helix_param_inv hkt
  have hh_ge : Real.pi ≤ (s₂ - s₀) / √(a ^ 2 + b ^ 2) := by
    dsimp [a, b]; rwa [hsqrt_ab, div_inv_eq_mul]
  have hd_ge : (b * Real.pi) ^ 2 ≤ dist (γ s₀) (γ s₂) ^ 2 := by
    have hterm : (b * Real.pi) ^ 2 ≤ b ^ 2 * ((s₂ - s₀) / √(a ^ 2 + b ^ 2)) ^ 2 := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith [Real.pi_pos]) hh_ge) (sq_nonneg _)
    have hd_eq : dist (γ s₀) (γ s₂) ^ 2 =
        4 * a ^ 2 * Real.sin (((s₂ - s₀) / √(a ^ 2 + b ^ 2)) / 2) ^ 2 +
          b ^ 2 * ((s₂ - s₀) / √(a ^ 2 + b ^ 2)) ^ 2 := by
      rw [show s₀ / √((κ / (κ ^ 2 + τ ^ 2)) ^ 2 + (τ / (κ ^ 2 + τ ^ 2)) ^ 2) -
          s₀ / √((κ / (κ ^ 2 + τ ^ 2)) ^ 2 + (τ / (κ ^ 2 + τ ^ 2)) ^ 2) +
        (s₂ / √((κ / (κ ^ 2 + τ ^ 2)) ^ 2 + (τ / (κ ^ 2 + τ ^ 2)) ^ 2) -
          s₀ / √((κ / (κ ^ 2 + τ ^ 2)) ^ 2 + (τ / (κ ^ 2 + τ ^ 2)) ^ 2)) =
          (s₂ - s₀) / √(a ^ 2 + b ^ 2) by
        dsimp [a, b]; rw [sub_self, zero_add, sub_div]] at hd02
      exact hd02
    rw [hd_eq]
    linarith [show 0 ≤ 4 * a ^ 2 * Real.sin (((s₂ - s₀) / √(a ^ 2 + b ^ 2)) / 2) ^ 2 by
      positivity]
  have hb_pos : 0 < b := div_pos hτ hkt
  have hchord : Real.pi * τ / (κ ^ 2 + τ ^ 2) ≤ dist (γ s₀) (γ s₂) := by
    have hbpi : Real.pi * τ / (κ ^ 2 + τ ^ 2) = b * Real.pi := by dsimp [b]; ring
    rw [hbpi]
    exact (sq_le_sq₀ (by positivity) dist_nonneg).mp hd_ge
  exact ⟨hchord, harc⟩

/-! ### Theorem 13 (`on`) and Corollary 4 (`cor:1`): Lattice Points on a Helix -/

/-- Lower bounds for three points $A_0 = \gamma(s_0)$, $A_1 = \gamma(s_1)$, $A_2 = \gamma(s_2)$
($s_0 < s_1 < s_2$) lying simultaneously in an affine lattice $\mathcal{L}(v_0, v_1, v_2, v_3)$
and on a unit-speed helix $\gamma$ of curvature $\kappa > 0$ and torsion $\tau > 0$: both the chord
$\lvert A_0 A_2 \rvert$ and the arc length $s_2 - s_0$ satisfy
$$|A_0 A_2| \ge \min\!\left(\frac{\pi\tau}{\kappa^2 + \tau^2},\,
  1.5\,\mathcal{A}_{\mathcal{L}}^{1/3}\kappa^{-1/3}\right), \qquad
  s_2 - s_0 \ge \min\!\left(\frac{\pi}{\sqrt{\kappa^2 + \tau^2}},\,
  2.4\,\mathcal{A}_{\mathcal{L}}^{1/3}\kappa^{-1/3}\right),$$
where $\mathcal{A}_{\mathcal{L}} = \mathrm{affineLatticeCrossMinArea}\,v_1\,v_2\,v_3$. -/
theorem helix_on_affineLattice_lower_bound {v₀ v₁ v₂ v₃ : ℝ³}
    (hv : LinearIndependent ℝ ![v₁, v₂, v₃]) {γ : ℝ → ℝ³} {κ τ s₀ s₁ s₂ : ℝ}
    (hγ : IsUnitSpeedHelix γ κ τ) (hτ : 0 < τ) (hs₀₁ : s₀ < s₁) (hs₁₂ : s₁ < s₂)
    (hA₀ : γ s₀ ∈ affineLattice v₀ v₁ v₂ v₃)
    (hA₁ : γ s₁ ∈ affineLattice v₀ v₁ v₂ v₃)
    (hA₂ : γ s₂ ∈ affineLattice v₀ v₁ v₂ v₃) :
    let A_L := affineLatticeCrossMinArea v₁ v₂ v₃
    min (Real.pi * τ / (κ ^ 2 + τ ^ 2))
          ((1.5 : ℝ) * A_L ^ ((1 : ℝ) / 3) * κ ^ (-(1 : ℝ) / 3)) ≤
        dist (γ s₀) (γ s₂) ∧
      min (Real.pi / √(κ ^ 2 + τ ^ 2))
          ((2.4 : ℝ) * A_L ^ ((1 : ℝ) / 3) * κ ^ (-(1 : ℝ) / 3)) ≤
        s₂ - s₀ := by
  extract_lets A_L
  have hκ := (isUnitSpeedHelix_iff.mp hγ).1
  have hA_pos : 0 < A_L := affineLatticeCrossMinArea_pos hv
  by_cases hcase : Real.pi ≤ (s₂ - s₀) * √(κ ^ 2 + τ ^ 2)
  · obtain ⟨hchord, harc⟩ := case_one_arclength_and_chord_ge hγ hτ hcase
    exact ⟨(min_le_left _ _).trans hchord, (min_le_left _ _).trans harc⟩
  · have hlt : (s₂ - s₀) * √(κ ^ 2 + τ ^ 2) < Real.pi := lt_of_not_ge hcase
    obtain ⟨hS_pos, h200⟩ := helix_area_sq_lt_mul_arclength_pow_six hγ hτ hs₀₁ hs₁₂ hlt
    have hncol : ¬ Collinear ℝ ({γ s₀, γ s₁, γ s₂} : Set ℝ³) :=
      (triangleArea_pos_iff_not_collinear _ _ _).mp hS_pos
    have hSA : A_L ≤ triangleArea (γ s₀) (γ s₁) (γ s₂) :=
      affineLatticeCrossMinArea_le_triangleArea hA₀ hA₁ hA₂ hncol
    have h200A : 200 * A_L ^ 2 < κ ^ 2 * (s₂ - s₀) ^ 6 := by
      have hsq : A_L ^ 2 ≤ triangleArea (γ s₀) (γ s₁) (γ s₂) ^ 2 :=
        sq_le_sq' (by linarith) hSA
      linarith
    have h24 : (2.4 : ℝ) ^ 6 * A_L ^ 2 < κ ^ 2 * (s₂ - s₀) ^ 6 := by
      have hnum : (2.4 : ℝ) ^ 6 < 200 := by norm_num
      have hA2 : 0 < A_L ^ 2 := sq_pos_of_pos hA_pos
      nlinarith
    have harc_lt : (2.4 : ℝ) * A_L ^ ((1 : ℝ) / 3) * κ ^ (-(1 : ℝ) / 3) < s₂ - s₀ :=
      mul_rpow_one_third_lt (by norm_num) hA_pos hκ (by linarith) h24
    have hpi_dist := two_div_pi_mul_arclength_le_dist hγ (hs₀₁.trans hs₁₂) hlt.le
    have hconst : (1.5 : ℝ) ≤ (2 / Real.pi) * (2.4 : ℝ) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ Real.pi_pos]
      linarith [Real.pi_lt_d2]
    have hchord_lt :
        (1.5 : ℝ) * A_L ^ ((1 : ℝ) / 3) * κ ^ (-(1 : ℝ) / 3) ≤ dist (γ s₀) (γ s₂) := by
      have hAK : 0 ≤ A_L ^ ((1 : ℝ) / 3) * κ ^ (-(1 : ℝ) / 3) :=
        mul_nonneg (Real.rpow_nonneg hA_pos.le _) (Real.rpow_nonneg hκ.le _)
      have hmid :
          (1.5 : ℝ) * A_L ^ ((1 : ℝ) / 3) * κ ^ (-(1 : ℝ) / 3) ≤
            2 / Real.pi * ((2.4 : ℝ) * A_L ^ ((1 : ℝ) / 3) * κ ^ (-(1 : ℝ) / 3)) := by
        have h := mul_le_mul_of_nonneg_right hconst hAK
        linarith
      have hstep : 2 / Real.pi * ((2.4 : ℝ) * A_L ^ ((1 : ℝ) / 3) * κ ^ (-(1 : ℝ) / 3)) ≤
          2 / Real.pi * (s₂ - s₀) :=
        mul_le_mul_of_nonneg_left harc_lt.le (by positivity)
      linarith
    exact ⟨(min_le_right _ _).trans hchord_lt, (min_le_right _ _).trans harc_lt.le⟩

/-- Lower bound for three distinct $\mathbb{Z}^3$-lattice points on a unit-speed helix $\gamma$ of
curvature $\kappa > 0$ and torsion $\tau > 0$ satisfying
$\tau\kappa^{1/3} \ge 0.4(\kappa^2 + \tau^2)$: the maximal pairwise distance is at least
$1.1\,\kappa^{-1/3}$. -/
theorem helix_on_stdIntLattice_lower_bound {γ : ℝ → ℝ³} {κ τ : ℝ}
    (hγ : IsUnitSpeedHelix γ κ τ) (hτ : 0 < τ)
    (hcond : (0.4 : ℝ) * (κ ^ 2 + τ ^ 2) ≤ τ * κ ^ ((1 : ℝ) / 3))
    {A₀ A₁ A₂ : ℝ³}
    (hA₀L : A₀ ∈ EuclideanLattice.stdIntLattice 3)
    (hA₁L : A₁ ∈ EuclideanLattice.stdIntLattice 3)
    (hA₂L : A₂ ∈ EuclideanLattice.stdIntLattice 3)
    (hA₀H : A₀ ∈ Set.range γ) (hA₁H : A₁ ∈ Set.range γ) (hA₂H : A₂ ∈ Set.range γ)
    (h01 : A₀ ≠ A₁) (h12 : A₁ ≠ A₂) (h02 : A₀ ≠ A₂) :
    (1.1 : ℝ) * κ ^ (-(1 : ℝ) / 3) ≤
      max (dist A₀ A₁) (max (dist A₁ A₂) (dist A₀ A₂)) := by
  have hκ := (isUnitSpeedHelix_iff.mp hγ).1
  obtain ⟨t₀, rfl⟩ := hA₀H
  obtain ⟨t₁, rfl⟩ := hA₁H
  obtain ⟨t₂, rfl⟩ := hA₂H
  have ht01 : t₀ ≠ t₁ := fun h ↦ h01 (by rw [h])
  have ht12 : t₁ ≠ t₂ := fun h ↦ h12 (by rw [h])
  have ht02 : t₀ ≠ t₂ := fun h ↦ h02 (by rw [h])
  obtain ⟨P₀, P₁, P₂, s₀, s₁, s₂, hs₀₁, hs₁₂, hP₀, hP₁, hP₂, hPmax⟩ :=
    exists_ordered_triple_of_ne ht01 ht12 ht02
  have hmem_lat : ∀ s : ℝ, γ s ∈ EuclideanLattice.stdIntLattice 3 →
      γ s ∈ affineLattice 0 (EuclideanSpace.basisFun (Fin 3) ℝ 0)
        (EuclideanSpace.basisFun (Fin 3) ℝ 1) (EuclideanSpace.basisFun (Fin 3) ℝ 2) := by
    intro s hs
    rwa [affineLattice_stdIntBasis_eq]
  have hs_mem : ∀ P : ℝ³, ∀ s : ℝ,
      ((P = γ t₀ ∧ s = t₀) ∨ (P = γ t₁ ∧ s = t₁) ∨ (P = γ t₂ ∧ s = t₂)) →
      γ s ∈ affineLattice 0 (EuclideanSpace.basisFun (Fin 3) ℝ 0)
        (EuclideanSpace.basisFun (Fin 3) ℝ 1) (EuclideanSpace.basisFun (Fin 3) ℝ 2) ∧ P = γ s := by
    rintro P s (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨hmem_lat _ hA₀L, rfl⟩
    · exact ⟨hmem_lat _ hA₁L, rfl⟩
    · exact ⟨hmem_lat _ hA₂L, rfl⟩
  obtain ⟨hgs₀, hP₀_eq⟩ := hs_mem P₀ s₀ hP₀
  obtain ⟨hgs₁, _⟩ := hs_mem P₁ s₁ hP₁
  obtain ⟨hgs₂, hP₂_eq⟩ := hs_mem P₂ s₂ hP₂
  let e₀ := EuclideanSpace.basisFun (Fin 3) ℝ 0
  let e₁ := EuclideanSpace.basisFun (Fin 3) ℝ 1
  let e₂ := EuclideanSpace.basisFun (Fin 3) ℝ 2
  have hv_ind : LinearIndependent ℝ ![e₀, e₁, e₂] := by
    have hb := (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.linearIndependent
    convert hb using 1
    ext i
    fin_cases i <;> rfl
  have hon := (helix_on_affineLattice_lower_bound hv_ind hγ hτ hs₀₁ hs₁₂ hgs₀ hgs₁ hgs₂).1
  rw [affineLatticeCrossMinArea_stdIntBasis] at hon
  have hkt : 0 < κ ^ 2 + τ ^ 2 := by positivity
  have hκ_inv_pos : 0 < κ ^ (-(1 : ℝ) / 3) := Real.rpow_pos_of_pos hκ _
  have hκ_mul : κ ^ ((1 : ℝ) / 3) * κ ^ (-(1 : ℝ) / 3) = 1 := by
    rw [← Real.rpow_add hκ]
    norm_num
  have htau_ge : (0.4 : ℝ) * Real.pi * κ ^ (-(1 : ℝ) / 3) ≤ Real.pi * τ / (κ ^ 2 + τ ^ 2) := by
    have h1 : (0.4 : ℝ) * (κ ^ 2 + τ ^ 2) * κ ^ (-(1 : ℝ) / 3) ≤
        τ * κ ^ ((1 : ℝ) / 3) * κ ^ (-(1 : ℝ) / 3) :=
      mul_le_mul_of_nonneg_right hcond hκ_inv_pos.le
    rw [mul_assoc τ, hκ_mul, mul_one] at h1
    have h2 : (0.4 : ℝ) * κ ^ (-(1 : ℝ) / 3) ≤ τ / (κ ^ 2 + τ ^ 2) := by
      rw [le_div_iff₀ hkt]
      linarith
    have h3 := mul_le_mul_of_nonneg_left h2 Real.pi_pos.le
    linarith [show Real.pi * ((0.4 : ℝ) * κ ^ (-(1 : ℝ) / 3)) =
        (0.4 : ℝ) * Real.pi * κ ^ (-(1 : ℝ) / 3) by ring,
      show Real.pi * (τ / (κ ^ 2 + τ ^ 2)) = Real.pi * τ / (κ ^ 2 + τ ^ 2) by ring]
  have hbranch1 : (1.1 : ℝ) * κ ^ (-(1 : ℝ) / 3) ≤ Real.pi * τ / (κ ^ 2 + τ ^ 2) := by
    have h04pi : (1.1 : ℝ) ≤ (0.4 : ℝ) * Real.pi := by nlinarith [Real.pi_gt_three]
    have := mul_le_mul_of_nonneg_right h04pi hκ_inv_pos.le
    linarith
  have hbranch2 :
      (1.1 : ℝ) * κ ^ (-(1 : ℝ) / 3) ≤
        (1.5 : ℝ) * ((1 / 2 : ℝ) ^ ((1 : ℝ) / 3)) * κ ^ (-(1 : ℝ) / 3) := by
    have hcube : (1.1 : ℝ) ^ 3 ≤ ((1.5 : ℝ) * (1 / 2 : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 := by
      have hhalf : ((1 / 2 : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 = 1 / 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        norm_num
      rw [mul_pow, hhalf]
      norm_num
    have hcoef : (1.1 : ℝ) ≤ (1.5 : ℝ) * (1 / 2 : ℝ) ^ ((1 : ℝ) / 3) :=
      (pow_le_pow_iff_left₀ (by norm_num) (by positivity) (by norm_num : 3 ≠ 0)).mp hcube
    exact mul_le_mul_of_nonneg_right hcoef hκ_inv_pos.le
  have hmin : (1.1 : ℝ) * κ ^ (-(1 : ℝ) / 3) ≤ dist (γ s₀) (γ s₂) :=
    (le_min hbranch1 hbranch2).trans hon
  rw [← hP₀_eq, ← hP₂_eq] at hmin
  exact hmin.trans hPmax

/-! ### Repaired Theorem 3 (`main`): Lattice Points Within $\delta$ of a Helix -/

private lemma dist_helix_ge_half_of_close {γ : ℝ → ℝ³} {δ D_L s u : ℝ} {P Q : ℝ³}
    (hδ1 : δ ≤ D_L / 4) (hDPQ : D_L ≤ dist P Q) (hPs : dist P (γ s) ≤ δ)
    (hQu : dist Q (γ u) ≤ δ) : D_L / 2 ≤ dist (γ s) (γ u) := by
  linarith [dist_triangle P (γ u) Q, dist_triangle P (γ s) (γ u), dist_comm (γ u) Q]

private lemma area_perturbation_le_of_close_helix {γ : ℝ → ℝ³} {κ τ δ D_L s₀ s₁ s₂ : ℝ}
    (hγ : IsUnitSpeedHelix γ κ τ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ D_L / 4)
    {P₀' P₁' P₂' : ℝ³} (hs₀₁ : s₀ < s₁) (hs₁₂ : s₁ < s₂)
    (hd₀ : dist P₀' (γ s₀) ≤ δ) (hd₁ : dist P₁' (γ s₁) ≤ δ) (hd₂ : dist P₂' (γ s₂) ≤ δ)
    (hD01 : D_L ≤ dist P₀' P₁') (hD12 : D_L ≤ dist P₁' P₂') :
    D_L < s₂ - s₀ ∧
      |triangleArea (γ s₀) (γ s₁) (γ s₂) - triangleArea P₀' P₁' P₂'| ≤
        11 / 8 * δ * (s₂ - s₀) := by
  have hA01 : D_L / 2 ≤ dist (γ s₀) (γ s₁) :=
    dist_helix_ge_half_of_close hδ1 hD01 hd₀ hd₁
  have hA12 : D_L / 2 ≤ dist (γ s₁) (γ s₂) :=
    dist_helix_ge_half_of_close hδ1 hD12 hd₁ hd₂
  have hd01_arc : dist (γ s₀) (γ s₁) < s₁ - s₀ := helix_dist_lt_arclength hγ hs₀₁
  have hd12_arc : dist (γ s₁) (γ s₂) < s₂ - s₁ := helix_dist_lt_arclength hγ hs₁₂
  have hd02_arc : dist (γ s₀) (γ s₂) < s₂ - s₀ :=
    helix_dist_lt_arclength hγ (hs₀₁.trans hs₁₂)
  have hs_02 : D_L < s₂ - s₀ := by linarith
  have hpert := abs_triangleArea_sub_triangleArea_le (γ s₀) (γ s₁) (γ s₂) P₀' P₁' P₂'
    (δ := δ) (by rwa [dist_comm]) (by rwa [dist_comm]) (by rwa [dist_comm])
  have hdist_sum :
      dist (γ s₀) (γ s₁) + dist (γ s₀) (γ s₂) + dist (γ s₁) (γ s₂) ≤ 2 * (s₂ - s₀) := by
    linarith
  have hδ_arc : δ ≤ (s₂ - s₀) / 4 := by linarith
  have hm1 : (dist (γ s₀) (γ s₁) + dist (γ s₀) (γ s₂) + dist (γ s₁) (γ s₂)) * δ / 2 ≤
      2 * (s₂ - s₀) * δ / 2 := by
    have := mul_le_mul_of_nonneg_right hdist_sum hδ0
    linarith
  have hm2 : 3 * δ ^ 2 / 2 ≤ 3 * ((s₂ - s₀) / 4) * δ / 2 := by
    nlinarith [hδ0, hδ_arc]
  exact ⟨hs_02, by linarith⟩

private lemma helix_area_ge_two_mul_a_sq_div_pi_cube {γ : ℝ → ℝ³} {κ τ s₀ s₁ s₂ : ℝ}
    (hγ : IsUnitSpeedHelix γ κ τ) (hs₀₁ : s₀ < s₁) (hs₁₂ : s₁ < s₂)
    (hlt : (s₂ - s₀) * √(κ ^ 2 + τ ^ 2) < Real.pi) :
    let a := κ / (κ ^ 2 + τ ^ 2)
    let b := τ / (κ ^ 2 + τ ^ 2)
    let r := √(a ^ 2 + b ^ 2)
    let h₁ := s₁ / r - s₀ / r
    let h₂ := s₂ / r - s₁ / r
    2 * a ^ 2 / Real.pi ^ 3 * h₁ * h₂ * (h₁ + h₂) ≤ triangleArea (γ s₀) (γ s₁) (γ s₂) := by
  have hκ := (isUnitSpeedHelix_iff.mp hγ).1
  have hkt : 0 < κ ^ 2 + τ ^ 2 := by positivity
  let a := κ / (κ ^ 2 + τ ^ 2)
  let b := τ / (κ ^ 2 + τ ^ 2)
  let r := √(a ^ 2 + b ^ 2)
  let h₁ := s₁ / r - s₀ / r
  let h₂ := s₂ / r - s₁ / r
  obtain ⟨hh₁_pos, hh₂_pos, hh_eq⟩ := helix_steps_pos hkt hs₀₁ hs₁₂
  have hh_lt : h₁ + h₂ < Real.pi := hh_eq ▸ hlt
  have hs1_pi : h₁ / Real.pi ≤ Real.sin (h₁ / 2) := by
    have h := two_div_pi_mul_le_sin (x := h₁ / 2) (by linarith) (by linarith)
    linarith [show 2 / Real.pi * (h₁ / 2) = h₁ / Real.pi by ring]
  have hs2_pi : h₂ / Real.pi ≤ Real.sin (h₂ / 2) := by
    have h := two_div_pi_mul_le_sin (x := h₂ / 2) (by linarith) (by linarith)
    linarith [show 2 / Real.pi * (h₂ / 2) = h₂ / Real.pi by ring]
  have hs12_pi : (h₁ + h₂) / Real.pi ≤ Real.sin ((h₁ + h₂) / 2) := by
    have h := two_div_pi_mul_le_sin (x := (h₁ + h₂) / 2) (by linarith) (by linarith)
    linarith [show 2 / Real.pi * ((h₁ + h₂) / 2) = (h₁ + h₂) / Real.pi by ring]
  have hT1_ge : 16 * a ^ 4 * (h₁ / Real.pi) ^ 2 * (h₂ / Real.pi) ^ 2 *
        ((h₁ + h₂) / Real.pi) ^ 2 ≤
      16 * a ^ 4 * Real.sin (h₁ / 2) ^ 2 * Real.sin (h₂ / 2) ^ 2 *
        Real.sin ((h₁ + h₂) / 2) ^ 2 := by
    have hsq1 : (h₁ / Real.pi) ^ 2 ≤ Real.sin (h₁ / 2) ^ 2 :=
      sq_le_sq' (by linarith [div_nonneg hh₁_pos.le Real.pi_pos.le]) hs1_pi
    have hsq2 : (h₂ / Real.pi) ^ 2 ≤ Real.sin (h₂ / 2) ^ 2 :=
      sq_le_sq' (by linarith [div_nonneg hh₂_pos.le Real.pi_pos.le]) hs2_pi
    have hsq12 : ((h₁ + h₂) / Real.pi) ^ 2 ≤ Real.sin ((h₁ + h₂) / 2) ^ 2 :=
      sq_le_sq' (by linarith [div_nonneg (add_pos hh₁_pos hh₂_pos).le Real.pi_pos.le]) hs12_pi
    have hm1 : 16 * a ^ 4 * ((h₁ / Real.pi) ^ 2 * (h₂ / Real.pi) ^ 2) ≤
        16 * a ^ 4 * (Real.sin (h₁ / 2) ^ 2 * Real.sin (h₂ / 2) ^ 2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hsq1 hsq2 (sq_nonneg _) (sq_nonneg _)) (by positivity)
    have hm2 := mul_le_mul hm1 hsq12 (sq_nonneg _) (by positivity)
    linarith
  have harea_eq :
      triangleArea (γ s₀) (γ s₁) (γ s₂) ^ 2 =
        (16 * a ^ 4 * Real.sin (h₁ / 2) ^ 2 * Real.sin (h₂ / 2) ^ 2 *
              Real.sin ((h₁ + h₂) / 2) ^ 2 +
            (a ^ 2 * b ^ 2 * h₁ ^ 2 * h₂ ^ 2 *
              (Real.sin (h₂ / 2) / (h₂ / 2) - Real.sin (h₁ / 2) / (h₁ / 2)) ^ 2 +
            16 * a ^ 2 * b ^ 2 * h₁ * h₂ * Real.sin (h₁ / 2) * Real.sin (h₂ / 2) *
              Real.sin ((h₁ + h₂) / 4) ^ 2)) / 4 := by
    simpa [a, b, r, h₁, h₂, add_assoc] using helix_triangleArea_sq_eq hγ hs₀₁ hs₁₂
  have h4S_sq :
      (2 * a ^ 2 / Real.pi ^ 3 * h₁ * h₂ * (h₁ + h₂)) ^ 2 ≤
        triangleArea (γ s₀) (γ s₁) (γ s₂) ^ 2 := by
    have hT23 : 0 ≤
        a ^ 2 * b ^ 2 * h₁ ^ 2 * h₂ ^ 2 *
            (Real.sin (h₂ / 2) / (h₂ / 2) - Real.sin (h₁ / 2) / (h₁ / 2)) ^ 2 +
          16 * a ^ 2 * b ^ 2 * h₁ * h₂ * Real.sin (h₁ / 2) * Real.sin (h₂ / 2) *
            Real.sin ((h₁ + h₂) / 4) ^ 2 := by
      have hsin1_nonneg : 0 ≤ Real.sin (h₁ / 2) :=
        (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).le
      have hsin2_nonneg : 0 ≤ Real.sin (h₂ / 2) :=
        (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).le
      positivity
    have heq_alg :
        (2 * a ^ 2 / Real.pi ^ 3 * h₁ * h₂ * (h₁ + h₂)) ^ 2 =
          (16 * a ^ 4 * (h₁ / Real.pi) ^ 2 * (h₂ / Real.pi) ^ 2 * ((h₁ + h₂) / Real.pi) ^ 2) /
            4 := by
      ring
    linarith
  exact (sq_le_sq₀ (by positivity) (triangleArea_nonneg _ _ _)).mp h4S_sq

private lemma not_collinear_of_close_helix {γ : ℝ → ℝ³} {κ τ δ D_L s₀ s₁ s₂ : ℝ}
    (hγ : IsUnitSpeedHelix γ κ τ) (hτ : 0 < τ) (hD_pos : 0 < D_L) (hδ1 : δ ≤ D_L / 4)
    (hδ2 : δ ≤ 4 * D_L ^ 2 * κ ^ 2 / (11 * Real.pi ^ 3 * √(κ ^ 2 + τ ^ 2)))
    {P₀' P₁' P₂' : ℝ³} (hs₀₁ : s₀ < s₁) (hs₁₂ : s₁ < s₂)
    (hlt : (s₂ - s₀) * √(κ ^ 2 + τ ^ 2) < Real.pi)
    (hd₀ : dist P₀' (γ s₀) ≤ δ) (hd₁ : dist P₁' (γ s₁) ≤ δ) (hd₂ : dist P₂' (γ s₂) ≤ δ)
    (hD01 : D_L ≤ dist P₀' P₁') (hD12 : D_L ≤ dist P₁' P₂')
    (hpert_le : |triangleArea (γ s₀) (γ s₁) (γ s₂) - triangleArea P₀' P₁' P₂'| ≤
      11 / 8 * δ * (s₂ - s₀)) :
    ¬ Collinear ℝ ({P₀', P₁', P₂'} : Set ℝ³) := by
  intro hcol
  have hκ := (isUnitSpeedHelix_iff.mp hγ).1
  have hkt : 0 < κ ^ 2 + τ ^ 2 := by positivity
  let a := κ / (κ ^ 2 + τ ^ 2)
  let b := τ / (κ ^ 2 + τ ^ 2)
  obtain ⟨hab_sq, hsqrt_ab⟩ := helix_param_inv hkt
  have hS3 : triangleArea P₀' P₁' P₂' = 0 :=
    (triangleArea_eq_zero_iff_collinear P₀' P₁' P₂').mpr hcol
  rw [hS3, sub_zero, abs_of_nonneg (triangleArea_nonneg _ _ _)] at hpert_le
  let r := √(a ^ 2 + b ^ 2)
  let h₁ := s₁ / r - s₀ / r
  let h₂ := s₂ / r - s₁ / r
  have hab_pos : 0 < r := by dsimp [r, a, b]; rw [hsqrt_ab]; positivity
  obtain ⟨hh₁_pos, hh₂_pos, _⟩ := helix_steps_pos hkt hs₀₁ hs₁₂
  have hS_ge : 2 * a ^ 2 / Real.pi ^ 3 * h₁ * h₂ * (h₁ + h₂) ≤
      triangleArea (γ s₀) (γ s₁) (γ s₂) :=
    helix_area_ge_two_mul_a_sq_div_pi_cube hγ hs₀₁ hs₁₂ hlt
  have hs_eq : s₂ - s₀ = (h₁ + h₂) * r := by
    dsimp [h₁, h₂]
    field_simp [hab_pos.ne']
    ring
  have hcomb : 2 * a ^ 2 / Real.pi ^ 3 * h₁ * h₂ * (h₁ + h₂) ≤
      11 / 8 * δ * r * (h₁ + h₂) := by
    rw [hs_eq] at hpert_le
    linarith
  have hcancel : 2 * a ^ 2 / Real.pi ^ 3 * h₁ * h₂ ≤ 11 / 8 * δ * r :=
    (mul_le_mul_iff_left₀ (add_pos hh₁_pos hh₂_pos)).mp hcomb
  have hA01 := dist_helix_ge_half_of_close hδ1 hD01 hd₀ hd₁
  have hA12 := dist_helix_ge_half_of_close hδ1 hD12 hd₁ hd₂
  have hh₁_gt : D_L / 2 / r < h₁ := by
    rw [div_lt_iff₀ hab_pos]
    have hs01_lt := hA01.trans_lt (helix_dist_lt_arclength hγ hs₀₁)
    have : h₁ * r = s₁ - s₀ := by
      dsimp [h₁]; field_simp [hab_pos.ne']
    linarith
  have hh₂_gt : D_L / 2 / r < h₂ := by
    rw [div_lt_iff₀ hab_pos]
    have hs12_lt := hA12.trans_lt (helix_dist_lt_arclength hγ hs₁₂)
    have : h₂ * r = s₂ - s₁ := by
      dsimp [h₂]; field_simp [hab_pos.ne']
    linarith
  have hh12_gt : (D_L / 2 / r) * (D_L / 2 / r) < h₁ * h₂ :=
    mul_lt_mul' hh₁_gt.le hh₂_gt (by positivity) (by positivity)
  have hlhs_lt :
      2 * a ^ 2 / Real.pi ^ 3 * ((D_L / 2 / r) * (D_L / 2 / r)) <
        11 / 8 * δ * r := by
    have := mul_lt_mul_of_pos_left hh12_gt (show 0 < 2 * a ^ 2 / Real.pi ^ 3 by positivity)
    linarith
  have heq_l :
      2 * a ^ 2 / Real.pi ^ 3 *
          ((D_L / 2 / r) * (D_L / 2 / r)) =
        D_L ^ 2 * κ ^ 2 / (2 * Real.pi ^ 3 * (κ ^ 2 + τ ^ 2)) := by
    dsimp [r, a, b]
    rw [div_mul_div_comm, Real.mul_self_sqrt (by positivity), hab_sq]
    field_simp [Real.pi_pos.ne', hkt.ne']
  have heq_r : 11 / 8 * δ * r = 11 / 8 * δ / √(κ ^ 2 + τ ^ 2) := by
    dsimp [r, a, b]
    rw [hsqrt_ab, ← div_eq_mul_inv]
  rw [heq_l, heq_r] at hlhs_lt
  have hsqrt_pos : 0 < √(κ ^ 2 + τ ^ 2) := Real.sqrt_pos.mpr hkt
  have hδ_gt : 4 * D_L ^ 2 * κ ^ 2 / (11 * Real.pi ^ 3 * √(κ ^ 2 + τ ^ 2)) < δ := by
    rw [div_lt_iff₀ (by positivity)]
    have hmul := mul_lt_mul_of_pos_right hlhs_lt (mul_pos (by positivity : (0 : ℝ) < 8) hsqrt_pos)
    have hl1 : D_L ^ 2 * κ ^ 2 / (2 * Real.pi ^ 3 * (κ ^ 2 + τ ^ 2)) * (8 * √(κ ^ 2 + τ ^ 2)) =
        4 * D_L ^ 2 * κ ^ 2 * √(κ ^ 2 + τ ^ 2) / (Real.pi ^ 3 * (κ ^ 2 + τ ^ 2)) := by
      field_simp [Real.pi_pos.ne', hkt.ne']
      ring
    have hr1 : 11 / 8 * δ / √(κ ^ 2 + τ ^ 2) * (8 * √(κ ^ 2 + τ ^ 2)) = 11 * δ := by
      field_simp [hsqrt_pos.ne']
    rw [hl1, hr1] at hmul
    have hpi3 : 0 < Real.pi ^ 3 := pow_pos Real.pi_pos 3
    have hmul2 := mul_lt_mul_of_pos_right hmul hpi3
    have hl2 :
        4 * D_L ^ 2 * κ ^ 2 * √(κ ^ 2 + τ ^ 2) / (Real.pi ^ 3 * (κ ^ 2 + τ ^ 2)) * Real.pi ^ 3 =
          4 * D_L ^ 2 * κ ^ 2 * √(κ ^ 2 + τ ^ 2) / (κ ^ 2 + τ ^ 2) := by
      field_simp [Real.pi_pos.ne', hkt.ne']
    rw [hl2] at hmul2
    have hmul3 := mul_lt_mul_of_pos_right hmul2 hsqrt_pos
    have hsq : √(κ ^ 2 + τ ^ 2) * √(κ ^ 2 + τ ^ 2) = κ ^ 2 + τ ^ 2 := Real.mul_self_sqrt hkt.le
    have hl3 : 4 * D_L ^ 2 * κ ^ 2 * √(κ ^ 2 + τ ^ 2) / (κ ^ 2 + τ ^ 2) * √(κ ^ 2 + τ ^ 2) =
        4 * D_L ^ 2 * κ ^ 2 := by
      rw [div_mul_eq_mul_div, mul_assoc, hsq, mul_div_cancel_right₀ _ hkt.ne']
    rw [hl3] at hmul3
    linarith
  linarith

private lemma helix_close_ordered_lower_bound {γ : ℝ → ℝ³} {κ τ δ D_L A_L : ℝ}
    (hγ : IsUnitSpeedHelix γ κ τ) (hτ : 0 < τ) (hδ0 : 0 ≤ δ) (hD_pos : 0 < D_L)
    (hA_pos : 0 < A_L)
    (hδ_le :
      δ ≤ min (D_L / 4)
        (min (4 * D_L ^ 2 * κ ^ 2 / (11 * Real.pi ^ 3 * √(κ ^ 2 + τ ^ 2)))
          (2 * A_L / (11 * Real.pi) * √(κ ^ 2 + τ ^ 2))))
    {P₀' P₁' P₂' : ℝ³} {s₀ s₁ s₂ : ℝ} (hs₀₁ : s₀ < s₁) (hs₁₂ : s₁ < s₂)
    (hd₀ : dist P₀' (γ s₀) ≤ δ) (hd₁ : dist P₁' (γ s₁) ≤ δ) (hd₂ : dist P₂' (γ s₂) ≤ δ)
    (hD01 : D_L ≤ dist P₀' P₁') (hD12 : D_L ≤ dist P₁' P₂')
    (hA_tri : ¬ Collinear ℝ ({P₀', P₁', P₂'} : Set ℝ³) → A_L ≤ triangleArea P₀' P₁' P₂') :
    min ((1.2 : ℝ) * A_L ^ ((1 : ℝ) / 3) * κ ^ (-(1 : ℝ) / 3) - 2 * δ)
        (Real.pi * τ / (κ ^ 2 + τ ^ 2) - 2 * δ) ≤
      dist P₀' P₂' := by
  have hκ := (isUnitSpeedHelix_iff.mp hγ).1
  have hkt : 0 < κ ^ 2 + τ ^ 2 := by positivity
  have hδ1 : δ ≤ D_L / 4 := hδ_le.trans (min_le_left _ _)
  have hδ2 : δ ≤ 4 * D_L ^ 2 * κ ^ 2 / (11 * Real.pi ^ 3 * √(κ ^ 2 + τ ^ 2)) :=
    hδ_le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ3 : δ ≤ 2 * A_L / (11 * Real.pi) * √(κ ^ 2 + τ ^ 2) :=
    hδ_le.trans ((min_le_right _ _).trans (min_le_right _ _))
  by_cases hcase : Real.pi ≤ (s₂ - s₀) * √(κ ^ 2 + τ ^ 2)
  · obtain ⟨hchord_helix, _⟩ := case_one_arclength_and_chord_ge hγ hτ hcase
    have htri : dist (γ s₀) (γ s₂) ≤ dist P₀' (γ s₀) + dist P₀' P₂' + dist P₂' (γ s₂) := by
      linarith [dist_triangle (γ s₀) P₂' (γ s₂), dist_triangle (γ s₀) P₀' P₂',
        dist_comm (γ s₀) P₀']
    linarith [min_le_right
      ((1.2 : ℝ) * A_L ^ ((1 : ℝ) / 3) * κ ^ (-(1 : ℝ) / 3) - 2 * δ)
      (Real.pi * τ / (κ ^ 2 + τ ^ 2) - 2 * δ)]
  · have hlt : (s₂ - s₀) * √(κ ^ 2 + τ ^ 2) < Real.pi := lt_of_not_ge hcase
    obtain ⟨_, hpert_le⟩ :=
      area_perturbation_le_of_close_helix hγ hδ0 hδ1 hs₀₁ hs₁₂ hd₀ hd₁ hd₂ hD01 hD12
    have hncol' : ¬ Collinear ℝ ({P₀', P₁', P₂'} : Set ℝ³) :=
      not_collinear_of_close_helix hγ hτ hD_pos hδ1 hδ2 hs₀₁ hs₁₂ hlt hd₀ hd₁ hd₂ hD01 hD12
        hpert_le
    have hS3_ge : A_L ≤ triangleArea P₀' P₁' P₂' := hA_tri hncol'
    have hdiff_s : s₂ - s₀ < Real.pi / √(κ ^ 2 + τ ^ 2) :=
      (lt_div_iff₀ (Real.sqrt_pos.mpr hkt)).mpr hlt
    have hpert_A : 11 / 8 * δ * (s₂ - s₀) < A_L / 2 := by
      have h1 : 11 / 8 * δ * (s₂ - s₀) ≤
          11 / 8 * (2 * A_L / (11 * Real.pi) * √(κ ^ 2 + τ ^ 2)) *
            (Real.pi / √(κ ^ 2 + τ ^ 2)) := by
        have hδ_pi : 11 / 8 * δ ≤ 11 / 8 * (2 * A_L / (11 * Real.pi) * √(κ ^ 2 + τ ^ 2)) := by
          linarith
        exact mul_le_mul hδ_pi hdiff_s.le (by linarith) (by positivity)
      have h2 :
          11 / 8 * (2 * A_L / (11 * Real.pi) * √(κ ^ 2 + τ ^ 2)) *
              (Real.pi / √(κ ^ 2 + τ ^ 2)) =
            A_L / 4 := by
        field_simp [Real.pi_pos.ne', (Real.sqrt_pos.mpr hkt).ne']
        ring
      linarith
    have hS_gt : A_L / 2 < triangleArea (γ s₀) (γ s₁) (γ s₂) := by
      linarith [(abs_sub_le_iff.mp hpert_le).2]
    obtain ⟨_, h200⟩ := helix_area_sq_lt_mul_arclength_pow_six hγ hτ hs₀₁ hs₁₂ hlt
    have h50A : 50 * A_L ^ 2 < κ ^ 2 * (s₂ - s₀) ^ 6 := by
      have hsq : (A_L / 2) ^ 2 < triangleArea (γ s₀) (γ s₁) (γ s₂) ^ 2 :=
        sq_lt_sq' (by linarith) hS_gt
      linarith
    have h19 : (1.9 : ℝ) ^ 6 * A_L ^ 2 < κ ^ 2 * (s₂ - s₀) ^ 6 := by
      have hnum : (1.9 : ℝ) ^ 6 < 50 := by norm_num
      have hA2 : 0 < A_L ^ 2 := sq_pos_of_pos hA_pos
      nlinarith
    have harc_lt : (1.9 : ℝ) * A_L ^ ((1 : ℝ) / 3) * κ ^ (-(1 : ℝ) / 3) < s₂ - s₀ :=
      mul_rpow_one_third_lt (by norm_num) hA_pos hκ (by linarith) h19
    have hpi_dist := two_div_pi_mul_arclength_le_dist hγ (hs₀₁.trans hs₁₂) hlt.le
    have hconst : (1.2 : ℝ) ≤ (2 / Real.pi) * (1.9 : ℝ) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ Real.pi_pos]
      linarith [Real.pi_lt_d2]
    have hchord_helix :
        (1.2 : ℝ) * A_L ^ ((1 : ℝ) / 3) * κ ^ (-(1 : ℝ) / 3) ≤ dist (γ s₀) (γ s₂) := by
      have hAK : 0 ≤ A_L ^ ((1 : ℝ) / 3) * κ ^ (-(1 : ℝ) / 3) :=
        mul_nonneg (Real.rpow_nonneg hA_pos.le _) (Real.rpow_nonneg hκ.le _)
      have hmid :
          (1.2 : ℝ) * A_L ^ ((1 : ℝ) / 3) * κ ^ (-(1 : ℝ) / 3) ≤
            2 / Real.pi * ((1.9 : ℝ) * A_L ^ ((1 : ℝ) / 3) * κ ^ (-(1 : ℝ) / 3)) := by
        have h := mul_le_mul_of_nonneg_right hconst hAK
        linarith
      have hstep : 2 / Real.pi * ((1.9 : ℝ) * A_L ^ ((1 : ℝ) / 3) * κ ^ (-(1 : ℝ) / 3)) ≤
          2 / Real.pi * (s₂ - s₀) :=
        mul_le_mul_of_nonneg_left harc_lt.le (by positivity)
      linarith
    have htri : dist (γ s₀) (γ s₂) ≤ dist P₀' (γ s₀) + dist P₀' P₂' + dist P₂' (γ s₂) := by
      linarith [dist_triangle (γ s₀) P₂' (γ s₂), dist_triangle (γ s₀) P₀' P₂',
        dist_comm (γ s₀) P₀']
    linarith [min_le_left
      ((1.2 : ℝ) * A_L ^ ((1 : ℝ) / 3) * κ ^ (-(1 : ℝ) / 3) - 2 * δ)
      (Real.pi * τ / (κ ^ 2 + τ ^ 2) - 2 * δ)]

/-- Three-point helix-proximity lower bound (explicit nearest-point witness form): let $\gamma$ be
a unit-speed helix of curvature $\kappa > 0$ and torsion $\tau > 0$, let
$\mathcal{L} = \mathcal{L}(v_0, v_1, v_2, v_3)$ be an affine lattice with separation constants
$\mathcal{D}_{\mathcal{L}} = \mathrm{affineLatticeMinDist}\,v_1\,v_2\,v_3$ and
$\mathcal{A}_{\mathcal{L}} = \mathrm{affineLatticeCrossMinArea}\,v_1\,v_2\,v_3$, and let
$$0 \le \delta \le \min\!\left(\frac{\mathcal{D}_{\mathcal{L}}}{4},\,
  \frac{4\mathcal{D}_{\mathcal{L}}^2\kappa^2}{11\pi^3\sqrt{\kappa^2 + \tau^2}},\,
  \frac{2\mathcal{A}_{\mathcal{L}}}{11\pi}\sqrt{\kappa^2 + \tau^2}\right).$$
For any three distinct points $A_0', A_1', A_2' \in \mathcal{L}$ each within distance $\delta$ of
some point on $\gamma$, their maximal pairwise distance is at least
$$\min\!\left(1.2\,\mathcal{A}_{\mathcal{L}}^{1/3}\kappa^{-1/3} - 2\delta,\,
  \frac{\pi\tau}{\kappa^2 + \tau^2} - 2\delta\right).$$ -/
theorem helix_close_affineLattice_lower_bound_of_exists {v₀ v₁ v₂ v₃ : ℝ³}
    (hv : LinearIndependent ℝ ![v₁, v₂, v₃]) {γ : ℝ → ℝ³} {κ τ δ : ℝ}
    (hγ : IsUnitSpeedHelix γ κ τ) (hτ : 0 < τ) (hδ0 : 0 ≤ δ)
    (hδ_le :
      let D_L := affineLatticeMinDist v₁ v₂ v₃
      let A_L := affineLatticeCrossMinArea v₁ v₂ v₃
      δ ≤ min (D_L / 4)
        (min (4 * D_L ^ 2 * κ ^ 2 / (11 * Real.pi ^ 3 * √(κ ^ 2 + τ ^ 2)))
          (2 * A_L / (11 * Real.pi) * √(κ ^ 2 + τ ^ 2))))
    {A₀' A₁' A₂' : ℝ³}
    (hA₀L : A₀' ∈ affineLattice v₀ v₁ v₂ v₃)
    (hA₁L : A₁' ∈ affineLattice v₀ v₁ v₂ v₃)
    (hA₂L : A₂' ∈ affineLattice v₀ v₁ v₂ v₃)
    (hA₀H : ∃ s : ℝ, dist A₀' (γ s) ≤ δ)
    (hA₁H : ∃ s : ℝ, dist A₁' (γ s) ≤ δ)
    (hA₂H : ∃ s : ℝ, dist A₂' (γ s) ≤ δ)
    (h01 : A₀' ≠ A₁') (h12 : A₁' ≠ A₂') (h02 : A₀' ≠ A₂') :
    let A_L := affineLatticeCrossMinArea v₁ v₂ v₃
    min ((1.2 : ℝ) * A_L ^ ((1 : ℝ) / 3) * κ ^ (-(1 : ℝ) / 3) - 2 * δ)
        (Real.pi * τ / (κ ^ 2 + τ ^ 2) - 2 * δ) ≤
      max (dist A₀' A₁') (max (dist A₁' A₂') (dist A₀' A₂')) := by
  dsimp only
  set D_L := affineLatticeMinDist v₁ v₂ v₃
  set A_L := affineLatticeCrossMinArea v₁ v₂ v₃
  have hD_pos : 0 < D_L := affineLatticeMinDist_pos hv
  have hA_pos : 0 < A_L := affineLatticeCrossMinArea_pos hv
  have hδ1 : δ ≤ D_L / 4 := hδ_le.trans (min_le_left _ _)
  obtain ⟨t₀, ht₀⟩ := hA₀H
  obtain ⟨t₁, ht₁⟩ := hA₁H
  obtain ⟨t₂, ht₂⟩ := hA₂H
  have hdist_ne : ∀ {P Q : ℝ³} {u v : ℝ}, P ∈ affineLattice v₀ v₁ v₂ v₃ →
      Q ∈ affineLattice v₀ v₁ v₂ v₃ → P ≠ Q → dist P (γ u) ≤ δ → dist Q (γ v) ≤ δ → u ≠ v := by
    intro P Q u v hPL hQL hPQ hPu hQv huv
    subst huv
    have hD_PQ : D_L ≤ dist P Q := affineLatticeMinDist_le_dist hPL hQL hPQ
    have htri : dist P Q ≤ dist P (γ u) + dist (γ u) Q := dist_triangle P (γ u) Q
    rw [dist_comm (γ u) Q] at htri
    linarith
  have ht01 : t₀ ≠ t₁ := hdist_ne hA₀L hA₁L h01 ht₀ ht₁
  have ht12 : t₁ ≠ t₂ := hdist_ne hA₁L hA₂L h12 ht₁ ht₂
  have ht02 : t₀ ≠ t₂ := hdist_ne hA₀L hA₂L h02 ht₀ ht₂
  obtain ⟨P₀', P₁', P₂', s₀, s₁, s₂, hs₀₁, hs₁₂, hP₀, hP₁, hP₂, hPmax⟩ :=
    exists_ordered_triple_of_ne ht01 ht12 ht02
  have hmem_pt : ∀ P : ℝ³, ∀ s : ℝ,
      ((P = A₀' ∧ s = t₀) ∨ (P = A₁' ∧ s = t₁) ∨ (P = A₂' ∧ s = t₂)) →
      P ∈ affineLattice v₀ v₁ v₂ v₃ ∧ dist P (γ s) ≤ δ := by
    rintro P s (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨hA₀L, ht₀⟩
    · exact ⟨hA₁L, ht₁⟩
    · exact ⟨hA₂L, ht₂⟩
  have hP_ne : ∀ P Q : ℝ³, ∀ s u : ℝ,
      ((P = A₀' ∧ s = t₀) ∨ (P = A₁' ∧ s = t₁) ∨ (P = A₂' ∧ s = t₂)) →
      ((Q = A₀' ∧ u = t₀) ∨ (Q = A₁' ∧ u = t₁) ∨ (Q = A₂' ∧ u = t₂)) →
      s ≠ u → P ≠ Q := by
    rintro P Q s u (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) hsu
    · exact (hsu rfl).elim
    · exact h01
    · exact h02
    · exact h01.symm
    · exact (hsu rfl).elim
    · exact h12
    · exact h02.symm
    · exact h12.symm
    · exact (hsu rfl).elim
  obtain ⟨hP₀L, hd₀⟩ := hmem_pt P₀' s₀ hP₀
  obtain ⟨hP₁L, hd₁⟩ := hmem_pt P₁' s₁ hP₁
  obtain ⟨hP₂L, hd₂⟩ := hmem_pt P₂' s₂ hP₂
  have hP01_ne : P₀' ≠ P₁' := hP_ne P₀' P₁' s₀ s₁ hP₀ hP₁ hs₀₁.ne
  have hP12_ne : P₁' ≠ P₂' := hP_ne P₁' P₂' s₁ s₂ hP₁ hP₂ hs₁₂.ne
  have hD01 : D_L ≤ dist P₀' P₁' := affineLatticeMinDist_le_dist hP₀L hP₁L hP01_ne
  have hD12 : D_L ≤ dist P₁' P₂' := affineLatticeMinDist_le_dist hP₁L hP₂L hP12_ne
  have hA_tri : ¬ Collinear ℝ ({P₀', P₁', P₂'} : Set ℝ³) → A_L ≤ triangleArea P₀' P₁' P₂' :=
    fun hncol ↦ affineLatticeCrossMinArea_le_triangleArea hP₀L hP₁L hP₂L hncol
  have hbound := helix_close_ordered_lower_bound hγ hτ hδ0 hD_pos hA_pos hδ_le hs₀₁ hs₁₂
    hd₀ hd₁ hd₂ hD01 hD12 hA_tri
  exact hbound.trans hPmax

/-- Three-point helix-proximity lower bound (metric distance formulation): for any affine lattice
$\mathcal{L} = \mathcal{L}(v_0, v_1, v_2, v_3)$, any unit-speed helix $\gamma$ of curvature
$\kappa > 0$ and torsion $\tau > 0$, and any $\delta \ge 0$ satisfying
$$0 \le \delta \le \min\!\left(\frac{\mathcal{D}_{\mathcal{L}}}{4},\,
  \frac{4\mathcal{D}_{\mathcal{L}}^2\kappa^2}{11\pi^3\sqrt{\kappa^2 + \tau^2}},\,
  \frac{2\mathcal{A}_{\mathcal{L}}}{11\pi}\sqrt{\kappa^2 + \tau^2}\right),$$
if $A_0', A_1', A_2' \in \mathcal{L}$ are three distinct points satisfying
$\mathrm{infDist}(A_i', \gamma(\mathbb{R})) \le \delta$, then their maximal pairwise distance is at
least
$$\min\!\left(1.2\,\mathcal{A}_{\mathcal{L}}^{1/3}\kappa^{-1/3} - 2\delta,\,
  \frac{\pi\tau}{\kappa^2 + \tau^2} - 2\delta\right).$$ -/
theorem helix_close_affineLattice_lower_bound {v₀ v₁ v₂ v₃ : ℝ³}
    (hv : LinearIndependent ℝ ![v₁, v₂, v₃]) {γ : ℝ → ℝ³} {κ τ δ : ℝ}
    (hγ : IsUnitSpeedHelix γ κ τ) (hτ : 0 < τ) (hδ0 : 0 ≤ δ)
    (hδ_le :
      let D_L := affineLatticeMinDist v₁ v₂ v₃
      let A_L := affineLatticeCrossMinArea v₁ v₂ v₃
      δ ≤ min (D_L / 4)
        (min (4 * D_L ^ 2 * κ ^ 2 / (11 * Real.pi ^ 3 * √(κ ^ 2 + τ ^ 2)))
          (2 * A_L / (11 * Real.pi) * √(κ ^ 2 + τ ^ 2))))
    {A₀' A₁' A₂' : ℝ³}
    (hA₀L : A₀' ∈ affineLattice v₀ v₁ v₂ v₃)
    (hA₁L : A₁' ∈ affineLattice v₀ v₁ v₂ v₃)
    (hA₂L : A₂' ∈ affineLattice v₀ v₁ v₂ v₃)
    (hA₀H : Metric.infDist A₀' (Set.range γ) ≤ δ)
    (hA₁H : Metric.infDist A₁' (Set.range γ) ≤ δ)
    (hA₂H : Metric.infDist A₂' (Set.range γ) ≤ δ)
    (h01 : A₀' ≠ A₁') (h12 : A₁' ≠ A₂') (h02 : A₀' ≠ A₂') :
    let A_L := affineLatticeCrossMinArea v₁ v₂ v₃
    min ((1.2 : ℝ) * A_L ^ ((1 : ℝ) / 3) * κ ^ (-(1 : ℝ) / 3) - 2 * δ)
        (Real.pi * τ / (κ ^ 2 + τ ^ 2) - 2 * δ) ≤
      max (dist A₀' A₁') (max (dist A₁' A₂') (dist A₀' A₂')) :=
  helix_close_affineLattice_lower_bound_of_exists hv hγ hτ hδ0 hδ_le hA₀L hA₁L hA₂L
    ((infDist_range_helix_le_iff hγ hτ.ne' A₀').mp hA₀H)
    ((infDist_range_helix_le_iff hγ hτ.ne' A₁').mp hA₁H)
    ((infDist_range_helix_le_iff hγ hτ.ne' A₂').mp hA₂H) h01 h12 h02

/-- Specialization of the three-point helix-proximity lower bound to the standard integer lattice
$\mathbb{Z}^3$ ($\mathcal{D}_{\mathbb{Z}^3} = 1$, $\mathcal{A}_{\mathbb{Z}^3} = 1/2$). -/
theorem helix_close_stdIntLattice_lower_bound {γ : ℝ → ℝ³} {κ τ δ : ℝ}
    (hγ : IsUnitSpeedHelix γ κ τ) (hτ : 0 < τ) (hδ0 : 0 ≤ δ)
    (hδ_le :
      δ ≤ min (1 / 4 : ℝ)
        (min (4 * κ ^ 2 / (11 * Real.pi ^ 3 * √(κ ^ 2 + τ ^ 2)))
          (1 / (11 * Real.pi) * √(κ ^ 2 + τ ^ 2))))
    {A₀' A₁' A₂' : ℝ³}
    (hA₀L : A₀' ∈ EuclideanLattice.stdIntLattice 3)
    (hA₁L : A₁' ∈ EuclideanLattice.stdIntLattice 3)
    (hA₂L : A₂' ∈ EuclideanLattice.stdIntLattice 3)
    (hA₀H : Metric.infDist A₀' (Set.range γ) ≤ δ)
    (hA₁H : Metric.infDist A₁' (Set.range γ) ≤ δ)
    (hA₂H : Metric.infDist A₂' (Set.range γ) ≤ δ)
    (h01 : A₀' ≠ A₁') (h12 : A₁' ≠ A₂') (h02 : A₀' ≠ A₂') :
    min ((1.2 : ℝ) * (1 / 2 : ℝ) ^ ((1 : ℝ) / 3) * κ ^ (-(1 : ℝ) / 3) - 2 * δ)
        (Real.pi * τ / (κ ^ 2 + τ ^ 2) - 2 * δ) ≤
      max (dist A₀' A₁') (max (dist A₁' A₂') (dist A₀' A₂')) := by
  let e₀ := EuclideanSpace.basisFun (Fin 3) ℝ 0
  let e₁ := EuclideanSpace.basisFun (Fin 3) ℝ 1
  let e₂ := EuclideanSpace.basisFun (Fin 3) ℝ 2
  have hv_ind : LinearIndependent ℝ ![e₀, e₁, e₂] := by
    have hb := (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.linearIndependent
    convert hb using 1
    ext i
    fin_cases i <;> rfl
  have hmem : ∀ P : ℝ³, P ∈ EuclideanLattice.stdIntLattice 3 → P ∈ affineLattice 0 e₀ e₁ e₂ := by
    intro P hP
    rwa [affineLattice_stdIntBasis_eq]
  have hδ_le' :
      δ ≤ min (affineLatticeMinDist e₀ e₁ e₂ / 4)
        (min (4 * affineLatticeMinDist e₀ e₁ e₂ ^ 2 * κ ^ 2 / (11 * Real.pi ^ 3 * √(κ ^ 2 + τ ^ 2)))
          (2 * affineLatticeCrossMinArea e₀ e₁ e₂ / (11 * Real.pi) * √(κ ^ 2 + τ ^ 2))) := by
    simp only [e₀, e₁, e₂, affineLatticeMinDist_stdIntBasis, affineLatticeCrossMinArea_stdIntBasis]
    simpa [show (2 : ℝ) * (1 / 2) / (11 * Real.pi) = 1 / (11 * Real.pi) by ring] using hδ_le
  have hres := helix_close_affineLattice_lower_bound hv_ind hγ hτ hδ0 hδ_le'
    (hmem A₀' hA₀L) (hmem A₁' hA₁L) (hmem A₂' hA₂L) hA₀H hA₁H hA₂H h01 h12 h02
  dsimp only at hres
  rw [affineLatticeCrossMinArea_stdIntBasis] at hres
  exact hres

end Papers.arxiv_2303_00545
