module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lavanya V Salian, Samala Rathan,
   "Exponential approximation space reconstruction WENO scheme for dispersive PDEs",
   arXiv:2309.09926, https://arxiv.org/abs/2309.09926, DOI: https://doi.org/10.1002/mma.9720.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_09926.DispersivePDEs

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Rosenau–Hyman $K(2,2)$ and $K(3,3)$ Compacton Benchmarks and Erratum 7 (Examples 5–6)

Exact compacton solution verifications (interior and exterior), continuity and edge
non-differentiability, support width, breakup/splitting/collision initial data, exact
dispersion relation, and Erratum 7 speed correction (`arXiv:2309.09926`).

## Main declarations

- Example 5 ($K(2,2)$, `lines 1083–1218`): `Papers.arxiv_2309_09926.compactonK22`,
  `Papers.arxiv_2309_09926.continuous_compactonK22`,
  `Papers.arxiv_2309_09926.hasDerivAt_compactonK22`,
  `Papers.arxiv_2309_09926.isRosenauHymanSolOn_compactonK22_interior`,
  `Papers.arxiv_2309_09926.isRosenauHymanSolOn_compactonK22_exterior`,
  `Papers.arxiv_2309_09926.support_compactonK22_subset`,
  `Papers.arxiv_2309_09926.compactonK22_support_width`,
  `Papers.arxiv_2309_09926.compactonK22BreakupIC`.
- Example 6 ($K(3,3)$ & Erratum 7, `lines 1221–1257`):
  `Papers.arxiv_2309_09926.compactonK33`,
  `Papers.arxiv_2309_09926.continuous_compactonK33`,
  `Papers.arxiv_2309_09926.not_differentiableAt_compactonK33_right_edge`,
  `Papers.arxiv_2309_09926.isRosenauHymanSolOn_compactonK33_interior`,
  `Papers.arxiv_2309_09926.isRosenauHymanSolOn_compactonK33_exterior`,
  `Papers.arxiv_2309_09926.compactonK33SplitIC`,
  `Papers.arxiv_2309_09926.compactonK33CollisionIC`,
  `Papers.arxiv_2309_09926.travelingCosK33_pde_iff`,
  `Papers.arxiv_2309_09926.compactonK33Collision_erratum7`.

## Source correspondence

`Dispersive_LR.tex`: `\label{example:4a}` / `\label{example:4b}`
(lines 1083–1095, 1210–1216) and `\label{example:5}` / `\label{eqn:5b}` (lines 1221–1255).

## Formalization Notes

Erratum 7 (`line 1245`): for the three colliding $K(3,3)$ compactons of Example 6 with
amplitudes $\sqrt{3}, 3/2, \sqrt{3/2}$ initially centered at $x_0 = 10, 25, 40$, the paper
writes "three compactons with different speeds ($c = 10, 25, 40$)", confusing the centers
$x_0$ with the propagation speeds. By `travelingCosK33_pde_iff`, $A \cos((x - x_0 - ct)/3)$
solves $u_t + (u^3)_x + (u^3)_{xxx} = 0$ iff $c = 2 A^2 / 3$. Thus the true speeds are
$c = 2, 3/2, 1$, whereas $c = 10, 25, 40$ fail the PDE (`compactonK33Collision_erratum7`).
-/

public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2309_09926

/-! #### Example 5: Rosenau–Hyman $K(2,2)$ Compacton (`lines 1083–1218`) -/

/-- Exact $K(2,2)$ compacton:
$(4c/3)\cos^2((x - ct)/4)$ for $|x - ct| \le 2\pi$, and `0` elsewhere. -/
noncomputable def compactonK22 (c t x : ℝ) : ℝ :=
  if |x - c * t| ≤ 2 * Real.pi then (4 * c / 3) * Real.cos ((x - c * t) / 4) ^ 2 else 0

lemma compactonK22_def (c t x : ℝ) :
    compactonK22 c t x =
      if |x - c * t| ≤ 2 * Real.pi then (4 * c / 3) * Real.cos ((x - c * t) / 4) ^ 2 else 0 := by
  rfl

@[simp, grind =] lemma compactonK22_of_abs_le {c t x : ℝ} (hx : |x - c * t| ≤ 2 * Real.pi) :
    compactonK22 c t x = (4 * c / 3) * Real.cos ((x - c * t) / 4) ^ 2 := by
  simp only [compactonK22_def, hx, ↓reduceIte]

@[simp, grind =] lemma compactonK22_of_lt_abs {c t x : ℝ} (hx : 2 * Real.pi < |x - c * t|) :
    compactonK22 c t x = 0 := by
  simp only [compactonK22_def, not_le.mpr hx, ↓reduceIte]

/-- Global spatial continuity of `compactonK22 c t`. -/
theorem continuous_compactonK22 (c t : ℝ) : Continuous (compactonK22 c t) := by
  rw [show compactonK22 c t = fun x ↦ if |x - c * t| ≤ 2 * Real.pi then
      (4 * c / 3) * Real.cos ((x - c * t) / 4) ^ 2 else 0 from funext (compactonK22_def c t)]
  refine continuous_if_abs_le (by positivity) (c * t) (by fun_prop) ?_ ?_
  · rw [show (c * t - 2 * Real.pi - c * t) / 4 = -(Real.pi / 2) by ring,
      Real.cos_neg, Real.cos_pi_div_two]
    norm_num
  · rw [show (c * t + 2 * Real.pi - c * t) / 4 = Real.pi / 2 by ring, Real.cos_pi_div_two]
    norm_num

private lemma hasDerivAt_compactonK22_branch (c t x : ℝ) :
    HasDerivAt (fun y ↦ (4 * c / 3) * Real.cos ((y - c * t) / 4) ^ 2)
      (-(c / 3) * Real.sin ((x - c * t) / 2)) x := by
  have hlin : HasDerivAt (fun y : ℝ ↦ (y - c * t) / 4) (1 / 4) x := by
    simpa using ((hasDerivAt_id x).sub_const (c * t)).div_const 4
  have hcos : HasDerivAt (fun y ↦ Real.cos ((y - c * t) / 4))
      (-Real.sin ((x - c * t) / 4) * (1 / 4)) x := (Real.hasDerivAt_cos _).comp x hlin
  refine ((hcos.pow 2).const_mul (4 * c / 3)).congr_deriv ?_
  have hsin2 := Real.sin_two_mul ((x - c * t) / 4)
  rw [show 2 * ((x - c * t) / 4) = (x - c * t) / 2 by ring] at hsin2
  linear_combination (c / 3) * hsin2

/-- Global differentiability of `compactonK22 c t` at every `x : ℝ`, including `c * t ± 2π`. -/
theorem hasDerivAt_compactonK22 (c t x : ℝ) :
    HasDerivAt (compactonK22 c t)
      (if |x - c * t| ≤ 2 * Real.pi then -(c / 3) * Real.sin ((x - c * t) / 2) else 0) x := by
  let F : ℝ → ℝ := fun y ↦ (4 * c / 3) * Real.cos ((y - c * t) / 4) ^ 2
  have hF := hasDerivAt_compactonK22_branch c t
  rcases lt_trichotomy |x - c * t| (2 * Real.pi) with hlt | heq | hgt
  · simp only [hlt.le, ↓reduceIte]
    refine (hF x).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt (by fun_prop : Continuous fun y ↦ |y - c * t|)
      continuous_const).mem_nhds hlt] with y hy
    exact compactonK22_of_abs_le hy.le
  · simp only [heq.le, ↓reduceIte]
    rcases eq_or_eq_neg_of_abs_eq heq with hpos | hneg
    · have hsin : Real.sin ((x - c * t) / 2) = 0 := by
        rw [show (x - c * t) / 2 = Real.pi by linarith, Real.sin_pi]
      rw [hsin, mul_zero]
      have h0 : compactonK22 c t x = 0 := by
        rw [compactonK22_of_abs_le heq.le, show (x - c * t) / 4 = Real.pi / 2 by linarith,
          Real.cos_pi_div_two]; norm_num
      have hleft : HasDerivWithinAt (compactonK22 c t) 0 (Set.Iic x) x := by
        refine ((by simpa [hsin] using (hF x).hasDerivWithinAt :
            HasDerivWithinAt F 0 (Set.Iic x) x).congr_of_eventuallyEq ?_
            (compactonK22_of_abs_le heq.le))
        filter_upwards [Ioc_mem_nhdsLE (by linarith [Real.pi_pos] : c * t - 2 * Real.pi < x)]
          with y hy
        exact compactonK22_of_abs_le (abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩)
      have hright : HasDerivWithinAt (compactonK22 c t) 0 (Set.Ici x) x := by
        refine (hasDerivWithinAt_const x (Set.Ici x) (0 : ℝ)).congr (fun y hy ↦ ?_) h0
        rcases eq_or_lt_of_le (Set.mem_Ici.mp hy) with hyx | hxy
        · subst hyx; exact h0
        · exact compactonK22_of_lt_abs (lt_of_lt_of_le (by linarith) (le_abs_self _))
      exact (hleft.union hright).hasDerivAt (by rw [Set.Iic_union_Ici]; exact univ_mem)
    · have hsin : Real.sin ((x - c * t) / 2) = 0 := by
        rw [show (x - c * t) / 2 = -Real.pi by linarith, Real.sin_neg, Real.sin_pi, neg_zero]
      rw [hsin, mul_zero]
      have h0 : compactonK22 c t x = 0 := by
        rw [compactonK22_of_abs_le heq.le, show (x - c * t) / 4 = -(Real.pi / 2) by linarith,
          Real.cos_neg, Real.cos_pi_div_two]; norm_num
      have hleft : HasDerivWithinAt (compactonK22 c t) 0 (Set.Iic x) x := by
        refine (hasDerivWithinAt_const x (Set.Iic x) (0 : ℝ)).congr (fun y hy ↦ ?_) h0
        rcases eq_or_lt_of_le (Set.mem_Iic.mp hy) with hyx | hyx
        · subst hyx; exact h0
        · exact compactonK22_of_lt_abs (by rw [abs_of_neg (by linarith [Real.pi_pos])]; linarith)
      have hright : HasDerivWithinAt (compactonK22 c t) 0 (Set.Ici x) x := by
        refine ((by simpa [hsin] using (hF x).hasDerivWithinAt :
            HasDerivWithinAt F 0 (Set.Ici x) x).congr_of_eventuallyEq ?_
            (compactonK22_of_abs_le heq.le))
        filter_upwards [Ico_mem_nhdsGE (by linarith [Real.pi_pos] : x < c * t + 2 * Real.pi)]
          with y hy
        exact compactonK22_of_abs_le (abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩)
      exact (hleft.union hright).hasDerivAt (by rw [Set.Iic_union_Ici]; exact univ_mem)
  · simp only [not_le.mpr hgt, ↓reduceIte]
    refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_const
      (by fun_prop : Continuous fun y ↦ |y - c * t|)).mem_nhds hgt] with y hy
    exact compactonK22_of_lt_abs hy

private lemma compactonK22_sq_formula (c t y : ℝ) :
    ((4 * c / 3) * Real.cos ((y - c * t) / 4) ^ 2) ^ 2 =
      2 * c ^ 2 / 3 + (8 * c ^ 2 / 9) * Real.cos ((1 / 2) * y + (-(c * t / 2))) +
        (2 * c ^ 2 / 9) * Real.cos (1 * y + (-(c * t))) := by
  set θ := (y - c * t) / 4
  have h2 : Real.cos θ ^ 2 = (1 + Real.cos (2 * θ)) / 2 := by linarith [Real.cos_two_mul θ]
  have h4 : Real.cos (2 * θ) ^ 2 = (1 + Real.cos (4 * θ)) / 2 := by
    have := Real.cos_two_mul (2 * θ); rw [show 2 * (2 * θ) = 4 * θ by ring] at this; linarith
  have hcos4 : Real.cos θ ^ 4 =
      3 / 8 + (1 / 2) * Real.cos (2 * θ) + (1 / 8) * Real.cos (4 * θ) := by
    calc Real.cos θ ^ 4 = ((1 + Real.cos (2 * θ)) / 2) ^ 2 := by rw [← h2]; ring
      _ = (1 + 2 * Real.cos (2 * θ) + (1 + Real.cos (4 * θ)) / 2) / 4 := by rw [← h4]; ring
      _ = 3 / 8 + (1 / 2) * Real.cos (2 * θ) + (1 / 8) * Real.cos (4 * θ) := by ring
  have ha1 : (1 / 2 : ℝ) * y + -(c * t / 2) = 2 * θ := by dsimp [θ]; ring
  have ha2 : 1 * y + -(c * t) = 4 * θ := by dsimp [θ]; ring
  rw [ha1, ha2]
  calc ((4 * c / 3) * Real.cos θ ^ 2) ^ 2 = (16 * c ^ 2 / 9) * Real.cos θ ^ 4 := by ring
    _ = (16 * c ^ 2 / 9) *
          (3 / 8 + (1 / 2) * Real.cos (2 * θ) + (1 / 8) * Real.cos (4 * θ)) := by rw [hcos4]
    _ = _ := by ring

/-- Interior $K(2,2)$ PDE verification for `compactonK22`. -/
theorem isRosenauHymanSolOn_compactonK22_interior (c : ℝ) {Ω T : Set ℝ}
    (hΩT : ∀ t ∈ T, ∀ x ∈ Ω, |x - c * t| < 2 * Real.pi) :
    IsRosenauHymanSolOn 2 (compactonK22 c) Ω T := by
  rw [isRosenauHymanSolOn_iff]
  intro t ht x hx
  have hlt : |x - c * t| < 2 * Real.pi := hΩT t ht x hx
  have hev_t : (fun s ↦ compactonK22 c s x) =ᶠ[𝓝 t]
      fun s ↦ (4 * c / 3) * Real.cos ((x - c * s) / 4) ^ 2 := by
    filter_upwards [(isOpen_lt (by fun_prop : Continuous fun s ↦ |x - c * s|)
      continuous_const).mem_nhds hlt] with s hs
    exact compactonK22_of_abs_le hs.le
  have hdt_branch : HasDerivAt (fun s ↦ (4 * c / 3) * Real.cos ((x - c * s) / 4) ^ 2)
      ((c ^ 2 / 3) * Real.sin ((x - c * t) / 2)) t := by
    have hlin : HasDerivAt (fun s : ℝ ↦ (x - c * s) / 4) (-c / 4) t :=
      ((((hasDerivAt_id t).const_mul c).const_sub x).div_const 4).congr_deriv (by ring)
    have hcos : HasDerivAt (fun s ↦ Real.cos ((x - c * s) / 4))
        (-Real.sin ((x - c * t) / 4) * (-c / 4)) t := (Real.hasDerivAt_cos _).comp t hlin
    refine ((hcos.pow 2).const_mul (4 * c / 3)).congr_deriv ?_
    have hsin2 := Real.sin_two_mul ((x - c * t) / 4)
    rw [show 2 * ((x - c * t) / 4) = (x - c * t) / 2 by ring] at hsin2
    linear_combination -(c ^ 2 / 3) * hsin2
  have hdt := hdt_branch.congr_of_eventuallyEq hev_t
  let φ : ℝ → ℝ := fun y ↦ 2 * c ^ 2 / 3 +
    (8 * c ^ 2 / 9) * Real.cos ((1 / 2) * y + (-(c * t / 2))) +
    (2 * c ^ 2 / 9) * Real.cos (1 * y + (-(c * t)))
  have hev_x : (fun y ↦ compactonK22 c t y ^ 2) =ᶠ[𝓝 x] φ := by
    filter_upwards [(isOpen_lt (by fun_prop : Continuous fun y ↦ |y - c * t|)
      continuous_const).mem_nhds hlt] with y hy
    rw [compactonK22_of_abs_le hy.le, compactonK22_sq_formula]
  have hcont3 : ContDiffAt ℝ 3 (fun y ↦ compactonK22 c t y ^ 2) x :=
    (by fun_prop : ContDiff ℝ 3 φ).contDiffAt.congr_of_eventuallyEq hev_x
  refine ⟨hdt.differentiableAt, hcont3.of_le (by norm_num), hcont3, ?_⟩
  rw [hdt.deriv, hev_x.deriv_eq, hev_x.iteratedDeriv_eq 3, deriv_cos_comb,
    iteratedDeriv_three_cos_comb, show (1 / 2 : ℝ) * x + -(c * t / 2) = (x - c * t) / 2 by ring]
  ring

/-- Time-slice interior $K(2,2)$ PDE verification on `{x | |x - c * t| < 2π}`. -/
theorem isRosenauHymanSolOn_compactonK22_interior_slice (c t : ℝ) :
    IsRosenauHymanSolOn 2 (compactonK22 c) {x | |x - c * t| < 2 * Real.pi} {t} :=
  isRosenauHymanSolOn_compactonK22_interior c fun _ ht _ hx ↦ by rwa [Set.mem_singleton_iff.mp ht]

/-- Exterior $K(2,2)$ PDE verification strictly outside `|x - c * t| ≤ 2π`. -/
theorem isRosenauHymanSolOn_compactonK22_exterior (c : ℝ) {Ω T : Set ℝ}
    (hΩT : ∀ t ∈ T, ∀ x ∈ Ω, 2 * Real.pi < |x - c * t|) :
    IsRosenauHymanSolOn 2 (compactonK22 c) Ω T := by
  refine isRosenauHymanSolOn_of_locally_zero (by norm_num) fun t ht x hx ↦ ⟨?_, ?_⟩
  · filter_upwards [(isOpen_lt continuous_const
      (by fun_prop : Continuous fun s ↦ |x - c * s|)).mem_nhds (hΩT t ht x hx)] with s hs
    exact compactonK22_of_lt_abs hs
  · filter_upwards [(isOpen_lt continuous_const
      (by fun_prop : Continuous fun y ↦ |y - c * t|)).mem_nhds (hΩT t ht x hx)] with y hy
    exact compactonK22_of_lt_abs hy

/-- Time-slice exterior $K(2,2)$ PDE verification on `{x | 2π < |x - c * t|}`. -/
theorem isRosenauHymanSolOn_compactonK22_exterior_slice (c t : ℝ) :
    IsRosenauHymanSolOn 2 (compactonK22 c) {x | 2 * Real.pi < |x - c * t|} {t} :=
  isRosenauHymanSolOn_compactonK22_exterior c fun _ ht _ hx ↦ by rwa [Set.mem_singleton_iff.mp ht]

/-- Support inclusion `Function.support (compactonK22 c t) ⊆ [c * t - 2π, c * t + 2π]`. -/
theorem support_compactonK22_subset (c t : ℝ) :
    Function.support (compactonK22 c t) ⊆ Set.Icc (c * t - 2 * Real.pi) (c * t + 2 * Real.pi) := by
  intro x hx
  by_contra hnot
  apply hx
  apply compactonK22_of_lt_abs
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
  rcases hnot with h1 | h2
  · rw [abs_of_neg (by linarith [Real.pi_pos])]; linarith
  · rw [abs_of_nonneg (by linarith [Real.pi_pos])]; linarith

/-- For `c ≠ 0`, `Function.support (compactonK22 c t) = (c * t - 2π, c * t + 2π)`. -/
theorem support_compactonK22_eq_Ioo {c : ℝ} (hc : c ≠ 0) (t : ℝ) :
    Function.support (compactonK22 c t) = Set.Ioo (c * t - 2 * Real.pi) (c * t + 2 * Real.pi) := by
  ext x; rw [Function.mem_support, Set.mem_Ioo]
  constructor
  · intro hne
    by_contra hnot
    rw [not_and_or, not_lt, not_lt] at hnot
    rcases hnot with h1 | h2
    · rcases eq_or_lt_of_le h1 with rfl | hlt
      · have habs : |c * t - 2 * Real.pi - c * t| ≤ 2 * Real.pi := by
          rw [show c * t - 2 * Real.pi - c * t = -(2 * Real.pi) by ring, abs_neg,
            abs_of_pos Real.two_pi_pos]
        rw [compactonK22_of_abs_le habs,
          show (c * t - 2 * Real.pi - c * t) / 4 = -(Real.pi / 2) by ring] at hne
        simp at hne
      · exact hne (compactonK22_of_lt_abs
          (by rw [abs_of_neg (by linarith [Real.pi_pos])]; linarith))
    · rcases eq_or_lt_of_le h2 with rfl | hlt
      · have habs : |c * t + 2 * Real.pi - c * t| ≤ 2 * Real.pi := by
          rw [show c * t + 2 * Real.pi - c * t = 2 * Real.pi by ring,
            abs_of_pos Real.two_pi_pos]
        rw [compactonK22_of_abs_le habs,
          show (c * t + 2 * Real.pi - c * t) / 4 = Real.pi / 2 by ring] at hne
        simp at hne
      · exact hne (compactonK22_of_lt_abs
          (by rw [abs_of_nonneg (by linarith [Real.pi_pos])]; linarith))
  · rintro ⟨h1, h2⟩
    have habs : |x - c * t| < 2 * Real.pi := abs_lt.mpr ⟨by linarith, by linarith⟩
    rw [compactonK22_of_abs_le habs.le]
    have hcos_pos : 0 < Real.cos ((x - c * t) / 4) := Real.cos_pos_of_mem_Ioo
      ⟨by linarith [(abs_lt.mp habs).1], by linarith [(abs_lt.mp habs).2]⟩
    exact mul_ne_zero (div_ne_zero (mul_ne_zero (by norm_num) hc) (by norm_num))
      (pow_ne_zero 2 hcos_pos.ne')

/-- Constant compacton support width `4π`, independent of nonzero speed `c` and time `t`. -/
theorem compactonK22_support_width {c : ℝ} (hc : c ≠ 0) (t : ℝ) :
    ∃ a b : ℝ, Function.support (compactonK22 c t) = Set.Ioo a b ∧ b - a = 4 * Real.pi :=
  ⟨c * t - 2 * Real.pi, c * t + 2 * Real.pi, support_compactonK22_eq_Ioo hc t, by ring⟩

/-- Compacton–anticompacton breakup initial datum (`\label{example:4b}`, line 1211). -/
noncomputable def compactonK22BreakupIC (x : ℝ) : ℝ :=
  if -4 * Real.pi ≤ x ∧ x ≤ 4 * Real.pi then (4 / 3) * Real.cos (x / 8) ^ 2 else 0

lemma compactonK22BreakupIC_def (x : ℝ) :
    compactonK22BreakupIC x =
      if -4 * Real.pi ≤ x ∧ x ≤ 4 * Real.pi then (4 / 3) * Real.cos (x / 8) ^ 2 else 0 := by rfl

@[grind =] lemma compactonK22BreakupIC_of_mem {x : ℝ}
    (hx₁ : -4 * Real.pi ≤ x) (hx₂ : x ≤ 4 * Real.pi) :
    compactonK22BreakupIC x = (4 / 3) * Real.cos (x / 8) ^ 2 := by
  simp only [compactonK22BreakupIC_def, hx₁, hx₂, and_self, ↓reduceIte]

@[grind =] lemma compactonK22BreakupIC_of_not_mem {x : ℝ}
    (hx : ¬ (-4 * Real.pi ≤ x ∧ x ≤ 4 * Real.pi)) :
    compactonK22BreakupIC x = 0 := by
  simp only [compactonK22BreakupIC_def, hx, ↓reduceIte]

/-- Global continuity of `compactonK22BreakupIC`. -/
theorem continuous_compactonK22BreakupIC : Continuous compactonK22BreakupIC := by
  rw [show compactonK22BreakupIC = fun x ↦
      if -4 * Real.pi ≤ x ∧ x ≤ 4 * Real.pi then (4 / 3) * Real.cos (x / 8) ^ 2 else 0 from
    funext compactonK22BreakupIC_def]
  refine continuous_if_Icc (by linarith [Real.pi_pos]) (by fun_prop) ?_ ?_
  · rw [show (-4 * Real.pi) / 8 = -(Real.pi / 2) by ring, Real.cos_neg, Real.cos_pi_div_two]
    norm_num
  · rw [show (4 * Real.pi) / 8 = Real.pi / 2 by ring, Real.cos_pi_div_two]
    norm_num

/-! #### Example 6: Rosenau–Hyman $K(3,3)$ Compactons & Erratum 7 (`lines 1221–1257`) -/

/-- Exact $K(3,3)$ compacton: `sgn * √(3c/2) * cos((x - ct)/3)` for
`|x - ct| ≤ 3π/2`, and `0` elsewhere. -/
noncomputable def compactonK33 (sgn c t x : ℝ) : ℝ :=
  if |x - c * t| ≤ 3 * Real.pi / 2 then
    sgn * Real.sqrt (3 * c / 2) * Real.cos ((x - c * t) / 3)
  else 0

lemma compactonK33_def (sgn c t x : ℝ) :
    compactonK33 sgn c t x =
      if |x - c * t| ≤ 3 * Real.pi / 2 then
        sgn * Real.sqrt (3 * c / 2) * Real.cos ((x - c * t) / 3)
      else 0 := by rfl

@[simp, grind =] lemma compactonK33_of_abs_le {sgn c t x : ℝ}
    (hx : |x - c * t| ≤ 3 * Real.pi / 2) :
    compactonK33 sgn c t x = sgn * Real.sqrt (3 * c / 2) * Real.cos ((x - c * t) / 3) := by
  simp only [compactonK33_def, hx, ↓reduceIte]

@[simp, grind =] lemma compactonK33_of_lt_abs {sgn c t x : ℝ}
    (hx : 3 * Real.pi / 2 < |x - c * t|) : compactonK33 sgn c t x = 0 := by
  simp only [compactonK33_def, not_le.mpr hx, ↓reduceIte]

/-- Global spatial continuity of `compactonK33 sgn c t`. -/
theorem continuous_compactonK33 (sgn c t : ℝ) : Continuous (compactonK33 sgn c t) := by
  rw [show compactonK33 sgn c t = fun x ↦ if |x - c * t| ≤ 3 * Real.pi / 2 then
      sgn * Real.sqrt (3 * c / 2) * Real.cos ((x - c * t) / 3) else 0 from
    funext (compactonK33_def sgn c t)]
  refine continuous_if_abs_le (by positivity) (c * t) (by fun_prop) ?_ ?_
  · rw [show (c * t - 3 * Real.pi / 2 - c * t) / 3 = -(Real.pi / 2) by ring,
      Real.cos_neg, Real.cos_pi_div_two, mul_zero]
  · rw [show (c * t + 3 * Real.pi / 2 - c * t) / 3 = Real.pi / 2 by ring,
      Real.cos_pi_div_two, mul_zero]

/-- Non-differentiability of `compactonK33 sgn c t` at the right edge `c * t + 3π/2` when
`sgn ≠ 0` and `0 < c`. -/
theorem not_differentiableAt_compactonK33_right_edge {sgn c : ℝ} (hsgn : sgn ≠ 0)
    (hc : 0 < c) (t : ℝ) :
    ¬ DifferentiableAt ℝ (compactonK33 sgn c t) (c * t + 3 * Real.pi / 2) := by
  intro hdiff
  set x₀ : ℝ := c * t + 3 * Real.pi / 2
  set d : ℝ := deriv (compactonK33 sgn c t) x₀
  have hd : HasDerivAt (compactonK33 sgn c t) d x₀ := hdiff.hasDerivAt
  have h0 : compactonK33 sgn c t x₀ = 0 := by
    have habs : |x₀ - c * t| ≤ 3 * Real.pi / 2 := by
      dsimp [x₀]; rw [add_sub_cancel_left, abs_of_pos (by positivity)]
    rw [compactonK33_of_abs_le habs,
      show (x₀ - c * t) / 3 = Real.pi / 2 by dsimp [x₀]; ring, Real.cos_pi_div_two, mul_zero]
  have hright : HasDerivWithinAt (compactonK33 sgn c t) 0 (Set.Ici x₀) x₀ := by
    refine (hasDerivWithinAt_const x₀ (Set.Ici x₀) (0 : ℝ)).congr (fun y hy ↦ ?_) h0
    rcases eq_or_lt_of_le (Set.mem_Ici.mp hy) with rfl | hlt
    · exact h0
    · exact compactonK33_of_lt_abs
        (by dsimp [x₀] at hlt; rw [abs_of_pos (by linarith [Real.pi_pos])]; linarith)
  have hd_zero : d = 0 :=
    (uniqueDiffOn_Ici x₀ x₀ le_rfl).eq_deriv (Set.Ici x₀) hd.hasDerivWithinAt hright
  let F : ℝ → ℝ := fun y ↦ sgn * Real.sqrt (3 * c / 2) * Real.cos ((y - c * t) / 3)
  have hF_deriv : HasDerivAt F (-(1 / 3) * sgn * Real.sqrt (3 * c / 2)) x₀ := by
    have hlin : HasDerivAt (fun y : ℝ ↦ (y - c * t) / 3) (1 / 3) x₀ := by
      simpa using ((hasDerivAt_id x₀).sub_const (c * t)).div_const 3
    refine (((Real.hasDerivAt_cos _).comp x₀ hlin).const_mul
      (sgn * Real.sqrt (3 * c / 2))).congr_deriv ?_
    rw [show (x₀ - c * t) / 3 = Real.pi / 2 by dsimp [x₀]; ring, Real.sin_pi_div_two]; ring
  have hleft : HasDerivWithinAt (compactonK33 sgn c t)
      (-(1 / 3) * sgn * Real.sqrt (3 * c / 2)) (Set.Iic x₀) x₀ := by
    refine hF_deriv.hasDerivWithinAt.congr_of_eventuallyEq ?_ (by
      rw [h0]; simp [F, show (x₀ - c * t) / 3 = Real.pi / 2 by dsimp [x₀]; ring])
    filter_upwards [Ioc_mem_nhdsLE
      (by dsimp [x₀]; linarith [Real.pi_pos] : c * t - 3 * Real.pi / 2 < x₀)] with y hy
    exact compactonK33_of_abs_le
      (abs_le.mpr ⟨by linarith [hy.1], by dsimp [x₀] at hy; linarith [hy.2]⟩)
  have hd_nonzero : d = -(1 / 3) * sgn * Real.sqrt (3 * c / 2) :=
    (uniqueDiffOn_Iic x₀ x₀ le_rfl).eq_deriv (Set.Iic x₀) hd.hasDerivWithinAt hleft
  have hsq : Real.sqrt (3 * c / 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  exact mul_ne_zero (mul_ne_zero (by norm_num) hsgn) hsq (hd_nonzero.symm.trans hd_zero)

private lemma travelingCosK33_cube_formula (A x₀ c t y : ℝ) :
    (A * Real.cos ((y - x₀ - c * t) / 3)) ^ 3 =
      0 + (3 * A ^ 3 / 4) * Real.cos ((1 / 3) * y + (-(x₀ + c * t) / 3)) +
        (A ^ 3 / 4) * Real.cos (1 * y + (-(x₀ + c * t))) := by
  set θ := (y - x₀ - c * t) / 3
  have h3 : Real.cos θ ^ 3 = (3 / 4) * Real.cos θ + (1 / 4) * Real.cos (3 * θ) := by
    linarith [Real.cos_three_mul θ]
  have ha1 : (1 / 3 : ℝ) * y + -(x₀ + c * t) / 3 = θ := by dsimp [θ]; ring
  have ha2 : 1 * y + -(x₀ + c * t) = 3 * θ := by dsimp [θ]; ring
  rw [ha1, ha2]
  calc (A * Real.cos θ) ^ 3 = A ^ 3 * Real.cos θ ^ 3 := by ring
    _ = A ^ 3 * ((3 / 4) * Real.cos θ + (1 / 4) * Real.cos (3 * θ)) := by rw [h3]
    _ = _ := by ring

private lemma travelingCosK33_pde_eval (A x₀ c t x : ℝ) :
    let u : ℝ → ℝ → ℝ := fun s y ↦ A * Real.cos ((y - x₀ - c * s) / 3)
    HasDerivAt (fun s ↦ u s x) ((A * c / 3) * Real.sin ((x - x₀ - c * t) / 3)) t ∧
      ContDiffAt ℝ 3 (fun y ↦ u t y ^ 3) x ∧
      deriv (fun s ↦ u s x) t + deriv (fun y ↦ u t y ^ 3) x +
        iteratedDeriv 3 (fun y ↦ u t y ^ 3) x =
        (A * (c - 2 * A ^ 2 / 3) / 3) * Real.sin ((x - x₀ - c * t) / 3) := by
  intro u
  have hdt : HasDerivAt (fun s ↦ u s x) ((A * c / 3) * Real.sin ((x - x₀ - c * t) / 3)) t := by
    have hlin : HasDerivAt (fun s : ℝ ↦ (x - x₀ - c * s) / 3) (-c / 3) t :=
      ((((hasDerivAt_id t).const_mul c).const_sub (x - x₀)).div_const 3).congr_deriv (by ring)
    exact (((Real.hasDerivAt_cos _).comp t hlin).const_mul A).congr_deriv (by ring)
  have hu3_eq : (fun y ↦ u t y ^ 3) = fun y ↦ 0 +
      (3 * A ^ 3 / 4) * Real.cos ((1 / 3) * y + (-(x₀ + c * t) / 3)) +
      (A ^ 3 / 4) * Real.cos (1 * y + (-(x₀ + c * t))) :=
    funext (travelingCosK33_cube_formula A x₀ c t)
  have hcont3 : ContDiffAt ℝ 3 (fun y ↦ u t y ^ 3) x := by
    rw [hu3_eq]; exact (by fun_prop : ContDiff ℝ 3 _).contDiffAt
  refine ⟨hdt, hcont3, ?_⟩
  rw [hdt.deriv, hu3_eq, deriv_cos_comb, iteratedDeriv_three_cos_comb,
    show (1 / 3 : ℝ) * x + -(x₀ + c * t) / 3 = (x - x₀ - c * t) / 3 by ring]
  ring

/-- Interior $K(3,3)$ PDE verification for `compactonK33` (`sgn ^ 2 = 1`, `0 ≤ c`). -/
theorem isRosenauHymanSolOn_compactonK33_interior {sgn c : ℝ} (hsgn : sgn ^ 2 = 1)
    (hc : 0 ≤ c) {Ω T : Set ℝ} (hΩT : ∀ t ∈ T, ∀ x ∈ Ω, |x - c * t| < 3 * Real.pi / 2) :
    IsRosenauHymanSolOn 3 (compactonK33 sgn c) Ω T := by
  rw [isRosenauHymanSolOn_iff]
  intro t ht x hx
  have hlt : |x - c * t| < 3 * Real.pi / 2 := hΩT t ht x hx
  set A : ℝ := sgn * Real.sqrt (3 * c / 2)
  have hA2 : 2 * A ^ 2 / 3 = c := by
    have hsq : Real.sqrt (3 * c / 2) ^ 2 = 3 * c / 2 := Real.sq_sqrt (by positivity)
    calc 2 * A ^ 2 / 3 = 2 * (sgn ^ 2 * Real.sqrt (3 * c / 2) ^ 2) / 3 := by dsimp [A]; ring
      _ = 2 * (1 * (3 * c / 2)) / 3 := by rw [hsgn, hsq]
      _ = c := by ring
  obtain ⟨hdt_b, hcont3_b, hpde_b⟩ := travelingCosK33_pde_eval A 0 c t x
  have hev_t : (fun s ↦ compactonK33 sgn c s x) =ᶠ[𝓝 t]
      fun s ↦ A * Real.cos ((x - 0 - c * s) / 3) := by
    filter_upwards [(isOpen_lt (by fun_prop : Continuous fun s ↦ |x - c * s|)
      continuous_const).mem_nhds hlt] with s hs
    simpa [A, sub_zero] using compactonK33_of_abs_le hs.le
  have hev_x : (fun y ↦ compactonK33 sgn c t y ^ 3) =ᶠ[𝓝 x]
      fun y ↦ (A * Real.cos ((y - 0 - c * t) / 3)) ^ 3 := by
    filter_upwards [(isOpen_lt (by fun_prop : Continuous fun y ↦ |y - c * t|)
      continuous_const).mem_nhds hlt] with y hy
    simpa [A, sub_zero] using congrArg (· ^ 3) (compactonK33_of_abs_le hy.le)
  have hdt := hdt_b.congr_of_eventuallyEq hev_t
  have hcont3 := hcont3_b.congr_of_eventuallyEq hev_x
  refine ⟨hdt.differentiableAt, hcont3.of_le (by norm_num), hcont3, ?_⟩
  rw [hdt.deriv, hev_x.deriv_eq, hev_x.iteratedDeriv_eq 3]
  have hpde := hpde_b; rw [hdt_b.deriv] at hpde; rw [hpde, hA2, sub_self]; ring

/-- Time-slice interior $K(3,3)$ PDE verification on `{x | |x - c * t| < 3π/2}`. -/
theorem isRosenauHymanSolOn_compactonK33_interior_slice {sgn c : ℝ} (hsgn : sgn ^ 2 = 1)
    (hc : 0 ≤ c) (t : ℝ) :
    IsRosenauHymanSolOn 3 (compactonK33 sgn c) {x | |x - c * t| < 3 * Real.pi / 2} {t} :=
  isRosenauHymanSolOn_compactonK33_interior hsgn hc fun _ ht _ hx ↦ by
    rwa [Set.mem_singleton_iff.mp ht]

/-- Exterior $K(3,3)$ PDE verification strictly outside `|x - c * t| ≤ 3π/2`. -/
theorem isRosenauHymanSolOn_compactonK33_exterior (sgn c : ℝ) {Ω T : Set ℝ}
    (hΩT : ∀ t ∈ T, ∀ x ∈ Ω, 3 * Real.pi / 2 < |x - c * t|) :
    IsRosenauHymanSolOn 3 (compactonK33 sgn c) Ω T := by
  refine isRosenauHymanSolOn_of_locally_zero (by norm_num) fun t ht x hx ↦ ⟨?_, ?_⟩
  · filter_upwards [(isOpen_lt continuous_const
      (by fun_prop : Continuous fun s ↦ |x - c * s|)).mem_nhds (hΩT t ht x hx)] with s hs
    exact compactonK33_of_lt_abs hs
  · filter_upwards [(isOpen_lt continuous_const
      (by fun_prop : Continuous fun y ↦ |y - c * t|)).mem_nhds (hΩT t ht x hx)] with y hy
    exact compactonK33_of_lt_abs hy

/-- Time-slice exterior $K(3,3)$ PDE verification on `{x | 3π/2 < |x - c * t|}`. -/
theorem isRosenauHymanSolOn_compactonK33_exterior_slice (sgn c t : ℝ) :
    IsRosenauHymanSolOn 3 (compactonK33 sgn c) {x | 3 * Real.pi / 2 < |x - c * t|} {t} :=
  isRosenauHymanSolOn_compactonK33_exterior sgn c fun _ ht _ hx ↦ by
    rwa [Set.mem_singleton_iff.mp ht]

/-- Compacton splitting initial datum (`eqn:5b`, line 1250) for $K(3,3)$. -/
noncomputable def compactonK33SplitIC (x : ℝ) : ℝ :=
  if -3 * Real.pi ≤ x ∧ x ≤ 3 * Real.pi then Real.sqrt (3 / 2) * Real.cos (x / 6) else 0

lemma compactonK33SplitIC_def (x : ℝ) :
    compactonK33SplitIC x =
      if -3 * Real.pi ≤ x ∧ x ≤ 3 * Real.pi then
        Real.sqrt (3 / 2) * Real.cos (x / 6)
      else 0 := by rfl

/-- Global continuity of `compactonK33SplitIC`. -/
theorem continuous_compactonK33SplitIC : Continuous compactonK33SplitIC := by
  rw [show compactonK33SplitIC = fun x ↦
      if -3 * Real.pi ≤ x ∧ x ≤ 3 * Real.pi then Real.sqrt (3 / 2) * Real.cos (x / 6) else 0 from
    funext compactonK33SplitIC_def]
  refine continuous_if_Icc (by linarith [Real.pi_pos]) (by fun_prop) ?_ ?_
  · rw [show (-3 * Real.pi) / 6 = -(Real.pi / 2) by ring,
      Real.cos_neg, Real.cos_pi_div_two, mul_zero]
  · rw [show (3 * Real.pi) / 6 = Real.pi / 2 by ring, Real.cos_pi_div_two, mul_zero]

/-- Three-compacton collision initial datum (`lines 1229–1236`) for $K(3,3)$. -/
noncomputable def compactonK33CollisionIC (x : ℝ) : ℝ :=
  if |x - 10| ≤ 3 * Real.pi / 2 then Real.sqrt 3 * Real.cos ((x - 10) / 3)
  else if |x - 25| ≤ 3 * Real.pi / 2 then (3 / 2) * Real.cos ((x - 25) / 3)
  else if |x - 40| ≤ 3 * Real.pi / 2 then Real.sqrt (3 / 2) * Real.cos ((x - 40) / 3)
  else 0

lemma compactonK33CollisionIC_def (x : ℝ) :
    compactonK33CollisionIC x =
      if |x - 10| ≤ 3 * Real.pi / 2 then Real.sqrt 3 * Real.cos ((x - 10) / 3)
      else if |x - 25| ≤ 3 * Real.pi / 2 then (3 / 2) * Real.cos ((x - 25) / 3)
      else if |x - 40| ≤ 3 * Real.pi / 2 then Real.sqrt (3 / 2) * Real.cos ((x - 40) / 3)
      else 0 := by rfl

/-- Exact dispersion relation for $K(3,3)$ cosine traveling waves (Erratum 7):
for `A ≠ 0` and `sin ((x - x₀ - c * t) / 3) ≠ 0`, `A * cos ((y - x₀ - c * s) / 3)` solves
$u_t + (u^3)_x + (u^3)_{xxx} = 0$ at `(t, x)` iff `c = 2 * A ^ 2 / 3`. -/
theorem travelingCosK33_pde_iff {A x₀ c t x : ℝ} (hA : A ≠ 0)
    (hsin : Real.sin ((x - x₀ - c * t) / 3) ≠ 0) :
    let u : ℝ → ℝ → ℝ := fun s y ↦ A * Real.cos ((y - x₀ - c * s) / 3)
    deriv (fun s ↦ u s x) t + deriv (fun y ↦ u t y ^ 3) x +
      iteratedDeriv 3 (fun y ↦ u t y ^ 3) x = 0 ↔ c = 2 * A ^ 2 / 3 := by
  intro u
  have hpde := (travelingCosK33_pde_eval A x₀ c t x).2.2
  change deriv (fun s ↦ u s x) t + deriv (fun y ↦ u t y ^ 3) x +
    iteratedDeriv 3 (fun y ↦ u t y ^ 3) x =
      (A * (c - 2 * A ^ 2 / 3) / 3) * Real.sin ((x - x₀ - c * t) / 3) at hpde
  rw [hpde, mul_eq_zero, or_iff_left hsin, div_eq_zero_iff, or_iff_left (by norm_num),
    mul_eq_zero, or_iff_right hA, sub_eq_zero]

private lemma isRosenauHymanSolOn_travelingCosK33_of_speed {A x₀ c : ℝ}
    (hc : c = 2 * A ^ 2 / 3) :
    IsRosenauHymanSolOn 3 (fun s y ↦ A * Real.cos ((y - x₀ - c * s) / 3)) Set.univ Set.univ := by
  rw [isRosenauHymanSolOn_iff]
  intro t _ x _
  obtain ⟨hdt, hcont3, hpde⟩ := travelingCosK33_pde_eval A x₀ c t x
  refine ⟨hdt.differentiableAt, hcont3.of_le (by norm_num), hcont3, ?_⟩
  rw [hpde, hc, sub_self, mul_zero, zero_div, zero_mul]

private lemma not_isRosenauHymanSolOn_travelingCosK33_of_speed_ne {A x₀ c : ℝ}
    (hA : A ≠ 0) (hc : c ≠ 2 * A ^ 2 / 3) :
    ¬ IsRosenauHymanSolOn 3 (fun s y ↦ A * Real.cos ((y - x₀ - c * s) / 3))
      {x | |x - x₀ - c * 0| < 3 * Real.pi / 2} {0} := by
  intro hsol
  rw [isRosenauHymanSolOn_iff] at hsol
  have hx_mem : x₀ + 1 ∈ {x | |x - x₀ - c * 0| < 3 * Real.pi / 2} := by
    simp only [Set.mem_ofPred_eq, mul_zero, sub_zero, add_sub_cancel_left]
    rw [abs_of_pos one_pos]; linarith [Real.pi_gt_three]
  have hpde := (hsol 0 (Set.mem_singleton 0) (x₀ + 1) hx_mem).2.2.2
  have hsin : Real.sin (((x₀ + 1) - x₀ - c * 0) / 3) ≠ 0 := by
    rw [show ((x₀ + 1) - x₀ - c * 0) / 3 = 1 / 3 by ring]
    exact (Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.pi_gt_three])).ne'
  exact hc ((travelingCosK33_pde_iff hA hsin).mp hpde)

/-- **Erratum 7 (`line 1245`)**: for amplitudes `√3`, `3/2`, `√(3/2)` centered at `10, 25, 40`,
the true $K(3,3)$ wave speeds `2, 3/2, 1` yield global $K(3,3)$ solutions, whereas the paper's
claimed speeds `10, 25, 40` fail the PDE on the interior of each compacton at `t = 0`. -/
theorem compactonK33Collision_erratum7 :
    (IsRosenauHymanSolOn 3 (fun s y ↦ Real.sqrt 3 * Real.cos ((y - 10 - 2 * s) / 3))
        Set.univ Set.univ ∧
      IsRosenauHymanSolOn 3 (fun s y ↦ (3 / 2 : ℝ) * Real.cos ((y - 25 - (3 / 2) * s) / 3))
        Set.univ Set.univ ∧
      IsRosenauHymanSolOn 3 (fun s y ↦ Real.sqrt (3 / 2) * Real.cos ((y - 40 - 1 * s) / 3))
        Set.univ Set.univ) ∧
    (¬ IsRosenauHymanSolOn 3 (fun s y ↦ Real.sqrt 3 * Real.cos ((y - 10 - 10 * s) / 3))
        {x | |x - 10 - 10 * 0| < 3 * Real.pi / 2} {0} ∧
      ¬ IsRosenauHymanSolOn 3 (fun s y ↦ (3 / 2 : ℝ) * Real.cos ((y - 25 - 25 * s) / 3))
        {x | |x - 25 - 25 * 0| < 3 * Real.pi / 2} {0} ∧
      ¬ IsRosenauHymanSolOn 3 (fun s y ↦ Real.sqrt (3 / 2) * Real.cos ((y - 40 - 40 * s) / 3))
        {x | |x - 40 - 40 * 0| < 3 * Real.pi / 2} {0}) := by
  have hc1 : (2 : ℝ) = 2 * Real.sqrt 3 ^ 2 / 3 := by
    rw [Real.sq_sqrt (by norm_num)]; norm_num
  have hc2 : (3 / 2 : ℝ) = 2 * (3 / 2 : ℝ) ^ 2 / 3 := by norm_num
  have hc3 : (1 : ℝ) = 2 * Real.sqrt (3 / 2) ^ 2 / 3 := by
    rw [Real.sq_sqrt (by norm_num)]; norm_num
  refine ⟨⟨isRosenauHymanSolOn_travelingCosK33_of_speed hc1,
      isRosenauHymanSolOn_travelingCosK33_of_speed hc2,
      isRosenauHymanSolOn_travelingCosK33_of_speed hc3⟩, ?_⟩
  exact ⟨not_isRosenauHymanSolOn_travelingCosK33_of_speed_ne
      (Real.sqrt_pos.mpr (by norm_num)).ne' (by linarith),
    not_isRosenauHymanSolOn_travelingCosK33_of_speed_ne (by norm_num) (by linarith),
    not_isRosenauHymanSolOn_travelingCosK33_of_speed_ne
      (Real.sqrt_pos.mpr (by norm_num)).ne' (by linarith)⟩

end Papers.arxiv_2309_09926
