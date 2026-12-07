module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Miller, Alexander K. Y. Tam, Robert
   Marangell, Martin Wechselberger, Bronwyn H. Bradshaw-Hajek, "Analytic shock-fronted solutions
   to a reaction-diffusion equation with negative diffusivity", arXiv:2309.00204 (v2),
   https://arxiv.org/abs/2309.00204. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_00204.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Equal-Area Rule, Symmetric Diffusivity, Jump Length, and Non-Symmetric Quartic Diffusivity

This module formalizes Section 3 and the maximum-jump-length result in Section 4 of Miller, Tam,
Marangell, Wechselberger, and Bradshaw-Hajek, *Analytic shock-fronted solutions to a
reaction--diffusion equation with negative diffusivity* (`arXiv:2309.00204v2`), under standard Lean
axioms.

## Main declarations

* `IsFluxContinuousShock`, `IsDiffContinuousShock`, `IsEqualAreaShock`: shock selection rules.
* `kirchhoffPhi_sub_midpoint_odd`, `isEqualAreaShock_iff_symm_of_symm_diff`,
  `isDiffContinuousShock_of_isEqualAreaShock_of_symm`,
  `isEqualAreaShock_iff_isDiffContinuousShock_of_symm_inj`, `isEqualAreaShock_quadD_iff`,
  `isEqualAreaShock_quadD_shockEndpoints`: symmetric diffusivity characterization, equivalence under
  injectivity on `(b, ∞)`, and specialization to `quadD`.
* `nonMonoSymmD`, `exists_diffContinuous_not_equalArea_nonMonoSymmD`: smooth even polynomial
  counterexample showing that symmetry alone does not imply the converse without monotonicity.
* `hasDerivAt_jumpLength`, `jumpLength_deriv_eq_zero_iff`,
  `jumpLength_strictMax_of_isDiffContinuousShock`: derivative and strict maximality of shock jump
  length at the `Φ'`-continuous shock.
* `quarticD`, `quarticD_symm_iff`, `existsUnique_diffContinuousShock_fig10`,
  `existsUnique_equalAreaShock_fig10`, `fig10_shocks_separation_and_properties`: quartic diffusivity
  and complete shock separation for `a = 1/5, b = 2/5, c = 3/5, d = 1/5`.

## Source correspondence

* `ShockFrontedSolutions_R1.tex` (`arXiv:2309.00204v2`):
  - Section 3 (`section:Nonsymmetric_diffusion`): eqs. `equation:Equal_area_condition` and
    `equation:quarticD`, symmetric diffusivity analysis, and Fig. 10 (`figures:quartic_RD`).
  - Section 4 (`section:Discussion`): maximum jump-length comparison.

## Formalization Notes

In Section 3 (`arXiv:2309.00204v2`), the converse claiming that `Φ'`-continuity implies the
equal-area rule for any diffusivity symmetric about `(a + b) / 2` omits an injectivity or
monotonicity hypothesis outside `[a, b]`. `exists_diffContinuous_not_equalArea_nonMonoSymmD`
provides a smooth polynomial counterexample and
`isEqualAreaShock_iff_isDiffContinuousShock_of_symm_inj` proves the sharp repaired equivalence.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2309_00204

/-! ### Private Helpers -/

private theorem eq_zero_of_hasDerivAt_zero {g : ℝ → ℝ} (hg : ∀ t, HasDerivAt g 0 t)
    (h0 : g 0 = 0) (s : ℝ) : g s = 0 := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hg t)
    intervalIntegrable_const (a := 0) (b := s)
  simp [h0] at h
  linarith

private theorem exists_strictMonoOn_inv {f : ℝ → ℝ} {α β : ℝ} (hαβ : α ≤ β)
    (hf : ContinuousOn f (Icc α β)) (hmono : StrictMonoOn f (Icc α β)) :
    ∃ g : ℝ → ℝ, ContinuousOn g (Icc (f α) (f β)) ∧
      StrictMonoOn g (Icc (f α) (f β)) ∧
      (∀ y ∈ Icc (f α) (f β), g y ∈ Icc α β ∧ f (g y) = y) ∧
      (∀ x ∈ Icc α β, g (f x) = x) := by
  classical
  let f' : Icc α β → Icc (f α) (f β) := fun x ↦
    ⟨f x.1, hmono.monotoneOn ⟨le_rfl, hαβ⟩ x.2 x.2.1, hmono.monotoneOn x.2 ⟨hαβ, le_rfl⟩ x.2.2⟩
  have hf'_mono : StrictMono f' := fun x y hxy ↦ hmono x.2 y.2 hxy
  have hf'_surj : Function.Surjective f' := fun y ↦ by
    obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc hαβ hf y.2
    exact ⟨⟨x, hx⟩, Subtype.ext hfx⟩
  let e : Icc α β ≃o Icc (f α) (f β) := hf'_mono.orderIsoOfSurjective f' hf'_surj
  let g : ℝ → ℝ := fun y ↦ if h : y ∈ Icc (f α) (f β) then (e.symm ⟨y, h⟩ : ℝ) else α
  refine ⟨g, ?_, ?_, ?_, ?_⟩
  · have hcont : Continuous (fun y : Icc (f α) (f β) ↦ (e.symm y : ℝ)) :=
      continuous_subtype_val.comp e.toHomeomorph.symm.continuous
    rw [continuousOn_iff_continuous_domRestrict]
    exact hcont.congr fun y ↦ by simp only [g, domRestrict_apply, y.2, ↓reduceDIte]
  · intro y₁ hy₁ y₂ hy₂ hlt
    simp only [g, hy₁, hy₂, ↓reduceDIte]
    exact e.symm.strictMono hlt
  · intro y hy
    simp only [g, hy, ↓reduceDIte]
    exact ⟨(e.symm ⟨y, hy⟩).2, congrArg Subtype.val (e.apply_symm_apply ⟨y, hy⟩)⟩
  · intro x hx
    have hfx : f x ∈ Icc (f α) (f β) :=
      ⟨hmono.monotoneOn ⟨le_rfl, hαβ⟩ hx hx.1, hmono.monotoneOn hx ⟨hαβ, le_rfl⟩ hx.2⟩
    simp only [g, hfx, ↓reduceDIte]
    exact congrArg Subtype.val (e.symm_apply_apply ⟨x, hx⟩)

/-! ### Shock Selection Rules -/

/-- Continuity of the flux potential `Φ(u_l) = Φ(u_r)` across a shock. -/
def IsFluxContinuousShock (Φ : ℝ → ℝ) (u_l u_r : ℝ) : Prop :=
  Φ u_l = Φ u_r

theorem isFluxContinuousShock_def (Φ : ℝ → ℝ) (u_l u_r : ℝ) :
    IsFluxContinuousShock Φ u_l u_r = (Φ u_l = Φ u_r) := by rfl

@[simp]
theorem isFluxContinuousShock_iff (Φ : ℝ → ℝ) (u_l u_r : ℝ) :
    IsFluxContinuousShock Φ u_l u_r ↔ Φ u_l = Φ u_r := Iff.rfl

/-- Continuity of both the flux potential `Φ` and its derivative `Φ' = D` across a shock. -/
def IsDiffContinuousShock (D : ℝ → ℝ) (uStar u_l u_r : ℝ) : Prop :=
  kirchhoffPhi D uStar u_l = kirchhoffPhi D uStar u_r ∧ D u_l = D u_r

theorem isDiffContinuousShock_def (D : ℝ → ℝ) (uStar u_l u_r : ℝ) :
    IsDiffContinuousShock D uStar u_l u_r =
      (kirchhoffPhi D uStar u_l = kirchhoffPhi D uStar u_r ∧ D u_l = D u_r) := by rfl

@[simp]
theorem isDiffContinuousShock_iff (D : ℝ → ℝ) (uStar u_l u_r : ℝ) :
    IsDiffContinuousShock D uStar u_l u_r ↔
      kirchhoffPhi D uStar u_l = kirchhoffPhi D uStar u_r ∧ D u_l = D u_r := Iff.rfl

/-- The equal-area shock rule: `Φ(u_l) = Φ(u_r)` and `∫_{u_l}^{u_r} (Φ(u) - Φ(u_l)) du = 0`. -/
def IsEqualAreaShock (D : ℝ → ℝ) (uStar u_l u_r : ℝ) : Prop :=
  kirchhoffPhi D uStar u_l = kirchhoffPhi D uStar u_r ∧
    ∫ u in u_l..u_r, (kirchhoffPhi D uStar u - kirchhoffPhi D uStar u_l) = 0

theorem isEqualAreaShock_def (D : ℝ → ℝ) (uStar u_l u_r : ℝ) :
    IsEqualAreaShock D uStar u_l u_r =
      (kirchhoffPhi D uStar u_l = kirchhoffPhi D uStar u_r ∧
        ∫ u in u_l..u_r, (kirchhoffPhi D uStar u - kirchhoffPhi D uStar u_l) = 0) := by rfl

@[simp]
theorem isEqualAreaShock_iff (D : ℝ → ℝ) (uStar u_l u_r : ℝ) :
    IsEqualAreaShock D uStar u_l u_r ↔
      kirchhoffPhi D uStar u_l = kirchhoffPhi D uStar u_r ∧
        ∫ u in u_l..u_r, (kirchhoffPhi D uStar u - kirchhoffPhi D uStar u_l) = 0 := Iff.rfl

/-- Differences of the Kirchhoff potential `Φ(u) - Φ(v)` equal `∫_v^u D(s) ds`. -/
theorem kirchhoffPhi_sub {D : ℝ → ℝ} (hD : Continuous D) (uStar u v : ℝ) :
    kirchhoffPhi D uStar u - kirchhoffPhi D uStar v = ∫ s in v..u, D s := by
  rw [kirchhoffPhi_def, kirchhoffPhi_def]
  have h := intervalIntegral.integral_add_adjacent_intervals
    (hD.intervalIntegrable (μ := volume) uStar v) (hD.intervalIntegrable (μ := volume) v u)
  linarith

/-- Continuity of `Φ` and `D` across a shock implies continuity of the symmetry reaction `R`. -/
theorem symmetryReaction_eq_of_isDiffContinuousShock {D : ℝ → ℝ} {uStar A κ u_l u_r : ℝ}
    (h : IsDiffContinuousShock D uStar u_l u_r) :
    symmetryReaction D uStar A κ u_l = symmetryReaction D uStar A κ u_r := by
  rw [symmetryReaction_def, symmetryReaction_def, h.1, h.2]

/-- The Kirchhoff potential `Φ` is strictly increasing on `(-∞, a]` when `D > 0` on `(-∞, a)`. -/
theorem strictMonoOn_kirchhoffPhi_Iic {D : ℝ → ℝ} {a : ℝ} (hD : Continuous D)
    (hD_lt : ∀ u < a, 0 < D u) (uStar : ℝ) :
    StrictMonoOn (kirchhoffPhi D uStar) (Iic a) := by
  refine strictMonoOn_of_deriv_pos (convex_Iic a)
    (fun u _ ↦ (hasDerivAt_kirchhoffPhi hD uStar u).continuousAt.continuousWithinAt) ?_
  intro u hu; rw [interior_Iic] at hu; rw [(hasDerivAt_kirchhoffPhi hD uStar u).deriv]
  exact hD_lt u hu

/-- The Kirchhoff potential `Φ` is strictly decreasing on `[a, b]` when `D < 0` on `(a, b)`. -/
theorem strictAntiOn_kirchhoffPhi_Icc {D : ℝ → ℝ} {a b : ℝ} (hD : Continuous D)
    (hD_neg : ∀ u ∈ Ioo a b, D u < 0) (uStar : ℝ) :
    StrictAntiOn (kirchhoffPhi D uStar) (Icc a b) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc a b)
    (fun u _ ↦ (hasDerivAt_kirchhoffPhi hD uStar u).continuousAt.continuousWithinAt) ?_
  intro u hu; rw [interior_Icc] at hu; rw [(hasDerivAt_kirchhoffPhi hD uStar u).deriv]
  exact hD_neg u hu

/-- The Kirchhoff potential `Φ` is strictly increasing on `[b, ∞)` when `D > 0` on `(b, ∞)`. -/
theorem strictMonoOn_kirchhoffPhi_Ici {D : ℝ → ℝ} {b : ℝ} (hD : Continuous D)
    (hD_gt : ∀ u > b, 0 < D u) (uStar : ℝ) :
    StrictMonoOn (kirchhoffPhi D uStar) (Ici b) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici b)
    (fun u _ ↦ (hasDerivAt_kirchhoffPhi hD uStar u).continuousAt.continuousWithinAt) ?_
  intro u hu; rw [interior_Ici] at hu; rw [(hasDerivAt_kirchhoffPhi hD uStar u).deriv]
  exact hD_gt u hu

/-! ### Symmetric Diffusivity and the Equal-Area Rule -/

/-- If `D` is continuous and symmetric about `m = (a + b) / 2`, then the centered flux potential
`s ↦ Φ(m + s) - Φ(m)` is an odd function. -/
theorem kirchhoffPhi_sub_midpoint_odd {D : ℝ → ℝ} {a b : ℝ} (hD : Continuous D)
    (hsymm : ∀ s, D ((a + b) / 2 - s) = D ((a + b) / 2 + s)) (uStar s : ℝ) :
    kirchhoffPhi D uStar ((a + b) / 2 - s) - kirchhoffPhi D uStar ((a + b) / 2) =
      -(kirchhoffPhi D uStar ((a + b) / 2 + s) - kirchhoffPhi D uStar ((a + b) / 2)) := by
  let m := (a + b) / 2
  let g : ℝ → ℝ := fun t ↦
    kirchhoffPhi D uStar (m + t) + kirchhoffPhi D uStar (m - t) - 2 * kirchhoffPhi D uStar m
  have hg : ∀ t, HasDerivAt g 0 t := fun t ↦ by
    have h1 := (hasDerivAt_kirchhoffPhi hD uStar (m + t)).comp t ((hasDerivAt_id t).const_add m)
    have h2 := (hasDerivAt_kirchhoffPhi hD uStar (m - t)).comp t ((hasDerivAt_id t).const_sub m)
    exact ((h1.add h2).sub_const _).congr_deriv (by have := hsymm t; dsimp only [m] at *; linarith)
  have hgs := eq_zero_of_hasDerivAt_zero hg (by simp [g]; ring) s
  dsimp only [g, m] at hgs
  linarith

/-- Centered flux potential is strictly increasing on `(-∞, -h]` where `h = (b - a) / 2`. -/
theorem strictMonoOn_kirchhoffPhi_sub_midpoint_Iic {D : ℝ → ℝ} (a b : ℝ) (hD : Continuous D)
    (hD_lt : ∀ u < a, 0 < D u) (uStar : ℝ) :
    StrictMonoOn
      (fun s ↦ kirchhoffPhi D uStar ((a + b) / 2 + s) - kirchhoffPhi D uStar ((a + b) / 2))
      (Iic (-((b - a) / 2))) := fun s₁ hs₁ s₂ hs₂ hlt ↦ by
  have h := strictMonoOn_kirchhoffPhi_Iic hD hD_lt uStar
    (show (a + b) / 2 + s₁ ≤ a by linarith [mem_Iic.mp hs₁])
    (show (a + b) / 2 + s₂ ≤ a by linarith [mem_Iic.mp hs₂]) (by linarith)
  linarith

/-- Centered flux potential is strictly decreasing on `[-h, h]` where `h = (b - a) / 2`. -/
theorem strictAntiOn_kirchhoffPhi_sub_midpoint_Icc {D : ℝ → ℝ} (a b : ℝ) (hD : Continuous D)
    (hD_neg : ∀ u ∈ Ioo a b, D u < 0) (uStar : ℝ) :
    StrictAntiOn
      (fun s ↦ kirchhoffPhi D uStar ((a + b) / 2 + s) - kirchhoffPhi D uStar ((a + b) / 2))
      (Icc (-((b - a) / 2)) ((b - a) / 2)) := fun s₁ hs₁ s₂ hs₂ hlt ↦ by
  have h := strictAntiOn_kirchhoffPhi_Icc hD hD_neg uStar
    (show (a + b) / 2 + s₁ ∈ Icc a b from ⟨by linarith [hs₁.1], by linarith [hs₁.2]⟩)
    (show (a + b) / 2 + s₂ ∈ Icc a b from ⟨by linarith [hs₂.1], by linarith [hs₂.2]⟩) (by linarith)
  linarith

/-- Centered flux potential is strictly increasing on `[h, ∞)` where `h = (b - a) / 2`. -/
theorem strictMonoOn_kirchhoffPhi_sub_midpoint_Ici {D : ℝ → ℝ} (a b : ℝ) (hD : Continuous D)
    (hD_gt : ∀ u > b, 0 < D u) (uStar : ℝ) :
    StrictMonoOn
      (fun s ↦ kirchhoffPhi D uStar ((a + b) / 2 + s) - kirchhoffPhi D uStar ((a + b) / 2))
      (Ici ((b - a) / 2)) := fun s₁ hs₁ s₂ hs₂ hlt ↦ by
  have h := strictMonoOn_kirchhoffPhi_Ici hD hD_gt uStar
    (show b ≤ (a + b) / 2 + s₁ by linarith [mem_Ici.mp hs₁])
    (show b ≤ (a + b) / 2 + s₂ by linarith [mem_Ici.mp hs₂]) (by linarith)
  linarith

private theorem integral_centered_odd_zero {D : ℝ → ℝ} {a b : ℝ} (hD : Continuous D)
    (hsymm : ∀ s, D ((a + b) / 2 - s) = D ((a + b) / 2 + s)) (uStar R : ℝ) :
    ∫ s in (-R)..R,
      (kirchhoffPhi D uStar ((a + b) / 2 + s) - kirchhoffPhi D uStar ((a + b) / 2)) = 0 := by
  let f : ℝ → ℝ := fun s ↦
    kirchhoffPhi D uStar ((a + b) / 2 + s) - kirchhoffPhi D uStar ((a + b) / 2)
  have hf_odd : ∀ s, f (-s) = -f s := fun s ↦ by
    simpa [f, sub_eq_add_neg] using kirchhoffPhi_sub_midpoint_odd hD hsymm uStar s
  have h1 := intervalIntegral.integral_comp_neg f (a := -R) (b := R)
  simp only [neg_neg] at h1
  have h2 : ∫ s in (-R)..R, f (-s) = -(∫ s in (-R)..R, f s) := by
    simp_rw [hf_odd, intervalIntegral.integral_neg]
  linarith

private theorem integral_kirchhoffPhi_shift {D : ℝ → ℝ} (uStar m u_l u_r : ℝ) :
    ∫ u in u_l..u_r, (kirchhoffPhi D uStar u - kirchhoffPhi D uStar u_l) =
      ∫ s in (u_l - m)..(u_r - m),
        ((kirchhoffPhi D uStar (m + s) - kirchhoffPhi D uStar m) -
          (kirchhoffPhi D uStar (m + (u_l - m)) - kirchhoffPhi D uStar m)) := by
  have h := intervalIntegral.integral_comp_add_left
    (fun u ↦ kirchhoffPhi D uStar u - kirchhoffPhi D uStar u_l) m (a := u_l - m) (b := u_r - m)
  have h1 : m + (u_l - m) = u_l := by ring
  have h2 : m + (u_r - m) = u_r := by ring
  rw [h1, h2] at h; rw [← h]; congr 1; ext s; rw [h1]; ring

/-- For a symmetric diffusivity, any flux-continuous shock with `Φ(u_l) > Φ((a + b) / 2)` has
strictly negative equal-area integral. -/
theorem equalArea_integral_neg_of_gt_midpoint {D : ℝ → ℝ} {a b uStar u_l u_r : ℝ}
    (hD : Continuous D) (hab : a < b) (hD_gt : ∀ u > b, 0 < D u)
    (hsymm : ∀ s, D ((a + b) / 2 - s) = D ((a + b) / 2 + s))
    (hul : u_l < a) (hur : b < u_r)
    (hPhi : kirchhoffPhi D uStar u_l = kirchhoffPhi D uStar u_r)
    (hgt : kirchhoffPhi D uStar ((a + b) / 2) < kirchhoffPhi D uStar u_l) :
    ∫ u in u_l..u_r, (kirchhoffPhi D uStar u - kirchhoffPhi D uStar u_l) < 0 := by
  let m := (a + b) / 2
  let f : ℝ → ℝ := fun s ↦ kirchhoffPhi D uStar (m + s) - kirchhoffPhi D uStar m
  let s_l := u_l - m; let s_r := u_r - m; let c := f s_l
  have hf_cont : Continuous f :=
    ((continuous_iff_continuousAt.mpr fun t ↦
      (hasDerivAt_kirchhoffPhi hD uStar t).continuousAt).comp
      (continuous_const.add continuous_id)).sub continuous_const
  have hmsl : m + s_l = u_l := by dsimp only [m, s_l]; ring
  have hmsr : m + s_r = u_r := by dsimp only [m, s_r]; ring
  have hc_pos : 0 < c := by dsimp only [c, f]; rw [hmsl]; exact sub_pos.mpr hgt
  have hfr : f s_r = c := by dsimp only [c, f]; rw [hmsl, hmsr, hPhi]
  have hf_odd : ∀ s, f (-s) = -f s := fun s ↦ by
    simpa [f, m, sub_eq_add_neg] using kirchhoffPhi_sub_midpoint_odd hD hsymm uStar s
  have hsl_neg : s_l < -((b - a) / 2) := by dsimp only [s_l, m]; linarith
  have hsr_gt : (b - a) / 2 < s_r := by dsimp only [s_r, m]; linarith
  have hmono := strictMonoOn_kirchhoffPhi_sub_midpoint_Ici a b hD hD_gt uStar
  have hneg_lt_sr : -s_l < s_r := by
    by_contra hge; push Not at hge
    have hle := hmono.monotoneOn hsr_gt.le (mem_Ici.mpr (by linarith)) hge
    change f s_r ≤ f (-s_l) at hle; rw [hfr, hf_odd] at hle; linarith
  rw [integral_kirchhoffPhi_shift uStar m u_l u_r]
  change ∫ s in s_l..s_r, (f s - c) < 0
  have hint : ∀ p q, IntervalIntegrable (fun s ↦ f s - c) volume p q :=
    fun p q ↦ (hf_cont.sub continuous_const).intervalIntegrable p q
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint s_l (-s_l)) (hint (-s_l) s_r)]
  have hsymm_piece : ∫ s in s_l..(-s_l), (f s - c) = 2 * s_l * c := by
    rw [intervalIntegral.integral_sub (hf_cont.intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul]
    have h0 : ∫ s in s_l..(-s_l), f s = 0 := by
      have := integral_centered_odd_zero hD hsymm uStar (-s_l)
      simpa [f, m, neg_neg] using this
    rw [h0]; ring
  have htail_le : ∫ s in (-s_l)..s_r, (f s - c) ≤ 0 := by
    rw [show (0 : ℝ) = ∫ _s in (-s_l)..s_r, (0 : ℝ) by simp]
    refine intervalIntegral.integral_mono_on hneg_lt_sr.le (hint _ _) intervalIntegrable_const ?_
    intro s hs
    have hle := hmono.monotoneOn (mem_Ici.mpr (by linarith [hs.1])) hsr_gt.le hs.2
    change f s ≤ f s_r at hle; linarith
  nlinarith

/-- For a symmetric diffusivity, any flux-continuous shock with `Φ(u_l) < Φ((a + b) / 2)` has
strictly positive equal-area integral. -/
theorem equalArea_integral_pos_of_lt_midpoint {D : ℝ → ℝ} {a b uStar u_l u_r : ℝ}
    (hD : Continuous D) (hab : a < b) (hD_lt : ∀ u < a, 0 < D u)
    (hsymm : ∀ s, D ((a + b) / 2 - s) = D ((a + b) / 2 + s))
    (hul : u_l < a) (hur : b < u_r)
    (hPhi : kirchhoffPhi D uStar u_l = kirchhoffPhi D uStar u_r)
    (hlt : kirchhoffPhi D uStar u_l < kirchhoffPhi D uStar ((a + b) / 2)) :
    0 < ∫ u in u_l..u_r, (kirchhoffPhi D uStar u - kirchhoffPhi D uStar u_l) := by
  let m := (a + b) / 2
  let f : ℝ → ℝ := fun s ↦ kirchhoffPhi D uStar (m + s) - kirchhoffPhi D uStar m
  let s_l := u_l - m; let s_r := u_r - m; let c := f s_l
  have hf_cont : Continuous f :=
    ((continuous_iff_continuousAt.mpr fun t ↦
      (hasDerivAt_kirchhoffPhi hD uStar t).continuousAt).comp
      (continuous_const.add continuous_id)).sub continuous_const
  have hmsl : m + s_l = u_l := by dsimp only [m, s_l]; ring
  have hmsr : m + s_r = u_r := by dsimp only [m, s_r]; ring
  have hc_neg : c < 0 := by dsimp only [c, f]; rw [hmsl]; exact sub_neg.mpr hlt
  have hfr : f s_r = c := by dsimp only [c, f]; rw [hmsl, hmsr, hPhi]
  have hf_odd : ∀ s, f (-s) = -f s := fun s ↦ by
    simpa [f, m, sub_eq_add_neg] using kirchhoffPhi_sub_midpoint_odd hD hsymm uStar s
  have hsl_neg : s_l < -((b - a) / 2) := by dsimp only [s_l, m]; linarith
  have hsr_gt : (b - a) / 2 < s_r := by dsimp only [s_r, m]; linarith
  have hmono := strictMonoOn_kirchhoffPhi_sub_midpoint_Iic a b hD hD_lt uStar
  have hsl_lt_neg : s_l < -s_r := by
    by_contra hge; push Not at hge
    have hle := hmono.monotoneOn (mem_Iic.mpr (by linarith)) hsl_neg.le hge
    change f (-s_r) ≤ f s_l at hle; rw [hf_odd, hfr] at hle; linarith
  rw [integral_kirchhoffPhi_shift uStar m u_l u_r]
  change 0 < ∫ s in s_l..s_r, (f s - c)
  have hint : ∀ p q, IntervalIntegrable (fun s ↦ f s - c) volume p q :=
    fun p q ↦ (hf_cont.sub continuous_const).intervalIntegrable p q
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint s_l (-s_r)) (hint (-s_r) s_r)]
  have hsymm_piece : ∫ s in (-s_r)..s_r, (f s - c) = -(2 * s_r * c) := by
    rw [intervalIntegral.integral_sub (hf_cont.intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul, integral_centered_odd_zero hD hsymm uStar s_r]
    ring
  have htail_ge : 0 ≤ ∫ s in s_l..(-s_r), (f s - c) := by
    rw [show (0 : ℝ) = ∫ _s in s_l..(-s_r), (0 : ℝ) by simp]
    refine intervalIntegral.integral_mono_on hsl_lt_neg.le intervalIntegrable_const (hint _ _) ?_
    intro s hs
    have hle := hmono.monotoneOn hsl_neg.le (mem_Iic.mpr (by linarith [hs.2])) hs.1
    change f s_l ≤ f s at hle; linarith
  nlinarith

/-- Unconditional characterization of equal-area shocks for any symmetric diffusivity: a pair
`u_l < a < b < u_r` satisfies the equal-area rule iff `Φ(u_l) = Φ((a + b) / 2)` and
`u_l + u_r = a + b`. -/
theorem isEqualAreaShock_iff_symm_of_symm_diff {D : ℝ → ℝ} {a b uStar u_l u_r : ℝ}
    (hD : Continuous D) (hab : a < b)
    (hD_lt : ∀ u < a, 0 < D u) (hD_gt : ∀ u > b, 0 < D u)
    (hsymm : ∀ s, D ((a + b) / 2 - s) = D ((a + b) / 2 + s))
    (hul : u_l < a) (hur : b < u_r) :
    IsEqualAreaShock D uStar u_l u_r ↔
      kirchhoffPhi D uStar u_l = kirchhoffPhi D uStar ((a + b) / 2) ∧ u_l + u_r = a + b := by
  let m := (a + b) / 2
  constructor
  · rintro ⟨hPhi, hInt⟩
    have hmid : kirchhoffPhi D uStar u_l = kirchhoffPhi D uStar m := by
      rcases lt_trichotomy (kirchhoffPhi D uStar u_l) (kirchhoffPhi D uStar m) with h | h | h
      · exact ((equalArea_integral_pos_of_lt_midpoint hD hab hD_lt hsymm hul hur hPhi h).ne'
          hInt).elim
      · exact h
      · exact ((equalArea_integral_neg_of_gt_midpoint hD hab hD_gt hsymm hul hur hPhi h).ne
          hInt).elim
    refine ⟨hmid, ?_⟩
    have hodd := kirchhoffPhi_sub_midpoint_odd hD hsymm uStar (m - u_l)
    rw [show (a + b) / 2 - (m - u_l) = u_l by dsimp only [m]; ring,
      show (a + b) / 2 + (m - u_l) = a + b - u_l by dsimp only [m]; ring, hmid, sub_self] at hodd
    have heq := (strictMonoOn_kirchhoffPhi_Ici hD hD_gt uStar).injOn
      (mem_Ici.mpr (by linarith)) hur.le
      (show kirchhoffPhi D uStar (a + b - u_l) = kirchhoffPhi D uStar u_r by linarith)
    linarith
  · rintro ⟨hmid, hsum⟩
    have hodd := kirchhoffPhi_sub_midpoint_odd hD hsymm uStar (u_r - m)
    rw [show (a + b) / 2 - (u_r - m) = u_l by dsimp only [m]; linarith,
      show (a + b) / 2 + (u_r - m) = u_r by dsimp only [m]; ring, hmid, sub_self] at hodd
    refine ⟨by linarith, ?_⟩
    rw [integral_kirchhoffPhi_shift uStar m u_l u_r,
      show m + (u_l - m) = u_l by ring, hmid, sub_self,
      show u_l - m = -(u_r - m) by dsimp only [m]; linarith]
    simpa [sub_zero, m] using integral_centered_odd_zero hD hsymm uStar (u_r - m)

/-- For any symmetric diffusivity, every equal-area shock automatically satisfies continuity of
`Φ' = D`. -/
theorem isDiffContinuousShock_of_isEqualAreaShock_of_symm {D : ℝ → ℝ} {a b uStar u_l u_r : ℝ}
    (hD : Continuous D) (hab : a < b)
    (hD_lt : ∀ u < a, 0 < D u) (hD_gt : ∀ u > b, 0 < D u)
    (hsymm : ∀ s, D ((a + b) / 2 - s) = D ((a + b) / 2 + s))
    (hul : u_l < a) (hur : b < u_r)
    (hEA : IsEqualAreaShock D uStar u_l u_r) :
    IsDiffContinuousShock D uStar u_l u_r := by
  have hsum := ((isEqualAreaShock_iff_symm_of_symm_diff hD hab hD_lt hD_gt hsymm hul hur).mp hEA).2
  refine ⟨hEA.1, ?_⟩
  have h := hsymm (u_r - (a + b) / 2)
  rwa [show (a + b) / 2 - (u_r - (a + b) / 2) = u_l by linarith,
    show (a + b) / 2 + (u_r - (a + b) / 2) = u_r by ring] at h

/-- Equivalence between the equal-area rule and `Φ'`-continuity for a symmetric diffusivity that is
injective on `(b, ∞)`. -/
theorem isEqualAreaShock_iff_isDiffContinuousShock_of_symm_inj {D : ℝ → ℝ} {a b uStar u_l u_r : ℝ}
    (hD : Continuous D) (hab : a < b)
    (hD_lt : ∀ u < a, 0 < D u) (hD_gt : ∀ u > b, 0 < D u)
    (hsymm : ∀ s, D ((a + b) / 2 - s) = D ((a + b) / 2 + s))
    (hinj : InjOn D (Ioi b))
    (hul : u_l < a) (hur : b < u_r) :
    IsEqualAreaShock D uStar u_l u_r ↔ IsDiffContinuousShock D uStar u_l u_r := by
  constructor
  · exact isDiffContinuousShock_of_isEqualAreaShock_of_symm hD hab hD_lt hD_gt hsymm hul hur
  · rintro ⟨hPhi, hDeq⟩
    have h := hsymm ((a + b) / 2 - u_l)
    rw [show (a + b) / 2 - ((a + b) / 2 - u_l) = u_l by ring,
      show (a + b) / 2 + ((a + b) / 2 - u_l) = a + b - u_l by ring] at h
    have href : a + b - u_l = u_r := hinj (mem_Ioi.mpr (by linarith)) hur (h.symm.trans hDeq)
    have hodd := kirchhoffPhi_sub_midpoint_odd hD hsymm uStar (u_r - (a + b) / 2)
    rw [show (a + b) / 2 - (u_r - (a + b) / 2) = u_l by linarith,
      show (a + b) / 2 + (u_r - (a + b) / 2) = u_r by ring, hPhi] at hodd
    exact (isEqualAreaShock_iff_symm_of_symm_diff hD hab hD_lt hD_gt hsymm hul hur).mpr
      ⟨by linarith, by linarith⟩

/-- For the quadratic diffusivity `quadD a b`, the equal-area shocks with `u_l < a < b < u_r` are
uniquely `(shockLeft a b, shockRight a b)`. -/
theorem isEqualAreaShock_quadD_iff {a b u_l u_r : ℝ} (hab : a < b) (hul : u_l < a) (hur : b < u_r) :
    IsEqualAreaShock (quadD a b) 1 u_l u_r ↔ u_l = shockLeft a b ∧ u_r = shockRight a b := by
  have hinj : InjOn (quadD a b) (Ioi b) :=
    StrictMonoOn.injOn fun x hx y _ hxy ↦ by
      rw [quadD_def, quadD_def]; have : b < x := hx; nlinarith
  rw [isEqualAreaShock_iff_isDiffContinuousShock_of_symm_inj (continuous_quadD a b) hab
    (fun _ hu ↦ quadD_pos_of_lt hab hu) (fun _ hu ↦ quadD_pos_of_gt hab hu) (quadD_symm a b)
    hinj hul hur, isDiffContinuousShock_iff, ← quadPhi_eq_kirchhoffPhi, ← quadPhi_eq_kirchhoffPhi]
  exact shock_endpoints_unique (hul.trans (hab.trans hur))

/-- The quadratic shock endpoints `(shockLeft a b, shockRight a b)` satisfy the equal-area rule. -/
theorem isEqualAreaShock_quadD_shockEndpoints {a b : ℝ} (hab : a < b) :
    IsEqualAreaShock (quadD a b) 1 (shockLeft a b) (shockRight a b) :=
  (isEqualAreaShock_quadD_iff hab (shockLeft_lt_left hab) (right_lt_shockRight hab)).mpr ⟨rfl, rfl⟩

/-- The quadratic shock endpoints `(shockLeft a b, shockRight a b)` satisfy `Φ'`-continuity. -/
theorem isDiffContinuousShock_quadD_shockEndpoints (a b : ℝ) :
    IsDiffContinuousShock (quadD a b) 1 (shockLeft a b) (shockRight a b) := by
  rw [isDiffContinuousShock_iff, ← quadPhi_eq_kirchhoffPhi, ← quadPhi_eq_kirchhoffPhi]
  exact ⟨quadPhi_shockLeft_eq_shockRight a b, quadD_shockLeft_eq_shockRight a b⟩

/-! ### Non-Monotone Symmetric Diffusivity Counterexample -/

/-- Smooth even polynomial diffusivity symmetric about `1 / 2` with zeros at `2 / 5` and `3 / 5`,
negative on `(2 / 5, 3 / 5)`, and positive outside `[2 / 5, 3 / 5]`, yet non-monotone outside
`[2 / 5, 3 / 5]`. -/
def nonMonoSymmD (u : ℝ) : ℝ :=
  let s := 10 * (u - 1 / 2)
  (s ^ 2 - 1) * ((s ^ 2 - 8) ^ 2 + 1 / 100)

theorem nonMonoSymmD_def (u : ℝ) :
    nonMonoSymmD u =
      ((10 * (u - 1 / 2)) ^ 2 - 1) * (((10 * (u - 1 / 2)) ^ 2 - 8) ^ 2 + 1 / 100) := by rfl

theorem continuous_nonMonoSymmD : Continuous nonMonoSymmD := by unfold nonMonoSymmD; fun_prop

theorem nonMonoSymmD_two_fifths : nonMonoSymmD (2 / 5) = 0 := by rw [nonMonoSymmD_def]; norm_num

theorem nonMonoSymmD_three_fifths : nonMonoSymmD (3 / 5) = 0 := by rw [nonMonoSymmD_def]; norm_num

theorem nonMonoSymmD_neg_of_mem_Ioo {u : ℝ} (hu : u ∈ Ioo (2 / 5 : ℝ) (3 / 5)) :
    nonMonoSymmD u < 0 := by
  rw [nonMonoSymmD_def]
  exact mul_neg_of_neg_of_pos (by nlinarith [hu.1, hu.2]) (by positivity)

theorem nonMonoSymmD_pos_of_lt {u : ℝ} (hu : u < 2 / 5) : 0 < nonMonoSymmD u := by
  rw [nonMonoSymmD_def]; exact mul_pos (by nlinarith) (by positivity)

theorem nonMonoSymmD_pos_of_gt {u : ℝ} (hu : 3 / 5 < u) : 0 < nonMonoSymmD u := by
  rw [nonMonoSymmD_def]; exact mul_pos (by nlinarith) (by positivity)

theorem nonMonoSymmD_symm (s : ℝ) : nonMonoSymmD (1 / 2 - s) = nonMonoSymmD (1 / 2 + s) := by
  rw [nonMonoSymmD_def, nonMonoSymmD_def]; ring

private def nonMonoD0 (s : ℝ) : ℝ := (s ^ 2 - 1) * ((s ^ 2 - 8) ^ 2 + 1 / 100)

private def nonMonoF0 (s : ℝ) : ℝ :=
  s ^ 7 / 7 - 17 / 5 * s ^ 5 + 8001 / 300 * s ^ 3 - 6401 / 100 * s

private theorem hasDerivAt_nonMonoF0 (s : ℝ) : HasDerivAt nonMonoF0 (nonMonoD0 s) s := by
  have h7 := (hasDerivAt_pow 7 s).div_const 7
  have h5 := (hasDerivAt_pow 5 s).const_mul (17 / 5 : ℝ)
  have h3 := (hasDerivAt_pow 3 s).const_mul (8001 / 300 : ℝ)
  have h1 := (hasDerivAt_id s).const_mul (6401 / 100 : ℝ)
  exact (((h7.sub h5).add h3).sub h1).congr_deriv (by rw [nonMonoD0]; norm_num; ring)

private theorem kirchhoffPhi_nonMonoSymmD_eq (s : ℝ) :
    kirchhoffPhi nonMonoSymmD 1 (1 / 2 + s / 10) - kirchhoffPhi nonMonoSymmD 1 (1 / 2) =
      nonMonoF0 s / 10 := by
  let g : ℝ → ℝ := fun t ↦
    kirchhoffPhi nonMonoSymmD 1 (1 / 2 + t / 10) - kirchhoffPhi nonMonoSymmD 1 (1 / 2) -
      nonMonoF0 t / 10
  have hg : ∀ t, HasDerivAt g 0 t := fun t ↦ by
    have haff : HasDerivAt (fun τ : ℝ ↦ 1 / 2 + τ / 10) (1 / 10) t := by
      simpa using ((hasDerivAt_id t).div_const 10).const_add (1 / 2 : ℝ)
    have h1 := (hasDerivAt_kirchhoffPhi continuous_nonMonoSymmD 1 (1 / 2 + t / 10)).comp t haff
    exact ((h1.sub_const _).sub ((hasDerivAt_nonMonoF0 t).div_const 10)).congr_deriv (by
      rw [nonMonoSymmD_def, nonMonoD0]; ring)
  have hgs := eq_zero_of_hasDerivAt_zero hg (by simp [g, nonMonoF0]) s
  dsimp only [g] at hgs; linarith

/-- There exist shock endpoints `u_l ∈ (0, 2 / 5)` and `u_r ∈ (3 / 5, 1)` for the symmetric
polynomial diffusivity `nonMonoSymmD` that satisfy `Φ'`-continuity while failing the equal-area
rule (with strictly negative equal-area integral). -/
theorem exists_diffContinuous_not_equalArea_nonMonoSymmD :
    ∃ u_l ∈ Ioo (0 : ℝ) (2 / 5), ∃ u_r ∈ Ioo (3 / 5 : ℝ) 1,
      IsDiffContinuousShock nonMonoSymmD 1 u_l u_r ∧
      ¬ IsEqualAreaShock nonMonoSymmD 1 u_l u_r ∧
      ∫ u in u_l..u_r,
        (kirchhoffPhi nonMonoSymmD 1 u - kirchhoffPhi nonMonoSymmD 1 u_l) < 0 := by
  have hF0_cont : Continuous nonMonoF0 := by unfold nonMonoF0; fun_prop
  have hD0_cont : Continuous nonMonoD0 := by unfold nonMonoD0; fun_prop
  have hF0_mono : StrictMonoOn nonMonoF0 (Icc (1 : ℝ) (7 / 2)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 1 (7 / 2)) hF0_cont.continuousOn fun s hs ↦ ?_
    rw [interior_Icc] at hs; rw [(hasDerivAt_nonMonoF0 s).deriv, nonMonoD0]
    exact mul_pos (by nlinarith [hs.1]) (by positivity)
  obtain ⟨g, hg_cont, hg_mono, hg_right, hg_left⟩ :=
    exists_strictMonoOn_inv (by norm_num : (1 : ℝ) ≤ 7 / 2) hF0_cont.continuousOn hF0_mono
  have hF1 : nonMonoF0 1 < 0 := by rw [nonMonoF0]; norm_num
  have hF95 : nonMonoF0 (9 / 5) < 0 := by rw [nonMonoF0]; norm_num
  have hF3_lt : nonMonoF0 3 < -nonMonoF0 (9 / 5) := by rw [nonMonoF0, nonMonoF0]; norm_num
  have hF31_gt : -nonMonoF0 (9 / 5) < nonMonoF0 (31 / 10) := by rw [nonMonoF0, nonMonoF0]; norm_num
  have hF72_gt : -nonMonoF0 1 < nonMonoF0 (7 / 2) := by rw [nonMonoF0, nonMonoF0]; norm_num
  have hmap : ∀ s ∈ Icc (1 : ℝ) (9 / 5), -nonMonoF0 s ∈ Icc (nonMonoF0 1) (nonMonoF0 (7 / 2)) := by
    intro s hs
    have hle1 := hF0_mono.monotoneOn ⟨le_rfl, by norm_num⟩ ⟨hs.1, by linarith [hs.2]⟩ hs.1
    have hle2 := hF0_mono.monotoneOn ⟨hs.1, by linarith [hs.2]⟩ ⟨by norm_num, by norm_num⟩ hs.2
    exact ⟨by linarith, by linarith⟩
  let ψ : ℝ → ℝ := fun s ↦ nonMonoD0 s - nonMonoD0 (g (-nonMonoF0 s))
  have hψ_cont : ContinuousOn ψ (Icc (1 : ℝ) (9 / 5)) :=
    hD0_cont.continuousOn.sub (hD0_cont.continuousOn.comp
      (hg_cont.comp hF0_cont.neg.continuousOn hmap) (mapsTo_univ _ _))
  have hψ1_neg : ψ 1 < 0 := by
    dsimp only [ψ]
    have hD1 : nonMonoD0 1 = 0 := by rw [nonMonoD0]; norm_num
    have hg1 := hg_right (-nonMonoF0 1) (hmap 1 ⟨le_rfl, by norm_num⟩)
    have hgt1 : 1 < g (-nonMonoF0 1) := lt_of_le_of_ne hg1.1.1 fun h ↦ by rw [← h] at hg1; linarith
    have hDpos : 0 < nonMonoD0 (g (-nonMonoF0 1)) := by
      rw [nonMonoD0]; exact mul_pos (by nlinarith) (by positivity)
    linarith
  have hψ95_pos : 0 < ψ (9 / 5) := by
    dsimp only [ψ]
    have hm95 := hmap (9 / 5) ⟨by norm_num, le_rfl⟩
    have hm3 : nonMonoF0 3 ∈ Icc (nonMonoF0 1) (nonMonoF0 (7 / 2)) :=
      ⟨hF0_mono.monotoneOn ⟨le_rfl, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num),
        hF0_mono.monotoneOn ⟨by norm_num, by norm_num⟩ ⟨by norm_num, le_rfl⟩ (by norm_num)⟩
    have hm31 : nonMonoF0 (31 / 10) ∈ Icc (nonMonoF0 1) (nonMonoF0 (7 / 2)) :=
      ⟨hF0_mono.monotoneOn ⟨le_rfl, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num),
        hF0_mono.monotoneOn ⟨by norm_num, by norm_num⟩ ⟨by norm_num, le_rfl⟩ (by norm_num)⟩
    have hs2_gt : 3 < g (-nonMonoF0 (9 / 5)) := by
      simpa [hg_left 3 ⟨by norm_num, by norm_num⟩] using hg_mono hm3 hm95 hF3_lt
    have hs2_lt : g (-nonMonoF0 (9 / 5)) < 31 / 10 := by
      simpa [hg_left (31 / 10) ⟨by norm_num, by norm_num⟩] using hg_mono hm95 hm31 hF31_gt
    have hbound : nonMonoD0 (g (-nonMonoF0 (9 / 5))) < nonMonoD0 (31 / 10) := by
      rw [nonMonoD0, nonMonoD0]; let t := g (-nonMonoF0 (9 / 5))
      have ht1 : 0 < t ^ 2 - 1 := by nlinarith
      have ht2 : t ^ 2 - 1 < (31 / 10 : ℝ) ^ 2 - 1 := by nlinarith
      have ht3 : 0 < t ^ 2 - 8 := by nlinarith
      have ht4 : t ^ 2 - 8 < (31 / 10 : ℝ) ^ 2 - 8 := by nlinarith
      nlinarith [sq_nonneg (t ^ 2 - 8)]
    have hnum : nonMonoD0 (31 / 10) < nonMonoD0 (9 / 5) := by rw [nonMonoD0, nonMonoD0]; norm_num
    linarith
  obtain ⟨s₁, hs₁, hψ_zero⟩ :=
    intermediate_value_Ioo (by norm_num : (1 : ℝ) ≤ 9 / 5) hψ_cont ⟨hψ1_neg, hψ95_pos⟩
  let s₂ := g (-nonMonoF0 s₁)
  have hs₂_spec := hg_right (-nonMonoF0 s₁) (hmap s₁ ⟨hs₁.1.le, hs₁.2.le⟩)
  have hFs₁_neg : nonMonoF0 s₁ < 0 := by
    have := hF0_mono.monotoneOn ⟨hs₁.1.le, by linarith [hs₁.2]⟩ ⟨by norm_num, by norm_num⟩ hs₁.2.le
    linarith
  have hs₂_gt1 : 1 < s₂ := lt_of_le_of_ne hs₂_spec.1.1 fun h ↦ by
    dsimp only [s₂] at h; rw [← h] at hs₂_spec; linarith
  let u_l := 1 / 2 - s₁ / 10
  let u_r := 1 / 2 + s₂ / 10
  have hul_mem : u_l ∈ Ioo (0 : ℝ) (2 / 5) := ⟨by dsimp only [u_l]; linarith [hs₁.2],
    by dsimp only [u_l]; linarith [hs₁.1]⟩
  have hur_mem : u_r ∈ Ioo (3 / 5 : ℝ) 1 := ⟨by dsimp only [u_r]; linarith [hs₂_gt1],
    by dsimp only [u_r, s₂]; linarith [hs₂_spec.1.2]⟩
  have hPhi_l : kirchhoffPhi nonMonoSymmD 1 u_l - kirchhoffPhi nonMonoSymmD 1 (1 / 2) =
      -nonMonoF0 s₁ / 10 := by
    have h := kirchhoffPhi_nonMonoSymmD_eq (-s₁)
    rw [show 1 / 2 + (-s₁) / 10 = u_l by dsimp only [u_l]; ring,
      show nonMonoF0 (-s₁) = -nonMonoF0 s₁ by rw [nonMonoF0, nonMonoF0]; ring] at h
    exact h
  have hPhi_r : kirchhoffPhi nonMonoSymmD 1 u_r - kirchhoffPhi nonMonoSymmD 1 (1 / 2) =
      -nonMonoF0 s₁ / 10 := by
    have h := kirchhoffPhi_nonMonoSymmD_eq s₂; dsimp only [s₂] at h; rw [hs₂_spec.2] at h; exact h
  have hPhi_eq : kirchhoffPhi nonMonoSymmD 1 u_l = kirchhoffPhi nonMonoSymmD 1 u_r := by linarith
  have hD_eq : nonMonoSymmD u_l = nonMonoSymmD u_r := by
    rw [show nonMonoSymmD u_l = nonMonoD0 s₁ by
        rw [nonMonoSymmD_def, nonMonoD0]; dsimp only [u_l]; ring,
      show nonMonoSymmD u_r = nonMonoD0 s₂ by
        rw [nonMonoSymmD_def, nonMonoD0]; dsimp only [u_r]; ring]
    dsimp only [ψ, s₂] at hψ_zero; linarith
  have hmid : (2 / 5 + 3 / 5 : ℝ) / 2 = 1 / 2 := by norm_num
  have hsymm' : ∀ s, nonMonoSymmD ((2 / 5 + 3 / 5) / 2 - s) =
      nonMonoSymmD ((2 / 5 + 3 / 5) / 2 + s) := fun s ↦ by rw [hmid]; exact nonMonoSymmD_symm s
  have hint_neg : ∫ u in u_l..u_r,
      (kirchhoffPhi nonMonoSymmD 1 u - kirchhoffPhi nonMonoSymmD 1 u_l) < 0 :=
    equalArea_integral_neg_of_gt_midpoint continuous_nonMonoSymmD
      (by norm_num : (2 / 5 : ℝ) < 3 / 5) (fun _ hu ↦ nonMonoSymmD_pos_of_gt hu) hsymm'
      hul_mem.2 hur_mem.1 hPhi_eq (by rw [hmid]; linarith)
  exact ⟨u_l, hul_mem, u_r, hur_mem, ⟨hPhi_eq, hD_eq⟩, fun hEA ↦ hint_neg.ne hEA.2, hint_neg⟩

/-! ### Maximum Jump Length Theorem -/

private theorem continuousAt_branch_of_left_inv {Φ : ℝ → ℝ} {I : Set ℝ} {u : ℝ → ℝ}
    {y₁ y₂ y : ℝ} (hΦ_cont : Continuous Φ) (hΦ_mono : StrictMonoOn Φ I)
    (hI_conv : Convex ℝ I) (hy : y ∈ Ioo y₁ y₂)
    (hu_mem : ∀ z ∈ Ioo y₁ y₂, u z ∈ I) (hu_eq : ∀ z ∈ Ioo y₁ y₂, Φ (u z) = z) :
    ContinuousAt u y := by
  let z₁ := (y₁ + y) / 2; let z₂ := (y + y₂) / 2
  have hz₁ : z₁ ∈ Ioo y₁ y₂ :=
    ⟨by dsimp only [z₁]; linarith [hy.1], by dsimp only [z₁]; linarith [hy.1, hy.2]⟩
  have hz₂ : z₂ ∈ Ioo y₁ y₂ :=
    ⟨by dsimp only [z₂]; linarith [hy.1, hy.2], by dsimp only [z₂]; linarith [hy.2]⟩
  have hy_sub : y ∈ Ioo z₁ z₂ :=
    ⟨by dsimp only [z₁]; linarith [hy.1], by dsimp only [z₂]; linarith [hy.2]⟩
  have hu_le : u z₁ ≤ u z₂ := by
    by_contra hgt; push Not at hgt
    have := hΦ_mono (hu_mem z₂ hz₂) (hu_mem z₁ hz₁) hgt
    rw [hu_eq z₂ hz₂, hu_eq z₁ hz₁] at this; linarith [hy_sub.1, hy_sub.2]
  have hsub : Icc (u z₁) (u z₂) ⊆ I := hI_conv.ordConnected.out (hu_mem z₁ hz₁) (hu_mem z₂ hz₂)
  obtain ⟨g, hg_cont, _, hg_right, _⟩ :=
    exists_strictMonoOn_inv hu_le hΦ_cont.continuousOn (hΦ_mono.mono hsub)
  rw [hu_eq z₁ hz₁, hu_eq z₂ hz₂] at hg_cont hg_right
  have heq : u =ᶠ[𝓝 y] g := by
    filter_upwards [Ioo_mem_nhds hy_sub.1 hy_sub.2] with z hz
    have hz' : z ∈ Ioo y₁ y₂ := ⟨hz₁.1.trans hz.1, hz.2.trans hz₂.2⟩
    have hgz := hg_right z ⟨hz.1.le, hz.2.le⟩
    exact hΦ_mono.injOn (hu_mem z hz') (hsub hgz.1) ((hu_eq z hz').trans hgz.2.symm)
  exact (hg_cont.continuousAt (Icc_mem_nhds hy_sub.1 hy_sub.2)).congr heq.symm

/-- Derivative of the shock jump length `y ↦ u_r(y) - u_l(y)` as a function of the flux level
`y ∈ (Φ(b), Φ(a))`. -/
theorem hasDerivAt_jumpLength {D u_l u_r : ℝ → ℝ} {a b uStar y : ℝ}
    (hD : Continuous D) (hD_lt : ∀ u < a, 0 < D u) (hD_gt : ∀ u > b, 0 < D u)
    (hy : y ∈ Ioo (kirchhoffPhi D uStar b) (kirchhoffPhi D uStar a))
    (hul_lt : ∀ z ∈ Ioo (kirchhoffPhi D uStar b) (kirchhoffPhi D uStar a), u_l z < a)
    (hur_gt : ∀ z ∈ Ioo (kirchhoffPhi D uStar b) (kirchhoffPhi D uStar a), b < u_r z)
    (hul_eq : ∀ z ∈ Ioo (kirchhoffPhi D uStar b) (kirchhoffPhi D uStar a),
      kirchhoffPhi D uStar (u_l z) = z)
    (hur_eq : ∀ z ∈ Ioo (kirchhoffPhi D uStar b) (kirchhoffPhi D uStar a),
      kirchhoffPhi D uStar (u_r z) = z) :
    HasDerivAt (fun z ↦ u_r z - u_l z) ((D (u_r y))⁻¹ - (D (u_l y))⁻¹) y := by
  have hΦ_cont : Continuous (kirchhoffPhi D uStar) :=
    continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_kirchhoffPhi hD uStar t).continuousAt
  have hcont_l := continuousAt_branch_of_left_inv hΦ_cont
    (strictMonoOn_kirchhoffPhi_Iic hD hD_lt uStar) (convex_Iic a) hy
    (fun z hz ↦ (hul_lt z hz).le) hul_eq
  have hcont_r := continuousAt_branch_of_left_inv hΦ_cont
    (strictMonoOn_kirchhoffPhi_Ici hD hD_gt uStar) (convex_Ici b) hy
    (fun z hz ↦ (hur_gt z hz).le) hur_eq
  have hdl := HasDerivAt.of_local_left_inverse hcont_l (hasDerivAt_kirchhoffPhi hD uStar (u_l y))
    (hD_lt (u_l y) (hul_lt y hy)).ne'
    (by filter_upwards [Ioo_mem_nhds hy.1 hy.2] with z hz; exact hul_eq z hz)
  have hdr := HasDerivAt.of_local_left_inverse hcont_r (hasDerivAt_kirchhoffPhi hD uStar (u_r y))
    (hD_gt (u_r y) (hur_gt y hy)).ne'
    (by filter_upwards [Ioo_mem_nhds hy.1 hy.2] with z hz; exact hur_eq z hz)
  exact hdr.sub hdl

/-- Critical-point characterization for the shock jump length: `(D(u_r))⁻¹ - (D(u_l))⁻¹ = 0` iff
`D(u_l) = D(u_r)`. -/
theorem jumpLength_deriv_eq_zero_iff (D : ℝ → ℝ) (u_l u_r : ℝ) :
    (D u_r)⁻¹ - (D u_l)⁻¹ = 0 ↔ D u_l = D u_r := by
  rw [sub_eq_zero, inv_inj, eq_comm]

/-- If `D` is strictly decreasing on `[u_l(Φ(b)), a]` and strictly increasing on `[b, u_r(Φ(a))]`,
then the `Φ'`-continuous shock level `y*` strictly maximizes the jump length `u_r(y) - u_l(y)`
over all `y ∈ (Φ(b), Φ(a))`. -/
theorem jumpLength_strictMax_of_isDiffContinuousShock {D u_l u_r : ℝ → ℝ}
    {a b uStar yStar y : ℝ}
    (hD : Continuous D) (hD_lt : ∀ u < a, 0 < D u) (hD_gt : ∀ u > b, 0 < D u)
    (hD_anti : StrictAntiOn D (Icc (u_l (kirchhoffPhi D uStar b)) a))
    (hD_mono : StrictMonoOn D (Icc b (u_r (kirchhoffPhi D uStar a))))
    (hul_le : ∀ z ∈ Icc (kirchhoffPhi D uStar b) (kirchhoffPhi D uStar a), u_l z ≤ a)
    (hur_ge : ∀ z ∈ Icc (kirchhoffPhi D uStar b) (kirchhoffPhi D uStar a), b ≤ u_r z)
    (hul_eq : ∀ z ∈ Icc (kirchhoffPhi D uStar b) (kirchhoffPhi D uStar a),
      kirchhoffPhi D uStar (u_l z) = z)
    (hur_eq : ∀ z ∈ Icc (kirchhoffPhi D uStar b) (kirchhoffPhi D uStar a),
      kirchhoffPhi D uStar (u_r z) = z)
    (hyStar : yStar ∈ Ioo (kirchhoffPhi D uStar b) (kirchhoffPhi D uStar a))
    (hshock : D (u_l yStar) = D (u_r yStar))
    (hy : y ∈ Ioo (kirchhoffPhi D uStar b) (kirchhoffPhi D uStar a))
    (hne : y ≠ yStar) :
    u_r y - u_l y < u_r yStar - u_l yStar := by
  let yB := kirchhoffPhi D uStar b; let yA := kirchhoffPhi D uStar a
  have hΦ_l := strictMonoOn_kirchhoffPhi_Iic hD hD_lt uStar
  have hΦ_r := strictMonoOn_kirchhoffPhi_Ici hD hD_gt uStar
  have hul_lt : ∀ z ∈ Ioo yB yA, u_l z < a := fun z hz ↦
    lt_of_le_of_ne (hul_le z ⟨hz.1.le, hz.2.le⟩) fun h ↦ by
      have := hul_eq z ⟨hz.1.le, hz.2.le⟩; rw [h] at this; linarith [hz.2]
  have hur_gt : ∀ z ∈ Ioo yB yA, b < u_r z := fun z hz ↦
    lt_of_le_of_ne (hur_ge z ⟨hz.1.le, hz.2.le⟩) fun h ↦ by
      have := hur_eq z ⟨hz.1.le, hz.2.le⟩; rw [← h] at this; linarith [hz.1]
  have hul_mono : StrictMonoOn u_l (Icc yB yA) := fun z₁ hz₁ z₂ hz₂ hlt ↦ by
    by_contra hge; push Not at hge
    have := hΦ_l.monotoneOn (hul_le z₂ hz₂) (hul_le z₁ hz₁) hge
    rw [hul_eq z₁ hz₁, hul_eq z₂ hz₂] at this; linarith
  have hur_mono : StrictMonoOn u_r (Icc yB yA) := fun z₁ hz₁ z₂ hz₂ hlt ↦ by
    by_contra hge; push Not at hge
    have := hΦ_r.monotoneOn (hur_ge z₂ hz₂) (hur_ge z₁ hz₁) hge
    rw [hur_eq z₁ hz₁, hur_eq z₂ hz₂] at this; linarith
  have hderiv : ∀ z ∈ Ioo yB yA,
      HasDerivAt (fun w ↦ u_r w - u_l w) ((D (u_r z))⁻¹ - (D (u_l z))⁻¹) z := fun z hz ↦
    hasDerivAt_jumpLength hD hD_lt hD_gt hz hul_lt hur_gt
      (fun w hw ↦ hul_eq w ⟨hw.1.le, hw.2.le⟩) (fun w hw ↦ hur_eq w ⟨hw.1.le, hw.2.le⟩)
  have hmem_l : ∀ z ∈ Ioo yB yA, u_l z ∈ Icc (u_l yB) a := fun z hz ↦
    ⟨(hul_mono ⟨le_rfl, (hy.1.trans hy.2).le⟩ ⟨hz.1.le, hz.2.le⟩ hz.1).le, (hul_lt z hz).le⟩
  have hmem_r : ∀ z ∈ Ioo yB yA, u_r z ∈ Icc b (u_r yA) := fun z hz ↦
    ⟨(hur_gt z hz).le, (hur_mono ⟨hz.1.le, hz.2.le⟩ ⟨(hy.1.trans hy.2).le, le_rfl⟩ hz.2).le⟩
  rcases hne.lt_or_gt with hlt | hgt
  · have hinc : StrictMonoOn (fun w ↦ u_r w - u_l w) (Ioc yB yStar) := by
      refine strictMonoOn_of_deriv_pos (convex_Ioc yB yStar)
        (fun z hz ↦ (hderiv z ⟨hz.1, hz.2.trans_lt hyStar.2⟩).continuousAt.continuousWithinAt)
        fun z hz ↦ ?_
      rw [interior_Ioc] at hz; have hz' : z ∈ Ioo yB yA := ⟨hz.1, hz.2.trans hyStar.2⟩
      rw [(hderiv z hz').deriv]
      have hDl := hD_anti (hmem_l z hz') (hmem_l yStar hyStar)
        (hul_mono ⟨hz'.1.le, hz'.2.le⟩ ⟨hyStar.1.le, hyStar.2.le⟩ hz.2)
      have hDr := hD_mono (hmem_r z hz') (hmem_r yStar hyStar)
        (hur_mono ⟨hz'.1.le, hz'.2.le⟩ ⟨hyStar.1.le, hyStar.2.le⟩ hz.2)
      exact sub_pos.mpr (inv_strictAnti₀ (hD_gt _ (hur_gt z hz')) (by linarith))
    exact hinc ⟨hy.1, hlt.le⟩ ⟨hyStar.1, le_rfl⟩ hlt
  · have hdec : StrictAntiOn (fun w ↦ u_r w - u_l w) (Ico yStar yA) := by
      refine strictAntiOn_of_deriv_neg (convex_Ico yStar yA)
        (fun z hz ↦ (hderiv z ⟨hyStar.1.trans_le hz.1, hz.2⟩).continuousAt.continuousWithinAt)
        fun z hz ↦ ?_
      rw [interior_Ico] at hz; have hz' : z ∈ Ioo yB yA := ⟨hyStar.1.trans hz.1, hz.2⟩
      rw [(hderiv z hz').deriv]
      have hDl := hD_anti (hmem_l yStar hyStar) (hmem_l z hz')
        (hul_mono ⟨hyStar.1.le, hyStar.2.le⟩ ⟨hz'.1.le, hz'.2.le⟩ hz.1)
      have hDr := hD_mono (hmem_r yStar hyStar) (hmem_r z hz')
        (hur_mono ⟨hyStar.1.le, hyStar.2.le⟩ ⟨hz'.1.le, hz'.2.le⟩ hz.1)
      exact sub_neg.mpr (inv_strictAnti₀ (hD_lt _ (hul_lt z hz')) (by linarith))
    exact hdec ⟨le_rfl, hyStar.2⟩ ⟨hgt.le, hy.2⟩ hgt

/-! ### Non-Symmetric Quartic Diffusivity -/

/-- The quartic diffusivity `D(u) = (u - a)(u - b)((u - c)² + d)`. -/
def quarticD (a b c d u : ℝ) : ℝ :=
  (u - a) * (u - b) * ((u - c) ^ 2 + d)

theorem quarticD_def (a b c d u : ℝ) :
    quarticD a b c d u = (u - a) * (u - b) * ((u - c) ^ 2 + d) := by rfl

theorem continuous_quarticD (a b c d : ℝ) : Continuous (quarticD a b c d) := by
  unfold quarticD; fun_prop

/-- Exact zero set of the quartic diffusivity when `d > 0`. -/
theorem quarticD_eq_zero_iff {a b c d u : ℝ} (hd : 0 < d) :
    quarticD a b c d u = 0 ↔ u = a ∨ u = b := by
  rw [quarticD_def]
  have hpos : (u - c) ^ 2 + d ≠ 0 := by nlinarith [sq_nonneg (u - c)]
  simp [mul_eq_zero, hpos, sub_eq_zero]

theorem quarticD_neg_of_mem_Ioo {a b c d u : ℝ} (hd : 0 < d) (hu : u ∈ Ioo a b) :
    quarticD a b c d u < 0 := by
  rw [quarticD_def]
  exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (sub_pos.mpr hu.1) (sub_neg.mpr hu.2))
    (by nlinarith [sq_nonneg (u - c)])

theorem quarticD_pos_of_lt {a b c d u : ℝ} (hab : a < b) (hd : 0 < d) (hu : u < a) :
    0 < quarticD a b c d u := by
  rw [quarticD_def]
  exact mul_pos (mul_pos_of_neg_of_neg (sub_neg.mpr hu) (sub_neg.mpr (hu.trans hab)))
    (by nlinarith [sq_nonneg (u - c)])

theorem quarticD_pos_of_gt {a b c d u : ℝ} (hab : a < b) (hd : 0 < d) (hu : b < u) :
    0 < quarticD a b c d u := by
  rw [quarticD_def]
  exact mul_pos (mul_pos (sub_pos.mpr (hab.trans hu)) (sub_pos.mpr hu))
    (by nlinarith [sq_nonneg (u - c)])

/-- The quartic diffusivity is symmetric about `(a + b) / 2` iff `c = (a + b) / 2`. -/
theorem quarticD_symm_iff {a b c d : ℝ} (hab : a < b) :
    (∀ s, quarticD a b c d ((a + b) / 2 - s) = quarticD a b c d ((a + b) / 2 + s)) ↔
      c = (a + b) / 2 := by
  constructor
  · intro hsymm
    have h := hsymm (b - a); rw [quarticD_def, quarticD_def] at h
    have hfac : 3 * (b - a) ^ 3 * ((a + b) / 2 - c) = 0 := by linarith
    have hpos : (0 : ℝ) < 3 * (b - a) ^ 3 := by positivity
    rcases mul_eq_zero.mp hfac with h0 | h0 <;> linarith
  · rintro rfl s; rw [quarticD_def, quarticD_def]; ring

/-- The concrete parameter `A = D(0) = 448 / 10000` for `a = 1/5, b = 2/5, c = 3/5, d = 1/5`. -/
theorem quarticD_fig10_zero :
    quarticD (1 / 5) (2 / 5) (3 / 5) (1 / 5) 0 = 448 / 10000 := by
  rw [quarticD_def]; norm_num

private abbrev fig10D : ℝ → ℝ := quarticD (1 / 5) (2 / 5) (3 / 5) (1 / 5)

private theorem fig10D_def (u : ℝ) :
    fig10D u = (u - 1 / 5) * (u - 2 / 5) * ((u - 3 / 5) ^ 2 + 1 / 5) := by rfl

private def fig10Phi (u : ℝ) : ℝ :=
  u ^ 5 / 5 - 9 / 20 * u ^ 4 + 34 / 75 * u ^ 3 - 27 / 125 * u ^ 2 + 28 / 625 * u - 241 / 7500

private def fig10Psi (u : ℝ) : ℝ :=
  u ^ 6 / 30 - 9 / 100 * u ^ 5 + 17 / 150 * u ^ 4 - 9 / 125 * u ^ 3 + 14 / 625 * u ^ 2 -
    241 / 7500 * u

private theorem continuous_fig10Phi : Continuous fig10Phi := by unfold fig10Phi; fun_prop

private theorem continuous_fig10Psi : Continuous fig10Psi := by unfold fig10Psi; fun_prop

private theorem hasDerivAt_fig10Phi (u : ℝ) : HasDerivAt fig10Phi (fig10D u) u := by
  have h5 := (hasDerivAt_pow 5 u).div_const 5
  have h4 := (hasDerivAt_pow 4 u).const_mul (9 / 20 : ℝ)
  have h3 := (hasDerivAt_pow 3 u).const_mul (34 / 75 : ℝ)
  have h2 := (hasDerivAt_pow 2 u).const_mul (27 / 125 : ℝ)
  have h1 := (hasDerivAt_id u).const_mul (28 / 625 : ℝ)
  exact (((((h5.sub h4).add h3).sub h2).add h1).sub_const _).congr_deriv (by
    rw [fig10D_def]; norm_num; ring)

private theorem kirchhoffPhi_fig10_eq (u : ℝ) : kirchhoffPhi fig10D 1 u = fig10Phi u := by
  rw [kirchhoffPhi_def]
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hasDerivAt_fig10Phi s)
    ((continuous_quarticD (1 / 5) (2 / 5) (3 / 5) (1 / 5)).intervalIntegrable 1 u)
  rw [show fig10Phi 1 = 0 by rw [fig10Phi]; norm_num, sub_zero] at h
  exact h

private theorem hasDerivAt_fig10Psi (u : ℝ) : HasDerivAt fig10Psi (fig10Phi u) u := by
  have h6 := (hasDerivAt_pow 6 u).div_const 30
  have h5 := (hasDerivAt_pow 5 u).const_mul (9 / 100 : ℝ)
  have h4 := (hasDerivAt_pow 4 u).const_mul (17 / 150 : ℝ)
  have h3 := (hasDerivAt_pow 3 u).const_mul (9 / 125 : ℝ)
  have h2 := (hasDerivAt_pow 2 u).const_mul (14 / 625 : ℝ)
  have h1 := (hasDerivAt_id u).const_mul (241 / 7500 : ℝ)
  exact (((((h6.sub h5).add h4).sub h3).add h2).sub h1).congr_deriv
    (by rw [fig10Phi]; norm_num; ring)

private theorem integral_fig10Phi_sub (u₁ u₂ y : ℝ) :
    ∫ u in u₁..u₂, (fig10Phi u - y) = fig10Psi u₂ - fig10Psi u₁ - y * (u₂ - u₁) := by
  rw [intervalIntegral.integral_sub (continuous_fig10Phi.intervalIntegrable u₁ u₂)
    intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hasDerivAt_fig10Psi s)
      (continuous_fig10Phi.intervalIntegrable u₁ u₂)]
  ring

private theorem fig10D_deriv_mono :
    let d1 : ℝ → ℝ := fun u ↦ 4 * u ^ 3 - 27 / 5 * u ^ 2 + 68 / 25 * u - 54 / 125
    (∀ u, HasDerivAt fig10D (d1 u) u) ∧ StrictMono d1 := by
  refine ⟨fun u ↦ ?_, strictMono_of_deriv_pos fun u ↦ ?_⟩
  · have hpoly : fig10D = fun t ↦
        t ^ 4 - 9 / 5 * t ^ 3 + 34 / 25 * t ^ 2 - 54 / 125 * t + 28 / 625 := by
      ext t; rw [fig10D_def]; ring
    rw [hpoly]
    have h4 := hasDerivAt_pow 4 u
    have h3 := (hasDerivAt_pow 3 u).const_mul (9 / 5 : ℝ)
    have h2 := (hasDerivAt_pow 2 u).const_mul (34 / 25 : ℝ)
    have h1 := (hasDerivAt_id u).const_mul (54 / 125 : ℝ)
    exact ((((h4.sub h3).add h2).sub h1).add_const _).congr_deriv (by norm_num; ring)
  · have h : HasDerivAt (fun t ↦ 4 * t ^ 3 - 27 / 5 * t ^ 2 + 68 / 25 * t - 54 / 125)
        (12 * u ^ 2 - 54 / 5 * u + 68 / 25) u := by
      have h3 := (hasDerivAt_pow 3 u).const_mul (4 : ℝ)
      have h2 := (hasDerivAt_pow 2 u).const_mul (27 / 5 : ℝ)
      have h1 := (hasDerivAt_id u).const_mul (68 / 25 : ℝ)
      exact (((h3.sub h2).add h1).sub_const _).congr_deriv (by norm_num; ring)
    rw [h.deriv]; nlinarith [sq_nonneg (u - 9 / 20)]

private theorem fig10D_strictAntiOn_Iic : StrictAntiOn fig10D (Iic (1 / 5 : ℝ)) := by
  refine strictAntiOn_of_deriv_neg (convex_Iic (1 / 5))
    (continuous_quarticD (1 / 5) (2 / 5) (3 / 5) (1 / 5)).continuousOn fun u hu ↦ ?_
  rw [interior_Iic] at hu; rw [(fig10D_deriv_mono.1 u).deriv]
  have hlt := fig10D_deriv_mono.2 hu
  have hval : (4 * (1 / 5 : ℝ) ^ 3 - 27 / 5 * (1 / 5) ^ 2 + 68 / 25 * (1 / 5) - 54 / 125) < 0 := by
    norm_num
  linarith

private theorem fig10D_strictMonoOn_Ici : StrictMonoOn fig10D (Ici (2 / 5 : ℝ)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici (2 / 5))
    (continuous_quarticD (1 / 5) (2 / 5) (3 / 5) (1 / 5)).continuousOn fun u hu ↦ ?_
  rw [interior_Ici] at hu; rw [(fig10D_deriv_mono.1 u).deriv]
  have hlt := fig10D_deriv_mono.2 hu
  have hval : 0 < (4 * (2 / 5 : ℝ) ^ 3 - 27 / 5 * (2 / 5) ^ 2 + 68 / 25 * (2 / 5) - 54 / 125) := by
    norm_num
  linarith

private theorem fig10Phi_mono_Iic : StrictMonoOn fig10Phi (Iic (1 / 5 : ℝ)) := by
  have h := strictMonoOn_kirchhoffPhi_Iic (continuous_quarticD (1 / 5) (2 / 5) (3 / 5) (1 / 5))
    (fun _ hu ↦ quarticD_pos_of_lt (by norm_num) (by norm_num) hu) 1
  intro x hx y hy hlt
  have hxy := h hx hy hlt; rwa [kirchhoffPhi_fig10_eq, kirchhoffPhi_fig10_eq] at hxy

private theorem fig10Phi_mono_Ici : StrictMonoOn fig10Phi (Ici (2 / 5 : ℝ)) := by
  have h := strictMonoOn_kirchhoffPhi_Ici (continuous_quarticD (1 / 5) (2 / 5) (3 / 5) (1 / 5))
    (fun _ hu ↦ quarticD_pos_of_gt (by norm_num) (by norm_num) hu) 1
  intro x hx y hy hlt
  have hxy := h hx hy hlt; rwa [kirchhoffPhi_fig10_eq, kirchhoffPhi_fig10_eq] at hxy

private theorem fig10_invL_ex :
    ∃ g : ℝ → ℝ, ContinuousOn g (Icc (fig10Phi 0) (fig10Phi (1 / 5))) ∧
      StrictMonoOn g (Icc (fig10Phi 0) (fig10Phi (1 / 5))) ∧
      (∀ y ∈ Icc (fig10Phi 0) (fig10Phi (1 / 5)), g y ∈ Icc (0 : ℝ) (1 / 5) ∧ fig10Phi (g y) = y) ∧
      (∀ u ∈ Icc (0 : ℝ) (1 / 5), g (fig10Phi u) = u) :=
  exists_strictMonoOn_inv (by norm_num : (0 : ℝ) ≤ 1 / 5) continuous_fig10Phi.continuousOn
    (fig10Phi_mono_Iic.mono fun _ hu ↦ hu.2)

private theorem fig10_invR_ex :
    ∃ g : ℝ → ℝ, ContinuousOn g (Icc (fig10Phi (2 / 5)) (fig10Phi 1)) ∧
      StrictMonoOn g (Icc (fig10Phi (2 / 5)) (fig10Phi 1)) ∧
      (∀ y ∈ Icc (fig10Phi (2 / 5)) (fig10Phi 1), g y ∈ Icc (2 / 5 : ℝ) 1 ∧ fig10Phi (g y) = y) ∧
      (∀ u ∈ Icc (2 / 5 : ℝ) 1, g (fig10Phi u) = u) :=
  exists_strictMonoOn_inv (by norm_num : (2 / 5 : ℝ) ≤ 1) continuous_fig10Phi.continuousOn
    (fig10Phi_mono_Ici.mono fun _ hu ↦ hu.1)

private def fig10L : ℝ → ℝ := fig10_invL_ex.choose
private def fig10R : ℝ → ℝ := fig10_invR_ex.choose

private theorem fig10_subL :
    Icc (fig10Phi (2 / 5)) (fig10Phi (1 / 5)) ⊆ Icc (fig10Phi 0) (fig10Phi (1 / 5)) := by
  have h : fig10Phi 0 < fig10Phi (2 / 5) := by rw [fig10Phi, fig10Phi]; norm_num
  exact fun _ hy ↦ ⟨h.le.trans hy.1, hy.2⟩

private theorem fig10_subR :
    Icc (fig10Phi (2 / 5)) (fig10Phi (1 / 5)) ⊆ Icc (fig10Phi (2 / 5)) (fig10Phi 1) := by
  have h : fig10Phi (1 / 5) < fig10Phi 1 := by rw [fig10Phi, fig10Phi]; norm_num
  exact fun _ hy ↦ ⟨hy.1, hy.2.trans h.le⟩

private theorem fig10L_cont : ContinuousOn fig10L (Icc (fig10Phi (2 / 5)) (fig10Phi (1 / 5))) :=
  fig10_invL_ex.choose_spec.1.mono fig10_subL

private theorem fig10R_cont : ContinuousOn fig10R (Icc (fig10Phi (2 / 5)) (fig10Phi (1 / 5))) :=
  fig10_invR_ex.choose_spec.1.mono fig10_subR

private theorem fig10L_mono : StrictMonoOn fig10L (Icc (fig10Phi (2 / 5)) (fig10Phi (1 / 5))) :=
  fig10_invL_ex.choose_spec.2.1.mono fig10_subL

private theorem fig10R_mono : StrictMonoOn fig10R (Icc (fig10Phi (2 / 5)) (fig10Phi (1 / 5))) :=
  fig10_invR_ex.choose_spec.2.1.mono fig10_subR

private theorem fig10L_spec {y : ℝ} (hy : y ∈ Icc (fig10Phi (2 / 5)) (fig10Phi (1 / 5))) :
    fig10L y ∈ Icc (0 : ℝ) (1 / 5) ∧ fig10Phi (fig10L y) = y :=
  fig10_invL_ex.choose_spec.2.2.1 y (fig10_subL hy)

private theorem fig10R_spec {y : ℝ} (hy : y ∈ Icc (fig10Phi (2 / 5)) (fig10Phi (1 / 5))) :
    fig10R y ∈ Icc (2 / 5 : ℝ) 1 ∧ fig10Phi (fig10R y) = y :=
  fig10_invR_ex.choose_spec.2.2.1 y (fig10_subR hy)

private theorem fig10L_phi {u : ℝ} (hu : u ∈ Icc (0 : ℝ) (1 / 5)) : fig10L (fig10Phi u) = u :=
  fig10_invL_ex.choose_spec.2.2.2 u hu

private theorem fig10R_phi {u : ℝ} (hu : u ∈ Icc (2 / 5 : ℝ) 1) : fig10R (fig10Phi u) = u :=
  fig10_invR_ex.choose_spec.2.2.2 u hu

private theorem fig10L_mem_Ioo {y : ℝ} (hy : y ∈ Ioo (fig10Phi (2 / 5)) (fig10Phi (1 / 5))) :
    fig10L y ∈ Ioo (0 : ℝ) (1 / 5) := by
  have h0 : fig10Phi 0 < fig10Phi (2 / 5) := by rw [fig10Phi, fig10Phi]; norm_num
  have hs := fig10L_spec ⟨hy.1.le, hy.2.le⟩
  exact ⟨lt_of_le_of_ne hs.1.1 fun h ↦ by rw [← h] at hs; linarith [hy.1],
    lt_of_le_of_ne hs.1.2 fun h ↦ by rw [h] at hs; linarith [hy.2]⟩

private theorem fig10R_mem_Ioo {y : ℝ} (hy : y ∈ Ioo (fig10Phi (2 / 5)) (fig10Phi (1 / 5))) :
    fig10R y ∈ Ioo (2 / 5 : ℝ) 1 := by
  have h1 : fig10Phi (1 / 5) < fig10Phi 1 := by rw [fig10Phi, fig10Phi]; norm_num
  have hs := fig10R_spec ⟨hy.1.le, hy.2.le⟩
  exact ⟨lt_of_le_of_ne hs.1.1 fun h ↦ by rw [← h] at hs; linarith [hy.1],
    lt_of_le_of_ne hs.1.2 fun h ↦ by rw [h] at hs; linarith [hy.2]⟩

private theorem fig10_pair_branches {u₁ u₂ : ℝ} (hu₁ : u₁ ∈ Ioo (0 : ℝ) (1 / 5))
    (hu₂ : u₂ ∈ Ioo (2 / 5 : ℝ) 1) (hPhi : kirchhoffPhi fig10D 1 u₁ = kirchhoffPhi fig10D 1 u₂) :
    fig10Phi u₁ ∈ Ioo (fig10Phi (2 / 5)) (fig10Phi (1 / 5)) ∧
      fig10L (fig10Phi u₁) = u₁ ∧ fig10R (fig10Phi u₁) = u₂ := by
  rw [kirchhoffPhi_fig10_eq, kirchhoffPhi_fig10_eq] at hPhi
  refine ⟨⟨by rw [hPhi]; exact fig10Phi_mono_Ici le_rfl hu₂.1.le hu₂.1,
    fig10Phi_mono_Iic hu₁.2.le le_rfl hu₁.2⟩,
    fig10L_phi ⟨hu₁.1.le, hu₁.2.le⟩,
    by rw [hPhi]; exact fig10R_phi ⟨hu₂.1.le, hu₂.2.le⟩⟩

private theorem fig10_delta_mono :
    StrictMonoOn (fun y ↦ fig10D (fig10R y) - fig10D (fig10L y))
      (Icc (fig10Phi (2 / 5)) (fig10Phi (1 / 5))) := fun y₁ hy₁ y₂ hy₂ hlt ↦ by
  have h1 := fig10D_strictMonoOn_Ici (fig10R_spec hy₁).1.1 (fig10R_spec hy₂).1.1
    (fig10R_mono hy₁ hy₂ hlt)
  have h2 := fig10D_strictAntiOn_Iic (fig10L_spec hy₁).1.2 (fig10L_spec hy₂).1.2
    (fig10L_mono hy₁ hy₂ hlt)
  dsimp only; linarith

private theorem fig10_ea_anti :
    StrictAntiOn (fun y ↦ fig10Psi (fig10R y) - fig10Psi (fig10L y) - y * (fig10R y - fig10L y))
      (Icc (fig10Phi (2 / 5)) (fig10Phi (1 / 5))) := fun y₁ hy₁ y₂ hy₂ hlt ↦ by
  dsimp only
  rw [← integral_fig10Phi_sub, ← integral_fig10Phi_sub]
  have hul_lt := fig10L_mono hy₁ hy₂ hlt
  have hur_lt := fig10R_mono hy₁ hy₂ hlt
  have hL1 := fig10L_spec hy₁; have hL2 := fig10L_spec hy₂
  have hR1 := fig10R_spec hy₁; have hR2 := fig10R_spec hy₂
  have hint : ∀ (y p q : ℝ), IntervalIntegrable (fun u ↦ fig10Phi u - y) volume p q :=
    fun _ p q ↦ (continuous_fig10Phi.sub continuous_const).intervalIntegrable p q
  have hstep1 : ∫ u in fig10L y₂..fig10R y₂, (fig10Phi u - y₂) ≤
      ∫ u in fig10L y₂..fig10R y₁, (fig10Phi u - y₂) := by
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hint y₂ (fig10L y₂) (fig10R y₁)) (hint y₂ (fig10R y₁) (fig10R y₂))
    have htail : ∫ u in fig10R y₁..fig10R y₂, (fig10Phi u - y₂) ≤ 0 := by
      rw [show (0 : ℝ) = ∫ _u in fig10R y₁..fig10R y₂, (0 : ℝ) by simp]
      refine intervalIntegral.integral_mono_on hur_lt.le (hint y₂ _ _) intervalIntegrable_const
        fun u hu ↦ ?_
      have hle := fig10Phi_mono_Ici.monotoneOn (hR1.1.1.trans hu.1) hR2.1.1 hu.2
      rw [hR2.2] at hle; linarith
    linarith
  have hstep2 : ∫ u in fig10L y₂..fig10R y₁, (fig10Phi u - y₂) <
      ∫ u in fig10L y₂..fig10R y₁, (fig10Phi u - y₁) := by
    have hdiff : (∫ u in fig10L y₂..fig10R y₁, (fig10Phi u - y₁)) -
        (∫ u in fig10L y₂..fig10R y₁, (fig10Phi u - y₂)) = (y₂ - y₁) * (fig10R y₁ - fig10L y₂) := by
      rw [← intervalIntegral.integral_sub (hint y₁ _ _) (hint y₂ _ _)]
      simp only [sub_sub_sub_cancel_left, intervalIntegral.integral_const, smul_eq_mul]; ring
    have hlen : 0 < fig10R y₁ - fig10L y₂ := by linarith [hL2.1.2, hR1.1.1]
    nlinarith
  have hstep3 : ∫ u in fig10L y₂..fig10R y₁, (fig10Phi u - y₁) ≤
      ∫ u in fig10L y₁..fig10R y₁, (fig10Phi u - y₁) := by
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hint y₁ (fig10L y₁) (fig10L y₂)) (hint y₁ (fig10L y₂) (fig10R y₁))
    have hhead : 0 ≤ ∫ u in fig10L y₁..fig10L y₂, (fig10Phi u - y₁) := by
      rw [show (0 : ℝ) = ∫ _u in fig10L y₁..fig10L y₂, (0 : ℝ) by simp]
      refine intervalIntegral.integral_mono_on hul_lt.le intervalIntegrable_const (hint y₁ _ _)
        fun u hu ↦ ?_
      have hle := fig10Phi_mono_Iic.monotoneOn hL1.1.2 (hu.2.trans hL2.1.2) hu.1
      rw [hL1.2] at hle; linarith
    linarith
  linarith

/-- Existence and uniqueness of the `Φ'`-continuous shock in `(0, 1/5) × (2/5, 1)` for the
non-symmetric quartic diffusivity with `a = 1/5, b = 2/5, c = 3/5, d = 1/5`. -/
theorem existsUnique_diffContinuousShock_fig10 :
    ∃! p : ℝ × ℝ, p.1 ∈ Ioo (0 : ℝ) (1 / 5) ∧ p.2 ∈ Ioo (2 / 5 : ℝ) 1 ∧
      IsDiffContinuousShock (quarticD (1 / 5) (2 / 5) (3 / 5) (1 / 5)) 1 p.1 p.2 := by
  let yB := fig10Phi (2 / 5); let yA := fig10Phi (1 / 5)
  have hyBA : yB < yA := by dsimp only [yB, yA]; rw [fig10Phi, fig10Phi]; norm_num
  have hD_cont := continuous_quarticD (1 / 5) (2 / 5) (3 / 5) (1 / 5)
  let δ : ℝ → ℝ := fun y ↦ fig10D (fig10R y) - fig10D (fig10L y)
  have hδ_cont : ContinuousOn δ (Icc yB yA) :=
    (hD_cont.continuousOn.comp fig10R_cont (mapsTo_univ _ _)).sub
      (hD_cont.continuousOn.comp fig10L_cont (mapsTo_univ _ _))
  have hδB_neg : δ yB < 0 := by
    dsimp only [δ]
    have hR : fig10R yB = 2 / 5 := fig10R_phi ⟨le_rfl, by norm_num⟩
    have hDr : fig10D (fig10R yB) = 0 := by
      rw [hR]; exact (quarticD_eq_zero_iff (by norm_num)).mpr (.inr rfl)
    have hLs := fig10L_spec ⟨le_rfl, hyBA.le⟩
    have hLlt : fig10L yB < 1 / 5 := lt_of_le_of_ne hLs.1.2 fun h ↦ by rw [h] at hLs; linarith
    have hDl : 0 < fig10D (fig10L yB) := quarticD_pos_of_lt (by norm_num) (by norm_num) hLlt
    linarith
  have hδA_pos : 0 < δ yA := by
    dsimp only [δ]
    have hL : fig10L yA = 1 / 5 := fig10L_phi ⟨by norm_num, le_rfl⟩
    have hDl : fig10D (fig10L yA) = 0 := by
      rw [hL]; exact (quarticD_eq_zero_iff (by norm_num)).mpr (.inl rfl)
    have hRs := fig10R_spec ⟨hyBA.le, le_rfl⟩
    have hRgt : 2 / 5 < fig10R yA := lt_of_le_of_ne hRs.1.1 fun h ↦ by rw [← h] at hRs; linarith
    have hDr : 0 < fig10D (fig10R yA) := quarticD_pos_of_gt (by norm_num) (by norm_num) hRgt
    linarith
  obtain ⟨yC, hyC, hδC⟩ := intermediate_value_Ioo hyBA.le hδ_cont ⟨hδB_neg, hδA_pos⟩
  refine ⟨(fig10L yC, fig10R yC), ⟨fig10L_mem_Ioo hyC, fig10R_mem_Ioo hyC, ?_,
    by dsimp only [δ] at hδC; linarith⟩, ?_⟩
  · dsimp only
    rw [kirchhoffPhi_fig10_eq, kirchhoffPhi_fig10_eq,
      (fig10L_spec ⟨hyC.1.le, hyC.2.le⟩).2, (fig10R_spec ⟨hyC.1.le, hyC.2.le⟩).2]
  · rintro ⟨u₁, u₂⟩ ⟨hu₁, hu₂, hPhi, hDeq⟩
    obtain ⟨hy_mem, hu₁_eq, hu₂_eq⟩ := fig10_pair_branches hu₁ hu₂ hPhi
    have hδ0 : δ (fig10Phi u₁) = 0 := by dsimp only [δ]; rw [hu₁_eq, hu₂_eq]; linarith
    have hy_eq : fig10Phi u₁ = yC := fig10_delta_mono.injOn ⟨hy_mem.1.le, hy_mem.2.le⟩
      ⟨hyC.1.le, hyC.2.le⟩ (hδ0.trans hδC.symm)
    exact Prod.ext (by rw [← hu₁_eq, hy_eq]) (by rw [← hu₂_eq, hy_eq])

/-- Existence and uniqueness of the equal-area shock in `(0, 1/5) × (2/5, 1)` for the
non-symmetric quartic diffusivity with `a = 1/5, b = 2/5, c = 3/5, d = 1/5`. -/
theorem existsUnique_equalAreaShock_fig10 :
    ∃! p : ℝ × ℝ, p.1 ∈ Ioo (0 : ℝ) (1 / 5) ∧ p.2 ∈ Ioo (2 / 5 : ℝ) 1 ∧
      IsEqualAreaShock (quarticD (1 / 5) (2 / 5) (3 / 5) (1 / 5)) 1 p.1 p.2 := by
  let yB := fig10Phi (2 / 5); let yA := fig10Phi (1 / 5)
  have hyBA : yB < yA := by dsimp only [yB, yA]; rw [fig10Phi, fig10Phi]; norm_num
  let E : ℝ → ℝ := fun y ↦ fig10Psi (fig10R y) - fig10Psi (fig10L y) - y * (fig10R y - fig10L y)
  have hE_cont : ContinuousOn E (Icc yB yA) :=
    ((continuous_fig10Psi.continuousOn.comp fig10R_cont (mapsTo_univ _ _)).sub
      (continuous_fig10Psi.continuousOn.comp fig10L_cont (mapsTo_univ _ _))).sub
      (continuousOn_id.mul (fig10R_cont.sub fig10L_cont))
  have hint : ∀ (y p q : ℝ), IntervalIntegrable (fun u ↦ fig10Phi u - y) volume p q :=
    fun _ p q ↦ (continuous_fig10Phi.sub continuous_const).intervalIntegrable p q
  have hEB_pos : 0 < E yB := by
    dsimp only [E]; rw [← integral_fig10Phi_sub]
    have hR : fig10R yB = 2 / 5 := fig10R_phi ⟨le_rfl, by norm_num⟩
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hint yB (fig10L yB) (1 / 5)) (hint yB (1 / 5) (2 / 5))
    have hLs := fig10L_spec ⟨le_rfl, hyBA.le⟩
    have h1 : 0 ≤ ∫ u in fig10L yB..(1 / 5 : ℝ), (fig10Phi u - yB) := by
      rw [show (0 : ℝ) = ∫ _u in fig10L yB..(1 / 5 : ℝ), (0 : ℝ) by simp]
      refine intervalIntegral.integral_mono_on hLs.1.2 intervalIntegrable_const (hint yB _ _)
        fun u hu ↦ ?_
      have hle := fig10Phi_mono_Iic.monotoneOn hLs.1.2 hu.2 hu.1; rw [hLs.2] at hle; linarith
    have h2 : 0 < ∫ u in (1 / 5 : ℝ)..(2 / 5 : ℝ), (fig10Phi u - yB) := by
      rw [integral_fig10Phi_sub]; dsimp only [yB]; rw [fig10Psi, fig10Psi, fig10Phi]; norm_num
    rw [hR]; linarith
  have hEA_neg : E yA < 0 := by
    dsimp only [E]; rw [← integral_fig10Phi_sub]
    have hL : fig10L yA = 1 / 5 := fig10L_phi ⟨by norm_num, le_rfl⟩
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hint yA (1 / 5) (2 / 5)) (hint yA (2 / 5) (fig10R yA))
    have hRs := fig10R_spec ⟨hyBA.le, le_rfl⟩
    have h1 : ∫ u in (1 / 5 : ℝ)..(2 / 5 : ℝ), (fig10Phi u - yA) < 0 := by
      rw [integral_fig10Phi_sub]; dsimp only [yA]; rw [fig10Psi, fig10Psi, fig10Phi]; norm_num
    have h2 : ∫ u in (2 / 5 : ℝ)..fig10R yA, (fig10Phi u - yA) ≤ 0 := by
      rw [show (0 : ℝ) = ∫ _u in (2 / 5 : ℝ)..fig10R yA, (0 : ℝ) by simp]
      refine intervalIntegral.integral_mono_on hRs.1.1 (hint yA _ _) intervalIntegrable_const
        fun u hu ↦ ?_
      have hle := fig10Phi_mono_Ici.monotoneOn hu.1 hRs.1.1 hu.2; rw [hRs.2] at hle; linarith
    rw [hL]; linarith
  obtain ⟨yE, hyE, hEE⟩ := intermediate_value_Ioo' hyBA.le hE_cont ⟨hEA_neg, hEB_pos⟩
  have hLs := fig10L_spec ⟨hyE.1.le, hyE.2.le⟩
  have hRs := fig10R_spec ⟨hyE.1.le, hyE.2.le⟩
  refine ⟨(fig10L yE, fig10R yE), ⟨fig10L_mem_Ioo hyE, fig10R_mem_Ioo hyE,
    by dsimp only; rw [kirchhoffPhi_fig10_eq, kirchhoffPhi_fig10_eq, hLs.2, hRs.2], ?_⟩, ?_⟩
  · dsimp only; simp_rw [kirchhoffPhi_fig10_eq]; rw [hLs.2, integral_fig10Phi_sub]; exact hEE
  · rintro ⟨u₁, u₂⟩ ⟨hu₁, hu₂, hPhi, hInt⟩
    obtain ⟨hy_mem, hu₁_eq, hu₂_eq⟩ := fig10_pair_branches hu₁ hu₂ hPhi
    have hE0 : E (fig10Phi u₁) = 0 := by
      dsimp only [E]; rw [hu₁_eq, hu₂_eq, ← integral_fig10Phi_sub]
      simp_rw [kirchhoffPhi_fig10_eq] at hInt; exact hInt
    have hy_eq : fig10Phi u₁ = yE := fig10_ea_anti.injOn ⟨hy_mem.1.le, hy_mem.2.le⟩
      ⟨hyE.1.le, hyE.2.le⟩ (hE0.trans hEE.symm)
    exact Prod.ext (by rw [← hu₁_eq, hy_eq]) (by rw [← hu₂_eq, hy_eq])

/-- Strict separation and comparison of the `Φ'`-continuous shock `(u_l^C, u_r^C)` and equal-area
shock `(u_l^E, u_r^E)` for the non-symmetric quartic diffusivity with `a = 1/5, b = 2/5, c = 3/5,
d = 1/5`, `u* = 1`, `κ = -1`, and `A = 448 / 10000`. -/
theorem fig10_shocks_separation_and_properties {ulC urC ulE urE : ℝ}
    (hulC : ulC ∈ Ioo (0 : ℝ) (1 / 5)) (hurC : urC ∈ Ioo (2 / 5 : ℝ) 1)
    (hC : IsDiffContinuousShock (quarticD (1 / 5) (2 / 5) (3 / 5) (1 / 5)) 1 ulC urC)
    (hulE : ulE ∈ Ioo (0 : ℝ) (1 / 5)) (hurE : urE ∈ Ioo (2 / 5 : ℝ) 1)
    (hE : IsEqualAreaShock (quarticD (1 / 5) (2 / 5) (3 / 5) (1 / 5)) 1 ulE urE) :
    kirchhoffPhi (quarticD (1 / 5) (2 / 5) (3 / 5) (1 / 5)) 1 ulE < -2902 / 100000 ∧
    -2902 / 100000 < kirchhoffPhi (quarticD (1 / 5) (2 / 5) (3 / 5) (1 / 5)) 1 ulC ∧
    ulE < ulC ∧ urE < urC ∧
    quarticD (1 / 5) (2 / 5) (3 / 5) (1 / 5) ulE ≠
      quarticD (1 / 5) (2 / 5) (3 / 5) (1 / 5) urE ∧
    symmetryReaction (quarticD (1 / 5) (2 / 5) (3 / 5) (1 / 5)) 1 (448 / 10000) (-1) ulE ≠
      symmetryReaction (quarticD (1 / 5) (2 / 5) (3 / 5) (1 / 5)) 1 (448 / 10000) (-1) urE ∧
    quarticD (1 / 5) (2 / 5) (3 / 5) (1 / 5) ulC =
      quarticD (1 / 5) (2 / 5) (3 / 5) (1 / 5) urC ∧
    symmetryReaction (quarticD (1 / 5) (2 / 5) (3 / 5) (1 / 5)) 1 (448 / 10000) (-1) ulC =
      symmetryReaction (quarticD (1 / 5) (2 / 5) (3 / 5) (1 / 5)) 1 (448 / 10000) (-1) urC ∧
    ¬ IsEqualAreaShock (quarticD (1 / 5) (2 / 5) (3 / 5) (1 / 5)) 1 ulC urC ∧
    urE - ulE < urC - ulC := by
  let yM : ℝ := -2902 / 100000
  let yC := fig10Phi ulC; let yE := fig10Phi ulE
  obtain ⟨hyC_mem, hulC_eq, hurC_eq⟩ := fig10_pair_branches hulC hurC hC.1
  obtain ⟨hyE_mem, hulE_eq, hurE_eq⟩ := fig10_pair_branches hulE hurE hE.1
  have hyM_mem : yM ∈ Ioo (fig10Phi (2 / 5)) (fig10Phi (1 / 5)) := by
    dsimp only [yM]; rw [fig10Phi, fig10Phi]; norm_num
  have hLM := fig10L_spec ⟨hyM_mem.1.le, hyM_mem.2.le⟩
  have hRM := fig10R_spec ⟨hyM_mem.1.le, hyM_mem.2.le⟩
  have hPhi13 : fig10Phi (13 / 100) < yM := by dsimp only [yM]; rw [fig10Phi]; norm_num
  have hPhi14 : yM < fig10Phi (14 / 100) := by dsimp only [yM]; rw [fig10Phi]; norm_num
  have hPhi49 : yM < fig10Phi (49 / 100) := by dsimp only [yM]; rw [fig10Phi]; norm_num
  have hulM_gt : 13 / 100 < fig10L yM := by
    by_contra hle; push Not at hle
    have h := fig10Phi_mono_Iic.monotoneOn hLM.1.2 (by norm_num) hle; rw [hLM.2] at h; linarith
  have hulM_lt : fig10L yM < 14 / 100 := by
    by_contra hge; push Not at hge
    have h := fig10Phi_mono_Iic.monotoneOn (by norm_num) hLM.1.2 hge; rw [hLM.2] at h; linarith
  have hurM_lt : fig10R yM < 49 / 100 := by
    by_contra hge; push Not at hge
    have h := fig10Phi_mono_Ici.monotoneOn (by norm_num) hRM.1.1 hge; rw [hRM.2] at h; linarith
  have hδM_neg : fig10D (fig10R yM) - fig10D (fig10L yM) < 0 := by
    have h1 := fig10D_strictMonoOn_Ici hRM.1.1 (by norm_num) hurM_lt
    have h2 := fig10D_strictAntiOn_Iic hLM.1.2 (by norm_num) hulM_lt
    have h3 : fig10D (49 / 100) < fig10D (14 / 100) := by rw [fig10D_def, fig10D_def]; norm_num
    exact sub_neg.mpr (h1.trans (h3.trans h2))
  have hδC_zero : fig10D (fig10R yC) - fig10D (fig10L yC) = 0 := by
    rw [hulC_eq, hurC_eq]; linarith [hC.2]
  have hyM_lt_yC : yM < yC := by
    by_contra hge; push Not at hge
    have h := fig10_delta_mono.monotoneOn ⟨hyC_mem.1.le, hyC_mem.2.le⟩
      ⟨hyM_mem.1.le, hyM_mem.2.le⟩ hge
    linarith
  have hint : ∀ (p q : ℝ), IntervalIntegrable (fun u ↦ fig10Phi u - yM) volume p q :=
    fun p q ↦ (continuous_fig10Phi.sub continuous_const).intervalIntegrable p q
  have hEM_neg :
      fig10Psi (fig10R yM) - fig10Psi (fig10L yM) - yM * (fig10R yM - fig10L yM) < 0 := by
    rw [← integral_fig10Phi_sub]
    have hstep1 : ∫ u in fig10L yM..fig10R yM, (fig10Phi u - yM) ≤
        ∫ u in fig10L yM..(49 / 100 : ℝ), (fig10Phi u - yM) := by
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (hint (fig10L yM) (fig10R yM)) (hint (fig10R yM) (49 / 100))
      have hpos : 0 ≤ ∫ u in fig10R yM..(49 / 100 : ℝ), (fig10Phi u - yM) := by
        rw [show (0 : ℝ) = ∫ _u in fig10R yM..(49 / 100 : ℝ), (0 : ℝ) by simp]
        refine intervalIntegral.integral_mono_on hurM_lt.le intervalIntegrable_const (hint _ _)
          fun u hu ↦ ?_
        have hle := fig10Phi_mono_Ici.monotoneOn hRM.1.1 (hRM.1.1.trans hu.1) hu.1
        rw [hRM.2] at hle; linarith
      linarith
    have hstep2 : ∫ u in fig10L yM..(14 / 100 : ℝ), (fig10Phi u - yM) ≤
        (14 / 100 - 13 / 100 : ℝ) * (fig10Phi (14 / 100) - yM) := by
      have h1 : ∫ u in fig10L yM..(14 / 100 : ℝ), (fig10Phi u - yM) ≤
          ∫ _u in fig10L yM..(14 / 100 : ℝ), (fig10Phi (14 / 100) - yM) :=
        intervalIntegral.integral_mono_on hulM_lt.le (hint _ _) intervalIntegrable_const
          fun u hu ↦ by
            have := fig10Phi_mono_Iic.monotoneOn (hu.2.trans (by norm_num)) (by norm_num) hu.2
            linarith
      rw [intervalIntegral.integral_const, smul_eq_mul] at h1; nlinarith
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hint (fig10L yM) (14 / 100)) (hint (14 / 100) (49 / 100))
    have hseg := integral_fig10Phi_sub (14 / 100) (49 / 100) yM
    have hnum : (14 / 100 - 13 / 100 : ℝ) * (fig10Phi (14 / 100) - yM) +
        (fig10Psi (49 / 100) - fig10Psi (14 / 100) - yM * (49 / 100 - 14 / 100)) < 0 := by
      dsimp only [yM]; rw [fig10Phi, fig10Psi, fig10Psi]; norm_num
    calc ∫ u in fig10L yM..fig10R yM, (fig10Phi u - yM)
        ≤ ∫ u in fig10L yM..(49 / 100 : ℝ), (fig10Phi u - yM) := hstep1
      _ = (∫ u in fig10L yM..(14 / 100 : ℝ), (fig10Phi u - yM)) +
          (∫ u in (14 / 100 : ℝ)..(49 / 100 : ℝ), (fig10Phi u - yM)) := hsplit.symm
      _ ≤ (14 / 100 - 13 / 100 : ℝ) * (fig10Phi (14 / 100) - yM) +
          (fig10Psi (49 / 100) - fig10Psi (14 / 100) - yM * (49 / 100 - 14 / 100)) := by
        rw [hseg]; linarith
      _ < 0 := hnum
  have hEE_zero :
      fig10Psi (fig10R yE) - fig10Psi (fig10L yE) - yE * (fig10R yE - fig10L yE) = 0 := by
    rw [← integral_fig10Phi_sub, hulE_eq, hurE_eq]
    have h := hE.2; simp_rw [kirchhoffPhi_fig10_eq] at h; exact h
  have hyE_lt_yM : yE < yM := by
    by_contra hge; push Not at hge
    have h := fig10_ea_anti.antitoneOn ⟨hyM_mem.1.le, hyM_mem.2.le⟩
      ⟨hyE_mem.1.le, hyE_mem.2.le⟩ hge
    linarith
  have hyE_lt_yC : yE < yC := hyE_lt_yM.trans hyM_lt_yC
  have hul_lt : ulE < ulC := by
    rw [← hulE_eq, ← hulC_eq]
    exact fig10L_mono ⟨hyE_mem.1.le, hyE_mem.2.le⟩ ⟨hyC_mem.1.le, hyC_mem.2.le⟩ hyE_lt_yC
  have hur_lt : urE < urC := by
    rw [← hurE_eq, ← hurC_eq]
    exact fig10R_mono ⟨hyE_mem.1.le, hyE_mem.2.le⟩ ⟨hyC_mem.1.le, hyC_mem.2.le⟩ hyE_lt_yC
  have hDE_ne : fig10D ulE ≠ fig10D urE := by
    have h := fig10_delta_mono ⟨hyE_mem.1.le, hyE_mem.2.le⟩ ⟨hyC_mem.1.le, hyC_mem.2.le⟩ hyE_lt_yC
    dsimp only at h; rw [hulE_eq, hurE_eq, hδC_zero] at h; linarith
  have hRE_ne : symmetryReaction fig10D 1 (448 / 10000) (-1) ulE ≠
      symmetryReaction fig10D 1 (448 / 10000) (-1) urE := by
    intro hreq; rw [symmetryReaction_def, symmetryReaction_def, hE.1] at hreq
    have hPhi_ne : kirchhoffPhi fig10D 1 urE ≠ 0 := by
      rw [← hE.1, kirchhoffPhi_fig10_eq]; dsimp only [yE, yM] at hyE_lt_yM; linarith
    have hdiv := mul_right_cancel₀ hPhi_ne hreq
    have hdiv' : (448 / 10000 : ℝ) / fig10D ulE = (448 / 10000 : ℝ) / fig10D urE := by linarith
    have hDl_pos : 0 < fig10D ulE := quarticD_pos_of_lt (by norm_num) (by norm_num) hulE.2
    have hDr_pos : 0 < fig10D urE := quarticD_pos_of_gt (by norm_num) (by norm_num) hurE.1
    field_simp at hdiv'; exact hDE_ne (by linarith)
  have hnot_EAC : ¬ IsEqualAreaShock fig10D 1 ulC urC := fun hEAC ↦ by
    have hEC : fig10Psi (fig10R yC) - fig10Psi (fig10L yC) - yC * (fig10R yC - fig10L yC) = 0 := by
      rw [← integral_fig10Phi_sub, hulC_eq, hurC_eq]
      have h := hEAC.2; simp_rw [kirchhoffPhi_fig10_eq] at h; exact h
    have hlt := fig10_ea_anti ⟨hyE_mem.1.le, hyE_mem.2.le⟩ ⟨hyC_mem.1.le, hyC_mem.2.le⟩ hyE_lt_yC
    dsimp only at hlt; linarith
  have hjump : urE - ulE < urC - ulC := by
    rw [← hulE_eq, ← hurE_eq, ← hulC_eq, ← hurC_eq]
    refine jumpLength_strictMax_of_isDiffContinuousShock
      (continuous_quarticD (1 / 5) (2 / 5) (3 / 5) (1 / 5))
      (fun _ hu ↦ quarticD_pos_of_lt (by norm_num) (by norm_num) hu)
      (fun _ hu ↦ quarticD_pos_of_gt (by norm_num) (by norm_num) hu)
      (fig10D_strictAntiOn_Iic.mono fun _ hx ↦ hx.2) (fig10D_strictMonoOn_Ici.mono fun _ hx ↦ hx.1)
      (fun z hz ↦ (fig10L_spec (by
        rw [kirchhoffPhi_fig10_eq, kirchhoffPhi_fig10_eq] at hz; exact hz)).1.2)
      (fun z hz ↦ (fig10R_spec (by
        rw [kirchhoffPhi_fig10_eq, kirchhoffPhi_fig10_eq] at hz; exact hz)).1.1)
      (fun z hz ↦ by
        rw [kirchhoffPhi_fig10_eq]; rw [kirchhoffPhi_fig10_eq, kirchhoffPhi_fig10_eq] at hz
        exact (fig10L_spec hz).2)
      (fun z hz ↦ by
        rw [kirchhoffPhi_fig10_eq]; rw [kirchhoffPhi_fig10_eq, kirchhoffPhi_fig10_eq] at hz
        exact (fig10R_spec hz).2)
      (by rw [kirchhoffPhi_fig10_eq, kirchhoffPhi_fig10_eq]; exact hyC_mem)
      (by rw [hulC_eq, hurC_eq]; exact hC.2)
      (by rw [kirchhoffPhi_fig10_eq, kirchhoffPhi_fig10_eq]; exact hyE_mem)
      hyE_lt_yC.ne
  exact ⟨by rw [kirchhoffPhi_fig10_eq]; exact hyE_lt_yM,
    by rw [kirchhoffPhi_fig10_eq]; exact hyM_lt_yC, hul_lt, hur_lt, hDE_ne, hRE_ne, hC.2,
    symmetryReaction_eq_of_isDiffContinuousShock hC, hnot_EAC, hjump⟩

end Papers.arxiv_2309_00204
