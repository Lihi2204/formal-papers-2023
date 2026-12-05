module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meghna Sharma, Naveen Kumar Jain, Sushil
   Kumar, "Constrained Radius Estimates Of Certain Analytic Functions", arXiv:2305.16210,
   https://arxiv.org/abs/2305.16210. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_16210.Defs
public import Papers.arxiv_2305_16210.KernelBounds

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Starlike Radius Estimates for $\mathcal{K}^1_b$

Theorem 1 of `arXiv:2305.16210` (`2022-RadiusEstimates-Meghna.tex`,
`L198-510`, `\label{K3-S-P}`–`\label{K3-S-SG}`): radius polynomials `thm1Poly*`, smallest
unit-interval roots `thm1Radius*`, universal lower bounds `thm1Radius*_le_starlikeRadius`,
corrected extremal witnesses `k1SharpRight` / `k1SharpZero` (see `README.md#formalization-notes` for
`\label{function-k3}` and `\label{K3-SL-sharp}`), all ten `b = 0` exact sharpnesses, and the
four real-`b` (`|b| ≤ 1`) right-boundary sharpnesses (`L`, `sin`, `Ne`, `SG`).
-/

public section

namespace Papers.arxiv_2305_16210

open Complex Filter Metric PaperLib.Complex Set Topology

/-! ### Shared disc-bound, polynomial-root, and algebraic reduction helpers -/

section SharedHelpers

/-- Radial disc radius for `InClassK1` at parameter norm `n = ‖2 * b‖` and modulus `r`. -/
noncomputable def thm1R (n r : ℝ) : ℝ :=
  (n * r + 6 * r ^ 2 + 4 * n * r ^ 3 + 6 * r ^ 4 + n * r ^ 5) /
    ((1 + n * r + r ^ 2) * (1 - r ^ 4))
@[simp, grind =] theorem thm1R_apply (n r : ℝ) : thm1R n r =
    (n * r + 6 * r ^ 2 + 4 * n * r ^ 3 + 6 * r ^ 4 + n * r ^ 5) /
      ((1 + n * r + r ^ 2) * (1 - r ^ 4)) := by rfl

private lemma cont_of_eq {f g : ℝ → ℝ} (h : ∀ r, f r = g r) (hg : Continuous g) : Continuous f :=
  (funext h).symm ▸ hg

private lemma smallestRoot_neg_one_add_sq_mul (P : ℝ → ℝ) :
    smallestRootInUnitInterval (fun r ↦ -(1 + r ^ 2) * P r) = smallestRootInUnitInterval P := by
  simp only [smallestRootInUnitInterval_def]; congr 1; ext r
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦
    mul_eq_zero_iff_left fun h ↦ by nlinarith

private lemma thm1_den_pos {n s : ℝ} (hn : 0 ≤ n) (hs0 : 0 ≤ s) (hs1 : s < 1) :
    0 < (1 + n * s + s ^ 2) * (1 - s ^ 4) :=
  mul_pos (by positivity) (sub_pos.mpr (pow_lt_one₀ hs0 hs1 (by norm_num)))

private lemma inClassK1_norm (b : ℂ) : ∀ f ∈ {f | InClassK1 b f}, IsNormalizedAnalytic f :=
  fun _ hf ↦ hf.isNormalizedAnalytic
private lemma inClassK1_dne {b : ℂ} {r₀ : ℝ} (hr1 : r₀ ≤ 1) :
    ∀ f ∈ {f | InClassK1 b f}, ∀ z ∈ ball (0 : ℂ) r₀, dslope f 0 z ≠ 0 :=
  fun _ hf _ hz ↦ hf.dslope_ne_zero (ball_subset_ball hr1 hz)
private lemma inClassK1_disc {b : ℂ} {r₀ : ℝ} (hr1 : r₀ ≤ 1) :
    ∀ f ∈ {f | InClassK1 b f}, ∀ z ∈ ball (0 : ℂ) r₀,
      ‖logDerivNormalized f z - (((1 + ‖z‖ ^ 4) / (1 - ‖z‖ ^ 4) : ℝ) : ℂ)‖ ≤
        thm1R ‖2 * b‖ ‖z‖ :=
  fun _ hf _ hz ↦ hf.norm_logDerivNormalized_sub_le (ball_subset_ball hr1 hz)

private abbrev RootOK (P : ℝ → ℝ) : Prop :=
  smallestRootInUnitInterval P ∈ Ioo (0 : ℝ) 1 ∧
    P (smallestRootInUnitInterval P) = 0 ∧ smallestRootInUnitInterval P < 1 / 2

private lemma root_pos_neg {P : ℝ → ℝ} (hcont : Continuous P)
    (h : 0 < P 0 ∧ P (1 / 2) < 0 ∧ P 1 < 0) : RootOK P := by
  have hz := smallestRootInUnitInterval_eq_zero_of_pos_neg hcont.continuousOn h.1 h.2.2
  have hle := smallestRootInUnitInterval_le_of_nonpos hcont.continuousOn h.1 (by norm_num) h.2.1.le
  exact ⟨smallestRootInUnitInterval_mem_of_pos_neg hcont.continuousOn h.1 h.2.2, hz,
    lt_of_le_of_ne hle fun heq ↦ by rw [heq] at hz; linarith⟩

private lemma root_neg_pos {P : ℝ → ℝ} (hcont : Continuous P)
    (h : P 0 < 0 ∧ 0 < P (1 / 2) ∧ 0 < P 1) : RootOK P := by
  have hz := smallestRootInUnitInterval_eq_zero hcont.continuousOn h.1 h.2.2
  have hle := smallestRootInUnitInterval_le_of_nonneg hcont.continuousOn h.1 (by norm_num) h.2.1.le
  exact ⟨smallestRootInUnitInterval_mem hcont.continuousOn h.1 h.2.2, hz,
    lt_of_le_of_ne hle fun heq ↦ by rw [heq] at hz; linarith⟩

private lemma thm1_bound_of_poly {P B : ℝ → ℝ} {r₀ : ℝ} (hdef : r₀ = smallestRootInUnitInterval P)
    (hr1 : r₀ ≤ 1) {n : ℝ} (c : ℝ) (hn : 0 ≤ n) (hc : 0 < c) (A : ℝ → ℝ) (hA0 : 0 < A 0)
    (hcontA : Continuous A) (hAB : ∀ s, 0 ≤ s → s < 1 → 1 - s ^ 4 ≠ 0 → A s / (1 - s ^ 4) = B s)
    (hid : ∀ s, P s = c * (A s * (1 + n * s + s ^ 2) -
      (n * s + 6 * s ^ 2 + 4 * n * s ^ 3 + 6 * s ^ 4 + n * s ^ 5))) :
    ∀ s ∈ Ico (0 : ℝ) r₀, thm1R n s < B s := fun s hs ↦ by
  subst hdef
  have hs1 : s < 1 := hs.2.trans_le hr1
  have hP := smallestRootInUnitInterval_pos_of_lt (cont_of_eq hid (by fun_prop)).continuousOn
    (by rw [hid 0]; ring_nf; nlinarith) hs.1 hs.2
  have hden := thm1_den_pos hn hs.1 hs1
  have h1s4 : 1 - s ^ 4 ≠ 0 := (sub_pos.mpr (pow_lt_one₀ hs.1 hs1 (by norm_num))).ne'
  have hmul : 0 < P s / c := div_pos hP hc
  rw [thm1R_apply, div_lt_iff₀ hden, ← hAB s hs.1 hs1 h1s4, ← sub_pos]
  rw [hid s, mul_div_cancel_left₀ _ hc.ne'] at hmul
  have hfac : A s / (1 - s ^ 4) * ((1 + n * s + s ^ 2) * (1 - s ^ 4)) =
      A s * (1 + n * s + s ^ 2) := by field_simp [h1s4]
  linarith

private abbrev DiscBridge (φ : ℂ → ℂ) (B : ℝ → ℝ) : Prop :=
  ∀ {M : Set (ℂ → ℂ)} {r₀ : ℝ} {R : ℝ → ℝ}, 0 < r₀ → r₀ ≤ 1 / 2 →
    (∀ f ∈ M, IsNormalizedAnalytic f) →
    (∀ f ∈ M, ∀ z ∈ ball (0 : ℂ) r₀, dslope f 0 z ≠ 0) →
    (∀ f ∈ M, ∀ z ∈ ball (0 : ℂ) r₀,
      ‖logDerivNormalized f z - (((1 + ‖z‖ ^ 4) / (1 - ‖z‖ ^ 4) : ℝ) : ℂ)‖ ≤ R ‖z‖) →
    (∀ s ∈ Ico (0 : ℝ) r₀, R s < B s) → r₀ ≤ starlikeRadius φ M

private lemma thm1_lower_cs {φ : ℂ → ℂ} {B : ℝ → ℝ} (bridge : DiscBridge φ B)
    {b : ℂ} {P Q : ℝ → ℝ} {r₀ : ℝ} (hdef : r₀ = smallestRootInUnitInterval P)
    (hr : r₀ ∈ Ioo (0 : ℝ) 1 ∧ Q r₀ = 0 ∧ r₀ < 1 / 2)
    (L c : ℝ) (hc : 0 < c) (hL : L < 1) (hB : ∀ s, (1 + s ^ 4) / (1 - s ^ 4) - L = B s)
    (hid : ∀ s, P s = c * (((1 + s ^ 4) - L * (1 - s ^ 4)) * (1 + ‖2 * b‖ * s + s ^ 2) -
      (‖2 * b‖ * s + 6 * s ^ 2 + 4 * ‖2 * b‖ * s ^ 3 + 6 * s ^ 4 + ‖2 * b‖ * s ^ 5))) :
    r₀ ≤ starlikeRadius φ {f | InClassK1 b f} :=
  let hr1 : r₀ ≤ 1 := hr.2.2.le.trans (by norm_num)
  bridge hr.1.1 hr.2.2.le (inClassK1_norm b) (inClassK1_dne hr1) (inClassK1_disc hr1)
    (thm1_bound_of_poly hdef hr1 c (norm_nonneg _) hc _ (by linarith) (by fun_prop)
      (fun s _ _ h1 ↦ by rw [← hB s]; field_simp [h1]) hid)

private lemma thm1_lower_sc {φ : ℂ → ℂ} {B : ℝ → ℝ} (bridge : DiscBridge φ B)
    {b : ℂ} {P Q : ℝ → ℝ} {r₀ : ℝ} (hdef : r₀ = smallestRootInUnitInterval P)
    (hr : r₀ ∈ Ioo (0 : ℝ) 1 ∧ Q r₀ = 0 ∧ r₀ < 1 / 2)
    (R c : ℝ) (hc : 0 < c) (hR : 1 < R) (hB : ∀ s, R - (1 + s ^ 4) / (1 - s ^ 4) = B s)
    (hid : ∀ s, P s = c * ((R * (1 - s ^ 4) - (1 + s ^ 4)) * (1 + ‖2 * b‖ * s + s ^ 2) -
      (‖2 * b‖ * s + 6 * s ^ 2 + 4 * ‖2 * b‖ * s ^ 3 + 6 * s ^ 4 + ‖2 * b‖ * s ^ 5))) :
    r₀ ≤ starlikeRadius φ {f | InClassK1 b f} :=
  let hr1 : r₀ ≤ 1 := hr.2.2.le.trans (by norm_num)
  bridge hr.1.1 hr.2.2.le (inClassK1_norm b) (inClassK1_dne hr1) (inClassK1_disc hr1)
    (thm1_bound_of_poly hdef hr1 c (norm_nonneg _) hc _ (by linarith) (by fun_prop)
      (fun s _ _ h1 ↦ by rw [← hB s]; field_simp [h1]) hid)

end SharedHelpers

/-! ### Theorem 1 polynomials and smallest-root radii -/

section PolynomialsAndRadii

/-- Radius polynomial for `parabolicKernel`. -/
def thm1PolyParabolic (n r : ℝ) : ℝ :=
  1 - n * r - 11 * r ^ 2 - 8 * n * r ^ 3 - 9 * r ^ 4 + n * r ^ 5 + 3 * r ^ 6
@[simp, grind =] theorem thm1PolyParabolic_apply (n r : ℝ) : thm1PolyParabolic n r =
    1 - n * r - 11 * r ^ 2 - 8 * n * r ^ 3 - 9 * r ^ 4 + n * r ^ 5 + 3 * r ^ 6 := by rfl
/-- Smallest positive root radius in `(0, 1)` for `thm1PolyParabolic n`. -/
noncomputable def thm1RadiusParabolic (n : ℝ) : ℝ :=
  smallestRootInUnitInterval (thm1PolyParabolic n)
theorem thm1RadiusParabolic_def (n : ℝ) :
    thm1RadiusParabolic n = smallestRootInUnitInterval (thm1PolyParabolic n) := by rfl
private lemma thm1RadiusParabolic_root {n : ℝ} (hn : 0 ≤ n) : RootOK (thm1PolyParabolic n) :=
  root_pos_neg (cont_of_eq (thm1PolyParabolic_apply n) (by fun_prop))
    (by dsimp only [thm1PolyParabolic]; ring_nf; exact ⟨by norm_num, by linarith, by linarith⟩)
theorem thm1RadiusParabolic_mem {n : ℝ} (hn : 0 ≤ n) : thm1RadiusParabolic n ∈ Ioo (0 : ℝ) 1 :=
  (thm1RadiusParabolic_root hn).1
theorem thm1RadiusParabolic_eq_zero {n : ℝ} (hn : 0 ≤ n) :
    thm1PolyParabolic n (thm1RadiusParabolic n) = 0 := (thm1RadiusParabolic_root hn).2.1
theorem thm1RadiusParabolic_lt_half {n : ℝ} (hn : 0 ≤ n) : thm1RadiusParabolic n < 1 / 2 :=
  (thm1RadiusParabolic_root hn).2.2

/-- Radius polynomial for `starlikeOrderKernel α`. -/
def thm1PolyStarlikeOrder (α n r : ℝ) : ℝ :=
  1 - α - α * n * r - (5 + α) * r ^ 2 - 4 * n * r ^ 3 - (5 - α) * r ^ 4 +
    α * n * r ^ 5 + (1 + α) * r ^ 6
@[simp, grind =] theorem thm1PolyStarlikeOrder_apply (α n r : ℝ) : thm1PolyStarlikeOrder α n r =
    1 - α - α * n * r - (5 + α) * r ^ 2 - 4 * n * r ^ 3 - (5 - α) * r ^ 4 +
      α * n * r ^ 5 + (1 + α) * r ^ 6 := by rfl
/-- Smallest positive root radius in `(0, 1)` for `thm1PolyStarlikeOrder α n`. -/
noncomputable def thm1RadiusStarlikeOrder (α n : ℝ) : ℝ :=
  smallestRootInUnitInterval (thm1PolyStarlikeOrder α n)
theorem thm1RadiusStarlikeOrder_def (α n : ℝ) :
    thm1RadiusStarlikeOrder α n = smallestRootInUnitInterval (thm1PolyStarlikeOrder α n) := by rfl
private lemma thm1RadiusStarlikeOrder_pair {α n : ℝ} (hα : α < 1) (hn : 0 ≤ n) :
    thm1RadiusStarlikeOrder α n ∈ Ioo (0 : ℝ) 1 ∧
      thm1PolyStarlikeOrder α n (thm1RadiusStarlikeOrder α n) = 0 :=
  have hc := (cont_of_eq (thm1PolyStarlikeOrder_apply α n) (by fun_prop)).continuousOn
  have h0 : 0 < thm1PolyStarlikeOrder α n 0 := by dsimp [thm1PolyStarlikeOrder]; ring_nf; linarith
  have h1 : thm1PolyStarlikeOrder α n 1 < 0 := by dsimp [thm1PolyStarlikeOrder]; ring_nf; linarith
  ⟨smallestRootInUnitInterval_mem_of_pos_neg hc h0 h1,
    smallestRootInUnitInterval_eq_zero_of_pos_neg hc h0 h1⟩
theorem thm1RadiusStarlikeOrder_mem {α n : ℝ} (hα : α < 1) (hn : 0 ≤ n) :
    thm1RadiusStarlikeOrder α n ∈ Ioo (0 : ℝ) 1 := (thm1RadiusStarlikeOrder_pair hα hn).1
theorem thm1RadiusStarlikeOrder_eq_zero {α n : ℝ} (hα : α < 1) (hn : 0 ≤ n) :
    thm1PolyStarlikeOrder α n (thm1RadiusStarlikeOrder α n) = 0 :=
  (thm1RadiusStarlikeOrder_pair hα hn).2
theorem thm1RadiusStarlikeOrder_lt_half {α n : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hn : 0 ≤ n) :
    thm1RadiusStarlikeOrder α n < 1 / 2 :=
  (root_pos_neg (cont_of_eq (thm1PolyStarlikeOrder_apply α n) (by fun_prop))
    (by dsimp only [thm1PolyStarlikeOrder]; ring_nf
        exact ⟨by linarith, by nlinarith, by linarith⟩)).2.2

/-- Radius polynomial for `lemniscateKernel`. -/
noncomputable def thm1PolyLemniscate (n r : ℝ) : ℝ :=
  1 - Real.sqrt 2 + (2 * n - Real.sqrt 2 * n) * r + 6 * r ^ 2 +
    (2 * n + Real.sqrt 2 * n) * r ^ 3 + (1 + Real.sqrt 2) * r ^ 4
@[simp, grind =] theorem thm1PolyLemniscate_apply (n r : ℝ) : thm1PolyLemniscate n r =
    1 - Real.sqrt 2 + (2 * n - Real.sqrt 2 * n) * r + 6 * r ^ 2 +
      (2 * n + Real.sqrt 2 * n) * r ^ 3 + (1 + Real.sqrt 2) * r ^ 4 := by rfl
/-- Smallest positive root radius in `(0, 1)` for `thm1PolyLemniscate n`. -/
noncomputable def thm1RadiusLemniscate (n : ℝ) : ℝ :=
  smallestRootInUnitInterval (thm1PolyLemniscate n)
theorem thm1RadiusLemniscate_def (n : ℝ) :
    thm1RadiusLemniscate n = smallestRootInUnitInterval (thm1PolyLemniscate n) := by rfl
private lemma thm1RadiusLemniscate_root {n : ℝ} (hn : 0 ≤ n) : RootOK (thm1PolyLemniscate n) :=
  root_neg_pos (cont_of_eq (thm1PolyLemniscate_apply n) (by fun_prop)) (by
    dsimp only [thm1PolyLemniscate]; ring_nf; have hs := Real.sqrt_two_lt_three_halves
    exact ⟨by linarith [Real.one_lt_sqrt_two], by nlinarith, by linarith [Real.one_lt_sqrt_two]⟩)
theorem thm1RadiusLemniscate_mem {n : ℝ} (hn : 0 ≤ n) : thm1RadiusLemniscate n ∈ Ioo (0 : ℝ) 1 :=
  (thm1RadiusLemniscate_root hn).1
theorem thm1RadiusLemniscate_eq_zero {n : ℝ} (hn : 0 ≤ n) :
    thm1PolyLemniscate n (thm1RadiusLemniscate n) = 0 := (thm1RadiusLemniscate_root hn).2.1
theorem thm1RadiusLemniscate_lt_half {n : ℝ} (hn : 0 ≤ n) : thm1RadiusLemniscate n < 1 / 2 :=
  (thm1RadiusLemniscate_root hn).2.2

/-- Radius polynomial for `exponentialKernel`. -/
noncomputable def thm1PolyExponential (n r : ℝ) : ℝ :=
  1 - Real.exp 1 + n * r + (1 + 5 * Real.exp 1) * r ^ 2 + 4 * Real.exp 1 * n * r ^ 3 -
    (1 - 5 * Real.exp 1) * r ^ 4 - n * r ^ 5 - (1 + Real.exp 1) * r ^ 6
@[simp, grind =] theorem thm1PolyExponential_apply (n r : ℝ) : thm1PolyExponential n r =
    1 - Real.exp 1 + n * r + (1 + 5 * Real.exp 1) * r ^ 2 + 4 * Real.exp 1 * n * r ^ 3 -
      (1 - 5 * Real.exp 1) * r ^ 4 - n * r ^ 5 - (1 + Real.exp 1) * r ^ 6 := by rfl
/-- Smallest positive root radius in `(0, 1)` for `thm1PolyExponential n`. -/
noncomputable def thm1RadiusExponential (n : ℝ) : ℝ :=
  smallestRootInUnitInterval (thm1PolyExponential n)
theorem thm1RadiusExponential_def (n : ℝ) :
    thm1RadiusExponential n = smallestRootInUnitInterval (thm1PolyExponential n) := by rfl
private lemma thm1RadiusExponential_root {n : ℝ} (hn : 0 ≤ n) : RootOK (thm1PolyExponential n) :=
  root_neg_pos (cont_of_eq (thm1PolyExponential_apply n) (by fun_prop))
    (by have he := Real.one_lt_exp_iff.mpr one_pos; dsimp only [thm1PolyExponential]; ring_nf
        exact ⟨by linarith, by nlinarith, by nlinarith⟩)
theorem thm1RadiusExponential_mem {n : ℝ} (hn : 0 ≤ n) :
    thm1RadiusExponential n ∈ Ioo (0 : ℝ) 1 := (thm1RadiusExponential_root hn).1
theorem thm1RadiusExponential_eq_zero {n : ℝ} (hn : 0 ≤ n) :
    thm1PolyExponential n (thm1RadiusExponential n) = 0 := (thm1RadiusExponential_root hn).2.1
theorem thm1RadiusExponential_lt_half {n : ℝ} (hn : 0 ≤ n) : thm1RadiusExponential n < 1 / 2 :=
  (thm1RadiusExponential_root hn).2.2

/-- Radius polynomial for `cardioidKernel`. -/
def thm1PolyCardioid (n r : ℝ) : ℝ :=
  2 - n * r - 16 * r ^ 2 - 12 * n * r ^ 3 - 14 * r ^ 4 + n * r ^ 5 + 4 * r ^ 6
@[simp, grind =] theorem thm1PolyCardioid_apply (n r : ℝ) : thm1PolyCardioid n r =
    2 - n * r - 16 * r ^ 2 - 12 * n * r ^ 3 - 14 * r ^ 4 + n * r ^ 5 + 4 * r ^ 6 := by rfl
/-- Smallest positive root radius in `(0, 1)` for `thm1PolyCardioid n`. -/
noncomputable def thm1RadiusCardioid (n : ℝ) : ℝ := smallestRootInUnitInterval (thm1PolyCardioid n)
theorem thm1RadiusCardioid_def (n : ℝ) :
    thm1RadiusCardioid n = smallestRootInUnitInterval (thm1PolyCardioid n) := by rfl
private lemma thm1RadiusCardioid_root {n : ℝ} (hn : 0 ≤ n) : RootOK (thm1PolyCardioid n) :=
  root_pos_neg (cont_of_eq (thm1PolyCardioid_apply n) (by fun_prop))
    (by dsimp only [thm1PolyCardioid]; ring_nf; exact ⟨by norm_num, by linarith, by linarith⟩)
theorem thm1RadiusCardioid_mem {n : ℝ} (hn : 0 ≤ n) : thm1RadiusCardioid n ∈ Ioo (0 : ℝ) 1 :=
  (thm1RadiusCardioid_root hn).1
theorem thm1RadiusCardioid_eq_zero {n : ℝ} (hn : 0 ≤ n) :
    thm1PolyCardioid n (thm1RadiusCardioid n) = 0 := (thm1RadiusCardioid_root hn).2.1
theorem thm1RadiusCardioid_lt_half {n : ℝ} (hn : 0 ≤ n) : thm1RadiusCardioid n < 1 / 2 :=
  (thm1RadiusCardioid_root hn).2.2

/-- Radius polynomial for `sineKernel`. -/
noncomputable def thm1PolySine (n r : ℝ) : ℝ :=
  Real.sin 1 - (n - n * Real.sin 1) * r - (6 - Real.sin 1) * r ^ 2 - 4 * n * r ^ 3 -
    (8 + Real.sin 1) * r ^ 4 - (3 * n + n * Real.sin 1) * r ^ 5 - (2 + Real.sin 1) * r ^ 6
@[simp, grind =] theorem thm1PolySine_apply (n r : ℝ) : thm1PolySine n r =
    Real.sin 1 - (n - n * Real.sin 1) * r - (6 - Real.sin 1) * r ^ 2 - 4 * n * r ^ 3 -
      (8 + Real.sin 1) * r ^ 4 - (3 * n + n * Real.sin 1) * r ^ 5 -
      (2 + Real.sin 1) * r ^ 6 := by rfl
/-- Smallest positive root radius in `(0, 1)` for `thm1PolySine n`. -/
noncomputable def thm1RadiusSine (n : ℝ) : ℝ := smallestRootInUnitInterval (thm1PolySine n)
theorem thm1RadiusSine_def (n : ℝ) :
    thm1RadiusSine n = smallestRootInUnitInterval (thm1PolySine n) := by rfl
private lemma thm1RadiusSine_root {n : ℝ} (hn : 0 ≤ n) : RootOK (thm1PolySine n) :=
  root_pos_neg (cont_of_eq (thm1PolySine_apply n) (by fun_prop)) (by
    dsimp only [thm1PolySine]; ring_nf; have h1 := five_sixths_lt_sin_one
    have h2 := Real.sin_lt one_pos; exact ⟨by linarith, by nlinarith, by linarith⟩)
theorem thm1RadiusSine_mem {n : ℝ} (hn : 0 ≤ n) : thm1RadiusSine n ∈ Ioo (0 : ℝ) 1 :=
  (thm1RadiusSine_root hn).1
theorem thm1RadiusSine_eq_zero {n : ℝ} (hn : 0 ≤ n) :
    thm1PolySine n (thm1RadiusSine n) = 0 := (thm1RadiusSine_root hn).2.1
theorem thm1RadiusSine_lt_half {n : ℝ} (hn : 0 ≤ n) : thm1RadiusSine n < 1 / 2 :=
  (thm1RadiusSine_root hn).2.2

/-- Radius polynomial for `luneKernel`. -/
noncomputable def thm1PolyLune (n r : ℝ) : ℝ :=
  2 - Real.sqrt 2 + (n - Real.sqrt 2 * n) * r - (4 + Real.sqrt 2) * r ^ 2 - 4 * n * r ^ 3 -
    (6 - Real.sqrt 2) * r ^ 4 - (n - Real.sqrt 2 * n) * r ^ 5 + Real.sqrt 2 * r ^ 6
@[simp, grind =] theorem thm1PolyLune_apply (n r : ℝ) : thm1PolyLune n r =
    2 - Real.sqrt 2 + (n - Real.sqrt 2 * n) * r - (4 + Real.sqrt 2) * r ^ 2 - 4 * n * r ^ 3 -
      (6 - Real.sqrt 2) * r ^ 4 - (n - Real.sqrt 2 * n) * r ^ 5 + Real.sqrt 2 * r ^ 6 := by rfl
/-- Smallest positive root radius in `(0, 1)` for `thm1PolyLune n`. -/
noncomputable def thm1RadiusLune (n : ℝ) : ℝ := smallestRootInUnitInterval (thm1PolyLune n)
theorem thm1RadiusLune_def (n : ℝ) :
    thm1RadiusLune n = smallestRootInUnitInterval (thm1PolyLune n) := by rfl
private lemma thm1RadiusLune_root {n : ℝ} (hn : 0 ≤ n) : RootOK (thm1PolyLune n) :=
  root_pos_neg (cont_of_eq (thm1PolyLune_apply n) (by fun_prop)) (by
    dsimp only [thm1PolyLune]; ring_nf; have hs := Real.one_lt_sqrt_two
    exact ⟨by linarith [Real.sqrt_two_lt_three_halves], by nlinarith, by linarith⟩)
theorem thm1RadiusLune_mem {n : ℝ} (hn : 0 ≤ n) : thm1RadiusLune n ∈ Ioo (0 : ℝ) 1 :=
  (thm1RadiusLune_root hn).1
theorem thm1RadiusLune_eq_zero {n : ℝ} (hn : 0 ≤ n) :
    thm1PolyLune n (thm1RadiusLune n) = 0 := (thm1RadiusLune_root hn).2.1
theorem thm1RadiusLune_lt_half {n : ℝ} (hn : 0 ≤ n) : thm1RadiusLune n < 1 / 2 :=
  (thm1RadiusLune_root hn).2.2

/-- Radius polynomial for `rationalStarKernel`. -/
noncomputable def thm1PolyRational (n r : ℝ) : ℝ :=
  3 - 2 * Real.sqrt 2 + (2 * n - 2 * Real.sqrt 2 * n) * r - (3 + 2 * Real.sqrt 2) * r ^ 2 -
    4 * n * r ^ 3 - (7 - 2 * Real.sqrt 2) * r ^ 4 - (2 * n - 2 * Real.sqrt 2 * n) * r ^ 5 -
    (1 - 2 * Real.sqrt 2) * r ^ 6
@[simp, grind =] theorem thm1PolyRational_apply (n r : ℝ) : thm1PolyRational n r =
    3 - 2 * Real.sqrt 2 + (2 * n - 2 * Real.sqrt 2 * n) * r - (3 + 2 * Real.sqrt 2) * r ^ 2 -
      4 * n * r ^ 3 - (7 - 2 * Real.sqrt 2) * r ^ 4 - (2 * n - 2 * Real.sqrt 2 * n) * r ^ 5 -
      (1 - 2 * Real.sqrt 2) * r ^ 6 := by rfl
/-- Smallest positive root radius in `(0, 1)` for `thm1PolyRational n`. -/
noncomputable def thm1RadiusRational (n : ℝ) : ℝ := smallestRootInUnitInterval (thm1PolyRational n)
theorem thm1RadiusRational_def (n : ℝ) :
    thm1RadiusRational n = smallestRootInUnitInterval (thm1PolyRational n) := by rfl
private lemma thm1RadiusRational_root {n : ℝ} (hn : 0 ≤ n) : RootOK (thm1PolyRational n) :=
  root_pos_neg (cont_of_eq (thm1PolyRational_apply n) (by fun_prop)) (by
    dsimp only [thm1PolyRational]; ring_nf; have hs := Real.one_lt_sqrt_two
    exact ⟨by linarith [Real.sqrt_two_lt_three_halves], by nlinarith, by linarith⟩)
theorem thm1RadiusRational_mem {n : ℝ} (hn : 0 ≤ n) : thm1RadiusRational n ∈ Ioo (0 : ℝ) 1 :=
  (thm1RadiusRational_root hn).1
theorem thm1RadiusRational_eq_zero {n : ℝ} (hn : 0 ≤ n) :
    thm1PolyRational n (thm1RadiusRational n) = 0 := (thm1RadiusRational_root hn).2.1
theorem thm1RadiusRational_lt_half {n : ℝ} (hn : 0 ≤ n) : thm1RadiusRational n < 1 / 2 :=
  (thm1RadiusRational_root hn).2.2

/-- Radius polynomial for `nephroidKernel`. -/
def thm1PolyNephroid (n r : ℝ) : ℝ :=
  2 - n * r - 16 * r ^ 2 - 12 * n * r ^ 3 - 26 * r ^ 4 - 11 * n * r ^ 5 - 8 * r ^ 6
@[simp, grind =] theorem thm1PolyNephroid_apply (n r : ℝ) : thm1PolyNephroid n r =
    2 - n * r - 16 * r ^ 2 - 12 * n * r ^ 3 - 26 * r ^ 4 - 11 * n * r ^ 5 - 8 * r ^ 6 := by rfl
/-- Smallest positive root radius in `(0, 1)` for `thm1PolyNephroid n`. -/
noncomputable def thm1RadiusNephroid (n : ℝ) : ℝ := smallestRootInUnitInterval (thm1PolyNephroid n)
theorem thm1RadiusNephroid_def (n : ℝ) :
    thm1RadiusNephroid n = smallestRootInUnitInterval (thm1PolyNephroid n) := by rfl
private lemma thm1RadiusNephroid_root {n : ℝ} (hn : 0 ≤ n) : RootOK (thm1PolyNephroid n) :=
  root_pos_neg (cont_of_eq (thm1PolyNephroid_apply n) (by fun_prop))
    (by dsimp only [thm1PolyNephroid]; ring_nf; exact ⟨by norm_num, by linarith, by linarith⟩)
theorem thm1RadiusNephroid_mem {n : ℝ} (hn : 0 ≤ n) : thm1RadiusNephroid n ∈ Ioo (0 : ℝ) 1 :=
  (thm1RadiusNephroid_root hn).1
theorem thm1RadiusNephroid_eq_zero {n : ℝ} (hn : 0 ≤ n) :
    thm1PolyNephroid n (thm1RadiusNephroid n) = 0 := (thm1RadiusNephroid_root hn).2.1
theorem thm1RadiusNephroid_lt_half {n : ℝ} (hn : 0 ≤ n) : thm1RadiusNephroid n < 1 / 2 :=
  (thm1RadiusNephroid_root hn).2.2

/-- Radius polynomial for `sigmoidKernel`. -/
noncomputable def thm1PolySigmoid (n r : ℝ) : ℝ :=
  1 - Real.exp 1 + 2 * n * r + (7 + 5 * Real.exp 1) * r ^ 2 +
    4 * n * (1 + Real.exp 1) * r ^ 3 + (7 + 9 * Real.exp 1) * r ^ 4 +
    2 * n * (1 + 2 * Real.exp 1) * r ^ 5 + (1 + 3 * Real.exp 1) * r ^ 6
@[simp, grind =] theorem thm1PolySigmoid_apply (n r : ℝ) : thm1PolySigmoid n r =
    1 - Real.exp 1 + 2 * n * r + (7 + 5 * Real.exp 1) * r ^ 2 +
      4 * n * (1 + Real.exp 1) * r ^ 3 + (7 + 9 * Real.exp 1) * r ^ 4 +
      2 * n * (1 + 2 * Real.exp 1) * r ^ 5 + (1 + 3 * Real.exp 1) * r ^ 6 := by rfl
/-- Smallest positive root radius in `(0, 1)` for `thm1PolySigmoid n`. -/
noncomputable def thm1RadiusSigmoid (n : ℝ) : ℝ := smallestRootInUnitInterval (thm1PolySigmoid n)
theorem thm1RadiusSigmoid_def (n : ℝ) :
    thm1RadiusSigmoid n = smallestRootInUnitInterval (thm1PolySigmoid n) := by rfl
private lemma thm1RadiusSigmoid_root {n : ℝ} (hn : 0 ≤ n) : RootOK (thm1PolySigmoid n) :=
  root_neg_pos (cont_of_eq (thm1PolySigmoid_apply n) (by fun_prop))
    (by have he := Real.one_lt_exp_iff.mpr one_pos; dsimp only [thm1PolySigmoid]; ring_nf
        exact ⟨by linarith, by nlinarith, by nlinarith⟩)
theorem thm1RadiusSigmoid_mem {n : ℝ} (hn : 0 ≤ n) : thm1RadiusSigmoid n ∈ Ioo (0 : ℝ) 1 :=
  (thm1RadiusSigmoid_root hn).1
theorem thm1RadiusSigmoid_eq_zero {n : ℝ} (hn : 0 ≤ n) :
    thm1PolySigmoid n (thm1RadiusSigmoid n) = 0 := (thm1RadiusSigmoid_root hn).2.1
theorem thm1RadiusSigmoid_lt_half {n : ℝ} (hn : 0 ≤ n) : thm1RadiusSigmoid n < 1 / 2 :=
  (thm1RadiusSigmoid_root hn).2.2

end PolynomialsAndRadii

/-! ### Universal starlike-radius lower bounds for `InClassK1 b` -/

section LowerBounds

/-- Theorem 1(i): universal `S*_P` lower bound `thm1RadiusParabolic ‖2 * b‖` on `InClassK1 b`. -/
theorem thm1RadiusParabolic_le_starlikeRadius (b : ℂ) :
    thm1RadiusParabolic ‖2 * b‖ ≤ starlikeRadius parabolicKernel {f | InClassK1 b f} :=
  thm1_lower_cs le_starlikeRadius_of_disc_bound_parabolic rfl
    (thm1RadiusParabolic_root (norm_nonneg _)) (1 / 2) 2 two_pos (by norm_num) (fun _ ↦ rfl)
    fun _ ↦ by rw [thm1PolyParabolic_apply]; ring

/-- Theorem 1(ii): universal `S*(α)` lower bound `thm1RadiusStarlikeOrder α ‖2 * b‖`. -/
theorem thm1RadiusStarlikeOrder_le_starlikeRadius {α : ℝ} (hα : α < 1) (b : ℂ) :
    thm1RadiusStarlikeOrder α ‖2 * b‖ ≤
      starlikeRadius (starlikeOrderKernel α) {f | InClassK1 b f} :=
  let hn := norm_nonneg (2 * b); let hm := thm1RadiusStarlikeOrder_mem hα hn
  le_starlikeRadius_of_disc_bound_starlikeOrder hα hm.1 hm.2.le
    (inClassK1_norm b) (inClassK1_dne hm.2.le) (inClassK1_disc hm.2.le)
    (thm1_bound_of_poly rfl hm.2.le 1 hn one_pos (fun s ↦ (1 + s ^ 4) - α * (1 - s ^ 4))
      (by linarith) (by fun_prop) (fun s _ _ h1 ↦ by field_simp [h1])
      fun _ ↦ by rw [thm1PolyStarlikeOrder_apply]; ring)

/-- Theorem 1(iii): universal `S*_L` lower bound `thm1RadiusLemniscate ‖2 * b‖`. -/
theorem thm1RadiusLemniscate_le_starlikeRadius (b : ℂ) :
    thm1RadiusLemniscate ‖2 * b‖ ≤ starlikeRadius lemniscateKernel {f | InClassK1 b f} :=
  thm1_lower_sc le_starlikeRadius_of_disc_bound_lemniscate
    ((thm1RadiusLemniscate_def _).trans (smallestRoot_neg_one_add_sq_mul _).symm)
    (thm1RadiusLemniscate_root (norm_nonneg _)) (Real.sqrt 2) 1 one_pos Real.one_lt_sqrt_two
    (fun _ ↦ rfl) fun _ ↦ by rw [thm1PolyLemniscate_apply]; ring

/-- Theorem 1(iv): universal `S*_e` lower bound `thm1RadiusExponential ‖2 * b‖`. -/
theorem thm1RadiusExponential_le_starlikeRadius (b : ℂ) :
    thm1RadiusExponential ‖2 * b‖ ≤ starlikeRadius exponentialKernel {f | InClassK1 b f} :=
  thm1_lower_cs le_starlikeRadius_of_disc_bound_exponential
    ((thm1RadiusExponential_def _).trans (smallestRootInUnitInterval_neg_eq _).symm)
    (thm1RadiusExponential_root (norm_nonneg _)) (Real.exp (-1)) (Real.exp 1) (Real.exp_pos 1)
    (Real.exp_lt_one_iff.mpr (by norm_num)) (fun _ ↦ rfl) fun _ ↦ by
      rw [thm1PolyExponential_apply, Real.exp_neg]; field_simp [Real.exp_ne_zero 1]; ring

/-- Theorem 1(v): universal `S*_c` lower bound `thm1RadiusCardioid ‖2 * b‖` on `InClassK1 b`. -/
theorem thm1RadiusCardioid_le_starlikeRadius (b : ℂ) :
    thm1RadiusCardioid ‖2 * b‖ ≤ starlikeRadius cardioidKernel {f | InClassK1 b f} :=
  thm1_lower_cs le_starlikeRadius_of_disc_bound_cardioid rfl
    (thm1RadiusCardioid_root (norm_nonneg _)) (1 / 3) 3 (by norm_num) (by norm_num) (fun _ ↦ rfl)
    fun _ ↦ by rw [thm1PolyCardioid_apply]; ring

/-- Theorem 1(vi): universal `S*_{sin}` lower bound `thm1RadiusSine ‖2 * b‖` on `InClassK1 b`. -/
theorem thm1RadiusSine_le_starlikeRadius (b : ℂ) :
    thm1RadiusSine ‖2 * b‖ ≤ starlikeRadius sineKernel {f | InClassK1 b f} :=
  thm1_lower_sc le_starlikeRadius_of_disc_bound_sine rfl (thm1RadiusSine_root (norm_nonneg _))
    (1 + Real.sin 1) 1 one_pos (by linarith [five_sixths_lt_sin_one])
    (fun _ ↦ by ring) fun _ ↦ by rw [thm1PolySine_apply]; ring

/-- Theorem 1(vii): universal `S*_{\leftmoon}` lower bound `thm1RadiusLune ‖2 * b‖`. -/
theorem thm1RadiusLune_le_starlikeRadius (b : ℂ) :
    thm1RadiusLune ‖2 * b‖ ≤ starlikeRadius luneKernel {f | InClassK1 b f} :=
  thm1_lower_cs le_starlikeRadius_of_disc_bound_lune rfl (thm1RadiusLune_root (norm_nonneg _))
    (Real.sqrt 2 - 1) 1 one_pos (by linarith [Real.sqrt_two_lt_three_halves])
    (fun _ ↦ by ring) fun _ ↦ by rw [thm1PolyLune_apply]; ring

/-- Theorem 1(viii): universal `S*_R` lower bound `thm1RadiusRational ‖2 * b‖`. -/
theorem thm1RadiusRational_le_starlikeRadius (b : ℂ) :
    thm1RadiusRational ‖2 * b‖ ≤ starlikeRadius rationalStarKernel {f | InClassK1 b f} :=
  thm1_lower_cs le_starlikeRadius_of_disc_bound_rationalStar rfl
    (thm1RadiusRational_root (norm_nonneg _)) (2 * Real.sqrt 2 - 2) 1 one_pos
    (by linarith [Real.sqrt_two_lt_three_halves]) (fun _ ↦ by ring)
    fun _ ↦ by rw [thm1PolyRational_apply]; ring

/-- Theorem 1(ix): universal `S*_{N_e}` lower bound `thm1RadiusNephroid ‖2 * b‖`. -/
theorem thm1RadiusNephroid_le_starlikeRadius (b : ℂ) :
    thm1RadiusNephroid ‖2 * b‖ ≤ starlikeRadius nephroidKernel {f | InClassK1 b f} :=
  thm1_lower_sc le_starlikeRadius_of_disc_bound_nephroid rfl
    (thm1RadiusNephroid_root (norm_nonneg _)) (5 / 3) 3 (by norm_num) (by norm_num) (fun _ ↦ rfl)
    fun _ ↦ by rw [thm1PolyNephroid_apply]; ring

/-- Theorem 1(x): universal `S*_{SG}` lower bound `thm1RadiusSigmoid ‖2 * b‖`. -/
theorem thm1RadiusSigmoid_le_starlikeRadius (b : ℂ) :
    thm1RadiusSigmoid ‖2 * b‖ ≤ starlikeRadius sigmoidKernel {f | InClassK1 b f} :=
  let he : 1 + Real.exp 1 ≠ 0 := by positivity
  thm1_lower_sc le_starlikeRadius_of_disc_bound_sigmoid
    ((thm1RadiusSigmoid_def _).trans (smallestRootInUnitInterval_neg_eq _).symm)
    (thm1RadiusSigmoid_root (norm_nonneg _)) (2 * Real.exp 1 / (1 + Real.exp 1)) (1 + Real.exp 1)
    (by positivity) ((lt_div_iff₀ (by positivity)).mpr
      (by linarith [Real.one_lt_exp_iff.mpr one_pos]))
    (fun _ ↦ rfl) fun _ ↦ by rw [thm1PolySigmoid_apply]; field_simp [he]; ring

end LowerBounds

/-! ### Extremal witnesses and sharpness theorems -/

section Sharpness

/-- Real-parameter extremal witness `z * (1 + 2 * b * z + z ^ 2) / (1 - z ^ 2) ^ 2`. -/
noncomputable def k1SharpRight (b z : ℂ) : ℂ := z * (1 + 2 * b * z + z ^ 2) / (1 - z ^ 2) ^ 2
@[simp, grind =] theorem k1SharpRight_apply (b z : ℂ) :
    k1SharpRight b z = z * (1 + 2 * b * z + z ^ 2) / (1 - z ^ 2) ^ 2 := by rfl
/-- Centered extremal witness `z * (1 + z ^ 2) / (1 - z ^ 2) ^ 2` for `InClassK1 0`. -/
noncomputable def k1SharpZero (z : ℂ) : ℂ := z * (1 + z ^ 2) / (1 - z ^ 2) ^ 2
@[simp, grind =] theorem k1SharpZero_apply (z : ℂ) :
    k1SharpZero z = z * (1 + z ^ 2) / (1 - z ^ 2) ^ 2 := by rfl
/-- At `b = 0`, `k1SharpRight 0` coincides with `k1SharpZero`. -/
theorem k1SharpRight_zero : k1SharpRight 0 = k1SharpZero := funext fun z ↦ by simp

private lemma k1SharpRight_norm_dslope (c : ℂ) :
    IsNormalizedAnalytic (k1SharpRight c) ∧ taylorCoeffZero (k1SharpRight c) 2 = 2 * c ∧
      EqOn (dslope (k1SharpRight c) 0)
        (fun z ↦ (1 + 2 * c * z + z ^ 2) / (1 - z ^ 2) ^ 2) (ball 0 1) := by
  let q : ℂ → ℂ := fun z ↦ (1 + 2 * c * z + z ^ 2) / (1 - z ^ 2) ^ 2
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hq_diff : DifferentiableOn ℂ q (ball 0 1) :=
    (((differentiableOn_const 1).add ((differentiableOn_const (2 * c)).mul differentiableOn_id)).add
      (differentiableOn_id.pow 2)).div
      (((differentiableOn_const 1).sub (differentiableOn_id.pow 2)).pow 2)
      fun _ hz ↦ pow_ne_zero 2 (one_sub_sq_ne_zero hz)
  have hf_eq : k1SharpRight c = fun z ↦ z * q z := funext fun z ↦ by simp [q, mul_div_assoc']
  have hqd0 := (hq_diff.differentiableAt (isOpen_ball.mem_nhds h0)).hasDerivAt
  have hfA : IsNormalizedAnalytic (k1SharpRight c) := isNormalizedAnalytic_iff.mpr
    ⟨by rw [hf_eq]; exact differentiableOn_id.mul hq_diff, by simp,
      by rw [hf_eq, ((hasDerivAt_id' 0).fun_mul hqd0).deriv]; simp [q]⟩
  have heq_ds : EqOn (dslope (k1SharpRight c) 0) q (ball 0 1) := fun z _ ↦ by
    by_cases hz0 : z = 0
    · subst hz0; rw [hfA.dslope_zero]; simp [q]
    · rw [hfA.dslope_eq_div hz0, hf_eq]; field_simp [hz0]
  have hq_d : deriv q 0 = 2 * c := by
    have hn : HasDerivAt (fun z : ℂ ↦ 1 + 2 * c * z + z ^ 2) (2 * c * 1 + 2 * (0 : ℂ)) 0 :=
      (((hasDerivAt_id' (0 : ℂ)).const_mul (2 * c)).const_add 1).fun_add
        (by simpa using hasDerivAt_pow 2 (0 : ℂ))
    rw [show q = fun z ↦ (1 + 2 * c * z + z ^ 2) / (1 - z ^ 2) ^ 2 from rfl,
      (hn.fun_div (((hasDerivAt_pow 2 (0 : ℂ)).const_sub 1).fun_pow 2) (by norm_num)).deriv]; simp
  exact ⟨hfA, by rw [← deriv_dslope_zero_eq_taylorCoeffZero_two hfA,
    (heq_ds.eventuallyEq_of_mem (isOpen_ball.mem_nhds h0)).deriv_eq, hq_d], heq_ds⟩

/-- Membership `k1SharpRight (b : ℂ) ∈ InClassK1 (b : ℂ)` for real `|b| ≤ 1`. -/
theorem k1SharpRight_mem_inClassK1 {b : ℝ} (hb : |b| ≤ 1) :
    InClassK1 (b : ℂ) (k1SharpRight (b : ℂ)) := by
  obtain ⟨hfA, hc2, _⟩ := k1SharpRight_norm_dslope (b : ℂ)
  have hp := isCaratheodoryOrder_zero_iff_isNormalizedCaratheodory.mp
    (isCaratheodoryOrder_mccartyExtremal (b := (b : ℂ)) zero_lt_one (by simpa using hb))
  refine inClassK1_iff.mpr ⟨hfA, hc2, fun z hz hz0 ↦ ?_⟩
  rw [show k1SharpRight (b : ℂ) z * (1 - z ^ 2) / z = mccartyExtremal 0 (b : ℂ) z by
    rw [k1SharpRight_apply, mccartyExtremal_ofReal_eq]
    push_cast; field_simp [hz0, one_sub_sq_ne_zero hz]; ring]
  exact hp.re_pos hz

/-- Membership `k1SharpZero ∈ InClassK1 0`. -/
theorem k1SharpZero_mem_inClassK1 : InClassK1 0 k1SharpZero := by
  rw [← k1SharpRight_zero]; simpa using k1SharpRight_mem_inClassK1 (b := 0) (by norm_num)

private lemma logDerivNormalized_k1SharpRight_eq {b : ℝ} (hb : |b| ≤ 1) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    logDerivNormalized (k1SharpRight (b : ℂ)) z =
      z * deriv (mccartyExtremal 0 (b : ℂ)) z / mccartyExtremal 0 (b : ℂ) z +
        (1 + z ^ 2) / (1 - z ^ 2) := by
  obtain ⟨_, _, heq_ds⟩ := k1SharpRight_norm_dslope (b : ℂ)
  have heq_p : EqOn (fun w ↦ dslope (k1SharpRight (b : ℂ)) 0 w * (1 - w ^ 2))
      (mccartyExtremal 0 (b : ℂ)) (ball 0 1) := fun w hw ↦ by
    dsimp only; rw [heq_ds hw, mccartyExtremal_ofReal_eq]
    push_cast; field_simp [one_sub_sq_ne_zero hw]; ring
  rw [(k1SharpRight_mem_inClassK1 hb).logDerivNormalized_eq hz,
    (heq_p.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)).deriv_eq, heq_p hz]

/-- Exact right-boundary evaluation of `logDerivNormalized (k1SharpRight (b : ℂ))`. -/
theorem logDerivNormalized_k1SharpRight {b : ℝ} (hb : |b| ≤ 1) {r : ℝ} (hr0 : 0 < r)
    (hr1 : r < 1) :
    logDerivNormalized (k1SharpRight (b : ℂ)) (if 0 ≤ b then (r : ℂ) else -(r : ℂ)) =
      (((1 + r ^ 4) / (1 - r ^ 4) + thm1R (2 * |b|) r : ℝ) : ℂ) := by
  let x : ℝ := if 0 ≤ b then r else -r
  have hx_abs : |x| < 1 := by
    dsimp [x]; split_ifs <;> [skip; rw [abs_neg]] <;> exact abs_lt.mpr ⟨by linarith, hr1⟩
  have hz : (x : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; exact hx_abs
  have hbx : b * x = |b| * r := by
    dsimp [x]; split_ifs with h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg (lt_of_not_ge h)]; ring
  have hx2 : x ^ 2 = r ^ 2 := by dsimp [x]; split_ifs <;> ring
  have hden1r : 1 - r ^ 2 ≠ 0 := by nlinarith
  have hden2 : 1 - r ^ 4 ≠ 0 := (sub_pos.mpr (pow_lt_one₀ hr0.le hr1 (by norm_num))).ne'
  have hden3 : 1 + 2 * |b| * r + r ^ 2 ≠ 0 := by positivity
  have hmcc := mul_deriv_div_mccartyExtremal_ofReal_eq (α := 0) le_rfl zero_lt_one hb hx_abs
  rw [show (1 - 2 * (0 : ℝ)) * x ^ 2 + 2 * (1 - 0) * b * x + 1 = 1 + 2 * |b| * r + r ^ 2 by
    linarith [hx2, hbx]] at hmcc
  rw [show (if 0 ≤ b then (r : ℂ) else -(r : ℂ)) = (x : ℂ) by dsimp [x]; split_ifs <;> simp,
    logDerivNormalized_k1SharpRight_eq hb hz, hmcc,
    show (1 + (x : ℂ) ^ 2) / (1 - (x : ℂ) ^ 2) = (((1 + x ^ 2) / (1 - x ^ 2) : ℝ) : ℂ) by
      push_cast; rfl, ← ofReal_add]
  congr 1; rw [show 2 * (1 - (0 : ℝ)) * x / (1 - x ^ 2) * (b * x ^ 2 + 2 * x + b) /
      (1 + 2 * |b| * r + r ^ 2) = 2 * (b * x * x ^ 2 + 2 * x ^ 2 + b * x) /
        ((1 - x ^ 2) * (1 + 2 * |b| * r + r ^ 2)) by field_simp [hx2.symm ▸ hden1r, hden3]; ring,
    hbx, hx2, thm1R_apply]; field_simp [hden1r, hden2, hden3]; ring

/-- Left-boundary evaluation of `logDerivNormalized (k1SharpRight 0)` at `-I * r`. -/
theorem logDerivNormalized_k1SharpRight_zero_neg_I_mul {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    logDerivNormalized (k1SharpRight 0) (-I * (r : ℂ)) =
      (((1 - 6 * r ^ 2 + r ^ 4) / (1 - r ^ 4) : ℝ) : ℂ) := by
  let z : ℂ := -I * (r : ℂ)
  have hz : z ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff]; simpa [z, abs_of_nonneg hr0.le] using hr1
  have hlog := logDerivNormalized_k1SharpRight_eq (b := 0) (by norm_num) hz
  simp only [ofReal_zero] at hlog
  have hp_eq : EqOn (mccartyExtremal 0 0) (fun w : ℂ ↦ (1 + w ^ 2) / (1 - w ^ 2)) (ball 0 1) :=
    fun w _ ↦ by simp
  have h1z2 : 1 - z ^ 2 ≠ 0 := one_sub_sq_ne_zero hz
  have hp_d : deriv (mccartyExtremal 0 0) z = 4 * z / (1 - z ^ 2) ^ 2 := by
    rw [(hp_eq.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)).deriv_eq,
      (((by simpa using (hasDerivAt_pow 2 z).const_add 1) : HasDerivAt _ (2 * z) z).fun_div
        ((by simpa using (hasDerivAt_pow 2 z).const_sub 1) : HasDerivAt _ (-(2 * z)) z) h1z2).deriv]
    field_simp [h1z2]; ring
  rw [hlog, hp_d, hp_eq hz,
    show z * (4 * z / (1 - z ^ 2) ^ 2) / ((1 + z ^ 2) / (1 - z ^ 2)) =
      4 * z ^ 2 / ((1 - z ^ 2) * (1 + z ^ 2)) by field_simp [h1z2],
    show z ^ 2 = -((r : ℂ) ^ 2) by dsimp [z]; rw [mul_pow, neg_sq, I_sq]; ring]
  push_cast
  rw [sub_neg_eq_add, ← sub_eq_add_neg,
    show (1 : ℂ) - (r : ℂ) ^ 4 = (1 - (r : ℂ) ^ 2) * (1 + (r : ℂ) ^ 2) by ring]
  field_simp [(by exact_mod_cast (by nlinarith : 1 - r ^ 2 ≠ 0) : (1 : ℂ) - (r : ℂ) ^ 2 ≠ 0),
    (by exact_mod_cast (by positivity : 1 + r ^ 2 ≠ 0) : (1 : ℂ) + (r : ℂ) ^ 2 ≠ 0)]; ring

private lemma RootOK.pair {P : ℝ → ℝ} (h : RootOK P) :
    smallestRootInUnitInterval P ∈ Ioo (0 : ℝ) 1 ∧ P (smallestRootInUnitInterval P) = 0 :=
  ⟨h.1, h.2.1⟩

private lemma starlikeRadius_right_root {φ : ℂ → ℂ} (hφ_diff : DifferentiableOn ℂ φ (ball 0 1))
    (hφ_inj : InjOn φ (ball 0 1)) (hφ0 : φ 0 = 1) {b : ℝ} (hb : |b| ≤ 1) {r₀ R : ℝ}
    {P : ℝ → ℝ} (hr : r₀ ∈ Ioo (0 : ℝ) 1 ∧ P r₀ = 0 ∧ r₀ < 1 / 2) (c : ℝ) (hc : c ≠ 0)
    (hlow : r₀ ≤ starlikeRadius φ {f | InClassK1 (b : ℂ) f}) (hnot : (R : ℂ) ∉ φ '' ball 0 1)
    (k : ℝ) (hid : c * ((R * (1 - r₀ ^ 4) - (1 + r₀ ^ 4)) * (1 + ‖2 * (b : ℂ)‖ * r₀ + r₀ ^ 2) -
      (‖2 * (b : ℂ)‖ * r₀ + 6 * r₀ ^ 2 + 4 * ‖2 * (b : ℂ)‖ * r₀ ^ 3 + 6 * r₀ ^ 4 +
        ‖2 * (b : ℂ)‖ * r₀ ^ 5)) = k * P r₀) :
    starlikeRadius φ {f | InClassK1 (b : ℂ) f} = r₀ := by
  have hzn : ‖if 0 ≤ b then (r₀ : ℂ) else -(r₀ : ℂ)‖ = r₀ := by split_ifs <;> simp [hr.1.1.le]
  have hlog := logDerivNormalized_k1SharpRight hb hr.1.1 hr.1.2
  rw [show 2 * |b| = ‖2 * (b : ℂ)‖ by simp [Real.norm_eq_abs]] at hlog
  refine le_antisymm (starlikeRadius_le_of_logDerivNormalized_not_mem hφ_diff hφ_inj hφ0
    (k1SharpRight_mem_inClassK1 hb) hr.1.1.le hzn ?_) hlow
  have h1r4 : 1 - r₀ ^ 4 ≠ 0 := (sub_pos.mpr (pow_lt_one₀ hr.1.1.le hr.1.2 (by norm_num))).ne'
  have hd : (1 + ‖2 * (b : ℂ)‖ * r₀ + r₀ ^ 2) * (1 - r₀ ^ 4) ≠ 0 :=
    mul_ne_zero (by have := hr.1.1; positivity) h1r4
  have hR : (1 + r₀ ^ 4) / (1 - r₀ ^ 4) + thm1R ‖2 * (b : ℂ)‖ r₀ = R := by
    have h1 : (1 + r₀ ^ 4) / (1 - r₀ ^ 4) * ((1 + ‖2 * (b : ℂ)‖ * r₀ + r₀ ^ 2) * (1 - r₀ ^ 4)) =
        (1 + r₀ ^ 4) * (1 + ‖2 * (b : ℂ)‖ * r₀ + r₀ ^ 2) := by
      rw [mul_comm (1 + ‖2 * (b : ℂ)‖ * r₀ + r₀ ^ 2), ← mul_assoc, div_mul_cancel₀ _ h1r4]
    rw [thm1R_apply]; apply mul_right_cancel₀ hd; rw [add_mul, h1, div_mul_cancel₀ _ hd]
    linear_combination -((mul_eq_zero.mp (by rw [hid, hr.2.1, mul_zero])).resolve_left hc)
  rwa [hlog, hR]

private lemma starlikeRadius_left_root {φ : ℂ → ℂ} (hφ_diff : DifferentiableOn ℂ φ (ball 0 1))
    (hφ_inj : InjOn φ (ball 0 1)) (hφ0 : φ 0 = 1) {r₀ L : ℝ} {P : ℝ → ℝ}
    (hr : r₀ ∈ Ioo (0 : ℝ) 1 ∧ P r₀ = 0) (c : ℝ) (hc : c ≠ 0)
    (hlow : r₀ ≤ starlikeRadius φ {f | InClassK1 0 f}) (hnot : (L : ℂ) ∉ φ '' ball 0 1)
    (k : ℝ) (hid : c * (((1 + r₀ ^ 4) - L * (1 - r₀ ^ 4)) * (1 + 0 * r₀ + r₀ ^ 2) -
      (0 * r₀ + 6 * r₀ ^ 2 + 4 * 0 * r₀ ^ 3 + 6 * r₀ ^ 4 + 0 * r₀ ^ 5)) = k * P r₀) :
    starlikeRadius φ {f | InClassK1 0 f} = r₀ := by
  have hzn : ‖-I * (r₀ : ℂ)‖ = r₀ := by simp [abs_of_nonneg hr.1.1.le]
  refine le_antisymm (starlikeRadius_le_of_logDerivNormalized_not_mem hφ_diff hφ_inj hφ0
    (show k1SharpRight 0 ∈ {f | InClassK1 0 f} from by
      simpa using k1SharpRight_mem_inClassK1 (b := 0) (by norm_num)) hr.1.1.le hzn ?_) hlow
  have h1r4 : 1 - r₀ ^ 4 ≠ 0 := (sub_pos.mpr (pow_lt_one₀ hr.1.1.le hr.1.2 (by norm_num))).ne'
  have hfac : (1 + r₀ ^ 2) * ((1 - 6 * r₀ ^ 2 + r₀ ^ 4) - L * (1 - r₀ ^ 4)) = 0 := by
    linear_combination (mul_eq_zero.mp (by rw [hid, hr.2, mul_zero])).resolve_left hc
  have hL : (1 - 6 * r₀ ^ 2 + r₀ ^ 4) / (1 - r₀ ^ 4) = L := (div_eq_iff h1r4).mpr <| by
    linarith [(mul_eq_zero.mp hfac).resolve_left (by positivity : 1 + r₀ ^ 2 ≠ 0)]
  rwa [logDerivNormalized_k1SharpRight_zero_neg_I_mul hr.1.1 hr.1.2, hL]

/-- Exact `S*_L` radius of `InClassK1 (b : ℂ)` for every real `b` with `|b| ≤ 1`. -/
theorem starlikeRadius_lemniscate_eq_of_real {b : ℝ} (hb : |b| ≤ 1) :
    starlikeRadius lemniscateKernel {f | InClassK1 (b : ℂ) f} =
      thm1RadiusLemniscate ‖2 * (b : ℂ)‖ :=
  starlikeRadius_right_root differentiableOn_lemniscateKernel injOn_lemniscateKernel
    lemniscateKernel_zero hb (thm1RadiusLemniscate_root (norm_nonneg _)) 1 one_ne_zero
    (thm1RadiusLemniscate_le_starlikeRadius _) (ofReal_not_mem_image_lemniscateKernel_of_ge le_rfl)
    (-(1 + thm1RadiusLemniscate ‖2 * (b : ℂ)‖ ^ 2)) (by rw [thm1PolyLemniscate_apply]; ring)

/-- Exact `S*_{sin}` radius of `InClassK1 (b : ℂ)` for every real `b` with `|b| ≤ 1`. -/
theorem starlikeRadius_sine_eq_of_real {b : ℝ} (hb : |b| ≤ 1) :
    starlikeRadius sineKernel {f | InClassK1 (b : ℂ) f} = thm1RadiusSine ‖2 * (b : ℂ)‖ :=
  starlikeRadius_right_root differentiableOn_sineKernel injOn_sineKernel sineKernel_zero hb
    (thm1RadiusSine_root (norm_nonneg _)) 1 one_ne_zero (thm1RadiusSine_le_starlikeRadius _)
    (ofReal_not_mem_image_sineKernel_of_ge le_rfl) 1 (by rw [thm1PolySine_apply]; ring)

/-- Exact `S*_{N_e}` radius of `InClassK1 (b : ℂ)` for every real `b` with `|b| ≤ 1`. -/
theorem starlikeRadius_nephroid_eq_of_real {b : ℝ} (hb : |b| ≤ 1) :
    starlikeRadius nephroidKernel {f | InClassK1 (b : ℂ) f} = thm1RadiusNephroid ‖2 * (b : ℂ)‖ :=
  starlikeRadius_right_root differentiableOn_nephroidKernel injOn_nephroidKernel
    nephroidKernel_zero hb (thm1RadiusNephroid_root (norm_nonneg _)) 3 (by norm_num)
    (thm1RadiusNephroid_le_starlikeRadius _) (ofReal_not_mem_image_nephroidKernel_of_ge le_rfl) 1
    (by rw [thm1PolyNephroid_apply]; ring)

/-- Exact `S*_{SG}` radius of `InClassK1 (b : ℂ)` for every real `b` with `|b| ≤ 1`. -/
theorem starlikeRadius_sigmoid_eq_of_real {b : ℝ} (hb : |b| ≤ 1) :
    starlikeRadius sigmoidKernel {f | InClassK1 (b : ℂ) f} = thm1RadiusSigmoid ‖2 * (b : ℂ)‖ :=
  let he : 1 + Real.exp 1 ≠ 0 := by positivity
  starlikeRadius_right_root differentiableOn_sigmoidKernel injOn_sigmoidKernel
    sigmoidKernel_zero hb (thm1RadiusSigmoid_root (norm_nonneg _)) (1 + Real.exp 1) he
    (thm1RadiusSigmoid_le_starlikeRadius _) (ofReal_not_mem_image_sigmoidKernel_of_ge le_rfl)
    (-1) (by rw [thm1PolySigmoid_apply]; field_simp [he]; ring)

/-- Exact `S*_P` radius of `InClassK1 0`. -/
theorem starlikeRadius_parabolic_eq_of_zero :
    starlikeRadius parabolicKernel {f | InClassK1 0 f} = thm1RadiusParabolic 0 :=
  starlikeRadius_left_root differentiableOn_parabolicKernel injOn_parabolicKernel
    parabolicKernel_zero (thm1RadiusParabolic_root le_rfl).pair 2 (by norm_num)
    (by simpa using thm1RadiusParabolic_le_starlikeRadius 0)
    (ofReal_not_mem_image_parabolicKernel le_rfl) 1 (by rw [thm1PolyParabolic_apply]; ring)

/-- Exact `S*(α)` radius of `InClassK1 0` for all `α < 1`. -/
theorem starlikeRadius_starlikeOrder_eq_of_zero {α : ℝ} (hα : α < 1) :
    starlikeRadius (starlikeOrderKernel α) {f | InClassK1 0 f} = thm1RadiusStarlikeOrder α 0 :=
  starlikeRadius_left_root (differentiableOn_starlikeOrderKernel α) (injOn_starlikeOrderKernel hα)
    (starlikeOrderKernel_zero α) (thm1RadiusStarlikeOrder_pair hα le_rfl) 1 one_ne_zero
    (by simpa using thm1RadiusStarlikeOrder_le_starlikeRadius hα 0)
    (ofReal_not_mem_image_starlikeOrderKernel hα le_rfl) 1
    (by rw [thm1PolyStarlikeOrder_apply]; ring)

/-- Exact `S*_L` radius of `InClassK1 0`. -/
theorem starlikeRadius_lemniscate_eq_of_zero :
    starlikeRadius lemniscateKernel {f | InClassK1 0 f} = thm1RadiusLemniscate 0 := by
  simpa using starlikeRadius_lemniscate_eq_of_real (b := 0) (by norm_num)

/-- Exact `S*_e` radius of `InClassK1 0`. -/
theorem starlikeRadius_exponential_eq_of_zero :
    starlikeRadius exponentialKernel {f | InClassK1 0 f} = thm1RadiusExponential 0 :=
  starlikeRadius_left_root differentiableOn_exponentialKernel injOn_exponentialKernel
    exponentialKernel_zero (thm1RadiusExponential_root le_rfl).pair (Real.exp 1)
    (Real.exp_ne_zero 1) (by simpa using thm1RadiusExponential_le_starlikeRadius 0)
    (ofReal_not_mem_image_exponentialKernel le_rfl) (-1)
    (by rw [thm1PolyExponential_apply, Real.exp_neg]; field_simp [Real.exp_ne_zero 1]; ring)

/-- Exact `S*_c` radius of `InClassK1 0`. -/
theorem starlikeRadius_cardioid_eq_of_zero :
    starlikeRadius cardioidKernel {f | InClassK1 0 f} = thm1RadiusCardioid 0 :=
  starlikeRadius_left_root differentiableOn_cardioidKernel injOn_cardioidKernel cardioidKernel_zero
    (thm1RadiusCardioid_root le_rfl).pair 3 (by norm_num)
    (by simpa using thm1RadiusCardioid_le_starlikeRadius 0)
    (ofReal_not_mem_image_cardioidKernel le_rfl) 1 (by rw [thm1PolyCardioid_apply]; ring)

/-- Exact `S*_{sin}` radius of `InClassK1 0`. -/
theorem starlikeRadius_sine_eq_of_zero :
    starlikeRadius sineKernel {f | InClassK1 0 f} = thm1RadiusSine 0 := by
  simpa using starlikeRadius_sine_eq_of_real (b := 0) (by norm_num)

/-- Exact `S*_{\leftmoon}` radius of `InClassK1 0`. -/
theorem starlikeRadius_lune_eq_of_zero :
    starlikeRadius luneKernel {f | InClassK1 0 f} = thm1RadiusLune 0 :=
  starlikeRadius_left_root differentiableOn_luneKernel injOn_luneKernel luneKernel_zero
    (thm1RadiusLune_root le_rfl).pair 1 one_ne_zero
    (by simpa using thm1RadiusLune_le_starlikeRadius 0)
    (ofReal_not_mem_image_luneKernel le_rfl) 1 (by rw [thm1PolyLune_apply]; ring)

/-- Exact `S*_R` radius of `InClassK1 0`. -/
theorem starlikeRadius_rationalStar_eq_of_zero :
    starlikeRadius rationalStarKernel {f | InClassK1 0 f} = thm1RadiusRational 0 :=
  starlikeRadius_left_root differentiableOn_rationalStarKernel injOn_rationalStarKernel
    rationalStarKernel_zero (thm1RadiusRational_root le_rfl).pair 1 one_ne_zero
    (by simpa using thm1RadiusRational_le_starlikeRadius 0)
    (ofReal_not_mem_image_rationalStarKernel le_rfl) 1 (by rw [thm1PolyRational_apply]; ring)

/-- Exact `S*_{N_e}` radius of `InClassK1 0`. -/
theorem starlikeRadius_nephroid_eq_of_zero :
    starlikeRadius nephroidKernel {f | InClassK1 0 f} = thm1RadiusNephroid 0 := by
  simpa using starlikeRadius_nephroid_eq_of_real (b := 0) (by norm_num)

/-- Exact `S*_{SG}` radius of `InClassK1 0`. -/
theorem starlikeRadius_sigmoid_eq_of_zero :
    starlikeRadius sigmoidKernel {f | InClassK1 0 f} = thm1RadiusSigmoid 0 := by
  simpa using starlikeRadius_sigmoid_eq_of_real (b := 0) (by norm_num)

end Sharpness

end Papers.arxiv_2305_16210
