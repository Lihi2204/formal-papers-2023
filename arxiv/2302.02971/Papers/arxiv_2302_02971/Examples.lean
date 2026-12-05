module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bryn Elesedy, Marcus Hutter, "U-Clip:
   On-Average Unbiased Stochastic Gradient Clipping", arXiv:2302.02971 (v1),
   https://arxiv.org/abs/2302.02971. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Probability.Distributions.Bernoulli
public import Papers.arxiv_2302_02971.Defs

/-!
# Clipping Bias and Subgradient Aliasing Counterexamples (`arXiv:2302.02971v1`)

Motivational counterexamples demonstrating how standard memoryless gradient clipping induces
harmful stationary-region bias and stochastic subgradient aliasing, contrasted with the U-Clip
carry buffer (`arXiv:2302.02971v1`).

## Main declarations

- **Quadratic stationary-region bias vs. U-Clip carry**:
  `Papers.«arxiv-2302.02971».chenLoss1`, `Papers.«arxiv-2302.02971».chenLoss2`,
  `Papers.«arxiv-2302.02971».chenExpectedObj`,
  `Papers.«arxiv-2302.02971».isMinOn_chenExpectedObj_zero`,
  `Papers.«arxiv-2302.02971».chenExpectedObj_zero_lt`,
  `Papers.«arxiv-2302.02971».map_coordClip_chenStochGrad`,
  `Papers.«arxiv-2302.02971».chen_clipped_grad_expectation_zero`,
  `Papers.«arxiv-2302.02971».chen_uClipUpdate_two_mean_mul_pos`,
  `Papers.«arxiv-2302.02971».chen_uClip_cyclic_zero_bias`.
- **Subgradient aliasing under clipping**:
  `Papers.«arxiv-2302.02971».realSign`,
  `Papers.«arxiv-2302.02971».mem_hilbertSubdiff_abs_affine`,
  `Papers.«arxiv-2302.02971».aliasingObj`, `Papers.«arxiv-2302.02971».isMinOn_aliasingObj`,
  `Papers.«arxiv-2302.02971».aliasingObj_lt_of_ne`,
  `Papers.«arxiv-2302.02971».coordClip_aliasingSubgrad1_mem_hilbertSubdiff`,
  `Papers.«arxiv-2302.02971».coordClip_aliasingSubgrad2_mem_hilbertSubdiff`,
  `Papers.«arxiv-2302.02971».aliasedObj`, `Papers.«arxiv-2302.02971».isMinOn_aliasedObj`,
  `Papers.«arxiv-2302.02971».aliasedObj_lt_of_ne`,
  `Papers.«arxiv-2302.02971».aliasingObj_quarter_lt_neg_one`.

## Source correspondence

- Symmetric quadratic clipping bias (`main.tex:287-298`, Chen et al. 2020): `chenLoss1`,
  `chenLoss2`, `chenExpectedObj`, `coordClip_deriv_chenLoss1`, `coordClip_deriv_chenLoss2`,
  `map_coordClip_chenStochGrad`, `chen_clipped_grad_expectation_zero`,
  `chen_uClipUpdate_two_mean`, `chen_uClip_cyclic_zero_bias`.
- Clipping and stochastic subgradient aliasing (`main.tex:300-345`): `realSign`,
  `aliasingBranch1`, `aliasingBranch2`, `aliasingObj`, `aliasingSubgrad1`, `aliasingSubgrad2`,
  `aliasedBranch1`, `aliasedBranch2`, `aliasedObj`, `isMinOn_aliasingObj`, `isMinOn_aliasedObj`,
  `aliasingObj_quarter_lt_neg_one`.
-/

public section

noncomputable section

namespace Papers.arxiv_2302_02971

open MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace

/-! ### 1. Quadratic stationary-region bias under standard clipping vs. U-Clip carry -/

/-- First quadratic component loss `(1 / 2) * (x - 3) ^ 2`. -/
def chenLoss1 (x : ℝ) : ℝ := (1 / 2) * (x - 3) ^ 2

/-- Definitional unfolding of `chenLoss1`. -/
theorem chenLoss1_def (x : ℝ) : chenLoss1 x = (1 / 2) * (x - 3) ^ 2 := by rfl

/-- Second quadratic component loss `(1 / 2) * (x + 3) ^ 2`. -/
def chenLoss2 (x : ℝ) : ℝ := (1 / 2) * (x + 3) ^ 2

/-- Definitional unfolding of `chenLoss2`. -/
theorem chenLoss2_def (x : ℝ) : chenLoss2 x = (1 / 2) * (x + 3) ^ 2 := by rfl

/-- Equal-weight expected quadratic objective `(1 / 2) * chenLoss1 x + (1 / 2) * chenLoss2 x`. -/
def chenExpectedObj (x : ℝ) : ℝ := (1 / 2) * chenLoss1 x + (1 / 2) * chenLoss2 x

/-- Definitional unfolding of `chenExpectedObj`. -/
theorem chenExpectedObj_def (x : ℝ) :
    chenExpectedObj x = (1 / 2) * chenLoss1 x + (1 / 2) * chenLoss2 x := by rfl

/-- Expanded two-branch representation `(1 / 4) * (x - 3) ^ 2 + (1 / 4) * (x + 3) ^ 2`. -/
theorem chenExpectedObj_eq (x : ℝ) :
    chenExpectedObj x = (1 / 4) * (x - 3) ^ 2 + (1 / 4) * (x + 3) ^ 2 := by
  rw [chenExpectedObj_def, chenLoss1_def, chenLoss2_def]; ring

/-- Simplified quadratic form `chenExpectedObj x = (1 / 2) * x ^ 2 + 9 / 2`. -/
theorem chenExpectedObj_eq_sq (x : ℝ) : chenExpectedObj x = (1 / 2) * x ^ 2 + 9 / 2 := by
  rw [chenExpectedObj_eq]; ring

/-- Value `chenExpectedObj 0 = 9 / 2` at the global minimizer `0`. -/
@[simp] theorem chenExpectedObj_zero : chenExpectedObj 0 = 9 / 2 := by
  rw [chenExpectedObj_eq_sq]; norm_num

/-- Strict global optimality of `0` for `chenExpectedObj` against every nonzero `x : ℝ`. -/
theorem chenExpectedObj_zero_lt {x : ℝ} (hx : x ≠ 0) :
    chenExpectedObj 0 < chenExpectedObj x := by
  rw [chenExpectedObj_zero, chenExpectedObj_eq_sq]; linarith [sq_pos_of_ne_zero hx]

/-- `0` is a global minimizer of `chenExpectedObj` on `ℝ`. -/
theorem isMinOn_chenExpectedObj_zero : IsMinOn chenExpectedObj Set.univ 0 := by
  rw [isMinOn_iff]; intro x _
  rcases eq_or_ne x 0 with rfl | hx
  · exact le_rfl
  · exact (chenExpectedObj_zero_lt hx).le

/-- `chenLoss1` has derivative `x - 3` at every `x : ℝ`. -/
theorem hasDerivAt_chenLoss1 (x : ℝ) : HasDerivAt chenLoss1 (x - 3) x := by
  unfold chenLoss1
  simpa [show (1 / 2 : ℝ) * ((2 : ℕ) * (x - 3) ^ (2 - 1) * 1) = x - 3 by ring] using
    (((hasDerivAt_id x).sub_const 3).pow 2).const_mul (1 / 2 : ℝ)

/-- Pointwise derivative `deriv chenLoss1 x = x - 3`. -/
@[simp] theorem deriv_chenLoss1 (x : ℝ) : deriv chenLoss1 x = x - 3 :=
  (hasDerivAt_chenLoss1 x).deriv

/-- `chenLoss2` has derivative `x + 3` at every `x : ℝ`. -/
theorem hasDerivAt_chenLoss2 (x : ℝ) : HasDerivAt chenLoss2 (x + 3) x := by
  unfold chenLoss2
  simpa [show (1 / 2 : ℝ) * ((2 : ℕ) * (x + 3) ^ (2 - 1) * 1) = x + 3 by ring] using
    (((hasDerivAt_id x).add_const 3).pow 2).const_mul (1 / 2 : ℝ)

/-- Pointwise derivative `deriv chenLoss2 x = x + 3`. -/
@[simp] theorem deriv_chenLoss2 (x : ℝ) : deriv chenLoss2 x = x + 3 :=
  (hasDerivAt_chenLoss2 x).deriv

/-- `chenExpectedObj` has derivative `x` at every `x : ℝ`. -/
theorem hasDerivAt_chenExpectedObj (x : ℝ) : HasDerivAt chenExpectedObj x x := by
  rw [show chenExpectedObj = fun y ↦ (1 / 2) * y ^ 2 + 9 / 2 from funext chenExpectedObj_eq_sq]
  simpa [show (1 / 2 : ℝ) * ((2 : ℕ) * x ^ (2 - 1) * 1) = x by ring] using
    (((hasDerivAt_id x).pow 2).const_mul (1 / 2 : ℝ)).add_const (9 / 2 : ℝ)

/-- Pointwise derivative `deriv chenExpectedObj x = x`. -/
@[simp] theorem deriv_chenExpectedObj (x : ℝ) : deriv chenExpectedObj x = x :=
  (hasDerivAt_chenExpectedObj x).deriv

/-- `x - 3` belongs to the Hilbert subdifferential of `chenLoss1` at `x`. -/
theorem mem_hilbertSubdiff_chenLoss1 (x : ℝ) :
    x - 3 ∈ Optimization.hilbertSubdiff chenLoss1 x := by
  rw [Optimization.mem_hilbertSubdiff_iff]; intro y
  rw [chenLoss1_def, chenLoss1_def, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial,
    RCLike.re_to_real]
  linarith [sq_nonneg (y - x)]

/-- `x + 3` belongs to the Hilbert subdifferential of `chenLoss2` at `x`. -/
theorem mem_hilbertSubdiff_chenLoss2 (x : ℝ) :
    x + 3 ∈ Optimization.hilbertSubdiff chenLoss2 x := by
  rw [Optimization.mem_hilbertSubdiff_iff]; intro y
  rw [chenLoss2_def, chenLoss2_def, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial,
    RCLike.re_to_real]
  linarith [sq_nonneg (y - x)]

/-- Throughout `[-2, 2]`, clipping `deriv chenLoss1 x = x - 3` to `[-1, 1]` yields `-1`. -/
theorem coordClip_deriv_chenLoss1 {x : ℝ} (hx : x ∈ Set.Icc (-2 : ℝ) 2) :
    coordClip (deriv chenLoss1 x) 1 = -1 := by
  rw [deriv_chenLoss1]; exact coordClip_of_le_neg zero_le_one (by linarith [hx.2])

/-- Throughout `[-2, 2]`, clipping `deriv chenLoss2 x = x + 3` to `[-1, 1]` yields `1`. -/
theorem coordClip_deriv_chenLoss2 {x : ℝ} (hx : x ∈ Set.Icc (-2 : ℝ) 2) :
    coordClip (deriv chenLoss2 x) 1 = 1 := by
  rw [deriv_chenLoss2]; exact coordClip_of_ge zero_le_one (by linarith [hx.1])

/-- Stochastic gradient oracle returning `deriv chenLoss1 x` on `true` and `deriv chenLoss2 x` on
`false`. -/
def chenStochGrad (x : ℝ) (b : Bool) : ℝ := if b then deriv chenLoss1 x else deriv chenLoss2 x

/-- Definitional unfolding of `chenStochGrad`. -/
theorem chenStochGrad_def (x : ℝ) (b : Bool) :
    chenStochGrad x b = if b then deriv chenLoss1 x else deriv chenLoss2 x := by rfl

/-- Under a fair Bernoulli branch draw, the clipped stochastic gradient at any `x ∈ [-2, 2]` is
uniformly distributed on `{-1, 1}`. -/
theorem map_coordClip_chenStochGrad {x : ℝ} (hx : x ∈ Set.Icc (-2 : ℝ) 2) :
    (bernoulliMeasure true false ⟨1 / 2, by norm_num⟩).map
        (fun b ↦ coordClip (chenStochGrad x b) 1) =
      bernoulliMeasure (-1 : ℝ) 1 ⟨1 / 2, by norm_num⟩ := by
  rw [map_bernoulliMeasure]
  simp only [chenStochGrad_def, ↓reduceIte, Bool.false_eq_true, coordClip_deriv_chenLoss1 hx,
    coordClip_deriv_chenLoss2 hx]

/-- Across the entire interval `[-2, 2]`, standard clipping to `[-1, 1]` produces zero expected
gradient update even away from the unique minimizer `0`. -/
theorem chen_clipped_grad_expectation_zero {x : ℝ} (hx : x ∈ Set.Icc (-2 : ℝ) 2) :
    (1 / 2) * coordClip (deriv chenLoss1 x) 1 + (1 / 2) * coordClip (deriv chenLoss2 x) 1 = 0 := by
  rw [coordClip_deriv_chenLoss1 hx, coordClip_deriv_chenLoss2 hx]; norm_num

/-- Two-step gradient realization at `x` indexed by branch choices `(b₁, b₂) : Bool × Bool`. -/
def chenTwoStepStream (x : ℝ) (b₁ b₂ : Bool) : ℕ → ℝ
  | 1 => chenStochGrad x b₁
  | 2 => chenStochGrad x b₂
  | _ => 0

/-- Evaluation of `chenTwoStepStream` at step `1`. -/
@[simp] theorem chenTwoStepStream_one (x : ℝ) (b₁ b₂ : Bool) :
    chenTwoStepStream x b₁ b₂ 1 = chenStochGrad x b₁ := by rfl

/-- Evaluation of `chenTwoStepStream` at step `2`. -/
@[simp] theorem chenTwoStepStream_two (x : ℝ) (b₁ b₂ : Bool) :
    chenTwoStepStream x b₁ b₂ 2 = chenStochGrad x b₂ := by rfl

private lemma chen_carry_two_true {x : ℝ} (hx : x ∈ Set.Icc (-2 : ℝ) 2) (b₂ : Bool) :
    scalarUClipUpdate (chenTwoStepStream x true b₂) (fun _ ↦ 1) 1 = -1 ∧
      scalarUClipCarry (chenTwoStepStream x true b₂) (fun _ ↦ 1) 2 = x - 2 := by
  have hu1 : scalarUClipUpdate (chenTwoStepStream x true b₂) (fun _ ↦ 1) 1 = -1 := by
    rw [scalarUClipUpdate_def, scalarUClipCarry_one, add_zero]
    exact coordClip_deriv_chenLoss1 hx
  refine ⟨hu1, ?_⟩
  rw [scalarUClipCarry_succ _ _ le_rfl, hu1, scalarUClipCarry_one, add_zero]
  change deriv chenLoss1 x - -1 = x - 2; rw [deriv_chenLoss1]; ring

private lemma chen_carry_two_false {x : ℝ} (hx : x ∈ Set.Icc (-2 : ℝ) 2) (b₂ : Bool) :
    scalarUClipUpdate (chenTwoStepStream x false b₂) (fun _ ↦ 1) 1 = 1 ∧
      scalarUClipCarry (chenTwoStepStream x false b₂) (fun _ ↦ 1) 2 = x + 2 := by
  have hu1 : scalarUClipUpdate (chenTwoStepStream x false b₂) (fun _ ↦ 1) 1 = 1 := by
    rw [scalarUClipUpdate_def, scalarUClipCarry_one, add_zero]
    exact coordClip_deriv_chenLoss2 hx
  refine ⟨hu1, ?_⟩
  rw [scalarUClipCarry_succ _ _ le_rfl, hu1, scalarUClipCarry_one, add_zero]
  change deriv chenLoss2 x - 1 = x + 2; rw [deriv_chenLoss2]; ring

private lemma coordClip_two_mul_add_sub_one (x : ℝ) :
    coordClip (2 * x + 1) 1 + coordClip (2 * x - 1) 1 = 2 * coordClip x 1 := by
  rcases le_total x (-1) with hx1 | hx1
  · rw [coordClip_of_le_neg zero_le_one (by linarith),
      coordClip_of_le_neg zero_le_one (by linarith), coordClip_of_le_neg zero_le_one hx1]; ring
  · rcases le_total x 0 with hx0 | hx0
    · rw [coordClip_eq_self (by linarith) (by linarith),
        coordClip_of_le_neg zero_le_one (by linarith), coordClip_eq_self hx1 (by linarith)]; ring
    · rcases le_total x 1 with hx2 | hx2
      · rw [coordClip_of_ge zero_le_one (by linarith),
          coordClip_eq_self (by linarith) (by linarith), coordClip_eq_self (by linarith) hx2]; ring
      · rw [coordClip_of_ge zero_le_one (by linarith),
          coordClip_of_ge zero_le_one (by linarith), coordClip_of_ge zero_le_one hx2]; ring

/-- For `x ∈ [-2, 2]`, the step-2 U-Clip update averaged over the four equiprobable branch pairs
`(b₁, b₂)` equals `(1 / 2) * coordClip x 1`. -/
theorem chen_uClipUpdate_two_mean {x : ℝ} (hx : x ∈ Set.Icc (-2 : ℝ) 2) :
    (1 / 4) *
      (scalarUClipUpdate (chenTwoStepStream x true true) (fun _ ↦ 1) 2 +
        scalarUClipUpdate (chenTwoStepStream x false false) (fun _ ↦ 1) 2 +
        scalarUClipUpdate (chenTwoStepStream x true false) (fun _ ↦ 1) 2 +
        scalarUClipUpdate (chenTwoStepStream x false true) (fun _ ↦ 1) 2) =
      (1 / 2) * coordClip x 1 := by
  simp only [scalarUClipUpdate_def, (chen_carry_two_true hx _).2, (chen_carry_two_false hx _).2]
  change (1 / 4) * (coordClip (deriv chenLoss1 x + (x - 2)) 1 +
      coordClip (deriv chenLoss2 x + (x + 2)) 1 + coordClip (deriv chenLoss2 x + (x - 2)) 1 +
      coordClip (deriv chenLoss1 x + (x + 2)) 1) = (1 / 2) * coordClip x 1
  rw [deriv_chenLoss1, deriv_chenLoss2,
    coordClip_of_le_neg zero_le_one (show x - 3 + (x - 2) ≤ -1 by linarith [hx.2]),
    coordClip_of_ge zero_le_one (show 1 ≤ x + 3 + (x + 2) by linarith [hx.1]),
    show x + 3 + (x - 2) = 2 * x + 1 by ring, show x - 3 + (x + 2) = 2 * x - 1 by ring]
  linarith [coordClip_two_mul_add_sub_one x]

/-- At every nonzero `x ∈ [-2, 2]`, the expected step-2 U-Clip update has strictly positive product
with the true gradient `x`, eliminating the spurious `[-2, 2]` stationary region. -/
theorem chen_uClipUpdate_two_mean_mul_pos {x : ℝ} (hx : x ∈ Set.Icc (-2 : ℝ) 2) (hx0 : x ≠ 0) :
    0 < ((1 / 4) *
      (scalarUClipUpdate (chenTwoStepStream x true true) (fun _ ↦ 1) 2 +
        scalarUClipUpdate (chenTwoStepStream x false false) (fun _ ↦ 1) 2 +
        scalarUClipUpdate (chenTwoStepStream x true false) (fun _ ↦ 1) 2 +
        scalarUClipUpdate (chenTwoStepStream x false true) (fun _ ↦ 1) 2)) * x := by
  rw [chen_uClipUpdate_two_mean hx]
  rcases lt_or_gt_of_ne hx0 with hneg | hpos
  · rcases le_or_gt x (-1) with hx1 | hx1
    · rw [coordClip_of_le_neg zero_le_one hx1]; linarith
    · rw [coordClip_eq_self hx1.le (by linarith)]; nlinarith
  · rcases le_or_gt x 1 with hx1 | hx1
    · rw [coordClip_eq_self (by linarith) hx1]; nlinarith
    · rw [coordClip_of_ge zero_le_one hx1.le]; linarith

/-- Whenever `x ∈ [-1, 1]`, cyclic two-step U-Clip discharges its carry to `0` and achieves exact
average gradient `deriv chenExpectedObj x` with zero bias. -/
theorem chen_uClip_cyclic_zero_bias {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    ∃ b : Bool,
      scalarUClipCarry (chenTwoStepStream x b (!b)) (fun _ ↦ 1) 3 = 0 ∧
        (1 / 2) *
          (scalarUClipUpdate (chenTwoStepStream x b (!b)) (fun _ ↦ 1) 1 +
            scalarUClipUpdate (chenTwoStepStream x b (!b)) (fun _ ↦ 1) 2) =
          deriv chenExpectedObj x := by
  have hx2 : x ∈ Set.Icc (-2 : ℝ) 2 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  rcases le_total x 0 with hx0 | hx0
  · refine ⟨true, ?_⟩; simp only [Bool.not_true]
    obtain ⟨hu1, hc2⟩ := chen_carry_two_true hx2 false
    have hu2 : scalarUClipUpdate (chenTwoStepStream x true false) (fun _ ↦ 1) 2 = 2 * x + 1 := by
      rw [scalarUClipUpdate_def, hc2]; change coordClip (deriv chenLoss2 x + (x - 2)) 1 = 2 * x + 1
      rw [deriv_chenLoss2, show x + 3 + (x - 2) = 2 * x + 1 by ring]
      exact coordClip_eq_self (by linarith [hx.1]) (by linarith)
    refine ⟨?_, by rw [hu1, hu2, deriv_chenExpectedObj]; ring⟩
    rw [scalarUClipCarry_succ _ _ (by omega), hc2, hu2]
    change deriv chenLoss2 x + (x - 2) - (2 * x + 1) = 0; rw [deriv_chenLoss2]; ring
  · refine ⟨false, ?_⟩; simp only [Bool.not_false]
    obtain ⟨hu1, hc2⟩ := chen_carry_two_false hx2 true
    have hu2 : scalarUClipUpdate (chenTwoStepStream x false true) (fun _ ↦ 1) 2 = 2 * x - 1 := by
      rw [scalarUClipUpdate_def, hc2]; change coordClip (deriv chenLoss1 x + (x + 2)) 1 = 2 * x - 1
      rw [deriv_chenLoss1, show x - 3 + (x + 2) = 2 * x - 1 by ring]
      exact coordClip_eq_self (by linarith) (by linarith [hx.2])
    refine ⟨?_, by rw [hu1, hu2, deriv_chenExpectedObj]; ring⟩
    rw [scalarUClipCarry_succ _ _ (by omega), hc2, hu2]
    change deriv chenLoss1 x + (x + 2) - (2 * x - 1) = 0; rw [deriv_chenLoss1]; ring

/-! ### 2. Subgradient aliasing under coordinate clipping -/

/-- Three-valued real sign function taking `1` on `(0, ∞)`, `-1` on `(-∞, 0)`, and `0` at `0`. -/
def realSign (x : ℝ) : ℝ := if 0 < x then 1 else if x < 0 then -1 else 0

/-- Definitional unfolding of `realSign`. -/
theorem realSign_def (x : ℝ) : realSign x = if 0 < x then 1 else if x < 0 then -1 else 0 := by rfl

/-- `realSign 0 = 0`. -/
@[simp] theorem realSign_zero : realSign 0 = 0 := by simp [realSign_def]

private lemma realSign_of_pos {x : ℝ} (hx : 0 < x) : realSign x = 1 := by
  simp [realSign_def, hx]

private lemma realSign_of_neg {x : ℝ} (hx : x < 0) : realSign x = -1 := by
  simp [realSign_def, hx, hx.not_gt]

/-- Odd symmetry `realSign (-x) = -realSign x` for all `x : ℝ`. -/
@[simp] theorem realSign_neg (x : ℝ) : realSign (-x) = -realSign x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [realSign_of_pos (neg_pos.mpr hx), realSign_of_neg hx, neg_neg]
  · simp
  · rw [realSign_of_neg (neg_lt_zero.mpr hx), realSign_of_pos hx]

/-- Magnitude bound `|realSign x| ≤ 1` for all `x : ℝ`. -/
theorem abs_realSign_le_one (x : ℝ) : |realSign x| ≤ 1 := by
  rw [realSign_def]; split_ifs <;> norm_num

/-- Fundamental identity `realSign x * x = |x|` for all `x : ℝ`. -/
theorem realSign_mul_self (x : ℝ) : realSign x * x = |x| := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [realSign_of_neg hx, abs_of_neg hx]; ring
  · simp
  · rw [realSign_of_pos hx, abs_of_pos hx]; ring

/-- For every affine absolute-value function `z ↦ |a * z + b|`, `realSign (a * x + b) * a` belongs
to `Optimization.hilbertSubdiff (fun z ↦ |a * z + b|) x`. -/
theorem mem_hilbertSubdiff_abs_affine (a b x : ℝ) :
    realSign (a * x + b) * a ∈ Optimization.hilbertSubdiff (fun z ↦ |a * z + b|) x := by
  rw [Optimization.mem_hilbertSubdiff_iff]; intro y
  rw [real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, RCLike.re_to_real]
  have hlin : |a * x + b| + (y - x) * (realSign (a * x + b) * a) =
      realSign (a * x + b) * (a * y + b) := by linarith [realSign_mul_self (a * x + b)]
  rw [hlin]
  calc
    realSign (a * x + b) * (a * y + b) ≤ |realSign (a * x + b) * (a * y + b)| := le_abs_self _
    _ = |realSign (a * x + b)| * |a * y + b| := abs_mul _ _
    _ ≤ 1 * |a * y + b| := mul_le_mul_of_nonneg_right (abs_realSign_le_one _) (abs_nonneg _)
    _ = |a * y + b| := one_mul _

/-- First piecewise-linear stochastic objective branch `|4 * x - 1|`. -/
def aliasingBranch1 (x : ℝ) : ℝ := |4 * x - 1|

/-- Definitional unfolding of `aliasingBranch1`. -/
theorem aliasingBranch1_def (x : ℝ) : aliasingBranch1 x = |4 * x - 1| := by rfl

/-- Second piecewise-linear stochastic objective branch `|x + 1|`. -/
def aliasingBranch2 (x : ℝ) : ℝ := |x + 1|

/-- Definitional unfolding of `aliasingBranch2`. -/
theorem aliasingBranch2_def (x : ℝ) : aliasingBranch2 x = |x + 1| := by rfl

/-- True expected piecewise-linear objective `(1 / 4) * |4 * x - 1| + (3 / 4) * |x + 1|`. -/
def aliasingObj (x : ℝ) : ℝ := (1 / 4) * |4 * x - 1| + (3 / 4) * |x + 1|

/-- Definitional unfolding of `aliasingObj`. -/
theorem aliasingObj_def (x : ℝ) :
    aliasingObj x = (1 / 4) * |4 * x - 1| + (3 / 4) * |x + 1| := by rfl

/-- Value `aliasingObj (1 / 4) = 15 / 16` at its global minimizer `1 / 4`. -/
theorem aliasingObj_quarter : aliasingObj (1 / 4) = 15 / 16 := by rw [aliasingObj_def]; norm_num

/-- Strict global optimality of `1 / 4` for `aliasingObj` against every `x ≠ 1 / 4`. -/
theorem aliasingObj_lt_of_ne {x : ℝ} (hx : x ≠ 1 / 4) :
    aliasingObj (1 / 4) < aliasingObj x := by
  rw [aliasingObj_quarter, aliasingObj_def]
  have hscale : (1 / 4 : ℝ) * |4 * x - 1| = |x - 1 / 4| := by
    rw [show 4 * x - 1 = (4 : ℝ) * (x - 1 / 4) by ring, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 4)]; ring
  have htri : (5 / 4 : ℝ) ≤ |x - 1 / 4| + |x + 1| := by
    calc
      (5 / 4 : ℝ) = |(1 / 4 - x) + (x + 1)| := by
        rw [show (1 / 4 - x) + (x + 1) = (5 / 4 : ℝ) by ring]; norm_num
      _ ≤ |1 / 4 - x| + |x + 1| := abs_add_le _ _
      _ = |x - 1 / 4| + |x + 1| := by rw [abs_sub_comm]
  linarith [abs_pos.mpr (sub_ne_zero.mpr hx)]

/-- `1 / 4` is a global minimizer of `aliasingObj` on `ℝ`. -/
theorem isMinOn_aliasingObj : IsMinOn aliasingObj Set.univ (1 / 4) := by
  rw [isMinOn_iff]; intro x _
  rcases eq_or_ne x (1 / 4) with rfl | hx
  · exact le_rfl
  · exact (aliasingObj_lt_of_ne hx).le

/-- Stochastic subgradient `4 * realSign (4 * x - 1)` of `aliasingBranch1`. -/
def aliasingSubgrad1 (x : ℝ) : ℝ := 4 * realSign (4 * x - 1)

/-- Definitional unfolding of `aliasingSubgrad1`. -/
theorem aliasingSubgrad1_def (x : ℝ) : aliasingSubgrad1 x = 4 * realSign (4 * x - 1) := by rfl

/-- Stochastic subgradient `realSign (x + 1)` of `aliasingBranch2`. -/
def aliasingSubgrad2 (x : ℝ) : ℝ := realSign (x + 1)

/-- Definitional unfolding of `aliasingSubgrad2`. -/
theorem aliasingSubgrad2_def (x : ℝ) : aliasingSubgrad2 x = realSign (x + 1) := by rfl

/-- `aliasingSubgrad1 x` is a Hilbert subgradient of `aliasingBranch1` at `x`. -/
theorem mem_hilbertSubdiff_aliasingBranch1 (x : ℝ) :
    aliasingSubgrad1 x ∈ Optimization.hilbertSubdiff aliasingBranch1 x := by
  simpa [aliasingSubgrad1_def, aliasingBranch1_def, sub_eq_add_neg, mul_comm] using
    mem_hilbertSubdiff_abs_affine 4 (-1) x

/-- `aliasingSubgrad2 x` is a Hilbert subgradient of `aliasingBranch2` at `x`. -/
theorem mem_hilbertSubdiff_aliasingBranch2 (x : ℝ) :
    aliasingSubgrad2 x ∈ Optimization.hilbertSubdiff aliasingBranch2 x := by
  simpa [aliasingSubgrad2_def, aliasingBranch2_def] using mem_hilbertSubdiff_abs_affine 1 1 x

/-- Clipping `aliasingSubgrad1 x` to magnitude `2` halves its scale to
`2 * realSign (4 * x - 1)`. -/
theorem coordClip_aliasingSubgrad1 (x : ℝ) :
    coordClip (aliasingSubgrad1 x) 2 = 2 * realSign (4 * x - 1) := by
  rw [aliasingSubgrad1_def]
  rcases lt_trichotomy (4 * x - 1) 0 with hlt | hzero | hgt
  · rw [realSign_of_neg hlt]
    norm_num [coordClip_of_le_neg (x := -4) (γ := 2) (by norm_num) (by norm_num)]
  · rw [hzero, realSign_zero, mul_zero, mul_zero, coordClip_zero_left (by norm_num)]
  · rw [realSign_of_pos hgt]
    norm_num [coordClip_of_ge (x := 4) (γ := 2) (by norm_num) (by norm_num)]

/-- Clipping `aliasingSubgrad2 x` to magnitude `2` leaves `realSign (x + 1)` unchanged. -/
theorem coordClip_aliasingSubgrad2 (x : ℝ) :
    coordClip (aliasingSubgrad2 x) 2 = realSign (x + 1) := by
  rw [aliasingSubgrad2_def]
  exact coordClip_eq_self_of_abs_le ((abs_realSign_le_one (x + 1)).trans (by norm_num))

/-- Aliased first component objective `(1 / 2) * |4 * x - 1|` induced by clipping at `γ = 2`. -/
def aliasedBranch1 (x : ℝ) : ℝ := (1 / 2) * |4 * x - 1|

/-- Definitional unfolding of `aliasedBranch1`. -/
theorem aliasedBranch1_def (x : ℝ) : aliasedBranch1 x = (1 / 2) * |4 * x - 1| := by rfl

/-- Aliased second component objective `|x + 1|` (unchanged under clipping at `γ = 2`). -/
def aliasedBranch2 (x : ℝ) : ℝ := |x + 1|

/-- Definitional unfolding of `aliasedBranch2`. -/
theorem aliasedBranch2_def (x : ℝ) : aliasedBranch2 x = |x + 1| := by rfl

/-- Aliased expected objective `(1 / 8) * |4 * x - 1| + (3 / 4) * |x + 1|`. -/
def aliasedObj (x : ℝ) : ℝ := (1 / 8) * |4 * x - 1| + (3 / 4) * |x + 1|

/-- Definitional unfolding of `aliasedObj`. -/
theorem aliasedObj_def (x : ℝ) :
    aliasedObj x = (1 / 8) * |4 * x - 1| + (3 / 4) * |x + 1| := by rfl

/-- The clipped first-branch subgradient `coordClip (aliasingSubgrad1 x) 2` is an exact Hilbert
subgradient of `aliasedBranch1` at `x`. -/
theorem coordClip_aliasingSubgrad1_mem_hilbertSubdiff (x : ℝ) :
    coordClip (aliasingSubgrad1 x) 2 ∈ Optimization.hilbertSubdiff aliasedBranch1 x := by
  rw [coordClip_aliasingSubgrad1, Optimization.mem_hilbertSubdiff_iff]; intro y
  have h := Optimization.mem_hilbertSubdiff_iff.mp (mem_hilbertSubdiff_abs_affine 4 (-1) x) y
  rw [aliasedBranch1_def, aliasedBranch1_def]
  rw [real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, RCLike.re_to_real] at h ⊢
  rw [show 4 * x + -1 = 4 * x - 1 by ring, show 4 * y + -1 = 4 * y - 1 by ring] at h
  linarith

/-- The clipped second-branch subgradient `coordClip (aliasingSubgrad2 x) 2` is an exact Hilbert
subgradient of `aliasedBranch2` at `x`. -/
theorem coordClip_aliasingSubgrad2_mem_hilbertSubdiff (x : ℝ) :
    coordClip (aliasingSubgrad2 x) 2 ∈ Optimization.hilbertSubdiff aliasedBranch2 x := by
  rw [coordClip_aliasingSubgrad2, show aliasedBranch2 = aliasingBranch2 by ext z; rfl]
  exact mem_hilbertSubdiff_aliasingBranch2 x

/-- Under a `(1 / 4, 3 / 4)` Bernoulli branch draw, the clipped stochastic subgradient at `γ = 2`
has the exact law of the stochastic subgradients of `aliasedBranch1` and `aliasedBranch2`, whose
expected objective is `aliasedObj`. -/
theorem map_coordClip_aliasingSubgrad (x : ℝ) :
    (bernoulliMeasure true false ⟨1 / 4, by norm_num⟩).map
        (fun b ↦ coordClip (if b then aliasingSubgrad1 x else aliasingSubgrad2 x) 2) =
      bernoulliMeasure (2 * realSign (4 * x - 1)) (realSign (x + 1)) ⟨1 / 4, by norm_num⟩ ∧
    (∫ b, (if b then aliasedBranch1 x else aliasedBranch2 x)
        ∂bernoulliMeasure true false ⟨1 / 4, by norm_num⟩) = aliasedObj x := by
  refine ⟨?_, ?_⟩
  · rw [map_bernoulliMeasure]
    simp only [↓reduceIte, Bool.false_eq_true, coordClip_aliasingSubgrad1,
      coordClip_aliasingSubgrad2]
  · rw [integral_bernoulliMeasure, aliasedBranch1_def, aliasedBranch2_def, aliasedObj_def]
    simp only [↓reduceIte, Bool.false_eq_true, smul_eq_mul]; ring_nf

/-- Value `aliasedObj (-1) = 5 / 8` at its global minimizer `-1`. -/
theorem aliasedObj_neg_one : aliasedObj (-1) = 5 / 8 := by rw [aliasedObj_def]; norm_num

/-- Strict global optimality of `-1` for `aliasedObj` against every `x ≠ -1`. -/
theorem aliasedObj_lt_of_ne {x : ℝ} (hx : x ≠ -1) : aliasedObj (-1) < aliasedObj x := by
  rw [aliasedObj_neg_one, aliasedObj_def]
  have hscale : (1 / 8 : ℝ) * |4 * x - 1| = (1 / 2) * |x - 1 / 4| := by
    rw [show 4 * x - 1 = (4 : ℝ) * (x - 1 / 4) by ring, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 4)]; ring
  have htri : (5 / 4 : ℝ) ≤ |x - 1 / 4| + |x + 1| := by
    calc
      (5 / 4 : ℝ) = |(1 / 4 - x) + (x + 1)| := by
        rw [show (1 / 4 - x) + (x + 1) = (5 / 4 : ℝ) by ring]; norm_num
      _ ≤ |1 / 4 - x| + |x + 1| := abs_add_le _ _
      _ = |x - 1 / 4| + |x + 1| := by rw [abs_sub_comm]
  linarith [abs_pos.mpr (show x + 1 ≠ 0 by intro h0; exact hx (by linarith))]

/-- `-1` is a global minimizer of `aliasedObj` on `ℝ`. -/
theorem isMinOn_aliasedObj : IsMinOn aliasedObj Set.univ (-1) := by
  rw [isMinOn_iff]; intro x _
  rcases eq_or_ne x (-1) with rfl | hx
  · exact le_rfl
  · exact (aliasedObj_lt_of_ne hx).le

/-- Evaluating the true objective `aliasingObj` at the aliased minimizer `-1` yields `5 / 4`. -/
theorem aliasingObj_neg_one : aliasingObj (-1) = 5 / 4 := by rw [aliasingObj_def]; norm_num

/-- Strict suboptimality of the aliased minimizer `-1` on the true objective:
`aliasingObj (1 / 4) = 15 / 16 < 5 / 4 = aliasingObj (-1)`. -/
theorem aliasingObj_quarter_lt_neg_one : aliasingObj (1 / 4) < aliasingObj (-1) := by
  rw [aliasingObj_quarter, aliasingObj_neg_one]; norm_num

end Papers.arxiv_2302_02971
