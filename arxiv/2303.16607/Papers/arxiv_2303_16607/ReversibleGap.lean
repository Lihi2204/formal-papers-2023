module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seonwoo Kim, Federico Sau, "Spectral gap of
   the symmetric inclusion process", arXiv:2303.16607, https://arxiv.org/abs/2303.16607, DOI:
   https://doi.org/10.1214/24-aap2085. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.InteractingParticleSystem.JumpGenerator
public import PaperLib.Probability.MarkovChain.FiniteMixing
public import PaperLib.Analysis.Matrix.Interlacing
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Finite-State Reversible Jump Generators and Spectral Gap Inequalities

Reversible mean, variance, and Dirichlet form for finite-state continuous-time Markov jump
generators `ProbabilityTheory.jumpGenerator`, symmetrized negative generator `symmNegGen`,
variational spectral gap `revSpectralGap`, spectral characterization, and Courant–Fischer
comparison under standard Lean axioms.

## Main declarations

* `revMean`, `revVar`, `revDirichletForm`, `IsReversibleRate`.
* `symmNegGen`, `isHermitian_symmNegGen`, `posSemidef_symmNegGen`,
  `eigenvaluesInc_symmNegGen_zero_eq_zero`.
* `revSpectralGap`, `revSpectralGap_eq_eigenvaluesInc_one`,
  `exists_eigenfunction_revSpectralGap`, `revSpectralGap_pos_of_preconnected`.
* `eigenvaluesInc_symmNegGen_le_of_comparison`, `revSpectralGap_le_of_comparison`.
-/

public section

namespace Papers.arxiv_2303_16607

noncomputable section

open scoped BigOperators Matrix InnerProductSpace
open Finset Filter MeasureTheory ProbabilityTheory

/-! ### 1. Reversible mean, variance, Dirichlet form, and detailed balance -/

section ReversibleRate

variable {S : Type*}

/-- Bundle of reversibility hypotheses for a finite-state jump kernel `q` and positive weights `π`:
strict positivity of `π`, off-diagonal nonnegativity of `q`, and detailed balance. -/
def IsReversibleRate (q : S → S → ℝ) (π : S → ℝ) : Prop :=
  (∀ x, 0 < π x) ∧ HasNonnegOffDiag q ∧ (∀ x y : S, π x * q x y = π y * q y x)

/-- Definitional expansion of `IsReversibleRate`. -/
theorem isReversibleRate_def :
    IsReversibleRate (S := S) = fun q π ↦
      (∀ x, 0 < π x) ∧ HasNonnegOffDiag q ∧ (∀ x y : S, π x * q x y = π y * q y x) := by
  unfold IsReversibleRate; rfl

/-- Characterization of `IsReversibleRate`. -/
@[simp] theorem isReversibleRate_iff {q : S → S → ℝ} {π : S → ℝ} :
    IsReversibleRate q π ↔
      (∀ x, 0 < π x) ∧ HasNonnegOffDiag q ∧ (∀ x y : S, π x * q x y = π y * q y x) := by
  unfold IsReversibleRate; rfl

/-- Strict positivity of `π` from `IsReversibleRate q π`. -/
theorem IsReversibleRate.pos {q : S → S → ℝ} {π : S → ℝ} (hq : IsReversibleRate q π) (x : S) :
    0 < π x := (isReversibleRate_iff.mp hq).1 x

/-- Nonnegativity of `π` from `IsReversibleRate q π`. -/
theorem IsReversibleRate.nonneg {q : S → S → ℝ} {π : S → ℝ} (hq : IsReversibleRate q π) (x : S) :
    0 ≤ π x := (hq.pos x).le

/-- Off-diagonal nonnegativity of `q` from `IsReversibleRate q π`. -/
theorem IsReversibleRate.hasNonnegOffDiag {q : S → S → ℝ} {π : S → ℝ}
    (hq : IsReversibleRate q π) : HasNonnegOffDiag q := (isReversibleRate_iff.mp hq).2.1

/-- Detailed balance from `IsReversibleRate q π`. -/
theorem IsReversibleRate.detailedBalance {q : S → S → ℝ} {π : S → ℝ}
    (hq : IsReversibleRate q π) (x y : S) : π x * q x y = π y * q y x :=
  (isReversibleRate_iff.mp hq).2.2 x y

/-- Scaling positive weights by a positive scalar preserves `IsReversibleRate`. -/
theorem IsReversibleRate.smul_weights {q : S → S → ℝ} {π : S → ℝ} (hq : IsReversibleRate q π)
    {c : ℝ} (hc : 0 < c) : IsReversibleRate q (c • π) :=
  isReversibleRate_iff.mpr
    ⟨fun x ↦ mul_pos hc (hq.pos x), hq.hasNonnegOffDiag,
      fun x y ↦ by simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, hq.detailedBalance x y]⟩

end ReversibleRate

section Forms

variable {S : Type*} [Fintype S]

/-- Weighted expectation of `f` with respect to weights `π`. -/
def revMean (π f : S → ℝ) : ℝ := (∑ x : S, π x * f x) / (∑ x : S, π x)

/-- Definitional expansion of `revMean`. -/
theorem revMean_def :
    revMean (S := S) = fun π f ↦ (∑ x : S, π x * f x) / (∑ x : S, π x) := by
  unfold revMean; rfl

/-- Pointwise evaluation of `revMean`. -/
@[simp] theorem revMean_apply (π f : S → ℝ) :
    revMean π f = (∑ x : S, π x * f x) / (∑ x : S, π x) := by
  unfold revMean; rfl

/-- The weighted expectation of a constant function equals that constant when total mass is
nonzero. -/
theorem revMean_const {π : S → ℝ} (hπ : ∑ x : S, π x ≠ 0) (c : ℝ) :
    revMean π (fun _ ↦ c) = c := by
  rw [revMean_apply, ← sum_mul]
  exact mul_div_cancel_left₀ c hπ

/-- Scalar homogeneity of `revMean` in the observable. -/
theorem revMean_smul (π : S → ℝ) (c : ℝ) (f : S → ℝ) :
    revMean π (c • f) = c * revMean π f := by
  simp only [revMean_apply, Pi.smul_apply, smul_eq_mul]
  rw [show (∑ x : S, π x * (c * f x)) = c * ∑ x : S, π x * f x by
    rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring, mul_div_assoc]

/-- Additivity of `revMean` in the observable. -/
theorem revMean_add (π f g : S → ℝ) :
    revMean π (f + g) = revMean π f + revMean π g := by
  simp only [revMean_apply, Pi.add_apply, mul_add, sum_add_distrib, add_div]

/-- Subtraction linearity of `revMean` in the observable. -/
theorem revMean_sub (π f g : S → ℝ) :
    revMean π (f - g) = revMean π f - revMean π g := by
  simp only [revMean_apply, Pi.sub_apply, mul_sub, sum_sub_distrib, sub_div]

/-- When `∑ x, π x = 1`, `revMean π f` equals `∑ x, π x * f x`. -/
theorem revMean_eq_sum_of_sum_eq_one {π : S → ℝ} (hπ : ∑ x : S, π x = 1) (f : S → ℝ) :
    revMean π f = ∑ x : S, π x * f x := by
  rw [revMean_apply, hπ, div_one]

/-- Nonzero scaling of the weight vector leaves `revMean` invariant. -/
theorem revMean_smul_left {π : S → ℝ} {c : ℝ} (hc : c ≠ 0) (f : S → ℝ) :
    revMean (c • π) f = revMean π f := by
  simp only [revMean_apply, Pi.smul_apply, smul_eq_mul, mul_assoc, ← mul_sum]
  exact mul_div_mul_left _ _ hc

/-- Shifting an observable by a constant shifts `revMean` by that constant when total mass is
nonzero. -/
theorem revMean_add_const {π : S → ℝ} (hπ : ∑ x : S, π x ≠ 0) (f : S → ℝ) (c : ℝ) :
    revMean π (fun x ↦ f x + c) = revMean π f + c := by
  change revMean π (f + fun _ ↦ c) = revMean π f + c
  rw [revMean_add, revMean_const hπ]

/-- Weighted variance of `f` with respect to `π`. -/
def revVar (π f : S → ℝ) : ℝ :=
  l2Inner π (fun x ↦ f x - revMean π f) (fun x ↦ f x - revMean π f)

/-- Definitional expansion of `revVar`. -/
theorem revVar_def :
    revVar (S := S) =
      fun π f ↦ l2Inner π (fun x ↦ f x - revMean π f) (fun x ↦ f x - revMean π f) := by
  unfold revVar; rfl

/-- Pointwise evaluation of `revVar`. -/
@[simp] theorem revVar_apply (π f : S → ℝ) :
    revVar π f = l2Inner π (fun x ↦ f x - revMean π f) (fun x ↦ f x - revMean π f) := by
  unfold revVar; rfl

/-- Nonnegativity of `revVar` for nonnegative weights `π`. -/
theorem revVar_nonneg {π : S → ℝ} (hπ : ∀ x, 0 ≤ π x) (f : S → ℝ) : 0 ≤ revVar π f :=
  l2Inner_self_nonneg hπ _

/-- Second-moment identity `Var_π(f) = ⟨f, f⟩_π - (∑ x, π x) * (revMean π f) ^ 2`. -/
theorem revVar_eq_l2Inner_sub (π f : S → ℝ) :
    revVar π f = l2Inner π f f - (∑ x : S, π x) * (revMean π f) ^ 2 := by
  set Z : ℝ := ∑ x : S, π x
  set m : ℝ := revMean π f
  have hexp : revVar π f =
      l2Inner π f f - 2 * m * (∑ x : S, π x * f x) + m ^ 2 * Z := by
    simp only [revVar_apply, l2Inner_def, Z, m]
    calc ∑ x : S, π x * ((f x - revMean π f) * (f x - revMean π f))
        = ∑ x : S, (π x * (f x * f x) - 2 * revMean π f * (π x * f x) +
            revMean π f ^ 2 * π x) := sum_congr rfl fun _ _ ↦ by ring
      _ = (∑ x : S, π x * (f x * f x)) -
            2 * revMean π f * (∑ x : S, π x * f x) +
            revMean π f ^ 2 * (∑ x : S, π x) := by
          simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum]
  by_cases hZ : Z = 0
  · have hm : m = 0 := by simp [m, revMean_apply, Z, hZ]
    rw [hexp, hm, hZ]; ring
  · have hsum : ∑ x : S, π x * f x = Z * m := by
      simp only [m, revMean_apply, Z]
      rw [mul_comm, div_mul_cancel₀ _ hZ]
    rw [hexp, hsum]; ring

/-- When `revMean π f = 0`, `revVar π f` equals `l2Inner π f f`. -/
theorem revVar_eq_l2Inner_of_revMean_eq_zero {π f : S → ℝ} (hf : revMean π f = 0) :
    revVar π f = l2Inner π f f := by
  rw [revVar_eq_l2Inner_sub, hf]; ring

/-- For nonnegative weights, the variance is bounded above by the second moment. -/
theorem revVar_le_l2Inner {π : S → ℝ} (hπ : ∀ x, 0 ≤ π x) (f : S → ℝ) :
    revVar π f ≤ l2Inner π f f := by
  rw [revVar_eq_l2Inner_sub]
  have hZ : 0 ≤ ∑ x : S, π x := sum_nonneg fun x _ ↦ hπ x
  nlinarith [mul_nonneg hZ (sq_nonneg (revMean π f))]

/-- Weighted variance of any constant function is zero. -/
theorem revVar_const_eq_zero (π : S → ℝ) (c : ℝ) :
    revVar π (fun _ ↦ c) = 0 := by
  rw [revVar_eq_l2Inner_sub]
  by_cases hπ : ∑ x : S, π x = 0
  · simp [l2Inner_def, ← sum_mul, hπ]
  · rw [revMean_const hπ]
    simp only [l2Inner_def, ← sum_mul]; ring

/-- Quadratic homogeneity of `revVar` in the observable. -/
theorem revVar_smul (π : S → ℝ) (c : ℝ) (f : S → ℝ) :
    revVar π (c • f) = c ^ 2 * revVar π f := by
  simp only [revVar_apply, l2Inner_def, Pi.smul_apply, smul_eq_mul, revMean_smul]
  rw [mul_sum]; refine sum_congr rfl fun _ _ ↦ by ring

/-- Shifting an observable by a constant leaves `revVar` unchanged when total mass is nonzero. -/
theorem revVar_add_const {π : S → ℝ} (hπ : ∑ x : S, π x ≠ 0) (f : S → ℝ) (c : ℝ) :
    revVar π (fun x ↦ f x + c) = revVar π f := by
  simp only [revVar_apply, revMean_add_const hπ, add_sub_add_right_eq_sub]

/-- Scaling the weight vector by `c` scales `revVar` by `c` for `c ≠ 0`. -/
theorem revVar_smul_left {π : S → ℝ} {c : ℝ} (hc : c ≠ 0) (f : S → ℝ) :
    revVar (c • π) f = c * revVar π f := by
  simp only [revVar_apply, l2Inner_def, revMean_smul_left hc, Pi.smul_apply, smul_eq_mul,
    mul_assoc, ← mul_sum]

/-- For strictly positive weights `π`, `revVar π f > 0` if and only if `f` is nonconstant. -/
theorem revVar_pos_iff {π : S → ℝ} (hπ : ∀ x, 0 < π x) (f : S → ℝ) :
    0 < revVar π f ↔ ∃ x y : S, f x ≠ f y := by
  constructor
  · intro hpos
    by_contra hconst
    push Not at hconst
    by_cases hne : Nonempty S
    · obtain ⟨x₀⟩ := hne
      have hfeq : f = fun _ ↦ f x₀ := funext fun x ↦ hconst x x₀
      rw [hfeq, revVar_const_eq_zero] at hpos
      exact lt_irrefl 0 hpos
    · rw [not_nonempty_iff] at hne
      have hz : revVar π f = 0 := by simp [revVar_apply, l2Inner_def]
      linarith
  · rintro ⟨x, y, hxy⟩
    refine lt_of_le_of_ne (revVar_nonneg (fun z ↦ (hπ z).le) f) ?_
    intro h0
    rw [revVar_apply, l2Inner_def, eq_comm,
      sum_eq_zero_iff_of_nonneg fun z _ ↦ mul_nonneg (hπ z).le (mul_self_nonneg _)] at h0
    have hx := mul_self_eq_zero.mp ((mul_eq_zero.mp (h0 x (mem_univ x))).resolve_left (hπ x).ne')
    have hy := mul_self_eq_zero.mp ((mul_eq_zero.mp (h0 y (mem_univ y))).resolve_left (hπ y).ne')
    exact hxy (by linarith)

/-- For strictly positive weights `π`, `revVar π f = 0` if and only if `f` is constant. -/
theorem revVar_eq_zero_iff {π : S → ℝ} (hπ : ∀ x, 0 < π x) (f : S → ℝ) :
    revVar π f = 0 ↔ ∀ x y : S, f x = f y := by
  have hiff := not_congr (revVar_pos_iff hπ f)
  push Not at hiff
  constructor
  · intro h0; exact hiff.mp h0.le
  · intro hc; exact le_antisymm (hiff.mpr hc) (revVar_nonneg (fun z ↦ (hπ z).le) f)

/-- Reversible Dirichlet form `ℰ_{q,π}(f) = ⟨f, -L_q f⟩_π`. -/
def revDirichletForm (q : S → S → ℝ) (π f : S → ℝ) : ℝ :=
  l2Inner π f (-jumpGenerator q f)

/-- Definitional expansion of `revDirichletForm`. -/
theorem revDirichletForm_def :
    revDirichletForm (S := S) = fun q π f ↦ l2Inner π f (-jumpGenerator q f) := by
  unfold revDirichletForm; rfl

/-- Pointwise evaluation of `revDirichletForm`. -/
@[simp] theorem revDirichletForm_apply (q : S → S → ℝ) (π f : S → ℝ) :
    revDirichletForm q π f = l2Inner π f (-jumpGenerator q f) := by
  unfold revDirichletForm; rfl

/-- Under detailed balance, `ℰ_{q,π}(f) = ½ ∑_{x,y} π(x) q(x,y) (f(x) - f(y))²`. -/
theorem revDirichletForm_eq_half_sum {q : S → S → ℝ} {π : S → ℝ}
    (hrev : ∀ x y : S, π x * q x y = π y * q y x) (f : S → ℝ) :
    revDirichletForm q π f = (1 / 2 : ℝ) * ∑ x : S, ∑ y : S, π x * q x y * (f x - f y) ^ 2 := by
  have h1 : revDirichletForm q π f = ∑ x : S, ∑ y : S, π x * q x y * (f x * (f x - f y)) := by
    simp only [revDirichletForm_apply, l2Inner_def, Pi.neg_apply, jumpGenerator_apply]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [← sum_neg_distrib, mul_sum, mul_sum]
    exact sum_congr rfl fun y _ ↦ by ring
  have h2 : revDirichletForm q π f = ∑ x : S, ∑ y : S, π x * q x y * (f y * (f y - f x)) := by
    rw [h1, sum_comm]
    refine sum_congr rfl fun y _ ↦ sum_congr rfl fun x _ ↦ ?_
    rw [← hrev y x]
  have hsum : ∑ x : S, ∑ y : S, π x * q x y * (f x - f y) ^ 2 =
      2 * revDirichletForm q π f := by
    calc ∑ x : S, ∑ y : S, π x * q x y * (f x - f y) ^ 2
        = ∑ x : S, ∑ y : S,
            (π x * q x y * (f x * (f x - f y)) + π x * q x y * (f y * (f y - f x))) := by
          refine sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ by ring
      _ = (∑ x : S, ∑ y : S, π x * q x y * (f x * (f x - f y))) +
            (∑ x : S, ∑ y : S, π x * q x y * (f y * (f y - f x))) := by
          simp only [sum_add_distrib]
      _ = 2 * revDirichletForm q π f := by rw [← h1, ← h2]; ring
  linarith

/-- Nonnegativity of `revDirichletForm` under off-diagonal nonnegativity, nonnegative weights,
and detailed balance. -/
theorem revDirichletForm_nonneg {q : S → S → ℝ} {π : S → ℝ} (hq : HasNonnegOffDiag q)
    (hπ : ∀ x, 0 ≤ π x) (hrev : ∀ x y : S, π x * q x y = π y * q y x) (f : S → ℝ) :
    0 ≤ revDirichletForm q π f := by
  rw [revDirichletForm_eq_half_sum hrev]
  refine mul_nonneg (by norm_num) (sum_nonneg fun x _ ↦ sum_nonneg fun y _ ↦ ?_)
  by_cases hxy : x = y
  · subst hxy; simp
  · exact mul_nonneg (mul_nonneg (hπ x) (hq hxy)) (sq_nonneg _)

/-- Quadratic homogeneity of `revDirichletForm` in the observable. -/
theorem revDirichletForm_smul (q : S → S → ℝ) (π : S → ℝ) (c : ℝ) (f : S → ℝ) :
    revDirichletForm q π (c • f) = c ^ 2 * revDirichletForm q π f := by
  simp only [revDirichletForm_apply, l2Inner_def, Pi.neg_apply, jumpGenerator_smul, Pi.smul_apply,
    smul_eq_mul, mul_sum]
  exact sum_congr rfl fun _ _ ↦ by ring

/-- Shifting an observable by a constant preserves `revDirichletForm` under detailed balance. -/
theorem revDirichletForm_add_const {q : S → S → ℝ} {π : S → ℝ}
    (hrev : ∀ x y : S, π x * q x y = π y * q y x) (f : S → ℝ) (c : ℝ) :
    revDirichletForm q π (fun x ↦ f x + c) = revDirichletForm q π f := by
  rw [revDirichletForm_eq_half_sum hrev, revDirichletForm_eq_half_sum hrev]
  simp only [add_sub_add_right_eq_sub]

/-- Scaling the weight vector by `c` scales `revDirichletForm` by `c`. -/
theorem revDirichletForm_smul_left (q : S → S → ℝ) (c : ℝ) (π f : S → ℝ) :
    revDirichletForm q (c • π) f = c * revDirichletForm q π f := by
  simp only [revDirichletForm_apply, l2Inner_def, Pi.smul_apply, smul_eq_mul, mul_assoc,
    ← mul_sum]

/-- Edgewise monotonicity of `revDirichletForm` under detailed balance. -/
theorem revDirichletForm_mono {q₁ q₂ : S → S → ℝ} {π₁ π₂ : S → ℝ}
    (hrev₁ : ∀ x y : S, π₁ x * q₁ x y = π₁ y * q₁ y x)
    (hrev₂ : ∀ x y : S, π₂ x * q₂ x y = π₂ y * q₂ y x)
    (hle : ∀ x y : S, x ≠ y → π₁ x * q₁ x y ≤ π₂ x * q₂ x y) (f : S → ℝ) :
    revDirichletForm q₁ π₁ f ≤ revDirichletForm q₂ π₂ f := by
  rw [revDirichletForm_eq_half_sum hrev₁, revDirichletForm_eq_half_sum hrev₂]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun x _ ↦ sum_le_sum fun y _ ↦ ?_) (by norm_num)
  by_cases hxy : x = y
  · subst hxy; simp
  · exact mul_le_mul_of_nonneg_right (hle x y hxy) (sq_nonneg _)

/-- Upper-bound characterization of `revDirichletForm` under detailed balance. -/
theorem revDirichletForm_le_iff {q : S → S → ℝ} {π : S → ℝ}
    (hrev : ∀ x y : S, π x * q x y = π y * q y x) (f : S → ℝ) (r : ℝ) :
    revDirichletForm q π f ≤ r ↔
      (1 / 2 : ℝ) * ∑ x : S, ∑ y : S, π x * q x y * (f x - f y) ^ 2 ≤ r := by
  rw [revDirichletForm_eq_half_sum hrev]

/-- Self-adjointness of `jumpGenerator q` with respect to `l2Inner π` under detailed balance. -/
theorem l2Inner_jumpGenerator_comm {q : S → S → ℝ} {π : S → ℝ}
    (hrev : ∀ x y : S, π x * q x y = π y * q y x) (f g : S → ℝ) :
    l2Inner π f (jumpGenerator q g) = l2Inner π (jumpGenerator q f) g := by
  simp only [l2Inner_def, jumpGenerator_apply, mul_sum, sum_mul]
  have hsum : ∑ x : S, ∑ y : S, π x * (f x * (q x y * (g y - g x))) =
      ∑ x : S, ∑ y : S, π x * (q x y * (f y - f x) * g x) := by
    calc ∑ x : S, ∑ y : S, π x * (f x * (q x y * (g y - g x)))
        = (∑ x : S, ∑ y : S, π x * q x y * (f x * g y)) -
            (∑ x : S, ∑ y : S, π x * q x y * (f x * g x)) := by
          rw [← sum_sub_distrib]
          refine sum_congr rfl fun x _ ↦ by
            rw [← sum_sub_distrib]; exact sum_congr rfl fun y _ ↦ by ring
      _ = (∑ y : S, ∑ x : S, π y * q y x * (f x * g y)) -
            (∑ x : S, ∑ y : S, π x * q x y * (f x * g x)) := by
          congr 1; rw [sum_comm]
          exact sum_congr rfl fun y _ ↦ sum_congr rfl fun x _ ↦ by rw [hrev x y]
      _ = ∑ x : S, ∑ y : S, π x * (q x y * (f y - f x) * g x) := by
          rw [← sum_sub_distrib]
          refine sum_congr rfl fun x _ ↦ by
            rw [← sum_sub_distrib]; exact sum_congr rfl fun y _ ↦ by ring
  simpa only [← mul_assoc] using hsum

/-- Symmetry of `-jumpGenerator q` with respect to `l2Inner π` under detailed balance. -/
theorem l2Inner_neg_jumpGenerator_comm {q : S → S → ℝ} {π : S → ℝ}
    (hrev : ∀ x y : S, π x * q x y = π y * q y x) (f g : S → ℝ) :
    l2Inner π f (-jumpGenerator q g) = l2Inner π (-jumpGenerator q f) g := by
  simp only [l2Inner_def, Pi.neg_apply, mul_neg, neg_mul, sum_neg_distrib]
  exact congrArg Neg.neg (l2Inner_jumpGenerator_comm hrev f g)

/-- Under detailed balance, `∑ x, π x * jumpGenerator q g x = 0` for every observable `g`. -/
theorem sum_mul_jumpGenerator_eq_zero {q : S → S → ℝ} {π : S → ℝ}
    (hrev : ∀ x y : S, π x * q x y = π y * q y x) (g : S → ℝ) :
    ∑ x : S, π x * jumpGenerator q g x = 0 := by
  have h := l2Inner_jumpGenerator_comm hrev (fun _ ↦ 1) g
  simp only [l2Inner_def, one_mul, jumpGenerator_const_apply] at h
  simpa using h

/-- Bridge from `IsReversibleRate` (with `IsProbDist π`) to `ProbabilityTheory.IsJumpReversible`
on the induced finite probability measure `hπ.toPMF.toMeasure`. -/
theorem IsReversibleRate.isJumpReversible [MeasurableSpace S] [MeasurableSingletonClass S]
    {q : S → S → ℝ} {π : S → ℝ} (hq : IsReversibleRate q π) (hπ : IsProbDist π) :
    IsJumpReversible hπ.toPMF.toMeasure q := by
  intro x y _
  have hx : hπ.toPMF.toMeasure.real {x} = π x := by
    rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x),
      IsProbDist.toPMF_apply, ENNReal.toReal_ofReal (hπ.nonneg x)]
  have hy : hπ.toPMF.toMeasure.real {y} = π y := by
    rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton y),
      IsProbDist.toPMF_apply, ENNReal.toReal_ofReal (hπ.nonneg y)]
  rw [hx, hy]
  exact hq.detailedBalance x y

/-- Under `IsReversibleRate q π` and positive off-diagonal connectedness,
`revDirichletForm q π f = 0` if and only if `f` is constant. -/
theorem revDirichletForm_eq_zero_iff {q : S → S → ℝ} {π : S → ℝ} (hq : IsReversibleRate q π)
    (hconn : (SimpleGraph.fromRel fun x y : S ↦ x ≠ y ∧ 0 < q x y).Preconnected)
    (f : S → ℝ) : revDirichletForm q π f = 0 ↔ ∀ x y : S, f x = f y := by
  constructor
  · intro h0
    rw [revDirichletForm_eq_half_sum hq.detailedBalance, mul_eq_zero,
      or_iff_right (by norm_num : (1 / 2 : ℝ) ≠ 0)] at h0
    have hterm : ∀ x y : S, x ≠ y → 0 < q x y → f x = f y := fun x y hxy hqxy ↦ by
      have hsub := (sum_eq_zero_iff_of_nonneg fun u _ ↦ sum_nonneg fun v _ ↦ by
        by_cases huv : u = v
        · subst huv; simp
        · exact mul_nonneg (mul_nonneg (hq.nonneg u) (hq.hasNonnegOffDiag huv)) (sq_nonneg _)).mp
        h0 x (mem_univ x)
      have hxy0 := (sum_eq_zero_iff_of_nonneg fun v _ ↦ by
        by_cases hxv : x = v
        · subst hxv; simp
        · exact mul_nonneg (mul_nonneg (hq.nonneg x) (hq.hasNonnegOffDiag hxv)) (sq_nonneg _)).mp
        hsub y (mem_univ y)
      have hsq : (f x - f y) ^ 2 = 0 :=
        (mul_eq_zero.mp hxy0).resolve_left (mul_pos (hq.pos x) hqxy).ne'
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    have hadj : ∀ {u v : S},
        (SimpleGraph.fromRel fun a b : S ↦ a ≠ b ∧ 0 < q a b).Adj u v → f u = f v := by
      intro u v huv
      rw [SimpleGraph.fromRel_adj] at huv
      rcases huv.2 with ⟨hne, hqpos⟩ | ⟨hne, hqpos⟩
      · exact hterm u v hne hqpos
      · have hqvu : 0 < q u v := by
          have hdb := hq.detailedBalance u v
          have hpos : 0 < π v * q v u := mul_pos (hq.pos v) hqpos
          rw [← hdb] at hpos
          exact (mul_pos_iff_of_pos_left (hq.pos u)).mp hpos
        exact hterm u v hne.symm hqvu
    intro x y
    obtain ⟨w⟩ := hconn x y
    induction w with
    | nil => rfl
    | cons h _ ih => exact (hadj h).trans ih
  · intro hc
    rw [revDirichletForm_eq_half_sum hq.detailedBalance]
    exact mul_eq_zero_of_right _ (sum_eq_zero fun x _ ↦ sum_eq_zero fun y _ ↦ by
      rw [hc x y, sub_self, sq, mul_zero, mul_zero])

end Forms

/-! ### 2. Symmetrized negative generator `-L_q` and spectral positivity -/

section SymmNegGen

variable {S : Type*} [Fintype S]

/-- Symmetrized negative generator `-(diag(√π) Q_q diag(√π)⁻¹)`. -/
def symmNegGen (q : S → S → ℝ) (π : S → ℝ) : Matrix S S ℝ :=
  -Matrix.symmetrizedMarkov (jumpRateMatrix q) π

/-- Definitional expansion of `symmNegGen`. -/
theorem symmNegGen_def :
    symmNegGen (S := S) = fun q π ↦ -Matrix.symmetrizedMarkov (jumpRateMatrix q) π := by
  unfold symmNegGen; rfl

/-- Entrywise evaluation of `symmNegGen`. -/
@[simp] theorem symmNegGen_apply (q : S → S → ℝ) (π : S → ℝ) (x y : S) :
    symmNegGen q π x y = -(√(π x) * jumpRateMatrix q x y / √(π y)) := by
  unfold symmNegGen; simp [Matrix.symmetrizedMarkov_apply]

/-- Symmetry of `symmNegGen q π` under detailed balance and strict positivity of `π`. -/
theorem isSymm_symmNegGen {q : S → S → ℝ} {π : S → ℝ} (hq : IsReversibleRate q π) :
    (symmNegGen q π).IsSymm := by
  have hrevQ : IsReversibleMeasure (jumpRateMatrix q) π := fun x y ↦ by
    by_cases hxy : x = y
    · subst hxy; rfl
    · rw [jumpRateMatrix_of_ne q hxy, jumpRateMatrix_of_ne q (Ne.symm hxy)]
      exact hq.detailedBalance x y
  rw [symmNegGen_def]
  exact (Matrix.isSymm_symmetrizedMarkov hrevQ hq.pos).neg

/-- `symmNegGen q π` is Hermitian under `IsReversibleRate q π`. -/
theorem isHermitian_symmNegGen {q : S → S → ℝ} {π : S → ℝ} (hq : IsReversibleRate q π) :
    (symmNegGen q π).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_symmNegGen hq)

/-- Action of `symmNegGen q π` on `√π * f` corresponds to `-jumpGenerator q f`. -/
theorem symmNegGen_mulVec_sqrt {q : S → S → ℝ} {π : S → ℝ} (hπ : ∀ x, 0 < π x) (f : S → ℝ) :
    symmNegGen q π *ᵥ (fun x ↦ √(π x) * f x) = fun x ↦ √(π x) * (-jumpGenerator q f x) := by
  ext x
  simp only [Matrix.mulVec, dotProduct, symmNegGen_apply, neg_mul, sum_neg_distrib,
    mul_neg, neg_inj]
  calc ∑ y : S, √(π x) * jumpRateMatrix q x y / √(π y) * (√(π y) * f y)
      = ∑ y : S, √(π x) * (jumpRateMatrix q x y * f y) := by
        refine sum_congr rfl fun y _ ↦ ?_
        have hsy : √(π y) ≠ 0 := (Real.sqrt_pos.mpr (hπ y)).ne'
        field_simp [hsy]
    _ = √(π x) * (jumpRateMatrix q *ᵥ f) x := by
        rw [← mul_sum, Matrix.mulVec, dotProduct]
    _ = √(π x) * jumpGenerator q f x := by rw [jumpRateMatrix_mulVec_apply]

/-- `symmNegGen q π` annihilates the square-root invariant vector `√π`. -/
theorem symmNegGen_mulVec_sqrt_eq_zero {q : S → S → ℝ} {π : S → ℝ} (hπ : ∀ x, 0 < π x) :
    symmNegGen q π *ᵥ (fun x ↦ √(π x)) = 0 := by
  have h := symmNegGen_mulVec_sqrt (q := q) hπ (fun _ ↦ 1)
  ext x
  simpa only [mul_one, jumpGenerator_const_apply, neg_zero, mul_zero, Pi.zero_apply] using
    congrFun h x

/-- Quadratic form of `symmNegGen q π` at `√π * f` equals `revDirichletForm q π f`. -/
theorem revDirichletForm_eq_dotProduct_symmNegGen {q : S → S → ℝ} {π : S → ℝ}
    (hπ : ∀ x, 0 < π x) (f : S → ℝ) :
    revDirichletForm q π f =
      (fun x ↦ √(π x) * f x) ⬝ᵥ (symmNegGen q π *ᵥ (fun x ↦ √(π x) * f x)) := by
  rw [symmNegGen_mulVec_sqrt hπ f, dotProduct, revDirichletForm_apply, l2Inner_def]
  refine sum_congr rfl fun x _ ↦ ?_
  calc π x * (f x * (-jumpGenerator q f) x)
      = (√(π x) * √(π x)) * (f x * -jumpGenerator q f x) := by
        rw [Real.mul_self_sqrt (hπ x).le]; rfl
    _ = (√(π x) * f x) * (√(π x) * -jumpGenerator q f x) := by ring

/-- `symmNegGen q π` is positive semidefinite under `IsReversibleRate q π`. -/
theorem posSemidef_symmNegGen {q : S → S → ℝ} {π : S → ℝ}
    (hq : IsReversibleRate q π) : (symmNegGen q π).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_symmNegGen hq) fun x ↦ ?_
  set f : S → ℝ := fun y ↦ x y / √(π y)
  have hx : x = fun y ↦ √(π y) * f y := funext fun y ↦ by
    simp only [f]
    exact (mul_div_cancel₀ _ (Real.sqrt_pos.mpr (hq.pos y)).ne').symm
  simp only [star_trivial]
  rw [hx, ← revDirichletForm_eq_dotProduct_symmNegGen hq.pos f]
  exact revDirichletForm_nonneg hq.hasNonnegOffDiag hq.nonneg hq.detailedBalance f

/-- Rayleigh quotient of `symmNegGen q π` at `√π * f` equals `ℰ_{q,π}(f) / ⟨f, f⟩_π`. -/
theorem rayleighQuotient_symmNegGen_eq {q : S → S → ℝ} {π : S → ℝ}
    (hπ : ∀ x, 0 < π x) (f : S → ℝ) :
    Matrix.rayleighQuotient (symmNegGen q π) (fun x ↦ √(π x) * f x) =
      revDirichletForm q π f / l2Inner π f f := by
  rw [Matrix.rayleighQuotient_def, ← revDirichletForm_eq_dotProduct_symmNegGen hπ f]
  congr 1
  simp only [dotProduct, l2Inner_def]
  refine sum_congr rfl fun x _ ↦ ?_
  calc (√(π x) * f x) * (√(π x) * f x)
      = (√(π x) * √(π x)) * (f x * f x) := by ring
    _ = π x * (f x * f x) := by rw [Real.mul_self_sqrt (hπ x).le]

/-- The smallest ascending eigenvalue of `symmNegGen q π` is `0` on any nonempty finite space. -/
theorem eigenvaluesInc_symmNegGen_zero_eq_zero [DecidableEq S] [Nonempty S]
    {q : S → S → ℝ} {π : S → ℝ} (hq : IsReversibleRate q π) :
    (isHermitian_symmNegGen hq).eigenvaluesInc ⟨0, Fintype.card_pos⟩ = 0 := by
  have hge : 0 ≤ (isHermitian_symmNegGen hq).eigenvaluesInc ⟨0, Fintype.card_pos⟩ :=
    (posSemidef_symmNegGen hq).eigenvaluesInc_nonneg _
  set v : S → ℝ := fun x ↦ √(π x)
  have hv0 : v ≠ 0 := fun h ↦ by
    obtain ⟨x₀⟩ := ‹Nonempty S›
    have hx := congrFun h x₀
    simp only [v, Pi.zero_apply] at hx
    exact (Real.sqrt_pos.mpr (hq.pos x₀)).ne' hx
  have hray : Matrix.rayleighQuotient (symmNegGen q π) v = 0 := by
    rw [Matrix.rayleighQuotient_def, symmNegGen_mulVec_sqrt_eq_zero hq.pos, dotProduct_zero,
      zero_div]
  have hle := (isHermitian_symmNegGen hq).eigenvaluesInc_zero_le_rayleighQuotient hv0
  rw [hray] at hle
  exact le_antisymm hle hge

end SymmNegGen

/-! ### 3. Variational spectral gap and spectral characterization -/

section SpectralGap

variable {S : Type*} [Fintype S]

/-- Variational spectral gap `γ(q, π) = inf_{f ≠ const} ℰ_{q,π}(f) / Var_π(f)`. -/
def revSpectralGap (q : S → S → ℝ) (π : S → ℝ) : ℝ :=
  sInf {r : ℝ | ∃ f : S → ℝ, (∃ x y : S, f x ≠ f y) ∧ r = revDirichletForm q π f / revVar π f}

/-- Definitional expansion of `revSpectralGap`. -/
theorem revSpectralGap_def :
    revSpectralGap (S := S) = fun q π ↦
      sInf {r : ℝ | ∃ f : S → ℝ, (∃ x y : S, f x ≠ f y) ∧
        r = revDirichletForm q π f / revVar π f} := by
  unfold revSpectralGap; rfl

/-- Nonnegativity of `revSpectralGap` for reversible rates. -/
theorem revSpectralGap_nonneg {q : S → S → ℝ} {π : S → ℝ} (hq : IsReversibleRate q π) :
    0 ≤ revSpectralGap q π := by
  rw [revSpectralGap_def]
  refine Real.sInf_nonneg fun r ⟨f, _, hr⟩ ↦ hr ▸ div_nonneg
    (revDirichletForm_nonneg hq.hasNonnegOffDiag hq.nonneg hq.detailedBalance f)
    (revVar_nonneg hq.nonneg f)

/-- On a subsingleton state space, `revSpectralGap` is `0`. -/
theorem revSpectralGap_eq_zero_of_subsingleton [Subsingleton S]
    (q : S → S → ℝ) (π : S → ℝ) : revSpectralGap q π = 0 := by
  rw [revSpectralGap_def]
  dsimp only
  have hempty :
      {r : ℝ | ∃ f : S → ℝ, (∃ x y : S, f x ≠ f y) ∧
        r = revDirichletForm q π f / revVar π f} = ∅ :=
    Set.eq_empty_of_forall_notMem fun _ ⟨f, ⟨x, y, hxy⟩, _⟩ ↦
      hxy (congrArg f (Subsingleton.elim x y))
  rw [hempty, Real.sInf_empty]

/-- Poincaré inequality: `revSpectralGap q π * revVar π f ≤ revDirichletForm q π f` for all `f`. -/
theorem revSpectralGap_mul_revVar_le {q : S → S → ℝ} {π : S → ℝ}
    (hq : IsReversibleRate q π) (f : S → ℝ) :
    revSpectralGap q π * revVar π f ≤ revDirichletForm q π f := by
  by_cases hf : ∃ x y : S, f x ≠ f y
  · have hpos : 0 < revVar π f := (revVar_pos_iff hq.pos f).mpr hf
    have hbdd : BddBelow {r : ℝ | ∃ g : S → ℝ,
        (∃ x y : S, g x ≠ g y) ∧ r = revDirichletForm q π g / revVar π g} :=
      ⟨0, fun _ ⟨g, _, hr⟩ ↦ hr ▸ div_nonneg
        (revDirichletForm_nonneg hq.hasNonnegOffDiag hq.nonneg hq.detailedBalance g)
        (revVar_nonneg hq.nonneg g)⟩
    have hle : revSpectralGap q π ≤ revDirichletForm q π f / revVar π f := by
      rw [revSpectralGap_def]
      exact csInf_le hbdd ⟨f, hf, rfl⟩
    exact (le_div_iff₀ hpos).mp hle
  · push Not at hf
    rw [(revVar_eq_zero_iff hq.pos f).mpr hf, mul_zero]
    exact revDirichletForm_nonneg hq.hasNonnegOffDiag hq.nonneg hq.detailedBalance f

/-- Any nonconstant test function yields an upper bound on `revSpectralGap`. -/
theorem revSpectralGap_le_div {q : S → S → ℝ} {π : S → ℝ} (hq : IsReversibleRate q π)
    {f : S → ℝ} (hf : ∃ x y : S, f x ≠ f y) :
    revSpectralGap q π ≤ revDirichletForm q π f / revVar π f := by
  have hpos : 0 < revVar π f := (revVar_pos_iff hq.pos f).mpr hf
  exact (le_div_iff₀ hpos).mpr (revSpectralGap_mul_revVar_le hq f)

/-- On a nontrivial space, a Poincaré constant `c` lower bounds `revSpectralGap q π`. -/
theorem le_revSpectralGap [Nontrivial S] {q : S → S → ℝ} {π : S → ℝ}
    (hπ : ∀ x, 0 < π x) {c : ℝ}
    (h : ∀ f : S → ℝ, c * revVar π f ≤ revDirichletForm q π f) :
    c ≤ revSpectralGap q π := by
  classical
  obtain ⟨a, b, hab⟩ := exists_pair_ne S
  let f₀ : S → ℝ := fun z ↦ if z = a then 1 else 0
  have hf₀ : ∃ x y : S, f₀ x ≠ f₀ y := ⟨a, b, by simp [f₀, hab.symm]⟩
  rw [revSpectralGap_def]
  refine le_csInf ⟨_, f₀, hf₀, rfl⟩ ?_
  rintro _ ⟨f, hf, rfl⟩
  exact (le_div_iff₀ ((revVar_pos_iff hπ f).mpr hf)).mpr (h f)

/-- Characterization of lower bounds on `revSpectralGap` via the Poincaré inequality. -/
theorem le_revSpectralGap_iff [Nontrivial S] {q : S → S → ℝ} {π : S → ℝ}
    (hq : IsReversibleRate q π) {c : ℝ} :
    c ≤ revSpectralGap q π ↔ ∀ f : S → ℝ, c * revVar π f ≤ revDirichletForm q π f :=
  ⟨fun hc f ↦ (mul_le_mul_of_nonneg_right hc (revVar_nonneg hq.nonneg f)).trans
    (revSpectralGap_mul_revVar_le hq f), le_revSpectralGap hq.pos⟩

/-- Positive scaling of the weights leaves `revSpectralGap` invariant. -/
theorem revSpectralGap_invariant_smul {c : ℝ} (hc : 0 < c) (q : S → S → ℝ) (π : S → ℝ) :
    revSpectralGap q (c • π) = revSpectralGap q π := by
  rw [revSpectralGap_def]
  dsimp only
  congr 1; ext r; simp only [Set.mem_ofPred_eq]
  refine exists_congr fun f ↦ and_congr_right fun _ ↦ ?_
  rw [revDirichletForm_smul_left, revVar_smul_left hc.ne', mul_div_mul_left _ _ hc.ne']

/-- Spectral characterization of `revSpectralGap` together with an explicit mean-zero
eigenfunction witness for the second smallest eigenvalue of `symmNegGen q π`. -/
private theorem spectral_gap_and_eigenfunction [DecidableEq S] [Nontrivial S]
    {q : S → S → ℝ} {π : S → ℝ} (hq : IsReversibleRate q π) :
    let lam₁ := (isHermitian_symmNegGen hq).eigenvaluesInc ⟨1, Fintype.one_lt_card⟩
    revSpectralGap q π = lam₁ ∧
      ∃ ψ : S → ℝ, ψ ≠ 0 ∧ (∃ x y : S, ψ x ≠ ψ y) ∧ revMean π ψ = 0 ∧
        -jumpGenerator q ψ = lam₁ • ψ := by
  set M := symmNegGen q π
  set hM := isHermitian_symmNegGen hq
  set lam₁ : ℝ := hM.eigenvaluesInc ⟨1, Fintype.one_lt_card⟩
  set v₀ : S → ℝ := fun x ↦ √(π x)
  have hv₀_ne : v₀ ≠ 0 := fun h ↦ by
    obtain ⟨x₀⟩ := (inferInstance : Nonempty S)
    exact (Real.sqrt_pos.mpr (hq.pos x₀)).ne' (congrFun h x₀)
  have hv₀_ker : M *ᵥ v₀ = 0 := symmNegGen_mulVec_sqrt_eq_zero hq.pos
  have hv₀_dot : 0 < v₀ ⬝ᵥ v₀ := by
    obtain ⟨x₀⟩ := (inferInstance : Nonempty S)
    refine lt_of_lt_of_le (mul_pos (Real.sqrt_pos.mpr (hq.pos x₀))
      (Real.sqrt_pos.mpr (hq.pos x₀))) ?_
    exact single_le_sum (f := fun x ↦ v₀ x * v₀ x)
      (fun x _ ↦ mul_self_nonneg _) (mem_univ x₀)
  -- Lower bound `lam₁ ≤ revSpectralGap q π` via 2-dimensional Courant-Fischer subspaces.
  have hle : lam₁ ≤ revSpectralGap q π := by
    refine le_revSpectralGap hq.pos fun f ↦ ?_
    by_cases hf : ∃ x y : S, f x ≠ f y
    · set g : S → ℝ := fun x ↦ f x - revMean π f
      have hZ : ∑ x : S, π x ≠ 0 := by
        obtain ⟨x₀⟩ := (inferInstance : Nonempty S)
        exact ne_of_gt (lt_of_lt_of_le (hq.pos x₀)
          (single_le_sum (fun x _ ↦ hq.nonneg x) (mem_univ x₀)))
      have hg_mean : revMean π g = 0 := by
        change revMean π (f - fun _ ↦ revMean π f) = 0
        rw [revMean_sub, revMean_const hZ, sub_self]
      have hg_var : revVar π f = l2Inner π g g := by
        have h1 : revVar π f = revVar π g := by
          simpa only [g, sub_eq_add_neg] using (revVar_add_const hZ f (-revMean π f)).symm
        rw [h1, revVar_eq_l2Inner_of_revMean_eq_zero hg_mean]
      have hg_dir : revDirichletForm q π g = revDirichletForm q π f := by
        simpa only [g, sub_eq_add_neg] using
          revDirichletForm_add_const hq.detailedBalance f (-revMean π f)
      have hg_pos : 0 < l2Inner π g g := by
        rw [← hg_var]; exact (revVar_pos_iff hq.pos f).mpr hf
      set xg : S → ℝ := fun x ↦ √(π x) * g x
      have hxg_dot : 0 < xg ⬝ᵥ xg := by
        calc 0 < l2Inner π g g := hg_pos
          _ = xg ⬝ᵥ xg := by
              simp only [l2Inner_def, dotProduct, xg]
              refine sum_congr rfl fun x _ ↦ ?_
              calc π x * (g x * g x) = (√(π x) * √(π x)) * (g x * g x) := by
                    rw [Real.mul_self_sqrt (hq.nonneg x)]
                _ = (√(π x) * g x) * (√(π x) * g x) := by ring
      have hxg_ne : xg ≠ 0 := fun h ↦ by simp [h] at hxg_dot
      have h_orth : v₀ ⬝ᵥ xg = 0 := by
        calc v₀ ⬝ᵥ xg = ∑ x : S, π x * g x := by
              refine sum_congr rfl fun x _ ↦ ?_
              simp only [v₀, xg]
              calc √(π x) * (√(π x) * g x) = (√(π x) * √(π x)) * g x := by ring
                _ = π x * g x := by rw [Real.mul_self_sqrt (hq.nonneg x)]
          _ = (∑ x : S, π x) * revMean π g := by
              rw [revMean_apply, mul_div_cancel₀ _ hZ]
          _ = 0 := by rw [hg_mean, mul_zero]
      have hli : LinearIndependent ℝ ![v₀, xg] := by
        rw [Fintype.linearIndependent_iff]
        intro c hc i
        have hc0 : c 0 • v₀ + c 1 • xg = 0 := by
          simpa [Fin.sum_univ_two] using hc
        fin_cases i
        · have h0 := congrArg (dotProduct v₀) hc0
          rw [dotProduct_zero, dotProduct_add, dotProduct_smul, dotProduct_smul, h_orth,
            smul_zero, add_zero, smul_eq_mul] at h0
          exact (mul_eq_zero.mp h0).resolve_right hv₀_dot.ne'
        · have h1 := congrArg (dotProduct xg) hc0
          rw [dotProduct_zero, dotProduct_add, dotProduct_smul, dotProduct_smul,
            dotProduct_comm xg v₀, h_orth, smul_zero, zero_add, smul_eq_mul] at h1
          exact (mul_eq_zero.mp h1).resolve_right hxg_dot.ne'
      set F : Submodule ℝ (S → ℝ) := Submodule.span ℝ (Set.range ![v₀, xg])
      have hFdim : Module.finrank ℝ F = 2 := by
        rw [finrank_span_eq_card hli, Fintype.card_fin]
      have hv₀F : v₀ ∈ F := Submodule.subset_span ⟨0, rfl⟩
      have hxgF : xg ∈ F := Submodule.subset_span ⟨1, rfl⟩
      have hF_eq : ∀ z ∈ F, ∃ a b : ℝ, z = a • v₀ + b • xg := fun z hz ↦ by
        have hz' : z ∈ Submodule.span ℝ ({v₀, xg} : Set (S → ℝ)) := by
          change z ∈ Submodule.span ℝ (Set.range ![v₀, xg]) at hz
          rwa [show Set.range ![v₀, xg] = ({v₀, xg} : Set (S → ℝ)) by
            ext u; simp [or_comm]] at hz
        rw [Submodule.mem_span_pair] at hz'
        obtain ⟨a, b, rfl⟩ := hz'
        exact ⟨a, b, rfl⟩
      have hsup : Matrix.subspaceSupNonZero (Matrix.rayleighQuotient M) F ≤
          revDirichletForm q π f / revVar π f := by
        refine csSup_le ⟨_, v₀, hv₀F, hv₀_ne, rfl⟩ ?_
        rintro _ ⟨z, hzF, hz0, rfl⟩
        obtain ⟨a, b, rfl⟩ := hF_eq z hzF
        have hM_v₀ : M *ᵥ (a • v₀ + b • xg) = b • (M *ᵥ xg) := by
          rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hv₀_ker, smul_zero,
            zero_add]
        have hnum : (a • v₀ + b • xg) ⬝ᵥ (M *ᵥ (a • v₀ + b • xg)) =
            b ^ 2 * (xg ⬝ᵥ (M *ᵥ xg)) := by
          rw [hM_v₀, add_dotProduct, smul_dotProduct, smul_dotProduct, dotProduct_smul,
            dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
          have hcross : v₀ ⬝ᵥ (M *ᵥ xg) = 0 := by
            rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
              show Mᵀ = M from hM.isSymm.eq, hv₀_ker, zero_dotProduct]
          rw [hcross]; ring
        have hden : (a • v₀ + b • xg) ⬝ᵥ (a • v₀ + b • xg) =
            a ^ 2 * (v₀ ⬝ᵥ v₀) + b ^ 2 * (xg ⬝ᵥ xg) := by
          simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul]
          rw [dotProduct_comm xg v₀, h_orth]; ring
        rw [Matrix.rayleighQuotient_def, hnum, hden]
        by_cases hb : b = 0
        · subst hb; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul,
            zero_div]
          exact div_nonneg
            (revDirichletForm_nonneg hq.hasNonnegOffDiag hq.nonneg hq.detailedBalance f)
            (revVar_nonneg hq.nonneg f)
        · have hden_pos : 0 < a ^ 2 * (v₀ ⬝ᵥ v₀) + b ^ 2 * (xg ⬝ᵥ xg) :=
            add_pos_of_nonneg_of_pos (mul_nonneg (sq_nonneg a) hv₀_dot.le)
              (mul_pos (sq_pos_iff.mpr hb) hxg_dot)
          have hb_den : 0 < b ^ 2 * (xg ⬝ᵥ xg) := mul_pos (sq_pos_iff.mpr hb) hxg_dot
          have hdir_nn : 0 ≤ xg ⬝ᵥ (M *ᵥ xg) := by
            rw [← revDirichletForm_eq_dotProduct_symmNegGen hq.pos g]
            exact revDirichletForm_nonneg hq.hasNonnegOffDiag hq.nonneg hq.detailedBalance g
          calc (b ^ 2 * (xg ⬝ᵥ (M *ᵥ xg))) / (a ^ 2 * (v₀ ⬝ᵥ v₀) + b ^ 2 * (xg ⬝ᵥ xg))
              ≤ (b ^ 2 * (xg ⬝ᵥ (M *ᵥ xg))) / (b ^ 2 * (xg ⬝ᵥ xg)) := by
                exact div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg b) hdir_nn) hb_den
                  (le_add_of_nonneg_left (mul_nonneg (sq_nonneg a) hv₀_dot.le))
            _ = (xg ⬝ᵥ (M *ᵥ xg)) / (xg ⬝ᵥ xg) := mul_div_mul_left _ _ (pow_ne_zero 2 hb)
            _ = revDirichletForm q π g / l2Inner π g g := by
                rw [← Matrix.rayleighQuotient_def, rayleighQuotient_symmNegGen_eq hq.pos g]
            _ = revDirichletForm q π f / revVar π f := by rw [hg_dir, ← hg_var]
      have hbddM : BddBelow {r : ℝ | ∃ G : Submodule ℝ (S → ℝ),
          Module.finrank ℝ G = 2 ∧
            Matrix.subspaceSupNonZero (Matrix.rayleighQuotient M) G = r} := by
        obtain ⟨cM, hcM⟩ := hM.bddBelow_rayleighQuotient ⊤
        refine ⟨min cM 0, fun _ ⟨G, hG, hr⟩ ↦ hr ▸ ?_⟩
        by_cases hb : BddAbove {r : ℝ | ∃ x ∈ G, x ≠ 0 ∧ Matrix.rayleighQuotient M x = r}
        · have hneG : G ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hG; norm_num at hG
          obtain ⟨x, hxG, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hneG
          exact (min_le_left _ _).trans ((hcM ⟨x, trivial, hx0, rfl⟩).trans
            (le_csSup hb ⟨x, hxG, hx0, rfl⟩))
        · rw [Matrix.subspaceSupNonZero_def, Real.sSup_of_not_bddAbove hb]
          exact min_le_right _ _
      have hminMax : lam₁ ≤ Matrix.subspaceSupNonZero (Matrix.rayleighQuotient M) F := by
        change hM.eigenvaluesInc ⟨1, Fintype.one_lt_card⟩ ≤ _
        rw [hM.eigenvaluesInc_eq_minMaxFunctional ⟨1, Fintype.one_lt_card⟩,
          Matrix.minMaxFunctional_def]
        exact csInf_le hbddM ⟨F, hFdim, rfl⟩
      exact (le_div_iff₀ ((revVar_pos_iff hq.pos f).mpr hf)).mp (hminMax.trans hsup)
    · push Not at hf
      rw [(revVar_eq_zero_iff hq.pos f).mpr hf, mul_zero]
      exact revDirichletForm_nonneg hq.hasNonnegOffDiag hq.nonneg hq.detailedBalance f
  -- Construct a `lam₁`-eigenfunction `ψ` with `revMean π ψ = 0`.
  have hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hM
  let w := (hT.eigenvectorBasis finrank_euclideanSpace).reindex Fin.revPerm
  have hw_eig (r : Fin (Fintype.card S)) :
      M.toEuclideanLin (w r) = (hM.eigenvaluesInc r : ℝ) • w r := by
    simp only [w, OrthonormalBasis.reindex_apply, Fin.revPerm_symm, Fin.revPerm_apply]
    change (symmNegGen q π).toEuclideanLin ((hT.eigenvectorBasis finrank_euclideanSpace) r.rev) =
      (hT.eigenvalues finrank_euclideanSpace r.rev : ℝ) •
        (hT.eigenvectorBasis finrank_euclideanSpace) r.rev
    exact hT.apply_eigenvectorBasis finrank_euclideanSpace r.rev
  let e : EuclideanSpace ℝ S ≃ₗ[ℝ] (S → ℝ) := WithLp.linearEquiv 2 ℝ (S → ℝ)
  let u₀ : EuclideanSpace ℝ S := e.symm v₀
  have hu₀_val (x : S) : u₀.ofLp x = v₀ x := rfl
  have hu₀_ker : M.toEuclideanLin u₀ = 0 := by
    apply e.injective
    change M *ᵥ v₀ = 0
    exact hv₀_ker
  let i₀ : Fin (Fintype.card S) := ⟨0, Fintype.card_pos⟩
  let i₁ : Fin (Fintype.card S) := ⟨1, Fintype.one_lt_card⟩
  have hi₀₁ : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  have hw_orth00 : ⟪w i₀, w i₀⟫_ℝ = 1 :=
    (orthonormal_iff_ite.mp w.orthonormal i₀ i₀).trans (by simp)
  have hw_orth01 : ⟪w i₀, w i₁⟫_ℝ = 0 :=
    (orthonormal_iff_ite.mp w.orthonormal i₀ i₁).trans (by simp [hi₀₁])
  have hex_u : ∃ u : EuclideanSpace ℝ S,
      u ≠ 0 ∧ M.toEuclideanLin u = lam₁ • u ∧ ⟪u₀, u⟫_ℝ = 0 := by
    by_cases hlam : lam₁ = 0
    · have hlam₀ : hM.eigenvaluesInc i₀ = 0 := eigenvaluesInc_symmNegGen_zero_eq_zero hq
      by_cases hinner : ⟪u₀, w i₁⟫_ℝ = 0
      · refine ⟨w i₁, w.orthonormal.ne_zero i₁, ?_, hinner⟩
        simpa only [lam₁, i₁, hlam] using hw_eig i₁
      · refine ⟨⟪u₀, w i₁⟫_ℝ • w i₀ - ⟪u₀, w i₀⟫_ℝ • w i₁, fun h ↦ hinner ?_, ?_, ?_⟩
        · have h0 := congrArg (inner ℝ (w i₀)) h
          rw [inner_sub_right, inner_smul_right, inner_smul_right, hw_orth00, hw_orth01,
            inner_zero_right] at h0
          linarith
        · rw [map_sub, map_smul, map_smul, hw_eig i₀, hw_eig i₁, hlam₀,
            show hM.eigenvaluesInc i₁ = 0 from hlam]
          simp [hlam]
        · rw [inner_sub_right, inner_smul_right, inner_smul_right]
          ring
    · refine ⟨w i₁, w.orthonormal.ne_zero i₁, hw_eig i₁, ?_⟩
      have hbal : lam₁ * ⟪u₀, w i₁⟫_ℝ = 0 := by
        calc lam₁ * ⟪u₀, w i₁⟫_ℝ = ⟪u₀, lam₁ • w i₁⟫_ℝ := (inner_smul_right _ _ _).symm
          _ = ⟪u₀, M.toEuclideanLin (w i₁)⟫_ℝ := by rw [← hw_eig i₁]
          _ = ⟪M.toEuclideanLin u₀, w i₁⟫_ℝ := (hT u₀ (w i₁)).symm
          _ = 0 := by rw [hu₀_ker, inner_zero_left]
      exact (mul_eq_zero.mp hbal).resolve_left hlam
  obtain ⟨u, hu_ne, hu_eig, hu_orth⟩ := hex_u
  set ψ : S → ℝ := fun x ↦ u.ofLp x / √(π x)
  have hu_eq : u.ofLp = fun x ↦ √(π x) * ψ x := funext fun x ↦ by
    simp only [ψ]
    exact (mul_div_cancel₀ _ (Real.sqrt_pos.mpr (hq.pos x)).ne').symm
  have hψ_ne : ψ ≠ 0 := fun h ↦ hu_ne (by
    apply e.injective
    change u.ofLp = 0
    rw [hu_eq, h]; ext x; simp)
  have hZ_pos : 0 < ∑ x : S, π x := by
    obtain ⟨x₀⟩ := (inferInstance : Nonempty S)
    exact lt_of_lt_of_le (hq.pos x₀) (single_le_sum (fun x _ ↦ hq.nonneg x) (mem_univ x₀))
  have hψ_mean : revMean π ψ = 0 := by
    have hsum : ∑ x : S, π x * ψ x = 0 := by
      have hdot : ⟪u₀, u⟫_ℝ = ∑ x : S, π x * ψ x := by
        rw [PiLp.inner_apply]
        refine sum_congr rfl fun x _ ↦ ?_
        simp only [RCLike.inner_apply, conj_trivial, hu₀_val, v₀]
        rw [congrFun hu_eq x]
        calc √(π x) * ψ x * √(π x) = (√(π x) * √(π x)) * ψ x := by ring
          _ = π x * ψ x := by rw [Real.mul_self_sqrt (hq.nonneg x)]
      linarith [hdot, hu_orth]
    rw [revMean_apply, hsum, zero_div]
  have hψ_nc : ∃ x y : S, ψ x ≠ ψ y := by
    by_contra hc
    push Not at hc
    obtain ⟨x₀⟩ := (inferInstance : Nonempty S)
    have hconst : ψ = fun _ ↦ ψ x₀ := funext fun x ↦ hc x x₀
    have hc0 : ψ x₀ = 0 := by
      have hm := hψ_mean
      rw [hconst, revMean_const hZ_pos.ne'] at hm
      exact hm
    exact hψ_ne (by rw [hconst, hc0]; rfl)
  have hψ_eig : -jumpGenerator q ψ = lam₁ • ψ := by
    have hmul : M *ᵥ (fun x ↦ √(π x) * ψ x) = lam₁ • (fun x ↦ √(π x) * ψ x) := by
      rw [← hu_eq]
      exact congrArg e hu_eig
    rw [symmNegGen_mulVec_sqrt hq.pos ψ] at hmul
    ext x
    have hx := congrFun hmul x
    simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at hx ⊢
    exact mul_left_cancel₀ (Real.sqrt_pos.mpr (hq.pos x)).ne' (by linarith)
  have hgap_le : revSpectralGap q π ≤ lam₁ := by
    have hdir : revDirichletForm q π ψ = lam₁ * revVar π ψ := by
      rw [revDirichletForm_apply, hψ_eig, l2Inner_comm, l2Inner_smul_left,
        revVar_eq_l2Inner_of_revMean_eq_zero hψ_mean]
    have hvar_pos : 0 < revVar π ψ := (revVar_pos_iff hq.pos ψ).mpr hψ_nc
    have hdiv := revSpectralGap_le_div hq hψ_nc
    rw [hdir, mul_div_cancel_right₀ _ hvar_pos.ne'] at hdiv
    exact hdiv
  exact ⟨le_antisymm hgap_le hle, ψ, hψ_ne, hψ_nc, hψ_mean, hψ_eig⟩

/-- On a nontrivial finite space, `revSpectralGap q π` equals the second smallest eigenvalue of
`symmNegGen q π`. -/
theorem revSpectralGap_eq_eigenvaluesInc_one [DecidableEq S] [Nontrivial S]
    {q : S → S → ℝ} {π : S → ℝ} (hq : IsReversibleRate q π) :
    revSpectralGap q π =
      (isHermitian_symmNegGen hq).eigenvaluesInc ⟨1, Fintype.one_lt_card⟩ :=
  (spectral_gap_and_eigenfunction hq).1

/-- Existence of a mean-zero nonconstant eigenfunction achieving `revSpectralGap q π`. -/
theorem exists_eigenfunction_revSpectralGap [Nontrivial S] {q : S → S → ℝ} {π : S → ℝ}
    (hq : IsReversibleRate q π) :
    ∃ ψ : S → ℝ, ψ ≠ 0 ∧ (∃ x y : S, ψ x ≠ ψ y) ∧ revMean π ψ = 0 ∧
      -jumpGenerator q ψ = revSpectralGap q π • ψ := by
  classical
  obtain ⟨heq, ψ, hψne, hψnc, hψm, hψeig⟩ := spectral_gap_and_eigenfunction hq
  exact ⟨ψ, hψne, hψnc, hψm, heq ▸ hψeig⟩

/-- Any nonconstant eigenfunction of `-jumpGenerator q` gives an upper bound on `revSpectralGap`. -/
theorem revSpectralGap_le_eigenvalue_of_nonconst {q : S → S → ℝ} {π : S → ℝ}
    (hq : IsReversibleRate q π) {ψ : S → ℝ} (hψ : ∃ x y : S, ψ x ≠ ψ y) {r : ℝ}
    (heig : -jumpGenerator q ψ = r • ψ) : revSpectralGap q π ≤ r := by
  have hdir : revDirichletForm q π ψ = r * l2Inner π ψ ψ := by
    rw [revDirichletForm_apply, heig, l2Inner_comm, l2Inner_smul_left, l2Inner_comm]
  have hvar_pos : 0 < revVar π ψ := (revVar_pos_iff hq.pos ψ).mpr hψ
  have hdiv := revSpectralGap_le_div hq hψ
  by_cases hr : r = 0
  · subst hr
    rw [zero_mul] at hdir
    rw [hdir, zero_div] at hdiv
    exact hdiv
  · have hsum0 : ∑ x : S, π x * (-jumpGenerator q ψ x) = 0 := by
      have hs := sum_mul_jumpGenerator_eq_zero hq.detailedBalance ψ
      simp only [mul_neg, sum_neg_distrib, hs, neg_zero]
    have hmean0 : revMean π ψ = 0 := by
      have hrsum : r * ∑ x : S, π x * ψ x = 0 := by
        calc r * ∑ x : S, π x * ψ x
            = ∑ x : S, π x * (r • ψ) x := by
              rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by simp [smul_eq_mul]; ring
          _ = ∑ x : S, π x * (-jumpGenerator q ψ) x := by rw [← heig]
          _ = 0 := hsum0
      rw [revMean_apply, (mul_eq_zero.mp hrsum).resolve_left hr, zero_div]
    rw [hdir, ← revVar_eq_l2Inner_of_revMean_eq_zero hmean0,
      mul_div_cancel_right₀ _ hvar_pos.ne'] at hdiv
    exact hdiv

/-- Any nonzero eigenfunction of `-jumpGenerator q` with strictly positive eigenvalue has weighted
mean `0`. -/
theorem revMean_eq_zero_of_neg_jumpGenerator_eq_smul {q : S → S → ℝ} {π : S → ℝ}
    (hrev : ∀ x y : S, π x * q x y = π y * q y x) {ψ : S → ℝ} {r : ℝ} (hr : r ≠ 0)
    (heig : -jumpGenerator q ψ = r • ψ) : revMean π ψ = 0 := by
  have hsum0 : ∑ x : S, π x * (-jumpGenerator q ψ x) = 0 := by
    have hs := sum_mul_jumpGenerator_eq_zero hrev ψ
    simp only [mul_neg, sum_neg_distrib, hs, neg_zero]
  have hrsum : r * ∑ x : S, π x * ψ x = 0 := by
    calc r * ∑ x : S, π x * ψ x
        = ∑ x : S, π x * (r • ψ) x := by
          rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by simp [smul_eq_mul]; ring
      _ = ∑ x : S, π x * (-jumpGenerator q ψ) x := by rw [← heig]
      _ = 0 := hsum0
  rw [revMean_apply, (mul_eq_zero.mp hrsum).resolve_left hr, zero_div]

/-- Any nonzero eigenfunction of `-jumpGenerator q` with strictly positive eigenvalue `r > 0`
yields `revSpectralGap q π ≤ r` and `revMean π ψ = 0`. -/
theorem revSpectralGap_le_eigenvalue_of_pos {q : S → S → ℝ} {π : S → ℝ}
    (hq : IsReversibleRate q π) {ψ : S → ℝ} (hψ : ψ ≠ 0) {r : ℝ} (hr : 0 < r)
    (heig : -jumpGenerator q ψ = r • ψ) :
    revSpectralGap q π ≤ r ∧ revMean π ψ = 0 := by
  have hmean := revMean_eq_zero_of_neg_jumpGenerator_eq_smul hq.detailedBalance hr.ne' heig
  have hne : ∃ x y : S, ψ x ≠ ψ y := by
    by_contra hc
    push Not at hc
    have hnonempty : Nonempty S := by
      by_contra hE
      rw [not_nonempty_iff] at hE
      exact hψ (Subsingleton.elim ψ 0)
    obtain ⟨x₀⟩ := hnonempty
    have hconst : ψ = fun _ ↦ ψ x₀ := funext fun x ↦ hc x x₀
    have hZ : ∑ x : S, π x ≠ 0 := ne_of_gt (lt_of_lt_of_le (hq.pos x₀)
      (single_le_sum (fun x _ ↦ hq.nonneg x) (mem_univ x₀)))
    have h0 : ψ x₀ = 0 := by
      have hm := hmean
      rw [hconst, revMean_const hZ] at hm
      exact hm
    exact hψ (by rw [hconst, h0]; rfl)
  exact ⟨revSpectralGap_le_eigenvalue_of_nonconst hq hne heig, hmean⟩

/-- On a nontrivial finite space, positive off-diagonal connectedness implies strict positivity of
`revSpectralGap q π`. -/
theorem revSpectralGap_pos_of_preconnected [Nontrivial S] {q : S → S → ℝ} {π : S → ℝ}
    (hq : IsReversibleRate q π)
    (hconn : (SimpleGraph.fromRel fun x y : S ↦ x ≠ y ∧ 0 < q x y).Preconnected) :
    0 < revSpectralGap q π := by
  by_contra hle
  push Not at hle
  have h0 : revSpectralGap q π = 0 := le_antisymm hle (revSpectralGap_nonneg hq)
  obtain ⟨ψ, _, hψnc, _, hψeig⟩ := exists_eigenfunction_revSpectralGap hq
  rw [h0, zero_smul] at hψeig
  have hdir : revDirichletForm q π ψ = 0 := by
    rw [revDirichletForm_apply, hψeig, l2Inner_def]
    simp
  have hconst := (revDirichletForm_eq_zero_iff hq hconn ψ).mp hdir
  rcases hψnc with ⟨x, y, hxy⟩
  exact hxy (hconst x y)

end SpectralGap

/-! ### 4. Courant–Fischer eigenvalue and spectral-gap comparison -/

section Comparison

variable {S : Type*} [Fintype S]

/-- Courant–Fischer eigenvalue comparison: if `a * ℰ₁ ≤ ℰ₂` and `b * ‖·‖₂² ≤ ‖·‖₁²`, then
`(a * b) * λ_j(q₁, π₁) ≤ λ_j(q₂, π₂)` for every index `j`. -/
theorem eigenvaluesInc_symmNegGen_le_of_comparison [DecidableEq S]
    {q₁ q₂ : S → S → ℝ} {π₁ π₂ : S → ℝ}
    (hq₁ : IsReversibleRate q₁ π₁) (hq₂ : IsReversibleRate q₂ π₂)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hE : ∀ f : S → ℝ, a * revDirichletForm q₁ π₁ f ≤ revDirichletForm q₂ π₂ f)
    (hL : ∀ f : S → ℝ, b * l2Inner π₂ f f ≤ l2Inner π₁ f f)
    (j : Fin (Fintype.card S)) :
    (a * b) * (isHermitian_symmNegGen hq₁).eigenvaluesInc j ≤
      (isHermitian_symmNegGen hq₂).eigenvaluesInc j := by
  set M₁ := symmNegGen q₁ π₁
  set M₂ := symmNegGen q₂ π₂
  set h₁ := isHermitian_symmNegGen hq₁
  set h₂ := isHermitian_symmNegGen hq₂
  let e : (S → ℝ) ≃ₗ[ℝ] (S → ℝ) :=
    { toFun := fun x y ↦ √(π₂ y) * (x y / √(π₁ y))
      map_add' := fun x₁ x₂ ↦ funext fun y ↦ by simp only [Pi.add_apply]; ring
      map_smul' := fun r x ↦ funext fun y ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
      invFun := fun z y ↦ √(π₁ y) * (z y / √(π₂ y))
      left_inv := fun x ↦ funext fun y ↦ by
        have h1 : √(π₁ y) ≠ 0 := (Real.sqrt_pos.mpr (hq₁.pos y)).ne'
        have h2 : √(π₂ y) ≠ 0 := (Real.sqrt_pos.mpr (hq₂.pos y)).ne'
        field_simp [h1, h2]
      right_inv := fun z ↦ funext fun y ↦ by
        have h1 : √(π₁ y) ≠ 0 := (Real.sqrt_pos.mpr (hq₁.pos y)).ne'
        have h2 : √(π₂ y) ≠ 0 := (Real.sqrt_pos.mpr (hq₂.pos y)).ne'
        field_simp [h1, h2] }
  have hray : ∀ x : S → ℝ, x ≠ 0 →
      (a * b) * Matrix.rayleighQuotient M₁ x ≤ Matrix.rayleighQuotient M₂ (e x) := by
    intro x hx0
    set f : S → ℝ := fun y ↦ x y / √(π₁ y)
    have hx_eq : x = fun y ↦ √(π₁ y) * f y := funext fun y ↦
      (mul_div_cancel₀ _ (Real.sqrt_pos.mpr (hq₁.pos y)).ne').symm
    have hex_eq : e x = fun y ↦ √(π₂ y) * f y := funext fun y ↦ rfl
    have hf0 : f ≠ 0 := fun h ↦ hx0 (by rw [hx_eq, h]; ext y; simp)
    have hL2_pos : 0 < l2Inner π₂ f f := by
      obtain ⟨y₀, hy₀⟩ := Function.ne_iff.mp hf0
      refine lt_of_lt_of_le (mul_pos (hq₂.pos y₀) (mul_self_pos.mpr hy₀)) ?_
      exact single_le_sum (f := fun y ↦ π₂ y * (f y * f y))
        (fun y _ ↦ mul_nonneg (hq₂.nonneg y) (mul_self_nonneg _)) (mem_univ y₀)
    have hL1_pos : 0 < l2Inner π₁ f f :=
      lt_of_lt_of_le (mul_pos hb hL2_pos) (hL f)
    have hE1_nn : 0 ≤ revDirichletForm q₁ π₁ f :=
      revDirichletForm_nonneg hq₁.hasNonnegOffDiag hq₁.nonneg hq₁.detailedBalance f
    rw [hex_eq, hx_eq, rayleighQuotient_symmNegGen_eq hq₁.pos f,
      rayleighQuotient_symmNegGen_eq hq₂.pos f]
    calc (a * b) * (revDirichletForm q₁ π₁ f / l2Inner π₁ f f)
        = (a * revDirichletForm q₁ π₁ f) * (b / l2Inner π₁ f f) := by ring
      _ ≤ revDirichletForm q₂ π₂ f * (1 / l2Inner π₂ f f) := by
          refine mul_le_mul (hE f) ?_ (div_nonneg hb.le hL1_pos.le)
            ((mul_nonneg ha.le hE1_nn).trans (hE f))
          rw [div_le_div_iff₀ hL1_pos hL2_pos, one_mul]
          exact hL f
      _ = revDirichletForm q₂ π₂ f / l2Inner π₂ f f := by ring
  have hc : 0 < a * b := mul_pos ha hb
  have hscale :
      (a * b) * Matrix.minMaxFunctional (Matrix.rayleighQuotient M₁) (j.1 + 1) ≤
        Matrix.minMaxFunctional (fun x ↦ (a * b) * Matrix.rayleighQuotient M₁ x) (j.1 + 1) := by
    have hbdd_M₁ : BddBelow {r : ℝ | ∃ F : Submodule ℝ (S → ℝ),
        Module.finrank ℝ F = j.1 + 1 ∧
          Matrix.subspaceSupNonZero (Matrix.rayleighQuotient M₁) F = r} := by
      obtain ⟨c₁, hc₁⟩ := h₁.bddBelow_rayleighQuotient ⊤
      refine ⟨min c₁ 0, fun _ ⟨F, hF, hr⟩ ↦ hr ▸ ?_⟩
      by_cases hba : BddAbove {r : ℝ | ∃ x ∈ F, x ≠ 0 ∧ Matrix.rayleighQuotient M₁ x = r}
      · have hneF : F ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hF; omega
        obtain ⟨x, hxF, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hneF
        exact (min_le_left _ _).trans ((hc₁ ⟨x, trivial, hx0, rfl⟩).trans
          (le_csSup hba ⟨x, hxF, hx0, rfl⟩))
      · rw [Matrix.subspaceSupNonZero_def, Real.sSup_of_not_bddAbove hba]
        exact min_le_right _ _
    have hex_sub : ∃ F : Submodule ℝ (S → ℝ), Module.finrank ℝ F = j.1 + 1 := by
      obtain ⟨v, hv⟩ := exists_linearIndependent_of_le_finrank
        (show j.1 + 1 ≤ Module.finrank ℝ (S → ℝ) by simp)
      exact ⟨Submodule.span ℝ (Set.range v), by rw [finrank_span_eq_card hv, Fintype.card_fin]⟩
    obtain ⟨F₀, hF₀⟩ := hex_sub
    rw [Matrix.minMaxFunctional_def]
    refine le_csInf ⟨_, F₀, hF₀, rfl⟩ ?_
    rintro _ ⟨F, hF, rfl⟩
    have hneF : F ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hF; omega
    obtain ⟨x₀, hx₀F, hx₀0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hneF
    have hba_F : BddAbove {r : ℝ | ∃ x ∈ F, x ≠ 0 ∧ Matrix.rayleighQuotient M₁ x = r} :=
      (h₁.bddAbove_rayleighQuotient F)
    have hba_cF : BddAbove
        {r : ℝ | ∃ x ∈ F, x ≠ 0 ∧ (a * b) * Matrix.rayleighQuotient M₁ x = r} := by
      obtain ⟨U, hU⟩ := hba_F
      exact ⟨(a * b) * U, fun _ ⟨x, hxF, hx0, hr⟩ ↦
        hr ▸ mul_le_mul_of_nonneg_left (hU ⟨x, hxF, hx0, rfl⟩) hc.le⟩
    have hsup_eq : (a * b) * Matrix.subspaceSupNonZero (Matrix.rayleighQuotient M₁) F ≤
        Matrix.subspaceSupNonZero (fun x ↦ (a * b) * Matrix.rayleighQuotient M₁ x) F := by
      rw [Matrix.subspaceSupNonZero_def, Matrix.subspaceSupNonZero_def, ← le_div_iff₀' hc]
      refine csSup_le ⟨_, x₀, hx₀F, hx₀0, rfl⟩ fun _ ⟨x, hxF, hx0, hr⟩ ↦ ?_
      rw [← hr, le_div_iff₀' hc]
      exact le_csSup hba_cF ⟨x, hxF, hx0, rfl⟩
    exact (mul_le_mul_of_nonneg_left (csInf_le hbdd_M₁ ⟨F, hF, rfl⟩) hc.le).trans hsup_eq
  have hlo₁ : BddBelow
      {r : ℝ | ∃ x ∈ (⊤ : Submodule ℝ (S → ℝ)),
        x ≠ 0 ∧ (a * b) * Matrix.rayleighQuotient M₁ x = r} := by
    obtain ⟨m₁, hm₁⟩ := h₁.bddBelow_rayleighQuotient ⊤
    exact ⟨(a * b) * m₁, fun _ ⟨x, hx, hx0, hr⟩ ↦
      hr ▸ mul_le_mul_of_nonneg_left (hm₁ ⟨x, hx, hx0, rfl⟩) hc.le⟩
  have hhi₂ : BddAbove
      {r : ℝ | ∃ x ∈ (⊤ : Submodule ℝ (S → ℝ)),
        x ≠ 0 ∧ (Matrix.rayleighQuotient M₂ ∘ e) x = r} := by
    obtain ⟨M₂b, hM₂b⟩ := h₂.bddAbove_rayleighQuotient ⊤
    exact ⟨M₂b, fun _ ⟨x, _, hx0, hr⟩ ↦
      hr ▸ hM₂b ⟨e x, trivial, fun h ↦ hx0 (e.injective (h.trans (map_zero e).symm)), rfl⟩⟩
  have htop : (⊤ : Submodule ℝ (S → ℝ)).map e.toLinearMap = ⊤ :=
    (Submodule.map_top e.toLinearMap).trans (LinearMap.range_eq_top.mpr e.surjective)
  calc (a * b) * h₁.eigenvaluesInc j
      = (a * b) * Matrix.minMaxFunctional (Matrix.rayleighQuotient M₁) (j.1 + 1) := by
        rw [h₁.eigenvaluesInc_eq_minMaxFunctional j]
    _ ≤ Matrix.minMaxFunctional (fun x ↦ (a * b) * Matrix.rayleighQuotient M₁ x) (j.1 + 1) :=
        hscale
    _ = Matrix.minMaxSubspaceFunctional
          (fun x ↦ (a * b) * Matrix.rayleighQuotient M₁ x) ⊤ (j.1 + 1) :=
        (Matrix.minMaxSubspaceFunctional_top _ _).symm
    _ ≤ Matrix.minMaxSubspaceFunctional (Matrix.rayleighQuotient M₂ ∘ e) ⊤ (j.1 + 1) :=
        Matrix.minMaxSubspaceFunctional_mono ⊤ (Nat.succ_pos _)
          (by simp [finrank_top])
          (fun x _ hx0 ↦ hray x hx0) hlo₁ hhi₂
    _ = Matrix.minMaxSubspaceFunctional (Matrix.rayleighQuotient M₂) ⊤ (j.1 + 1) := by
        rw [← Matrix.minMaxSubspaceFunctional_map_linearEquiv (Matrix.rayleighQuotient M₂) e ⊤,
          htop]
    _ = Matrix.minMaxFunctional (Matrix.rayleighQuotient M₂) (j.1 + 1) :=
        Matrix.minMaxSubspaceFunctional_top _ _
    _ = h₂.eigenvaluesInc j := (h₂.eigenvaluesInc_eq_minMaxFunctional j).symm

/-- Spectral-gap comparison for all finite state spaces (including `Subsingleton`). -/
theorem revSpectralGap_le_of_comparison {q₁ q₂ : S → S → ℝ} {π₁ π₂ : S → ℝ}
    (hq₁ : IsReversibleRate q₁ π₁) (hq₂ : IsReversibleRate q₂ π₂)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hE : ∀ f : S → ℝ, a * revDirichletForm q₁ π₁ f ≤ revDirichletForm q₂ π₂ f)
    (hL : ∀ f : S → ℝ, b * l2Inner π₂ f f ≤ l2Inner π₁ f f) :
    (a * b) * revSpectralGap q₁ π₁ ≤ revSpectralGap q₂ π₂ := by
  by_cases hnt : Nontrivial S
  · refine le_revSpectralGap hq₂.pos fun f ↦ ?_
    set g : S → ℝ := fun x ↦ f x - revMean π₁ f
    have hZ₁ : ∑ x : S, π₁ x ≠ 0 := by
      obtain ⟨x₀⟩ := (inferInstance : Nonempty S)
      exact ne_of_gt (lt_of_lt_of_le (hq₁.pos x₀)
        (single_le_sum (fun x _ ↦ hq₁.nonneg x) (mem_univ x₀)))
    have hZ₂ : ∑ x : S, π₂ x ≠ 0 := by
      obtain ⟨x₀⟩ := (inferInstance : Nonempty S)
      exact ne_of_gt (lt_of_lt_of_le (hq₂.pos x₀)
        (single_le_sum (fun x _ ↦ hq₂.nonneg x) (mem_univ x₀)))
    have hvar₂ : revVar π₂ f ≤ l2Inner π₂ g g := by
      have h1 : revVar π₂ f = revVar π₂ g := by
        simpa only [g, sub_eq_add_neg] using (revVar_add_const hZ₂ f (-revMean π₁ f)).symm
      rw [h1]
      exact revVar_le_l2Inner hq₂.nonneg g
    have hvar₁ : l2Inner π₁ g g = revVar π₁ f := by
      change l2Inner π₁ (fun x ↦ f x - revMean π₁ f) (fun x ↦ f x - revMean π₁ f) = revVar π₁ f
      rw [revVar_apply]
    have hdir₁ : revDirichletForm q₁ π₁ g = revDirichletForm q₁ π₁ f := by
      simpa only [g, sub_eq_add_neg] using
        revDirichletForm_add_const hq₁.detailedBalance f (-revMean π₁ f)
    have hdir₂ : revDirichletForm q₂ π₂ g = revDirichletForm q₂ π₂ f := by
      simpa only [g, sub_eq_add_neg] using
        revDirichletForm_add_const hq₂.detailedBalance f (-revMean π₁ f)
    calc (a * b) * revSpectralGap q₁ π₁ * revVar π₂ f
        = a * (revSpectralGap q₁ π₁ * (b * revVar π₂ f)) := by ring
      _ ≤ a * (revSpectralGap q₁ π₁ * (b * l2Inner π₂ g g)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hvar₂ hb.le)
              (revSpectralGap_nonneg hq₁)) ha.le
      _ ≤ a * (revSpectralGap q₁ π₁ * l2Inner π₁ g g) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hL g) (revSpectralGap_nonneg hq₁)) ha.le
      _ = a * (revSpectralGap q₁ π₁ * revVar π₁ f) := by rw [hvar₁]
      _ ≤ a * revDirichletForm q₁ π₁ f :=
          mul_le_mul_of_nonneg_left (revSpectralGap_mul_revVar_le hq₁ f) ha.le
      _ ≤ revDirichletForm q₂ π₂ f := hE f
  · rw [not_nontrivial_iff_subsingleton] at hnt
    rw [revSpectralGap_eq_zero_of_subsingleton, revSpectralGap_eq_zero_of_subsingleton, mul_zero]

end Comparison


end

end Papers.arxiv_2303_16607
