module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Morteza Maleknia, Majid Soleimani-damaneh,
   "A descent subgradient method using Mifflin line search for nonsmooth nonconvex
   optimization", arXiv:2304.04028, https://arxiv.org/abs/2304.04028. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_04028.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Descent Direction Criterion and Two-Point Mifflin Line Search (`arXiv:2304.04028`)

This module formalizes Section 3 of the paper:
- the normalized descent direction `descentDir gStar = -gStar / ‖gStar‖`;
- the new-subgradient separation criterion;
- the two-point Mifflin line search procedure `T-PLS`: interval sequences
  `lsStep`, `lsLower`, `lsUpper`, exponential backtracking sequence `lsBarStep`, and stopping
  predicates `lsStopsDescent`, `lsStopsCut`, `lsStops`;
- the non-termination structure lemma (: `\eqref{L2-1}`, `\eqref{L2-2}`, convergence
  to `t* ∈ [0, ε]` in `\mathcal{T}`, and infinitude of upper-update indices `\mathcal{I}`);
- finite termination of `T-PLS` under weak upper semismoothness and the resulting
  output selector `twoPointLineSearch`.

## Main declarations

- `Papers.arxiv_2304_04028.descentDir`: normalized descent direction `-‖g‖⁻¹ • g`.
- `Papers.arxiv_2304_04028.not_mem_convexHull_of_inner_descentDir_ge`: Lemma 3.1.
- `lsStep`, `lsLower`, `lsUpper`, `lsBarStep`, `lsStops`: Algorithm 1 sequences and stopping
  predicates.
- `Papers.arxiv_2304_04028.lineSearch_nonterm_bounds`,
  `Papers.arxiv_2304_04028.lineSearch_nonterm_tendsto`,
  `Papers.arxiv_2304_04028.lineSearch_nonterm_infinite_upper`: Lemma 3.2.
- `Papers.arxiv_2304_04028.lineSearch_terminates`: Theorem 3.1.
- `Papers.arxiv_2304_04028.twoPointLineSearchBool`, `twoPointLineSearchPoint`,
  `twoPointLineSearch_spec`: packaged finite-termination output of `T-PLS`.

## Source correspondence

- `interactnlmsample.tex` (`arXiv:2304.04028`), Section 3:
  , , , , .

## Formalization Notes

None.
-/

namespace Papers.arxiv_2304_04028

open Filter Topology
open scoped InnerProductSpace

public section

section DescentCriterion

variable {n : ℕ}

/-- Normalized descent direction `-g / ‖g‖` associated with a nonzero subgradient `g`. -/
noncomputable def descentDir (g : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  -(‖g‖⁻¹ • g)

/-- Definitional unfolding of `descentDir`. -/
theorem descentDir_def (g : EuclideanSpace ℝ (Fin n)) :
    descentDir g = -(‖g‖⁻¹ • g) := by
  rfl

/-- For `g ≠ 0`, `‖descentDir g‖ = 1`. -/
theorem norm_descentDir {g : EuclideanSpace ℝ (Fin n)} (hg : g ≠ 0) :
    ‖descentDir g‖ = 1 := by
  rw [descentDir_def, norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg g)),
    inv_mul_cancel₀ (norm_ne_zero_iff.2 hg)]

/-- Inner product of `g` with `descentDir g` equals `-‖g‖` when `g ≠ 0`. -/
theorem inner_self_descentDir {g : EuclideanSpace ℝ (Fin n)} (hg : g ≠ 0) :
    ⟪g, descentDir g⟫_ℝ = -‖g‖ := by
  rw [descentDir_def, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  have hn : ‖g‖ ≠ 0 := norm_ne_zero_iff.2 hg
  field_simp

/-- Inner product formula `⟪ξ, descentDir g⟫_ℝ = -‖g‖⁻¹ * ⟪ξ, g⟫_ℝ`. -/
theorem inner_descentDir_eq (ξ g : EuclideanSpace ℝ (Fin n)) :
    ⟪ξ, descentDir g⟫_ℝ = -‖g‖⁻¹ * ⟪ξ, g⟫_ℝ := by
  rw [descentDir_def, inner_neg_right, real_inner_smul_right, neg_mul]

/-- **Lemma 3.1**: if `gStar = minNormConvHull G ≠ 0`,
`d = descentDir gStar`, `β < 1`, and `-(β * ‖gStar‖) ≤ ⟪ξ, d⟫_ℝ`, then `ξ ∉ convexHull ℝ G`. -/
theorem not_mem_convexHull_of_inner_descentDir_ge
    {G : Finset (EuclideanSpace ℝ (Fin n))} (hG : G.Nonempty)
    (hgStar : minNormConvHull G ≠ 0) {β : ℝ} (hβ : β < 1)
    {ξ : EuclideanSpace ℝ (Fin n)}
    (hinner : -(β * ‖minNormConvHull G‖) ≤ ⟪ξ, descentDir (minNormConvHull G)⟫_ℝ) :
    ξ ∉ convexHull ℝ (G : Set (EuclideanSpace ℝ (Fin n))) := by
  intro hmem
  have hnorm_pos : 0 < ‖minNormConvHull G‖ := norm_pos_iff.2 hgStar
  have hvar : ‖minNormConvHull G‖ ^ 2 ≤ ⟪ξ, minNormConvHull G⟫_ℝ :=
    norm_sq_le_inner_minNormConvHull hG hmem
  rw [inner_descentDir_eq] at hinner
  have hmul := mul_le_mul_of_nonneg_left hinner hnorm_pos.le
  have hlhs : ‖minNormConvHull G‖ * -(β * ‖minNormConvHull G‖) =
      -β * ‖minNormConvHull G‖ ^ 2 := by ring
  have hrhs : ‖minNormConvHull G‖ * (-‖minNormConvHull G‖⁻¹ * ⟪ξ, minNormConvHull G⟫_ℝ) =
      -⟪ξ, minNormConvHull G⟫_ℝ := by
    have hn : ‖minNormConvHull G‖ ≠ 0 := hnorm_pos.ne'
    field_simp
  rw [hlhs, hrhs] at hmul
  have hsq_pos : 0 < ‖minNormConvHull G‖ ^ 2 := sq_pos_of_pos hnorm_pos
  nlinarith

/-- Strict convex-hull enlargement (`\eqref{Criteria-0}`): under the hypotheses of Lemma 3.1,
appending `ξ ∈ goldsteinOpenSubdiff f ε x` strictly enlarges `convexHull ℝ G` within
`goldsteinOpenSubdiff f ε x`. -/
theorem convexHull_ssubset_insert_of_inner_descentDir_ge
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {ε : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    {G : Finset (EuclideanSpace ℝ (Fin n))} (hG : G.Nonempty)
    (hG_sub : (G : Set (EuclideanSpace ℝ (Fin n))) ⊆ goldsteinOpenSubdiff f ε x)
    (hgStar : minNormConvHull G ≠ 0) {β : ℝ} (hβ : β < 1)
    {ξ : EuclideanSpace ℝ (Fin n)} (hξ_mem : ξ ∈ goldsteinOpenSubdiff f ε x)
    (hinner : -(β * ‖minNormConvHull G‖) ≤ ⟪ξ, descentDir (minNormConvHull G)⟫_ℝ) :
    convexHull ℝ (G : Set (EuclideanSpace ℝ (Fin n))) ⊂
        convexHull ℝ ((insert ξ G : Finset (EuclideanSpace ℝ (Fin n))) : Set _) ∧
      ((insert ξ G : Finset (EuclideanSpace ℝ (Fin n))) : Set _) ⊆
        goldsteinOpenSubdiff f ε x := by
  have hnot := not_mem_convexHull_of_inner_descentDir_ge hG hgStar hβ hinner
  refine ⟨⟨convexHull_mono (by simp), fun hsub ↦ hnot (hsub ?_)⟩, ?_⟩
  · exact subset_convexHull ℝ _ (by simp)
  · intro g hg
    rcases Finset.mem_insert.1 hg with rfl | hgG
    · exact hξ_mem
    · exact hG_sub hgG

end DescentCriterion

section TwoPointLineSearch

variable {n : ℕ}

/-- Recursive state sequence `(t_i, t^l_i, t^u_i)` generated by Algorithm 1.
At `i = 0`, `(t₀, 0, ε)`. At `i + 1`, the interval `[t^l_i, t^u_i]` is updated at `t_i` and
`t_{i+1}` is chosen via `pickT i t^l_{i+1} t^u_{i+1}`. -/
noncomputable def lineSearchSeq
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (ε β₁ : ℝ)
    (x gStar : EuclideanSpace ℝ (Fin n)) (t₀ : ℝ) (pickT : ℕ → ℝ → ℝ → ℝ) :
    ℕ → ℝ × ℝ × ℝ
  | 0 => (t₀, 0, ε)
  | i + 1 =>
    let (ti, tLi, tUi) := lineSearchSeq f ε β₁ x gStar t₀ pickT i
    if f (x + ti • descentDir gStar) - f x ≤ -β₁ * ti * ‖gStar‖ then
      (pickT i ti tUi, ti, tUi)
    else
      (pickT i tLi ti, tLi, ti)

/-- Trial step `t_i` at iteration `i` of Algorithm 1. -/
noncomputable def lsStep
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (ε β₁ : ℝ)
    (x gStar : EuclideanSpace ℝ (Fin n)) (t₀ : ℝ) (pickT : ℕ → ℝ → ℝ → ℝ) (i : ℕ) : ℝ :=
  (lineSearchSeq f ε β₁ x gStar t₀ pickT i).1

/-- Lower bracket `t^l_i` at iteration `i` of Algorithm 1. -/
noncomputable def lsLower
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (ε β₁ : ℝ)
    (x gStar : EuclideanSpace ℝ (Fin n)) (t₀ : ℝ) (pickT : ℕ → ℝ → ℝ → ℝ) (i : ℕ) : ℝ :=
  (lineSearchSeq f ε β₁ x gStar t₀ pickT i).2.1

/-- Upper bracket `t^u_i` at iteration `i` of Algorithm 1. -/
noncomputable def lsUpper
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (ε β₁ : ℝ)
    (x gStar : EuclideanSpace ℝ (Fin n)) (t₀ : ℝ) (pickT : ℕ → ℝ → ℝ → ℝ) (i : ℕ) : ℝ :=
  (lineSearchSeq f ε β₁ x gStar t₀ pickT i).2.2

/-- Exponential backtracking trial step `\bar{t}_i = \exp(\log t₀ / p)^i` in Algorithm 1. -/
noncomputable def lsBarStep (t₀ : ℝ) (p i : ℕ) : ℝ :=
  (Real.exp (Real.log t₀ / (p : ℝ))) ^ i

/-- Definitional unfolding of `lsBarStep`. -/
theorem lsBarStep_def (t₀ : ℝ) (p i : ℕ) :
    lsBarStep t₀ p i = (Real.exp (Real.log t₀ / (p : ℝ))) ^ i := by
  rfl

/-- At `i = 0`, `lsBarStep t₀ p 0 = 1`. -/
@[simp]
theorem lsBarStep_zero (t₀ : ℝ) (p : ℕ) : lsBarStep t₀ p 0 = 1 := by
  rw [lsBarStep_def, pow_zero]

/-- Positivity of `lsBarStep t₀ p i`. -/
theorem lsBarStep_pos (t₀ : ℝ) (p i : ℕ) : 0 < lsBarStep t₀ p i := by
  rw [lsBarStep_def]
  exact pow_pos (Real.exp_pos _) i

/-- Upper bound `lsBarStep t₀ p i ≤ 1` when `0 < t₀ ≤ 1`. -/
theorem lsBarStep_le_one {t₀ : ℝ} (ht₀0 : 0 < t₀) (ht₀1 : t₀ ≤ 1) (p i : ℕ) :
    lsBarStep t₀ p i ≤ 1 := by
  rw [lsBarStep_def]
  refine pow_le_one₀ (Real.exp_pos _).le ?_
  rw [Real.exp_le_one_iff]
  exact div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos ht₀0.le ht₀1) (Nat.cast_nonneg p)

/-- At `i = p` (with `0 < p` and `0 < t₀`), `lsBarStep t₀ p p = t₀`. -/
theorem lsBarStep_self {t₀ : ℝ} (ht₀ : 0 < t₀) {p : ℕ} (hp : 0 < p) :
    lsBarStep t₀ p p = t₀ := by
  rw [lsBarStep_def, ← Real.exp_nat_mul]
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne'
  rw [mul_div_cancel₀ _ hp0, Real.exp_log ht₀]

/-- Sufficient-decrease termination predicate (`\bm I = 1`) at iteration `i` of Algorithm 1. -/
def lsStopsDescent
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x gStar : EuclideanSpace ℝ (Fin n))
    (β₁ tBar t₀ : ℝ) (p i : ℕ) : Prop :=
  f (x + lsBarStep t₀ p i • descentDir gStar) - f x ≤ -β₁ * lsBarStep t₀ p i * ‖gStar‖ ∧
    tBar ≤ lsBarStep t₀ p i

/-- Definitional unfolding of `lsStopsDescent`. -/
theorem lsStopsDescent_def
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x gStar : EuclideanSpace ℝ (Fin n))
    (β₁ tBar t₀ : ℝ) (p i : ℕ) :
    lsStopsDescent f x gStar β₁ tBar t₀ p i ↔
      f (x + lsBarStep t₀ p i • descentDir gStar) - f x ≤ -β₁ * lsBarStep t₀ p i * ‖gStar‖ ∧
        tBar ≤ lsBarStep t₀ p i := by
  rfl

/-- Subgradient-cut termination predicate (`\bm I = 0`) at iteration `i` of Algorithm 1. -/
def lsStopsCut
    (gStar : EuclideanSpace ℝ (Fin n)) (β₂ : ℝ)
    (ξ : ℕ → EuclideanSpace ℝ (Fin n)) (i : ℕ) : Prop :=
  -(β₂ * ‖gStar‖) ≤ ⟪ξ i, descentDir gStar⟫_ℝ

/-- Definitional unfolding of `lsStopsCut`. -/
theorem lsStopsCut_def
    (gStar : EuclideanSpace ℝ (Fin n)) (β₂ : ℝ)
    (ξ : ℕ → EuclideanSpace ℝ (Fin n)) (i : ℕ) :
    lsStopsCut gStar β₂ ξ i ↔ -(β₂ * ‖gStar‖) ≤ ⟪ξ i, descentDir gStar⟫_ℝ := by
  rfl

/-- Combined stopping condition of Algorithm 1 at iteration `i`. -/
def lsStops
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x gStar : EuclideanSpace ℝ (Fin n))
    (β₁ β₂ tBar t₀ : ℝ) (p : ℕ) (ξ : ℕ → EuclideanSpace ℝ (Fin n)) (i : ℕ) : Prop :=
  lsStopsDescent f x gStar β₁ tBar t₀ p i ∨ lsStopsCut gStar β₂ ξ i

/-- Definitional unfolding of `lsStops`. -/
theorem lsStops_def
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x gStar : EuclideanSpace ℝ (Fin n))
    (β₁ β₂ tBar t₀ : ℝ) (p : ℕ) (ξ : ℕ → EuclideanSpace ℝ (Fin n)) (i : ℕ) :
    lsStops f x gStar β₁ β₂ tBar t₀ p ξ i ↔
      lsStopsDescent f x gStar β₁ tBar t₀ p i ∨ lsStopsCut gStar β₂ ξ i := by
  rfl

@[simp]
theorem lsStep_zero (f : EuclideanSpace ℝ (Fin n) → ℝ) (ε β₁ : ℝ)
    (x gStar : EuclideanSpace ℝ (Fin n)) (t₀ : ℝ) (pickT : ℕ → ℝ → ℝ → ℝ) :
    lsStep f ε β₁ x gStar t₀ pickT 0 = t₀ := by
  rfl

@[simp]
theorem lsLower_zero (f : EuclideanSpace ℝ (Fin n) → ℝ) (ε β₁ : ℝ)
    (x gStar : EuclideanSpace ℝ (Fin n)) (t₀ : ℝ) (pickT : ℕ → ℝ → ℝ → ℝ) :
    lsLower f ε β₁ x gStar t₀ pickT 0 = 0 := by
  rfl

@[simp]
theorem lsUpper_zero (f : EuclideanSpace ℝ (Fin n) → ℝ) (ε β₁ : ℝ)
    (x gStar : EuclideanSpace ℝ (Fin n)) (t₀ : ℝ) (pickT : ℕ → ℝ → ℝ → ℝ) :
    lsUpper f ε β₁ x gStar t₀ pickT 0 = ε := by
  rfl

private lemma lsLower_succ (f : EuclideanSpace ℝ (Fin n) → ℝ) (ε β₁ : ℝ)
    (x gStar : EuclideanSpace ℝ (Fin n)) (t₀ : ℝ) (pickT : ℕ → ℝ → ℝ → ℝ) (i : ℕ) :
    lsLower f ε β₁ x gStar t₀ pickT (i + 1) =
      if f (x + lsStep f ε β₁ x gStar t₀ pickT i • descentDir gStar) - f x ≤
          -β₁ * lsStep f ε β₁ x gStar t₀ pickT i * ‖gStar‖ then
        lsStep f ε β₁ x gStar t₀ pickT i
      else
        lsLower f ε β₁ x gStar t₀ pickT i := by
  simp only [lsLower, lsStep, lineSearchSeq]
  by_cases hcond :
      f (x + (lineSearchSeq f ε β₁ x gStar t₀ pickT i).1 • descentDir gStar) - f x ≤
        -β₁ * (lineSearchSeq f ε β₁ x gStar t₀ pickT i).1 * ‖gStar‖
  · simp only [hcond, ↓reduceIte]
  · simp only [hcond, ↓reduceIte]

private lemma lsUpper_succ (f : EuclideanSpace ℝ (Fin n) → ℝ) (ε β₁ : ℝ)
    (x gStar : EuclideanSpace ℝ (Fin n)) (t₀ : ℝ) (pickT : ℕ → ℝ → ℝ → ℝ) (i : ℕ) :
    lsUpper f ε β₁ x gStar t₀ pickT (i + 1) =
      if f (x + lsStep f ε β₁ x gStar t₀ pickT i • descentDir gStar) - f x ≤
          -β₁ * lsStep f ε β₁ x gStar t₀ pickT i * ‖gStar‖ then
        lsUpper f ε β₁ x gStar t₀ pickT i
      else
        lsStep f ε β₁ x gStar t₀ pickT i := by
  simp only [lsUpper, lsStep, lineSearchSeq]
  by_cases hcond :
      f (x + (lineSearchSeq f ε β₁ x gStar t₀ pickT i).1 • descentDir gStar) - f x ≤
        -β₁ * (lineSearchSeq f ε β₁ x gStar t₀ pickT i).1 * ‖gStar‖
  · simp only [hcond, ↓reduceIte]
  · simp only [hcond, ↓reduceIte]

private lemma lsStep_succ (f : EuclideanSpace ℝ (Fin n) → ℝ) (ε β₁ : ℝ)
    (x gStar : EuclideanSpace ℝ (Fin n)) (t₀ : ℝ) (pickT : ℕ → ℝ → ℝ → ℝ) (i : ℕ) :
    lsStep f ε β₁ x gStar t₀ pickT (i + 1) =
      pickT i (lsLower f ε β₁ x gStar t₀ pickT (i + 1))
        (lsUpper f ε β₁ x gStar t₀ pickT (i + 1)) := by
  simp only [lsStep, lsLower, lsUpper, lineSearchSeq]
  by_cases hcond :
      f (x + (lineSearchSeq f ε β₁ x gStar t₀ pickT i).1 • descentDir gStar) - f x ≤
        -β₁ * (lineSearchSeq f ε β₁ x gStar t₀ pickT i).1 * ‖gStar‖
  · simp only [hcond, ↓reduceIte]
  · simp only [hcond, ↓reduceIte]

/-- Unconditional bracket invariant for Algorithm 1: for every `i : ℕ`,
`0 ≤ t^l_i < t_i < t^u_i ≤ ε` and `t^l_i ≤ t^l_{i+1}`, `t^u_{i+1} ≤ t^u_i`,
and `t^l_i` satisfies the sufficient decrease test. -/
theorem lineSearch_bracket_invariant
    (f : EuclideanSpace ℝ (Fin n) → ℝ) {ε : ℝ} (β₁ : ℝ) {ζ t₀ : ℝ}
    (hζ0 : 0 < ζ) (ht₀0 : 0 < t₀) (ht₀ε : t₀ < ε)
    (x gStar : EuclideanSpace ℝ (Fin n)) (pickT : ℕ → ℝ → ℝ → ℝ)
    (hpick : ∀ i a b, a < b → pickT i a b ∈ Set.Icc (a + ζ * (b - a)) (b - ζ * (b - a))) :
    ∀ i : ℕ,
      0 ≤ lsLower f ε β₁ x gStar t₀ pickT i ∧
      lsLower f ε β₁ x gStar t₀ pickT i < lsStep f ε β₁ x gStar t₀ pickT i ∧
      lsStep f ε β₁ x gStar t₀ pickT i < lsUpper f ε β₁ x gStar t₀ pickT i ∧
      lsUpper f ε β₁ x gStar t₀ pickT i ≤ ε ∧
      f (x + lsLower f ε β₁ x gStar t₀ pickT i • descentDir gStar) - f x ≤
        -β₁ * lsLower f ε β₁ x gStar t₀ pickT i * ‖gStar‖ := by
  intro i
  induction i with
  | zero =>
    simp only [lsLower_zero, lsStep_zero, lsUpper_zero, zero_smul, add_zero, sub_self, mul_zero,
      zero_mul]
    exact ⟨le_rfl, ht₀0, ht₀ε, le_rfl, le_rfl⟩
  | succ i ih =>
    rcases ih with ⟨h0L, hLt, htU, hUε, hT_L⟩
    set t := lsStep f ε β₁ x gStar t₀ pickT
    set tL := lsLower f ε β₁ x gStar t₀ pickT
    set tU := lsUpper f ε β₁ x gStar t₀ pickT
    have hLU' : 0 ≤ tL (i + 1) ∧ tL (i + 1) < tU (i + 1) ∧ tU (i + 1) ≤ ε ∧
        f (x + tL (i + 1) • descentDir gStar) - f x ≤ -β₁ * tL (i + 1) * ‖gStar‖ := by
      dsimp only [tL, tU]
      rw [lsLower_succ, lsUpper_succ]
      split_ifs with hcond
      · exact ⟨h0L.trans hLt.le, htU, hUε, hcond⟩
      · exact ⟨h0L, hLt, htU.le.trans hUε, hT_L⟩
    rcases hLU' with ⟨h0L', hLU_lt, hU'ε, hT_L'⟩
    obtain ⟨hmem_lo, hmem_hi⟩ := hpick i (tL (i + 1)) (tU (i + 1)) hLU_lt
    have hlen_pos : 0 < tU (i + 1) - tL (i + 1) := sub_pos.2 hLU_lt
    have hstep : t (i + 1) = pickT i (tL (i + 1)) (tU (i + 1)) :=
      lsStep_succ f ε β₁ x gStar t₀ pickT i
    refine ⟨h0L', ?_, ?_, hU'ε, hT_L'⟩
    · have h1 : tL (i + 1) < tL (i + 1) + ζ * (tU (i + 1) - tL (i + 1)) :=
        lt_add_of_pos_right _ (mul_pos hζ0 hlen_pos)
      linarith [hstep, hmem_lo]
    · have h1 : tU (i + 1) - ζ * (tU (i + 1) - tL (i + 1)) < tU (i + 1) :=
        sub_lt_self _ (mul_pos hζ0 hlen_pos)
      linarith [hstep, hmem_hi]

/-- **Lemma 3.2 (i) (, `\eqref{L2-1}`, `\eqref{L2-2}`)**: monotonicity and geometric
contraction of `[t^l_i, t^u_i]` along Algorithm 1. -/
theorem lineSearch_nonterm_bounds
    (f : EuclideanSpace ℝ (Fin n) → ℝ) {ε : ℝ} (β₁ : ℝ) {ζ t₀ : ℝ}
    (hζ0 : 0 < ζ) (ht₀0 : 0 < t₀) (ht₀ε : t₀ < ε)
    (x gStar : EuclideanSpace ℝ (Fin n)) (pickT : ℕ → ℝ → ℝ → ℝ)
    (hpick : ∀ i a b, a < b → pickT i a b ∈ Set.Icc (a + ζ * (b - a)) (b - ζ * (b - a))) :
    (∀ i : ℕ,
      lsStep f ε β₁ x gStar t₀ pickT i = lsLower f ε β₁ x gStar t₀ pickT (i + 1) ∨
      lsStep f ε β₁ x gStar t₀ pickT i = lsUpper f ε β₁ x gStar t₀ pickT (i + 1)) ∧
    (∀ i : ℕ, 1 ≤ i →
      0 < lsUpper f ε β₁ x gStar t₀ pickT (i + 1) - lsLower f ε β₁ x gStar t₀ pickT (i + 1) ∧
      lsUpper f ε β₁ x gStar t₀ pickT (i + 1) - lsLower f ε β₁ x gStar t₀ pickT (i + 1) ≤
        (1 - ζ) * (lsUpper f ε β₁ x gStar t₀ pickT i - lsLower f ε β₁ x gStar t₀ pickT i)) ∧
    (∀ i : ℕ,
      0 ≤ lsLower f ε β₁ x gStar t₀ pickT i ∧
      lsLower f ε β₁ x gStar t₀ pickT i ≤ lsLower f ε β₁ x gStar t₀ pickT (i + 1) ∧
      lsLower f ε β₁ x gStar t₀ pickT (i + 1) < lsUpper f ε β₁ x gStar t₀ pickT (i + 1) ∧
      lsUpper f ε β₁ x gStar t₀ pickT (i + 1) ≤ lsUpper f ε β₁ x gStar t₀ pickT i ∧
      lsUpper f ε β₁ x gStar t₀ pickT i ≤ ε) := by
  have hinv := lineSearch_bracket_invariant f β₁ hζ0 ht₀0 ht₀ε x gStar pickT hpick
  refine ⟨fun i ↦ ?_, fun i hi ↦ ?_, fun i ↦ ?_⟩
  · rw [lsLower_succ, lsUpper_succ]
    split_ifs <;> simp
  · rcases hinv i with ⟨_, hLt, htU, _, _⟩
    rcases hinv (i + 1) with ⟨_, hLt', htU', _, _⟩
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hi
    have hLU_j : lsLower f ε β₁ x gStar t₀ pickT (j + 1) <
        lsUpper f ε β₁ x gStar t₀ pickT (j + 1) := hLt.trans htU
    obtain ⟨hlo, hhi⟩ := hpick j (lsLower f ε β₁ x gStar t₀ pickT (j + 1))
      (lsUpper f ε β₁ x gStar t₀ pickT (j + 1)) hLU_j
    rw [← lsStep_succ f ε β₁ x gStar t₀ pickT j] at hlo hhi
    refine ⟨sub_pos.2 (hLt'.trans htU'), ?_⟩
    rw [lsLower_succ, lsUpper_succ]
    split_ifs
    · have : lsUpper f ε β₁ x gStar t₀ pickT (j + 1) - lsStep f ε β₁ x gStar t₀ pickT (j + 1) ≤
          (1 - ζ) * (lsUpper f ε β₁ x gStar t₀ pickT (j + 1) -
            lsLower f ε β₁ x gStar t₀ pickT (j + 1)) := by linarith
      exact this
    · have : lsStep f ε β₁ x gStar t₀ pickT (j + 1) - lsLower f ε β₁ x gStar t₀ pickT (j + 1) ≤
          (1 - ζ) * (lsUpper f ε β₁ x gStar t₀ pickT (j + 1) -
            lsLower f ε β₁ x gStar t₀ pickT (j + 1)) := by linarith
      exact this
  · rcases hinv i with ⟨h0L, hLt, htU, hUε, _⟩
    rcases hinv (i + 1) with ⟨_, hLt', htU', _, _⟩
    refine ⟨h0L, ?_, hLt'.trans htU', ?_, hUε⟩
    · rw [lsLower_succ]
      split_ifs
      · exact hLt.le
      · exact le_rfl
    · rw [lsUpper_succ]
      split_ifs
      · exact le_rfl
      · exact htU.le

/-- **Lemma 3.2 (ii)**: when `f` is continuous (e.g. locally Lipschitz), the
brackets `t^l_i`, `t^u_i`, and steps `t_i` converge to a common `t* ∈ [0, ε]` satisfying
`f(x + t* d) - f(x) ≤ -β₁ t* ‖g*‖`. -/
theorem lineSearch_nonterm_tendsto
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : Continuous f) {ε β₁ ζ t₀ : ℝ}
    (hζ0 : 0 < ζ) (ht₀0 : 0 < t₀) (ht₀ε : t₀ < ε)
    (x gStar : EuclideanSpace ℝ (Fin n)) (pickT : ℕ → ℝ → ℝ → ℝ)
    (hpick : ∀ i a b, a < b → pickT i a b ∈ Set.Icc (a + ζ * (b - a)) (b - ζ * (b - a))) :
    ∃ tStar ∈ Set.Icc 0 ε,
      Monotone (lsLower f ε β₁ x gStar t₀ pickT) ∧
      Antitone (lsUpper f ε β₁ x gStar t₀ pickT) ∧
      Tendsto (lsLower f ε β₁ x gStar t₀ pickT) atTop (𝓝 tStar) ∧
      Tendsto (lsUpper f ε β₁ x gStar t₀ pickT) atTop (𝓝 tStar) ∧
      Tendsto (lsStep f ε β₁ x gStar t₀ pickT) atTop (𝓝 tStar) ∧
      f (x + tStar • descentDir gStar) - f x ≤ -β₁ * tStar * ‖gStar‖ := by
  obtain ⟨_, hcontr, hmono_step⟩ :=
    lineSearch_nonterm_bounds f β₁ hζ0 ht₀0 ht₀ε x gStar pickT hpick
  have hinv := lineSearch_bracket_invariant f β₁ hζ0 ht₀0 ht₀ε x gStar pickT hpick
  set t := lsStep f ε β₁ x gStar t₀ pickT
  set tL := lsLower f ε β₁ x gStar t₀ pickT
  set tU := lsUpper f ε β₁ x gStar t₀ pickT
  have hL_mono : Monotone tL := monotone_nat_of_le_succ fun i ↦ (hmono_step i).2.1
  have hU_anti : Antitone tU := antitone_nat_of_succ_le fun i ↦ (hmono_step i).2.2.2.1
  have hL_bdd : BddAbove (Set.range tL) := by
    refine ⟨ε, ?_⟩
    rintro _ ⟨i, rfl⟩
    exact ((hinv i).2.1.trans (hinv i).2.2.1).le.trans (hinv i).2.2.2.1
  set tStar : ℝ := sSup (Set.range tL)
  have htStar_lub : IsLUB (Set.range tL) tStar := isLUB_csSup (Set.range_nonempty tL) hL_bdd
  have htL_tend : Tendsto tL atTop (𝓝 tStar) := tendsto_atTop_isLUB hL_mono htStar_lub
  have htStar_mem : tStar ∈ Set.Icc 0 ε := by
    refine ⟨(hinv 0).1.trans (htStar_lub.1 ⟨0, rfl⟩), htStar_lub.2 ?_⟩
    rintro _ ⟨i, rfl⟩
    exact ((hinv i).2.1.trans (hinv i).2.2.1).le.trans (hinv i).2.2.2.1
  have hdiff_bound : ∀ m : ℕ, tU (m + 1) - tL (m + 1) ≤ (1 - ζ) ^ m * (tU 1 - tL 1) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hcm := (hcontr (m + 1) (Nat.le_add_left 1 m)).2
      have h1ζ : 0 ≤ 1 - ζ := by
        have hlu := (hinv 1).2.1.trans (hinv 1).2.2.1
        have hc1 := (hcontr 1 le_rfl).2
        have hpos := (hcontr 1 le_rfl).1
        nlinarith
      calc tU (m + 1 + 1) - tL (m + 1 + 1)
          ≤ (1 - ζ) * (tU (m + 1) - tL (m + 1)) := hcm
        _ ≤ (1 - ζ) * ((1 - ζ) ^ m * (tU 1 - tL 1)) := mul_le_mul_of_nonneg_left ih h1ζ
        _ = (1 - ζ) ^ (m + 1) * (tU 1 - tL 1) := by rw [pow_succ']; ring
  have hdiff_tend : Tendsto (fun i ↦ tU i - tL i) atTop (𝓝 0) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    refine squeeze_zero (fun m ↦ sub_nonneg.2 ((hinv (m + 1)).2.1.trans (hinv (m + 1)).2.2.1).le)
      hdiff_bound ?_
    have h1ζ_nonneg : 0 ≤ 1 - ζ := by
      have hlu := (hinv 1).2.1.trans (hinv 1).2.2.1
      have hc1 := (hcontr 1 le_rfl).2
      have hpos := (hcontr 1 le_rfl).1
      nlinarith
    have hpow : Tendsto (fun m : ℕ ↦ (1 - ζ) ^ m) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one h1ζ_nonneg (by linarith)
    simpa using hpow.mul_const (tU 1 - tL 1)
  have htU_tend : Tendsto tU atTop (𝓝 tStar) := by
    have heq : tU = fun i ↦ tL i + (tU i - tL i) := funext fun i ↦ by ring
    rw [heq]
    simpa using htL_tend.add hdiff_tend
  have ht_tend : Tendsto t atTop (𝓝 tStar) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le htL_tend htU_tend
      (fun i ↦ (hinv i).2.1.le) (fun i ↦ (hinv i).2.2.1.le)
  have hT_star : f (x + tStar • descentDir gStar) - f x ≤ -β₁ * tStar * ‖gStar‖ := by
    have h_lhs : Tendsto (fun i ↦ f (x + tL i • descentDir gStar) - f x) atTop
        (𝓝 (f (x + tStar • descentDir gStar) - f x)) := by
      have harg : Tendsto (fun i ↦ x + tL i • descentDir gStar) atTop
          (𝓝 (x + tStar • descentDir gStar)) :=
        tendsto_const_nhds.add (htL_tend.smul_const (descentDir gStar))
      exact (hf.continuousAt.tendsto.comp harg).sub tendsto_const_nhds
    have h_rhs : Tendsto (fun i ↦ -β₁ * tL i * ‖gStar‖) atTop (𝓝 (-β₁ * tStar * ‖gStar‖)) :=
      (tendsto_const_nhds.mul htL_tend).mul_const ‖gStar‖
    exact le_of_tendsto_of_tendsto' h_lhs h_rhs fun i ↦ (hinv i).2.2.2.2
  exact ⟨tStar, htStar_mem, hL_mono, hU_anti, htL_tend, htU_tend, ht_tend, hT_star⟩

/-- **Lemma 3.2 (iii)**: when Algorithm 1 does not terminate, the set
`ℐ = {i | t^u_{i+1} = t_i}` is infinite. -/
theorem lineSearch_nonterm_infinite_upper
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : Continuous f) {ε β₁ β₂ ζ tBar t₀ : ℝ}
    {p : ℕ} (hζ0 : 0 < ζ) (htBar0 : 0 < tBar)
    (htBart₀ : tBar < t₀) (ht₀ε : t₀ < ε) (hp : 0 < p)
    (x gStar : EuclideanSpace ℝ (Fin n)) (pickT : ℕ → ℝ → ℝ → ℝ)
    (hpick : ∀ i a b, a < b → pickT i a b ∈ Set.Icc (a + ζ * (b - a)) (b - ζ * (b - a)))
    (ξ : ℕ → EuclideanSpace ℝ (Fin n))
    (hnoStop : ∀ i, ¬ lsStops f x gStar β₁ β₂ tBar t₀ p ξ i) :
    {i : ℕ | lsUpper f ε β₁ x gStar t₀ pickT (i + 1) =
      lsStep f ε β₁ x gStar t₀ pickT i}.Infinite := by
  have ht₀0 : 0 < t₀ := htBar0.trans htBart₀
  have hinv := lineSearch_bracket_invariant f β₁ hζ0 ht₀0 ht₀ε x gStar pickT hpick
  obtain ⟨tStar, _, _, _, _, htU_tend, _, hT_star⟩ :=
    lineSearch_nonterm_tendsto hf hζ0 ht₀0 ht₀ε x gStar pickT hpick
  set t := lsStep f ε β₁ x gStar t₀ pickT
  set tU := lsUpper f ε β₁ x gStar t₀ pickT
  set Iset : Set ℕ := {i : ℕ | tU (i + 1) = t i}
  have hI_iff : ∀ i : ℕ,
      i ∈ Iset ↔ ¬ (f (x + t i • descentDir gStar) - f x ≤ -β₁ * t i * ‖gStar‖) := by
    intro i
    change tU (i + 1) = t i ↔ _
    dsimp only [tU, t]
    rw [lsUpper_succ]
    split_ifs with hcond
    · exact ⟨fun heq ↦ False.elim ((hinv i).2.2.1.ne' heq), fun hn ↦ False.elim (hn hcond)⟩
    · exact ⟨fun _ ↦ hcond, fun _ ↦ rfl⟩
  have hI_ne : Iset.Nonempty := by
    by_contra hI_empty
    rw [Set.not_nonempty_iff_eq_empty] at hI_empty
    have h0_not : (0 : ℕ) ∉ Iset := by simp [hI_empty]
    have h0_cond : f (x + t 0 • descentDir gStar) - f x ≤ -β₁ * t 0 * ‖gStar‖ := by
      by_contra hn
      exact h0_not ((hI_iff 0).2 hn)
    dsimp only [t] at h0_cond
    rw [lsStep_zero] at h0_cond
    have hbar_p : lsBarStep t₀ p p = t₀ := lsBarStep_self ht₀0 hp
    have hstop_p : lsStopsDescent f x gStar β₁ tBar t₀ p p := by
      rw [lsStopsDescent_def, hbar_p]
      exact ⟨h0_cond, htBart₀.le⟩
    exact hnoStop p (Or.inl hstop_p)
  by_contra hI_fin
  rw [Set.not_infinite] at hI_fin
  let I_finset : Finset ℕ := hI_fin.toFinset
  have hI_finset_ne : I_finset.Nonempty := by
    obtain ⟨i₀, hi₀⟩ := hI_ne
    exact ⟨i₀, hI_fin.mem_toFinset.2 hi₀⟩
  set i₀ : ℕ := I_finset.max' hI_finset_ne
  have hi₀_mem : i₀ ∈ Iset := hI_fin.mem_toFinset.1 (Finset.max'_mem I_finset hI_finset_ne)
  have hconst : ∀ j : ℕ, tU (i₀ + 1 + j) = tU (i₀ + 1) := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      have hj_not : i₀ + 1 + j ∉ Iset := fun hmem ↦ by
        have hle : i₀ + 1 + j ≤ i₀ :=
          Finset.le_max' I_finset _ (hI_fin.mem_toFinset.2 hmem)
        omega
      have hnot_cond : f (x + t (i₀ + 1 + j) • descentDir gStar) - f x ≤
          -β₁ * t (i₀ + 1 + j) * ‖gStar‖ := by
        by_contra hn
        exact hj_not ((hI_iff (i₀ + 1 + j)).2 hn)
      have hsucc : tU (i₀ + 1 + j + 1) = tU (i₀ + 1 + j) := by
        change lsUpper f ε β₁ x gStar t₀ pickT (i₀ + 1 + j + 1) =
          lsUpper f ε β₁ x gStar t₀ pickT (i₀ + 1 + j)
        rw [lsUpper_succ]
        simp only [show f (x + lsStep f ε β₁ x gStar t₀ pickT (i₀ + 1 + j) •
            descentDir gStar) - f x ≤
            -β₁ * lsStep f ε β₁ x gStar t₀ pickT (i₀ + 1 + j) * ‖gStar‖ from hnot_cond,
          ↓reduceIte]
      exact hsucc.trans ih
  have htStar_eq : tU (i₀ + 1) = tStar := by
    have hlim₁ : Tendsto (fun j ↦ tU (i₀ + 1 + j)) atTop (𝓝 (tU (i₀ + 1))) := by
      simp_rw [hconst]
      exact tendsto_const_nhds
    have hlim₂ : Tendsto (fun j ↦ tU (i₀ + 1 + j)) atTop (𝓝 tStar) := by
      simp_rw [Nat.add_comm (i₀ + 1)]
      exact htU_tend.comp (tendsto_add_atTop_nat (i₀ + 1))
    exact tendsto_nhds_unique hlim₁ hlim₂
  have ht_eq : t i₀ = tStar := (hi₀_mem.symm).trans htStar_eq
  have hgt := (hI_iff i₀).1 hi₀_mem
  rw [ht_eq] at hgt
  exact hgt hT_star

private lemma bddAbove_diffQuot_of_locallyLipschitz
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : LocallyLipschitz f)
    (z d : EuclideanSpace ℝ (Fin n)) {h : ℕ → ℝ} (hh_pos : ∀ m, 0 < h m)
    (hh_tend : Tendsto h atTop (𝓝 0)) :
    Filter.IsBoundedUnder (· ≤ ·) atTop (fun m ↦ (f (z + h m • d) - f z) / h m) := by
  obtain ⟨K, U, hU, hLip⟩ := hf z
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hU
  have hev : ∀ᶠ m in atTop, h m * ‖d‖ < r := by
    have ht : Tendsto (fun m ↦ h m * ‖d‖) atTop (𝓝 0) := by
      simpa using hh_tend.mul_const ‖d‖
    exact ht.eventually (gt_mem_nhds hr)
  refine ⟨(K : ℝ) * ‖d‖, hev.mono fun m hm ↦ ?_⟩
  have hz_mem : z ∈ U := mem_of_mem_nhds hU
  have hzh_mem : z + h m • d ∈ U := by
    refine hball ?_
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (hh_pos m).le]
    exact hm
  have hdist : dist (f (z + h m • d)) (f z) ≤ (K : ℝ) * dist (z + h m • d) z :=
    hLip.dist_le_mul (z + h m • d) hzh_mem z hz_mem
  rw [Real.dist_eq, dist_eq_norm, add_sub_cancel_left, norm_smul,
    Real.norm_of_nonneg (hh_pos m).le] at hdist
  have hle : f (z + h m • d) - f z ≤ (K : ℝ) * (h m * ‖d‖) := (le_abs_self _).trans hdist
  exact (div_le_iff₀ (hh_pos m)).2 (by linarith)

private lemma bddBelow_inner_of_locallyLipschitz
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : LocallyLipschitz f)
    (z d : EuclideanSpace ℝ (Fin n)) {h : ℕ → ℝ} (hh_pos : ∀ m, 0 < h m)
    (hh_tend : Tendsto h atTop (𝓝 0)) {ξ : ℕ → EuclideanSpace ℝ (Fin n)}
    (hξ : ∀ m, ξ m ∈ VariationalAnalysis.clarkeGradSubdiff f (z + h m • d)) :
    Filter.IsBoundedUnder (· ≥ ·) atTop (fun m ↦ ⟪ξ m, d⟫_ℝ) := by
  obtain ⟨K, hLip⟩ :=
    hf.locallyLipschitzOn.exists_lipschitzOnWith_of_compact (isCompact_closedBall z 2)
  have hev : ∀ᶠ m in atTop, h m * ‖d‖ < 1 := by
    have ht : Tendsto (fun m ↦ h m * ‖d‖) atTop (𝓝 0) := by
      simpa using hh_tend.mul_const ‖d‖
    exact ht.eventually (gt_mem_nhds zero_lt_one)
  refine ⟨-((K : ℝ) * ‖d‖), hev.mono fun m hm ↦ ?_⟩
  have hdist_le : dist (z + h m • d) z ≤ 1 := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (hh_pos m).le]
    exact hm.le
  have hLip_y : VariationalAnalysis.IsLocallyLipschitzWithAt (K : ℝ) f (z + h m • d) := by
    refine VariationalAnalysis.isLocallyLipschitzWithAt_coe_iff_exists_lipschitzOnWith.2 ?_
    refine ⟨Metric.ball z 2, Metric.isOpen_ball.mem_nhds ?_,
      hLip.mono Metric.ball_subset_closedBall⟩
    rw [Metric.mem_ball]
    exact hdist_le.trans_lt (by norm_num)
  have hnorm : ‖ξ m‖ ≤ K := hLip_y.norm_le_of_mem_clarkeGradSubdiff (hξ m)
  have hcs := abs_real_inner_le_norm (ξ m) d
  have hle : |⟪ξ m, d⟫_ℝ| ≤ (K : ℝ) * ‖d‖ :=
    hcs.trans (mul_le_mul_of_nonneg_right hnorm (norm_nonneg d))
  exact (abs_le.1 hle).1

/-- **Theorem 3.1**: under local Lipschitzness and weak upper semismoothness, Algorithm 1
terminates in finitely many
iterations. -/
theorem lineSearch_terminates
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : LocallyLipschitz f)
    (hwus : IsWeaklyUpperSemismooth f)
    {ε β₁ β₂ ζ tBar t₀ : ℝ} {p : ℕ}
    (hβ₁₂ : β₁ < β₂)
    (hζ0 : 0 < ζ)
    (htBar0 : 0 < tBar) (hp : 0 < p)
    (htBart₀ : tBar < t₀) (ht₀ε : t₀ < ε)
    (x gStar : EuclideanSpace ℝ (Fin n)) (hgStar : gStar ≠ 0)
    (pickT : ℕ → ℝ → ℝ → ℝ)
    (hpick : ∀ i a b, a < b → pickT i a b ∈ Set.Icc (a + ζ * (b - a)) (b - ζ * (b - a)))
    (ξ : ℕ → EuclideanSpace ℝ (Fin n))
    (hξ : ∀ i, ξ i ∈ VariationalAnalysis.clarkeGradSubdiff f
      (x + lsStep f ε β₁ x gStar t₀ pickT i • descentDir gStar)) :
    ∃ i : ℕ, lsStops f x gStar β₁ β₂ tBar t₀ p ξ i := by
  by_contra hno
  push Not at hno
  have ht₀0 : 0 < t₀ := htBar0.trans htBart₀
  have hinv := lineSearch_bracket_invariant f β₁ hζ0 ht₀0 ht₀ε x gStar pickT hpick
  obtain ⟨tStar, _, _, hU_anti, _, htU_tend, ht_tend, hT_star⟩ :=
    lineSearch_nonterm_tendsto hf.continuous hζ0 ht₀0 ht₀ε x gStar pickT hpick
  have hI_inf := lineSearch_nonterm_infinite_upper hf.continuous hζ0 htBar0 htBart₀
    ht₀ε hp x gStar pickT hpick ξ hno
  set t := lsStep f ε β₁ x gStar t₀ pickT
  set tU := lsUpper f ε β₁ x gStar t₀ pickT
  set Iset : Set ℕ := {i : ℕ | tU (i + 1) = t i}
  let φ : ℕ → ℕ := Nat.rec (Classical.choose hI_inf.nonempty)
    (fun _ prev ↦ Classical.choose (hI_inf.exists_gt prev))
  have hφ_mem : ∀ m : ℕ, φ m ∈ Iset := by
    intro m
    cases m with
    | zero => exact Classical.choose_spec hI_inf.nonempty
    | succ m => exact (Classical.choose_spec (hI_inf.exists_gt (φ m))).1
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun m ↦
    (Classical.choose_spec (hI_inf.exists_gt (φ m))).2
  have hI_not_cond : ∀ i ∈ Iset,
      -(β₁ * t i * ‖gStar‖) < f (x + t i • descentDir gStar) - f x := by
    intro i hi
    have hneq : tU (i + 1) = t i := hi
    by_contra hle
    push Not at hle
    have hsucc : tU (i + 1) = tU i := by
      change lsUpper f ε β₁ x gStar t₀ pickT (i + 1) =
        lsUpper f ε β₁ x gStar t₀ pickT i
      rw [lsUpper_succ]
      simp only [show f (x + lsStep f ε β₁ x gStar t₀ pickT i • descentDir gStar) - f x ≤
          -β₁ * lsStep f ε β₁ x gStar t₀ pickT i * ‖gStar‖ by
        dsimp only [t] at hle
        linarith, ↓reduceIte]
    exact (hinv i).2.2.1.ne (hneq.symm.trans hsucc)
  set d := descentDir gStar
  set z := x + tStar • d
  let h : ℕ → ℝ := fun m ↦ t (φ m) - tStar
  have hh_anti : StrictAnti h := fun m₁ m₂ hm ↦ by
    have hlt_idx : φ m₁ + 1 ≤ φ m₂ := hφ_mono hm
    have heq1 : tU (φ m₁ + 1) = t (φ m₁) := hφ_mem m₁
    have ht_lt : t (φ m₂) < tU (φ m₂) := (hinv (φ m₂)).2.2.1
    have hU_le : tU (φ m₂) ≤ tU (φ m₁ + 1) := hU_anti hlt_idx
    dsimp only [h]
    linarith
  have hh_tend : Tendsto h atTop (𝓝 0) := by
    have ht_sub : Tendsto (fun m ↦ t (φ m)) atTop (𝓝 tStar) :=
      ht_tend.comp hφ_mono.tendsto_atTop
    simpa [h] using ht_sub.sub_const tStar
  have htStar_le_tU : ∀ k : ℕ, tStar ≤ tU k := fun k ↦
    le_of_tendsto htU_tend ((eventually_ge_atTop k).mono fun j hj ↦ hU_anti hj)
  have hh_pos : ∀ m : ℕ, 0 < h m := fun m ↦ by
    have hlt_sub : t (φ (m + 1)) < t (φ m) := by linarith [hh_anti (Nat.lt_succ_self m)]
    have hle_star : tStar ≤ t (φ (m + 1)) := by
      have heq := hφ_mem (m + 1)
      change tU (φ (m + 1) + 1) = t (φ (m + 1)) at heq
      rw [← heq]
      exact htStar_le_tU (φ (m + 1) + 1)
    dsimp only [h]
    linarith
  have hξ_sub : ∀ m : ℕ, ξ (φ m) ∈ VariationalAnalysis.clarkeGradSubdiff f (z + h m • d) := by
    intro m
    have hz_eq : z + h m • d = x + t (φ m) • d := by
      dsimp only [z, h]
      rw [add_assoc, ← add_smul]
      congr 1
      ring_nf
    rw [hz_eq]
    exact hξ (φ m)
  have hwus_ineq := (isWeaklyUpperSemismooth_def f).1 hwus z d h (fun m ↦ ξ (φ m))
    hh_pos hh_anti hh_tend hξ_sub
  have hdiff_gt : ∀ m : ℕ, -(β₁ * ‖gStar‖) < (f (z + h m • d) - f z) / h m := by
    intro m
    have hz_eq : z + h m • d = x + t (φ m) • d := by
      dsimp only [z, h]
      rw [add_assoc, ← add_smul]
      congr 1
      ring_nf
    rw [hz_eq]
    have h1 := hI_not_cond (φ m) (hφ_mem m)
    have h2 : f z - f x ≤ -β₁ * tStar * ‖gStar‖ := hT_star
    have hnum : -(β₁ * ‖gStar‖) * h m < f (x + t (φ m) • d) - f z := by
      dsimp only [h]
      linarith
    exact (lt_div_iff₀ (hh_pos m)).2 hnum
  have hliminf_ge : -(β₁ * ‖gStar‖) ≤
      Filter.liminf (fun m ↦ (f (z + h m • d) - f z) / h m) atTop :=
    Filter.le_liminf_of_le
      (bddAbove_diffQuot_of_locallyLipschitz hf z d hh_pos hh_tend).isCoboundedUnder_ge
      (Eventually.of_forall fun m ↦ (hdiff_gt m).le)
  have hcut_lt : ∀ m : ℕ, ⟪ξ (φ m), d⟫_ℝ < -(β₂ * ‖gStar‖) := fun m ↦ by
    have hn := hno (φ m)
    rw [lsStops_def, lsStopsCut_def, not_or] at hn
    exact lt_of_not_ge hn.2
  have hlimsup_le : Filter.limsup (fun m ↦ ⟪ξ (φ m), d⟫_ℝ) atTop ≤ -(β₂ * ‖gStar‖) :=
    Filter.limsup_le_of_le
      (bddBelow_inner_of_locallyLipschitz hf z d hh_pos hh_tend hξ_sub).isCoboundedUnder_le
      (Eventually.of_forall fun m ↦ (hcut_lt m).le)
  have hnorm_pos : 0 < ‖gStar‖ := norm_pos_iff.2 hgStar
  nlinarith

/-- First stopping index `i_stop` of Algorithm 1 (`T-PLS`), obtained from Theorem 3.1. -/
noncomputable def twoPointLineSearchIdx
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : LocallyLipschitz f)
    (hwus : IsWeaklyUpperSemismooth f)
    {ε β₁ β₂ ζ tBar t₀ : ℝ} {p : ℕ}
    (hβ₁₂ : β₁ < β₂)
    (hζ0 : 0 < ζ)
    (htBar0 : 0 < tBar) (hp : 0 < p)
    (htBart₀ : tBar < t₀) (ht₀ε : t₀ < ε)
    (x gStar : EuclideanSpace ℝ (Fin n)) (hgStar : gStar ≠ 0)
    (pickT : ℕ → ℝ → ℝ → ℝ)
    (hpick : ∀ i a b, a < b → pickT i a b ∈ Set.Icc (a + ζ * (b - a)) (b - ζ * (b - a)))
    (ξ : ℕ → EuclideanSpace ℝ (Fin n))
    (hξ : ∀ i, ξ i ∈ VariationalAnalysis.clarkeGradSubdiff f
      (x + lsStep f ε β₁ x gStar t₀ pickT i • descentDir gStar)) : ℕ := by
  classical
  exact Nat.find (lineSearch_terminates hf hwus hβ₁₂ hζ0 htBar0 hp htBart₀ ht₀ε
    x gStar hgStar pickT hpick ξ hξ)

/-- Output indicator `I ∈ {false, true}` (representing `0, 1`) of Algorithm 1 (`T-PLS`). -/
noncomputable def twoPointLineSearchBool
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : LocallyLipschitz f)
    (hwus : IsWeaklyUpperSemismooth f)
    {ε β₁ β₂ ζ tBar t₀ : ℝ} {p : ℕ}
    (hβ₁₂ : β₁ < β₂)
    (hζ0 : 0 < ζ)
    (htBar0 : 0 < tBar) (hp : 0 < p)
    (htBart₀ : tBar < t₀) (ht₀ε : t₀ < ε)
    (x gStar : EuclideanSpace ℝ (Fin n)) (hgStar : gStar ≠ 0)
    (pickT : ℕ → ℝ → ℝ → ℝ)
    (hpick : ∀ i a b, a < b → pickT i a b ∈ Set.Icc (a + ζ * (b - a)) (b - ζ * (b - a)))
    (ξ : ℕ → EuclideanSpace ℝ (Fin n))
    (hξ : ∀ i, ξ i ∈ VariationalAnalysis.clarkeGradSubdiff f
      (x + lsStep f ε β₁ x gStar t₀ pickT i • descentDir gStar)) : Bool := by
  classical
  exact decide (lsStopsDescent f x gStar β₁ tBar t₀ p
    (twoPointLineSearchIdx hf hwus hβ₁₂ hζ0 htBar0 hp htBart₀ ht₀ε
      x gStar hgStar pickT hpick ξ hξ))

/-- Output vector `s ∈ ℝ^n` of Algorithm 1 (`T-PLS`): either `x + \bar{t}_i d` (when `I = true`)
or the subgradient `ξ_i ∈ ∂_ε f(x)` (when `I = false`). -/
noncomputable def twoPointLineSearchPoint
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : LocallyLipschitz f)
    (hwus : IsWeaklyUpperSemismooth f)
    {ε β₁ β₂ ζ tBar t₀ : ℝ} {p : ℕ}
    (hβ₁₂ : β₁ < β₂)
    (hζ0 : 0 < ζ)
    (htBar0 : 0 < tBar) (hp : 0 < p)
    (htBart₀ : tBar < t₀) (ht₀ε : t₀ < ε)
    (x gStar : EuclideanSpace ℝ (Fin n)) (hgStar : gStar ≠ 0)
    (pickT : ℕ → ℝ → ℝ → ℝ)
    (hpick : ∀ i a b, a < b → pickT i a b ∈ Set.Icc (a + ζ * (b - a)) (b - ζ * (b - a)))
    (ξ : ℕ → EuclideanSpace ℝ (Fin n))
    (hξ : ∀ i, ξ i ∈ VariationalAnalysis.clarkeGradSubdiff f
      (x + lsStep f ε β₁ x gStar t₀ pickT i • descentDir gStar)) :
    EuclideanSpace ℝ (Fin n) :=
  let idx := twoPointLineSearchIdx hf hwus hβ₁₂ hζ0 htBar0 hp htBart₀ ht₀ε
    x gStar hgStar pickT hpick ξ hξ
  if twoPointLineSearchBool hf hwus hβ₁₂ hζ0 htBar0 hp htBart₀ ht₀ε
      x gStar hgStar pickT hpick ξ hξ then
    x + lsBarStep t₀ p idx • descentDir gStar
  else
    ξ idx

/-- Postcondition satisfied by the output `(s, I)` of Algorithm 1 (`T-PLS`):
- if `I = true`, then `s = x + τ • descentDir gStar` with `tBar ≤ τ ≤ 1` and sufficient decrease
  `f s - f x ≤ -β₁ * τ * ‖gStar‖`;
- if `I = false`, then `s ∈ goldsteinOpenSubdiff f ε x` and `-(β₂ * ‖gStar‖) ≤ ⟪s, d⟫_ℝ`. -/
theorem twoPointLineSearch_spec
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : LocallyLipschitz f)
    (hwus : IsWeaklyUpperSemismooth f)
    {ε β₁ β₂ ζ tBar t₀ : ℝ} {p : ℕ}
    (hε1 : ε ≤ 1) (hβ₁₂ : β₁ < β₂)
    (hζ0 : 0 < ζ)
    (htBar0 : 0 < tBar) (hp : 0 < p)
    (htBart₀ : tBar < t₀) (ht₀ε : t₀ < ε)
    (x gStar : EuclideanSpace ℝ (Fin n)) (hgStar : gStar ≠ 0)
    (pickT : ℕ → ℝ → ℝ → ℝ)
    (hpick : ∀ i a b, a < b → pickT i a b ∈ Set.Icc (a + ζ * (b - a)) (b - ζ * (b - a)))
    (ξ : ℕ → EuclideanSpace ℝ (Fin n))
    (hξ : ∀ i, ξ i ∈ VariationalAnalysis.clarkeGradSubdiff f
      (x + lsStep f ε β₁ x gStar t₀ pickT i • descentDir gStar)) :
    let b := twoPointLineSearchBool hf hwus hβ₁₂ hζ0 htBar0 hp htBart₀ ht₀ε
      x gStar hgStar pickT hpick ξ hξ
    let s := twoPointLineSearchPoint hf hwus hβ₁₂ hζ0 htBar0 hp htBart₀ ht₀ε
      x gStar hgStar pickT hpick ξ hξ
    (b = true → ∃ τ : ℝ, tBar ≤ τ ∧ τ ≤ 1 ∧ s = x + τ • descentDir gStar ∧
      f s - f x ≤ -β₁ * τ * ‖gStar‖) ∧
    (b = false → s ∈ goldsteinOpenSubdiff f ε x ∧
      -(β₂ * ‖gStar‖) ≤ ⟪s, descentDir gStar⟫_ℝ) := by
  classical
  set idx := twoPointLineSearchIdx hf hwus hβ₁₂ hζ0 htBar0 hp htBart₀ ht₀ε
    x gStar hgStar pickT hpick ξ hξ
  have hstop : lsStops f x gStar β₁ β₂ tBar t₀ p ξ idx :=
    Nat.find_spec (lineSearch_terminates hf hwus hβ₁₂ hζ0 htBar0 hp htBart₀ ht₀ε
      x gStar hgStar pickT hpick ξ hξ)
  have ht₀0 : 0 < t₀ := htBar0.trans htBart₀
  have ht₀1 : t₀ ≤ 1 := ht₀ε.le.trans hε1
  have hinv := lineSearch_bracket_invariant f β₁ hζ0 ht₀0 ht₀ε x gStar pickT hpick idx
  constructor
  · intro hb
    have hdesc : lsStopsDescent f x gStar β₁ tBar t₀ p idx := by
      simpa [twoPointLineSearchBool, decide_eq_true_eq] using hb
    have hs : twoPointLineSearchPoint hf hwus hβ₁₂ hζ0 htBar0 hp htBart₀ ht₀ε
        x gStar hgStar pickT hpick ξ hξ = x + lsBarStep t₀ p idx • descentDir gStar := by
      simp [twoPointLineSearchPoint, hb, idx]
    exact ⟨lsBarStep t₀ p idx, hdesc.2, lsBarStep_le_one ht₀0 ht₀1 p idx, hs, hs ▸ hdesc.1⟩
  · intro hb
    have hnot_desc : ¬ lsStopsDescent f x gStar β₁ tBar t₀ p idx := by
      simpa [twoPointLineSearchBool, decide_eq_false_iff_not] using hb
    have hcut : lsStopsCut gStar β₂ ξ idx := hstop.resolve_left hnot_desc
    have hs : twoPointLineSearchPoint hf hwus hβ₁₂ hζ0 htBar0 hp htBart₀ ht₀ε
        x gStar hgStar pickT hpick ξ hξ = ξ idx := by
      simp [twoPointLineSearchPoint, hb, idx]
    rw [hs]
    refine ⟨clarkeGradSubdiff_subset_goldsteinOpenSubdiff ?_ (hξ idx), hcut⟩
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_descentDir hgStar,
      mul_one, Real.norm_of_nonneg (hinv.1.trans hinv.2.1.le)]
    exact hinv.2.2.1.trans_le hinv.2.2.2.1

end TwoPointLineSearch

end

end Papers.arxiv_2304_04028
