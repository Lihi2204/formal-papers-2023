module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohan Zhao, Kirill Serkh, "A Continuation
   Method for Fitting a Bandlimited Curve to Points in the Plane", arXiv:2301.04241v1,
   https://arxiv.org/abs/2301.04241v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2301_04241.BezierSpline
public import Papers.arxiv_2301_04241.Geometry

import Mathlib.Algebra.Order.Floor.Ring

/-!
# Closed Periodic C² Cubic Bézier Splines and Planar Witnesses

Formalization of §2.2.2 and §3.1 (closed curve interpolation) of *A Continuation Method for
Fitting a Bandlimited Curve to Points in the Plane* (`arXiv:2301.04241v1`) in Lean with standard
Lean axioms, building on `Papers.arxiv-2301.04241.BezierSpline`: cyclic tridiagonal systems
(`closedBezierSymmMatrix`, `closedBezierPaperMatrix`), exact periodic $C^1$/$C^2$ closure
equivalences, global $C^2$ regularity and periodicity of `closedCubicBezierSpline`, uniqueness of
control points, and non-degenerate planar witnesses in `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

- `closedBezier_deriv_closure_iff`, `closedBezier_secondDeriv_closure_iff`,
  `closedBezier_bres6_iff`, `closedBezier_bres7_iff`: periodic $C^1$/$C^2$ closure equivalences.
- `cycNext`, `cycPrev`, `closedBezierSymmMatrix`, `closedBezierSymmMatrix_strictlyRowDiagDominant`,
  `closedBezierSymmMatrix_isUnit`, `closedBezierPaperMatrix`, `closedBezierPaperMatrix_isUnit`,
  `closedBezier_system_eq_iff`, `closedBezier_paper_system_eq_iff`: cyclic tridiagonal matrices
  and equivalence between the symmetric system and the paper's eliminated system.
- `closedBezierP1`, `closedBezierP2`, `closedBezierControlPoints`, `closedCubicBezierSpline`,
  `closedCubicBezierSpline_periodic`, `closedCubicBezierSpline_eqOn_Icc`,
  `closedCubicBezierSpline_eqOn_compositeBernstein`, `closedCubicBezierSpline_knot`,
  `closedCubicBezierSpline_contDiff`, `closedCubicBezierSpline_contDiffOn`,
  `closedCubicBezierSpline_deriv_closure`, `closedCubicBezierSpline_secondDeriv_closure`,
  `closedCubicBezierSpline_unique_controlPoints`: closed periodic $C^2$ cubic Bézier spline.
- `exists_openCubicBezierSpline_euclideanTwo_witness`,
  `exists_closedCubicBezierSpline_square_witness`: non-degenerate planar witnesses in
  `EuclideanSpace ℝ (Fin 2)`.

## Source correspondence

From `test131.tex` (`arXiv:2301.04241v1`, §2.2.2, lines 650–703;
§3.1, lines 1068–1075):
- Lines 661 & 672:  ↔  in `closedBezier_deriv_closure_iff`.
- Lines 662 & 679:  ↔  in
  `closedBezier_secondDeriv_closure_iff`.
- Line 686:  in `closedBezier_bres6_iff`.
- Line 693:  in `closedBezier_bres7_iff`.
- Lines 697–702: cyclic tridiagonal system in `closedBezierSymmMatrix`, `closedBezierPaperMatrix`,
  `closedBezierP1`, and `closedBezierP2`.
- Line 1071:  in `closedCubicBezierSpline_eqOn_Icc` and
  `closedCubicBezierSpline_eqOn_compositeBernstein`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_04241

open scoped ContDiff

section ClosedSpline

variable {E : Type*}

/-- Endpoint $C^1$ closure equivalence (`eq:bcon3` ↔ `eq:bres4` at lines 661 and 672):
`B_{n+1}'(1) = B₁'(0)` holds iff `P_{(n+1)2} = 2 • C₀ - P₁₁` (`P₁₁ + P_{(n+1)2} = 2 C₀`). -/
theorem closedBezier_deriv_closure_iff [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Cn Pn₁ Pn₂ C₀ P₀₁ P₀₂ C₁ : E) :
    deriv (cubicBezier Cn Pn₁ Pn₂ C₀) 1 = deriv (cubicBezier C₀ P₀₁ P₀₂ C₁) 0 ↔
      Pn₂ = (2 : ℝ) • C₀ - P₀₁ :=
  cubicBezier_deriv_match_iff Cn Pn₁ Pn₂ C₀ P₀₁ P₀₂ C₁

/-- Endpoint $C^2$ closure equivalence (`eq:bcon4` ↔ `eq:bres5` at lines 662 and 679):
`B_{n+1}''(1) = B₁''(0)` holds iff `P_{(n+1)1} + 2 • P₁₁ = P₁₂ + 2 • P_{(n+1)2}`. -/
theorem closedBezier_secondDeriv_closure_iff [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Cn Pn₁ Pn₂ C₀ P₀₁ P₀₂ C₁ : E) :
    iteratedDeriv 2 (cubicBezier Cn Pn₁ Pn₂ C₀) 1 =
        iteratedDeriv 2 (cubicBezier C₀ P₀₁ P₀₂ C₁) 0 ↔
      Pn₁ + (2 : ℝ) • P₀₁ = P₀₂ + (2 : ℝ) • Pn₂ :=
  cubicBezier_secondDeriv_match_iff Cn Pn₁ Pn₂ C₀ P₀₁ P₀₂ C₁

/-- Eliminated last-interior $C^2$ closure equation (`eq:bres6` at line 686): substituting
`eq:res1` and `eq:bres4` into `B_n''(1) = B_{n+1}''(0)` gives
`P_{n,1} + 4 • P_{n+1,1} + P_{1,1} = 4 • C_n + 2 • C₀`. -/
theorem closedBezier_bres6_iff [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Cnprev Pnprev₁ Pnprev₂ Cn Pn₁ Pn₂ C₀ P₀₁ : E)
    (h1 : Pnprev₂ = (2 : ℝ) • Cn - Pn₁) (h2 : Pn₂ = (2 : ℝ) • C₀ - P₀₁) :
    iteratedDeriv 2 (cubicBezier Cnprev Pnprev₁ Pnprev₂ Cn) 1 =
        iteratedDeriv 2 (cubicBezier Cn Pn₁ Pn₂ C₀) 0 ↔
      Pnprev₁ + (4 : ℝ) • Pn₁ + P₀₁ = (4 : ℝ) • Cn + (2 : ℝ) • C₀ :=
  cubicBezier_c2_eliminated_iff Cnprev Pnprev₁ Pnprev₂ Cn Pn₁ Pn₂ C₀ P₀₁ h1 h2

/-- Eliminated periodic $C^2$ boundary equation (`eq:bres7` at line 693): given `eq:bres6`,
`eq:bres4`, and `eq:res1`, `B_{n+1}''(1) = B₁''(0)` is equivalent to
`-2 • P₁₁ - P₂₁ + 2 • P_{n,1} + 7 • P_{n+1,1} = -2 • C₁ + 8 • C_n`. -/
theorem closedBezier_bres7_iff [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Cn Pn₁ Pn₂ C₀ P₀₁ P₀₂ C₁ P₁₁ Pnprev₁ : E)
    (h1 : Pn₂ = (2 : ℝ) • C₀ - P₀₁) (h2 : P₀₂ = (2 : ℝ) • C₁ - P₁₁)
    (h6 : Pnprev₁ + (4 : ℝ) • Pn₁ + P₀₁ = (4 : ℝ) • Cn + (2 : ℝ) • C₀) :
    iteratedDeriv 2 (cubicBezier Cn Pn₁ Pn₂ C₀) 1 =
        iteratedDeriv 2 (cubicBezier C₀ P₀₁ P₀₂ C₁) 0 ↔
      (-2 : ℝ) • P₀₁ - P₁₁ + (2 : ℝ) • Pnprev₁ + (7 : ℝ) • Pn₁ =
        (-2 : ℝ) • C₁ + (8 : ℝ) • Cn := by
  rw [cubicBezier_c2_eliminated_iff Cn Pn₁ Pn₂ C₀ P₀₁ P₀₂ C₁ P₁₁ h1 h2]
  have hid : ((-2 : ℝ) • P₀₁ - P₁₁ + (2 : ℝ) • Pnprev₁ + (7 : ℝ) • Pn₁) -
        ((-2 : ℝ) • C₁ + (8 : ℝ) • Cn) =
      (2 : ℝ) • ((Pnprev₁ + (4 : ℝ) • Pn₁ + P₀₁) - ((4 : ℝ) • Cn + (2 : ℝ) • C₀)) -
        ((Pn₁ + (4 : ℝ) • P₀₁ + P₁₁) - ((4 : ℝ) • C₀ + (2 : ℝ) • C₁)) := by module
  rw [h6, sub_self, smul_zero, zero_sub] at hid
  rw [← sub_eq_zero, ← neg_eq_zero, ← hid, sub_eq_zero]

/-- Cyclic successor index `(i + 1) mod (n + 1)` on `Fin (n + 1)`. -/
def cycNext (n : ℕ) (i : Fin (n + 1)) : Fin (n + 1) :=
  ⟨(i.val + 1) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩

/-- Cyclic predecessor index `(i + n) mod (n + 1)` on `Fin (n + 1)`. -/
def cycPrev (n : ℕ) (i : Fin (n + 1)) : Fin (n + 1) :=
  ⟨(i.val + n) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩

lemma cycNext_cycPrev (n : ℕ) (i : Fin (n + 1)) : cycNext n (cycPrev n i) = i := by
  refine Fin.ext ?_
  dsimp [cycNext, cycPrev]
  rw [Nat.mod_add_mod, show i.val + n + 1 = i.val + (n + 1) by omega, Nat.add_mod_right]
  exact Nat.mod_eq_of_lt i.isLt

lemma cycPrev_cycNext (n : ℕ) (i : Fin (n + 1)) : cycPrev n (cycNext n i) = i := by
  refine Fin.ext ?_
  dsimp [cycNext, cycPrev]
  rw [Nat.mod_add_mod, show i.val + 1 + n = i.val + (n + 1) by omega, Nat.add_mod_right]
  exact Nat.mod_eq_of_lt i.isLt

/-- Symmetric cyclic tridiagonal matrix `(4 I + S + S⁻¹)` of size `(n + 1) × (n + 1)`. -/
def closedBezierSymmMatrix (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun i j ↦
    (if j = i then (4 : ℝ) else 0) + (if j = cycNext n i then 1 else 0) +
      (if j = cycPrev n i then 1 else 0)

/-- Entrywise evaluation of `closedBezierSymmMatrix`. -/
@[simp, grind =]
lemma closedBezierSymmMatrix_apply (n : ℕ) (i j : Fin (n + 1)) :
    closedBezierSymmMatrix n i j =
      (if j = i then (4 : ℝ) else 0) + (if j = cycNext n i then 1 else 0) +
        (if j = cycPrev n i then 1 else 0) := by rfl

private lemma sum_erase_ite_eq {α : Type*} [Fintype α] [DecidableEq α] (i j₀ : α) :
    (∑ j ∈ Finset.univ.erase i, if j = j₀ then (1 : ℝ) else 0) =
      1 - (if i = j₀ then (1 : ℝ) else 0) := by
  have h := Finset.add_sum_erase Finset.univ (fun j ↦ if j = j₀ then (1 : ℝ) else 0)
    (Finset.mem_univ i)
  have htot : (∑ j : α, if j = j₀ then (1 : ℝ) else 0) = 1 := by simp
  linarith

/-- Every row of `closedBezierSymmMatrix n` has diagonal dominance margin at least `2`. -/
theorem closedBezierSymmMatrix_rowDomMargin_ge_two (n : ℕ) (i : Fin (n + 1)) :
    2 ≤ (closedBezierSymmMatrix n).rowDomMargin i := by
  rw [Matrix.rowDomMargin_def, Matrix.offDiagRowSum_def]
  have hnn : ∀ j : Fin (n + 1), 0 ≤ closedBezierSymmMatrix n i j := fun j ↦ by
    simp only [closedBezierSymmMatrix_apply]; positivity
  have hdiag : ‖closedBezierSymmMatrix n i i‖ =
      4 + (if i = cycNext n i then (1 : ℝ) else 0) +
        (if i = cycPrev n i then (1 : ℝ) else 0) := by
    rw [Real.norm_of_nonneg (hnn i)]; simp
  have hoff : (∑ j ∈ Finset.univ.erase i, ‖closedBezierSymmMatrix n i j‖) =
      (1 - if i = cycNext n i then (1 : ℝ) else 0) +
        (1 - if i = cycPrev n i then (1 : ℝ) else 0) := by
    have hcongr : ∀ j ∈ Finset.univ.erase i, ‖closedBezierSymmMatrix n i j‖ =
        (if j = cycNext n i then (1 : ℝ) else 0) + (if j = cycPrev n i then 1 else 0) := by
      intro j hj
      rw [Real.norm_of_nonneg (hnn j)]
      simp [(Finset.mem_erase.mp hj).1]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_add_distrib, sum_erase_ite_eq, sum_erase_ite_eq]
  rw [hdiag, hoff]
  split_ifs <;> linarith

/-- `closedBezierSymmMatrix n` is strictly row diagonally dominant for every `n : ℕ`. -/
theorem closedBezierSymmMatrix_strictlyRowDiagDominant (n : ℕ) :
    (closedBezierSymmMatrix n).IsStrictlyRowDiagDominant :=
  Matrix.isStrictlyRowDiagDominant_of_pos_le_rowDomMargin zero_lt_two
    (closedBezierSymmMatrix_rowDomMargin_ge_two n)

/-- `closedBezierSymmMatrix n` is invertible (`IsUnit`) for every `n : ℕ`. -/
theorem closedBezierSymmMatrix_isUnit (n : ℕ) : IsUnit (closedBezierSymmMatrix n) :=
  (closedBezierSymmMatrix_strictlyRowDiagDominant n).isUnit

private lemma closedBezierSymmMatrix_smul_sum [AddCommGroup E] [Module ℝ E] (n : ℕ)
    (x : Fin (n + 1) → E) (i : Fin (n + 1)) :
    ∑ j : Fin (n + 1), closedBezierSymmMatrix n i j • x j =
      (4 : ℝ) • x i + x (cycNext n i) + x (cycPrev n i) := by
  simp only [closedBezierSymmMatrix_apply, add_smul, ite_smul, zero_smul, one_smul,
    Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ]
  rfl

private lemma sum_eq_add_two {α G : Type*} [Fintype α] [AddCommMonoid G]
    {a b : α} (hab : a ≠ b) (f : α → G) (hf : ∀ j, j ≠ a → j ≠ b → f j = 0) :
    ∑ j : α, f j = f a + f b := by
  classical
  have hsub : ∀ j : α, f j = (if j = a then f a else 0) + (if j = b then f b else 0) := by
    intro j
    by_cases hja : j = a
    · subst hja; simp [hab]
    · by_cases hjb : j = b
      · subst hjb; simp [hab.symm]
      · simp [hja, hjb, hf j hja hjb]
  rw [Finset.sum_congr rfl fun j _ ↦ hsub j, Finset.sum_add_distrib]
  simp

/-- Elementary row-operation involution converting `closedBezierSymmMatrix n` to the paper's
system (`eq:res3`, `eq:bres6`, `eq:bres7`) when `1 ≤ n`. -/
def closedBezierRowOp (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = Fin.last n then 2 else if j = 0 then -1 else 0)
    else if j = i then 1 else 0

/-- `closedBezierRowOp n` is an involution (`M * M = 1`) for `1 ≤ n`. -/
lemma closedBezierRowOp_mul_self (n : ℕ) (hn : 1 ≤ n) :
    closedBezierRowOp n * closedBezierRowOp n = 1 := by
  ext i k
  rw [Matrix.mul_apply, Matrix.one_apply]
  have h0n : (Fin.last n : Fin (n + 1)) ≠ 0 := Fin.ne_of_val_ne (by simp; omega)
  by_cases hi : i = 0
  · subst hi
    rw [sum_eq_add_two h0n _ (fun j hjn hj0 ↦ by simp [closedBezierRowOp, hjn, hj0])]
    dsimp [closedBezierRowOp]
    simp only [h0n, h0n.symm, ↓reduceIte]
    by_cases hk0 : k = 0
    · subst hk0; simp [h0n.symm]
    · by_cases hkn : k = Fin.last n
      · subst hkn; simp [Ne.symm hk0]
      · simp [hk0, hkn, Ne.symm hk0]
  · have hrow : ∀ j : Fin (n + 1), closedBezierRowOp n i j * closedBezierRowOp n j k =
        if j = i then closedBezierRowOp n i k else 0 := fun j ↦ by
      by_cases hj : j = i
      · subst hj; simp [closedBezierRowOp, hi]
      · simp [closedBezierRowOp, hi, hj]
    rw [Finset.sum_congr rfl fun j _ ↦ hrow j, Finset.sum_ite_eq' Finset.univ i]
    simp only [Finset.mem_univ, ite_true, closedBezierRowOp, Matrix.of_apply, ite_eq_right hi]
    by_cases hik : i = k
    · subst hik; simp
    · simp [hik, Ne.symm hik]

/-- `closedBezierRowOp n` is invertible (`IsUnit`) for `1 ≤ n`. -/
theorem closedBezierRowOp_isUnit (n : ℕ) (hn : 1 ≤ n) : IsUnit (closedBezierRowOp n) :=
  ⟨⟨closedBezierRowOp n, closedBezierRowOp n,
    closedBezierRowOp_mul_self n hn, closedBezierRowOp_mul_self n hn⟩, rfl⟩

/-- Coefficient matrix of the closed spline linear system (`eq:res3`, `eq:bres6`, `eq:bres7`)
for `1 ≤ n`: row `0` is `eq:bres7`, rows `1 ≤ i < n` are `eq:res3`, and row `n` is `eq:bres6`. -/
def closedBezierPaperMatrix (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  closedBezierRowOp n * closedBezierSymmMatrix n

/-- `closedBezierPaperMatrix n` is invertible (`IsUnit`) for every `1 ≤ n`. -/
theorem closedBezierPaperMatrix_isUnit (n : ℕ) (hn : 1 ≤ n) :
    IsUnit (closedBezierPaperMatrix n) :=
  (closedBezierRowOp_isUnit n hn).mul (closedBezierSymmMatrix_isUnit n)

/-- Right-hand side vector for the symmetric cyclic tridiagonal system. -/
def closedBezierSymmRhs [AddCommGroup E] [Module ℝ E] (n : ℕ)
    (C : Fin (n + 1) → E) (i : Fin (n + 1)) : E :=
  (4 : ℝ) • C i + (2 : ℝ) • C (cycNext n i)

/-- Right-hand side vector for the paper's closed spline linear system. -/
def closedBezierPaperRhs [AddCommGroup E] [Module ℝ E] (n : ℕ) (hn : 1 ≤ n)
    (C : Fin (n + 1) → E) (i : Fin (n + 1)) : E :=
  if i = 0 then (-2 : ℝ) • C ⟨1, by omega⟩ + (8 : ℝ) • C (Fin.last n)
  else (4 : ℝ) • C i + (2 : ℝ) • C (cycNext n i)

private lemma closedBezierPaperRhs_eq_rowOp_smul [AddCommGroup E] [Module ℝ E]
    (n : ℕ) (hn : 1 ≤ n) (C : Fin (n + 1) → E) (i : Fin (n + 1)) :
    closedBezierPaperRhs n hn C i =
      ∑ j : Fin (n + 1), closedBezierRowOp n i j • closedBezierSymmRhs n C j := by
  have h0n : (Fin.last n : Fin (n + 1)) ≠ 0 := Fin.ne_of_val_ne (by simp; omega)
  by_cases hi : i = 0
  · subst hi
    rw [sum_eq_add_two h0n _ (fun j hjn hj0 ↦ by simp [closedBezierRowOp, hjn, hj0])]
    dsimp [closedBezierRowOp, closedBezierPaperRhs, closedBezierSymmRhs]
    simp only [h0n.symm, ↓reduceIte]
    have hcn : cycNext n (Fin.last n) = 0 := Fin.ext (by dsimp [cycNext, Fin.last]; simp)
    have hc0 : cycNext n 0 = ⟨1, by omega⟩ :=
      Fin.ext (by dsimp [cycNext]; simp [Nat.mod_eq_of_lt (by omega : 1 < n + 1)])
    rw [hcn, hc0]; module
  · simp only [closedBezierPaperRhs, closedBezierRowOp, Matrix.of_apply]
    rw [ite_eq_right hi]
    have hsum : ∀ j : Fin (n + 1),
        (if i = 0 then if j = Fin.last n then (2 : ℝ) else if j = 0 then -1 else 0
         else if j = i then 1 else 0) • closedBezierSymmRhs n C j =
          if j = i then closedBezierSymmRhs n C i else 0 := fun j ↦ by
      rw [ite_eq_right hi]
      by_cases hj : j = i
      · subst hj; simp
      · simp [hj]
    simp_rw [hsum, Finset.sum_ite_eq', Finset.mem_univ]
    simp [closedBezierSymmRhs]

/-- Unique solution `P₁ : Fin (n + 1) → E` for the first intermediate control points of the
closed periodic cubic Bézier spline. -/
noncomputable def closedBezierP1 [AddCommGroup E] [Module ℝ E] (n : ℕ)
    (C : Fin (n + 1) → E) (i : Fin (n + 1)) : E :=
  ∑ j : Fin (n + 1), (closedBezierSymmMatrix n)⁻¹ i j • closedBezierSymmRhs n C j

/-- Second intermediate control points `P₂ : Fin (n + 1) → E` of the closed periodic cubic Bézier
spline, determined by `P_{k,2} = 2 • C_{k+1} - P_{k+1,1}` (`eq:res1` and `eq:bres4`). -/
noncomputable def closedBezierP2 [AddCommGroup E] [Module ℝ E] (n : ℕ)
    (C : Fin (n + 1) → E) (k : Fin (n + 1)) : E :=
  (2 : ℝ) • C (cycNext n k) - closedBezierP1 n C (cycNext n k)

/-- Segment control points `Fin (n + 1) → Fin 4 → E` for the closed periodic cubic Bézier spline.
-/
noncomputable def closedBezierControlPoints [AddCommGroup E] [Module ℝ E] (n : ℕ)
    (C : Fin (n + 1) → E) (k : Fin (n + 1)) : Fin 4 → E :=
  ![C k, closedBezierP1 n C k, closedBezierP2 n C k, C (cycNext n k)]

/-- Equivalence between the symmetric cyclic system and `closedBezierP1`. -/
theorem closedBezier_system_eq_iff [AddCommGroup E] [Module ℝ E] (n : ℕ)
    (C : Fin (n + 1) → E) (P₁ : Fin (n + 1) → E) :
    (∀ i, ∑ j, closedBezierSymmMatrix n i j • P₁ j = closedBezierSymmRhs n C i) ↔
      P₁ = closedBezierP1 n C := by
  rw [matrix_smul_sum_eq_iff_eq_inv (closedBezierSymmMatrix_isUnit n), funext_iff]; rfl

/-- Equivalence between the paper's closed spline linear system (`closedBezierPaperMatrix`) and
`closedBezierP1` for `1 ≤ n`. -/
theorem closedBezier_paper_system_eq_iff [AddCommGroup E] [Module ℝ E] (n : ℕ) (hn : 1 ≤ n)
    (C : Fin (n + 1) → E) (P₁ : Fin (n + 1) → E) :
    (∀ i, ∑ j, closedBezierPaperMatrix n i j • P₁ j = closedBezierPaperRhs n hn C i) ↔
      P₁ = closedBezierP1 n C := by
  rw [← closedBezier_system_eq_iff]
  have hmul : ∀ i, ∑ j, closedBezierPaperMatrix n i j • P₁ j =
      ∑ k, closedBezierRowOp n i k • ∑ j, closedBezierSymmMatrix n k j • P₁ j := fun i ↦ by
    simp_rw [closedBezierPaperMatrix, Matrix.mul_apply, Finset.sum_smul, mul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.smul_sum]
  simp_rw [hmul, closedBezierPaperRhs_eq_rowOp_smul]
  constructor
  · intro h i
    have hu := closedBezierRowOp_isUnit n hn
    let rhs := fun k ↦ ∑ j, closedBezierRowOp n k j • closedBezierSymmRhs n C j
    have hinv := (matrix_smul_sum_eq_iff_eq_inv hu
      (fun k ↦ ∑ j, closedBezierSymmMatrix n k j • P₁ j) rhs).mp h i
    have hspec := (matrix_smul_sum_eq_iff_eq_inv hu (closedBezierSymmRhs n C) rhs).mp
      (fun _ ↦ rfl) i
    exact hinv.trans hspec.symm
  · intro h i
    exact Finset.sum_congr rfl fun k _ ↦ by rw [h k]

theorem closedBezierP1_spec [AddCommGroup E] [Module ℝ E] (n : ℕ) (C : Fin (n + 1) → E)
    (i : Fin (n + 1)) :
    (4 : ℝ) • closedBezierP1 n C i + closedBezierP1 n C (cycNext n i) +
        closedBezierP1 n C (cycPrev n i) =
      (4 : ℝ) • C i + (2 : ℝ) • C (cycNext n i) := by
  rw [← closedBezierSymmMatrix_smul_sum]
  exact (closedBezier_system_eq_iff n C (closedBezierP1 n C)).mpr rfl i

theorem closedBezierP1_paper_spec [AddCommGroup E] [Module ℝ E] (n : ℕ) (hn : 1 ≤ n)
    (C : Fin (n + 1) → E) (i : Fin (n + 1)) :
    ∑ j, closedBezierPaperMatrix n i j • closedBezierP1 n C j =
      closedBezierPaperRhs n hn C i :=
  (closedBezier_paper_system_eq_iff n hn C (closedBezierP1 n C)).mpr rfl i

/-- Cyclic integer-to-segment reduction `m mod (n + 1)` on `Fin (n + 1)`. -/
def closedIdx (n : ℕ) (m : ℤ) : Fin (n + 1) :=
  ⟨(m % ((n + 1 : ℕ) : ℤ)).toNat, by
    have hpos : (0 : ℤ) < ((n + 1 : ℕ) : ℤ) := by positivity
    have hlt := Int.emod_lt_of_pos m hpos
    have hnn := Int.emod_nonneg m hpos.ne'
    omega⟩

lemma closedIdx_add_natCast (n : ℕ) (m : ℤ) :
    closedIdx n (m + ((n + 1 : ℕ) : ℤ)) = closedIdx n m :=
  Fin.ext (by simp [closedIdx, Int.add_emod_right])

lemma closedIdx_natCast {n : ℕ} (k : Fin (n + 1)) :
    closedIdx n (k.val : ℤ) = k :=
  Fin.ext (by
    dsimp [closedIdx]
    rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast k.isLt), Int.toNat_natCast])

lemma closedIdx_succ (n : ℕ) (m : ℤ) :
    closedIdx n (m + 1) = cycNext n (closedIdx n m) := by
  refine Fin.ext ?_
  dsimp [closedIdx, cycNext]
  have hpos : (0 : ℤ) < ((n + 1 : ℕ) : ℤ) := by positivity
  have h1 := Int.emod_nonneg m hpos.ne'
  have h2 := Int.emod_nonneg (m + 1) hpos.ne'
  rw [← Int.ofNat_inj]
  have h2' : (((m + 1) % (↑n + 1 : ℤ)).toNat : ℤ) = (m + 1) % (↑n + 1 : ℤ) :=
    Int.toNat_of_nonneg h2
  have h1' : ((m % (↑n + 1 : ℤ)).toNat : ℤ) = m % (↑n + 1 : ℤ) :=
    Int.toNat_of_nonneg h1
  rw [h2', Int.natCast_emod, Int.natCast_add, h1']
  push_cast
  rw [Int.add_emod, Int.add_emod (m % (↑n + 1)) 1 (↑n + 1), Int.emod_emod]

/-- Closed periodic $C^2$ cubic Bézier spline (`eq:initial2`, line 1071) of period `n + 1`,
interpolating `C : Fin (n + 1) → E` at the integer knots `0, 1, ..., n` and closing smoothly
across `n + 1 ≡ 0`. -/
noncomputable def closedCubicBezierSpline [AddCommGroup E] [Module ℝ E] (n : ℕ)
    (C : Fin (n + 1) → E) (t : ℝ) : E :=
  let m : ℤ := ⌊t⌋
  let k : Fin (n + 1) := closedIdx n m
  cubicBezier (C k) (closedBezierP1 n C k) (closedBezierP2 n C k) (C (cycNext n k)) (t - (m : ℝ))

lemma closedCubicBezierSpline_def [AddCommGroup E] [Module ℝ E] (n : ℕ)
    (C : Fin (n + 1) → E) (t : ℝ) :
    closedCubicBezierSpline n C t =
      let m : ℤ := ⌊t⌋
      let k : Fin (n + 1) := closedIdx n m
      cubicBezier (C k) (closedBezierP1 n C k) (closedBezierP2 n C k)
        (C (cycNext n k)) (t - (m : ℝ)) := by rfl

/-- Periodicity of `closedCubicBezierSpline n C` with period `(n + 1 : ℝ)`. -/
theorem closedCubicBezierSpline_periodic [AddCommGroup E] [Module ℝ E] (n : ℕ)
    (C : Fin (n + 1) → E) :
    Function.Periodic (closedCubicBezierSpline n C) ((n + 1 : ℕ) : ℝ) := by
  intro t
  simp only [closedCubicBezierSpline]
  rw [Int.floor_add_natCast, closedIdx_add_natCast, Int.cast_add, Int.cast_natCast]
  ring_nf

private noncomputable def closedPiece [AddCommGroup E] [Module ℝ E] (n : ℕ)
    (C : Fin (n + 1) → E) (m : ℤ) (t : ℝ) : E :=
  let k : Fin (n + 1) := closedIdx n m
  cubicBezier (C k) (closedBezierP1 n C k) (closedBezierP2 n C k) (C (cycNext n k)) (t - (m : ℝ))

/-- On each segment `[k, k + 1]`, `closedCubicBezierSpline n C` agrees with the `k`-th shifted
cubic Bézier curve (`eq:initial2`, line 1071). -/
theorem closedCubicBezierSpline_eqOn_Icc [AddCommGroup E] [Module ℝ E] (n : ℕ)
    (C : Fin (n + 1) → E) (k : Fin (n + 1)) :
    Set.EqOn (closedCubicBezierSpline n C)
      (fun t ↦ cubicBezier (C k) (closedBezierP1 n C k) (closedBezierP2 n C k)
        (C (cycNext n k)) (t - (k : ℝ)))
      (Set.Icc (k : ℝ) ((k : ℝ) + 1)) := by
  intro t ht
  rcases eq_or_lt_of_le ht.2 with rfl | hlt
  · have hfl : ⌊(k : ℝ) + 1⌋ = (k.val : ℤ) + 1 := by
      have : (k : ℝ) + 1 = (((k.val : ℤ) + 1 : ℤ) : ℝ) := by push_cast; rfl
      rw [this, Int.floor_intCast]
    rw [closedCubicBezierSpline_def]; dsimp only
    rw [hfl, closedIdx_succ, closedIdx_natCast]
    push_cast
    rw [show (k : ℝ) + 1 - ((k : ℝ) + 1) = 0 by ring, show (k : ℝ) + 1 - (k : ℝ) = 1 by ring]
    simp
  · have hfl : ⌊t⌋ = (k.val : ℤ) := Int.floor_eq_iff.mpr ⟨by simpa using ht.1, by simpa using hlt⟩
    rw [closedCubicBezierSpline_def]; dsimp only
    rw [hfl, closedIdx_natCast]; simp

/-- On `[0, n + 1]`, `closedCubicBezierSpline n C` agrees with `Polynomial.compositeBernstein`
(`eq:initial2`, line 1071). -/
theorem closedCubicBezierSpline_eqOn_compositeBernstein [AddCommGroup E] [Module ℝ E] (n : ℕ)
    (C : Fin (n + 1) → E) :
    Set.EqOn (closedCubicBezierSpline n C)
      (Polynomial.compositeBernstein (Nat.succ_pos n) (fun i : Fin (n + 2) ↦ (i : ℝ)) 3
        (closedBezierControlPoints n C))
      (Set.Icc 0 ((n + 1 : ℕ) : ℝ)) := by
  intro t ht
  have hkc : Polynomial.IsKnotContinuous 3 (closedBezierControlPoints n C) := by
    rw [Polynomial.isKnotContinuous_iff]; intro k
    have hnxt : cycNext n k.castSucc = k.succ := Fin.ext (by
      dsimp [cycNext]; exact Nat.mod_eq_of_lt (by omega))
    simp only [closedBezierControlPoints, Matrix.cons_val_zero]
    exact congrArg C hnxt
  rcases eq_or_lt_of_le ht.2 with rfl | hlt
  · have hfl : ⌊((n + 1 : ℕ) : ℝ)⌋ = ((n + 1 : ℕ) : ℤ) := by
      rw [← Int.cast_natCast, Int.floor_intCast]
    have hidx : closedIdx n ((n + 1 : ℕ) : ℤ) = 0 := Fin.ext (by simp [closedIdx])
    have hlast := Polynomial.compositeBernstein_right (Nat.succ_pos n)
      (strictMono_natCast_grid (n + 1)) 3 (closedBezierControlPoints n C)
    have hcn : cycNext n (Fin.last n) = 0 := Fin.ext (by simp [cycNext])
    have h0 : closedCubicBezierSpline n C ((n + 1 : ℕ) : ℝ) = C 0 := by
      rw [closedCubicBezierSpline_def]; dsimp only; rw [hfl, hidx]; simp
    have hlast' : (⟨n + 1 - 1, Nat.sub_lt (Nat.succ_pos n) zero_lt_one⟩ : Fin (n + 1)) =
        Fin.last n := Fin.ext rfl
    have hcast : ((Fin.last (n + 1) : Fin (n + 2)) : ℝ) = ((n + 1 : ℕ) : ℝ) := by
      simp [Fin.val_last]
    rw [h0, ← hcast, hlast]
    change C 0 = closedBezierControlPoints n C ⟨n + 1 - 1, Nat.sub_lt (Nat.succ_pos n) zero_lt_one⟩
      (Fin.last 3)
    rw [hlast']
    simp [closedBezierControlPoints, hcn]
  · let kf : Fin (n + 1) := ⟨⌊t⌋.toNat, by
      have h0 : (0 : ℤ) ≤ ⌊t⌋ := Int.floor_nonneg.mpr ht.1
      have hlt' : (⌊t⌋.toNat : ℝ) ≤ t := by
        exact_mod_cast (Int.toNat_of_nonneg h0 ▸ Int.floor_le t)
      by_contra hge
      exact absurd (Nat.cast_le.mpr (Nat.le_of_not_lt hge)) (not_le.mpr (lt_of_le_of_lt hlt' hlt))⟩
    have hmem1 : t ∈ Set.Icc (kf : ℝ) ((kf : ℝ) + 1) := by
      have h0 : (0 : ℤ) ≤ ⌊t⌋ := Int.floor_nonneg.mpr ht.1
      have hkf : (kf.val : ℤ) = ⌊t⌋ := Int.toNat_of_nonneg h0
      exact ⟨by exact_mod_cast hkf ▸ Int.floor_le t,
        by exact_mod_cast (hkf ▸ Int.lt_floor_add_one t).le⟩
    have hmem2 : t ∈ Set.Icc ((fun i : Fin (n + 2) ↦ (i : ℝ)) kf.castSucc)
        ((fun i : Fin (n + 2) ↦ (i : ℝ)) kf.succ) := by simpa using hmem1
    rw [closedCubicBezierSpline_eqOn_Icc n C kf hmem1,
      Polynomial.compositeBernstein_eqOn_Icc (Nat.succ_pos n) (strictMono_natCast_grid (n + 1)) 3
        hkc kf hmem2,
      compositeBernsteinPiece_unit_eq_cubicBezier]
    rfl

/-- Exact knot interpolation: `closedCubicBezierSpline n C (k : ℝ) = C k`. -/
@[simp, grind =]
theorem closedCubicBezierSpline_knot [AddCommGroup E] [Module ℝ E] (n : ℕ)
    (C : Fin (n + 1) → E) (k : Fin (n + 1)) :
    closedCubicBezierSpline n C (k : ℝ) = C k := by
  have hmem : (k : ℝ) ∈ Set.Icc (k : ℝ) ((k : ℝ) + 1) := ⟨le_rfl, by linarith⟩
  rw [closedCubicBezierSpline_eqOn_Icc n C k hmem]; simp

/-- Global $C^2$ regularity of `closedCubicBezierSpline n C` on `ℝ`. -/
theorem closedCubicBezierSpline_contDiff [NormedAddCommGroup E] [NormedSpace ℝ E] (n : ℕ)
    (C : Fin (n + 1) → E) :
    ContDiff ℝ 2 (closedCubicBezierSpline n C) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  let m : ℤ := ⌊x⌋
  have hm_le : (m : ℝ) ≤ x := Int.floor_le x
  have hm_lt : x < (m : ℝ) + 1 := Int.lt_floor_add_one x
  rcases eq_or_lt_of_le hm_le with hmx | hmx
  · rw [← hmx]
    let g : ℝ → E := fun t ↦
      if (m : ℝ) ≤ t then closedPiece n C m t else closedPiece n C (m - 1) t
    have hf : ContDiff ℝ 2 (closedPiece n C m) :=
      ((contDiff_cubicBezier _ _ _ _).comp (contDiff_id.sub contDiff_const)).of_le (by simp)
    have hg0 : ContDiff ℝ 2 (closedPiece n C (m - 1)) :=
      ((contDiff_cubicBezier _ _ _ _).comp (contDiff_id.sub contDiff_const)).of_le (by simp)
    have hjet : ∀ i ≤ 2, iteratedDeriv i (closedPiece n C m) (m : ℝ) =
        iteratedDeriv i (closedPiece n C (m - 1)) (m : ℝ) := fun i hi ↦ by
      have hidx : closedIdx n m = cycNext n (closedIdx n (m - 1)) := by
        simpa [sub_add_cancel] using closedIdx_succ n (m - 1)
      have hp2 : closedBezierP2 n C (closedIdx n (m - 1)) =
          (2 : ℝ) • C (closedIdx n m) - closedBezierP1 n C (closedIdx n m) := by
        rw [closedBezierP2, hidx]
      have hpc2 : closedBezierP1 n C (closedIdx n (m - 1)) +
            (2 : ℝ) • closedBezierP1 n C (closedIdx n m) =
          closedBezierP2 n C (closedIdx n m) +
            (2 : ℝ) • closedBezierP2 n C (closedIdx n (m - 1)) := by
        rw [closedBezierP2, hp2]
        have hspec := closedBezierP1_spec n C (closedIdx n m)
        have hprev : cycPrev n (closedIdx n m) = closedIdx n (m - 1) := by
          rw [hidx, cycPrev_cycNext]
        rw [hprev] at hspec
        have hid : (closedBezierP1 n C (closedIdx n (m - 1)) +
              (2 : ℝ) • closedBezierP1 n C (closedIdx n m)) -
            (((2 : ℝ) • C (cycNext n (closedIdx n m)) -
              closedBezierP1 n C (cycNext n (closedIdx n m))) +
              (2 : ℝ) • ((2 : ℝ) • C (closedIdx n m) - closedBezierP1 n C (closedIdx n m))) =
            ((4 : ℝ) • closedBezierP1 n C (closedIdx n m) +
              closedBezierP1 n C (cycNext n (closedIdx n m)) +
              closedBezierP1 n C (closedIdx n (m - 1))) -
            ((4 : ℝ) • C (closedIdx n m) + (2 : ℝ) • C (cycNext n (closedIdx n m))) := by module
        rw [hspec, sub_self] at hid
        exact sub_eq_zero.mp hid
      delta closedPiece
      rw [iteratedDeriv_comp_sub_const, iteratedDeriv_comp_sub_const]
      dsimp only
      rw [sub_self, show (m : ℝ) - ((m - 1 : ℤ) : ℝ) = 1 by push_cast; ring, hidx]
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
      · simp
      · simp only [iteratedDeriv_one]
        exact ((cubicBezier_deriv_match_iff _ _ _ _ _ _ _).mpr (by rw [← hidx]; exact hp2)).symm
      · exact ((cubicBezier_secondDeriv_match_iff _ _ _ _ _ _ _).mpr
          (by rw [← hidx]; exact hpc2)).symm
    have hcd : ContDiff ℝ 2 g :=
      contDiff_two_glue_at (m : ℝ) hf hg0 Filter.EventuallyEq.rfl hjet
    refine hcd.contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds
      (⟨by linarith, by linarith⟩ : (m : ℝ) ∈ Set.Ioo ((m : ℝ) - 1) ((m : ℝ) + 1))] with t ht
    by_cases hmt : (m : ℝ) ≤ t
    · have hfl : ⌊t⌋ = m := Int.floor_eq_iff.mpr ⟨hmt, ht.2⟩
      simp [g, hmt, closedCubicBezierSpline, closedPiece, hfl]
    · have hfl : ⌊t⌋ = m - 1 := Int.floor_eq_iff.mpr ⟨by push_cast; exact ht.1.le, by
        have hlt' : t < (m : ℝ) := lt_of_not_ge hmt
        simpa [Int.cast_sub, Int.cast_one, sub_add_cancel] using hlt'⟩
      simp [g, hmt, closedCubicBezierSpline, closedPiece, hfl]
  · have hf : ContDiff ℝ 2 (closedPiece n C m) :=
      ((contDiff_cubicBezier _ _ _ _).comp (contDiff_id.sub contDiff_const)).of_le (by simp)
    refine hf.contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds (⟨hmx, hm_lt⟩ : x ∈ Set.Ioo (m : ℝ) ((m : ℝ) + 1))]
      with t ht
    have hfl : ⌊t⌋ = m := Int.floor_eq_iff.mpr ⟨ht.1.le, ht.2⟩
    rw [closedCubicBezierSpline_def]; dsimp only; rw [hfl]; rfl

/-- Global $C^2$ regularity of `closedCubicBezierSpline n C` on `[0, n + 1]`. -/
theorem closedCubicBezierSpline_contDiffOn [NormedAddCommGroup E] [NormedSpace ℝ E] (n : ℕ)
    (C : Fin (n + 1) → E) :
    ContDiffOn ℝ 2 (closedCubicBezierSpline n C) (Set.Icc 0 ((n + 1 : ℕ) : ℝ)) :=
  (closedCubicBezierSpline_contDiff n C).contDiffOn

/-- Periodic $C^1$ closure: `deriv S 0 = deriv S (n + 1)`. -/
theorem closedCubicBezierSpline_deriv_closure [NormedAddCommGroup E] [NormedSpace ℝ E] (n : ℕ)
    (C : Fin (n + 1) → E) :
    deriv (closedCubicBezierSpline n C) 0 =
      deriv (closedCubicBezierSpline n C) ((n + 1 : ℕ) : ℝ) := by
  have hper : (fun t ↦ closedCubicBezierSpline n C (t + ((n + 1 : ℕ) : ℝ))) =
      closedCubicBezierSpline n C := funext (closedCubicBezierSpline_periodic n C)
  have h0 : deriv (fun t ↦ closedCubicBezierSpline n C (t + ((n + 1 : ℕ) : ℝ))) 0 =
      deriv (closedCubicBezierSpline n C) ((n + 1 : ℕ) : ℝ) := by
    rw [deriv_comp_add_const, zero_add]
  rw [← h0, hper]

/-- Periodic $C^2$ closure: `iteratedDeriv 2 S 0 = iteratedDeriv 2 S (n + 1)`. -/
theorem closedCubicBezierSpline_secondDeriv_closure [NormedAddCommGroup E] [NormedSpace ℝ E]
    (n : ℕ) (C : Fin (n + 1) → E) :
    iteratedDeriv 2 (closedCubicBezierSpline n C) 0 =
      iteratedDeriv 2 (closedCubicBezierSpline n C) ((n + 1 : ℕ) : ℝ) := by
  have hper : (fun t ↦ closedCubicBezierSpline n C (t + ((n + 1 : ℕ) : ℝ))) =
      closedCubicBezierSpline n C := funext (closedCubicBezierSpline_periodic n C)
  have h0 : iteratedDeriv 2 (fun t ↦ closedCubicBezierSpline n C (t + ((n + 1 : ℕ) : ℝ))) 0 =
      iteratedDeriv 2 (closedCubicBezierSpline n C) ((n + 1 : ℕ) : ℝ) := by
    rw [iteratedDeriv_comp_add_const]; simp
  rw [← h0, hper]

/-- Uniqueness of the closed periodic $C^2$ cubic Bézier spline control points. -/
theorem closedCubicBezierSpline_unique_controlPoints [NormedAddCommGroup E] [NormedSpace ℝ E]
    (n : ℕ) (C : Fin (n + 1) → E) (P₁ P₂ : Fin (n + 1) → E)
    (hc1 : ∀ k : Fin (n + 1),
      deriv (cubicBezier (C k) (P₁ k) (P₂ k) (C (cycNext n k))) 1 =
        deriv (cubicBezier (C (cycNext n k)) (P₁ (cycNext n k)) (P₂ (cycNext n k))
          (C (cycNext n (cycNext n k)))) 0)
    (hc2 : ∀ k : Fin (n + 1),
      iteratedDeriv 2 (cubicBezier (C k) (P₁ k) (P₂ k) (C (cycNext n k))) 1 =
        iteratedDeriv 2 (cubicBezier (C (cycNext n k)) (P₁ (cycNext n k)) (P₂ (cycNext n k))
          (C (cycNext n (cycNext n k)))) 0) :
    P₁ = closedBezierP1 n C ∧ P₂ = closedBezierP2 n C := by
  have hc1_eq : ∀ k : Fin (n + 1),
      P₂ k = (2 : ℝ) • C (cycNext n k) - P₁ (cycNext n k) := fun k ↦
    (cubicBezier_deriv_match_iff _ _ _ _ _ _ _).mp (hc1 k)
  have hsys : ∀ i : Fin (n + 1),
      ∑ j, closedBezierSymmMatrix n i j • P₁ j = closedBezierSymmRhs n C i := fun i ↦ by
    rw [closedBezierSymmMatrix_smul_sum, closedBezierSymmRhs]
    have hprev := hc2 (cycPrev n i)
    rw [cycNext_cycPrev] at hprev
    have h := (cubicBezier_c2_eliminated_iff _ _ _ _ _ _ _ _
      (by simpa [cycNext_cycPrev] using hc1_eq (cycPrev n i)) (hc1_eq i)).mp hprev
    rw [← h]; abel
  have hp1 : P₁ = closedBezierP1 n C := (closedBezier_system_eq_iff n C P₁).mp hsys
  refine ⟨hp1, funext fun k ↦ ?_⟩
  rw [hc1_eq k, hp1]; rfl

end ClosedSpline

section Witnesses

private lemma openSpline_knot_nat (C : Fin 3 → EuclideanSpace ℝ (Fin 2))
    (cLeft cRight : EuclideanSpace ℝ (Fin 2)) (k : Fin 3) :
    openCubicBezierSpline 2 (by omega) C cLeft cRight (k : ℝ) = C k :=
  openCubicBezierSpline_knot 2 (by omega) C cLeft cRight k

/-- Non-degenerate open clamped $C^2$ cubic Bézier spline witness in `EuclideanSpace ℝ (Fin 2)`
interpolating `(0, 0), (1, 1), (2, 0)` with boundary slopes `(0, 3)` and `(0, -3)`. -/
theorem exists_openCubicBezierSpline_euclideanTwo_witness :
    ∃ (C : Fin 3 → EuclideanSpace ℝ (Fin 2)) (cLeft cRight : EuclideanSpace ℝ (Fin 2)),
      let S := openCubicBezierSpline 2 (by omega) C cLeft cRight
      ContDiffOn ℝ 2 S (Set.Icc 0 2) ∧
        S 0 = planarPoint 0 0 ∧ S 1 = planarPoint 1 1 ∧ S 2 = planarPoint 2 0 ∧
        derivWithin S (Set.Icc 0 2) 0 = cLeft ∧
        derivWithin S (Set.Icc 0 2) 2 = cRight ∧
        S 1 ≠ S 0 := by
  let C : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![planarPoint 0 0, planarPoint 1 1, planarPoint 2 0]
  let cLeft : EuclideanSpace ℝ (Fin 2) := planarPoint 0 3
  let cRight : EuclideanSpace ℝ (Fin 2) := planarPoint 0 (-3)
  have h0 : openCubicBezierSpline 2 (by omega) C cLeft cRight 0 = planarPoint 0 0 := by
    simpa [C] using openSpline_knot_nat C cLeft cRight 0
  have h1 : openCubicBezierSpline 2 (by omega) C cLeft cRight 1 = planarPoint 1 1 := by
    simpa [C] using openSpline_knot_nat C cLeft cRight 1
  have h2 : openCubicBezierSpline 2 (by omega) C cLeft cRight 2 = planarPoint 2 0 := by
    simpa [C] using openSpline_knot_nat C cLeft cRight 2
  refine ⟨C, cLeft, cRight, ?_, h0, h1, h2, ?_, ?_, ?_⟩
  · have h := openCubicBezierSpline_contDiffOn 2 (by omega) C cLeft cRight
    rwa [show ((2 : ℕ) : ℝ) = (2 : ℝ) from by norm_num] at h
  · have h := (openCubicBezierSpline_deriv_zero 2 (by omega) C cLeft cRight).2
    rwa [show ((2 : ℕ) : ℝ) = (2 : ℝ) from by norm_num] at h
  · have h := (openCubicBezierSpline_deriv_last 2 (by omega) C cLeft cRight).2
    rwa [show ((2 : ℕ) : ℝ) = (2 : ℝ) from by norm_num] at h
  · rw [h1, h0, ne_eq, planarPoint_inj]
    norm_num

/-- Non-degenerate closed periodic $C^2$ cubic Bézier spline witness in `EuclideanSpace ℝ (Fin 2)`
interpolating the four diamond vertices `(1, 0), (0, 1), (-1, 0), (0, -1)` with period `4`. -/
theorem exists_closedCubicBezierSpline_square_witness :
    ∃ C : Fin 4 → EuclideanSpace ℝ (Fin 2),
      let S := closedCubicBezierSpline 3 C
      Function.Periodic S 4 ∧ ContDiff ℝ 2 S ∧
        S 0 = planarPoint 1 0 ∧ S 1 = planarPoint 0 1 ∧
        S 2 = planarPoint (-1) 0 ∧ S 3 = planarPoint 0 (-1) ∧
        deriv S 0 = deriv S 4 ∧ iteratedDeriv 2 S 0 = iteratedDeriv 2 S 4 ∧
        S 0 ≠ S 1 ∧ deriv S 0 ≠ 0 := by
  let C : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
    ![planarPoint 1 0, planarPoint 0 1, planarPoint (-1) 0, planarPoint 0 (-1)]
  let S := closedCubicBezierSpline 3 C
  have hp1_val : closedBezierP1 3 C = ![planarPoint 1 (1 / 2), planarPoint (-1 / 2) 1,
      planarPoint (-1) (-1 / 2), planarPoint (1 / 2) (-1)] := by
    symm
    rw [← closedBezier_system_eq_iff]
    intro i
    rw [closedBezierSymmMatrix_smul_sum]
    fin_cases i <;> rw [planarPoint_ext_iff] <;>
      simp [C, cycNext, cycPrev, closedBezierSymmRhs] <;> norm_num
  have hd0 : deriv S 0 = planarPoint 0 (3 / 2) := by
    have hdiff : DifferentiableAt ℝ S 0 :=
      ((closedCubicBezierSpline_contDiff 3 C).differentiable (by decide)) 0
    have hdw : deriv S 0 = derivWithin S (Set.Icc 0 1) 0 :=
      (hdiff.hasDerivAt.hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Icc zero_lt_one 0 ⟨le_rfl, zero_le_one⟩)).symm
    have hcongr : derivWithin S (Set.Icc 0 1) 0 =
        derivWithin (cubicBezier (C 0) (closedBezierP1 3 C 0) (closedBezierP2 3 C 0) (C 1))
          (Set.Icc 0 1) 0 := by
      refine derivWithin_congr (fun t ht ↦ ?_) ?_
      · have ht' : t ∈ Set.Icc ((0 : Fin 4) : ℝ) (((0 : Fin 4) : ℝ) + 1) := by
          simpa using ht
        have h := closedCubicBezierSpline_eqOn_Icc 3 C 0 ht'
        simpa [S, show cycNext 3 0 = 1 by decide] using h
      · have h0' : (0 : ℝ) ∈ Set.Icc ((0 : Fin 4) : ℝ) (((0 : Fin 4) : ℝ) + 1) := by
          simp
        have h := closedCubicBezierSpline_eqOn_Icc 3 C 0 h0'
        simpa [S, show cycNext 3 0 = 1 by decide] using h
    have hdw' : derivWithin (cubicBezier (C 0) (closedBezierP1 3 C 0)
        (closedBezierP2 3 C 0) (C 1)) (Set.Icc 0 1) 0 =
        deriv (cubicBezier (C 0) (closedBezierP1 3 C 0) (closedBezierP2 3 C 0) (C 1)) 0 := by
      have hcb := hasDerivAt_cubicBezier (C 0) (closedBezierP1 3 C 0)
        (closedBezierP2 3 C 0) (C 1) 0
      rw [hcb.deriv]
      exact hcb.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one 0 ⟨le_rfl, zero_le_one⟩)
    rw [hdw, hcongr, hdw', deriv_cubicBezier_zero, hp1_val, planarPoint_ext_iff]
    simp [C]; norm_num
  have h0 : S 0 = planarPoint 1 0 := by simpa [S, C] using closedCubicBezierSpline_knot 3 C 0
  have h1 : S 1 = planarPoint 0 1 := by simpa [S, C] using closedCubicBezierSpline_knot 3 C 1
  have h2 : S 2 = planarPoint (-1) 0 := by simpa [S, C] using closedCubicBezierSpline_knot 3 C 2
  have h3 : S 3 = planarPoint 0 (-1) := by simpa [S, C] using closedCubicBezierSpline_knot 3 C 3
  refine ⟨C, by simpa using closedCubicBezierSpline_periodic 3 C,
    closedCubicBezierSpline_contDiff 3 C, h0, h1, h2, h3,
    by simpa [S] using closedCubicBezierSpline_deriv_closure 3 C,
    by simpa [S] using closedCubicBezierSpline_secondDeriv_closure 3 C, ?_, ?_⟩
  · rw [show closedCubicBezierSpline 3 C 0 = S 0 from rfl,
      show closedCubicBezierSpline 3 C 1 = S 1 from rfl, h0, h1, ne_eq, planarPoint_inj]
    norm_num
  · rw [hd0, ← planarPoint_zero, ne_eq, planarPoint_inj]
    norm_num

end Witnesses

end Papers.arxiv_2301_04241
