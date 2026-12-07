module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liye Guo, Deivid Vale, "Analyzing Innermost
   Runtime Complexity Through Tuple Interpretations", arXiv:2303.13256,
   https://arxiv.org/abs/2303.13256, DOI: https://doi.org/10.4204/EPTCS.376.5. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_13256.RuntimeComplexity
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators

/-!
# Parametric Constraint Generation and Section 5 Interpretation Shapes (`arXiv:2303.13256`, §5)

This module formalizes Section 5 (*Finding Compatible Interpretations*, `main.tex:1799–2126`) of
Liye Guo and Deivid Vale, *"Analyzing Innermost Runtime Complexity Through Tuple
Interpretations"* (`arXiv:2303.13256`, EPTCS 376, pp. 34–48, 2023), under standard Lean axioms:

* **Example 5** (`ex:find-int-double`, `main.tex:1861–1914`): parametric linear tuple
  interpretation for `dbl`, exact equivalence between compatibility and the QF_NIA constraints
  `C₀` and `C₁`, and a concrete satisfying witness yielding polynomial (`𝒪(n^k)`) innermost
  runtime complexity.
* **Definition 13** (`def:int-shapes`, `main.tex:2031–2093`): the five parametric cost-size
  functional shape classes (`IsAdditiveShape`, `IsLinearShape`, `IsSimpleShape`,
  `IsQuadraticShape`, `IsSimpleQuadraticShape`), their inclusion hierarchy (`shape_hierarchy`),
  weak monotonicity, and polynomial boundedness (`interpretation_shapes_mono_and_polyBounded`).
-/

public section

namespace Papers.arxiv_2303_13256

open PaperLib

/-! ### Example 5: Parametric Constraint Generation for `dbl` (`ex:find-int-double`,
  `main.tex:1861–1914`) -/

section DoubleExample

/-- Dedicated sort for Example 5 (`nat`). -/
inductive DblSort : Type
  /-- Natural-number sort `nat`. -/
  | nat
  deriving DecidableEq

/-- Symbols for Example 5 (`ex:find-int-double`, `main.tex:1862–1866`):
`0 : nat`, `s : nat ⇒ nat`, and `dbl : nat ⇒ nat`. -/
inductive DblSym : Type
  /-- Constructor `0 : nat`. -/
  | zero
  /-- Constructor `s : nat ⇒ nat`. -/
  | suc
  /-- Defined doubling function `dbl : nat ⇒ nat`. -/
  | dbl
  deriving DecidableEq

instance instFintypeDblSym : Fintype DblSym where
  elems := {.zero, .suc, .dbl}
  complete x := by cases x <;> simp

/-- Syntax signature for `DblSym` over sort `DblSort`. -/
abbrev dblSig : SyntaxSignature DblSort DblSym where
  arity
    | .zero => .base .nat
    | .suc => .arrow .nat (.base .nat)
    | .dbl => .arrow .nat (.base .nat)

/-- Rule `dbl 0 → 0` (`main.tex:1864`). -/
abbrev ruleDblZero : RewriteRule dblSig (fun _ ↦ ℕ) where
  ty := .base .nat
  lhs := .app (.sym DblSym.dbl) (.sym DblSym.zero)
  rhs := .sym DblSym.zero
  headSym := .dbl
  lhs_head := rfl
  vars_rhs_subset _ hv := False.elim hv

/-- Rule `dbl (s x) → s (s (dbl x))` (`main.tex:1865–1866`). -/
abbrev ruleDblSuc : RewriteRule dblSig (fun _ ↦ ℕ) where
  ty := .base .nat
  lhs := .app (.sym DblSym.dbl) (.app (.sym DblSym.suc) (.var 0))
  rhs := .app (.sym DblSym.suc) (.app (.sym DblSym.suc) (.app (.sym DblSym.dbl) (.var 0)))
  headSym := .dbl
  lhs_head := rfl
  vars_rhs_subset := by
    intro v hv
    rcases hv with h | (h | (h | h))
    · cases h
    · cases h
    · cases h
    · exact Or.inr (Or.inr h)

/-- TRS `R_dbl = {dbl 0 → 0, dbl (s x) → s (s (dbl x))}` (`main.tex:1864–1866`). -/
@[expose]
def dblTRS : TRS dblSig (fun _ ↦ ℕ) := {ruleDblZero, ruleDblSuc}

/-- Parametric linear coefficients `(a₀, b₀, c₀, c₁, d₀, d₁)` of Example 5
(`main.tex:1869–1882`). -/
structure DblParams : Type where
  /-- Constant size `a₀` of `0`. -/
  a₀ : ℕ
  /-- Additive size increment `b₀` of `s`. -/
  b₀ : ℕ
  /-- Constant cost offset `c₀` of `dbl`. -/
  c₀ : ℕ
  /-- Linear cost slope `c₁` of `dbl`. -/
  c₁ : ℕ
  /-- Constant size offset `d₀` of `dbl`. -/
  d₀ : ℕ
  /-- Linear size slope `d₁` of `dbl`. -/
  d₁ : ℕ

/-- Parametric tuple interpretation `J(P)` of Example 5 (`main.tex:1869–1877`). -/
@[expose]
def dblParamSymInterp (P : DblParams) :
    ∀ f : DblSym,
      TypeInterp (natTupleKey (fun _ : DblSort ↦ 1) (fun _ ↦ le_rfl)) (dblSig.arity f)
  | .zero =>
    mkBaseTuple (natTupleKey (fun _ : DblSort ↦ 1) (fun _ ↦ le_rfl))
      0 (fun _ : Fin 1 ↦ P.a₀)
  | .suc =>
    ⟨zeroPrefixCost₁ (natTupleKey (fun _ : DblSort ↦ 1) (fun _ ↦ le_rfl))
        (fun _ ↦ 0) (fun _ ↦ le_rfl),
      ⟨fun x : Fin 1 → ℕ ↦ fun _ : Fin 1 ↦ x 0 + P.b₀,
        fun hx _ ↦ Nat.add_le_add_right (hx 0) P.b₀⟩⟩
  | .dbl =>
    ⟨zeroPrefixCost₁ (natTupleKey (fun _ : DblSort ↦ 1) (fun _ ↦ le_rfl))
        (fun x ↦ P.c₁ * x 0 + P.c₀)
        (fun hx ↦ Nat.add_le_add_right (Nat.mul_le_mul_left P.c₁ (hx 0)) P.c₀),
      ⟨fun x : Fin 1 → ℕ ↦ fun _ : Fin 1 ↦ P.d₁ * x 0 + P.d₀,
        fun hx _ ↦ Nat.add_le_add_right (Nat.mul_le_mul_left P.d₁ (hx 0)) P.d₀⟩⟩

/-- Example 5 (`ex:find-int-double`, `main.tex:1883–1910`): `dblTRS` is compatible with the
parametric interpretation `dblParamSymInterp P` **if and only if** the constraints `C₀` and `C₁`
hold over `ℕ`:
* `C₀`: `c₁ a₀ + c₀ > 0 ∧ d₁ a₀ + d₀ ≥ a₀`
* `C₁`: `∀ x ∈ ℕ, c₁ x + c₁ b₀ + c₀ > c₁ x + c₀ ∧ d₁ x + d₁ b₀ + d₀ ≥ d₁ x + d₀ + 2 b₀`. -/
theorem dbl_compatible_iff_constraints (P : DblParams) :
    let J : CostSizeTupleAlgebra.{0, 0, 0} dblSig :=
      ⟨natTupleKey (fun _ : DblSort ↦ 1) (fun _ ↦ le_rfl), dblParamSymInterp P⟩
    IsCompatible dblTRS J ↔
      (P.c₁ * P.a₀ + P.c₀ > 0 ∧ P.d₁ * P.a₀ + P.d₀ ≥ P.a₀) ∧
        (∀ x : ℕ,
          P.c₁ * x + P.c₁ * P.b₀ + P.c₀ > P.c₁ * x + P.c₀ ∧
            P.d₁ * x + P.d₁ * P.b₀ + P.d₀ ≥ P.d₁ * x + P.d₀ + 2 * P.b₀) := by
  intro J
  refine ⟨fun hcomp ↦ ⟨?_, fun x ↦ ?_⟩, fun ⟨hC₀, hC₁⟩ ρ hρ α ↦ ?_⟩
  · have h₀ := (tupleGt_base_iff J.key).mp
      (hcomp ruleDblZero (Or.inl rfl) (Valuation.default J (fun _ ↦ ℕ)))
    have hc := h₀.1
    have hs := h₀.2 0
    change 0 + 0 + (P.c₁ * P.a₀ + P.c₀) > 0 at hc
    change P.d₁ * P.a₀ + P.d₀ ≥ P.a₀ at hs
    exact ⟨by omega, hs⟩
  · let αx : Valuation J (fun _ ↦ ℕ) := Valuation.ofSizes J fun {_} _ _ ↦ x
    have h₁ := (tupleGt_base_iff J.key).mp (hcomp ruleDblSuc (Or.inr rfl) αx)
    have hc := h₁.1
    have hs := h₁.2 0
    change 0 + (0 + 0 + 0) + (P.c₁ * (x + P.b₀) + P.c₀) >
      0 + (0 + (0 + 0 + (P.c₁ * x + P.c₀)) + 0) + 0 at hc
    change P.d₁ * (x + P.b₀) + P.d₀ ≥ ((P.d₁ * x + P.d₀) + P.b₀) + P.b₀ at hs
    rw [Nat.mul_add] at hc hs
    exact ⟨by omega, by omega⟩
  · have hz : (α.toFun (ι := DblSort.nat) 0).cost.cost = 0 :=
      (isZeroCostTuple_base_iff _).mp (α.zero_cost (ι := DblSort.nat) 0)
    rcases hρ with rfl | rfl
    · rw [tupleGt_base_iff]
      refine ⟨?_, fun _ ↦ hC₀.2⟩
      change 0 + 0 + (P.c₁ * P.a₀ + P.c₀) > 0
      have := hC₀.1
      omega
    · have hC₁x := hC₁ ((α.toFun (ι := DblSort.nat) 0).size 0)
      rw [tupleGt_base_iff]
      refine ⟨?_, fun _ ↦ ?_⟩
      · change 0 + (0 + (α.toFun (ι := DblSort.nat) 0).cost.cost + 0) +
            (P.c₁ * ((α.toFun (ι := DblSort.nat) 0).size 0 + P.b₀) + P.c₀) >
          0 + (0 + (0 + (α.toFun (ι := DblSort.nat) 0).cost.cost +
            (P.c₁ * (α.toFun (ι := DblSort.nat) 0).size 0 + P.c₀)) + 0) + 0
        rw [Nat.mul_add]
        have := hC₁x.1
        omega
      · change P.d₁ * ((α.toFun (ι := DblSort.nat) 0).size 0 + P.b₀) + P.d₀ ≥
          ((P.d₁ * (α.toFun (ι := DblSort.nat) 0).size 0 + P.d₀) + P.b₀) + P.b₀
        rw [Nat.mul_add]
        have := hC₁x.2
        omega

/-- Concrete SMT witness `(a₀, b₀, c₀, c₁, d₀, d₁) = (0, 1, 1, 1, 0, 2)` for Example 5,
yielding polynomial (`𝒪(n^k)`, specifically `𝒪(n)`) innermost runtime complexity for `dblTRS`. -/
theorem dbl_exists_witness_and_poly_irc :
    ∃ P : DblParams,
      IsCompatible dblTRS
        ⟨natTupleKey (fun _ : DblSort ↦ 1) (fun _ ↦ le_rfl), dblParamSymInterp P⟩ ∧
      ∃ k : ℕ, HasBigOBound (irc dblTRS) (fun n : ℕ ↦ n ^ k) := by
  let P : DblParams := ⟨0, 1, 1, 1, 0, 2⟩
  have hcomp : IsCompatible dblTRS
      ⟨natTupleKey (fun _ : DblSort ↦ 1) (fun _ ↦ le_rfl), dblParamSymInterp P⟩ :=
    (dbl_compatible_iff_constraints P).mpr
      ⟨⟨by decide, by decide⟩, fun x ↦ ⟨by dsimp [P]; omega, by dsimp [P]; omega⟩⟩
  have hc0 : IsConstructor dblTRS .zero := by
    rw [isConstructor_iff]; intro ρ hρ hh; rcases hρ with rfl | rfl <;> cases hh
  have hcs : IsConstructor dblTRS .suc := by
    rw [isConstructor_iff]; intro ρ hρ hh; rcases hρ with rfl | rfl <;> cases hh
  have hsound : IsSoundInnermostAlgebra dblTRS
      ⟨natTupleKey (fun _ : DblSort ↦ 1) (fun _ ↦ le_rfl), dblParamSymInterp P⟩ := by
    refine ⟨fun c hc ↦ ?_, Or.inl fun ρ hρ ↦ ?_⟩
    · cases c with
      | zero => rfl
      | suc => rfl
      | dbl =>
        exact False.elim
          (not_isConstructor_of_isDefinedSymbol (R := dblTRS) ⟨ruleDblZero, Or.inl rfl, rfl⟩ hc)
    · rcases hρ with rfl | rfl
      · exact .app (.sym DblSym.dbl) (.sym hc0)
      · exact .app (.sym DblSym.dbl) (.app (.sym hcs) (.var 0))
  refine ⟨P, hcomp, irc_isBigO_poly dblTRS (dblParamSymInterp P) hcomp hsound ?_ ?_⟩
  · intro c hc
    cases c with
    | zero =>
      refine ⟨⟨0, fun _ e he ↦ ?_⟩, ⟨0, fun _ ↦ ?_⟩⟩
      · change e ∈ [0] at he
        simp only [List.mem_singleton] at he
        omega
      · change (∑ _j : Fin 1, 0) ≤ 0 + 0
        simp
    | suc =>
      refine ⟨⟨0, fun xs e he ↦ ?_⟩, ⟨1, fun xs ↦ ?_⟩⟩
      · rcases xs with ⟨_, ⟨⟩⟩
        change e ∈ [0, 0] at he
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl <;> omega
      · rcases xs with ⟨x, ⟨⟩⟩
        have hx : (∑ j : Fin 1, x j) = x 0 := rfl
        have h1 : (∑ _j : Fin 1, (x 0 + 1)) = x 0 + 1 := rfl
        change (∑ _j : Fin 1, (x 0 + 1)) ≤ 1 + ((∑ j : Fin 1, x j) + 0)
        rw [h1, hx]
        omega
    | dbl =>
      exact False.elim
        (not_isConstructor_of_isDefinedSymbol (R := dblTRS) ⟨ruleDblZero, Or.inl rfl, rfl⟩ hc)
  · intro f _
    cases f with
    | zero =>
      refine ⟨⟨0, 0, fun _ e he ↦ ?_⟩, ⟨0, 0, fun _ _ ↦ Nat.zero_le _⟩⟩
      change e ∈ [0] at he
      simp only [List.mem_singleton] at he
      omega
    | suc =>
      refine ⟨⟨0, 0, fun xs e he ↦ ?_⟩, ⟨1, 1, fun xs _ ↦ ?_⟩⟩
      · rcases xs with ⟨_, ⟨⟩⟩
        change e ∈ [0, 0] at he
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl <;> omega
      · rcases xs with ⟨x, ⟨⟩⟩
        have hx : (∑ j : Fin 1, x j) = x 0 := rfl
        change x 0 + 1 ≤ 1 * (1 + ((∑ j : Fin 1, x j) + 0)) ^ 1
        rw [hx, Nat.pow_one, Nat.one_mul]
        omega
    | dbl =>
      refine ⟨⟨1, 1, fun xs e he ↦ ?_⟩, ⟨2, 1, fun xs _ ↦ ?_⟩⟩
      · rcases xs with ⟨x, ⟨⟩⟩
        change e ∈ [0, 1 * x 0 + 1] at he
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        have hx : (∑ j : Fin 1, x j) = x 0 := rfl
        change e ≤ 1 * (1 + ((∑ j : Fin 1, x j) + 0)) ^ 1
        rw [hx, Nat.pow_one, Nat.one_mul]
        rcases he with rfl | rfl <;> omega
      · rcases xs with ⟨x, ⟨⟩⟩
        have hx : (∑ j : Fin 1, x j) = x 0 := rfl
        change 2 * x 0 + 0 ≤ 2 * (1 + ((∑ j : Fin 1, x j) + 0)) ^ 1
        rw [hx, Nat.pow_one]
        omega

end DoubleExample

/-! ### Section 5: Parametric Interpretation Shapes (`def:int-shapes`, `main.tex:2031–2093`) -/

section InterpretationShapes

universe u

variable {B : Type u} {K : B → ℕ}

/-- Componentwise dominance `xs ⊒ ys` on `ArgSizeTuple K args` (`x_{ij} ≥ y_{ij}` for all
`i, j`). -/
@[expose]
def ArgSizeGe {K : B → ℕ} : ∀ {args : List B}, ArgSizeTuple K args → ArgSizeTuple K args → Prop
  | [], _, _ => True
  | _ :: _, (x, rx), (y, ry) => (∀ j, x j ≥ y j) ∧ ArgSizeGe rx ry

@[simp]
theorem argSizeGe_nil (xs ys : ArgSizeTuple K []) : ArgSizeGe xs ys :=
  trivial

theorem argSizeGe_cons_iff {ι : B} {rest : List B}
    (x y : Fin (K ι) → ℕ) (rx ry : ArgSizeTuple K rest) :
    ArgSizeGe (K := K) (args := ι :: rest) (x, rx) (y, ry) ↔
      (∀ j, x j ≥ y j) ∧ ArgSizeGe rx ry :=
  Iff.rfl

/-- Scalar functional `F : ArgSizeTuple K args → ℕ` is weakly monotonic if `xs ⊒ ys` implies
`F(xs) ≥ F(ys)`. -/
@[expose]
def IsWeaklyMonotonicScalar {args : List B} (F : ArgSizeTuple K args → ℕ) : Prop :=
  ∀ {xs ys : ArgSizeTuple K args}, ArgSizeGe xs ys → F xs ≥ F ys

/-- Scalar functional `F : ArgSizeTuple K args → ℕ` is additively bounded if
`∃ a, ∀ xs, F(xs) ≤ a + argSizeSum xs` (`main.tex:2033–2035`). -/
@[expose]
def IsAdditivelyBoundedScalar {args : List B} (F : ArgSizeTuple K args → ℕ) : Prop :=
  ∃ a : ℕ, ∀ xs : ArgSizeTuple K args, F xs ≤ a + argSizeSum xs

/-- Scalar functional `F : ArgSizeTuple K args → ℕ` is polynomially bounded if
`∃ a d, ∀ xs, F(xs) ≤ a * (1 + argSizeSum xs)^d` (`main.tex:1839–1846`). -/
@[expose]
def IsPolynomiallyBoundedScalar {args : List B} (F : ArgSizeTuple K args → ℕ) : Prop :=
  ∃ a d : ℕ, ∀ xs : ArgSizeTuple K args, F xs ≤ a * (1 + argSizeSum xs) ^ d

/-- Coordinate index `(i, j)` selecting `x_{ij}` out of `xs : ArgSizeTuple K args`. -/
inductive ArgCoordIdx (K : B → ℕ) : List B → Type u
  /-- Coordinate `j : Fin (K ι)` of the head argument `x₁`. -/
  | head {ι : B} {rest : List B} (j : Fin (K ι)) : ArgCoordIdx K (ι :: rest)
  /-- Coordinate in the remaining arguments. -/
  | tail {ι : B} {rest : List B} (idx : ArgCoordIdx K rest) : ArgCoordIdx K (ι :: rest)

/-- Read coordinate `x_{ij}` from `xs : ArgSizeTuple K args`. -/
@[expose]
def getArgCoord {K : B → ℕ} : ∀ {args : List B}, ArgSizeTuple K args → ArgCoordIdx K args → ℕ
  | _ :: _, (x, _), .head j => x j
  | _ :: _, (_, rest), .tail idx => getArgCoord rest idx

@[simp]
theorem getArgCoord_head {ι : B} {rest : List B}
    (x : Fin (K ι) → ℕ) (rx : ArgSizeTuple K rest) (j : Fin (K ι)) :
    getArgCoord (K := K) (args := ι :: rest) (x, rx) (.head j) = x j :=
  rfl

@[simp]
theorem getArgCoord_tail {ι : B} {rest : List B}
    (x : Fin (K ι) → ℕ) (rx : ArgSizeTuple K rest) (idx : ArgCoordIdx K rest) :
    getArgCoord (K := K) (args := ι :: rest) (x, rx) (.tail idx) = getArgCoord rx idx :=
  rfl

/-- Finite list of all coordinate indices `(i, j)` in `args`. -/
@[expose]
def allArgCoords (K : B → ℕ) : ∀ (args : List B), List (ArgCoordIdx K args)
  | [] => []
  | ι :: rest =>
    (List.finRange (K ι)).map .head ++ (allArgCoords K rest).map .tail

@[simp]
theorem allArgCoords_nil : allArgCoords K [] = [] :=
  rfl

@[simp]
theorem allArgCoords_cons (ι : B) (rest : List B) :
    allArgCoords K (ι :: rest) =
      (List.finRange (K ι)).map .head ++ (allArgCoords K rest).map .tail :=
  rfl

/-- `getArgCoord xs idx ≤ argSizeSum xs` for every coordinate index `idx`. -/
theorem getArgCoord_le_argSizeSum {K : B → ℕ} :
    ∀ {args : List B} (xs : ArgSizeTuple K args) (idx : ArgCoordIdx K args),
      getArgCoord xs idx ≤ argSizeSum xs
  | _ :: _, (x, snd), .head j =>
    (finset_single_le_sum_nat Finset.univ x (Finset.mem_univ j)).trans
      (Nat.le_add_right (∑ l, x l) (argSizeSum snd))
  | _ :: _, (x, rest), .tail idx =>
    (getArgCoord_le_argSizeSum rest idx).trans
      (Nat.le_add_left (argSizeSum rest) (∑ l, x l))

/-- Monotonicity of `getArgCoord` under `ArgSizeGe`. -/
theorem getArgCoord_mono {K : B → ℕ} :
    ∀ {args : List B} {xs ys : ArgSizeTuple K args},
      ArgSizeGe xs ys → ∀ idx : ArgCoordIdx K args, getArgCoord xs idx ≥ getArgCoord ys idx
  | _ :: _, (_, _), (_, _), ⟨hhead, _⟩, .head j => hhead j
  | _ :: _, (_, _), (_, _), ⟨_, htail⟩, .tail idx => getArgCoord_mono htail idx

/-- Monotonicity of `argSizeSum` under `ArgSizeGe`. -/
theorem argSizeSum_mono {K : B → ℕ} :
    ∀ {args : List B} {xs ys : ArgSizeTuple K args},
      ArgSizeGe xs ys → argSizeSum xs ≥ argSizeSum ys
  | [], _, _, _ => le_rfl
  | _ :: _, (x, rx), (y, ry), ⟨hxy, hr⟩ => by
    have h₁ : (∑ j, y j) ≤ ∑ j, x j := finset_sum_le_sum_nat Finset.univ fun j _ ↦ hxy j
    have h₂ := argSizeSum_mono hr
    rw [argSizeSum_cons, argSizeSum_cons]
    omega

/-- Definition 13(1) (`def:int-shapes`, *additive class*, `main.tex:2039–2046`):
`λ x₁ … xₘ. ∑_{i, j} x_{ij} + b₀ + f(x⃗)` where `f` is additively bounded and weakly
monotonic. -/
@[expose]
def IsAdditiveShape {args : List B} (Φ : ArgSizeTuple K args → ℕ) : Prop :=
  ∃ (b₀ : ℕ) (f : ArgSizeTuple K args → ℕ),
    IsWeaklyMonotonicScalar f ∧ IsAdditivelyBoundedScalar f ∧
      ∀ xs, Φ xs = argSizeSum xs + b₀ + f xs

/-- Definition 13(2) (`def:int-shapes`, *linear class*, `main.tex:2048–2054`):
`λ x₁ … xₘ. ∑_{i, j} a_{ij} x_{ij} f_{ij}(x⃗)` where each `f_{ij}` is additively bounded and
weakly monotonic. -/
@[expose]
def IsLinearShape {args : List B} (Φ : ArgSizeTuple K args → ℕ) : Prop :=
  ∃ (a : ArgCoordIdx K args → ℕ) (f : ArgCoordIdx K args → ArgSizeTuple K args → ℕ),
    (∀ idx, IsWeaklyMonotonicScalar (f idx) ∧ IsAdditivelyBoundedScalar (f idx)) ∧
      ∀ xs, Φ xs = ((allArgCoords K args).map fun idx ↦ a idx * getArgCoord xs idx * f idx xs).sum

/-- Definition 13(3) (`def:int-shapes`, *simple class*, `main.tex:2056–2063`):
`λ x₁ … xₘ. ∑_{i, j} a_{ij} x_{ij}^{k_{ij}} f_{ij}(x⃗)` with `k_{ij} ∈ {0, 1}`. -/
@[expose]
def IsSimpleShape {args : List B} (Φ : ArgSizeTuple K args → ℕ) : Prop :=
  ∃ (a k : ArgCoordIdx K args → ℕ) (f : ArgCoordIdx K args → ArgSizeTuple K args → ℕ),
    (∀ idx, k idx ≤ 1) ∧
    (∀ idx, IsWeaklyMonotonicScalar (f idx) ∧ IsAdditivelyBoundedScalar (f idx)) ∧
      ∀ xs, Φ xs =
        ((allArgCoords K args).map
          fun idx ↦ a idx * (getArgCoord xs idx) ^ (k idx) * f idx xs).sum

/-- Definition 13(4) (`def:int-shapes`, *quadratic class*, `main.tex:2065–2075`):
`λ x₁ … xₘ. ∑_{i, j} a_{ij} x_{ij}^{k_{ij}} f_{ij}(x⃗)` with `k_{ij} ∈ {0, 1, 2}`. -/
@[expose]
def IsQuadraticShape {args : List B} (Φ : ArgSizeTuple K args → ℕ) : Prop :=
  ∃ (a k : ArgCoordIdx K args → ℕ) (f : ArgCoordIdx K args → ArgSizeTuple K args → ℕ),
    (∀ idx, k idx ≤ 2) ∧
    (∀ idx, IsWeaklyMonotonicScalar (f idx) ∧ IsAdditivelyBoundedScalar (f idx)) ∧
      ∀ xs, Φ xs =
        ((allArgCoords K args).map
          fun idx ↦ a idx * (getArgCoord xs idx) ^ (k idx) * f idx xs).sum

/-- Definition 13(5) (`def:int-shapes`, *simple quadratic class*, `main.tex:2077–2092`):
sum of an `IsSimpleShape` functional and an `IsQuadraticShape` functional. -/
@[expose]
def IsSimpleQuadraticShape {args : List B} (Φ : ArgSizeTuple K args → ℕ) : Prop :=
  ∃ (Φ₁ Φ₂ : ArgSizeTuple K args → ℕ),
    IsSimpleShape Φ₁ ∧ IsQuadraticShape Φ₂ ∧ ∀ xs, Φ xs = Φ₁ xs + Φ₂ xs

/-- Inclusion hierarchy of the Section 5 parametric shape classes (`main.tex:2097–2098`):
`IsLinearShape ⊆ IsSimpleShape ⊆ IsQuadraticShape ⊆ IsSimpleQuadraticShape`. -/
theorem shape_hierarchy {args : List B} (Φ : ArgSizeTuple K args → ℕ) :
    (IsLinearShape Φ → IsSimpleShape Φ) ∧
      (IsSimpleShape Φ → IsQuadraticShape Φ) ∧
      (IsQuadraticShape Φ → IsSimpleQuadraticShape Φ) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨a, f, hf, hΦ⟩
    refine ⟨a, fun _ ↦ 1, f, fun _ ↦ le_rfl, hf, fun xs ↦ ?_⟩
    simpa using hΦ xs
  · rintro ⟨a, k, f, hk, hf, hΦ⟩
    exact ⟨a, k, f, fun idx ↦ (hk idx).trans (by decide), hf, hΦ⟩
  · intro hq
    refine ⟨fun _ ↦ 0, Φ, ⟨fun _ ↦ 0, fun _ ↦ 0, fun _ _ ↦ 0, fun _ ↦ Nat.zero_le 1,
      fun _ ↦ ⟨fun _ ↦ le_rfl, ⟨0, fun _ ↦ Nat.zero_le _⟩⟩, fun _ ↦ ?_⟩, hq, fun xs ↦ ?_⟩
    · induction allArgCoords K args with
      | nil => rfl
      | cons _ _ ih =>
        rw [List.map_cons, List.sum_cons, ih]
        simp
    · simp

/-- Every `IsQuadraticShape` functional is weakly monotonic and polynomially bounded
(of degree at most `3`, since `x_{ij}^2` has degree `2` and `f_{ij}` has degree `1`). -/
theorem IsQuadraticShape.mono_and_polyBounded {args : List B}
    {Φ : ArgSizeTuple K args → ℕ} (h : IsQuadraticShape Φ) :
    IsWeaklyMonotonicScalar Φ ∧ IsPolynomiallyBoundedScalar Φ := by
  obtain ⟨a, k, f, hk, hf, hΦ⟩ := h
  refine ⟨fun {xs ys} hge ↦ ?_, ?_⟩
  · rw [hΦ xs, hΦ ys]
    have hlist : ∀ l : List (ArgCoordIdx K args),
        (l.map fun idx ↦ a idx * (getArgCoord ys idx) ^ (k idx) * f idx ys).sum ≤
          (l.map fun idx ↦ a idx * (getArgCoord xs idx) ^ (k idx) * f idx xs).sum := by
      intro l
      induction l with
      | nil => exact le_rfl
      | cons idx rest ih =>
        simp only [List.map_cons, List.sum_cons]
        have hcoord := getArgCoord_mono hge idx
        have hpow : (getArgCoord ys idx) ^ (k idx) ≤ (getArgCoord xs idx) ^ (k idx) :=
          Nat.pow_le_pow_left hcoord (k idx)
        have hf_ge := (hf idx).1 hge
        have hterm : a idx * (getArgCoord ys idx) ^ (k idx) * f idx ys ≤
            a idx * (getArgCoord xs idx) ^ (k idx) * f idx xs :=
          Nat.mul_le_mul (Nat.mul_le_mul_left (a idx) hpow) hf_ge
        exact Nat.add_le_add hterm ih
    exact hlist (allArgCoords K args)
  · have hlist_poly : ∀ l : List (ArgCoordIdx K args),
        ∃ C : ℕ, ∀ xs : ArgSizeTuple K args,
          (l.map fun idx ↦ a idx * (getArgCoord xs idx) ^ (k idx) * f idx xs).sum ≤
            C * (1 + argSizeSum xs) ^ 3 := by
      intro l
      induction l with
      | nil => exact ⟨0, fun _ ↦ by simp⟩
      | cons idx rest ih =>
        obtain ⟨C_rest, hrest⟩ := ih
        obtain ⟨af, haf⟩ := (hf idx).2
        refine ⟨a idx * (af + 1) + C_rest, fun xs ↦ ?_⟩
        simp only [List.map_cons, List.sum_cons]
        have hcoord : getArgCoord xs idx ≤ 1 + argSizeSum xs := by
          have := getArgCoord_le_argSizeSum xs idx
          omega
        have hpow : (getArgCoord xs idx) ^ (k idx) ≤ (1 + argSizeSum xs) ^ 2 := by
          calc
            (getArgCoord xs idx) ^ (k idx) ≤ (1 + argSizeSum xs) ^ (k idx) :=
              Nat.pow_le_pow_left hcoord (k idx)
            _ ≤ (1 + argSizeSum xs) ^ 2 :=
              Nat.pow_le_pow_right (by omega) (hk idx)
        have hf_bound : f idx xs ≤ (af + 1) * (1 + argSizeSum xs) := by
          have := haf xs
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one]
          omega
        have hterm : a idx * (getArgCoord xs idx) ^ (k idx) * f idx xs ≤
            (a idx * (af + 1)) * (1 + argSizeSum xs) ^ 3 := by
          calc
            a idx * (getArgCoord xs idx) ^ (k idx) * f idx xs
                ≤ a idx * (1 + argSizeSum xs) ^ 2 * ((af + 1) * (1 + argSizeSum xs)) :=
              Nat.mul_le_mul (Nat.mul_le_mul_left (a idx) hpow) hf_bound
            _ = (a idx * (af + 1)) * (1 + argSizeSum xs) ^ 3 := by
              rw [Nat.pow_succ (1 + argSizeSum xs) 2,
                Nat.mul_assoc (a idx) ((1 + argSizeSum xs) ^ 2),
                ← Nat.mul_assoc ((1 + argSizeSum xs) ^ 2) (af + 1),
                Nat.mul_comm ((1 + argSizeSum xs) ^ 2) (af + 1),
                Nat.mul_assoc (af + 1) ((1 + argSizeSum xs) ^ 2),
                ← Nat.mul_assoc (a idx) (af + 1)]
        have hr := hrest xs
        calc
          a idx * (getArgCoord xs idx) ^ (k idx) * f idx xs +
              (rest.map fun i ↦ a i * (getArgCoord xs i) ^ (k i) * f i xs).sum
              ≤ (a idx * (af + 1)) * (1 + argSizeSum xs) ^ 3 +
                  C_rest * (1 + argSizeSum xs) ^ 3 := Nat.add_le_add hterm hr
          _ = (a idx * (af + 1) + C_rest) * (1 + argSizeSum xs) ^ 3 :=
            (Nat.add_mul (a idx * (af + 1)) C_rest ((1 + argSizeSum xs) ^ 3)).symm
    obtain ⟨C, hC⟩ := hlist_poly (allArgCoords K args)
    exact ⟨C, 3, fun xs ↦ (hΦ xs).le.trans (hC xs)⟩

/-- Soundness of all five Section 5 interpretation shape classes (`main.tex:1839–1846`,
`2031–2093`): every functional in `IsAdditiveShape`, `IsLinearShape`, `IsSimpleShape`,
`IsQuadraticShape`, or `IsSimpleQuadraticShape` is weakly monotonic and polynomially bounded. -/
theorem interpretation_shapes_mono_and_polyBounded {args : List B}
    (Φ : ArgSizeTuple K args → ℕ) :
    (IsAdditiveShape Φ → IsWeaklyMonotonicScalar Φ ∧ IsPolynomiallyBoundedScalar Φ) ∧
      (IsLinearShape Φ → IsWeaklyMonotonicScalar Φ ∧ IsPolynomiallyBoundedScalar Φ) ∧
      (IsSimpleShape Φ → IsWeaklyMonotonicScalar Φ ∧ IsPolynomiallyBoundedScalar Φ) ∧
      (IsQuadraticShape Φ → IsWeaklyMonotonicScalar Φ ∧ IsPolynomiallyBoundedScalar Φ) ∧
      (IsSimpleQuadraticShape Φ → IsWeaklyMonotonicScalar Φ ∧ IsPolynomiallyBoundedScalar Φ) := by
  refine ⟨?_, fun h ↦ ((shape_hierarchy Φ).2.1 ((shape_hierarchy Φ).1 h)).mono_and_polyBounded,
    fun h ↦ ((shape_hierarchy Φ).2.1 h).mono_and_polyBounded,
    fun h ↦ h.mono_and_polyBounded, ?_⟩
  · rintro ⟨b₀, f, hf_mono, ⟨af, haf⟩, hΦ⟩
    refine ⟨fun hge ↦ ?_, ⟨b₀ + af + 2, 1, fun xs ↦ ?_⟩⟩
    · rw [hΦ _, hΦ _]
      have h₁ := argSizeSum_mono hge
      have h₂ := hf_mono hge
      omega
    · rw [hΦ xs, Nat.pow_one, Nat.mul_add, Nat.mul_one, Nat.add_mul, Nat.two_mul]
      have := haf xs
      omega
  · rintro ⟨Φ₁, Φ₂, hs₁, hq₂, hΦ⟩
    obtain ⟨hm₁, ⟨a₁, d₁, hp₁⟩⟩ := ((shape_hierarchy Φ₁).2.1 hs₁).mono_and_polyBounded
    obtain ⟨hm₂, ⟨a₂, d₂, hp₂⟩⟩ := hq₂.mono_and_polyBounded
    refine ⟨fun hge ↦ ?_, ⟨a₁ + a₂, max d₁ d₂, fun xs ↦ ?_⟩⟩
    · rw [hΦ _, hΦ _]
      exact Nat.add_le_add (hm₁ hge) (hm₂ hge)
    · rw [hΦ xs]
      have h₁ : Φ₁ xs ≤ a₁ * (1 + argSizeSum xs) ^ max d₁ d₂ :=
        (hp₁ xs).trans (Nat.mul_le_mul_left a₁
          (Nat.pow_le_pow_right (by omega) (le_max_left d₁ d₂)))
      have h₂ : Φ₂ xs ≤ a₂ * (1 + argSizeSum xs) ^ max d₁ d₂ :=
        (hp₂ xs).trans (Nat.mul_le_mul_left a₂
          (Nat.pow_le_pow_right (by omega) (le_max_right d₁ d₂)))
      calc
        Φ₁ xs + Φ₂ xs ≤
            a₁ * (1 + argSizeSum xs) ^ max d₁ d₂ + a₂ * (1 + argSizeSum xs) ^ max d₁ d₂ :=
          Nat.add_le_add h₁ h₂
        _ = (a₁ + a₂) * (1 + argSizeSum xs) ^ max d₁ d₂ :=
          (Nat.add_mul a₁ a₂ ((1 + argSizeSum xs) ^ max d₁ d₂)).symm

end InterpretationShapes

end Papers.arxiv_2303_13256
