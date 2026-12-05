module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Sedlár, "Kleene Algebra With Tests for
   Weighted Programs", arXiv:2303.00322, https://arxiv.org/abs/2303.00322. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Syntax of Weighted Regular Programs

This module formalizes Section 2 (`sec:weighted`, `main.tex:139-186`) of
*Kleene Algebra With Tests for Weighted Programs* (`arXiv:2303.00322` by Igor Sedlár).

## Main definitions

- `Papers.arxiv_2303_00322.BoolExpr`: Boolean test expressions over a set `B` of Boolean
  variables (Definition 1, `main.tex:147`).
- `Papers.arxiv_2303_00322.WeightExpr`: weighting expressions over a set `F` of weighting
  variables (Definition 1, `main.tex:148`).
- `Papers.arxiv_2303_00322.WeightedProg`: weighted regular programs `WRP_Σ` over a signature
  `Σ = (P, B, F)` (Definition 1, `main.tex:149`), together with standard while-program
  control-flow macros (`skip`, `abort`, `seq`, `ite`, `whileLoop`) and bounded sums `sumPow`
  (`γ^{+n}`, `main.tex:571`).
- `Papers.arxiv_2303_00322.skiProgram`, `skiProgramStar`, `skiProgramPlus`: the ski rental
  program and its algebraically transformed variants from Example 1 (`eq:ski`) and Example 7
  (`eq:ski_star`, `eq:ski_plus`).
-/

public section

namespace Papers.arxiv_2303_00322

universe u v w

/-- Boolean test expressions over atomic Boolean variables `B` (Definition 1, `main.tex:147`). -/
inductive BoolExpr (B : Type v) : Type v where
  /-- Atomic Boolean variable `b ∈ B`. -/
  | var : B → BoolExpr B
  /-- Falsum `0`. -/
  | zero : BoolExpr B
  /-- Verum `1`. -/
  | one : BoolExpr B
  /-- Conjunction `b · c`. -/
  | mul : BoolExpr B → BoolExpr B → BoolExpr B
  /-- Disjunction `b + c`. -/
  | add : BoolExpr B → BoolExpr B → BoolExpr B
  /-- Boolean negation `¬ b`. -/
  | neg : BoolExpr B → BoolExpr B
  deriving DecidableEq

/-- Weighting expressions over atomic weighting variables `F` (Definition 1, `main.tex:148`). -/
inductive WeightExpr (F : Type w) : Type w where
  /-- Atomic weighting variable `f ∈ F`. -/
  | var : F → WeightExpr F
  /-- Zero (annihilator) weighting `0`. -/
  | zero : WeightExpr F
  /-- Unit (no-weight) weighting `1`. -/
  | one : WeightExpr F
  /-- Sequential weight combination `f · g`. -/
  | mul : WeightExpr F → WeightExpr F → WeightExpr F
  /-- Nondeterministic weight choice `f + g`. -/
  | add : WeightExpr F → WeightExpr F → WeightExpr F
  deriving DecidableEq

/-- Weighted regular programs `WRP_Σ` over signature `Σ = (P, B, F)`
(Definition 1, `main.tex:143-152`). -/
inductive WeightedProg (P : Type u) (B : Type v) (F : Type w) : Type (max u v w) where
  /-- Atomic program variable `p ∈ P`. -/
  | atom : P → WeightedProg P B F
  /-- Embedded Boolean test expression `b`. -/
  | test : BoolExpr B → WeightedProg P B F
  /-- Embedded weighting expression `f`. -/
  | weight : WeightExpr F → WeightedProg P B F
  /-- Nondeterministic choice `p + q`. -/
  | add : WeightedProg P B F → WeightedProg P B F → WeightedProg P B F
  /-- Sequential composition `p · q`. -/
  | mul : WeightedProg P B F → WeightedProg P B F → WeightedProg P B F
  /-- Kleene iteration `p*`. -/
  | star : WeightedProg P B F → WeightedProg P B F
  deriving DecidableEq

namespace WeightedProg

variable {P : Type u} {B : Type v} {F : Type w}

/-- The `skip` command encoded as Boolean `1` (`main.tex:157`). -/
abbrev skip : WeightedProg P B F := .test .one

/-- The `abort` command encoded as Boolean `0` (`main.tex:157`). -/
abbrev abort : WeightedProg P B F := .test .zero

/-- Sequential composition `p ; q := p · q` (`main.tex:158`). -/
abbrev seq (p q : WeightedProg P B F) : WeightedProg P B F := .mul p q

/-- Conditional `if b then p else q := (b · p) + (¬ b · q)` (`main.tex:159`). -/
abbrev ite (b : BoolExpr B) (p q : WeightedProg P B F) : WeightedProg P B F :=
  .add (.mul (.test b) p) (.mul (.test (.neg b)) q)

/-- While loop `while b do p := (b · p)* · ¬ b` (`main.tex:160`). -/
abbrev whileLoop (b : BoolExpr B) (p : WeightedProg P B F) : WeightedProg P B F :=
  .mul (.star (.mul (.test b) p)) (.test (.neg b))

/-- Iterated sequential composition `p^n`, with `p^0 = 1` and `p^(n+1) = p^n · p`. -/
def pow (p : WeightedProg P B F) : Nat → WeightedProg P B F
  | 0 => .test .one
  | n + 1 => .mul (pow p n) p

@[simp]
theorem pow_zero (p : WeightedProg P B F) : p.pow 0 = .test .one := by rfl

@[simp]
theorem pow_succ (p : WeightedProg P B F) (n : Nat) :
    p.pow (n + 1) = .mul (p.pow n) p := by rfl

/-- Bounded iteration `γ^{+n} := 1 + γ + γ^2 + ... + γ^n` (`main.tex:571`). -/
def sumPow (p : WeightedProg P B F) : Nat → WeightedProg P B F
  | 0 => .test .one
  | n + 1 => .add (sumPow p n) (p.pow (n + 1))

@[simp]
theorem sumPow_zero (p : WeightedProg P B F) : p.sumPow 0 = .test .one := by rfl

@[simp]
theorem sumPow_succ (p : WeightedProg P B F) (n : Nat) :
    p.sumPow (n + 1) = .add (p.sumPow n) (p.pow (n + 1)) := by rfl

end WeightedProg

/-- Atomic program variables for the ski rental signature (Example 1, `main.tex:184`). -/
inductive SkiProgVar : Type where
  /-- Decrement counter `n := n - 1` (`sub1`). -/
  | sub1
  /-- Terminate loop `n := 0` (`end`). -/
  | endLoop
  deriving DecidableEq

/-- Atomic Boolean test variables for the ski rental signature (Example 1, `main.tex:184`). -/
inductive SkiBoolVar : Type where
  /-- Positive counter guard `n > 0` (`neq0`). -/
  | neq0
  deriving DecidableEq

/-- Atomic weighting variables for the ski rental signature (Example 1, `main.tex:184`). -/
inductive SkiWeightVar : Type where
  /-- Daily rental cost `⊙ 1` (`one`). -/
  | one
  /-- Purchase cost `⊙ y` (`skis`). -/
  | skis
  deriving DecidableEq

/-- Convenience abbreviation for weighted regular programs over the ski rental signature. -/
abbrev SkiProg : Type := WeightedProg SkiProgVar SkiBoolVar SkiWeightVar

/-- The test `{neq0}`. -/
abbrev skiNeq0 : BoolExpr SkiBoolVar := .var .neq0

/-- The rent-one-day branch `{neq0} · sub1 · one`. -/
abbrev skiRentStep : WeightedProg SkiProgVar SkiBoolVar SkiWeightVar :=
  .mul (.mul (.test skiNeq0) (.atom .sub1)) (.weight (.var .one))

/-- The buy-skis branch `{neq0} · sub1 · skis · end`. -/
abbrev skiBuyStep : WeightedProg SkiProgVar SkiBoolVar SkiWeightVar :=
  .mul (.mul (.mul (.test skiNeq0) (.atom .sub1)) (.weight (.var .skis))) (.atom .endLoop)

/-- The ski rental weighted regular program `({neq0} (sub1 (one + skis · end)))* {¬ neq0}`
(Example 1, `eq:ski`, `main.tex:181-183`). -/
abbrev skiProgram : WeightedProg SkiProgVar SkiBoolVar SkiWeightVar :=
  WeightedProg.whileLoop skiNeq0
    (.mul (.atom .sub1)
      (.add (.weight (.var .one)) (.mul (.weight (.var .skis)) (.atom .endLoop))))

/-- The denested form of the ski rental program (`eq:ski_star`, `main.tex:554-560`). -/
abbrev skiProgramStar : WeightedProg SkiProgVar SkiBoolVar SkiWeightVar :=
  .mul
    (.mul (.star skiRentStep)
      (.star (.mul skiBuyStep (.star skiRentStep))))
    (.test (.neg skiNeq0))

/-- The star-free bounded form of the ski rental program on horizon `n`
(`eq:ski_plus`, `main.tex:579-584`). -/
abbrev skiProgramPlus (n : Nat) : WeightedProg SkiProgVar SkiBoolVar SkiWeightVar :=
  .mul
    (.mul (skiRentStep.sumPow n) (.add (.test .one) skiBuyStep))
    (.test (.neg skiNeq0))

/-- `skiProgram` expands explicitly to the formula in equation `(1)` (`eq:ski`, `main.tex:182`). -/
theorem skiProgram_eq_explicit :
    skiProgram =
      .mul
        (.star
          (.mul (.test (.var .neq0))
            (.mul (.atom .sub1)
              (.add (.weight (.var .one))
                (.mul (.weight (.var .skis)) (.atom .endLoop))))))
        (.test (.neg (.var .neq0))) :=
  rfl

end Papers.arxiv_2303_00322
