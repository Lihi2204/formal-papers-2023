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

public import Papers.arxiv_2303_13256.TupleAlgebra

/-!
# Toyama's System and Compatibility Sharpness (`arXiv:2303.13256`, §3.3 & Example 3)

This module formalizes Example 3 (*Toyama's TRS*, `ex:toyama-trs-is-it`, `main.tex:1441–1509`)
together with the Theorem 1 formalization-note counterexample (`main.tex:1401–1411`) of Liye
Guo and Deivid Vale, *"Analyzing Innermost Runtime Complexity Through Tuple Interpretations"*
(`arXiv:2303.13256`, EPTCS 376, pp. 34–48, 2023), under standard Lean axioms.

## Main results

* `Papers.«arxiv-2303.13256».not_innermost_compatibility_without_zero_cost_nf`: compiling
  counterexample showing that without `HasZeroCostNormalForms` (or `IsConstructorTRS` with
  `HasZeroCostConstructors`), `IsCompatible` does not imply `s →_R^i t ⟹ ⟦s⟧ ≻ ⟦t⟧` or even
  innermost termination.
* `Papers.«arxiv-2303.13256».toyama_not_terminating_full`: Toyama's TRS is non-terminating
  under full rewriting `→_R`.
* `Papers.«arxiv-2303.13256».toyama_innermost_compatibility` and
  `Papers.«arxiv-2303.13256».toyama_innermost_terminating`: Toyama's TRS is innermost
  terminating via its subset-of-terms tuple interpretation `J_B(ι) = (𝒫(T(F, X)), ⊇)`.
-/

public section

namespace Papers.arxiv_2303_13256

open PaperLib

/-! ### Formalization Note Counterexample for Theorem 1 (`main.tex:1401–1411`) -/

section CompatibilityCounterexample

/-- Symbols for the counterexample TRS demonstrating why Theorem 1 (`thm:innermost-compatibility`)
requires zero-cost normal forms (or constructor-TRS discipline with zero-cost constructors):
`0 : ι`, `s : ι ⇒ ι` (zero-cost constructors), and `h : ι ⇒ ι`, `f : ι ⇒ ι`,
`g : ι ⇒ ι ⇒ ι`, `start : ι ⇒ ι` (defined symbols). -/
inductive CounterSym : Type
  /-- Constructor `0 : ι`. -/
  | zero
  /-- Constructor `s : ι ⇒ ι`. -/
  | suc
  /-- Partially defined symbol `h : ι ⇒ ι` (`h (s x) → x`, so `h 0` is a normal form). -/
  | h
  /-- Duplicating symbol `f : ι ⇒ ι` (`f x → g x x`). -/
  | f
  /-- Non-constructor pattern symbol `g : ι ⇒ ι ⇒ ι` (`g (h x) (h y) → f (h x)`). -/
  | g
  /-- Entry symbol `start : ι ⇒ ι` (`start x → f (h 0)`). -/
  | start
  deriving DecidableEq

/-- Signature for `CounterSym` over a single sort `Unit`. -/
abbrev counterSig : SyntaxSignature Unit CounterSym where
  arity
    | .zero => .base ()
    | .suc => .arrow () (.base ())
    | .h => .arrow () (.base ())
    | .f => .arrow () (.base ())
    | .g => .arrow () (.arrow () (.base ()))
    | .start => .arrow () (.base ())

/-- Rule `h (s x) → x` of `counterTRS`. -/
abbrev counterRuleH : RewriteRule counterSig (fun _ ↦ ℕ) where
  ty := .base ()
  lhs := .app (.sym CounterSym.h) (.app (.sym CounterSym.suc) (.var 0))
  rhs := .var 0
  headSym := .h
  lhs_head := rfl
  vars_rhs_subset _ hv := Or.inr (Or.inr hv)

/-- Rule `f x → g x x` of `counterTRS`. -/
abbrev counterRuleF : RewriteRule counterSig (fun _ ↦ ℕ) where
  ty := .base ()
  lhs := .app (.sym CounterSym.f) (.var 0)
  rhs := .app (.app (.sym CounterSym.g) (.var 0)) (.var 0)
  headSym := .f
  lhs_head := rfl
  vars_rhs_subset := by
    intro v hv
    rcases hv with (h | h) | h
    · cases h
    · exact Or.inr h
    · exact Or.inr h

/-- Rule `g (h x) (h y) → f (h x)` of `counterTRS`. -/
abbrev counterRuleG : RewriteRule counterSig (fun _ ↦ ℕ) where
  ty := .base ()
  lhs := .app (.app (.sym CounterSym.g) (.app (.sym CounterSym.h) (.var 0)))
    (.app (.sym CounterSym.h) (.var 1))
  rhs := .app (.sym CounterSym.f) (.app (.sym CounterSym.h) (.var 0))
  headSym := .g
  lhs_head := rfl
  vars_rhs_subset := by
    intro v hv
    rcases hv with h | (h | h)
    · cases h
    · cases h
    · exact Or.inl (Or.inr (Or.inr h))

/-- Rule `start x → f (h 0)` of `counterTRS`. -/
abbrev counterRuleStart : RewriteRule counterSig (fun _ ↦ ℕ) where
  ty := .base ()
  lhs := .app (.sym CounterSym.start) (.var 0)
  rhs := .app (.sym CounterSym.f) (.app (.sym CounterSym.h) (.sym CounterSym.zero))
  headSym := .start
  lhs_head := rfl
  vars_rhs_subset := by
    intro v hv
    rcases hv with h | (h | h) <;> cases h

/-- The 4-rule TRS `R_counter`. -/
@[expose]
def counterTRS : TRS counterSig (fun _ ↦ ℕ) :=
  {counterRuleH, counterRuleF, counterRuleG, counterRuleStart}

/-- Interpretation key `J_B(()) = (ℕ, ≥)` with minimum `0`. -/
abbrev counterKey : InterpKey.{0, 0} Unit where
  carrier _ := ℕ
  qoset _ :=
    PaperLib.TermRewriting.QuasiOrderedSetWithMin.mkOfBot
      (· ≥ ·) 0 le_refl (fun h₁ h₂ ↦ le_trans h₂ h₁) Nat.zero_le

@[simp]
private theorem counterKey_ge_iff (x y : ℕ) :
    (counterKey.qoset ()).ge x y ↔ x ≥ y :=
  Iff.rfl

/-- Compatible cost-size tuple algebra for `counterTRS` with zero-cost additive constructors. -/
abbrev counterAlgebra : CostSizeTupleAlgebra.{0, 0, 0} counterSig where
  key := counterKey
  symInterp
    | .zero => mkBaseTuple counterKey 0 (0 : ℕ)
    | .suc =>
      ⟨zeroPrefixCost₁ counterKey (fun _ ↦ 0) (fun _ ↦ le_rfl),
        ⟨fun x : ℕ ↦ (x + 1 : ℕ), fun h ↦ Nat.add_le_add_right h 1⟩⟩
    | .h =>
      ⟨zeroPrefixCost₁ counterKey (fun _ ↦ 5) (fun _ ↦ le_rfl),
        ⟨fun x : ℕ ↦ x, fun h ↦ h⟩⟩
    | .f =>
      ⟨zeroPrefixCost₁ counterKey (fun _ ↦ 2) (fun _ ↦ le_rfl),
        ⟨fun _ : ℕ ↦ (0 : ℕ), fun _ ↦ show (0 : ℕ) ≤ 0 from le_rfl⟩⟩
    | .g =>
      ⟨zeroPrefixCost₂ counterKey (fun _ _ ↦ 1) (fun _ _ ↦ le_rfl),
        ⟨fun _ : ℕ ↦ ⟨fun _ : ℕ ↦ (0 : ℕ), fun _ ↦ show (0 : ℕ) ≤ 0 from le_rfl⟩,
          fun _ _ ↦ show (0 : ℕ) ≤ 0 from le_rfl⟩⟩
    | .start =>
      ⟨zeroPrefixCost₁ counterKey (fun _ ↦ 8) (fun _ ↦ le_rfl),
        ⟨fun _ : ℕ ↦ (0 : ℕ), fun _ ↦ show (0 : ℕ) ≤ 0 from le_rfl⟩⟩

/-- `counterTRS` is compatible with `counterAlgebra` and all its constructors have zero cost. -/
theorem counterTRS_compatible_and_zeroCostConstructors :
    IsCompatible counterTRS counterAlgebra ∧
      HasZeroCostConstructors counterTRS counterAlgebra := by
  refine ⟨?_, ?_⟩
  · intro ρ hρ α
    have hz0 : (α.toFun (ι := ()) 0).cost.cost = 0 :=
      (isZeroCostTuple_base_iff (α.toFun (ι := ()) 0)).mp (α.zero_cost (ι := ()) 0)
    have hz1 : (α.toFun (ι := ()) 1).cost.cost = 0 :=
      (isZeroCostTuple_base_iff (α.toFun (ι := ()) 1)).mp (α.zero_cost (ι := ()) 1)
    rcases hρ with rfl | rfl | rfl | rfl
    · rw [tupleGt_base_iff, counterKey_ge_iff]
      refine ⟨?_, Nat.le_add_right _ 1⟩
      change 0 + (0 + (α.toFun (ι := ()) 0).cost.cost + 0) + 5 >
        (α.toFun (ι := ()) 0).cost.cost
      rw [hz0]
      decide
    · rw [tupleGt_base_iff, counterKey_ge_iff]
      refine ⟨?_, le_rfl⟩
      change 0 + (α.toFun (ι := ()) 0).cost.cost + 2 >
        (0 + (α.toFun (ι := ()) 0).cost.cost + 0) + (α.toFun (ι := ()) 0).cost.cost + 1
      rw [hz0]
      decide
    · rw [tupleGt_base_iff, counterKey_ge_iff]
      refine ⟨?_, le_rfl⟩
      change (0 + (0 + (α.toFun (ι := ()) 0).cost.cost + 5) + 0) +
          (0 + (α.toFun (ι := ()) 1).cost.cost + 5) + 1 >
        0 + (0 + (α.toFun (ι := ()) 0).cost.cost + 5) + 2
      rw [hz0, hz1]
      decide
    · rw [tupleGt_base_iff, counterKey_ge_iff]
      refine ⟨?_, le_rfl⟩
      change 0 + (α.toFun (ι := ()) 0).cost.cost + 8 > 0 + (0 + 0 + 5) + 2
      rw [hz0]
      decide
  · intro c hc
    cases c with
    | zero => rfl
    | suc => rfl
    | h =>
      exact False.elim
        (not_isConstructor_of_isDefinedSymbol (R := counterTRS) ⟨counterRuleH, Or.inl rfl, rfl⟩ hc)
    | f =>
      exact False.elim (not_isConstructor_of_isDefinedSymbol (R := counterTRS)
        ⟨counterRuleF, Or.inr (Or.inl rfl), rfl⟩ hc)
    | g =>
      exact False.elim (not_isConstructor_of_isDefinedSymbol (R := counterTRS)
        ⟨counterRuleG, Or.inr (Or.inr (Or.inl rfl)), rfl⟩ hc)
    | start =>
      exact False.elim (not_isConstructor_of_isDefinedSymbol (R := counterTRS)
        ⟨counterRuleStart, Or.inr (Or.inr (Or.inr rfl)), rfl⟩ hc)

/-- `h 0` is in `counterTRS`-normal form. -/
private theorem counterTRS_h_zero_isNormalForm :
    IsNormalForm counterTRS
      (.app (.sym CounterSym.h) (.sym CounterSym.zero) :
        Term counterSig (fun _ ↦ ℕ) (.base ())) := by
  intro τ w hw ⟨ρ, hρ, hty, γ, hwEq⟩
  rcases hρ with rfl | rfl | rfl | rfl
  · cases hw with
    | refl =>
      cases hty
      simp only [counterRuleH, Term.subst_app, Term.subst_sym] at hwEq
      injection hwEq with _ _ _ h₄
      cases h₄
    | app_left _ hw₁ =>
      cases hw₁ with
      | refl => cases hty
    | app_right _ hw₂ =>
      cases hw₂ with
      | refl =>
        cases hty
        simp only [counterRuleH, Term.subst_app] at hwEq
        cases hwEq
  · cases hw with
    | refl =>
      cases hty
      simp only [counterRuleF, Term.subst_app, Term.subst_sym] at hwEq
      cases hwEq
    | app_left _ hw₁ =>
      cases hw₁ with
      | refl => cases hty
    | app_right _ hw₂ =>
      cases hw₂ with
      | refl =>
        cases hty
        simp only [counterRuleF, Term.subst_app] at hwEq
        cases hwEq
  · cases hw with
    | refl =>
      cases hty
      simp only [counterRuleG, Term.subst_app] at hwEq
      cases hwEq
    | app_left _ hw₁ =>
      cases hw₁ with
      | refl => cases hty
    | app_right _ hw₂ =>
      cases hw₂ with
      | refl =>
        cases hty
        simp only [counterRuleG, Term.subst_app] at hwEq
        cases hwEq
  · cases hw with
    | refl =>
      cases hty
      simp only [counterRuleStart, Term.subst_app, Term.subst_sym] at hwEq
      cases hwEq
    | app_left _ hw₁ =>
      cases hw₁ with
      | refl => cases hty
    | app_right _ hw₂ =>
      cases hw₂ with
      | refl =>
        cases hty
        simp only [counterRuleStart, Term.subst_app] at hwEq
        cases hwEq

/-- Counterexample to the literal unguarded statement of Theorem 1 (`main.tex:1401–1405`):
without `HasZeroCostNormalForms` (or `IsConstructorTRS`), `counterTRS` is compatible with
`counterAlgebra` (with zero-cost constructors), yet:
1. `f (h 0) →^i g (h 0) (h 0)` satisfies `⟦f (h 0)⟧ = ⟨7, 0⟩ ⊁ ⟨11, 0⟩ = ⟦g (h 0) (h 0)⟧`,
   and
2. `g (h 0) (h 0) →^i f (h 0)` closes a 2-step innermost cycle, so `InnermostStep counterTRS`
   is **not** terminating. -/
theorem not_innermost_compatibility_without_zero_cost_nf :
    IsCompatible counterTRS counterAlgebra ∧
      HasZeroCostConstructors counterTRS counterAlgebra ∧
      (∃ (s t : Term counterSig (fun _ ↦ ℕ) (.base ())),
        InnermostStep counterTRS s t ∧
          InnermostStep counterTRS t s ∧
          ∀ α : Valuation counterAlgebra (fun _ ↦ ℕ),
            ¬ tupleGt counterAlgebra.key (interp counterAlgebra α s)
              (interp counterAlgebra α t)) ∧
      ¬ Relation.Terminating (PackedStep (InnermostStep counterTRS)) := by
  obtain ⟨hcomp, hzc⟩ := counterTRS_compatible_and_zeroCostConstructors
  let h0 : Term counterSig (fun _ ↦ ℕ) (.base ()) :=
    .app (.sym CounterSym.h) (.sym CounterSym.zero)
  let s : Term counterSig (fun _ ↦ ℕ) (.base ()) := .app (.sym CounterSym.f) h0
  let t : Term counterSig (fun _ ↦ ℕ) (.base ()) := .app (.app (.sym CounterSym.g) h0) h0
  have hnf_sym : ∀ (c : CounterSym),
      IsNormalForm counterTRS (.sym c : Term counterSig (fun _ ↦ ℕ) (counterSig.arity c)) := by
    intro c τ u hsub ⟨ρ, hρ, hty, γ, hEq⟩
    cases hsub with
    | refl =>
      rcases hρ with rfl | rfl | rfl | rfl <;> cases c <;> cases hty <;>
        (simp only [counterRuleH, counterRuleF, counterRuleG, counterRuleStart,
          Term.subst_app] at hEq;
         cases hEq)
  have hst : InnermostStep counterTRS s t := by
    let γ : Subst counterSig (fun _ ↦ ℕ) :=
      Subst.ofFiniteMap {(⟨(), 0⟩ : Σ _ : Unit, ℕ)} (Set.finite_singleton _)
        (fun {_} _ ↦ h0)
    have hγ0 : γ.toFun (ι := ()) 0 = h0 :=
      Subst.ofFiniteMap_apply_mem _ _ _ (Set.mem_singleton _)
    have hlhs : counterRuleF.lhs.subst γ = s := by
      simp [counterRuleF, hγ0, s]
    have hrhs : counterRuleF.rhs.subst γ = t := by
      simp [counterRuleF, hγ0, t]
    rw [← hlhs, ← hrhs]
    refine .root counterRuleF (Or.inr (Or.inl rfl)) γ fun u hu ↦ ?_
    rw [hlhs] at hu
    dsimp only [s] at hu
    cases hu with
    | app_left _ hu₁ =>
      cases hu₁ with
      | refl => exact hnf_sym .f
    | app_right _ hu₂ =>
      exact counterTRS_h_zero_isNormalForm.of_isSubterm hu₂
  have hts : InnermostStep counterTRS t s := by
    let γ : Subst counterSig (fun _ ↦ ℕ) :=
      Subst.ofFiniteMap {(⟨(), 0⟩ : Σ _ : Unit, ℕ), ⟨(), 1⟩}
        ((Set.finite_singleton _).insert _) (fun {_} _ ↦ .sym CounterSym.zero)
    have hγ0 : γ.toFun (ι := ()) 0 = .sym CounterSym.zero :=
      Subst.ofFiniteMap_apply_mem _ _ _ (Set.mem_insert _ _)
    have hγ1 : γ.toFun (ι := ()) 1 = .sym CounterSym.zero :=
      Subst.ofFiniteMap_apply_mem _ _ _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    have hlhs : counterRuleG.lhs.subst γ = t := by
      simp [counterRuleG, hγ0, hγ1, t, h0]
    have hrhs : counterRuleG.rhs.subst γ = s := by
      simp [counterRuleG, hγ0, s, h0]
    rw [← hlhs, ← hrhs]
    refine .root counterRuleG (Or.inr (Or.inr (Or.inl rfl))) γ fun u hu ↦ ?_
    rw [hlhs] at hu
    dsimp only [t] at hu
    cases hu with
    | app_left _ hu₁ =>
      cases hu₁ with
      | refl =>
        intro τ' w hw ⟨ρ, hρ, hty, γ', hwEq⟩
        cases hw with
        | refl =>
          rcases hρ with rfl | rfl | rfl | rfl <;> cases hty
        | app_left _ hw' =>
          cases hw' with
          | refl => exact hnf_sym .g _ (.refl _) ⟨ρ, hρ, hty, γ', hwEq⟩
        | app_right _ hw' =>
          exact counterTRS_h_zero_isNormalForm.of_isSubterm hw' _ (.refl _) ⟨ρ, hρ, hty, γ', hwEq⟩
      | app_left _ hu₁₁ =>
        cases hu₁₁ with
        | refl => exact hnf_sym .g
      | app_right _ hu₁₂ =>
        exact counterTRS_h_zero_isNormalForm.of_isSubterm hu₁₂
    | app_right _ hu₂ =>
      exact counterTRS_h_zero_isNormalForm.of_isSubterm hu₂
  refine ⟨hcomp, hzc, ⟨s, t, hst, hts, fun α hgt ↦ ?_⟩, fun hterm ↦ ?_⟩
  · rw [tupleGt_base_iff] at hgt
    have hlt := hgt.1
    change 0 + (0 + 0 + 5) + 2 > (0 + (0 + 0 + 5) + 0) + (0 + 0 + 5) + 1 at hlt
    omega
  · have hcyc : Relation.TransGen (PackedStep (InnermostStep counterTRS))
        ⟨.base (), s⟩ ⟨.base (), s⟩ :=
      Relation.TransGen.tail (.single (.mk hst)) (.mk hts)
    exact hterm.to_acyclic.irrefl ⟨.base (), s⟩ hcyc

end CompatibilityCounterexample

/-! ### Example 3: Toyama's TRS (`ex:toyama-trs-is-it`, `main.tex:1441–1503`) -/

section ToyamaExample

/-- Function symbols of Toyama's TRS (`main.tex:1442–1444`):
`0, 1 : ι`, `g : ι ⇒ ι ⇒ ι`, and `f : ι ⇒ ι ⇒ ι ⇒ ι`. -/
inductive ToyamaSym : Type
  /-- Constant `0 : ι`. -/
  | zero
  /-- Constant `1 : ι`. -/
  | one
  /-- Nondeterministic projection `g : ι ⇒ ι ⇒ ι`. -/
  | g
  /-- Ternary operator `f : ι ⇒ ι ⇒ ι ⇒ ι`. -/
  | f
  deriving DecidableEq

/-- Syntax signature for Toyama's TRS over a single sort `Unit`. -/
abbrev toyamaSig : SyntaxSignature Unit ToyamaSym where
  arity
    | .zero => .base ()
    | .one => .base ()
    | .g => .arrow () (.arrow () (.base ()))
    | .f => .arrow () (.arrow () (.arrow () (.base ())))

/-- Rule 1 of Toyama's TRS: `g x y → x`. -/
abbrev toyamaRuleG1 : RewriteRule toyamaSig (fun _ ↦ ℕ) where
  ty := .base ()
  lhs := .app (.app (.sym ToyamaSym.g) (.var 0)) (.var 1)
  rhs := .var 0
  headSym := .g
  lhs_head := rfl
  vars_rhs_subset _ hv := Or.inl (Or.inr hv)

/-- Rule 2 of Toyama's TRS: `g x y → y`. -/
abbrev toyamaRuleG2 : RewriteRule toyamaSig (fun _ ↦ ℕ) where
  ty := .base ()
  lhs := .app (.app (.sym ToyamaSym.g) (.var 0)) (.var 1)
  rhs := .var 1
  headSym := .g
  lhs_head := rfl
  vars_rhs_subset _ hv := Or.inr hv

/-- Rule 3 of Toyama's TRS: `f 0 1 z → f z z z`. -/
abbrev toyamaRuleF : RewriteRule toyamaSig (fun _ ↦ ℕ) where
  ty := .base ()
  lhs := .app (.app (.app (.sym ToyamaSym.f) (.sym ToyamaSym.zero)) (.sym ToyamaSym.one)) (.var 2)
  rhs := .app (.app (.app (.sym ToyamaSym.f) (.var 2)) (.var 2)) (.var 2)
  headSym := .f
  lhs_head := rfl
  vars_rhs_subset := by
    intro v hv
    rcases hv with ((h | h) | h) | h
    · cases h
    · exact Or.inr h
    · exact Or.inr h
    · exact Or.inr h

/-- Toyama's TRS `R = {g x y → x, g x y → y, f 0 1 z → f z z z}` (`main.tex:1449–1454`). -/
@[expose]
def toyamaTRS : TRS toyamaSig (fun _ ↦ ℕ) :=
  {toyamaRuleG1, toyamaRuleG2, toyamaRuleF}

/-- Example 3 (`ex:toyama-trs-is-it`, `main.tex:1457–1470`): Toyama's TRS is **not** terminating
under full rewriting `→_R`, witnessed by the cycle
`f 0 1 (g 0 1) →_R f (g 0 1) (g 0 1) (g 0 1) →_R^+ f 0 1 (g 0 1)`. -/
theorem toyama_not_terminating_full :
    ¬ Relation.Terminating (PackedStep (FullStep toyamaTRS)) := by
  intro hterm
  let g01 : Term toyamaSig (fun _ ↦ ℕ) (.base ()) :=
    .app (.app (.sym ToyamaSym.g) (.sym ToyamaSym.zero)) (.sym ToyamaSym.one)
  let t₀ : Term toyamaSig (fun _ ↦ ℕ) (.base ()) :=
    .app (.app (.app (.sym ToyamaSym.f) (.sym ToyamaSym.zero)) (.sym ToyamaSym.one)) g01
  let γF : Subst toyamaSig (fun _ ↦ ℕ) :=
    Subst.ofFiniteMap {(⟨(), 2⟩ : Σ _ : Unit, ℕ)} (Set.finite_singleton _) (fun {_} _ ↦ g01)
  have hγF : γF.toFun (ι := ()) 2 = g01 :=
    Subst.ofFiniteMap_apply_mem _ _ _ (Set.mem_singleton _)
  let γG : Subst toyamaSig (fun _ ↦ ℕ) :=
    Subst.ofFiniteMap {(⟨(), 0⟩ : Σ _ : Unit, ℕ), ⟨(), 1⟩}
      ((Set.finite_singleton _).insert _)
      (fun {_} n ↦ if n = 0 then .sym ToyamaSym.zero else .sym ToyamaSym.one)
  have hγG0 : γG.toFun (ι := ()) 0 = .sym ToyamaSym.zero := by
    rw [Subst.ofFiniteMap_apply_mem _ _ _ (Set.mem_insert _ _)]
    rfl
  have hγG1 : γG.toFun (ι := ()) 1 = .sym ToyamaSym.one := by
    rw [Subst.ofFiniteMap_apply_mem _ _ _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))]
    rfl
  have hstep1 : FullStep toyamaTRS t₀ (.app (.app (.app (.sym ToyamaSym.f) g01) g01) g01) := by
    have hlhs : toyamaRuleF.lhs.subst γF = t₀ := by simp [toyamaRuleF, hγF, t₀]
    have hrhs : toyamaRuleF.rhs.subst γF =
        .app (.app (.app (.sym ToyamaSym.f) g01) g01) g01 := by
      simp [toyamaRuleF, hγF]
    rw [← hlhs, ← hrhs]
    exact .root toyamaRuleF (Or.inr (Or.inr rfl)) γF
  have hg1 : FullStep toyamaTRS g01 (.sym ToyamaSym.zero) := by
    have hlhs : toyamaRuleG1.lhs.subst γG = g01 := by
      simp [toyamaRuleG1, hγG0, hγG1, g01]
    have hrhs : toyamaRuleG1.rhs.subst γG = .sym ToyamaSym.zero := by
      simp [toyamaRuleG1, hγG0]
    rw [← hlhs, ← hrhs]
    exact .root toyamaRuleG1 (Or.inl rfl) γG
  have hg2 : FullStep toyamaTRS g01 (.sym ToyamaSym.one) := by
    have hlhs : toyamaRuleG2.lhs.subst γG = g01 := by
      simp [toyamaRuleG2, hγG0, hγG1, g01]
    have hrhs : toyamaRuleG2.rhs.subst γG = .sym ToyamaSym.one := by
      simp [toyamaRuleG2, hγG1]
    rw [← hlhs, ← hrhs]
    exact .root toyamaRuleG2 (Or.inr (Or.inl rfl)) γG
  have hstep2 : FullStep toyamaTRS
      (.app (.app (.app (.sym ToyamaSym.f) g01) g01) g01)
      (.app (.app (.app (.sym ToyamaSym.f) (.sym ToyamaSym.zero)) g01) g01) :=
    .app_left g01 (.app_left g01 (.app_right (.sym ToyamaSym.f) hg1))
  have hstep3 : FullStep toyamaTRS
      (.app (.app (.app (.sym ToyamaSym.f) (.sym ToyamaSym.zero)) g01) g01) t₀ :=
    .app_left g01 (.app_right (.app (.sym ToyamaSym.f) (.sym ToyamaSym.zero)) hg2)
  have hcyc : Relation.TransGen (PackedStep (FullStep toyamaTRS)) ⟨.base (), t₀⟩ ⟨.base (), t₀⟩ :=
    .tail (.tail (.single (.mk hstep1)) (.mk hstep2)) (.mk hstep3)
  exact hterm.to_acyclic.irrefl ⟨.base (), t₀⟩ hcyc

/-- Subset-of-terms interpretation key `J_B(ι) = (𝒫(T(F, X)), ⊇)` with minimum `∅`
(`main.tex:1474–1477`). -/
abbrev toyamaKey : InterpKey.{0, 0} Unit where
  carrier _ := Set (Term toyamaSig (fun _ ↦ ℕ) (.base ()))
  qoset _ :=
    PaperLib.TermRewriting.QuasiOrderedSetWithMin.mkOfBot
      (fun x y ↦ y ⊆ x) ∅ (fun _ ↦ Set.Subset.rfl)
      (fun h₁ h₂ ↦ Set.Subset.trans h₂ h₁) (fun _ ↦ Set.empty_subset _)

@[simp]
private theorem toyamaKey_ge_iff
    (x y : Set (Term toyamaSig (fun _ ↦ ℕ) (.base ()))) :
    (toyamaKey.qoset ()).ge x y ↔ y ⊆ x :=
  Iff.rfl

/-- Helper function `H(x, y) = if 0 ∈ x ∧ 1 ∈ y then 1 else 0` (`main.tex:1487–1489`). -/
@[expose]
noncomputable def toyamaH
    (x y : Set (Term toyamaSig (fun _ ↦ ℕ) (.base ()))) : ℕ := by
  classical
  exact if (Term.sym ToyamaSym.zero : Term toyamaSig (fun _ ↦ ℕ) (.base ())) ∈ x ∧
      (Term.sym ToyamaSym.one : Term toyamaSig (fun _ ↦ ℕ) (.base ())) ∈ y
    then 1 else 0

/-- `toyamaH` is weakly monotonic with respect to `⊇`. -/
theorem toyamaH_mono
    {x₁ x₂ y₁ y₂ : Set (Term toyamaSig (fun _ ↦ ℕ) (.base ()))}
    (hx : x₂ ⊆ x₁) (hy : y₂ ⊆ y₁) :
    toyamaH x₁ y₁ ≥ toyamaH x₂ y₂ := by
  classical
  dsimp [toyamaH]
  split_ifs with h₁ h₂ h₂
  · exact le_rfl
  · exact Nat.zero_le 1
  · exact False.elim (h₁ ⟨hx h₂.1, hy h₂.2⟩)
  · exact le_rfl

/-- Tuple algebra `(⦇·⦈, J)` for Toyama's TRS (`main.tex:1479–1485`). -/
noncomputable abbrev toyamaAlgebra : CostSizeTupleAlgebra.{0, 0, 0} toyamaSig where
  key := toyamaKey
  symInterp
    | .zero =>
      mkBaseTuple toyamaKey 0
        ({Term.sym ToyamaSym.zero} : Set (Term toyamaSig (fun _ ↦ ℕ) (.base ())))
    | .one =>
      mkBaseTuple toyamaKey 0
        ({Term.sym ToyamaSym.one} : Set (Term toyamaSig (fun _ ↦ ℕ) (.base ())))
    | .g =>
      ⟨zeroPrefixCost₂ toyamaKey (fun _ _ ↦ 1) (fun _ _ ↦ le_rfl),
        ⟨fun x : Set (Term toyamaSig (fun _ ↦ ℕ) (.base ())) ↦
            ⟨fun y : Set (Term toyamaSig (fun _ ↦ ℕ) (.base ())) ↦ Set.union x y,
              fun hy ↦ Set.union_subset_union_right x hy⟩,
          fun hx y ↦ Set.union_subset_union_left y hx⟩⟩
    | .f =>
      ⟨zeroPrefixCost₃ toyamaKey (fun x y _ ↦ toyamaH x y) (fun hx hy _ ↦ toyamaH_mono hx hy),
        ⟨fun _ ↦ ⟨fun _ ↦ ⟨fun _ ↦ (∅ : Set (Term toyamaSig (fun _ ↦ ℕ) (.base ()))),
              fun _ ↦ Set.Subset.rfl⟩,
            fun _ _ ↦ Set.Subset.rfl⟩,
          fun _ _ _ ↦ Set.Subset.rfl⟩⟩

/-- Canonical variable valuation `α₀(v) = ⟨0, {v}⟩` for Toyama's TRS. -/
@[expose]
noncomputable def toyamaValuation : Valuation toyamaAlgebra (fun _ ↦ ℕ) :=
  Valuation.ofSizes toyamaAlgebra fun {ι} v ↦
    match ι with
    | () => ({Term.var (sig := toyamaSig) (ι := ()) v} :
        Set (Term toyamaSig (fun _ ↦ ℕ) (.base ())))

/-- Size interpretation `⟦u⟧_{α₀}^s ⊆ T(F, X)` of a base-sort Toyama term `u`. -/
noncomputable abbrev toyamaSizeSet
    (u : Term toyamaSig (fun _ ↦ ℕ) (.base ())) :
    Set (Term toyamaSig (fun _ ↦ ℕ) (.base ())) :=
  (interp toyamaAlgebra toyamaValuation u).size

private theorem toyama_arityLen_le_three {σ : SimpleType Unit}
    (t : Term toyamaSig (fun _ ↦ ℕ) σ) :
    σ.arityLen ≤ 3 := by
  induction t with
  | sym c => cases c <;> decide
  | var _ => simp
  | @app _ τ _ _ ihu =>
    have h' : τ.arityLen + 1 ≤ 3 := ihu
    omega

private theorem toyama_term_arity3 {σ : SimpleType Unit}
    (s : Term toyamaSig (fun _ ↦ ℕ) σ)
    (h : σ = .arrow () (.arrow () (.arrow () (.base ())))) :
    h ▸ s = .sym ToyamaSym.f := by
  cases s with
  | sym c => cases c <;> cases h; rfl
  | var _ => cases h
  | app u _ =>
    exfalso
    have h4 := toyama_arityLen_le_three u
    rw [h] at h4
    change 4 ≤ 3 at h4
    omega

private theorem toyama_term_arity2 {σ : SimpleType Unit}
    (s : Term toyamaSig (fun _ ↦ ℕ) σ)
    (h : σ = .arrow () (.arrow () (.base ()))) :
    h ▸ s = .sym ToyamaSym.g ∨
      ∃ w₁ : Term toyamaSig (fun _ ↦ ℕ) (.base ()),
        h ▸ s = .app (.sym ToyamaSym.f) w₁ := by
  cases s with
  | sym c =>
    cases c <;> cases h
    exact Or.inl rfl
  | var _ => cases h
  | @app ι _ u w₁ =>
    cases ι
    cases h
    have hu : u = .sym ToyamaSym.f := toyama_term_arity3 u rfl
    subst hu
    exact Or.inr ⟨w₁, rfl⟩

private theorem toyama_term_arity1 {σ : SimpleType Unit}
    (s : Term toyamaSig (fun _ ↦ ℕ) σ)
    (h : σ = .arrow () (.base ())) :
    (∃ w₁ : Term toyamaSig (fun _ ↦ ℕ) (.base ()),
      h ▸ s = .app (.sym ToyamaSym.g) w₁) ∨
      (∃ w₁ w₂ : Term toyamaSig (fun _ ↦ ℕ) (.base ()),
        h ▸ s = .app (.app (.sym ToyamaSym.f) w₁) w₂) := by
  cases s with
  | sym c => cases c <;> cases h
  | var _ => cases h
  | @app ι _ u w₂ =>
    cases ι
    cases h
    rcases toyama_term_arity2 u rfl with rfl | ⟨w₁, rfl⟩
    · exact Or.inl ⟨w₂, rfl⟩
    · exact Or.inr ⟨w₁, w₂, rfl⟩

private theorem toyama_term_base_cases {σ : SimpleType Unit}
    (s : Term toyamaSig (fun _ ↦ ℕ) σ) (h : σ = .base ()) :
    h ▸ s = .sym ToyamaSym.zero ∨
      h ▸ s = .sym ToyamaSym.one ∨
      (∃ v : ℕ, h ▸ s = .var v) ∨
      (∃ w₁ w₂ : Term toyamaSig (fun _ ↦ ℕ) (.base ()),
        h ▸ s = .app (.app (.sym ToyamaSym.g) w₁) w₂) ∨
      (∃ w₁ w₂ w₃ : Term toyamaSig (fun _ ↦ ℕ) (.base ()),
        h ▸ s = .app (.app (.app (.sym ToyamaSym.f) w₁) w₂) w₃) := by
  cases s with
  | sym c =>
    cases c <;> cases h
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  | @var ι v =>
    cases ι
    cases h
    exact Or.inr (Or.inr (Or.inl ⟨v, rfl⟩))
  | @app ι _ u w₃ =>
    cases ι
    cases h
    rcases toyama_term_arity1 u rfl with ⟨w₂, rfl⟩ | ⟨w₁, w₂, rfl⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨w₂, w₃, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨w₁, w₂, w₃, rfl⟩)))

/-- Every normal-form term `u` of base sort in Toyama's TRS has zero cost under `toyamaValuation`,
and `0 ∈ ⟦u⟧^s` (resp. `1 ∈ ⟦u⟧^s`) holds only when `u = 0` (resp. `u = 1`), so `⟦u⟧^s` can
never contain both `0` and `1` (`main.tex:1491, 1501–1502`). -/
theorem toyama_normalForm_zeroCost_and_singleton_bound
    (u : Term toyamaSig (fun _ ↦ ℕ) (.base ())) (hu : IsNormalForm toyamaTRS u) :
    IsZeroCostTuple toyamaAlgebra.key (interp toyamaAlgebra toyamaValuation u) ∧
      (Term.sym ToyamaSym.zero ∈ toyamaSizeSet u → u = Term.sym ToyamaSym.zero) ∧
      (Term.sym ToyamaSym.one ∈ toyamaSizeSet u → u = Term.sym ToyamaSym.one) := by
  have hrec : ∀ n : ℕ, ∀ w : Term toyamaSig (fun _ ↦ ℕ) (.base ()),
      w.size ≤ n → IsNormalForm toyamaTRS w →
      IsZeroCostTuple toyamaAlgebra.key (interp toyamaAlgebra toyamaValuation w) ∧
        (Term.sym ToyamaSym.zero ∈ toyamaSizeSet w → w = Term.sym ToyamaSym.zero) ∧
        (Term.sym ToyamaSym.one ∈ toyamaSizeSet w → w = Term.sym ToyamaSym.one) := by
    intro n
    induction n with
    | zero =>
      intro w hsz
      exact absurd w.one_le_size (by omega)
    | succ m ih =>
      intro w hsz hwnf
      rcases toyama_term_base_cases w rfl with
        rfl | rfl | ⟨v, rfl⟩ | ⟨w₂, w₃, rfl⟩ | ⟨w₁, w₂, w₃, rfl⟩
      · refine ⟨rfl, fun _ ↦ rfl, fun h1 ↦ ?_⟩
        cases h1
      · refine ⟨rfl, fun h0 ↦ ?_, fun _ ↦ rfl⟩
        cases h0
      · refine ⟨rfl, fun h0 ↦ ?_, fun h1 ↦ ?_⟩
        · cases h0
        · cases h1
      · exfalso
        let γ : Subst toyamaSig (fun _ ↦ ℕ) :=
          Subst.ofFiniteMap {(⟨(), 0⟩ : Σ _ : Unit, ℕ), ⟨(), 1⟩}
            ((Set.finite_singleton _).insert _)
            (fun {_} k ↦ if k = 0 then w₂ else w₃)
        have hγ0 : γ.toFun (ι := ()) 0 = w₂ := by
          rw [Subst.ofFiniteMap_apply_mem _ _ _ (Set.mem_insert _ _)]
          rfl
        have hγ1 : γ.toFun (ι := ()) 1 = w₃ := by
          rw [Subst.ofFiniteMap_apply_mem _ _ _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))]
          rfl
        refine hwnf _ (.refl _) ⟨toyamaRuleG1, Or.inl rfl, rfl, γ, ?_⟩
        simp [toyamaRuleG1, hγ0, hγ1]
      · have hw₁_nf : IsNormalForm toyamaTRS w₁ :=
          hwnf.of_isSubterm
            (.app_left w₃ (.app_left w₂ (.app_right (.sym ToyamaSym.f) (.refl w₁))))
        have hw₂_nf : IsNormalForm toyamaTRS w₂ :=
          hwnf.of_isSubterm
            (.app_left w₃ (.app_right (.app (.sym ToyamaSym.f) w₁) (.refl w₂)))
        have hw₃_nf : IsNormalForm toyamaTRS w₃ :=
          hwnf.of_isSubterm
            (.app_right (.app (.app (.sym ToyamaSym.f) w₁) w₂) (.refl w₃))
        simp only [Term.size_app, Term.size_sym] at hsz
        have hsz₁ : w₁.size ≤ m := by
          have := w₂.one_le_size
          have := w₃.one_le_size
          omega
        have hsz₂ : w₂.size ≤ m := by
          have := w₁.one_le_size
          have := w₃.one_le_size
          omega
        have hsz₃ : w₃.size ≤ m := by
          have := w₁.one_le_size
          have := w₂.one_le_size
          omega
        obtain ⟨hzc₁, h0₁, _⟩ := ih w₁ hsz₁ hw₁_nf
        obtain ⟨hzc₂, _, h1₂⟩ := ih w₂ hsz₂ hw₂_nf
        obtain ⟨hzc₃, _, _⟩ := ih w₃ hsz₃ hw₃_nf
        have hH0 : toyamaH (interp toyamaAlgebra toyamaValuation w₁).size
            (interp toyamaAlgebra toyamaValuation w₂).size = 0 := by
          classical
          dsimp [toyamaH]
          split_ifs with hboth
          · exfalso
            have hw₁_eq := h0₁ hboth.1
            have hw₂_eq := h1₂ hboth.2
            subst hw₁_eq
            subst hw₂_eq
            let γ : Subst toyamaSig (fun _ ↦ ℕ) :=
              Subst.ofFiniteMap {(⟨(), 2⟩ : Σ _ : Unit, ℕ)}
                (Set.finite_singleton _) (fun {_} _ ↦ w₃)
            have hγ2 : γ.toFun (ι := ()) 2 = w₃ :=
              Subst.ofFiniteMap_apply_mem _ _ _ (Set.mem_singleton _)
            refine hwnf _ (.refl _) ⟨toyamaRuleF, Or.inr (Or.inr rfl), rfl, γ, ?_⟩
            simp [toyamaRuleF, hγ2]
          · rfl
        refine ⟨?_, fun h0 ↦ ?_, fun h1 ↦ ?_⟩
        · rw [isZeroCostTuple_base_iff]
          have hc₁ := (isZeroCostTuple_base_iff _).mp hzc₁
          have hc₂ := (isZeroCostTuple_base_iff _).mp hzc₂
          have hc₃ := (isZeroCostTuple_base_iff _).mp hzc₃
          change ((0 + (interp toyamaAlgebra toyamaValuation w₁).cost.cost + 0) +
              (interp toyamaAlgebra toyamaValuation w₂).cost.cost + 0) +
              (interp toyamaAlgebra toyamaValuation w₃).cost.cost +
              toyamaH (interp toyamaAlgebra toyamaValuation w₁).size
                (interp toyamaAlgebra toyamaValuation w₂).size = 0
          rw [hc₁, hc₂, hc₃, hH0]
        · cases h0
        · cases h1
  exact hrec u.size u le_rfl hu

/-- Example 3 (`ex:toyama-trs-is-it`, `main.tex:1492–1503`): every innermost rewrite step
`s →_R^i t` of Toyama's TRS strictly decreases `⟦·⟧_{α₀}^J` (`⟦s⟧ ≻ ⟦t⟧`). -/
theorem toyama_innermost_compatibility {σ : SimpleType Unit}
    {s t : Term toyamaSig (fun _ ↦ ℕ) σ} (hstep : InnermostStep toyamaTRS s t) :
    tupleGt toyamaAlgebra.key
      (interp toyamaAlgebra toyamaValuation s)
      (interp toyamaAlgebra toyamaValuation t) := by
  induction hstep with
  | root ρ hρ γ hnf =>
    rcases hρ with rfl | rfl | rfl
    · simp only [toyamaRuleG1, Term.subst_app, Term.subst_sym, Term.subst_var] at hnf
      have hnf0 : IsNormalForm toyamaTRS (γ.toFun (ι := ()) 0) :=
        hnf (γ.toFun (ι := ()) 0)
          (.app_left (γ.toFun (ι := ()) 1)
            (.app_right (.sym ToyamaSym.g) (.refl (γ.toFun (ι := ()) 0))))
      have hnf1 : IsNormalForm toyamaTRS (γ.toFun (ι := ()) 1) :=
        hnf (γ.toFun (ι := ()) 1)
          (.app_right (.app (.sym ToyamaSym.g) (γ.toFun (ι := ()) 0))
            (.refl (γ.toFun (ι := ()) 1)))
      have hc0 := (isZeroCostTuple_base_iff _).mp
        (toyama_normalForm_zeroCost_and_singleton_bound (γ.toFun (ι := ()) 0) hnf0).1
      have hc1 := (isZeroCostTuple_base_iff _).mp
        (toyama_normalForm_zeroCost_and_singleton_bound (γ.toFun (ι := ()) 1) hnf1).1
      rw [tupleGt_base_iff, toyamaKey_ge_iff]
      simp only [toyamaRuleG1, Term.subst_app, Term.subst_sym, Term.subst_var]
      refine ⟨?_, Set.subset_union_left⟩
      change (0 + (interp toyamaAlgebra toyamaValuation (γ.toFun (ι := ()) 0)).cost.cost + 0) +
          (interp toyamaAlgebra toyamaValuation (γ.toFun (ι := ()) 1)).cost.cost + 1 >
        (interp toyamaAlgebra toyamaValuation (γ.toFun (ι := ()) 0)).cost.cost
      rw [hc0, hc1]
      decide
    · simp only [toyamaRuleG2, Term.subst_app, Term.subst_sym, Term.subst_var] at hnf
      have hnf0 : IsNormalForm toyamaTRS (γ.toFun (ι := ()) 0) :=
        hnf (γ.toFun (ι := ()) 0)
          (.app_left (γ.toFun (ι := ()) 1)
            (.app_right (.sym ToyamaSym.g) (.refl (γ.toFun (ι := ()) 0))))
      have hnf1 : IsNormalForm toyamaTRS (γ.toFun (ι := ()) 1) :=
        hnf (γ.toFun (ι := ()) 1)
          (.app_right (.app (.sym ToyamaSym.g) (γ.toFun (ι := ()) 0))
            (.refl (γ.toFun (ι := ()) 1)))
      have hc0 := (isZeroCostTuple_base_iff _).mp
        (toyama_normalForm_zeroCost_and_singleton_bound (γ.toFun (ι := ()) 0) hnf0).1
      have hc1 := (isZeroCostTuple_base_iff _).mp
        (toyama_normalForm_zeroCost_and_singleton_bound (γ.toFun (ι := ()) 1) hnf1).1
      rw [tupleGt_base_iff, toyamaKey_ge_iff]
      simp only [toyamaRuleG2, Term.subst_app, Term.subst_sym, Term.subst_var]
      refine ⟨?_, Set.subset_union_right⟩
      change (0 + (interp toyamaAlgebra toyamaValuation (γ.toFun (ι := ()) 0)).cost.cost + 0) +
          (interp toyamaAlgebra toyamaValuation (γ.toFun (ι := ()) 1)).cost.cost + 1 >
        (interp toyamaAlgebra toyamaValuation (γ.toFun (ι := ()) 1)).cost.cost
      rw [hc0, hc1]
      decide
    · simp only [toyamaRuleF, Term.subst_app, Term.subst_sym, Term.subst_var] at hnf
      have hnf2 : IsNormalForm toyamaTRS (γ.toFun (ι := ()) 2) :=
        hnf (γ.toFun (ι := ()) 2)
          (.app_right (.app (.app (.sym ToyamaSym.f) (.sym ToyamaSym.zero)) (.sym ToyamaSym.one))
            (.refl (γ.toFun (ι := ()) 2)))
      obtain ⟨hzc2, h02, h12⟩ :=
        toyama_normalForm_zeroCost_and_singleton_bound (γ.toFun (ι := ()) 2) hnf2
      have hc2 := (isZeroCostTuple_base_iff _).mp hzc2
      have hHz : toyamaH (interp toyamaAlgebra toyamaValuation (γ.toFun (ι := ()) 2)).size
          (interp toyamaAlgebra toyamaValuation (γ.toFun (ι := ()) 2)).size = 0 := by
        classical
        dsimp [toyamaH]
        split_ifs with hboth
        · have heq0 := h02 hboth.1
          have heq1 := h12 hboth.2
          rw [heq0] at heq1
          cases heq1
        · rfl
      have hH01 : toyamaH {Term.sym ToyamaSym.zero} {Term.sym ToyamaSym.one} = 1 := by
        classical
        simp [toyamaH]
      rw [tupleGt_base_iff, toyamaKey_ge_iff]
      simp only [toyamaRuleF, Term.subst_app, Term.subst_sym, Term.subst_var]
      refine ⟨?_, Set.Subset.rfl⟩
      change ((0 + 0 + 0) + 0 + 0) +
          (interp toyamaAlgebra toyamaValuation (γ.toFun (ι := ()) 2)).cost.cost +
          toyamaH {Term.sym ToyamaSym.zero} {Term.sym ToyamaSym.one} >
        ((0 + (interp toyamaAlgebra toyamaValuation (γ.toFun (ι := ()) 2)).cost.cost + 0) +
          (interp toyamaAlgebra toyamaValuation (γ.toFun (ι := ()) 2)).cost.cost + 0) +
          (interp toyamaAlgebra toyamaValuation (γ.toFun (ι := ()) 2)).cost.cost +
          toyamaH (interp toyamaAlgebra toyamaValuation (γ.toFun (ι := ()) 2)).size
            (interp toyamaAlgebra toyamaValuation (γ.toFun (ι := ()) 2)).size
      rw [hc2, hH01, hHz]
      decide
  | app_left v _ ih =>
    exact (semApp_isStronglyMonotonic₂ toyamaAlgebra.key _ _).1 ih
      ((typeInterpExtendedWellFoundedSet toyamaAlgebra.key _).ge_refl _)
  | app_right u _ ih =>
    exact (semApp_isStronglyMonotonic₂ toyamaAlgebra.key _ _).2.1
      ((typeInterpExtendedWellFoundedSet toyamaAlgebra.key _).ge_refl _) ih

/-- Example 3 (`ex:toyama-trs-is-it`, `main.tex:1471–1503`): Toyama's TRS is innermost
terminating (`Relation.Terminating (PackedStep (InnermostStep toyamaTRS))`). -/
theorem toyama_innermost_terminating :
    Relation.Terminating (PackedStep (InnermostStep toyamaTRS)) :=
  terminating_packedStep_of_tupleGt (interp toyamaAlgebra toyamaValuation)
    toyama_innermost_compatibility

end ToyamaExample

end Papers.arxiv_2303_13256
