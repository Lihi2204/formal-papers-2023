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

/-!
# Exponential Counterexample Without Zero-Cost Constructors (`arXiv:2303.13256`, §4.2)

This module proves the Lemma 8 formalization-note counterexample
(`Papers.«arxiv-2303.13256».not_irc_poly_without_zero_cost_constructors`, `main.tex:1697–1717`)
under standard Lean axioms: without `HasZeroCostConstructors`, a finite 3-rule constructor TRS
compatible with an `ℕ`-tuple interpretation in which every symbol has constant/additive cost and
zero size (`0` is both logarithmically and additively bounded) can still have exponential
innermost runtime complexity `irc_R(n) ≥ 3 · 2^{n - 2} - 2`, refuting `𝒪(log n)`, `𝒪(n)`, and
`𝒪(n^k)` for every `k ∈ ℕ`.
-/

public section

namespace Papers.arxiv_2303_13256

open PaperLib

section ExpCounterexample

/-- Symbols of `expCounterTRS`: constructors `0 : ι`, `s : ι ⇒ ι`, and defined symbols
`add0 : ι ⇒ ι ⇒ ι`, `exp : ι ⇒ ι`. -/
inductive ExpCounterSym : Type
  /-- Constructor `0 : ι`. -/
  | zero
  /-- Constructor `s : ι ⇒ ι`. -/
  | suc
  /-- Binary constant-zero step `add0 x y → 0`. -/
  | add0
  /-- Doubling recursion `exp 0 → 0`, `exp (s x) → add0 (exp x) (exp x)`. -/
  | exp
  deriving DecidableEq

instance instFintypeExpCounterSym : Fintype ExpCounterSym where
  elems := {.zero, .suc, .add0, .exp}
  complete x := by cases x <;> simp

/-- Syntax signature for `ExpCounterSym` over sort `Unit`. -/
abbrev expCounterSig : SyntaxSignature Unit ExpCounterSym where
  arity
    | .zero => .base ()
    | .suc => .arrow () (.base ())
    | .add0 => .arrow () (.arrow () (.base ()))
    | .exp => .arrow () (.base ())

/-- Rule `add0 x y → 0` of `expCounterTRS`. -/
abbrev expCounterRuleAdd0 : RewriteRule expCounterSig (fun _ ↦ ℕ) where
  ty := .base ()
  lhs := .app (.app (.sym ExpCounterSym.add0) (.var 0)) (.var 1)
  rhs := .sym ExpCounterSym.zero
  headSym := .add0
  lhs_head := rfl
  vars_rhs_subset _ hv := False.elim hv

/-- Rule `exp 0 → 0` of `expCounterTRS`. -/
abbrev expCounterRuleExpZero : RewriteRule expCounterSig (fun _ ↦ ℕ) where
  ty := .base ()
  lhs := .app (.sym ExpCounterSym.exp) (.sym ExpCounterSym.zero)
  rhs := .sym ExpCounterSym.zero
  headSym := .exp
  lhs_head := rfl
  vars_rhs_subset _ hv := False.elim hv

/-- Rule `exp (s x) → add0 (exp x) (exp x)` of `expCounterTRS`. -/
abbrev expCounterRuleExpSuc : RewriteRule expCounterSig (fun _ ↦ ℕ) where
  ty := .base ()
  lhs := .app (.sym ExpCounterSym.exp) (.app (.sym ExpCounterSym.suc) (.var 0))
  rhs := .app (.app (.sym ExpCounterSym.add0) (.app (.sym ExpCounterSym.exp) (.var 0)))
    (.app (.sym ExpCounterSym.exp) (.var 0))
  headSym := .exp
  lhs_head := rfl
  vars_rhs_subset := by
    intro v hv
    rcases hv with (h | (h | h)) | (h | h)
    · cases h
    · cases h
    · exact Or.inr (Or.inr h)
    · cases h
    · exact Or.inr (Or.inr h)

/-- The 3-rule constructor TRS
`R_exp = {add0 x y → 0, exp 0 → 0, exp (s x) → add0 (exp x) (exp x)}`. -/
@[expose]
def expCounterTRS : TRS expCounterSig (fun _ ↦ ℕ) :=
  {expCounterRuleAdd0, expCounterRuleExpZero, expCounterRuleExpSuc}

/-- Symbol interpretations for `expCounterTRS` over `natTupleKey (fun _ ↦ 1)`:
every symbol has constant size `0` (both additive and logarithmically bounded) and constant
cost (`0` for `0`, `3` for constructor `s`, `1` for `add0`, `1` for `exp` — all additively
bounded). -/
@[expose]
def expCounterSymInterp :
    ∀ f : ExpCounterSym,
      TypeInterp (natTupleKey (fun _ : Unit ↦ 1) (fun _ ↦ le_rfl)) (expCounterSig.arity f)
  | .zero =>
    mkBaseTuple (natTupleKey (fun _ : Unit ↦ 1) (fun _ ↦ le_rfl)) 0 (fun _ : Fin 1 ↦ 0)
  | .suc =>
    ⟨zeroPrefixCost₁ (natTupleKey (fun _ : Unit ↦ 1) (fun _ ↦ le_rfl))
        (fun _ ↦ 3) (fun _ ↦ le_rfl),
      ⟨fun _ : Fin 1 → ℕ ↦ fun _ : Fin 1 ↦ 0, fun _ _ ↦ le_rfl⟩⟩
  | .add0 =>
    ⟨zeroPrefixCost₂ (natTupleKey (fun _ : Unit ↦ 1) (fun _ ↦ le_rfl))
        (fun _ _ ↦ 1) (fun _ _ ↦ le_rfl),
      ⟨fun _ : Fin 1 → ℕ ↦ ⟨fun _ : Fin 1 → ℕ ↦ fun _ : Fin 1 ↦ 0, fun _ _ ↦ le_rfl⟩,
        fun _ _ _ ↦ le_rfl⟩⟩
  | .exp =>
    ⟨zeroPrefixCost₁ (natTupleKey (fun _ : Unit ↦ 1) (fun _ ↦ le_rfl))
        (fun _ ↦ 1) (fun _ ↦ le_rfl),
      ⟨fun _ : Fin 1 → ℕ ↦ fun _ : Fin 1 ↦ 0, fun _ _ ↦ le_rfl⟩⟩

/-- Unary numeral `s^k(0)` in `expCounterSig`. -/
@[expose]
def expNumeral : ℕ → Term expCounterSig (fun _ ↦ ℕ) (.base ())
  | 0 => .sym ExpCounterSym.zero
  | k + 1 => .app (.sym ExpCounterSym.suc) (expNumeral k)

private theorem expNumeral_isConstructorSpine (k : ℕ) :
    IsConstructorSpine expCounterTRS (expNumeral k) := by
  have hc0 : IsConstructor expCounterTRS .zero := by
    rw [isConstructor_iff]
    intro ρ hρ hhead
    rcases hρ with rfl | rfl | rfl <;> cases hhead
  have hcs : IsConstructor expCounterTRS .suc := by
    rw [isConstructor_iff]
    intro ρ hρ hhead
    rcases hρ with rfl | rfl | rfl <;> cases hhead
  induction k with
  | zero => exact .sym hc0
  | succ _ ih => exact .app (.sym hcs) ih

private theorem expNumeral_size (k : ℕ) : (expNumeral k).size = k + 1 := by
  induction k with
  | zero => rfl
  | succ _ ih =>
    simp only [expNumeral, Term.size_app, Term.size_sym, ih]
    omega

/-- Explicit `(3 · 2^k - 2)`-step innermost reduction of the basic term `exp (s^k 0)` to `0`. -/
private theorem expCounter_relatesInSteps (k : ℕ) :
    Relation.RelatesInSteps (InnermostStep expCounterTRS)
      (.app (.sym ExpCounterSym.exp) (expNumeral k)) (.sym ExpCounterSym.zero) (3 * 2 ^ k - 2) := by
  have hnf_sym : ∀ c : ExpCounterSym,
      IsNormalForm expCounterTRS (.sym c : Term expCounterSig (fun _ ↦ ℕ) _) := by
    intro c τ u hsub ⟨ρ, hρ, hty, _, hEq⟩
    cases hsub with
    | refl =>
      rcases hρ with rfl | rfl | rfl <;> cases c <;> cases hty <;>
        (simp only [expCounterRuleAdd0, expCounterRuleExpZero, expCounterRuleExpSuc,
          Term.subst_app] at hEq;
         cases hEq)
  induction k with
  | zero =>
    have hstep : InnermostStep expCounterTRS
        (.app (.sym ExpCounterSym.exp) (.sym ExpCounterSym.zero)) (.sym ExpCounterSym.zero) := by
      refine .root expCounterRuleExpZero (Or.inr (Or.inl rfl)) Subst.id fun u hu ↦ ?_
      cases hu with
      | app_left _ h₁ =>
        cases h₁ with
        | refl => exact hnf_sym .exp
      | app_right _ h₂ =>
        cases h₂ with
        | refl => exact hnf_sym .zero
    exact .single hstep
  | succ m ih =>
    let d := expNumeral m
    let ed : Term expCounterSig (fun _ ↦ ℕ) (.base ()) := .app (.sym ExpCounterSym.exp) d
    let γ₃ : Subst expCounterSig (fun _ ↦ ℕ) :=
      Subst.ofFiniteMap {(⟨(), 0⟩ : Σ _ : Unit, ℕ)} (Set.finite_singleton _) (fun {_} _ ↦ d)
    have hγ₃ : γ₃.toFun (ι := ()) 0 = d :=
      Subst.ofFiniteMap_apply_mem _ _ _ (Set.mem_singleton _)
    have hstep_root : InnermostStep expCounterTRS
        (.app (.sym ExpCounterSym.exp) (.app (.sym ExpCounterSym.suc) d))
        (.app (.app (.sym ExpCounterSym.add0) ed) ed) := by
      have hlhs : expCounterRuleExpSuc.lhs.subst γ₃ =
          .app (.sym ExpCounterSym.exp) (.app (.sym ExpCounterSym.suc) d) := by
        simp [expCounterRuleExpSuc, hγ₃]
      have hrhs : expCounterRuleExpSuc.rhs.subst γ₃ =
          .app (.app (.sym ExpCounterSym.add0) ed) ed := by
        simp [expCounterRuleExpSuc, hγ₃, ed]
      rw [← hlhs, ← hrhs]
      refine .root expCounterRuleExpSuc (Or.inr (Or.inr rfl)) γ₃ fun u hu ↦ ?_
      rw [hlhs] at hu
      cases hu with
      | app_left _ h₁ =>
        cases h₁ with
        | refl => exact hnf_sym .exp
      | app_right _ h₂ =>
        exact IsNormalForm.of_isSubterm (expNumeral_isConstructorSpine (m + 1)).isNormalForm h₂
    have hleft : Relation.RelatesInSteps (InnermostStep expCounterTRS)
        (.app (.app (.sym ExpCounterSym.add0) ed) ed)
        (.app (.app (.sym ExpCounterSym.add0) (.sym ExpCounterSym.zero)) ed) (3 * 2 ^ m - 2) :=
      ih.map (r' := InnermostStep expCounterTRS)
        (fun w ↦ Term.app (Term.app (.sym ExpCounterSym.add0) w) ed)
        fun _ _ h ↦ InnermostStep.app_left ed (InnermostStep.app_right (.sym ExpCounterSym.add0) h)
    have hright : Relation.RelatesInSteps (InnermostStep expCounterTRS)
        (.app (.app (.sym ExpCounterSym.add0) (.sym ExpCounterSym.zero)) ed)
        (.app (.app (.sym ExpCounterSym.add0) (.sym ExpCounterSym.zero)) (.sym ExpCounterSym.zero))
        (3 * 2 ^ m - 2) :=
      ih.map (r' := InnermostStep expCounterTRS)
        (fun w ↦ Term.app (Term.app (.sym ExpCounterSym.add0) (.sym ExpCounterSym.zero)) w)
        fun _ _ h ↦
          InnermostStep.app_right (Term.app (.sym ExpCounterSym.add0) (.sym ExpCounterSym.zero)) h
    let γ₁ : Subst expCounterSig (fun _ ↦ ℕ) :=
      Subst.ofFiniteMap {(⟨(), 0⟩ : Σ _ : Unit, ℕ), ⟨(), 1⟩}
        ((Set.finite_singleton _).insert _) (fun {_} _ ↦ .sym ExpCounterSym.zero)
    have hγ₁0 : γ₁.toFun (ι := ()) 0 = .sym ExpCounterSym.zero :=
      Subst.ofFiniteMap_apply_mem _ _ _ (Set.mem_insert _ _)
    have hγ₁1 : γ₁.toFun (ι := ()) 1 = .sym ExpCounterSym.zero :=
      Subst.ofFiniteMap_apply_mem _ _ _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    have hstep_end : InnermostStep expCounterTRS
        (.app (.app (.sym ExpCounterSym.add0) (.sym ExpCounterSym.zero)) (.sym ExpCounterSym.zero))
        (.sym ExpCounterSym.zero) := by
      have hlhs : expCounterRuleAdd0.lhs.subst γ₁ =
          .app (.app (.sym ExpCounterSym.add0) (.sym ExpCounterSym.zero))
            (.sym ExpCounterSym.zero) := by
        simp [expCounterRuleAdd0, hγ₁0, hγ₁1]
      have hrhs : expCounterRuleAdd0.rhs.subst γ₁ = .sym ExpCounterSym.zero := rfl
      rw [← hlhs, ← hrhs]
      refine .root expCounterRuleAdd0 (Or.inl rfl) γ₁ fun u hu ↦ ?_
      rw [hlhs] at hu
      cases hu with
      | app_left _ h₁ =>
        cases h₁ with
        | refl =>
          intro τ w hw ⟨ρ, hρ, hty, _, hwEq⟩
          cases hw with
          | refl => rcases hρ with rfl | rfl | rfl <;> cases hty
          | app_left _ hw' =>
            cases hw' with
            | refl => rcases hρ with rfl | rfl | rfl <;> cases hty
          | app_right _ hw' =>
            cases hw' with
            | refl =>
              rcases hρ with rfl | rfl | rfl <;> cases hty <;>
                (simp only [expCounterRuleAdd0, expCounterRuleExpZero, expCounterRuleExpSuc,
                  Term.subst_app, Term.subst_sym] at hwEq;
                 cases hwEq)
        | app_left _ h₁₁ =>
          cases h₁₁ with
          | refl => exact hnf_sym .add0
        | app_right _ h₁₂ =>
          cases h₁₂ with
          | refl => exact hnf_sym .zero
      | app_right _ h₂ =>
        cases h₂ with
        | refl => exact hnf_sym .zero
    have hcomb := ((Relation.RelatesInSteps.single hstep_root).trans hleft).trans
      (hright.trans (.single hstep_end))
    have hnum : 1 + (3 * 2 ^ m - 2) + ((3 * 2 ^ m - 2) + 1) = 3 * 2 ^ (m + 1) - 2 := by
      have hpow : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
      rw [Nat.pow_succ]
      omega
    simpa [d, expNumeral, hnum] using hcomb

/-- Exponential growth dominates `C * n ^ k` for large `n`: for every `C, k, N₀`, there exists
`n ≥ max N₀ 2` such that `C * n ^ k < 3 * 2 ^ (n - 2) - 2`. -/
private theorem exists_gt_mul_pow (C k N₀ : ℕ) :
    ∃ n : ℕ, N₀ ≤ n ∧ 2 ≤ n ∧ C * n ^ k < 3 * 2 ^ (n - 2) - 2 := by
  let S : ℕ := C + N₀ + k + 4
  let m : ℕ := (2 * k + 3) * S
  refine ⟨m + 2, ?_, by omega, ?_⟩
  · have hSm : S ≤ m := Nat.le_mul_of_pos_left S (by omega)
    dsimp [S] at hSm
    omega
  · have hS1 : S ≤ 2 ^ (S - 1) := by
      have := succ_le_two_pow (S - 1)
      omega
    have h2SS : 2 * S * S ≤ 2 ^ (2 * S) := by
      calc
        2 * S * S = (2 * S) * S := rfl
        _ ≤ (2 * 2 ^ (S - 1)) * 2 ^ (S - 1) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 2 hS1) hS1
        _ = 2 ^ (S + (S - 1)) := by
          have h2 : 2 * 2 ^ (S - 1) = 2 ^ S := by
            conv_rhs => rw [show S = (S - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
          rw [h2, ← Nat.pow_add]
        _ ≤ 2 ^ (2 * S) := Nat.pow_le_pow_right (by decide) (by omega)
    have hbase : m + 2 ≤ 2 ^ (2 * S) := by
      have hkS : 2 * k + 4 ≤ 2 * S := by dsimp [S]; omega
      have h1 : m + 2 ≤ (2 * k + 4) * S := by
        have hS2 : 2 ≤ S := by dsimp [S]; omega
        calc
          m + 2 = (2 * k + 3) * S + 2 := rfl
          _ ≤ (2 * k + 3) * S + 1 * S := by omega
          _ = (2 * k + 4) * S := by rw [← Nat.add_mul]
      have h2 : (2 * k + 4) * S ≤ 2 * S * S := Nat.mul_le_mul_right S hkS
      exact (h1.trans h2).trans h2SS
    have hpow_k : (m + 2) ^ k ≤ 2 ^ (2 * k * S) := by
      calc
        (m + 2) ^ k ≤ (2 ^ (2 * S)) ^ k := Nat.pow_le_pow_left hbase k
        _ = 2 ^ (2 * k * S) := by
          rw [← Nat.pow_mul, Nat.mul_assoc 2 S k, Nat.mul_comm S k, ← Nat.mul_assoc]
    have hC_lt : C < S + 1 := by dsimp [S]; omega
    have hS_pow : S + 1 ≤ 2 ^ S := succ_le_two_pow S
    have hpos : 1 ≤ (m + 2) ^ k := Nat.one_le_pow k (m + 2) (by omega)
    have hprod : C * (m + 2) ^ k < 2 ^ m := by
      calc
        C * (m + 2) ^ k < (S + 1) * (m + 2) ^ k :=
          (Nat.mul_lt_mul_right hpos).mpr hC_lt
        _ ≤ 2 ^ S * 2 ^ (2 * k * S) := Nat.mul_le_mul hS_pow hpow_k
        _ = 2 ^ (S + 2 * k * S) := (Nat.pow_add 2 S (2 * k * S)).symm
        _ ≤ 2 ^ m := by
          refine Nat.pow_le_pow_right (by decide) ?_
          dsimp [m]
          rw [Nat.add_mul]
          omega
    have hpow_pos : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
    rw [Nat.add_sub_cancel m 2]
    omega

/-- Counterexample to the literal unguarded statement of Lemma 8 (`main.tex:1697–1717`):
without requiring constructors to have zero cost (`HasZeroCostConstructors`), `expCounterTRS`
is compatible with `expCounterSymInterp`, every symbol in `F` has both logarithmically and
additively bounded size and additively (hence polynomially) bounded cost, yet for all `n ≥ 2`,
`irc(n) ≥ 3 · 2^{n - 2} - 2`, refuting `𝒪(log n)`, `𝒪(n)`, and `𝒪(n^k)` for all `k ∈ ℕ`. -/
theorem not_irc_poly_without_zero_cost_constructors :
    let J : CostSizeTupleAlgebra.{0, 0, 0} expCounterSig :=
      ⟨natTupleKey (fun _ : Unit ↦ 1) (fun _ ↦ le_rfl), expCounterSymInterp⟩
    IsCompatible expCounterTRS J ∧
      (∀ f : ExpCounterSym,
        IsLogarithmicallyBoundedSize (expCounterSymInterp f).size ∧
          IsAdditiveTuple (expCounterSymInterp f) ∧
          IsPolynomiallyBoundedTuple (expCounterSymInterp f)) ∧
      (∀ n ≥ 2, ((3 * 2 ^ (n - 2) - 2 : ℕ) : ℕ∞) ≤ irc expCounterTRS n) ∧
      ¬ HasBigOBound (irc expCounterTRS) (Nat.log 2) ∧
      ¬ HasBigOBound (irc expCounterTRS) (fun n : ℕ ↦ n) ∧
      (∀ k : ℕ, ¬ HasBigOBound (irc expCounterTRS) (fun n : ℕ ↦ n ^ k)) := by
  let J : CostSizeTupleAlgebra.{0, 0, 0} expCounterSig :=
    ⟨natTupleKey (fun _ : Unit ↦ 1) (fun _ ↦ le_rfl), expCounterSymInterp⟩
  have hcompat : IsCompatible expCounterTRS J := by
    intro ρ hρ α
    have hz0 : (α.toFun (ι := ()) 0).cost.cost = 0 :=
      (isZeroCostTuple_base_iff (α.toFun (ι := ()) 0)).mp (α.zero_cost (ι := ()) 0)
    have hz1 : (α.toFun (ι := ()) 1).cost.cost = 0 :=
      (isZeroCostTuple_base_iff (α.toFun (ι := ()) 1)).mp (α.zero_cost (ι := ()) 1)
    rcases hρ with rfl | rfl | rfl
    · rw [tupleGt_base_iff]
      refine ⟨?_, fun _ ↦ le_rfl⟩
      change (0 + (α.toFun (ι := ()) 0).cost.cost + 0) + (α.toFun (ι := ()) 1).cost.cost + 1 > 0
      rw [hz0, hz1]
      decide
    · rw [tupleGt_base_iff]
      refine ⟨?_, fun _ ↦ le_rfl⟩
      change 0 + 0 + 1 > 0
      decide
    · rw [tupleGt_base_iff]
      refine ⟨?_, fun _ ↦ le_rfl⟩
      change 0 + (0 + (α.toFun (ι := ()) 0).cost.cost + 3) + 1 >
        (0 + (0 + (α.toFun (ι := ()) 0).cost.cost + 1) + 0) +
          (0 + (α.toFun (ι := ()) 0).cost.cost + 1) + 1
      rw [hz0]
      decide
  have hbnds : ∀ f : ExpCounterSym,
      IsLogarithmicallyBoundedSize (expCounterSymInterp f).size ∧
        IsAdditiveTuple (expCounterSymInterp f) ∧
        IsPolynomiallyBoundedTuple (expCounterSymInterp f) := by
    intro f
    have hlog : IsLogarithmicallyBoundedSize (expCounterSymInterp f).size := by
      refine ⟨0, fun xs _ ↦ ?_⟩
      cases f with
      | zero => exact Nat.zero_le _
      | suc =>
        rcases xs with ⟨_, ⟨⟩⟩
        exact Nat.zero_le _
      | add0 =>
        rcases xs with ⟨_, _, ⟨⟩⟩
        exact Nat.zero_le _
      | exp =>
        rcases xs with ⟨_, ⟨⟩⟩
        exact Nat.zero_le _
    have hadd_sz : IsAdditiveSize (expCounterSymInterp f).size := by
      refine ⟨0, fun xs ↦ ?_⟩
      cases f with
      | zero =>
        have h0 : evalSize (expCounterSymInterp .zero).size xs = fun _ ↦ 0 := rfl
        rw [h0]
        simp
      | suc =>
        rcases xs with ⟨x, ⟨⟩⟩
        have h0 : evalSize (expCounterSymInterp .suc).size (x, PUnit.unit) = fun _ ↦ 0 := rfl
        rw [h0]
        simp
      | add0 =>
        rcases xs with ⟨x, y, ⟨⟩⟩
        have h0 : evalSize (expCounterSymInterp .add0).size (x, y, PUnit.unit) = fun _ ↦ 0 := rfl
        rw [h0]
        simp
      | exp =>
        rcases xs with ⟨x, ⟨⟩⟩
        have h0 : evalSize (expCounterSymInterp .exp).size (x, PUnit.unit) = fun _ ↦ 0 := rfl
        rw [h0]
        simp
    have hadd_c : IsAdditiveCost (expCounterSymInterp f).cost := by
      refine ⟨3, fun xs e he ↦ ?_⟩
      cases f with
      | zero =>
        change e ∈ [0] at he
        simp only [List.mem_singleton] at he
        omega
      | suc =>
        rcases xs with ⟨_, ⟨⟩⟩
        change e ∈ [0, 3] at he
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl <;> omega
      | add0 =>
        rcases xs with ⟨_, _, ⟨⟩⟩
        change e ∈ [0, 0, 1] at he
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl <;> omega
      | exp =>
        rcases xs with ⟨_, ⟨⟩⟩
        change e ∈ [0, 1] at he
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl <;> omega
    exact ⟨hlog, ⟨hadd_c, hadd_sz⟩, ⟨hadd_c.isPolynomiallyBoundedCost,
      hadd_sz.isLinearlyBoundedSize.isPolynomiallyBoundedSize⟩⟩
  have hlower : ∀ n ≥ 2, ((3 * 2 ^ (n - 2) - 2 : ℕ) : ℕ∞) ≤ irc expCounterTRS n := by
    intro n hn
    let s : Term expCounterSig (fun _ ↦ ℕ) (.base ()) :=
      .app (.sym ExpCounterSym.exp) (expNumeral (n - 2))
    have hexp_def : IsDefinedSymbol expCounterTRS .exp :=
      ⟨expCounterRuleExpZero, Or.inr (Or.inl rfl), rfl⟩
    have hbs : IsBasicTerm expCounterTRS s :=
      .app (.sym hexp_def) (expNumeral_isConstructorSpine (n - 2))
    have hsz : s.size ≤ n := by
      simp only [s, Term.size_app, Term.size_sym, expNumeral_size]
      omega
    have hdh : ((3 * 2 ^ (n - 2) - 2 : ℕ) : ℕ∞) ≤
        termDerivationHeight (InnermostStep expCounterTRS) s :=
      PaperLib.TermRewriting.le_derivationHeight_of_relatesInSteps
        (expCounter_relatesInSteps (n - 2))
    have hirc : termDerivationHeight (InnermostStep expCounterTRS) s ≤
        irc expCounterTRS n :=
      (irc_le_iff.mp le_rfl) s hbs hsz
    exact hdh.trans hirc
  have hnot_poly : ∀ k : ℕ, ¬ HasBigOBound (irc expCounterTRS) (fun n : ℕ ↦ n ^ k) := by
    intro k ⟨_, C, N₀, _, hN₀⟩
    obtain ⟨n, hnN, hn2, hgt⟩ := exists_gt_mul_pow C k N₀
    have hle := (hlower n hn2).trans (hN₀ n hnN)
    have hnat : 3 * 2 ^ (n - 2) - 2 ≤ C * n ^ k := Nat.cast_le.mp hle
    omega
  have hnot_lin : ¬ HasBigOBound (irc expCounterTRS) (fun n : ℕ ↦ n) := by
    intro hlin
    apply hnot_poly 1
    simpa using hlin
  have hnot_log : ¬ HasBigOBound (irc expCounterTRS) (Nat.log 2) := by
    rintro ⟨hfin, C, N₀, hC, hN₀⟩
    refine hnot_lin ⟨hfin, C, N₀, hC, fun n hn ↦ ?_⟩
    have hlog_le : Nat.log 2 n ≤ n := Nat.log_le_self 2 n
    exact (hN₀ n hn).trans (Nat.cast_le.mpr (Nat.mul_le_mul_left C hlog_le))
  exact ⟨hcompat, hbnds, hlower, hnot_log, hnot_lin, hnot_poly⟩

end ExpCounterexample

end Papers.arxiv_2303_13256
