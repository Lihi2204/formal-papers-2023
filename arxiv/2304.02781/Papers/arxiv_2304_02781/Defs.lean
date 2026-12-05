module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Kozachinskiy, "Inapproximability
   of sufficient reasons for decision trees", arXiv:2304.02781,
   https://arxiv.org/abs/2304.02781. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.Promise.Reduction
public import CslibFrontier.Computability.Complexity.Classes.Time
public import CslibFrontier.Computability.Complexity.Problems.SAT
public import CslibFrontier.Computability.DecisionTree.Basic
public import CslibFrontier.Foundations.Data.BitString.PartialAssignment
public import CslibFrontier.Probability.Concentration
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Finset.Card
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions and Preliminaries for `arXiv:2304.02781`

Core definitions, encodings, complexity notions, and preliminary results for
Alexander Kozachinskiy, *Inapproximability of sufficient reasons for decision trees*
(`arXiv:2304.02781`, Section 2).

## Main definitions

* `FinDecisionTree`, `encFinDecisionTree`: decision trees over `n` Boolean variables with
  injective preorder token encoding.
* `FinDecisionTreeInput`, `encFinDecisionTreeInput`: decision trees paired with a complete
  input `x : Fin n → Bool`.
* `QuasiP`: quasi-polynomial deterministic time
  `⋃ c : ℕ, DTIME enc (fun n => 2 ^ Nat.log 2 n ^ c)`.
* `Consistent`, `evalProb`, `IsOneBot`, `IsSufficientReason`: partial inputs, completion
  probabilities, and `δ`-sufficient reasons.
* `OneInEKHS`, `encOneInEKHS`, `GapOneInEKHS`: the 1-in-`k` exact hitting set problem.

## Main results

* `hoeffding_bernoulli_upper`, `hoeffding_bernoulli_lower`: Proposition `\label{hoe}`
  (Hoeffding's inequality for independent Bernoulli random variables), proved from
  `Cslib.Probability.PMF.pi_sum_ge_mean_add_card_mul` and `pi_sum_le_mean_sub_card_mul`.
* `evalProb_eq_completionPMF`: equivalence between the counting definition of `T(y)` and the
  probability under independent uniform random completions.
* `isSufficientReason_iff_completionPMF`: equivalence between `\label{suff}` and the
  probabilistic formulation.
-/

public section

namespace Papers.arxiv_2304_02781

open Cslib Cslib.BitString Cslib.Complexity Cslib.Probability
open Turing.MultiTapeTM

/-! ### Decision trees over `n` variables and preorder token encoding -/

/-- A decision tree over `numVars` Boolean variables, backed by `Cslib.DecisionTree`. -/
@[ext]
structure FinDecisionTree where
  /-- Number of Boolean variables. -/
  numVars : ℕ
  /-- The decision tree over `Fin numVars`. -/
  tree : DecisionTree (Fin numVars) Bool

/-- A decision tree over `numVars` Boolean variables paired with a complete input `x`. -/
@[ext]
structure FinDecisionTreeInput where
  /-- Number of Boolean variables. -/
  numVars : ℕ
  /-- The decision tree over `Fin numVars`. -/
  tree : DecisionTree (Fin numVars) Bool
  /-- Complete Boolean input to `tree`. -/
  input : Fin numVars → Bool

/-- Prefix-free preorder token stream of a `DecisionTree ℕ Bool`:
`(false, 0)` for `leaf false`, `(false, 1)` for `leaf true`, and `(true, i)` for `node i`. -/
@[expose] def dtToPreorder : DecisionTree ℕ Bool → List (Bool × ℕ)
  | .leaf b => [(false, if b then 1 else 0)]
  | .node i t₀ t₁ => (true, i) :: (dtToPreorder t₀ ++ dtToPreorder t₁)

@[simp]
theorem dtToPreorder_leaf (b : Bool) :
    dtToPreorder (.leaf b) = [(false, if b then 1 else 0)] := rfl

@[simp]
theorem dtToPreorder_node (i : ℕ) (t₀ t₁ : DecisionTree ℕ Bool) :
    dtToPreorder (.node i t₀ t₁) = (true, i) :: (dtToPreorder t₀ ++ dtToPreorder t₁) := rfl

private theorem dtToPreorder_append_inj :
    ∀ (t₁ t₂ : DecisionTree ℕ Bool) (r₁ r₂ : List (Bool × ℕ)),
      dtToPreorder t₁ ++ r₁ = dtToPreorder t₂ ++ r₂ → t₁ = t₂ ∧ r₁ = r₂ := by
  intro t₁
  induction t₁ with
  | leaf b₁ =>
    intro t₂ r₁ r₂ h
    cases t₂ with
    | leaf b₂ =>
      simp only [dtToPreorder, List.cons_append, List.nil_append, List.cons.injEq,
        Prod.mk.injEq] at h
      obtain ⟨⟨_, hb⟩, hr⟩ := h
      cases b₁ <;> cases b₂ <;> simp_all
    | node i t₀ t₁ =>
      simp [dtToPreorder] at h
  | node i₁ l₁ r₁ ihl ihr =>
    intro t₂ rest₁ rest₂ h
    cases t₂ with
    | leaf b₂ =>
      simp [dtToPreorder] at h
    | node i₂ l₂ r₂ =>
      simp only [dtToPreorder, List.cons_append, List.append_assoc, List.cons.injEq,
        Prod.mk.injEq] at h
      obtain ⟨⟨_, rfl⟩, hrest⟩ := h
      obtain ⟨rfl, hrest'⟩ := ihl l₂ (dtToPreorder r₁ ++ rest₁) (dtToPreorder r₂ ++ rest₂) hrest
      obtain ⟨rfl, hrest''⟩ := ihr r₂ rest₁ rest₂ hrest'
      exact ⟨rfl, hrest''⟩

/-- `dtToPreorder` is injective on `DecisionTree ℕ Bool`. -/
theorem dtToPreorder_injective : Function.Injective dtToPreorder := fun t₁ t₂ h =>
  (dtToPreorder_append_inj t₁ t₂ [] [] (by simpa using h)).1

/-- `dtToPreorder` after `mapQueries Fin.val` determines the tree over `Fin n`. -/
theorem mapQueries_val_injective {n : ℕ} :
    Function.Injective (fun t : DecisionTree (Fin n) Bool => t.mapQueries Fin.val) := by
  intro t₁ t₂ h
  induction t₁ generalizing t₂ with
  | leaf b₁ =>
    cases t₂ with
    | leaf b₂ =>
      simp only [DecisionTree.mapQueries, DecisionTree.leaf.injEq] at h
      exact congrArg DecisionTree.leaf h
    | node => simp [DecisionTree.mapQueries] at h
  | node i₁ l₁ r₁ ihl ihr =>
    cases t₂ with
    | leaf => simp [DecisionTree.mapQueries] at h
    | node i₂ l₂ r₂ =>
      simp only [DecisionTree.mapQueries, DecisionTree.node.injEq] at h
      obtain ⟨hi, hl, hr⟩ := h
      rw [Fin.ext hi, ihl hl, ihr hr]

/-- Preorder token encoding of a `FinDecisionTree`: `numVars` in unary paired with the preorder
token stream of `tree.mapQueries Fin.val`. -/
@[expose] def encFinDecisionTree : FinDecisionTree ↪ List Bool :=
  let raw : FinDecisionTree ↪ ℕ × List (Bool × ℕ) :=
    ⟨fun x => (x.numVars, dtToPreorder (x.tree.mapQueries Fin.val)), by
      rintro ⟨n₁, t₁⟩ ⟨n₂, t₂⟩ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, ht⟩ := h
      exact congrArg (FinDecisionTree.mk n₁)
        (mapQueries_val_injective (dtToPreorder_injective ht))⟩
  raw.trans (encPair encUnary (encList (encPair encBool encNat)))

/-- Preorder token encoding of a `FinDecisionTreeInput`: `encFinDecisionTree` paired with the
bit-list `List.ofFn input`. -/
@[expose] def encFinDecisionTreeInput : FinDecisionTreeInput ↪ List Bool :=
  let raw : FinDecisionTreeInput ↪ FinDecisionTree × List Bool :=
    ⟨fun x => (⟨x.numVars, x.tree⟩, List.ofFn x.input), by
      rintro ⟨n₁, t₁, v₁⟩ ⟨n₂, t₂, v₂⟩ h
      simp only [Prod.mk.injEq, FinDecisionTree.mk.injEq] at h
      obtain ⟨⟨rfl, rfl⟩, hv⟩ := h
      have hv' : v₁ = v₂ := funext fun i => by
        have := congrArg (fun l => l[i.val]?) hv
        simpa using this
      exact hv' ▸ rfl⟩
  raw.trans (encPair encFinDecisionTree encBits)

/-- Encoding a `FinDecisionTree` as a `(numVars, tokenList)` pair matches `encFinDecisionTree`. -/
theorem encFinDecisionTree_eq (x : FinDecisionTree) :
    encFinDecisionTree x =
      encPair encUnary (encList (encPair encBool encNat))
        (x.numVars, dtToPreorder (x.tree.mapQueries Fin.val)) :=
  rfl

/-- Encoding a `FinDecisionTreeInput` matches `encPair encFinDecisionTree encBits`. -/
theorem encFinDecisionTreeInput_eq (x : FinDecisionTreeInput) :
    encFinDecisionTreeInput x =
      encPair encFinDecisionTree encBits (⟨x.numVars, x.tree⟩, List.ofFn x.input) :=
  rfl

/-- Number of variables is at most the encoding length of a `FinDecisionTree`. -/
theorem numVars_le_length_encFinDecisionTree (x : FinDecisionTree) :
    x.numVars ≤ (encFinDecisionTree x).length := by
  have h2 : (encUnary x.numVars).length ≤ (encFinDecisionTree x).length := by
    rw [encFinDecisionTree_eq, length_encPair]
    dsimp only
    omega
  simp only [encUnary_apply, List.length_replicate] at h2
  exact h2

/-! ### Quasi-polynomial time and complexity bridge -/

/-- The class of problems decidable in deterministic quasi-polynomial time
`⋃ c : ℕ, DTIME enc (fun n => 2 ^ Nat.log 2 n ^ c)`. -/
@[expose] def QuasiP {α : Type*} (enc : α ↪ List Bool) : Set (Set α) :=
  ⋃ c : ℕ, DTIME enc fun n => 2 ^ Nat.log 2 n ^ c

/-- Every function computable in polynomial time is `ComputableInO` with a polynomial bound
`(len + 1) ^ d` for both time and charged workspace. -/
theorem computableInO_of_polyTime {α β : Type*} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {f : α → β} (hf : ComputableInPolyTime f encA encB) :
    ∃ d : ℕ, ComputableInO f encA encB
      (fun a => ((encA a).length + 1) ^ d)
      (fun a => ((encA a).length + 1) ^ d) := by
  obtain ⟨t, s, ht, hs, k, State, hfin, tm, htm⟩ := hf
  obtain ⟨ct, dt, hct⟩ := Cslib.polynomiallyBounded_iff_le.mp ht
  obtain ⟨cs, ds, hcs⟩ := Cslib.polynomiallyBounded_iff_le.mp hs
  let d := max dt ds
  let C := max ct cs + 1
  have hts : ComputableInTimeAndSpace f encA encB
      (fun a => C * (((encA a).length + 1) ^ d + 1))
      (fun a => C * (((encA a).length + 1) ^ d + 1)) :=
    ComputableInTimeAndSpace.mono ⟨k, State, hfin, tm, htm⟩
      (fun a => by
        have hpow : ((encA a).length + 1) ^ dt ≤ ((encA a).length + 1) ^ d :=
          Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left dt ds)
        have h1 : ct * ((encA a).length + 1) ^ dt ≤ C * ((encA a).length + 1) ^ d :=
          Nat.mul_le_mul (by omega) hpow
        have h2 : C * ((encA a).length + 1) ^ d ≤ C * (((encA a).length + 1) ^ d + 1) :=
          Nat.mul_le_mul_left C (Nat.le_succ _)
        exact (hct (encA a).length).trans (h1.trans h2))
      (fun a => by
        have hpow : ((encA a).length + 1) ^ ds ≤ ((encA a).length + 1) ^ d :=
          Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right dt ds)
        have h1 : cs * ((encA a).length + 1) ^ ds ≤ C * ((encA a).length + 1) ^ d :=
          Nat.mul_le_mul (by omega) hpow
        have h2 : C * ((encA a).length + 1) ^ d ≤ C * (((encA a).length + 1) ^ d + 1) :=
          Nat.mul_le_mul_left C (Nat.le_succ _)
        exact (hcs (encA a).length).trans (h1.trans h2))
  refine ⟨d, C, hts, fun a => ?_⟩
  have hlen := (htm a).length_output_le
  have hpow : ((encA a).length + 1) ^ dt ≤ ((encA a).length + 1) ^ d :=
    Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left dt ds)
  have h1 : ct * ((encA a).length + 1) ^ dt ≤ C * ((encA a).length + 1) ^ d :=
    Nat.mul_le_mul (by omega) hpow
  have h2 : C * ((encA a).length + 1) ^ d ≤ C * (((encA a).length + 1) ^ d + 1) :=
    Nat.mul_le_mul_left C (Nat.le_succ _)
  exact hlen.trans ((hct (encA a).length).trans (h1.trans h2))

/-! ### Partial inputs, completion probabilities, and `δ`-sufficient reasons -/

/-- A complete input `x : Fin n → Bool` is consistent with a partial input
`y : PartialAssignment (Fin n)` (`{0, 1, ⊥}^n`) when `x` agrees with `y` at every defined
coordinate. -/
@[expose] def Consistent {n : ℕ} (x : Fin n → Bool) (y : PartialAssignment (Fin n)) : Prop :=
  ∀ i : Fin n, ∀ b : Bool, y i = some b → x i = b

instance {n : ℕ} (x : Fin n → Bool) (y : PartialAssignment (Fin n)) :
    Decidable (Consistent x y) := by
  unfold Consistent
  infer_instance

/-- Elimination rule for `Consistent`. -/
theorem Consistent.eq_of_eq_some {n : ℕ} {x : Fin n → Bool} {y : PartialAssignment (Fin n)}
    (h : Consistent x y) {i : Fin n} {b : Bool} (hy : y i = some b) : x i = b :=
  h i b hy

/-- Introduction rule for `Consistent`. -/
theorem consistent_of_forall {n : ℕ} {x : Fin n → Bool} {y : PartialAssignment (Fin n)}
    (h : ∀ i : Fin n, ∀ b : Bool, y i = some b → x i = b) : Consistent x y :=
  h

/-- Negation characterization of `Consistent`. -/
theorem not_consistent_iff {n : ℕ} {x : Fin n → Bool} {y : PartialAssignment (Fin n)} :
    ¬ Consistent x y ↔ ∃ i : Fin n, ∃ b : Bool, y i = some b ∧ x i ≠ b := by
  unfold Consistent
  push Not
  rfl

/-- A partial input `y : PartialAssignment (Fin n)` belongs to `{1, ⊥}^n`, i.e., no coordinate is
fixed to `0` (`false`). -/
@[expose] def IsOneBot {n : ℕ} (y : PartialAssignment (Fin n)) : Prop :=
  ∀ i : Fin n, y i ≠ some false

/-- The set of complete inputs consistent with `y`. -/
@[expose] def completions {n : ℕ} (y : PartialAssignment (Fin n)) : Finset (Fin n → Bool) :=
  Finset.univ.filter fun x => Consistent x y

/-- Membership in `completions y` is `Consistent x y`. -/
@[simp]
theorem mem_completions_iff {n : ℕ} {x : Fin n → Bool} {y : PartialAssignment (Fin n)} :
    x ∈ completions y ↔ Consistent x y := by
  simp [completions]

/-- Every partial input has at least one completion (filling undefined coordinates with `false`). -/
theorem completions_nonempty {n : ℕ} (y : PartialAssignment (Fin n)) :
    (completions y).Nonempty := by
  refine ⟨fun i => (y i).getD false, Finset.mem_filter.2 ⟨Finset.mem_univ _, fun i b hb => ?_⟩⟩
  simp [hb]

/-- The number of completions of `y` is positive. -/
theorem card_completions_pos {n : ℕ} (y : PartialAssignment (Fin n)) :
    0 < (completions y).card :=
  Finset.card_pos.2 (completions_nonempty y)

/-- The number of completions of `y` equals `2 ^ #{i | y i = none}`. -/
theorem card_completions_eq_two_pow {n : ℕ} (y : PartialAssignment (Fin n)) :
    (completions y).card = 2 ^ (Finset.univ.filter fun i : Fin n => y i = none).card := by
  classical
  let freeSet := Finset.univ.filter fun i : Fin n => y i = none
  let φ : (↥freeSet → Bool) → Fin n → Bool := fun f i =>
    if h : y i = none then f ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, h⟩⟩
    else (y i).getD false
  have hmem : ∀ f, φ f ∈ completions y := by
    intro f
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun i b hb => ?_⟩
    simp [φ, hb]
  have hinj : Function.Injective φ := by
    intro f g hfg
    funext ⟨i, hi⟩
    have hnone : y i = none := (Finset.mem_filter.1 hi).2
    have := congrFun hfg i
    simpa [φ, hnone] using this
  have hsurj : ∀ x ∈ completions y, ∃ f, φ f = x := by
    intro x hx
    have hcons := (Finset.mem_filter.1 hx).2
    refine ⟨fun ⟨i, _⟩ => x i, funext fun i => ?_⟩
    dsimp only [φ]
    split_ifs with h
    · rfl
    · cases hy : y i with
      | none => exact absurd hy h
      | some b =>
        simp only [Option.getD_some]
        exact (hcons i b hy).symm
  have hcard : (Finset.univ.image φ) = completions y := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨f, hf⟩ => hf ▸ hmem f, hsurj x⟩
  rw [← hcard, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_coe]

/-- The extended evaluation `T(y)` of a decision tree `T` on a partial input `y` (`main.tex:94`):
the fraction of completions of `y` on which `T` evaluates to `1` (`true`). -/
@[expose] noncomputable def evalProb {n : ℕ} (T : DecisionTree (Fin n) Bool)
    (y : PartialAssignment (Fin n)) : ℝ :=
  (((completions y).filter fun x => T.eval x = true).card : ℝ) / ((completions y).card : ℝ)

/-- `0 ≤ T(y)`. -/
theorem evalProb_nonneg {n : ℕ} (T : DecisionTree (Fin n) Bool)
    (y : PartialAssignment (Fin n)) : 0 ≤ evalProb T y := by
  unfold evalProb
  positivity

/-- `T(y) ≤ 1`. -/
theorem evalProb_le_one {n : ℕ} (T : DecisionTree (Fin n) Bool)
    (y : PartialAssignment (Fin n)) : evalProb T y ≤ 1 := by
  unfold evalProb
  have hpos : (0 : ℝ) < (completions y).card := Nat.cast_pos.2 (card_completions_pos y)
  rw [div_le_one hpos]
  exact_mod_cast Finset.card_filter_le (completions y) _

/-- Evaluating on a complete input `x` (seen as `fun i => some (x i)`) gives `1` if `T.eval x`
and `0` otherwise. -/
theorem evalProb_some {n : ℕ} (T : DecisionTree (Fin n) Bool) (x : Fin n → Bool) :
    evalProb T (fun i => some (x i)) = if T.eval x = true then 1 else 0 := by
  have hcomp : completions (fun i => some (x i)) = {x} := by
    ext z
    simp only [completions, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      Consistent, Option.some.injEq]
    exact ⟨fun h => funext fun i => h i (x i) rfl, fun h i b hb => hb ▸ congrFun h i⟩
  unfold evalProb
  rw [hcomp]
  cases h : T.eval x <;> simp [Finset.filter_singleton, h]

/-- `evalProb (.leaf b) y = if b then 1 else 0`. -/
theorem evalProb_leaf {n : ℕ} (b : Bool) (y : PartialAssignment (Fin n)) :
    evalProb (.leaf b) y = if b then 1 else 0 := by
  unfold evalProb
  have hpos : (0 : ℝ) < (completions y).card := Nat.cast_pos.2 (card_completions_pos y)
  cases b
  · simp [DecisionTree.eval]
  · simp [DecisionTree.eval, div_self hpos.ne']

/-- Clearing the denominator in `evalProb T y`. -/
theorem evalProb_mul_card_completions {n : ℕ} (T : DecisionTree (Fin n) Bool)
    (y : PartialAssignment (Fin n)) :
    evalProb T y * ((completions y).card : ℝ) =
      (((completions y).filter fun x => T.eval x = true).card : ℝ) := by
  unfold evalProb
  have hpos : ((completions y).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (card_completions_pos y).ne'
  exact div_mul_cancel₀ _ hpos

/-- `evalProb T y = r` iff the accepting-completion count equals `r * (completions y).card`. -/
theorem evalProb_eq_iff {n : ℕ} (T : DecisionTree (Fin n) Bool)
    (y : PartialAssignment (Fin n)) (r : ℝ) :
    evalProb T y = r ↔
      (((completions y).filter fun x => T.eval x = true).card : ℝ) =
        r * ((completions y).card : ℝ) := by
  unfold evalProb
  have hpos : ((completions y).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (card_completions_pos y).ne'
  exact div_eq_iff hpos

/-- A coordinate PMF matching a partial input `y`: point mass at `b` if `y i = some b`, and uniform
on `Bool` if `y i = none`. -/
@[expose] noncomputable def coordPMF (o : Option Bool) : PMF Bool :=
  match o with
  | some b => PMF.pure b
  | none => PMF.uniformOfFintype Bool

/-- The independent random completion distribution of a partial input `y` (`main.tex:96`). -/
@[expose] noncomputable def completionPMF {n : ℕ} (y : PartialAssignment (Fin n)) :
    PMF (Fin n → Bool) :=
  PMF.pi fun i => coordPMF (y i)

/-- The support of `completionPMF y` is exactly `completions y`. -/
theorem completionPMF_apply {n : ℕ} (y : PartialAssignment (Fin n)) (x : Fin n → Bool) :
    completionPMF y x =
      if Consistent x y then (((completions y).card : ENNReal)⁻¹) else 0 := by
  classical
  have hprod : completionPMF y x = ∏ i : Fin n, coordPMF (y i) (x i) :=
    PMF.pi_apply (fun i => coordPMF (y i)) x
  rw [hprod]
  by_cases hx : Consistent x y
  · rw [ite_eq_left hx, card_completions_eq_two_pow]
    have hsplit : ∏ i : Fin n, coordPMF (y i) (x i) =
        (∏ i ∈ Finset.univ.filter (fun i : Fin n => y i = none), (2 : ENNReal)⁻¹) *
        (∏ i ∈ Finset.univ.filter (fun i : Fin n => ¬(y i = none)), (1 : ENNReal)) := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin n => y i = none)]
      congr 1
      · refine Finset.prod_congr rfl fun i hi => ?_
        have hnone : y i = none := (Finset.mem_filter.1 hi).2
        simp [coordPMF, hnone]
      · refine Finset.prod_congr rfl fun i hi => ?_
        have hne : y i ≠ none := (Finset.mem_filter.1 hi).2
        cases hy : y i with
        | none => exact absurd hy hne
        | some b =>
          have hxb : x i = b := hx i b hy
          simp [coordPMF, hxb]
    rw [hsplit, Finset.prod_const_one, mul_one, Finset.prod_const, Nat.cast_pow, Nat.cast_ofNat,
      ENNReal.inv_pow]
  · rw [ite_eq_right hx]
    simp only [Consistent, not_forall] at hx
    obtain ⟨i, b, hy, hxb⟩ := hx
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    simp [coordPMF, hy, hxb]

/-- `evalProb T y` equals the probability that a random completion `z ~ completionPMF y`
satisfies `T.eval z = true` (`main.tex:96`). -/
theorem evalProb_eq_completionPMF {n : ℕ} (T : DecisionTree (Fin n) Bool)
    (y : PartialAssignment (Fin n)) :
    evalProb T y =
      ((completionPMF y).toOuterMeasure {x | T.eval x = true}).toReal := by
  classical
  rw [PMF.toOuterMeasure_toReal_eq_sum_ite]
  simp_rw [mul_ite, mul_one, mul_zero]
  have hsum : ∑ x : Fin n → Bool,
        (if x ∈ {z | T.eval z = true} then (completionPMF y x).toReal else 0) =
      ∑ x ∈ (completions y).filter (fun z => T.eval z = true),
        (((completions y).card : ℝ)⁻¹) := by
    rw [← Finset.sum_filter]
    trans ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => T.eval x = true),
        (if Consistent x y then (((completions y).card : ℝ)⁻¹) else 0)
    · refine Finset.sum_congr rfl fun x _ => ?_
      rw [completionPMF_apply]
      by_cases hx : Consistent x y <;> simp [hx]
    · rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.filter_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext x; simp [completions, and_comm]
  rw [hsum, Finset.sum_const, nsmul_eq_mul, ← div_eq_mul_inv]
  rfl

/-- A subset `S : Finset (Fin n)` is a `δ`-sufficient reason for `x` under `T` (`\label{suff}`,
`main.tex:98-102`). -/
@[expose] def IsSufficientReason {n : ℕ} (T : DecisionTree (Fin n) Bool) (x : Fin n → Bool)
    (δ : ℝ) (S : Finset (Fin n)) : Prop :=
  δ ≤ (((Finset.univ.filter fun z : Fin n → Bool =>
          (∀ i ∈ S, z i = x i) ∧ T.eval z = T.eval x).card : ℝ) /
        ((Finset.univ.filter fun z : Fin n → Bool => ∀ i ∈ S, z i = x i).card : ℝ))

/-- Monotonicity of `IsSufficientReason` in the threshold `δ`. -/
theorem IsSufficientReason.mono {n : ℕ} {T : DecisionTree (Fin n) Bool} {x : Fin n → Bool}
    {δ₁ δ₂ : ℝ} {S : Finset (Fin n)} (h : IsSufficientReason T x δ₂ S) (hle : δ₁ ≤ δ₂) :
    IsSufficientReason T x δ₁ S :=
  hle.trans h

/-- The partial input fixing coordinates in `S` to `x` and leaving coordinates outside `S`
undefined. -/
@[expose] def restrictToSet {n : ℕ} (x : Fin n → Bool) (S : Finset (Fin n)) :
    PartialAssignment (Fin n) :=
  fun i => if i ∈ S then some (x i) else none

@[simp]
theorem restrictToSet_of_mem {n : ℕ} (x : Fin n → Bool) {S : Finset (Fin n)} {i : Fin n}
    (hi : i ∈ S) : restrictToSet x S i = some (x i) :=
  ite_eq_left hi

@[simp]
theorem restrictToSet_of_not_mem {n : ℕ} (x : Fin n → Bool) {S : Finset (Fin n)} {i : Fin n}
    (hi : i ∉ S) : restrictToSet x S i = none :=
  ite_eq_right hi

@[simp]
theorem restrictToSet_eq_none_iff {n : ℕ} (x : Fin n → Bool) (S : Finset (Fin n)) (i : Fin n) :
    restrictToSet x S i = none ↔ i ∉ S := by
  by_cases hi : i ∈ S <;> simp [restrictToSet, hi]

theorem restrictToSet_eq_some_iff {n : ℕ} (x : Fin n → Bool) (S : Finset (Fin n)) (i : Fin n)
    (b : Bool) : restrictToSet x S i = some b ↔ i ∈ S ∧ x i = b := by
  by_cases hi : i ∈ S <;> simp [restrictToSet, hi, eq_comm]

theorem isOneBot_restrictToSet_true {n : ℕ} (S : Finset (Fin n)) :
    IsOneBot (restrictToSet (fun _ => true) S) := fun i => by
  by_cases hi : i ∈ S <;> simp [restrictToSet, hi]

/-- Completions of `restrictToSet x S` are exactly the inputs agreeing with `x` on `S`. -/
theorem completions_restrictToSet {n : ℕ} (x : Fin n → Bool) (S : Finset (Fin n)) :
    completions (restrictToSet x S) =
      Finset.univ.filter fun z : Fin n → Bool => ∀ i ∈ S, z i = x i := by
  ext z
  unfold completions
  rw [Finset.mem_filter, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, Consistent, restrictToSet]
  constructor
  · intro h i hi
    exact h i (x i) (ite_eq_left hi)
  · intro h i b hb
    by_cases hi : i ∈ S
    · rw [ite_eq_left hi] at hb
      cases hb
      exact h i hi
    · rw [ite_eq_right hi] at hb
      cases hb

/-- When `T.eval x = true`, `S` is a `δ`-sufficient reason for `x` under `T` iff
`δ ≤ evalProb T (restrictToSet x S)`. -/
theorem isSufficientReason_iff_evalProb {n : ℕ} {T : DecisionTree (Fin n) Bool}
    {x : Fin n → Bool} (hx : T.eval x = true) {δ : ℝ} {S : Finset (Fin n)} :
    IsSufficientReason T x δ S ↔ δ ≤ evalProb T (restrictToSet x S) := by
  unfold IsSufficientReason evalProb
  rw [completions_restrictToSet, Finset.filter_filter, hx]

/-- Probabilistic characterization of `δ`-sufficient reasons (`main.tex:103`). -/
theorem isSufficientReason_iff_completionPMF {n : ℕ} {T : DecisionTree (Fin n) Bool}
    {x : Fin n → Bool} (hx : T.eval x = true) {δ : ℝ} {S : Finset (Fin n)} :
    IsSufficientReason T x δ S ↔
      δ ≤ ((completionPMF (restrictToSet x S)).toOuterMeasure {z | T.eval z = true}).toReal := by
  rw [isSufficientReason_iff_evalProb hx, evalProb_eq_completionPMF]

/-! ### Proposition `\label{hoe}`: Hoeffding's inequality for independent Bernoulli variables -/

/-- **Proposition `\label{hoe}` (Hoeffding's inequality, upper tail, `main.tex:106-110`)**:
for independent Bernoulli random variables `X₁, …, Xₙ` (represented by `p : Fin n → PMF Bool`
with `Sₙ = ∑ i, (if Xᵢ then 1 else 0)`), for every `δ > 0`,
`Pr[Sₙ / n ≥ E[Sₙ] / n + δ] ≤ exp(-2 δ² n)`. -/
theorem hoeffding_bernoulli_upper {n : ℕ} (p : Fin n → PMF Bool) {δ : ℝ} (hδ : 0 < δ) :
    ((PMF.pi p).toOuterMeasure
      {ω : Fin n → Bool |
        (∑ i : Fin n, if ω i then (1 : ℝ) else 0) / (n : ℝ) ≥
          (∑ i : Fin n, (p i true).toReal) / (n : ℝ) + δ}).toReal ≤
      Real.exp (-2 * δ ^ 2 * (n : ℝ)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hemp : {ω : Fin 0 → Bool |
        (∑ i : Fin 0, if ω i then (1 : ℝ) else 0) / ((0 : ℕ) : ℝ) ≥
          (∑ i : Fin 0, (p i true).toReal) / ((0 : ℕ) : ℝ) + δ} = ∅ := by
      ext ω
      simp only [Finset.univ_eq_empty, Finset.sum_empty, CharP.cast_eq_zero, zero_div, zero_add,
        ge_iff_le, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      exact hδ
    rw [hemp]
    simp
  · have hnR : (0 : ℝ) < n := Nat.cast_pos.2 hn
    have hscore : ∀ (i : Fin n) (b : Bool), b ∈ (p i).support →
        (if b then (1 : ℝ) else 0) ∈ Set.Icc (0 : ℝ) 1 := by
      intro i b _; cases b <;> simp
    have h := PMF.pi_sum_ge_mean_add_card_mul p (fun _ b => if b then (1 : ℝ) else 0) hscore
      hδ.le
    have hmean : ∀ i : Fin n,
        ∑ a : Bool, (p i a).toReal * (if a then (1 : ℝ) else 0) = (p i true).toReal := by
      intro i
      simp
    simp_rw [hmean, Fintype.card_fin] at h
    have hev : {ω : Fin n → Bool |
          (∑ i : Fin n, if ω i then (1 : ℝ) else 0) / (n : ℝ) ≥
            (∑ i : Fin n, (p i true).toReal) / (n : ℝ) + δ} =
        {ω : Fin n → Bool |
          (∑ i : Fin n, (p i true).toReal) + (n : ℝ) * δ ≤
            ∑ i : Fin n, if ω i then (1 : ℝ) else 0} := by
      ext ω
      simp only [Set.mem_ofPred_eq, ge_iff_le]
      rw [← mul_le_mul_iff_left₀ hnR, add_mul, div_mul_cancel₀ _ hnR.ne',
        div_mul_cancel₀ _ hnR.ne', mul_comm δ]
    rw [hev]
    refine h.trans_eq ?_
    congr 1
    ring

/-- **Hoeffding's inequality (lower tail)**: for independent Bernoulli random variables `X₁, …, Xₙ`,
for every `δ > 0`, `Pr[Sₙ / n ≤ E[Sₙ] / n - δ] ≤ exp(-2 δ² n)`. -/
theorem hoeffding_bernoulli_lower {n : ℕ} (p : Fin n → PMF Bool) {δ : ℝ} (hδ : 0 < δ) :
    ((PMF.pi p).toOuterMeasure
      {ω : Fin n → Bool |
        (∑ i : Fin n, if ω i then (1 : ℝ) else 0) / (n : ℝ) ≤
          (∑ i : Fin n, (p i true).toReal) / (n : ℝ) - δ}).toReal ≤
      Real.exp (-2 * δ ^ 2 * (n : ℝ)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hemp : {ω : Fin 0 → Bool |
        (∑ i : Fin 0, if ω i then (1 : ℝ) else 0) / ((0 : ℕ) : ℝ) ≤
          (∑ i : Fin 0, (p i true).toReal) / ((0 : ℕ) : ℝ) - δ} = ∅ := by
      ext ω
      simp only [Finset.univ_eq_empty, Finset.sum_empty, CharP.cast_eq_zero, zero_div, zero_sub,
        Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      linarith
    rw [hemp]
    simp
  · have hnR : (0 : ℝ) < n := Nat.cast_pos.2 hn
    have hscore : ∀ (i : Fin n) (b : Bool), b ∈ (p i).support →
        (if b then (1 : ℝ) else 0) ∈ Set.Icc (0 : ℝ) 1 := by
      intro i b _; cases b <;> simp
    have h := PMF.pi_sum_le_mean_sub_card_mul p (fun _ b => if b then (1 : ℝ) else 0) hscore
      hδ.le
    have hmean : ∀ i : Fin n,
        ∑ a : Bool, (p i a).toReal * (if a then (1 : ℝ) else 0) = (p i true).toReal := by
      intro i
      simp
    simp_rw [hmean, Fintype.card_fin] at h
    have hev : {ω : Fin n → Bool |
          (∑ i : Fin n, if ω i then (1 : ℝ) else 0) / (n : ℝ) ≤
            (∑ i : Fin n, (p i true).toReal) / (n : ℝ) - δ} =
        {ω : Fin n → Bool |
          ∑ i : Fin n, (if ω i then (1 : ℝ) else 0) ≤
            (∑ i : Fin n, (p i true).toReal) - (n : ℝ) * δ} := by
      ext ω
      simp only [Set.mem_ofPred_eq]
      rw [← mul_le_mul_iff_left₀ hnR, sub_mul, div_mul_cancel₀ _ hnR.ne',
        div_mul_cancel₀ _ hnR.ne', mul_comm δ]
    rw [hev]
    refine h.trans_eq ?_
    congr 1
    ring

/-! ### The 1-in-`k` exact hitting set problem (1-in-E`k`HS) -/

/-- An instance of 1-in-E`k`HS: a list of positive clauses, each given by a list of variable
indices. Well-formedness (`IsExactKHS k`) requires every clause to contain `k` distinct
variables. -/
abbrev OneInEKHS := List (List ℕ)

/-- Framing encoding of 1-in-E`k`HS instances as lists of lists of binary natural numbers. -/
@[expose] def encOneInEKHS : OneInEKHS ↪ List Bool :=
  encList (encList encNat)

/-- Number of clauses of `φ` is at most the bit-length of `encOneInEKHS φ`. -/
theorem length_le_encOneInEKHS (φ : OneInEKHS) :
    φ.length ≤ (encOneInEKHS φ).length :=
  SizedListEncoding.length_le (encA := encList encNat) (encL := encList (encList encNat)) φ

/-- Total literal count `φ.flatten.length` is at most `(encOneInEKHS φ).length`. -/
theorem length_flatten_le_encOneInEKHS (φ : OneInEKHS) :
    φ.flatten.length ≤ (encOneInEKHS φ).length := by
  unfold encOneInEKHS
  induction φ with
  | nil => simp
  | cons c cs ih =>
    have hc := SizedListEncoding.length_le (encA := encNat) (encL := encList encNat) c
    simp only [List.flatten_cons, List.length_append, encList_cons, length_frame]
    omega

/-- A 1-in-E`k`HS instance is well-formed of width `k` when every clause has exactly `k` distinct
variables. -/
@[expose] def IsExactKHS (k : ℕ) (φ : OneInEKHS) : Prop :=
  ∀ c ∈ φ, c.length = k ∧ c.Nodup

/-- A clause `c` is satisfied by assignment `α : ℕ → Bool` under 1-in-E`k`HS iff exactly one
variable in `c` is set to `true`. -/
@[expose] def evalOneInClause (α : ℕ → Bool) (c : List ℕ) : Bool :=
  decide (c.countP α = 1)

@[simp]
theorem evalOneInClause_nil (α : ℕ → Bool) : evalOneInClause α [] = false := rfl

theorem evalOneInClause_eq_true_iff (α : ℕ → Bool) (c : List ℕ) :
    evalOneInClause α c = true ↔ c.countP α = 1 :=
  decide_eq_true_iff

theorem evalOneInClause_eq_false_iff (α : ℕ → Bool) (c : List ℕ) :
    evalOneInClause α c = false ↔ c.countP α ≠ 1 :=
  decide_eq_false_iff_not

theorem evalOneInClause_map (α : ℕ → Bool) (f : ℕ → ℕ) (c : List ℕ) :
    evalOneInClause α (c.map f) = evalOneInClause (fun v => α (f v)) c := by
  simp [evalOneInClause, List.countP_map, Function.comp_def]

theorem evalOneInClause_congr {α β : ℕ → Bool} {c : List ℕ} (h : ∀ v ∈ c, α v = β v) :
    evalOneInClause α c = evalOneInClause β c := by
  simp only [evalOneInClause]
  rw [List.countP_congr fun v hv => by rw [h v hv]]

/-- Number of clauses in `φ` satisfied by `α`. -/
@[expose] def countSatOneIn (φ : OneInEKHS) (α : ℕ → Bool) : ℕ :=
  φ.countP (evalOneInClause α)

@[simp]
theorem countSatOneIn_nil (α : ℕ → Bool) : countSatOneIn [] α = 0 := rfl

theorem countSatOneIn_flatMap {β : Type*} (l : List β) (f : β → OneInEKHS) (α : ℕ → Bool) :
    countSatOneIn (l.flatMap f) α = (l.map fun x => countSatOneIn (f x) α).sum := by
  simp [countSatOneIn, List.countP_flatMap, Function.comp_def]

theorem countSatOneIn_map {β : Type*} (l : List β) (f : β → List ℕ) (α : ℕ → Bool) :
    countSatOneIn (l.map f) α = l.countP (fun x => evalOneInClause α (f x)) := by
  simp [countSatOneIn, List.countP_map, Function.comp_def]

theorem countSatOneIn_le_length (φ : OneInEKHS) (α : ℕ → Bool) :
    countSatOneIn φ α ≤ φ.length :=
  List.countP_le_length

theorem countSatOneIn_eq_length_iff (φ : OneInEKHS) (α : ℕ → Bool) :
    countSatOneIn φ α = φ.length ↔ ∀ c ∈ φ, evalOneInClause α c = true :=
  List.countP_eq_length

theorem countSatOneIn_add_countP_not (φ : OneInEKHS) (α : ℕ → Bool) :
    countSatOneIn φ α + φ.countP (fun c => !evalOneInClause α c) = φ.length := by
  unfold countSatOneIn
  have htot := List.length_eq_countP_add_countP (evalOneInClause α) (l := φ)
  have hneg : (fun c => decide ¬evalOneInClause α c = true) = (fun c => !evalOneInClause α c) :=
    funext fun _ => by simp
  rw [hneg] at htot
  exact htot.symm

/-- `φ` is satisfiable as a 1-in-E`k`HS instance when some assignment satisfies every clause. -/
@[expose] def SatisfiableOneIn (φ : OneInEKHS) : Prop :=
  ∃ α : ℕ → Bool, ∀ c ∈ φ, evalOneInClause α c = true

/-- Fraction of clauses of `φ` satisfied by `α` (0 if `φ` is empty). -/
@[expose] noncomputable def satFracOneIn (φ : OneInEKHS) (α : ℕ → Bool) : ℝ :=
  (countSatOneIn φ α : ℝ) / (φ.length : ℝ)

@[simp]
theorem satFracOneIn_nil (α : ℕ → Bool) : satFracOneIn [] α = 0 := by
  simp [satFracOneIn]

theorem satFracOneIn_eq_iff {φ : OneInEKHS} (hne : φ ≠ []) (α : ℕ → Bool) (r : ℝ) :
    satFracOneIn φ α = r ↔ (countSatOneIn φ α : ℝ) = r * (φ.length : ℝ) := by
  unfold satFracOneIn
  have hm : (φ.length : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (List.length_pos_of_ne_nil hne).ne'
  exact div_eq_iff hm

theorem satFracOneIn_le_iff {φ : OneInEKHS} (hne : φ ≠ []) (α : ℕ → Bool) (r : ℝ) :
    satFracOneIn φ α ≤ r ↔ (countSatOneIn φ α : ℝ) ≤ r * (φ.length : ℝ) := by
  unfold satFracOneIn
  have hm : (0 : ℝ) < φ.length := Nat.cast_pos.2 (List.length_pos_of_ne_nil hne)
  exact div_le_iff₀ hm

theorem lt_satFracOneIn_iff {φ : OneInEKHS} (hne : φ ≠ []) (α : ℕ → Bool) (r : ℝ) :
    r < satFracOneIn φ α ↔ r * (φ.length : ℝ) < (countSatOneIn φ α : ℝ) := by
  unfold satFracOneIn
  have hm : (0 : ℝ) < φ.length := Nat.cast_pos.2 (List.length_pos_of_ne_nil hne)
  exact lt_div_iff₀ hm

theorem satFracOneIn_congr {φ₁ φ₂ : OneInEKHS} {α₁ α₂ : ℕ → Bool}
    (hc : countSatOneIn φ₁ α₁ = countSatOneIn φ₂ α₂) (hl : φ₁.length = φ₂.length) :
    satFracOneIn φ₁ α₁ = satFracOneIn φ₂ α₂ := by
  simp only [satFracOneIn, hc, hl]

/-- Maximum fraction of clauses of `φ` satisfiable by any assignment (1 if `φ` is empty). -/
@[expose] noncomputable def maxSatFracOneIn (φ : OneInEKHS) : ℝ :=
  if φ = [] then 1 else ⨆ α : ℕ → Bool, satFracOneIn φ α

/-- `satFracOneIn φ α ≤ 1`. -/
theorem satFracOneIn_le_one (φ : OneInEKHS) (α : ℕ → Bool) :
    satFracOneIn φ α ≤ 1 := by
  unfold satFracOneIn countSatOneIn
  rcases Nat.eq_zero_or_pos φ.length with h0 | hpos
  · simp [h0]
  · rw [div_le_one (Nat.cast_pos.2 hpos)]
    exact_mod_cast List.countP_le_length

/-- `maxSatFracOneIn φ ≤ 1`. -/
theorem maxSatFracOneIn_le_one (φ : OneInEKHS) : maxSatFracOneIn φ ≤ 1 := by
  unfold maxSatFracOneIn
  split_ifs with h
  · exact le_rfl
  · refine ciSup_le fun α => satFracOneIn_le_one φ α

/-- A satisfiable instance has `maxSatFracOneIn φ = 1`. -/
theorem maxSatFracOneIn_eq_one_of_satisfiable {φ : OneInEKHS} (h : SatisfiableOneIn φ) :
    maxSatFracOneIn φ = 1 := by
  refine le_antisymm (maxSatFracOneIn_le_one φ) ?_
  unfold maxSatFracOneIn
  split_ifs with hemp
  · exact le_rfl
  · obtain ⟨α, hα⟩ := h
    have hsat : satFracOneIn φ α = 1 := by
      unfold satFracOneIn countSatOneIn
      rw [List.countP_eq_length.2 hα,
        div_self (Nat.cast_ne_zero.2 (List.length_pos_of_ne_nil hemp).ne')]
    have hbdd : BddAbove (Set.range (satFracOneIn φ)) :=
      ⟨1, by rintro _ ⟨β, rfl⟩; exact satFracOneIn_le_one φ β⟩
    exact hsat.symm.le.trans (le_ciSup hbdd α)

/-- If every assignment satisfies at most a fraction `s` of clauses of a nonempty `φ`, then
`maxSatFracOneIn φ ≤ s`. -/
theorem maxSatFracOneIn_le_of_forall {φ : OneInEKHS} (hne : φ ≠ []) {s : ℝ}
    (h : ∀ α : ℕ → Bool, satFracOneIn φ α ≤ s) : maxSatFracOneIn φ ≤ s := by
  unfold maxSatFracOneIn
  rw [ite_eq_right hne]
  exact ciSup_le h

/-- The gap promise problem for 1-in-E`k`HS with completeness `1` and soundness `s`
(`main.tex:184-185`): distinguish satisfiable instances of width `k` from instances of width `k`
where every assignment satisfies at most a fraction `s` of clauses. -/
@[expose] noncomputable def GapOneInEKHS (k : ℕ) (s : ℝ) : PromiseProblem OneInEKHS :=
  (PromiseProblem.gapMax maxSatFracOneIn (fun _ => 1) (fun _ => s)).restrict
    {φ | IsExactKHS k φ}

/-- Yes-instances of `GapOneInEKHS k s` when `s < 1` and `k ≥ 1`: satisfiable width-`k`
instances. -/
theorem mem_yes_GapOneInEKHS_of_satisfiable {k : ℕ} {s : ℝ} {φ : OneInEKHS}
    (hk : IsExactKHS k φ) (hsat : SatisfiableOneIn φ) :
    φ ∈ (GapOneInEKHS k s).yes := by
  simp only [GapOneInEKHS, PromiseProblem.yes_restrict, Set.mem_inter_iff,
    PromiseProblem.mem_yes_gapMax, Set.mem_ofPred_eq]
  exact ⟨le_of_eq (maxSatFracOneIn_eq_one_of_satisfiable hsat).symm, hk⟩

/-- No-instances of `GapOneInEKHS k s` for `s < 1`: nonempty width-`k` instances where no
assignment satisfies more than a fraction `s` of clauses. -/
theorem mem_no_GapOneInEKHS_of_forall {k : ℕ} {s : ℝ} (hs : s < 1) {φ : OneInEKHS}
    (hk : IsExactKHS k φ) (hne : φ ≠ []) (h : ∀ α : ℕ → Bool, satFracOneIn φ α ≤ s) :
    φ ∈ (GapOneInEKHS k s).no := by
  simp only [GapOneInEKHS, PromiseProblem.no_restrict, Set.mem_inter_iff,
    PromiseProblem.mem_no_gapMax_of_lt (c := fun _ => (1 : ℝ)) (s := fun _ => s) hs,
    Set.mem_ofPred_eq]
  exact ⟨maxSatFracOneIn_le_of_forall hne h, hk⟩

/-- Extracting the clause bound from membership in `(GapOneInEKHS k s).no`. -/
theorem satFracOneIn_le_of_mem_no_GapOneInEKHS {k : ℕ} {s : ℝ} (hs : s < 1) {φ : OneInEKHS}
    (h : φ ∈ (GapOneInEKHS k s).no) (α : ℕ → Bool) :
    satFracOneIn φ α ≤ s := by
  simp only [GapOneInEKHS, PromiseProblem.no_restrict, Set.mem_inter_iff,
    PromiseProblem.mem_no_gapMax_of_lt (c := fun _ => (1 : ℝ)) (s := fun _ => s) hs,
    Set.mem_ofPred_eq] at h
  have hne : φ ≠ [] := by
    intro hemp
    rw [hemp, maxSatFracOneIn, ite_eq_left rfl] at h
    linarith
  have hbdd : BddAbove (Set.range (satFracOneIn φ)) :=
    ⟨1, by rintro _ ⟨β, rfl⟩; exact satFracOneIn_le_one φ β⟩
  have hle : satFracOneIn φ α ≤ maxSatFracOneIn φ := by
    rw [maxSatFracOneIn, ite_eq_right hne]
    exact le_ciSup hbdd α
  exact hle.trans h.1

/-- Every no-instance of `GapOneInEKHS k s` (`s < 1`) is nonempty. -/
theorem ne_nil_of_mem_no_GapOneInEKHS {k : ℕ} {s : ℝ} (hs : s < 1) {φ : OneInEKHS}
    (h : φ ∈ (GapOneInEKHS k s).no) : φ ≠ [] := by
  simp only [GapOneInEKHS, PromiseProblem.no_restrict, Set.mem_inter_iff,
    PromiseProblem.mem_no_gapMax_of_lt (c := fun _ => (1 : ℝ)) (s := fun _ => s) hs,
    Set.mem_ofPred_eq] at h
  intro hemp
  rw [hemp, maxSatFracOneIn, ite_eq_left rfl] at h
  linarith

/-- Extracting well-formedness and satisfiability from membership in `(GapOneInEKHS k s).yes`. -/
theorem satisfiableOneIn_of_mem_yes_GapOneInEKHS {k : ℕ} {s : ℝ} {φ : OneInEKHS}
    (h : φ ∈ (GapOneInEKHS k s).yes) : IsExactKHS k φ ∧ (φ ≠ [] → SatisfiableOneIn φ) := by
  simp only [GapOneInEKHS, PromiseProblem.yes_restrict, Set.mem_inter_iff,
    PromiseProblem.mem_yes_gapMax, Set.mem_ofPred_eq] at h
  refine ⟨h.2, fun hne => ?_⟩
  have hsup : 1 ≤ ⨆ α : ℕ → Bool, satFracOneIn φ α := by
    have := h.1
    rwa [maxSatFracOneIn, ite_eq_right hne] at this
  have hm : 0 < φ.length := List.length_pos_of_ne_nil hne
  have hmR : (0 : ℝ) < φ.length := Nat.cast_pos.2 hm
  have hlt : 1 - 1 / (2 * (φ.length : ℝ)) < ⨆ α : ℕ → Bool, satFracOneIn φ α := by
    have : 0 < 1 / (2 * (φ.length : ℝ)) := by positivity
    linarith
  have hbdd : BddAbove (Set.range (satFracOneIn φ)) :=
    ⟨1, by rintro _ ⟨β, rfl⟩; exact satFracOneIn_le_one φ β⟩
  obtain ⟨α, hα⟩ := (lt_ciSup_iff hbdd).1 hlt
  refine ⟨α, ?_⟩
  rw [lt_satFracOneIn_iff hne] at hα
  have hmul : (φ.length : ℝ) - 1 / 2 < (countSatOneIn φ α : ℝ) := by
    have : (1 - 1 / (2 * (φ.length : ℝ))) * (φ.length : ℝ) = (φ.length : ℝ) - 1 / 2 := by
      field_simp [hmR.ne']
    linarith
  have hcnt_gt : ¬(countSatOneIn φ α < φ.length) := by
    intro hlt_nat
    have hle : countSatOneIn φ α + 1 ≤ φ.length := hlt_nat
    have hR : (countSatOneIn φ α : ℝ) + 1 ≤ (φ.length : ℝ) := by exact_mod_cast hle
    linarith
  have hcnt_le : countSatOneIn φ α ≤ φ.length := countSatOneIn_le_length φ α
  exact (countSatOneIn_eq_length_iff φ α).1 (by omega)

end Papers.arxiv_2304_02781
