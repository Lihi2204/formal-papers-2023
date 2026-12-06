module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hunjae "Timothy" Lee, Corey Clark, "Blind
   Evaluation Framework for Fully Homomorphic Encryption and Privacy-Preserving Machine
   Learning", arXiv:2310.13140, https://arxiv.org/abs/2310.13140. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_13140.FHE
public import CslibFrontier.Computability.Circuit.Boolean.Comparison
public import CslibFrontier.Foundations.Data.BitString.BitVec
import CslibFrontier.Computability.Circuit.CompositionDepth
import CslibFrontier.Computability.Circuit.Boolean.Simps
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Blind Evaluation Framework Primitives: Comparison, Selection, and Ordering

Formalizes Sections 3.1--3.3 (Algorithms 1--4, `main.tex:155-290`) of Lee and Clark
(`arXiv:2310.13140`) over Boolean circuits (`Cslib.Circuits.Circuit`) and fixed-key
bootstrapped FHE (`Cslib.Crypto.Homomorphic.FixedKey.scheme`).

## Main definitions

* `Papers.arxiv_2310_13140.blindComparison2BitCircuit`: exact 2-bit circuit of Algorithm 1
  (`algo:blindcomparison`, `main.tex:178-200`).
* `Papers.arxiv_2310_13140.blindComparisonCircuit`,
  `Papers.arxiv_2310_13140.blindComparisonGeLtCircuit`: general `m`-bit `(gt, lte)` and
  `(ge, lt)` comparison circuits built on `Cslib.Circuits.Boolean.leCircuit`.
* `Papers.arxiv_2310_13140.blindSelectionCircuit`,
  `Papers.arxiv_2310_13140.blindSelectionPairCircuit`,
  `Papers.arxiv_2310_13140.blindBranchIncDecCircuit`: bitwise and arithmetic blind selection
  (Algorithms 2--3, `algo:condBranching`, `algo:blindselection`, `main.tex:209-246`).
* `Papers.arxiv_2310_13140.addBitCircuit`, `Papers.arxiv_2310_13140.addCircuit`,
  `Papers.arxiv_2310_13140.incCircuit`, `Papers.arxiv_2310_13140.decCircuit`: ripple-carry
  Boolean arithmetic building blocks for Algorithm 3 and masked decision-tree counting.
* `Papers.arxiv_2310_13140.blindOrderingKeyedCircuit`,
  `Papers.arxiv_2310_13140.blindOrderingCircuit`: repaired simultaneous `(gt, lte)` blind
  ordering circuits for keyed and unkeyed words (Algorithm 4, `algo:swapping`,
  `main.tex:271-289`).
* `Papers.arxiv_2310_13140.blindOrderingLiteralInPlace`,
  `Papers.arxiv_2310_13140.blindOrderingStrictLt`: literal models of the two pseudocode
  discrepancies in Algorithm 4.

## Main results

* `Papers.arxiv_2310_13140.eval_blindComparison2BitCircuit`,
  `Papers.arxiv_2310_13140.eval_blindComparisonCircuit`,
  `Papers.arxiv_2310_13140.size_blindComparisonCircuit`: exact correctness and linear `5m + 2`
  gate count for blind comparison, plus non-interactive FHE evaluation (`blindComparison_fhe`).
* `Papers.arxiv_2310_13140.blindSelectionArith_eq_conventionalBranch`,
  `Papers.arxiv_2310_13140.eval_blindBranchIncDecCircuit`: exact equivalence of Algorithms 2
  and 3 (both ring-level and Boolean circuit-level) and FHE correctness.
* `Papers.arxiv_2310_13140.blindOrdering_inplace_counterexample`,
  `Papers.arxiv_2310_13140.blindOrdering_strict_lt_counterexample`: compiling counterexamples
  under standard Lean axioms showing that literal in-place mutation destroys `A` when `A < B`
  and strict `(gt, lt)` flags zero out equal nonzero inputs.
* `Papers.arxiv_2310_13140.eval_blindOrderingKeyedCircuit_asc`,
  `Papers.arxiv_2310_13140.eval_blindOrderingKeyedCircuit_desc`,
  `Papers.arxiv_2310_13140.size_blindOrderingKeyedCircuit`,
  `Papers.arxiv_2310_13140.blindOrdering_fhe`: exact correctness, multiset preservation,
  linear gate count, and zero-IRDE FHE evaluation of repaired blind ordering.
-/

public section

namespace Papers.arxiv_2310_13140

open Cslib Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean
open Cslib.Crypto.Homomorphic Cslib.Probability

private lemma decide_le_eq_not_decide_lt {α : Type*} [LinearOrder α] (a b : α) :
    decide (a ≤ b) = !decide (b < a) := by
  apply Bool.eq_iff_iff.mpr
  simp [not_lt]

private lemma not_decide_le_eq_decide_lt {α : Type*} [LinearOrder α] (a b : α) :
    (!decide (a ≤ b)) = decide (b < a) := by
  by_cases h : a ≤ b
  · simp [h, not_lt.mpr h]
  · simp [h, not_le.mp h]

private lemma add_two_mul_mod_two_mul (r q M : ℕ) (hr : r < 2) :
    (r + 2 * q) % (2 * M) = r + 2 * (q % M) := by
  by_cases hM : M = 0
  · subst hM
    simp
  · have hdiv : q = M * (q / M) + q % M := (Nat.div_add_mod q M).symm
    have hmod : q % M < M := Nat.mod_lt q (by omega)
    have h1 : r + 2 * q = 2 * M * (q / M) + (r + 2 * (q % M)) := by
      conv_lhs => rw [hdiv]
      ring
    rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]

/-! ### Section 3.1: Blind Comparison (Algorithm 1) -/

/-- Exact DNF formula for `gt` in Algorithm 1 (`main.tex:188-189`) on 2-bit LSB-first words
`A = (a₀, a₁)` and `B = (b₀, b₁)`:
`(a₁ ∧ ¬b₁) ∨ (a₀ ∧ ¬b₁ ∧ ¬b₀) ∨ (a₁ ∧ a₀ ∧ ¬b₀)`. -/
def blindComp2GtFormula : Formula Boolean.signature (2 + 2) :=
  let a₀ : Formula Boolean.signature (2 + 2) := .input (Fin.castAdd 2 0)
  let a₁ : Formula Boolean.signature (2 + 2) := .input (Fin.castAdd 2 1)
  let b₀ : Formula Boolean.signature (2 + 2) := .input (Fin.natAdd 2 0)
  let b₁ : Formula Boolean.signature (2 + 2) := .input (Fin.natAdd 2 1)
  (a₁.and b₁.not).or ((a₀.and (b₁.not.and b₀.not)).or (a₁.and (a₀.and b₀.not)))

/-- Exact DNF formula for `lt` in Algorithm 1 (`main.tex:191-192`) on 2-bit LSB-first words:
`(¬a₁ ∧ b₁) ∨ (¬a₀ ∧ b₁ ∧ b₀) ∨ (¬a₁ ∧ ¬a₀ ∧ b₀)`. -/
def blindComp2LtFormula : Formula Boolean.signature (2 + 2) :=
  let a₀ : Formula Boolean.signature (2 + 2) := .input (Fin.castAdd 2 0)
  let a₁ : Formula Boolean.signature (2 + 2) := .input (Fin.castAdd 2 1)
  let b₀ : Formula Boolean.signature (2 + 2) := .input (Fin.natAdd 2 0)
  let b₁ : Formula Boolean.signature (2 + 2) := .input (Fin.natAdd 2 1)
  (a₁.not.and b₁).or ((a₀.not.and (b₁.and b₀)).or (a₁.not.and (a₀.not.and b₀)))

/-- Algorithm 1 (`algo:blindcomparison`, `main.tex:178-200`): exact 2-bit blind comparison
circuit computing `gt`, `lt`, `eq = ¬(gt ∨ lt)`, `lte = lt ∨ eq`, and returning `(gt, lte)`. -/
def blindComparison2BitCircuit : Circuit Boolean.signature (2 + 2) 2 :=
  let stage1 : Circuit Boolean.signature (2 + 2) 2 :=
    blindComp2GtFormula.toCircuit.append blindComp2LtFormula.toCircuit
  let lteFromGtLt : Formula Boolean.signature 2 :=
    (Formula.input (1 : Fin 2)).or
      (((Formula.input (0 : Fin 2)).or (Formula.input (1 : Fin 2))).not)
  let stage2 : Circuit Boolean.signature 2 2 :=
    (Circuit.wiring Boolean.signature (fun _ : Fin 1 => (0 : Fin 2))).append lteFromGtLt.toCircuit
  stage2.comp stage1

private lemma val_equivFin_two (x : BitString 2) :
    (BitString.equivFin 2 x : ℕ) = (x 0).toNat + (x 1).toNat * 2 := by
  have h := BitString.val_equivFin_eq_sum x
  simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, pow_zero, pow_one, mul_one] at h
  exact h

/-- Algorithm 1 (`algo:blindcomparison`, `main.tex:178-200`) computes exact 2-bit `(A > B, A ≤ B)`
on all 2-bit LSB-first words `A, B`. -/
theorem eval_blindComparison2BitCircuit (a b : BitString 2) :
    blindComparison2BitCircuit.eval Boolean.interpretation (Fin.append a b) =
      ![decide (BitString.equivFin 2 b < BitString.equivFin 2 a),
        decide (BitString.equivFin 2 a ≤ BitString.equivFin 2 b)] := by
  have hlt : decide (BitString.equivFin 2 b < BitString.equivFin 2 a) =
      decide ((b 0).toNat + (b 1).toNat * 2 < (a 0).toNat + (a 1).toNat * 2) := by
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, Fin.lt_def, val_equivFin_two]
  have hle : decide (BitString.equivFin 2 a ≤ BitString.equivFin 2 b) =
      decide ((a 0).toNat + (a 1).toNat * 2 ≤ (b 0).toNat + (b 1).toNat * 2) := by
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, Fin.le_def, val_equivFin_two]
  rw [hlt, hle]
  have ha0 : Fin.append a b (Fin.castAdd 2 0) = a 0 := Fin.append_left a b 0
  have ha1 : Fin.append a b (Fin.castAdd 2 1) = a 1 := Fin.append_left a b 1
  have hb0 : Fin.append a b (Fin.natAdd 2 0) = b 0 := Fin.append_right a b 0
  have hb1 : Fin.append a b (Fin.natAdd 2 1) = b 1 := Fin.append_right a b 1
  have hgt_eval : blindComp2GtFormula.eval Boolean.interpretation (Fin.append a b) =
      ((a 1 && !b 1) || ((a 0 && (!b 1 && !b 0)) || (a 1 && (a 0 && !b 0)))) := by
    simp only [circuit_simps, blindComp2GtFormula, ha0, ha1, hb0, hb1]
  have hlt_eval : blindComp2LtFormula.eval Boolean.interpretation (Fin.append a b) =
      ((!a 1 && b 1) || ((!a 0 && (b 1 && b 0)) || (!a 1 && (!a 0 && b 0)))) := by
    simp only [circuit_simps, blindComp2LtFormula, ha0, ha1, hb0, hb1]
  set g : Bool := (a 1 && !b 1) || ((a 0 && (!b 1 && !b 0)) || (a 1 && (a 0 && !b 0)))
  set l : Bool := (!a 1 && b 1) || ((!a 0 && (b 1 && b 0)) || (!a 1 && (!a 0 && b 0)))
  have hs1 : (blindComp2GtFormula.toCircuit.append blindComp2LtFormula.toCircuit).eval
      Boolean.interpretation (Fin.append a b) = ![g, l] := by
    rw [Circuit.eval_append]
    funext k
    fin_cases k
    · change Fin.append _ _ (Fin.castAdd 1 0) = g
      rw [Fin.append_left, Formula.eval_toCircuit, hgt_eval]
    · change Fin.append _ _ (Fin.natAdd 1 0) = l
      rw [Fin.append_right, Formula.eval_toCircuit, hlt_eval]
  funext j
  fin_cases j
  · change (blindComparison2BitCircuit.eval Boolean.interpretation (Fin.append a b))
        (Fin.castAdd 1 (0 : Fin 1)) = _
    unfold blindComparison2BitCircuit
    rw [Circuit.eval_comp, hs1, Circuit.eval_append, Fin.append_left, Circuit.eval_wiring]
    change g = decide ((b 0).toNat + (b 1).toNat * 2 < (a 0).toNat + (a 1).toNat * 2)
    dsimp only [g]
    cases a 0 <;> cases a 1 <;> cases b 0 <;> cases b 1 <;> rfl
  · change (blindComparison2BitCircuit.eval Boolean.interpretation (Fin.append a b))
        (Fin.natAdd 1 (0 : Fin 1)) = _
    unfold blindComparison2BitCircuit
    rw [Circuit.eval_comp, hs1, Circuit.eval_append, Fin.append_right, Formula.eval_toCircuit]
    simp only [circuit_simps, Matrix.cons_val_zero, Matrix.cons_val_one]
    dsimp only [g, l]
    cases a 0 <;> cases a 1 <;> cases b 0 <;> cases b 1 <;> rfl

/-- Exact gate count of the verbatim 2-bit Algorithm 1 circuit: `25` gates. -/
theorem size_blindComparison2BitCircuit : blindComparison2BitCircuit.size = 25 := by
  simp only [circuit_simps, blindComparison2BitCircuit, blindComp2GtFormula, blindComp2LtFormula]

/-- Algorithm 1 outputs complementary Boolean indicators `(gt, lte)` with `lte = !gt`. -/
theorem blindComparison2BitCircuit_complementary (a b : BitString 2) :
    blindComparison2BitCircuit.eval Boolean.interpretation (Fin.append a b) 1 =
      !(blindComparison2BitCircuit.eval Boolean.interpretation (Fin.append a b) 0) := by
  rw [eval_blindComparison2BitCircuit]
  exact decide_le_eq_not_decide_lt _ _

/-- General `m`-bit blind comparison circuit returning `(gt, lte) = (A > B, A ≤ B)` in `5m + 2`
gates, built directly on `Cslib.Circuits.Boolean.leCircuit`. -/
def blindComparisonCircuit (m : ℕ) : Circuit Boolean.signature (m + m) 2 :=
  let negAndId : Circuit Boolean.signature 1 2 :=
    ((Formula.input (0 : Fin 1)).not.toCircuit).append (Circuit.id Boolean.signature 1)
  negAndId.comp (leCircuit m)

/-- General `m`-bit blind comparison computes `(decide (B < A), decide (A ≤ B))`. -/
@[simp] theorem eval_blindComparisonCircuit (m : ℕ) (a b : BitString m) :
    (blindComparisonCircuit m).eval Boolean.interpretation (Fin.append a b) =
      ![decide (BitString.equivFin m b < BitString.equivFin m a),
        decide (BitString.equivFin m a ≤ BitString.equivFin m b)] := by
  funext j
  fin_cases j
  · change ((blindComparisonCircuit m).eval Boolean.interpretation (Fin.append a b))
        (Fin.castAdd 1 (0 : Fin 1)) = _
    simp only [circuit_simps, blindComparisonCircuit, eval_leCircuit, Fin.append_left,
      Function.comp_id]
    exact not_decide_le_eq_decide_lt (BitString.equivFin m a) (BitString.equivFin m b)
  · change ((blindComparisonCircuit m).eval Boolean.interpretation (Fin.append a b))
        (Fin.natAdd 1 (0 : Fin 1)) = _
    simp only [circuit_simps, blindComparisonCircuit, eval_leCircuit, Fin.append_right,
      Function.comp_id]
    rfl

/-- The two outputs of `blindComparisonCircuit` are complementary: `lte = !gt`. -/
theorem blindComparisonCircuit_complementary (m : ℕ) (a b : BitString m) :
    (blindComparisonCircuit m).eval Boolean.interpretation (Fin.append a b) 1 =
      !((blindComparisonCircuit m).eval Boolean.interpretation (Fin.append a b) 0) := by
  rw [eval_blindComparisonCircuit]
  exact decide_le_eq_not_decide_lt _ _

/-- Exact gate count of `m`-bit blind comparison: `5m + 2` (linear in `m`, Table 2). -/
@[simp] theorem size_blindComparisonCircuit (m : ℕ) :
    (blindComparisonCircuit m).size = 5 * m + 2 := by
  simp only [circuit_simps, blindComparisonCircuit, size_leCircuit]

/-- Depth bound of `m`-bit blind comparison: at most `4m + 2`. -/
theorem depth_blindComparisonCircuit_le (m : ℕ) :
    (blindComparisonCircuit m).depth ≤ 4 * m + 2 := by
  circuit_bound [blindComparisonCircuit]

/-- General `m`-bit blind comparison variant returning `(ge, lt) = (A ≥ B, A < B)`, used for
threshold decision-tree comparisons (`x < threshold` vs `x ≥ threshold`, Algorithms 7 & 13). -/
def blindComparisonGeLtCircuit (m : ℕ) : Circuit Boolean.signature (m + m) 2 :=
  let swapWords : Circuit Boolean.signature (m + m) (m + m) :=
    Circuit.wiring Boolean.signature (Fin.addCases (Fin.natAdd m) (Fin.castAdd m))
  let idAndNeg : Circuit Boolean.signature 1 2 :=
    (Circuit.id Boolean.signature 1).append ((Formula.input (0 : Fin 1)).not.toCircuit)
  idAndNeg.comp ((leCircuit m).comp swapWords)

/-- `blindComparisonGeLtCircuit` computes `(decide (B ≤ A), decide (A < B))`. -/
@[simp] theorem eval_blindComparisonGeLtCircuit (m : ℕ) (a b : BitString m) :
    (blindComparisonGeLtCircuit m).eval Boolean.interpretation (Fin.append a b) =
      ![decide (BitString.equivFin m b ≤ BitString.equivFin m a),
        decide (BitString.equivFin m a < BitString.equivFin m b)] := by
  have hswap : Fin.append a b ∘ Fin.addCases (Fin.natAdd m) (Fin.castAdd m) = Fin.append b a := by
    funext j
    cases j using Fin.addCases <;> simp [-Fin.natAdd_eq_addNat]
  funext j
  fin_cases j
  · change ((blindComparisonGeLtCircuit m).eval Boolean.interpretation (Fin.append a b))
        (Fin.castAdd 1 (0 : Fin 1)) = _
    simp only [circuit_simps, blindComparisonGeLtCircuit, hswap, eval_leCircuit, Fin.append_left,
      Function.comp_id]
    rfl
  · change ((blindComparisonGeLtCircuit m).eval Boolean.interpretation (Fin.append a b))
        (Fin.natAdd 1 (0 : Fin 1)) = _
    simp only [circuit_simps, blindComparisonGeLtCircuit, hswap, eval_leCircuit, Fin.append_right,
      Function.comp_id]
    exact not_decide_le_eq_decide_lt (BitString.equivFin m b) (BitString.equivFin m a)

/-- Exact gate count of `blindComparisonGeLtCircuit`: `5m + 2`. -/
@[simp] theorem size_blindComparisonGeLtCircuit (m : ℕ) :
    (blindComparisonGeLtCircuit m).size = 5 * m + 2 := by
  simp only [circuit_simps, blindComparisonGeLtCircuit, size_leCircuit]
  omega

/-- Non-interactive FHE correctness of general `m`-bit blind comparison (zero IRDE rounds). -/
theorem blindComparison_fhe {E : FHEScheme} {secretWidth ciphertextWidth : ℕ → ℕ}
    (D : DecryptionCircuits E secretWidth ciphertextWidth)
    (hE : E.Correct) (hwidth : E.FixedWidth secretWidth ciphertextWidth)
    (hD : Scheme.Bootstrappable D) (n : ℕ) (keys : List Bool × List Bool)
    (hkeys : keys ∈ (ProbComp.eval ((FixedKey.scheme D).keyGen n)).support)
    (m : ℕ) (a b : BitString m) (inputs outputs : List (List Bool))
    (hinputs : (FixedKey.scheme D).EncryptedWires ciphertextWidth n keys.2
      (List.ofFn (Fin.append a b)) inputs)
    (houtputs : outputs ∈
      (ProbComp.eval (blindEvaluate D n keys.1 (blindComparisonCircuit m) inputs)).support) :
    (FixedKey.scheme D).EncryptedWires ciphertextWidth n keys.2
      [decide (BitString.equivFin m b < BitString.equivFin m a),
       decide (BitString.equivFin m a ≤ BitString.equivFin m b)] outputs := by
  have h := blindEvaluate_correct D hE hwidth hD n keys hkeys (blindComparisonCircuit m)
    (Fin.append a b) inputs hinputs outputs houtputs
  rw [eval_blindComparisonCircuit] at h
  simpa only [List.ofFn_succ, List.ofFn_zero, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_succ] using h

/-! ### Section 3.2: Blind Selection and Arithmetic Branching (Algorithms 2 & 3) -/

/-- Section 3.2 (`main.tex:205`): single-bit-controlled `m`-bit blind selection circuit, directly
reusing `Cslib.Circuits.Boolean.muxCircuit`. -/
public abbrev blindSelectionCircuit (m : ℕ) : Circuit Boolean.signature (1 + (m + m)) m :=
  Cslib.Circuits.Boolean.muxCircuit m

/-- Bitwise blind selection selects `a` when `c = true` and `b` when `c = false`. -/
theorem eval_blindSelectionCircuit (m : ℕ) (c : Bool) (a b : BitString m) :
    (blindSelectionCircuit m).eval Boolean.interpretation
      (Fin.append (fun _ : Fin 1 => c) (Fin.append a b)) = if c then a else b :=
  eval_muxCircuit c a b

/-- Exact gate count of `m`-bit blind selection: `3m + 1` (linear in `m`, Table 2). -/
theorem size_blindSelectionCircuit (m : ℕ) : (blindSelectionCircuit m).size = 3 * m + 1 :=
  size_muxCircuit m

/-- Depth bound of `m`-bit blind selection: at most `3`. -/
theorem depth_blindSelectionCircuit_le (m : ℕ) : (blindSelectionCircuit m).depth ≤ 3 :=
  depth_muxCircuit_le m

/-- Bitwise blind selection taking an explicit complementary pair `(gt, lte)` as in Figure 4
(`fig:selection_two`, `main.tex:248-254`): bit `i` is `(gt ∧ a_i) ∨ (lte ∧ b_i)`. -/
def blindSelectionPairCircuit (m : ℕ) : Circuit Boolean.signature (2 + (m + m)) m :=
  Circuit.pi fun i : Fin m =>
    let gt : Formula Boolean.signature (2 + (m + m)) := .input (Fin.castAdd (m + m) 0)
    let lte : Formula Boolean.signature (2 + (m + m)) := .input (Fin.castAdd (m + m) 1)
    let ai : Formula Boolean.signature (2 + (m + m)) :=
      .input (Fin.natAdd 2 (Fin.castAdd m i))
    let bi : Formula Boolean.signature (2 + (m + m)) :=
      .input (Fin.natAdd 2 (Fin.natAdd m i))
    ((gt.and ai).or (lte.and bi)).toCircuit

/-- Explicit bitwise semantics of `blindSelectionPairCircuit` for arbitrary control pair `(g, l)`.
-/
@[simp] theorem eval_blindSelectionPairCircuit (m : ℕ) (g l : Bool) (a b : BitString m) :
    (blindSelectionPairCircuit m).eval Boolean.interpretation
      (Fin.append ![g, l] (Fin.append a b)) = fun i => (g && a i) || (l && b i) := by
  funext i
  simp only [circuit_simps, blindSelectionPairCircuit, Fin.append_left, Fin.append_right,
    Matrix.cons_val_zero, Matrix.cons_val_one]

/-- When `(g, l)` are complementary (`l = !g`), `blindSelectionPairCircuit` selects `a` or `b`. -/
theorem eval_blindSelectionPairCircuit_compl (m : ℕ) (g : Bool) (a b : BitString m) :
    (blindSelectionPairCircuit m).eval Boolean.interpretation
      (Fin.append ![g, !g] (Fin.append a b)) = if g then a else b := by
  rw [eval_blindSelectionPairCircuit]
  funext i
  cases g <;> simp

/-- Exact gate count of `blindSelectionPairCircuit`: `3m`. -/
@[simp] theorem size_blindSelectionPairCircuit (m : ℕ) :
    (blindSelectionPairCircuit m).size = 3 * m := by
  simp only [circuit_simps, blindSelectionPairCircuit, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]
  ring

/-- Depth bound of `blindSelectionPairCircuit`: at most `2`. -/
theorem depth_blindSelectionPairCircuit_le (m : ℕ) :
    (blindSelectionPairCircuit m).depth ≤ 2 := by
  circuit_bound [blindSelectionPairCircuit]

/-- Non-interactive FHE correctness of bitwise blind selection (zero IRDE rounds). -/
theorem blindSelection_fhe {E : FHEScheme} {secretWidth ciphertextWidth : ℕ → ℕ}
    (D : DecryptionCircuits E secretWidth ciphertextWidth)
    (hE : E.Correct) (hwidth : E.FixedWidth secretWidth ciphertextWidth)
    (hD : Scheme.Bootstrappable D) (n : ℕ) (keys : List Bool × List Bool)
    (hkeys : keys ∈ (ProbComp.eval ((FixedKey.scheme D).keyGen n)).support)
    (m : ℕ) (c : Bool) (a b : BitString m) (inputs outputs : List (List Bool))
    (hinputs : (FixedKey.scheme D).EncryptedWires ciphertextWidth n keys.2
      (List.ofFn (Fin.append (fun _ : Fin 1 => c) (Fin.append a b))) inputs)
    (houtputs : outputs ∈
      (ProbComp.eval (blindEvaluate D n keys.1 (blindSelectionCircuit m) inputs)).support) :
    (FixedKey.scheme D).EncryptedWires ciphertextWidth n keys.2
      (List.ofFn (if c then a else b)) outputs := by
  have h := blindEvaluate_correct D hE hwidth hD n keys hkeys (blindSelectionCircuit m)
    (Fin.append (fun _ : Fin 1 => c) (Fin.append a b)) inputs hinputs outputs houtputs
  simpa only [eval_blindSelectionCircuit] using h

/-- Algorithm 2 (`algo:condBranching`, `main.tex:209-223`): conventional conditional branching
updating `var` to `var + 1` if `A > B` and `var - 1` otherwise. -/
def conventionalBranch {R : Type*} [Add R] [Sub R] [One R] {m : ℕ}
    (a b : BitString m) (v : R) : R :=
  if BitString.equivFin m b < BitString.equivFin m a then v + 1 else v - 1

/-- Algorithm 3 (`algo:blindselection`, `main.tex:233-246`): arithmetic blind selection
`gt * (var + 1) + lte * (var - 1)`. -/
def blindSelectionArith {R : Type*} [Ring R] (gt lte : Bool) (v : R) : R :=
  (if gt then (1 : R) else 0) * (v + 1) + (if lte then (1 : R) else 0) * (v - 1)

/-- Exact equivalence of Algorithm 3 (`algo:blindselection`) and Algorithm 2 (`algo:condBranching`)
over any ring `R` when fed the outputs of `blindComparisonCircuit`. -/
theorem blindSelectionArith_eq_conventionalBranch {R : Type*} [Ring R] {m : ℕ}
    (a b : BitString m) (v : R) :
    let cmp := (blindComparisonCircuit m).eval Boolean.interpretation (Fin.append a b)
    blindSelectionArith (cmp 0) (cmp 1) v = conventionalBranch a b v := by
  simp only [eval_blindComparisonCircuit, Matrix.cons_val_zero, Matrix.cons_val_one,
    blindSelectionArith, conventionalBranch]
  by_cases h : BitString.equivFin m b < BitString.equivFin m a
  · have hle : ¬ BitString.equivFin m a ≤ BitString.equivFin m b := not_le.mpr h
    simp [h, hle]
  · have hle : BitString.equivFin m a ≤ BitString.equivFin m b := not_lt.mp h
    simp [h, hle]

/-! ### Ripple-Carry Boolean Arithmetic Circuits (for Algorithm 3 & Masked Counting) -/

/-- Half-adder circuit adding two single bits `(x, y)` and outputting `(sum, carry)`. -/
private def halfAdderCircuit : Circuit Boolean.signature 2 2 :=
  let x : Formula Boolean.signature 2 := .input 0
  let y : Formula Boolean.signature 2 := .input 1
  let sumF : Formula Boolean.signature 2 := (x.and y.not).or (x.not.and y)
  let carryF : Formula Boolean.signature 2 := x.and y
  sumF.toCircuit.append carryF.toCircuit

private lemma eval_halfAdderCircuit (x y : Bool) :
    halfAdderCircuit.eval Boolean.interpretation ![x, y] = ![xor x y, x && y] := by
  funext j
  fin_cases j <;>
    simp only [circuit_simps, halfAdderCircuit] <;>
    cases x <;> cases y <;> rfl

private lemma size_halfAdderCircuit : halfAdderCircuit.size = 6 := rfl

/-- Full-adder circuit adding `(a, b, cin)` and outputting `(sum, cout)`. -/
private def fullAdderCircuit : Circuit Boolean.signature 3 2 :=
  let a : Formula Boolean.signature 3 := .input 0
  let b : Formula Boolean.signature 3 := .input 1
  let abXor : Formula Boolean.signature 3 := (a.and b.not).or (a.not.and b)
  let stage1 : Circuit Boolean.signature 3 3 :=
    abXor.toCircuit.append
      ((Circuit.wiring Boolean.signature (fun _ : Fin 1 => (2 : Fin 3))).append
        (a.and b).toCircuit)
  let p : Formula Boolean.signature 3 := .input 0
  let cin : Formula Boolean.signature 3 := .input 1
  let abAnd : Formula Boolean.signature 3 := .input 2
  let sumF : Formula Boolean.signature 3 := (p.and cin.not).or (p.not.and cin)
  let coutF : Formula Boolean.signature 3 := abAnd.or (p.and cin)
  (sumF.toCircuit.append coutF.toCircuit).comp stage1

private lemma eval_fullAdderCircuit (a b c : Bool) :
    fullAdderCircuit.eval Boolean.interpretation ![a, b, c] =
      ![xor (xor a b) c, (a && b) || (xor a b && c)] := by
  funext j
  fin_cases j <;>
    simp only [circuit_simps, fullAdderCircuit] <;>
    cases a <;> cases b <;> cases c <;> rfl

private lemma size_fullAdderCircuit : fullAdderCircuit.size = 13 := rfl

/-- Add a single carry-in bit `c` to a `w`-bit LSB-first word `v`, outputting the `w`-bit sum
modulo `2^w` (`addBitCircuit w : Circuit signature (1 + w) w`). -/
def addBitCircuit : (w : ℕ) → Circuit Boolean.signature (1 + w) w
  | 0 => Circuit.wiring Boolean.signature Fin.elim0
  | w + 1 =>
    let headPair : Circuit Boolean.signature (1 + (w + 1)) 2 :=
      Circuit.wiring Boolean.signature ![Fin.castAdd (w + 1) 0, Fin.natAdd 1 0]
    let tailWires : Circuit Boolean.signature (1 + (w + 1)) w :=
      Circuit.wiring Boolean.signature fun i => Fin.natAdd 1 i.succ
    let step0 : Circuit Boolean.signature (1 + (w + 1)) (2 + w) :=
      (halfAdderCircuit.comp headPair).append tailWires
    let out0 : Circuit Boolean.signature (2 + w) 1 :=
      Circuit.wiring Boolean.signature (fun _ => Fin.castAdd w 0)
    let feedTail : Circuit Boolean.signature (2 + w) (1 + w) :=
      Circuit.wiring Boolean.signature
        (Fin.addCases (fun _ => Fin.castAdd w 1) (fun i => Fin.natAdd 2 i))
    let rest : Circuit Boolean.signature (2 + w) w := (addBitCircuit w).comp feedTail
    let reorder : Circuit Boolean.signature (1 + w) (w + 1) :=
      Circuit.wiring Boolean.signature
        (Fin.cases (Fin.castAdd w 0) (fun i => Fin.natAdd 1 i))
    reorder.comp ((out0.append rest).comp step0)

/-- Semantics of `addBitCircuit`: exact addition of a single bit `c` to a `w`-bit unsigned word
modulo `2^w`. -/
theorem equivFin_eval_addBitCircuit (w : ℕ) (c : Bool) (v : BitString w) :
    (BitString.equivFin w
      ((addBitCircuit w).eval Boolean.interpretation
        (Fin.append (fun _ : Fin 1 => c) v)) : ℕ) =
      ((BitString.equivFin w v : ℕ) + c.toNat) % 2 ^ w := by
  induction w generalizing c with
  | zero =>
    have h0 := (BitString.equivFin 0
      ((addBitCircuit 0).eval Boolean.interpretation (Fin.append (fun _ : Fin 1 => c) v))).isLt
    omega
  | succ w ih =>
    have hval_v : (BitString.equivFin (w + 1) v : ℕ) =
        (v 0).toNat + 2 * (BitString.equivFin w (Fin.tail v) : ℕ) := by
      conv_lhs => rw [(Fin.cons_self_tail v).symm]
      exact BitString.val_equivFin_cons (v 0) (Fin.tail v)
    have hhead : Fin.append (fun _ : Fin 1 => c) v ∘
        ![Fin.castAdd (w + 1) 0, Fin.natAdd 1 0] = ![c, v 0] := by
      funext j
      fin_cases j <;> simp [-Fin.natAdd_eq_addNat]
    have htail : Fin.append (fun _ : Fin 1 => c) v ∘ (fun i : Fin w => Fin.natAdd 1 i.succ) =
        Fin.tail v := by
      funext i
      simp [Fin.tail, -Fin.natAdd_eq_addNat]
    have hfeed : Fin.append ![xor c (v 0), c && v 0] (Fin.tail v) ∘
        Fin.addCases (fun _ : Fin 1 => Fin.castAdd w (1 : Fin 2)) (fun i => Fin.natAdd 2 i) =
        Fin.append (fun _ : Fin 1 => c && v 0) (Fin.tail v) := by
      funext j
      cases j using Fin.addCases <;> simp [-Fin.natAdd_eq_addNat]
    have heval : (addBitCircuit (w + 1)).eval Boolean.interpretation
        (Fin.append (fun _ : Fin 1 => c) v) =
        Fin.cons (xor c (v 0)) ((addBitCircuit w).eval Boolean.interpretation
          (Fin.append (fun _ : Fin 1 => c && v 0) (Fin.tail v))) := by
      funext j
      cases j using Fin.cases with
      | zero =>
        simp only [circuit_simps, addBitCircuit, hhead, htail, eval_halfAdderCircuit, hfeed,
          Fin.cases_zero, Fin.cons_zero]
      | succ i =>
        simp only [circuit_simps, addBitCircuit, hhead, htail, eval_halfAdderCircuit, hfeed,
          Fin.cases_succ, Fin.cons_succ]
    rw [heval, BitString.val_equivFin_cons, ih (c && v 0) (Fin.tail v), hval_v, pow_succ']
    set q : ℕ := (BitString.equivFin w (Fin.tail v) : ℕ)
    cases c <;> cases v 0
    · simpa [add_assoc] using (add_two_mul_mod_two_mul 0 q (2 ^ w) (by omega)).symm
    · simpa [add_assoc] using (add_two_mul_mod_two_mul 1 q (2 ^ w) (by omega)).symm
    · simp only [Bool.xor_false, Bool.and_false, Bool.toNat_false, Bool.toNat_true, add_zero]
      have : 0 + 2 * q + 1 = 1 + 2 * q := by omega
      rw [this]
      exact (add_two_mul_mod_two_mul 1 q (2 ^ w) (by omega)).symm
    · simp only [Bool.xor_true, Bool.not_true, Bool.and_true, Bool.toNat_false, Bool.toNat_true]
      have : 1 + 2 * q + 1 = 0 + 2 * (q + 1) := by omega
      rw [this]
      exact (add_two_mul_mod_two_mul 0 (q + 1) (2 ^ w) (by omega)).symm

/-- Exact gate count of `addBitCircuit w`: `6 * w`. -/
@[simp] theorem size_addBitCircuit (w : ℕ) : (addBitCircuit w).size = 6 * w := by
  induction w with
  | zero => rfl
  | succ w ih =>
    simp only [circuit_simps, addBitCircuit, size_halfAdderCircuit, ih]
    omega

/-- Ripple-carry addition circuit with carry-in `addCarryCircuit w` adding two `w`-bit LSB-first
words and a 1-bit carry-in modulo `2^w`. -/
def addCarryCircuit : (w : ℕ) → Circuit Boolean.signature (1 + (w + w)) w
  | 0 => Circuit.wiring Boolean.signature Fin.elim0
  | w + 1 =>
    let headTriple : Circuit Boolean.signature (1 + ((w + 1) + (w + 1))) 3 :=
      Circuit.wiring Boolean.signature
        ![Fin.natAdd 1 (Fin.castAdd (w + 1) 0),
          Fin.natAdd 1 (Fin.natAdd (w + 1) 0),
          Fin.castAdd ((w + 1) + (w + 1)) 0]
    let tailPairs : Circuit Boolean.signature (1 + ((w + 1) + (w + 1))) (w + w) :=
      Circuit.wiring Boolean.signature
        (Fin.addCases
          (fun i => Fin.natAdd 1 (Fin.castAdd (w + 1) i.succ))
          (fun i => Fin.natAdd 1 (Fin.natAdd (w + 1) i.succ)))
    let step0 : Circuit Boolean.signature (1 + ((w + 1) + (w + 1))) (2 + (w + w)) :=
      (fullAdderCircuit.comp headTriple).append tailPairs
    let out0 : Circuit Boolean.signature (2 + (w + w)) 1 :=
      Circuit.wiring Boolean.signature (fun _ => Fin.castAdd (w + w) 0)
    let feedTail : Circuit Boolean.signature (2 + (w + w)) (1 + (w + w)) :=
      Circuit.wiring Boolean.signature
        (Fin.addCases (fun _ => Fin.castAdd (w + w) 1) (fun i => Fin.natAdd 2 i))
    let rest : Circuit Boolean.signature (2 + (w + w)) w := (addCarryCircuit w).comp feedTail
    let reorder : Circuit Boolean.signature (1 + w) (w + 1) :=
      Circuit.wiring Boolean.signature
        (Fin.cases (Fin.castAdd w 0) (fun i => Fin.natAdd 1 i))
    reorder.comp ((out0.append rest).comp step0)

/-- Semantics of `addCarryCircuit`: exact unsigned addition modulo `2^w`. -/
theorem equivFin_eval_addCarryCircuit (w : ℕ) (c : Bool) (a b : BitString w) :
    (BitString.equivFin w
      ((addCarryCircuit w).eval Boolean.interpretation
        (Fin.append (fun _ : Fin 1 => c) (Fin.append a b))) : ℕ) =
      ((BitString.equivFin w a : ℕ) + (BitString.equivFin w b : ℕ) + c.toNat) % 2 ^ w := by
  induction w generalizing c with
  | zero =>
    have h0 := (BitString.equivFin 0
      ((addCarryCircuit 0).eval Boolean.interpretation
        (Fin.append (fun _ : Fin 1 => c) (Fin.append a b)))).isLt
    omega
  | succ w ih =>
    have ha : (BitString.equivFin (w + 1) a : ℕ) =
        (a 0).toNat + 2 * (BitString.equivFin w (Fin.tail a) : ℕ) := by
      conv_lhs => rw [(Fin.cons_self_tail a).symm]
      exact BitString.val_equivFin_cons (a 0) (Fin.tail a)
    have hb : (BitString.equivFin (w + 1) b : ℕ) =
        (b 0).toNat + 2 * (BitString.equivFin w (Fin.tail b) : ℕ) := by
      conv_lhs => rw [(Fin.cons_self_tail b).symm]
      exact BitString.val_equivFin_cons (b 0) (Fin.tail b)
    have hhead : Fin.append (fun _ : Fin 1 => c) (Fin.append a b) ∘
        ![Fin.natAdd 1 (Fin.castAdd (w + 1) 0),
          Fin.natAdd 1 (Fin.natAdd (w + 1) 0),
          Fin.castAdd ((w + 1) + (w + 1)) 0] = ![a 0, b 0, c] := by
      funext j
      fin_cases j <;> simp [-Fin.natAdd_eq_addNat]
    have htail : Fin.append (fun _ : Fin 1 => c) (Fin.append a b) ∘
        Fin.addCases (fun i : Fin w => Fin.natAdd 1 (Fin.castAdd (w + 1) i.succ))
          (fun i : Fin w => Fin.natAdd 1 (Fin.natAdd (w + 1) i.succ)) =
        Fin.append (Fin.tail a) (Fin.tail b) := by
      funext j
      cases j using Fin.addCases <;> simp [Fin.tail, -Fin.natAdd_eq_addNat]
    have hfeed : Fin.append
        ![xor (xor (a 0) (b 0)) c, (a 0 && b 0) || (xor (a 0) (b 0) && c)]
        (Fin.append (Fin.tail a) (Fin.tail b)) ∘
        Fin.addCases (fun _ : Fin 1 => Fin.castAdd (w + w) (1 : Fin 2))
          (fun i => Fin.natAdd 2 i) =
        Fin.append (fun _ : Fin 1 => (a 0 && b 0) || (xor (a 0) (b 0) && c))
          (Fin.append (Fin.tail a) (Fin.tail b)) := by
      funext j
      cases j using Fin.addCases <;> simp [-Fin.natAdd_eq_addNat]
    have heval : (addCarryCircuit (w + 1)).eval Boolean.interpretation
        (Fin.append (fun _ : Fin 1 => c) (Fin.append a b)) =
        Fin.cons (xor (xor (a 0) (b 0)) c)
          ((addCarryCircuit w).eval Boolean.interpretation
            (Fin.append (fun _ : Fin 1 => (a 0 && b 0) || (xor (a 0) (b 0) && c))
              (Fin.append (Fin.tail a) (Fin.tail b)))) := by
      funext j
      cases j using Fin.cases with
      | zero =>
        simp only [circuit_simps, addCarryCircuit, hhead, htail, eval_fullAdderCircuit, hfeed,
          Fin.cases_zero, Fin.cons_zero]
      | succ i =>
        simp only [circuit_simps, addCarryCircuit, hhead, htail, eval_fullAdderCircuit, hfeed,
          Fin.cases_succ, Fin.cons_succ]
    rw [heval, BitString.val_equivFin_cons,
      ih ((a 0 && b 0) || (xor (a 0) (b 0) && c)) (Fin.tail a) (Fin.tail b), ha, hb, pow_succ']
    set qa : ℕ := (BitString.equivFin w (Fin.tail a) : ℕ)
    set qb : ℕ := (BitString.equivFin w (Fin.tail b) : ℕ)
    cases a 0 <;> cases b 0 <;> cases c <;>
      simp only [Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true, Bool.and_false,
        Bool.and_true, Bool.or_false, Bool.or_true, Bool.toNat_false, Bool.toNat_true, add_zero]
    · have : 0 + 2 * qa + (0 + 2 * qb) = 0 + 2 * (qa + qb) := by omega
      rw [this]; exact (add_two_mul_mod_two_mul 0 (qa + qb) (2 ^ w) (by omega)).symm
    · have : 0 + 2 * qa + (0 + 2 * qb) + 1 = 1 + 2 * (qa + qb) := by omega
      rw [this]; exact (add_two_mul_mod_two_mul 1 (qa + qb) (2 ^ w) (by omega)).symm
    · have : 0 + 2 * qa + (1 + 2 * qb) = 1 + 2 * (qa + qb) := by omega
      rw [this]; exact (add_two_mul_mod_two_mul 1 (qa + qb) (2 ^ w) (by omega)).symm
    · have : 0 + 2 * qa + (1 + 2 * qb) + 1 = 0 + 2 * (qa + qb + 1) := by omega
      rw [this]; exact (add_two_mul_mod_two_mul 0 (qa + qb + 1) (2 ^ w) (by omega)).symm
    · have : 1 + 2 * qa + (0 + 2 * qb) = 1 + 2 * (qa + qb) := by omega
      rw [this]; exact (add_two_mul_mod_two_mul 1 (qa + qb) (2 ^ w) (by omega)).symm
    · have : 1 + 2 * qa + (0 + 2 * qb) + 1 = 0 + 2 * (qa + qb + 1) := by omega
      rw [this]; exact (add_two_mul_mod_two_mul 0 (qa + qb + 1) (2 ^ w) (by omega)).symm
    · have : 1 + 2 * qa + (1 + 2 * qb) = 0 + 2 * (qa + qb + 1) := by omega
      rw [this]; exact (add_two_mul_mod_two_mul 0 (qa + qb + 1) (2 ^ w) (by omega)).symm
    · have : 1 + 2 * qa + (1 + 2 * qb) + 1 = 1 + 2 * (qa + qb + 1) := by omega
      rw [this]; exact (add_two_mul_mod_two_mul 1 (qa + qb + 1) (2 ^ w) (by omega)).symm

/-- Exact gate count of `addCarryCircuit w`: `13 * w`. -/
@[simp] theorem size_addCarryCircuit (w : ℕ) : (addCarryCircuit w).size = 13 * w := by
  induction w with
  | zero => rfl
  | succ w ih =>
    simp only [circuit_simps, addCarryCircuit, size_fullAdderCircuit, ih]
    omega

/-- Ripple-carry `w`-bit unsigned adder circuit (`addCircuit w : Circuit signature (w + w) w`). -/
def addCircuit (w : ℕ) : Circuit Boolean.signature (w + w) w :=
  (addCarryCircuit w).comp
    ((Circuit.oneGate (Boolean.Op.const false) Fin.elim0).append
      (Circuit.id Boolean.signature (w + w)))

/-- Semantics of `addCircuit`: exact unsigned sum modulo `2^w`. -/
@[simp] theorem equivFin_eval_addCircuit (w : ℕ) (a b : BitString w) :
    (BitString.equivFin w
      ((addCircuit w).eval Boolean.interpretation (Fin.append a b)) : ℕ) =
      ((BitString.equivFin w a : ℕ) + (BitString.equivFin w b : ℕ)) % 2 ^ w := by
  have h0 : (Circuit.oneGate (Boolean.Op.const false) Fin.elim0).eval Boolean.interpretation
      (Fin.append a b) = fun _ : Fin 1 => false := rfl
  simp only [circuit_simps, addCircuit, h0, Function.comp_id, equivFin_eval_addCarryCircuit,
    Bool.toNat_false, add_zero]

/-- Exact gate count of `addCircuit w`: `13 * w + 1`. -/
@[simp] theorem size_addCircuit (w : ℕ) : (addCircuit w).size = 13 * w + 1 := by
  simp only [circuit_simps, addCircuit, size_addCarryCircuit]
  omega

/-- `w`-bit increment circuit (`v ↦ v + 1` modulo `2^w`). -/
def incCircuit (w : ℕ) : Circuit Boolean.signature w w :=
  (addBitCircuit w).comp
    ((Circuit.oneGate (Boolean.Op.const true) Fin.elim0).append (Circuit.id Boolean.signature w))

/-- `incCircuit` computes `equivBitVec v + 1`. -/
@[simp] theorem equivBitVec_eval_incCircuit (w : ℕ) (v : BitString w) :
    BitString.equivBitVec ((incCircuit w).eval Boolean.interpretation v) =
      BitString.equivBitVec v + 1 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitString.toNat_equivBitVec_eq_equivFin, BitVec.toNat_add,
    BitString.toNat_equivBitVec_eq_equivFin]
  have h0 : (Circuit.oneGate (Boolean.Op.const true) Fin.elim0).eval Boolean.interpretation v =
      fun _ : Fin 1 => true := rfl
  have hone : (1 : BitVec w).toNat = 1 % 2 ^ w := BitVec.toNat_ofNat 1 w
  simp only [circuit_simps, incCircuit, h0, Function.comp_id, equivFin_eval_addBitCircuit,
    Bool.toNat_true, hone]
  rw [Nat.add_mod_mod]

/-- Exact gate count of `incCircuit w`: `6 * w + 1`. -/
@[simp] theorem size_incCircuit (w : ℕ) : (incCircuit w).size = 6 * w + 1 := by
  simp only [circuit_simps, incCircuit, size_addBitCircuit]
  omega

/-- `w`-bit decrement circuit (`v ↦ v - 1` modulo `2^w`), implemented as `v + (2^w - 1)`. -/
def decCircuit (w : ℕ) : Circuit Boolean.signature w w :=
  let allOnes : Circuit Boolean.signature w w :=
    Circuit.pi fun _ : Fin w => Circuit.oneGate (Boolean.Op.const true) Fin.elim0
  (addCircuit w).comp ((Circuit.id Boolean.signature w).append allOnes)

private lemma equivFin_const_true (w : ℕ) :
    (BitString.equivFin w (fun _ : Fin w => true) : ℕ) = 2 ^ w - 1 := by
  induction w with
  | zero =>
    have h0 := (BitString.equivFin 0 (fun _ : Fin 0 => true)).isLt
    omega
  | succ w ih =>
    have h := BitString.val_equivFin_cons true (fun _ : Fin w => true)
    have hcons : Fin.cons true (fun _ : Fin w => true) = (fun _ : Fin (w + 1) => true) := by
      funext i
      cases i using Fin.cases <;> rfl
    rw [hcons] at h
    rw [h, ih, Bool.toNat_true, pow_succ']
    have hp : 1 ≤ 2 ^ w := Nat.one_le_two_pow
    omega

/-- `decCircuit` computes `equivBitVec v - 1`. -/
@[simp] theorem equivBitVec_eval_decCircuit (w : ℕ) (v : BitString w) :
    BitString.equivBitVec ((decCircuit w).eval Boolean.interpretation v) =
      BitString.equivBitVec v - 1 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitString.toNat_equivBitVec_eq_equivFin, BitVec.toNat_sub,
    BitString.toNat_equivBitVec_eq_equivFin]
  have h1 : (Circuit.pi fun _ : Fin w =>
      Circuit.oneGate (Boolean.Op.const true) Fin.elim0).eval Boolean.interpretation v =
      fun _ : Fin w => true := by
    funext i
    rw [Circuit.eval_pi]
    rfl
  have hone : (1 : BitVec w).toNat = 1 % 2 ^ w := BitVec.toNat_ofNat 1 w
  simp only [circuit_simps, decCircuit, h1, Function.comp_id, equivFin_eval_addCircuit,
    equivFin_const_true, hone]
  by_cases hw : w = 0
  · subst hw
    simp
  · have hlt : 1 < 2 ^ w := Nat.one_lt_pow hw (by norm_num)
    rw [Nat.mod_eq_of_lt hlt, Nat.add_comm]

/-- Exact gate count of `decCircuit w`: `14 * w + 1`. -/
@[simp] theorem size_decCircuit (w : ℕ) : (decCircuit w).size = 14 * w + 1 := by
  simp only [circuit_simps, decCircuit, size_addCircuit, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, mul_one]
  omega

/-- Full Boolean circuit for Algorithm 3 (`algo:blindselection`, `main.tex:233-246`) realizing
Algorithm 2's conditional branch `if A > B then var + 1 else var - 1` on `m`-bit keys `A, B`
and a `w`-bit word `var`. -/
def blindBranchIncDecCircuit (m w : ℕ) : Circuit Boolean.signature ((m + m) + w) w :=
  let cmp : Circuit Boolean.signature ((m + m) + w) 2 :=
    (blindComparisonCircuit m).comp (Circuit.wiring Boolean.signature (Fin.castAdd w))
  let vInc : Circuit Boolean.signature ((m + m) + w) w :=
    (incCircuit w).comp (Circuit.wiring Boolean.signature (Fin.natAdd (m + m)))
  let vDec : Circuit Boolean.signature ((m + m) + w) w :=
    (decCircuit w).comp (Circuit.wiring Boolean.signature (Fin.natAdd (m + m)))
  (blindSelectionPairCircuit w).comp (cmp.append (vInc.append vDec))

/-- Exact Boolean-circuit equivalence of Algorithm 3 (`blindBranchIncDecCircuit`) with
Algorithm 2 (`conventionalBranch`) on `BitVec w`. -/
theorem eval_blindBranchIncDecCircuit (m w : ℕ) (a b : BitString m) (v : BitString w) :
    BitString.equivBitVec
      ((blindBranchIncDecCircuit m w).eval Boolean.interpretation
        (Fin.append (Fin.append a b) v)) =
      conventionalBranch a b (BitString.equivBitVec v) := by
  have h1 : Fin.append (Fin.append a b) v ∘ Fin.castAdd w = Fin.append a b := by
    funext i; simp
  have h2 : Fin.append (Fin.append a b) v ∘ Fin.natAdd (m + m) = v := by
    funext i; simp
  have hcompl : decide (BitString.equivFin m a ≤ BitString.equivFin m b) =
      !decide (BitString.equivFin m b < BitString.equivFin m a) :=
    decide_le_eq_not_decide_lt _ _
  simp only [circuit_simps, blindBranchIncDecCircuit, h1, h2, eval_blindComparisonCircuit,
    hcompl, eval_blindSelectionPairCircuit_compl]
  rw [conventionalBranch]
  by_cases h : BitString.equivFin m b < BitString.equivFin m a
  · simp [h]
  · simp [h]

/-- Exact gate count of `blindBranchIncDecCircuit m w`: `5m + 23w + 4`. -/
@[simp] theorem size_blindBranchIncDecCircuit (m w : ℕ) :
    (blindBranchIncDecCircuit m w).size = 5 * m + 23 * w + 4 := by
  simp only [circuit_simps, blindBranchIncDecCircuit, size_blindSelectionPairCircuit,
    size_blindComparisonCircuit, size_incCircuit, size_decCircuit]
  omega

/-- Non-interactive FHE correctness of Algorithm 3 (`blindBranchIncDecCircuit`, zero IRDE). -/
theorem blindBranchIncDec_fhe {E : FHEScheme} {secretWidth ciphertextWidth : ℕ → ℕ}
    (D : DecryptionCircuits E secretWidth ciphertextWidth)
    (hE : E.Correct) (hwidth : E.FixedWidth secretWidth ciphertextWidth)
    (hD : Scheme.Bootstrappable D) (n : ℕ) (keys : List Bool × List Bool)
    (hkeys : keys ∈ (ProbComp.eval ((FixedKey.scheme D).keyGen n)).support)
    (m w : ℕ) (a b : BitString m) (v : BitString w) (inputs outputs : List (List Bool))
    (hinputs : (FixedKey.scheme D).EncryptedWires ciphertextWidth n keys.2
      (List.ofFn (Fin.append (Fin.append a b) v)) inputs)
    (houtputs : outputs ∈ (ProbComp.eval
      (blindEvaluate D n keys.1 (blindBranchIncDecCircuit m w) inputs)).support) :
    (FixedKey.scheme D).EncryptedWires ciphertextWidth n keys.2
      (List.ofFn (BitString.equivBitVec.symm
        (conventionalBranch a b (BitString.equivBitVec v)))) outputs := by
  have h := blindEvaluate_correct D hE hwidth hD n keys hkeys (blindBranchIncDecCircuit m w)
    (Fin.append (Fin.append a b) v) inputs hinputs outputs houtputs
  have heq : (blindBranchIncDecCircuit m w).eval Boolean.interpretation
      (Fin.append (Fin.append a b) v) =
      BitString.equivBitVec.symm (conventionalBranch a b (BitString.equivBitVec v)) := by
    apply BitString.equivBitVec.injective
    simpa only [Equiv.apply_symm_apply] using eval_blindBranchIncDecCircuit m w a b v
  rwa [heq] at h

/-! ### Section 3.3: Blind Ordering (Algorithm 4) & Formalization-Note Counterexamples -/

/-- Literal sequential in-place semantics of Algorithm 4 (`algo:swapping`, `main.tex:281-286`),
where line 282 overwrites `array[0][i]` before line 284 reads `array[0][i]`. -/
def blindOrderingLiteralInPlace {m : ℕ} (a b : BitString m) : BitString m × BitString m :=
  let gt := decide (BitString.equivFin m b < BitString.equivFin m a)
  let lte := decide (BitString.equivFin m a ≤ BitString.equivFin m b)
  let a' : BitString m := fun i => (lte && b i) || (gt && a i)
  let b' : BitString m := fun i => (lte && a' i) || (gt && b i)
  (a', b')

/-- Counterexample to literal in-place mutation in Algorithm 4 (`main.tex:282-285`): for any
`A < B`, overwriting `array[0][i]` before updating `array[1][i]` produces `(B, B)` instead of
`(B, A)`, erasing `A`. -/
theorem blindOrdering_inplace_destroys_first {m : ℕ} (a b : BitString m)
    (hab : BitString.equivFin m a < BitString.equivFin m b) :
    blindOrderingLiteralInPlace a b = (b, b) := by
  have hgt : decide (BitString.equivFin m b < BitString.equivFin m a) = false :=
    decide_eq_false (not_lt.mpr hab.le)
  have hlte : decide (BitString.equivFin m a ≤ BitString.equivFin m b) = true :=
    decide_eq_true hab.le
  simp only [blindOrderingLiteralInPlace, hgt, hlte, Bool.true_and, Bool.false_and,
    Bool.or_false]

/-- Concrete 2-bit counterexample witness (`A = 0`, `B = 1`) for the Algorithm 4 in-place
aliasing discrepancy (`main.tex:282-285`). -/
theorem blindOrdering_inplace_counterexample :
    let a : BitString 2 := ![false, false]
    let b : BitString 2 := ![true, false]
    BitString.equivFin 2 a < BitString.equivFin 2 b ∧
      blindOrderingLiteralInPlace a b = (b, b) ∧
      blindOrderingLiteralInPlace a b ≠ (b, a) := by
  have hlt : BitString.equivFin 2 ![false, false] < BitString.equivFin 2 ![true, false] := by
    rw [Fin.lt_def, val_equivFin_two, val_equivFin_two]
    decide
  refine ⟨hlt, blindOrdering_inplace_destroys_first _ _ hlt, ?_⟩
  intro h
  rw [blindOrdering_inplace_destroys_first _ _ hlt] at h
  have h0 := congrFun (congrArg Prod.snd h) 0
  simp at h0

/-- Literal simultaneous semantics of Algorithm 4 (`algo:swapping`, `main.tex:275,280-285`) when
the second comparison flag is strict `lt` (`A < B`) rather than `lte` (`A ≤ B`). -/
def blindOrderingStrictLt {m : ℕ} (a b : BitString m) : BitString m × BitString m :=
  let gt := decide (BitString.equivFin m b < BitString.equivFin m a)
  let lt := decide (BitString.equivFin m a < BitString.equivFin m b)
  let a' : BitString m := fun i => (lt && b i) || (gt && a i)
  let b' : BitString m := fun i => (lt && a i) || (gt && b i)
  (a', b')

/-- Counterexample to strict `lt` flags in Algorithm 4 (`main.tex:275,280-285`): on any equal
inputs `A = B`, both `gt` and `lt` are `false`, zeroing out both outputs. -/
theorem blindOrdering_strict_lt_zeroes_equal {m : ℕ} (a : BitString m) :
    blindOrderingStrictLt a a = (fun _ => false, fun _ => false) := by
  simp [blindOrderingStrictLt]

/-- Concrete 2-bit counterexample witness (`A = B = 1`) showing strict `(gt, lt)` flags in
Algorithm 4 zero out equal nonzero inputs instead of preserving `(A, A)`. -/
theorem blindOrdering_strict_lt_counterexample :
    let a : BitString 2 := ![true, false]
    blindOrderingStrictLt a a = (fun _ => false, fun _ => false) ∧
      blindOrderingStrictLt a a ≠ (a, a) := by
  refine ⟨blindOrdering_strict_lt_zeroes_equal _, ?_⟩
  intro h
  have h0 := congrFun (congrArg Prod.fst h) 0
  simp [blindOrderingStrictLt] at h0

/-- Repaired Algorithm 4 (`algo:swapping`, `main.tex:271-289`) generalized to keyed `(k + p)`-bit
records (`k`-bit LSB-first key prefix + `p`-bit payload): uses simultaneous bitwise blind
selection with complementary `(gt, lte)` flags from `blindComparisonCircuit k`.
When `ascending = true`, outputs `(minKey, maxKey)` preserving `(x, y)` on ties;
when `ascending = false`, outputs `(maxKey, minKey)`. -/
def blindOrderingKeyedCircuit (k p : ℕ) (ascending : Bool) :
    Circuit Boolean.signature ((k + p) + (k + p)) ((k + p) + (k + p)) :=
  let r := k + p
  let keyPair : Circuit Boolean.signature (r + r) (k + k) :=
    Circuit.wiring Boolean.signature
      (Fin.addCases
        (fun i => Fin.castAdd r (Fin.castAdd p i))
        (fun i => Fin.natAdd r (Fin.castAdd p i)))
  let cmp : Circuit Boolean.signature (r + r) 2 :=
    (blindComparisonCircuit k).comp keyPair
  let cmpAndData : Circuit Boolean.signature (r + r) (2 + (r + r)) :=
    cmp.append (Circuit.id Boolean.signature (r + r))
  let swapFlags : Circuit Boolean.signature (2 + (r + r)) (2 + (r + r)) :=
    Circuit.wiring Boolean.signature
      (Fin.addCases
        (fun j => Fin.castAdd (r + r) (![(1 : Fin 2), (0 : Fin 2)] j))
        (fun i => Fin.natAdd 2 i))
  let selGtLte : Circuit Boolean.signature (2 + (r + r)) r := blindSelectionPairCircuit r
  let selLteGt : Circuit Boolean.signature (2 + (r + r)) r :=
    (blindSelectionPairCircuit r).comp swapFlags
  let body : Circuit Boolean.signature (2 + (r + r)) (r + r) :=
    if ascending then selLteGt.append selGtLte else selGtLte.append selLteGt
  body.comp cmpAndData

/-- Unkeyed `m`-bit repaired blind ordering circuit (`p = 0`). -/
def blindOrderingCircuit (m : ℕ) (ascending : Bool) :
    Circuit Boolean.signature (m + m) (m + m) :=
  blindOrderingKeyedCircuit m 0 ascending

private lemma eval_blindOrderingKeyedCircuit_helper (k p : ℕ) (ascending : Bool)
    (x y : BitString (k + p)) :
    (blindOrderingKeyedCircuit k p ascending).eval Boolean.interpretation (Fin.append x y) =
      let gt := decide (BitString.equivFin k (recordKey y) < BitString.equivFin k (recordKey x))
      if ascending then
        Fin.append (if gt then y else x) (if gt then x else y)
      else
        Fin.append (if gt then x else y) (if gt then y else x) := by
  have hkeys : Fin.append x y ∘
      Fin.addCases (fun i : Fin k => Fin.castAdd (k + p) (Fin.castAdd p i))
        (fun i : Fin k => Fin.natAdd (k + p) (Fin.castAdd p i)) =
      Fin.append (recordKey x) (recordKey y) := by
    funext j
    cases j using Fin.addCases <;>
      simp [recordKey, BitString.fstBits_apply, -Fin.natAdd_eq_addNat]
  have hcompl : decide (BitString.equivFin k (recordKey x) ≤ BitString.equivFin k (recordKey y)) =
      !decide (BitString.equivFin k (recordKey y) < BitString.equivFin k (recordKey x)) :=
    decide_le_eq_not_decide_lt _ _
  have hswap : ∀ g : Bool,
      Fin.append ![g, !g] (Fin.append x y) ∘
        Fin.addCases
          (fun j => Fin.castAdd ((k + p) + (k + p)) (![(1 : Fin 2), (0 : Fin 2)] j))
          (fun i => Fin.natAdd 2 i) =
      Fin.append ![!g, g] (Fin.append x y) := by
    intro g
    funext j
    cases j using Fin.addCases with
    | left a => fin_cases a <;> simp [-Fin.natAdd_eq_addNat]
    | right b => simp [-Fin.natAdd_eq_addNat]
  have hnotnot : ∀ g : Bool,
      (blindSelectionPairCircuit (k + p)).eval Boolean.interpretation
        (Fin.append ![!g, g] (Fin.append x y)) = if g then y else x := by
    intro g
    have h' := eval_blindSelectionPairCircuit_compl (k + p) (!g) x y
    simp only [Bool.not_not] at h'
    rw [h']
    cases g <;> rfl
  cases ascending <;>
    simp only [circuit_simps, blindOrderingKeyedCircuit, hkeys, eval_blindComparisonCircuit,
      hcompl, Function.comp_id, hswap, eval_blindSelectionPairCircuit_compl, hnotnot,
      Bool.false_eq_true, ↓reduceIte]

/-- Ascending keyed blind ordering swaps `(x, y)` iff `key y < key x` (preserving `(x, y)` on
equal keys, including payload bits). -/
theorem eval_blindOrderingKeyedCircuit_asc (k p : ℕ) (x y : BitString (k + p)) :
    (blindOrderingKeyedCircuit k p true).eval Boolean.interpretation (Fin.append x y) =
      if BitString.equivFin k (recordKey y) < BitString.equivFin k (recordKey x) then
        Fin.append y x
      else
        Fin.append x y := by
  rw [eval_blindOrderingKeyedCircuit_helper]
  simp only [↓reduceIte]
  by_cases h : BitString.equivFin k (recordKey y) < BitString.equivFin k (recordKey x) <;>
    simp [h]

/-- Descending keyed blind ordering puts the larger key first (`x` if `key y < key x`, else `y`).
-/
theorem eval_blindOrderingKeyedCircuit_desc (k p : ℕ) (x y : BitString (k + p)) :
    (blindOrderingKeyedCircuit k p false).eval Boolean.interpretation (Fin.append x y) =
      if BitString.equivFin k (recordKey y) < BitString.equivFin k (recordKey x) then
        Fin.append x y
      else
        Fin.append y x := by
  rw [eval_blindOrderingKeyedCircuit_helper]
  simp only [Bool.false_eq_true, ↓reduceIte]
  by_cases h : BitString.equivFin k (recordKey y) < BitString.equivFin k (recordKey x) <;>
    simp [h]

private lemma recordKey_zero {m : ℕ} (a : BitString (m + 0)) :
    recordKey (k := m) (p := 0) a = a := by
  funext i
  exact BitString.fstBits_apply a i

/-- Ascending unkeyed blind ordering outputs `(min a b, max a b)` under `BitString.equivFin m`. -/
theorem eval_blindOrderingCircuit_asc (m : ℕ) (a b : BitString m) :
    (blindOrderingCircuit m true).eval Boolean.interpretation (Fin.append a b) =
      if BitString.equivFin m b < BitString.equivFin m a then
        Fin.append b a
      else
        Fin.append a b := by
  simpa only [blindOrderingCircuit, recordKey_zero] using
    eval_blindOrderingKeyedCircuit_asc m 0 a b

/-- Descending unkeyed blind ordering outputs `(max a b, min a b)` under `BitString.equivFin m`.
-/
theorem eval_blindOrderingCircuit_desc (m : ℕ) (a b : BitString m) :
    (blindOrderingCircuit m false).eval Boolean.interpretation (Fin.append a b) =
      if BitString.equivFin m b < BitString.equivFin m a then
        Fin.append a b
      else
        Fin.append b a := by
  simpa only [blindOrderingCircuit, recordKey_zero] using
    eval_blindOrderingKeyedCircuit_desc m 0 a b

/-- Exact gate count of keyed blind ordering: `5k + 6(k + p) + 2`. -/
@[simp] theorem size_blindOrderingKeyedCircuit (k p : ℕ) (ascending : Bool) :
    (blindOrderingKeyedCircuit k p ascending).size = 5 * k + 6 * (k + p) + 2 := by
  cases ascending <;>
    simp only [circuit_simps, blindOrderingKeyedCircuit, size_blindComparisonCircuit,
      size_blindSelectionPairCircuit, Bool.false_eq_true, ↓reduceIte] <;>
    omega

/-- Exact gate count of unkeyed `m`-bit blind ordering: `11m + 2` (linear in `m`, Table 2). -/
@[simp] theorem size_blindOrderingCircuit (m : ℕ) (ascending : Bool) :
    (blindOrderingCircuit m ascending).size = 11 * m + 2 := by
  simp only [blindOrderingCircuit, size_blindOrderingKeyedCircuit]
  omega

/-- Depth bound of `m`-bit blind ordering: at most `4m + 4`. -/
theorem depth_blindOrderingCircuit_le (m : ℕ) (ascending : Bool) :
    (blindOrderingCircuit m ascending).depth ≤ 4 * m + 4 := by
  cases ascending <;>
    circuit_bound [blindOrderingCircuit, blindOrderingKeyedCircuit, blindComparisonCircuit,
      blindSelectionPairCircuit]

/-- Non-interactive FHE correctness of repaired blind ordering (zero IRDE rounds). -/
theorem blindOrdering_fhe {E : FHEScheme} {secretWidth ciphertextWidth : ℕ → ℕ}
    (D : DecryptionCircuits E secretWidth ciphertextWidth)
    (hE : E.Correct) (hwidth : E.FixedWidth secretWidth ciphertextWidth)
    (hD : Scheme.Bootstrappable D) (n : ℕ) (keys : List Bool × List Bool)
    (hkeys : keys ∈ (ProbComp.eval ((FixedKey.scheme D).keyGen n)).support)
    (k p : ℕ) (x y : BitString (k + p)) (inputs outputs : List (List Bool))
    (hinputs : (FixedKey.scheme D).EncryptedWires ciphertextWidth n keys.2
      (List.ofFn (Fin.append x y)) inputs)
    (houtputs : outputs ∈ (ProbComp.eval
      (blindEvaluate D n keys.1 (blindOrderingKeyedCircuit k p true) inputs)).support) :
    (FixedKey.scheme D).EncryptedWires ciphertextWidth n keys.2
      (List.ofFn (if BitString.equivFin k (recordKey y) < BitString.equivFin k (recordKey x)
        then Fin.append y x else Fin.append x y)) outputs := by
  have h := blindEvaluate_correct D hE hwidth hD n keys hkeys
    (blindOrderingKeyedCircuit k p true) (Fin.append x y) inputs hinputs outputs houtputs
  simpa only [eval_blindOrderingKeyedCircuit_asc] using h

/-- Non-interactive FHE correctness of descending blind ordering (zero IRDE rounds). -/
theorem blindOrdering_desc_fhe {E : FHEScheme} {secretWidth ciphertextWidth : ℕ → ℕ}
    (D : DecryptionCircuits E secretWidth ciphertextWidth)
    (hE : E.Correct) (hwidth : E.FixedWidth secretWidth ciphertextWidth)
    (hD : Scheme.Bootstrappable D) (n : ℕ) (keys : List Bool × List Bool)
    (hkeys : keys ∈ (ProbComp.eval ((FixedKey.scheme D).keyGen n)).support)
    (k p : ℕ) (x y : BitString (k + p)) (inputs outputs : List (List Bool))
    (hinputs : (FixedKey.scheme D).EncryptedWires ciphertextWidth n keys.2
      (List.ofFn (Fin.append x y)) inputs)
    (houtputs : outputs ∈ (ProbComp.eval
      (blindEvaluate D n keys.1 (blindOrderingKeyedCircuit k p false) inputs)).support) :
    (FixedKey.scheme D).EncryptedWires ciphertextWidth n keys.2
      (List.ofFn (if BitString.equivFin k (recordKey y) < BitString.equivFin k (recordKey x)
        then Fin.append x y else Fin.append y x)) outputs := by
  have h := blindEvaluate_correct D hE hwidth hD n keys hkeys
    (blindOrderingKeyedCircuit k p false) (Fin.append x y) inputs hinputs outputs houtputs
  simpa only [eval_blindOrderingKeyedCircuit_desc] using h

end Papers.arxiv_2310_13140
