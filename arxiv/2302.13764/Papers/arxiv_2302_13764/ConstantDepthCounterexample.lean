module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timon Barlag, Florian Chudigiewitsch,
   Sabrina Alexandra Gaube, "Logical Characterization of Algebraic Circuit Classes over Integral
   Domains", arXiv:2302.13764, https://arxiv.org/abs/2302.13764. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_13764.ConstantDepth
public import Mathlib.Basic.Real.Basic

import Cslib.Computability.Circuit.Composition
import Cslib.Computability.Circuit.Depth
import CslibFrontier.Computability.Circuit.Boolean.AC0
import CslibFrontier.Computability.Circuit.Boolean.ModGates
import CslibFrontier.Computability.Circuit.Boolean.Smolensky
import CslibFrontier.Computability.Circuit.CompositionDepth
import CslibFrontier.Computability.Circuit.Pi
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Order.Prod.Lex.Basic

/-!
# Counterexample for Theorem 3.3 Without Order Translation Invariance

In `arxiv_ringcircs.tex:556`, the strict total order `<` on an integral domain `R` is not required
to be translation-invariant, and algebraic circuits include binary `<`-comparison gates
(`arxiv_ringcircs.tex:631`), whereas Definition 2.28 (`arxiv_ringcircs.tex:761`) only includes
unary `sign_{(R, <)}(t)` (`if 0 < t then 1 else 0`) inside `FO_R` number terms.

This module proves that Theorem 3.3 (`AC^0_R = FO_R[Arb_R] + SUM_R + PROD_R`) fails without either
translation invariance (`[IsOrderedAddMonoid R]`, as in `ac0_eq_foArb_sum_prod`) or binary
`<`-comparison number terms (`foSumProdCmpFlags`, as in `ac0_eq_foArb_sum_prod_cmp`):

* `ZeroTopInt`: the infinite integral domain `ℤ` equipped with the strict total order placing `0`
  strictly above every nonzero integer, so `signFromOrder ZeroTopInt x = 0` identically.
* `zeroTopMod3Lang_mem_ac0`: the language of words whose count of entries `< 1` is not divisible
  by `3` belongs to `ACRing ZeroTopInt 0`.
* `zeroTopMod3Lang_notMem_foArb_sum_prod` & `ac0_ne_foArb_sum_prod_zeroTop`: every
  `FO_{ZeroTopInt}[Arb] + SUM + PROD` formula reduces on base-`B` exponentially spaced sign vectors
  to a constant-depth Boolean `AC⁰[2]` circuit, contradicting the Razborov–Smolensky lower bound
  `MOD_3 ∉ AC⁰[2]` (`Cslib.Circuits.Boolean.Smolensky.modGate_notMem_AC0Mod`).
-/

public section

namespace Papers.arxiv_2302_13764

open PaperLib PaperLib.OrderedRingCircuit Cslib Cslib.Circuits

/-- The infinite integral domain `ℤ` equipped with the non-translation-invariant strict total order
placing `0` strictly above every nonzero integer (`a ≺ b` iff `b = 0 ≠ a` or `a, b ≠ 0 ∧ a < b`). -/
@[ext]
structure ZeroTopInt : Type where
  /-- Underlying integer value. -/
  val : ℤ

namespace ZeroTopInt

instance instZero : Zero ZeroTopInt := ⟨⟨0⟩⟩
instance instOne : One ZeroTopInt := ⟨⟨1⟩⟩
instance instAdd : Add ZeroTopInt := ⟨fun a b => ⟨a.val + b.val⟩⟩
instance instNeg : Neg ZeroTopInt := ⟨fun a => ⟨-a.val⟩⟩
instance instMul : Mul ZeroTopInt := ⟨fun a b => ⟨a.val * b.val⟩⟩
instance instSMulNat : SMul ℕ ZeroTopInt := ⟨fun n a => ⟨n • a.val⟩⟩
instance instSMulInt : SMul ℤ ZeroTopInt := ⟨fun n a => ⟨n • a.val⟩⟩
instance instNatCast : NatCast ZeroTopInt := ⟨fun n => ⟨(n : ℤ)⟩⟩
instance instIntCast : IntCast ZeroTopInt := ⟨fun z => ⟨z⟩⟩

@[simp] theorem zero_val : (0 : ZeroTopInt).val = 0 := by rfl
@[simp] theorem one_val : (1 : ZeroTopInt).val = 1 := by rfl
@[simp] theorem add_val (a b : ZeroTopInt) : (a + b).val = a.val + b.val := by rfl
@[simp] theorem neg_val (a : ZeroTopInt) : (-a).val = -a.val := by rfl
@[simp] theorem mul_val (a b : ZeroTopInt) : (a * b).val = a.val * b.val := by rfl
theorem nsmul_val (n : ℕ) (a : ZeroTopInt) : (n • a).val = n • a.val := by rfl
theorem zsmul_val (n : ℤ) (a : ZeroTopInt) : (n • a).val = n • a.val := by rfl
@[simp] theorem natCast_val (n : ℕ) : (n : ZeroTopInt).val = (n : ℤ) := by rfl
@[simp] theorem intCast_val (z : ℤ) : (z : ZeroTopInt).val = z := by rfl

instance instCommRing : CommRing ZeroTopInt where
  add := (· + ·)
  add_assoc a b c := by ext; simp [add_assoc]
  zero := 0
  zero_add a := by ext; simp
  add_zero a := by ext; simp
  nsmul := (· • ·)
  nsmul_zero a := by ext; simp [nsmul_val]
  nsmul_succ n a := by ext; simp [nsmul_val, add_mul, one_mul]
  neg := Neg.neg
  zsmul := (· • ·)
  zsmul_zero' a := by ext; simp [zsmul_val]
  zsmul_succ' n a := by ext; simp [zsmul_val, add_mul, one_mul]
  zsmul_neg' n a := by ext; simp [zsmul_val, Int.negSucc_eq]; ring
  neg_add_cancel a := by ext; simp
  add_comm a b := by ext; simp [add_comm]
  mul := (· * ·)
  left_distrib a b c := by ext; simp; ring
  right_distrib a b c := by ext; simp; ring
  zero_mul a := by ext; simp
  mul_zero a := by ext; simp
  mul_assoc a b c := by ext; simp [mul_assoc]
  one := 1
  one_mul a := by ext; simp
  mul_one a := by ext; simp
  mul_comm a b := by ext; simp [mul_comm]
  natCast := Nat.cast
  natCast_zero := by ext; simp
  natCast_succ n := by ext; simp
  intCast := Int.cast
  intCast_ofNat n := by ext; simp
  intCast_negSucc n := by ext; simp [Int.negSucc_eq]

instance instNoZeroDivisors : NoZeroDivisors ZeroTopInt where
  eq_zero_or_eq_zero_of_mul_eq_zero {a b} hab := by
    have hmul : a.val * b.val = 0 := by simpa using congrArg ZeroTopInt.val hab
    rcases mul_eq_zero.mp hmul with ha | hb
    · exact Or.inl (ZeroTopInt.ext ha)
    · exact Or.inr (ZeroTopInt.ext hb)

instance instIsDomain : IsDomain ZeroTopInt :=
  have : Nontrivial ZeroTopInt := ⟨⟨0, 1, fun h => by
    have h01 : (0 : ℤ) = 1 := by simpa using congrArg ZeroTopInt.val h
    omega⟩⟩
  NoZeroDivisors.to_isDomain _

instance instInfinite : Infinite ZeroTopInt :=
  Infinite.of_injective (fun n : ℕ => (⟨(n : ℤ)⟩ : ZeroTopInt)) fun _ _ h =>
    Int.ofNat.inj (congrArg ZeroTopInt.val h)

/-- Map `ZeroTopInt` injectively into `WithTop {z : ℤ // z ≠ 0}` sending `0 ↦ ⊤`. -/
def toWithTop (x : ZeroTopInt) : WithTop {z : ℤ // z ≠ 0} :=
  if h : x.val = 0 then ⊤ else ↑(⟨x.val, h⟩ : {z : ℤ // z ≠ 0})

theorem toWithTop_injective : Function.Injective toWithTop := by
  intro a b h
  unfold toWithTop at h
  by_cases ha : a.val = 0 <;> by_cases hb : b.val = 0
  · exact ZeroTopInt.ext (ha.trans hb.symm)
  · simp [ha, hb] at h
  · simp [ha, hb] at h
  · simp only [ha, hb, ↓reduceDIte] at h
    exact ZeroTopInt.ext (congrArg Subtype.val (WithTop.coe_injective h))

instance instLinearOrder : LinearOrder ZeroTopInt :=
  LinearOrder.lift' toWithTop toWithTop_injective

theorem lt_iff (a b : ZeroTopInt) :
    a < b ↔ (b.val = 0 ∧ a.val ≠ 0) ∨ (a.val ≠ 0 ∧ b.val ≠ 0 ∧ a.val < b.val) := by
  have hlt : a < b ↔ toWithTop a < toWithTop b := by rfl
  rw [hlt]
  unfold toWithTop
  by_cases ha : a.val = 0 <;> by_cases hb : b.val = 0
  · simp [ha, hb]
  · simp [ha, hb]
  · simp [ha, hb, WithTop.coe_lt_top]
  · simp [ha, hb, WithTop.coe_lt_coe]

/-- Since `0` is the maximum element of `ZeroTopInt`, `signFromOrder ZeroTopInt x = 0`. -/
@[simp]
theorem signFromOrder_eq_zero (x : ZeroTopInt) : signFromOrder ZeroTopInt x = 0 := by
  apply orderSign_of_not_pos
  rw [lt_iff]
  simp

end ZeroTopInt

/-- The language `S_mod3` over `ZeroTopInt`: words whose number of entries `< 1` (in `ZeroTopInt`)
is not divisible by `3`. -/
def zeroTopMod3Lang : Language ZeroTopInt :=
  {w | (w.countP (fun z => decide (z < (1 : ZeroTopInt)))) % 3 ≠ 0}

/-- `zeroTopMod3Lang ∈ ACRing ZeroTopInt 0`: computed in depth `≤ 14` and size `O(n^4)` using `< 1`
gates, an unbounded sum `k`, the product `∏_{m ≤ n, 3 ∣ m} (k - m)`, and a final `< 0` gate. -/
theorem zeroTopMod3Lang_mem_ac0 : zeroTopMod3Lang ∈ ACRing ZeroTopInt 0 := by
  let s : ℕ → ℕ := fun n =>
    ((n + 1) * (n * 2 + 5) + 4) * ((max (n + 1) 2) * (2 * ((n + 1) * (n * 2 + 5) + 4) + 1) + 1)
  have hs : PolynomiallyBounded s := by
    dsimp only [s]
    fun_prop
  rw [ACRing_eq_AC, mem_AC_iff]
  refine ⟨14, s, hs, fun n => ?_⟩
  let bCirc : Fin n → AlgebraicCircuit ZeroTopInt n 1 :=
    fun i => ltCirc (inputCirc ZeroTopInt n i) (constCirc n 1)
  let sumCirc : AlgebraicCircuit ZeroTopInt n 1 := bigSumCirc bCirc
  let mults := {m : Fin (n + 1) // m.1 % 3 = 0}
  let diffCirc : mults → AlgebraicCircuit ZeroTopInt n 1 :=
    fun m => addCirc sumCirc (constCirc n (-(m.1.1 : ZeroTopInt)))
  let prodCirc : AlgebraicCircuit ZeroTopInt n 1 := bigProdCirc diffCirc
  let rawC : AlgebraicCircuit ZeroTopInt n 1 := ltCirc prodCirc (constCirc n 0)
  have hbEval : ∀ (i : Fin n) (x : Fin n → ZeroTopInt),
      (bCirc i).eval (algInterpretation ZeroTopInt) x 0 =
        if x i < (1 : ZeroTopInt) then 1 else 0 := by
    intro i x
    simp [bCirc, eval_ltCirc, eval_inputCirc, eval_constCirc]
  have hsumEval : ∀ x : Fin n → ZeroTopInt,
      sumCirc.eval (algInterpretation ZeroTopInt) x 0 =
        ((Finset.univ.filter (fun i : Fin n => x i < (1 : ZeroTopInt))).card : ZeroTopInt) := by
    intro x
    simp only [sumCirc, eval_bigSumCirc, hbEval]
    rw [Finset.sum_boole]
  have hprodEval : ∀ x : Fin n → ZeroTopInt,
      prodCirc.eval (algInterpretation ZeroTopInt) x 0 = 0 ↔
        (Finset.univ.filter (fun i : Fin n => x i < (1 : ZeroTopInt))).card % 3 = 0 := by
    intro x
    simp only [prodCirc, eval_bigProdCirc, diffCirc, eval_addCirc, hsumEval, eval_constCirc]
    rw [Finset.prod_eq_zero_iff]
    set k := (Finset.univ.filter (fun i : Fin n => x i < (1 : ZeroTopInt))).card
    have hkLe : k ≤ n := (Finset.card_filter_le _ _).trans (by simp)
    constructor
    · rintro ⟨⟨m, hm⟩, -, hzero⟩
      have hEq : (k : ℤ) = (m.1 : ℤ) := by
        have hv : (k : ℤ) + -(m.1 : ℤ) = 0 := by
          simpa using congrArg ZeroTopInt.val hzero
        omega
      have hNat : k = m.1 := Int.ofNat.inj hEq
      rwa [hNat]
    · intro hmod
      refine ⟨⟨⟨k, Nat.lt_succ_of_le hkLe⟩, hmod⟩, Finset.mem_univ _, ?_⟩
      exact add_neg_cancel _
  have hrawEval : DecidesSlice rawC (zeroTopMod3Lang.slice n) := by
    rw [decidesSlice_iff]
    intro x
    simp only [rawC, eval_ltCirc, eval_constCirc]
    have hltZero : prodCirc.eval (algInterpretation ZeroTopInt) x 0 < (0 : ZeroTopInt) ↔
        prodCirc.eval (algInterpretation ZeroTopInt) x 0 ≠ (0 : ZeroTopInt) := by
      rw [ZeroTopInt.lt_iff]
      simp [ZeroTopInt.ext_iff]
    have hcount : ((List.ofFn x).countP (fun z => decide (z < (1 : ZeroTopInt)))) =
        (Finset.univ.filter (fun i : Fin n => x i < (1 : ZeroTopInt))).card := by
      rw [List.countP_ofFn]
      simp only [Finset.card_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h : x i < (1 : ZeroTopInt) <;> simp [h]
    have hsliceIff : zeroTopMod3Lang.slice n x = true ↔
        prodCirc.eval (algInterpretation ZeroTopInt) x 0 < (0 : ZeroTopInt) := by
      rw [Language.slice_eq_true_iff]
      change ((List.ofFn x).countP (fun z => decide (z < (1 : ZeroTopInt)))) % 3 ≠ 0 ↔ _
      rw [hcount, hltZero, not_iff_not, hprodEval]
    by_cases hlt : prodCirc.eval (algInterpretation ZeroTopInt) x 0 < (0 : ZeroTopInt)
    · simp [hlt, hsliceIff.mpr hlt]
    · have hf : zeroTopMod3Lang.slice n x = false := by
        cases hb : zeroTopMod3Lang.slice n x
        · rfl
        · exact absurd (hsliceIff.mp hb) hlt
      simp [hlt, hf]
  have hfan : rawC.FanInAtMost (max (n + 1) 2) := by
    have h2 : 2 ≤ max (n + 1) 2 := le_max_right _ _
    have hn1 : n + 1 ≤ max (n + 1) 2 := le_max_left _ _
    have hbFan : ∀ i : Fin n, (bCirc i).FanInAtMost (max (n + 1) 2) := fun i =>
      fanIn_ltCirc _ _ (fanIn_inputCirc _ _ _ _) (fanIn_constCirc _ _ _) h2
    have hsumFan : sumCirc.FanInAtMost (max (n + 1) 2) :=
      fanIn_bigSumCirc bCirc hbFan (by rw [Fintype.card_fin]; omega)
    have hcardM : Fintype.card mults ≤ n + 1 := by
      calc Fintype.card mults ≤ Fintype.card (Fin (n + 1)) := Fintype.card_subtype_le _
        _ = n + 1 := Fintype.card_fin (n + 1)
    have hprodFan : prodCirc.FanInAtMost (max (n + 1) 2) :=
      fanIn_bigProdCirc diffCirc
        (fun m => fanIn_addCirc _ _ hsumFan (fanIn_constCirc _ _ _) h2) (hcardM.trans hn1)
    exact fanIn_ltCirc _ _ hprodFan (fanIn_constCirc _ _ _) h2
  have hdepth : rawC.depth ≤ 7 := by
    have hbD : ∀ i : Fin n, (bCirc i).depth ≤ 2 := fun i =>
      depth_ltCirc_le _ _ (by rw [depth_inputCirc]; omega) (by rw [depth_constCirc])
    have hsumD : sumCirc.depth ≤ 3 := depth_bigSumCirc_le bCirc hbD
    have hdiffD : ∀ m : mults, (diffCirc m).depth ≤ 4 := fun m =>
      depth_addCirc_le _ _ hsumD (by rw [depth_constCirc]; omega)
    have hprodD : prodCirc.depth ≤ 5 := depth_bigProdCirc_le diffCirc hdiffD
    exact (depth_ltCirc_le _ _ hprodD (by rw [depth_constCirc]; omega)).trans (by omega)
  have hsize : rawC.size ≤ (n + 1) * (n * 2 + 5) + 4 := by
    have hbS : ∀ i : Fin n, (bCirc i).size ≤ 2 := fun i => by
      simp [bCirc, size_ltCirc, size_inputCirc, size_constCirc]
    have hsumS : sumCirc.size ≤ n * 2 + 1 :=
      (size_bigSumCirc_le bCirc hbS).trans (by simp)
    have hdiffS : ∀ m : mults, (diffCirc m).size ≤ n * 2 + 3 := fun m => by
      simp only [diffCirc, size_addCirc, size_constCirc]
      omega
    have hcardM : Fintype.card mults ≤ n + 1 := by
      calc Fintype.card mults ≤ Fintype.card (Fin (n + 1)) := Fintype.card_subtype_le _
        _ = n + 1 := Fintype.card_fin (n + 1)
    have hprodS : prodCirc.size ≤ (n + 1) * (n * 2 + 3) + 1 :=
      (size_bigProdCirc_le diffCirc hdiffS).trans
        (Nat.add_le_add_right (Nat.mul_le_mul_right _ hcardM) 1)
    have hrawS : rawC.size = prodCirc.size + 2 := by
      simp [rawC, size_ltCirc, size_constCirc]
    have hmul : (n + 1) * (n * 2 + 3) ≤ (n + 1) * (n * 2 + 5) :=
      Nat.mul_le_mul_left _ (by omega)
    omega
  obtain ⟨C', hsimp', _, _, heq', hd', hsz', _⟩ := exists_simple_balanced_circuit rawC hfan
  refine ⟨C', hsimp', decidesSlice_iff.mpr fun x =>
    (congrFun (congrFun heq' x) 0).trans (decidesSlice_iff.mp hrawEval x), ?_, ?_⟩
  · simpa [pow_zero, mul_one] using hd'.trans (Nat.mul_le_mul_left 2 hdepth)
  · have hpdepth : rawC.program.depth ≤ rawC.size := Program.depth_le_gateCount rawC.program
    have hbound1 : max (n + 1) 2 * (2 * rawC.program.depth + 1) + 1 ≤
        max (n + 1) 2 * (2 * ((n + 1) * (n * 2 + 5) + 4) + 1) + 1 :=
      Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) 1
    exact hsz'.trans (Nat.mul_le_mul hsize hbound1)

/-- Polynomial representation of any `foSumProdFlags` `NumTerm` over `ZeroTopInt` (`sign ≡ 0`). -/
private noncomputable def numTermPoly {L_a : ℕ → Type} {n v : ℕ}
    (aux : AuxInterp ZeroTopInt (Fin n) L_a) (env : Fin v → Fin n) :
    NumTerm ZeroTopInt circuitSig L_a foSumProdFlags v → MvPolynomial (Fin n) ℤ
  | .const c => MvPolynomial.C c.val
  | @NumTerm.weightApp _ _ _ _ _ k X args =>
    match k, X with
    | 1, () => MvPolynomial.X (circuitIndexEval env (args 0))
  | .auxApp g args => MvPolynomial.C (aux g (fun j => circuitIndexEval env (args j))).val
  | .add t₁ t₂ => numTermPoly aux env t₁ + numTermPoly aux env t₂
  | .mul t₁ t₂ => numTermPoly aux env t₁ * numTermPoly aux env t₂
  | .sign _ => 0
  | .cmpLt h _ _ => nomatch h
  | .sum _ k body => ∑ tup : Fin k → Fin n, numTermPoly aux (Fin.append env tup) body
  | .prod _ k body => ∏ tup : Fin k → Fin n, numTermPoly aux (Fin.append env tup) body
  | .max h _ _ => nomatch h

private theorem val_sum_zeroTopInt {ι : Type} (s : Finset ι) (f : ι → ZeroTopInt) :
    (∑ i ∈ s, f i).val = ∑ i ∈ s, (f i).val := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private theorem val_prod_zeroTopInt {ι : Type} (s : Finset ι) (f : ι → ZeroTopInt) :
    (∏ i ∈ s, f i).val = ∏ i ∈ s, (f i).val := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => simp [Finset.prod_insert ha, ih]

private theorem eval_numTermPoly {L_a : ℕ → Type} {n v : ℕ}
    (aux : AuxInterp ZeroTopInt (Fin n) L_a) (env : Fin v → Fin n)
    (t : NumTerm ZeroTopInt circuitSig L_a foSumProdFlags v) (x : Fin n → ZeroTopInt) :
    MvPolynomial.eval (fun i => (x i).val) (numTermPoly aux env t) =
      (t.eval (circuitStructure x) aux env).val := by
  induction t with
  | const c => simp [numTermPoly]
  | weightApp X args =>
    rename_i k
    match k, X with
    | 1, () =>
      simp [numTermPoly, indexTerm_eval_circuitStructure]
  | auxApp g args =>
    simp [numTermPoly, indexTerm_eval_circuitStructure]
  | add t₁ t₂ ih₁ ih₂ =>
    simp [numTermPoly, ih₁, ih₂]
  | mul t₁ t₂ ih₁ ih₂ =>
    simp [numTermPoly, ih₁, ih₂]
  | sign _ _ =>
    simp [numTermPoly]
  | cmpLt h _ _ => nomatch h
  | sum _ k body ih =>
    simp only [numTermPoly, map_sum, NumTerm.eval_sum, val_sum_zeroTopInt]
    exact Finset.sum_congr rfl fun tup _ => ih (Fin.append env tup)
  | prod _ k body ih =>
    simp only [numTermPoly, map_prod, NumTerm.eval_prod, val_prod_zeroTopInt]
    exact Finset.prod_congr rfl fun tup _ => ih (Fin.append env tup)
  | max h _ _ => nomatch h

/-- Base-`B` weighted degree of a monomial `α : Fin n →₀ ℕ`. -/
private def baseWeight (B : ℕ) {n : ℕ} (α : Fin n →₀ ℕ) : ℕ :=
  ∑ j : Fin n, α j * B ^ j.1

private theorem baseWeight_injective_aux {B : ℕ} (hB : 2 ≤ B) :
    ∀ {n : ℕ} (a b : Fin n → ℕ),
      (∀ j, a j < B) → (∀ j, b j < B) →
      (∑ j : Fin n, a j * B ^ j.1) = (∑ j : Fin n, b j * B ^ j.1) → a = b
  | 0, _, _, _, _, _ => funext fun j => j.elim0
  | n + 1, a, b, ha, hb, heq => by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at heq
    simp only [Fin.val_zero] at heq
    have hsplit : ∀ f : Fin (n + 1) → ℕ,
        f 0 * B ^ 0 + ∑ i : Fin n, f i.succ * B ^ (i.succ : ℕ) =
          f 0 + B * ∑ i : Fin n, f i.succ * B ^ i.1 := by
      intro f
      simp only [pow_zero, mul_one, Fin.val_succ, pow_succ, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hsplit a, hsplit b] at heq
    have h0 : a 0 = b 0 := by
      have hm := congrArg (· % B) heq
      rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (ha 0), Nat.mod_eq_of_lt (hb 0)] at hm
      exact hm
    have htail : ∑ i : Fin n, a i.succ * B ^ i.1 = ∑ i : Fin n, b i.succ * B ^ i.1 := by
      have hmul : B * ∑ i : Fin n, a i.succ * B ^ i.1 = B * ∑ i : Fin n, b i.succ * B ^ i.1 := by
        omega
      exact Nat.eq_of_mul_eq_mul_left (by omega) hmul
    have hsucc := baseWeight_injective_aux hB (fun i => a i.succ) (fun i => b i.succ)
      (fun i => ha i.succ) (fun i => hb i.succ) htail
    funext j
    refine Fin.cases h0 (fun i => congrFun hsucc i) j

private theorem baseWeight_injective {B n : ℕ} (hB : 2 ≤ B) {α β : Fin n →₀ ℕ}
    (hα : ∀ j, α j < B) (hβ : ∀ j, β j < B) (heq : baseWeight B α = baseWeight B β) :
    α = β := by
  ext j
  exact congrFun (baseWeight_injective_aux hB α β hα hβ heq) j

/-- Monomial dominance input encoding `x(ε)_j = (if ε_j then -1 else 1) * M ^ (B ^ j)`. -/
private def domInput (B M : ℕ) {n : ℕ} (ε : BitString n) : Fin n → ZeroTopInt :=
  fun j => ⟨(if ε j then (-1 : ℤ) else 1) * (M : ℤ) ^ (B ^ j.1)⟩

private theorem domInput_lt_one {B M n : ℕ} (hB : 2 ≤ B) (hM : 2 ≤ M)
    (ε : BitString n) (j : Fin n) :
    domInput B M ε j < (1 : ZeroTopInt) ↔ ε j = true := by
  have h1 : 1 ≤ B ^ j.1 := Nat.one_le_pow _ _ (by omega)
  have hpow : (2 : ℤ) ≤ (M : ℤ) ^ (B ^ j.1) := by
    have h2 : (M : ℤ) ≤ (M : ℤ) ^ (B ^ j.1) :=
      le_self_pow₀ (by omega : (1 : ℤ) ≤ M) (by omega)
    omega
  rw [ZeroTopInt.lt_iff]
  simp only [domInput, ZeroTopInt.one_val]
  cases h : ε j
  · simp only [Bool.false_eq_true, ↓reduceIte, one_mul, iff_false]
    rintro (⟨h0, _⟩ | ⟨_, _, hlt⟩) <;> omega
  · simp only [↓reduceIte, neg_mul, one_mul, iff_true]
    right
    exact ⟨by omega, by omega, by omega⟩

/-- Sign of a monomial `α` evaluated on the sign vector `ε ↦ if ε j then -1 else 1`. -/
private def monomialParity (n : ℕ) (α : Fin n →₀ ℕ) (ε : BitString n) : Bool :=
  decide ((Finset.univ.filter (fun j : Fin n => Odd (α j) ∧ ε j = true)).card % 2 ≠ 0)

private theorem prod_sign_eq {n : ℕ} (α : Fin n →₀ ℕ) (ε : BitString n) :
    (∏ j : Fin n, (if ε j then (-1 : ℤ) else 1) ^ (α j)) =
      if monomialParity n α ε then (-1 : ℤ) else 1 := by
  have hfac : ∀ j : Fin n,
      (if ε j then (-1 : ℤ) else 1) ^ (α j) =
        if Odd (α j) ∧ ε j = true then (-1 : ℤ) else 1 := by
    intro j
    cases hε : ε j
    · simp
    · simp only [↓reduceIte, and_true]
      rcases Nat.even_or_odd (α j) with he | ho
      · have hnot : ¬ Odd (α j) := Nat.not_odd_iff_even.mpr he
        simp [hnot, he.neg_one_pow]
      · simp [ho, ho.neg_one_pow]
  rw [Finset.prod_congr rfl fun j _ => hfac j, Finset.prod_ite, Finset.prod_const_one, mul_one,
    Finset.prod_const]
  unfold monomialParity
  set c := (Finset.univ.filter (fun j : Fin n => Odd (α j) ∧ ε j = true)).card
  rcases Nat.even_or_odd c with he | ho
  · have hmod : c % 2 = 0 := Nat.even_iff.mp he
    simp [hmod, he.neg_one_pow]
  · have hmod : c % 2 ≠ 0 := by rw [Nat.odd_iff.mp ho]; omega
    simp [hmod, ho.neg_one_pow]

/-- Monomial dominance theorem: if `P ≠ 0`, every monomial exponent in `P` is `< B`, and
`∑ |coeff| < M` (`B, M ≥ 2`), then on `domInput B M ε` the polynomial `P` never vanishes, and its
sign is determined solely by the leading coefficient sign and the `MOD_2` parity of the odd-degree
variables in its unique `baseWeight`-maximal monomial `α*`. -/
private theorem poly_domInput_spec {n B M : ℕ} (hB : 2 ≤ B) (hM : 2 ≤ M)
    (P : MvPolynomial (Fin n) ℤ) (hP : P ≠ 0)
    (hdeg : ∀ α ∈ P.support, ∀ j : Fin n, α j < B)
    (hcoeff : (∑ α ∈ P.support, (P.coeff α).natAbs) < M) :
    ∃ (αstar : Fin n →₀ ℕ) (posLead : Bool),
      ∀ ε : BitString n,
        MvPolynomial.eval (fun j => (domInput B M ε j).val) P ≠ 0 ∧
        (0 < MvPolynomial.eval (fun j => (domInput B M ε j).val) P ↔
          (monomialParity n αstar ε != posLead) = false) := by
  have hne : P.support.Nonempty := MvPolynomial.support_nonempty.mpr hP
  obtain ⟨αstar, hαmem, hαmax⟩ := Finset.exists_max_image P.support (baseWeight B) hne
  have hcne : P.coeff αstar ≠ 0 := MvPolynomial.mem_support_iff.mp hαmem
  refine ⟨αstar, decide (P.coeff αstar < 0), fun ε => ?_⟩
  have hmon : ∀ α : Fin n →₀ ℕ,
      (∏ j : Fin n, (domInput B M ε j).val ^ (α j)) =
        (if monomialParity n α ε then (-1 : ℤ) else 1) * (M : ℤ) ^ (baseWeight B α) := by
    intro α
    rw [← prod_sign_eq α ε]
    simp only [domInput, mul_pow, Finset.prod_mul_distrib]
    congr 1
    simp only [← pow_mul, ← Finset.prod_pow_eq_pow_sum, baseWeight, mul_comm]
  have heval : MvPolynomial.eval (fun j => (domInput B M ε j).val) P =
      P.coeff αstar * (if monomialParity n αstar ε then (-1 : ℤ) else 1) *
        (M : ℤ) ^ (baseWeight B αstar) +
      ∑ α ∈ P.support.erase αstar,
        P.coeff α * (if monomialParity n α ε then (-1 : ℤ) else 1) *
          (M : ℤ) ^ (baseWeight B α) := by
    rw [MvPolynomial.eval_eq', ← Finset.add_sum_erase _ _ hαmem]
    congr 1
    · rw [hmon αstar, mul_assoc]
    · refine Finset.sum_congr rfl fun α _ => by rw [hmon α, mul_assoc]
  set lead : ℤ := P.coeff αstar * (if monomialParity n αstar ε then (-1 : ℤ) else 1)
  set rem : ℤ := ∑ α ∈ P.support.erase αstar,
    P.coeff α * (if monomialParity n α ε then (-1 : ℤ) else 1) * (M : ℤ) ^ (baseWeight B α)
  have hMpos : (0 : ℤ) < (M : ℤ) ^ (baseWeight B αstar) := by positivity
  have hremBound : |rem| < (M : ℤ) ^ (baseWeight B αstar) := by
    by_cases herase : (P.support.erase αstar).Nonempty
    · obtain ⟨α₀, hα₀⟩ := herase
      have hα₀mem : α₀ ∈ P.support := Finset.mem_of_mem_erase hα₀
      have hα₀ne : α₀ ≠ αstar := Finset.ne_of_mem_erase hα₀
      have hWlt : baseWeight B α₀ < baseWeight B αstar := by
        have hle := hαmax α₀ hα₀mem
        have hneW : baseWeight B α₀ ≠ baseWeight B αstar := fun heq =>
          hα₀ne (baseWeight_injective hB (hdeg α₀ hα₀mem) (hdeg αstar hαmem) heq)
        omega
      have hWpos : 1 ≤ baseWeight B αstar := by omega
      have htermLe : ∀ α ∈ P.support.erase αstar,
          |P.coeff α * (if monomialParity n α ε then (-1 : ℤ) else 1) *
            (M : ℤ) ^ (baseWeight B α)| ≤
            |(P.coeff α : ℤ)| * (M : ℤ) ^ (baseWeight B αstar - 1) := by
        intro α hα
        have hαm : α ∈ P.support := Finset.mem_of_mem_erase hα
        have hαne : α ≠ αstar := Finset.ne_of_mem_erase hα
        have hltW : baseWeight B α < baseWeight B αstar := by
          have hle := hαmax α hαm
          have hneW : baseWeight B α ≠ baseWeight B αstar := fun heq =>
            hαne (baseWeight_injective hB (hdeg α hαm) (hdeg αstar hαmem) heq)
          omega
        have hs1 : |(if monomialParity n α ε then (-1 : ℤ) else 1)| = 1 := by
          cases monomialParity n α ε <;> simp
        have hMpowNonneg : (0 : ℤ) ≤ (M : ℤ) ^ (baseWeight B α) :=
          pow_nonneg (by omega) _
        rw [abs_mul, abs_mul, hs1, mul_one, abs_of_nonneg hMpowNonneg]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ (by omega : (1 : ℤ) ≤ M) (by omega)) (abs_nonneg (P.coeff α))
      have hsumAbs : (∑ α ∈ P.support.erase αstar, |(P.coeff α : ℤ)|) < (M : ℤ) := by
        have hsub : (∑ α ∈ P.support.erase αstar, (P.coeff α).natAbs) ≤
            ∑ α ∈ P.support, (P.coeff α).natAbs :=
          Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)
        have hcast : (∑ α ∈ P.support.erase αstar, |(P.coeff α : ℤ)|) =
            ((∑ α ∈ P.support.erase αstar, (P.coeff α).natAbs : ℕ) : ℤ) := by
          rw [Nat.cast_sum]
          refine Finset.sum_congr rfl fun α _ => (Int.natCast_natAbs _).symm
        rw [hcast]
        exact_mod_cast lt_of_le_of_lt hsub hcoeff
      calc |rem|
          ≤ ∑ α ∈ P.support.erase αstar,
              |P.coeff α * (if monomialParity n α ε then (-1 : ℤ) else 1) *
                (M : ℤ) ^ (baseWeight B α)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ α ∈ P.support.erase αstar,
              |(P.coeff α : ℤ)| * (M : ℤ) ^ (baseWeight B αstar - 1) :=
            Finset.sum_le_sum htermLe
        _ = (∑ α ∈ P.support.erase αstar, |(P.coeff α : ℤ)|) *
              (M : ℤ) ^ (baseWeight B αstar - 1) := (Finset.sum_mul _ _ _).symm
        _ < (M : ℤ) * (M : ℤ) ^ (baseWeight B αstar - 1) :=
            mul_lt_mul_of_pos_right hsumAbs (by positivity)
        _ = (M : ℤ) ^ (baseWeight B αstar) := by
            rw [← pow_succ', Nat.sub_add_cancel hWpos]
    · rw [Finset.not_nonempty_iff_eq_empty] at herase
      have hrem0 : rem = 0 := by simp [rem, herase]
      rw [hrem0, abs_zero]
      exact hMpos
  have hleadNe : lead ≠ 0 := by
    dsimp only [lead]
    cases monomialParity n αstar ε <;> simp [hcne]
  have hleadAbs : (1 : ℤ) ≤ |lead| := by
    have : (0 : ℤ) < |lead| := abs_pos.mpr hleadNe
    omega
  rw [heval]
  change lead * (M : ℤ) ^ (baseWeight B αstar) + rem ≠ 0 ∧
    (0 < lead * (M : ℤ) ^ (baseWeight B αstar) + rem ↔ _)
  have hmain : (M : ℤ) ^ (baseWeight B αstar) ≤ |lead * (M : ℤ) ^ (baseWeight B αstar)| := by
    rw [abs_mul, abs_of_pos hMpos]
    exact le_mul_of_one_le_left (le_of_lt hMpos) hleadAbs
  have hltAbs : |rem| < |lead * (M : ℤ) ^ (baseWeight B αstar)| := lt_of_lt_of_le hremBound hmain
  constructor
  · intro hzero
    have hreq : rem = -(lead * (M : ℤ) ^ (baseWeight B αstar)) := by omega
    rw [hreq, abs_neg] at hltAbs
    exact lt_irrefl _ hltAbs
  · have hposIff : 0 < lead * (M : ℤ) ^ (baseWeight B αstar) + rem ↔ 0 < lead := by
      rcases lt_or_gt_of_ne hleadNe with hneg | hpos
      · have h1 : lead * (M : ℤ) ^ (baseWeight B αstar) ≤ -((M : ℤ) ^ (baseWeight B αstar)) := by
          have : lead ≤ -1 := by omega
          nlinarith
        have h2 : rem < (M : ℤ) ^ (baseWeight B αstar) := (abs_lt.mp hremBound).2
        constructor
        · intro hp; omega
        · intro hp; omega
      · have h1 : (M : ℤ) ^ (baseWeight B αstar) ≤ lead * (M : ℤ) ^ (baseWeight B αstar) := by
          have : 1 ≤ lead := by omega
          nlinarith
        have h2 : -((M : ℤ) ^ (baseWeight B αstar)) < rem := (abs_lt.mp hremBound).1
        constructor
        · intro _; exact hpos
        · intro _; omega
    rw [hposIff]
    dsimp only [lead]
    cases monomialParity n αstar ε
    · by_cases hc : P.coeff αstar < 0
      · simp only [Bool.false_eq_true, ↓reduceIte, mul_one, hc, decide_true, Bool.false_bne,
          Bool.true_eq_false, iff_false]
        omega
      · simp only [Bool.false_eq_true, ↓reduceIte, mul_one, hc, decide_false, bne_self_eq_false,
          iff_true]
        omega
    · by_cases hc : P.coeff αstar < 0
      · simp only [↓reduceIte, hc, decide_true, bne_self_eq_false, iff_true]
        omega
      · simp only [↓reduceIte, hc, decide_false, Bool.true_bne, Bool.not_false, Bool.true_eq_false,
          iff_false]
        omega

/-- Collect all polynomials evaluated at `numEq` and `numLt` atoms inside a formula `φ` (together
with their differences `P₂ - P₁`) across all environments `env : Fin v → Fin n`. -/
private noncomputable def formulaAtomPolys {L_a : ℕ → Type} {n : ℕ}
    (aux : AuxInterp ZeroTopInt (Fin n) L_a) :
    ∀ {v : ℕ}, FOFormula ZeroTopInt circuitSig L_a foSumProdFlags v →
      Finset (MvPolynomial (Fin n) ℤ)
  | _, .idxEq _ _ => ∅
  | _, .idxLt _ _ => ∅
  | _, .relApp _ _ => ∅
  | v, .numEq t₁ t₂ =>
    Finset.univ.biUnion fun env : Fin v → Fin n =>
      let P₁ := numTermPoly aux env t₁
      let P₂ := numTermPoly aux env t₂
      {P₁, P₂, P₂ - P₁}
  | v, .numLt t₁ t₂ =>
    Finset.univ.biUnion fun env : Fin v → Fin n =>
      let P₁ := numTermPoly aux env t₁
      let P₂ := numTermPoly aux env t₂
      {P₁, P₂, P₂ - P₁}
  | _, .not φ => formulaAtomPolys aux φ
  | _, .and φ ψ => formulaAtomPolys aux φ ∪ formulaAtomPolys aux ψ
  | _, .or φ ψ => formulaAtomPolys aux φ ∪ formulaAtomPolys aux ψ
  | _, .imp φ ψ => formulaAtomPolys aux φ ∪ formulaAtomPolys aux ψ
  | _, .iff φ ψ => formulaAtomPolys aux φ ∪ formulaAtomPolys aux ψ
  | _, .ex φ => formulaAtomPolys aux φ
  | _, .all φ => formulaAtomPolys aux φ

/-- Construct an `AC⁰[2]` circuit (`Unbounded.extSignature`) computing `modGate 2` (or its
negation) on the subset of inputs `j` where `Odd (α j)`. -/
private noncomputable def paritySubsetCirc {n : ℕ} (α : Fin n →₀ ℕ) (negate : Bool) :
    Circuit Boolean.Unbounded.extSignature n 1 :=
  let oddSet := Finset.univ.filter (fun j : Fin n => Odd (α j))
  let m := oddSet.card
  let e : Fin m ≃ {j : Fin n // j ∈ oddSet} := (Fintype.equivFinOfCardEq (by simp [m])).symm
  let base : Circuit Boolean.Unbounded.extSignature n 1 :=
    Circuit.oneGate (σ := Boolean.Unbounded.extSignature) (.gate m) (fun a => (e a).1)
  if negate then
    Boolean.Unbounded.notCircuit Boolean.Unbounded.toExt base
  else
    base

private theorem eval_paritySubsetCirc {n : ℕ} (α : Fin n →₀ ℕ) (negate : Bool) (ε : BitString n) :
    (paritySubsetCirc α negate).eval (Boolean.Unbounded.extInterpretation (Boolean.modGate 2)) ε 0 =
      (monomialParity n α ε != negate) := by
  unfold paritySubsetCirc
  set oddSet := Finset.univ.filter (fun j : Fin n => Odd (α j))
  set m := oddSet.card
  let e : Fin m ≃ {j : Fin n // j ∈ oddSet} := (Fintype.equivFinOfCardEq (by simp [m])).symm
  have hbase : (Circuit.oneGate (σ := Boolean.Unbounded.extSignature) (.gate m)
      (fun a => (e a).1)).eval (Boolean.Unbounded.extInterpretation (Boolean.modGate 2)) ε 0 =
      monomialParity n α ε := by
    rw [Circuit.eval_oneGate, Boolean.Unbounded.extInterpretation_gate, Boolean.modGate,
      monomialParity]
    have hcard : (Finset.univ.filter (fun i : Fin m => ε (e i).1 = true)).card =
        (Finset.univ.filter (fun j : Fin n => Odd (α j) ∧ ε j = true)).card := by
      refine Finset.card_bij (fun a _ => (e a).1) ?_ ?_ ?_
      · intro a ha
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
        have hm := (e a).2
        simp only [oddSet, Finset.mem_filter, Finset.mem_univ, true_and] at hm
        exact ⟨hm, ha⟩
      · intro a₁ _ a₂ _ h
        exact e.injective (Subtype.ext h)
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        have hm : j ∈ oddSet := by simp [oddSet, hj.1]
        refine ⟨e.symm ⟨j, hm⟩, ?_, by simp⟩
        simp [hj.2]
    rw [hcard]
  cases negate
  · simpa using hbase
  · dsimp only
    simp only [↓reduceIte]
    rw [Boolean.Unbounded.eval_notCircuit]
    simpa [Bool.bne_true] using congrArg (! ·) hbase

private theorem size_paritySubsetCirc_le {n : ℕ} (α : Fin n →₀ ℕ) (negate : Bool) :
    (paritySubsetCirc α negate).size ≤ 2 := by
  unfold paritySubsetCirc
  cases negate
  · simp [Circuit.size_oneGate]
  · simp [Boolean.Unbounded.size_notCircuit, Circuit.size_oneGate]

private theorem depth_paritySubsetCirc_le {n : ℕ} (α : Fin n →₀ ℕ) (negate : Bool) :
    (paritySubsetCirc α negate).depth ≤ 2 := by
  unfold paritySubsetCirc
  cases negate
  · simp [Circuit.depth_oneGate]
  · exact (Boolean.Unbounded.depth_notCircuit_le _).trans (by simp [Circuit.depth_oneGate])

/-- Compile any `FO_{ZeroTopInt}[Arb] + SUM + PROD` formula evaluated on `domInput B M ε`
(whenever `(B, M)` dominates all atom polynomials of `φ`) into a constant-depth, polynomial-size
Boolean `AC⁰[2]` circuit. -/
private theorem foFormula_zeroTop_to_AC0Mod2 {L_a : ℕ → Type} :
    ∀ {v : ℕ} (φ : FOFormula ZeroTopInt circuitSig L_a foSumProdFlags v),
      ∃ (D : ℕ) (s : ℕ → ℕ), PolynomiallyBounded s ∧
        ∀ (n B M : ℕ), 2 ≤ B → 2 ≤ M →
          ∀ (aux : AuxInterp ZeroTopInt (Fin n) L_a),
            (∀ P ∈ formulaAtomPolys aux φ,
              (∀ α ∈ P.support, ∀ j : Fin n, α j < B) ∧
              (∑ α ∈ P.support, (P.coeff α).natAbs) < M) →
            ∀ (env : Fin v → Fin n),
              ∃ C : Circuit Boolean.Unbounded.extSignature n 1,
                (∀ ε : BitString n,
                  C.eval (Boolean.Unbounded.extInterpretation (Boolean.modGate 2)) ε 0 =
                    @decide (φ.Realize (circuitStructure (domInput B M ε)) aux env)
                      (Classical.propDecidable _)) ∧
                C.depth ≤ D ∧ C.size ≤ s n
  | _, .idxEq h₁ h₂ =>
    ⟨1, fun _ => 1, by fun_prop, fun n _ _ _ _ _ _ env =>
      ⟨Boolean.Unbounded.constCircuit Boolean.Unbounded.toExt
          (decide (circuitIndexEval env h₁ = circuitIndexEval env h₂)),
        fun ε => by
          rw [Boolean.Unbounded.eval_constCircuit]
          simp [indexTerm_eval_circuitStructure],
        Boolean.Unbounded.depth_constCircuit_le _,
        by rw [Boolean.Unbounded.size_constCircuit]⟩⟩
  | _, .idxLt h₁ h₂ =>
    ⟨1, fun _ => 1, by fun_prop, fun n _ _ _ _ _ _ env =>
      ⟨Boolean.Unbounded.constCircuit Boolean.Unbounded.toExt
          (decide (circuitIndexEval env h₁ < circuitIndexEval env h₂)),
        fun ε => by
          rw [Boolean.Unbounded.eval_constCircuit]
          simp [indexTerm_eval_circuitStructure],
        Boolean.Unbounded.depth_constCircuit_le _,
        by rw [Boolean.Unbounded.size_constCircuit]⟩⟩
  | _, .relApp P _ => nomatch P
  | _, .numEq t₁ t₂ =>
    ⟨1, fun _ => 1, by fun_prop, fun n B M hB hM aux hdom env => by
      let P₁ := numTermPoly aux env t₁
      let P₂ := numTermPoly aux env t₂
      let Pdiff := P₂ - P₁
      have hPdiffMem : Pdiff ∈ formulaAtomPolys aux (.numEq t₁ t₂) := by
        simp only [formulaAtomPolys, Finset.mem_biUnion, Finset.mem_univ, true_and]
        exact ⟨env, by simp [Pdiff, P₁, P₂]⟩
      by_cases hzero : Pdiff = 0
      · refine ⟨Boolean.Unbounded.constCircuit Boolean.Unbounded.toExt true, fun ε => ?_,
          Boolean.Unbounded.depth_constCircuit_le _, by rw [Boolean.Unbounded.size_constCircuit]⟩
        rw [Boolean.Unbounded.eval_constCircuit]
        have heq : t₁.eval (circuitStructure (domInput B M ε)) aux env =
            t₂.eval (circuitStructure (domInput B M ε)) aux env := by
          have h1 := eval_numTermPoly aux env t₁ (domInput B M ε)
          have h2 := eval_numTermPoly aux env t₂ (domInput B M ε)
          have hPeq : P₁ = P₂ := (sub_eq_zero.mp hzero).symm
          exact ZeroTopInt.ext (h1.symm.trans ((congrArg (MvPolynomial.eval _) hPeq).trans h2))
        simp [heq]
      · obtain ⟨hdeg, hcoeff⟩ := hdom Pdiff hPdiffMem
        obtain ⟨_, _, hspec⟩ := poly_domInput_spec hB hM Pdiff hzero hdeg hcoeff
        refine ⟨Boolean.Unbounded.constCircuit Boolean.Unbounded.toExt false, fun ε => ?_,
          Boolean.Unbounded.depth_constCircuit_le _, by rw [Boolean.Unbounded.size_constCircuit]⟩
        rw [Boolean.Unbounded.eval_constCircuit]
        have hne : t₁.eval (circuitStructure (domInput B M ε)) aux env ≠
            t₂.eval (circuitStructure (domInput B M ε)) aux env := by
          intro heq
          have h1 := eval_numTermPoly aux env t₁ (domInput B M ε)
          have h2 := eval_numTermPoly aux env t₂ (domInput B M ε)
          have h0 : MvPolynomial.eval (fun j => (domInput B M ε j).val) Pdiff = 0 := by
            dsimp only [Pdiff, P₁, P₂]
            rw [map_sub, h1, h2, heq, sub_self]
          exact (hspec ε).1 h0
        simp [hne]⟩
  | _, .numLt t₁ t₂ =>
    ⟨2, fun _ => 2, by fun_prop, fun n B M hB hM aux hdom env => by
      let P₁ := numTermPoly aux env t₁
      let P₂ := numTermPoly aux env t₂
      let Pdiff := P₂ - P₁
      have hmem1 : P₁ ∈ formulaAtomPolys aux (.numLt t₁ t₂) := by
        simp only [formulaAtomPolys, Finset.mem_biUnion, Finset.mem_univ, true_and]
        exact ⟨env, by simp [P₁]⟩
      have hmem2 : P₂ ∈ formulaAtomPolys aux (.numLt t₁ t₂) := by
        simp only [formulaAtomPolys, Finset.mem_biUnion, Finset.mem_univ, true_and]
        exact ⟨env, by simp [P₂]⟩
      have hmemD : Pdiff ∈ formulaAtomPolys aux (.numLt t₁ t₂) := by
        simp only [formulaAtomPolys, Finset.mem_biUnion, Finset.mem_univ, true_and]
        exact ⟨env, by simp [Pdiff, P₁, P₂]⟩
      by_cases h1 : P₁ = 0
      · refine ⟨Boolean.Unbounded.constCircuit Boolean.Unbounded.toExt false, fun ε => ?_,
          (Boolean.Unbounded.depth_constCircuit_le _).trans (by omega),
          by rw [Boolean.Unbounded.size_constCircuit]; dsimp only; omega⟩
        rw [Boolean.Unbounded.eval_constCircuit]
        have hv1 : (t₁.eval (circuitStructure (domInput B M ε)) aux env).val = 0 := by
          rw [← eval_numTermPoly aux env t₁ (domInput B M ε),
            show numTermPoly aux env t₁ = 0 from h1, map_zero]
        have hnot : ¬ (t₁.eval (circuitStructure (domInput B M ε)) aux env <
            t₂.eval (circuitStructure (domInput B M ε)) aux env) := by
          rw [ZeroTopInt.lt_iff]
          simp [hv1]
        simp [hnot]
      · obtain ⟨hd1, hc1⟩ := hdom P₁ hmem1
        obtain ⟨_, _, hspec1⟩ := poly_domInput_spec hB hM P₁ h1 hd1 hc1
        by_cases h2 : P₂ = 0
        · refine ⟨Boolean.Unbounded.constCircuit Boolean.Unbounded.toExt true, fun ε => ?_,
            (Boolean.Unbounded.depth_constCircuit_le _).trans (by omega),
            by rw [Boolean.Unbounded.size_constCircuit]; dsimp only; omega⟩
          rw [Boolean.Unbounded.eval_constCircuit]
          have hv2 : (t₂.eval (circuitStructure (domInput B M ε)) aux env).val = 0 := by
            rw [← eval_numTermPoly aux env t₂ (domInput B M ε),
              show numTermPoly aux env t₂ = 0 from h2, map_zero]
          have hv1ne : (t₁.eval (circuitStructure (domInput B M ε)) aux env).val ≠ 0 := by
            rw [← eval_numTermPoly aux env t₁ (domInput B M ε)]
            exact (hspec1 ε).1
          have hlt : t₁.eval (circuitStructure (domInput B M ε)) aux env <
              t₂.eval (circuitStructure (domInput B M ε)) aux env := by
            rw [ZeroTopInt.lt_iff]
            exact Or.inl ⟨hv2, hv1ne⟩
          simp [hlt]
        · obtain ⟨hd2, hc2⟩ := hdom P₂ hmem2
          obtain ⟨_, _, hspec2⟩ := poly_domInput_spec hB hM P₂ h2 hd2 hc2
          by_cases hD : Pdiff = 0
          · refine ⟨Boolean.Unbounded.constCircuit Boolean.Unbounded.toExt false, fun ε => ?_,
              (Boolean.Unbounded.depth_constCircuit_le _).trans (by omega),
              by rw [Boolean.Unbounded.size_constCircuit]; dsimp only; omega⟩
            rw [Boolean.Unbounded.eval_constCircuit]
            have hPeq : P₁ = P₂ := (sub_eq_zero.mp hD).symm
            have heq : t₁.eval (circuitStructure (domInput B M ε)) aux env =
                t₂.eval (circuitStructure (domInput B M ε)) aux env := by
              have ev1 := eval_numTermPoly aux env t₁ (domInput B M ε)
              have ev2 := eval_numTermPoly aux env t₂ (domInput B M ε)
              exact ZeroTopInt.ext
                (ev1.symm.trans ((congrArg (MvPolynomial.eval _) hPeq).trans ev2))
            simp [heq]
          · obtain ⟨hdD, hcD⟩ := hdom Pdiff hmemD
            obtain ⟨αstar, posLead, hspecD⟩ := poly_domInput_spec hB hM Pdiff hD hdD hcD
            refine ⟨paritySubsetCirc αstar (!posLead), fun ε => ?_,
              depth_paritySubsetCirc_le αstar (!posLead),
              size_paritySubsetCirc_le αstar (!posLead)⟩
            rw [eval_paritySubsetCirc]
            have hltIff : t₁.eval (circuitStructure (domInput B M ε)) aux env <
                t₂.eval (circuitStructure (domInput B M ε)) aux env ↔
                0 < MvPolynomial.eval (fun j => (domInput B M ε j).val) Pdiff := by
              have hv1 := eval_numTermPoly aux env t₁ (domInput B M ε)
              have hv2 := eval_numTermPoly aux env t₂ (domInput B M ε)
              have hv1ne : (t₁.eval (circuitStructure (domInput B M ε)) aux env).val ≠ 0 := by
                rw [← hv1]; exact (hspec1 ε).1
              have hv2ne : (t₂.eval (circuitStructure (domInput B M ε)) aux env).val ≠ 0 := by
                rw [← hv2]; exact (hspec2 ε).1
              rw [ZeroTopInt.lt_iff]
              simp only [hv1ne, hv2ne, ne_eq, not_false_eq_true, false_and, false_or, true_and]
              dsimp only [Pdiff, P₁, P₂]
              rw [map_sub, hv1, hv2, sub_pos]
            simp only [FOFormula.realize_numLt]
            rw [Bool.eq_iff_iff, decide_eq_true_iff, hltIff, (hspecD ε).2]
            cases monomialParity n αstar ε <;> cases posLead <;> simp⟩
  | _, .not φ => by
    obtain ⟨D, s, hs, ih⟩ := foFormula_zeroTop_to_AC0Mod2 φ
    refine ⟨D + 1, fun n => s n + 1, by fun_prop, fun n B M hB hM aux hdom env => ?_⟩
    obtain ⟨C, he, hd, hsz⟩ := ih n B M hB hM aux hdom env
    refine ⟨Boolean.Unbounded.notCircuit Boolean.Unbounded.toExt C, fun ε => ?_,
      (Boolean.Unbounded.depth_notCircuit_le C).trans (Nat.add_le_add_right hd 1),
      by rw [Boolean.Unbounded.size_notCircuit]; dsimp only; omega⟩
    rw [Boolean.Unbounded.eval_notCircuit, he, Bool.eq_iff_iff]
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_iff,
      FOFormula.realize_not]
  | _, .and φ ψ => by
    obtain ⟨D₁, s₁, hs₁, ih₁⟩ := foFormula_zeroTop_to_AC0Mod2 φ
    obtain ⟨D₂, s₂, hs₂, ih₂⟩ := foFormula_zeroTop_to_AC0Mod2 ψ
    refine ⟨max D₁ D₂ + 1, fun n => s₁ n + s₂ n + 1, by fun_prop,
      fun n B M hB hM aux hdom env => ?_⟩
    obtain ⟨C₁, he₁, hd₁, hsz₁⟩ := ih₁ n B M hB hM aux
      (fun P hP => hdom P (Finset.mem_union_left _ hP)) env
    obtain ⟨C₂, he₂, hd₂, hsz₂⟩ := ih₂ n B M hB hM aux
      (fun P hP => hdom P (Finset.mem_union_right _ hP)) env
    refine ⟨Boolean.Unbounded.binCircuit Boolean.Unbounded.toExt (.and 2) rfl C₁ C₂, fun ε => ?_,
      (Boolean.Unbounded.depth_binCircuit_le _ _ C₁ C₂).trans
        (Nat.add_le_add_right (max_le_max hd₁ hd₂) 1),
      by rw [Boolean.Unbounded.size_binCircuit]; dsimp only; omega⟩
    rw [Boolean.Unbounded.eval_binCircuit_and, he₁, he₂, Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, decide_eq_true_iff, FOFormula.realize_and]
  | _, .or φ ψ => by
    obtain ⟨D₁, s₁, hs₁, ih₁⟩ := foFormula_zeroTop_to_AC0Mod2 φ
    obtain ⟨D₂, s₂, hs₂, ih₂⟩ := foFormula_zeroTop_to_AC0Mod2 ψ
    refine ⟨max D₁ D₂ + 1, fun n => s₁ n + s₂ n + 1, by fun_prop,
      fun n B M hB hM aux hdom env => ?_⟩
    obtain ⟨C₁, he₁, hd₁, hsz₁⟩ := ih₁ n B M hB hM aux
      (fun P hP => hdom P (Finset.mem_union_left _ hP)) env
    obtain ⟨C₂, he₂, hd₂, hsz₂⟩ := ih₂ n B M hB hM aux
      (fun P hP => hdom P (Finset.mem_union_right _ hP)) env
    refine ⟨Boolean.Unbounded.binCircuit Boolean.Unbounded.toExt (.or 2) rfl C₁ C₂, fun ε => ?_,
      (Boolean.Unbounded.depth_binCircuit_le _ _ C₁ C₂).trans
        (Nat.add_le_add_right (max_le_max hd₁ hd₂) 1),
      by rw [Boolean.Unbounded.size_binCircuit]; dsimp only; omega⟩
    rw [Boolean.Unbounded.eval_binCircuit_or, he₁, he₂, Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, decide_eq_true_iff, FOFormula.realize_or]
  | _, .imp φ ψ => by
    obtain ⟨D₁, s₁, hs₁, ih₁⟩ := foFormula_zeroTop_to_AC0Mod2 φ
    obtain ⟨D₂, s₂, hs₂, ih₂⟩ := foFormula_zeroTop_to_AC0Mod2 ψ
    refine ⟨max (D₁ + 1) D₂ + 1, fun n => s₁ n + s₂ n + 2, by fun_prop,
      fun n B M hB hM aux hdom env => ?_⟩
    obtain ⟨C₁, he₁, hd₁, hsz₁⟩ := ih₁ n B M hB hM aux
      (fun P hP => hdom P (Finset.mem_union_left _ hP)) env
    obtain ⟨C₂, he₂, hd₂, hsz₂⟩ := ih₂ n B M hB hM aux
      (fun P hP => hdom P (Finset.mem_union_right _ hP)) env
    let C₁' := Boolean.Unbounded.notCircuit Boolean.Unbounded.toExt C₁
    refine ⟨Boolean.Unbounded.binCircuit Boolean.Unbounded.toExt (.or 2) rfl C₁' C₂, fun ε => ?_,
      (Boolean.Unbounded.depth_binCircuit_le _ _ C₁' C₂).trans
        (Nat.add_le_add_right (max_le_max ((Boolean.Unbounded.depth_notCircuit_le C₁).trans
          (Nat.add_le_add_right hd₁ 1)) hd₂) 1),
      by simp [C₁', Boolean.Unbounded.size_binCircuit, Boolean.Unbounded.size_notCircuit]; omega⟩
    rw [Boolean.Unbounded.eval_binCircuit_or, Boolean.Unbounded.eval_notCircuit, he₁, he₂,
      Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_iff,
      FOFormula.realize_imp]
    tauto
  | _, .iff φ ψ => by
    obtain ⟨D₁, s₁, hs₁, ih₁⟩ := foFormula_zeroTop_to_AC0Mod2 φ
    obtain ⟨D₂, s₂, hs₂, ih₂⟩ := foFormula_zeroTop_to_AC0Mod2 ψ
    refine ⟨max (max D₁ D₂ + 1) (max (D₁ + 1) (D₂ + 1) + 1) + 1,
      fun n => 2 * (s₁ n + s₂ n) + 5, by fun_prop, fun n B M hB hM aux hdom env => ?_⟩
    obtain ⟨C₁, he₁, hd₁, hsz₁⟩ := ih₁ n B M hB hM aux
      (fun P hP => hdom P (Finset.mem_union_left _ hP)) env
    obtain ⟨C₂, he₂, hd₂, hsz₂⟩ := ih₂ n B M hB hM aux
      (fun P hP => hdom P (Finset.mem_union_right _ hP)) env
    let nC₁ := Boolean.Unbounded.notCircuit Boolean.Unbounded.toExt C₁
    let nC₂ := Boolean.Unbounded.notCircuit Boolean.Unbounded.toExt C₂
    let bothT := Boolean.Unbounded.binCircuit Boolean.Unbounded.toExt (.and 2) rfl C₁ C₂
    let bothF := Boolean.Unbounded.binCircuit Boolean.Unbounded.toExt (.and 2) rfl nC₁ nC₂
    refine ⟨Boolean.Unbounded.binCircuit Boolean.Unbounded.toExt (.or 2) rfl bothT bothF,
      fun ε => ?_, ?_, ?_⟩
    · simp only [bothT, bothF, nC₁, nC₂, Boolean.Unbounded.eval_binCircuit_or,
        Boolean.Unbounded.eval_binCircuit_and, Boolean.Unbounded.eval_notCircuit, he₁, he₂]
      rw [Bool.eq_iff_iff]
      simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
        decide_eq_true_iff, FOFormula.realize_iff]
      tauto
    · have hdT : bothT.depth ≤ max D₁ D₂ + 1 :=
        (Boolean.Unbounded.depth_binCircuit_le _ _ C₁ C₂).trans
          (Nat.add_le_add_right (max_le_max hd₁ hd₂) 1)
      have hdF : bothF.depth ≤ max (D₁ + 1) (D₂ + 1) + 1 :=
        (Boolean.Unbounded.depth_binCircuit_le _ _ nC₁ nC₂).trans
          (Nat.add_le_add_right (max_le_max
            ((Boolean.Unbounded.depth_notCircuit_le C₁).trans (Nat.add_le_add_right hd₁ 1))
            ((Boolean.Unbounded.depth_notCircuit_le C₂).trans (Nat.add_le_add_right hd₂ 1))) 1)
      exact (Boolean.Unbounded.depth_binCircuit_le _ _ bothT bothF).trans
        (Nat.add_le_add_right (max_le_max hdT hdF) 1)
    · simp only [bothT, bothF, nC₁, nC₂, Boolean.Unbounded.size_binCircuit,
        Boolean.Unbounded.size_notCircuit]
      omega
  | _, .ex φ => by
    obtain ⟨D, s, hs, ih⟩ := foFormula_zeroTop_to_AC0Mod2 φ
    refine ⟨D + 1, fun n => n * s n + 1, by fun_prop, fun n B M hB hM aux hdom env => ?_⟩
    choose cs hce hcd hcsz using fun a : Fin n => ih n B M hB hM aux hdom (Fin.snoc env a)
    let C := (Circuit.oneGate (σ := Boolean.Unbounded.extSignature) (.ac (.or n)) id).comp
      (Circuit.pi cs)
    refine ⟨C, fun ε => ?_, ?_, ?_⟩
    · simp only [C, Circuit.eval_comp, Circuit.eval_oneGate, Circuit.eval_pi,
        Boolean.Unbounded.extInterpretation_ac, Boolean.Unbounded.interpretation_or, hce]
      rw [Bool.eq_iff_iff]
      simp only [decide_eq_true_iff, FOFormula.realize_ex, id_eq]
    · calc C.depth
          ≤ (Circuit.oneGate (σ := Boolean.Unbounded.extSignature) (.ac (.or n)) id).depth +
              (Circuit.pi cs).depth := Circuit.depth_comp_le _ _
        _ = 1 + (Circuit.pi cs).depth := by rw [Circuit.depth_oneGate]
        _ ≤ 1 + D := Nat.add_le_add_left (Circuit.depth_pi_le cs hcd) 1
        _ = D + 1 := Nat.add_comm 1 D
    · simp only [C, Circuit.size_comp, Circuit.size_pi, Circuit.size_oneGate]
      have hsum : ∑ a : Fin n, (cs a).size ≤ ∑ _ : Fin n, s n :=
        Finset.sum_le_sum fun a _ => hcsz a
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
      exact Nat.add_le_add_right hsum 1
  | _, .all φ => by
    obtain ⟨D, s, hs, ih⟩ := foFormula_zeroTop_to_AC0Mod2 φ
    refine ⟨D + 1, fun n => n * s n + 1, by fun_prop, fun n B M hB hM aux hdom env => ?_⟩
    choose cs hce hcd hcsz using fun a : Fin n => ih n B M hB hM aux hdom (Fin.snoc env a)
    let C := (Circuit.oneGate (σ := Boolean.Unbounded.extSignature) (.ac (.and n)) id).comp
      (Circuit.pi cs)
    refine ⟨C, fun ε => ?_, ?_, ?_⟩
    · simp only [C, Circuit.eval_comp, Circuit.eval_oneGate, Circuit.eval_pi,
        Boolean.Unbounded.extInterpretation_ac, Boolean.Unbounded.interpretation_and, hce]
      rw [Bool.eq_iff_iff]
      simp only [decide_eq_true_iff, FOFormula.realize_all, id_eq]
    · calc C.depth
          ≤ (Circuit.oneGate (σ := Boolean.Unbounded.extSignature) (.ac (.and n)) id).depth +
              (Circuit.pi cs).depth := Circuit.depth_comp_le _ _
        _ = 1 + (Circuit.pi cs).depth := by rw [Circuit.depth_oneGate]
        _ ≤ 1 + D := Nat.add_le_add_left (Circuit.depth_pi_le cs hcd) 1
        _ = D + 1 := Nat.add_comm 1 D
    · simp only [C, Circuit.size_comp, Circuit.size_pi, Circuit.size_oneGate]
      have hsum : ∑ a : Fin n, (cs a).size ≤ ∑ _ : Fin n, s n :=
        Finset.sum_le_sum fun a _ => hcsz a
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
      exact Nat.add_le_add_right hsum 1

/-- **Counterexample to Theorem 3.3 without order translation invariance**: over the
infinite integral domain `ZeroTopInt` (`ℤ` ordered with `0` as the top element), `zeroTopMod3Lang`
lies in `AC^0_{ZeroTopInt}` but NOT in `FO_{ZeroTopInt}[Arb] + SUM + PROD`. -/
theorem zeroTopMod3Lang_notMem_foArb_sum_prod :
    zeroTopMod3Lang ∉ FORingExt ZeroTopInt (Arb ZeroTopInt) foSumProdFlags := by
  classical
  intro hmem
  rw [mem_foringExt_iff] at hmem
  obtain ⟨L_a, _, _, _, φ, hφ⟩ := hmem
  obtain ⟨D, s, hs, hcomp⟩ := foFormula_zeroTop_to_AC0Mod2 φ
  have hMod3 : Language.ofSlices (Boolean.modGate 3) ∈ Boolean.AC0Mod 2 := by
    rw [Boolean.AC0Mod, Boolean.ConstDepth.mem_iff]
    refine ⟨D, s, hs, fun n => ?_⟩
    obtain ⟨idx, interp, _, hx⟩ := hφ n
    let aux : AuxInterp ZeroTopInt (Fin n) L_a :=
      fun {_} g args => interp g (fun j => idx (args j))
    let polys := formulaAtomPolys aux φ
    let B : ℕ := 2 + polys.sup (fun P => P.support.sup (fun α => Finset.univ.sup (fun j => α j)))
    let M : ℕ := 2 + polys.sup (fun P => ∑ α ∈ P.support, (P.coeff α).natAbs)
    have hB : 2 ≤ B := by omega
    have hM : 2 ≤ M := by omega
    have hdom : ∀ P ∈ polys,
        (∀ α ∈ P.support, ∀ j : Fin n, α j < B) ∧
        (∑ α ∈ P.support, (P.coeff α).natAbs) < M := by
      intro P hP
      constructor
      · intro α hα j
        have h1 : α j ≤ Finset.univ.sup (fun j' : Fin n => α j') :=
          Finset.le_sup (f := fun j' : Fin n => α j') (Finset.mem_univ j)
        have h2 : Finset.univ.sup (fun j' : Fin n => α j') ≤
            P.support.sup (fun α' => Finset.univ.sup (fun j' : Fin n => α' j')) :=
          Finset.le_sup (f := fun α' => Finset.univ.sup (fun j' : Fin n => α' j')) hα
        have h3 : P.support.sup (fun α' => Finset.univ.sup (fun j' : Fin n => α' j')) ≤
            polys.sup (fun P' =>
              P'.support.sup (fun α' => Finset.univ.sup (fun j' : Fin n => α' j'))) :=
          Finset.le_sup
            (f := fun P' => P'.support.sup (fun α' => Finset.univ.sup (fun j' : Fin n => α' j')))
            hP
        omega
      · have h1 : (∑ α ∈ P.support, (P.coeff α).natAbs) ≤
            polys.sup (fun P' => ∑ α ∈ P'.support, (P'.coeff α).natAbs) :=
          Finset.le_sup (f := fun P' => ∑ α ∈ P'.support, (P'.coeff α).natAbs) hP
        omega
    obtain ⟨C, heval, hd, hsz⟩ := hcomp n B M hB hM aux hdom Fin.elim0
    refine ⟨C, fun ε => ?_, hd, hsz⟩
    funext j
    have hj : j = 0 := Subsingleton.elim j 0
    subst hj
    rw [heval ε, single_apply, Language.slice_ofSlices, Boolean.modGate]
    have hmemIff := hx (domInput B M ε)
    have hcount : (List.ofFn (domInput B M ε)).countP (fun z => decide (z < (1 : ZeroTopInt))) =
        (Finset.univ.filter (fun i : Fin n => ε i = true)).card := by
      rw [List.countP_ofFn]
      simp only [Finset.card_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hiff := domInput_lt_one hB hM ε i
      by_cases hε : ε i = true
      · simp [hε, hiff.mpr hε]
      · have hnot : ¬ domInput B M ε i < (1 : ZeroTopInt) := fun h => hε (hiff.mp h)
        simp [hε, hnot]
    rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff, ← hmemIff]
    change ((List.ofFn (domInput B M ε)).countP (fun z => decide (z < (1 : ZeroTopInt)))) % 3 ≠ 0 ↔
      _
    rw [hcount]
  exact Boolean.Smolensky.modGate_notMem_AC0Mod (p := 3) (q := 2) (by decide) hMod3

/-- **Separation witness**: without translation invariance of `<` (or binary `<`-comparison terms),
`AC^0_R ≠ FO_R[Arb_R] + SUM_R + PROD_R` over the infinite integral domain `ZeroTopInt`. -/
theorem ac0_ne_foArb_sum_prod_zeroTop :
    ACRing ZeroTopInt 0 ≠ FORingExt ZeroTopInt (Arb ZeroTopInt) foSumProdFlags := by
  intro heq
  exact zeroTopMod3Lang_notMem_foArb_sum_prod (heq ▸ zeroTopMod3Lang_mem_ac0)

/-! ## Non-Degenerate Intended-Domain Witness: Lexicographically Ordered `ℂ` -/

section LexComplexWitness

/-- Complex numbers `ℝ[i] = AdjoinElemTwo ℝ (-1)` equipped with the lexicographic linear order,
which is translation-invariant (`IsOrderedAddMonoid`) yet NOT multiplicatively ordered (`i > 0`
while `i * i = -1 < 0`). -/
@[ext]
structure LexComplex : Type where
  /-- Underlying element of `AdjoinElemTwo ℝ (-1)`. -/
  toAdjoin : AdjoinElemTwo ℝ (-1)

namespace LexComplex

instance instZero : Zero LexComplex := ⟨⟨0⟩⟩
instance instOne : One LexComplex := ⟨⟨1⟩⟩
instance instAdd : Add LexComplex := ⟨fun a b => ⟨a.toAdjoin + b.toAdjoin⟩⟩
instance instNeg : Neg LexComplex := ⟨fun a => ⟨-a.toAdjoin⟩⟩
instance instMul : Mul LexComplex := ⟨fun a b => ⟨a.toAdjoin * b.toAdjoin⟩⟩
instance instSMulNat : SMul ℕ LexComplex := ⟨fun n a => ⟨n • a.toAdjoin⟩⟩
instance instSMulInt : SMul ℤ LexComplex := ⟨fun n a => ⟨n • a.toAdjoin⟩⟩

@[simp] theorem zero_toAdjoin : (0 : LexComplex).toAdjoin = 0 := by rfl
@[simp] theorem one_toAdjoin : (1 : LexComplex).toAdjoin = 1 := by rfl
@[simp] theorem add_toAdjoin (a b : LexComplex) : (a + b).toAdjoin = a.toAdjoin + b.toAdjoin := by
  rfl
@[simp] theorem neg_toAdjoin (a : LexComplex) : (-a).toAdjoin = -a.toAdjoin := by rfl
@[simp] theorem mul_toAdjoin (a b : LexComplex) : (a * b).toAdjoin = a.toAdjoin * b.toAdjoin := by
  rfl
theorem nsmul_toAdjoin (n : ℕ) (a : LexComplex) : (n • a).toAdjoin = n • a.toAdjoin := by
  rfl
theorem zsmul_toAdjoin (n : ℤ) (a : LexComplex) : (n • a).toAdjoin = n • a.toAdjoin := by
  rfl

instance instCommRing : CommRing LexComplex where
  add := (· + ·)
  add_assoc a b c := by ext <;> simp <;> ring
  zero := 0
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  nsmul := (· • ·)
  nsmul_zero a := by ext <;> simp [nsmul_toAdjoin]
  nsmul_succ n a := by ext <;> simp [nsmul_toAdjoin, add_mul, one_mul]
  neg := Neg.neg
  zsmul := (· • ·)
  zsmul_zero' a := by ext <;> simp [zsmul_toAdjoin]
  zsmul_succ' n a := by ext <;> simp [zsmul_toAdjoin, add_mul, one_mul]
  zsmul_neg' n a := by ext <;> simp [zsmul_toAdjoin, Int.negSucc_eq] <;> ring
  neg_add_cancel a := by ext <;> simp
  add_comm a b := by ext <;> simp <;> ring
  mul := (· * ·)
  left_distrib a b c := by ext <;> simp <;> ring
  right_distrib a b c := by ext <;> simp <;> ring
  zero_mul a := by ext <;> simp
  mul_zero a := by ext <;> simp
  mul_assoc a b c := by ext <;> simp <;> ring
  one := 1
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  mul_comm a b := by ext <;> simp <;> ring

/-- Map a complex number to its lexicographic `(re, im)` coordinate pair. -/
def toLexPair (z : LexComplex) : ℝ ×ₗ ℝ := toLex (z.toAdjoin.re, z.toAdjoin.im)

theorem toLexPair_injective : Function.Injective toLexPair := by
  intro a b h
  have h' : (a.toAdjoin.re, a.toAdjoin.im) = (b.toAdjoin.re, b.toAdjoin.im) := ofLex_inj.mpr h
  exact LexComplex.ext (AdjoinElemTwo.ext (Prod.mk.inj h').1 (Prod.mk.inj h').2)

noncomputable instance instLinearOrder : LinearOrder LexComplex :=
  LinearOrder.lift' toLexPair toLexPair_injective

theorem le_iff (a b : LexComplex) : a ≤ b ↔ toLexPair a ≤ toLexPair b := by rfl

theorem lt_iff (a b : LexComplex) : a < b ↔ toLexPair a < toLexPair b := by rfl

theorem lt_iff_coords (a b : LexComplex) :
    a < b ↔ a.toAdjoin.re < b.toAdjoin.re ∨
      (a.toAdjoin.re = b.toAdjoin.re ∧ a.toAdjoin.im < b.toAdjoin.im) := by
  rw [lt_iff]
  simp only [toLexPair, Prod.Lex.lt_iff, ofLex_toLex]

instance instIsOrderedAddMonoid : IsOrderedAddMonoid LexComplex where
  add_le_add_left a b hab c := by
    rw [le_iff] at hab ⊢
    simp only [toLexPair, add_toAdjoin, AdjoinElemTwo.add_re, AdjoinElemTwo.add_im,
      Prod.Lex.le_iff, ofLex_toLex] at hab ⊢
    rcases hab with hlt | ⟨heq, hle⟩
    · left; linarith
    · right; exact ⟨by rw [heq], by linarith⟩

instance instNoZeroDivisors : NoZeroDivisors LexComplex where
  eq_zero_or_eq_zero_of_mul_eq_zero {a b} hab := by
    have hre : a.toAdjoin.re * b.toAdjoin.re + (-1) * (a.toAdjoin.im * b.toAdjoin.im) = 0 := by
      simpa using congrArg (fun z => z.toAdjoin.re) hab
    have him : a.toAdjoin.re * b.toAdjoin.im + a.toAdjoin.im * b.toAdjoin.re = 0 := by
      simpa using congrArg (fun z => z.toAdjoin.im) hab
    have hnorm : (a.toAdjoin.re ^ 2 + a.toAdjoin.im ^ 2) *
        (b.toAdjoin.re ^ 2 + b.toAdjoin.im ^ 2) = 0 := by
      calc (a.toAdjoin.re ^ 2 + a.toAdjoin.im ^ 2) * (b.toAdjoin.re ^ 2 + b.toAdjoin.im ^ 2)
          = (a.toAdjoin.re * b.toAdjoin.re + (-1) * (a.toAdjoin.im * b.toAdjoin.im)) ^ 2 +
            (a.toAdjoin.re * b.toAdjoin.im + a.toAdjoin.im * b.toAdjoin.re) ^ 2 := by ring
        _ = 0 ^ 2 + 0 ^ 2 := by rw [hre, him]
        _ = 0 := by ring
    rcases mul_eq_zero.mp hnorm with ha | hb
    · left
      exact LexComplex.ext (AdjoinElemTwo.ext
        (by simp only [zero_toAdjoin, AdjoinElemTwo.zero_re]; nlinarith)
        (by simp only [zero_toAdjoin, AdjoinElemTwo.zero_im]; nlinarith))
    · right
      exact LexComplex.ext (AdjoinElemTwo.ext
        (by simp only [zero_toAdjoin, AdjoinElemTwo.zero_re]; nlinarith)
        (by simp only [zero_toAdjoin, AdjoinElemTwo.zero_im]; nlinarith))

instance instIsDomain : IsDomain LexComplex :=
  have : Nontrivial LexComplex := ⟨⟨0, 1, fun h => by
    have hre : (0 : ℝ) = 1 := by simpa using congrArg (fun z => z.toAdjoin.re) h
    norm_num at hre⟩⟩
  NoZeroDivisors.to_isDomain _

instance instInfinite : Infinite LexComplex :=
  Infinite.of_injective (fun n : ℕ => (⟨⟨(n : ℝ), 0⟩⟩ : LexComplex)) fun _ _ h =>
    Nat.cast_injective (congrArg (fun z => z.toAdjoin.re) h)

/-- Imaginary unit `i = ⟨⟨0, 1⟩⟩` in `LexComplex`. -/
def imagUnit : LexComplex := ⟨⟨0, 1⟩⟩

/-- Witness that `LexComplex` is not multiplicatively ordered (`0 < i` yet `i * i < 0`). -/
theorem imag_pos_and_sq_neg :
    (0 : LexComplex) < imagUnit ∧ imagUnit * imagUnit < 0 := by
  constructor
  · rw [lt_iff]
    simp only [toLexPair, zero_toAdjoin, imagUnit, AdjoinElemTwo.zero_re, AdjoinElemTwo.zero_im,
      Prod.Lex.lt_iff]
    exact Or.inr ⟨rfl, by norm_num⟩
  · rw [lt_iff]
    simp only [toLexPair, mul_toAdjoin, zero_toAdjoin, imagUnit, AdjoinElemTwo.mul_re,
      AdjoinElemTwo.mul_im, AdjoinElemTwo.zero_re, AdjoinElemTwo.zero_im, Prod.Lex.lt_iff]
    left
    norm_num

end LexComplex

/-- Non-degenerate intended-domain joint witness for Theorem 3.3 (`ac0_eq_foArb_sum_prod`) on
lexicographically ordered `ℂ`. -/
theorem ac0_eq_foArb_sum_prod_lexComplex :
    ACRing LexComplex 0 = FORingExt LexComplex (Arb LexComplex) foSumProdFlags :=
  ac0_eq_foArb_sum_prod LexComplex

end LexComplexWitness

end Papers.arxiv_2302_13764
