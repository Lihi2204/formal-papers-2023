module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeyong Li, "Symmetric Exponential Time
   Requires Near-Maximum Circuit Size: Simplified, Truly Uniform", arXiv:2310.17762,
   https://arxiv.org/abs/2310.17762. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2310_17762/README.md.
-/

public import Papers.arxiv_2310_17762.HistreePolyTime
import CslibFrontier.Computability.Complexity.Classes.Oracle.Closure
import CslibFrontier.Computability.Complexity.Classes.Oracle.Function
import CslibFrontier.Computability.Complexity.Classes.Oracle.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Foundations.Data.Nat.Bits.Halving
import CslibFrontier.Tactic.EncLen
import Mathlib.Tactic.Linarith

/-!
# Single-Valued `FΣ_2P` and `FS_2P` Algorithms for `n → 2n` Range Avoidance

Formalizes the polynomial-time `A`-oracle selector `selectDescOracle` and proves the
single-valued `FΣ_2P` (Section 4.1) and `FS_2P` (Section 4.2, `Theorem thm:n_2n_fsp`)
algorithms for `n → 2n` Range Avoidance from Zeyong Li, *Symmetric Exponential Time
Requires Near-Maximum Circuit Size: Simplified, Truly Uniform* (`arXiv:2310.17762`), both
unrelativized and relative to any oracle `A`.

## Main definitions

* `selectDescentStepOracle`, `selectInitStateOracle`, `selectDescOracle`: `A`-oracle
  polynomial-time selector on `OracleCircuitInst` and `allStringsLeaf`.
* `avoid2nWitnessPoly`: witness length polynomial `2 * m ^ 2 + 7 * m + 2`.
* `avoid2nFSigma2PVerifier`, `avoid2nFS2PVerifier`: canonical verifiers for `n → 2n` Avoid.

## Main results

* `computableInPolyTimeWithOracle_selectDescOracle`: `Lemma lem:selector` runtime bound.
* `singleValuedFSigma2POracle_avoid2n`, `singleValuedFSigma2P_avoid2n`: Section 4.1
  Theorem (`n → 2n` Avoid in single-valued `FΣ_2P^A` and `FΣ_2P`).
* `singleValuedFS2POracle_avoid2n`, `singleValuedFS2P_avoid2n`: Section 4.2
  `Theorem thm:n_2n_fsp` (`n → 2n` Avoid in single-valued `FS_2P^A` and `FS_2P`).
-/

public section

namespace Papers.arxiv_2310_17762

open Cslib Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity
open Turing.MultiTapeTM

/-! ### Polynomial-Time Oracle Selector (`Lemma lem:selector`) -/

/-- Oracle selector step using `evalDescOracle` and `allStringsLeaf`. -/
noncomputable def selectDescentStepOracle (A : Language Bool) (c : OracleCircuitInst) (k : ℕ)
    (bs₁ bs₂ : List Bool) (st : Option Bool ⊕ (ℕ × ℕ)) : Option Bool ⊕ (ℕ × ℕ) :=
  match st with
  | .inl res => .inl res
  | .inr u =>
    if u.1 == k then
      .inl (some (evalDescOracle A c k bs₁ u == some (allStringsLeaf c.1.1 u.2)))
    else
      let uL := leftChild u
      let uR := rightChild u
      if evalDescOracle A c k bs₁ uL != evalDescOracle A c k bs₂ uL then .inr uL
      else if evalDescOracle A c k bs₁ uR != evalDescOracle A c k bs₂ uR then .inr uR
      else
        let v₁ := (evalDescOracle A c k bs₁ u).getD []
        let v₂ := (evalDescOracle A c k bs₂ u).getD []
        .inl (some (wordLt v₁ v₂))

/-- Oracle initial state for `selectDescOracle`. -/
noncomputable def selectInitStateOracle (A : Language Bool) (c : OracleCircuitInst) (k : ℕ)
    (bs₁ bs₂ : List Bool) : Option Bool ⊕ (ℕ × ℕ) :=
  let n := c.1.1
  let u₁ := descTermVertex k bs₁
  let u₂ := descTermVertex k bs₂
  if postOrderLt u₁ u₂ then
    if evalDescOracle A c k bs₁ (leftChild u₁) != evalDescOracle A c k bs₂ (leftChild u₁) then
      .inr (leftChild u₁)
    else if evalDescOracle A c k bs₁ (rightChild u₁) != evalDescOracle A c k bs₂ (rightChild u₁)
        then .inr (rightChild u₁)
    else .inl (some false)
  else if postOrderLt u₂ u₁ then
    if evalDescOracle A c k bs₁ (leftChild u₂) != evalDescOracle A c k bs₂ (leftChild u₂) then
      .inr (leftChild u₂)
    else if evalDescOracle A c k bs₁ (rightChild u₂) != evalDescOracle A c k bs₂ (rightChild u₂)
        then .inr (rightChild u₂)
    else .inl (some true)
  else
    match (List.range k).find? fun t =>
        isRightTurn u₁.1 u₁.2 t && (descSlot n k bs₁ t != descSlot n k bs₂ t) with
    | some t => .inr (leftChild (ancestorAt u₁ t))
    | none =>
      if descLeftChild n k bs₁ != descLeftChild n k bs₂ then .inr (leftChild u₁)
      else .inr (rightChild u₁)

/-- Bounded-width oracle version of `selectDescBits`. -/
noncomputable def selectDescOracle (A : Language Bool) (c : OracleCircuitInst) (k : ℕ)
    (bs₁ bs₂ : List Bool) : List Bool :=
  let n := c.1.1
  if !isValidDescBits n k bs₁ then bs₂
  else if !isValidDescBits n k bs₂ then bs₁
  else if bs₁ == bs₂ then bs₁
  else
    let st₀ := selectInitStateOracle A c k bs₁ bs₂
    let stFinal := (selectDescentStepOracle A c k bs₁ bs₂)^[k + 1] st₀
    match stFinal with
    | .inl (some true) => bs₁
    | _ => bs₂

/-- On length-doubling oracle circuits, `selectDescOracle` agrees with `selectDescBits`. -/
theorem selectDescOracle_eq_selectDescBits (A : Language Bool) (c : OracleCircuitInst)
    (h2n : c.1.2 = 2 * c.1.1) (k : ℕ) (bs₁ bs₂ : List Bool) :
    selectDescOracle A c k bs₁ bs₂ =
      selectDescBits c.1.1 k (evalOracleInst A c) (allStringsLeaf c.1.1) bs₁ bs₂ := by
  unfold selectDescOracle
  rw [selectDescBits_eq]
  dsimp only
  cases hv₁ : isValidDescBits c.1.1 k bs₁ with
  | false => rfl
  | true =>
    cases hv₂ : isValidDescBits c.1.1 k bs₂ with
    | false => rfl
    | true =>
      by_cases heq : bs₁ = bs₂
      · simp [heq]
      · have hbeq : (bs₁ == bs₂) = false := beq_false_of_ne heq
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hbeq]
        obtain ⟨hu₁V, hu₁Lt⟩ := isTreeVertex_descTermVertex hv₁
        obtain ⟨hu₂V, hu₂Lt⟩ := isTreeVertex_descTermVertex hv₂
        have hinitEq : selectInitStateOracle A c k bs₁ bs₂ =
            selectInitState c.1.1 k (evalOracleInst A c) bs₁ bs₂ := by
          unfold selectInitStateOracle
          rw [selectInitState_eq]
          dsimp only
          have hL1V := isTreeVertex_leftChild hu₁V hu₁Lt
          have hR1V := isTreeVertex_rightChild hu₁V hu₁Lt
          have hL2V := isTreeVertex_leftChild hu₂V hu₂Lt
          have hR2V := isTreeVertex_rightChild hu₂V hu₂Lt
          rw [evalDescOracle_eq_evalDesc A c h2n k bs₁ hL1V,
            evalDescOracle_eq_evalDesc A c h2n k bs₂ hL1V,
            evalDescOracle_eq_evalDesc A c h2n k bs₁ hR1V,
            evalDescOracle_eq_evalDesc A c h2n k bs₂ hR1V,
            evalDescOracle_eq_evalDesc A c h2n k bs₁ hL2V,
            evalDescOracle_eq_evalDesc A c h2n k bs₂ hL2V,
            evalDescOracle_eq_evalDesc A c h2n k bs₁ hR2V,
            evalDescOracle_eq_evalDesc A c h2n k bs₂ hR2V]
          rfl
        have hinitValid : ∀ u, selectInitState c.1.1 k (evalOracleInst A c) bs₁ bs₂ = .inr u →
            IsTreeVertex k u := by
          intro u hu
          rw [selectInitState_eq] at hu
          dsimp only at hu
          cases h12 : postOrderLt (descTermVertex k bs₁) (descTermVertex k bs₂) with
          | true =>
            simp only [h12, ↓reduceIte] at hu
            cases hL1 : (evalDesc c.1.1 k (evalOracleInst A c) bs₁
                (leftChild (descTermVertex k bs₁)) !=
                evalDesc c.1.1 k (evalOracleInst A c) bs₂
                  (leftChild (descTermVertex k bs₁))) with
            | true =>
              simp only [hL1, ↓reduceIte, Sum.inr.injEq] at hu
              exact hu ▸ isTreeVertex_leftChild hu₁V hu₁Lt
            | false =>
              simp only [hL1, Bool.false_eq_true, ↓reduceIte] at hu
              cases hR1 : (evalDesc c.1.1 k (evalOracleInst A c) bs₁
                  (rightChild (descTermVertex k bs₁)) !=
                  evalDesc c.1.1 k (evalOracleInst A c) bs₂
                    (rightChild (descTermVertex k bs₁))) with
              | true =>
                simp only [hR1, ↓reduceIte, Sum.inr.injEq] at hu
                exact hu ▸ isTreeVertex_rightChild hu₁V hu₁Lt
              | false =>
                simp only [hR1, Bool.false_eq_true, ↓reduceIte] at hu
                exact nomatch hu
          | false =>
            simp only [h12, Bool.false_eq_true, ↓reduceIte] at hu
            cases h21 : postOrderLt (descTermVertex k bs₂) (descTermVertex k bs₁) with
            | true =>
              simp only [h21, ↓reduceIte] at hu
              cases hL2 : (evalDesc c.1.1 k (evalOracleInst A c) bs₁
                  (leftChild (descTermVertex k bs₂)) !=
                  evalDesc c.1.1 k (evalOracleInst A c) bs₂
                    (leftChild (descTermVertex k bs₂))) with
              | true =>
                simp only [hL2, ↓reduceIte, Sum.inr.injEq] at hu
                exact hu ▸ isTreeVertex_leftChild hu₂V hu₂Lt
              | false =>
                simp only [hL2, Bool.false_eq_true, ↓reduceIte] at hu
                cases hR2 : (evalDesc c.1.1 k (evalOracleInst A c) bs₁
                    (rightChild (descTermVertex k bs₂)) !=
                    evalDesc c.1.1 k (evalOracleInst A c) bs₂
                      (rightChild (descTermVertex k bs₂))) with
                | true =>
                  simp only [hR2, ↓reduceIte, Sum.inr.injEq] at hu
                  exact hu ▸ isTreeVertex_rightChild hu₂V hu₂Lt
                | false =>
                  simp only [hR2, Bool.false_eq_true, ↓reduceIte] at hu
                  exact nomatch hu
            | false =>
              simp only [h21, Bool.false_eq_true, ↓reduceIte] at hu
              cases hfind : (List.range k).find? (fun t =>
                  isRightTurn (descTermVertex k bs₁).1 (descTermVertex k bs₁).2 t &&
                    (descSlot c.1.1 k bs₁ t != descSlot c.1.1 k bs₂ t)) with
              | some t =>
                simp only [hfind, Sum.inr.injEq] at hu
                rw [← hu]
                have hrt : isRightTurn (descTermVertex k bs₁).1 (descTermVertex k bs₁).2 t = true :=
                  (by simpa using List.find?_some hfind :
                    isRightTurn (descTermVertex k bs₁).1 (descTermVertex k bs₁).2 t = true ∧ _).1
                rw [isRightTurn_eq_true_iff] at hrt
                refine ⟨by simp; omega, ?_⟩
                simp only [leftChild_fst, leftChild_snd, ancestorAt_fst, ancestorAt_snd, pow_succ']
                have : (descTermVertex k bs₁).2 / 2 ^ ((descTermVertex k bs₁).1 - t) < 2 ^ t := by
                  have hpow : 2 ^ (descTermVertex k bs₁).1 =
                      2 ^ t * 2 ^ ((descTermVertex k bs₁).1 - t) := by
                    rw [← pow_add]; congr 1; omega
                  have hlt2 := hu₁V.2
                  rw [hpow, Nat.mul_comm] at hlt2
                  exact Nat.div_lt_of_lt_mul hlt2
                omega
              | none =>
                simp only [hfind] at hu
                cases hL : (descLeftChild c.1.1 k bs₁ != descLeftChild c.1.1 k bs₂) with
                | true =>
                  simp only [hL, ↓reduceIte, Sum.inr.injEq] at hu
                  exact hu ▸ isTreeVertex_leftChild hu₁V hu₁Lt
                | false =>
                  simp only [hL, Bool.false_eq_true, ↓reduceIte, Sum.inr.injEq] at hu
                  exact hu ▸ isTreeVertex_rightChild hu₁V hu₁Lt
        have hstepEq : ∀ m st,
            (∀ u, st = .inr u → IsTreeVertex k u) →
            (selectDescentStepOracle A c k bs₁ bs₂)^[m] st =
              (selectDescentStep c.1.1 k (evalOracleInst A c) (allStringsLeaf c.1.1) bs₁ bs₂)^[m]
                st := by
          intro m
          induction m with
          | zero => intro _ _; rfl
          | succ m ih =>
            intro st hst
            rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
            cases st with
            | inl res => exact ih (.inl res) (fun _ h => nomatch h)
            | inr u =>
              have hu := hst u rfl
              have h1 : selectDescentStepOracle A c k bs₁ bs₂ (.inr u) =
                  selectDescentStep c.1.1 k (evalOracleInst A c) (allStringsLeaf c.1.1) bs₁ bs₂
                    (.inr u) := by
                unfold selectDescentStepOracle
                rw [selectDescentStep_eq]
                dsimp only
                rw [evalDescOracle_eq_evalDesc A c h2n k bs₁ hu,
                  evalDescOracle_eq_evalDesc A c h2n k bs₂ hu]
                by_cases hleaf : u.1 = k
                · simp [hleaf]
                · have hne : (u.1 == k) = false := beq_false_of_ne hleaf
                  have hi : u.1 < k := lt_of_le_of_ne hu.1 hleaf
                  simp only [hne, Bool.false_eq_true, ↓reduceIte]
                  rw [evalDescOracle_eq_evalDesc A c h2n k bs₁ (isTreeVertex_leftChild hu hi),
                    evalDescOracle_eq_evalDesc A c h2n k bs₂ (isTreeVertex_leftChild hu hi),
                    evalDescOracle_eq_evalDesc A c h2n k bs₁ (isTreeVertex_rightChild hu hi),
                    evalDescOracle_eq_evalDesc A c h2n k bs₂ (isTreeVertex_rightChild hu hi)]
              rw [h1]
              apply ih
              intro u' hu'
              rw [selectDescentStep_eq] at hu'
              dsimp only at hu'
              cases hleaf : (u.1 == k) with
              | true =>
                simp only [hleaf, ↓reduceIte] at hu'
                exact nomatch hu'
              | false =>
                have hi : u.1 < k := lt_of_le_of_ne hu.1 (by simpa using hleaf)
                simp only [hleaf, Bool.false_eq_true, ↓reduceIte] at hu'
                cases hL : (evalDesc c.1.1 k (evalOracleInst A c) bs₁ (leftChild u) !=
                    evalDesc c.1.1 k (evalOracleInst A c) bs₂ (leftChild u)) with
                | true =>
                  simp only [hL, ↓reduceIte, Sum.inr.injEq] at hu'
                  exact hu' ▸ isTreeVertex_leftChild hu hi
                | false =>
                  simp only [hL, Bool.false_eq_true, ↓reduceIte] at hu'
                  cases hR : (evalDesc c.1.1 k (evalOracleInst A c) bs₁ (rightChild u) !=
                      evalDesc c.1.1 k (evalOracleInst A c) bs₂ (rightChild u)) with
                  | true =>
                    simp only [hR, ↓reduceIte, Sum.inr.injEq] at hu'
                    exact hu' ▸ isTreeVertex_rightChild hu hi
                  | false =>
                    simp only [hR, Bool.false_eq_true, ↓reduceIte] at hu'
                    exact nomatch hu'
        rw [hinitEq, hstepEq (k + 1) _ hinitValid]
        rfl

private theorem computableInPolyTimeWithOracle_selectInitStateOracle (A : Language Bool) :
    ComputableInPolyTimeWithOracle A
      (fun p : (OracleCircuitInst × ℕ) × (List Bool × List Bool) =>
        selectInitStateOracle A p.1.1 p.1.2 p.2.1 p.2.2)
      (encPair (encPair encOracleCircuitInst encUnary) (encPair encBits encBits))
      (encSum (encOption encBool) (encPair encUnary encNat)) := by
  let encP := encPair (encPair encOracleCircuitInst encUnary) (encPair encBits encBits)
  let encSt := encSum (encOption encBool) (encPair encUnary encNat)
  have hc : ComputableInPolyTime
      (fun p : (OracleCircuitInst × ℕ) × (List Bool × List Bool) => p.1.1)
      encP encOracleCircuitInst := (ComputableInPolyTime.fst _ _).fst'
  have hk : ComputableInPolyTime
      (fun p : (OracleCircuitInst × ℕ) × (List Bool × List Bool) => p.1.2)
      encP encUnary := (ComputableInPolyTime.fst _ _).snd'
  have hn : ComputableInPolyTime
      (fun p : (OracleCircuitInst × ℕ) × (List Bool × List Bool) => p.1.1.1.1)
      encP encUnary := (computableInPolyTime_oracleCircuitInst_parts.comp hc).fst'.fst'
  have hbs1 : ComputableInPolyTime
      (fun p : (OracleCircuitInst × ℕ) × (List Bool × List Bool) => p.2.1)
      encP encBits := (ComputableInPolyTime.snd _ _).fst'
  have hbs2 : ComputableInPolyTime
      (fun p : (OracleCircuitInst × ℕ) × (List Bool × List Bool) => p.2.2)
      encP encBits := (ComputableInPolyTime.snd _ _).snd'
  have hu1 := computableInPolyTime_descTermVertex.comp (hk.prod hbs1)
  have hu2 := computableInPolyTime_descTermVertex.comp (hk.prod hbs2)
  have mkL : ∀ {f : ((OracleCircuitInst × ℕ) × (List Bool × List Bool)) → ℕ × ℕ},
      ComputableInPolyTime f encP (encPair encUnary encNat) →
      ComputableInPolyTime (fun p => leftChild (f p)) encP (encPair encUnary encNat) :=
    fun hf => (ComputableInPolyTime.unary_add' hf.fst' (ComputableInPolyTime.const 1)).prod
      (ComputableInPolyTime.binary_mul.comp ((ComputableInPolyTime.const 2).prod hf.snd'))
  have mkR : ∀ {f : ((OracleCircuitInst × ℕ) × (List Bool × List Bool)) → ℕ × ℕ},
      ComputableInPolyTime f encP (encPair encUnary encNat) →
      ComputableInPolyTime (fun p => rightChild (f p)) encP (encPair encUnary encNat) :=
    fun hf => (ComputableInPolyTime.unary_add' hf.fst' (ComputableInPolyTime.const 1)).prod
      (ComputableInPolyTime.binary_add'
        (ComputableInPolyTime.binary_mul.comp ((ComputableInPolyTime.const 2).prod hf.snd'))
        (ComputableInPolyTime.const 1))
  have h1L1 := (computableInPolyTimeWithOracle_evalDescOracle A).preprocess
    ((hc.prod hk).prod (hbs1.prod (mkL hu1)))
  have h2L1 := (computableInPolyTimeWithOracle_evalDescOracle A).preprocess
    ((hc.prod hk).prod (hbs2.prod (mkL hu1)))
  have h1R1 := (computableInPolyTimeWithOracle_evalDescOracle A).preprocess
    ((hc.prod hk).prod (hbs1.prod (mkR hu1)))
  have h2R1 := (computableInPolyTimeWithOracle_evalDescOracle A).preprocess
    ((hc.prod hk).prod (hbs2.prod (mkR hu1)))
  have h1L2 := (computableInPolyTimeWithOracle_evalDescOracle A).preprocess
    ((hc.prod hk).prod (hbs1.prod (mkL hu2)))
  have h2L2 := (computableInPolyTimeWithOracle_evalDescOracle A).preprocess
    ((hc.prod hk).prod (hbs2.prod (mkL hu2)))
  have h1R2 := (computableInPolyTimeWithOracle_evalDescOracle A).preprocess
    ((hc.prod hk).prod (hbs1.prod (mkR hu2)))
  have h2R2 := (computableInPolyTimeWithOracle_evalDescOracle A).preprocess
    ((hc.prod hk).prod (hbs2.prod (mkR hu2)))
  have hobs := ((h1L1.prod h2L1).prod (h1R1.prod h2R1)).prod
    ((h1L2.prod h2L2).prod (h1R2.prod h2R2))
  let encO := encPair (encPair (encPair (encOption encBits) (encOption encBits))
    (encPair (encOption encBits) (encOption encBits)))
    (encPair (encPair (encOption encBits) (encOption encBits))
      (encPair (encOption encBits) (encOption encBits)))
  let postFn : ((OracleCircuitInst × ℕ) × (List Bool × List Bool)) →
      (((Option (List Bool) × Option (List Bool)) × (Option (List Bool) × Option (List Bool))) ×
       ((Option (List Bool) × Option (List Bool)) × (Option (List Bool) × Option (List Bool)))) →
      Option Bool ⊕ (ℕ × ℕ) := fun p o =>
    let n := p.1.1.1.1
    let k := p.1.2
    let bs₁ := p.2.1
    let bs₂ := p.2.2
    let u₁ := descTermVertex k bs₁
    let u₂ := descTermVertex k bs₂
    if postOrderLt u₁ u₂ then
      if o.1.1.1 != o.1.1.2 then .inr (leftChild u₁)
      else if o.1.2.1 != o.1.2.2 then .inr (rightChild u₁)
      else .inl (some false)
    else if postOrderLt u₂ u₁ then
      if o.2.1.1 != o.2.1.2 then .inr (leftChild u₂)
      else if o.2.2.1 != o.2.2.2 then .inr (rightChild u₂)
      else .inl (some true)
    else
      match (List.range k).find? fun t =>
          isRightTurn u₁.1 u₁.2 t && (descSlot n k bs₁ t != descSlot n k bs₂ t) with
      | some t => .inr (leftChild (ancestorAt u₁ t))
      | none =>
        if descLeftChild n k bs₁ != descLeftChild n k bs₂ then .inr (leftChild u₁)
        else .inr (rightChild u₁)
  have hpost : ComputableInPolyTime (fun q => postFn q.1 q.2) (encPair encP encO) encSt := by
    let encQ := encPair encP encO
    have hp := ComputableInPolyTime.fst encP encO
    have ho := ComputableInPolyTime.snd encP encO
    have hn' := hn.comp hp
    have hk' := hk.comp hp
    have hbs1' := hbs1.comp hp
    have hbs2' := hbs2.comp hp
    have hu1' := hu1.comp hp
    have hu2' := hu2.comp hp
    have hinr := ComputableInPolyTime.sumInr (encOption encBool) (encPair encUnary encNat)
    have hL1 := hinr.comp ((mkL hu1).comp hp)
    have hR1 := hinr.comp ((mkR hu1).comp hp)
    have hL2 := hinr.comp ((mkL hu2).comp hp)
    have hR2 := hinr.comp ((mkR hu2).comp hp)
    have hb1 := ComputableInPolyTime.ite'
      (ComputableInPolyTime.bne ho.fst'.fst'.fst' ho.fst'.fst'.snd') hL1
      (ComputableInPolyTime.ite'
        (ComputableInPolyTime.bne ho.fst'.snd'.fst' ho.fst'.snd'.snd') hR1
        (ComputableInPolyTime.const (Sum.inl (some false))))
    have hb2 := ComputableInPolyTime.ite'
      (ComputableInPolyTime.bne ho.snd'.fst'.fst' ho.snd'.fst'.snd') hL2
      (ComputableInPolyTime.ite'
        (ComputableInPolyTime.bne ho.snd'.snd'.fst' ho.snd'.snd'.snd') hR2
        (ComputableInPolyTime.const (Sum.inl (some true))))
    have hfind : ComputableInPolyTime
        (fun q => (List.range q.1.1.2).find? fun t =>
          isRightTurn (descTermVertex q.1.1.2 q.1.2.1).1 (descTermVertex q.1.1.2 q.1.2.1).2 t &&
            (descSlot q.1.1.1.1.1 q.1.1.2 q.1.2.1 t !=
              descSlot q.1.1.1.1.1 q.1.1.2 q.1.2.2 t))
        encQ (encOption encUnary) := by
      have htest : ComputableInPolyTime
          (fun qt : (((OracleCircuitInst × ℕ) × (List Bool × List Bool)) × _) × ℕ =>
            isRightTurn (descTermVertex qt.1.1.1.2 qt.1.1.2.1).1
              (descTermVertex qt.1.1.1.2 qt.1.1.2.1).2 qt.2 &&
              (descSlot qt.1.1.1.1.1.1 qt.1.1.1.2 qt.1.1.2.1 qt.2 !=
                descSlot qt.1.1.1.1.1.1 qt.1.1.1.2 qt.1.1.2.2 qt.2))
          (encPair encQ encUnary) encBool := by
        have hq := ComputableInPolyTime.fst encQ encUnary
        have ht := ComputableInPolyTime.snd encQ encUnary
        have hrt := computableInPolyTime_isRightTurn.comp ((hu1'.comp hq).prod ht)
        have hs1 := computableInPolyTime_descSlot.comp
          ((((hn'.comp hq).prod (hk'.comp hq)).prod (hbs1'.comp hq)).prod ht)
        have hs2 := computableInPolyTime_descSlot.comp
          ((((hn'.comp hq).prod (hk'.comp hq)).prod (hbs2'.comp hq)).prod ht)
        exact ComputableInPolyTime.bool_and' hrt (ComputableInPolyTime.bne hs1 hs2)
      exact ComputableInPolyTime.findWithInput (computableInPolyTime_listRange.comp hk') htest
    let someFn : (((OracleCircuitInst × ℕ) × (List Bool × List Bool)) ×
        (((Option (List Bool) × Option (List Bool)) ×
            (Option (List Bool) × Option (List Bool))) ×
         ((Option (List Bool) × Option (List Bool)) ×
            (Option (List Bool) × Option (List Bool))))) → ℕ →
        Option Bool ⊕ (ℕ × ℕ) :=
      fun q t => Sum.inr (leftChild (ancestorAt (descTermVertex q.1.1.2 q.1.2.1) t))
    have hsomeBranch : ComputableInPolyTime (fun qt => someFn qt.1 qt.2)
        (encPair encQ encUnary) encSt := by
      have hq := ComputableInPolyTime.fst encQ encUnary
      have ht := ComputableInPolyTime.snd encQ encUnary
      have hu1q := hu1'.comp hq
      have hanc2 : ComputableInPolyTime
          (fun qt => (descTermVertex qt.1.1.1.2 qt.1.1.2.1).2 /
            2 ^ ((descTermVertex qt.1.1.1.2 qt.1.1.2.1).1 - qt.2))
          (encPair encQ encUnary) encNat := by
        have hsh := ComputableInPolyTime.binary_shiftRight' hu1q.snd'
          (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.unary_sub' hu1q.fst' ht))
        refine hsh.of_enc_eq fun qt => ?_
        congr 1
        exact (Nat.shiftRight_eq_div_pow _ _).symm
      have hvertex := (ComputableInPolyTime.unary_add' ht (ComputableInPolyTime.const 1)).prod
        (ComputableInPolyTime.binary_mul.comp ((ComputableInPolyTime.const 2).prod hanc2))
      exact hinr.comp hvertex
    have hnoneBranch := ComputableInPolyTime.ite'
      (ComputableInPolyTime.bne
        (computableInPolyTime_descLeftChild.comp ((hn'.prod hk').prod hbs1'))
        (computableInPolyTime_descLeftChild.comp ((hn'.prod hk').prod hbs2')))
      hL1 hR1
    have hb3 := ComputableInPolyTime.optionElimWithInput (body := someFn) hfind hnoneBranch
      hsomeBranch
    have hlt12 := computableInPolyTime_postOrderLt.comp (hu1'.prod hu2')
    have hlt21 := computableInPolyTime_postOrderLt.comp (hu2'.prod hu1')
    have hall := ComputableInPolyTime.ite' hlt12 hb1 (ComputableInPolyTime.ite' hlt21 hb2 hb3)
    refine hall.of_enc_eq fun q => ?_
    congr 1
    dsimp only [postFn, someFn, Function.comp_apply]
    split_ifs <;> first | rfl | (cases List.find? _ _ <;> rfl)
  exact hobs.map_with (g := postFn) hpost

private theorem encNat_length_two_mul_add_le (j c : ℕ) (hc : c ≤ 1) :
    (encNat (2 * j + c)).length ≤ (encNat j).length + 1 := by
  by_cases h0 : 2 * j + c = 0
  · simp [encNat_apply, h0]
  · rw [encNat_apply, encNat_apply, Nat.bits_of_pos (Nat.pos_of_ne_zero h0)]
    have hdiv : (2 * j + c) / 2 = j := by omega
    simp [hdiv]

/-- `selectDescOracle A` is computable in polynomial time with oracle `A`. -/
theorem computableInPolyTimeWithOracle_selectDescOracle (A : Language Bool) :
    ComputableInPolyTimeWithOracle A
      (fun p : (OracleCircuitInst × ℕ) × (List Bool × List Bool) =>
        selectDescOracle A p.1.1 p.1.2 p.2.1 p.2.2)
      (encPair (encPair encOracleCircuitInst encUnary) (encPair encBits encBits)) encBits := by
  let encP := encPair (encPair encOracleCircuitInst encUnary) (encPair encBits encBits)
  let encSt := encSum (encOption encBool) (encPair encUnary encNat)
  have hc : ComputableInPolyTime
      (fun p : (OracleCircuitInst × ℕ) × (List Bool × List Bool) => p.1.1)
      encP encOracleCircuitInst := (ComputableInPolyTime.fst _ _).fst'
  have hk : ComputableInPolyTime
      (fun p : (OracleCircuitInst × ℕ) × (List Bool × List Bool) => p.1.2)
      encP encUnary := (ComputableInPolyTime.fst _ _).snd'
  have hn : ComputableInPolyTime
      (fun p : (OracleCircuitInst × ℕ) × (List Bool × List Bool) => p.1.1.1.1)
      encP encUnary := (computableInPolyTime_oracleCircuitInst_parts.comp hc).fst'.fst'
  have hbs1 : ComputableInPolyTime
      (fun p : (OracleCircuitInst × ℕ) × (List Bool × List Bool) => p.2.1)
      encP encBits := (ComputableInPolyTime.snd _ _).fst'
  have hbs2 : ComputableInPolyTime
      (fun p : (OracleCircuitInst × ℕ) × (List Bool × List Bool) => p.2.2)
      encP encBits := (ComputableInPolyTime.snd _ _).snd'
  let encPS := encPair encP encSt
  have hcount : ComputableInPolyTime
      (fun ps : ((OracleCircuitInst × ℕ) × (List Bool × List Bool)) ×
          (Option Bool ⊕ (ℕ × ℕ)) => ps.1.1.2 + 1) encPS encUnary :=
    ComputableInPolyTime.unary_add' (hk.comp (ComputableInPolyTime.fst encP encSt))
      (ComputableInPolyTime.const 1)
  have hinit : ComputableInPolyTime
      (fun ps : ((OracleCircuitInst × ℕ) × (List Bool × List Bool)) ×
          (Option Bool ⊕ (ℕ × ℕ)) => ps.2) encPS encSt :=
    ComputableInPolyTime.snd encP encSt
  let encLoop := encPair encPS encSt
  have hP := (ComputableInPolyTime.fst encPS encSt).fst'
  have hS := ComputableInPolyTime.snd encPS encSt
  have hu : ComputableInPolyTime
      (fun q : (((OracleCircuitInst × ℕ) × (List Bool × List Bool)) ×
          (Option Bool ⊕ (ℕ × ℕ))) × (Option Bool ⊕ (ℕ × ℕ)) =>
        q.2.getRight?.getD (0, 0)) encLoop (encPair encUnary encNat) :=
    ComputableInPolyTime.optionGetDWithInput (ComputableInPolyTime.sumGetRight? hS)
      (ComputableInPolyTime.const (0, 0))
  have huL : ComputableInPolyTime
      (fun q => leftChild (q.2.getRight?.getD (0, 0))) encLoop (encPair encUnary encNat) :=
    (ComputableInPolyTime.unary_add' hu.fst' (ComputableInPolyTime.const 1)).prod
      (ComputableInPolyTime.binary_mul.comp ((ComputableInPolyTime.const 2).prod hu.snd'))
  have huR : ComputableInPolyTime
      (fun q => rightChild (q.2.getRight?.getD (0, 0))) encLoop (encPair encUnary encNat) :=
    (ComputableInPolyTime.unary_add' hu.fst' (ComputableInPolyTime.const 1)).prod
      (ComputableInPolyTime.binary_add'
        (ComputableInPolyTime.binary_mul.comp ((ComputableInPolyTime.const 2).prod hu.snd'))
        (ComputableInPolyTime.const 1))
  have he1U := (computableInPolyTimeWithOracle_evalDescOracle A).preprocess
    (((hc.comp hP).prod (hk.comp hP)).prod ((hbs1.comp hP).prod hu))
  have he2U := (computableInPolyTimeWithOracle_evalDescOracle A).preprocess
    (((hc.comp hP).prod (hk.comp hP)).prod ((hbs2.comp hP).prod hu))
  have he1L := (computableInPolyTimeWithOracle_evalDescOracle A).preprocess
    (((hc.comp hP).prod (hk.comp hP)).prod ((hbs1.comp hP).prod huL))
  have he2L := (computableInPolyTimeWithOracle_evalDescOracle A).preprocess
    (((hc.comp hP).prod (hk.comp hP)).prod ((hbs2.comp hP).prod huL))
  have he1R := (computableInPolyTimeWithOracle_evalDescOracle A).preprocess
    (((hc.comp hP).prod (hk.comp hP)).prod ((hbs1.comp hP).prod huR))
  have he2R := (computableInPolyTimeWithOracle_evalDescOracle A).preprocess
    (((hc.comp hP).prod (hk.comp hP)).prod ((hbs2.comp hP).prod huR))
  have hobs := (he1U.prod he2U).prod ((he1L.prod he2L).prod (he1R.prod he2R))
  let encObs := encPair (encPair (encOption encBits) (encOption encBits))
    (encPair (encPair (encOption encBits) (encOption encBits))
      (encPair (encOption encBits) (encOption encBits)))
  let transFn :
      ((((OracleCircuitInst × ℕ) × (List Bool × List Bool)) × (Option Bool ⊕ (ℕ × ℕ))) ×
        (Option Bool ⊕ (ℕ × ℕ))) ×
      ((Option (List Bool) × Option (List Bool)) ×
        ((Option (List Bool) × Option (List Bool)) × (Option (List Bool) × Option (List Bool)))) →
      Option Bool ⊕ (ℕ × ℕ) :=
    fun qr =>
      let p := qr.1.1.1
      let st := qr.1.2
      let obs := qr.2
      match st with
      | .inl res => .inl res
      | .inr u =>
        if u.1 == p.1.2 then
          .inl (some (obs.1.1 == some (allStringsLeaf p.1.1.1.1 u.2)))
        else if obs.2.1.1 != obs.2.1.2 then .inr (leftChild u)
        else if obs.2.2.1 != obs.2.2.2 then .inr (rightChild u)
        else .inl (some (wordLt (obs.1.1.getD []) (obs.1.2.getD [])))
  have htrans : ComputableInPolyTime transFn (encPair encLoop encObs) encSt := by
    let encQ := encPair encLoop encObs
    have hq := ComputableInPolyTime.fst encLoop encObs
    have ho := ComputableInPolyTime.snd encLoop encObs
    have hp' := hP.comp hq
    have hst' := hS.comp hq
    have hinl := ComputableInPolyTime.sumInl (encOption encBool) (encPair encUnary encNat)
    have hinr := ComputableInPolyTime.sumInr (encOption encBool) (encPair encUnary encNat)
    let leftFn :
        (((((OracleCircuitInst × ℕ) × (List Bool × List Bool)) × (Option Bool ⊕ (ℕ × ℕ))) ×
          (Option Bool ⊕ (ℕ × ℕ))) ×
        ((Option (List Bool) × Option (List Bool)) ×
          ((Option (List Bool) × Option (List Bool)) ×
            (Option (List Bool) × Option (List Bool))))) →
        Option Bool → Option Bool ⊕ (ℕ × ℕ) := fun _ b => Sum.inl b
    have hleftBranch : ComputableInPolyTime (fun x => leftFn x.1 x.2)
        (encPair encQ (encOption encBool)) encSt :=
      hinl.comp (ComputableInPolyTime.snd encQ (encOption encBool))
    let rightFn :
        (((((OracleCircuitInst × ℕ) × (List Bool × List Bool)) × (Option Bool ⊕ (ℕ × ℕ))) ×
          (Option Bool ⊕ (ℕ × ℕ))) ×
        ((Option (List Bool) × Option (List Bool)) ×
          ((Option (List Bool) × Option (List Bool)) ×
            (Option (List Bool) × Option (List Bool))))) →
        ℕ × ℕ → Option Bool ⊕ (ℕ × ℕ) := fun q u =>
      let p := q.1.1.1
      let obs := q.2
      if u.1 == p.1.2 then
        .inl (some (obs.1.1 == some (allStringsLeaf p.1.1.1.1 u.2)))
      else if obs.2.1.1 != obs.2.1.2 then .inr (leftChild u)
      else if obs.2.2.1 != obs.2.2.2 then .inr (rightChild u)
      else .inl (some (wordLt (obs.1.1.getD []) (obs.1.2.getD [])))
    have hrightBranch : ComputableInPolyTime (fun x => rightFn x.1 x.2)
        (encPair encQ (encPair encUnary encNat)) encSt := by
      have hx1 := ComputableInPolyTime.fst encQ (encPair encUnary encNat)
      have hu' := ComputableInPolyTime.snd encQ (encPair encUnary encNat)
      have hpR := hp'.comp hx1
      have hoR := ho.comp hx1
      have hleafVal := computableInPolyTime_allStringsLeaf.comp ((hn.comp hpR).prod hu'.snd')
      have hbLeaf := hinl.comp ((ComputableInPolyTime.optionSome encBool).comp
        (computableInPolyTime_beq hoR.fst'.fst'
          ((ComputableInPolyTime.optionSome encBits).comp hleafVal)))
      have hbLex := hinl.comp ((ComputableInPolyTime.optionSome encBool).comp
        (ComputableInPolyTime.bitsWordLt
          (ComputableInPolyTime.optionGetDWithInput hoR.fst'.fst' (ComputableInPolyTime.const []))
          (ComputableInPolyTime.optionGetDWithInput hoR.fst'.snd' (ComputableInPolyTime.const []))))
      have hLnext := hinr.comp
        ((ComputableInPolyTime.unary_add' hu'.fst' (ComputableInPolyTime.const 1)).prod
          (ComputableInPolyTime.binary_mul.comp ((ComputableInPolyTime.const 2).prod hu'.snd')))
      have hRnext := hinr.comp
        ((ComputableInPolyTime.unary_add' hu'.fst' (ComputableInPolyTime.const 1)).prod
          (ComputableInPolyTime.binary_add'
            (ComputableInPolyTime.binary_mul.comp ((ComputableInPolyTime.const 2).prod hu'.snd'))
            (ComputableInPolyTime.const 1)))
      exact ComputableInPolyTime.ite' (ComputableInPolyTime.unary_beq hu'.fst' (hk.comp hpR))
        hbLeaf
        (ComputableInPolyTime.ite'
          (ComputableInPolyTime.bne hoR.snd'.fst'.fst' hoR.snd'.fst'.snd')
          hLnext
          (ComputableInPolyTime.ite'
            (ComputableInPolyTime.bne hoR.snd'.snd'.fst' hoR.snd'.snd'.snd')
            hRnext hbLex))
    have helim := ComputableInPolyTime.sumElimWithInput (left := leftFn) (right := rightFn)
      hst' hleftBranch hrightBranch
    refine helim.of_enc_eq fun qr => ?_
    congr 1
    rcases qr with ⟨⟨⟨p, st0⟩, st⟩, obs⟩
    cases st <;> rfl
  have hiter := computableInPolyTimeWithOracle_iterate_map (A := A) hcount hinit hobs htrans
    (growth := fun _ => 10) (.const 10) (fun a st r => by
      cases st with
      | inl res =>
        dsimp only [transFn]
        omega
      | inr u =>
        dsimp only [transFn]
        split_ifs
        · enc_len [encSt]
        · have hmul := encNat_length_two_mul_add_le u.2 0 (by omega)
          simp only [Nat.add_zero] at hmul
          enc_len [encSt, leftChild_fst, leftChild_snd]
        · have hmul := encNat_length_two_mul_add_le u.2 1 le_rfl
          enc_len [encSt, rightChild_fst, rightChild_snd]
        · enc_len [encSt])
  have hrun := hiter.comp ((ComputableInPolyTime.id'.computableInPolyTimeWithOracle A).prod
    (computableInPolyTimeWithOracle_selectInitStateOracle A))
  let finalFn : ((OracleCircuitInst × ℕ) × (List Bool × List Bool)) →
      (Option Bool ⊕ (ℕ × ℕ)) → List Bool := fun p st =>
    if !isValidDescBits p.1.1.1.1 p.1.2 p.2.1 then p.2.2
    else if !isValidDescBits p.1.1.1.1 p.1.2 p.2.2 then p.2.1
    else if p.2.1 == p.2.2 then p.2.1
    else
      match st with
      | .inl (some true) => p.2.1
      | _ => p.2.2
  have hpost : ComputableInPolyTime (fun q => finalFn q.1 q.2) (encPair encP encSt) encBits := by
    have hp := ComputableInPolyTime.fst encP encSt
    have hst := ComputableInPolyTime.snd encP encSt
    have hv1 := computableInPolyTime_isValidDescBits.comp
      (((hn.comp hp).prod (hk.comp hp)).prod (hbs1.comp hp))
    have hv2 := computableInPolyTime_isValidDescBits.comp
      (((hn.comp hp).prod (hk.comp hp)).prod (hbs2.comp hp))
    have hpick1 := computableInPolyTime_beq hst (ComputableInPolyTime.const (Sum.inl (some true)))
    have hres := ComputableInPolyTime.ite'
      (ComputableInPolyTime.bool_not.comp hv1) (hbs2.comp hp)
      (ComputableInPolyTime.ite'
        (ComputableInPolyTime.bool_not.comp hv2) (hbs1.comp hp)
        (ComputableInPolyTime.ite' (computableInPolyTime_beq (hbs1.comp hp) (hbs2.comp hp))
          (hbs1.comp hp)
          (ComputableInPolyTime.ite' hpick1 (hbs1.comp hp) (hbs2.comp hp))))
    refine hres.of_enc_eq fun q => ?_
    congr 1
    rcases q with ⟨p, st⟩
    dsimp only [finalFn, Function.comp_apply]
    cases st with
    | inr _ => rfl
    | inl o =>
      cases o with
      | none => rfl
      | some b => cases b <;> rfl
  have hmapped := hrun.map_with (g := finalFn) hpost
  refine Eq.mp ?_ hmapped
  congr 1
  funext p
  unfold selectDescOracle finalFn
  dsimp only [Function.comp_apply]
  have hstepEq :
      (fun st => transFn (((p, selectInitStateOracle A p.1.1 p.1.2 p.2.1 p.2.2), st),
        ((evalDescOracle A p.1.1 p.1.2 p.2.1 (st.getRight?.getD (0, 0)),
          evalDescOracle A p.1.1 p.1.2 p.2.2 (st.getRight?.getD (0, 0))),
         ((evalDescOracle A p.1.1 p.1.2 p.2.1 (leftChild (st.getRight?.getD (0, 0))),
           evalDescOracle A p.1.1 p.1.2 p.2.2 (leftChild (st.getRight?.getD (0, 0)))),
          (evalDescOracle A p.1.1 p.1.2 p.2.1 (rightChild (st.getRight?.getD (0, 0))),
           evalDescOracle A p.1.1 p.1.2 p.2.2 (rightChild (st.getRight?.getD (0, 0)))))))) =
      selectDescentStepOracle A p.1.1 p.1.2 p.2.1 p.2.2 := by
    funext st
    cases st <;> rfl
  rw [hstepEq]

/-! ### Single-Valued `FΣ_2P` and `FS_2P` Algorithms for `n → 2n` Range Avoidance -/

/-- Witness length polynomial `ℓ(m) = 2 * m ^ 2 + 7 * m + 2`, dominating both
`descBitLen n (2 * n + 1)` and `witnessBitLen n (2 * n + 1)` whenever `n ≤ m`. -/
noncomputable def avoid2nWitnessPoly : Polynomial ℕ :=
  Polynomial.C 2 * Polynomial.X ^ 2 + Polynomial.C 7 * Polynomial.X + Polynomial.C 2

private theorem arity_le_encOracleCircuitInst_length (c : OracleCircuitInst) :
    c.1.1 ≤ (encOracleCircuitInst c).length := by
  change c.1.1 ≤ (encPair (encPair encUnary encUnary) encOracleCode (c.1, c.2.code)).length
  enc_len

private theorem arity_le_encCircuitInst_length (c : CircuitInst) :
    c.1.1 ≤ (encCircuitInst c).length := by
  change c.1.1 ≤ (encPair (encPair encUnary encUnary) encCode (c.1, c.2.code)).length
  enc_len

private theorem descBitLen_le_avoid2nWitnessPoly {n m : ℕ} (hnm : n ≤ m) :
    descBitLen n (2 * n + 1) ≤ avoid2nWitnessPoly.eval m := by
  simp only [descBitLen_eq, avoid2nWitnessPoly, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  nlinarith

private theorem witnessBitLen_le_avoid2nWitnessPoly {n m : ℕ} (hnm : n ≤ m) :
    witnessBitLen n (2 * n + 1) ≤ avoid2nWitnessPoly.eval m := by
  simp only [witnessBitLen_eq, avoid2nWitnessPoly, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  nlinarith

/-- Canonical `FΣ_2P^A` verifier for `n → 2n` Range Avoidance. -/
noncomputable def avoid2nFSigma2PVerifier (A : Language Bool)
    (q : OracleCircuitInst × (List Bool × List Bool)) : Option (List Bool) :=
  let c := q.1
  let n := c.1.1
  let k := 2 * n + 1
  if 1 ≤ n ∧ c.1.2 = 2 * n then
    let bs := q.2.1.take (descBitLen n k)
    let w := q.2.2.take (witnessBitLen n k)
    if verifyHistoryOracle A c k bs w then some (descOutput n k bs) else none
  else some []

/-- Canonical `FS_2P^A` verifier for `n → 2n` Range Avoidance. -/
noncomputable def avoid2nFS2PVerifier (A : Language Bool)
    (q : OracleCircuitInst × (List Bool × List Bool)) : List Bool :=
  let c := q.1
  let n := c.1.1
  let k := 2 * n + 1
  if 1 ≤ n ∧ c.1.2 = 2 * n then
    let bs₁ := q.2.1.take (descBitLen n k)
    let bs₂ := q.2.2.take (descBitLen n k)
    descOutput n k (selectDescOracle A c k bs₁ bs₂)
  else []

private theorem computableInPolyTimeWithOracle_avoid2nFSigma2PVerifier (A : Language Bool) :
    ComputableInPolyTimeWithOracle (A : Set (List Bool)) (avoid2nFSigma2PVerifier A)
      (encPair encOracleCircuitInst (encPair encBits encBits)) (encOption encBits) := by
  let encIn := encPair encOracleCircuitInst (encPair encBits encBits)
  have hc := ComputableInPolyTime.fst encOracleCircuitInst (encPair encBits encBits)
  have hparts := computableInPolyTime_oracleCircuitInst_parts.comp hc
  have hn := hparts.fst'.fst'
  have hm := hparts.fst'.snd'
  have hk : ComputableInPolyTime (fun q : OracleCircuitInst × (List Bool × List Bool) =>
      2 * q.1.1.1 + 1) encIn encUnary :=
    ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hn)
      (ComputableInPolyTime.const 1)
  have hπ1 := (ComputableInPolyTime.snd encOracleCircuitInst (encPair encBits encBits)).fst'
  have hπ2 := (ComputableInPolyTime.snd encOracleCircuitInst (encPair encBits encBits)).snd'
  have hbs := ComputableInPolyTime.bitsTakeWithInput hπ1
    (computableInPolyTime_descBitLen.comp (hn.prod hk))
  have hwLen : ComputableInPolyTime (fun q : OracleCircuitInst × (List Bool × List Bool) =>
      witnessBitLen q.1.1.1 (2 * q.1.1.1 + 1)) encIn encUnary := by
    simp_rw [witnessBitLen_eq]
    exact ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hk) hn
  have hw := ComputableInPolyTime.bitsTakeWithInput hπ2 hwLen
  have hver := (computableInPolyTimeWithOracle_verifyHistoryOracle A).preprocess
    ((hc.prod hk).prod (hbs.prod hw))
  have hcond : ComputableInPolyTime
      (fun q : OracleCircuitInst × (List Bool × List Bool) =>
        decide (1 ≤ q.1.1.1 ∧ q.1.1.2 = 2 * q.1.1.1)) encIn encBool := by
    have h1 := ComputableInPolyTime.unary_le.comp ((ComputableInPolyTime.const 1).prod hn)
    have h2 := ComputableInPolyTime.unary_beq hm
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hn)
    refine (ComputableInPolyTime.bool_and' h1 h2).of_enc_eq fun q =>
      congrArg encBool (by rw [Bool.eq_iff_iff]; simp [Function.comp_apply])
  let postFn : (OracleCircuitInst × (List Bool × List Bool)) → Bool → Option (List Bool) :=
    fun q b =>
      let n := q.1.1.1; let k := 2 * n + 1
      if decide (1 ≤ n ∧ q.1.1.2 = 2 * n) then
        if b then some (descOutput n k (q.2.1.take (descBitLen n k))) else none
      else some []
  have hpost : ComputableInPolyTime (fun qb => postFn qb.1 qb.2)
      (encPair encIn encBool) (encOption encBits) := by
    have hq := ComputableInPolyTime.fst encIn encBool
    have hb := ComputableInPolyTime.snd encIn encBool
    have hout := computableInPolyTime_descOutput.comp
      (((hn.comp hq).prod (hk.comp hq)).prod (hbs.comp hq))
    exact ComputableInPolyTime.ite' (hcond.comp hq)
      (ComputableInPolyTime.ite' hb
        ((ComputableInPolyTime.optionSome encBits).comp hout)
        (ComputableInPolyTime.const none))
      (ComputableInPolyTime.const (some []))
  have hres := hver.map_with (g := postFn) hpost
  refine Eq.mp ?_ hres
  congr 1; funext q
  dsimp only [Function.comp_apply]
  simp only [avoid2nFSigma2PVerifier, postFn, decide_eq_true_eq]

private theorem computableInPolyTimeWithOracle_avoid2nFS2PVerifier (A : Language Bool) :
    ComputableInPolyTimeWithOracle (A : Set (List Bool)) (avoid2nFS2PVerifier A)
      (encPair encOracleCircuitInst (encPair encBits encBits)) encBits := by
  let encIn := encPair encOracleCircuitInst (encPair encBits encBits)
  have hc := ComputableInPolyTime.fst encOracleCircuitInst (encPair encBits encBits)
  have hparts := computableInPolyTime_oracleCircuitInst_parts.comp hc
  have hn := hparts.fst'.fst'
  have hm := hparts.fst'.snd'
  have hk : ComputableInPolyTime (fun q : OracleCircuitInst × (List Bool × List Bool) =>
      2 * q.1.1.1 + 1) encIn encUnary :=
    ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hn)
      (ComputableInPolyTime.const 1)
  have hπ1 := (ComputableInPolyTime.snd encOracleCircuitInst (encPair encBits encBits)).fst'
  have hπ2 := (ComputableInPolyTime.snd encOracleCircuitInst (encPair encBits encBits)).snd'
  have hdbl := computableInPolyTime_descBitLen.comp (hn.prod hk)
  have hbs1 := ComputableInPolyTime.bitsTakeWithInput hπ1 hdbl
  have hbs2 := ComputableInPolyTime.bitsTakeWithInput hπ2 hdbl
  have hsel := (computableInPolyTimeWithOracle_selectDescOracle A).preprocess
    ((hc.prod hk).prod (hbs1.prod hbs2))
  have hcond : ComputableInPolyTime
      (fun q : OracleCircuitInst × (List Bool × List Bool) =>
        decide (1 ≤ q.1.1.1 ∧ q.1.1.2 = 2 * q.1.1.1)) encIn encBool := by
    have h1 := ComputableInPolyTime.unary_le.comp ((ComputableInPolyTime.const 1).prod hn)
    have h2 := ComputableInPolyTime.unary_beq hm
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hn)
    refine (ComputableInPolyTime.bool_and' h1 h2).of_enc_eq fun q =>
      congrArg encBool (by rw [Bool.eq_iff_iff]; simp [Function.comp_apply])
  let postFn : (OracleCircuitInst × (List Bool × List Bool)) → List Bool → List Bool :=
    fun q s =>
      if decide (1 ≤ q.1.1.1 ∧ q.1.1.2 = 2 * q.1.1.1) then
        descOutput q.1.1.1 (2 * q.1.1.1 + 1) s
      else []
  have hpost : ComputableInPolyTime (fun qs => postFn qs.1 qs.2)
      (encPair encIn encBits) encBits := by
    have hq := ComputableInPolyTime.fst encIn encBits
    have hs := ComputableInPolyTime.snd encIn encBits
    exact ComputableInPolyTime.ite' (hcond.comp hq)
      (computableInPolyTime_descOutput.comp (((hn.comp hq).prod (hk.comp hq)).prod hs))
      (ComputableInPolyTime.const [])
  have hres := hsel.map_with (g := postFn) hpost
  refine Eq.mp ?_ hres
  congr 1; funext q
  dsimp only [Function.comp_apply]
  simp only [avoid2nFS2PVerifier, postFn, decide_eq_true_eq]

private theorem avoid2nFSigma2P_spec (A : Language Bool) (c : OracleCircuitInst) {L : ℕ}
    (hL1 : descBitLen c.1.1 (2 * c.1.1 + 1) ≤ L)
    (hL2 : witnessBitLen c.1.1 (2 * c.1.1 + 1) ≤ L) :
    ∃ y,
      ((∃ π₁ : List Bool, π₁.length = L ∧
          ∀ π₂ : List Bool, π₂.length = L → avoid2nFSigma2PVerifier A (c, (π₁, π₂)) = some y) ∧
       (∀ π₁ : List Bool, π₁.length = L →
          ∃ π₂ : List Bool, π₂.length = L ∧
            (avoid2nFSigma2PVerifier A (c, (π₁, π₂)) = some y ∨
              avoid2nFSigma2PVerifier A (c, (π₁, π₂)) = none))) ∧
      (1 ≤ c.1.1 → c.1.2 = 2 * c.1.1 → IsOracleNonImage A c.2 y) := by
  by_cases hvalid : 1 ≤ c.1.1 ∧ c.1.2 = 2 * c.1.1
  · rcases hvalid with ⟨hn1, h2n⟩
    have hC : ∀ x, x.length = c.1.1 → (evalOracleInst A c x).length = 2 * c.1.1 := fun x _ => by
      rw [length_evalOracleInst, h2n]
    have hf : ∀ j, (allStringsLeaf c.1.1 j).length = c.1.1 := length_allStringsLeaf c.1.1
    have hHard := allStringsLeaf_not_in_ggm_image hn1 hC
    let Dh := canonicalDescBits c.1.1 (2 * c.1.1 + 1) (evalOracleInst A c) (allStringsLeaf c.1.1)
    let y := kortenOutput c.1.1 (2 * c.1.1 + 1) (evalOracleInst A c) (allStringsLeaf c.1.1)
    have hDhLen : Dh.length = descBitLen c.1.1 (2 * c.1.1 + 1) :=
      length_canonicalDescBits c.1.1 (2 * c.1.1 + 1) (evalOracleInst A c) (allStringsLeaf c.1.1) hf
    refine ⟨y, ⟨?_, ?_⟩, fun _ _ => ?_⟩
    · refine ⟨Dh ++ List.replicate (L - descBitLen c.1.1 (2 * c.1.1 + 1)) false,
        by simp [hDhLen]; omega, fun π₂ hπ₂ => ?_⟩
      have htake1 : (Dh ++ List.replicate (L - descBitLen c.1.1 (2 * c.1.1 + 1)) false).take
          (descBitLen c.1.1 (2 * c.1.1 + 1)) = Dh := List.take_left' hDhLen
      have htake2Len : (π₂.take (witnessBitLen c.1.1 (2 * c.1.1 + 1))).length =
          witnessBitLen c.1.1 (2 * c.1.1 + 1) := by simp [hπ₂, hL2]
      have hverTrue : verifyHistoryOracle A c (2 * c.1.1 + 1) Dh
          (π₂.take (witnessBitLen c.1.1 (2 * c.1.1 + 1))) = true := by
        rw [verifyHistoryOracle_eq_verifyHistory A c h2n (2 * c.1.1 + 1)]
        exact (verifyHistory_iff hC hf hHard Dh).mpr rfl _ htake2Len
      simp only [avoid2nFSigma2PVerifier, hn1, h2n, and_self, ↓reduceIte, htake1, hverTrue]
      exact congrArg some (descOutput_canonicalDescBits hC hf hHard)
    · intro π₁ _
      let bs := π₁.take (descBitLen c.1.1 (2 * c.1.1 + 1))
      by_cases hEq : bs = Dh
      · refine ⟨List.replicate L false, List.length_replicate, Or.inl ?_⟩
        have hwLen : ((List.replicate L false).take (witnessBitLen c.1.1 (2 * c.1.1 + 1))).length =
            witnessBitLen c.1.1 (2 * c.1.1 + 1) := by simp [hL2]
        have hverTrue : verifyHistoryOracle A c (2 * c.1.1 + 1) bs
            ((List.replicate L false).take (witnessBitLen c.1.1 (2 * c.1.1 + 1))) = true := by
          rw [hEq, verifyHistoryOracle_eq_verifyHistory A c h2n (2 * c.1.1 + 1)]
          exact (verifyHistory_iff hC hf hHard Dh).mpr rfl _ hwLen
        simp only [avoid2nFSigma2PVerifier, hn1, h2n, and_self, ↓reduceIte]
        change (if verifyHistoryOracle A c (2 * c.1.1 + 1) bs
            ((List.replicate L false).take (witnessBitLen c.1.1 (2 * c.1.1 + 1))) = true
          then some (descOutput c.1.1 (2 * c.1.1 + 1) bs) else none) = some y
        rw [hverTrue, hEq]
        simp only [↓reduceIte]
        exact congrArg some (descOutput_canonicalDescBits hC hf hHard)
      · have hnotAll : ¬ ∀ w, w.length = witnessBitLen c.1.1 (2 * c.1.1 + 1) →
            verifyHistory c.1.1 (2 * c.1.1 + 1) (evalOracleInst A c) (allStringsLeaf c.1.1) bs w =
              true := fun hall => hEq ((verifyHistory_iff hC hf hHard bs).mp hall)
        push Not at hnotAll
        obtain ⟨w, hwlen, hwFalse⟩ := hnotAll
        have hwFalse' : verifyHistory c.1.1 (2 * c.1.1 + 1) (evalOracleInst A c)
            (allStringsLeaf c.1.1) bs w = false := by
          cases h : verifyHistory c.1.1 (2 * c.1.1 + 1) (evalOracleInst A c)
              (allStringsLeaf c.1.1) bs w with
          | false => rfl
          | true => exact absurd h hwFalse
        refine ⟨w ++ List.replicate (L - witnessBitLen c.1.1 (2 * c.1.1 + 1)) false,
          by simp [hwlen]; omega, Or.inr ?_⟩
        have htakeW : (w ++ List.replicate (L - witnessBitLen c.1.1 (2 * c.1.1 + 1)) false).take
            (witnessBitLen c.1.1 (2 * c.1.1 + 1)) = w := List.take_left' hwlen
        have hverFalse : verifyHistoryOracle A c (2 * c.1.1 + 1) bs w = false := by
          rw [verifyHistoryOracle_eq_verifyHistory A c h2n (2 * c.1.1 + 1)]
          exact hwFalse'
        simp only [avoid2nFSigma2PVerifier, hn1, h2n, and_self, ↓reduceIte]
        change (if verifyHistoryOracle A c (2 * c.1.1 + 1) bs
            ((w ++ List.replicate (L - witnessBitLen c.1.1 (2 * c.1.1 + 1)) false).take
              (witnessBitLen c.1.1 (2 * c.1.1 + 1))) = true
          then some (descOutput c.1.1 (2 * c.1.1 + 1) bs) else none) = none
        rw [htakeW, hverFalse]
        rfl
    · obtain ⟨hyLen, hyMiss⟩ := kortenOutput_isNonImage hC hf hHard
      refine ⟨hyLen.trans h2n.symm, fun x hx => ?_⟩
      exact hyMiss (List.ofFn x) List.length_ofFn (by rw [evalOracleInst_ofFn]; exact hx)
  · refine ⟨[], ⟨⟨List.replicate L false, List.length_replicate,
        fun _ _ => by simp [avoid2nFSigma2PVerifier, hvalid]⟩,
      fun _ _ => ⟨List.replicate L false, List.length_replicate,
        Or.inl (by simp [avoid2nFSigma2PVerifier, hvalid])⟩⟩,
      fun hn1 h2n => absurd ⟨hn1, h2n⟩ hvalid⟩

private theorem avoid2nFS2P_spec (A : Language Bool) (c : OracleCircuitInst) {L : ℕ}
    (hL1 : descBitLen c.1.1 (2 * c.1.1 + 1) ≤ L) :
    ∃ y,
      ((∃ π₁ : List Bool, π₁.length = L ∧
          ∀ π₂ : List Bool, π₂.length = L → avoid2nFS2PVerifier A (c, (π₁, π₂)) = y) ∧
       (∃ π₂ : List Bool, π₂.length = L ∧
          ∀ π₁ : List Bool, π₁.length = L → avoid2nFS2PVerifier A (c, (π₁, π₂)) = y)) ∧
      (1 ≤ c.1.1 → c.1.2 = 2 * c.1.1 → IsOracleNonImage A c.2 y) := by
  by_cases hvalid : 1 ≤ c.1.1 ∧ c.1.2 = 2 * c.1.1
  · rcases hvalid with ⟨hn1, h2n⟩
    have hC : ∀ x, x.length = c.1.1 → (evalOracleInst A c x).length = 2 * c.1.1 := fun x _ => by
      rw [length_evalOracleInst, h2n]
    have hf : ∀ j, (allStringsLeaf c.1.1 j).length = c.1.1 := length_allStringsLeaf c.1.1
    have hHard := allStringsLeaf_not_in_ggm_image hn1 hC
    let Dh := canonicalDescBits c.1.1 (2 * c.1.1 + 1) (evalOracleInst A c) (allStringsLeaf c.1.1)
    let y := kortenOutput c.1.1 (2 * c.1.1 + 1) (evalOracleInst A c) (allStringsLeaf c.1.1)
    have hDhLen : Dh.length = descBitLen c.1.1 (2 * c.1.1 + 1) :=
      length_canonicalDescBits c.1.1 (2 * c.1.1 + 1) (evalOracleInst A c) (allStringsLeaf c.1.1) hf
    let πStar := Dh ++ List.replicate (L - descBitLen c.1.1 (2 * c.1.1 + 1)) false
    have hπLen : πStar.length = L := by simp [πStar, hDhLen]; omega
    have hπTake : πStar.take (descBitLen c.1.1 (2 * c.1.1 + 1)) = Dh := List.take_left' hDhLen
    refine ⟨y, ⟨⟨πStar, hπLen, fun π₂ _ => ?_⟩, ⟨πStar, hπLen, fun π₁ _ => ?_⟩⟩, fun _ _ => ?_⟩
    · simp only [avoid2nFS2PVerifier, hn1, h2n, and_self, ↓reduceIte, hπTake]
      rw [selectDescOracle_eq_selectDescBits A c h2n (2 * c.1.1 + 1),
        selectDescBits_correct hC hf hHard (Or.inl rfl),
        descOutput_canonicalDescBits hC hf hHard]
    · simp only [avoid2nFS2PVerifier, hn1, h2n, and_self, ↓reduceIte, hπTake]
      rw [selectDescOracle_eq_selectDescBits A c h2n (2 * c.1.1 + 1),
        selectDescBits_correct hC hf hHard (Or.inr rfl),
        descOutput_canonicalDescBits hC hf hHard]
    · obtain ⟨hyLen, hyMiss⟩ := kortenOutput_isNonImage hC hf hHard
      refine ⟨hyLen.trans h2n.symm, fun x hx => ?_⟩
      exact hyMiss (List.ofFn x) List.length_ofFn (by rw [evalOracleInst_ofFn]; exact hx)
  · refine ⟨[], ⟨⟨List.replicate L false, List.length_replicate,
        fun _ _ => by simp [avoid2nFS2PVerifier, hvalid]⟩,
      ⟨List.replicate L false, List.length_replicate,
        fun _ _ => by simp [avoid2nFS2PVerifier, hvalid]⟩⟩,
      fun hn1 h2n => absurd ⟨hn1, h2n⟩ hvalid⟩

/-- **Section 4.1 Theorem (relativized)** (`ECCC_4_4_2024.tex:624-633`): single-valued
`FΣ_2P^A` algorithm solving `n → 2n` Range Avoidance on `A`-oracle circuits (`n ≥ 1`). -/
theorem singleValuedFSigma2POracle_avoid2n (A : Language Bool) :
    SingleValuedFSigma2POracle (A : Set (List Bool)) encOracleCircuitInst
      (fun c y => 1 ≤ c.1.1 → c.1.2 = 2 * c.1.1 → IsOracleNonImage A c.2 y) :=
  ⟨avoid2nWitnessPoly, avoid2nFSigma2PVerifier A,
    computableInPolyTimeWithOracle_avoid2nFSigma2PVerifier A, fun c =>
      avoid2nFSigma2P_spec A c
        (descBitLen_le_avoid2nWitnessPoly (arity_le_encOracleCircuitInst_length c))
        (witnessBitLen_le_avoid2nWitnessPoly (arity_le_encOracleCircuitInst_length c))⟩

/-- **Section 4.1 Theorem (unrelativized)** (`ECCC_4_4_2024.tex:624-633`): single-valued
`FΣ_2P` algorithm solving `n → 2n` Range Avoidance on De Morgan circuits (`n ≥ 1`). -/
theorem singleValuedFSigma2P_avoid2n :
    SingleValuedFSigma2P encCircuitInst
      (fun c y => 1 ≤ c.1.1 → c.1.2 = 2 * c.1.1 → IsNonImage c.2 y) := by
  have hmap : ComputableInPolyTime
      (fun q : CircuitInst × (List Bool × List Bool) => (q.1.toOracleInst, q.2))
      (encPair encCircuitInst (encPair encBits encBits))
      (encPair encOracleCircuitInst (encPair encBits encBits)) :=
    (computableInPolyTime_toOracleInst.comp (ComputableInPolyTime.fst _ _)).prod
      (ComputableInPolyTime.snd _ _)
  have hV : ComputableInPolyTime
      (fun q : CircuitInst × (List Bool × List Bool) =>
        avoid2nFSigma2PVerifier (0 : Language Bool) (q.1.toOracleInst, q.2))
      (encPair encCircuitInst (encPair encBits encBits)) (encOption encBits) :=
    ((computableInPolyTimeWithOracle_avoid2nFSigma2PVerifier (0 : Language Bool)).preprocess
      hmap).computableInPolyTime (by change (∅ : Set (List Bool)) ∈ P encBits; exact empty_mem_P)
  refine ⟨avoid2nWitnessPoly, fun q => avoid2nFSigma2PVerifier (0 : Language Bool)
      (q.1.toOracleInst, q.2), hV, fun c => ?_⟩
  obtain ⟨y, hout, hni⟩ := avoid2nFSigma2P_spec (0 : Language Bool) c.toOracleInst
    (descBitLen_le_avoid2nWitnessPoly (arity_le_encCircuitInst_length c))
    (witnessBitLen_le_avoid2nWitnessPoly (arity_le_encCircuitInst_length c))
  exact ⟨y, hout, fun hn1 h2n =>
    (isOracleNonImage_mapOp_toOracle (0 : Language Bool) c.2 y).mp (hni hn1 h2n)⟩

/-- **Theorem `thm:n_2n_fsp` (relativized)** (`ECCC_4_4_2024.tex:663-673`): single-valued
`FS_2P^A` algorithm solving `n → 2n` Range Avoidance on `A`-oracle circuits (`n ≥ 1`). -/
theorem singleValuedFS2POracle_avoid2n (A : Language Bool) :
    SingleValuedFS2POracle (A : Set (List Bool)) encOracleCircuitInst
      (fun c y => 1 ≤ c.1.1 → c.1.2 = 2 * c.1.1 → IsOracleNonImage A c.2 y) :=
  ⟨avoid2nWitnessPoly, avoid2nFS2PVerifier A,
    computableInPolyTimeWithOracle_avoid2nFS2PVerifier A, fun c =>
      avoid2nFS2P_spec A c
        (descBitLen_le_avoid2nWitnessPoly (arity_le_encOracleCircuitInst_length c))⟩

/-- **Theorem `thm:n_2n_fsp` (unrelativized)** (`ECCC_4_4_2024.tex:663-673`): single-valued
`FS_2P` algorithm solving `n → 2n` Range Avoidance on De Morgan circuits (`n ≥ 1`). -/
theorem singleValuedFS2P_avoid2n :
    SingleValuedFS2P encCircuitInst
      (fun c y => 1 ≤ c.1.1 → c.1.2 = 2 * c.1.1 → IsNonImage c.2 y) := by
  have hmap : ComputableInPolyTime
      (fun q : CircuitInst × (List Bool × List Bool) => (q.1.toOracleInst, q.2))
      (encPair encCircuitInst (encPair encBits encBits))
      (encPair encOracleCircuitInst (encPair encBits encBits)) :=
    (computableInPolyTime_toOracleInst.comp (ComputableInPolyTime.fst _ _)).prod
      (ComputableInPolyTime.snd _ _)
  have hV : ComputableInPolyTime
      (fun q : CircuitInst × (List Bool × List Bool) =>
        avoid2nFS2PVerifier (0 : Language Bool) (q.1.toOracleInst, q.2))
      (encPair encCircuitInst (encPair encBits encBits)) encBits :=
    ((computableInPolyTimeWithOracle_avoid2nFS2PVerifier (0 : Language Bool)).preprocess
      hmap).computableInPolyTime (by change (∅ : Set (List Bool)) ∈ P encBits; exact empty_mem_P)
  refine ⟨avoid2nWitnessPoly, fun q => avoid2nFS2PVerifier (0 : Language Bool)
      (q.1.toOracleInst, q.2), hV, fun c => ?_⟩
  obtain ⟨y, hout, hni⟩ := avoid2nFS2P_spec (0 : Language Bool) c.toOracleInst
    (descBitLen_le_avoid2nWitnessPoly (arity_le_encCircuitInst_length c))
  exact ⟨y, hout, fun hn1 h2n =>
    (isOracleNonImage_mapOp_toOracle (0 : Language Bool) c.2 y).mp (hni hn1 h2n)⟩

end Papers.arxiv_2310_17762
