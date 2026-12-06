module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rodrigo Raya, "Combinatory Array Logic with
   Sums", arXiv:2311.06582, https://arxiv.org/abs/2311.06582. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.NP
public import Papers.arxiv_2311_06582.SumsDecision
import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Lists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Foundations.Data.List.OfFn
import CslibFrontier.Foundations.Data.Nat.BinarySize
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2311_06582.Papadimitriou

/-!
# NP Membership of Generalised Powers with Sums (`main.tex:85`, Section 4)

This module proves completeness and polynomial certificate-size bounds for `checkGenPowerSums`
(from `SumsDecision.lean`), establishing the main complexity theorem of Rodrigo Raya,
*Combinatory Array Logic with Sums* (`arXiv:2311.06582`, Abstract `main.tex:85` and Section 4
`main.tex:176-257`):

* `genPowerSums_mem_NP`: `GenPowerSumsSat ∈ NP encGenPowerSums`.
-/

open Cslib.Complexity
open Turing.MultiTapeTM
open Finset Matrix

namespace Papers.arxiv_2311_06582

public section

/-! ### 2. Explicit polynomial certificate-size bound -/

/-- Explicit polynomial witness length bound for `GenPowerSumsSat`. -/
private noncomputable def genPowerSumsWitnessPoly : Polynomial ℕ :=
  let L := Polynomial.X
  -- Bound on `H.size` where `H = hilbertBasisCoordBound ((L + 1) * L) L (2 ^ L + 1)`.
  let R := (L + 1) * L
  let Hbits := 2 * L + R + 1 + R * (R + L + 3) + 4
  -- Bounds on surviving region counts from Eisenbrand–Shmonin (`caratheodoryBound`).
  let Cfalse := 2 * L * (8 * L + 4) + L
  let Cper := 2 * L * (4 * L + Hbits + 6)
  let Cres := Cper + L
  let Cfree := 4 * L * (8 * L + Hbits + 8)
  -- Papadimitriou linear system bounds (`m_sys ≤ L` rows, `n_sys` cols, entry bits `Abits`).
  let Nsys := Cfalse + Cfree + Cper + 2 * L + 1
  let Abits := 5 * L + Cres + Hbits + 10
  let Mbits := Nsys + (2 * L + 1) * (L + Abits + 1) + 4
  -- Final coordinate bit bound (`a_i + ∑ μ_h p_h` ≤ `H + Cper * Msol * H`).
  let Vbits := Cper + Mbits + Hbits + 6
  let listV := L * (2 * Vbits + 1)
  let infEntry := 2 * L + 1 + listV
  let infList := (L + 1) * (2 * infEntry + 1)
  let finEntry := 2 * L + 1 + (2 * Mbits + 1 + listV)
  let finList := (Cfalse + Cres + Cfree) * (2 * finEntry + 1)
  2 * (L * (2 * Mbits + 1)) + 1 + (2 * infList + 1 + finList)

/-! ### 3. Completeness of `checkGenPowerSums` and `NP` Membership -/

private abbrev SumsCol (nf nfr np e nr : ℕ) : Type :=
  Fin nf ⊕ Fin nfr ⊕ Fin np ⊕ Fin e ⊕ Fin nr

private def sumsPMat {d q m e : ℕ} (C_ba : List LinearIneq)
    (cardInd : ℕ → Fin q → ℕ) (aReg : ℕ → Fin d → ℕ)
    (falseList freeList : List ℕ) (perList : List (ℕ × (Fin d → ℕ))) :
    Matrix (Fin C_ba.length)
      (SumsCol falseList.length freeList.length perList.length e C_ba.length) ℤ :=
  fun s col =>
    let cs := (C_ba[s.1]'s.2).coeffs
    match col with
    | .inl i => ∑ t : Fin q, cs.getD t.1 0 * (cardInd (falseList[i.1]'i.2) t : ℤ)
    | .inr (.inl i) =>
        (∑ t : Fin q, cs.getD t.1 0 * (cardInd (freeList[i.1]'i.2) t : ℤ)) +
        (∑ j : Fin d, cs.getD (q + m + j.1) 0 * (aReg (freeList[i.1]'i.2) j : ℤ))
    | .inr (.inr (.inl h)) =>
        ∑ j : Fin d, cs.getD (q + m + j.1) 0 * ((perList[h.1]'h.2).2 j : ℤ)
    | .inr (.inr (.inr (.inl l))) => cs.getD (q + m + d + l.1) 0
    | .inr (.inr (.inr (.inr s'))) => if s = s' then 1 else 0

private def sumsPConstOff {d q m : ℕ} (C_ba : List LinearIneq)
    (cardInd : ℕ → Fin q → ℕ) (aReg : ℕ → Fin d → ℕ) (incVal0 : Fin m → ℕ)
    (F_false_inc resSet : Finset ℕ) (s : Fin C_ba.length) : ℤ :=
  let cs := (C_ba[s.1]'s.2).coeffs
  (∑ t : Fin q, cs.getD t.1 0 *
    (((∑ i ∈ F_false_inc, cardInd i t) + (∑ i ∈ resSet, cardInd i t) : ℕ) : ℤ)) +
  (∑ r : Fin m, cs.getD (q + r.1) 0 * (incVal0 r : ℤ)) +
  (∑ j : Fin d, cs.getD (q + m + j.1) 0 * ((∑ i ∈ resSet, aReg i j : ℕ) : ℤ))

private lemma abs_sum_mul_nat_le {n : ℕ} (f : Fin n → ℤ) (g : Fin n → ℕ) (A B : ℕ)
    (hf : ∀ i, |f i| ≤ (A : ℤ)) (hg : ∀ i, g i ≤ B) :
    |∑ i : Fin n, f i * (g i : ℤ)| ≤ (n : ℤ) * (A : ℤ) * (B : ℤ) := by
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  calc ∑ i : Fin n, |f i * (g i : ℤ)|
      ≤ ∑ _i : Fin n, (A : ℤ) * (B : ℤ) := Finset.sum_le_sum fun i _ => by
        rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg _)]
        exact mul_le_mul (hf i) (Int.ofNat_le.mpr (hg i)) (Int.natCast_nonneg _)
          (Int.natCast_nonneg _)
    _ = (n : ℤ) * (A : ℤ) * (B : ℤ) := by simp [mul_assoc]

private lemma sums_papadimitriou_bounds {P : GenPowerSumsInstance}
    (C_ba : List LinearIneq)
    (cardInd : ℕ → Fin P.cardExprs.length → ℕ)
    (aReg : ℕ → Fin P.numArrays → ℕ)
    (incVal0 : Fin P.inclusions.length → ℕ)
    (F_false_inc resSet : Finset ℕ)
    (falseList freeList : List ℕ)
    (perSurv : Finset (ℕ × (Fin P.numArrays → ℕ)))
    (H Cres : ℕ)
    (hcardInd_bd : ∀ i t, cardInd i t ≤ 1)
    (hincVal_bd : ∀ r, incVal0 r ≤ 1)
    (haReg_bd : ∀ i j, aReg i j ≤ H)
    (hper_bd : ∀ ip ∈ perSurv, ∀ j, ip.2 j ≤ H)
    (hF_false_inc_card : F_false_inc.card ≤ (encGenPowerSums P).length)
    (hresCard_le : resSet.card ≤ Cres)
    (hC_ba_mem : C_ba ∈ P.baFormula.dnfBranches) :
    let L := (encGenPowerSums P).length
    let amax := (3 * L + 2) * (2 ^ L + 1) * (Cres + L + 1) * (H + 1)
    let Amat := sumsPMat (m := P.inclusions.length) (e := P.extraVars)
      C_ba cardInd aReg falseList freeList perSurv.toList
    let bvec : Fin C_ba.length → ℤ := fun s =>
      (C_ba[s.1]'s.2).rhs - sumsPConstOff C_ba cardInd aReg incVal0 F_false_inc resSet s
    (∀ s col, -(amax : ℤ) ≤ Amat s col ∧ Amat s col ≤ (amax : ℤ)) ∧
    (∀ s, -(amax : ℤ) ≤ bvec s ∧ bvec s ≤ (amax : ℤ)) := by
  intro L amax Amat bvec
  obtain ⟨hd_le, _, _, hq_le, hm_le, _, hba_le, _⟩ := encGenPowerSums_bounds P
  let d := P.numArrays; let q := P.cardExprs.length; let m := P.inclusions.length
  let perList := perSurv.toList
  have hCba_bd : ∀ s : Fin C_ba.length,
      (∀ u : ℕ, |(C_ba[s.1]'s.2).coeffs.getD u 0| ≤ ((2 ^ L + 1 : ℕ) : ℤ)) ∧
      |(C_ba[s.1]'s.2).rhs| ≤ ((2 ^ L + 1 : ℕ) : ℤ) := by
    intro s
    have hbd := dnfAux_entry_bound hba_le true hC_ba_mem (List.getElem_mem s.2)
    refine ⟨fun u => ?_, hbd.2⟩
    by_cases hu : u < (C_ba[s.1]'s.2).coeffs.length
    · rw [List.getD_eq_getElem _ _ hu]; exact hbd.1 _ (List.getElem_mem hu)
    · rw [List.getD_eq_default _ _ (by omega), abs_zero]; exact Nat.cast_nonneg _
  have hmul4 : ∀ a b c : ℕ, a ≤ 3 * L + 2 → b ≤ Cres + L + 1 → c ≤ H + 1 →
      a * (2 ^ L + 1) * b * c ≤ amax := fun a b c ha hb hc => by
    dsimp only [amax]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_right _ ha) hb) hc
  constructor
  · intro s col; rw [← abs_le]
    have hcb := (hCba_bd s).1
    have hbase_le : ((2 ^ L + 1 : ℕ) : ℤ) ≤ (amax : ℤ) := by
      have : 2 ^ L + 1 ≤ amax := by
        simpa [one_mul, mul_one] using hmul4 1 1 1 (by omega) (by omega) (by omega)
      exact_mod_cast this
    cases col with
    | inl i =>
      have h1 : |Amat s (.inl i)| ≤ (q : ℤ) * ((2 ^ L + 1 : ℕ) : ℤ) := by
        simpa [Amat, sumsPMat, mul_one] using
          abs_sum_mul_nat_le (fun t : Fin q => (C_ba[s.1]'s.2).coeffs.getD t.1 0)
            (fun t => cardInd (falseList[i.1]'i.2) t) (2 ^ L + 1) 1
            (fun t => hcb t.1) (fun t => hcardInd_bd _ t)
      have h3 : q * (2 ^ L + 1) ≤ amax := by
        simpa [mul_one] using hmul4 q 1 1 (by omega) (by omega) (by omega)
      exact h1.trans (by exact_mod_cast h3)
    | inr col => cases col with
      | inl i =>
        have h1 := abs_sum_mul_nat_le (fun t : Fin q => (C_ba[s.1]'s.2).coeffs.getD t.1 0)
          (fun t => cardInd (freeList[i.1]'i.2) t) (2 ^ L + 1) 1
          (fun t => hcb t.1) (fun t => hcardInd_bd _ t)
        have h2 := abs_sum_mul_nat_le (fun j : Fin d => (C_ba[s.1]'s.2).coeffs.getD (q + m + j.1) 0)
          (fun j => aReg (freeList[i.1]'i.2) j) (2 ^ L + 1) H
          (fun j => hcb _) (fun j => haReg_bd _ j)
        have h3 : q * (2 ^ L + 1) * 1 + d * (2 ^ L + 1) * H ≤ amax := by
          calc q * (2 ^ L + 1) * 1 + d * (2 ^ L + 1) * H
              ≤ q * (2 ^ L + 1) * (H + 1) + d * (2 ^ L + 1) * (H + 1) :=
                Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.succ_pos H))
                  (Nat.mul_le_mul_left _ (Nat.le_succ H))
            _ = (q + d) * (2 ^ L + 1) * 1 * (H + 1) := by ring
            _ ≤ amax := hmul4 (q + d) 1 (H + 1) (by omega) (by omega) le_rfl
        exact (abs_add_le ..).trans ((add_le_add h1 h2).trans (by exact_mod_cast h3))
      | inr col => cases col with
        | inl h =>
          have hmem : perList[h.1]'h.2 ∈ perSurv := Finset.mem_toList.mp (List.getElem_mem h.2)
          have h1 : |Amat s (.inr (.inr (.inl h)))| ≤
              (d : ℤ) * ((2 ^ L + 1 : ℕ) : ℤ) * (H : ℤ) :=
            abs_sum_mul_nat_le (fun j : Fin d => (C_ba[s.1]'s.2).coeffs.getD (q + m + j.1) 0)
              (fun j => (perList[h.1]'h.2).2 j) (2 ^ L + 1) H
              (fun j => hcb _) (fun j => hper_bd _ hmem j)
          have h2 : d * (2 ^ L + 1) * H ≤ amax := by
            simpa [mul_one] using hmul4 d 1 H (by omega) (by omega) (Nat.le_succ H)
          exact h1.trans (by exact_mod_cast h2)
        | inr col => cases col with
          | inl l => exact (hcb _).trans hbase_le
          | inr s' =>
            dsimp only [Amat, sumsPMat]; split_ifs
            · exact (show |(1 : ℤ)| ≤ ((2 ^ L + 1 : ℕ) : ℤ) by
                rw [abs_one]; exact_mod_cast Nat.le_add_left 1 (2 ^ L)).trans hbase_le
            · rw [abs_zero]; exact Nat.cast_nonneg _
  · intro s; rw [← abs_le]
    have hcb := (hCba_bd s).1; have hrb := (hCba_bd s).2
    have h1 := abs_sum_mul_nat_le (fun t : Fin q => (C_ba[s.1]'s.2).coeffs.getD t.1 0)
      (fun t => (∑ i ∈ F_false_inc, cardInd i t) + (∑ i ∈ resSet, cardInd i t))
      (2 ^ L + 1) (Cres + L) (fun t => hcb t.1) fun t => by
        have hci1 : ∑ i ∈ F_false_inc, cardInd i t ≤ L :=
          ((Finset.sum_le_sum fun i _ => hcardInd_bd i t).trans (by simp)).trans hF_false_inc_card
        have hci2 : ∑ i ∈ resSet, cardInd i t ≤ Cres :=
          ((Finset.sum_le_sum fun i _ => hcardInd_bd i t).trans (by simp)).trans hresCard_le
        omega
    have h2 := abs_sum_mul_nat_le (fun r : Fin m => (C_ba[s.1]'s.2).coeffs.getD (q + r.1) 0)
      incVal0 (2 ^ L + 1) 1 (fun r => hcb _) hincVal_bd
    have h3 := abs_sum_mul_nat_le
      (fun j : Fin d => (C_ba[s.1]'s.2).coeffs.getD (q + m + j.1) 0)
      (fun j => ∑ i ∈ resSet, aReg i j) (2 ^ L + 1) (Cres * H) (fun j => hcb _) fun j =>
        ((Finset.sum_le_sum fun i _ => haReg_bd i j).trans (by simp)).trans
          (Nat.mul_le_mul_right H hresCard_le)
    have htot : (2 ^ L + 1) + q * (2 ^ L + 1) * (Cres + L) + m * (2 ^ L + 1) * 1 +
        d * (2 ^ L + 1) * (Cres * H) ≤ amax := by
      have hA1 : 2 ^ L + 1 ≤ 1 * (2 ^ L + 1) * (Cres + L + 1) * (H + 1) := by
        simpa [one_mul, mul_one] using
          Nat.mul_le_mul (Nat.mul_le_mul_left (2 ^ L + 1) (Nat.succ_pos (Cres + L)))
            (Nat.succ_pos H)
      have hA2 : q * (2 ^ L + 1) * (Cres + L) ≤ q * (2 ^ L + 1) * (Cres + L + 1) * (H + 1) := by
        simpa [mul_one] using
          Nat.mul_le_mul (Nat.mul_le_mul_left (q * (2 ^ L + 1)) (Nat.le_succ (Cres + L)))
            (Nat.succ_pos H)
      have hA3 : m * (2 ^ L + 1) * 1 ≤ m * (2 ^ L + 1) * (Cres + L + 1) * (H + 1) := by
        simpa [mul_one] using
          Nat.mul_le_mul (Nat.mul_le_mul_left (m * (2 ^ L + 1)) (Nat.succ_pos (Cres + L)))
            (Nat.succ_pos H)
      have hA4 : d * (2 ^ L + 1) * (Cres * H) ≤ d * (2 ^ L + 1) * (Cres + L + 1) * (H + 1) := by
        calc d * (2 ^ L + 1) * (Cres * H) = d * (2 ^ L + 1) * Cres * H := by ring
          _ ≤ d * (2 ^ L + 1) * (Cres + L + 1) * (H + 1) :=
              Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (Nat.le_succ H)
      calc _ ≤ (1 + q + m + d) * (2 ^ L + 1) * (Cres + L + 1) * (H + 1) := by
            have := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hA1 hA2) hA3) hA4
            linarith only [this]
        _ ≤ amax := hmul4 (1 + q + m + d) (Cres + L + 1) (H + 1) (by omega) le_rfl le_rfl
    have habs : |bvec s| ≤ |(C_ba[s.1]'s.2).rhs| +
        |sumsPConstOff C_ba cardInd aReg incVal0 F_false_inc resSet s| := abs_sub ..
    let t1 : ℤ := ∑ t : Fin q, (C_ba[s.1]'s.2).coeffs.getD t.1 0 *
      (((∑ i ∈ F_false_inc, cardInd i t) + (∑ i ∈ resSet, cardInd i t) : ℕ) : ℤ)
    let t2 : ℤ := ∑ r : Fin m, (C_ba[s.1]'s.2).coeffs.getD (q + r.1) 0 * (incVal0 r : ℤ)
    let t3 : ℤ := ∑ j : Fin d, (C_ba[s.1]'s.2).coeffs.getD (q + m + j.1) 0 *
      ((∑ i ∈ resSet, aReg i j : ℕ) : ℤ)
    have hco : |sumsPConstOff C_ba cardInd aReg incVal0 F_false_inc resSet s| ≤
        |t1| + |t2| + |t3| :=
      (abs_add_le (t1 + t2) t3).trans (add_le_add (abs_add_le t1 t2) le_rfl)
    have htotZ : (((2 ^ L + 1) + q * (2 ^ L + 1) * (Cres + L) + m * (2 ^ L + 1) * 1 +
        d * (2 ^ L + 1) * (Cres * H) : ℕ) : ℤ) ≤ (amax : ℤ) := Int.ofNat_le.mpr htot
    change |t1| ≤ _ at h1; change |t2| ≤ _ at h2; change |t3| ≤ _ at h3
    push_cast at hrb h1 h2 h3 htotZ
    linarith only [habs, hrb, hco, h1, h2, h3, htotZ]

private lemma sums_papadimitriou_shrink {P : GenPowerSumsInstance}
    (C_ba : List LinearIneq)
    (cardInd : ℕ → Fin P.cardExprs.length → ℕ)
    (aReg : ℕ → Fin P.numArrays → ℕ)
    (incVal0 : Fin P.inclusions.length → ℕ)
    (F_false_inc falseSet resSet freeSet : Finset ℕ)
    (perSurv : Finset (ℕ × (Fin P.numArrays → ℕ)))
    (δ0_false lamFree : ℕ → ℕ)
    (μSurv : ℕ × (Fin P.numArrays → ℕ) → ℕ)
    (ex₀ : Fin P.extraVars → ℕ)
    (cardFn0 : Fin P.cardExprs.length → ℕ)
    (σ₀ : Fin P.numArrays → ℕ)
    (H Cres : ℕ)
    (hFf_inc_sub : F_false_inc ⊆ falseSet)
    (hcardInd_bd : ∀ i t, cardInd i t ≤ 1)
    (hincVal_bd : ∀ r, incVal0 r ≤ 1)
    (haReg_bd : ∀ i j, aReg i j ≤ H)
    (hper_bd : ∀ ip ∈ perSurv, ∀ j, ip.2 j ≤ H)
    (hF_false_inc_card : F_false_inc.card ≤ (encGenPowerSums P).length)
    (hresCard_le : resSet.card ≤ Cres)
    (hcard_orig_eq : ∀ t : Fin P.cardExprs.length,
      cardFn0 t =
        (∑ i ∈ falseSet, ((if i ∈ F_false_inc then 1 else 0) + δ0_false i) * cardInd i t) +
        (∑ i ∈ resSet, cardInd i t) +
        (∑ i ∈ freeSet, lamFree i * cardInd i t))
    (hσ_orig_eq : ∀ j : Fin P.numArrays,
      σ₀ j =
        (∑ i ∈ resSet, aReg i j) +
        (∑ ip ∈ perSurv, μSurv ip * ip.2 j) +
        (∑ i ∈ freeSet, lamFree i * aReg i j))
    (hC_ba_mem : C_ba ∈ P.baFormula.dnfBranches)
    (hC_ba_holds : ∀ ineq ∈ C_ba, ineq.Holds (sumsBaInput cardFn0 incVal0 σ₀ ex₀)) :
    let L := (encGenPowerSums P).length
    let falseList := falseSet.toList
    let freeList := freeSet.toList
    let perList := perSurv.toList
    let amax := (3 * L + 2) * (2 ^ L + 1) * (Cres + L + 1) * (H + 1)
    let nCol := falseList.length + freeList.length + perList.length + P.extraVars + C_ba.length
    let Msol := nCol * (C_ba.length * amax) ^ (2 * C_ba.length + 1)
    ∃ (δfStar : Fin falseList.length → ℕ)
      (lamfStar : Fin freeList.length → ℕ)
      (μpStar : Fin perList.length → ℕ)
      (exStar : Fin P.extraVars → ℕ),
      (∀ i, δfStar i ≤ Msol) ∧
      (∀ i, lamfStar i ≤ Msol) ∧
      (∀ h, μpStar h ≤ Msol) ∧
      (∀ l, exStar l ≤ Msol) ∧
      let cardStar : Fin P.cardExprs.length → ℕ := fun t =>
        (∑ i : Fin falseList.length,
          ((if falseList[i.1]'i.2 ∈ F_false_inc then 1 else 0) + δfStar i) *
            cardInd (falseList[i.1]'i.2) t) +
        (∑ i ∈ resSet, cardInd i t) +
        (∑ i : Fin freeList.length, lamfStar i * cardInd (freeList[i.1]'i.2) t)
      let sumStar : Fin P.numArrays → ℕ := fun j =>
        (∑ i ∈ resSet, aReg i j) +
        (∑ h : Fin perList.length, μpStar h * (perList[h.1]'h.2).2 j) +
        (∑ i : Fin freeList.length, lamfStar i * aReg (freeList[i.1]'i.2) j)
      ∀ ineq ∈ C_ba, ineq.Holds (sumsBaInput cardStar incVal0 sumStar exStar) := by
  classical
  intro L falseList freeList perList amax nCol Msol
  let d := P.numArrays; let q := P.cardExprs.length; let m := P.inclusions.length
  let e := P.extraVars
  let nf := falseList.length; let nfr := freeList.length; let np := perList.length
  let nr := C_ba.length
  let Col := SumsCol nf nfr np e nr
  let Amat : Matrix (Fin nr) Col ℤ :=
    sumsPMat (m := m) (e := e) C_ba cardInd aReg falseList freeList perList
  let constOff : Fin nr → ℤ := sumsPConstOff C_ba cardInd aReg incVal0 F_false_inc resSet
  let bvec : Fin nr → ℤ := fun s => (C_ba[s.1]'s.2).rhs - constOff s
  have hAmat_eval : ∀ (δf : Fin nf → ℕ) (lamf : Fin nfr → ℕ) (μp : Fin np → ℕ)
      (ex : Fin e → ℕ) (sl : Fin nr → ℕ) (s : Fin nr),
      let z : Col → ℕ := fun col =>
        match col with
        | .inl i => δf i | .inr (.inl i) => lamf i | .inr (.inr (.inl h)) => μp h
        | .inr (.inr (.inr (.inl l))) => ex l | .inr (.inr (.inr (.inr s'))) => sl s'
      let cardFn : Fin q → ℕ := fun t =>
        (∑ i : Fin nf, ((if falseList[i.1]'i.2 ∈ F_false_inc then 1 else 0) + δf i) *
            cardInd (falseList[i.1]'i.2) t) +
        (∑ i ∈ resSet, cardInd i t) +
        (∑ i : Fin nfr, lamf i * cardInd (freeList[i.1]'i.2) t)
      let sumFn : Fin d → ℕ := fun j =>
        (∑ i ∈ resSet, aReg i j) +
        (∑ h : Fin np, μp h * (perList[h.1]'h.2).2 j) +
        (∑ i : Fin nfr, lamf i * aReg (freeList[i.1]'i.2) j)
      (Amat *ᵥ fun col => (z col : ℤ)) s + constOff s =
        (∑ idx : Fin (q + m + d + e),
          (C_ba[s.1]'s.2).coeffs.getD idx.1 0 *
            (sumsBaInput cardFn incVal0 sumFn ex idx : ℤ)) + (sl s : ℤ) := by
    intro δf lamf μp ex sl s z cardFn sumFn
    rw [sums_ba_dot_split]
    have hfalse_inc_sum : ∀ t : Fin q,
        (∑ i : Fin nf, (if falseList[i.1]'i.2 ∈ F_false_inc then 1 else 0) *
            cardInd (falseList[i.1]'i.2) t) =
          ∑ i ∈ F_false_inc, cardInd i t := by
      intro t
      have hlist : (∑ i : Fin nf,
          (if falseList[i.1]'i.2 ∈ F_false_inc then 1 else 0) * cardInd (falseList[i.1]'i.2) t) =
          ∑ i ∈ falseSet, (if i ∈ F_false_inc then 1 else 0) * cardInd i t := by
        rw [← Finset.toList_toFinset falseSet, List.sum_toFinset _ falseSet.nodup_toList,
          ← List.sum_ofFn]
        congr 1; apply List.ext_getElem (by simp [nf, falseList])
        intro k hk _; simp [falseList]
      rw [hlist, ← Finset.sum_subset hFf_inc_sub]
      · refine Finset.sum_congr rfl fun i hi => by simp [hi]
      · intro i _ hnot; simp [hnot]
    have hcard_cast : ∀ t : Fin q,
        (cardFn t : ℤ) =
          (((∑ i ∈ F_false_inc, cardInd i t) + (∑ i ∈ resSet, cardInd i t) : ℕ) : ℤ) +
          (∑ i : Fin nf, (cardInd (falseList[i.1]'i.2) t : ℤ) * (δf i : ℤ)) +
          (∑ i : Fin nfr, (cardInd (freeList[i.1]'i.2) t : ℤ) * (lamf i : ℤ)) := by
      intro t
      have hsplit : ∑ i : Fin nf, ((if falseList[i.1]'i.2 ∈ F_false_inc then 1 else 0) + δf i) *
            cardInd (falseList[i.1]'i.2) t =
          (∑ i ∈ F_false_inc, cardInd i t) +
            ∑ i : Fin nf, δf i * cardInd (falseList[i.1]'i.2) t := by
        rw [← hfalse_inc_sum t, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => add_mul ..
      simp only [cardFn, hsplit]; push_cast
      have hm1 : (∑ i : Fin nf, (δf i : ℤ) * (cardInd (falseList[i.1]'i.2) t : ℤ)) =
          ∑ i : Fin nf, (cardInd (falseList[i.1]'i.2) t : ℤ) * (δf i : ℤ) :=
        Finset.sum_congr rfl fun i _ => mul_comm ..
      have hm2 : (∑ i : Fin nfr, (lamf i : ℤ) * (cardInd (freeList[i.1]'i.2) t : ℤ)) =
          ∑ i : Fin nfr, (cardInd (freeList[i.1]'i.2) t : ℤ) * (lamf i : ℤ) :=
        Finset.sum_congr rfl fun i _ => mul_comm ..
      rw [hm1, hm2]; ring
    have hsum_cast : ∀ j : Fin d,
        (sumFn j : ℤ) =
          ((∑ i ∈ resSet, aReg i j : ℕ) : ℤ) +
          (∑ h : Fin np, ((perList[h.1]'h.2).2 j : ℤ) * (μp h : ℤ)) +
          (∑ i : Fin nfr, (aReg (freeList[i.1]'i.2) j : ℤ) * (lamf i : ℤ)) := by
      intro j; simp only [sumFn]; push_cast
      have hm1 : (∑ h : Fin np, (μp h : ℤ) * ((perList[h.1]'h.2).2 j : ℤ)) =
          ∑ h : Fin np, ((perList[h.1]'h.2).2 j : ℤ) * (μp h : ℤ) :=
        Finset.sum_congr rfl fun h _ => mul_comm ..
      have hm2 : (∑ i : Fin nfr, (lamf i : ℤ) * (aReg (freeList[i.1]'i.2) j : ℤ)) =
          ∑ i : Fin nfr, (aReg (freeList[i.1]'i.2) j : ℤ) * (lamf i : ℤ) :=
        Finset.sum_congr rfl fun i _ => mul_comm ..
      rw [hm1, hm2]
    simp only [mulVec, dotProduct, Col, SumsCol, Fintype.sum_sum_type, Amat, sumsPMat, z, constOff,
      sumsPConstOff]
    have hsl : ∑ s' : Fin nr, (if s = s' then (1 : ℤ) else 0) * (sl s' : ℤ) = (sl s : ℤ) := by
      rw [Finset.sum_eq_single s]
      · simp
      · intro s' _ hne; simp [hne.symm]
      · intro h; exact absurd (Finset.mem_univ s) h
    rw [hsl]
    set cs := (C_ba[s.1]'s.2).coeffs
    have hswap1 : ∑ i : Fin nf,
        (∑ t : Fin q, cs.getD t.1 0 * (cardInd (falseList[i.1]'i.2) t : ℤ)) * (δf i : ℤ) =
        ∑ t : Fin q, cs.getD t.1 0 *
          ∑ i : Fin nf, (cardInd (falseList[i.1]'i.2) t : ℤ) * (δf i : ℤ) := by
      simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]; exact Finset.sum_comm
    have hswap2 : ∑ i : Fin nfr,
        ((∑ t : Fin q, cs.getD t.1 0 * (cardInd (freeList[i.1]'i.2) t : ℤ)) +
          (∑ j : Fin d, cs.getD (q + m + j.1) 0 * (aReg (freeList[i.1]'i.2) j : ℤ))) *
            (lamf i : ℤ) =
        (∑ t : Fin q, cs.getD t.1 0 *
          ∑ i : Fin nfr, (cardInd (freeList[i.1]'i.2) t : ℤ) * (lamf i : ℤ)) +
        (∑ j : Fin d, cs.getD (q + m + j.1) 0 *
          ∑ i : Fin nfr, (aReg (freeList[i.1]'i.2) j : ℤ) * (lamf i : ℤ)) := by
      simp_rw [add_mul, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum, mul_assoc]
      exact congrArg₂ (· + ·) Finset.sum_comm Finset.sum_comm
    have hswap3 : ∑ h : Fin np,
        (∑ j : Fin d, cs.getD (q + m + j.1) 0 * ((perList[h.1]'h.2).2 j : ℤ)) * (μp h : ℤ) =
        ∑ j : Fin d, cs.getD (q + m + j.1) 0 *
          ∑ h : Fin np, ((perList[h.1]'h.2).2 j : ℤ) * (μp h : ℤ) := by
      simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]; exact Finset.sum_comm
    have hcard_exp : ∑ t : Fin q, cs.getD t.1 0 * (cardFn t : ℤ) =
        (∑ t : Fin q, cs.getD t.1 0 *
          (((∑ i ∈ F_false_inc, cardInd i t) + (∑ i ∈ resSet, cardInd i t) : ℕ) : ℤ)) +
        (∑ t : Fin q, cs.getD t.1 0 *
          ∑ i : Fin nf, (cardInd (falseList[i.1]'i.2) t : ℤ) * (δf i : ℤ)) +
        (∑ t : Fin q, cs.getD t.1 0 *
          ∑ i : Fin nfr, (cardInd (freeList[i.1]'i.2) t : ℤ) * (lamf i : ℤ)) := by
      simp_rw [hcard_cast, mul_add, Finset.sum_add_distrib]
    have hsum_exp : ∑ j : Fin d, cs.getD (q + m + j.1) 0 * (sumFn j : ℤ) =
        (∑ j : Fin d, cs.getD (q + m + j.1) 0 * ((∑ i ∈ resSet, aReg i j : ℕ) : ℤ)) +
        (∑ j : Fin d, cs.getD (q + m + j.1) 0 *
          ∑ h : Fin np, ((perList[h.1]'h.2).2 j : ℤ) * (μp h : ℤ)) +
        (∑ j : Fin d, cs.getD (q + m + j.1) 0 *
          ∑ i : Fin nfr, (aReg (freeList[i.1]'i.2) j : ℤ) * (lamf i : ℤ)) := by
      simp_rw [hsum_cast, mul_add, Finset.sum_add_distrib]
    rw [hswap1, hswap2, hswap3, hcard_exp, hsum_exp]; ring
  have hsol0 : ∃ z0 : Col → ℕ, Amat *ᵥ (fun col => (z0 col : ℤ)) = bvec := by
    let δf0 : Fin nf → ℕ := fun i => δ0_false (falseList[i.1]'i.2)
    let lamf0 : Fin nfr → ℕ := fun i => lamFree (freeList[i.1]'i.2)
    let μp0 : Fin np → ℕ := fun h => μSurv (perList[h.1]'h.2)
    have hcard_match : ∀ t : Fin q,
        (∑ i : Fin nf, ((if falseList[i.1]'i.2 ∈ F_false_inc then 1 else 0) + δf0 i) *
            cardInd (falseList[i.1]'i.2) t) +
        (∑ i ∈ resSet, cardInd i t) +
        (∑ i : Fin nfr, lamf0 i * cardInd (freeList[i.1]'i.2) t) = cardFn0 t := by
      intro t; rw [hcard_orig_eq t]
      have h1 : (∑ i : Fin nf, ((if falseList[i.1]'i.2 ∈ F_false_inc then 1 else 0) + δf0 i) *
            cardInd (falseList[i.1]'i.2) t) =
          ∑ i ∈ falseSet, ((if i ∈ F_false_inc then 1 else 0) + δ0_false i) * cardInd i t := by
        rw [← Finset.toList_toFinset falseSet, List.sum_toFinset _ falseSet.nodup_toList,
          ← List.sum_ofFn]
        congr 1; apply List.ext_getElem (by simp [nf, falseList])
        intro i hi _; simp [δf0, falseList]
      have h2 : (∑ i : Fin nfr, lamf0 i * cardInd (freeList[i.1]'i.2) t) =
          ∑ i ∈ freeSet, lamFree i * cardInd i t := by
        rw [← Finset.toList_toFinset freeSet, List.sum_toFinset _ freeSet.nodup_toList,
          ← List.sum_ofFn]
        congr 1; apply List.ext_getElem (by simp [nfr, freeList])
        intro i hi _; simp [lamf0, freeList]
      rw [h1, h2]
    have hsum_match : ∀ j : Fin d,
        (∑ i ∈ resSet, aReg i j) +
        (∑ h : Fin np, μp0 h * (perList[h.1]'h.2).2 j) +
        (∑ i : Fin nfr, lamf0 i * aReg (freeList[i.1]'i.2) j) = σ₀ j := by
      intro j; rw [hσ_orig_eq j]
      have h1 : (∑ h : Fin np, μp0 h * (perList[h.1]'h.2).2 j) =
          ∑ ip ∈ perSurv, μSurv ip * ip.2 j := by
        rw [← Finset.toList_toFinset perSurv, List.sum_toFinset _ perSurv.nodup_toList,
          ← List.sum_ofFn]
        congr 1; apply List.ext_getElem (by simp [np, perList])
        intro h hh _; simp [μp0, perList]
      have h2 : (∑ i : Fin nfr, lamf0 i * aReg (freeList[i.1]'i.2) j) =
          ∑ i ∈ freeSet, lamFree i * aReg i j := by
        rw [← Finset.toList_toFinset freeSet, List.sum_toFinset _ freeSet.nodup_toList,
          ← List.sum_ofFn]
        congr 1; apply List.ext_getElem (by simp [nfr, freeList])
        intro i hi _; simp [lamf0, freeList]
      rw [h1, h2]
    let sl0 : Fin nr → ℕ := fun s =>
      ((C_ba[s.1]'s.2).rhs -
        ∑ idx : Fin (q + m + d + e),
          (C_ba[s.1]'s.2).coeffs.getD idx.1 0 * (sumsBaInput cardFn0 incVal0 σ₀ ex₀ idx : ℤ)).toNat
    refine ⟨fun col => match col with
      | .inl i => δf0 i | .inr (.inl i) => lamf0 i | .inr (.inr (.inl h)) => μp0 h
      | .inr (.inr (.inr (.inl l))) => ex₀ l | .inr (.inr (.inr (.inr s))) => sl0 s, ?_⟩
    ext s
    have hev := hAmat_eval δf0 lamf0 μp0 ex₀ sl0 s
    have hcf : (fun t : Fin q =>
        (∑ i : Fin nf, ((if falseList[i.1]'i.2 ∈ F_false_inc then 1 else 0) + δf0 i) *
            cardInd (falseList[i.1]'i.2) t) +
        (∑ i ∈ resSet, cardInd i t) +
        (∑ i : Fin nfr, lamf0 i * cardInd (freeList[i.1]'i.2) t)) = cardFn0 := funext hcard_match
    have hsf : (fun j : Fin d =>
        (∑ i ∈ resSet, aReg i j) +
        (∑ h : Fin np, μp0 h * (perList[h.1]'h.2).2 j) +
        (∑ i : Fin nfr, lamf0 i * aReg (freeList[i.1]'i.2) j)) = σ₀ := funext hsum_match
    rw [hcf, hsf] at hev
    have hle : (∑ idx : Fin (q + m + d + e),
        (C_ba[s.1]'s.2).coeffs.getD idx.1 0 * (sumsBaInput cardFn0 incVal0 σ₀ ex₀ idx : ℤ)) ≤
        (C_ba[s.1]'s.2).rhs := hC_ba_holds (C_ba[s.1]'s.2) (List.getElem_mem s.2)
    have hsl0 : (sl0 s : ℤ) = (C_ba[s.1]'s.2).rhs -
        ∑ idx : Fin (q + m + d + e),
          (C_ba[s.1]'s.2).coeffs.getD idx.1 0 * (sumsBaInput cardFn0 incVal0 σ₀ ex₀ idx : ℤ) :=
      Int.toNat_of_nonneg (sub_nonneg.mpr hle)
    rw [hsl0] at hev
    change _ = (C_ba[s.1]'s.2).rhs - constOff s
    linarith only [hev]
  obtain ⟨hAmat_bd, hbvec_bd⟩ := sums_papadimitriou_bounds C_ba cardInd aReg incVal0 F_false_inc
    resSet falseList freeList perSurv H Cres hcardInd_bd hincVal_bd haReg_bd hper_bd
    hF_false_inc_card hresCard_le hC_ba_mem
  let eCol : Col ≃ Fin (Fintype.card Col) := Fintype.equivFin Col
  let AmatFin : Matrix (Fin nr) (Fin (Fintype.card Col)) ℤ := Amat.submatrix id eCol.symm
  have hsolFin : ∃ x : Fin (Fintype.card Col) → ℕ, AmatFin *ᵥ (fun j => (x j : ℤ)) = bvec := by
    obtain ⟨z0, hz0⟩ := hsol0
    refine ⟨fun j => z0 (eCol.symm j), ?_⟩
    ext s; rw [← congrFun hz0 s]
    simp only [mulVec, dotProduct, AmatFin, Matrix.submatrix_apply, id_eq]
    exact Fintype.sum_equiv eCol.symm _ _ fun _ => rfl
  obtain ⟨xStar, hAxStar, hxStar_bd⟩ :=
    (papadimitriou_small_solution AmatFin bvec (fun s j => hAmat_bd s (eCol.symm j)) hbvec_bd).mp
      hsolFin
  let zStar : Col → ℕ := fun col => xStar (eCol col)
  have hcardCol_eq : Fintype.card Col = nCol := by
    simp only [Col, SumsCol, nCol, nf, nfr, np, e, nr, Fintype.card_sum, Fintype.card_fin]; omega
  have hzStar_bd : ∀ col, zStar col ≤ Msol := fun col => by
    simpa only [Msol, nr, hcardCol_eq] using hxStar_bd (eCol col)
  have hAzStar : Amat *ᵥ (fun col => (zStar col : ℤ)) = bvec := by
    ext s; rw [← congrFun hAxStar s]
    simp only [mulVec, dotProduct, AmatFin, Matrix.submatrix_apply, id_eq, zStar]
    exact Fintype.sum_equiv eCol _ _ fun col => by simp
  refine ⟨fun i => zStar (.inl i), fun i => zStar (.inr (.inl i)),
    fun h => zStar (.inr (.inr (.inl h))), fun l => zStar (.inr (.inr (.inr (.inl l)))),
    fun _ => hzStar_bd _, fun _ => hzStar_bd _, fun _ => hzStar_bd _, fun _ => hzStar_bd _,
    fun ineq hineq => ?_⟩
  obtain ⟨s, hs, rfl⟩ := List.mem_iff_getElem.mp hineq
  have hev := hAmat_eval (fun i => zStar (.inl i)) (fun i => zStar (.inr (.inl i)))
    (fun h => zStar (.inr (.inr (.inl h)))) (fun l => zStar (.inr (.inr (.inr (.inl l)))))
    (fun s' => zStar (.inr (.inr (.inr (.inr s'))))) ⟨s, hs⟩
  have hrow := congrFun hAzStar ⟨s, hs⟩
  have hsl : (0 : ℤ) ≤ (zStar (.inr (.inr (.inr (.inr ⟨s, hs⟩)))) : ℤ) := Nat.cast_nonneg _
  have hz_eq : (fun col : Col =>
      ((match col with
        | .inl i => zStar (.inl i) | .inr (.inl i) => zStar (.inr (.inl i))
        | .inr (.inr (.inl h)) => zStar (.inr (.inr (.inl h)))
        | .inr (.inr (.inr (.inl l))) => zStar (.inr (.inr (.inr (.inl l))))
        | .inr (.inr (.inr (.inr s'))) => zStar (.inr (.inr (.inr (.inr s')))) : ℕ) : ℤ)) =
      fun col => (zStar col : ℤ) := by
    funext col; rcases col with _ | _ | _ | _ | _ <;> rfl
  dsimp only at hev
  rw [hz_eq] at hev
  change (∑ idx : Fin (q + m + d + e),
    (C_ba[s]'hs).coeffs.getD idx.1 0 * _) ≤ (C_ba[s]'hs).rhs
  change _ = (C_ba[s]'hs).rhs - constOff ⟨s, hs⟩ at hrow
  linarith only [hev, hrow, hsl]

private lemma sums_witness_size_bound {P : GenPowerSumsInstance}
    {exStar : Fin P.extraVars → ℕ}
    {infRegsStar : List (List Bool × List ℕ)}
    {finRegsStar : List (List Bool × ℕ × List ℕ)}
    {nf nfr np nres nr Cres H Msol : ℕ}
    (hH_eq : H = hilbertBasisCoordBound (((encGenPowerSums P).length + 1) *
      (encGenPowerSums P).length) P.numArrays (2 ^ (encGenPowerSums P).length + 1))
    (hCres_eq : Cres = 2 * (encGenPowerSums P).length *
      (4 * (encGenPowerSums P).length + H.size + 6) + (encGenPowerSums P).length)
    (hMsol_eq : Msol = (nf + nfr + np + P.extraVars + nr) *
      (nr * ((3 * (encGenPowerSums P).length + 2) * (2 ^ (encGenPowerSums P).length + 1) *
        (Cres + (encGenPowerSums P).length + 1) * (H + 1))) ^ (2 * nr + 1))
    (hnf : nf ≤ caratheodoryBound P.cardExprs.length 1 + P.inclusions.length)
    (hnp : np ≤ caratheodoryBound P.numArrays H)
    (hnres : nres ≤ Cres)
    (hnfr : nfr ≤ caratheodoryBound (P.cardExprs.length + P.numArrays) (H + 1))
    (hnr : nr ≤ (encGenPowerSums P).length)
    (hex : ∀ l, exStar l ≤ Msol)
    (hinf_len : infRegsStar.length ≤ P.inclusions.length + 1)
    (hinf_entry : ∀ r ∈ infRegsStar, r.1.length = P.setInterps.length ∧
      r.2.length = P.numArrays ∧ ∀ x ∈ r.2, x ≤ H)
    (hfin_len : finRegsStar.length ≤ nf + nres + nfr)
    (hfin_entry : ∀ reg ∈ finRegsStar, reg.1.length = P.setInterps.length ∧
      reg.2.1 ≤ 1 + Msol ∧ reg.2.2.length = P.numArrays ∧
      ∀ x ∈ reg.2.2, x ≤ H + np * (Msol * H)) :
    (encGenPowerSumsWitness (List.ofFn exStar, (infRegsStar, finRegsStar))).length ≤
      genPowerSumsWitnessPoly.eval (encGenPowerSums P).length := by
  set L := (encGenPowerSums P).length
  obtain ⟨hd_le, he_le, hk_le, hq_le, hm_le, _, _, _⟩ := encGenPowerSums_bounds P
  set R := (L + 1) * L
  set Hbits := 2 * L + R + 1 + R * (R + L + 3) + 4
  set Cfalse := 2 * L * (8 * L + 4) + L
  set Cper := 2 * L * (4 * L + Hbits + 6)
  set CresPoly := Cper + L
  set Cfree := 4 * L * (8 * L + Hbits + 8)
  set Nsys := Cfalse + Cfree + Cper + 2 * L + 1
  set Abits := 5 * L + CresPoly + Hbits + 10
  set Mbits := Nsys + (2 * L + 1) * (L + Abits + 1) + 4
  set Vbits := Cper + Mbits + Hbits + 6
  set amax := (3 * L + 2) * (2 ^ L + 1) * (Cres + L + 1) * (H + 1)
  set nCol := nf + nfr + np + P.extraVars + nr
  have hH_size : H.size ≤ Hbits := by
    rw [hH_eq]; exact size_hilbertBasisCoordBound_le R P.numArrays L hd_le
  have hCres_le : Cres ≤ CresPoly := by
    rw [hCres_eq]; dsimp only [CresPoly, Cper]; gcongr
  have hnf_le : nf ≤ Cfalse := by
    have h1 := size_caratheodoryBound_le P.cardExprs.length 1
    rw [Nat.size_one] at h1
    have h3 : caratheodoryBound P.cardExprs.length 1 ≤ 2 * L * (8 * L + 4) := by
      refine h1.trans ?_
      rcases eq_or_ne L 0 with hL0 | hL0
      · have hq0 : P.cardExprs.length = 0 := by omega
        simp [hq0, hL0]
      · exact Nat.mul_le_mul (Nat.mul_le_mul_left 2 hq_le) (by omega)
    dsimp only [Cfalse]; omega
  have hnp_le : np ≤ Cper :=
    hnp.trans ((size_caratheodoryBound_le P.numArrays H).trans
      (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hd_le) (by omega)))
  have hnres_le : nres ≤ CresPoly := hnres.trans hCres_le
  have hnfr_le : nfr ≤ Cfree := by
    have h1 := size_caratheodoryBound_le (P.cardExprs.length + P.numArrays) (H + 1)
    have hH1 := Nat.size_add_le H 1
    have h2 : (1 : ℕ).size = 1 := Nat.size_one
    exact hnfr.trans (h1.trans (Nat.mul_le_mul (by omega) (by omega)))
  have hcardCol : nCol ≤ Nsys := by dsimp only [nCol, Nsys]; omega
  have hamax_size : amax.size ≤ Abits := by
    have h1 := Nat.size_mul_le ((3 * L + 2) * (2 ^ L + 1) * (Cres + L + 1)) (H + 1)
    have h2 := Nat.size_mul_le ((3 * L + 2) * (2 ^ L + 1)) (Cres + L + 1)
    have h3 := Nat.size_mul_le (3 * L + 2) (2 ^ L + 1)
    have h4 : (2 ^ L + 1).size ≤ L + 2 := by
      apply Nat.size_le.mpr
      have hpow : 2 ^ (L + 2) = 4 * 2 ^ L := by rw [pow_add]; ring
      have : 1 ≤ 2 ^ L := Nat.one_le_two_pow
      omega
    have h5 := Nat.size_add_le H 1
    have h6 := Nat.size_le_self (3 * L + 2)
    have h7 : (Cres + L + 1).size ≤ CresPoly + L + 1 := (Nat.size_le_self _).trans (by omega)
    have h9 : (1 : ℕ).size = 1 := Nat.size_one
    dsimp only [amax, Abits]; omega
  have hMsol_size : (1 + Msol).size ≤ Mbits := by
    have h0 := Nat.size_add_le 1 Msol
    have h1 : Msol.size ≤ nCol.size + ((nr * amax) ^ (2 * nr + 1)).size := by
      rw [hMsol_eq]; exact Nat.size_mul_le nCol ((nr * amax) ^ (2 * nr + 1))
    have h2 := Nat.size_pow_le (nr * amax) (2 * nr + 1)
    have h3 := Nat.size_mul_le nr amax
    have h4 := (Nat.size_le_self nCol).trans hcardCol
    have h5 := (Nat.size_le_self nr).trans hnr
    have h6 : (1 : ℕ).size = 1 := Nat.size_one
    dsimp only [Mbits]
    nlinarith only [h0, h1, h2, h3, h4, h5, h6, hnr, hamax_size]
  have hlen_M : ∀ v : ℕ, v ≤ 1 + Msol → (encNat v).length ≤ Mbits := fun v hv => by
    simpa [encNat_apply, Nat.size_eq_bits_len] using (Nat.size_le_size hv).trans hMsol_size
  have hV_size : (H + Cper * (Msol * H)).size ≤ Vbits := by
    have hfac : H + Cper * (Msol * H) = (1 + Cper * Msol) * H := by ring
    rw [hfac]
    have h1 := Nat.size_mul_le (1 + Cper * Msol) H
    have h2 := Nat.size_add_le 1 (Cper * Msol)
    have h3 := Nat.size_mul_le Cper Msol
    have h4 := Nat.size_le_self Cper
    have h5 : Msol.size ≤ Mbits := (Nat.size_le_size (Nat.le_add_left Msol 1)).trans hMsol_size
    have h6 : (1 : ℕ).size = 1 := Nat.size_one
    dsimp only [Vbits]; omega
  have hlen_V : ∀ v : ℕ, v ≤ H + Cper * (Msol * H) → (encNat v).length ≤ Vbits := fun v hv => by
    simpa [encNat_apply, Nat.size_eq_bits_len] using (Nat.size_le_size hv).trans hV_size
  have hlistV : ∀ (xs : List ℕ), xs.length = P.numArrays →
      (∀ x ∈ xs, x ≤ H + Cper * (Msol * H)) →
      (encList encNat xs).length ≤ L * (2 * Vbits + 1) := fun xs hxs hx => by
    have h1 := length_encList_le encNat xs fun x hxm => hlen_V x (hx x hxm)
    rw [hxs] at h1
    exact h1.trans (Nat.mul_le_mul_right _ hd_le)
  have hex_len : (encList encNat (List.ofFn exStar)).length ≤ L * (2 * Mbits + 1) := by
    have h1 := length_encList_le encNat (List.ofFn exStar) fun x hx => by
      obtain ⟨l, rfl⟩ := List.mem_ofFn.mp hx
      exact hlen_M _ ((hex l).trans (Nat.le_add_left _ 1))
    simp only [List.length_ofFn] at h1
    exact h1.trans (Nat.mul_le_mul_right _ he_le)
  have hinf_tot : (encList (encPair encBits (encList encNat)) infRegsStar).length ≤
      (L + 1) * (2 * (2 * L + 1 + L * (2 * Vbits + 1)) + 1) := by
    have h1 : (encList (encPair encBits (encList encNat)) infRegsStar).length ≤
        infRegsStar.length * (2 * (2 * L + 1 + L * (2 * Vbits + 1)) + 1) :=
      length_encList_le (encPair encBits (encList encNat)) infRegsStar fun r hr => by
        obtain ⟨h1l, h2l, h2b⟩ := hinf_entry r hr
        rw [length_encPair, encBits_apply, h1l]
        have hv := hlistV r.2 h2l fun x hx => (h2b x hx).trans (Nat.le_add_right H _)
        omega
    exact h1.trans (Nat.mul_le_mul_right _ (hinf_len.trans (by omega)))
  have hfin_tot :
      (encList (encPair encBits (encPair encNat (encList encNat))) finRegsStar).length ≤
      (Cfalse + CresPoly + Cfree) *
        (2 * (2 * L + 1 + (2 * Mbits + 1 + L * (2 * Vbits + 1))) + 1) := by
    have h1 : (encList (encPair encBits (encPair encNat (encList encNat))) finRegsStar).length ≤
        finRegsStar.length *
          (2 * (2 * L + 1 + (2 * Mbits + 1 + L * (2 * Vbits + 1))) + 1) :=
      length_encList_le (encPair encBits (encPair encNat (encList encNat))) finRegsStar
        fun reg hreg => by
          obtain ⟨h1l, hcnt_bd, h2l, h2b⟩ := hfin_entry reg hreg
          rw [length_encPair, length_encPair, encBits_apply, h1l]
          have hcnt := hlen_M _ hcnt_bd
          have hv := hlistV reg.2.2 h2l fun x hx =>
            (h2b x hx).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hnp_le) H)
          omega
    exact h1.trans (Nat.mul_le_mul_right _ (hfin_len.trans (by omega)))
  have htotal : (encGenPowerSumsWitness (List.ofFn exStar, (infRegsStar, finRegsStar))).length =
      2 * (encList encNat (List.ofFn exStar)).length + 1 +
        (2 * (encList (encPair encBits (encList encNat)) infRegsStar).length + 1 +
          (encList (encPair encBits (encPair encNat (encList encNat))) finRegsStar).length) := by
    simp [encGenPowerSumsWitness_apply]
  have heval_poly : genPowerSumsWitnessPoly.eval L =
      2 * (L * (2 * Mbits + 1)) + 1 +
        (2 * ((L + 1) * (2 * (2 * L + 1 + L * (2 * Vbits + 1)) + 1)) + 1 +
          (Cfalse + CresPoly + Cfree) *
            (2 * (2 * L + 1 + (2 * Mbits + 1 + L * (2 * Vbits + 1))) + 1)) := by
    simp only [genPowerSumsWitnessPoly, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_X, Polynomial.eval_ofNat, Polynomial.eval_one]
    simp only [Vbits, Mbits, Abits, Nsys, Cfree, CresPoly, Cper, Cfalse, Hbits, R]
  change (encGenPowerSumsWitness (List.ofFn exStar, (infRegsStar, finRegsStar))).length ≤
    genPowerSumsWitnessPoly.eval L
  rw [htotal, heval_poly]
  omega

private theorem exists_checkGenPowerSums {P : GenPowerSumsInstance} (hP : P ∈ GenPowerSumsSat) :
    ∃ cert : GenPowerSumsWitness, checkGenPowerSums (P, cert) = true ∧
      (encGenPowerSumsWitness cert).length ≤
        genPowerSumsWitnessPoly.eval (encGenPowerSums P).length := by
  classical
  set L := (encGenPowerSums P).length
  obtain ⟨hd_le, he_le, hk_le, hq_le, hm_le, hsf_le, hba_le, hθ_le⟩ := encGenPowerSums_bounds P
  obtain ⟨c₀, σ₀, ex₀, hfin_cards, ⟨F_sum, hF_sum_supp, hF_sum_eq⟩, hba_eval⟩ := hP
  let d := P.numArrays
  let k := P.setInterps.length
  let q := P.cardExprs.length
  let m := P.inclusions.length
  let e := P.extraVars
  let S : ℕ → Set ℕ := fun r =>
    if hr : r < k then {i : ℕ | (P.setInterps[r]'hr).Holds (c₀ i)} else ∅
  let sig : ℕ → (Fin k → Bool) := fun i r => decide ((P.setInterps[r.1]'r.2).Holds (c₀ i))
  have hmem_T : ∀ (E : SetExpr) (i : ℕ), i ∈ E.evalSet S ↔
    E.evalBool (List.ofFn (sig i)) = true := by
    intro E i
    apply SetExpr.mem_evalSet_iff S E i (List.ofFn (sig i))
    intro r
    by_cases hr : r < k
    · rw [List.getD_eq_getElem _ _ (by simp [hr]), List.getElem_ofFn]
      simp [S, hr, sig]
    · rw [List.getD_eq_default _ _ (by simp [Nat.not_lt.mp hr])]
      simp [S, hr]
  -- Build finite core `F_core` containing `F_sum` and every `T.evalSet S` for `T ∈ P.cardExprs`.
  let cardFinset (t : Fin q) : Finset ℕ :=
    (hfin_cards (P.cardExprs[t.1]'t.2) (List.getElem_mem t.2)).toFinset
  let F_card : Finset ℕ := Finset.univ.biUnion cardFinset
  let F_core : Finset ℕ := F_sum ∪ F_card
  have hcard_sub_core : ∀ (t : Fin q) (i : ℕ),
      (P.cardExprs[t.1]'t.2).evalBool (List.ofFn (sig i)) = true → i ∈ F_core := by
    intro t i hi
    refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ t, ?_⟩)
    rw [Set.Finite.mem_toFinset, hmem_T]
    exact hi
  have hout_core : ∀ i : ℕ, i ∉ F_core →
      (∀ T ∈ P.cardExprs, T.evalBool (List.ofFn (sig i)) = false) ∧
      (P.sumFilter.Holds (c₀ i) → c₀ i = 0) := by
    intro i hi
    refine ⟨fun T hT => ?_, fun hsf => ?_⟩
    · obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hT
      by_contra hne
      exact hi (hcard_sub_core ⟨t, ht⟩ i (Bool.eq_true_of_not_eq_false hne))
    · by_contra hne
      exact hi (Finset.mem_union_left _ (hF_sum_supp i hsf hne))
  -- Semilinear coordinate bound `H` for all regions.
  set R := (L + 1) * L
  set H := hilbertBasisCoordBound R d (2 ^ L + 1)
  have hdecomp : ∀ i : ℕ,
      ∃ (a : Fin d → ℕ) (periods : Finset (Fin d → ℕ)) (μ : (Fin d → ℕ) → ℕ),
        (∀ j, a j ≤ H) ∧ (∀ p ∈ periods, ∀ j, p j ≤ H) ∧
        (∀ j, c₀ i j = a j + ∑ p ∈ periods, μ p * p j) ∧
        (∀ α : (Fin d → ℕ) → ℕ,
          let v : Fin d → ℕ := fun j => a j + ∑ p ∈ periods, α p * p j
          (P.sumFilter.Holds v ↔ P.sumFilter.Holds (c₀ i)) ∧
          ∀ r : Fin k, (P.setInterps[r.1]'r.2).Holds v ↔ sig i r = true) := by
    intro i
    have hb₀ : if decide (P.sumFilter.Holds (c₀ i)) then P.sumFilter.Holds (c₀ i)
        else ¬ P.sumFilter.Holds (c₀ i) := by
      by_cases h : P.sumFilter.Holds (c₀ i) <;> simp [h]
    have hβ : ∀ r : Fin k, if sig i r then (P.setInterps[r.1]'r.2).Holds (c₀ i)
        else ¬ (P.setInterps[r.1]'r.2).Holds (c₀ i) := fun r => by
      by_cases h : (P.setInterps[r.1]'r.2).Holds (c₀ i) <;> simp [sig, h]
    obtain ⟨a, per, μ, ha, hp, heq, hall⟩ :=
      region_semilinear_decomp P (decide (P.sumFilter.Holds (c₀ i))) (sig i) (c₀ i) hb₀ hβ
    refine ⟨a, per, μ, ha, hp, heq, fun α => ?_⟩
    obtain ⟨hsf', hβ'⟩ := hall α
    constructor
    · by_cases h : P.sumFilter.Holds (c₀ i)
      · simp only [h, decide_true, ↓reduceIte] at hsf'
        exact iff_of_true hsf' h
      · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte] at hsf'
        exact iff_of_false hsf' h
    · intro r
      have hr := hβ' r
      by_cases h : sig i r = true
      · simp only [h, ↓reduceIte] at hr
        exact iff_of_true hr h
      · simp only [Bool.not_eq_true] at h
        simp only [h, Bool.false_eq_true, ↓reduceIte] at hr
        exact iff_of_false hr (by simp [h])
  choose aReg perReg μReg haReg_bd hperReg_bd hc0_decomp hreg_realize using hdecomp
  -- Small infinite-region vector: `0` if `P.sumFilter.Holds (c₀ i)`, else `aReg i`.
  let vInf (i : ℕ) : Fin d → ℕ := if P.sumFilter.Holds (c₀ i) then 0 else aReg i
  have hvInf_props : ∀ i : ℕ, i ∉ F_core →
      (∀ j, vInf i j ≤ H) ∧
      (∀ r : Fin k, (P.setInterps[r.1]'r.2).Holds (vInf i) ↔ sig i r = true) ∧
      (P.sumFilter.Holds (vInf i) → vInf i = 0) := by
    intro i hi
    by_cases hsf : P.sumFilter.Holds (c₀ i)
    · have hc0z : c₀ i = 0 := (hout_core i hi).2 hsf
      refine ⟨fun j => by simp [vInf, hsf], fun r => ?_, fun _ => by simp [vInf, hsf]⟩
      simp [vInf, hsf, ← hc0z, sig]
    · have hreal := hreg_realize i 0
      have ha_eq : (fun j => aReg i j + ∑ p ∈ perReg i, (0 : (Fin d → ℕ) →
        ℕ) p * p j) = aReg i := by
        ext j; simp
      rw [ha_eq] at hreal
      refine ⟨fun j => by simp [vInf, hsf, haReg_bd i j], fun r => by simp [vInf, hsf, hreal.2 r],
        fun h => absurd (hreal.1.mp (by simpa [vInf, hsf] using h)) hsf⟩
  -- Pick infinite witnesses `infIdxs ⊆ ℕ \ F_core` (`1 ≤ infIdxs.card ≤ 1 + m`).
  let iTail : ℕ := F_core.sup id + 1
  have hiTail_not : iTail ∉ F_core := fun hmem => by
    have hle : id iTail ≤ F_core.sup id := Finset.le_sup (f := id) hmem
    simp only [id, iTail] at hle; omega
  let badIncOut (r : Fin m) : Prop :=
    ∃ i : ℕ, i ∉ F_core ∧
      (P.inclusions[r.1]'r.2).1.evalBool (List.ofFn (sig i)) = true ∧
      (P.inclusions[r.1]'r.2).2.evalBool (List.ofFn (sig i)) = false
  let badOutSet : Finset (Fin m) := Finset.univ.filter fun r => badIncOut r
  let witOut (r : Fin m) : ℕ := if h : badIncOut r then h.choose else iTail
  let infIdxs : Finset ℕ := insert iTail (badOutSet.image witOut)
  have hinfIdxs_out : ∀ i ∈ infIdxs, i ∉ F_core := by
    intro i hi
    simp only [infIdxs, Finset.mem_insert, Finset.mem_image, badOutSet, Finset.mem_filter,
      Finset.mem_univ, true_and] at hi
    rcases hi with rfl | ⟨r, hr, rfl⟩
    · exact hiTail_not
    · have : witOut r = hr.choose := by simp [witOut, hr]
      rw [this]; exact hr.choose_spec.1
  have hinfIdxs_ne : infIdxs.Nonempty := ⟨iTail, Finset.mem_insert_self ..⟩
  have hinfIdxs_card : infIdxs.card ≤ m + 1 := by
    calc infIdxs.card ≤ (badOutSet.image witOut).card + 1 := Finset.card_insert_le ..
      _ ≤ badOutSet.card + 1 := Nat.add_le_add_right Finset.card_image_le 1
      _ ≤ (Finset.univ : Finset (Fin m)).card + 1 :=
          Nat.add_le_add_right (Finset.card_le_card (Finset.filter_subset ..)) 1
      _ = m + 1 := by simp
  -- Violated inclusions whose counterexamples lie ONLY inside `F_core`.
  let badIncIn (r : Fin m) : Prop :=
    ¬ ((P.inclusions[r.1]'r.2).1.evalSet S ⊆ (P.inclusions[r.1]'r.2).2.evalSet S) ∧ ¬ badIncOut r
  have hbadIn_wit : ∀ r : Fin m, badIncIn r →
      ∃ i ∈ F_core,
        (P.inclusions[r.1]'r.2).1.evalBool (List.ofFn (sig i)) = true ∧
        (P.inclusions[r.1]'r.2).2.evalBool (List.ofFn (sig i)) = false := by
    intro r ⟨hns, hnout⟩
    rw [Set.not_subset] at hns
    obtain ⟨i, hi1, hi2⟩ := hns
    rw [hmem_T] at hi1 hi2
    have hfalse : (P.inclusions[r.1]'r.2).2.evalBool (List.ofFn (sig i)) = false :=
      Bool.eq_false_iff.mpr hi2
    have hmem : i ∈ F_core := by
      by_contra hnot
      exact hnout ⟨i, hnot, hi1, hfalse⟩
    exact ⟨i, hmem, hi1, hfalse⟩
  let badInSet : Finset (Fin m) := Finset.univ.filter fun r => badIncIn r
  let witIn (r : Fin m) : ℕ := if h : badIncIn r then (hbadIn_wit r h).choose else 0
  let F_inc : Finset ℕ := badInSet.image witIn
  have hF_inc_sub : F_inc ⊆ F_core := by
    intro i hi
    simp only [F_inc, Finset.mem_image, badInSet, Finset.mem_filter, Finset.mem_univ,
      true_and] at hi
    obtain ⟨r, hr, rfl⟩ := hi
    have : witIn r = (hbadIn_wit r hr).choose := by simp [witIn, hr]
    rw [this]; exact (hbadIn_wit r hr).choose_spec.1
  have hF_inc_card : F_inc.card ≤ m := by
    calc F_inc.card ≤ badInSet.card := Finset.card_image_le
      _ ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_card (Finset.filter_subset ..)
      _ = m := by simp
  -- Split `F_core` into `F_false` (`¬ sumFilter`) and `F_true` (`sumFilter`).
  let F_false : Finset ℕ := F_core.filter fun i => ¬ P.sumFilter.Holds (c₀ i)
  let F_true : Finset ℕ := F_core.filter fun i => P.sumFilter.Holds (c₀ i)
  let F_false_inc : Finset ℕ := F_inc.filter fun i => ¬ P.sumFilter.Holds (c₀ i)
  let F_true_inc : Finset ℕ := F_inc.filter fun i => P.sumFilter.Holds (c₀ i)
  have hFf_inc_sub : F_false_inc ⊆ F_false :=
    Finset.filter_subset_filter _ hF_inc_sub
  have hFt_inc_sub : F_true_inc ⊆ F_true :=
    Finset.filter_subset_filter _ hF_inc_sub
  -- Step A: Eisenbrand–Shmonin on `F_false \ F_false_inc` in dimension `q` (entry bound `1`).
  let cardInd (i : ℕ) : Fin q → ℕ := fun t =>
    if (P.cardExprs[t.1]'t.2).evalBool (List.ofFn (sig i)) then 1 else 0
  obtain ⟨F_false_car, cnt_car, hFf_car_sub, hFf_car_card, hFf_car_sum⟩ :=
    integer_caratheodory (M := 1) (F_false \ F_false_inc) cardInd
      (fun i _ t => by simp only [cardInd]; split_ifs <;> decide) (fun _ => 1)
  let falseSet : Finset ℕ := F_false_inc ∪ F_false_car
  let falseList : List ℕ := falseSet.toList
  have hfalseSet_sub : falseSet ⊆ F_false :=
    Finset.union_subset hFf_inc_sub (hFf_car_sub.trans Finset.sdiff_subset)
  have hfalse_disj : Disjoint F_false_inc F_false_car :=
    Finset.disjoint_of_subset_right hFf_car_sub Finset.disjoint_sdiff
  have hfalseLen_le : falseList.length ≤ caratheodoryBound q 1 + m := by
    rw [Finset.length_toList]
    calc falseSet.card ≤ F_false_inc.card + F_false_car.card := Finset.card_union_le ..
      _ ≤ F_inc.card + caratheodoryBound q 1 :=
          Nat.add_le_add (Finset.card_le_card (Finset.filter_subset ..)) hFf_car_card
      _ ≤ caratheodoryBound q 1 + m := by omega
  -- Step B: Eisenbrand–Shmonin on all periods across `F_true` in dimension `d` (entry bound `H`).
  let perPairs : Finset (ℕ × (Fin d → ℕ)) :=
    F_true.biUnion fun i => (perReg i).image fun p => (i, p)
  obtain ⟨perSurv, μSurv, hperSurv_sub, hperSurv_card, hperSurv_sum⟩ :=
    integer_caratheodory perPairs (fun ip => ip.2)
      (fun ip hip j => by
        obtain ⟨i, _, him⟩ := Finset.mem_biUnion.mp hip
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp him
        exact hperReg_bd i p hp j)
      (fun ip => μReg ip.1 ip.2)
  let perList : List (ℕ × (Fin d → ℕ)) := perSurv.toList
  have hperLen_le : perList.length ≤ caratheodoryBound d H := by
    rw [Finset.length_toList]; exact hperSurv_card
  have hper_mem_Ftrue : ∀ ip ∈ perSurv, ip.1 ∈ F_true ∧ ip.2 ∈ perReg ip.1 := by
    intro ip hip
    obtain ⟨i, hi, him⟩ := Finset.mem_biUnion.mp (hperSurv_sub hip)
    obtain ⟨p, hp, heq⟩ := Finset.mem_image.mp him
    cases heq
    exact ⟨hi, hp⟩
  -- Step C: Reserve bases `resSet` for `perSurv` + `F_true_inc`, reduce `F_true \ resSet`.
  let resSet : Finset ℕ := (perSurv.image Prod.fst) ∪ F_true_inc
  let resList : List ℕ := resSet.toList
  have hresSet_sub : resSet ⊆ F_true := by
    refine Finset.union_subset ?_ hFt_inc_sub
    intro i hi
    obtain ⟨ip, hip, rfl⟩ := Finset.mem_image.mp hi
    exact (hper_mem_Ftrue ip hip).1
  have hresLen_le : resList.length ≤ caratheodoryBound d H + m := by
    rw [Finset.length_toList]
    calc resSet.card ≤ (perSurv.image Prod.fst).card + F_true_inc.card := Finset.card_union_le ..
      _ ≤ perSurv.card + F_inc.card :=
          Nat.add_le_add Finset.card_image_le (Finset.card_le_card (Finset.filter_subset ..))
      _ ≤ caratheodoryBound d H + m := Nat.add_le_add hperSurv_card hF_inc_card
  let combVec (i : ℕ) : Fin (q + d) → ℕ := appendFin (cardInd i) (aReg i)
  obtain ⟨freeSet, lamFree, hfreeSet_sub, hfreeSet_card, hfreeSet_sum⟩ :=
    integer_caratheodory (M := H + 1) (F_true \ resSet) combVec
      (fun i _ idx => by
        simp only [combVec, appendFin_apply]
        split_ifs with h
        · simp only [cardInd]; split_ifs <;> omega
        · exact (haReg_bd i _).trans (Nat.le_succ H))
      (fun _ => 1)
  let freeList : List ℕ := freeSet.toList
  have hfreeLen_le : freeList.length ≤ caratheodoryBound (q + d) (H + 1) := by
    rw [Finset.length_toList]; exact hfreeSet_card
  -- Verify exact preservation of `cardVals` and `σ₀` by the reduced counts `(δ₀, λ₀, μ₀)`.
  let δ0_false (i : ℕ) : ℕ := if i ∈ F_false_car then cnt_car i else 0
  let cnt0_false (i : ℕ) : ℕ := (if i ∈ F_false_inc then 1 else 0) + δ0_false i
  have hcard_orig_eq : ∀ t : Fin q,
      ((P.cardExprs[t.1]'t.2).evalSet S).ncard =
        (∑ i ∈ falseSet, cnt0_false i * cardInd i t) +
        (∑ i ∈ resSet, cardInd i t) +
        (∑ i ∈ freeSet, lamFree i * cardInd i t) := by
    intro t
    have hfinT := hfin_cards (P.cardExprs[t.1]'t.2) (List.getElem_mem t.2)
    have hsubT : hfinT.toFinset ⊆ F_core := fun i hi => by
      have hiS : i ∈ (P.cardExprs[t.1]'t.2).evalSet S := hfinT.mem_toFinset.mp hi
      exact hcard_sub_core t i ((hmem_T _ i).mp hiS)
    have hncard_core : ((P.cardExprs[t.1]'t.2).evalSet S).ncard = ∑ i ∈ F_core, cardInd i t := by
      rw [Set.ncard_eq_toFinset_card _ hfinT]
      have hfilt : hfinT.toFinset = F_core.filter fun i =>
          (P.cardExprs[t.1]'t.2).evalBool (List.ofFn (sig i)) = true := by
        ext i
        simp only [Set.Finite.mem_toFinset, Finset.mem_filter]
        exact ⟨fun h => ⟨hcard_sub_core t i ((hmem_T _ i).mp h), (hmem_T _ i).mp h⟩,
          fun h => (hmem_T _ i).mpr h.2⟩
      rw [hfilt, Finset.card_filter]
    rw [hncard_core]
    have hsplit_core : ∑ i ∈ F_core, cardInd i t =
        (∑ i ∈ F_false, cardInd i t) + (∑ i ∈ F_true, cardInd i t) := by
      simpa [F_false, F_true, add_comm] using
        (Finset.sum_filter_add_sum_filter_not F_core (fun i => P.sumFilter.Holds (c₀ i))
          (fun i => cardInd i t)).symm
    have hfalse_part : ∑ i ∈ F_false, cardInd i t = ∑ i ∈ falseSet, cnt0_false i * cardInd i t := by
      have h1 : ∑ i ∈ F_false, cardInd i t =
          (∑ i ∈ F_false_inc, cardInd i t) + (∑ i ∈ F_false \ F_false_inc, cardInd i t) := by
        rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hFf_inc_sub]
      have h2 : ∑ i ∈ F_false \ F_false_inc, cardInd i t =
          ∑ i ∈ F_false_car, cnt_car i * cardInd i t := by
        simpa using (hFf_car_sum t).symm
      rw [h1, h2, Finset.sum_union hfalse_disj]
      congr 1
      · refine Finset.sum_congr rfl fun i hi => ?_
        have hnot : i ∉ F_false_car := Finset.disjoint_left.mp hfalse_disj hi
        simp [cnt0_false, δ0_false, hi, hnot]
      · refine Finset.sum_congr rfl fun i hi => ?_
        have hnot : i ∉ F_false_inc := Finset.disjoint_right.mp hfalse_disj hi
        simp [cnt0_false, δ0_false, hi, hnot]
    have htrue_part : ∑ i ∈ F_true, cardInd i t =
        (∑ i ∈ resSet, cardInd i t) + (∑ i ∈ freeSet, lamFree i * cardInd i t) := by
      have h1 : ∑ i ∈ F_true, cardInd i t =
          (∑ i ∈ resSet, cardInd i t) + (∑ i ∈ F_true \ resSet, cardInd i t) := by
        rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hresSet_sub]
      have h2 := hfreeSet_sum ⟨t.1, by omega⟩
      simp only [combVec, appendFin_apply, t.2, ↓reduceDIte, one_mul] at h2
      rw [h1, h2]
    rw [hsplit_core, hfalse_part, htrue_part, add_assoc]
  have hσ_orig_eq : ∀ j : Fin d,
      σ₀ j = (∑ i ∈ resSet, aReg i j) +
        (∑ ip ∈ perSurv, μSurv ip * ip.2 j) +
        (∑ i ∈ freeSet, lamFree i * aReg i j) := by
    intro j
    rw [hF_sum_eq j]
    have hsub_sum : F_sum ⊆ F_core := Finset.subset_union_left
    have hcore_sum : (∑ i ∈ F_sum, if P.sumFilter.Holds (c₀ i) then c₀ i j else 0) =
        ∑ i ∈ F_true, c₀ i j := by
      have h1 : (∑ i ∈ F_sum, if P.sumFilter.Holds (c₀ i) then c₀ i j else 0) =
          ∑ i ∈ F_core, if P.sumFilter.Holds (c₀ i) then c₀ i j else 0 := by
        refine Finset.sum_subset hsub_sum fun i _ hnot => ?_
        split_ifs with hsf
        · by_contra hne
          have hcne : c₀ i ≠ 0 := fun hz => hne (by rw [hz]; rfl)
          exact hnot (hF_sum_supp i hsf hcne)
        · rfl
      rw [h1, ← Finset.sum_filter]
    rw [hcore_sum]
    have hdecomp_sum : ∑ i ∈ F_true, c₀ i j =
        (∑ i ∈ F_true, aReg i j) + ∑ i ∈ F_true, ∑ p ∈ perReg i, μReg i p * p j := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => hc0_decomp i j
    have hbase_split : ∑ i ∈ F_true, aReg i j =
        (∑ i ∈ resSet, aReg i j) + ∑ i ∈ freeSet, lamFree i * aReg i j := by
      have h1 : ∑ i ∈ F_true, aReg i j =
          (∑ i ∈ resSet, aReg i j) + ∑ i ∈ F_true \ resSet, aReg i j := by
        rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hresSet_sub]
      have h2 := hfreeSet_sum ⟨q + j.1, by omega⟩
      have hnot : ¬ (q + j.1 < q) := by omega
      have hsub : (⟨q + j.1 - q, by omega⟩ : Fin d) = j := Fin.ext (by dsimp; omega)
      simp only [combVec, appendFin_apply, hnot, ↓reduceDIte, hsub, one_mul] at h2
      rw [h1, h2]
    have hper_eq : ∑ i ∈ F_true, ∑ p ∈ perReg i, μReg i p * p j =
        ∑ ip ∈ perSurv, μSurv ip * ip.2 j := by
      rw [hperSurv_sum j]
      rw [Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_image]
        intro p₁ _ p₂ _ heq
        exact congrArg Prod.snd heq
      · intro i₁ _ i₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro ip h1 h2
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨_, _, heq⟩ := Finset.mem_image.mp h2
        exact hne (congrArg Prod.fst heq).symm
    rw [hdecomp_sum, hbase_split, hper_eq]
    omega
  -- Extract a satisfying DNF branch `C_ba ∈ P.baFormula.dnfBranches` for `(cardVals₀, incVals₀, σ₀,
  -- ex₀)`.
  let incVal0 : Fin m → ℕ := fun r =>
    if (P.inclusions[r.1]'r.2).1.evalSet S ⊆ (P.inclusions[r.1]'r.2).2.evalSet S then 1 else 0
  let cardFn0 : Fin q → ℕ := fun t => ((P.cardExprs[t.1]'t.2).evalSet S).ncard
  have hba0_holds : P.baFormula.Holds (sumsBaInput cardFn0 incVal0 σ₀ ex₀) := by
    have hof : List.ofFn (sumsBaInput cardFn0 incVal0 σ₀ ex₀) =
        (P.cardExprs.map fun T => (T.evalSet S).ncard) ++
        (P.inclusions.map fun ef => if ef.1.evalSet S ⊆ ef.2.evalSet S then 1 else 0) ++
        List.ofFn σ₀ ++ List.ofFn ex₀ := by
      rw [sums_baInput_ofFn]
      have h1 : List.ofFn cardFn0 = P.cardExprs.map fun T => (T.evalSet S).ncard := by
        apply List.ext_getElem (by simp [q])
        intro i hi _; simp [cardFn0]
      have h2 : List.ofFn incVal0 =
          P.inclusions.map fun ef => if ef.1.evalSet S ⊆ ef.2.evalSet S then 1 else 0 := by
        apply List.ext_getElem (by simp [m])
        intro i hi _; simp [incVal0]
      rw [h1, h2]
    dsimp only at hba_eval
    rw [← hof, P.baFormula.eval_ofFn_iff] at hba_eval
    exact hba_eval
  obtain ⟨C_ba, hC_ba_mem, hC_ba_holds⟩ := (P.baFormula.holds_iff_exists_dnfBranch _).mp hba0_holds
  have hC_ba_len : C_ba.length ≤ L :=
    (P.baFormula.dnfBranches_length_le C_ba hC_ba_mem).trans hba_le
  set Cres := 2 * L * (4 * L + H.size + 6) + L
  have hresCard_le_Cres : resSet.card ≤ Cres := by
    have h1 := size_caratheodoryBound_le d H
    have h2 : 2 * d * (4 * d + H.size + 4) ≤ 2 * L * (4 * L + H.size + 6) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 2 hd_le) (by omega)
    have h3 : resSet.card ≤ caratheodoryBound d H + m := by
      simpa [resList, Finset.length_toList] using hresLen_le
    dsimp only [Cres]; omega
  let nf := falseList.length; let nfr := freeList.length
  let np := perList.length; let nr := C_ba.length
  set amax : ℕ := (3 * L + 2) * (2 ^ L + 1) * (Cres + L + 1) * (H + 1)
  set nCol : ℕ := nf + nfr + np + e + nr
  set Msol : ℕ := nCol * (nr * amax) ^ (2 * nr + 1)
  obtain ⟨δfStar, lamfStar, μpStar, exStar, hδf_bd, hlamf_bd, hμp_bd, hex_bd, hC_ba_star⟩ :=
    sums_papadimitriou_shrink C_ba cardInd aReg incVal0 F_false_inc falseSet resSet freeSet
      perSurv δ0_false lamFree μSurv ex₀ cardFn0 σ₀ H Cres Finset.subset_union_left
      (fun i t => by simp only [cardInd]; split_ifs <;> decide)
      (fun r => by simp only [incVal0]; split_ifs <;> decide)
      haReg_bd (fun ip hip j => hperReg_bd _ _ (hper_mem_Ftrue ip hip).2 j)
      ((Finset.card_le_card (Finset.filter_subset ..)).trans (hF_inc_card.trans hm_le))
      hresCard_le_Cres hcard_orig_eq hσ_orig_eq hC_ba_mem hC_ba_holds
  -- Assemble the compact certificate `(List.ofFn exStar, (infRegsStar, finRegsStar))`.
  let infListIdxs : List ℕ := infIdxs.toList
  let infRegsStar : List (List Bool × List ℕ) :=
    infListIdxs.map fun i => (List.ofFn (sig i), List.ofFn (vInf i))
  let falseRegsStar : List (List Bool × ℕ × List ℕ) :=
    (List.finRange nf).map fun i =>
      (List.ofFn (sig (falseList[i.1]'i.2)),
        (if falseList[i.1]'i.2 ∈ F_false_inc then 1 else 0) + δfStar i,
        List.ofFn (aReg (falseList[i.1]'i.2)))
  let resVecStar (i : ℕ) : Fin d → ℕ := fun j =>
    aReg i j +
      ∑ h : Fin np, if (perList[h.1]'h.2).1 = i then μpStar h * (perList[h.1]'h.2).2 j else 0
  let resRegsStar : List (List Bool × ℕ × List ℕ) :=
    resList.map fun i => (List.ofFn (sig i), 1, List.ofFn (resVecStar i))
  let freeRegsStar : List (List Bool × ℕ × List ℕ) :=
    (List.finRange nfr).map fun i =>
      (List.ofFn (sig (freeList[i.1]'i.2)), lamfStar i, List.ofFn (aReg (freeList[i.1]'i.2)))
  let finRegsStar : List (List Bool × ℕ × List ℕ) :=
    falseRegsStar ++ resRegsStar ++ freeRegsStar
  let cert : GenPowerSumsWitness := (List.ofFn exStar, (infRegsStar, finRegsStar))
  -- Realization properties of `aReg` and `resVecStar`.
  have haReg_real : ∀ i : ℕ,
      (P.sumFilter.Holds (aReg i) ↔ P.sumFilter.Holds (c₀ i)) ∧
      ∀ r : Fin k, (P.setInterps[r.1]'r.2).Holds (aReg i) ↔ sig i r = true := by
    intro i
    simpa using hreg_realize i 0
  have hresVec_real : ∀ i : ℕ,
      (P.sumFilter.Holds (resVecStar i) ↔ P.sumFilter.Holds (c₀ i)) ∧
      ∀ r : Fin k, (P.setInterps[r.1]'r.2).Holds (resVecStar i) ↔ sig i r = true := by
    intro i
    let α : (Fin d → ℕ) → ℕ := fun p =>
      ∑ h : Fin np, if (perList[h.1]'h.2).1 = i ∧ (perList[h.1]'h.2).2 = p then μpStar h else 0
    have heq : (fun j => aReg i j + ∑ p ∈ perReg i, α p * p j) = resVecStar i := by
      ext j
      simp only [resVecStar, α]
      congr 1
      have h1 : ∑ p ∈ perReg i,
          (∑ h : Fin np,
            if (perList[h.1]'h.2).1 = i ∧ (perList[h.1]'h.2).2 = p then μpStar h else 0) * p j =
          ∑ h : Fin np, ∑ p ∈ perReg i,
            (if (perList[h.1]'h.2).1 = i ∧ (perList[h.1]'h.2).2 = p then
              μpStar h * p j else 0) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun h _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun p _ => ?_
        split_ifs <;> simp
      rw [h1]
      refine Finset.sum_congr rfl fun h _ => ?_
      by_cases hi : (perList[h.1]'h.2).1 = i
      · have hmem : perList[h.1]'h.2 ∈ perSurv := Finset.mem_toList.mp (List.getElem_mem h.2)
        have hp_mem : (perList[h.1]'h.2).2 ∈ perReg i := hi ▸ (hper_mem_Ftrue _ hmem).2
        rw [Finset.sum_eq_single (perList[h.1]'h.2).2]
        · simp [hi]
        · intro p _ hne; simp [hi, hne.symm]
        · intro hnot; exact absurd hp_mem hnot
      · simp [hi]
    simpa [heq] using hreg_realize i α
  have hcheckSig_of : ∀ (i : ℕ) (v : Fin d → ℕ),
      (∀ r : Fin k, (P.setInterps[r.1]'r.2).Holds v ↔ sig i r = true) →
      checkRegionSig d P.setInterps [] (List.ofFn (sig i)) (List.ofFn v) = true := by
    intro i v hv
    rw [checkRegionSig_eq_true_iff]
    refine ⟨⟨by simp [k], by simp⟩, fun θr hθr => ?_⟩
    obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hθr
    simp only [List.length_zipIdx] at hidx
    have hidx' : idx < k := hidx
    simp only [List.getElem_zipIdx, Nat.zero_add] at hget
    subst hget
    simp only [List.append_nil]
    rw [List.getD_eq_getElem _ _ (by simp [hidx']), List.getElem_ofFn]
    have hiff := ((P.setInterps[idx]'hidx').eval_ofFn_iff v).trans (hv ⟨idx, hidx'⟩)
    cases hs : sig i ⟨idx, hidx'⟩ <;> simp_all
  refine ⟨cert, ?_, ?_⟩
  · -- 1. Verify `checkGenPowerSums (P, cert) = true`.
    rw [checkGenPowerSums_eq_true_iff]
    dsimp only [cert]
    refine ⟨⟨⟨⟨by simp, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · -- `infRegsStar ≠ []`
      simp only [infRegsStar, ne_eq, List.map_eq_nil_iff, infListIdxs, Finset.toList_eq_nil]
      exact hinfIdxs_ne.ne_empty
    · -- `infRegsStar` conditions
      intro r hr
      simp only [infRegsStar, List.mem_map] at hr
      obtain ⟨i, hi, rfl⟩ := hr
      have hi_out : i ∉ F_core := hinfIdxs_out i (Finset.mem_toList.mp hi)
      obtain ⟨_, hreal, hzero⟩ := hvInf_props i hi_out
      refine ⟨⟨hcheckSig_of i (vInf i) hreal, fun T hT => ?_⟩, ?_⟩
      · simp [(hout_core i hi_out).1 T hT]
      · simp only [Bool.or_eq_true, Bool.not_eq_true', List.all_eq_true, decide_eq_true_eq]
        by_cases hsf : P.sumFilter.Holds (vInf i)
        · right
          intro v hv
          obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hv
          rw [hzero hsf]; rfl
        · left
          exact Bool.eq_false_iff.mpr (mt (P.sumFilter.eval_ofFn_iff _).mp hsf)
    · -- `finRegsStar` region-signature checks
      intro reg hreg
      simp only [finRegsStar, List.mem_append] at hreg
      rcases hreg with (hf | hres) | hfr
      · simp only [falseRegsStar, List.mem_map] at hf
        obtain ⟨i, _, rfl⟩ := hf
        exact hcheckSig_of _ _ (haReg_real _).2
      · simp only [resRegsStar, List.mem_map] at hres
        obtain ⟨i, _, rfl⟩ := hres
        exact hcheckSig_of _ _ (hresVec_real _).2
      · simp only [freeRegsStar, List.mem_map] at hfr
        obtain ⟨i, _, rfl⟩ := hfr
        exact hcheckSig_of _ _ (haReg_real _).2
    · -- `baFormula` evaluation matches `Amat *ᵥ zStar = bvec`!
      let cardStar : Fin q → ℕ := fun t =>
        (∑ i : Fin nf, ((if falseList[i.1]'i.2 ∈ F_false_inc then 1 else 0) + δfStar i) *
            cardInd (falseList[i.1]'i.2) t) +
        (∑ i ∈ resSet, cardInd i t) +
        (∑ i : Fin nfr, lamfStar i * cardInd (freeList[i.1]'i.2) t)
      let sumStar : Fin d → ℕ := fun j =>
        (∑ i ∈ resSet, aReg i j) +
        (∑ h : Fin np, μpStar h * (perList[h.1]'h.2).2 j) +
        (∑ i : Fin nfr, lamfStar i * aReg (freeList[i.1]'i.2) j)
      have hcardList : (P.cardExprs.map fun T =>
          (finRegsStar.map fun reg => if T.evalBool reg.1 then reg.2.1 else 0).sum) =
          List.ofFn cardStar := by
        apply List.ext_getElem (by simp [q])
        intro t ht _
        have ht' : t < q := by simpa [q] using ht
        simp only [List.getElem_map, List.getElem_ofFn, finRegsStar, List.map_append,
          List.sum_append]
        have hf1 : (falseRegsStar.map fun reg =>
            if (P.cardExprs[t]'ht').evalBool reg.1 then reg.2.1 else 0).sum =
            ∑ i : Fin nf, ((if falseList[i.1]'i.2 ∈ F_false_inc then 1 else 0) + δfStar i) *
              cardInd (falseList[i.1]'i.2) ⟨t, ht'⟩ := by
          simp only [falseRegsStar, List.map_map, Function.comp_def, Fin.sum_univ_def]
          congr 1; refine List.map_congr_left fun i _ => ?_
          simp only [cardInd]; split_ifs <;> simp
        have hf2 : (resRegsStar.map fun reg =>
            if (P.cardExprs[t]'ht').evalBool reg.1 then reg.2.1 else 0).sum =
            ∑ i ∈ resSet, cardInd i ⟨t, ht'⟩ := by
          rw [← Finset.toList_toFinset resSet, List.sum_toFinset _ resSet.nodup_toList]
          simp only [resRegsStar, List.map_map, Function.comp_def, resList]
          rfl
        have hf3 : (freeRegsStar.map fun reg =>
            if (P.cardExprs[t]'ht').evalBool reg.1 then reg.2.1 else 0).sum =
            ∑ i : Fin nfr, lamfStar i * cardInd (freeList[i.1]'i.2) ⟨t, ht'⟩ := by
          simp only [freeRegsStar, List.map_map, Function.comp_def, Fin.sum_univ_def]
          congr 1; refine List.map_congr_left fun i _ => ?_
          simp only [cardInd]; split_ifs <;> simp
        rw [hf1, hf2, hf3]
      have hincList : (P.inclusions.map fun ef =>
          if infRegsStar.any (fun r => ef.1.evalBool r.1 && !(ef.2.evalBool r.1)) ||
              finRegsStar.any (fun reg =>
                decide (0 < reg.2.1) && ef.1.evalBool reg.1 && !(ef.2.evalBool reg.1))
          then 0 else 1) = List.ofFn incVal0 := by
        apply List.ext_getElem (by simp [m])
        intro r hr _
        have hr' : r < m := by simpa [m] using hr
        simp only [List.getElem_map, List.getElem_ofFn, incVal0]
        by_cases hsub : (P.inclusions[r]'hr').1.evalSet S ⊆ (P.inclusions[r]'hr').2.evalSet S
        · have hno : (infRegsStar.any (fun r' => (P.inclusions[r]'hr').1.evalBool r'.1 &&
              !((P.inclusions[r]'hr').2.evalBool r'.1)) ||
            finRegsStar.any (fun reg => decide (0 < reg.2.1) &&
              (P.inclusions[r]'hr').1.evalBool reg.1 &&
              !((P.inclusions[r]'hr').2.evalBool reg.1))) = false := by
            rw [Bool.eq_false_iff]
            simp only [ne_eq, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true,
              Bool.not_eq_true', decide_eq_true_eq]
            have hsig_ok : ∀ i : ℕ,
                (P.inclusions[r]'hr').1.evalBool (List.ofFn (sig i)) = true →
                (P.inclusions[r]'hr').2.evalBool (List.ofFn (sig i)) = false → False :=
                  fun i h1 h2 => by
              have hi2 := (hmem_T _ i).mp (hsub ((hmem_T _ i).mpr h1))
              simp [h2] at hi2
            rintro (⟨r', hr', h1, h2⟩ | ⟨reg, hreg, ⟨_, h1⟩, h2⟩)
            · simp only [infRegsStar, List.mem_map] at hr'
              obtain ⟨i, _, rfl⟩ := hr'
              exact hsig_ok i h1 h2
            · simp only [finRegsStar, List.mem_append] at hreg
              rcases hreg with (hf | hres) | hfr
              · simp only [falseRegsStar, List.mem_map] at hf
                obtain ⟨i, _, rfl⟩ := hf; exact hsig_ok _ h1 h2
              · simp only [resRegsStar, List.mem_map] at hres
                obtain ⟨i, _, rfl⟩ := hres; exact hsig_ok _ h1 h2
              · simp only [freeRegsStar, List.mem_map] at hfr
                obtain ⟨i, _, rfl⟩ := hfr; exact hsig_ok _ h1 h2
          simp [hsub, hno]
        · have hyes : (infRegsStar.any (fun r' => (P.inclusions[r]'hr').1.evalBool r'.1 &&
              !((P.inclusions[r]'hr').2.evalBool r'.1)) ||
            finRegsStar.any (fun reg => decide (0 < reg.2.1) &&
              (P.inclusions[r]'hr').1.evalBool reg.1 &&
              !((P.inclusions[r]'hr').2.evalBool reg.1))) = true := by
            simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true',
              decide_eq_true_eq]
            by_cases hout : badIncOut ⟨r, hr'⟩
            · left
              have hmem_inf : witOut ⟨r, hr'⟩ ∈ infIdxs :=
                Finset.mem_insert_of_mem (Finset.mem_image.mpr
                  ⟨⟨r, hr'⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hout⟩, rfl⟩)
              refine ⟨(List.ofFn (sig (witOut ⟨r, hr'⟩)), List.ofFn (vInf (witOut ⟨r, hr'⟩))),
                List.mem_map.mpr ⟨_, Finset.mem_toList.mpr hmem_inf, rfl⟩, ?_⟩
              have hw : witOut ⟨r, hr'⟩ = hout.choose := by simp [witOut, hout]
              rw [hw]; exact hout.choose_spec.2
            · right
              have hin : badIncIn ⟨r, hr'⟩ := ⟨hsub, hout⟩
              have hw : witIn ⟨r, hr'⟩ = (hbadIn_wit ⟨r, hr'⟩ hin).choose := by simp [witIn, hin]
              have hspec := (hbadIn_wit ⟨r, hr'⟩ hin).choose_spec
              have hmem_inc : witIn ⟨r, hr'⟩ ∈ F_inc :=
                Finset.mem_image.mpr ⟨⟨r, hr'⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hin⟩, rfl⟩
              by_cases hsf : P.sumFilter.Holds (c₀ (witIn ⟨r, hr'⟩))
              · have hmem_res : witIn ⟨r, hr'⟩ ∈ resSet :=
                  Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hmem_inc, hsf⟩)
                refine ⟨(List.ofFn (sig (witIn ⟨r, hr'⟩)), 1, List.ofFn (resVecStar (witIn ⟨r,
                  hr'⟩))),
                  List.mem_append_left _ (List.mem_append_right _
                    (List.mem_map.mpr ⟨_, Finset.mem_toList.mpr hmem_res, rfl⟩)), ?_⟩
                rw [hw]; exact ⟨⟨Nat.zero_lt_one, hspec.2.1⟩, hspec.2.2⟩
              · have hmem_finc : witIn ⟨r, hr'⟩ ∈ F_false_inc :=
                  Finset.mem_filter.mpr ⟨hmem_inc, hsf⟩
                have hmem_flist : witIn ⟨r, hr'⟩ ∈ falseList :=
                  Finset.mem_toList.mpr (Finset.mem_union_left _ hmem_finc)
                obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hmem_flist
                refine ⟨(List.ofFn (sig (falseList[idx]'hidx)),
                    (if falseList[idx]'hidx ∈ F_false_inc then 1 else 0) + δfStar ⟨idx, hidx⟩,
                    List.ofFn (aReg (falseList[idx]'hidx))),
                  List.mem_append_left _ (List.mem_append_left _
                    (List.mem_map.mpr ⟨⟨idx, hidx⟩, List.mem_finRange _, rfl⟩)), ?_⟩
                rw [hget]
                refine ⟨⟨by simp [hmem_finc], ?_⟩,
                  ?_⟩ <;> [exact hw ▸ hspec.2.1; exact hw ▸ hspec.2.2]
          simp [hsub, hyes]
      have hsumList : ((List.range d).map fun j =>
          (finRegsStar.map fun reg =>
            if P.sumFilter.eval reg.2.2 then reg.2.1 * reg.2.2.getD j 0 else 0).sum) =
          List.ofFn sumStar := by
        apply List.ext_getElem (by simp [d])
        intro j hj _
        have hj' : j < d := by simpa [d] using hj
        simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, finRegsStar,
          List.map_append, List.sum_append]
        have hf1 : (falseRegsStar.map fun reg =>
            if P.sumFilter.eval reg.2.2 then reg.2.1 * reg.2.2.getD j 0 else 0).sum = 0 := by
          refine List.sum_eq_zero fun v hv => ?_
          simp only [List.mem_map, falseRegsStar] at hv
          obtain ⟨_, ⟨i, _, rfl⟩, rfl⟩ := hv
          have hmem : falseList[i.1]'i.2 ∈ F_false :=
            hfalseSet_sub (Finset.mem_toList.mp (List.getElem_mem i.2))
          have hns : ¬ P.sumFilter.Holds (c₀ (falseList[i.1]'i.2)) := (Finset.mem_filter.mp hmem).2
          have hna : ¬ P.sumFilter.Holds (aReg (falseList[i.1]'i.2)) :=
            mt (haReg_real _).1.mp hns
          have hfalse : P.sumFilter.eval (List.ofFn (aReg (falseList[i.1]'i.2))) = false :=
            Bool.eq_false_iff.mpr (mt (P.sumFilter.eval_ofFn_iff _).mp hna)
          simp [hfalse]
        have hf2 : (resRegsStar.map fun reg =>
            if P.sumFilter.eval reg.2.2 then reg.2.1 * reg.2.2.getD j 0 else 0).sum =
            (∑ i ∈ resSet, aReg i ⟨j, hj'⟩) +
              ∑ h : Fin np, μpStar h * (perList[h.1]'h.2).2 ⟨j, hj'⟩ := by
          have hmap : (resRegsStar.map fun reg =>
              if P.sumFilter.eval reg.2.2 then reg.2.1 * reg.2.2.getD j 0 else 0).sum =
              ∑ i ∈ resSet, resVecStar i ⟨j, hj'⟩ := by
            rw [← Finset.toList_toFinset resSet, List.sum_toFinset _ resSet.nodup_toList]
            simp only [resRegsStar, List.map_map, Function.comp_def, resList]
            congr 1; refine List.map_congr_left fun i hi => ?_
            have hft : P.sumFilter.Holds (c₀ i) :=
              (Finset.mem_filter.mp (hresSet_sub (Finset.mem_toList.mp hi))).2
            have hrv : P.sumFilter.Holds (resVecStar i) := (hresVec_real i).1.mpr hft
            have htr : P.sumFilter.eval (List.ofFn (resVecStar i)) = true :=
              (P.sumFilter.eval_ofFn_iff _).mpr hrv
            rw [htr, List.getD_eq_getElem _ _ (by simp [hj']), List.getElem_ofFn]
            simp
          rw [hmap]
          simp only [resVecStar, Finset.sum_add_distrib]
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun h _ => ?_
          have hmem : (perList[h.1]'h.2).1 ∈ resSet :=
            Finset.mem_union_left _ (Finset.mem_image.mpr
              ⟨perList[h.1]'h.2, Finset.mem_toList.mp (List.getElem_mem h.2), rfl⟩)
          rw [Finset.sum_eq_single (perList[h.1]'h.2).1]
          · simp
          · intro i _ hne; simp [hne.symm]
          · intro hnot; exact absurd hmem hnot
        have hf3 : (freeRegsStar.map fun reg =>
            if P.sumFilter.eval reg.2.2 then reg.2.1 * reg.2.2.getD j 0 else 0).sum =
            ∑ i : Fin nfr, lamfStar i * aReg (freeList[i.1]'i.2) ⟨j, hj'⟩ := by
          simp only [freeRegsStar, List.map_map, Function.comp_def, Fin.sum_univ_def]
          congr 1; refine List.map_congr_left fun i _ => ?_
          have hmem : freeList[i.1]'i.2 ∈ F_true :=
            Finset.sdiff_subset (hfreeSet_sub (Finset.mem_toList.mp (List.getElem_mem i.2)))
          have hft : P.sumFilter.Holds (c₀ (freeList[i.1]'i.2)) := (Finset.mem_filter.mp hmem).2
          have ha : P.sumFilter.Holds (aReg (freeList[i.1]'i.2)) := (haReg_real _).1.mpr hft
          have htr : P.sumFilter.eval (List.ofFn (aReg (freeList[i.1]'i.2))) = true :=
            (P.sumFilter.eval_ofFn_iff _).mpr ha
          rw [htr, List.getD_eq_getElem _ _ (by simp [hj']), List.getElem_ofFn]
          simp
        rw [hf1, zero_add, hf2, hf3]
      rw [hcardList, hincList, hsumList, ← sums_baInput_ofFn, P.baFormula.eval_ofFn_iff,
        P.baFormula.holds_iff_exists_dnfBranch]
      exact ⟨C_ba, hC_ba_mem, hC_ba_star⟩
  · -- 2. Polynomial witness size bound via `sums_witness_size_bound`.
    refine sums_witness_size_bound (nf := nf) (nfr := nfr) (np := np) (nres := resList.length)
      (nr := nr) (Cres := Cres) (H := H) (Msol := Msol) rfl rfl rfl
      hfalseLen_le hperLen_le (by simpa [resList, Finset.length_toList] using hresCard_le_Cres)
      hfreeLen_le hC_ba_len hex_bd
      (by simpa [infRegsStar, infListIdxs, Finset.length_toList] using hinfIdxs_card)
      (fun r hr => by
        simp only [infRegsStar, List.mem_map] at hr
        obtain ⟨i, hi, rfl⟩ := hr
        refine ⟨by simp [k], by simp [d], fun x hx => ?_⟩
        obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx
        exact (hvInf_props i (hinfIdxs_out i (Finset.mem_toList.mp hi))).1 j)
      (by simp [finRegsStar, falseRegsStar, resRegsStar, freeRegsStar, nf, nfr]; omega)
      fun reg hreg => by
        simp only [finRegsStar, List.mem_append] at hreg
        rcases hreg with (hf | hres) | hfr
        · simp only [falseRegsStar, List.mem_map] at hf
          obtain ⟨i, _, rfl⟩ := hf
          refine ⟨by simp [k], by
            have hbi : δfStar i ≤ Msol := hδf_bd i
            dsimp only; split_ifs <;> omega, by simp [d], fun x hx => ?_⟩
          obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx
          exact (haReg_bd _ j).trans (Nat.le_add_right H _)
        · simp only [resRegsStar, List.mem_map] at hres
          obtain ⟨i, _, rfl⟩ := hres
          refine ⟨by simp [k], Nat.le_add_right 1 Msol, by simp [d], fun x hx => ?_⟩
          obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx
          simp only [resVecStar]
          apply Nat.add_le_add (haReg_bd i j)
          calc ∑ h : Fin np,
                (if (perList[h.1]'h.2).1 = i then μpStar h * (perList[h.1]'h.2).2 j else 0)
              ≤ ∑ _h : Fin np, Msol * H := Finset.sum_le_sum fun h _ => by
                split_ifs
                · have hmem : perList[h.1]'h.2 ∈ perSurv :=
                    Finset.mem_toList.mp (List.getElem_mem h.2)
                  exact Nat.mul_le_mul (hμp_bd h)
                    (hperReg_bd _ _ (hper_mem_Ftrue _ hmem).2 j)
                · exact Nat.zero_le _
            _ = np * (Msol * H) := by simp
        · simp only [freeRegsStar, List.mem_map] at hfr
          obtain ⟨i, _, rfl⟩ := hfr
          refine ⟨by simp [k], (hlamf_bd i).trans (Nat.le_add_left _ 1), by simp [d],
            fun x hx => ?_⟩
          obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx
          exact (haReg_bd _ j).trans (Nat.le_add_right H _)

/-- **Main Theorem (Abstract `main.tex:85` and Section 4 `main.tex:176-257`)**:
The satisfiability problem for the theory of generalised powers with sums (quantifier-free
Presburger set and multiset interpretations, Boolean algebra with cardinalities and linear
arithmetic constraints on sums and cardinalities) is in `NP`. -/
theorem genPowerSums_mem_NP : GenPowerSumsSat ∈ NP encGenPowerSums :=
  mem_NP_of_check decGenPowerSumsWitness computableInPolyTime_checkGenPowerSums
    (fun _ _ h => checkGenPowerSums_sound h) (fun _ h => exists_checkGenPowerSums h)

end

end Papers.arxiv_2311_06582
