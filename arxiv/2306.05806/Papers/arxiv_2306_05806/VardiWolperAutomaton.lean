module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Zimmermann, "Robust Probabilistic
   Temporal Logics", arXiv:2306.05806, https://arxiv.org/abs/2306.05806. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2306_05806/README.md.
-/

public import Papers.arxiv_2306_05806.Logics
public import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Bitwise

/-!
# Separated Vardi–Wolper Unambiguous Büchi Automaton on Formula DAGs

This module constructs the separated (reverse-deterministic, unambiguous) generalized Büchi
automaton for a prefix of a `PCTL*(◇,□)` formula DAG (`nodes[0..k-1]`) over a finite DTMC `M`,
together with its product transition matrix `vwProdMat` on `Fin n × (Fin k → Bool)`.

## Main definitions

* `vwEquiv`: bit-packing bijection `Fin (n * 2 ^ k) ≃ Fin n × (Fin k → Bool)`.
* `vwIsAtom`, `vwIsStep`, `vwPrevAtom`: atom consistency, one-step transition, and unique
  reverse-deterministic predecessor.
* `vwTruthAt`, `vwAccAt`, `vwAccepts`, `vwAccSet`: canonical path truth vector and generalized
  Büchi acceptance condition.
* `vwProdMat`, `vwProbVec`: product Markov sub-stochastic matrix and exact path probability vector.

## Main results

* `vwIsAtom_and_vwIsStep_iff_eq_prevAtom`: reverse determinism of the Vardi–Wolper automaton.
* `vw_unique_accepting_run`: separation / unambiguity (every path has a unique accepting run).
* `vwProdMat_pow_colSum_le`: uniform column-sum bound on all powers of `vwProdMat`.
* `vwProdMat_mulVec_vwProbVec`: harmonic invariance `vwProdMat *ᵥ vwProbVec = vwProbVec`.
* `prob_unfoldPath_eq_sum_vwProbVec`: exact expression for `M.prob s {π | Φ.Sat M π}`.
-/

public section

namespace Papers.arxiv_2306_05806

open MeasureTheory Finset

/-! ### Bit-Packing Bijection `Fin (n * 2 ^ k) ≃ Fin n × (Fin k → Bool)` -/

/-- Decode the low `k` bits of a natural number `m` as a Boolean vector `Fin k → Bool`. -/
@[expose] def natBitVec (k m : ℕ) : Fin k → Bool :=
  fun j => Nat.testBit m j.1

theorem natBitVec_apply (k m : ℕ) (j : Fin k) : natBitVec k m j = Nat.testBit m j.1 := rfl

/-- Encode a Boolean vector `a : Fin k → Bool` as a natural number `< 2 ^ k`. -/
@[expose] def bitVecNat (k : ℕ) (a : Fin k → Bool) : ℕ :=
  ∑ j : Fin k, if a j then 2 ^ j.1 else 0

theorem natBitVec_eq_decide_div_mod (k m : ℕ) (j : Fin k) :
    natBitVec k m j = decide ((m / 2 ^ j.1) % 2 = 1) := by
  simp only [natBitVec, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two]
  have hlt : (m / 2 ^ j.1) % 2 < 2 := Nat.mod_lt _ (by omega)
  cases h : (m / 2 ^ j.1) % 2 with
  | zero => decide
  | succ r =>
    have hr : r = 0 := by omega
    subst hr
    decide

theorem bitVecNat_lt (k : ℕ) (a : Fin k → Bool) : bitVecNat k a < 2 ^ k := by
  induction k with
  | zero => simp [bitVecNat]
  | succ k ih =>
    unfold bitVecNat
    rw [Fin.sum_univ_castSucc]
    have hprev : bitVecNat k (fun j : Fin k => a j.castSucc) < 2 ^ k := ih _
    have hlast : (if a (Fin.last k) then 2 ^ (Fin.last k).1 else 0) ≤ 2 ^ k := by
      simp only [Fin.val_last]
      split_ifs <;> omega
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ]; omega
    unfold bitVecNat at hprev
    simp only [Fin.val_castSucc] at hprev ⊢
    omega

theorem testBit_bitVecNat (k : ℕ) (a : Fin k → Bool) (j : ℕ) :
    Nat.testBit (bitVecNat k a) j = if h : j < k then a ⟨j, h⟩ else false := by
  induction k generalizing j with
  | zero => simp [bitVecNat]
  | succ k ih =>
    have hsum : bitVecNat (k + 1) a =
        bitVecNat k (fun i : Fin k => a i.castSucc) + if a (Fin.last k) then 2 ^ k else 0 := by
      unfold bitVecNat
      rw [Fin.sum_univ_castSucc]
      simp [Fin.val_last]
    rw [hsum]
    have hprev_lt : bitVecNat k (fun i : Fin k => a i.castSucc) < 2 ^ k := bitVecNat_lt k _
    by_cases hjk : j < k
    · have hjk1 : j < k + 1 := by omega
      simp only [hjk1, ↓reduceDIte]
      have hdiv :
          (bitVecNat k (fun i : Fin k => a i.castSucc) + if a (Fin.last k) then 2 ^ k else 0) /
            2 ^ j =
          bitVecNat k (fun i : Fin k => a i.castSucc) / 2 ^ j +
            (if a (Fin.last k) then 2 ^ (k - j) else 0) := by
        split_ifs with ha
        · have hpow : 2 ^ k = 2 ^ j * 2 ^ (k - j) := by
            rw [← pow_add, Nat.add_sub_cancel' hjk.le]
          rw [hpow, Nat.add_mul_div_left _ _ (Nat.two_pow_pos j)]
        · simp
      have hmod :
          ((bitVecNat k (fun i : Fin k => a i.castSucc) + if a (Fin.last k) then 2 ^ k else 0) /
            2 ^ j) % 2 =
          (bitVecNat k (fun i : Fin k => a i.castSucc) / 2 ^ j) % 2 := by
        rw [hdiv]
        split_ifs with ha
        · have h2dvd : 2 ∣ 2 ^ (k - j) := by
            obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (show k - j ≠ 0 by omega)
            rw [hd, pow_succ']
            exact dvd_mul_right 2 _
          obtain ⟨q, hq⟩ := h2dvd
          rw [hq, Nat.add_mul_mod_self_left]
        · simp
      have htb :
          Nat.testBit
            (bitVecNat k (fun i : Fin k => a i.castSucc) + if a (Fin.last k) then 2 ^ k else 0) j =
          Nat.testBit (bitVecNat k (fun i : Fin k => a i.castSucc)) j := by
        simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two, hmod]
      rw [htb, ih]
      simp [hjk]
    · by_cases hjeq : j = k
      · subst hjeq
        have hjk1 : j < j + 1 := Nat.lt_succ_self j
        simp only [hjk1, ↓reduceDIte]
        have hdiv :
            (bitVecNat j (fun i : Fin j => a i.castSucc) + if a (Fin.last j) then 2 ^ j else 0) /
              2 ^ j =
            if a (Fin.last j) then 1 else 0 := by
          split_ifs with ha
          · rw [Nat.add_div_right _ (Nat.two_pow_pos j), Nat.div_eq_of_lt hprev_lt]
          · rw [Nat.add_zero, Nat.div_eq_of_lt hprev_lt]
        simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two, hdiv]
        rw [show (⟨j, hjk1⟩ : Fin (j + 1)) = Fin.last j from rfl]
        cases ha : a (Fin.last j) <;> decide
      · have hgt : k < j := by omega
        have hnot : ¬ j < k + 1 := by omega
        simp only [hnot, ↓reduceDIte]
        have hlt_tot :
            bitVecNat k (fun i : Fin k => a i.castSucc) + (if a (Fin.last k) then 2 ^ k else 0) <
              2 ^ j := by
          have h2le : 2 ^ (k + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) (by omega)
          have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ]; omega
          split_ifs <;> omega
        rw [Nat.testBit_lt_two_pow hlt_tot]

theorem natBitVec_bitVecNat (k : ℕ) (a : Fin k → Bool) :
    natBitVec k (bitVecNat k a) = a := by
  ext j
  simp [natBitVec, testBit_bitVecNat, j.2]

theorem bitVecNat_natBitVec (k m : ℕ) : bitVecNat k (natBitVec k m) = m % 2 ^ k := by
  induction k with
  | zero => simp [bitVecNat, Nat.mod_one]
  | succ k ih =>
    have hsum : bitVecNat (k + 1) (natBitVec (k + 1) m) =
        bitVecNat k (natBitVec k m) + if Nat.testBit m k then 2 ^ k else 0 := by
      unfold bitVecNat natBitVec
      rw [Fin.sum_univ_castSucc]
      simp [Fin.val_last]
    rw [hsum, ih]
    have hmod_split : m % 2 ^ (k + 1) = m % 2 ^ k + ((m / 2 ^ k) % 2) * 2 ^ k := by
      have h1 : 2 ^ (k + 1) * (m / 2 ^ (k + 1)) + m % 2 ^ (k + 1) = m :=
        Nat.div_add_mod m (2 ^ (k + 1))
      have h2 : 2 * ((m / 2 ^ k) / 2) + (m / 2 ^ k) % 2 = m / 2 ^ k :=
        Nat.div_add_mod (m / 2 ^ k) 2
      have h3 : 2 ^ k * (m / 2 ^ k) + m % 2 ^ k = m := Nat.div_add_mod m (2 ^ k)
      have hdiv : m / 2 ^ (k + 1) = (m / 2 ^ k) / 2 := by
        rw [pow_succ, Nat.div_div_eq_div_mul]
      have hpow : 2 ^ (k + 1) = 2 ^ k * 2 := pow_succ 2 k
      rw [hdiv] at h1
      rw [hpow] at h1 ⊢
      have h4 : 2 ^ k * 2 * ((m / 2 ^ k) / 2) = 2 ^ k * (2 * ((m / 2 ^ k) / 2)) := by ring
      rw [h4] at h1
      have h5 := congrArg (2 ^ k * ·) h2
      linarith
    rw [hmod_split]
    have htb : Nat.testBit m k = decide ((m / 2 ^ k) % 2 = 1) := by
      simpa [natBitVec] using natBitVec_eq_decide_div_mod (k + 1) m (Fin.last k)
    rw [htb]
    have hlt2 : (m / 2 ^ k) % 2 < 2 := Nat.mod_lt _ (by omega)
    cases h : (m / 2 ^ k) % 2 with
    | zero => simp
    | succ r =>
      have hr : r = 0 := by omega
      subst hr
      simp

/-- Bijection between packed indices `Fin (n * 2 ^ k)` and product states `Fin n × (Fin k → Bool)`.
-/
@[expose] def vwEquiv (n k : ℕ) : Fin (n * 2 ^ k) ≃ Fin n × (Fin k → Bool) where
  toFun u :=
    (⟨u.1 / 2 ^ k, Nat.div_lt_of_lt_mul (mul_comm n (2 ^ k) ▸ u.2)⟩,
      natBitVec k (u.1 % 2 ^ k))
  invFun p :=
    ⟨p.1.1 * 2 ^ k + bitVecNat k p.2, by
      have h1 := bitVecNat_lt k p.2
      have h2 : (p.1.1 + 1) * 2 ^ k ≤ n * 2 ^ k := Nat.mul_le_mul_right _ p.1.2
      nlinarith⟩
  left_inv u := by
    ext
    dsimp only
    rw [bitVecNat_natBitVec, Nat.mod_mod]
    have hdm := Nat.div_add_mod u.1 (2 ^ k)
    rw [mul_comm] at hdm
    exact hdm
  right_inv p := by
    have hlt := bitVecNat_lt k p.2
    refine Prod.ext ?_ ?_
    · ext
      dsimp only
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos k), Nat.div_eq_of_lt hlt,
        Nat.zero_add]
    · dsimp only
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
      exact natBitVec_bitVecNat k p.2

theorem vwEquiv_fst_val (n k : ℕ) (u : Fin (n * 2 ^ k)) : (vwEquiv n k u).1.1 = u.1 / 2 ^ k := rfl

theorem vwEquiv_snd (n k : ℕ) (u : Fin (n * 2 ^ k)) :
    (vwEquiv n k u).2 = natBitVec k (u.1 % 2 ^ k) := rfl

/-! ### Vardi–Wolper Atom, Step, Reverse Determinism, and Acceptance -/

/-- Local atom consistency check at node `j < k` for state `s` and truth vector `a`. -/
@[expose] def vwIsAtomAt {n : ℕ} (nodes : List StarDAGNode) (stateVal : ℕ → Fin n → Bool) (k : ℕ)
    (s : Fin n) (a : Fin k → Bool) (j : Fin k) : Bool :=
  match nodes.getD j.1 (.stateAtom 0) with
  | .stateAtom _ | .stateNeg _ | .stateAnd _ _ | .stateOr _ _ | .stateImp _ _
  | .stateProb _ _ _ => a j == false
  | .pathOfState i => a j == stateVal i s
  | .pathNeg i => if h : i < k then a j == !(a ⟨i, h⟩) else a j == false
  | .pathAnd i₁ i₂ =>
      if h : i₁ < k ∧ i₂ < k then a j == (a ⟨i₁, h.1⟩ && a ⟨i₂, h.2⟩) else a j == false
  | .pathOr i₁ i₂ =>
      if h : i₁ < k ∧ i₂ < k then a j == (a ⟨i₁, h.1⟩ || a ⟨i₂, h.2⟩) else a j == false
  | .pathImp i₁ i₂ =>
      if h : i₁ < k ∧ i₂ < k then a j == (!(a ⟨i₁, h.1⟩) || a ⟨i₂, h.2⟩) else a j == false
  | .pathNext _ | .pathEventually _ | .pathAlways _ => true

/-- Whether `a : Fin k → Bool` is a consistent atom for state `s`. -/
@[expose] def vwIsAtom {n : ℕ} (nodes : List StarDAGNode) (stateVal : ℕ → Fin n → Bool) (k : ℕ)
    (s : Fin n) (a : Fin k → Bool) : Bool :=
  decide (∀ j : Fin k, vwIsAtomAt nodes stateVal k s a j = true)

theorem vwIsAtom_eq_true_iff {n : ℕ} (nodes : List StarDAGNode) (stateVal : ℕ → Fin n → Bool)
    (k : ℕ) (s : Fin n) (a : Fin k → Bool) :
    vwIsAtom nodes stateVal k s a = true ↔
      ∀ j : Fin k, vwIsAtomAt nodes stateVal k s a j = true := by
  simp [vwIsAtom]

theorem vwIsAtomAt_of_isState {n : ℕ} (nodes : List StarDAGNode) (stateVal : ℕ → Fin n → Bool)
    (k : ℕ) (s : Fin n) (a : Fin k → Bool) (j : Fin k)
    (h : (nodes.getD j.1 (.stateAtom 0)).isState = true) :
    vwIsAtomAt nodes stateVal k s a j = (a j == false) := by
  unfold vwIsAtomAt
  generalize nodes.getD j.1 (.stateAtom 0) = nd at h ⊢
  cases nd <;> first | rfl | exact False.elim (Bool.false_ne_true h)

theorem vwIsAtomAt_of_pathOfState {n : ℕ} (nodes : List StarDAGNode) (stateVal : ℕ → Fin n → Bool)
    (k : ℕ) (s : Fin n) (a : Fin k → Bool) (j : Fin k) {i : ℕ}
    (h : nodes.getD j.1 (.stateAtom 0) = .pathOfState i) :
    vwIsAtomAt nodes stateVal k s a j = (a j == stateVal i s) := by
  unfold vwIsAtomAt; rw [h]

theorem vwIsAtomAt_of_pathNeg {n : ℕ} (nodes : List StarDAGNode) (stateVal : ℕ → Fin n → Bool)
    (k : ℕ) (s : Fin n) (a : Fin k → Bool) (j : Fin k) {i : ℕ}
    (h : nodes.getD j.1 (.stateAtom 0) = .pathNeg i) :
    vwIsAtomAt nodes stateVal k s a j =
      if hi : i < k then a j == !(a ⟨i, hi⟩) else a j == false := by
  unfold vwIsAtomAt; rw [h]

theorem vwIsAtomAt_of_pathAnd {n : ℕ} (nodes : List StarDAGNode) (stateVal : ℕ → Fin n → Bool)
    (k : ℕ) (s : Fin n) (a : Fin k → Bool) (j : Fin k) {i₁ i₂ : ℕ}
    (h : nodes.getD j.1 (.stateAtom 0) = .pathAnd i₁ i₂) :
    vwIsAtomAt nodes stateVal k s a j =
      if hi : i₁ < k ∧ i₂ < k then a j == (a ⟨i₁, hi.1⟩ && a ⟨i₂, hi.2⟩)
      else a j == false := by
  unfold vwIsAtomAt; rw [h]

theorem vwIsAtomAt_of_pathOr {n : ℕ} (nodes : List StarDAGNode) (stateVal : ℕ → Fin n → Bool)
    (k : ℕ) (s : Fin n) (a : Fin k → Bool) (j : Fin k) {i₁ i₂ : ℕ}
    (h : nodes.getD j.1 (.stateAtom 0) = .pathOr i₁ i₂) :
    vwIsAtomAt nodes stateVal k s a j =
      if hi : i₁ < k ∧ i₂ < k then a j == (a ⟨i₁, hi.1⟩ || a ⟨i₂, hi.2⟩)
      else a j == false := by
  unfold vwIsAtomAt; rw [h]

theorem vwIsAtomAt_of_pathImp {n : ℕ} (nodes : List StarDAGNode) (stateVal : ℕ → Fin n → Bool)
    (k : ℕ) (s : Fin n) (a : Fin k → Bool) (j : Fin k) {i₁ i₂ : ℕ}
    (h : nodes.getD j.1 (.stateAtom 0) = .pathImp i₁ i₂) :
    vwIsAtomAt nodes stateVal k s a j =
      if hi : i₁ < k ∧ i₂ < k then a j == (!(a ⟨i₁, hi.1⟩) || a ⟨i₂, hi.2⟩)
      else a j == false := by
  unfold vwIsAtomAt; rw [h]

theorem vwIsAtomAt_of_pathNext {n : ℕ} (nodes : List StarDAGNode) (stateVal : ℕ → Fin n → Bool)
    (k : ℕ) (s : Fin n) (a : Fin k → Bool) (j : Fin k) {i : ℕ}
    (h : nodes.getD j.1 (.stateAtom 0) = .pathNext i) :
    vwIsAtomAt nodes stateVal k s a j = true := by
  unfold vwIsAtomAt; rw [h]

theorem vwIsAtomAt_of_pathEventually {n : ℕ} (nodes : List StarDAGNode)
    (stateVal : ℕ → Fin n → Bool) (k : ℕ) (s : Fin n) (a : Fin k → Bool) (j : Fin k) {i : ℕ}
    (h : nodes.getD j.1 (.stateAtom 0) = .pathEventually i) :
    vwIsAtomAt nodes stateVal k s a j = true := by
  unfold vwIsAtomAt; rw [h]

theorem vwIsAtomAt_of_pathAlways {n : ℕ} (nodes : List StarDAGNode) (stateVal : ℕ → Fin n → Bool)
    (k : ℕ) (s : Fin n) (a : Fin k → Bool) (j : Fin k) {i : ℕ}
    (h : nodes.getD j.1 (.stateAtom 0) = .pathAlways i) :
    vwIsAtomAt nodes stateVal k s a j = true := by
  unfold vwIsAtomAt; rw [h]

/-- One-step temporal transition consistency check at node `j < k` from `a` to `a'`. -/
@[expose] def vwIsStepAt (nodes : List StarDAGNode) (k : ℕ) (a a' : Fin k → Bool) (j : Fin k) :
    Bool :=
  match nodes.getD j.1 (.stateAtom 0) with
  | .pathNext i => if h : i < k then a j == a' ⟨i, h⟩ else a j == false
  | .pathEventually i => if h : i < k then a j == (a ⟨i, h⟩ || a' j) else a j == false
  | .pathAlways i => if h : i < k then a j == (a ⟨i, h⟩ && a' j) else a j == false
  | _ => true

/-- Whether `a → a'` is a valid one-step transition of the Vardi–Wolper automaton. -/
@[expose] def vwIsStep (nodes : List StarDAGNode) (k : ℕ) (a a' : Fin k → Bool) : Bool :=
  decide (∀ j : Fin k, vwIsStepAt nodes k a a' j = true)

theorem vwIsStep_eq_true_iff (nodes : List StarDAGNode) (k : ℕ) (a a' : Fin k → Bool) :
    vwIsStep nodes k a a' = true ↔ ∀ j : Fin k, vwIsStepAt nodes k a a' j = true := by
  simp [vwIsStep]

theorem vwIsStepAt_of_pathNext (nodes : List StarDAGNode) (k : ℕ) (a a' : Fin k → Bool) (j : Fin k)
    {i : ℕ} (h : nodes.getD j.1 (.stateAtom 0) = .pathNext i) :
    vwIsStepAt nodes k a a' j =
      if hi : i < k then a j == a' ⟨i, hi⟩ else a j == false := by
  unfold vwIsStepAt; rw [h]

theorem vwIsStepAt_of_pathEventually (nodes : List StarDAGNode) (k : ℕ) (a a' : Fin k → Bool)
    (j : Fin k) {i : ℕ} (h : nodes.getD j.1 (.stateAtom 0) = .pathEventually i) :
    vwIsStepAt nodes k a a' j =
      if hi : i < k then a j == (a ⟨i, hi⟩ || a' j) else a j == false := by
  unfold vwIsStepAt; rw [h]

theorem vwIsStepAt_of_pathAlways (nodes : List StarDAGNode) (k : ℕ) (a a' : Fin k → Bool)
    (j : Fin k) {i : ℕ} (h : nodes.getD j.1 (.stateAtom 0) = .pathAlways i) :
    vwIsStepAt nodes k a a' j =
      if hi : i < k then a j == (a ⟨i, hi⟩ && a' j) else a j == false := by
  unfold vwIsStepAt; rw [h]

theorem vwIsStepAt_of_nonTemporal (nodes : List StarDAGNode) (k : ℕ) (a a' : Fin k → Bool)
    (j : Fin k)
    (h1 : ∀ i, nodes.getD j.1 (.stateAtom 0) ≠ .pathNext i)
    (h2 : ∀ i, nodes.getD j.1 (.stateAtom 0) ≠ .pathEventually i)
    (h3 : ∀ i, nodes.getD j.1 (.stateAtom 0) ≠ .pathAlways i) :
    vwIsStepAt nodes k a a' j = true := by
  unfold vwIsStepAt
  cases hnd : nodes.getD j.1 (.stateAtom 0)
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact False.elim (h1 _ hnd)
  · exact False.elim (h2 _ hnd)
  · exact False.elim (h3 _ hnd)

/-- Recursive computation of the unique reverse-deterministic predecessor bit at node `j`. -/
@[expose] def vwPrevAtomVal {n : ℕ} (nodes : List StarDAGNode) (stateVal : ℕ → Fin n → Bool)
    (k : ℕ) (s : Fin n) (a' : Fin k → Bool) : ℕ → Bool
  | j =>
    match nodes.getD j (.stateAtom 0) with
    | .stateAtom _ | .stateNeg _ | .stateAnd _ _ | .stateOr _ _ | .stateImp _ _
    | .stateProb _ _ _ => false
    | .pathOfState i => stateVal i s
    | .pathNeg i => if _ : i < j then !(vwPrevAtomVal nodes stateVal k s a' i) else false
    | .pathAnd i₁ i₂ =>
        if _ : i₁ < j ∧ i₂ < j then
          vwPrevAtomVal nodes stateVal k s a' i₁ && vwPrevAtomVal nodes stateVal k s a' i₂
        else false
    | .pathOr i₁ i₂ =>
        if _ : i₁ < j ∧ i₂ < j then
          vwPrevAtomVal nodes stateVal k s a' i₁ || vwPrevAtomVal nodes stateVal k s a' i₂
        else false
    | .pathImp i₁ i₂ =>
        if _ : i₁ < j ∧ i₂ < j then
          !(vwPrevAtomVal nodes stateVal k s a' i₁) || vwPrevAtomVal nodes stateVal k s a' i₂
        else false
    | .pathNext i => if h : i < k then a' ⟨i, h⟩ else false
    | .pathEventually i =>
        if h : i < j ∧ j < k then vwPrevAtomVal nodes stateVal k s a' i || a' ⟨j, h.2⟩ else false
    | .pathAlways i =>
        if h : i < j ∧ j < k then vwPrevAtomVal nodes stateVal k s a' i && a' ⟨j, h.2⟩ else false
termination_by j => j

/-- The unique predecessor atom `a` for `(s, a')`. -/
@[expose] def vwPrevAtom {n : ℕ} (nodes : List StarDAGNode) (stateVal : ℕ → Fin n → Bool) (k : ℕ)
    (s : Fin n) (a' : Fin k → Bool) : Fin k → Bool :=
  fun j => vwPrevAtomVal nodes stateVal k s a' j.1

/-- **Reverse Determinism**: on a valid DAG prefix, `(a, a')` is a valid atom-and-step pair at `s`
if and only if `a = vwPrevAtom nodes stateVal k s a'`. -/
theorem vwIsAtom_and_vwIsStep_iff_eq_prevAtom {n numAP : ℕ} (nodes : List StarDAGNode)
    (stateVal : ℕ → Fin n → Bool) (k : ℕ)
    (hvalid : ∀ j < k, (nodes.getD j (.stateAtom 0)).ValidAt nodes numAP j)
    (s : Fin n) (a a' : Fin k → Bool) :
    (vwIsAtom nodes stateVal k s a = true ∧ vwIsStep nodes k a a' = true) ↔
      a = vwPrevAtom nodes stateVal k s a' := by
  constructor
  · rintro ⟨hat, hst⟩
    rw [vwIsAtom, decide_eq_true_eq] at hat
    rw [vwIsStep, decide_eq_true_eq] at hst
    funext ⟨j, hj⟩
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      have hv := hvalid j hj
      have hatj := hat ⟨j, hj⟩
      have hstj := hst ⟨j, hj⟩
      unfold vwIsAtomAt at hatj
      unfold vwIsStepAt at hstj
      unfold vwPrevAtom
      rw [vwPrevAtomVal]
      cases hnd : nodes.getD j (.stateAtom 0) with
      | stateAtom p => rw [hnd] at hatj; simp only [beq_iff_eq] at hatj; exact hatj
      | stateNeg i => rw [hnd] at hatj; simp only [beq_iff_eq] at hatj; exact hatj
      | stateAnd i₁ i₂ => rw [hnd] at hatj; simp only [beq_iff_eq] at hatj; exact hatj
      | stateOr i₁ i₂ => rw [hnd] at hatj; simp only [beq_iff_eq] at hatj; exact hatj
      | stateImp i₁ i₂ => rw [hnd] at hatj; simp only [beq_iff_eq] at hatj; exact hatj
      | stateProb op lam i => rw [hnd] at hatj; simp only [beq_iff_eq] at hatj; exact hatj
      | pathOfState i => rw [hnd] at hatj; simp only [beq_iff_eq] at hatj; exact hatj
      | pathNeg i =>
        rw [hnd] at hv hatj
        have hij : i < j := hv.1
        have hik : i < k := lt_trans hij hj
        simp only [hik, ↓reduceDIte, beq_iff_eq] at hatj
        simp only [hij, ↓reduceDIte, hatj]
        exact congrArg (!·) (ih i hij hik)
      | pathAnd i₁ i₂ =>
        rw [hnd] at hv hatj
        have h1 : i₁ < j := hv.1
        have h2 : i₂ < j := hv.2.1
        have h1k : i₁ < k := lt_trans h1 hj
        have h2k : i₂ < k := lt_trans h2 hj
        simp only [h1k, h2k, and_self, ↓reduceDIte, beq_iff_eq] at hatj
        simp only [h1, h2, and_self, ↓reduceDIte, hatj, ih i₁ h1 h1k, ih i₂ h2 h2k, vwPrevAtom]
      | pathOr i₁ i₂ =>
        rw [hnd] at hv hatj
        have h1 : i₁ < j := hv.1
        have h2 : i₂ < j := hv.2.1
        have h1k : i₁ < k := lt_trans h1 hj
        have h2k : i₂ < k := lt_trans h2 hj
        simp only [h1k, h2k, and_self, ↓reduceDIte, beq_iff_eq] at hatj
        simp only [h1, h2, and_self, ↓reduceDIte, hatj, ih i₁ h1 h1k, ih i₂ h2 h2k, vwPrevAtom]
      | pathImp i₁ i₂ =>
        rw [hnd] at hv hatj
        have h1 : i₁ < j := hv.1
        have h2 : i₂ < j := hv.2.1
        have h1k : i₁ < k := lt_trans h1 hj
        have h2k : i₂ < k := lt_trans h2 hj
        simp only [h1k, h2k, and_self, ↓reduceDIte, beq_iff_eq] at hatj
        simp only [h1, h2, and_self, ↓reduceDIte, hatj, ih i₁ h1 h1k, ih i₂ h2 h2k, vwPrevAtom]
      | pathNext i =>
        rw [hnd] at hv hstj
        have hik : i < k := lt_trans hv.1 hj
        simp only [hik, ↓reduceDIte, beq_iff_eq] at hstj ⊢
        exact hstj
      | pathEventually i =>
        rw [hnd] at hv hstj
        have hij : i < j := hv.1
        have hik : i < k := lt_trans hij hj
        simp only [hik, ↓reduceDIte, beq_iff_eq] at hstj
        simp only [hij, hj, and_self, ↓reduceDIte, hstj, ih i hij hik, vwPrevAtom]
      | pathAlways i =>
        rw [hnd] at hv hstj
        have hij : i < j := hv.1
        have hik : i < k := lt_trans hij hj
        simp only [hik, ↓reduceDIte, beq_iff_eq] at hstj
        simp only [hij, hj, and_self, ↓reduceDIte, hstj, ih i hij hik, vwPrevAtom]
  · rintro rfl
    constructor
    · rw [vwIsAtom, decide_eq_true_eq]
      intro ⟨j, hj⟩
      have hv := hvalid j hj
      unfold vwIsAtomAt vwPrevAtom
      rw [vwPrevAtomVal]
      cases hnd : nodes.getD j (.stateAtom 0) with
      | stateAtom _ | stateNeg _ | stateAnd _ _ | stateOr _ _ | stateImp _ _
      | stateProb _ _ _ | pathOfState _ | pathNext _ | pathEventually _ | pathAlways _ =>
        simp only [beq_iff_eq]
      | pathNeg i =>
        rw [hnd] at hv
        have hij : i < j := hv.1
        have hik : i < k := lt_trans hij hj
        simp only [hij, hik, ↓reduceDIte, beq_self_eq_true]
      | pathAnd i₁ i₂ =>
        rw [hnd] at hv
        have h1 : i₁ < j := hv.1
        have h2 : i₂ < j := hv.2.1
        simp only [h1, h2, lt_trans h1 hj, lt_trans h2 hj, and_self, ↓reduceDIte, beq_self_eq_true]
      | pathOr i₁ i₂ =>
        rw [hnd] at hv
        have h1 : i₁ < j := hv.1
        have h2 : i₂ < j := hv.2.1
        simp only [h1, h2, lt_trans h1 hj, lt_trans h2 hj, and_self, ↓reduceDIte, beq_self_eq_true]
      | pathImp i₁ i₂ =>
        rw [hnd] at hv
        have h1 : i₁ < j := hv.1
        have h2 : i₂ < j := hv.2.1
        simp only [h1, h2, lt_trans h1 hj, lt_trans h2 hj, and_self, ↓reduceDIte, beq_self_eq_true]
    · rw [vwIsStep, decide_eq_true_eq]
      intro ⟨j, hj⟩
      have hv := hvalid j hj
      unfold vwIsStepAt vwPrevAtom
      rw [vwPrevAtomVal]
      cases hnd : nodes.getD j (.stateAtom 0) with
      | pathNext i =>
        rw [hnd] at hv
        simp only [lt_trans hv.1 hj, ↓reduceDIte, beq_self_eq_true]
      | pathEventually i =>
        rw [hnd] at hv
        simp only [hv.1, hj, lt_trans hv.1 hj, and_self, ↓reduceDIte, beq_self_eq_true]
      | pathAlways i =>
        rw [hnd] at hv
        simp only [hv.1, hj, lt_trans hv.1 hj, and_self, ↓reduceDIte, beq_self_eq_true]
      | _ => rfl

/-- Local generalized Büchi acceptance flag at node `j` for atom `a`:
for `◇Φ_i`, checks `a j → a i`; for `□Φ_i`, checks `a i → a j`; otherwise `true`. -/
@[expose] def vwAccAt (nodes : List StarDAGNode) (k : ℕ) (j : Fin k) (a : Fin k → Bool) : Bool :=
  match nodes.getD j.1 (.stateAtom 0) with
  | .pathEventually i => if h : i < k then !(a j) || a ⟨i, h⟩ else false
  | .pathAlways i => if h : i < k then !(a ⟨i, h⟩) || a j else false
  | _ => true

theorem vwAccAt_of_pathEventually (nodes : List StarDAGNode) (k : ℕ) (j : Fin k)
    (a : Fin k → Bool) {i : ℕ} (h : nodes.getD j.1 (.stateAtom 0) = .pathEventually i) :
    vwAccAt nodes k j a = if hi : i < k then !(a j) || a ⟨i, hi⟩ else false := by
  unfold vwAccAt; rw [h]

theorem vwAccAt_of_pathAlways (nodes : List StarDAGNode) (k : ℕ) (j : Fin k)
    (a : Fin k → Bool) {i : ℕ} (h : nodes.getD j.1 (.stateAtom 0) = .pathAlways i) :
    vwAccAt nodes k j a = if hi : i < k then !(a ⟨i, hi⟩) || a j else false := by
  unfold vwAccAt; rw [h]

theorem vwAccAt_of_other (nodes : List StarDAGNode) (k : ℕ) (j : Fin k) (a : Fin k → Bool)
    (h1 : ∀ i, nodes.getD j.1 (.stateAtom 0) ≠ .pathEventually i)
    (h2 : ∀ i, nodes.getD j.1 (.stateAtom 0) ≠ .pathAlways i) :
    vwAccAt nodes k j a = true := by
  unfold vwAccAt
  cases hnd : nodes.getD j.1 (.stateAtom 0)
  all_goals first | rfl | exact False.elim (h1 _ hnd) | exact False.elim (h2 _ hnd)

/-- Generalized Büchi acceptance for an infinite atom sequence `ρ : ℕ → Fin k → Bool`:
every `◇` and `□` obligation holds infinitely often. -/
@[expose] def vwAccepts (nodes : List StarDAGNode) (k : ℕ) (ρ : ℕ → Fin k → Bool) : Prop :=
  ∀ j : Fin k, ∀ t₀ : ℕ, ∃ t ≥ t₀, vwAccAt nodes k j (ρ t) = true

/-- A subset `C` of product states is accepting if it witnesses every Büchi obligation `j < k`. -/
@[expose] def vwAccSet {n : ℕ} (nodes : List StarDAGNode) (k : ℕ)
    (C : Set (Fin n × (Fin k → Bool))) : Prop :=
  ∀ j : Fin k, ∃ u ∈ C, vwAccAt nodes k j u.2 = true

theorem vwAccSet_iff {n : ℕ} (nodes : List StarDAGNode) (k : ℕ)
    (C : Set (Fin n × (Fin k → Bool))) :
    vwAccSet nodes k C ↔ ∀ j : Fin k, ∃ u ∈ C, vwAccAt nodes k j u.2 = true := Iff.rfl

/-! ### Canonical Truth Assignment and Separation (Unambiguity) -/

private theorem suffixPath_suffixPath {n : ℕ} (π : ℕ → Fin n) (t d : ℕ) :
    DTMC.suffixPath (DTMC.suffixPath π t) d = DTMC.suffixPath π (t + d) :=
  DTMC.suffixPath_suffixPath π t d

private theorem unfoldPath_of_getD_eventually {nodes : List StarDAGNode} {j i : ℕ}
    (hnd : nodes.getD j (.stateAtom 0) = .pathEventually i) (hij : i < j) :
    PCTLStarDAG.unfoldPath nodes j = .eventually (PCTLStarDAG.unfoldPath nodes i) := by
  rw [PCTLStarDAG.unfoldPath, hnd]; simp [hij]

private theorem unfoldPath_of_getD_always {nodes : List StarDAGNode} {j i : ℕ}
    (hnd : nodes.getD j (.stateAtom 0) = .pathAlways i) (hij : i < j) :
    PCTLStarDAG.unfoldPath nodes j = .always (PCTLStarDAG.unfoldPath nodes i) := by
  rw [PCTLStarDAG.unfoldPath, hnd]; simp [hij]

section Semantics

variable {n : ℕ} [MeasurableSpace (Fin n)] [DiscreteMeasurableSpace (Fin n)]

/-- Canonical truth vector of path formulas `0, ..., k - 1` along `suffixPath π t`
(with state-node entries pinned to `false`). -/
noncomputable def vwTruthAt (nodes : List StarDAGNode) (M : DTMC (Fin n) ℕ) (k : ℕ)
    (π : ℕ → Fin n) (t : ℕ) : Fin k → Bool :=
  fun j =>
    if (nodes.getD j.1 (.stateAtom 0)).isState then false
    else by
      classical
      exact decide ((PCTLStarDAG.unfoldPath nodes j.1).Sat M (DTMC.suffixPath π t))

theorem vwTruthAt_shift (nodes : List StarDAGNode) (M : DTMC (Fin n) ℕ) (k : ℕ)
    (π : ℕ → Fin n) (t : ℕ) :
    vwTruthAt nodes M k (DTMC.shiftPath π) t = vwTruthAt nodes M k π (t + 1) := by
  have hsuf := DTMC.suffixPath_shiftPath π t
  funext j
  unfold vwTruthAt
  rw [hsuf]

private theorem vwTruthAt_eq_true_iff (nodes : List StarDAGNode) (M : DTMC (Fin n) ℕ) (k : ℕ)
    (π : ℕ → Fin n) (t : ℕ) (j : Fin k)
    (hpath : (nodes.getD j.1 (.stateAtom 0)).isState = false) :
    vwTruthAt nodes M k π t j = true ↔
      (PCTLStarDAG.unfoldPath nodes j.1).Sat M (DTMC.suffixPath π t) := by
  unfold vwTruthAt
  rw [hpath]
  simp

/-- The canonical truth vector `vwTruthAt` is a consistent atom at every position `t`. -/
theorem vwTruthAt_isAtom {numAP : ℕ} (nodes : List StarDAGNode) (M : DTMC (Fin n) ℕ)
    (stateVal : ℕ → Fin n → Bool) (k : ℕ)
    (hvalid : ∀ j < k, (nodes.getD j (.stateAtom 0)).ValidAt nodes numAP j)
    (hstate : ∀ i < k, (nodes.getD i (.stateAtom 0)).isState = true →
      ∀ s : Fin n, stateVal i s = true ↔ (PCTLStarDAG.unfoldState nodes i).Sat M s)
    (π : ℕ → Fin n) (t : ℕ) :
    vwIsAtom nodes stateVal k (π t) (vwTruthAt nodes M k π t) = true := by
  rw [vwIsAtom, decide_eq_true_eq]
  intro ⟨j, hj⟩
  have hv := hvalid j hj
  unfold vwIsAtomAt
  cases hnd : nodes.getD j (.stateAtom 0) with
  | stateAtom _ | stateNeg _ | stateAnd _ _ | stateOr _ _ | stateImp _ _
  | stateProb _ _ _ =>
    unfold vwTruthAt; rw [hnd]; simp
  | pathOfState i =>
    rw [hnd] at hv
    have hij : i < j := hv.1
    have hik : i < k := lt_trans hij hj
    have hist : (nodes.getD i (.stateAtom 0)).isState = true := hv.2
    have hunf : PCTLStarDAG.unfoldPath nodes j = .state (PCTLStarDAG.unfoldState nodes i) := by
      rw [PCTLStarDAG.unfoldPath]; rw [hnd]; simp [hij]
    simp only [beq_iff_eq]
    apply Bool.eq_iff_iff.mpr
    rw [vwTruthAt_eq_true_iff nodes M k π t ⟨j, hj⟩ (by rw [hnd]; rfl),
      hunf, PCTLStarPath.Sat, hstate i hik hist (π t)]
    simp [DTMC.suffixPath_apply]
  | pathNeg i =>
    rw [hnd] at hv
    have hij : i < j := hv.1
    have hik : i < k := lt_trans hij hj
    have hunf : PCTLStarDAG.unfoldPath nodes j = .neg (PCTLStarDAG.unfoldPath nodes i) := by
      rw [PCTLStarDAG.unfoldPath]; rw [hnd]; simp [hij]
    simp only [hik, ↓reduceDIte, beq_iff_eq]
    apply Bool.eq_iff_iff.mpr
    rw [vwTruthAt_eq_true_iff nodes M k π t ⟨j, hj⟩ (by rw [hnd]; rfl),
      hunf, PCTLStarPath.Sat, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
      vwTruthAt_eq_true_iff nodes M k π t ⟨i, hik⟩ hv.2]
  | pathAnd i₁ i₂ =>
    rw [hnd] at hv
    have h1 : i₁ < j := hv.1
    have h2 : i₂ < j := hv.2.1
    have h1k : i₁ < k := lt_trans h1 hj
    have h2k : i₂ < k := lt_trans h2 hj
    have hunf : PCTLStarDAG.unfoldPath nodes j =
        .and (PCTLStarDAG.unfoldPath nodes i₁) (PCTLStarDAG.unfoldPath nodes i₂) := by
      rw [PCTLStarDAG.unfoldPath]; rw [hnd]; simp [h1, h2]
    simp only [h1k, h2k, and_self, ↓reduceDIte, beq_iff_eq]
    apply Bool.eq_iff_iff.mpr
    rw [vwTruthAt_eq_true_iff nodes M k π t ⟨j, hj⟩ (by rw [hnd]; rfl),
      hunf, PCTLStarPath.Sat, Bool.and_eq_true,
      vwTruthAt_eq_true_iff nodes M k π t ⟨i₁, h1k⟩ hv.2.2.1,
      vwTruthAt_eq_true_iff nodes M k π t ⟨i₂, h2k⟩ hv.2.2.2]
  | pathOr i₁ i₂ =>
    rw [hnd] at hv
    have h1 : i₁ < j := hv.1
    have h2 : i₂ < j := hv.2.1
    have h1k : i₁ < k := lt_trans h1 hj
    have h2k : i₂ < k := lt_trans h2 hj
    have hunf : PCTLStarDAG.unfoldPath nodes j =
        .or (PCTLStarDAG.unfoldPath nodes i₁) (PCTLStarDAG.unfoldPath nodes i₂) := by
      rw [PCTLStarDAG.unfoldPath]; rw [hnd]; simp [h1, h2]
    simp only [h1k, h2k, and_self, ↓reduceDIte, beq_iff_eq]
    apply Bool.eq_iff_iff.mpr
    rw [vwTruthAt_eq_true_iff nodes M k π t ⟨j, hj⟩ (by rw [hnd]; rfl),
      hunf, PCTLStarPath.Sat, Bool.or_eq_true,
      vwTruthAt_eq_true_iff nodes M k π t ⟨i₁, h1k⟩ hv.2.2.1,
      vwTruthAt_eq_true_iff nodes M k π t ⟨i₂, h2k⟩ hv.2.2.2]
  | pathImp i₁ i₂ =>
    rw [hnd] at hv
    have h1 : i₁ < j := hv.1
    have h2 : i₂ < j := hv.2.1
    have h1k : i₁ < k := lt_trans h1 hj
    have h2k : i₂ < k := lt_trans h2 hj
    have hunf : PCTLStarDAG.unfoldPath nodes j =
        .imp (PCTLStarDAG.unfoldPath nodes i₁) (PCTLStarDAG.unfoldPath nodes i₂) := by
      rw [PCTLStarDAG.unfoldPath]; rw [hnd]; simp [h1, h2]
    simp only [h1k, h2k, and_self, ↓reduceDIte, beq_iff_eq]
    apply Bool.eq_iff_iff.mpr
    rw [vwTruthAt_eq_true_iff nodes M k π t ⟨j, hj⟩ (by rw [hnd]; rfl),
      hunf, PCTLStarPath.Sat, Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
      vwTruthAt_eq_true_iff nodes M k π t ⟨i₁, h1k⟩ hv.2.2.1,
      vwTruthAt_eq_true_iff nodes M k π t ⟨i₂, h2k⟩ hv.2.2.2, imp_iff_not_or]
  | pathNext _ | pathEventually _ | pathAlways _ => rfl

/-- The canonical truth vector `vwTruthAt` satisfies the one-step transition relation at every `t`.
-/
theorem vwTruthAt_isStep {numAP : ℕ} (nodes : List StarDAGNode) (M : DTMC (Fin n) ℕ) (k : ℕ)
    (hvalid : ∀ j < k, (nodes.getD j (.stateAtom 0)).ValidAt nodes numAP j)
    (π : ℕ → Fin n) (t : ℕ) :
    vwIsStep nodes k (vwTruthAt nodes M k π t) (vwTruthAt nodes M k π (t + 1)) = true := by
  rw [vwIsStep, decide_eq_true_eq]
  intro ⟨j, hj⟩
  have hv := hvalid j hj
  unfold vwIsStepAt
  cases hnd : nodes.getD j (.stateAtom 0) with
  | pathNext i =>
    rw [hnd] at hv
    have hij : i < j := hv.1
    have hik : i < k := lt_trans hij hj
    have hunf : PCTLStarDAG.unfoldPath nodes j = .next (PCTLStarDAG.unfoldPath nodes i) := by
      rw [PCTLStarDAG.unfoldPath]; rw [hnd]; simp [hij]
    simp only [hik, ↓reduceDIte, beq_iff_eq]
    apply Bool.eq_iff_iff.mpr
    rw [vwTruthAt_eq_true_iff nodes M k π t ⟨j, hj⟩ (by rw [hnd]; rfl),
      vwTruthAt_eq_true_iff nodes M k π (t + 1) ⟨i, hik⟩ hv.2, hunf, PCTLStarPath.Sat]
    rw [DTMC.shiftPath_suffixPath]
  | pathEventually i =>
    rw [hnd] at hv
    have hij : i < j := hv.1
    have hik : i < k := lt_trans hij hj
    have hunf := unfoldPath_of_getD_eventually hnd hij
    simp only [hik, ↓reduceDIte, beq_iff_eq]
    apply Bool.eq_iff_iff.mpr
    rw [vwTruthAt_eq_true_iff nodes M k π t ⟨j, hj⟩ (by rw [hnd]; rfl),
      Bool.or_eq_true,
      vwTruthAt_eq_true_iff nodes M k π t ⟨i, hik⟩ hv.2,
      vwTruthAt_eq_true_iff nodes M k π (t + 1) ⟨j, hj⟩ (by rw [hnd]; rfl),
      hunf, PCTLStarPath.Sat, PCTLStarPath.Sat]
    simp only [suffixPath_suffixPath]
    constructor
    · rintro ⟨d, hd⟩
      cases d with
      | zero => exact Or.inl (by simpa using hd)
      | succ d =>
        exact Or.inr ⟨d, by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hd⟩
    · rintro (h0 | ⟨d, hd⟩)
      · exact ⟨0, by simpa using h0⟩
      · exact ⟨d + 1, by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hd⟩
  | pathAlways i =>
    rw [hnd] at hv
    have hij : i < j := hv.1
    have hik : i < k := lt_trans hij hj
    have hunf := unfoldPath_of_getD_always hnd hij
    simp only [hik, ↓reduceDIte, beq_iff_eq]
    apply Bool.eq_iff_iff.mpr
    rw [vwTruthAt_eq_true_iff nodes M k π t ⟨j, hj⟩ (by rw [hnd]; rfl),
      Bool.and_eq_true,
      vwTruthAt_eq_true_iff nodes M k π t ⟨i, hik⟩ hv.2,
      vwTruthAt_eq_true_iff nodes M k π (t + 1) ⟨j, hj⟩ (by rw [hnd]; rfl),
      hunf, PCTLStarPath.Sat, PCTLStarPath.Sat]
    simp only [suffixPath_suffixPath]
    constructor
    · intro h
      exact ⟨by simpa using h 0, fun d => by
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h (d + 1)⟩
    · rintro ⟨h0, h1⟩ d
      cases d with
      | zero => simpa using h0
      | succ d => simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h1 d
  | _ => rfl

/-- The canonical truth vector `vwTruthAt` satisfies the generalized Büchi acceptance condition. -/
theorem vwTruthAt_accepts {numAP : ℕ} (nodes : List StarDAGNode) (M : DTMC (Fin n) ℕ) (k : ℕ)
    (hvalid : ∀ j < k, (nodes.getD j (.stateAtom 0)).ValidAt nodes numAP j) (π : ℕ → Fin n) :
    vwAccepts nodes k (vwTruthAt nodes M k π) := by
  intro ⟨j, hj⟩ t₀
  have hv := hvalid j hj
  cases hnd : nodes.getD j (.stateAtom 0) with
  | pathEventually i =>
    rw [hnd] at hv
    have hij : i < j := hv.1
    have hik : i < k := lt_trans hij hj
    have hunf := unfoldPath_of_getD_eventually hnd hij
    by_cases hsat : vwTruthAt nodes M k π t₀ ⟨j, hj⟩ = true
    · rw [vwTruthAt_eq_true_iff nodes M k π t₀ ⟨j, hj⟩ (by rw [hnd]; rfl),
        hunf, PCTLStarPath.Sat] at hsat
      obtain ⟨d, hd⟩ := hsat
      rw [suffixPath_suffixPath] at hd
      refine ⟨t₀ + d, Nat.le_add_right t₀ d, ?_⟩
      simp only [vwAccAt, hnd, hik, ↓reduceDIte, Bool.or_eq_true]
      exact Or.inr ((vwTruthAt_eq_true_iff nodes M k π (t₀ + d) ⟨i, hik⟩ hv.2).mpr hd)
    · refine ⟨t₀, le_rfl, ?_⟩
      simp only [vwAccAt, hnd, hik, ↓reduceDIte, Bool.or_eq_true]
      exact Or.inl (by simp [Bool.eq_false_iff.mpr hsat])
  | pathAlways i =>
    rw [hnd] at hv
    have hij : i < j := hv.1
    have hik : i < k := lt_trans hij hj
    have hunf := unfoldPath_of_getD_always hnd hij
    by_cases hsat : vwTruthAt nodes M k π t₀ ⟨j, hj⟩ = true
    · refine ⟨t₀, le_rfl, ?_⟩
      simp only [vwAccAt, hnd, hik, ↓reduceDIte, Bool.or_eq_true]
      exact Or.inr hsat
    · have hnot : ¬ (PCTLStarDAG.unfoldPath nodes j).Sat M (DTMC.suffixPath π t₀) := fun h =>
        hsat ((vwTruthAt_eq_true_iff nodes M k π t₀ ⟨j, hj⟩
          (by rw [hnd]; rfl)).mpr h)
      rw [hunf, PCTLStarPath.Sat] at hnot
      push Not at hnot
      obtain ⟨d, hd⟩ := hnot
      rw [suffixPath_suffixPath] at hd
      refine ⟨t₀ + d, Nat.le_add_right t₀ d, ?_⟩
      simp only [vwAccAt, hnd, hik, ↓reduceDIte, Bool.or_eq_true]
      have hf : vwTruthAt nodes M k π (t₀ + d) ⟨i, hik⟩ = false :=
        Bool.eq_false_iff.mpr fun ht =>
          hd ((vwTruthAt_eq_true_iff nodes M k π (t₀ + d) ⟨i, hik⟩ hv.2).mp ht)
      exact Or.inl (by simp [hf])
  | _ => exact ⟨t₀, le_rfl, by simp only [vwAccAt, hnd]⟩

/-- **Separation / Unambiguity**: every infinite path `π` has a unique accepting run in the
Vardi–Wolper automaton, namely `vwTruthAt nodes M k π`. -/
theorem vw_unique_accepting_run {numAP : ℕ} (nodes : List StarDAGNode) (M : DTMC (Fin n) ℕ)
    (stateVal : ℕ → Fin n → Bool) (k : ℕ)
    (hvalid : ∀ j < k, (nodes.getD j (.stateAtom 0)).ValidAt nodes numAP j)
    (hstate : ∀ i < k, (nodes.getD i (.stateAtom 0)).isState = true →
      ∀ s : Fin n, stateVal i s = true ↔ (PCTLStarDAG.unfoldState nodes i).Sat M s)
    (π : ℕ → Fin n) (ρ : ℕ → Fin k → Bool)
    (hat : ∀ t, vwIsAtom nodes stateVal k (π t) (ρ t) = true)
    (hst : ∀ t, vwIsStep nodes k (ρ t) (ρ (t + 1)) = true)
    (hacc : vwAccepts nodes k ρ) :
    ρ = vwTruthAt nodes M k π := by
  have hat_at : ∀ t (j : Fin k), vwIsAtomAt nodes stateVal k (π t) (ρ t) j = true := fun t j =>
    (decide_eq_true_eq.mp (hat t)) j
  have hst_at : ∀ t (j : Fin k), vwIsStepAt nodes k (ρ t) (ρ (t + 1)) j = true := fun t j =>
    (decide_eq_true_eq.mp (hst t)) j
  suffices h : ∀ (j : ℕ) (hj : j < k) (t : ℕ), ρ t ⟨j, hj⟩ = vwTruthAt nodes M k π t ⟨j, hj⟩ by
    funext t ⟨j, hj⟩
    exact h j hj t
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hj t
    have hv := hvalid j hj
    have hatj := hat_at t ⟨j, hj⟩
    have hstj := hst_at t ⟨j, hj⟩
    unfold vwIsAtomAt at hatj
    unfold vwIsStepAt at hstj
    cases hnd : nodes.getD j (.stateAtom 0) with
    | stateAtom _ | stateNeg _ | stateAnd _ _ | stateOr _ _ | stateImp _ _
    | stateProb _ _ _ =>
      simp only [hnd, beq_iff_eq] at hatj
      unfold vwTruthAt; rw [hnd, hatj]; simp
    | pathOfState i =>
      rw [hnd] at hv hatj
      have hij : i < j := hv.1
      have hik : i < k := lt_trans hij hj
      have hunf : PCTLStarDAG.unfoldPath nodes j = .state (PCTLStarDAG.unfoldState nodes i) := by
        rw [PCTLStarDAG.unfoldPath]; rw [hnd]; simp [hij]
      simp only [beq_iff_eq] at hatj
      rw [hatj]
      apply Bool.eq_iff_iff.mpr
      rw [vwTruthAt_eq_true_iff nodes M k π t ⟨j, hj⟩ (by rw [hnd]; rfl),
        hunf, PCTLStarPath.Sat, hstate i hik hv.2 (π t)]
      simp [DTMC.suffixPath_apply]
    | pathNeg i =>
      rw [hnd] at hv hatj
      have hij : i < j := hv.1
      have hik : i < k := lt_trans hij hj
      have hunf : PCTLStarDAG.unfoldPath nodes j = .neg (PCTLStarDAG.unfoldPath nodes i) := by
        rw [PCTLStarDAG.unfoldPath]; rw [hnd]; simp [hij]
      simp only [hik, ↓reduceDIte, beq_iff_eq] at hatj
      rw [hatj, ih i hij hik t]
      apply Bool.eq_iff_iff.mpr
      rw [vwTruthAt_eq_true_iff nodes M k π t ⟨j, hj⟩ (by rw [hnd]; rfl),
        hunf, PCTLStarPath.Sat, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
        vwTruthAt_eq_true_iff nodes M k π t ⟨i, hik⟩ hv.2]
    | pathAnd i₁ i₂ =>
      rw [hnd] at hv hatj
      have h1 : i₁ < j := hv.1
      have h2 : i₂ < j := hv.2.1
      have h1k : i₁ < k := lt_trans h1 hj
      have h2k : i₂ < k := lt_trans h2 hj
      have hunf : PCTLStarDAG.unfoldPath nodes j =
          .and (PCTLStarDAG.unfoldPath nodes i₁) (PCTLStarDAG.unfoldPath nodes i₂) := by
        rw [PCTLStarDAG.unfoldPath]; rw [hnd]; simp [h1, h2]
      simp only [h1k, h2k, and_self, ↓reduceDIte, beq_iff_eq] at hatj
      rw [hatj, ih i₁ h1 h1k t, ih i₂ h2 h2k t]
      apply Bool.eq_iff_iff.mpr
      rw [vwTruthAt_eq_true_iff nodes M k π t ⟨j, hj⟩ (by rw [hnd]; rfl),
        hunf, PCTLStarPath.Sat, Bool.and_eq_true,
        vwTruthAt_eq_true_iff nodes M k π t ⟨i₁, h1k⟩ hv.2.2.1,
        vwTruthAt_eq_true_iff nodes M k π t ⟨i₂, h2k⟩ hv.2.2.2]
    | pathOr i₁ i₂ =>
      rw [hnd] at hv hatj
      have h1 : i₁ < j := hv.1
      have h2 : i₂ < j := hv.2.1
      have h1k : i₁ < k := lt_trans h1 hj
      have h2k : i₂ < k := lt_trans h2 hj
      have hunf : PCTLStarDAG.unfoldPath nodes j =
          .or (PCTLStarDAG.unfoldPath nodes i₁) (PCTLStarDAG.unfoldPath nodes i₂) := by
        rw [PCTLStarDAG.unfoldPath]; rw [hnd]; simp [h1, h2]
      simp only [h1k, h2k, and_self, ↓reduceDIte, beq_iff_eq] at hatj
      rw [hatj, ih i₁ h1 h1k t, ih i₂ h2 h2k t]
      apply Bool.eq_iff_iff.mpr
      rw [vwTruthAt_eq_true_iff nodes M k π t ⟨j, hj⟩ (by rw [hnd]; rfl),
        hunf, PCTLStarPath.Sat, Bool.or_eq_true,
        vwTruthAt_eq_true_iff nodes M k π t ⟨i₁, h1k⟩ hv.2.2.1,
        vwTruthAt_eq_true_iff nodes M k π t ⟨i₂, h2k⟩ hv.2.2.2]
    | pathImp i₁ i₂ =>
      rw [hnd] at hv hatj
      have h1 : i₁ < j := hv.1
      have h2 : i₂ < j := hv.2.1
      have h1k : i₁ < k := lt_trans h1 hj
      have h2k : i₂ < k := lt_trans h2 hj
      have hunf : PCTLStarDAG.unfoldPath nodes j =
          .imp (PCTLStarDAG.unfoldPath nodes i₁) (PCTLStarDAG.unfoldPath nodes i₂) := by
        rw [PCTLStarDAG.unfoldPath]; rw [hnd]; simp [h1, h2]
      simp only [h1k, h2k, and_self, ↓reduceDIte, beq_iff_eq] at hatj
      rw [hatj, ih i₁ h1 h1k t, ih i₂ h2 h2k t]
      apply Bool.eq_iff_iff.mpr
      rw [vwTruthAt_eq_true_iff nodes M k π t ⟨j, hj⟩ (by rw [hnd]; rfl),
        hunf, PCTLStarPath.Sat, Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
        vwTruthAt_eq_true_iff nodes M k π t ⟨i₁, h1k⟩ hv.2.2.1,
        vwTruthAt_eq_true_iff nodes M k π t ⟨i₂, h2k⟩ hv.2.2.2, imp_iff_not_or]
    | pathNext i =>
      rw [hnd] at hv hstj
      have hij : i < j := hv.1
      have hik : i < k := lt_trans hij hj
      have hunf : PCTLStarDAG.unfoldPath nodes j = .next (PCTLStarDAG.unfoldPath nodes i) := by
        rw [PCTLStarDAG.unfoldPath]; rw [hnd]; simp [hij]
      simp only [hik, ↓reduceDIte, beq_iff_eq] at hstj
      rw [hstj, ih i hij hik (t + 1)]
      apply Bool.eq_iff_iff.mpr
      rw [vwTruthAt_eq_true_iff nodes M k π (t + 1) ⟨i, hik⟩ hv.2,
        vwTruthAt_eq_true_iff nodes M k π t ⟨j, hj⟩ (by rw [hnd]; rfl),
        hunf, PCTLStarPath.Sat]
      rw [DTMC.shiftPath_suffixPath]
    | pathEventually i =>
      rw [hnd] at hv
      have hij : i < j := hv.1
      have hik : i < k := lt_trans hij hj
      have hunf := unfoldPath_of_getD_eventually hnd hij
      have hstep_ev : ∀ u, ρ u ⟨j, hj⟩ = (ρ u ⟨i, hik⟩ || ρ (u + 1) ⟨j, hj⟩) := by
        intro u
        have hu := hst_at u ⟨j, hj⟩
        simp only [vwIsStepAt, hnd, hik, ↓reduceDIte, beq_iff_eq] at hu
        exact hu
      apply Bool.eq_iff_iff.mpr
      rw [vwTruthAt_eq_true_iff nodes M k π t ⟨j, hj⟩ (by rw [hnd]; rfl),
        hunf, PCTLStarPath.Sat]
      simp only [suffixPath_suffixPath]
      constructor
      · intro hrt
        by_contra hnone
        push Not at hnone
        have hall_false : ∀ d, ρ (t + d) ⟨i, hik⟩ = false := by
          intro d
          rw [ih i hij hik (t + d)]
          exact Bool.eq_false_iff.mpr fun ht =>
            hnone d ((vwTruthAt_eq_true_iff nodes M k π (t + d) ⟨i, hik⟩ hv.2).mp ht)
        have hall_true : ∀ d, ρ (t + d) ⟨j, hj⟩ = true := by
          intro d
          induction d with
          | zero => simpa using hrt
          | succ d ihd =>
            have hs := hstep_ev (t + d)
            rw [ihd, hall_false d, Bool.false_or] at hs
            exact hs.symm
        obtain ⟨u, hut, huacc⟩ := hacc ⟨j, hj⟩ t
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hut
        simp only [vwAccAt, hnd, hik, ↓reduceDIte, hall_true d, hall_false d] at huacc
        exact Bool.false_ne_true huacc
      · rintro ⟨d, hd⟩
        have htd : ρ (t + d) ⟨i, hik⟩ = true := by
          rw [ih i hij hik (t + d)]
          exact (vwTruthAt_eq_true_iff nodes M k π (t + d) ⟨i, hik⟩ hv.2).mpr hd
        have hback : ∀ r, r ≤ d → ρ (t + (d - r)) ⟨j, hj⟩ = true := by
          intro r hr
          induction r with
          | zero =>
            simp only [Nat.sub_zero]
            rw [hstep_ev (t + d), htd, Bool.true_or]
          | succ r ihr =>
            have hstep' := hstep_ev (t + (d - (r + 1)))
            have hsub : t + (d - (r + 1)) + 1 = t + (d - r) := by omega
            rw [hsub, ihr (by omega), Bool.or_true] at hstep'
            exact hstep'
        simpa using hback d le_rfl
    | pathAlways i =>
      rw [hnd] at hv
      have hij : i < j := hv.1
      have hik : i < k := lt_trans hij hj
      have hunf := unfoldPath_of_getD_always hnd hij
      have hstep_al : ∀ u, ρ u ⟨j, hj⟩ = (ρ u ⟨i, hik⟩ && ρ (u + 1) ⟨j, hj⟩) := by
        intro u
        have hu := hst_at u ⟨j, hj⟩
        simp only [vwIsStepAt, hnd, hik, ↓reduceDIte, beq_iff_eq] at hu
        exact hu
      apply Bool.eq_iff_iff.mpr
      rw [vwTruthAt_eq_true_iff nodes M k π t ⟨j, hj⟩ (by rw [hnd]; rfl),
        hunf, PCTLStarPath.Sat]
      simp only [suffixPath_suffixPath]
      constructor
      · intro hrt d
        have hprop : ∀ r, ρ (t + r) ⟨j, hj⟩ = true := by
          intro r
          induction r with
          | zero => simpa using hrt
          | succ r ihr =>
            have hs := hstep_al (t + r)
            rw [ihr] at hs
            exact (Bool.and_eq_true _ _ |>.mp hs.symm).2
        have hs := hstep_al (t + d)
        rw [hprop d] at hs
        have hti : ρ (t + d) ⟨i, hik⟩ = true := (Bool.and_eq_true _ _ |>.mp hs.symm).1
        rw [ih i hij hik (t + d)] at hti
        exact (vwTruthAt_eq_true_iff nodes M k π (t + d) ⟨i, hik⟩ hv.2).mp hti
      · intro hall
        by_contra hrf
        have hrf' : ρ t ⟨j, hj⟩ = false := Bool.eq_false_iff.mpr hrf
        have hall_true : ∀ d, ρ (t + d) ⟨i, hik⟩ = true := by
          intro d
          rw [ih i hij hik (t + d)]
          exact (vwTruthAt_eq_true_iff nodes M k π (t + d) ⟨i, hik⟩ hv.2).mpr (hall d)
        have hall_false : ∀ d, ρ (t + d) ⟨j, hj⟩ = false := by
          intro d
          induction d with
          | zero => simpa using hrf'
          | succ d ihd =>
            have hs := hstep_al (t + d)
            rw [ihd, hall_true d, Bool.true_and] at hs
            exact hs.symm
        obtain ⟨u, hut, huacc⟩ := hacc ⟨j, hj⟩ t
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hut
        simp only [vwAccAt, hnd, hik, ↓reduceDIte, hall_true d, hall_false d] at huacc
        exact Bool.false_ne_true huacc

end Semantics

/-! ### Product Transition Matrix, Spectral Bound, and Harmonic Invariance -/

section ProdMatrix

variable {n : ℕ}

/-- Product transition matrix `vwProdMat` on `Fin n × (Fin k → Bool)`:
entry `((s, a), (s', a'))` is `M.trans s s'` if `a` is an atom at `s`, `a'` is an atom at `s'`,
and `a → a'` is a valid automaton step, and `0` otherwise. -/
@[expose] def vwProdMat (M : DTMC (Fin n) ℕ) (nodes : List StarDAGNode)
    (stateVal : ℕ → Fin n → Bool) (k : ℕ) :
    Matrix (Fin n × (Fin k → Bool)) (Fin n × (Fin k → Bool)) ℝ :=
  fun u v =>
    if vwIsAtom nodes stateVal k u.1 u.2 = true ∧
        vwIsAtom nodes stateVal k v.1 v.2 = true ∧
        vwIsStep nodes k u.2 v.2 = true then
      M.trans u.1 v.1
    else 0

theorem vwProdMat_apply (M : DTMC (Fin n) ℕ) (nodes : List StarDAGNode)
    (stateVal : ℕ → Fin n → Bool) (k : ℕ) (u v : Fin n × (Fin k → Bool)) :
    vwProdMat M nodes stateVal k u v =
      if vwIsAtom nodes stateVal k u.1 u.2 = true ∧
          vwIsAtom nodes stateVal k v.1 v.2 = true ∧
          vwIsStep nodes k u.2 v.2 = true then
        M.trans u.1 v.1
      else 0 := rfl

theorem vwProdMat_nonneg (M : DTMC (Fin n) ℕ) (nodes : List StarDAGNode)
    (stateVal : ℕ → Fin n → Bool) (k : ℕ) (u v : Fin n × (Fin k → Bool)) :
    0 ≤ vwProdMat M nodes stateVal k u v := by
  unfold vwProdMat
  split_ifs
  · exact M.trans_nonneg u.1 v.1
  · exact le_rfl

theorem vwProdMat_colSum_atom_le {numAP : ℕ} (M : DTMC (Fin n) ℕ) (nodes : List StarDAGNode)
    (stateVal : ℕ → Fin n → Bool) (k : ℕ)
    (hvalid : ∀ j < k, (nodes.getD j (.stateAtom 0)).ValidAt nodes numAP j)
    (s s' : Fin n) (a' : Fin k → Bool) :
    ∑ a : Fin k → Bool, vwProdMat M nodes stateVal k (s, a) (s', a') ≤ M.trans s s' := by
  by_cases ha' : vwIsAtom nodes stateVal k s' a' = true
  · have hrew : ∀ a : Fin k → Bool,
        vwProdMat M nodes stateVal k (s, a) (s', a') =
          if a = vwPrevAtom nodes stateVal k s a' then M.trans s s' else 0 := by
      intro a
      unfold vwProdMat
      have hiff := vwIsAtom_and_vwIsStep_iff_eq_prevAtom nodes stateVal k hvalid s a a'
      by_cases heq : a = vwPrevAtom nodes stateVal k s a'
      · subst heq
        have hpair := hiff.mpr rfl
        simp only [hpair.1, ha', hpair.2, and_self, ↓reduceIte]
      · have hnot : ¬ (vwIsAtom nodes stateVal k s a = true ∧ vwIsStep nodes k a a' = true) :=
          fun h => heq (hiff.mp h)
        have hnot3 : ¬ (vwIsAtom nodes stateVal k s a = true ∧
            vwIsAtom nodes stateVal k s' a' = true ∧ vwIsStep nodes k a a' = true) :=
          fun ⟨h1, _, h3⟩ => hnot ⟨h1, h3⟩
        simp only [hnot3, ↓reduceIte, heq]
    simp_rw [hrew]
    simp
  · have hzero : ∀ a : Fin k → Bool, vwProdMat M nodes stateVal k (s, a) (s', a') = 0 := by
      intro a; simp [vwProdMat, ha']
    simp_rw [hzero]
    simpa using M.trans_nonneg s s'

private theorem transMat_pow_nonneg (M : DTMC (Fin n) ℕ) :
    ∀ (r : ℕ) (s s' : Fin n), 0 ≤ ((Matrix.of M.trans) ^ r) s s' := by
  intro r
  induction r with
  | zero =>
    intro s s'
    simp only [pow_zero, Matrix.one_apply]
    split_ifs <;> norm_num
  | succ r ih =>
    intro s s'
    rw [pow_succ', Matrix.mul_apply]
    exact Finset.sum_nonneg fun t _ => mul_nonneg (M.trans_nonneg s t) (ih t s')

private theorem transMat_pow_rowSum (M : DTMC (Fin n) ℕ) :
    ∀ (r : ℕ) (s : Fin n), ∑ s' : Fin n, ((Matrix.of M.trans) ^ r) s s' = 1 := by
  intro r
  induction r with
  | zero =>
    intro s
    simp [Matrix.one_apply]
  | succ r ih =>
    intro s
    simp_rw [pow_succ', Matrix.mul_apply]
    rw [Finset.sum_comm]
    calc ∑ t : Fin n, ∑ s' : Fin n, M.trans s t * ((Matrix.of M.trans) ^ r) t s'
        = ∑ t : Fin n, M.trans s t * ∑ s' : Fin n, ((Matrix.of M.trans) ^ r) t s' := by
          refine Finset.sum_congr rfl fun t _ => (Finset.mul_sum _ _ _).symm
      _ = ∑ t : Fin n, M.trans s t := by simp [ih]
      _ = 1 := M.trans_sum_one s

theorem vwProdMat_pow_nonneg (M : DTMC (Fin n) ℕ) (nodes : List StarDAGNode)
    (stateVal : ℕ → Fin n → Bool) (k : ℕ) :
    ∀ (r : ℕ) (u v : Fin n × (Fin k → Bool)), 0 ≤ ((vwProdMat M nodes stateVal k) ^ r) u v := by
  intro r
  induction r with
  | zero =>
    intro u v
    simp only [pow_zero, Matrix.one_apply]
    split_ifs <;> norm_num
  | succ r ih =>
    intro u v
    rw [pow_succ', Matrix.mul_apply]
    exact Finset.sum_nonneg fun w _ => mul_nonneg (vwProdMat_nonneg M nodes stateVal k u w) (ih w v)

/-- By reverse determinism, summing the `r`-th power of `vwProdMat` over starting atoms `a` is
bounded above by the `r`-step transition probability of `M`. -/
theorem vwProdMat_pow_colSum_atom_le {numAP : ℕ} (M : DTMC (Fin n) ℕ) (nodes : List StarDAGNode)
    (stateVal : ℕ → Fin n → Bool) (k : ℕ)
    (hvalid : ∀ j < k, (nodes.getD j (.stateAtom 0)).ValidAt nodes numAP j) :
    ∀ (r : ℕ) (s s' : Fin n) (a' : Fin k → Bool),
      ∑ a : Fin k → Bool, ((vwProdMat M nodes stateVal k) ^ r) (s, a) (s', a') ≤
        ((Matrix.of M.trans) ^ r) s s' := by
  intro r
  induction r with
  | zero =>
    intro s s' a'
    simp only [pow_zero, Matrix.one_apply, Prod.mk.injEq]
    by_cases hs : s = s'
    · subst hs
      simp
    · simp [hs]
  | succ r ih =>
    intro s s' a'
    simp_rw [pow_succ', Matrix.mul_apply]
    rw [Finset.sum_comm]
    calc ∑ w : Fin n × (Fin k → Bool),
            ∑ a : Fin k → Bool,
              vwProdMat M nodes stateVal k (s, a) w *
                ((vwProdMat M nodes stateVal k) ^ r) w (s', a')
        = ∑ w : Fin n × (Fin k → Bool),
            (∑ a : Fin k → Bool, vwProdMat M nodes stateVal k (s, a) w) *
              ((vwProdMat M nodes stateVal k) ^ r) w (s', a') := by
          refine Finset.sum_congr rfl fun w _ => (Finset.sum_mul _ _ _).symm
      _ ≤ ∑ w : Fin n × (Fin k → Bool),
            M.trans s w.1 * ((vwProdMat M nodes stateVal k) ^ r) w (s', a') := by
          refine Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_right ?_
            (vwProdMat_pow_nonneg M nodes stateVal k r w (s', a'))
          exact vwProdMat_colSum_atom_le M nodes stateVal k hvalid s w.1 w.2
      _ = ∑ t : Fin n, M.trans s t *
            ∑ b : Fin k → Bool, ((vwProdMat M nodes stateVal k) ^ r) (t, b) (s', a') := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun t _ => by
            dsimp only
            exact (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ t : Fin n, M.trans s t * ((Matrix.of M.trans) ^ r) t s' := by
          refine Finset.sum_le_sum fun t _ =>
            mul_le_mul_of_nonneg_left (ih t s' a') (M.trans_nonneg s t)

/-- Every column sum of every power `(vwProdMat)^r` is bounded by `n` (independent of `r`). -/
theorem vwProdMat_pow_colSum_le {numAP : ℕ} (M : DTMC (Fin n) ℕ) (nodes : List StarDAGNode)
    (stateVal : ℕ → Fin n → Bool) (k : ℕ)
    (hvalid : ∀ j < k, (nodes.getD j (.stateAtom 0)).ValidAt nodes numAP j)
    (r : ℕ) (v : Fin n × (Fin k → Bool)) :
    ∑ u : Fin n × (Fin k → Bool), ((vwProdMat M nodes stateVal k) ^ r) u v ≤ (n : ℝ) := by
  rw [Fintype.sum_prod_type]
  calc ∑ s : Fin n, ∑ a : Fin k → Bool, ((vwProdMat M nodes stateVal k) ^ r) (s, a) v
      ≤ ∑ s : Fin n, ((Matrix.of M.trans) ^ r) s v.1 :=
        Finset.sum_le_sum fun s _ =>
          vwProdMat_pow_colSum_atom_le M nodes stateVal k hvalid r s v.1 v.2
    _ ≤ ∑ _s : Fin n, (1 : ℝ) := by
        refine Finset.sum_le_sum fun s _ => ?_
        have hle : ((Matrix.of M.trans) ^ r) s v.1 ≤
            ∑ s' : Fin n, ((Matrix.of M.trans) ^ r) s s' :=
          Finset.single_le_sum (fun s' _ => transMat_pow_nonneg M r s s') (Finset.mem_univ v.1)
        linarith [transMat_pow_rowSum M r s]
    _ = (n : ℝ) := by simp

end ProdMatrix

section ProbVec

variable {n : ℕ} [MeasurableSpace (Fin n)] [DiscreteMeasurableSpace (Fin n)]

/-- The exact product probability vector `z(s, a) = μ_s({π | vwTruthAt π 0 = a})`. -/
noncomputable def vwProbVec (M : DTMC (Fin n) ℕ) (nodes : List StarDAGNode) (k : ℕ)
    (u : Fin n × (Fin k → Bool)) : ℝ :=
  M.prob u.1 {π | vwTruthAt nodes M k π 0 = u.2}

theorem vwProbVec_eq (M : DTMC (Fin n) ℕ) (nodes : List StarDAGNode) (k : ℕ)
    (u : Fin n × (Fin k → Bool)) :
    vwProbVec M nodes k u = M.prob u.1 {π | vwTruthAt nodes M k π 0 = u.2} := by
  rfl

theorem vwTruthAt_suffixPath (nodes : List StarDAGNode) (M : DTMC (Fin n) ℕ) (k : ℕ)
    (π : ℕ → Fin n) (t : ℕ) :
    vwTruthAt nodes M k (DTMC.suffixPath π t) 0 = vwTruthAt nodes M k π t := by
  funext j
  unfold vwTruthAt
  rw [DTMC.suffixPath_zero]

theorem measurableSet_vwTruthAt_eq (nodes : List StarDAGNode) (M : DTMC (Fin n) ℕ) (k : ℕ)
    (a : Fin k → Bool) :
    MeasurableSet {π : ℕ → Fin n | vwTruthAt nodes M k π 0 = a} := by
  have heq : {π : ℕ → Fin n | vwTruthAt nodes M k π 0 = a} =
      ⋂ j : Fin k, {π : ℕ → Fin n | vwTruthAt nodes M k π 0 j = a j} := by
    ext π; simp [funext_iff]
  rw [heq]
  refine MeasurableSet.iInter fun j => ?_
  by_cases hst : (nodes.getD j.1 (.stateAtom 0)).isState = true
  · by_cases ha : a j = false
    · have : {π : ℕ → Fin n | vwTruthAt nodes M k π 0 j = a j} = Set.univ := by
        ext π; unfold vwTruthAt; rw [hst, ha]; simp
      rw [this]; exact MeasurableSet.univ
    · have : {π : ℕ → Fin n | vwTruthAt nodes M k π 0 j = a j} = ∅ := by
        ext π; unfold vwTruthAt; rw [hst]; simp [Ne.symm ha]
      rw [this]; exact MeasurableSet.empty
  · have hpf : (nodes.getD j.1 (.stateAtom 0)).isState = false := Bool.eq_false_iff.mpr hst
    have hsuf0 : ∀ π : ℕ → Fin n, DTMC.suffixPath π 0 = π := DTMC.suffixPath_zero
    by_cases ha : a j = true
    · have : {π : ℕ → Fin n | vwTruthAt nodes M k π 0 j = a j} =
          {π : ℕ → Fin n | (PCTLStarDAG.unfoldPath nodes j.1).Sat M π} := by
        ext π
        rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, ha,
          vwTruthAt_eq_true_iff nodes M k π 0 j hpf, hsuf0]
      rw [this]
      exact (PCTLStarDAG.unfoldPath nodes j.1).measurableSet_sat M
    · have haf : a j = false := Bool.eq_false_iff.mpr ha
      have : {π : ℕ → Fin n | vwTruthAt nodes M k π 0 j = a j} =
          {π : ℕ → Fin n | (PCTLStarDAG.unfoldPath nodes j.1).Sat M π}ᶜ := by
        ext π
        rw [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_ofPred_eq, haf,
          Bool.eq_false_iff, ne_eq, vwTruthAt_eq_true_iff nodes M k π 0 j hpf, hsuf0]
      rw [this]
      exact ((PCTLStarDAG.unfoldPath nodes j.1).measurableSet_sat M).compl

theorem vwProbVec_nonneg (M : DTMC (Fin n) ℕ) (nodes : List StarDAGNode) (k : ℕ)
    (u : Fin n × (Fin k → Bool)) : 0 ≤ vwProbVec M nodes k u :=
  M.prob_nonneg u.1 _

theorem vwProbVec_eq_zero_of_not_isAtom {numAP : ℕ} (M : DTMC (Fin n) ℕ)
    (nodes : List StarDAGNode) (stateVal : ℕ → Fin n → Bool) (k : ℕ)
    (hvalid : ∀ j < k, (nodes.getD j (.stateAtom 0)).ValidAt nodes numAP j)
    (hstate : ∀ i < k, (nodes.getD i (.stateAtom 0)).isState = true →
      ∀ s : Fin n, stateVal i s = true ↔ (PCTLStarDAG.unfoldState nodes i).Sat M s)
    (u : Fin n × (Fin k → Bool)) (hnot : vwIsAtom nodes stateVal k u.1 u.2 ≠ true) :
    vwProbVec M nodes k u = 0 := by
  unfold vwProbVec
  rw [← M.prob_inter_validPaths]
  have hempty : {π : ℕ → Fin n | vwTruthAt nodes M k π 0 = u.2} ∩ M.ValidPaths u.1 = ∅ := by
    ext π
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, DTMC.mem_validPaths_iff,
      Set.mem_empty_iff_false, iff_false, not_and]
    intro heq h0 _
    have hat := vwTruthAt_isAtom nodes M stateVal k hvalid hstate π 0
    rw [heq, h0] at hat
    exact hnot hat
  rw [hempty, M.prob_empty]

private theorem prob_biUnion_finset_disjoint {ι : Type*} (M : DTMC (Fin n) ℕ) (s : Fin n)
    (S : Finset ι) (f : ι → Set (ℕ → Fin n))
    (hmeas : ∀ i ∈ S, MeasurableSet (f i))
    (hdisj : (S : Set ι).PairwiseDisjoint f) :
    M.prob s (⋃ i ∈ S, f i) = ∑ i ∈ S, M.prob s (f i) := by
  simp only [DTMC.prob_eq_toReal]
  rw [measure_biUnion_finset hdisj hmeas,
    ENNReal.toReal_sum (fun i _ => measure_ne_top _ _)]

/-- For every state `s`, the atom probabilities `vwProbVec (s, a)` sum to `1`. -/
theorem vwProbVec_sum_eq_one (M : DTMC (Fin n) ℕ) (nodes : List StarDAGNode) (k : ℕ) (s : Fin n) :
    ∑ a : Fin k → Bool, vwProbVec M nodes k (s, a) = 1 := by
  have huniv : (⋃ a ∈ (Finset.univ : Finset (Fin k → Bool)),
      {π : ℕ → Fin n | vwTruthAt nodes M k π 0 = a}) = Set.univ := by
    ext π
    simp
  have hdisj : ((Finset.univ : Finset (Fin k → Bool)) : Set (Fin k → Bool)).PairwiseDisjoint
      (fun a => {π : ℕ → Fin n | vwTruthAt nodes M k π 0 = a}) := by
    intro a₁ _ a₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro π h1 h2
    exact hne (h1.symm.trans h2)
  have hsum := prob_biUnion_finset_disjoint M s Finset.univ
    (fun a => {π : ℕ → Fin n | vwTruthAt nodes M k π 0 = a})
    (fun a _ => measurableSet_vwTruthAt_eq nodes M k a) hdisj
  rw [huniv, M.prob_univ] at hsum
  exact hsum.symm

/-- The probability of satisfying path node `pathRoot` from `s` equals the sum of `vwProbVec (s, a)`
over all atoms `a` with `a pathRoot = true`. -/
theorem prob_unfoldPath_eq_sum_vwProbVec (M : DTMC (Fin n) ℕ) (nodes : List StarDAGNode) (k : ℕ)
    (pathRoot : Fin k) (hpath : (nodes.getD pathRoot.1 (.stateAtom 0)).isState = false)
    (s : Fin n) :
    M.prob s {π | (PCTLStarDAG.unfoldPath nodes pathRoot.1).Sat M π} =
      ∑ a : Fin k → Bool, if a pathRoot = true then vwProbVec M nodes k (s, a) else 0 := by
  let S : Finset (Fin k → Bool) := Finset.univ.filter (fun a => a pathRoot = true)
  have hsuf0 : ∀ π : ℕ → Fin n, DTMC.suffixPath π 0 = π := DTMC.suffixPath_zero
  have hunion : {π : ℕ → Fin n | (PCTLStarDAG.unfoldPath nodes pathRoot.1).Sat M π} =
      ⋃ a ∈ S, {π : ℕ → Fin n | vwTruthAt nodes M k π 0 = a} := by
    ext π
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, S, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hsat
      refine ⟨vwTruthAt nodes M k π 0, ?_, rfl⟩
      exact (vwTruthAt_eq_true_iff nodes M k π 0 pathRoot hpath).mpr (by simpa [hsuf0] using hsat)
    · rintro ⟨a, ha, heq⟩
      rw [← heq] at ha
      simpa [hsuf0] using (vwTruthAt_eq_true_iff nodes M k π 0 pathRoot hpath).mp ha
  have hdisj : (S : Set (Fin k → Bool)).PairwiseDisjoint
      (fun a => {π : ℕ → Fin n | vwTruthAt nodes M k π 0 = a}) := by
    intro a₁ _ a₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro π h1 h2
    exact hne (h1.symm.trans h2)
  rw [hunion, prob_biUnion_finset_disjoint M s S _
    (fun a _ => measurableSet_vwTruthAt_eq nodes M k a) hdisj]
  simp only [S, Finset.sum_filter, vwProbVec]

/-- **Harmonic Invariance**: the exact probability vector `vwProbVec` is a right fixed vector of
the product transition matrix `vwProdMat`. -/
theorem vwProdMat_mulVec_vwProbVec {numAP : ℕ} (M : DTMC (Fin n) ℕ) (nodes : List StarDAGNode)
    (stateVal : ℕ → Fin n → Bool) (k : ℕ)
    (hvalid : ∀ j < k, (nodes.getD j (.stateAtom 0)).ValidAt nodes numAP j)
    (hstate : ∀ i < k, (nodes.getD i (.stateAtom 0)).isState = true →
      ∀ s : Fin n, stateVal i s = true ↔ (PCTLStarDAG.unfoldState nodes i).Sat M s) :
    Matrix.mulVec (vwProdMat M nodes stateVal k) (vwProbVec M nodes k) = vwProbVec M nodes k := by
  funext ⟨s, a⟩
  simp only [Matrix.mulVec, dotProduct]
  by_cases ha : vwIsAtom nodes stateVal k s a = true
  · let E : Set (ℕ → Fin n) := {π | vwIsStep nodes k a (vwTruthAt nodes M k π 0) = true}
    have hE_eq : E = ⋃ a' ∈ (Finset.univ.filter (fun a' => vwIsStep nodes k a a' = true)),
        {π | vwTruthAt nodes M k π 0 = a'} := by
      ext π
      simp [E]
    have hE_meas : MeasurableSet E := by
      rw [hE_eq]
      exact Finset.measurableSet_biUnion _ fun a' _ => measurableSet_vwTruthAt_eq nodes M k a'
    have hpre_eq :
        {π : ℕ → Fin n | vwTruthAt nodes M k π 0 = a} ∩ M.ValidPaths s =
          (DTMC.shiftPath ⁻¹' E) ∩ M.ValidPaths s := by
      ext π
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, E]
      constructor
      · rintro ⟨heq, hval⟩
        refine ⟨?_, hval⟩
        rw [vwTruthAt_shift, ← heq]
        exact vwTruthAt_isStep nodes M k hvalid π 0
      · rintro ⟨hstep, hval⟩
        refine ⟨?_, hval⟩
        rw [vwTruthAt_shift] at hstep
        have hat0 := vwTruthAt_isAtom nodes M stateVal k hvalid hstate π 0
        rw [hval.1] at hat0
        have hst0 := vwTruthAt_isStep nodes M k hvalid π 0
        have hiff := vwIsAtom_and_vwIsStep_iff_eq_prevAtom nodes stateVal k hvalid s
        have heq1 := (hiff (vwTruthAt nodes M k π 0) (vwTruthAt nodes M k π 1)).mp ⟨hat0, hst0⟩
        have heq2 := (hiff a (vwTruthAt nodes M k π 1)).mp ⟨ha, hstep⟩
        exact heq1.trans heq2.symm
    have hprob_shift : vwProbVec M nodes k (s, a) =
        ∑ s' : Fin n, M.trans s s' * M.prob s' E := by
      unfold vwProbVec
      rw [← M.prob_inter_validPaths, hpre_eq, M.prob_inter_validPaths,
        M.prob_preimage_shift s hE_meas]
    have hE_prob : ∀ s' : Fin n,
        M.prob s' E =
          ∑ a' : Fin k → Bool,
            if vwIsAtom nodes stateVal k s' a' = true ∧ vwIsStep nodes k a a' = true then
              vwProbVec M nodes k (s', a')
            else 0 := by
      intro s'
      rw [hE_eq]
      have hdisj : ((Finset.univ.filter (fun a' => vwIsStep nodes k a a' = true) :
          Finset (Fin k → Bool)) : Set (Fin k → Bool)).PairwiseDisjoint
          (fun a' => {π : ℕ → Fin n | vwTruthAt nodes M k π 0 = a'}) := by
        intro a₁ _ a₂ _ hne
        rw [Function.onFun, Set.disjoint_left]
        intro π h1 h2
        exact hne (h1.symm.trans h2)
      rw [prob_biUnion_finset_disjoint M s' _ _
        (fun a' _ => measurableSet_vwTruthAt_eq nodes M k a') hdisj, Finset.sum_filter]
      refine Finset.sum_congr rfl fun a' _ => ?_
      by_cases hst' : vwIsStep nodes k a a' = true
      · by_cases hat' : vwIsAtom nodes stateVal k s' a' = true
        · simp [hst', hat', vwProbVec]
        · simp only [hst', hat', ↓reduceIte]
          exact vwProbVec_eq_zero_of_not_isAtom M nodes stateVal k hvalid hstate (s', a') hat'
      · simp [hst']
    rw [hprob_shift, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun s' _ => ?_
    rw [hE_prob s', Finset.mul_sum]
    refine Finset.sum_congr rfl fun a' _ => ?_
    simp only [vwProdMat, ha, true_and]
    split_ifs <;> ring
  · have hz : vwProbVec M nodes k (s, a) = 0 :=
      vwProbVec_eq_zero_of_not_isAtom M nodes stateVal k hvalid hstate (s, a) ha
    rw [hz]
    refine Finset.sum_eq_zero fun v _ => ?_
    simp [vwProdMat, ha]

end ProbVec

end Papers.arxiv_2306_05806
