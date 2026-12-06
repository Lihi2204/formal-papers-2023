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

public import Papers.arxiv_2310_13140.Primitives
public import CslibFrontier.Computability.Circuit.Boolean.Tournament
public import Mathlib.Analysis.Asymptotics.Defs
import CslibFrontier.Computability.Circuit.Boolean.Simps
import Mathlib.Analysis.Asymptotics.Basic
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.Ring

/-!
# Blind Min/Max, Blind Sorting (Algorithm 5), and Table 2 Complexity Bounds

Formalizes Section 3.4 (*Applications of BEF*, Algorithm 5 `algo:sorting`, `main.tex:291-320`)
and Table 2 (*Runtime Complexity for Blind Algorithms*, `tab:blind-runtime`, `main.tex:521-540`)
of Lee and Clark (`arXiv:2310.13140`).

## Main definitions

* `Papers.arxiv_2310_13140.blindMinCircuit`,
  `Papers.arxiv_2310_13140.blindMaxCircuit`: blind argmin/min and argmax/max circuits over
  `m + 1` keyed records, directly reusing `Cslib.Circuits.Boolean.packedTournamentCircuit`.
* `Papers.arxiv_2310_13140.swapAdjacentCircuit`: single adjacent compare-and-swap layer on a
  packed array of `n` keyed records of width `k + p`.
* `Papers.arxiv_2310_13140.blindInsertPassCircuit`: inner `while j > 0` bubble-insertion pass
  of Algorithm 5 (`main.tex:305-309`).
* `Papers.arxiv_2310_13140.blindSortCircuit`: exact oblivious insertion-sort circuit of
  Algorithm 5 (`algo:sorting`, `main.tex:299-312`) for both ascending and descending orders.

## Main results

* `Papers.arxiv_2310_13140.exists_eval_blindMinCircuit`,
  `Papers.arxiv_2310_13140.blindMin_fhe`,
  `Papers.arxiv_2310_13140.exists_eval_blindMaxCircuit`,
  `Papers.arxiv_2310_13140.blindMax_fhe`: blind minimum/maximum selection correctness and
  zero-IRDE FHE evaluation.
* `Papers.arxiv_2310_13140.blindSortCircuit_perm`: Algorithm 5 preserves the multiset of
  keyed records (including payload bits).
* `Papers.arxiv_2310_13140.monotone_blindSortCircuit`,
  `Papers.arxiv_2310_13140.antitone_blindSortCircuit`: Algorithm 5 outputs records sorted in
  ascending or descending key order.
* `Papers.arxiv_2310_13140.exists_blindSortCircuit_head_isMin`,
  `Papers.arxiv_2310_13140.exists_blindSortCircuit_last_isMax`: index `0` achieves the minimum
  key (for Gini-impurity feature selection) and index `n - 1` achieves the maximum key (for
  information-gain feature selection, `main.tex:386`).
* `Papers.arxiv_2310_13140.size_blindSortCircuit`: exact gate count
  `(n * (n - 1) / 2) * (5 * k + 6 * (k + p) + 2)`.
* `Papers.arxiv_2310_13140.blindSort_fhe`: zero-IRDE homomorphic execution of Algorithm 5.
* `Papers.arxiv_2310_13140.blindComparison_size_isBigO`,
  `Papers.arxiv_2310_13140.blindSelection_size_isBigO`,
  `Papers.arxiv_2310_13140.blindOrdering_size_isBigO`,
  `Papers.arxiv_2310_13140.blindMin_size_isBigO`,
  `Papers.arxiv_2310_13140.blindMax_size_isBigO`,
  `Papers.arxiv_2310_13140.blindSort_size_isBigO`: asymptotic runtime complexity bounds of
  Table 2 (`tab:blind-runtime`).
-/

public section

namespace Papers.arxiv_2310_13140

open Cslib Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean
open Cslib.Crypto.Homomorphic Cslib.Probability Filter Asymptotics

/-! ### Blind Min/Max (Section 3.4 & Table 2) -/

/-- Blind minimum/argmin circuit over `m + 1` packed keyed records of key width `k` and payload
width `p`, directly reusing `Cslib.Circuits.Boolean.packedTournamentCircuit`. -/
public abbrev blindMinCircuit (k p m : ℕ) :
    Circuit Boolean.signature ((m + 1) * (k + p)) (k + p) :=
  Cslib.Circuits.Boolean.packedTournamentCircuit k p m

/-- `blindMinCircuit` outputs an input record whose key is minimal among all `m + 1` records. -/
theorem exists_eval_blindMinCircuit {k p m : ℕ} (records : Fin (m + 1) → BitString (k + p)) :
    ∃ i, (blindMinCircuit k p m).eval Boolean.interpretation (packRecords records) = records i ∧
      ∀ j, BitString.equivFin k (recordKey (records i)) ≤
        BitString.equivFin k (recordKey (records j)) :=
  exists_eval_packedTournamentCircuit records

/-- Exact gate count of `blindMinCircuit`: `m * (8 * k + 3 * p + 2)` (`O(m * k)` for unkeyed
`k`-bit words, matching Table 2). -/
theorem size_blindMinCircuit (k p m : ℕ) :
    (blindMinCircuit k p m).size = m * (8 * k + 3 * p + 2) :=
  size_packedTournamentCircuit k p m

/-- Depth bound of `blindMinCircuit`: at most `(4 * k + 4) * ⌈log₂ (m + 1)⌉`. -/
theorem depth_blindMinCircuit_le (k p m : ℕ) :
    (blindMinCircuit k p m).depth ≤ (4 * k + 4) * Nat.clog 2 (m + 1) :=
  depth_packedTournamentCircuit_le k p m

/-- Non-interactive FHE correctness of blind minimum selection (zero IRDE rounds). -/
theorem blindMin_fhe {E : FHEScheme} {secretWidth ciphertextWidth : ℕ → ℕ}
    (D : DecryptionCircuits E secretWidth ciphertextWidth)
    (hE : E.Correct) (hwidth : E.FixedWidth secretWidth ciphertextWidth)
    (hD : Scheme.Bootstrappable D) (n : ℕ) (keys : List Bool × List Bool)
    (hkeys : keys ∈ (ProbComp.eval ((FixedKey.scheme D).keyGen n)).support)
    {k p m : ℕ} (records : Fin (m + 1) → BitString (k + p))
    (inputs outputs : List (List Bool))
    (hinputs : (FixedKey.scheme D).EncryptedWires ciphertextWidth n keys.2
      (List.ofFn (packRecords records)) inputs)
    (houtputs : outputs ∈
      (ProbComp.eval (blindEvaluate D n keys.1 (blindMinCircuit k p m) inputs)).support) :
    ∃ i, (FixedKey.scheme D).EncryptedWires ciphertextWidth n keys.2
        (List.ofFn (records i)) outputs ∧
      ∀ j, BitString.equivFin k (recordKey (records i)) ≤
        BitString.equivFin k (recordKey (records j)) := by
  have heval := blindEvaluate_correct D hE hwidth hD n keys hkeys (blindMinCircuit k p m)
    (packRecords records) inputs hinputs outputs houtputs
  obtain ⟨i, hi, hmin⟩ := exists_eval_blindMinCircuit records
  rw [hi] at heval
  exact ⟨i, heval, hmin⟩

private def flipKeyFn {k p : ℕ} (r : BitString (k + p)) : BitString (k + p) :=
  fun w => if w.val < k then !r w else r w

private lemma flipKeyFn_flipKeyFn {k p : ℕ} (r : BitString (k + p)) :
    flipKeyFn (k := k) (p := p) (flipKeyFn (k := k) (p := p) r) = r := by
  funext w
  dsimp [flipKeyFn]
  split_ifs <;> simp

private lemma recordKey_flipKeyFn {k p : ℕ} (r : BitString (k + p)) :
    recordKey (k := k) (p := p) (flipKeyFn (k := k) (p := p) r) = (recordKey r)ᶜ := by
  funext i
  simp [recordKey, flipKeyFn, i.isLt]

private lemma equivFin_compl_add {k : ℕ} (u : BitString k) :
    (BitString.equivFin k uᶜ : ℕ) + (BitString.equivFin k u : ℕ) = 2 ^ k - 1 := by
  have h1 : (BitString.equivFin k uᶜ : ℕ) = (BitString.equivBitVec uᶜ).toNat :=
    (BitString.toNat_equivBitVec_eq_equivFin uᶜ).symm
  have h2 : (BitString.equivFin k u : ℕ) = (BitString.equivBitVec u).toNat :=
    (BitString.toNat_equivBitVec_eq_equivFin u).symm
  rw [h1, h2, BitString.equivBitVec_compl, BitVec.toNat_not]
  have hlt : (BitString.equivBitVec u).toNat < 2 ^ k := BitVec.isLt _
  omega

private lemma equivFin_compl_le_iff {k : ℕ} (u v : BitString k) :
    BitString.equivFin k uᶜ ≤ BitString.equivFin k vᶜ ↔
      BitString.equivFin k v ≤ BitString.equivFin k u := by
  have hu := equivFin_compl_add u
  have hv := equivFin_compl_add v
  simp only [Fin.le_def]
  omega

private def flipKeyCircuit (k p : ℕ) : Circuit Boolean.signature (k + p) (k + p) :=
  (Circuit.pi fun i : Fin k =>
    Circuit.oneGate Boolean.Op.not (fun _ => Fin.castAdd p i)).append
    (Circuit.wiring Boolean.signature (Fin.natAdd k))

private lemma eval_flipKeyCircuit (k p : ℕ) (r : BitString (k + p)) :
    (flipKeyCircuit k p).eval Boolean.interpretation r = flipKeyFn (k := k) (p := p) r := by
  funext w
  dsimp [flipKeyCircuit, flipKeyFn]
  rw [Circuit.eval_append]
  by_cases hw : w.val < k
  · have hw' : w = Fin.castAdd p ⟨w.val, hw⟩ := Fin.ext rfl
    rw [hw', Fin.append_left]
    simp [hw, Circuit.eval_pi, Boolean.interpretation]
  · have hge : k ≤ w.val := Nat.le_of_not_lt hw
    have hlt : w.val - k < p := by omega
    have hw' : w = Fin.natAdd k ⟨w.val - k, hlt⟩ := Fin.ext (by simp [Nat.add_sub_of_le hge])
    rw [hw', Fin.append_right]
    simp [hw, Nat.add_sub_of_le hge]

private lemma size_flipKeyCircuit (k p : ℕ) : (flipKeyCircuit k p).size = k := by
  simp [flipKeyCircuit, circuit_simps]

private def flipAllKeysCircuit (k p m : ℕ) :
    Circuit Boolean.signature ((m + 1) * (k + p)) ((m + 1) * (k + p)) :=
  Circuit.pi fun w =>
    if (finProdFinEquiv.symm w).2.val < k then
      Circuit.oneGate Boolean.Op.not (fun _ => w)
    else
      Circuit.wiring Boolean.signature (fun _ => w)

private lemma eval_flipAllKeysCircuit (k p m : ℕ) (records : Fin (m + 1) → BitString (k + p)) :
    (flipAllKeysCircuit k p m).eval Boolean.interpretation (packRecords records) =
      packRecords fun i => flipKeyFn (k := k) (p := p) (records i) := by
  funext w
  rw [flipAllKeysCircuit, Circuit.eval_pi]
  have hmod : (finProdFinEquiv.symm w).2.val = w.val % (k + p) := rfl
  dsimp only [packRecords, BitString.blocksEquiv, Equiv.coe_fn_symm_mk]
  split_ifs with hw
  · have hlt : w.val % (k + p) < k := by rwa [← hmod]
    simp [flipKeyFn, hlt, Boolean.interpretation]
  · have hge : ¬w.val % (k + p) < k := by rwa [← hmod]
    simp [flipKeyFn, hge]

private lemma size_flipAllKeysCircuit (k p m : ℕ) :
    (flipAllKeysCircuit k p m).size = (m + 1) * k := by
  rw [flipAllKeysCircuit, Circuit.size_pi]
  have hsum :
      (∑ w : Fin ((m + 1) * (k + p)),
        (if (finProdFinEquiv.symm w).2.val < k then
          Circuit.oneGate Boolean.Op.not (fun _ => w)
        else Circuit.wiring Boolean.signature (fun _ => w)).size) =
      ∑ pair : Fin (m + 1) × Fin (k + p), if pair.2.val < k then 1 else 0 := by
    refine Fintype.sum_equiv finProdFinEquiv.symm _ _ fun w => ?_
    split_ifs <;> simp [circuit_simps]
  rw [hsum, Fintype.sum_prod_type]
  have hinner : (∑ b : Fin (k + p), if (b : ℕ) < k then 1 else 0) = k := by
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
    have hcard : (Finset.univ.filter fun b : Fin (k + p) => (b : ℕ) < k) =
        Finset.univ.map ⟨Fin.castAdd p, Fin.castAdd_injective k p⟩ := by
      ext b
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Function.Embedding.coeFn_mk]
      constructor
      · intro hb
        exact ⟨⟨b.val, hb⟩, Fin.ext rfl⟩
      · rintro ⟨a, rfl⟩
        exact a.isLt
    rw [hcard, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  simp only [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- Blind maximum/argmax circuit over `m + 1` packed keyed records of key width `k` and payload
width `p`: flips the `k`-bit keys, applies `blindMinCircuit`, and flips the winning key back. -/
def blindMaxCircuit (k p m : ℕ) :
    Circuit Boolean.signature ((m + 1) * (k + p)) (k + p) :=
  (flipKeyCircuit k p).comp ((blindMinCircuit k p m).comp (flipAllKeysCircuit k p m))

/-- `blindMaxCircuit` outputs an input record whose key is maximal among all `m + 1` records. -/
theorem exists_eval_blindMaxCircuit {k p m : ℕ} (records : Fin (m + 1) → BitString (k + p)) :
    ∃ i, (blindMaxCircuit k p m).eval Boolean.interpretation (packRecords records) = records i ∧
      ∀ j, BitString.equivFin k (recordKey (records j)) ≤
        BitString.equivFin k (recordKey (records i)) := by
  have hmin := exists_eval_blindMinCircuit
    (fun i => flipKeyFn (k := k) (p := p) (records i))
  obtain ⟨i, hi, hle⟩ := hmin
  refine ⟨i, ?_, fun j => ?_⟩
  · simp only [blindMaxCircuit, Circuit.eval_comp, eval_flipAllKeysCircuit, hi, eval_flipKeyCircuit,
      flipKeyFn_flipKeyFn]
  · have h := hle j
    rw [recordKey_flipKeyFn, recordKey_flipKeyFn, equivFin_compl_le_iff] at h
    exact h

/-- Exact gate count of `blindMaxCircuit`: `m * (8 * k + 3 * p + 2) + (m + 2) * k`
(`O(m * k)` for unkeyed `k`-bit words, matching Table 2). -/
@[simp] theorem size_blindMaxCircuit (k p m : ℕ) :
    (blindMaxCircuit k p m).size = m * (8 * k + 3 * p + 2) + (m + 2) * k := by
  simp only [blindMaxCircuit, Circuit.size_comp, size_flipKeyCircuit, size_blindMinCircuit,
    size_flipAllKeysCircuit]
  ring

/-- Depth bound of `blindMaxCircuit`: at most `(4 * k + 4) * ⌈log₂ (m + 1)⌉ + 2`. -/
theorem depth_blindMaxCircuit_le (k p m : ℕ) :
    (blindMaxCircuit k p m).depth ≤ (4 * k + 4) * Nat.clog 2 (m + 1) + 2 := by
  have h1 : (flipKeyCircuit k p).depth ≤ 1 := by circuit_bound [flipKeyCircuit]
  have h2 : (flipAllKeysCircuit k p m).depth ≤ 1 := by
    rw [flipAllKeysCircuit]
    refine Circuit.depth_pi_le _ fun w => ?_
    split_ifs <;> circuit_bound
  have h3 := depth_blindMinCircuit_le k p m
  have hc1 := Circuit.depth_comp_le (flipKeyCircuit k p)
    ((blindMinCircuit k p m).comp (flipAllKeysCircuit k p m))
  have hc2 := Circuit.depth_comp_le (blindMinCircuit k p m) (flipAllKeysCircuit k p m)
  dsimp only [blindMaxCircuit]
  omega

/-- Non-interactive FHE correctness of blind maximum selection (zero IRDE rounds). -/
theorem blindMax_fhe {E : FHEScheme} {secretWidth ciphertextWidth : ℕ → ℕ}
    (D : DecryptionCircuits E secretWidth ciphertextWidth)
    (hE : E.Correct) (hwidth : E.FixedWidth secretWidth ciphertextWidth)
    (hD : Scheme.Bootstrappable D) (n : ℕ) (keys : List Bool × List Bool)
    (hkeys : keys ∈ (ProbComp.eval ((FixedKey.scheme D).keyGen n)).support)
    {k p m : ℕ} (records : Fin (m + 1) → BitString (k + p))
    (inputs outputs : List (List Bool))
    (hinputs : (FixedKey.scheme D).EncryptedWires ciphertextWidth n keys.2
      (List.ofFn (packRecords records)) inputs)
    (houtputs : outputs ∈
      (ProbComp.eval (blindEvaluate D n keys.1 (blindMaxCircuit k p m) inputs)).support) :
    ∃ i, (FixedKey.scheme D).EncryptedWires ciphertextWidth n keys.2
        (List.ofFn (records i)) outputs ∧
      ∀ j, BitString.equivFin k (recordKey (records j)) ≤
        BitString.equivFin k (recordKey (records i)) := by
  have heval := blindEvaluate_correct D hE hwidth hD n keys hkeys (blindMaxCircuit k p m)
    (packRecords records) inputs hinputs outputs houtputs
  obtain ⟨i, hi, hmax⟩ := exists_eval_blindMaxCircuit records
  rw [hi] at heval
  exact ⟨i, heval, hmax⟩

/-! ### Section 3.4: Blind Sorting (Algorithm 5) -/

/-- Plaintext semantics of a single adjacent compare-and-swap at indices `(j, j + 1)` on an array
of `n` keyed records of width `k + p`. -/
def compareSwapAdjacentFn {k p n : ℕ} (ascending : Bool) (j : ℕ) (hj : j + 1 < n)
    (arr : Fin n → BitString (k + p)) : Fin n → BitString (k + p) :=
  let a := arr ⟨j, Nat.lt_of_succ_lt hj⟩
  let b := arr ⟨j + 1, hj⟩
  let swap :=
    if ascending then
      decide (BitString.equivFin k (recordKey b) < BitString.equivFin k (recordKey a))
    else
      decide (BitString.equivFin k (recordKey a) ≤ BitString.equivFin k (recordKey b))
  fun i =>
    if i.val = j then (if swap then b else a)
    else if i.val = j + 1 then (if swap then a else b)
    else arr i

/-- Circuit performing one adjacent blind compare-and-swap at positions `(j, j + 1)` on a packed
array of `n` keyed `(k + p)`-bit records. -/
def swapAdjacentCircuit (k p n : ℕ) (ascending : Bool) (j : ℕ) (hj : j + 1 < n) :
    Circuit Boolean.signature (n * (k + p)) (n * (k + p)) :=
  let r := k + p
  let idx0 : Fin n := ⟨j, Nat.lt_of_succ_lt hj⟩
  let idx1 : Fin n := ⟨j + 1, hj⟩
  let extractPair : Circuit Boolean.signature (n * r) (r + r) :=
    Circuit.wiring Boolean.signature
      (Fin.addCases
        (fun b => finProdFinEquiv (idx0, b))
        (fun b => finProdFinEquiv (idx1, b)))
  let ordered : Circuit Boolean.signature (n * r) (r + r) :=
    (blindOrderingKeyedCircuit k p ascending).comp extractPair
  let combined : Circuit Boolean.signature (n * r) ((r + r) + n * r) :=
    ordered.append (Circuit.id Boolean.signature (n * r))
  let route : Fin (n * r) → Fin ((r + r) + n * r) := fun w =>
    let pair := finProdFinEquiv.symm w
    if pair.1.val = j then Fin.castAdd (n * r) (Fin.castAdd r pair.2)
    else if pair.1.val = j + 1 then Fin.castAdd (n * r) (Fin.natAdd r pair.2)
    else Fin.natAdd (r + r) w
  (Circuit.wiring Boolean.signature route).comp combined

/-- Exact block-level semantics of `swapAdjacentCircuit`. -/
theorem block_eval_swapAdjacentCircuit (k p n : ℕ) (ascending : Bool) (j : ℕ) (hj : j + 1 < n)
    (x : BitString (n * (k + p))) :
    BitString.block ((swapAdjacentCircuit k p n ascending j hj).eval Boolean.interpretation x) =
      compareSwapAdjacentFn ascending j hj (BitString.block x) := by
  have hextract : x ∘ Fin.addCases
      (fun b => finProdFinEquiv (⟨j, Nat.lt_of_succ_lt hj⟩, b))
      (fun b => finProdFinEquiv (⟨j + 1, hj⟩, b)) =
      Fin.append (BitString.block x ⟨j, Nat.lt_of_succ_lt hj⟩)
        (BitString.block x ⟨j + 1, hj⟩) := by
    funext w
    cases w using Fin.addCases <;>
      simp [BitString.block_apply, -Fin.natAdd_eq_addNat]
  funext i b
  simp only [BitString.block_apply, swapAdjacentCircuit, circuit_simps, hextract,
    Function.comp_id, Equiv.symm_apply_apply, compareSwapAdjacentFn]
  set a := BitString.block x ⟨j, Nat.lt_of_succ_lt hj⟩
  set c := BitString.block x ⟨j + 1, hj⟩
  cases ascending
  · simp only [Bool.false_eq_true, ↓reduceIte, eval_blindOrderingKeyedCircuit_desc]
    by_cases hlt : BitString.equivFin k (recordKey c) < BitString.equivFin k (recordKey a)
    · have hle : ¬ BitString.equivFin k (recordKey a) ≤ BitString.equivFin k (recordKey c) :=
        not_le.mpr hlt
      by_cases hi0 : i.val = j
      · simp [hlt, hle, hi0]
      · by_cases hi1 : i.val = j + 1
        · simp [hlt, hle, hi1, -Fin.natAdd_eq_addNat]
        · simp [hlt, hi0, hi1, BitString.block_apply]
    · have hle : BitString.equivFin k (recordKey a) ≤ BitString.equivFin k (recordKey c) :=
        not_lt.mp hlt
      by_cases hi0 : i.val = j
      · simp [hlt, hle, hi0]
      · by_cases hi1 : i.val = j + 1
        · simp [hlt, hle, hi1, -Fin.natAdd_eq_addNat]
        · simp [hlt, hi0, hi1, BitString.block_apply]
  · simp only [↓reduceIte, eval_blindOrderingKeyedCircuit_asc]
    by_cases hlt : BitString.equivFin k (recordKey c) < BitString.equivFin k (recordKey a)
    · by_cases hi0 : i.val = j
      · simp [hlt, hi0]
      · by_cases hi1 : i.val = j + 1
        · simp [hlt, hi1, -Fin.natAdd_eq_addNat]
        · simp [hlt, hi0, hi1, BitString.block_apply]
    · by_cases hi0 : i.val = j
      · simp [hlt, hi0]
      · by_cases hi1 : i.val = j + 1
        · simp [hlt, hi1, -Fin.natAdd_eq_addNat]
        · simp [hlt, hi0, hi1, BitString.block_apply]

/-- Exact gate count of `swapAdjacentCircuit`: one keyed blind ordering (`5k + 6(k + p) + 2`). -/
@[simp] theorem size_swapAdjacentCircuit (k p n : ℕ) (ascending : Bool) (j : ℕ) (hj : j + 1 < n) :
    (swapAdjacentCircuit k p n ascending j hj).size = 5 * k + 6 * (k + p) + 2 := by
  simp only [circuit_simps, swapAdjacentCircuit, size_blindOrderingKeyedCircuit]
  omega

/-- Plaintext inner pass of Algorithm 5 (`main.tex:305-309`): bubble index `j` down to `0` by
swapping `(j - 1, j), (j - 2, j - 1), ..., (0, 1)`. -/
def blindInsertPassFn {k p n : ℕ} (ascending : Bool) :
    (j : ℕ) → (hj : j < n) → (Fin n → BitString (k + p)) → (Fin n → BitString (k + p))
  | 0, _, arr => arr
  | j + 1, hj, arr =>
    blindInsertPassFn ascending j (Nat.lt_of_succ_lt hj)
      (compareSwapAdjacentFn ascending j hj arr)

/-- Plaintext prefix of Algorithm 5 (`main.tex:304-310`): run the outer loop for `i = 0, ..., m-1`.
-/
def blindSortPrefixFn {k p n : ℕ} (ascending : Bool) :
    (m : ℕ) → (hm : m ≤ n) → (Fin n → BitString (k + p)) → (Fin n → BitString (k + p))
  | 0, _, arr => arr
  | m + 1, hm, arr =>
    blindInsertPassFn ascending m hm
      (blindSortPrefixFn ascending m (Nat.le_of_succ_le hm) arr)

/-- Plaintext semantics of Algorithm 5 (`algo:sorting`, `main.tex:299-312`). -/
def blindSortFn {k p n : ℕ} (ascending : Bool)
    (arr : Fin n → BitString (k + p)) : Fin n → BitString (k + p) :=
  blindSortPrefixFn ascending n le_rfl arr

/-- Inner `while j > 0` circuit pass of Algorithm 5 (`main.tex:305-309`). -/
def blindInsertPassCircuit (k p n : ℕ) (ascending : Bool) :
    (j : ℕ) → (hj : j < n) → Circuit Boolean.signature (n * (k + p)) (n * (k + p))
  | 0, _ => Circuit.id Boolean.signature (n * (k + p))
  | j + 1, hj =>
    (blindInsertPassCircuit k p n ascending j (Nat.lt_of_succ_lt hj)).comp
      (swapAdjacentCircuit k p n ascending j hj)

/-- Prefix of Algorithm 5's outer loop (`i = 0, ..., m - 1`). -/
def blindSortPrefixCircuit (k p n : ℕ) (ascending : Bool) :
    (m : ℕ) → (hm : m ≤ n) → Circuit Boolean.signature (n * (k + p)) (n * (k + p))
  | 0, _ => Circuit.id Boolean.signature (n * (k + p))
  | m + 1, hm =>
    (blindInsertPassCircuit k p n ascending m hm).comp
      (blindSortPrefixCircuit k p n ascending m (Nat.le_of_succ_le hm))

/-- Algorithm 5 (`algo:sorting`, `main.tex:299-312`): complete oblivious blind insertion-sort
circuit on `n` keyed records of key width `k` and payload width `p`. -/
def blindSortCircuit (k p n : ℕ) (ascending : Bool) :
    Circuit Boolean.signature (n * (k + p)) (n * (k + p)) :=
  blindSortPrefixCircuit k p n ascending n le_rfl

private lemma block_eval_blindInsertPassCircuit (k p n : ℕ) (ascending : Bool) (j : ℕ)
    (hj : j < n) (x : BitString (n * (k + p))) :
    BitString.block ((blindInsertPassCircuit k p n ascending j hj).eval Boolean.interpretation x) =
      blindInsertPassFn ascending j hj (BitString.block x) := by
  induction j generalizing x with
  | zero =>
    simp [blindInsertPassCircuit, blindInsertPassFn, circuit_simps]
  | succ j ih =>
    simp only [blindInsertPassCircuit, blindInsertPassFn, circuit_simps, ih,
      block_eval_swapAdjacentCircuit]

private lemma block_eval_blindSortPrefixCircuit (k p n : ℕ) (ascending : Bool) (m : ℕ)
    (hm : m ≤ n) (x : BitString (n * (k + p))) :
    BitString.block ((blindSortPrefixCircuit k p n ascending m hm).eval Boolean.interpretation x) =
      blindSortPrefixFn ascending m hm (BitString.block x) := by
  induction m generalizing x with
  | zero =>
    simp [blindSortPrefixCircuit, blindSortPrefixFn, circuit_simps]
  | succ m ih =>
    simp only [blindSortPrefixCircuit, blindSortPrefixFn, circuit_simps,
      block_eval_blindInsertPassCircuit, ih]

/-- Block-level semantic characterization of Algorithm 5 (`blindSortCircuit`). -/
theorem block_eval_blindSortCircuit (k p n : ℕ) (ascending : Bool)
    (x : BitString (n * (k + p))) :
    BitString.block ((blindSortCircuit k p n ascending).eval Boolean.interpretation x) =
      blindSortFn ascending (BitString.block x) :=
  block_eval_blindSortPrefixCircuit k p n ascending n le_rfl x

private lemma size_blindInsertPassCircuit (k p n : ℕ) (ascending : Bool) (j : ℕ) (hj : j < n) :
    (blindInsertPassCircuit k p n ascending j hj).size = j * (5 * k + 6 * (k + p) + 2) := by
  induction j with
  | zero => simp [blindInsertPassCircuit, circuit_simps]
  | succ j ih =>
    simp only [blindInsertPassCircuit, circuit_simps, ih, size_swapAdjacentCircuit]
    ring

private lemma size_blindSortPrefixCircuit (k p n : ℕ) (ascending : Bool) (m : ℕ) (hm : m ≤ n) :
    (blindSortPrefixCircuit k p n ascending m hm).size =
      (m * (m - 1) / 2) * (5 * k + 6 * (k + p) + 2) := by
  induction m with
  | zero => simp [blindSortPrefixCircuit, circuit_simps]
  | succ m ih =>
    simp only [blindSortPrefixCircuit, circuit_simps, size_blindInsertPassCircuit,
      ih (Nat.le_of_succ_le hm)]
    have htri : m * (m - 1) / 2 + m = (m + 1) * m / 2 := by
      cases m with
      | zero => rfl
      | succ t =>
        simp only [Nat.add_sub_cancel]
        have heven : 2 ∣ (t + 1) * t := (Nat.even_mul_pred_self (t + 1)).two_dvd
        have h1 : 2 * ((t + 1) * t / 2) = (t + 1) * t := Nat.mul_div_cancel' heven
        have h2 : (t + 1 + 1) * (t + 1) = (t + 1) * t + 2 * (t + 1) := by ring
        omega
    rw [← add_mul, htri]
    simp only [Nat.add_sub_cancel]

/-- Exact gate count of Algorithm 5 (`blindSortCircuit`): `(n * (n - 1) / 2)` blind ordering
layers, each costing `5 * k + 6 * (k + p) + 2` gates (`O(n^2 * m)`, matching Table 2). -/
@[simp] theorem size_blindSortCircuit (k p n : ℕ) (ascending : Bool) :
    (blindSortCircuit k p n ascending).size =
      (n * (n - 1) / 2) * (5 * k + 6 * (k + p) + 2) :=
  size_blindSortPrefixCircuit k p n ascending n le_rfl

/-! ### Permutation and Sortedness Proofs for Algorithm 5 -/

private lemma ofFn_comp_equiv_perm {n : ℕ} {α : Type*} (f : Fin n → α) (σ : Equiv.Perm (Fin n)) :
    (List.ofFn (f ∘ σ)).Perm (List.ofFn f) := by
  rw [List.ofFn_eq_map, List.ofFn_eq_map, ← List.map_map]
  refine List.Perm.map f ?_
  rw [List.perm_ext_iff_of_nodup ((List.nodup_finRange n).map σ.injective) (List.nodup_finRange n)]
  intro x
  simp only [List.mem_map, List.mem_finRange, true_and, iff_true]
  exact ⟨σ.symm x, σ.apply_symm_apply x⟩

private lemma compareSwapAdjacentFn_eq_self_or_swap {k p n : ℕ} (ascending : Bool) (j : ℕ)
    (hj : j + 1 < n) (arr : Fin n → BitString (k + p)) :
    compareSwapAdjacentFn ascending j hj arr = arr ∨
      compareSwapAdjacentFn ascending j hj arr =
        arr ∘ Equiv.swap (⟨j, Nat.lt_of_succ_lt hj⟩ : Fin n) ⟨j + 1, hj⟩ := by
  let i0 : Fin n := ⟨j, Nat.lt_of_succ_lt hj⟩
  let i1 : Fin n := ⟨j + 1, hj⟩
  set swap : Bool :=
    if ascending then
      decide (BitString.equivFin k (recordKey (arr i1)) < BitString.equivFin k (recordKey (arr i0)))
    else
      decide (BitString.equivFin k (recordKey (arr i0)) ≤ BitString.equivFin k (recordKey (arr i1)))
  cases hsw : swap
  · left
    funext i
    dsimp only [compareSwapAdjacentFn]
    change (if i.val = j then (if swap = true then _ else _)
      else if i.val = j + 1 then (if swap = true then _ else _) else arr i) = arr i
    rw [hsw]
    simp only [Bool.false_eq_true, ↓reduceIte]
    split_ifs with h0 h1
    · exact congrArg arr (Fin.ext h0.symm)
    · exact congrArg arr (Fin.ext h1.symm)
    · rfl
  · right
    funext i
    dsimp only [compareSwapAdjacentFn]
    change (if i.val = j then (if swap = true then _ else _)
      else if i.val = j + 1 then (if swap = true then _ else _) else arr i) =
      arr (Equiv.swap i0 i1 i)
    rw [hsw]
    simp only [↓reduceIte]
    by_cases h0 : i = i0
    · subst h0
      simp [i0, i1, Equiv.swap_apply_left]
    · by_cases h1 : i = i1
      · subst h1
        simp [i0, i1, Equiv.swap_apply_right]
      · have hne0 : i.val ≠ j := fun h => h0 (Fin.ext h)
        have hne1 : i.val ≠ j + 1 := fun h => h1 (Fin.ext h)
        simp [hne0, hne1, Equiv.swap_apply_of_ne_of_ne h0 h1]

private lemma compareSwapAdjacentFn_perm {k p n : ℕ} (ascending : Bool) (j : ℕ) (hj : j + 1 < n)
    (arr : Fin n → BitString (k + p)) :
    (List.ofFn (compareSwapAdjacentFn ascending j hj arr)).Perm (List.ofFn arr) := by
  rcases compareSwapAdjacentFn_eq_self_or_swap ascending j hj arr with h | h
  · rw [h]
  · rw [h]
    exact ofFn_comp_equiv_perm arr _

private lemma blindInsertPassFn_perm {k p n : ℕ} (ascending : Bool) (j : ℕ) (hj : j < n)
    (arr : Fin n → BitString (k + p)) :
    (List.ofFn (blindInsertPassFn ascending j hj arr)).Perm (List.ofFn arr) := by
  induction j generalizing arr with
  | zero => exact List.Perm.refl _
  | succ j ih =>
    exact (ih (Nat.lt_of_succ_lt hj) _).trans (compareSwapAdjacentFn_perm ascending j hj arr)

private lemma blindSortPrefixFn_perm {k p n : ℕ} (ascending : Bool) (m : ℕ) (hm : m ≤ n)
    (arr : Fin n → BitString (k + p)) :
    (List.ofFn (blindSortPrefixFn ascending m hm arr)).Perm (List.ofFn arr) := by
  induction m generalizing arr with
  | zero => exact List.Perm.refl _
  | succ m ih =>
    exact (blindInsertPassFn_perm ascending m hm _).trans (ih (Nat.le_of_succ_le hm) arr)

/-- Permutation invariance of Algorithm 5 (`blindSortCircuit`): output records form a permutation
of the input records, preserving every payload paired with its key. -/
theorem blindSortCircuit_perm (k p n : ℕ) (ascending : Bool) (x : BitString (n * (k + p))) :
    (List.ofFn (BitString.block
      ((blindSortCircuit k p n ascending).eval Boolean.interpretation x))).Perm
      (List.ofFn (BitString.block x)) := by
  rw [block_eval_blindSortCircuit]
  exact blindSortPrefixFn_perm ascending n le_rfl (BitString.block x)

/-- Direction-parameterized order relation on key values (`≤` for ascending, `≥` for descending).
-/
private def dirLe (ascending : Bool) (a b : ℕ) : Prop :=
  if ascending then a ≤ b else b ≤ a

private lemma dirLe_refl (ascending : Bool) (a : ℕ) : dirLe ascending a a := by
  cases ascending <;> simp [dirLe]

private lemma dirLe_trans (ascending : Bool) {a b c : ℕ}
    (h1 : dirLe ascending a b) (h2 : dirLe ascending b c) : dirLe ascending a c := by
  cases ascending <;> simp only [dirLe, Bool.false_eq_true, ↓reduceIte] at h1 h2 ⊢ <;> omega

private lemma compareSwapAdjacentFn_untouched {k p n : ℕ} (ascending : Bool) (j : ℕ)
    (hj : j + 1 < n) (arr : Fin n → BitString (k + p)) (i : Fin n)
    (hi0 : i.val ≠ j) (hi1 : i.val ≠ j + 1) :
    compareSwapAdjacentFn ascending j hj arr i = arr i := by
  simp [compareSwapAdjacentFn, hi0, hi1]

private lemma compareSwapAdjacentFn_ordered {k p n : ℕ} (ascending : Bool) (j : ℕ)
    (hj : j + 1 < n) (arr : Fin n → BitString (k + p)) :
    let out := compareSwapAdjacentFn ascending j hj arr
    dirLe ascending
      (BitString.equivFin k (recordKey (out ⟨j, Nat.lt_of_succ_lt hj⟩)) : ℕ)
      (BitString.equivFin k (recordKey (out ⟨j + 1, hj⟩)) : ℕ) := by
  dsimp only [compareSwapAdjacentFn]
  have hne : j + 1 ≠ j := by omega
  simp only [↓reduceIte, hne]
  cases ascending
  · simp only [dirLe, Bool.false_eq_true, ↓reduceIte]
    by_cases hle : BitString.equivFin k (recordKey (arr ⟨j, Nat.lt_of_succ_lt hj⟩)) ≤
        BitString.equivFin k (recordKey (arr ⟨j + 1, hj⟩))
    · simp only [hle, decide_true, ↓reduceIte]
      exact Fin.le_def.mp hle
    · simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact (Fin.lt_def.mp (not_le.mp hle)).le
  · simp only [dirLe, ↓reduceIte]
    by_cases hlt : BitString.equivFin k (recordKey (arr ⟨j + 1, hj⟩)) <
        BitString.equivFin k (recordKey (arr ⟨j, Nat.lt_of_succ_lt hj⟩))
    · simp only [hlt, decide_true, ↓reduceIte]
      exact (Fin.lt_def.mp hlt).le
    · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact Fin.le_def.mp (not_lt.mp hlt)

private lemma blindInsertPassFn_untouched {k p n : ℕ} (ascending : Bool) (j : ℕ) (hj : j < n)
    (arr : Fin n → BitString (k + p)) (i : Fin n) (hi : j < i.val) :
    blindInsertPassFn ascending j hj arr i = arr i := by
  induction j generalizing arr with
  | zero => rfl
  | succ j ih =>
    rw [blindInsertPassFn, ih (Nat.lt_of_succ_lt hj) _ (by omega)]
    exact compareSwapAdjacentFn_untouched ascending j hj arr i (by omega) (by omega)

private lemma blindInsertPassFn_mem_prefix {k p n : ℕ} (ascending : Bool) (j : ℕ) (hj : j < n)
    (arr : Fin n → BitString (k + p)) (a : Fin n) (ha : a.val ≤ j) :
    ∃ t : Fin n, t.val ≤ j ∧ blindInsertPassFn ascending j hj arr a = arr t := by
  induction j generalizing arr a with
  | zero =>
    exact ⟨a, ha, rfl⟩
  | succ j ih =>
    by_cases haj : a.val = j + 1
    · have ha_eq : a = ⟨j + 1, hj⟩ := Fin.ext haj
      rw [blindInsertPassFn, blindInsertPassFn_untouched ascending j (Nat.lt_of_succ_lt hj) _ a
        (by omega)]
      rcases compareSwapAdjacentFn_eq_self_or_swap ascending j hj arr with h | h
      · exact ⟨a, ha, by rw [h]⟩
      · rw [h, ha_eq]
        exact ⟨⟨j, Nat.lt_of_succ_lt hj⟩, by dsimp; omega, by simp [Equiv.swap_apply_right]⟩
    · obtain ⟨t, ht, hval⟩ := ih (Nat.lt_of_succ_lt hj)
        (compareSwapAdjacentFn ascending j hj arr) a (by omega)
      rw [blindInsertPassFn, hval]
      rcases compareSwapAdjacentFn_eq_self_or_swap ascending j hj arr with h | h
      · exact ⟨t, by omega, by rw [h]⟩
      · rw [h]
        have hle : (Equiv.swap (⟨j, Nat.lt_of_succ_lt hj⟩ : Fin n) ⟨j + 1, hj⟩ t).val ≤ j + 1 := by
          by_cases ht0 : t = ⟨j, Nat.lt_of_succ_lt hj⟩
          · subst ht0; simp [Equiv.swap_apply_left]
          · by_cases ht1 : t = ⟨j + 1, hj⟩
            · subst ht1; simp [Equiv.swap_apply_right]
            · simp [Equiv.swap_apply_of_ne_of_ne ht0 ht1]; omega
        exact ⟨_, hle, rfl⟩

private lemma blindInsertPassFn_sorted {k p n : ℕ} (ascending : Bool) (j : ℕ) (hj : j < n)
    (arr : Fin n → BitString (k + p))
    (hpre : ∀ a b : Fin n, a.val ≤ b.val → b.val < j →
      dirLe ascending (BitString.equivFin k (recordKey (arr a)) : ℕ)
        (BitString.equivFin k (recordKey (arr b)) : ℕ)) :
    ∀ a b : Fin n, a.val ≤ b.val → b.val ≤ j →
      dirLe ascending
        (BitString.equivFin k (recordKey (blindInsertPassFn ascending j hj arr a)) : ℕ)
        (BitString.equivFin k (recordKey (blindInsertPassFn ascending j hj arr b)) : ℕ) := by
  induction j generalizing arr with
  | zero =>
    intro a b hab hb
    have hEq : a = b := Fin.ext (by omega)
    subst hEq
    exact dirLe_refl ascending _
  | succ j ih =>
    let arr' := compareSwapAdjacentFn ascending j hj arr
    have hpre' : ∀ a b : Fin n, a.val ≤ b.val → b.val < j →
        dirLe ascending (BitString.equivFin k (recordKey (arr' a)) : ℕ)
          (BitString.equivFin k (recordKey (arr' b)) : ℕ) := by
      intro a b hab hb
      have ha' : arr' a = arr a :=
        compareSwapAdjacentFn_untouched ascending j hj arr a (by omega) (by omega)
      have hb' : arr' b = arr b :=
        compareSwapAdjacentFn_untouched ascending j hj arr b (by omega) (by omega)
      rw [ha', hb']
      exact hpre a b hab (by omega)
    have hstep := ih (Nat.lt_of_succ_lt hj) arr' hpre'
    have hlast_le : ∀ t : Fin n, t.val ≤ j →
        dirLe ascending (BitString.equivFin k (recordKey (arr' t)) : ℕ)
          (BitString.equivFin k (recordKey (arr' ⟨j + 1, hj⟩)) : ℕ) := by
      intro t ht
      by_cases htj : t.val = j
      · have hteq : t = ⟨j, Nat.lt_of_succ_lt hj⟩ := Fin.ext htj
        rw [hteq]
        exact compareSwapAdjacentFn_ordered ascending j hj arr
      · have ht' : arr' t = arr t :=
          compareSwapAdjacentFn_untouched ascending j hj arr t (by omega) (by omega)
        have htj_pre : dirLe ascending (BitString.equivFin k (recordKey (arr t)) : ℕ)
            (BitString.equivFin k (recordKey (arr ⟨j, Nat.lt_of_succ_lt hj⟩)) : ℕ) :=
          hpre t ⟨j, Nat.lt_of_succ_lt hj⟩ (by dsimp; omega) (by dsimp; omega)
        rcases compareSwapAdjacentFn_eq_self_or_swap ascending j hj arr with h | h
        · have hj1 : arr' ⟨j + 1, hj⟩ = arr ⟨j + 1, hj⟩ := by simp [arr', h]
          have hj0 : arr' ⟨j, Nat.lt_of_succ_lt hj⟩ = arr ⟨j, Nat.lt_of_succ_lt hj⟩ := by
            simp [arr', h]
          have hord := compareSwapAdjacentFn_ordered ascending j hj arr
          dsimp only at hord
          change dirLe ascending (BitString.equivFin k (recordKey (arr' ⟨j, _⟩)) : ℕ)
            (BitString.equivFin k (recordKey (arr' ⟨j + 1, hj⟩)) : ℕ) at hord
          rw [ht', hj1]
          rw [hj0, hj1] at hord
          exact dirLe_trans ascending htj_pre hord
        · have hj1 : arr' ⟨j + 1, hj⟩ = arr ⟨j, Nat.lt_of_succ_lt hj⟩ := by
            simp [arr', h, Equiv.swap_apply_right]
          rw [ht', hj1]
          exact htj_pre
    intro a b hab hb
    by_cases hbj : b.val ≤ j
    · exact hstep a b hab hbj
    · have hb_eq : b = ⟨j + 1, hj⟩ := Fin.ext (by dsimp; omega)
      by_cases ha_eq : a.val = j + 1
      · have hab_eq : a = b := Fin.ext (by omega)
        subst hab_eq
        exact dirLe_refl ascending _
      · rw [blindInsertPassFn, hb_eq,
          blindInsertPassFn_untouched ascending j (Nat.lt_of_succ_lt hj) arr' ⟨j + 1, hj⟩
            (by dsimp; omega)]
        obtain ⟨t, ht, hval⟩ := blindInsertPassFn_mem_prefix ascending j (Nat.lt_of_succ_lt hj)
          arr' a (by omega)
        rw [hval]
        exact hlast_le t ht

private lemma blindSortPrefixFn_sorted {k p n : ℕ} (ascending : Bool) (m : ℕ) (hm : m ≤ n)
    (arr : Fin n → BitString (k + p)) :
    ∀ a b : Fin n, a.val ≤ b.val → b.val < m →
      dirLe ascending
        (BitString.equivFin k (recordKey (blindSortPrefixFn ascending m hm arr a)) : ℕ)
        (BitString.equivFin k (recordKey (blindSortPrefixFn ascending m hm arr b)) : ℕ) := by
  induction m with
  | zero => intro _ _ _ hb; omega
  | succ m ih =>
    intro a b hab hb
    exact blindInsertPassFn_sorted ascending m hm
      (blindSortPrefixFn ascending m (Nat.le_of_succ_le hm) arr) (ih (Nat.le_of_succ_le hm))
      a b hab (by omega)

/-- Ascending Algorithm 5 (`blindSortCircuit k p n true`) outputs records in monotonically
non-decreasing `k`-bit key order. -/
theorem monotone_blindSortCircuit (k p n : ℕ) (x : BitString (n * (k + p))) :
    Monotone (fun i : Fin n =>
      BitString.equivFin k (recordKey (BitString.block
        ((blindSortCircuit k p n true).eval Boolean.interpretation x) i))) := by
  intro a b hab
  rw [block_eval_blindSortCircuit, blindSortFn]
  have h := blindSortPrefixFn_sorted true n le_rfl (BitString.block x) a b hab b.isLt
  simpa only [dirLe, ↓reduceIte, Fin.le_def] using h

/-- Descending Algorithm 5 (`blindSortCircuit k p n false`) outputs records in monotonically
non-increasing `k`-bit key order. -/
theorem antitone_blindSortCircuit (k p n : ℕ) (x : BitString (n * (k + p))) :
    Antitone (fun i : Fin n =>
      BitString.equivFin k (recordKey (BitString.block
        ((blindSortCircuit k p n false).eval Boolean.interpretation x) i))) := by
  intro a b hab
  rw [block_eval_blindSortCircuit, blindSortFn]
  have h := blindSortPrefixFn_sorted false n le_rfl (BitString.block x) a b hab b.isLt
  simpa only [dirLe, Bool.false_eq_true, ↓reduceIte, Fin.le_def] using h

/-- Section 4.1 (`main.tex:386, 397-399`): the first element (`tupleList[0]`) of ascending
`blindSortCircuit` on `n + 1` records is an input record achieving the minimum key (used to select
the lowest-Gini feature without IRDE). -/
theorem exists_blindSortCircuit_head_isMin (k p n : ℕ)
    (records : Fin (n + 1) → BitString (k + p)) :
    let out := BitString.block
      ((blindSortCircuit k p (n + 1) true).eval Boolean.interpretation (packRecords records))
    ∃ i : Fin (n + 1), out 0 = records i ∧
      ∀ j : Fin (n + 1), BitString.equivFin k (recordKey (out 0)) ≤
        BitString.equivFin k (recordKey (records j)) := by
  set out := BitString.block
    ((blindSortCircuit k p (n + 1) true).eval Boolean.interpretation (packRecords records))
  have hperm := blindSortCircuit_perm k p (n + 1) true (packRecords records)
  have hblock : BitString.block (packRecords records) = records :=
    BitString.block_blocksEquiv_symm records
  rw [hblock] at hperm
  have hmem : out 0 ∈ List.ofFn records := hperm.subset (List.mem_ofFn.mpr ⟨0, rfl⟩)
  obtain ⟨i, hi⟩ := List.mem_ofFn.mp hmem
  refine ⟨i, hi.symm, fun j => ?_⟩
  have hmemj : records j ∈ List.ofFn out := hperm.symm.subset (List.mem_ofFn.mpr ⟨j, rfl⟩)
  obtain ⟨idx, hidx⟩ := List.mem_ofFn.mp hmemj
  rw [← hidx]
  exact monotone_blindSortCircuit k p (n + 1) (packRecords records) (Fin.zero_le idx)

/-- Section 4.1 (`main.tex:386`): the last element of ascending `blindSortCircuit` on `n + 1`
records is an input record achieving the maximum key (for information-gain feature selection). -/
theorem exists_blindSortCircuit_last_isMax (k p n : ℕ)
    (records : Fin (n + 1) → BitString (k + p)) :
    let out := BitString.block
      ((blindSortCircuit k p (n + 1) true).eval Boolean.interpretation (packRecords records))
    ∃ i : Fin (n + 1), out (Fin.last n) = records i ∧
      ∀ j : Fin (n + 1), BitString.equivFin k (recordKey (records j)) ≤
        BitString.equivFin k (recordKey (out (Fin.last n))) := by
  set out := BitString.block
    ((blindSortCircuit k p (n + 1) true).eval Boolean.interpretation (packRecords records))
  have hperm := blindSortCircuit_perm k p (n + 1) true (packRecords records)
  have hblock : BitString.block (packRecords records) = records :=
    BitString.block_blocksEquiv_symm records
  rw [hblock] at hperm
  have hmem : out (Fin.last n) ∈ List.ofFn records :=
    hperm.subset (List.mem_ofFn.mpr ⟨Fin.last n, rfl⟩)
  obtain ⟨i, hi⟩ := List.mem_ofFn.mp hmem
  refine ⟨i, hi.symm, fun j => ?_⟩
  have hmemj : records j ∈ List.ofFn out := hperm.symm.subset (List.mem_ofFn.mpr ⟨j, rfl⟩)
  obtain ⟨idx, hidx⟩ := List.mem_ofFn.mp hmemj
  rw [← hidx]
  exact monotone_blindSortCircuit k p (n + 1) (packRecords records) (Fin.le_last idx)

/-- Non-interactive FHE correctness of Algorithm 5 (`blindSortCircuit`, zero IRDE rounds):
homomorphic evaluation returns encrypted wires decrypting to a sorted permutation of the input
keyed records. -/
theorem blindSort_fhe {E : FHEScheme} {secretWidth ciphertextWidth : ℕ → ℕ}
    (D : DecryptionCircuits E secretWidth ciphertextWidth)
    (hE : E.Correct) (hwidth : E.FixedWidth secretWidth ciphertextWidth)
    (hD : Scheme.Bootstrappable D) (sec : ℕ) (keys : List Bool × List Bool)
    (hkeys : keys ∈ (ProbComp.eval ((FixedKey.scheme D).keyGen sec)).support)
    {k p n : ℕ} (records : Fin n → BitString (k + p))
    (inputs outputs : List (List Bool))
    (hinputs : (FixedKey.scheme D).EncryptedWires ciphertextWidth sec keys.2
      (List.ofFn (packRecords records)) inputs)
    (houtputs : outputs ∈ (ProbComp.eval
      (blindEvaluate D sec keys.1 (blindSortCircuit k p n true) inputs)).support) :
    let sorted := BitString.block
      ((blindSortCircuit k p n true).eval Boolean.interpretation (packRecords records))
    (FixedKey.scheme D).EncryptedWires ciphertextWidth sec keys.2
        (List.ofFn (packRecords sorted)) outputs ∧
      (List.ofFn sorted).Perm (List.ofFn records) ∧
      Monotone (fun i : Fin n => BitString.equivFin k (recordKey (sorted i))) := by
  have heval := blindEvaluate_correct D hE hwidth hD sec keys hkeys
    (blindSortCircuit k p n true) (packRecords records) inputs hinputs outputs houtputs
  have hpack : packRecords (BitString.block
      ((blindSortCircuit k p n true).eval Boolean.interpretation (packRecords records))) =
      (blindSortCircuit k p n true).eval Boolean.interpretation (packRecords records) :=
    BitString.blocksEquiv_symm_block _
  refine ⟨by rwa [hpack], ?_, monotone_blindSortCircuit k p n (packRecords records)⟩
  have hperm := blindSortCircuit_perm k p n true (packRecords records)
  rwa [packRecords, BitString.block_blocksEquiv_symm] at hperm

/-! ### Table 2 (`tab:blind-runtime`, `main.tex:521-540`): Runtime Complexity Bounds -/

/-- Table 2 (`tab:blind-runtime`): Blind Comparison has `O(m)` circuit size in bit width `m`. -/
theorem blindComparison_size_isBigO :
    (fun m : ℕ => ((blindComparisonCircuit m).size : ℝ)) =O[atTop] (fun m : ℕ => (m : ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨7, Filter.eventually_atTop.mpr ⟨1, fun m hm => ?_⟩⟩
  rw [size_blindComparisonCircuit, Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (Nat.cast_nonneg _)]
  have hm' : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  push_cast
  linarith

/-- Table 2 (`tab:blind-runtime`): Blind Selection has `O(m)` circuit size in bit width `m`. -/
theorem blindSelection_size_isBigO :
    (fun m : ℕ => ((blindSelectionCircuit m).size : ℝ)) =O[atTop] (fun m : ℕ => (m : ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨4, Filter.eventually_atTop.mpr ⟨1, fun m hm => ?_⟩⟩
  rw [size_blindSelectionCircuit, Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (Nat.cast_nonneg _)]
  have hm' : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  push_cast
  linarith

/-- Table 2 (`tab:blind-runtime`): Blind Ordering has `O(m)` circuit size in bit width `m`. -/
theorem blindOrdering_size_isBigO (ascending : Bool) :
    (fun m : ℕ => ((blindOrderingCircuit m ascending).size : ℝ)) =O[atTop]
      (fun m : ℕ => (m : ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨13, Filter.eventually_atTop.mpr ⟨1, fun m hm => ?_⟩⟩
  rw [size_blindOrderingCircuit, Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (Nat.cast_nonneg _)]
  have hm' : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  push_cast
  linarith

/-- Table 2 (`tab:blind-runtime`): Blind Min/Max over `n + 1` elements of `m` bits has joint
`O(n * m)` circuit size. -/
theorem blindMin_size_isBigO :
    (fun q : ℕ × ℕ => ((blindMinCircuit q.2 0 q.1).size : ℝ)) =O[atTop ×ˢ atTop]
      (fun q : ℕ × ℕ => (q.1 : ℝ) * (q.2 : ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨10, Filter.eventually_prod_iff.mpr ⟨_, Filter.eventually_atTop.mpr ⟨1, fun _ h => h⟩,
    _, Filter.eventually_atTop.mpr ⟨1, fun _ h => h⟩, fun {n} hn {m} hm => ?_⟩⟩
  rw [size_blindMinCircuit, Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
  have hn' : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
  have hm' : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  push_cast
  nlinarith

/-- Table 2 (`tab:blind-runtime`): Blind Max over `n + 1` elements of `m` bits has joint
`O(n * m)` circuit size. -/
theorem blindMax_size_isBigO :
    (fun q : ℕ × ℕ => ((blindMaxCircuit q.2 0 q.1).size : ℝ)) =O[atTop ×ˢ atTop]
      (fun q : ℕ × ℕ => (q.1 : ℝ) * (q.2 : ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨14, Filter.eventually_prod_iff.mpr ⟨_, Filter.eventually_atTop.mpr ⟨1, fun _ h => h⟩,
    _, Filter.eventually_atTop.mpr ⟨1, fun _ h => h⟩, fun {n} hn {m} hm => ?_⟩⟩
  rw [size_blindMaxCircuit, Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
  have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hm' : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  push_cast
  nlinarith

/-- Table 2 (`tab:blind-runtime`): Blind Sorting (Algorithm 5) over `n` elements of `m` bits has
joint `O(n^2 * m)` circuit size. -/
theorem blindSort_size_isBigO (ascending : Bool) :
    (fun q : ℕ × ℕ => ((blindSortCircuit q.2 0 q.1 ascending).size : ℝ)) =O[atTop ×ˢ atTop]
      (fun q : ℕ × ℕ => (q.1 : ℝ) ^ 2 * (q.2 : ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨13, Filter.eventually_prod_iff.mpr ⟨_, Filter.eventually_atTop.mpr ⟨1, fun _ h => h⟩,
    _, Filter.eventually_atTop.mpr ⟨1, fun _ h => h⟩, fun {n} hn {m} hm => ?_⟩⟩
  rw [size_blindSortCircuit, Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _))]
  have hdiv : n * (n - 1) / 2 ≤ n * n :=
    (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left n (Nat.sub_le n 1))
  have hle_nat : (n * (n - 1) / 2) * (5 * m + 6 * (m + 0) + 2) ≤
      (n * n) * (11 * m + 2) := by
    have : 5 * m + 6 * (m + 0) + 2 = 11 * m + 2 := by omega
    rw [this]
    exact Nat.mul_le_mul_right _ hdiv
  have hle_real : (((n * (n - 1) / 2) * (5 * m + 6 * (m + 0) + 2) : ℕ) : ℝ) ≤
      (((n * n) * (11 * m + 2) : ℕ) : ℝ) := by exact_mod_cast hle_nat
  have hm' : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hn2 : (0 : ℝ) ≤ (n : ℝ) ^ 2 := sq_nonneg _
  push_cast at hle_real ⊢
  nlinarith

end Papers.arxiv_2310_13140
