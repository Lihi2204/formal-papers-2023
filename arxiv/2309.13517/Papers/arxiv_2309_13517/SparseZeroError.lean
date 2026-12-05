module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guangxu Yang, Jiapeng Zhang, "Lifting
   Theorems Meet Information Complexity: Known and New Lower Bounds of Set-disjointness",
   arXiv:2309.13517, https://arxiv.org/abs/2309.13517. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import CslibFrontier.Computability.Communication.Information
public import CslibFrontier.Computability.Communication.Protocol
public import CslibFrontier.Computability.Communication.Randomized
public import CslibFrontier.Computability.Communication.Rectangle
public import Papers.arxiv_2309_13517.Defs
public import Papers.arxiv_2309_13517.ZeroErrorEq
import CslibFrontier.Computability.RandomizedCost
import CslibFrontier.Probability.Conditioning
import CslibFrontier.Probability.Entropy
import CslibFrontier.Probability.Minimax
import CslibFrontier.Probability.MutualInformation
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.Product
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Zero-error `O(s)` information-cost protocol for sparse unique-disjointness

This module formalizes the Section 1 lemma (`introduction.tex:98-100`, extending Braverman 2012)
of `arXiv:2309.13517` on top of the prefix-tree and zero-error Equality infrastructure in
`ZeroErrorEq`:

- Unary bucket-count exchange `sendUnaryList` / `sendBucketCounts` (`≤ 4 s` bits).
- Uniform hashing into `s` buckets (`bucketElems`, `bucketCounts`, `pairSpecs`, `pairEqProtos`)
  and independent zero-error Equality checks across all colliding pairs (`sUDISJDetProto`,
  `sUDISJPublicCoin`), achieving exact zero error (`sUDISJDetProto_solves`,
  `sUDISJPublicCoin_solves_zero`).
- Expected internal information cost at most `32 * s` (`sUDISJPublicCoin_expected_infoCost_le`),
  coin-fixing deterministic protocol witness (`exists_det_zero_error_sUDISJ_infoCost_le`), and
  zero-error information complexity bound `PublicCoin.infoComplexity 0 ≤ 32 * s`
  (`sUDISJ_zero_error_infoComplexity_le`, `exists_zero_error_sUDISJ_linear_infoCost`).
-/

public section

namespace Papers.arxiv_2309_13517

open Cslib.Communication Cslib.Probability Cslib.Probability.PMF Finset
open scoped ENNReal

section SparseZeroErrorProto

private theorem list_sum_map_finRange {M : Type*} [AddCommMonoid M] {m : ℕ} (f : Fin m → M) :
    ((List.finRange m).map f).sum = ∑ i : Fin m, f i := by
  have hnd : (List.finRange m).Nodup := List.nodup_finRange m
  rw [← List.sum_toFinset _ hnd]
  congr 1
  ext i
  simp

private theorem leaf_comap_val {A B A' B' C : Type*} (f : A' → A) (g : B' → B)
    (p : Protocol A B C) (a : A') (b : B') :
    ((p.comap f g).leaf a b).val = (p.leaf (f a) (g b)).val := by
  induction p with
  | output _ => rfl
  | alice send _ _ ih₀ ih₁ =>
    simp only [Protocol.comap, Protocol.leaf_alice]
    cases send (f a) <;> simp [ih₀, ih₁, Protocol.leafCount_comap]
  | bob send _ _ ih₀ ih₁ =>
    simp only [Protocol.comap, Protocol.leaf_bob]
    cases send (g b) <;> simp [ih₀, ih₁, Protocol.leafCount_comap]

/-- Unary protocol for Alice to transmit a list `get x : List ℕ` of length `b` with sum `≤ rem`
using at most `b + rem` bits. -/
def sendUnaryList {X Y : Type*} : (b rem : ℕ) → (X → List ℕ) → Protocol X Y (List ℕ)
  | 0, _, _ => .output []
  | b + 1, 0, _ => .output (List.replicate (b + 1) 0)
  | b + 1, rem + 1, get =>
      .alice (fun x ↦ decide (0 < (get x).headD 0))
        (seqMap (0 :: ·) (sendUnaryList b (rem + 1) fun x ↦ (get x).tail))
        (seqMap (fun l ↦ match l with | [] => [] | c :: cs => (c + 1) :: cs)
          (sendUnaryList (b + 1) rem fun x ↦
            match get x with | [] => [] | c :: cs => (c - 1) :: cs))

theorem depth_sendUnaryList_le {X Y : Type*} (b rem : ℕ) (get : X → List ℕ) :
    (sendUnaryList (Y := Y) b rem get).depth ≤ b + rem := by
  induction n : b + rem generalizing b rem get with
  | zero =>
    have hb : b = 0 := by omega
    subst hb; simp [sendUnaryList]
  | succ k ih =>
    cases b with
    | zero => simp [sendUnaryList]
    | succ b =>
      cases rem with
      | zero => simp [sendUnaryList]
      | succ rem =>
        simp only [sendUnaryList, Protocol.depth_alice, depth_seqMap]
        have h1 := ih b (rem + 1) (fun x ↦ (get x).tail) (by omega)
        have h2 := ih (b + 1) rem
          (fun x ↦ match get x with | [] => [] | c :: cs => (c - 1) :: cs) (by omega)
        omega

theorem run_sendUnaryList {X Y : Type*} (b rem : ℕ) (get : X → List ℕ) (x : X) (y : Y)
    (hlen : (get x).length = b) (hsum : (get x).sum ≤ rem) :
    (sendUnaryList (Y := Y) b rem get).run x y = get x := by
  induction n : b + rem generalizing b rem get with
  | zero =>
    have hb : b = 0 := by omega
    subst hb
    simpa [sendUnaryList] using (List.length_eq_zero_iff.mp hlen).symm
  | succ k ih =>
    cases b with
    | zero =>
      simpa [sendUnaryList] using (List.length_eq_zero_iff.mp hlen).symm
    | succ b =>
      cases rem with
      | zero =>
        simp only [sendUnaryList, Protocol.run_output]
        have hzero : ∀ c ∈ get x, c = 0 := by
          intro c hc
          have hle : c ≤ (get x).sum := List.le_sum_of_mem hc
          omega
        exact (List.eq_replicate_iff.mpr ⟨hlen, hzero⟩).symm
      | succ rem =>
        cases hx : get x with
        | nil => simp [hx] at hlen
        | cons c cs =>
          simp only [sendUnaryList, Protocol.run_alice, hx, List.headD_cons]
          by_cases hc : c = 0
          · subst hc
            simp only [lt_self_iff_false, decide_false, Bool.cond_false, run_seqMap]
            have hlen' : ((get x).tail).length = b := by
              simp only [hx, List.length_cons, List.tail_cons] at hlen ⊢
              omega
            have hsum' : ((get x).tail).sum ≤ rem + 1 := by
              simp only [hx, List.sum_cons, zero_add, List.tail_cons] at hsum ⊢
              exact hsum
            have h1 := ih b (rem + 1) (fun x' ↦ (get x').tail) hlen' hsum' (by omega)
            simpa [hx] using congrArg (0 :: ·) h1
          · have hcpos : 0 < c := Nat.pos_of_ne_zero hc
            simp only [hcpos, decide_true, Bool.cond_true, run_seqMap]
            have hlen' : (match get x with | [] => [] | a :: as => (a - 1) :: as).length =
                b + 1 := by
              simp only [hx, List.length_cons] at hlen ⊢
              exact hlen
            have hsum' : (match get x with | [] => [] | a :: as => (a - 1) :: as).sum ≤ rem := by
              simp only [hx, List.sum_cons] at hsum ⊢
              omega
            have h1 := ih (b + 1) rem
              (fun x' ↦ match get x' with | [] => [] | a :: as => (a - 1) :: as)
              hlen' hsum' (by omega)
            rw [h1]
            simp only [hx]
            congr 1
            omega

/-- Elements of `x : Fin n → Bool` hashing to bucket `b : Fin s` under `h : Fin n → Fin s`. -/
def bucketElems {s n : ℕ} (h : Fin n → Fin s) (x : Fin n → Bool) (b : Fin s) : List (Fin n) :=
  (List.finRange n).filter fun i ↦ x i && decide (h i = b)

theorem mem_bucketElems {s n : ℕ} (h : Fin n → Fin s) (x : Fin n → Bool) (b : Fin s) (i : Fin n) :
    i ∈ bucketElems h x b ↔ x i = true ∧ h i = b := by
  simp [bucketElems]

/-- List of bucket counts `[|A_0|, ..., |A_{s-1}|]` for string `x` under hash `h`. -/
def bucketCounts {s n : ℕ} (h : Fin n → Fin s) (x : Fin n → Bool) : List ℕ :=
  (List.finRange s).map fun b ↦ (bucketElems h x b).length

theorem length_bucketCounts {s n : ℕ} (h : Fin n → Fin s) (x : Fin n → Bool) :
    (bucketCounts h x).length = s := by
  simp [bucketCounts]

theorem bucketCounts_getD {s n : ℕ} (h : Fin n → Fin s) (x : Fin n → Bool) (b : Fin s) :
    (bucketCounts h x).getD b.val 0 = (bucketElems h x b).length := by
  simp [bucketCounts, List.getD_eq_getElem?_getD]

theorem sum_bucketCounts_eq_hammingWeight {s n : ℕ} (h : Fin n → Fin s) (x : Fin n → Bool) :
    (bucketCounts h x).sum = hammingWeight x := by
  classical
  have h1 : (bucketCounts h x).sum = ∑ b : Fin s, (bucketElems h x b).length := by
    unfold bucketCounts
    exact list_sum_map_finRange _
  have h2 (b : Fin s) : (bucketElems h x b).length =
      (Finset.univ.filter fun i : Fin n ↦ x i = true ∧ h i = b).card := by
    unfold bucketElems
    have hnd : (List.finRange n).Nodup := List.nodup_finRange n
    have hnd' : ((List.finRange n).filter fun i ↦ x i && decide (h i = b)).Nodup :=
      hnd.filter _
    rw [← List.toFinset_card_of_nodup hnd']
    congr 1
    ext i
    simp
  rw [h1]
  simp_rw [h2]
  have hpart : (Finset.univ.filter fun i : Fin n ↦ x i = true) =
      Finset.univ.biUnion fun b : Fin s ↦
        Finset.univ.filter fun i : Fin n ↦ x i = true ∧ h i = b := by
    ext i
    simp
  rw [hammingWeight_eq, hpart, Finset.card_biUnion]
  intro b₁ _ b₂ _ hne
  change Disjoint _ _
  rw [Finset.disjoint_left]
  intro i hi₁ hi₂
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
  exact hne (hi₁.2.symm.trans hi₂.2)

/-- Phase 0 protocol: Alice and Bob exchange unary bucket counts in depth `≤ 4 * s`. -/
def sendBucketCounts {s n : ℕ} (h : Fin n → Fin s) :
    Protocol (Fin n → Bool) (Fin n → Bool) (List ℕ × List ℕ) :=
  seqPair (sendUnaryList s s (bucketCounts h))
    ((sendUnaryList s s (bucketCounts h)).swap)

theorem depth_sendBucketCounts_le {s n : ℕ} (h : Fin n → Fin s) :
    (sendBucketCounts h).depth ≤ 4 * s := by
  unfold sendBucketCounts
  have h1 := depth_seqPair_le (sendUnaryList (Y := Fin n → Bool) s s (bucketCounts h))
    ((sendUnaryList (Y := Fin n → Bool) s s (bucketCounts h)).swap)
  rw [Protocol.depth_swap] at h1
  have h2 := depth_sendUnaryList_le (Y := Fin n → Bool) s s (bucketCounts h)
  omega

theorem run_sendBucketCounts {s n : ℕ} (h : Fin n → Fin s) {x y : Fin n → Bool}
    (hx : x ∈ sparseStrings s n) (hy : y ∈ sparseStrings s n) :
    (sendBucketCounts h).run x y = (bucketCounts h x, bucketCounts h y) := by
  rw [mem_sparseStrings_iff] at hx hy
  unfold sendBucketCounts
  rw [run_seqPair, Protocol.run_swap,
    run_sendUnaryList s s (bucketCounts h) x y (length_bucketCounts h x)
      (by rwa [sum_bucketCounts_eq_hammingWeight]),
    run_sendUnaryList s s (bucketCounts h) y x (length_bucketCounts h y)
      (by rwa [sum_bucketCounts_eq_hammingWeight])]

/-- Deterministic list of colliding bucket-pair indices `(b, ka, kb)` capped at length `s * s`. -/
def pairSpecs (s : ℕ) (cA cB : List ℕ) : List (Fin s × ℕ × ℕ) :=
  ((List.finRange s).flatMap fun b ↦
    (List.range (cA.getD b.val 0)).flatMap fun ka ↦
      (List.range (cB.getD b.val 0)).map fun kb ↦ (b, ka, kb)).take (s * s)

theorem length_pairSpecs_le (s : ℕ) (cA cB : List ℕ) :
    (pairSpecs s cA cB).length ≤ s * s :=
  List.length_take_le _ _

theorem length_pairSpecs_eq_sum {s : ℕ} {cA cB : List ℕ}
    (hlenA : cA.length = s) (hlenB : cB.length = s) (hsumA : cA.sum ≤ s) (hsumB : cB.sum ≤ s) :
    (pairSpecs s cA cB).length = ∑ b : Fin s, cA.getD b.val 0 * cB.getD b.val 0 := by
  let raw := (List.finRange s).flatMap fun b ↦
    (List.range (cA.getD b.val 0)).flatMap fun ka ↦
      (List.range (cB.getD b.val 0)).map fun kb ↦ (b, ka, kb)
  have hraw_len : raw.length = ∑ b : Fin s, cA.getD b.val 0 * cB.getD b.val 0 := by
    dsimp [raw]
    rw [List.length_flatMap, list_sum_map_finRange]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [List.length_flatMap]
    simp [List.map_const', List.sum_replicate, smul_eq_mul]
  have hle : raw.length ≤ s * s := by
    rw [hraw_len]
    have hA : ∑ b : Fin s, cA.getD b.val 0 = cA.sum := by
      have : List.map (fun b : Fin s ↦ cA.getD b.val 0) (List.finRange s) = cA := by
        refine List.ext_getElem (by simp [hlenA]) fun i hi _ ↦ ?_
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : i < cA.length)]
      rw [← list_sum_map_finRange, this]
    have hB : ∑ b : Fin s, cB.getD b.val 0 = cB.sum := by
      have : List.map (fun b : Fin s ↦ cB.getD b.val 0) (List.finRange s) = cB := by
        refine List.ext_getElem (by simp [hlenB]) fun i hi _ ↦ ?_
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : i < cB.length)]
      rw [← list_sum_map_finRange, this]
    calc ∑ b : Fin s, cA.getD b.val 0 * cB.getD b.val 0
        ≤ ∑ b : Fin s, cA.getD b.val 0 * (∑ b' : Fin s, cB.getD b'.val 0) :=
          Finset.sum_le_sum fun b _ ↦ Nat.mul_le_mul_left _
            (Finset.single_le_sum (f := fun b' : Fin s ↦ cB.getD b'.val 0)
              (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ b))
      _ = (∑ b : Fin s, cA.getD b.val 0) * (∑ b' : Fin s, cB.getD b'.val 0) :=
          (Finset.sum_mul _ _ _).symm
      _ = cA.sum * cB.sum := by rw [hA, hB]
      _ ≤ s * s := Nat.mul_le_mul hsumA hsumB
  unfold pairSpecs
  rw [List.length_take, Nat.min_eq_right hle, hraw_len]

/-- Public-coin seed type for `sUDISJPublicCoin`: a uniform bucket hash `Fin n → Fin s` and
`s * s` independent Equality seeds. -/
abbrev SparseSeed (s n : ℕ) : Type :=
  (Fin n → Fin s) × (Fin (s * s) → Fin (Nat.clog 2 n) → Fin n → Bool)

/-- Build the list of per-pair Equality protocols for Phase 1 given `(h, rEq, cA, cB)`. -/
def pairEqProtos {s n : ℕ} (hn : 0 < n) (h : Fin n → Fin s)
    (rEq : Fin (s * s) → Fin (Nat.clog 2 n) → Fin n → Bool) (cA cB : List ℕ) :
    List (Protocol (Fin n → Bool) (Fin n → Bool) Bool) :=
  let specs := pairSpecs s cA cB
  (List.finRange specs.length).map fun idx ↦
    let spec := specs[idx.val]
    let r := rEq ⟨idx.val, lt_of_lt_of_le idx.isLt (length_pairSpecs_le s cA cB)⟩
    (eqProto n r).comap
      (fun x ↦ (bucketElems h x spec.1).getD spec.2.1 ⟨0, hn⟩)
      (fun y ↦ (bucketElems h y spec.1).getD spec.2.2 ⟨0, hn⟩)

/-- Deterministic protocol for `s-UDISJ` given public coins `(h, rEq)`. -/
def sUDISJDetProto (s n : ℕ) (seed : SparseSeed s n) :
    Protocol (Fin n → Bool) (Fin n → Bool) Bool :=
  if hn : 0 < n then
    seqBind (sendBucketCounts seed.1) fun counts ↦
      seqMap (fun bs ↦ bs.any id) (seqRunList (pairEqProtos hn seed.1 seed.2 counts.1 counts.2))
  else
    .output false

/-- Exact zero-error correctness of `sUDISJDetProto` on ALL `s`-sparse pairs `(x, y)` for EVERY
choice of public coins `seed`. -/
theorem run_sUDISJDetProto {s n : ℕ} (seed : SparseSeed s n) {x y : Fin n → Bool}
    (hx : x ∈ sparseStrings s n) (hy : y ∈ sparseStrings s n) :
    (sUDISJDetProto s n seed).run x y = decide (∃ i : Fin n, x i = true ∧ y i = true) := by
  by_cases hn : 0 < n
  · simp only [sUDISJDetProto, hn, dite_true, run_seqBind, run_sendBucketCounts seed.1 hx hy,
      run_seqMap, run_seqRunList]
    rw [mem_sparseStrings_iff] at hx hy
    have hlenA := length_bucketCounts seed.1 x
    have hlenB := length_bucketCounts seed.1 y
    have hsumA : (bucketCounts seed.1 x).sum ≤ s := by
      rwa [sum_bucketCounts_eq_hammingWeight]
    have hsumB : (bucketCounts seed.1 y).sum ≤ s := by
      rwa [sum_bucketCounts_eq_hammingWeight]
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true, List.mem_map, id_eq, decide_eq_true_eq]
    constructor
    · rintro ⟨_, ⟨p, hp, rfl⟩, htrue⟩
      simp only [pairEqProtos, List.mem_map, List.mem_finRange, true_and] at hp
      obtain ⟨idx, rfl⟩ := hp
      simp only [Protocol.run_comap, run_eqProto, decide_eq_true_eq] at htrue
      set spec := (pairSpecs s (bucketCounts seed.1 x) (bucketCounts seed.1 y))[idx.val]
      have hmem_spec : spec ∈ pairSpecs s (bucketCounts seed.1 x) (bucketCounts seed.1 y) :=
        List.getElem_mem idx.isLt
      have hmem_raw := List.mem_of_mem_take hmem_spec
      simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_range, List.mem_map]
        at hmem_raw
      obtain ⟨b, ka, hka, kb, hkb, hspec_eq⟩ := hmem_raw
      rw [bucketCounts_getD] at hka hkb
      have hspec1 : spec.1 = b := by rw [← hspec_eq]
      have hspec21 : spec.2.1 = ka := by rw [← hspec_eq]
      have hspec22 : spec.2.2 = kb := by rw [← hspec_eq]
      rw [hspec1, hspec21, hspec22] at htrue
      have ha_eq : (bucketElems seed.1 x b).getD ka ⟨0, hn⟩ = (bucketElems seed.1 x b)[ka] := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hka]
      have hb_eq : (bucketElems seed.1 y b).getD kb ⟨0, hn⟩ = (bucketElems seed.1 y b)[kb] := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkb]
      rw [ha_eq, hb_eq] at htrue
      have hmx := (mem_bucketElems seed.1 x b _).mp (List.getElem_mem hka)
      have hmy := (mem_bucketElems seed.1 y b _).mp (List.getElem_mem hkb)
      exact ⟨(bucketElems seed.1 x b)[ka], hmx.1, htrue ▸ hmy.1⟩
    · rintro ⟨i, hxi, hyi⟩
      let b : Fin s := seed.1 i
      have hmemA : i ∈ bucketElems seed.1 x b := (mem_bucketElems seed.1 x b i).mpr ⟨hxi, rfl⟩
      have hmemB : i ∈ bucketElems seed.1 y b := (mem_bucketElems seed.1 y b i).mpr ⟨hyi, rfl⟩
      obtain ⟨ka, hka, hgetA⟩ := List.mem_iff_getElem.mp hmemA
      obtain ⟨kb, hkb, hgetB⟩ := List.mem_iff_getElem.mp hmemB
      let raw := (List.finRange s).flatMap fun b' ↦
        (List.range ((bucketCounts seed.1 x).getD b'.val 0)).flatMap fun ka' ↦
          (List.range ((bucketCounts seed.1 y).getD b'.val 0)).map fun kb' ↦ (b', ka', kb')
      have hraw_len_le : raw.length ≤ s * s := by
        have h1 := length_pairSpecs_eq_sum hlenA hlenB hsumA hsumB
        have hraw_len : raw.length = ∑ b' : Fin s,
            (bucketCounts seed.1 x).getD b'.val 0 * (bucketCounts seed.1 y).getD b'.val 0 := by
          dsimp [raw]
          rw [List.length_flatMap, list_sum_map_finRange]
          refine Finset.sum_congr rfl fun b' _ ↦ ?_
          rw [List.length_flatMap]
          simp [List.map_const', List.sum_replicate, smul_eq_mul]
        rw [← hraw_len] at h1
        have hle := length_pairSpecs_le s (bucketCounts seed.1 x) (bucketCounts seed.1 y)
        omega
      have htake_eq : pairSpecs s (bucketCounts seed.1 x) (bucketCounts seed.1 y) = raw :=
        List.take_of_length_le hraw_len_le
      have hmem_spec : (b, ka, kb) ∈
          pairSpecs s (bucketCounts seed.1 x) (bucketCounts seed.1 y) := by
        rw [htake_eq]
        simp only [raw, List.mem_flatMap, List.mem_finRange, true_and, List.mem_range, List.mem_map]
        exact ⟨b, ka, by rwa [bucketCounts_getD], kb, by rwa [bucketCounts_getD], rfl⟩
      obtain ⟨idx_n, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp hmem_spec
      let specs := pairSpecs s (bucketCounts seed.1 x) (bucketCounts seed.1 y)
      let idx : Fin specs.length := ⟨idx_n, hidx_lt⟩
      refine ⟨true, ⟨(eqProto n (seed.2 ⟨idx.val, lt_of_lt_of_le idx.isLt
        (length_pairSpecs_le s _ _)⟩)).comap
        (fun x' ↦ (bucketElems seed.1 x' (specs[idx.val]).1).getD (specs[idx.val]).2.1 ⟨0, hn⟩)
        (fun y' ↦ (bucketElems seed.1 y' (specs[idx.val]).1).getD (specs[idx.val]).2.2 ⟨0, hn⟩),
        ?_, ?_⟩, rfl⟩
      · simp only [pairEqProtos, List.mem_map, List.mem_finRange, true_and]
        exact ⟨idx, rfl⟩
      · simp only [Protocol.run_comap, run_eqProto, decide_eq_true_eq]
        have hspec : specs[idx.val] = (b, ka, kb) := hidx_eq
        rw [hspec]
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hka,
          List.getElem?_eq_getElem hkb, Option.getD_some, hgetA, hgetB]
  · simp only [sUDISJDetProto, hn, dite_false, Protocol.run_output]
    have hn0 : n = 0 := by omega
    subst hn0
    simp

/-- For every choice of public coins `seed`, `sUDISJDetProto s n seed` deterministically solves
`s-UDISJ` with zero error on all `s`-sparse input pairs. -/
theorem sUDISJDetProto_solves {s n : ℕ} (seed : SparseSeed s n) :
    (sUDISJDetProto s n seed).Solves (sUDISJRel s n) (sparseStrings s n) (sparseStrings s n) := by
  intro x hx y hy
  rw [sUDISJRel_iff, run_sUDISJDetProto seed hx hy]
  refine ⟨fun hno ↦ ?_, fun hyes ↦ ?_⟩
  · rw [mem_sUDISJNo_iff] at hno
    simp only [decide_eq_false_iff_not, not_exists]
    exact hno.2.2
  · rw [mem_sUDISJYes_iff] at hyes
    obtain ⟨_, _, ℓ, hℓ, _⟩ := hyes
    simp only [decide_eq_true_eq]
    exact ⟨ℓ, hℓ⟩

/-- Zero-error public-coin protocol for `s`-sparse unique-disjointness (`s ≥ 1`). -/
noncomputable def sUDISJPublicCoin (s n : ℕ) (hs : 1 ≤ s) :
    PublicCoin (Fin n → Bool) (Fin n → Bool) Bool :=
  have : Nonempty (Fin s) := ⟨⟨0, hs⟩⟩
  (PMF.uniformOfFintype (SparseSeed s n)).map (sUDISJDetProto s n)

/-- Exact zero-error correctness of `sUDISJPublicCoin` for `s-UDISJ`. -/
theorem sUDISJPublicCoin_solves_zero (s n : ℕ) (hs : 1 ≤ s) :
    (sUDISJPublicCoin s n hs).Solves 0 (sUDISJRel s n) (sparseStrings s n) (sparseStrings s n) := by
  classical
  have : Nonempty (Fin s) := ⟨⟨0, hs⟩⟩
  rw [PublicCoin.solves_iff_randomizedCost]
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  rw [Cslib.RandomizedCost.errorProb, sUDISJPublicCoin, PMF.errorProb_map, PMF.errorProb_eq_sum]
  have hzero : ∀ seed : SparseSeed s n,
      (if sUDISJRel s n x y ((sUDISJDetProto s n seed).run x y) then (0 : ℝ)
        else (PMF.uniformOfFintype (SparseSeed s n) seed).toReal) = 0 := fun seed ↦ by
    simp [sUDISJDetProto_solves seed x hx y hy]
  change (∑ seed : SparseSeed s n,
      if sUDISJRel s n x y ((sUDISJDetProto s n seed).run x y) then (0 : ℝ)
      else (PMF.uniformOfFintype (SparseSeed s n) seed).toReal) ≤ 0
  simp_rw [hzero, Finset.sum_const_zero, le_rfl]

/-- Expected number of colliding bucket pairs `∑_b |A_b| · |B_b|` under uniform `h : Fin n → Fin s`
is at most `2 * s` for any `s`-sparse strings `x, y`. -/
private theorem expected_bucket_collisions_le {s n : ℕ} (hs : 1 ≤ s) {x y : Fin n → Bool}
    (hx : x ∈ sparseStrings s n) (hy : y ∈ sparseStrings s n) :
    have : Nonempty (Fin s) := ⟨⟨0, hs⟩⟩
    ∑ h : Fin n → Fin s, (PMF.uniformOfFintype (Fin n → Fin s) h).toReal *
        ((∑ b : Fin s, (bucketElems h x b).length * (bucketElems h y b).length : ℕ) : ℝ) ≤
      2 * (s : ℝ) := by
  classical
  have : Nonempty (Fin s) := ⟨⟨0, hs⟩⟩
  rw [mem_sparseStrings_iff] at hx hy
  let A : Finset (Fin n) := Finset.univ.filter fun i ↦ x i = true
  let B : Finset (Fin n) := Finset.univ.filter fun j ↦ y j = true
  have hA_card : A.card ≤ s := by rwa [hammingWeight_eq] at hx
  have hB_card : B.card ≤ s := by rwa [hammingWeight_eq] at hy
  have hcount (h : Fin n → Fin s) :
      (∑ b : Fin s, (bucketElems h x b).length * (bucketElems h y b).length) =
        ∑ i ∈ A, ∑ j ∈ B, if h i = h j then 1 else 0 := by
    have hlenA (b : Fin s) : (bucketElems h x b).length =
        ∑ i ∈ A, if h i = b then 1 else 0 := by
      have hnd : (bucketElems h x b).Nodup := (List.nodup_finRange n).filter _
      rw [← List.toFinset_card_of_nodup hnd, ← Finset.card_filter]
      congr 1; ext i; simp [bucketElems, A]
    have hlenB (b : Fin s) : (bucketElems h y b).length =
        ∑ j ∈ B, if h j = b then 1 else 0 := by
      have hnd : (bucketElems h y b).Nodup := (List.nodup_finRange n).filter _
      rw [← List.toFinset_card_of_nodup hnd, ← Finset.card_filter]
      congr 1; ext j; simp [bucketElems, B]
    simp_rw [hlenA, hlenB, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hterm (b : Fin s) :
        (if h i = b then 1 else 0) * (if h j = b then 1 else 0) =
          if b = h i then (if h i = h j then 1 else 0) else 0 := by
      by_cases hb : b = h i
      · subst hb; simp [eq_comm]
      · simp [hb, Ne.symm hb]
    simp_rw [hterm]
    simp
  simp_rw [hcount]
  push_cast
  have hswap :
      (∑ h : Fin n → Fin s, (PMF.uniformOfFintype (Fin n → Fin s) h).toReal *
          ∑ i ∈ A, ∑ j ∈ B, (if h i = h j then (1 : ℝ) else 0)) =
        ∑ i ∈ A, ∑ j ∈ B,
          ∑ h : Fin n → Fin s, (PMF.uniformOfFintype (Fin n → Fin s) h).toReal *
            (if h i = h j then (1 : ℝ) else 0) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
  rw [hswap]
  have hpair (i j : Fin n) :
      (∑ h : Fin n → Fin s, (PMF.uniformOfFintype (Fin n → Fin s) h).toReal *
          if h i = h j then (1 : ℝ) else 0) = if i = j then 1 else (s : ℝ)⁻¹ := by
    by_cases hij : i = j
    · subst hij
      simp only [ite_true, mul_one]
      exact sum_toReal _
    · rw [ite_eq_right hij]
      let e : (Fin n → Fin s) ≃ Fin s × ({m : Fin n // m ≠ i} → Fin s) :=
        { toFun := fun h ↦ (h i, fun m ↦ h m.1)
          invFun := fun q m ↦ if hm : m = i then q.1 else q.2 ⟨m, hm⟩
          left_inv := fun h ↦ funext fun m ↦ by
            by_cases hm : m = i
            · subst hm; simp
            · simp [hm]
          right_inv := fun ⟨b, rest⟩ ↦
            Prod.ext (by simp) (funext fun ⟨m, hm⟩ ↦ by simp [hm]) }
      rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
      have hcard : (Fintype.card (Fin n → Fin s) : ℝ) =
          (s : ℝ) * (Fintype.card ({m : Fin n // m ≠ i} → Fin s) : ℝ) := by
        rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_fin]; push_cast; rfl
      have hprob (q : Fin s × ({m : Fin n // m ≠ i} → Fin s)) :
          (PMF.uniformOfFintype (Fin n → Fin s) (e.symm q)).toReal =
            (s : ℝ)⁻¹ * (Fintype.card ({m : Fin n // m ≠ i} → Fin s) : ℝ)⁻¹ := by
        rw [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, hcard, mul_inv]
      simp_rw [hprob]
      rw [Finset.sum_comm]
      have hinner (rest : {m : Fin n // m ≠ i} → Fin s) :
          (∑ b : Fin s, (s : ℝ)⁻¹ * (Fintype.card ({m : Fin n // m ≠ i} → Fin s) : ℝ)⁻¹ *
              if e.symm (b, rest) i = e.symm (b, rest) j then (1 : ℝ) else 0) =
            (s : ℝ)⁻¹ * (Fintype.card ({m : Fin n // m ≠ i} → Fin s) : ℝ)⁻¹ := by
        have hstep (b : Fin s) :
            (e.symm (b, rest) i = e.symm (b, rest) j) ↔ b = rest ⟨j, Ne.symm hij⟩ := by
          simp [e, Ne.symm hij]
        simp_rw [hstep, mul_ite, mul_one, mul_zero]
        simp
      simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hne0 : (Fintype.card ({m : Fin n // m ≠ i} → Fin s) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      field_simp [hne0]
  simp_rw [hpair]
  have hle_each (i : Fin n) :
      (∑ j ∈ B, if i = j then (1 : ℝ) else (s : ℝ)⁻¹) ≤ 1 + (B.card : ℝ) * (s : ℝ)⁻¹ := by
    have h1 : ∀ j ∈ B, (if i = j then (1 : ℝ) else (s : ℝ)⁻¹) ≤
        (if i = j then 1 else 0) + (s : ℝ)⁻¹ := fun j _ ↦ by
      split_ifs
      · linarith [inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) s)]
      · linarith
    calc ∑ j ∈ B, (if i = j then (1 : ℝ) else (s : ℝ)⁻¹)
        ≤ ∑ j ∈ B, ((if i = j then (1 : ℝ) else 0) + (s : ℝ)⁻¹) := Finset.sum_le_sum h1
      _ = (∑ j ∈ B, if i = j then (1 : ℝ) else 0) + (B.card : ℝ) * (s : ℝ)⁻¹ := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      _ ≤ 1 + (B.card : ℝ) * (s : ℝ)⁻¹ := by
          have : ∑ j ∈ B, (if i = j then (1 : ℝ) else 0) ≤ 1 := by
            rw [Finset.sum_ite_eq]; split_ifs <;> norm_num
          linarith
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have hB_div : (B.card : ℝ) * (s : ℝ)⁻¹ ≤ 1 := by
    have hBr : (B.card : ℝ) ≤ (s : ℝ) := by exact_mod_cast hB_card
    calc (B.card : ℝ) * (s : ℝ)⁻¹ ≤ (s : ℝ) * (s : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_right hBr (inv_nonneg.mpr hs_pos.le)
      _ = 1 := mul_inv_cancel₀ hs_pos.ne'
  have hA_r : (A.card : ℝ) ≤ (s : ℝ) := by exact_mod_cast hA_card
  calc ∑ i ∈ A, ∑ j ∈ B, (if i = j then (1 : ℝ) else (s : ℝ)⁻¹)
      ≤ ∑ _i ∈ A, (2 : ℝ) := Finset.sum_le_sum fun i _ ↦ (hle_each i).trans (by linarith)
    _ = (A.card : ℝ) * 2 := by simp
    _ ≤ 2 * (s : ℝ) := by linarith

private theorem uniform_sparseSeed_split {s n : ℕ} [Nonempty (Fin s)] (f : SparseSeed s n → ℝ) :
    (∑ seed : SparseSeed s n, (PMF.uniformOfFintype (SparseSeed s n) seed).toReal * f seed) =
      ∑ h : Fin n → Fin s, (PMF.uniformOfFintype (Fin n → Fin s) h).toReal *
        ∑ rEq : Fin (s * s) → Fin (Nat.clog 2 n) → Fin n → Bool,
          (PMF.uniformOfFintype
            (Fin (s * s) → Fin (Nat.clog 2 n) → Fin n → Bool) rEq).toReal * f (h, rEq) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun rEq _ ↦ ?_
  simp only [PMF.uniformOfFintype_apply, Fintype.card_prod, Nat.cast_mul, ENNReal.toReal_inv,
    ENNReal.toReal_mul, ENNReal.toReal_natCast, mul_inv]
  ring

private theorem uniform_rEq_coord_avg {s n : ℕ} (idx : Fin (s * s))
    (g : (Fin (Nat.clog 2 n) → Fin n → Bool) → ℝ) :
    (∑ rEq : Fin (s * s) → Fin (Nat.clog 2 n) → Fin n → Bool,
        (PMF.uniformOfFintype
          (Fin (s * s) → Fin (Nat.clog 2 n) → Fin n → Bool) rEq).toReal * g (rEq idx)) =
      ∑ r : Fin (Nat.clog 2 n) → Fin n → Bool,
        (PMF.uniformOfFintype (Fin (Nat.clog 2 n) → Fin n → Bool) r).toReal * g r := by
  have hmap : (PMF.uniformOfFintype (Fin (s * s) → Fin (Nat.clog 2 n) → Fin n → Bool)).map
      (fun rEq ↦ rEq idx) = PMF.uniformOfFintype (Fin (Nat.clog 2 n) → Fin n → Bool) := by
    rw [← Cslib.Probability.PMF.pi_uniformOfFintype, Cslib.Probability.PMF.pi_map_eval]
  rw [← sum_map_mul (PMF.uniformOfFintype (Fin (s * s) → Fin (Nat.clog 2 n) → Fin n → Bool))
    (fun rEq ↦ rEq idx) g, hmap]

private theorem entropy_map_leaf_congr_right {X Y Z : Type*} {p q : Protocol X Y Z}
    (hpq : p = q) (ν : PMF X) (y : Y) :
    entropy (ν.map fun x ↦ p.leaf x y) = entropy (ν.map fun x ↦ q.leaf x y) := by
  subst hpq; rfl

private theorem entropy_map_leaf_congr_left {X Y Z : Type*} {p q : Protocol X Y Z}
    (hpq : p = q) (ν : PMF Y) (x : X) :
    entropy (ν.map fun y ↦ p.leaf x y) = entropy (ν.map fun y ↦ q.leaf x y) := by
  subst hpq; rfl

private theorem entropy_map_leaf_comap_right {A B A' B' C : Type*}
    (f : A' → A) (g : B' → B) (p : Protocol A B C) (ν : PMF A') (b : B') :
    entropy (ν.map fun a ↦ (p.comap f g).leaf a b) =
      entropy ((ν.map f).map fun a ↦ p.leaf a (g b)) := by
  rw [PMF.map_comp]
  exact entropy_map_eq_of_comp ν (e := Fin.cast (Protocol.leafCount_comap f g p).symm)
    (fun _ _ heq ↦ Fin.ext (by simpa using congrArg Fin.val heq))
    fun a _ ↦ Fin.ext (by simpa using leaf_comap_val f g p a b)

private theorem entropy_map_leaf_comap_left {A B A' B' C : Type*}
    (f : A' → A) (g : B' → B) (p : Protocol A B C) (ν : PMF B') (a : A') :
    entropy (ν.map fun b ↦ (p.comap f g).leaf a b) =
      entropy ((ν.map g).map fun b ↦ p.leaf (f a) b) := by
  rw [PMF.map_comp]
  exact entropy_map_eq_of_comp ν (e := Fin.cast (Protocol.leafCount_comap f g p).symm)
    (fun _ _ heq ↦ Fin.ext (by simpa using congrArg Fin.val heq))
    fun b _ ↦ Fin.ext (by simpa using leaf_comap_val f g p a b)

private theorem sUDISJDetProto_pos {s n : ℕ} (hn : 0 < n) (seed : SparseSeed s n) :
    sUDISJDetProto s n seed =
      seqBind (sendBucketCounts seed.1) fun counts ↦
        seqMap (fun bs ↦ bs.any id)
          (seqRunList (pairEqProtos hn seed.1 seed.2 counts.1 counts.2)) := by
  simp [sUDISJDetProto, hn]

private theorem mem_of_mem_support_conditionalSnd_swap {α β : Type*} {P : α → Prop} {Q : β → Prop}
    (μ : PMF (α × β)) (hμ : ∀ q ∈ μ.support, P q.1 ∧ Q q.2) {y : β}
    (hy : (μ.map Prod.snd) y ≠ 0) {x : α}
    (hx : x ∈ (conditionalSnd (μ.map Prod.swap) y).support) : P x := by
  have hswap : (μ.map Prod.swap).map Prod.fst = μ.map Prod.snd := by
    rw [PMF.map_comp]; rfl
  have hfst : ((μ.map Prod.swap).map Prod.fst) y ≠ 0 := by rwa [hswap]
  have hmem := (mem_support_conditionalSnd_iff (μ.map Prod.swap) y
    ((PMF.mem_support_iff _ _).mpr hfst) x).mp hx
  rw [PMF.mem_support_map_iff] at hmem
  rcases hmem with ⟨⟨a, b⟩, hab, heq⟩
  cases heq
  exact (hμ (a, b) hab).1

private theorem mem_snd_of_map_snd_ne_zero {α β : Type*} {P : α → Prop} {Q : β → Prop}
    (μ : PMF (α × β)) (hμ : ∀ q ∈ μ.support, P q.1 ∧ Q q.2) {y : β}
    (hy : (μ.map Prod.snd) y ≠ 0) : Q y := by
  have hmem : y ∈ (μ.map Prod.snd).support := (PMF.mem_support_iff _ _).mpr hy
  rw [PMF.mem_support_map_iff] at hmem
  obtain ⟨q, hq, rfl⟩ := hmem
  exact (hμ q hq).2

private theorem mem_fst_of_map_fst_ne_zero {α β : Type*} {P : α → Prop} {Q : β → Prop}
    (μ : PMF (α × β)) (hμ : ∀ q ∈ μ.support, P q.1 ∧ Q q.2) {x : α}
    (hx : (μ.map Prod.fst) x ≠ 0) : P x := by
  have hmem : x ∈ (μ.map Prod.fst).support := (PMF.mem_support_iff _ _).mpr hx
  rw [PMF.mem_support_map_iff] at hmem
  obtain ⟨q, hq, rfl⟩ := hmem
  exact (hμ q hq).1

private theorem mem_of_mem_support_conditionalSnd {α β : Type*} {P : α → Prop} {Q : β → Prop}
    (μ : PMF (α × β)) (hμ : ∀ q ∈ μ.support, P q.1 ∧ Q q.2) {x : α}
    (hx : (μ.map Prod.fst) x ≠ 0) {y : β}
    (hy : y ∈ (conditionalSnd μ x).support) : Q y := by
  have hmem := (mem_support_conditionalSnd_iff μ x ((PMF.mem_support_iff _ _).mpr hx) y).mp hy
  exact (hμ (x, y) hmem).2

/-- Fixed-`(h, y)` Alice-side conditional transcript entropy bound. -/
private theorem sUDISJ_fixed_hy_bound {s n : ℕ} (hn : 0 < n) (h : Fin n → Fin s)
    (y : Fin n → Bool) (hy_sparse : y ∈ sparseStrings s n) (νy : PMF (Fin n → Bool))
    (hx_sparse : ∀ x ∈ νy.support, x ∈ sparseStrings s n) :
    (∑ rEq : Fin (s * s) → Fin (Nat.clog 2 n) → Fin n → Bool,
        (PMF.uniformOfFintype
          (Fin (s * s) → Fin (Nat.clog 2 n) → Fin n → Bool) rEq).toReal *
          entropy (νy.map fun x ↦ (sUDISJDetProto s n (h, rEq)).leaf x y)) ≤
      4 * (s : ℝ) + 6 * ∑ x : Fin n → Bool, (νy x).toReal *
        ((∑ b : Fin s, (bucketElems h x b).length * (bucketElems h y b).length : ℕ) : ℝ) := by
  classical
  set p0 := sendBucketCounts h
  have hstep (rEq : Fin (s * s) → Fin (Nat.clog 2 n) → Fin n → Bool) :
      entropy (νy.map fun x ↦ (sUDISJDetProto s n (h, rEq)).leaf x y) ≤
        4 * (s : ℝ) + ∑ ℓ : Fin p0.leafCount, ((νy.map fun x ↦ p0.leaf x y) ℓ).toReal *
          ((pairEqProtos hn h rEq (p0.leafOutput ℓ).1 (p0.leafOutput ℓ).2).map fun p ↦
            entropy ((conditionalSnd (νy.map fun x ↦ (p0.leaf x y, x)) ℓ).map
              fun x ↦ p.leaf x y)).sum := by
    rw [entropy_map_leaf_congr_right (sUDISJDetProto_pos hn (h, rEq)),
      entropy_map_leaf_seqBind_right]
    have hp0_ent : entropy (νy.map fun x ↦ p0.leaf x y) ≤ 4 * (s : ℝ) := by
      calc entropy (νy.map fun x ↦ p0.leaf x y)
          ≤ Real.logb 2 (p0.leafCount : ℝ) := by
            simpa [Fintype.card_fin] using entropy_le_log_card (νy.map fun x ↦ p0.leaf x y)
        _ ≤ (p0.depth : ℝ) := Protocol.logb_leafCount_le_depth p0
        _ ≤ 4 * (s : ℝ) := by exact_mod_cast depth_sendBucketCounts_le h
    have hsub :
        (∑ ℓ : Fin p0.leafCount, ((νy.map fun x ↦ p0.leaf x y) ℓ).toReal *
            entropy ((conditionalSnd (νy.map fun x ↦ (p0.leaf x y, x)) ℓ).map
              fun x ↦ (seqMap (fun bs ↦ bs.any id)
                (seqRunList
                  (pairEqProtos hn h rEq (p0.leafOutput ℓ).1 (p0.leafOutput ℓ).2))).leaf
                  x y)) ≤
          ∑ ℓ : Fin p0.leafCount, ((νy.map fun x ↦ p0.leaf x y) ℓ).toReal *
            ((pairEqProtos hn h rEq (p0.leafOutput ℓ).1 (p0.leafOutput ℓ).2).map fun p ↦
              entropy ((conditionalSnd (νy.map fun x ↦ (p0.leaf x y, x)) ℓ).map
                fun x ↦ p.leaf x y)).sum := by
      refine Finset.sum_le_sum fun ℓ _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      rw [entropy_map_leaf_seqMap_right]
      exact entropy_map_leaf_seqRunList_right _ _ y
    linarith
  have havg_ℓ (ℓ : Fin p0.leafCount) :
      (∑ rEq : Fin (s * s) → Fin (Nat.clog 2 n) → Fin n → Bool,
          (PMF.uniformOfFintype
            (Fin (s * s) → Fin (Nat.clog 2 n) → Fin n → Bool) rEq).toReal *
            ((pairEqProtos hn h rEq (p0.leafOutput ℓ).1 (p0.leafOutput ℓ).2).map fun p ↦
              entropy ((conditionalSnd (νy.map fun x ↦ (p0.leaf x y, x)) ℓ).map
                fun x ↦ p.leaf x y)).sum) ≤
        6 * ((pairSpecs s (p0.leafOutput ℓ).1 (p0.leafOutput ℓ).2).length : ℝ) := by
    set specs := pairSpecs s (p0.leafOutput ℓ).1 (p0.leafOutput ℓ).2
    set νℓ := conditionalSnd (νy.map fun x ↦ (p0.leaf x y, x)) ℓ
    have hsum_fin (rEq : Fin (s * s) → Fin (Nat.clog 2 n) → Fin n → Bool) :
        ((pairEqProtos hn h rEq (p0.leafOutput ℓ).1 (p0.leafOutput ℓ).2).map fun p ↦
          entropy (νℓ.map fun x ↦ p.leaf x y)).sum =
        ∑ idx : Fin specs.length,
          entropy ((νℓ.map fun x ↦ (bucketElems h x (specs[idx.val]).1).getD
              (specs[idx.val]).2.1 ⟨0, hn⟩).map
            fun a ↦ (eqProto n (rEq ⟨idx.val, lt_of_lt_of_le idx.isLt
              (length_pairSpecs_le s _ _)⟩)).leaf a
              ((bucketElems h y (specs[idx.val]).1).getD (specs[idx.val]).2.2 ⟨0, hn⟩)) := by
      unfold pairEqProtos
      rw [List.map_map, list_sum_map_finRange]
      refine Finset.sum_congr rfl fun idx _ ↦ ?_
      exact entropy_map_leaf_comap_right _ _ _ νℓ y
    simp_rw [hsum_fin, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine (Finset.sum_le_sum (g := fun _ : Fin specs.length ↦ (6 : ℝ)) fun idx _ ↦ ?_).trans_eq
      (by simp [mul_comm])
    rw [uniform_rEq_coord_avg ⟨idx.val, lt_of_lt_of_le idx.isLt (length_pairSpecs_le s _ _)⟩
      (fun r ↦ entropy ((νℓ.map fun x ↦ (bucketElems h x (specs[idx.val]).1).getD
        (specs[idx.val]).2.1 ⟨0, hn⟩).map fun a ↦ (eqProto n r).leaf a
          ((bucketElems h y (specs[idx.val]).1).getD (specs[idx.val]).2.2 ⟨0, hn⟩)))]
    exact expected_entropy_eqProto_right n _ _
  have hlen_eq :
      (∑ ℓ : Fin p0.leafCount, ((νy.map fun x ↦ p0.leaf x y) ℓ).toReal *
          ((pairSpecs s (p0.leafOutput ℓ).1 (p0.leafOutput ℓ).2).length : ℝ)) =
        ∑ x : Fin n → Bool, (νy x).toReal *
          ((∑ b : Fin s,
            (bucketElems h x b).length * (bucketElems h y b).length : ℕ) : ℝ) := by
    rw [sum_map_mul νy (fun x ↦ p0.leaf x y)]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hx0 : νy x = 0
    · simp [hx0]
    · congr 1
      have hxsp : x ∈ sparseStrings s n := hx_sparse x ((PMF.mem_support_iff _ _).mpr hx0)
      rw [← Protocol.run_eq_leafOutput_leaf, show p0 = sendBucketCounts h from rfl,
        run_sendBucketCounts h hxsp hy_sparse]
      rw [mem_sparseStrings_iff] at hxsp
      have hy_sp' : hammingWeight y ≤ s := mem_sparseStrings_iff.mp hy_sparse
      rw [length_pairSpecs_eq_sum (length_bucketCounts h x) (length_bucketCounts h y)
        (by rwa [sum_bucketCounts_eq_hammingWeight])
        (by rwa [sum_bucketCounts_eq_hammingWeight])]
      congr 1
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [bucketCounts_getD, bucketCounts_getD]
  calc ∑ rEq, (PMF.uniformOfFintype _ rEq).toReal *
          entropy (νy.map fun x ↦ (sUDISJDetProto s n (h, rEq)).leaf x y)
      ≤ ∑ rEq, (PMF.uniformOfFintype _ rEq).toReal *
          (4 * (s : ℝ) + ∑ ℓ : Fin p0.leafCount, ((νy.map fun x ↦ p0.leaf x y) ℓ).toReal *
            ((pairEqProtos hn h rEq (p0.leafOutput ℓ).1 (p0.leafOutput ℓ).2).map fun p ↦
              entropy ((conditionalSnd (νy.map fun x ↦ (p0.leaf x y, x)) ℓ).map
                fun x ↦ p.leaf x y)).sum) :=
        Finset.sum_le_sum fun rEq _ ↦
          mul_le_mul_of_nonneg_left (hstep rEq) ENNReal.toReal_nonneg
    _ = 4 * (s : ℝ) + ∑ ℓ : Fin p0.leafCount, ((νy.map fun x ↦ p0.leaf x y) ℓ).toReal *
          ∑ rEq, (PMF.uniformOfFintype _ rEq).toReal *
            ((pairEqProtos hn h rEq (p0.leafOutput ℓ).1 (p0.leafOutput ℓ).2).map fun p ↦
              entropy ((conditionalSnd (νy.map fun x ↦ (p0.leaf x y, x)) ℓ).map
                fun x ↦ p.leaf x y)).sum := by
        simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, sum_toReal, one_mul,
          Finset.mul_sum]
        rw [Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
        refine Finset.sum_congr rfl fun rEq _ ↦ by ring
    _ ≤ 4 * (s : ℝ) + ∑ ℓ : Fin p0.leafCount, ((νy.map fun x ↦ p0.leaf x y) ℓ).toReal *
          (6 * ((pairSpecs s (p0.leafOutput ℓ).1 (p0.leafOutput ℓ).2).length : ℝ)) := by
        gcongr with ℓ _
        exact havg_ℓ ℓ
    _ = 4 * (s : ℝ) + 6 * ∑ x : Fin n → Bool, (νy x).toReal *
          ((∑ b : Fin s,
            (bucketElems h x b).length * (bucketElems h y b).length : ℕ) : ℝ) := by
        rw [← hlen_eq, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun ℓ _ ↦ by ring

/-- Fixed-`(h, x)` Bob-side conditional transcript entropy bound. -/
private theorem sUDISJ_fixed_hx_bound {s n : ℕ} (hn : 0 < n) (h : Fin n → Fin s)
    (x : Fin n → Bool) (hx_sparse : x ∈ sparseStrings s n) (νx : PMF (Fin n → Bool))
    (hy_sparse : ∀ y ∈ νx.support, y ∈ sparseStrings s n) :
    (∑ rEq : Fin (s * s) → Fin (Nat.clog 2 n) → Fin n → Bool,
        (PMF.uniformOfFintype
          (Fin (s * s) → Fin (Nat.clog 2 n) → Fin n → Bool) rEq).toReal *
          entropy (νx.map fun y ↦ (sUDISJDetProto s n (h, rEq)).leaf x y)) ≤
      4 * (s : ℝ) + 6 * ∑ y : Fin n → Bool, (νx y).toReal *
        ((∑ b : Fin s, (bucketElems h x b).length * (bucketElems h y b).length : ℕ) : ℝ) := by
  classical
  set p0 := sendBucketCounts h
  have hstep (rEq : Fin (s * s) → Fin (Nat.clog 2 n) → Fin n → Bool) :
      entropy (νx.map fun y ↦ (sUDISJDetProto s n (h, rEq)).leaf x y) ≤
        4 * (s : ℝ) + ∑ ℓ : Fin p0.leafCount, ((νx.map fun y ↦ p0.leaf x y) ℓ).toReal *
          ((pairEqProtos hn h rEq (p0.leafOutput ℓ).1 (p0.leafOutput ℓ).2).map fun p ↦
            entropy ((conditionalSnd (νx.map fun y ↦ (p0.leaf x y, y)) ℓ).map
              fun y ↦ p.leaf x y)).sum := by
    rw [entropy_map_leaf_congr_left (sUDISJDetProto_pos hn (h, rEq)),
      entropy_map_leaf_seqBind_left]
    have hp0_ent : entropy (νx.map fun y ↦ p0.leaf x y) ≤ 4 * (s : ℝ) := by
      calc entropy (νx.map fun y ↦ p0.leaf x y)
          ≤ Real.logb 2 (p0.leafCount : ℝ) := by
            simpa [Fintype.card_fin] using entropy_le_log_card (νx.map fun y ↦ p0.leaf x y)
        _ ≤ (p0.depth : ℝ) := Protocol.logb_leafCount_le_depth p0
        _ ≤ 4 * (s : ℝ) := by exact_mod_cast depth_sendBucketCounts_le h
    have hsub :
        (∑ ℓ : Fin p0.leafCount, ((νx.map fun y ↦ p0.leaf x y) ℓ).toReal *
            entropy ((conditionalSnd (νx.map fun y ↦ (p0.leaf x y, y)) ℓ).map
              fun y ↦ (seqMap (fun bs ↦ bs.any id)
                (seqRunList
                  (pairEqProtos hn h rEq (p0.leafOutput ℓ).1 (p0.leafOutput ℓ).2))).leaf
                  x y)) ≤
          ∑ ℓ : Fin p0.leafCount, ((νx.map fun y ↦ p0.leaf x y) ℓ).toReal *
            ((pairEqProtos hn h rEq (p0.leafOutput ℓ).1 (p0.leafOutput ℓ).2).map fun p ↦
              entropy ((conditionalSnd (νx.map fun y ↦ (p0.leaf x y, y)) ℓ).map
                fun y ↦ p.leaf x y)).sum := by
      refine Finset.sum_le_sum fun ℓ _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      rw [entropy_map_leaf_seqMap_left]
      exact entropy_map_leaf_seqRunList_left _ x _
    linarith
  have havg_ℓ (ℓ : Fin p0.leafCount) :
      (∑ rEq : Fin (s * s) → Fin (Nat.clog 2 n) → Fin n → Bool,
          (PMF.uniformOfFintype
            (Fin (s * s) → Fin (Nat.clog 2 n) → Fin n → Bool) rEq).toReal *
            ((pairEqProtos hn h rEq (p0.leafOutput ℓ).1 (p0.leafOutput ℓ).2).map fun p ↦
              entropy ((conditionalSnd (νx.map fun y ↦ (p0.leaf x y, y)) ℓ).map
                fun y ↦ p.leaf x y)).sum) ≤
        6 * ((pairSpecs s (p0.leafOutput ℓ).1 (p0.leafOutput ℓ).2).length : ℝ) := by
    set specs := pairSpecs s (p0.leafOutput ℓ).1 (p0.leafOutput ℓ).2
    set νℓ := conditionalSnd (νx.map fun y ↦ (p0.leaf x y, y)) ℓ
    have hsum_fin (rEq : Fin (s * s) → Fin (Nat.clog 2 n) → Fin n → Bool) :
        ((pairEqProtos hn h rEq (p0.leafOutput ℓ).1 (p0.leafOutput ℓ).2).map fun p ↦
          entropy (νℓ.map fun y ↦ p.leaf x y)).sum =
        ∑ idx : Fin specs.length,
          entropy ((νℓ.map fun y ↦ (bucketElems h y (specs[idx.val]).1).getD
              (specs[idx.val]).2.2 ⟨0, hn⟩).map
            fun b' ↦ (eqProto n (rEq ⟨idx.val, lt_of_lt_of_le idx.isLt
              (length_pairSpecs_le s _ _)⟩)).leaf
              ((bucketElems h x (specs[idx.val]).1).getD (specs[idx.val]).2.1 ⟨0, hn⟩) b') := by
      unfold pairEqProtos
      rw [List.map_map, list_sum_map_finRange]
      refine Finset.sum_congr rfl fun idx _ ↦ ?_
      exact entropy_map_leaf_comap_left _ _ _ νℓ x
    simp_rw [hsum_fin, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine (Finset.sum_le_sum (g := fun _ : Fin specs.length ↦ (6 : ℝ)) fun idx _ ↦ ?_).trans_eq
      (by simp [mul_comm])
    rw [uniform_rEq_coord_avg ⟨idx.val, lt_of_lt_of_le idx.isLt (length_pairSpecs_le s _ _)⟩
      (fun r ↦ entropy ((νℓ.map fun y ↦ (bucketElems h y (specs[idx.val]).1).getD
        (specs[idx.val]).2.2 ⟨0, hn⟩).map fun b' ↦ (eqProto n r).leaf
          ((bucketElems h x (specs[idx.val]).1).getD (specs[idx.val]).2.1 ⟨0, hn⟩) b'))]
    exact expected_entropy_eqProto_left n _ _
  have hlen_eq :
      (∑ ℓ : Fin p0.leafCount, ((νx.map fun y ↦ p0.leaf x y) ℓ).toReal *
          ((pairSpecs s (p0.leafOutput ℓ).1 (p0.leafOutput ℓ).2).length : ℝ)) =
        ∑ y : Fin n → Bool, (νx y).toReal *
          ((∑ b : Fin s,
            (bucketElems h x b).length * (bucketElems h y b).length : ℕ) : ℝ) := by
    rw [sum_map_mul νx (fun y ↦ p0.leaf x y)]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hy0 : νx y = 0
    · simp [hy0]
    · congr 1
      have hysp : y ∈ sparseStrings s n := hy_sparse y ((PMF.mem_support_iff _ _).mpr hy0)
      rw [← Protocol.run_eq_leafOutput_leaf, show p0 = sendBucketCounts h from rfl,
        run_sendBucketCounts h hx_sparse hysp]
      have hx_sp' : hammingWeight x ≤ s := mem_sparseStrings_iff.mp hx_sparse
      have hy_sp' : hammingWeight y ≤ s := mem_sparseStrings_iff.mp hysp
      rw [length_pairSpecs_eq_sum (length_bucketCounts h x) (length_bucketCounts h y)
        (by rwa [sum_bucketCounts_eq_hammingWeight])
        (by rwa [sum_bucketCounts_eq_hammingWeight])]
      congr 1
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [bucketCounts_getD, bucketCounts_getD]
  calc ∑ rEq, (PMF.uniformOfFintype _ rEq).toReal *
          entropy (νx.map fun y ↦ (sUDISJDetProto s n (h, rEq)).leaf x y)
      ≤ ∑ rEq, (PMF.uniformOfFintype _ rEq).toReal *
          (4 * (s : ℝ) + ∑ ℓ : Fin p0.leafCount, ((νx.map fun y ↦ p0.leaf x y) ℓ).toReal *
            ((pairEqProtos hn h rEq (p0.leafOutput ℓ).1 (p0.leafOutput ℓ).2).map fun p ↦
              entropy ((conditionalSnd (νx.map fun y ↦ (p0.leaf x y, y)) ℓ).map
                fun y ↦ p.leaf x y)).sum) :=
        Finset.sum_le_sum fun rEq _ ↦
          mul_le_mul_of_nonneg_left (hstep rEq) ENNReal.toReal_nonneg
    _ = 4 * (s : ℝ) + ∑ ℓ : Fin p0.leafCount, ((νx.map fun y ↦ p0.leaf x y) ℓ).toReal *
          ∑ rEq, (PMF.uniformOfFintype _ rEq).toReal *
            ((pairEqProtos hn h rEq (p0.leafOutput ℓ).1 (p0.leafOutput ℓ).2).map fun p ↦
              entropy ((conditionalSnd (νx.map fun y ↦ (p0.leaf x y, y)) ℓ).map
                fun y ↦ p.leaf x y)).sum := by
        simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, sum_toReal, one_mul,
          Finset.mul_sum]
        rw [Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
        refine Finset.sum_congr rfl fun rEq _ ↦ by ring
    _ ≤ 4 * (s : ℝ) + ∑ ℓ : Fin p0.leafCount, ((νx.map fun y ↦ p0.leaf x y) ℓ).toReal *
          (6 * ((pairSpecs s (p0.leafOutput ℓ).1 (p0.leafOutput ℓ).2).length : ℝ)) := by
        gcongr with ℓ _
        exact havg_ℓ ℓ
    _ = 4 * (s : ℝ) + 6 * ∑ y : Fin n → Bool, (νx y).toReal *
          ((∑ b : Fin s,
            (bucketElems h x b).length * (bucketElems h y b).length : ℕ) : ℝ) := by
        rw [← hlen_eq, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun ℓ _ ↦ by ring

/-- Alice-to-Bob expected conditional transcript entropy `E_{h, rEq}[H(Π | Y)] ≤ 16 * s`. -/
private theorem sUDISJ_expected_cond_entropy_right {s n : ℕ} (hs : 1 ≤ s) (hn : 0 < n)
    (μ : PMF ((Fin n → Bool) × (Fin n → Bool)))
    (hμ : ∀ q ∈ μ.support, q.1 ∈ sparseStrings s n ∧ q.2 ∈ sparseStrings s n) :
    have : Nonempty (Fin s) := ⟨⟨0, hs⟩⟩
    (∑ seed : SparseSeed s n, (PMF.uniformOfFintype (SparseSeed s n) seed).toReal *
        ∑ y : Fin n → Bool, ((μ.map Prod.snd) y).toReal *
          entropy ((conditionalSnd (μ.map fun q ↦ (q.2, q.1)) y).map
            fun x ↦ (sUDISJDetProto s n seed).leaf x y)) ≤ 16 * (s : ℝ) := by
  classical
  have : Nonempty (Fin s) := ⟨⟨0, hs⟩⟩
  dsimp only
  rw [uniform_sparseSeed_split]
  have hfixed_h (h : Fin n → Fin s) :
      (∑ rEq, (PMF.uniformOfFintype _ rEq).toReal *
          ∑ y : Fin n → Bool, ((μ.map Prod.snd) y).toReal *
            entropy ((conditionalSnd (μ.map fun q ↦ (q.2, q.1)) y).map
              fun x ↦ (sUDISJDetProto s n (h, rEq)).leaf x y)) ≤
        4 * (s : ℝ) + 6 * ∑ q : (Fin n → Bool) × (Fin n → Bool), (μ q).toReal *
          ((∑ b : Fin s,
            (bucketElems h q.1 b).length * (bucketElems h q.2 b).length : ℕ) : ℝ) := by
    have hswap_y :
        (∑ rEq, (PMF.uniformOfFintype _ rEq).toReal *
            ∑ y : Fin n → Bool, ((μ.map Prod.snd) y).toReal *
              entropy ((conditionalSnd (μ.map fun q ↦ (q.2, q.1)) y).map
                fun x ↦ (sUDISJDetProto s n (h, rEq)).leaf x y)) =
          ∑ y : Fin n → Bool, ((μ.map Prod.snd) y).toReal *
            ∑ rEq, (PMF.uniformOfFintype _ rEq).toReal *
              entropy ((conditionalSnd (μ.map fun q ↦ (q.2, q.1)) y).map
                fun x ↦ (sUDISJDetProto s n (h, rEq)).leaf x y) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      refine Finset.sum_congr rfl fun rEq _ ↦ by ring
    rw [hswap_y]
    have hstep_y :
        (∑ y : Fin n → Bool, ((μ.map Prod.snd) y).toReal *
            ∑ rEq, (PMF.uniformOfFintype _ rEq).toReal *
              entropy ((conditionalSnd (μ.map fun q ↦ (q.2, q.1)) y).map
                fun x ↦ (sUDISJDetProto s n (h, rEq)).leaf x y)) ≤
          ∑ y : Fin n → Bool, ((μ.map Prod.snd) y).toReal *
            (4 * (s : ℝ) + 6 * ∑ x : Fin n → Bool,
              (conditionalSnd (μ.map fun q ↦ (q.2, q.1)) y x).toReal *
                ((∑ b : Fin s,
                  (bucketElems h x b).length * (bucketElems h y b).length : ℕ) : ℝ)) := by
      refine Finset.sum_le_sum fun y _ ↦ ?_
      by_cases hy0 : (μ.map Prod.snd) y = 0
      · simp [hy0]
      · exact mul_le_mul_of_nonneg_left
          (sUDISJ_fixed_hy_bound hn h y (mem_snd_of_map_snd_ne_zero μ hμ hy0) _
            fun x hx ↦ mem_of_mem_support_conditionalSnd_swap μ hμ hy0
              (show x ∈ (conditionalSnd (μ.map Prod.swap) y).support from hx))
          ENNReal.toReal_nonneg
    have hcollapse :
        (∑ y : Fin n → Bool, ((μ.map Prod.snd) y).toReal *
            ∑ x : Fin n → Bool,
              (conditionalSnd (μ.map fun q ↦ (q.2, q.1)) y x).toReal *
                ((∑ b : Fin s,
                  (bucketElems h x b).length * (bucketElems h y b).length : ℕ) : ℝ)) =
          ∑ q : (Fin n → Bool) × (Fin n → Bool), (μ q).toReal *
            ((∑ b : Fin s,
              (bucketElems h q.1 b).length * (bucketElems h q.2 b).length : ℕ) : ℝ) := by
      have hbind := bind_conditionalSnd (μ.map fun q ↦ (q.2, q.1))
      have hfst : (μ.map fun q ↦ (q.2, q.1)).map Prod.fst = μ.map Prod.snd := by
        rw [PMF.map_comp]; rfl
      rw [hfst] at hbind
      have h1 := sum_map_mul μ (fun q ↦ (q.2, q.1))
        (fun p ↦ ((∑ b : Fin s,
          (bucketElems h p.2 b).length * (bucketElems h p.1 b).length : ℕ) : ℝ))
      conv_rhs => rw [← h1, ← hbind, sum_bind_mul]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      congr 1
      rw [sum_map_mul]
    refine hstep_y.trans_eq ?_
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, sum_toReal, one_mul]
    rw [← hcollapse, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun y _ ↦ by ring
  calc ∑ h : Fin n → Fin s, (PMF.uniformOfFintype (Fin n → Fin s) h).toReal *
          ∑ rEq, (PMF.uniformOfFintype _ rEq).toReal *
            ∑ y : Fin n → Bool, ((μ.map Prod.snd) y).toReal *
              entropy ((conditionalSnd (μ.map fun q ↦ (q.2, q.1)) y).map
                fun x ↦ (sUDISJDetProto s n (h, rEq)).leaf x y)
      ≤ ∑ h : Fin n → Fin s, (PMF.uniformOfFintype (Fin n → Fin s) h).toReal *
          (4 * (s : ℝ) + 6 * ∑ q : (Fin n → Bool) × (Fin n → Bool), (μ q).toReal *
            ((∑ b : Fin s,
              (bucketElems h q.1 b).length * (bucketElems h q.2 b).length : ℕ) : ℝ)) :=
        Finset.sum_le_sum fun h _ ↦ mul_le_mul_of_nonneg_left (hfixed_h h) ENNReal.toReal_nonneg
    _ = 4 * (s : ℝ) + 6 * ∑ q : (Fin n → Bool) × (Fin n → Bool), (μ q).toReal *
          ∑ h : Fin n → Fin s, (PMF.uniformOfFintype (Fin n → Fin s) h).toReal *
            ((∑ b : Fin s,
              (bucketElems h q.1 b).length * (bucketElems h q.2 b).length : ℕ) : ℝ) := by
        simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, sum_toReal, one_mul]
        congr 1
        rw [Finset.mul_sum]
        have hsw :
            (∑ h : Fin n → Fin s, (PMF.uniformOfFintype (Fin n → Fin s) h).toReal *
                (6 * ∑ q : (Fin n → Bool) × (Fin n → Bool), (μ q).toReal *
                  ((∑ b : Fin s, (bucketElems h q.1 b).length *
                    (bucketElems h q.2 b).length : ℕ) : ℝ))) =
              ∑ q : (Fin n → Bool) × (Fin n → Bool), 6 * ((μ q).toReal *
                ∑ h : Fin n → Fin s, (PMF.uniformOfFintype (Fin n → Fin s) h).toReal *
                  ((∑ b : Fin s, (bucketElems h q.1 b).length *
                    (bucketElems h q.2 b).length : ℕ) : ℝ)) := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          refine Finset.sum_congr rfl fun h _ ↦ by ring
        exact hsw
    _ ≤ 4 * (s : ℝ) + 6 *
          ∑ q : (Fin n → Bool) × (Fin n → Bool), (μ q).toReal * (2 * (s : ℝ)) := by
        refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun q _ ↦ ?_)
          (by norm_num : (0 : ℝ) ≤ 6))
        by_cases hq0 : μ q = 0
        · simp [hq0]
        · have hqsp := hμ q ((PMF.mem_support_iff _ _).mpr hq0)
          exact mul_le_mul_of_nonneg_left (expected_bucket_collisions_le hs hqsp.1 hqsp.2)
            ENNReal.toReal_nonneg
    _ = 16 * (s : ℝ) := by
        rw [← Finset.sum_mul, sum_toReal, one_mul]; ring

/-- Bob-to-Alice expected conditional transcript entropy `E_{h, rEq}[H(Π | X)] ≤ 16 * s`. -/
private theorem sUDISJ_expected_cond_entropy_left {s n : ℕ} (hs : 1 ≤ s) (hn : 0 < n)
    (μ : PMF ((Fin n → Bool) × (Fin n → Bool)))
    (hμ : ∀ q ∈ μ.support, q.1 ∈ sparseStrings s n ∧ q.2 ∈ sparseStrings s n) :
    have : Nonempty (Fin s) := ⟨⟨0, hs⟩⟩
    (∑ seed : SparseSeed s n, (PMF.uniformOfFintype (SparseSeed s n) seed).toReal *
        ∑ x : Fin n → Bool, ((μ.map Prod.fst) x).toReal *
          entropy ((conditionalSnd μ x).map
            fun y ↦ (sUDISJDetProto s n seed).leaf x y)) ≤ 16 * (s : ℝ) := by
  classical
  have : Nonempty (Fin s) := ⟨⟨0, hs⟩⟩
  dsimp only
  rw [uniform_sparseSeed_split]
  have hfixed_h (h : Fin n → Fin s) :
      (∑ rEq, (PMF.uniformOfFintype _ rEq).toReal *
          ∑ x : Fin n → Bool, ((μ.map Prod.fst) x).toReal *
            entropy ((conditionalSnd μ x).map
              fun y ↦ (sUDISJDetProto s n (h, rEq)).leaf x y)) ≤
        4 * (s : ℝ) + 6 * ∑ q : (Fin n → Bool) × (Fin n → Bool), (μ q).toReal *
          ((∑ b : Fin s,
            (bucketElems h q.1 b).length * (bucketElems h q.2 b).length : ℕ) : ℝ) := by
    have hswap_x :
        (∑ rEq, (PMF.uniformOfFintype _ rEq).toReal *
            ∑ x : Fin n → Bool, ((μ.map Prod.fst) x).toReal *
              entropy ((conditionalSnd μ x).map
                fun y ↦ (sUDISJDetProto s n (h, rEq)).leaf x y)) =
          ∑ x : Fin n → Bool, ((μ.map Prod.fst) x).toReal *
            ∑ rEq, (PMF.uniformOfFintype _ rEq).toReal *
              entropy ((conditionalSnd μ x).map
                fun y ↦ (sUDISJDetProto s n (h, rEq)).leaf x y) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      refine Finset.sum_congr rfl fun rEq _ ↦ by ring
    rw [hswap_x]
    have hstep_x :
        (∑ x : Fin n → Bool, ((μ.map Prod.fst) x).toReal *
            ∑ rEq, (PMF.uniformOfFintype _ rEq).toReal *
              entropy ((conditionalSnd μ x).map
                fun y ↦ (sUDISJDetProto s n (h, rEq)).leaf x y)) ≤
          ∑ x : Fin n → Bool, ((μ.map Prod.fst) x).toReal *
            (4 * (s : ℝ) + 6 * ∑ y : Fin n → Bool,
              (conditionalSnd μ x y).toReal *
                ((∑ b : Fin s,
                  (bucketElems h x b).length * (bucketElems h y b).length : ℕ) : ℝ)) := by
      refine Finset.sum_le_sum fun x _ ↦ ?_
      by_cases hx0 : (μ.map Prod.fst) x = 0
      · simp [hx0]
      · exact mul_le_mul_of_nonneg_left
          (sUDISJ_fixed_hx_bound hn h x (mem_fst_of_map_fst_ne_zero μ hμ hx0) _
            fun y hy ↦ mem_of_mem_support_conditionalSnd μ hμ hx0 hy)
          ENNReal.toReal_nonneg
    have hcollapse :
        (∑ x : Fin n → Bool, ((μ.map Prod.fst) x).toReal *
            ∑ y : Fin n → Bool,
              (conditionalSnd μ x y).toReal *
                ((∑ b : Fin s,
                  (bucketElems h x b).length * (bucketElems h y b).length : ℕ) : ℝ)) =
          ∑ q : (Fin n → Bool) × (Fin n → Bool), (μ q).toReal *
            ((∑ b : Fin s,
              (bucketElems h q.1 b).length * (bucketElems h q.2 b).length : ℕ) : ℝ) := by
      have hbind := bind_conditionalSnd μ
      conv_rhs => rw [← hbind, sum_bind_mul]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      congr 1
      rw [sum_map_mul]
    refine hstep_x.trans_eq ?_
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, sum_toReal, one_mul]
    rw [← hcollapse, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun x _ ↦ by ring
  calc ∑ h : Fin n → Fin s, (PMF.uniformOfFintype (Fin n → Fin s) h).toReal *
          ∑ rEq, (PMF.uniformOfFintype _ rEq).toReal *
            ∑ x : Fin n → Bool, ((μ.map Prod.fst) x).toReal *
              entropy ((conditionalSnd μ x).map
                fun y ↦ (sUDISJDetProto s n (h, rEq)).leaf x y)
      ≤ ∑ h : Fin n → Fin s, (PMF.uniformOfFintype (Fin n → Fin s) h).toReal *
          (4 * (s : ℝ) + 6 * ∑ q : (Fin n → Bool) × (Fin n → Bool), (μ q).toReal *
            ((∑ b : Fin s,
              (bucketElems h q.1 b).length * (bucketElems h q.2 b).length : ℕ) : ℝ)) :=
        Finset.sum_le_sum fun h _ ↦ mul_le_mul_of_nonneg_left (hfixed_h h) ENNReal.toReal_nonneg
    _ = 4 * (s : ℝ) + 6 * ∑ q : (Fin n → Bool) × (Fin n → Bool), (μ q).toReal *
          ∑ h : Fin n → Fin s, (PMF.uniformOfFintype (Fin n → Fin s) h).toReal *
            ((∑ b : Fin s,
              (bucketElems h q.1 b).length * (bucketElems h q.2 b).length : ℕ) : ℝ) := by
        simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, sum_toReal, one_mul]
        congr 1
        rw [Finset.mul_sum]
        have hsw :
            (∑ h : Fin n → Fin s, (PMF.uniformOfFintype (Fin n → Fin s) h).toReal *
                (6 * ∑ q : (Fin n → Bool) × (Fin n → Bool), (μ q).toReal *
                  ((∑ b : Fin s, (bucketElems h q.1 b).length *
                    (bucketElems h q.2 b).length : ℕ) : ℝ))) =
              ∑ q : (Fin n → Bool) × (Fin n → Bool), 6 * ((μ q).toReal *
                ∑ h : Fin n → Fin s, (PMF.uniformOfFintype (Fin n → Fin s) h).toReal *
                  ((∑ b : Fin s, (bucketElems h q.1 b).length *
                    (bucketElems h q.2 b).length : ℕ) : ℝ)) := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          refine Finset.sum_congr rfl fun h _ ↦ by ring
        exact hsw
    _ ≤ 4 * (s : ℝ) + 6 *
          ∑ q : (Fin n → Bool) × (Fin n → Bool), (μ q).toReal * (2 * (s : ℝ)) := by
        refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun q _ ↦ ?_)
          (by norm_num : (0 : ℝ) ≤ 6))
        by_cases hq0 : μ q = 0
        · simp [hq0]
        · have hqsp := hμ q ((PMF.mem_support_iff _ _).mpr hq0)
          exact mul_le_mul_of_nonneg_left (expected_bucket_collisions_le hs hqsp.1 hqsp.2)
            ENNReal.toReal_nonneg
    _ = 16 * (s : ℝ) := by
        rw [← Finset.sum_mul, sum_toReal, one_mul]; ring

/-- Expected internal information cost of `sUDISJDetProto s n seed` over uniform public coins
`seed : SparseSeed s n` is at most `32 * s` on every distribution `μ` supported on `s`-sparse
strings. -/
theorem sUDISJPublicCoin_expected_infoCost_le (s n : ℕ) (hs : 1 ≤ s)
    (μ : PMF ((Fin n → Bool) × (Fin n → Bool)))
    (hμ : ∀ q ∈ μ.support, q.1 ∈ sparseStrings s n ∧ q.2 ∈ sparseStrings s n) :
    have : Nonempty (Fin s) := ⟨⟨0, hs⟩⟩
    ∑ seed : SparseSeed s n, (PMF.uniformOfFintype (SparseSeed s n) seed).toReal *
        Cslib.Communication.internalInfoCost ((sUDISJDetProto s n seed).transcriptLaw μ) ≤
      32 * (s : ℝ) := by
  classical
  have : Nonempty (Fin s) := ⟨⟨0, hs⟩⟩
  by_cases hn : 0 < n
  · have hsplit_ic (seed : SparseSeed s n) :
        Cslib.Communication.internalInfoCost ((sUDISJDetProto s n seed).transcriptLaw μ) ≤
          (∑ y : Fin n → Bool, ((μ.map Prod.snd) y).toReal *
            entropy ((conditionalSnd (μ.map fun q ↦ (q.2, q.1)) y).map
              fun x ↦ (sUDISJDetProto s n seed).leaf x y)) +
          (∑ x : Fin n → Bool, ((μ.map Prod.fst) x).toReal *
            entropy ((conditionalSnd μ x).map
              fun y ↦ (sUDISJDetProto s n seed).leaf x y)) := by
      rw [Protocol.transcriptLaw_eq, Cslib.Communication.internalInfoCost_map]
      have h1 :
          condMutualInfo (μ.map fun q ↦ (q.2, q.1, (sUDISJDetProto s n seed).leaf q.1 q.2)) ≤
            conditionalEntropy (μ.map fun q ↦ (q.2, (sUDISJDetProto s n seed).leaf q.1 q.2)) := by
        have h := condMutualInfo_le_conditionalEntropy_snd
          (μ.map fun q ↦ (q.2, q.1, (sUDISJDetProto s n seed).leaf q.1 q.2))
        rw [PMF.map_comp] at h
        exact h
      have h2 :
          condMutualInfo (μ.map fun q ↦ (q.1, q.2, (sUDISJDetProto s n seed).leaf q.1 q.2)) ≤
            conditionalEntropy (μ.map fun q ↦ (q.1, (sUDISJDetProto s n seed).leaf q.1 q.2)) := by
        have h := condMutualInfo_le_conditionalEntropy_snd
          (μ.map fun q ↦ (q.1, q.2, (sUDISJDetProto s n seed).leaf q.1 q.2))
        rw [PMF.map_comp] at h
        exact h
      have heq1 :
          conditionalEntropy (μ.map fun q ↦ (q.2, (sUDISJDetProto s n seed).leaf q.1 q.2)) =
            ∑ y : Fin n → Bool, ((μ.map Prod.snd) y).toReal *
              entropy ((conditionalSnd (μ.map fun q ↦ (q.2, q.1)) y).map
                fun x ↦ (sUDISJDetProto s n seed).leaf x y) := by
        have hbind : (μ.map fun q ↦ (q.2, (sUDISJDetProto s n seed).leaf q.1 q.2)) =
            (μ.map Prod.snd).bind fun y ↦
              ((conditionalSnd (μ.map fun q ↦ (q.2, q.1)) y).map
                fun x ↦ (sUDISJDetProto s n seed).leaf x y).map (y, ·) := by
          have hcond := bind_conditionalSnd (μ.map fun q ↦ (q.2, q.1))
          have hfst : (μ.map fun q ↦ (q.2, q.1)).map Prod.fst = μ.map Prod.snd := by
            rw [PMF.map_comp]; rfl
          rw [hfst] at hcond
          have hcomp : (μ.map fun q ↦ (q.2, (sUDISJDetProto s n seed).leaf q.1 q.2)) =
              (μ.map fun q ↦ (q.2, q.1)).map fun p ↦
                (p.1, (sUDISJDetProto s n seed).leaf p.2 p.1) := by
            rw [PMF.map_comp]; rfl
          conv_lhs => rw [hcomp, ← hcond, PMF.map_bind]
          refine congrArg (PMF.bind _) (funext fun y ↦ ?_)
          rw [PMF.map_comp, PMF.map_comp]; rfl
        rw [hbind, conditionalEntropy_bind_pair]
      have heq2 :
          conditionalEntropy (μ.map fun q ↦ (q.1, (sUDISJDetProto s n seed).leaf q.1 q.2)) =
            ∑ x : Fin n → Bool, ((μ.map Prod.fst) x).toReal *
              entropy ((conditionalSnd μ x).map
                fun y ↦ (sUDISJDetProto s n seed).leaf x y) := by
        have hbind : (μ.map fun q ↦ (q.1, (sUDISJDetProto s n seed).leaf q.1 q.2)) =
            (μ.map Prod.fst).bind fun x ↦
              ((conditionalSnd μ x).map
                fun y ↦ (sUDISJDetProto s n seed).leaf x y).map (x, ·) := by
          have hcond := bind_conditionalSnd μ
          conv_lhs => rw [← hcond, PMF.map_bind]
          refine congrArg (PMF.bind _) (funext fun x ↦ ?_)
          rw [PMF.map_comp, PMF.map_comp]; rfl
        rw [hbind, conditionalEntropy_bind_pair]
      linarith
    have hsideA := sUDISJ_expected_cond_entropy_right hs hn μ hμ
    have hsideB := sUDISJ_expected_cond_entropy_left hs hn μ hμ
    calc ∑ seed : SparseSeed s n, (PMF.uniformOfFintype (SparseSeed s n) seed).toReal *
            Cslib.Communication.internalInfoCost ((sUDISJDetProto s n seed).transcriptLaw μ)
        ≤ ∑ seed : SparseSeed s n, (PMF.uniformOfFintype (SparseSeed s n) seed).toReal *
            ((∑ y : Fin n → Bool, ((μ.map Prod.snd) y).toReal *
                entropy ((conditionalSnd (μ.map fun q ↦ (q.2, q.1)) y).map
                  fun x ↦ (sUDISJDetProto s n seed).leaf x y)) +
             (∑ x : Fin n → Bool, ((μ.map Prod.fst) x).toReal *
                entropy ((conditionalSnd μ x).map
                  fun y ↦ (sUDISJDetProto s n seed).leaf x y))) :=
          Finset.sum_le_sum fun seed _ ↦
            mul_le_mul_of_nonneg_left (hsplit_ic seed) ENNReal.toReal_nonneg
      _ = (∑ seed : SparseSeed s n, (PMF.uniformOfFintype (SparseSeed s n) seed).toReal *
              ∑ y : Fin n → Bool, ((μ.map Prod.snd) y).toReal *
                entropy ((conditionalSnd (μ.map fun q ↦ (q.2, q.1)) y).map
                  fun x ↦ (sUDISJDetProto s n seed).leaf x y)) +
          (∑ seed : SparseSeed s n, (PMF.uniformOfFintype (SparseSeed s n) seed).toReal *
              ∑ x : Fin n → Bool, ((μ.map Prod.fst) x).toReal *
                entropy ((conditionalSnd μ x).map
                  fun y ↦ (sUDISJDetProto s n seed).leaf x y)) := by
          simp_rw [mul_add, Finset.sum_add_distrib]
      _ ≤ 16 * (s : ℝ) + 16 * (s : ℝ) := add_le_add hsideA hsideB
      _ = 32 * (s : ℝ) := by ring
  · have h0 (seed : SparseSeed s n) :
        Cslib.Communication.internalInfoCost ((sUDISJDetProto s n seed).transcriptLaw μ) = 0 := by
      have hle := Protocol.internalInfoCost_le_depth (sUDISJDetProto s n seed) μ
      have hge :=
        Cslib.Communication.internalInfoCost_nonneg ((sUDISJDetProto s n seed).transcriptLaw μ)
      have hdep : (sUDISJDetProto s n seed).depth = 0 := by simp [sUDISJDetProto, hn]
      rw [hdep, Nat.cast_zero] at hle
      linarith
    simp_rw [h0, mul_zero, Finset.sum_const_zero]
    positivity

/-- By averaging over the public coins `seed : SparseSeed s n`, for every `s`-sparse input
distribution `μ` there exists a zero-error deterministic protocol for `s-UDISJ` with internal
information cost at most `32 * s`. -/
theorem exists_det_zero_error_sUDISJ_infoCost_le (s n : ℕ) (hs : 1 ≤ s)
    (μ : PMF ((Fin n → Bool) × (Fin n → Bool)))
    (hμ : ∀ q ∈ μ.support, q.1 ∈ sparseStrings s n ∧ q.2 ∈ sparseStrings s n) :
    ∃ p : Protocol (Fin n → Bool) (Fin n → Bool) Bool,
      p.Solves (sUDISJRel s n) (sparseStrings s n) (sparseStrings s n) ∧
      Cslib.Communication.internalInfoCost (p.transcriptLaw μ) ≤ 32 * (s : ℝ) := by
  have : Nonempty (Fin s) := ⟨⟨0, hs⟩⟩
  have havg := sUDISJPublicCoin_expected_infoCost_le s n hs μ hμ
  by_contra hnone
  push Not at hnone
  have hgt : ∀ seed : SparseSeed s n,
      32 * (s : ℝ) <
        Cslib.Communication.internalInfoCost ((sUDISJDetProto s n seed).transcriptLaw μ) :=
    fun seed ↦ hnone (sUDISJDetProto s n seed) (sUDISJDetProto_solves seed)
  have hlt : 32 * (s : ℝ) <
      ∑ seed : SparseSeed s n, (PMF.uniformOfFintype (SparseSeed s n) seed).toReal *
        Cslib.Communication.internalInfoCost ((sUDISJDetProto s n seed).transcriptLaw μ) := by
    calc 32 * (s : ℝ)
        = ∑ seed : SparseSeed s n,
            (PMF.uniformOfFintype (SparseSeed s n) seed).toReal * (32 * (s : ℝ)) := by
          rw [← Finset.sum_mul, sum_toReal, one_mul]
      _ < ∑ seed : SparseSeed s n, (PMF.uniformOfFintype (SparseSeed s n) seed).toReal *
            Cslib.Communication.internalInfoCost ((sUDISJDetProto s n seed).transcriptLaw μ) := by
          refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun seed _ ↦ ?_
          have hpos : 0 < (PMF.uniformOfFintype (SparseSeed s n) seed).toReal := by
            rw [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
            positivity
          exact mul_lt_mul_of_pos_left (hgt seed) hpos
  linarith

/-- **Section 1 Lemma (`introduction.tex:98-100`, canonical `PublicCoin.infoComplexity` form)**:
for every `s ≥ 1`, `n : ℕ`, and every distribution `μ` supported on `s`-sparse input pairs, the
zero-error information complexity of `s-UDISJ` under `μ` is at most `32 * s` (`O(s)`). -/
theorem sUDISJ_zero_error_infoComplexity_le (s n : ℕ) (hs : 1 ≤ s)
    (μ : PMF ((Fin n → Bool) × (Fin n → Bool)))
    (hμ : ∀ q ∈ μ.support, q.1 ∈ sparseStrings s n ∧ q.2 ∈ sparseStrings s n) :
    PublicCoin.infoComplexity 0 (sUDISJRel s n) (sparseStrings s n) (sparseStrings s n) μ ≤
      ENNReal.ofReal (32 * (s : ℝ)) := by
  obtain ⟨p, hp_sol, hp_ic⟩ := exists_det_zero_error_sUDISJ_infoCost_le s n hs μ hμ
  exact (PublicCoin.infoComplexity_le_protocol hp_sol le_rfl μ).trans
    (ENNReal.ofReal_le_ofReal hp_ic)

/-- **Section 1 Lemma (`introduction.tex:98-100`, universal + `infoComplexity` statement)**:
for every `s ≥ 1` and `n : ℕ`, there is a universal zero-error public-coin protocol `π` for
`s-UDISJ` (with explicit coin-averaged internal information cost `≤ 32 * s`), and the zero-error
information complexity of `s-UDISJ` under every `s`-sparse distribution `μ` is at most `32 * s`. -/
theorem exists_zero_error_sUDISJ_linear_infoCost (s n : ℕ) (hs : 1 ≤ s) :
    have : Nonempty (Fin s) := ⟨⟨0, hs⟩⟩
    (sUDISJPublicCoin s n hs).Solves 0 (sUDISJRel s n) (sparseStrings s n) (sparseStrings s n) ∧
    ∀ μ : PMF ((Fin n → Bool) × (Fin n → Bool)),
      (∀ q ∈ μ.support, q.1 ∈ sparseStrings s n ∧ q.2 ∈ sparseStrings s n) →
      (∑ seed : SparseSeed s n, (PMF.uniformOfFintype (SparseSeed s n) seed).toReal *
          Cslib.Communication.internalInfoCost ((sUDISJDetProto s n seed).transcriptLaw μ) ≤
        32 * (s : ℝ)) ∧
      PublicCoin.infoComplexity 0 (sUDISJRel s n) (sparseStrings s n) (sparseStrings s n) μ ≤
        ENNReal.ofReal (32 * (s : ℝ)) :=
  ⟨sUDISJPublicCoin_solves_zero s n hs, fun μ hμ ↦
    ⟨sUDISJPublicCoin_expected_infoCost_le s n hs μ hμ,
     sUDISJ_zero_error_infoComplexity_le s n hs μ hμ⟩⟩

end SparseZeroErrorProto

end Papers.arxiv_2309_13517
