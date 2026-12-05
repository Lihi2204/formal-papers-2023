module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuval Emek, Yuval Gil, Maciej Pacut, Stefan
   Schmid, "Online Algorithms with Randomly Infused Advice", arXiv:2302.05366,
   https://arxiv.org/abs/2302.05366. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_05366.SetCoverDefs
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 6.1 (Part 3a): Two-Halves Encoding and 13-Bucket Queue Construction

This module defines the Two-Halves subset encoding, the 13-bucket queue state reconstruction
`BQState` / `bqStep` / `bqFold`, the lazy randomness-oblivious bit-buffer algorithm
`bucketQueueAlg`, and the omniscient oracle `bucketQueueOracle` used in `LowerBoundsSetCover.lean`
to refute `thm:lb_setcover` (`main.tex:872-876`) and `intro-theorem:set-cover-lower-bound`
(`main.tex:344-351`) of `arXiv:2302.05366`.
-/

open scoped ENNReal

public section

namespace Papers.arxiv_2302_05366

section SetCoverRefutationDefs

/-! ### Elementary binomial packing & base-`R` serialization -/

/-- Elementary binomial lower bound: for all `k ≤ h`, `h ^ k ≤ k ^ k * Nat.choose h k`. -/
private theorem pow_le_pow_mul_choose : ∀ (k h : ℕ), k ≤ h → h ^ k ≤ k ^ k * Nat.choose h k := by
  intro k h hkh
  have hprod : (∏ i ∈ Finset.range k, (k - i)) * h ^ k ≤
      k ^ k * (∏ i ∈ Finset.range k, (h - i)) := by
    have hstep : ∀ i ∈ Finset.range k, (k - i) * h ≤ k * (h - i) := by
      intro i hi
      have hik : i < k := Finset.mem_range.mp hi
      zify [le_of_lt hik, le_trans (le_of_lt hik) hkh]
      nlinarith
    calc (∏ i ∈ Finset.range k, (k - i)) * h ^ k
        = ∏ i ∈ Finset.range k, ((k - i) * h) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
      _ ≤ ∏ i ∈ Finset.range k, (k * (h - i)) :=
          Finset.prod_le_prod fun i hi => hstep i hi
      _ = k ^ k * ∏ i ∈ Finset.range k, (h - i) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  have hdesc_eq : ∀ n m, (∏ i ∈ Finset.range m, (n - i)) = Nat.descFactorial n m := by
    intro n m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.prod_range_succ, ih, Nat.descFactorial_succ, mul_comm]
  have hfact_eq : (∏ i ∈ Finset.range k, (k - i)) = k.factorial := by
    rw [hdesc_eq k k, Nat.descFactorial_self]
  have hchoose_eq : (∏ i ∈ Finset.range k, (h - i)) = k.factorial * Nat.choose h k := by
    rw [hdesc_eq h k, Nat.descFactorial_eq_factorial_mul_choose]
  rw [hfact_eq, hchoose_eq, mul_left_comm] at hprod
  exact Nat.le_of_mul_le_mul_left hprod (Nat.factorial_pos k)

/-- Degree bucket `b ∈ Fin 13` for a large covering set (`4000 < F.card ≤ 2 ^ 60000`). -/
def degBucket (card : ℕ) : Fin 13 :=
  ⟨min 12 (Nat.log 2 (Nat.clog 2 card) - 3), by omega⟩

/-- Bit-width allocated per queued index in bucket `b`: `2 ^ (b.val + 4)`. -/
def bucketWidth (b : Fin 13) : ℕ :=
  2 ^ (b.val + 4)

/-- Degree-bucket width bounds for `4000 < card ≤ 2 ^ 60000`. -/
theorem degBucket_bounds {card : ℕ} (hlo : 4000 < card) (hhi : card ≤ 2 ^ 60000) :
    let w := Nat.clog 2 card
    let b := degBucket card
    12 ≤ w ∧ w ≤ 60000 ∧ card ≤ 2 ^ w ∧ 2 ^ (b.val + 3) ≤ w ∧ w < bucketWidth b ∧
      bucketWidth b ≤ 2 * w := by
  intro w b
  have h2 : 1 < 2 := Nat.one_lt_two
  have hw60 : w ≤ 60000 :=
    (fun (n : ℕ) (hn : card ≤ 2 ^ n) => (Nat.clog_le_iff_le_pow h2).mpr hn) 60000 hhi
  clear hhi
  have hw12 : 12 ≤ w := by
    have hlt : 2 ^ 11 < card := by
      have h11 : 2 ^ 11 = 2048 := by decide
      omega
    have hle : 11 < w := (Nat.lt_clog_iff_pow_lt h2).mpr hlt
    omega
  have hcard_le : card ≤ 2 ^ w := Nat.le_pow_clog h2 card
  have hlog_ge3 : 3 ≤ Nat.log 2 w := by
    have h8 : 2 ^ 3 ≤ w := by
      have : 2 ^ 3 = 8 := by decide
      omega
    exact (Nat.le_log_iff_pow_le h2 (by omega)).mpr h8
  have hlog_lt16 : Nat.log 2 w < 16 := by
    have h65 : w < 2 ^ 16 := by
      have : 2 ^ 16 = 65536 := by decide
      omega
    exact Nat.log_lt_of_lt_pow (by omega) h65
  have hb_eq : b.val + 3 = Nat.log 2 w := by
    change min 12 (Nat.log 2 w - 3) + 3 = Nat.log 2 w
    omega
  have hlo_w : 2 ^ (b.val + 3) ≤ w := by
    rw [hb_eq]; exact Nat.pow_log_le_self 2 (by omega)
  have hhi_w : w < bucketWidth b := by
    unfold bucketWidth
    rw [show b.val + 4 = (b.val + 3) + 1 by omega, hb_eq]
    exact Nat.lt_pow_succ_log_self h2 w
  have hbw_le : bucketWidth b ≤ 2 * w := by
    unfold bucketWidth
    rw [show b.val + 4 = (b.val + 3) + 1 by omega, pow_succ]
    omega
  exact ⟨hw12, hw60, hcard_le, hlo_w, hhi_w, hbw_le⟩

/-- Two-Halves capacity bound: for any `4000 < card ≤ 2 ^ 60000`, `h = card / 2`, and
`b = degBucket card`, a single `500`-subset of a half of size `h` encodes `38` indices of width
`bucketWidth b`: `(2 ^ bucketWidth b) ^ 38 ≤ Nat.choose h 500`. -/
theorem twoHalves_capacity {card : ℕ} (hlo : 4000 < card) (hhi : card ≤ 2 ^ 60000) :
    (2 ^ bucketWidth (degBucket card)) ^ 38 ≤ Nat.choose (card / 2) 500 := by
  set h := card / 2
  set w := Nat.clog 2 card
  set b := degBucket card
  obtain ⟨hw12, _, _, _, _, hbw_le⟩ := degBucket_bounds hlo hhi
  clear hhi
  have hbw_le' : bucketWidth b ≤ 2 * w := hbw_le
  have hh2000 : 2000 ≤ h := by omega
  have hpow_le : (2 ^ bucketWidth b) ^ 38 * 500 ^ 500 ≤ h ^ 500 := by
    rw [← pow_mul]
    have hexp_le : bucketWidth b * 38 ≤ 76 * w := by omega
    by_cases hw14 : w < 14
    · have hsub : ∀ (k : ℕ), bucketWidth b * 38 ≤ 2 * k → 2 ^ 2 * k ≤ h →
          2 ^ (bucketWidth b * 38) * k ^ k ≤ h ^ k := fun k h1 h2 => by
        calc 2 ^ (bucketWidth b * 38) * k ^ k
            ≤ 2 ^ (2 * k) * k ^ k :=
              Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) h1)
          _ = (2 ^ 2 * k) ^ k := by rw [pow_mul, ← mul_pow]
          _ ≤ h ^ k := Nat.pow_le_pow_left h2 k
      exact hsub 500 (by omega) (by omega)
    · push Not at hw14
      have h2wm2 : 2 ^ (w - 2) ≤ h := by
        have hlt : 2 ^ (w - 1) < card :=
          (Nat.lt_clog_iff_pow_lt Nat.one_lt_two).mp (by omega)
        have h2 : 2 ^ (w - 1) = 2 * 2 ^ (w - 2) := by
          rw [show w - 1 = (w - 2) + 1 by omega, pow_succ]; ring
        omega
      have hsub2 : ∀ (k : ℕ), k ≤ 2 ^ 9 → bucketWidth b * 38 + 9 * k ≤ (w - 2) * k →
          2 ^ (bucketWidth b * 38) * k ^ k ≤ h ^ k := fun k hk hle => by
        have hk_le : k ^ k ≤ 2 ^ (9 * k) := by
          calc k ^ k ≤ (2 ^ 9) ^ k := Nat.pow_le_pow_left hk k
            _ = 2 ^ (9 * k) := (pow_mul 2 9 k).symm
        calc 2 ^ (bucketWidth b * 38) * k ^ k
            ≤ 2 ^ (bucketWidth b * 38) * 2 ^ (9 * k) := Nat.mul_le_mul_left _ hk_le
          _ = 2 ^ (bucketWidth b * 38 + 9 * k) := (pow_add 2 _ _).symm
          _ ≤ 2 ^ ((w - 2) * k) := Nat.pow_le_pow_right (by omega) hle
          _ = (2 ^ (w - 2)) ^ k := pow_mul 2 (w - 2) k
          _ ≤ h ^ k := Nat.pow_le_pow_left h2wm2 k
      exact hsub2 500 (by decide) (by omega)
  have hchoose := pow_le_pow_mul_choose 500 h (by omega)
  have hcancel : ∀ (k : ℕ), 0 < k → (2 ^ bucketWidth b) ^ 38 * k ^ k ≤ h ^ k →
      h ^ k ≤ k ^ k * Nat.choose h k → (2 ^ bucketWidth b) ^ 38 ≤ Nat.choose h k :=
    fun k hk h1 h2 =>
      Nat.le_of_mul_le_mul_left (by rw [mul_comm]; exact h1.trans h2) (Nat.pow_pos hk)
  exact hcancel 500 (by omega) hpow_le hchoose

/-- Serialize a list of base-`R` digits into a natural number. -/
def packBase (R : ℕ) : List ℕ → ℕ
  | [] => 0
  | x :: xs => x % R + R * packBase R xs

/-- Deserialize `n` base-`R` digits from a natural number. -/
def unpackBase (R : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n + 1, v => (v % R) :: unpackBase R n (v / R)

/-- `unpackBase R n v` always has length `n`. -/
theorem length_unpackBase (R : ℕ) : ∀ n v, (unpackBase R n v).length = n
  | 0, _ => rfl
  | n + 1, v => by simp [unpackBase, length_unpackBase R n (v / R)]

/-- `packBase R xs` is strictly smaller than `R ^ xs.length` whenever `0 < R`. -/
theorem packBase_lt {R : ℕ} (hR : 0 < R) :
    ∀ (xs : List ℕ), packBase R xs < R ^ xs.length
  | [] => by simp [packBase]
  | x :: xs => by
    simp only [packBase, List.length_cons, pow_succ']
    have hx : x % R < R := Nat.mod_lt x hR
    have ih := packBase_lt hR xs
    have hmul : R * (packBase R xs + 1) ≤ R * R ^ xs.length := Nat.mul_le_mul_left R ih
    rw [mul_add, mul_one] at hmul
    omega

/-- `unpackBase` is a left inverse to `packBase` on lists of digits `< R`. -/
theorem unpackBase_packBase {R : ℕ} (hR : 0 < R) :
    ∀ (xs : List ℕ), (∀ x ∈ xs, x < R) → unpackBase R xs.length (packBase R xs) = xs
  | [], _ => rfl
  | x :: xs, hlt => by
    have hx : x < R := hlt x List.mem_cons_self
    have hxs : ∀ y ∈ xs, y < R := fun y hy => hlt y (List.mem_cons_of_mem x hy)
    simp only [List.length_cons, packBase, unpackBase, Nat.mod_eq_of_lt hx]
    have hmod : (x + R * packBase R xs) % R = x := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]
    have hdiv : (x + R * packBase R xs) / R = packBase R xs := by
      rw [Nat.add_mul_div_left _ _ hR, Nat.div_eq_of_lt hx, zero_add]
    rw [hmod, hdiv, unpackBase_packBase hR xs hxs]

/-! ### Canonical Two-Halves subset encoding & decoding -/

section TwoHalves

variable {I : Type} [DecidableEq I]

/-- Canonical enumeration `Fin F.card ≃ F` of a `Finset I`. -/
noncomputable def finsetOrd (F : Finset I) : Fin F.card ≃ F :=
  F.equivFin.symm

/-- First disjoint half `H₀ ⊆ F` of size `F.card / 2`. -/
private noncomputable def half0 (F : Finset I) : Finset I :=
  (Finset.univ : Finset (Fin (F.card / 2))).image fun t =>
    (finsetOrd F ⟨t.val, by omega⟩).val

/-- Second disjoint half `H₁ ⊆ F` of size `F.card / 2`. -/
private noncomputable def half1 (F : Finset I) : Finset I :=
  (Finset.univ : Finset (Fin (F.card / 2))).image fun t =>
    (finsetOrd F ⟨F.card / 2 + t.val, by omega⟩).val

private theorem half0_subset (F : Finset I) : half0 F ⊆ F := by
  intro x hx
  simp only [half0, Finset.mem_image, Finset.mem_univ, true_and] at hx
  rcases hx with ⟨t, rfl⟩
  exact (finsetOrd F _).2

private theorem half1_subset (F : Finset I) : half1 F ⊆ F := by
  intro x hx
  simp only [half1, Finset.mem_image, Finset.mem_univ, true_and] at hx
  rcases hx with ⟨t, rfl⟩
  exact (finsetOrd F _).2

private theorem card_half0 (F : Finset I) : (half0 F).card = F.card / 2 := by
  unfold half0
  rw [Finset.card_image_of_injective _ (fun a b h => by
    have hsub : finsetOrd F ⟨a.val, by omega⟩ = finsetOrd F ⟨b.val, by omega⟩ := Subtype.ext h
    have hinj := (finsetOrd F).injective hsub
    exact Fin.ext (by simpa using congrArg Fin.val hinj)), Finset.card_univ, Fintype.card_fin]

private theorem card_half1 (F : Finset I) : (half1 F).card = F.card / 2 := by
  unfold half1
  rw [Finset.card_image_of_injective _ (fun a b h => by
    have hsub : finsetOrd F ⟨F.card / 2 + a.val, by omega⟩ =
        finsetOrd F ⟨F.card / 2 + b.val, by omega⟩ := Subtype.ext h
    have hinj := (finsetOrd F).injective hsub
    have hval : F.card / 2 + a.val = F.card / 2 + b.val := congrArg Fin.val hinj
    exact Fin.ext (by omega)), Finset.card_univ, Fintype.card_fin]

private theorem half0_disjoint_half1 (F : Finset I) : Disjoint (half0 F) (half1 F) := by
  rw [Finset.disjoint_left]
  intro x hx0 hx1
  simp only [half0, half1, Finset.mem_image, Finset.mem_univ, true_and] at hx0 hx1
  rcases hx0 with ⟨a, rfl⟩
  rcases hx1 with ⟨b, hb⟩
  have hsub : finsetOrd F ⟨F.card / 2 + b.val, by omega⟩ = finsetOrd F ⟨a.val, by omega⟩ :=
    Subtype.ext hb
  have hval : F.card / 2 + b.val = a.val := congrArg Fin.val ((finsetOrd F).injective hsub)
  have ha := a.isLt
  omega

/-- Canonical bijection `Fin (Nat.choose (F.card / 2) 500) ≃ powersetCard 500 H` for a half `H`. -/
private noncomputable def halfSubsetEquiv (H : Finset I) (h : ℕ) (hH : H.card = h) :
    Fin (Nat.choose h 500) ≃ (H.powersetCard 500) :=
  (Finset.equivFinOfCardEq (by rw [Finset.card_powersetCard, hH])).symm

/-- Encode a pivot set `i ∈ F` and a message `code : Fin (Nat.choose (F.card / 2) 500)` into a
`501`-element subset `insert i T ⊆ F` using the Two-Halves Trick. -/
noncomputable def encodeHalf (F : Finset I) (i : I)
    (code : Fin (Nat.choose (F.card / 2) 500)) : Finset I :=
  if i ∈ half0 F then
    insert i (halfSubsetEquiv (half1 F) (F.card / 2) (card_half1 F) code).val
  else
    insert i (halfSubsetEquiv (half0 F) (F.card / 2) (card_half0 F) code).val

/-- Decode the `500`-subset message rank from a `501`-element answer `S ⊆ F`. -/
noncomputable def decodeHalf (F S : Finset I) : ℕ :=
  if h0 : S ∩ half0 F ∈ (half0 F).powersetCard 500 then
    ((halfSubsetEquiv (half0 F) (F.card / 2) (card_half0 F)).symm ⟨S ∩ half0 F, h0⟩).val
  else if h1 : S ∩ half1 F ∈ (half1 F).powersetCard 500 then
    ((halfSubsetEquiv (half1 F) (F.card / 2) (card_half1 F)).symm ⟨S ∩ half1 F, h1⟩).val
  else 0

/-- Decode the pivot element `i` from a `501`-element answer `S ⊆ F` (falling back to a default
element of `F` if `S` is malformed). -/
noncomputable def decodePivot (F S : Finset I) (hF : 0 < F.card) : I :=
  if (S ∩ half0 F).card = 500 then
    if hne : (S \ half0 F).Nonempty then hne.choose else (finsetOrd F ⟨0, hF⟩).val
  else if hne : (S ∩ half0 F).Nonempty then hne.choose
  else (finsetOrd F ⟨0, hF⟩).val

/-- Round-trip correctness of the Two-Halves encoding: `encodeHalf F i code` is a `501`-element
subset of `F` containing `i` from which `decodeHalf` recovers `code.val` and `decodePivot` recovers
`i`. -/
theorem encodeHalf_spec (F : Finset I) {i : I} (hi : i ∈ F)
    (code : Fin (Nat.choose (F.card / 2) 500)) :
    encodeHalf F i code ⊆ F ∧
    i ∈ encodeHalf F i code ∧
    (encodeHalf F i code).card = 501 ∧
    decodeHalf F (encodeHalf F i code) = code.val ∧
    ∀ hF : 0 < F.card, decodePivot F (encodeHalf F i code) hF = i := by
  by_cases hi0 : i ∈ half0 F
  · set T := (halfSubsetEquiv (half1 F) (F.card / 2) (card_half1 F) code).val
    have hTmem : T ∈ (half1 F).powersetCard 500 :=
      (halfSubsetEquiv (half1 F) (F.card / 2) (card_half1 F) code).2
    have hTsub : T ⊆ half1 F := (Finset.mem_powersetCard.mp hTmem).1
    have hTcard : T.card = 500 := (Finset.mem_powersetCard.mp hTmem).2
    have hiT : i ∉ T := fun h =>
      Finset.disjoint_left.mp (half0_disjoint_half1 F) hi0 (hTsub h)
    have hS : encodeHalf F i code = insert i T := by simp [encodeHalf, hi0, T]
    have hS0 : encodeHalf F i code ∩ half0 F = {i} := by
      rw [hS]; ext x
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | hxT, hx0⟩
        · rfl
        · exact absurd hx0 (Finset.disjoint_right.mp (half0_disjoint_half1 F) (hTsub hxT))
      · rintro rfl; exact ⟨Or.inl rfl, hi0⟩
    have hS1 : encodeHalf F i code ∩ half1 F = T := by
      rw [hS]; ext x
      simp only [Finset.mem_inter, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hxT, hx1⟩
        · exact absurd hi0 (Finset.disjoint_right.mp (half0_disjoint_half1 F) hx1)
        · exact hxT
      · intro hxT; exact ⟨Or.inr hxT, hTsub hxT⟩
    refine ⟨?_, by rw [hS]; exact Finset.mem_insert_self i T,
      by rw [hS, Finset.card_insert_of_notMem hiT, hTcard], ?_, ?_⟩
    · rw [hS]; exact Finset.insert_subset_iff.mpr ⟨hi, hTsub.trans (half1_subset F)⟩
    · unfold decodeHalf
      have hnot0 : ¬ encodeHalf F i code ∩ half0 F ∈ (half0 F).powersetCard 500 := by
        rw [hS0, Finset.mem_powersetCard]; simp
      have hmem1 : encodeHalf F i code ∩ half1 F ∈ (half1 F).powersetCard 500 := by
        rw [hS1]; exact hTmem
      simp only [hnot0, hmem1, ↓reduceDIte]
      have hsub : (⟨encodeHalf F i code ∩ half1 F, hmem1⟩ : (half1 F).powersetCard 500) =
          halfSubsetEquiv (half1 F) (F.card / 2) (card_half1 F) code := Subtype.ext hS1
      rw [hsub, Equiv.symm_apply_apply]
    · intro hF
      unfold decodePivot
      have hc0 : (encodeHalf F i code ∩ half0 F).card ≠ 500 := by rw [hS0]; simp
      have hne0 : (encodeHalf F i code ∩ half0 F).Nonempty := by rw [hS0]; exact ⟨i, by simp⟩
      simp only [hc0, ↓reduceIte, hne0, ↓reduceDIte]
      exact Finset.mem_singleton.mp (hS0 ▸ hne0.choose_spec)
  · set T := (halfSubsetEquiv (half0 F) (F.card / 2) (card_half0 F) code).val
    have hTmem : T ∈ (half0 F).powersetCard 500 :=
      (halfSubsetEquiv (half0 F) (F.card / 2) (card_half0 F) code).2
    have hTsub : T ⊆ half0 F := (Finset.mem_powersetCard.mp hTmem).1
    have hTcard : T.card = 500 := (Finset.mem_powersetCard.mp hTmem).2
    have hiT : i ∉ T := fun h => hi0 (hTsub h)
    have hS : encodeHalf F i code = insert i T := by simp [encodeHalf, hi0, T]
    have hS0 : encodeHalf F i code ∩ half0 F = T := by
      rw [hS]; ext x
      simp only [Finset.mem_inter, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hxT, hx0⟩
        · exact absurd hx0 hi0
        · exact hxT
      · intro hxT; exact ⟨Or.inr hxT, hTsub hxT⟩
    have hSdiff : encodeHalf F i code \ half0 F = {i} := by
      rw [hS]; ext x
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | hxT, hx0⟩
        · rfl
        · exact absurd (hTsub hxT) hx0
      · rintro rfl; exact ⟨Or.inl rfl, hi0⟩
    refine ⟨?_, by rw [hS]; exact Finset.mem_insert_self i T,
      by rw [hS, Finset.card_insert_of_notMem hiT, hTcard], ?_, ?_⟩
    · rw [hS]; exact Finset.insert_subset_iff.mpr ⟨hi, hTsub.trans (half0_subset F)⟩
    · unfold decodeHalf
      have hmem0 : encodeHalf F i code ∩ half0 F ∈ (half0 F).powersetCard 500 := by
        rw [hS0]; exact hTmem
      simp only [hmem0, ↓reduceDIte]
      have hsub : (⟨encodeHalf F i code ∩ half0 F, hmem0⟩ : (half0 F).powersetCard 500) =
          halfSubsetEquiv (half0 F) (F.card / 2) (card_half0 F) code := Subtype.ext hS0
      rw [hsub, Equiv.symm_apply_apply]
    · intro hF
      unfold decodePivot
      have hc0 : (encodeHalf F i code ∩ half0 F).card = 500 := by rw [hS0]; exact hTcard
      have hne : (encodeHalf F i code \ half0 F).Nonempty := by rw [hSdiff]; exact ⟨i, by simp⟩
      simp only [hc0, ↓reduceIte, hne, ↓reduceDIte]
      exact Finset.mem_singleton.mp (hSdiff ▸ hne.choose_spec)

end TwoHalves

/-! ### 13-bucket queue state, bit-buffer algorithm `bucketQueueAlg`, and oracle -/

section BucketQueueDefs

variable {U I : Type} [Fintype I] [DecidableEq U] [DecidableEq I]

/-- Reconstructed 13-bucket queue state `(bought, clean, queues)` from past history. -/
@[ext]
structure BQState (I : Type) where
  /-- All sets actually bought so far. -/
  bought : Finset I
  /-- Per-bucket clean cover (adds only pivots and popped indices, independent of payload noise). -/
  clean : Fin 13 → Finset I
  /-- Per-bucket FIFO queue of queued local set indices (length at most `38`). -/
  queues : Fin 13 → List ℕ

/-- Initial empty 13-bucket queue state. -/
@[expose]
def BQState.init (I : Type) : BQState I :=
  ⟨∅, fun _ => ∅, fun _ => []⟩

/-- The initial state has empty `bought` cover. -/
theorem BQState.init_bought (I : Type) : (BQState.init I).bought = ∅ := rfl

/-- The initial state has empty per-bucket `clean` covers. -/
theorem BQState.init_clean (I : Type) (b : Fin 13) : (BQState.init I).clean b = ∅ := rfl

/-- The initial state has empty per-bucket queues. -/
theorem BQState.init_queues (I : Type) (b : Fin 13) : (BQState.init I).queues b = [] := rfl

/-- One step of the deterministic state reconstruction from `(e, A_step)`. -/
noncomputable def bqStep (inst : SetCoverInstance U I) (st : BQState I)
    (e : U) (A_step : Finset I) : BQState I :=
  let F := inst.coveringSets e
  let bought' := st.bought ∪ A_step
  if hlarge : 4000 < F.card then
    let b := degBucket F.card
    if inst.IsCovered (st.clean b) e then
      ⟨bought', st.clean, st.queues⟩
    else
      match st.queues b with
      | head :: rest =>
          let i := (finsetOrd F ⟨head % F.card, Nat.mod_lt _ (by omega)⟩).val
          ⟨bought', Function.update st.clean b (insert i (st.clean b)),
            Function.update st.queues b rest⟩
      | [] =>
          if inst.IsCovered st.bought e then
            ⟨bought', st.clean, st.queues⟩
          else if A_step.card = 501 then
            let piv := decodePivot F A_step (by omega)
            let q' := unpackBase (2 ^ bucketWidth b) 38 (decodeHalf F A_step)
            ⟨bought', Function.update st.clean b (insert piv (st.clean b)),
              Function.update st.queues b q'⟩
          else
            ⟨bought', st.clean, st.queues⟩
  else
    ⟨bought', st.clean, st.queues⟩

/-- Specification of `bqStep` when `|F(e)| ≤ 4000`. -/
theorem bqStep_small (inst : SetCoverInstance U I) (st : BQState I) (e : U) (a : Finset I)
    (h : ¬ 4000 < (inst.coveringSets e).card) :
    bqStep inst st e a = ⟨st.bought ∪ a, st.clean, st.queues⟩ := by
  unfold bqStep; simp only [h, ↓reduceDIte]

/-- Specification of `bqStep` when `4000 < |F(e)|` and `e` is covered by `st.clean b`. -/
theorem bqStep_covered_clean (inst : SetCoverInstance U I) (st : BQState I) (e : U) (a : Finset I)
    (hlarge : 4000 < (inst.coveringSets e).card)
    (hcov : inst.IsCovered (st.clean (degBucket (inst.coveringSets e).card)) e) :
    bqStep inst st e a = ⟨st.bought ∪ a, st.clean, st.queues⟩ := by
  unfold bqStep; simp only [hlarge, ↓reduceDIte, hcov, ↓reduceIte]

/-- Specification of `bqStep` when popping a nonempty bucket queue `head :: rest`. -/
theorem bqStep_pop (inst : SetCoverInstance U I) (st : BQState I) (e : U) (a : Finset I)
    (hlarge : 4000 < (inst.coveringSets e).card)
    (hncov : ¬ inst.IsCovered (st.clean (degBucket (inst.coveringSets e).card)) e)
    {head : ℕ} {rest : List ℕ}
    (hq : st.queues (degBucket (inst.coveringSets e).card) = head :: rest) :
    bqStep inst st e a =
      ⟨st.bought ∪ a,
        Function.update st.clean (degBucket (inst.coveringSets e).card)
          (insert (finsetOrd (inst.coveringSets e)
            ⟨head % (inst.coveringSets e).card, Nat.mod_lt _ (by omega)⟩).val
            (st.clean (degBucket (inst.coveringSets e).card))),
        Function.update st.queues (degBucket (inst.coveringSets e).card) rest⟩ := by
  unfold bqStep; simp only [hlarge, ↓reduceDIte, hncov, ↓reduceIte, hq]

/-- Specification of `bqStep` on an empty queue when `e` is already covered by `st.bought`. -/
theorem bqStep_nil_covered (inst : SetCoverInstance U I) (st : BQState I) (e : U) (a : Finset I)
    (hlarge : 4000 < (inst.coveringSets e).card)
    (hncov : ¬ inst.IsCovered (st.clean (degBucket (inst.coveringSets e).card)) e)
    (hq : st.queues (degBucket (inst.coveringSets e).card) = [])
    (hcovB : inst.IsCovered st.bought e) :
    bqStep inst st e a = ⟨st.bought ∪ a, st.clean, st.queues⟩ := by
  unfold bqStep; simp only [hlarge, ↓reduceDIte, hncov, ↓reduceIte, hq, hcovB]

/-- Specification of `bqStep` on a waiting round with a `501`-set bundle. -/
theorem bqStep_waiting_501 (inst : SetCoverInstance U I) (st : BQState I) (e : U) (a : Finset I)
    (hlarge : 4000 < (inst.coveringSets e).card)
    (hncov : ¬ inst.IsCovered (st.clean (degBucket (inst.coveringSets e).card)) e)
    (hq : st.queues (degBucket (inst.coveringSets e).card) = [])
    (hncovB : ¬ inst.IsCovered st.bought e) (hcard : a.card = 501) :
    bqStep inst st e a =
      ⟨st.bought ∪ a,
        Function.update st.clean (degBucket (inst.coveringSets e).card)
          (insert (decodePivot (inst.coveringSets e) a (by omega))
            (st.clean (degBucket (inst.coveringSets e).card))),
        Function.update st.queues (degBucket (inst.coveringSets e).card)
          (unpackBase (2 ^ bucketWidth (degBucket (inst.coveringSets e).card)) 38
            (decodeHalf (inst.coveringSets e) a))⟩ := by
  unfold bqStep; simp only [hlarge, ↓reduceDIte, hncov, ↓reduceIte, hq, hncovB, hcard]

/-- Specification of `bqStep` on a waiting round with `a.card ≠ 501`. -/
theorem bqStep_waiting_ne501 (inst : SetCoverInstance U I) (st : BQState I) (e : U) (a : Finset I)
    (hlarge : 4000 < (inst.coveringSets e).card)
    (hncov : ¬ inst.IsCovered (st.clean (degBucket (inst.coveringSets e).card)) e)
    (hq : st.queues (degBucket (inst.coveringSets e).card) = [])
    (hncovB : ¬ inst.IsCovered st.bought e) (hcard : a.card ≠ 501) :
    bqStep inst st e a = ⟨st.bought ∪ a, st.clean, st.queues⟩ := by
  unfold bqStep; simp only [hlarge, ↓reduceDIte, hncov, ↓reduceIte, hq, hncovB, hcard]

/-- Fold `bqStep` along `(pastReqs, pastAns)`. -/
noncomputable def bqFold (inst : SetCoverInstance U I) :
    List U → List (Finset I) → BQState I → BQState I
  | [], _, st => st
  | _, [], st => st
  | e :: rs, a :: as, st => bqFold inst rs as (bqStep inst st e a)

/-- Folding an empty request list leaves the state unchanged. -/
theorem bqFold_nil (inst : SetCoverInstance U I) (as : List (Finset I)) (st : BQState I) :
    bqFold inst [] as st = st := by
  rfl

/-- Appending one request-answer pair applies one `bqStep`. -/
theorem bqFold_append_singleton (inst : SetCoverInstance U I) :
    ∀ (rs : List U) (as : List (Finset I)) (st : BQState I),
      as.length = rs.length →
      ∀ e a, bqFold inst (rs ++ [e]) (as ++ [a]) st = bqStep inst (bqFold inst rs as st) e a
  | [], [], st, _, e, a => rfl
  | r :: rs, a' :: as, st, hlen, e, a => by
    simp only [List.cons_append, bqFold]
    exact bqFold_append_singleton inst rs as (bqStep inst st r a') (by simpa using hlen) e a

/-- On matching-length histories, `(bqFold inst rs as st).bought = st.bought ∪ boughtCover as`. -/
theorem bqFold_bought_eq (inst : SetCoverInstance U I) :
    ∀ (rs : List U) (as : List (Finset I)) (st : BQState I),
      as.length = rs.length →
      (bqFold inst rs as st).bought = st.bought ∪ boughtCover as
  | [], [], st, _ => by simp [bqFold, boughtCover]
  | r :: rs, a :: as, st, hlen => by
    have hbc : boughtCover (a :: as) = a ∪ boughtCover as := rfl
    simp only [bqFold, hbc]
    rw [bqFold_bought_eq inst rs as (bqStep inst st r a) (by simpa using hlen)]
    have hb : (bqStep inst st r a).bought = st.bought ∪ a := by
      by_cases h1 : 4000 < (inst.coveringSets r).card
      · by_cases h2 : inst.IsCovered (st.clean (degBucket (inst.coveringSets r).card)) r
        · rw [bqStep_covered_clean inst st r a h1 h2]
        · cases hq : st.queues (degBucket (inst.coveringSets r).card) with
          | cons hd tl => rw [bqStep_pop inst st r a h1 h2 hq]
          | nil =>
            by_cases h3 : inst.IsCovered st.bought r
            · rw [bqStep_nil_covered inst st r a h1 h2 hq h3]
            · by_cases h4 : a.card = 501
              · rw [bqStep_waiting_501 inst st r a h1 h2 hq h3 h4]
              · rw [bqStep_waiting_ne501 inst st r a h1 h2 hq h3 h4]
      · rw [bqStep_small inst st r a h1]
    rw [hb, Finset.union_assoc]

/-- Every bucket queue maintains length `≤ 38` along any `bqFold` starting from `≤ 38`. -/
theorem bqFold_queue_length_le (inst : SetCoverInstance U I) :
    ∀ (rs : List U) (as : List (Finset I)) (st : BQState I),
      (∀ b, (st.queues b).length ≤ 38) →
      ∀ b, ((bqFold inst rs as st).queues b).length ≤ 38 := by
  intro rs
  induction rs with
  | nil => intro as st h b; simpa [bqFold] using h b
  | cons r rs ih =>
    intro as st h b
    cases as with
    | nil => simpa [bqFold] using h b
    | cons a as =>
      refine ih as (bqStep inst st r a) (fun b' => ?_) b
      by_cases h1 : 4000 < (inst.coveringSets r).card
      · by_cases h2 : inst.IsCovered (st.clean (degBucket (inst.coveringSets r).card)) r
        · rw [bqStep_covered_clean inst st r a h1 h2]; exact h b'
        · cases hq : st.queues (degBucket (inst.coveringSets r).card) with
          | cons hd tl =>
            rw [bqStep_pop inst st r a h1 h2 hq]; dsimp only
            by_cases heq : b' = degBucket (inst.coveringSets r).card
            · subst heq; have hle := h (degBucket (inst.coveringSets r).card); rw [hq] at hle
              simp only [Function.update_self]; simp at hle; omega
            · simp [Function.update, heq, h b']
          | nil =>
            by_cases h3 : inst.IsCovered st.bought r
            · rw [bqStep_nil_covered inst st r a h1 h2 hq h3]; exact h b'
            · by_cases h4 : a.card = 501
              · rw [bqStep_waiting_501 inst st r a h1 h2 hq h3 h4]; dsimp only
                by_cases heq : b' = degBucket (inst.coveringSets r).card
                · subst heq; simp [length_unpackBase]
                · simp [Function.update, heq, h b']
              · rw [bqStep_waiting_ne501 inst st r a h1 h2 hq h3 h4]; exact h b'
      · rw [bqStep_small inst st r a h1]; exact h b'

/-- Payload bit length needed to address every `(idx_i, code)` pair on `inst`. -/
def payLen [Fintype U] (inst : SetCoverInstance U I) : ℕ :=
  Nat.clog 2 ((Fintype.card I + 1) * (Nat.choose (inst.maxDeg / 2) 500 + 1) + 1)

omit [DecidableEq I] in
/-- Any `(idx, code)` pair on a covering set `F` with `|F| ≤ inst.maxDeg` fits in `2 ^ payLen`. -/
theorem lt_two_pow_payLen [Fintype U] (inst : SetCoverInstance U I) {F : Finset I}
    (hFmax : F.card ≤ inst.maxDeg) (idx : Fin F.card)
    (code : Fin (Nat.choose (F.card / 2) 500)) :
    idx.val + F.card * code.val < 2 ^ payLen inst := by
  have h1 : F.card ≤ Fintype.card I := Finset.card_le_univ F
  have h2 : Nat.choose (F.card / 2) 500 ≤ Nat.choose (inst.maxDeg / 2) 500 :=
    Nat.choose_le_choose 500 (Nat.div_le_div_right hFmax)
  have hprod : idx.val + F.card * code.val <
      (Fintype.card I + 1) * (Nat.choose (inst.maxDeg / 2) 500 + 1) := by
    have hlt1 : idx.val < F.card := idx.isLt
    have hlt2 : code.val < Nat.choose (F.card / 2) 500 := code.isLt
    have hbound : idx.val + F.card * code.val < F.card * Nat.choose (F.card / 2) 500 := by
      have : F.card * (code.val + 1) ≤ F.card * Nat.choose (F.card / 2) 500 :=
        Nat.mul_le_mul_left F.card hlt2
      linarith
    have hmon : F.card * Nat.choose (F.card / 2) 500 ≤
        (Fintype.card I + 1) * (Nat.choose (inst.maxDeg / 2) 500 + 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    exact lt_of_lt_of_le hbound hmon
  have hpow : (Fintype.card I + 1) * (Nat.choose (inst.maxDeg / 2) 500 + 1) + 1 ≤
      2 ^ payLen inst := Nat.le_pow_clog Nat.one_lt_two _
  omega

/-- Split a `(24 + p)`-bit buffer into its `24`-bit magic header and `p`-bit payload. -/
def splitBuf (p : ℕ) : (Fin (24 + p) → Bool) ≃ (Fin 24 → Bool) × (Fin p → Bool) where
  toFun buf := (fun t => buf ⟨t.val, by omega⟩, fun t => buf ⟨24 + t.val, by omega⟩)
  invFun pr t := if h : t.val < 24 then pr.1 ⟨t.val, h⟩ else pr.2 ⟨t.val - 24, by omega⟩
  left_inv buf := by
    funext t
    by_cases h : t.val < 24
    · simp [h]
    · simp only [h, ↓reduceDIte]
      congr 1; ext; dsimp only; omega
  right_inv pr := by
    refine Prod.ext (funext fun t => ?_) (funext fun t => ?_)
    · simp [t.isLt]
    · have h : ¬ 24 + t.val < 24 := by omega
      simp only [h, ↓reduceDIte]
      exact congrArg pr.2 (Fin.ext (by dsimp only; omega))

/-- Canonical bijection between `p`-bit payloads and `Fin (2 ^ p)`. -/
noncomputable def tailEquiv (p : ℕ) : (Fin p → Bool) ≃ Fin (2 ^ p) :=
  Fintype.equivFinOfCardEq (by simp)

/-- Per-round deterministic transition function for `bucketQueueAlg inst`. -/
noncomputable def bqStepBuf [Fintype U] (inst : SetCoverInstance U I)
    (pastReqs : List U) (e : U) (pastAns : List (Finset I))
    (buf : Fin (24 + payLen inst) → Bool) : Finset I :=
  let st := bqFold inst pastReqs pastAns (BQState.init I)
  let F := inst.coveringSets e
  if inst.IsCovered (boughtCover pastAns) e then
    ∅
  else if hlarge : 4000 < F.card then
    let b := degBucket F.card
    if hcovC : inst.IsCovered (st.clean b) e then
      {hcovC.choose}
    else
      match st.queues b with
      | head :: _ =>
          {(finsetOrd F ⟨head % F.card, Nat.mod_lt _ (by omega)⟩).val}
      | [] =>
          let pr := splitBuf (payLen inst) buf
          if pr.1 = fun _ => true then
            let v := (tailEquiv (payLen inst) pr.2).val
            let idx : Fin F.card := ⟨v % F.card, Nat.mod_lt _ (by omega)⟩
            let code : Fin (Nat.choose (F.card / 2) 500) :=
              ⟨(v / F.card) % Nat.choose (F.card / 2) 500,
                Nat.mod_lt _ (Nat.choose_pos (by omega))⟩
            encodeHalf F (finsetOrd F idx).val code
          else
            {(finsetOrd F ⟨0, by omega⟩).val}
  else
    F

/-- **13-bucket Two-Halves bit-buffer algorithm `bucketQueueAlg inst`** (`BitBufferRIAAlg`):
- 100% lazy: outputs `∅` on covered elements, and a nonempty subset of `inst.coveringSets e` on
  uncovered elements.
- Small degree (`|F(e)| ≤ 4000`): deterministically buys all of `F(e)`.
- Large degree (`|F(e)| > 4000`, bucket `b := degBucket |F(e)|`):
  - If covered by `st.clean b`, buys a single set `i ∈ st.clean b ∩ F(e)`.
  - Else if `st.queues b = head :: _`, buys `{ord F (head % |F|)}`.
  - Else (waiting round): if all 24 magic header bits are `true`, decodes `(idx_i, code)` from the
    payload bits and buys `encodeHalf F (ord F idx_i) code` (size `501`); otherwise buys
    `{ord F 0}` (size `1`). -/
@[expose]
noncomputable def bucketQueueAlg [Fintype U] (inst : SetCoverInstance U I) :
    BitBufferRIAAlg U (Finset I) where
  bufLen := 24 + payLen inst
  step := bqStepBuf inst

/-- Deterministic forward batch planner for bucket `b` given optimal cover `A*`, clean cover `C_b`,
remaining requests `remReqs`, and remaining slots `k`. -/
noncomputable def planBucketBatch (inst : SetCoverInstance U I) (Astar : Finset I)
    (b : Fin 13) : Finset I → List U → ℕ → List ℕ
  | _, _, 0 => []
  | _, [], k + 1 => List.replicate (k + 1) 0
  | C_b, e :: rest, k + 1 =>
      let F := inst.coveringSets e
      if 4000 < F.card ∧ degBucket F.card = b ∧ ¬ inst.IsCovered C_b e then
        if hcov : inst.IsCovered Astar e then
          let i := hcov.choose
          have hiF : i ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hcov.choose_spec.2⟩
          let pos := ((finsetOrd F).symm ⟨i, hiF⟩).val
          pos :: planBucketBatch inst Astar b (insert i C_b) rest k
        else
          0 :: planBucketBatch inst Astar b C_b rest k
      else
        planBucketBatch inst Astar b C_b rest (k + 1)

/-- `planBucketBatch` with `0` slots always returns `[]`. -/
theorem planBucketBatch_zero (inst : SetCoverInstance U I) (Astar : Finset I) (b : Fin 13)
    (C_b : Finset I) (remReqs : List U) :
    planBucketBatch inst Astar b C_b remReqs 0 = [] := by
  cases remReqs <;> rfl

/-- `planBucketBatch` skips any element not belonging to bucket `b` as an uncovered large
element. -/
theorem planBucketBatch_skip (inst : SetCoverInstance U I) (Astar : Finset I) (b : Fin 13)
    (C_b : Finset I) (e : U) (futReqs : List U)
    (hskip : ¬ (4000 < (inst.coveringSets e).card ∧
      degBucket (inst.coveringSets e).card = b ∧ ¬ inst.IsCovered C_b e)) :
    ∀ k, planBucketBatch inst Astar b C_b (e :: futReqs) k =
      planBucketBatch inst Astar b C_b futReqs k
  | 0 => by cases futReqs <;> rfl
  | k + 1 => by
    conv_lhs => unfold planBucketBatch
    simp only [hskip, ↓reduceIte]

/-- `planBucketBatch` emits the canonical local index of `hcov.choose` on an uncovered large
bucket-`b` element covered by `Astar`. -/
theorem planBucketBatch_hit (inst : SetCoverInstance U I) (Astar : Finset I) (b : Fin 13)
    (C_b : Finset I) (e : U) (futReqs : List U) (k : ℕ)
    (hlarge : 4000 < (inst.coveringSets e).card ∧
      degBucket (inst.coveringSets e).card = b ∧ ¬ inst.IsCovered C_b e)
    (hcov : inst.IsCovered Astar e) :
    planBucketBatch inst Astar b C_b (e :: futReqs) (k + 1) =
      ((finsetOrd (inst.coveringSets e)).symm
        ⟨hcov.choose, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcov.choose_spec.2⟩⟩).val ::
      planBucketBatch inst Astar b (insert hcov.choose C_b) futReqs k := by
  rw [planBucketBatch]
  simp only [hlarge, and_self, not_false_eq_true, ↓reduceIte, hcov, ↓reduceDIte]

/-- `planBucketBatch` always outputs a list of exact length `k`. -/
theorem length_planBucketBatch (inst : SetCoverInstance U I) (Astar : Finset I) (b : Fin 13) :
    ∀ (remReqs : List U) (C_b : Finset I) (k : ℕ),
      (planBucketBatch inst Astar b C_b remReqs k).length = k := by
  intro remReqs
  induction remReqs with
  | nil =>
    intro C_b k
    cases k with
    | zero => rfl
    | succ k => simp [planBucketBatch]
  | cons e rest ih =>
    intro C_b k
    cases k with
    | zero => rfl
    | succ k =>
      by_cases h1 : 4000 < (inst.coveringSets e).card ∧
          degBucket (inst.coveringSets e).card = b ∧ ¬ inst.IsCovered C_b e
      · by_cases h2 : inst.IsCovered Astar e
        · rw [planBucketBatch_hit inst Astar b C_b e rest k h1 h2]; simp [ih]
        · have hstep : planBucketBatch inst Astar b C_b (e :: rest) (k + 1) =
              0 :: planBucketBatch inst Astar b C_b rest k := by
            rw [planBucketBatch]
            simp only [h1, and_self, not_false_eq_true, ↓reduceIte, h2, ↓reduceDIte]
          rw [hstep]; simp [ih]
      · rw [planBucketBatch_skip inst Astar b C_b e rest h1]; exact ih C_b (k + 1)

/-- Every index planned by `planBucketBatch` is `< 2 ^ bucketWidth b`. -/
theorem mem_planBucketBatch_lt [Fintype U] (inst : SetCoverInstance U I)
    (hmax : inst.maxDeg ≤ 2 ^ 60000) (Astar : Finset I) (b : Fin 13) :
    ∀ (remReqs : List U) (C_b : Finset I) (k : ℕ) (x : ℕ),
      x ∈ planBucketBatch inst Astar b C_b remReqs k → x < 2 ^ bucketWidth b := by
  intro remReqs
  induction remReqs with
  | nil =>
    intro C_b k x hx
    cases k with
    | zero => simp [planBucketBatch] at hx
    | succ k =>
      simp only [planBucketBatch, List.mem_replicate] at hx
      rw [hx.2]; exact Nat.pow_pos (by omega)
  | cons e rest ih =>
    intro C_b k x hx
    cases k with
    | zero => simp [planBucketBatch] at hx
    | succ k =>
      by_cases h1 : 4000 < (inst.coveringSets e).card ∧
          degBucket (inst.coveringSets e).card = b ∧ ¬ inst.IsCovered C_b e
      · by_cases h2 : inst.IsCovered Astar e
        · rw [planBucketBatch_hit inst Astar b C_b e rest k h1 h2] at hx
          rcases List.mem_cons.mp hx with rfl | htl
          · have hFmax : (inst.coveringSets e).card ≤ 2 ^ 60000 :=
              (inst.card_coveringSets_le_maxDeg e).trans hmax
            obtain ⟨_, _, hcard_le, _, hlt_w, _⟩ := degBucket_bounds h1.1 hFmax
            have hiF : h2.choose ∈ inst.coveringSets e :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2.choose_spec.2⟩
            have hpos_lt : ((finsetOrd (inst.coveringSets e)).symm ⟨h2.choose, hiF⟩).val <
                (inst.coveringSets e).card :=
              ((finsetOrd (inst.coveringSets e)).symm ⟨h2.choose, hiF⟩).isLt
            rw [← h1.2.1]
            have hpow : 2 ^ Nat.clog 2 (inst.coveringSets e).card ≤
                2 ^ bucketWidth (degBucket (inst.coveringSets e).card) :=
              Nat.pow_le_pow_right (by omega) (le_of_lt hlt_w)
            exact lt_of_lt_of_le (lt_of_lt_of_le hpos_lt hcard_le) hpow
          · exact ih _ k x htl
        · have hstep : planBucketBatch inst Astar b C_b (e :: rest) (k + 1) =
              0 :: planBucketBatch inst Astar b C_b rest k := by
            rw [planBucketBatch]
            simp only [h1, and_self, not_false_eq_true, ↓reduceIte, h2, ↓reduceDIte]
          rw [hstep] at hx
          rcases List.mem_cons.mp hx with rfl | htl
          · exact Nat.pow_pos (by omega)
          · exact ih C_b k x htl
      · rw [planBucketBatch_skip inst Astar b C_b e rest h1] at hx
        exact ih C_b (k + 1) x hx

/-- **Omniscient oracle `bucketQueueOracle inst`** for `bucketQueueAlg inst`: on any large waiting
round `(pastReqs, e, futReqs, pastAns)`, computes an optimal offline cover `A* = optCover σ`,
picks `i* ∈ A* ∩ F(e)`, simulates `planBucketBatch` for the next `38` uncovered bucket-`b` rounds,
packs the 38 local indices via base-`2^(bucketWidth b)` into `code < choose (|F|/2) 500`, and sets
the 24-bit magic header to `true` with payload encoding `(i*, code)`. -/
noncomputable def bucketQueueOracle [Fintype U] (inst : SetCoverInstance U I) :
    BitBufferOracle U (Finset I) (bucketQueueAlg inst).bufLen where
  advice pastReqs e futReqs pastAns :=
    let σ := pastReqs ++ e :: futReqs
    let Astar := inst.optCover σ
    let st := bqFold inst pastReqs pastAns (BQState.init I)
    let F := inst.coveringSets e
    if hlarge : 4000 < F.card then
      if hcov : inst.IsCovered Astar e then
        let i := hcov.choose
        have hiF : i ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hcov.choose_spec.2⟩
        let idx : Fin F.card := (finsetOrd F).symm ⟨i, hiF⟩
        let b := degBucket F.card
        let batch := planBucketBatch inst Astar b (insert i (st.clean b)) futReqs 38
        let codeVal := packBase (2 ^ bucketWidth b) batch
        let payVal := idx.val + F.card * codeVal
        let payFin : Fin (2 ^ payLen inst) :=
          if hlt : payVal < 2 ^ payLen inst then ⟨payVal, hlt⟩ else ⟨0, Nat.pow_pos (by omega)⟩
        (splitBuf (payLen inst)).symm (fun _ => true, (tailEquiv (payLen inst)).symm payFin)
      else
        fun _ => false
    else
      fun _ => false

/-! ### Clean branch-specification lemmas for `bucketQueueAlg.step` & `bucketQueueOracle` -/

/-- On a covered element `e`, `bucketQueueAlg.step` outputs `∅`. -/
theorem bucketQueueAlg_step_covered [Fintype U] (inst : SetCoverInstance U I)
    (pastReqs : List U) (e : U) (pastAns : List (Finset I))
    (buf : Fin (bucketQueueAlg inst).bufLen → Bool)
    (hcov : inst.IsCovered (boughtCover pastAns) e) :
    (bucketQueueAlg inst).step pastReqs e pastAns buf = ∅ := by
  dsimp only [bucketQueueAlg, bqStepBuf]; simp only [hcov, ↓reduceIte]

/-- On an uncovered small-degree element `e`, `bucketQueueAlg.step` buys `inst.coveringSets e`. -/
theorem bucketQueueAlg_step_small [Fintype U] (inst : SetCoverInstance U I)
    (pastReqs : List U) (e : U) (pastAns : List (Finset I))
    (buf : Fin (bucketQueueAlg inst).bufLen → Bool)
    (hncov : ¬ inst.IsCovered (boughtCover pastAns) e)
    (hsmall : ¬ 4000 < (inst.coveringSets e).card) :
    (bucketQueueAlg inst).step pastReqs e pastAns buf = inst.coveringSets e := by
  dsimp only [bucketQueueAlg, bqStepBuf]; simp only [hncov, ↓reduceIte, hsmall, ↓reduceDIte]

/-- On an uncovered large element already covered by `st.clean b`, `bucketQueueAlg.step` buys the
singleton `{hcovC.choose}`. -/
theorem bucketQueueAlg_step_covered_clean [Fintype U] (inst : SetCoverInstance U I)
    (pastReqs : List U) (e : U) (pastAns : List (Finset I))
    (buf : Fin (bucketQueueAlg inst).bufLen → Bool)
    (hncov : ¬ inst.IsCovered (boughtCover pastAns) e)
    (hlarge : 4000 < (inst.coveringSets e).card)
    (hcovC : inst.IsCovered ((bqFold inst pastReqs pastAns (BQState.init I)).clean
      (degBucket (inst.coveringSets e).card)) e) :
    (bucketQueueAlg inst).step pastReqs e pastAns buf = {hcovC.choose} := by
  dsimp only [bucketQueueAlg, bqStepBuf]; simp only [hncov, ↓reduceIte, hlarge, hcovC, ↓reduceDIte]

/-- On an uncovered large element with nonempty queue `head :: rest`, `bucketQueueAlg.step` buys the
singleton `{ord F (head % |F|)}`. -/
theorem bucketQueueAlg_step_pop [Fintype U] (inst : SetCoverInstance U I)
    (pastReqs : List U) (e : U) (pastAns : List (Finset I))
    (buf : Fin (bucketQueueAlg inst).bufLen → Bool)
    (hncov : ¬ inst.IsCovered (boughtCover pastAns) e)
    (hlarge : 4000 < (inst.coveringSets e).card)
    (hncovC : ¬ inst.IsCovered ((bqFold inst pastReqs pastAns (BQState.init I)).clean
      (degBucket (inst.coveringSets e).card)) e)
    {head : ℕ} {rest : List ℕ}
    (hq : (bqFold inst pastReqs pastAns (BQState.init I)).queues
      (degBucket (inst.coveringSets e).card) = head :: rest) :
    (bucketQueueAlg inst).step pastReqs e pastAns buf =
      {(finsetOrd (inst.coveringSets e)
        ⟨head % (inst.coveringSets e).card, Nat.mod_lt _ (by omega)⟩).val} := by
  dsimp only [bucketQueueAlg, bqStepBuf]
  simp only [hncov, ↓reduceIte, hlarge, hncovC, ↓reduceDIte, hq]

/-- On a waiting round with a magic header (`(splitBuf _ buf).1 = fun _ => true`),
`bucketQueueAlg.step` buys `encodeHalf F (ord F idx) code`. -/
theorem bucketQueueAlg_step_waiting_magic [Fintype U] (inst : SetCoverInstance U I)
    (pastReqs : List U) (e : U) (pastAns : List (Finset I))
    (buf : Fin (24 + payLen inst) → Bool)
    (hncov : ¬ inst.IsCovered (boughtCover pastAns) e)
    (hlarge : 4000 < (inst.coveringSets e).card)
    (hncovC : ¬ inst.IsCovered ((bqFold inst pastReqs pastAns (BQState.init I)).clean
      (degBucket (inst.coveringSets e).card)) e)
    (hq : (bqFold inst pastReqs pastAns (BQState.init I)).queues
      (degBucket (inst.coveringSets e).card) = [])
    (hmag : (splitBuf (payLen inst) buf).1 = fun _ => true) :
    let F := inst.coveringSets e
    let v := (tailEquiv (payLen inst) (splitBuf (payLen inst) buf).2).val
    let idx : Fin F.card := ⟨v % F.card, Nat.mod_lt _ (by dsimp only [F]; omega)⟩
    let code : Fin (Nat.choose (F.card / 2) 500) :=
      ⟨(v / F.card) % Nat.choose (F.card / 2) 500,
        Nat.mod_lt _ (Nat.choose_pos (by dsimp only [F]; omega))⟩
    (bucketQueueAlg inst).step pastReqs e pastAns buf = encodeHalf F (finsetOrd F idx).val code :=
  by
  dsimp only [bucketQueueAlg, bqStepBuf]
  simp only [hncov, ↓reduceIte, hlarge, hncovC, ↓reduceDIte, hq, hmag]

/-- On a waiting round with a non-magic header, `bucketQueueAlg.step` buys `{ord F 0}`. -/
theorem bucketQueueAlg_step_waiting_nonmagic [Fintype U] (inst : SetCoverInstance U I)
    (pastReqs : List U) (e : U) (pastAns : List (Finset I))
    (buf : Fin (24 + payLen inst) → Bool)
    (hncov : ¬ inst.IsCovered (boughtCover pastAns) e)
    (hlarge : 4000 < (inst.coveringSets e).card)
    (hncovC : ¬ inst.IsCovered ((bqFold inst pastReqs pastAns (BQState.init I)).clean
      (degBucket (inst.coveringSets e).card)) e)
    (hq : (bqFold inst pastReqs pastAns (BQState.init I)).queues
      (degBucket (inst.coveringSets e).card) = [])
    (hnmag : (splitBuf (payLen inst) buf).1 ≠ fun _ => true) :
    (bucketQueueAlg inst).step pastReqs e pastAns buf =
      {(finsetOrd (inst.coveringSets e) ⟨0, by omega⟩).val} := by
  dsimp only [bucketQueueAlg, bqStepBuf]
  simp only [hncov, ↓reduceIte, hlarge, hncovC, ↓reduceDIte, hq, hnmag]

/-- Exact waiting-round output of `bucketQueueAlg.step` on `bucketQueueOracle.advice`. -/
theorem bucketQueueAlg_step_oracle_waiting [Fintype U] (inst : SetCoverInstance U I)
    (hmax : inst.maxDeg ≤ 2 ^ 60000) (pastReqs : List U) (e : U) (futReqs : List U)
    (pastAns : List (Finset I))
    (hncov : ¬ inst.IsCovered (boughtCover pastAns) e)
    (hlarge : 4000 < (inst.coveringSets e).card)
    (hncovC : ¬ inst.IsCovered ((bqFold inst pastReqs pastAns (BQState.init I)).clean
      (degBucket (inst.coveringSets e).card)) e)
    (hq : (bqFold inst pastReqs pastAns (BQState.init I)).queues
      (degBucket (inst.coveringSets e).card) = []) :
    let σ := pastReqs ++ e :: futReqs
    let Astar := inst.optCover σ
    let F := inst.coveringSets e
    let b := degBucket F.card
    let st := bqFold inst pastReqs pastAns (BQState.init I)
    have hcovA : inst.IsCovered Astar e :=
      (inst.optCover_spec σ).1 e (List.mem_append_right pastReqs List.mem_cons_self)
    let i := hcovA.choose
    let batch := planBucketBatch inst Astar b (insert i (st.clean b)) futReqs 38
    ∃ (hcode_lt : packBase (2 ^ bucketWidth b) batch < Nat.choose (F.card / 2) 500),
      (bucketQueueAlg inst).step pastReqs e pastAns
        ((bucketQueueOracle inst).advice pastReqs e futReqs pastAns) =
        encodeHalf F i ⟨packBase (2 ^ bucketWidth b) batch, hcode_lt⟩ := by
  intro σ Astar F b st hcovA i batch
  have hiF : i ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hcovA.choose_spec.2⟩
  set idx : Fin F.card := (finsetOrd F).symm ⟨i, hiF⟩
  set codeVal := packBase (2 ^ bucketWidth b) batch
  have hFmax : F.card ≤ inst.maxDeg := inst.card_coveringSets_le_maxDeg e
  have hbatch_len : batch.length = 38 :=
    length_planBucketBatch inst Astar b futReqs (insert i (st.clean b)) 38
  have hcode_lt : codeVal < Nat.choose (F.card / 2) 500 := by
    have h1 : codeVal < (2 ^ bucketWidth b) ^ 38 := by
      have := packBase_lt (R := 2 ^ bucketWidth b) (Nat.pow_pos (by omega)) batch
      rwa [hbatch_len] at this
    exact lt_of_lt_of_le h1 (twoHalves_capacity hlarge (hFmax.trans hmax))
  refine ⟨hcode_lt, ?_⟩
  have hpay_lt : idx.val + F.card * codeVal < 2 ^ payLen inst :=
    lt_two_pow_payLen inst hFmax idx ⟨codeVal, hcode_lt⟩
  have hadv : (bucketQueueOracle inst).advice pastReqs e futReqs pastAns =
      (splitBuf (payLen inst)).symm
        (fun _ => true, (tailEquiv (payLen inst)).symm ⟨idx.val + F.card * codeVal, hpay_lt⟩) := by
    dsimp only [bucketQueueOracle]
    simp only [F, hlarge, hcovA, ↓reduceDIte, hpay_lt, σ, Astar, st, i, idx, b, batch, codeVal]
    rfl
  rw [hadv]
  have hmag : (splitBuf (payLen inst) ((splitBuf (payLen inst)).symm
      (fun _ => true, (tailEquiv (payLen inst)).symm ⟨idx.val + F.card * codeVal, hpay_lt⟩))).1 =
      fun _ => true := by
    rw [Equiv.apply_symm_apply]
  rw [bucketQueueAlg_step_waiting_magic inst pastReqs e pastAns _ hncov hlarge hncovC hq hmag]
  simp only [Equiv.apply_symm_apply]
  have hmod : (idx.val + F.card * codeVal) % F.card = idx.val := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt idx.isLt]
  have hdiv : (idx.val + F.card * codeVal) / F.card = codeVal := by
    rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt idx.isLt, zero_add]
  have hidx_eq : finsetOrd F ⟨(idx.val + F.card * codeVal) % F.card, by omega⟩ = ⟨i, hiF⟩ := by
    have : (⟨(idx.val + F.card * codeVal) % F.card, by omega⟩ : Fin F.card) = idx := Fin.ext hmod
    rw [this]; exact (finsetOrd F).apply_symm_apply ⟨i, hiF⟩
  have hcode_eq : (⟨((idx.val + F.card * codeVal) / F.card) % Nat.choose (F.card / 2) 500,
      Nat.mod_lt _ (Nat.choose_pos (by dsimp only [F]; omega))⟩ :
      Fin (Nat.choose (F.card / 2) 500)) = ⟨codeVal, hcode_lt⟩ :=
    Fin.ext (by dsimp only; rw [hdiv, Nat.mod_eq_of_lt hcode_lt])
  rw [hidx_eq, hcode_eq]

/-- Every step of `bucketQueueAlg inst` is lazy (returns `∅` on covered `e`, and a nonempty subset
of `inst.coveringSets e` on uncovered `e`), for EVERY bit buffer `buf`. -/
theorem bucketQueueAlg_step_spec [Fintype U] (inst : SetCoverInstance U I)
    (pastReqs : List U) (e : U) (pastAns : List (Finset I))
    (buf : Fin (bucketQueueAlg inst).bufLen → Bool) :
    (inst.IsCovered (boughtCover pastAns) e →
      (bucketQueueAlg inst).step pastReqs e pastAns buf = ∅) ∧
    (¬ inst.IsCovered (boughtCover pastAns) e →
      (bucketQueueAlg inst).step pastReqs e pastAns buf ⊆ inst.coveringSets e ∧
      ((bucketQueueAlg inst).step pastReqs e pastAns buf).Nonempty) := by
  constructor
  · exact bucketQueueAlg_step_covered inst pastReqs e pastAns buf
  · intro hncov
    by_cases hlarge : 4000 < (inst.coveringSets e).card
    · by_cases hcovC : inst.IsCovered
          ((bqFold inst pastReqs pastAns (BQState.init I)).clean
            (degBucket (inst.coveringSets e).card)) e
      · rw [bucketQueueAlg_step_covered_clean inst pastReqs e pastAns buf hncov hlarge hcovC]
        exact ⟨Finset.singleton_subset_iff.mpr
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcovC.choose_spec.2⟩),
          Finset.singleton_nonempty _⟩
      · cases hq : (bqFold inst pastReqs pastAns (BQState.init I)).queues
            (degBucket (inst.coveringSets e).card) with
        | cons head rest =>
          rw [bucketQueueAlg_step_pop inst pastReqs e pastAns buf hncov hlarge hcovC hq]
          exact ⟨Finset.singleton_subset_iff.mpr (finsetOrd (inst.coveringSets e) _).2,
            Finset.singleton_nonempty _⟩
        | nil =>
          by_cases hmag : (splitBuf (payLen inst) buf).1 = fun _ => true
          · rw [bucketQueueAlg_step_waiting_magic inst pastReqs e pastAns buf hncov hlarge hcovC
              hq hmag]
            exact ⟨(encodeHalf_spec _ (finsetOrd _ _).2 _).1,
              ⟨_, (encodeHalf_spec _ (finsetOrd _ _).2 _).2.1⟩⟩
          · rw [bucketQueueAlg_step_waiting_nonmagic inst pastReqs e pastAns buf hncov hlarge hcovC
              hq hmag]
            exact ⟨Finset.singleton_subset_iff.mpr (finsetOrd (inst.coveringSets e) _).2,
              Finset.singleton_nonempty _⟩
    · rw [bucketQueueAlg_step_small inst pastReqs e pastAns buf hncov hlarge]
      obtain ⟨i, hie⟩ := inst.covers_all e
      exact ⟨Finset.Subset.refl _, ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hie⟩⟩⟩

/-- `bucketQueueAlg inst` paired with `bucketQueueOracle inst` is a lazy set cover RIA algorithm
(`IsLazySetCoverRIA`). -/
theorem isLazySetCoverRIA_bucketQueue [Fintype U] (inst : SetCoverInstance U I) :
    IsLazySetCoverRIA inst (bucketQueueAlg inst).toPMF
      ((bucketQueueOracle inst).toPMF (bucketQueueAlg inst)) := by
  intro pastReqs e futReqs pastAns
  constructor
  · intro hcov
    have hstep0 : (bucketQueueAlg inst).step pastReqs e pastAns = fun _ => ∅ :=
      funext fun buf => (bucketQueueAlg_step_spec inst pastReqs e pastAns buf).1 hcov
    rw [BitBufferRIAAlg.toPMF_randStep, BitBufferOracle.toPMF_oracleStep, hstep0]
    refine ⟨?_, rfl⟩
    ext S
    by_cases hS : S = ∅
    · subst hS
      rw [PMF.map_apply, PMF.pure_apply]
      simp only [↓reduceIte, PMF.tsum_coe]
    · simp [PMF.map_apply, PMF.pure_apply, hS]
  · intro hncov
    constructor
    · intro S hS
      rw [BitBufferRIAAlg.mem_support_toPMF_randStep] at hS
      rcases hS with ⟨buf, rfl⟩
      exact ((bucketQueueAlg_step_spec inst pastReqs e pastAns buf).2 hncov).1
    · intro S hS
      rw [BitBufferOracle.toPMF_oracleStep, PMF.support_pure, Set.mem_singleton_iff] at hS
      subst hS
      exact ((bucketQueueAlg_step_spec inst pastReqs e pastAns _).2 hncov).1

/-- Every trajectory in the support of `bucketQueueAlg` + `bucketQueueOracle` produces a feasible
set cover for the entire sequence. -/
theorem bucketQueue_runFrom_feasible [Fintype U] (inst : SetCoverInstance U I)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    ∀ (remReqs pastReqs : List U) (pastAns : List (Finset I)),
      inst.IsFeasibleCover pastReqs (boughtCover pastAns) →
      ∀ ans ∈ (runFrom (bucketQueueAlg inst).toPMF
          ((bucketQueueOracle inst).toPMF (bucketQueueAlg inst)) α hα0 hα1
          pastReqs remReqs pastAns).support,
        inst.IsFeasibleCover (pastReqs ++ remReqs) (boughtCover ans) := by
  intro remReqs
  induction remReqs with
  | nil =>
    intro pastReqs pastAns hfeas ans hans
    simp only [runFrom_nil, PMF.support_pure, Set.mem_singleton_iff] at hans
    subst hans; simpa using hfeas
  | cons e rest ih =>
    intro pastReqs pastAns hfeas ans hans
    rw [runFrom_cons, PMF.mem_support_bind_iff] at hans
    rcases hans with ⟨A_step, hA_sup, hans_rest⟩
    have hbuf : ∃ buf, (bucketQueueAlg inst).step pastReqs e pastAns buf = A_step := by
      rcases mem_support_mixPMF_subset hA_sup with hO | hR
      · rw [BitBufferOracle.toPMF_oracleStep, PMF.support_pure, Set.mem_singleton_iff] at hO
        exact ⟨_, hO.symm⟩
      · exact (BitBufferRIAAlg.mem_support_toPMF_randStep _ _ _ _ _).mp hR
    rcases hbuf with ⟨buf, hA_eq⟩
    have hfeas' : inst.IsFeasibleCover (pastReqs ++ [e]) (boughtCover (pastAns ++ [A_step])) := by
      intro u hu
      rw [boughtCover_append]
      rcases List.mem_append.mp hu with hup | hue
      · obtain ⟨i, hiB, hiu⟩ := hfeas u hup
        exact ⟨i, Finset.mem_union_left _ hiB, hiu⟩
      · rw [List.mem_singleton] at hue; subst u
        by_cases hcov : inst.IsCovered (boughtCover pastAns) e
        · obtain ⟨i, hiB, hie⟩ := hcov
          exact ⟨i, Finset.mem_union_left _ hiB, hie⟩
        · have hspec := (bucketQueueAlg_step_spec inst pastReqs e pastAns buf).2 hcov
          rw [hA_eq] at hspec
          obtain ⟨i, hiA⟩ := hspec.2
          have hiF := hspec.1 hiA
          refine ⟨i, Finset.mem_union_right _ ?_, (Finset.mem_filter.mp hiF).2⟩
          rw [boughtCover_singleton]
          exact hiA
    have hrec := ih (pastReqs ++ [e]) (pastAns ++ [A_step]) hfeas' ans hans_rest
    simpa [List.append_assoc] using hrec

end BucketQueueDefs

end SetCoverRefutationDefs

end Papers.arxiv_2302_05366
