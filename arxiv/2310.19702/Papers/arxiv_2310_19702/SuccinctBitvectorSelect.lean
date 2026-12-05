module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philip Bille, Inge Li Gørtz, Tord
   Stordalen, "Rank and Select on Degenerate Strings", arXiv:2310.19702,
   https://arxiv.org/abs/2310.19702. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_19702.SuccinctBitvectorRank
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Log
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Clark Two-Level + Four-Russians `select` Specification

This module formalizes the two-level + Four-Russians Clark (1996) `select` tables (`SelTables`,
`buildSelTables`), exact lookup correctness (`SelTables.select_correct`), and disjoint-interval
capacity bounds for both bit polarities `true` and `false` in the succinct bitvector `𝒱`
(`main.tex:109`).
-/

public section

namespace Papers.arxiv_2310_19702

open Finset

/-! ## Four-Russians Small-Chunk `select` Specification -/

/-- Four-Russians select lookup: the `r`-th set bit in `[0, b)` of `x` (0-indexed), or `0` if
fewer than `r + 1` bits are set. -/
@[expose] def chunkSelectPos (b x r : ℕ) : ℕ :=
  let L := (List.range b).filter (fun u ↦ x.testBit u)
  if h : r < L.length then L[r]'h else 0

/-- `chunkSelectPos b x r < b` whenever `1 ≤ b`. -/
theorem chunkSelectPos_lt {b : ℕ} (hb : 1 ≤ b) (x r : ℕ) : chunkSelectPos b x r < b := by
  unfold chunkSelectPos
  dsimp only
  split_ifs with h
  · have hmem := List.getElem_mem h
    rw [List.mem_filter, List.mem_range] at hmem
    exact hmem.1
  · omega

/-- Every `chunkSelectPos (bvB ℓ)` fits in `bvKPop ℓ` bits. -/
theorem chunkSelectPos_lt_pow {ℓ : ℕ} (x r : ℕ) :
    chunkSelectPos (bvB ℓ) x r < 2 ^ bvKPop ℓ := by
  have h1 := chunkSelectPos_lt (bvParams_bounds ℓ).2.2.1 x r
  have h2 := (bvParams_bounds ℓ).2.2.2.2.2.2.2.2.2.2.2.2.1
  omega

/-- Flat Four-Russians select table entry at index `t = slice * b + r`. -/
@[expose] def bvSelTabEntry (ℓ t : ℕ) : ℕ :=
  chunkSelectPos (bvB ℓ) (t / bvB ℓ) (t % bvB ℓ)

/-- `bvSelTabEntry ℓ t < 2 ^ bvKPop ℓ`. -/
theorem bvSelTabEntry_lt (ℓ t : ℕ) : bvSelTabEntry ℓ t < 2 ^ bvKPop ℓ :=
  chunkSelectPos_lt_pow _ _

/-- Clark two-level auxiliary tables for bitvector `B : Cslib.BitString ℓ` and polarity
`pol : Bool` (`pol = true` for `select1`, `pol = false` for `select0`). -/
structure SelTables {ℓ : ℕ} (B : Cslib.BitString ℓ) (pol : Bool) where
  /-- Level-1 super-span start positions `P₁[j]` (`< 2 ^ L`). -/
  p1 : ℕ → ℕ
  /-- Level-1 sparse flags `IsSp₁[j] ∈ {0, 1}`. -/
  isSp1 : ℕ → ℕ
  /-- Level-1 pointer into Level-2 metadata (`< 2 ^ L`). -/
  ptr1M : ℕ → ℕ
  /-- Level-1 pointer into `sparse1` (if sparse) or `sparse2` (if dense) (`< 2 ^ L`). -/
  ptr1S : ℕ → ℕ
  /-- Level-1 explicit sparse positions (`< 2 ^ L`). -/
  sparse1 : ℕ → ℕ
  /-- Level-2 relative start offsets `p2 - p1` (`< 2 ^ bvKRel ℓ`). -/
  p2Rel : ℕ → ℕ
  /-- Level-2 sparse flags `IsSp₂[mIdx] ∈ {0, 1}`. -/
  isSp2 : ℕ → ℕ
  /-- Level-2 relative pointer inside the enclosing super-span's `sparse2` pool
  (`< 2 ^ bvKPtr2 ℓ`). -/
  ptr2S : ℕ → ℕ
  /-- Level-2 explicit sparse relative offsets (`< 2 ^ bvKRel ℓ`). -/
  sparse2 : ℕ → ℕ
  /-- Value bounds for every array. -/
  p1_lt : ∀ i < bvM1Max ℓ, p1 i < 2 ^ bvL ℓ
  /-- Sparse-flag bit bound. -/
  isSp1_lt : ∀ i < bvM1Max ℓ, isSp1 i < 2 ^ 1
  /-- Level-1 metadata pointer bound. -/
  ptr1M_lt : ∀ i < bvM1Max ℓ, ptr1M i < 2 ^ bvL ℓ
  /-- Level-1 sparse pointer bound. -/
  ptr1S_lt : ∀ i < bvM1Max ℓ, ptr1S i < 2 ^ bvL ℓ
  /-- Level-1 sparse entry bound. -/
  sparse1_lt : ∀ i < bvSp1Max ℓ, sparse1 i < 2 ^ bvL ℓ
  /-- Level-2 relative offset bound. -/
  p2Rel_lt : ∀ i < bvM2Max ℓ, p2Rel i < 2 ^ bvKRel ℓ
  /-- Level-2 sparse-flag bit bound. -/
  isSp2_lt : ∀ i < bvM2Max ℓ, isSp2 i < 2 ^ 1
  /-- Level-2 relative sparse pointer bound. -/
  ptr2S_lt : ∀ i < bvM2Max ℓ, ptr2S i < 2 ^ bvKPtr2 ℓ
  /-- Level-2 sparse entry bound. -/
  sparse2_lt : ∀ i < bvSp2Max ℓ, sparse2 i < 2 ^ bvKRel ℓ
  /-- Exact correctness and in-bounds index guarantee for every valid `1 ≤ q ≤ bitRank B ℓ pol`. -/
  select_correct : ∀ (q : ℕ), 1 ≤ q → q ≤ bitRank B ℓ pol →
    let idx := q - 1
    let j := idx / bvS1 ℓ
    let rem1 := idx % bvS1 ℓ
    j < bvM1Max ℓ ∧
    (if isSp1 j = 1 then
      ptr1S j + rem1 < bvSp1Max ℓ ∧
      sparse1 (ptr1S j + rem1) + 1 = bitSelect B q pol
    else
      let q2 := rem1 / bvS2 ℓ
      let rem2 := rem1 % bvS2 ℓ
      let mIdx := ptr1M j + q2
      mIdx < bvM2Max ℓ ∧
      (if isSp2 mIdx = 1 then
        ptr1S j + ptr2S mIdx + rem2 < bvSp2Max ℓ ∧
        p1 j + sparse2 (ptr1S j + ptr2S mIdx + rem2) + 1 = bitSelect B q pol
      else
        let p2 := p1 j + p2Rel mIdx
        let rawSlice := bitsWindow B p2 (bvB ℓ)
        let slice := if pol then rawSlice else rawSlice ^^^ (2 ^ bvB ℓ - 1)
        p2 ≤ ℓ ∧ rem2 < bvB ℓ ∧
        slice * bvB ℓ + rem2 < bvSelTabLen ℓ ∧
        p2 + bvSelTabEntry ℓ (slice * bvB ℓ + rem2) + 1 = bitSelect B q pol))

/-! ## Private List and Disjoint-Interval Helpers -/

private theorem list_eq_of_perm_lt_sel {l₁ l₂ : List ℕ} (hp : l₁.Perm l₂)
    (h1 : l₁.Pairwise (· < ·)) (h2 : l₂.Pairwise (· < ·)) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil => exact hp.nil_eq
  | cons a t ih =>
    cases l₂ with
    | nil => exact hp.symm.nil_eq.symm
    | cons b u =>
      have h1' := List.pairwise_cons.mp h1
      have h2' := List.pairwise_cons.mp h2
      have hab : a = b := by
        have ha_in : a ∈ b :: u := hp.subset (List.mem_cons_self ..)
        have hb_in : b ∈ a :: t := hp.symm.subset (List.mem_cons_self ..)
        rcases List.mem_cons.mp ha_in with rfl | ha_u
        · rfl
        · rcases List.mem_cons.mp hb_in with rfl | hb_t
          · rfl
          · have := h1'.1 b hb_t; have := h2'.1 a ha_u; omega
      subst hab
      exact congrArg (a :: ·) (ih ((List.perm_cons a).mp hp) h1'.2 h2'.2)

private theorem list_getD_of_lt {l : List ℕ} {i d : ℕ} (h : i < l.length) :
    l.getD i d = l[i]'h := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

private theorem list_getD_of_ge {l : List ℕ} {i d : ℕ} (h : l.length ≤ i) :
    l.getD i d = d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]

private theorem ceil_div_le_self {m s : ℕ} (hs : 1 ≤ s) : (m + s - 1) / s ≤ m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [Nat.div_eq_of_lt (show s - 1 < s by omega)]
  · apply Nat.div_le_of_le_mul
    rw [Nat.mul_comm s m]
    have h1 : 1 * (s - 1) ≤ m * (s - 1) := Nat.mul_le_mul_right (s - 1) hm
    have h2 : m + m * (s - 1) = m * s := by
      have : s = (s - 1) + 1 := by omega
      conv_rhs => rw [this]
      ring
    omega

private theorem list_flatMap_getD (k : ℕ) (g : ℕ → List ℕ) (j r : ℕ)
    (hj : j < k) (hr : r < (g j).length) :
    ((List.range k).flatMap g).getD ((∑ t ∈ Finset.range j, (g t).length) + r) 0 =
      (g j)[r]'hr := by
  have hsplit : List.range k = List.range j ++ j :: (List.range (k - j - 1)).map (· + (j + 1)) := by
    have h1 : k = j + (k - j) := by omega
    conv_lhs => rw [h1, List.range_add]
    have h2 : k - j = (k - j - 1) + 1 := by omega
    have h3 : (List.range (k - j)).map (j + ·) =
        j :: (List.range (k - j - 1)).map (· + (j + 1)) := by
      rw [h2, List.range_succ_eq_map, List.map_cons, List.map_map]
      simp only [Nat.add_zero, List.cons.injEq, true_and]
      apply List.map_congr_left
      intro x _; dsimp; omega
    rw [h3]
  have hlen_pre : ((List.range j).flatMap g).length = ∑ t ∈ Finset.range j, (g t).length := by
    clear hsplit hj hr
    induction j with
    | zero => simp
    | succ j ih =>
      rw [List.range_succ, List.flatMap_append, List.length_append, ih, List.flatMap_singleton,
        Finset.sum_range_succ]
  rw [hsplit, List.flatMap_append, List.flatMap_cons]
  have hidx : (∑ t ∈ Finset.range j, (g t).length) + r <
      (((List.range j).flatMap g) ++
        (g j ++ ((List.range (k - j - 1)).map (· + (j + 1))).flatMap g)).length := by
    simp [hlen_pre]; omega
  rw [list_getD_of_lt hidx, List.getElem_append_right (by omega),
    List.getElem_append_left (by omega)]
  congr 1; omega

private theorem list_flatMap_all {α : Type} (l : List α) (g : α → List ℕ) (P : ℕ → Prop)
    (hP : ∀ a ∈ l, ∀ x ∈ g a, P x) (idx : ℕ) :
    P ((l.flatMap g).getD idx 0) ∨ idx ≥ (l.flatMap g).length := by
  by_cases h : idx < (l.flatMap g).length
  · left
    rw [list_getD_of_lt h]
    have hmem : (l.flatMap g)[idx]'h ∈ l.flatMap g := List.getElem_mem h
    rw [List.mem_flatMap] at hmem
    obtain ⟨a, ha, hx⟩ := hmem
    exact hP a ha _ hx
  · right; omega

/-- Helper: disjoint nonempty intervals in `Finset.range ℓ` of length at least `T` number at most
`ℓ / T`. -/
private theorem count_disjoint_intervals_le {ℓ T : ℕ} (_hT : 1 ≤ T)
    (I : Finset ℕ) (lo hi : ℕ → ℕ)
    (hsub : ∀ x ∈ I, hi x < ℓ ∧ lo x ≤ hi x)
    (hdisj : ∀ x ∈ I, ∀ y ∈ I, x ≠ y → hi x < lo y ∨ hi y < lo x)
    (hlen : ∀ x ∈ I, T ≤ hi x - lo x + 1) :
    I.card * T ≤ ℓ := by
  have h1 : I.card * T ≤ ∑ x ∈ I, (Finset.Icc (lo x) (hi x)).card := by
    calc I.card * T = ∑ _x ∈ I, T := by simp
      _ ≤ ∑ x ∈ I, (hi x - lo x + 1) := Finset.sum_le_sum fun x hx ↦ hlen x hx
      _ = ∑ x ∈ I, (Finset.Icc (lo x) (hi x)).card := by
        apply Finset.sum_congr rfl
        intro x hx
        have := (hsub x hx).2
        rw [Nat.card_Icc]; omega
  have h2 : ∑ x ∈ I, (Finset.Icc (lo x) (hi x)).card =
      (I.biUnion fun x ↦ Finset.Icc (lo x) (hi x)).card := by
    symm
    apply Finset.card_biUnion
    intro x hx y hy hxy
    rw [Function.onFun, Finset.disjoint_left]
    intro z hzx hzy
    rw [Finset.mem_Icc] at hzx hzy
    rcases hdisj x hx y hy hxy with h | h <;> omega
  have h3 : (I.biUnion fun x ↦ Finset.Icc (lo x) (hi x)).card ≤ ℓ := by
    calc (I.biUnion fun x ↦ Finset.Icc (lo x) (hi x)).card
        ≤ (Finset.range ℓ).card := by
          apply Finset.card_le_card
          intro z hz
          rw [Finset.mem_biUnion] at hz
          obtain ⟨x, hx, hzx⟩ := hz
          rw [Finset.mem_Icc] at hzx
          rw [Finset.mem_range]
          have := (hsub x hx).1
          omega
      _ = ℓ := Finset.card_range ℓ
  omega

/-- Helper: in a strictly increasing list `pos` of `pol`-positions of `B`, a dense window
starting at `p2 = pos[start]` and ending at `last2 = pos[start + cnt - 1] < p2 + b` satisfies
`chunkSelectPos b slice r = pos[start + r] - p2` for every `r < cnt`. -/
private theorem chunkSelectPos_dense_window {ℓ : ℕ} (B : Cslib.BitString ℓ) (pol : Bool)
    {start cnt r b : ℕ}
    (hcnt : start + cnt ≤ (bitPositions B pol).length)
    (hr : r < cnt)
    (hspan : (bitPositions B pol)[start + cnt - 1]'(by omega) -
        (bitPositions B pol)[start]'(by omega) + 1 ≤ b) :
    let p2 := (bitPositions B pol)[start]'(by omega)
    let rawSlice := bitsWindow B p2 b
    let slice := if pol then rawSlice else rawSlice ^^^ (2 ^ b - 1)
    r < b ∧
    chunkSelectPos b slice r = (bitPositions B pol)[start + r]'(by omega) - p2 := by
  intro p2 rawSlice slice
  have hpw := bitPositions_pairwise_lt B pol
  have hmono : ∀ a₁ a₂ (h1 : a₁ < (bitPositions B pol).length)
      (h2 : a₂ < (bitPositions B pol).length), a₁ < a₂ →
      (bitPositions B pol)[a₁]'h1 < (bitPositions B pol)[a₂]'h2 :=
    fun a₁ a₂ h1 h2 hlt ↦ List.pairwise_iff_getElem.mp hpw a₁ a₂ h1 h2 hlt
  have hmono_le : ∀ a₁ a₂ (h1 : a₁ < (bitPositions B pol).length)
      (h2 : a₂ < (bitPositions B pol).length), a₁ ≤ a₂ →
      (bitPositions B pol)[a₁]'h1 ≤ (bitPositions B pol)[a₂]'h2 := by
    intro a₁ a₂ h1 h2 hle
    rcases Nat.eq_or_lt_of_le hle with rfl | hlt
    · exact le_rfl
    · exact (hmono a₁ a₂ h1 h2 hlt).le
  have hstep : ∀ t (ht : t < cnt),
      p2 + t ≤ (bitPositions B pol)[start + t]'(by omega) := by
    intro t
    induction t with
    | zero => intro _; simp [p2]
    | succ t ih =>
      intro ht
      have hprev := ih (by omega)
      have hlt := hmono (start + t) (start + (t + 1)) (by omega) (by omega) (by omega)
      omega
  have hr_lt_b : r < b := by
    have h1 := hstep (cnt - 1) (by omega)
    have h1eq : (bitPositions B pol)[start + (cnt - 1)]'(by omega) =
        (bitPositions B pol)[start + cnt - 1]'(by omega) := by
      congr 1; omega
    omega
  refine ⟨hr_lt_b, ?_⟩
  set last2 := (bitPositions B pol)[start + cnt - 1]'(by omega)
  have hlast_lt_ℓ : last2 < ℓ := by
    have hmem : last2 ∈ bitPositions B pol := List.getElem_mem _
    exact ((mem_bitPositions_iff B pol).mp hmem).1
  have hslice_bit : ∀ u < b, ∀ hule : p2 + u ≤ last2,
      slice.testBit u = decide (B ⟨p2 + u, by have := hlast_lt_ℓ; omega⟩ = pol) := by
    intro u hub hule
    have hpu : p2 + u < ℓ := by omega
    cases pol with
    | true =>
      simp only [slice, ↓reduceIte, rawSlice, testBit_bitsWindow, hub, hpu, ↓reduceDIte]
      cases B ⟨p2 + u, hpu⟩ <;> rfl
    | false =>
      simp only [slice, Bool.false_eq_true, ↓reduceIte, Nat.testBit_xor,
        Nat.testBit_two_pow_sub_one, hub, decide_true, rawSlice, testBit_bitsWindow, hpu,
        ↓reduceDIte]
      cases B ⟨p2 + u, hpu⟩ <;> rfl
  let L := (List.range b).filter (fun u ↦ slice.testBit u)
  let K := (List.range cnt).map (fun t ↦
    if h : t < cnt then (bitPositions B pol)[start + t]'(by omega) - p2 else 0)
  have hL_pw : L.Pairwise (· < ·) := List.pairwise_lt_range.filter _
  have hK_pw : K.Pairwise (· < ·) := by
    rw [List.pairwise_map]
    refine List.pairwise_lt_range.imp_of_mem ?_
    intro a b' ha hb' hab
    rw [List.mem_range] at ha hb'
    simp only [ha, hb', ↓reduceDIte]
    have hlt := hmono (start + a) (start + b') (by omega) (by omega) (by omega)
    have hge := hmono_le start (start + a) (by omega) (by omega) (by omega)
    omega
  have hL_filt : L.filter (fun u ↦ decide (u ≤ last2 - p2)) = K := by
    have h1 : (L.filter (fun u ↦ decide (u ≤ last2 - p2))).Pairwise (· < ·) := hL_pw.filter _
    apply list_eq_of_perm_lt_sel _ h1 hK_pw
    refine (List.perm_ext_iff_of_nodup (h1.imp Nat.ne_of_lt) (hK_pw.imp Nat.ne_of_lt)).mpr ?_
    intro u
    simp only [L, K, List.mem_filter, List.mem_range, decide_eq_true_eq, List.mem_map]
    constructor
    · rintro ⟨⟨hub, hbit⟩, hule⟩
      have hge_p2 : p2 ≤ last2 := hmono_le start (start + cnt - 1) (by omega) (by omega) (by omega)
      have hpu_le : p2 + u ≤ last2 := by omega
      rw [hslice_bit u hub hpu_le, decide_eq_true_eq] at hbit
      have hmem_pos : p2 + u ∈ bitPositions B pol :=
        (mem_bitPositions_iff B pol).mpr ⟨by omega, hbit⟩
      obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem hmem_pos
      have hidx_ge : start ≤ idx := by
        by_contra hlt
        have := hmono idx start hidx_lt (by omega) (by omega)
        omega
      have hidx_le : idx ≤ start + cnt - 1 := by
        by_contra hgt
        have := hmono (start + cnt - 1) idx (by omega) hidx_lt (by omega)
        omega
      refine ⟨idx - start, by omega, ?_⟩
      have hsub : idx - start < cnt := by omega
      simp only [hsub, ↓reduceDIte]
      have hadd : start + (idx - start) = idx := by omega
      have hget_eq : (bitPositions B pol)[start + (idx - start)]'(by omega) =
          (bitPositions B pol)[idx]'hidx_lt := by congr 1
      rw [hget_eq, hidx_eq]
      omega
    · rintro ⟨t, ht, rfl⟩
      simp only [ht, ↓reduceDIte]
      have hge := hmono_le start (start + t) (by omega) (by omega) (by omega)
      have hle := hmono_le (start + t) (start + cnt - 1) (by omega) (by omega) (by omega)
      have hub : (bitPositions B pol)[start + t]'(by omega) - p2 < b := by omega
      have hpu_le : p2 + ((bitPositions B pol)[start + t]'(by omega) - p2) ≤ last2 := by omega
      have hmem : (bitPositions B pol)[start + t]'(by omega) ∈ bitPositions B pol :=
        List.getElem_mem _
      obtain ⟨hpl, hBp⟩ := (mem_bitPositions_iff B pol).mp hmem
      refine ⟨⟨hub, ?_⟩, by omega⟩
      rw [hslice_bit _ hub hpu_le, decide_eq_true_eq]
      convert hBp using 2
      exact Fin.ext (by dsimp only; omega)
  have hprefix : L.take cnt = K := by
    have hK_len : K.length = cnt := by simp [K]
    have hsplit : ∀ l : List ℕ, l.Pairwise (· < ·) →
        l = l.filter (fun u ↦ decide (u ≤ last2 - p2)) ++
          l.filter (fun u ↦ !decide (u ≤ last2 - p2)) := by
      intro l hl
      induction l with
      | nil => rfl
      | cons a rest ih =>
        have hrest_pw := (List.pairwise_cons.mp hl).2
        have ha_lt := (List.pairwise_cons.mp hl).1
        by_cases ha : a ≤ last2 - p2
        · simp only [List.filter_cons, decide_eq_true ha, Bool.not_true]
          congr 1
          exact ih hrest_pw
        · have hnone : rest.filter (fun u ↦ decide (u ≤ last2 - p2)) = [] := by
            rw [List.filter_eq_nil_iff]
            intro x hx
            have := ha_lt x hx
            simp only [decide_eq_true_eq]; omega
          have hall : rest.filter (fun u ↦ !decide (u ≤ last2 - p2)) = rest := by
            rw [List.filter_eq_self]
            intro x hx
            have := ha_lt x hx
            simp only [Bool.not_eq_true', decide_eq_false_iff_not]; omega
          simp [ha, hnone, hall]
    conv_lhs => rw [hsplit L hL_pw, hL_filt]
    rw [List.take_append_of_le_length (by rw [hK_len]), List.take_of_length_le (by rw [hK_len])]
  have hr_L : r < L.length := by
    have hK_len : K.length = cnt := by simp [K]
    have h1 := List.length_filter_le (fun u ↦ decide (u ≤ last2 - p2)) L
    rw [hL_filt, hK_len] at h1
    omega
  unfold chunkSelectPos
  change (if h : r < L.length then L[r]'h else 0) = _
  simp only [hr_L, ↓reduceDIte]
  have hget : L[r]'hr_L = (L.take cnt)[r]'(by rw [List.length_take]; exact lt_min hr hr_L) :=
    (List.getElem_take (i := r) (j := cnt) (xs := L)
      (h := by rw [List.length_take]; exact lt_min hr hr_L)).symm
  rw [hget]
  simp only [hprefix, K, List.getElem_map, List.getElem_range, hr, ↓reduceDIte]

/-! ## Modular Construction of Clark's Two-Level `select` Tables -/

section SelBuild

variable {ℓ : ℕ} (B : Cslib.BitString ℓ) (pol : Bool)

private def selM1 : ℕ := ((bitPositions B pol).length + bvS1 ℓ - 1) / bvS1 ℓ

private def selCnt1 (j : ℕ) : ℕ :=
  min (bitPositions B pol).length ((j + 1) * bvS1 ℓ) - j * bvS1 ℓ

private theorem selM1_le_max : selM1 B pol ≤ bvM1Max ℓ := by
  have hP := bvParams_bounds ℓ
  have hS1 : 1 ≤ bvS1 ℓ := hP.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hm_le : (bitPositions B pol).length ≤ ℓ := by
    rw [length_bitPositions]; exact bitRank_le_len B ℓ pol
  unfold selM1
  refine le_bvM1Max ((ceil_div_le_self hS1).trans hm_le) ?_
  calc ((bitPositions B pol).length + bvS1 ℓ - 1) / bvS1 ℓ
      ≤ (ℓ + bvS1 ℓ) / bvS1 ℓ := Nat.div_le_div_right (by omega)
    _ = ℓ / bvS1 ℓ + 1 := Nat.add_div_right ℓ (by omega)

private theorem selCnt1_bounds {j : ℕ} (hj : j < selM1 B pol) :
    1 ≤ selCnt1 B pol j ∧ selCnt1 B pol j ≤ bvS1 ℓ ∧
    j * bvS1 ℓ + selCnt1 B pol j ≤ (bitPositions B pol).length := by
  have hS1 : 1 ≤ bvS1 ℓ := (bvParams_bounds ℓ).2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hjS : j * bvS1 ℓ < (bitPositions B pol).length := by
    have h1 : j + 1 ≤ ((bitPositions B pol).length + bvS1 ℓ - 1) / bvS1 ℓ := hj
    have h2 := Nat.mul_le_mul_right (bvS1 ℓ) h1
    have h3 := Nat.div_mul_le_self ((bitPositions B pol).length + bvS1 ℓ - 1) (bvS1 ℓ)
    have h4 : (j + 1) * bvS1 ℓ = j * bvS1 ℓ + bvS1 ℓ := by ring
    omega
  have h4 : (j + 1) * bvS1 ℓ = j * bvS1 ℓ + bvS1 ℓ := by ring
  unfold selCnt1
  omega

private theorem selPos_lt {t : ℕ} (ht : t < (bitPositions B pol).length) :
    (bitPositions B pol)[t]'ht < ℓ :=
  ((mem_bitPositions_iff B pol).mp (List.getElem_mem ht)).1

private theorem selPos_mono {a₁ a₂ : ℕ} (h1 : a₁ < (bitPositions B pol).length)
    (h2 : a₂ < (bitPositions B pol).length) (hlt : a₁ < a₂) :
    (bitPositions B pol)[a₁]'h1 < (bitPositions B pol)[a₂]'h2 :=
  List.pairwise_iff_getElem.mp (bitPositions_pairwise_lt B pol) a₁ a₂ h1 h2 hlt

private theorem selPos_mono_le {a₁ a₂ : ℕ} (h1 : a₁ < (bitPositions B pol).length)
    (h2 : a₂ < (bitPositions B pol).length) (hle : a₁ ≤ a₂) :
    (bitPositions B pol)[a₁]'h1 ≤ (bitPositions B pol)[a₂]'h2 := by
  rcases Nat.eq_or_lt_of_le hle with rfl | hlt
  · exact le_rfl
  · exact (selPos_mono B pol h1 h2 hlt).le

private def selP1 (j : ℕ) : ℕ :=
  if hj : j < selM1 B pol then
    (bitPositions B pol)[j * bvS1 ℓ]'(by have := selCnt1_bounds B pol hj; omega)
  else 0

private def selLast1 (j : ℕ) : ℕ :=
  if hj : j < selM1 B pol then
    (bitPositions B pol)[j * bvS1 ℓ + selCnt1 B pol j - 1]'(by
      have := selCnt1_bounds B pol hj; omega)
  else 0

private def selSpan1 (j : ℕ) : ℕ := selLast1 B pol j - selP1 B pol j + 1

private def selIsSp1B (j : ℕ) : Bool :=
  decide (j < selM1 B pol ∧ bvT1 ℓ ≤ selSpan1 B pol j)

private def selSp1Before (j : ℕ) : ℕ :=
  ∑ t ∈ Finset.range j, if selIsSp1B B pol t then selCnt1 B pol t else 0

private def selM2Cnt (j : ℕ) : ℕ :=
  if j < selM1 B pol ∧ selIsSp1B B pol j = false then
    (selCnt1 B pol j + bvS2 ℓ - 1) / bvS2 ℓ
  else 0

private def selM2Before (j : ℕ) : ℕ :=
  ∑ t ∈ Finset.range j, selM2Cnt B pol t

private def selCnt2 (j q : ℕ) : ℕ :=
  min (selCnt1 B pol j) ((q + 1) * bvS2 ℓ) - q * bvS2 ℓ

private theorem selCnt2_bounds {j q : ℕ} (hj : j < selM1 B pol)
    (hd : selIsSp1B B pol j = false) (hq : q < selM2Cnt B pol j) :
    1 ≤ selCnt2 B pol j q ∧ selCnt2 B pol j q ≤ bvS2 ℓ ∧
    q * bvS2 ℓ + selCnt2 B pol j q ≤ selCnt1 B pol j := by
  have hS2 : 1 ≤ bvS2 ℓ := (bvParams_bounds ℓ).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hq' : q < (selCnt1 B pol j + bvS2 ℓ - 1) / bvS2 ℓ := by
    unfold selM2Cnt at hq
    simp only [hj, hd, and_self, ↓reduceIte] at hq
    exact hq
  have hqS : q * bvS2 ℓ < selCnt1 B pol j := by
    have h1 : q + 1 ≤ (selCnt1 B pol j + bvS2 ℓ - 1) / bvS2 ℓ := hq'
    have h2 := Nat.mul_le_mul_right (bvS2 ℓ) h1
    have h3 := Nat.div_mul_le_self (selCnt1 B pol j + bvS2 ℓ - 1) (bvS2 ℓ)
    have h4 : (q + 1) * bvS2 ℓ = q * bvS2 ℓ + bvS2 ℓ := by ring
    omega
  have h4 : (q + 1) * bvS2 ℓ = q * bvS2 ℓ + bvS2 ℓ := by ring
  unfold selCnt2
  omega

private def selP2 (j q : ℕ) : ℕ :=
  if h : j < selM1 B pol ∧ selIsSp1B B pol j = false ∧ q < selM2Cnt B pol j then
    (bitPositions B pol)[j * bvS1 ℓ + q * bvS2 ℓ]'(by
      have h1 := selCnt1_bounds B pol h.1
      have h2 := selCnt2_bounds B pol h.1 h.2.1 h.2.2
      omega)
  else 0

private def selLast2 (j q : ℕ) : ℕ :=
  if h : j < selM1 B pol ∧ selIsSp1B B pol j = false ∧ q < selM2Cnt B pol j then
    (bitPositions B pol)[j * bvS1 ℓ + q * bvS2 ℓ + selCnt2 B pol j q - 1]'(by
      have h1 := selCnt1_bounds B pol h.1
      have h2 := selCnt2_bounds B pol h.1 h.2.1 h.2.2
      omega)
  else 0

private def selSpan2 (j q : ℕ) : ℕ := selLast2 B pol j q - selP2 B pol j q + 1

private def selIsSp2B (j q : ℕ) : Bool :=
  decide (j < selM1 B pol ∧ selIsSp1B B pol j = false ∧ q < selM2Cnt B pol j ∧
    bvB ℓ < selSpan2 B pol j q)

private def selSp2RelBefore (j q : ℕ) : ℕ :=
  ∑ r ∈ Finset.range q, if selIsSp2B B pol j r then selCnt2 B pol j r else 0

private def selSp2InSuper (j : ℕ) : ℕ := selSp2RelBefore B pol j (selM2Cnt B pol j)

private def selSp2Before (j : ℕ) : ℕ := ∑ t ∈ Finset.range j, selSp2InSuper B pol t

private theorem selSum_cnt1 :
    ∑ j ∈ Finset.range (selM1 B pol), selCnt1 B pol j = (bitPositions B pol).length := by
  have haux : ∀ k ≤ selM1 B pol,
      ∑ j ∈ Finset.range k, selCnt1 B pol j =
        min (bitPositions B pol).length (k * bvS1 ℓ) := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih (by omega)]
      have hc := selCnt1_bounds B pol (by omega : k < selM1 B pol)
      have hmul : (k + 1) * bvS1 ℓ = k * bvS1 ℓ + bvS1 ℓ := by ring
      unfold selCnt1 at hc ⊢
      omega
  rw [haux (selM1 B pol) le_rfl]
  apply Nat.min_eq_left
  have hS1 : 1 ≤ bvS1 ℓ := (bvParams_bounds ℓ).2.2.2.2.2.2.2.2.2.2.2.2.2.1
  unfold selM1
  have hmod := Nat.mod_lt ((bitPositions B pol).length + bvS1 ℓ - 1) (show 0 < bvS1 ℓ by omega)
  have hdiv := Nat.div_add_mod' ((bitPositions B pol).length + bvS1 ℓ - 1) (bvS1 ℓ)
  omega

private theorem selSum_cnt2 {j : ℕ} (hj : j < selM1 B pol) (hd : selIsSp1B B pol j = false) :
    ∑ q ∈ Finset.range (selM2Cnt B pol j), selCnt2 B pol j q = selCnt1 B pol j := by
  have haux : ∀ k ≤ selM2Cnt B pol j,
      ∑ q ∈ Finset.range k, selCnt2 B pol j q = min (selCnt1 B pol j) (k * bvS2 ℓ) := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih (by omega)]
      have hc2 := selCnt2_bounds B pol hj hd (by omega : k < selM2Cnt B pol j)
      have hmul : (k + 1) * bvS2 ℓ = k * bvS2 ℓ + bvS2 ℓ := by ring
      unfold selCnt2 at hc2 ⊢
      omega
  rw [haux (selM2Cnt B pol j) le_rfl]
  apply Nat.min_eq_left
  have hS2 : 1 ≤ bvS2 ℓ := (bvParams_bounds ℓ).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hm2 : selM2Cnt B pol j = (selCnt1 B pol j + bvS2 ℓ - 1) / bvS2 ℓ := by
    unfold selM2Cnt; simp only [hj, hd, and_self, ↓reduceIte]
  rw [hm2]
  have hmod := Nat.mod_lt (selCnt1 B pol j + bvS2 ℓ - 1) (show 0 < bvS2 ℓ by omega)
  have hdiv := Nat.div_add_mod' (selCnt1 B pol j + bvS2 ℓ - 1) (bvS2 ℓ)
  omega

private theorem selSp1Before_le : selSp1Before B pol (selM1 B pol) ≤ bvSp1Max ℓ := by
  have hP := bvParams_bounds ℓ
  have hm_le : (bitPositions B pol).length ≤ ℓ := by
    rw [length_bitPositions]; exact bitRank_le_len B ℓ pol
  apply le_bvSp1Max
  · calc selSp1Before B pol (selM1 B pol)
        ≤ ∑ j ∈ Finset.range (selM1 B pol), selCnt1 B pol j := by
          apply Finset.sum_le_sum; intro j _; split_ifs <;> omega
      _ = (bitPositions B pol).length := selSum_cnt1 B pol
      _ ≤ ℓ := hm_le
  · let I := (Finset.range (selM1 B pol)).filter (fun j ↦ selIsSp1B B pol j = true)
    have hcardT : I.card * bvT1 ℓ ≤ ℓ := by
      apply count_disjoint_intervals_le hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 I
        (selP1 B pol) (selLast1 B pol)
      · intro j hj
        simp only [I, Finset.mem_filter, Finset.mem_range] at hj
        have hc := selCnt1_bounds B pol hj.1
        unfold selP1 selLast1
        simp only [hj.1, ↓reduceDIte]
        exact ⟨selPos_lt B pol _, selPos_mono_le B pol _ _ (by omega)⟩
      · intro x hx y hy hxy
        simp only [I, Finset.mem_filter, Finset.mem_range] at hx hy
        have hcx := selCnt1_bounds B pol hx.1
        have hcy := selCnt1_bounds B pol hy.1
        unfold selP1 selLast1
        simp only [hx.1, hy.1, ↓reduceDIte]
        rcases lt_or_gt_of_ne hxy with hlt | hgt
        · left
          apply selPos_mono B pol
          have h1 : (x + 1) * bvS1 ℓ ≤ y * bvS1 ℓ := Nat.mul_le_mul_right _ hlt
          have h2 : (x + 1) * bvS1 ℓ = x * bvS1 ℓ + bvS1 ℓ := by ring
          omega
        · right
          apply selPos_mono B pol
          have h1 : (y + 1) * bvS1 ℓ ≤ x * bvS1 ℓ := Nat.mul_le_mul_right _ hgt
          have h2 : (y + 1) * bvS1 ℓ = y * bvS1 ℓ + bvS1 ℓ := by ring
          omega
      · intro j hj
        simp only [I, Finset.mem_filter, Finset.mem_range, selIsSp1B, decide_eq_true_eq] at hj
        exact hj.2.2
    have hcard_le : I.card ≤ ℓ / bvT1 ℓ :=
      (Nat.le_div_iff_mul_le (show 0 < bvT1 ℓ by
        have := hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; omega)).mpr hcardT
    have hsum_I : selSp1Before B pol (selM1 B pol) ≤ I.card * bvS1 ℓ := by
      unfold selSp1Before
      rw [← Finset.sum_filter]
      calc ∑ j ∈ I, selCnt1 B pol j ≤ ∑ _j ∈ I, bvS1 ℓ := by
            apply Finset.sum_le_sum
            intro j hj
            simp only [I, Finset.mem_filter, Finset.mem_range] at hj
            exact (selCnt1_bounds B pol hj.1).2.1
        _ = I.card * bvS1 ℓ := by simp
    exact hsum_I.trans (Nat.mul_le_mul_right (bvS1 ℓ) hcard_le)

private theorem selM2Before_le : selM2Before B pol (selM1 B pol) ≤ bvM2Max ℓ := by
  have hP := bvParams_bounds ℓ
  have hS2 : 1 ≤ bvS2 ℓ := hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hm_le : (bitPositions B pol).length ≤ ℓ := by
    rw [length_bitPositions]; exact bitRank_le_len B ℓ pol
  apply le_bvM2Max
  · have h1 : selM2Before B pol (selM1 B pol) ≤
        ∑ j ∈ Finset.range (selM1 B pol), selCnt1 B pol j := by
      apply Finset.sum_le_sum
      intro j _
      unfold selM2Cnt
      split_ifs
      · exact ceil_div_le_self hS2
      · exact Nat.zero_le _
    rw [selSum_cnt1] at h1
    omega
  · have hstep : ∀ j, selM2Cnt B pol j ≤ selCnt1 B pol j / bvS2 ℓ + 1 := by
      intro j
      unfold selM2Cnt
      split_ifs
      · calc (selCnt1 B pol j + bvS2 ℓ - 1) / bvS2 ℓ
            ≤ (selCnt1 B pol j + bvS2 ℓ) / bvS2 ℓ := Nat.div_le_div_right (by omega)
          _ = selCnt1 B pol j / bvS2 ℓ + 1 := Nat.add_div_right _ (by omega)
      · exact Nat.zero_le _
    have hsum_div :
        ∑ j ∈ Finset.range (selM1 B pol), selCnt1 B pol j / bvS2 ℓ ≤
          (∑ j ∈ Finset.range (selM1 B pol), selCnt1 B pol j) / bvS2 ℓ := by
      have hmul :
          (∑ j ∈ Finset.range (selM1 B pol), selCnt1 B pol j / bvS2 ℓ) * bvS2 ℓ ≤
            ∑ j ∈ Finset.range (selM1 B pol), selCnt1 B pol j := by
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun j _ ↦ Nat.div_mul_le_self (selCnt1 B pol j) (bvS2 ℓ)
      exact (Nat.le_div_iff_mul_le (by omega)).mpr hmul
    calc selM2Before B pol (selM1 B pol)
        ≤ ∑ j ∈ Finset.range (selM1 B pol), (selCnt1 B pol j / bvS2 ℓ + 1) :=
          Finset.sum_le_sum fun j _ ↦ hstep j
      _ = (∑ j ∈ Finset.range (selM1 B pol), selCnt1 B pol j / bvS2 ℓ) + selM1 B pol := by
          rw [Finset.sum_add_distrib]; simp
      _ ≤ (bitPositions B pol).length / bvS2 ℓ + selM1 B pol := by
          rw [selSum_cnt1] at hsum_div; omega
      _ ≤ ℓ / bvS2 ℓ + bvM1Max ℓ :=
          Nat.add_le_add (Nat.div_le_div_right hm_le) (selM1_le_max B pol)

private theorem selSp2InSuper_le (j : ℕ) (hj : j < selM1 B pol) :
    selSp2InSuper B pol j ≤ selCnt1 B pol j := by
  by_cases hd : selIsSp1B B pol j = false
  · unfold selSp2InSuper selSp2RelBefore
    calc ∑ r ∈ Finset.range (selM2Cnt B pol j),
            (if selIsSp2B B pol j r then selCnt2 B pol j r else 0)
        ≤ ∑ q ∈ Finset.range (selM2Cnt B pol j), selCnt2 B pol j q :=
          Finset.sum_le_sum fun q _ ↦ by split_ifs <;> omega
      _ = selCnt1 B pol j := selSum_cnt2 B pol hj hd
  · have hm20 : selM2Cnt B pol j = 0 := by unfold selM2Cnt; simp [hd]
    simp [selSp2InSuper, selSp2RelBefore, hm20]

private theorem selSp2Before_le : selSp2Before B pol (selM1 B pol) ≤ bvSp2Max ℓ := by
  have hP := bvParams_bounds ℓ
  have hS1 : 1 ≤ bvS1 ℓ := hP.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hS2 : 1 ≤ bvS2 ℓ := hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hb1 : 1 ≤ bvB ℓ := hP.2.2.1
  have hm_le : (bitPositions B pol).length ≤ ℓ := by
    rw [length_bitPositions]; exact bitRank_le_len B ℓ pol
  apply le_bvSp2Max
  · calc selSp2Before B pol (selM1 B pol)
        ≤ ∑ j ∈ Finset.range (selM1 B pol), selCnt1 B pol j :=
          Finset.sum_le_sum fun j hj ↦ selSp2InSuper_le B pol j (Finset.mem_range.mp hj)
      _ = (bitPositions B pol).length := selSum_cnt1 B pol
      _ ≤ ℓ := hm_le
  · let enc : ℕ → ℕ → ℕ := fun j q ↦ j * bvS1 ℓ + q * bvS2 ℓ
    let pairs := (Finset.range (selM1 B pol)).biUnion fun j ↦
      ((Finset.range (selM2Cnt B pol j)).filter (fun q ↦ selIsSp2B B pol j q = true)).image (enc j)
    have henc_inj : ∀ j₁ < selM1 B pol, ∀ q₁ < selM2Cnt B pol j₁,
        ∀ j₂ < selM1 B pol, ∀ q₂ < selM2Cnt B pol j₂,
        selIsSp1B B pol j₁ = false → selIsSp1B B pol j₂ = false →
        enc j₁ q₁ = enc j₂ q₂ → j₁ = j₂ ∧ q₁ = q₂ := by
      intro j₁ hj₁ q₁ hq₁ j₂ hj₂ q₂ hq₂ hd₁ hd₂ heq
      have hc1 := selCnt1_bounds B pol hj₁
      have hc2 := selCnt1_bounds B pol hj₂
      have hq1_lt : q₁ * bvS2 ℓ < bvS1 ℓ := by
        have := selCnt2_bounds B pol hj₁ hd₁ hq₁; omega
      have hq2_lt : q₂ * bvS2 ℓ < bvS1 ℓ := by
        have := selCnt2_bounds B pol hj₂ hd₂ hq₂; omega
      have hj_eq : j₁ = j₂ := by
        have h1 : enc j₁ q₁ / bvS1 ℓ = j₁ := by
          dsimp only [enc]
          rw [Nat.mul_comm j₁ _, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hq1_lt, add_zero]
        have h2 : enc j₂ q₂ / bvS1 ℓ = j₂ := by
          dsimp only [enc]
          rw [Nat.mul_comm j₂ _, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hq2_lt, add_zero]
        rw [← h1, ← h2, heq]
      subst hj_eq
      have hq_eq : q₁ * bvS2 ℓ = q₂ * bvS2 ℓ := by dsimp only [enc] at heq; omega
      exact ⟨rfl, Nat.eq_of_mul_eq_mul_right (by omega) hq_eq⟩
    have hcard_pairs : pairs.card =
        ∑ j ∈ Finset.range (selM1 B pol),
          ((Finset.range (selM2Cnt B pol j)).filter (fun q ↦ selIsSp2B B pol j q = true)).card := by
      rw [Finset.card_biUnion]
      · apply Finset.sum_congr rfl
        intro j hj
        rw [Finset.card_image_of_injOn]
        intro q₁ hq₁ q₂ hq₂ heq
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range, selIsSp2B,
          decide_eq_true_eq] at hq₁ hq₂
        exact (henc_inj j (Finset.mem_range.mp hj) q₁ hq₁.1 j (Finset.mem_range.mp hj) q₂ hq₂.1
          hq₁.2.2.1 hq₂.2.2.1 heq).2
      · intro j₁ hj₁ j₂ hj₂ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro z hz1 hz2
        rw [Finset.mem_image] at hz1 hz2
        obtain ⟨q₁, hq₁, rfl⟩ := hz1
        obtain ⟨q₂, hq₂, heq⟩ := hz2
        simp only [Finset.mem_filter, Finset.mem_range, selIsSp2B, decide_eq_true_eq] at hq₁ hq₂
        exact hne (henc_inj j₁ (Finset.mem_range.mp hj₁) q₁ hq₁.1 j₂ (Finset.mem_range.mp hj₂)
          q₂ hq₂.1 hq₁.2.2.1 hq₂.2.2.1 heq.symm).1
    let decJ : ℕ → ℕ := fun z ↦ z / bvS1 ℓ
    let decQ : ℕ → ℕ := fun z ↦ (z % bvS1 ℓ) / bvS2 ℓ
    have hdec : ∀ z ∈ pairs, decJ z < selM1 B pol ∧ selIsSp1B B pol (decJ z) = false ∧
        decQ z < selM2Cnt B pol (decJ z) ∧ selIsSp2B B pol (decJ z) (decQ z) = true ∧
        enc (decJ z) (decQ z) = z := by
      intro z hz
      simp only [pairs, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image,
        Finset.mem_filter] at hz
      obtain ⟨j, hj, q, ⟨hq, hsp⟩, rfl⟩ := hz
      have hsp' := hsp
      simp only [selIsSp2B, decide_eq_true_eq] at hsp'
      have hc1 := selCnt1_bounds B pol hj
      have hc2 := selCnt2_bounds B pol hj hsp'.2.1 hq
      have hqS : q * bvS2 ℓ < bvS1 ℓ := by omega
      have hJ : decJ (enc j q) = j := by
        dsimp only [decJ, enc]
        rw [Nat.mul_comm j _, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hqS, add_zero]
      have hQ : decQ (enc j q) = q := by
        dsimp only [decQ, enc]
        rw [Nat.mul_comm j _, Nat.mul_add_mod, Nat.mod_eq_of_lt hqS,
          Nat.mul_div_cancel _ (by omega)]
      rw [hJ, hQ]
      exact ⟨hj, hsp'.2.1, hq, hsp, rfl⟩
    have hcardB : pairs.card * bvB ℓ ≤ ℓ := by
      apply count_disjoint_intervals_le hb1 pairs
        (fun z ↦ selP2 B pol (decJ z) (decQ z)) (fun z ↦ selLast2 B pol (decJ z) (decQ z))
      · intro z hz
        obtain ⟨hj, hd, hq, _, _⟩ := hdec z hz
        have hc1 := selCnt1_bounds B pol hj
        have hc2 := selCnt2_bounds B pol hj hd hq
        unfold selP2 selLast2
        simp only [hj, hd, hq, and_self, ↓reduceDIte]
        exact ⟨selPos_lt B pol _, selPos_mono_le B pol _ _ (by omega)⟩
      · intro z₁ hz₁ z₂ hz₂ hne
        obtain ⟨hj₁, hd₁, hq₁, _, he₁⟩ := hdec z₁ hz₁
        obtain ⟨hj₂, hd₂, hq₂, _, he₂⟩ := hdec z₂ hz₂
        have hc1₁ := selCnt1_bounds B pol hj₁
        have hc2₁ := selCnt2_bounds B pol hj₁ hd₁ hq₁
        have hc1₂ := selCnt1_bounds B pol hj₂
        have hc2₂ := selCnt2_bounds B pol hj₂ hd₂ hq₂
        unfold selP2 selLast2
        simp only [hj₁, hd₁, hq₁, hj₂, hd₂, hq₂, and_self, ↓reduceDIte]
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · left
          apply selPos_mono B pol
          have hcmp : decJ z₁ < decJ z₂ ∨ (decJ z₁ = decJ z₂ ∧ decQ z₁ < decQ z₂) := by
            have hltE : enc (decJ z₁) (decQ z₁) < enc (decJ z₂) (decQ z₂) := by omega
            dsimp only [enc] at hltE
            by_cases hjj : decJ z₁ = decJ z₂
            · right; refine ⟨hjj, ?_⟩
              rw [hjj] at hltE
              exact Nat.lt_of_mul_lt_mul_right (show decQ z₁ * bvS2 ℓ < decQ z₂ * bvS2 ℓ by omega)
            · left
              by_contra hge
              have hgt' : decJ z₂ < decJ z₁ := by omega
              have h1 : (decJ z₂ + 1) * bvS1 ℓ ≤ decJ z₁ * bvS1 ℓ := Nat.mul_le_mul_right _ hgt'
              have h1' : (decJ z₂ + 1) * bvS1 ℓ = decJ z₂ * bvS1 ℓ + bvS1 ℓ := by ring
              have h2 : decQ z₂ * bvS2 ℓ < bvS1 ℓ := by omega
              omega
          rcases hcmp with hltJ | ⟨heqJ, hltQ⟩
          · have h1 : (decJ z₁ + 1) * bvS1 ℓ ≤ decJ z₂ * bvS1 ℓ := Nat.mul_le_mul_right _ hltJ
            have h1' : (decJ z₁ + 1) * bvS1 ℓ = decJ z₁ * bvS1 ℓ + bvS1 ℓ := by ring
            omega
          · have h1 : (decQ z₁ + 1) * bvS2 ℓ ≤ decQ z₂ * bvS2 ℓ := Nat.mul_le_mul_right _ hltQ
            have h1' : (decQ z₁ + 1) * bvS2 ℓ = decQ z₁ * bvS2 ℓ + bvS2 ℓ := by ring
            rw [heqJ] at hc2₁ ⊢
            omega
        · right
          apply selPos_mono B pol
          have hcmp : decJ z₂ < decJ z₁ ∨ (decJ z₂ = decJ z₁ ∧ decQ z₂ < decQ z₁) := by
            have hltE : enc (decJ z₂) (decQ z₂) < enc (decJ z₁) (decQ z₁) := by omega
            dsimp only [enc] at hltE
            by_cases hjj : decJ z₂ = decJ z₁
            · right; refine ⟨hjj, ?_⟩
              rw [hjj] at hltE
              exact Nat.lt_of_mul_lt_mul_right (show decQ z₂ * bvS2 ℓ < decQ z₁ * bvS2 ℓ by omega)
            · left
              by_contra hge
              have hgt' : decJ z₁ < decJ z₂ := by omega
              have h1 : (decJ z₁ + 1) * bvS1 ℓ ≤ decJ z₂ * bvS1 ℓ := Nat.mul_le_mul_right _ hgt'
              have h1' : (decJ z₁ + 1) * bvS1 ℓ = decJ z₁ * bvS1 ℓ + bvS1 ℓ := by ring
              have h2 : decQ z₁ * bvS2 ℓ < bvS1 ℓ := by omega
              omega
          rcases hcmp with hltJ | ⟨heqJ, hltQ⟩
          · have h1 : (decJ z₂ + 1) * bvS1 ℓ ≤ decJ z₁ * bvS1 ℓ := Nat.mul_le_mul_right _ hltJ
            have h1' : (decJ z₂ + 1) * bvS1 ℓ = decJ z₂ * bvS1 ℓ + bvS1 ℓ := by ring
            omega
          · have h1 : (decQ z₂ + 1) * bvS2 ℓ ≤ decQ z₁ * bvS2 ℓ := Nat.mul_le_mul_right _ hltQ
            have h1' : (decQ z₂ + 1) * bvS2 ℓ = decQ z₂ * bvS2 ℓ + bvS2 ℓ := by ring
            rw [heqJ] at hc2₂ ⊢
            omega
      · intro z hz
        obtain ⟨_, _, _, hsp, _⟩ := hdec z hz
        rw [selIsSp2B, decide_eq_true_eq] at hsp
        have hlt := hsp.2.2.2
        unfold selSpan2 at hlt
        omega
    have hcard_le : pairs.card ≤ ℓ / bvB ℓ := (Nat.le_div_iff_mul_le (by omega)).mpr hcardB
    have hsp2_sum : selSp2Before B pol (selM1 B pol) ≤ pairs.card * bvS2 ℓ := by
      rw [hcard_pairs, Finset.sum_mul]
      apply Finset.sum_le_sum
      intro j hj
      rw [Finset.mem_range] at hj
      unfold selSp2InSuper selSp2RelBefore
      rw [← Finset.sum_filter]
      calc ∑ q ∈ (Finset.range (selM2Cnt B pol j)).filter (fun q ↦ selIsSp2B B pol j q = true),
              selCnt2 B pol j q
          ≤ ∑ _q ∈ (Finset.range (selM2Cnt B pol j)).filter (fun q ↦ selIsSp2B B pol j q = true),
              bvS2 ℓ := by
            apply Finset.sum_le_sum
            intro q hq
            simp only [Finset.mem_filter, Finset.mem_range, selIsSp2B, decide_eq_true_eq] at hq
            exact (selCnt2_bounds B pol hj hq.2.2.1 hq.1).2.1
        _ = ((Finset.range (selM2Cnt B pol j)).filter
              (fun q ↦ selIsSp2B B pol j q = true)).card * bvS2 ℓ := by simp
    exact hsp2_sum.trans (Nat.mul_le_mul_right (bvS2 ℓ) hcard_le)

private theorem selRel_lt {v : ℕ} (hvT : v < bvT1 ℓ) (hvℓ : v < ℓ) : v < 2 ^ bvKRel ℓ :=
  lt_two_pow_bvKRel hvT hvℓ

private theorem selPtr2_lt {j q : ℕ} (hj : j < selM1 B pol)
    (hq : q < selM2Cnt B pol j) : selSp2RelBefore B pol j q < 2 ^ bvKPtr2 ℓ := by
  have hm_le : (bitPositions B pol).length ≤ ℓ := by
    rw [length_bitPositions]; exact bitRank_le_len B ℓ pol
  have hle_cnt1 : selSp2RelBefore B pol j q ≤ selCnt1 B pol j := by
    have h1 : selSp2RelBefore B pol j q ≤ selSp2InSuper B pol j :=
      Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
    exact h1.trans (selSp2InSuper_le B pol j hj)
  have hle_S1 : selSp2RelBefore B pol j q ≤ bvS1 ℓ := hle_cnt1.trans (selCnt1_bounds B pol hj).2.1
  have hle_ℓ : selSp2RelBefore B pol j q ≤ ℓ := by
    have := (selCnt1_bounds B pol hj).2.2; omega
  exact lt_two_pow_bvKPtr2 hle_S1 hle_ℓ

private def selSparse1List : List ℕ :=
  (List.range (selM1 B pol)).flatMap fun j ↦
    if selIsSp1B B pol j then
      (List.range (selCnt1 B pol j)).map (fun r ↦ (bitPositions B pol).getD (j * bvS1 ℓ + r) 0)
    else []

private def selP2RelList : List ℕ :=
  (List.range (selM1 B pol)).flatMap fun j ↦
    (List.range (selM2Cnt B pol j)).map fun q ↦ selP2 B pol j q - selP1 B pol j

private def selIsSp2List : List ℕ :=
  (List.range (selM1 B pol)).flatMap fun j ↦
    (List.range (selM2Cnt B pol j)).map fun q ↦ (selIsSp2B B pol j q).toNat

private def selPtr2SList : List ℕ :=
  (List.range (selM1 B pol)).flatMap fun j ↦
    (List.range (selM2Cnt B pol j)).map fun q ↦ selSp2RelBefore B pol j q

private def selSparse2List : List ℕ :=
  (List.range (selM1 B pol)).flatMap fun j ↦
    (List.range (selM2Cnt B pol j)).flatMap fun q ↦
      if selIsSp2B B pol j q then
        (List.range (selCnt2 B pol j q)).map
          (fun r ↦ (bitPositions B pol).getD (j * bvS1 ℓ + q * bvS2 ℓ + r) 0 - selP1 B pol j)
      else []

private theorem selSparse1List_lt (t : ℕ) : (selSparse1List B pol).getD t 0 < 2 ^ bvL ℓ := by
  have hP := bvParams_bounds ℓ
  rcases list_flatMap_all (List.range (selM1 B pol))
    (fun j ↦ if selIsSp1B B pol j then
      (List.range (selCnt1 B pol j)).map (fun r ↦ (bitPositions B pol).getD (j * bvS1 ℓ + r) 0)
    else [])
    (fun v ↦ v < 2 ^ bvL ℓ) (by
      intro j hj v hv
      rw [List.mem_range] at hj
      split_ifs at hv with hsp
      · rw [List.mem_map] at hv
        obtain ⟨r, hr, rfl⟩ := hv
        rw [List.mem_range] at hr
        have hc := selCnt1_bounds B pol hj
        rw [list_getD_of_lt (by omega)]
        exact (selPos_lt B pol _).trans hP.2.1
      · simp at hv) t with hok | hge
  · exact hok
  · rw [selSparse1List, list_getD_of_ge hge]; exact Nat.two_pow_pos _

private theorem selP2RelList_lt (t : ℕ) : (selP2RelList B pol).getD t 0 < 2 ^ bvKRel ℓ := by
  rcases list_flatMap_all (List.range (selM1 B pol))
    (fun j ↦ (List.range (selM2Cnt B pol j)).map fun q ↦ selP2 B pol j q - selP1 B pol j)
    (fun v ↦ v < 2 ^ bvKRel ℓ) (by
      intro j hj v hv
      rw [List.mem_range] at hj
      rw [List.mem_map] at hv
      obtain ⟨q, hq, rfl⟩ := hv
      rw [List.mem_range] at hq
      have hd : selIsSp1B B pol j = false := by
        by_contra h
        have : selM2Cnt B pol j = 0 := by unfold selM2Cnt; simp [h]
        omega
      have hltT1 : selSpan1 B pol j < bvT1 ℓ := by
        simp only [selIsSp1B, decide_eq_false_iff_not, not_and, not_le] at hd
        exact hd hj
      have hc1 := selCnt1_bounds B pol hj
      have hc2 := selCnt2_bounds B pol hj hd hq
      have hp2_le_last1 : selP2 B pol j q ≤ selLast1 B pol j := by
        unfold selP2 selLast1
        simp only [hj, hd, hq, and_self, ↓reduceDIte]
        exact selPos_mono_le B pol _ _ (by omega)
      have hp2_lt_ℓ : selP2 B pol j q < ℓ := by
        unfold selP2
        simp only [hj, hd, hq, and_self, ↓reduceDIte]
        exact selPos_lt B pol _
      exact selRel_lt (by unfold selSpan1 at hltT1; omega) (by omega)) t with hok | hge
  · exact hok
  · rw [selP2RelList, list_getD_of_ge hge]; exact Nat.two_pow_pos _

private theorem selIsSp2List_lt (t : ℕ) : (selIsSp2List B pol).getD t 0 < 2 ^ 1 := by
  rcases list_flatMap_all (List.range (selM1 B pol))
    (fun j ↦ (List.range (selM2Cnt B pol j)).map fun q ↦ (selIsSp2B B pol j q).toNat)
    (fun v ↦ v < 2 ^ 1) (by
      intro j _ v hv
      rw [List.mem_map] at hv
      obtain ⟨q, _, rfl⟩ := hv
      cases selIsSp2B B pol j q <;> decide) t with hok | hge
  · exact hok
  · rw [selIsSp2List, list_getD_of_ge hge]; exact Nat.two_pow_pos _

private theorem selPtr2SList_lt (t : ℕ) : (selPtr2SList B pol).getD t 0 < 2 ^ bvKPtr2 ℓ := by
  rcases list_flatMap_all (List.range (selM1 B pol))
    (fun j ↦ (List.range (selM2Cnt B pol j)).map fun q ↦ selSp2RelBefore B pol j q)
    (fun v ↦ v < 2 ^ bvKPtr2 ℓ) (by
      intro j hj v hv
      rw [List.mem_range] at hj
      rw [List.mem_map] at hv
      obtain ⟨q, hq, rfl⟩ := hv
      rw [List.mem_range] at hq
      exact selPtr2_lt B pol hj hq) t with hok | hge
  · exact hok
  · rw [selPtr2SList, list_getD_of_ge hge]; exact Nat.two_pow_pos _

private theorem selSparse2List_lt (t : ℕ) : (selSparse2List B pol).getD t 0 < 2 ^ bvKRel ℓ := by
  rcases list_flatMap_all (List.range (selM1 B pol))
    (fun j ↦ (List.range (selM2Cnt B pol j)).flatMap fun q ↦
      if selIsSp2B B pol j q then
        (List.range (selCnt2 B pol j q)).map
          (fun r ↦ (bitPositions B pol).getD (j * bvS1 ℓ + q * bvS2 ℓ + r) 0 - selP1 B pol j)
      else [])
    (fun v ↦ v < 2 ^ bvKRel ℓ) (by
      intro j hj v hv
      rw [List.mem_range] at hj
      rw [List.mem_flatMap] at hv
      obtain ⟨q, hq, hv'⟩ := hv
      rw [List.mem_range] at hq
      split_ifs at hv' with hsp2
      · rw [List.mem_map] at hv'
        obtain ⟨r, hr, rfl⟩ := hv'
        rw [List.mem_range] at hr
        have hd : selIsSp1B B pol j = false := by
          simp only [selIsSp2B, decide_eq_true_eq] at hsp2; exact hsp2.2.1
        have hltT1 : selSpan1 B pol j < bvT1 ℓ := by
          simp only [selIsSp1B, decide_eq_false_iff_not, not_and, not_le] at hd
          exact hd hj
        have hc1 := selCnt1_bounds B pol hj
        have hc2 := selCnt2_bounds B pol hj hd hq
        rw [list_getD_of_lt (by omega)]
        have hle_last1 :
            (bitPositions B pol)[j * bvS1 ℓ + q * bvS2 ℓ + r]'(by omega) ≤ selLast1 B pol j := by
          unfold selLast1; simp only [hj, ↓reduceDIte]
          exact selPos_mono_le B pol _ _ (by omega)
        have hlt_ℓ : (bitPositions B pol)[j * bvS1 ℓ + q * bvS2 ℓ + r]'(by omega) < ℓ :=
          selPos_lt B pol _
        exact selRel_lt (by unfold selSpan1 at hltT1; omega) (by omega)
      · simp at hv') t with hok | hge
  · exact hok
  · rw [selSparse2List, list_getD_of_ge hge]; exact Nat.two_pow_pos _

private theorem selTables_select_correct (q : ℕ) (hq1 : 1 ≤ q) (hq2 : q ≤ bitRank B ℓ pol) :
    let idx := q - 1
    let j := idx / bvS1 ℓ
    let rem1 := idx % bvS1 ℓ
    j < bvM1Max ℓ ∧
    (if (selIsSp1B B pol j).toNat = 1 then
      (if j < selM1 B pol then
        if selIsSp1B B pol j then selSp1Before B pol j
        else if selSp2InSuper B pol j = 0 then 0 else selSp2Before B pol j
      else 0) + rem1 < bvSp1Max ℓ ∧
      (selSparse1List B pol).getD ((if j < selM1 B pol then
        if selIsSp1B B pol j then selSp1Before B pol j
        else if selSp2InSuper B pol j = 0 then 0 else selSp2Before B pol j
      else 0) + rem1) 0 + 1 = bitSelect B q pol
    else
      let q2 := rem1 / bvS2 ℓ
      let rem2 := rem1 % bvS2 ℓ
      let mIdx :=
        (if j < selM1 B pol ∧ selIsSp1B B pol j = false then selM2Before B pol j else 0) + q2
      mIdx < bvM2Max ℓ ∧
      (if (selIsSp2List B pol).getD mIdx 0 = 1 then
        (if j < selM1 B pol then
          if selIsSp1B B pol j then selSp1Before B pol j
          else if selSp2InSuper B pol j = 0 then 0 else selSp2Before B pol j
        else 0) + (selPtr2SList B pol).getD mIdx 0 + rem2 < bvSp2Max ℓ ∧
        selP1 B pol j + (selSparse2List B pol).getD
          ((if j < selM1 B pol then
            if selIsSp1B B pol j then selSp1Before B pol j
            else if selSp2InSuper B pol j = 0 then 0 else selSp2Before B pol j
          else 0) + (selPtr2SList B pol).getD mIdx 0 + rem2) 0 + 1 = bitSelect B q pol
      else
        let p2 := selP1 B pol j + (selP2RelList B pol).getD mIdx 0
        let rawSlice := bitsWindow B p2 (bvB ℓ)
        let slice := if pol then rawSlice else rawSlice ^^^ (2 ^ bvB ℓ - 1)
        p2 ≤ ℓ ∧ rem2 < bvB ℓ ∧
        slice * bvB ℓ + rem2 < bvSelTabLen ℓ ∧
        p2 + bvSelTabEntry ℓ (slice * bvB ℓ + rem2) + 1 = bitSelect B q pol)) := by
  have hP := bvParams_bounds ℓ
  have hS1 : 1 ≤ bvS1 ℓ := hP.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hS2 : 1 ≤ bvS2 ℓ := hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hm_eq : (bitPositions B pol).length = bitRank B ℓ pol := length_bitPositions B pol
  dsimp only
  set idx := q - 1
  set j := idx / bvS1 ℓ
  set rem1 := idx % bvS1 ℓ
  have hidx_lt : idx < (bitPositions B pol).length := by omega
  have hj_lt : j < selM1 B pol := by
    dsimp only [j]; unfold selM1
    have hdiv_add := Nat.div_add_mod' idx (bvS1 ℓ)
    have hmod_lt := Nat.mod_lt idx (show 0 < bvS1 ℓ by omega)
    have hmul : (idx / bvS1 ℓ).succ * bvS1 ℓ = idx / bvS1 ℓ * bvS1 ℓ + bvS1 ℓ := by
      rw [Nat.succ_eq_add_one]; ring
    exact (Nat.le_div_iff_mul_le (show 0 < bvS1 ℓ by omega)).mpr (by omega)
  have hdecomp1 : j * bvS1 ℓ + rem1 = idx := Nat.div_add_mod' idx (bvS1 ℓ)
  have hrem1_lt : rem1 < selCnt1 B pol j := by
    have hrm := Nat.mod_lt idx (show 0 < bvS1 ℓ by omega)
    unfold selCnt1
    have hmul : (j + 1) * bvS1 ℓ = j * bvS1 ℓ + bvS1 ℓ := by ring
    omega
  have hsel_eq : bitSelect B q pol = (bitPositions B pol)[idx]'hidx_lt + 1 :=
    bitSelect_eq_getElem B pol hq1 (by omega)
  refine ⟨lt_of_lt_of_le hj_lt (selM1_le_max B pol), ?_⟩
  by_cases hsp1 : selIsSp1B B pol j = true
  · simp only [hj_lt, hsp1, ↓reduceIte]
    have hidx_sp1 : selSp1Before B pol j + rem1 < selSp1Before B pol (selM1 B pol) := by
      have hstep : selSp1Before B pol (j + 1) = selSp1Before B pol j + selCnt1 B pol j := by
        unfold selSp1Before; rw [Finset.sum_range_succ]; simp only [hsp1, ↓reduceIte]
      have hle : selSp1Before B pol (j + 1) ≤ selSp1Before B pol (selM1 B pol) :=
        Finset.sum_le_sum_of_subset (Finset.range_mono hj_lt)
      omega
    refine ⟨lt_of_lt_of_le hidx_sp1 (selSp1Before_le B pol), ?_⟩
    let g1 : ℕ → List ℕ := fun t ↦
      if selIsSp1B B pol t then
        (List.range (selCnt1 B pol t)).map (fun r ↦ (bitPositions B pol).getD (t * bvS1 ℓ + r) 0)
      else []
    have hg1_len : ∀ t, (g1 t).length = if selIsSp1B B pol t then selCnt1 B pol t else 0 := by
      intro t; dsimp only [g1]; split_ifs <;> simp
    have hrem_g1 : rem1 < (g1 j).length := by
      rw [hg1_len]; simp only [hsp1, ↓reduceIte]; exact hrem1_lt
    have hget := list_flatMap_getD (selM1 B pol) g1 j rem1 hj_lt hrem_g1
    have hsum_eq : ∑ t ∈ Finset.range j, (g1 t).length = selSp1Before B pol j := by
      unfold selSp1Before; exact Finset.sum_congr rfl fun t _ ↦ hg1_len t
    rw [hsum_eq] at hget
    change ((List.range (selM1 B pol)).flatMap g1).getD _ 0 + 1 = bitSelect B q pol
    rw [hget]
    simp only [g1, hsp1, ↓reduceIte, List.getElem_map, List.getElem_range]
    rw [list_getD_of_lt (by omega), hsel_eq]
    congr 2
  · have hd : selIsSp1B B pol j = false := Bool.eq_false_iff.mpr hsp1
    simp only [hj_lt, hd, and_self, Bool.false_eq_true, ↓reduceIte]
    set q2 := rem1 / bvS2 ℓ
    set rem2 := rem1 % bvS2 ℓ
    have hq2_lt : q2 < selM2Cnt B pol j := by
      dsimp only [q2]
      have hm2_eq : selM2Cnt B pol j = (selCnt1 B pol j + bvS2 ℓ - 1) / bvS2 ℓ := by
        unfold selM2Cnt; simp only [hj_lt, hd, and_self, ↓reduceIte]
      rw [hm2_eq]
      have hdiv_add := Nat.div_add_mod' rem1 (bvS2 ℓ)
      have hmod_lt := Nat.mod_lt rem1 (show 0 < bvS2 ℓ by omega)
      have hmul : (rem1 / bvS2 ℓ).succ * bvS2 ℓ = rem1 / bvS2 ℓ * bvS2 ℓ + bvS2 ℓ := by
        rw [Nat.succ_eq_add_one]; ring
      exact (Nat.le_div_iff_mul_le (show 0 < bvS2 ℓ by omega)).mpr (by omega)
    have hdecomp2 : q2 * bvS2 ℓ + rem2 = rem1 := Nat.div_add_mod' rem1 (bvS2 ℓ)
    have hrem2_lt : rem2 < selCnt2 B pol j q2 := by
      have hrm := Nat.mod_lt rem1 (show 0 < bvS2 ℓ by omega)
      unfold selCnt2
      have hmul : (q2 + 1) * bvS2 ℓ = q2 * bvS2 ℓ + bvS2 ℓ := by ring
      omega
    have hmIdx_lt : selM2Before B pol j + q2 < selM2Before B pol (selM1 B pol) := by
      have hstep : selM2Before B pol (j + 1) = selM2Before B pol j + selM2Cnt B pol j :=
        Finset.sum_range_succ _ j
      have hle : selM2Before B pol (j + 1) ≤ selM2Before B pol (selM1 B pol) :=
        Finset.sum_le_sum_of_subset (Finset.range_mono hj_lt)
      omega
    refine ⟨lt_of_lt_of_le hmIdx_lt (selM2Before_le B pol), ?_⟩
    have hisSp2_get : (selIsSp2List B pol).getD (selM2Before B pol j + q2) 0 =
        (selIsSp2B B pol j q2).toNat := by
      let g : ℕ → List ℕ := fun t ↦ (List.range (selM2Cnt B pol t)).map
        fun r ↦ (selIsSp2B B pol t r).toNat
      have hlen : ∀ t, (g t).length = selM2Cnt B pol t := fun t ↦ by simp [g]
      have hsum : ∑ t ∈ Finset.range j, (g t).length = selM2Before B pol j :=
        Finset.sum_congr rfl fun t _ ↦ hlen t
      have hget := list_flatMap_getD (selM1 B pol) g j q2 hj_lt (by rw [hlen]; exact hq2_lt)
      rw [hsum] at hget
      simpa [g, selIsSp2List] using hget
    have hptr2S_get : (selPtr2SList B pol).getD (selM2Before B pol j + q2) 0 =
        selSp2RelBefore B pol j q2 := by
      let g : ℕ → List ℕ := fun t ↦ (List.range (selM2Cnt B pol t)).map
        fun r ↦ selSp2RelBefore B pol t r
      have hlen : ∀ t, (g t).length = selM2Cnt B pol t := fun t ↦ by simp [g]
      have hsum : ∑ t ∈ Finset.range j, (g t).length = selM2Before B pol j :=
        Finset.sum_congr rfl fun t _ ↦ hlen t
      have hget := list_flatMap_getD (selM1 B pol) g j q2 hj_lt (by rw [hlen]; exact hq2_lt)
      rw [hsum] at hget
      simpa [g, selPtr2SList] using hget
    have hp2Rel_get : (selP2RelList B pol).getD (selM2Before B pol j + q2) 0 =
        selP2 B pol j q2 - selP1 B pol j := by
      let g : ℕ → List ℕ := fun t ↦ (List.range (selM2Cnt B pol t)).map
        fun r ↦ selP2 B pol t r - selP1 B pol t
      have hlen : ∀ t, (g t).length = selM2Cnt B pol t := fun t ↦ by simp [g]
      have hsum : ∑ t ∈ Finset.range j, (g t).length = selM2Before B pol j :=
        Finset.sum_congr rfl fun t _ ↦ hlen t
      have hget := list_flatMap_getD (selM1 B pol) g j q2 hj_lt (by rw [hlen]; exact hq2_lt)
      rw [hsum] at hget
      simpa [g, selP2RelList] using hget
    rw [hisSp2_get]
    by_cases hsp2 : selIsSp2B B pol j q2 = true
    · have hflag2 : (selIsSp2B B pol j q2).toNat = 1 := by simp [hsp2]
      have hsp2_pos : selSp2InSuper B pol j ≠ 0 := by
        have h1 : selSp2RelBefore B pol j (q2 + 1) ≤ selSp2InSuper B pol j :=
          Finset.sum_le_sum_of_subset (Finset.range_mono hq2_lt)
        have h2 : selSp2RelBefore B pol j (q2 + 1) =
            selSp2RelBefore B pol j q2 + selCnt2 B pol j q2 := by
          unfold selSp2RelBefore; rw [Finset.sum_range_succ]; simp only [hsp2, ↓reduceIte]
        have hc2 := selCnt2_bounds B pol hj_lt hd hq2_lt
        omega
      simp only [hflag2, hptr2S_get, hsp2_pos, ↓reduceIte]
      have hidx_sp2 : selSp2Before B pol j + selSp2RelBefore B pol j q2 + rem2 <
          selSp2Before B pol (selM1 B pol) := by
        have h1 : selSp2RelBefore B pol j (q2 + 1) ≤ selSp2InSuper B pol j :=
          Finset.sum_le_sum_of_subset (Finset.range_mono hq2_lt)
        have h2 : selSp2RelBefore B pol j (q2 + 1) =
            selSp2RelBefore B pol j q2 + selCnt2 B pol j q2 := by
          unfold selSp2RelBefore; rw [Finset.sum_range_succ]; simp only [hsp2, ↓reduceIte]
        have h3 : selSp2Before B pol (j + 1) =
            selSp2Before B pol j + selSp2InSuper B pol j := Finset.sum_range_succ _ j
        have h4 : selSp2Before B pol (j + 1) ≤ selSp2Before B pol (selM1 B pol) :=
          Finset.sum_le_sum_of_subset (Finset.range_mono hj_lt)
        omega
      refine ⟨lt_of_lt_of_le hidx_sp2 (selSp2Before_le B pol), ?_⟩
      let inner : ℕ → ℕ → List ℕ := fun t r ↦
        if selIsSp2B B pol t r then
          (List.range (selCnt2 B pol t r)).map
            (fun u ↦ (bitPositions B pol).getD (t * bvS1 ℓ + r * bvS2 ℓ + u) 0 - selP1 B pol t)
        else []
      let outer : ℕ → List ℕ := fun t ↦ (List.range (selM2Cnt B pol t)).flatMap (inner t)
      have hinner_len : ∀ t r,
          (inner t r).length = if selIsSp2B B pol t r then selCnt2 B pol t r else 0 := by
        intro t r; dsimp only [inner]; split_ifs <;> simp
      have houter_len : ∀ t, (outer t).length = selSp2InSuper B pol t := by
        intro t
        dsimp only [outer]; unfold selSp2InSuper selSp2RelBefore
        induction selM2Cnt B pol t with
        | zero => simp
        | succ k ih =>
          rw [List.range_succ, List.flatMap_append, List.length_append, ih,
            List.flatMap_singleton, Finset.sum_range_succ, hinner_len]
      have hsum_out : ∑ t ∈ Finset.range j, (outer t).length = selSp2Before B pol j :=
        Finset.sum_congr rfl fun t _ ↦ houter_len t
      have hsum_in : ∑ r ∈ Finset.range q2, (inner j r).length = selSp2RelBefore B pol j q2 :=
        Finset.sum_congr rfl fun r _ ↦ hinner_len j r
      have hrel_lt_out : selSp2RelBefore B pol j q2 + rem2 < (outer j).length := by
        rw [houter_len]
        have h1 : selSp2RelBefore B pol j (q2 + 1) ≤ selSp2InSuper B pol j :=
          Finset.sum_le_sum_of_subset (Finset.range_mono hq2_lt)
        have h2 : selSp2RelBefore B pol j (q2 + 1) =
            selSp2RelBefore B pol j q2 + selCnt2 B pol j q2 := by
          unfold selSp2RelBefore; rw [Finset.sum_range_succ]; simp only [hsp2, ↓reduceIte]
        omega
      have hget_out := list_flatMap_getD (selM1 B pol) outer j
        (selSp2RelBefore B pol j q2 + rem2) hj_lt hrel_lt_out
      rw [hsum_out, ← Nat.add_assoc] at hget_out
      have hrem_in : rem2 < (inner j q2).length := by
        rw [hinner_len]; simp only [hsp2, ↓reduceIte]; exact hrem2_lt
      have hget_in := list_flatMap_getD (selM2Cnt B pol j) (inner j) q2 rem2 hq2_lt hrem_in
      rw [hsum_in] at hget_in
      have hsp2_get : (selSparse2List B pol).getD
          (selSp2Before B pol j + selSp2RelBefore B pol j q2 + rem2) 0 =
          (bitPositions B pol)[idx]'hidx_lt - selP1 B pol j := by
        change ((List.range (selM1 B pol)).flatMap outer).getD _ 0 = _
        rw [hget_out, ← list_getD_of_lt hrel_lt_out]
        change ((List.range (selM2Cnt B pol j)).flatMap (inner j)).getD _ 0 = _
        rw [hget_in]
        simp only [inner, hsp2, ↓reduceIte, List.getElem_map, List.getElem_range]
        have hidx_eq : j * bvS1 ℓ + q2 * bvS2 ℓ + rem2 = idx := by omega
        rw [hidx_eq, list_getD_of_lt hidx_lt]
      rw [hsp2_get, hsel_eq]
      have hp1_le : selP1 B pol j ≤ (bitPositions B pol)[idx]'hidx_lt := by
        unfold selP1; simp only [hj_lt, ↓reduceDIte]
        exact selPos_mono_le B pol _ _ (by omega)
      omega
    · have hsp2f : selIsSp2B B pol j q2 = false := Bool.eq_false_iff.mpr hsp2
      have hflag2 : (selIsSp2B B pol j q2).toNat ≠ 1 := by simp [hsp2f]
      simp only [hflag2, ↓reduceIte, hp2Rel_get]
      have hspan_le_b : selSpan2 B pol j q2 ≤ bvB ℓ := by
        simp only [selIsSp2B, decide_eq_false_iff_not, not_and, not_lt] at hsp2f
        exact hsp2f hj_lt hd hq2_lt
      have hp1_le_p2 : selP1 B pol j ≤ selP2 B pol j q2 := by
        unfold selP1 selP2; simp only [hj_lt, hd, hq2_lt, and_self, ↓reduceDIte]
        exact selPos_mono_le B pol _ _ (by omega)
      have hp2_sum : selP1 B pol j + (selP2 B pol j q2 - selP1 B pol j) = selP2 B pol j q2 :=
        Nat.add_sub_of_le hp1_le_p2
      have hc1 := selCnt1_bounds B pol hj_lt
      have hc2 := selCnt2_bounds B pol hj_lt hd hq2_lt
      have hp2_eq : selP2 B pol j q2 =
          (bitPositions B pol)[j * bvS1 ℓ + q2 * bvS2 ℓ]'(by omega) := by
        unfold selP2; simp only [hj_lt, hd, hq2_lt, and_self, ↓reduceDIte]
      have hlast2_eq : selLast2 B pol j q2 =
          (bitPositions B pol)[j * bvS1 ℓ + q2 * bvS2 ℓ + selCnt2 B pol j q2 - 1]'(by omega) := by
        unfold selLast2; simp only [hj_lt, hd, hq2_lt, and_self, ↓reduceDIte]
      have hdense := chunkSelectPos_dense_window B pol
        (start := j * bvS1 ℓ + q2 * bvS2 ℓ) (cnt := selCnt2 B pol j q2) (r := rem2) (b := bvB ℓ)
        (by omega) hrem2_lt (by
          unfold selSpan2 at hspan_le_b
          rw [hp2_eq, hlast2_eq] at hspan_le_b
          exact hspan_le_b)
      rw [hp2_sum]
      have hp2_le_ℓ : selP2 B pol j q2 ≤ ℓ := by rw [hp2_eq]; exact (selPos_lt B pol _).le
      set sl := if pol then bitsWindow B (selP2 B pol j q2) (bvB ℓ)
        else bitsWindow B (selP2 B pol j q2) (bvB ℓ) ^^^ (2 ^ bvB ℓ - 1)
      have hslice_lt : sl < 2 ^ bvB ℓ := by
        dsimp only [sl]
        split_ifs
        · exact bitsWindow_lt B _ (bvB ℓ)
        · exact Nat.xor_lt_two_pow (bitsWindow_lt B _ (bvB ℓ))
            (Nat.sub_lt (Nat.two_pow_pos (bvB ℓ)) Nat.one_pos)
      have hrem2_lt_b : rem2 < bvB ℓ := hdense.1
      have htIdx_lt : sl * bvB ℓ + rem2 < bvSelTabLen ℓ := by
        rw [bvSelTabLen_eq_pow_mul]
        calc sl * bvB ℓ + rem2 < sl * bvB ℓ + bvB ℓ := Nat.add_lt_add_left hrem2_lt_b _
          _ = (sl + 1) * bvB ℓ := by ring
          _ ≤ 2 ^ bvB ℓ * bvB ℓ := Nat.mul_le_mul_right (bvB ℓ) hslice_lt
      refine ⟨hp2_le_ℓ, hrem2_lt_b, htIdx_lt, ?_⟩
      unfold bvSelTabEntry
      have hb0 : 0 < bvB ℓ := hP.2.2.1
      rw [Nat.mul_comm sl (bvB ℓ), Nat.mul_add_div hb0, Nat.div_eq_of_lt hrem2_lt_b, add_zero,
        Nat.mul_add_mod, Nat.mod_eq_of_lt hrem2_lt_b]
      rw [hp2_eq]
      have hdense2 : chunkSelectPos (bvB ℓ) sl rem2 =
          (bitPositions B pol)[j * bvS1 ℓ + q2 * bvS2 ℓ + rem2]'(by omega) -
            (bitPositions B pol)[j * bvS1 ℓ + q2 * bvS2 ℓ]'(by omega) := by
        simpa only [sl, hp2_eq] using hdense.2
      rw [hdense2, hsel_eq]
      have hidx_eq : j * bvS1 ℓ + q2 * bvS2 ℓ + rem2 = idx := by omega
      have hget_eq : (bitPositions B pol)[j * bvS1 ℓ + q2 * bvS2 ℓ + rem2]'(by omega) =
          (bitPositions B pol)[idx]'hidx_lt := by congr 1
      have hle_pos : (bitPositions B pol)[j * bvS1 ℓ + q2 * bvS2 ℓ]'(by omega) ≤
          (bitPositions B pol)[idx]'hidx_lt := selPos_mono_le B pol _ _ (by omega)
      rw [hget_eq]
      omega

end SelBuild

/-- Construct the Clark two-level select tables `SelTables B pol` for any `B : Cslib.BitString ℓ`
and polarity `pol : Bool`. -/
def buildSelTables {ℓ : ℕ} (B : Cslib.BitString ℓ) (pol : Bool) : SelTables B pol where
  p1 := selP1 B pol
  isSp1 := fun j ↦ (selIsSp1B B pol j).toNat
  ptr1M := fun j ↦ if j < selM1 B pol ∧ selIsSp1B B pol j = false then selM2Before B pol j else 0
  ptr1S := fun j ↦
    if j < selM1 B pol then
      if selIsSp1B B pol j then selSp1Before B pol j
      else if selSp2InSuper B pol j = 0 then 0 else selSp2Before B pol j
    else 0
  sparse1 := fun t ↦ (selSparse1List B pol).getD t 0
  p2Rel := fun t ↦ (selP2RelList B pol).getD t 0
  isSp2 := fun t ↦ (selIsSp2List B pol).getD t 0
  ptr2S := fun t ↦ (selPtr2SList B pol).getD t 0
  sparse2 := fun t ↦ (selSparse2List B pol).getD t 0
  p1_lt := fun j _ ↦ by
    unfold selP1
    split_ifs with hj
    · exact (selPos_lt B pol _).trans (bvParams_bounds ℓ).2.1
    · exact Nat.two_pow_pos _
  isSp1_lt := fun j _ ↦ by cases selIsSp1B B pol j <;> decide
  ptr1M_lt := fun j _ ↦ by
    split_ifs with h
    · have hle : selM2Before B pol j ≤ selM2Before B pol (selM1 B pol) :=
        Finset.sum_le_sum_of_subset (Finset.range_mono h.1.le)
      exact lt_of_le_of_lt (hle.trans ((selM2Before_le B pol).trans (min_le_left _ _)))
        (bvParams_bounds ℓ).2.1
    · exact Nat.two_pow_pos _
  ptr1S_lt := fun j _ ↦ by
    split_ifs with hj hsp h0
    · have hle : selSp1Before B pol j ≤ selSp1Before B pol (selM1 B pol) :=
        Finset.sum_le_sum_of_subset (Finset.range_mono hj.le)
      exact lt_of_le_of_lt (hle.trans ((selSp1Before_le B pol).trans (min_le_left _ _)))
        (bvParams_bounds ℓ).2.1
    · exact Nat.two_pow_pos _
    · have hle : selSp2Before B pol j ≤ selSp2Before B pol (selM1 B pol) :=
        Finset.sum_le_sum_of_subset (Finset.range_mono hj.le)
      exact lt_of_le_of_lt (hle.trans ((selSp2Before_le B pol).trans (min_le_left _ _)))
        (bvParams_bounds ℓ).2.1
    · exact Nat.two_pow_pos _
  sparse1_lt := fun t _ ↦ selSparse1List_lt B pol t
  p2Rel_lt := fun t _ ↦ selP2RelList_lt B pol t
  isSp2_lt := fun t _ ↦ selIsSp2List_lt B pol t
  ptr2S_lt := fun t _ ↦ selPtr2SList_lt B pol t
  sparse2_lt := fun t _ ↦ selSparse2List_lt B pol t
  select_correct := selTables_select_correct B pol

end Papers.arxiv_2310_19702
