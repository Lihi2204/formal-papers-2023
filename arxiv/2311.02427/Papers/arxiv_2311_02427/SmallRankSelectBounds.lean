module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Girish Balakrishnan, Sankardeep
   Chakraborty, Seungbum Jo, N S Narayanaswamy, Kunihiko Sadakane, "Succinct Data Structure for
   Graphs with $d$-Dimensional $t$-Representation", arXiv:2311.02427,
   https://arxiv.org/abs/2311.02427. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_02427.SmallRankSelectData
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Small-Alphabet Rank / Select / Access Bounds (Lemma 8, Regime 1)

This module proves entry bit-width bounds and total packed bit-length bounds for
`buildR1Data A S` (Regime 1 of Lemma 8, `lem:rankselect`).
-/

namespace Papers.arxiv_2311_02427

public section

/-! ### Value Bounds for Packed Arrays in `R1Data` -/

private lemma list_map_sum_le {α : Type*} (l : List α) (f g : α → ℕ)
    (h : ∀ x ∈ l, f x ≤ g x) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h a (by simp)) (ih fun x hx ↦ h x (by simp [hx]))

private lemma strSelect_le_length (S : List ℕ) (c k : ℕ) : strSelect S c k ≤ S.length := by
  by_cases hk : k < S.count c
  · exact le_of_lt (strSelect_lt hk)
  · change bitSelect1 (symBits S c) k ≤ S.length
    rw [bitSelect1_eq, List.getD_eq_getElem?_getD,
      List.getElem?_eq_none (by rw [length_onesPositions, symBits_count_true]; omega)]
    simp [symBits_eq]

theorem r1_array_values_lt {A : ℕ} {S : List ℕ} (hA : 2 ≤ A) (hS : ∀ x ∈ S, x < A) :
    let D := buildR1Data A S
    let N := S.length
    let b := r1BlockSize A N
    let s1 := r1RankSuperSize A N
    let wBlk := r1BlockWidth A N
    let wA := bitWidth A
    let wB := bitWidth b
    let wN := bitWidth N
    let wS1 := bitWidth s1
    let wPtr := r1PtrWidth A N
    let wT1 := bitWidth (r1SelT1 N)
    (∀ v ∈ D.rawBlocks, v < 2 ^ wBlk) ∧
    (∀ v ∈ D.frAccess, v < 2 ^ wA) ∧
    (∀ v ∈ D.frRank, v < 2 ^ wB) ∧
    (∀ v ∈ D.frSelect, v < 2 ^ wB) ∧
    (∀ v ∈ D.superRank, v < 2 ^ wN) ∧
    (∀ v ∈ D.blockRank, v < 2 ^ wS1) ∧
    (∀ v ∈ D.cSuperBase, v < 2 ^ wPtr) ∧
    (∀ v ∈ D.superDir, v < 2 ^ wPtr) ∧
    (∀ v ∈ D.longSuperArr, v < 2 ^ wN) ∧
    (∀ v ∈ D.miniDir, v < 2 ^ wT1) ∧
    (∀ v ∈ D.longMiniArr, v < 2 ^ wT1) := by
  intro D N b s1 wBlk wA wB wN wS1 wPtr wT1
  have hspec := buildR1Data_spec A S
  have ⟨hL_pos, _, hb_pos, hK_pos, hs1_pos, hS2_pos, hS1_pos, hT1_pos⟩ := r1Params_pos A N
  have hlt_bw : ∀ x, x < 2 ^ bitWidth x := fun _ ↦ lt_two_pow_bitWidth le_rfl
  -- Bound sums of counts and directories by `N + A * L`.
  have hsum_cnt : ((List.range A).map fun c ↦ S.count c).sum = N := sum_count_lt hS
  have hsum_sup : ((List.range A).map fun c ↦ r1NumSelSuper S c).sum ≤ N / r1SelS1 N + A := by
    have hle : ∀ c, r1NumSelSuper S c ≤ S.count c / r1SelS1 N + 1 := by
      intro c; rw [r1NumSelSuper_eq]; split_ifs
      · exact Nat.zero_le _
      · exact Nat.succ_le_succ (Nat.div_le_div_right (by omega))
    have h1 : ((List.range A).map fun c ↦ r1NumSelSuper S c).sum ≤
        ((List.range A).map fun c ↦ S.count c / r1SelS1 N + 1).sum :=
      list_map_sum_le _ _ _ fun i _ ↦ hle i
    have hdiv_sum : ∀ l : List ℕ, (l.map fun c ↦ S.count c / r1SelS1 N).sum * r1SelS1 N ≤
        (l.map fun c ↦ S.count c).sum := by
      intro l; induction l with
      | nil => simp
      | cons a as ih =>
        simp only [List.map_cons, List.sum_cons, Nat.add_mul]
        exact Nat.add_le_add (Nat.div_mul_le_self _ _) ih
    have h2 : ((List.range A).map fun c ↦ S.count c / r1SelS1 N).sum ≤ N / r1SelS1 N := by
      apply (Nat.le_div_iff_mul_le (by omega)).mpr
      exact (hdiv_sum (List.range A)).trans (by rw [hsum_cnt])
    have h3 : ((List.range A).map fun c ↦ S.count c / r1SelS1 N + 1).sum =
        ((List.range A).map fun c ↦ S.count c / r1SelS1 N).sum + A := by
      have hgen : ∀ l : List ℕ, (l.map fun c ↦ S.count c / r1SelS1 N + 1).sum =
          (l.map fun c ↦ S.count c / r1SelS1 N).sum + l.length := by
        intro l; induction l with
        | nil => simp
        | cons a as ih => simp [ih]; omega
      rw [hgen (List.range A), List.length_range]
    omega
  have hls_le_cnt : ∀ c, r1SymLongSuperLen S c ≤ S.count c := by
    intro c
    rw [r1SymLongSuperLen_eq]
    have h1 : ∀ g, r1LongSuperLen S c g ≤ min (S.count c - g * r1SelS1 N) (r1SelS1 N) := by
      intro g; rw [r1LongSuperLen_eq]; split_ifs
      · exact le_rfl
      · exact Nat.zero_le _
    have hstep : ∀ k, ((List.range k).map fun g ↦ r1LongSuperLen S c g).sum ≤
        min (k * r1SelS1 N) (S.count c) := by
      intro k; induction k with
      | zero => simp
      | succ k ih =>
        rw [List.range_succ, List.map_append, List.sum_append]
        simp only [List.map_singleton, List.sum_singleton]
        have h2 := h1 k
        have : (k + 1) * r1SelS1 N = k * r1SelS1 N + r1SelS1 N := by ring
        omega
    exact (hstep (r1NumSelSuper S c)).trans (Nat.min_le_right _ _)
  have hlm_le_cnt : ∀ c, r1SymLongMiniLen A S c ≤ S.count c := by
    intro c
    have hsup : ∀ g, r1SuperLongMiniLen A S c g ≤
        min (S.count c - g * r1SelS1 N) (r1SelS1 N) := by
      intro g; rw [r1SuperLongMiniLen_eq]; split_ifs
      · exact Nat.zero_le _
      · have hm : ∀ k ≤ r1L N, ((List.range k).map fun m ↦ r1LongMiniLen A S c g m).sum ≤
            min (k * r1SelS2 N) (S.count c - g * r1SelS1 N) := by
          intro k _; induction k with
          | zero => simp
          | succ k ih =>
            rw [List.range_succ, List.map_append, List.sum_append]
            simp only [List.map_singleton, List.sum_singleton]
            have h2 : r1LongMiniLen A S c g k ≤
                min (S.count c - (g * r1SelS1 N + k * r1SelS2 N)) (r1SelS2 N) := by
              rw [r1LongMiniLen_eq]; dsimp only; split_ifs
              · exact le_rfl
              · exact Nat.zero_le _
            have : (k + 1) * r1SelS2 N = k * r1SelS2 N + r1SelS2 N := by ring
            omega
        have h := hm (r1L N) le_rfl
        have hS1_eq : r1L N * r1SelS2 N = r1SelS1 N := rfl
        rw [hS1_eq] at h
        exact h.trans (by rw [Nat.min_comm])
    have hstep : ∀ k, ((List.range k).map fun g ↦ r1SuperLongMiniLen A S c g).sum ≤
        min (k * r1SelS1 N) (S.count c) := by
      intro k; induction k with
      | zero => simp
      | succ k ih =>
        rw [List.range_succ, List.map_append, List.sum_append]
        simp only [List.map_singleton, List.sum_singleton]
        have h2 := hsup k
        have : (k + 1) * r1SelS1 N = k * r1SelS1 N + r1SelS1 N := by ring
        omega
    exact (hstep (r1NumSelSuper S c)).trans (Nat.min_le_right _ _)
  have hsum_ls : ((List.range A).map fun c ↦ r1SymLongSuperLen S c).sum ≤ N := by
    rw [← hsum_cnt]; exact list_map_sum_le _ _ _ fun i _ ↦ hls_le_cnt i
  have hsum_lm : ((List.range A).map fun c ↦ r1SymLongMiniLen A S c).sum ≤ N := by
    rw [← hsum_cnt]; exact list_map_sum_le _ _ _ fun i _ ↦ hlm_le_cnt i
  have hshort_le : ∀ c, r1SymShortSuperCount S c ≤ r1NumSelSuper S c := fun c ↦
    (List.countP_le_length).trans (by simp)
  have hsum_short : ((List.range A).map fun c ↦ r1SymShortSuperCount S c).sum ≤
      N / r1SelS1 N + A := by
    have h1 : ((List.range A).map fun c ↦ r1SymShortSuperCount S c).sum ≤
        ((List.range A).map fun c ↦ r1NumSelSuper S c).sum :=
      list_map_sum_le _ _ _ fun i _ ↦ hshort_le i
    omega
  have hptr_bound : ∀ v, v ≤ N + A * r1L N + 2 → v < 2 ^ wPtr := fun v hv ↦
    lt_of_le_of_lt hv (hlt_bw (N + A * r1L N + 2))
  have h1 : ∀ v ∈ D.rawBlocks, v < 2 ^ wBlk := by
    intro v hv
    rw [List.mem_iff_getElem] at hv
    rcases hv with ⟨q, hq', rfl⟩
    have hq : q < r1NumBlocks A S.length + 1 := by
      rw [hspec.2.2.1] at hq'; simpa using hq'
    have hlt : D.rawBlocks[q]'hq' < A ^ b := (r1_rawBlock_unpack (by omega) hS hq).1
    have hAb_pos : 1 ≤ A ^ b := Nat.one_le_pow b A (by omega)
    exact lt_of_le_of_lt (by omega : D.rawBlocks[q]'hq' ≤ A ^ b - 1) (hlt_bw (A ^ b - 1))
  have h2 : ∀ v ∈ D.frAccess, v < 2 ^ wA := by
    intro v hv
    rw [hspec.2.2.2.1] at hv
    simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hv
    rcases hv with ⟨blk, _, off, hoff, rfl⟩
    have hlt : (unpackBaseA A b blk).getD off 0 < A := by
      rw [List.getD_eq_getElem?_getD]
      have hlen : off < (unpackBaseA A b blk).length := by rw [unpackBaseA_length]; exact hoff
      rw [List.getElem?_eq_getElem hlen]; exact unpackBaseA_getElem_lt (by omega) b blk off hoff
    exact lt_trans hlt (hlt_bw A)
  have h3 : ∀ v ∈ D.frRank, v < 2 ^ wB := by
    intro v hv
    rw [hspec.2.2.2.2.1] at hv
    simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hv
    rcases hv with ⟨blk, _, c, _, off, hoff, rfl⟩
    have hle : ((unpackBaseA A b blk).take off).count c ≤ b :=
      List.count_le_length.trans
        ((List.length_take_le _ _).trans (by change off < b + 1 at hoff; omega))
    exact lt_of_le_of_lt hle (hlt_bw b)
  have h4 : ∀ v ∈ D.frSelect, v < 2 ^ wB := by
    intro v hv
    rw [hspec.2.2.2.2.2.1] at hv
    simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hv
    rcases hv with ⟨blk, _, c, _, r, _, rfl⟩
    have hle : strSelect (unpackBaseA A b blk) c r ≤ b :=
      (strSelect_le_length _ c r).trans (by rw [unpackBaseA_length])
    exact lt_of_le_of_lt hle (hlt_bw b)
  have h5 : ∀ v ∈ D.superRank, v < 2 ^ wN := by
    intro v hv
    rw [hspec.2.2.2.2.2.2.1] at hv
    simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hv
    rcases hv with ⟨c, _, g, _, rfl⟩
    have hle : strRank S c (g * s1) ≤ N :=
      (strRank_le_count S c _).trans List.count_le_length
    exact lt_of_le_of_lt hle (hlt_bw N)
  have h6 : ∀ v ∈ D.blockRank, v < 2 ^ wS1 := by
    intro v hv
    rw [hspec.2.2.2.2.2.2.2.1] at hv
    simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hv
    rcases hv with ⟨c, _, q, _, rfl⟩
    have hdiff : q * b - (q / r1RankSuperK N) * s1 < s1 := by
      have hdiv := Nat.div_add_mod q (r1RankSuperK N)
      have hmod := Nat.mod_lt q (by omega : 0 < r1RankSuperK N)
      have hmul : q * b = (q / r1RankSuperK N) * s1 + (q % r1RankSuperK N) * b := by
        dsimp only [s1]; rw [r1RankSuperSize_eq]
        calc q * b = (r1RankSuperK N * (q / r1RankSuperK N) + q % r1RankSuperK N) * b := by
              rw [hdiv]
          _ = (q / r1RankSuperK N) * (r1RankSuperK N * b) + (q % r1RankSuperK N) * b := by ring
      have hlt : (q % r1RankSuperK N) * b < s1 := by
        dsimp only [s1]; rw [r1RankSuperSize_eq]
        exact Nat.mul_lt_mul_of_pos_right hmod (by omega)
      omega
    have hle : strRank S c (q * b) - strRank S c ((q / r1RankSuperK N) * s1) ≤ s1 := by
      have hsub := strRank_add_take_drop S c ((q / r1RankSuperK N) * s1)
        (q * b - (q / r1RankSuperK N) * s1)
      have hle0 : (q / r1RankSuperK N) * s1 ≤ q * b := by
        dsimp only [s1]; rw [r1RankSuperSize_eq]
        calc (q / r1RankSuperK N) * (r1RankSuperK N * b)
            = ((q / r1RankSuperK N) * r1RankSuperK N) * b := by ring
          _ ≤ q * b := Nat.mul_le_mul_right b (Nat.div_mul_le_self _ _)
      rw [Nat.add_sub_cancel' hle0] at hsub
      have hcnt : ((S.drop ((q / r1RankSuperK N) * s1)).take
          (q * b - (q / r1RankSuperK N) * s1)).count c ≤ q * b - (q / r1RankSuperK N) * s1 :=
        List.count_le_length.trans (List.length_take_le _ _)
      omega
    exact lt_of_le_of_lt hle (hlt_bw s1)
  have h7 : ∀ v ∈ D.cSuperBase, v < 2 ^ wPtr := by
    intro v hv
    rw [hspec.2.2.2.2.2.2.2.2.1] at hv
    simp only [List.mem_map, List.mem_range] at hv
    rcases hv with ⟨c, hc, rfl⟩
    have hle : r1CSuperBase S c ≤ ((List.range A).map fun c' ↦ r1NumSelSuper S c').sum := by
      rw [r1CSuperBase_eq]
      have hsplit : List.range A = List.range c ++ (List.range (A - c)).map (c + ·) := by
        rw [← List.range_add, Nat.add_sub_cancel' (le_of_lt hc)]
      rw [hsplit, List.map_append, List.sum_append]; omega
    have hA_le : A ≤ A * r1L N := Nat.le_mul_of_pos_right A hL_pos
    exact hptr_bound _ (by have := Nat.div_le_self N (r1SelS1 N); omega)
  have h8 : ∀ v ∈ D.superDir, v < 2 ^ wPtr := by
    intro v hv
    rw [hspec.2.2.2.2.2.2.2.2.2.1] at hv
    simp only [List.mem_flatMap, List.mem_range] at hv
    rcases hv with ⟨c, hc, g, hg, hv⟩
    have hA_le : A ≤ A * r1L N := Nat.le_mul_of_pos_right A hL_pos
    have hpre_le : ∀ (f : ℕ → ℕ), ((List.range c).map f).sum + f c ≤
        ((List.range A).map f).sum := by
      intro f
      have hsplit : List.range A = List.range (c + 1) ++ (List.range (A - (c + 1))).map
          ((c + 1) + ·) := by
        rw [← List.range_add, Nat.add_sub_cancel' (by omega)]
      rw [hsplit, List.map_append, List.sum_append, List.range_succ, List.map_append,
        List.sum_append, List.map_singleton, List.sum_singleton]
      omega
    rw [r1SuperDirEntry_eq] at hv; dsimp only at hv
    split_ifs at hv with hlg
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl
      · exact hptr_bound _ ((strSelect_le_length S c _).trans (by change N ≤ _; omega))
      · exact hptr_bound 1 (by omega)
      · have hle : r1GlobalLongSuperOff S c g ≤ ((List.range A).map fun c' ↦
            r1SymLongSuperLen S c').sum := by
          rw [r1GlobalLongSuperOff_eq]
          have hsub : ((List.range g).map fun j ↦ r1LongSuperLen S c j).sum ≤
              r1SymLongSuperLen S c := by
            rw [r1SymLongSuperLen_eq]
            have hsplit : List.range (r1NumSelSuper S c) =
                List.range g ++ (List.range (r1NumSelSuper S c - g)).map (g + ·) := by
              rw [← List.range_add, Nat.add_sub_cancel' (le_of_lt hg)]
            rw [hsplit, List.map_append, List.sum_append]; omega
          have := hpre_le (fun c' ↦ r1SymLongSuperLen S c')
          omega
        exact hptr_bound _ (by omega)
      · exact hptr_bound 0 (by omega)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl
      · exact hptr_bound _ ((strSelect_le_length S c _).trans (by change N ≤ _; omega))
      · exact hptr_bound 0 (by omega)
      · have hle : r1GlobalShortSuperIdx S c g ≤ ((List.range A).map fun c' ↦
            r1SymShortSuperCount S c').sum := by
          rw [r1GlobalShortSuperIdx_eq]
          have hsub : (List.range g).countP (fun j ↦ !r1IsLongSuper S c j) ≤
              r1SymShortSuperCount S c := by
            rw [r1SymShortSuperCount_eq]
            have hsplit : List.range (r1NumSelSuper S c) =
                List.range g ++ (List.range (r1NumSelSuper S c - g)).map (g + ·) := by
              rw [← List.range_add, Nat.add_sub_cancel' (le_of_lt hg)]
            rw [hsplit, List.countP_append]; omega
          have := hpre_le (fun c' ↦ r1SymShortSuperCount S c')
          omega
        exact hptr_bound _ (by have := Nat.div_le_self N (r1SelS1 N); omega)
      · have hle : r1GlobalLongMiniOff A S c g ≤ ((List.range A).map fun c' ↦
            r1SymLongMiniLen A S c').sum := by
          rw [r1GlobalLongMiniOff_eq]
          have hsub : ((List.range g).map fun j ↦ r1SuperLongMiniLen A S c j).sum ≤
              r1SymLongMiniLen A S c := by
            rw [r1SymLongMiniLen_eq]
            have hsplit : List.range (r1NumSelSuper S c) =
                List.range g ++ (List.range (r1NumSelSuper S c - g)).map (g + ·) := by
              rw [← List.range_add, Nat.add_sub_cancel' (le_of_lt hg)]
            rw [hsplit, List.map_append, List.sum_append]; omega
          have := hpre_le (fun c' ↦ r1SymLongMiniLen A S c')
          omega
        exact hptr_bound _ (by omega)
  have h9 : ∀ v ∈ D.longSuperArr, v < 2 ^ wN := by
    intro v hv
    rw [hspec.2.2.2.2.2.2.2.2.2.2.1] at hv
    simp only [List.mem_flatMap, List.mem_range] at hv
    rcases hv with ⟨c, _, g, _, hv⟩
    simp only [r1LongSuperChunk_eq, List.mem_map, List.mem_range] at hv
    rcases hv with ⟨r, _, rfl⟩
    exact lt_of_le_of_lt (strSelect_le_length S c _) (hlt_bw N)
  have hrel_lt_T1 : ∀ {c g k'}, g < r1NumSelSuper S c → r1IsLongSuper S c g = false →
      g * r1SelS1 N ≤ k' → k' < (g + 1) * r1SelS1 N → k' < S.count c →
      strSelect S c k' - strSelect S c (g * r1SelS1 N) < r1SelT1 N := by
    intro c g k' hg hshort hlo hhi hk'
    have hspan_lt : r1SuperSpan S c g < r1SelT1 N := by
      rw [r1IsLongSuper_eq] at hshort
      exact Nat.lt_of_not_ge (of_decide_eq_false hshort)
    have hgM : g * r1SelS1 N < S.count c := by omega
    have hle : strSelect S c k' ≤
        strSelect S c (min (S.count c - 1) ((g + 1) * r1SelS1 N - 1)) :=
      strSelect_mono (by omega) (by omega)
    have hsp : r1SuperSpan S c g =
        strSelect S c (min (S.count c - 1) ((g + 1) * r1SelS1 N - 1)) -
          strSelect S c (g * r1SelS1 N) := by
      simp [r1SuperSpan_eq, hgM, N]
    omega
  have hS1_le_T1 : r1SelS1 N ≤ r1SelT1 N := by
    rw [r1SelT1_eq]
    exact Nat.le_mul_of_pos_left _ (Nat.one_le_pow 2 _ hL_pos)
  have h10 : ∀ v ∈ D.miniDir, v < 2 ^ wT1 := by
    intro v hv
    rw [hspec.2.2.2.2.2.2.2.2.2.2.2.1] at hv
    simp only [List.mem_flatMap, List.mem_range] at hv
    rcases hv with ⟨c, _, g, hg, hv⟩
    rw [r1SuperMiniDirChunk_eq] at hv; dsimp only at hv
    split_ifs at hv with hlg
    · simp at hv
    · have hshort : r1IsLongSuper S c g = false := by
        cases h : r1IsLongSuper S c g <;> simp_all
      simp only [List.mem_flatMap, List.mem_range] at hv
      rcases hv with ⟨m, hm, hv⟩
      have hloc_le : r1LocalLongMiniOff A S c g m ≤ r1SelT1 N := by
        rw [r1LocalLongMiniOff_eq]
        have hstep : ∀ k ≤ r1L N, ((List.range k).map fun j ↦ r1LongMiniLen A S c g j).sum ≤
            k * r1SelS2 N := by
          intro k _; induction k with
          | zero => simp
          | succ k ih =>
            rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
              List.sum_singleton]
            have h1 : r1LongMiniLen A S c g k ≤ r1SelS2 N := by
              rw [r1LongMiniLen_eq]; dsimp only; split_ifs
              · exact Nat.min_le_right _ _
              · omega
            have : (k + 1) * r1SelS2 N = k * r1SelS2 N + r1SelS2 N := by ring
            omega
        have h1 := hstep m (le_of_lt hm)
        have h2 : m * r1SelS2 N ≤ r1SelS1 N := by
          rw [r1SelS1_eq]; exact Nat.mul_le_mul_right _ (le_of_lt hm)
        omega
      have hrel_le : (if g * r1SelS1 N + m * r1SelS2 N < S.count c then
          strSelect S c (g * r1SelS1 N + m * r1SelS2 N) - strSelect S c (g * r1SelS1 N) else 0) ≤
          r1SelT1 N := by
        split_ifs with hk0
        · have hhi : g * r1SelS1 N + m * r1SelS2 N < (g + 1) * r1SelS1 N := by
            have h1 : m * r1SelS2 N < r1L N * r1SelS2 N := Nat.mul_lt_mul_of_pos_right hm hS2_pos
            have h2 : (g + 1) * r1SelS1 N = g * r1SelS1 N + r1SelS1 N := by ring
            change g * r1SelS1 N + m * r1SelS2 N < (g + 1) * r1SelS1 N
            rw [r1SelS1_eq] at h2 ⊢; omega
          exact le_of_lt (hrel_lt_T1 hg hshort (by omega) hhi hk0)
        · omega
      by_cases hlm : r1IsLongMini A S c g m = true
      · simp only [hlm, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl
        · exact lt_of_le_of_lt hrel_le (hlt_bw _)
        · exact lt_of_le_of_lt hT1_pos (hlt_bw _)
        · exact lt_of_le_of_lt hloc_le (hlt_bw _)
      · have hlm_f : r1IsLongMini A S c g m = false := by
          cases h : r1IsLongMini A S c g m <;> simp_all
        simp only [hlm_f, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil,
          or_false] at hv
        rcases hv with rfl | rfl | rfl
        · exact lt_of_le_of_lt hrel_le (hlt_bw _)
        · exact lt_of_le_of_lt (Nat.zero_le _) (hlt_bw _)
        · exact lt_of_le_of_lt (Nat.zero_le _) (hlt_bw _)
  have h11 : ∀ v ∈ D.longMiniArr, v < 2 ^ wT1 := by
    intro v hv
    rw [hspec.2.2.2.2.2.2.2.2.2.2.2.2.1] at hv
    simp only [List.mem_flatMap, List.mem_range] at hv
    rcases hv with ⟨c, _, g, hg, hv⟩
    rw [r1SuperLongMiniChunk_eq] at hv; dsimp only at hv
    split_ifs at hv with hlg
    · simp at hv
    · have hshort : r1IsLongSuper S c g = false := by
        cases h : r1IsLongSuper S c g <;> simp_all
      simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hv
      rcases hv with ⟨m, hm, r, hr, rfl⟩
      have hr_lt : r < min (S.count c - (g * r1SelS1 N + m * r1SelS2 N)) (r1SelS2 N) := by
        rw [r1LongMiniLen_eq] at hr; dsimp only at hr; split_ifs at hr
        · exact hr
        · omega
      have hhi : g * r1SelS1 N + m * r1SelS2 N + r < (g + 1) * r1SelS1 N := by
        have h1 : (m + 1) * r1SelS2 N ≤ r1L N * r1SelS2 N := Nat.mul_le_mul_right _ hm
        have h2 : (m + 1) * r1SelS2 N = m * r1SelS2 N + r1SelS2 N := by ring
        have h3 : (g + 1) * r1SelS1 N = g * r1SelS1 N + r1SelS1 N := by ring
        rw [r1SelS1_eq] at h3 ⊢; omega
      have hk' : g * r1SelS1 N + m * r1SelS2 N + r < S.count c := by
        have : r < S.count c - (g * r1SelS1 N + m * r1SelS2 N) :=
          lt_of_lt_of_le hr_lt (Nat.min_le_left _ _)
        omega
      have hlo : g * r1SelS1 N ≤ g * r1SelS1 N + m * r1SelS2 N + r := by
        rw [Nat.add_assoc]; exact Nat.le_add_right _ _
      exact lt_of_lt_of_le (hrel_lt_T1 hg hshort hlo hhi hk')
        (le_of_lt (hlt_bw _))
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩

/-! ### Bit-Length Bounds for `R1Data` -/

private lemma sum_r1SuperSpan_le (S : List ℕ) (c : ℕ) :
    ((List.range (r1NumSelSuper S c)).map fun g ↦ r1SuperSpan S c g).sum ≤ S.length := by
  set M := S.count c
  set S1 := r1SelS1 S.length
  have hS1_pos : 1 ≤ S1 := (r1Params_pos 1 S.length).2.2.2.2.2.2.1
  by_cases hM : M = 0
  · simp [r1NumSelSuper_eq, hM, M]
  · have hbound : ∀ k ≤ r1NumSelSuper S c,
        ((List.range k).map fun g ↦ r1SuperSpan S c g).sum ≤
          if k = 0 then 0 else strSelect S c (min (M - 1) (k * S1 - 1)) := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
        rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
          List.sum_singleton]
        have hk_lt : k < r1NumSelSuper S c := by omega
        have hkS1_lt : k * S1 < M := by
          rw [r1NumSelSuper_eq] at hk_lt
          simp only [show S.count c ≠ 0 from hM, ↓reduceIte] at hk_lt
          have h1 : k ≤ (M - 1) / S1 := by change k < (M - 1) / S1 + 1 at hk_lt; omega
          have h2 := Nat.mul_le_mul_right S1 h1
          have h3 := Nat.div_mul_le_self (M - 1) S1
          omega
        have hsp_eq : r1SuperSpan S c k =
            strSelect S c (min (M - 1) ((k + 1) * S1 - 1)) - strSelect S c (k * S1) := by
          simp [r1SuperSpan_eq, hkS1_lt, S1, M]
        have hmono_end : strSelect S c (k * S1) ≤
            strSelect S c (min (M - 1) ((k + 1) * S1 - 1)) := by
          apply strSelect_mono
          · have : (k + 1) * S1 = k * S1 + S1 := by ring
            omega
          · omega
        cases k with
        | zero =>
          simp only [Nat.zero_add, Nat.zero_mul, Nat.one_mul, List.range_zero, List.map_nil,
            List.sum_nil, one_ne_zero, ↓reduceIte, hsp_eq]
          omega
        | succ k' =>
          have ih' := ih (by omega)
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] at ih' ⊢
          have hprev_le : strSelect S c (min (M - 1) ((k' + 1) * S1 - 1)) ≤
              strSelect S c ((k' + 1) * S1) :=
            strSelect_mono (by omega) hkS1_lt
          rw [hsp_eq]; omega
    have hfin := hbound (r1NumSelSuper S c) le_rfl
    split_ifs at hfin with h0
    · omega
    · exact hfin.trans (le_of_lt (strSelect_lt (by omega)))

private lemma sum_r1MiniSpan_le (S : List ℕ) (c : ℕ) :
    ((List.range (r1NumSelSuper S c)).map fun g ↦
      ((List.range (r1L S.length)).map fun m ↦ r1MiniSpan S c g m).sum).sum ≤ S.length := by
  set M := S.count c
  set L := r1L S.length
  set S1 := r1SelS1 S.length
  set S2 := r1SelS2 S.length
  have ⟨hL_pos, _, _, _, _, hS2_pos, hS1_pos, _⟩ := r1Params_pos 1 S.length
  have hinner : ∀ g, ((List.range L).map fun m ↦ r1MiniSpan S c g m).sum ≤ r1SuperSpan S c g := by
    intro g
    by_cases hgM : g * S1 < M
    · have hstep : ∀ k ≤ L, ((List.range k).map fun m ↦ r1MiniSpan S c g m).sum ≤
          if k = 0 then 0 else
            strSelect S c (min (M - 1) (g * S1 + k * S2 - 1)) - strSelect S c (g * S1) := by
        intro k hk
        induction k with
        | zero => simp
        | succ k ih =>
          rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
            List.sum_singleton]
          have ih' := ih (by omega)
          by_cases hk0 : g * S1 + k * S2 < M
          · have hms : r1MiniSpan S c g k =
                strSelect S c (min (M - 1) (g * S1 + k * S2 + S2 - 1)) -
                  strSelect S c (g * S1 + k * S2) := by
              simp [r1MiniSpan_eq, hk0, S1, S2, M]
            have hadd : g * S1 + (k + 1) * S2 - 1 = g * S1 + k * S2 + S2 - 1 := by
              have : (k + 1) * S2 = k * S2 + S2 := by ring
              omega
            have hm1 : strSelect S c (g * S1) ≤ strSelect S c (g * S1 + k * S2) :=
              strSelect_mono (by omega) hk0
            have hm2 : strSelect S c (g * S1 + k * S2) ≤
                strSelect S c (min (M - 1) (g * S1 + (k + 1) * S2 - 1)) :=
              strSelect_mono (by omega) (by omega)
            cases k with
            | zero =>
              simp only [Nat.zero_add, Nat.zero_mul, Nat.add_zero, Nat.one_mul, List.range_zero,
                List.map_nil, List.sum_nil, one_ne_zero, ↓reduceIte, hms]
              exact le_rfl
            | succ k' =>
              simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] at ih' ⊢
              have hm_prev : strSelect S c (min (M - 1) (g * S1 + (k' + 1) * S2 - 1)) ≤
                  strSelect S c (g * S1 + (k' + 1) * S2) :=
                strSelect_mono (by omega) hk0
              have hm0 : strSelect S c (g * S1) ≤
                  strSelect S c (min (M - 1) (g * S1 + (k' + 1) * S2 - 1)) := by
                apply strSelect_mono
                · have h1 : 1 ≤ (k' + 1) * S2 := Nat.mul_pos (by omega) hS2_pos
                  omega
                · omega
              rw [hms, ← hadd]; omega
          · have hms0 : r1MiniSpan S c g k = 0 := by simp [r1MiniSpan_eq, hk0, S1, S2, M]
            rw [hms0, Nat.add_zero]
            cases k with
            | zero => simp at hk0; omega
            | succ k' =>
              simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] at ih' ⊢
              have hmono : strSelect S c (min (M - 1) (g * S1 + (k' + 1) * S2 - 1)) ≤
                  strSelect S c (min (M - 1) (g * S1 + (k' + 1 + 1) * S2 - 1)) := by
                apply strSelect_mono
                · have : (k' + 1 + 1) * S2 = (k' + 1) * S2 + S2 := by ring
                  omega
                · omega
              omega
      have hL := hstep L le_rfl
      simp only [show L ≠ 0 by omega, ↓reduceIte] at hL
      have hLS2 : L * S2 = S1 := rfl
      have hsp : r1SuperSpan S c g =
          strSelect S c (min (M - 1) ((g + 1) * S1 - 1)) - strSelect S c (g * S1) := by
        simp [r1SuperSpan_eq, hgM, S1, M]
      have hcomb : g * S1 + L * S2 = (g + 1) * S1 := by rw [hLS2]; ring
      rw [hsp, ← hcomb]; exact hL
    · have h0 : ∀ m, r1MiniSpan S c g m = 0 := by
        intro m; rw [r1MiniSpan_eq]; dsimp only
        have hge : ¬ g * S1 + m * S2 < M := by omega
        simp [hge, S1, S2, M]
      simp [h0]
  have h1 : ((List.range (r1NumSelSuper S c)).map fun g ↦
      ((List.range L).map fun m ↦ r1MiniSpan S c g m).sum).sum ≤
      ((List.range (r1NumSelSuper S c)).map fun g ↦ r1SuperSpan S c g).sum :=
    list_map_sum_le _ _ _ fun i _ ↦ hinner i
  exact h1.trans (sum_r1SuperSpan_le S c)

/-- Exact bit-length upper bound for `buildR1Data A S` (all 11 packed arrays). -/
theorem r1Bits_length_le {A : ℕ} {S : List ℕ} (_hA : 2 ≤ A) (hS : ∀ x ∈ S, x < A) :
    let D := buildR1Data A S
    let N := S.length
    let L := r1L N
    let b := r1BlockSize A N
    let s1 := r1RankSuperSize A N
    let S1 := r1SelS1 N
    let S2 := r1SelS2 N
    let T1 := r1SelT1 N
    D.bits.length ≤
      (N / b + 2) * r1BlockWidth A N +
      A ^ b * b * bitWidth A +
      A ^ b * A * (2 * b + 1) * bitWidth b +
      A * (N / s1 + 1) * bitWidth N +
      A * (N / b + 1) * bitWidth s1 +
      A * r1PtrWidth A N +
      4 * (N / S1 + A) * r1PtrWidth A N +
      A * (N / T1) * S1 * bitWidth N +
      3 * (N / S1 + A) * L * bitWidth T1 +
      A * (N / b) * S2 * bitWidth T1 := by
  intro D N L b s1 S1 S2 T1
  have ⟨hL_pos, _, hb_pos, hK_pos, hs1_pos, hS2_pos, hS1_pos, hT1_pos⟩ := r1Params_pos A N
  have hspec := buildR1Data_spec A S
  -- Array lengths
  have hlen_raw : D.rawBlocks.length = N / b + 2 := by
    rw [hspec.2.2.1]; simp [r1NumBlocks_eq, N, b]
  have hlen_frA : D.frAccess.length = A ^ b * b := by
    rw [hspec.2.2.2.1, List.length_flatMap]
    simp only [List.length_map, List.length_range, List.map_const', sum_replicate_nat]; rfl
  have hlen_frR : D.frRank.length = A ^ b * A * (b + 1) := by
    rw [hspec.2.2.2.2.1, List.length_flatMap]
    have h1 : ∀ blk, ((List.range A).flatMap fun c ↦
        (List.range (r1BlockSize A S.length + 1)).map fun off ↦
          ((unpackBaseA A (r1BlockSize A S.length) blk).take off).count c).length =
        A * (b + 1) := by
      intro blk; rw [List.length_flatMap]
      simp only [List.length_map, List.length_range, List.map_const', sum_replicate_nat]; rfl
    simp only [h1, List.map_const', sum_replicate_nat, List.length_range]; ring
  have hlen_frS : D.frSelect.length = A ^ b * A * b := by
    rw [hspec.2.2.2.2.2.1, List.length_flatMap]
    have h1 : ∀ blk, ((List.range A).flatMap fun c ↦
        (List.range (r1BlockSize A S.length)).map fun r ↦
          strSelect (unpackBaseA A (r1BlockSize A S.length) blk) c r).length = A * b := by
      intro blk; rw [List.length_flatMap]
      simp only [List.length_map, List.length_range, List.map_const', sum_replicate_nat]; rfl
    simp only [h1, List.map_const', sum_replicate_nat, List.length_range]; ring
  have hlen_sr : D.superRank.length = A * (N / s1 + 1) := by
    rw [hspec.2.2.2.2.2.2.1, List.length_flatMap]
    simp only [List.length_map, List.length_range, List.map_const', sum_replicate_nat,
      r1NumRankSupers_eq, N, s1]
  have hlen_br : D.blockRank.length = A * (N / b + 1) := by
    rw [hspec.2.2.2.2.2.2.2.1, List.length_flatMap]
    simp only [List.length_map, List.length_range, List.map_const', sum_replicate_nat,
      r1NumBlocks_eq, N, b]
  have hlen_cb : D.cSuperBase.length = A := by
    rw [hspec.2.2.2.2.2.2.2.2.1]; simp
  have hsum_cnt : ((List.range A).map fun c ↦ S.count c).sum = N := sum_count_lt hS
  have hsum_sup : ((List.range A).map fun c ↦ r1NumSelSuper S c).sum ≤ N / S1 + A := by
    have hle : ∀ c, r1NumSelSuper S c ≤ S.count c / S1 + 1 := by
      intro c; rw [r1NumSelSuper_eq]; split_ifs
      · exact Nat.zero_le _
      · exact Nat.succ_le_succ (Nat.div_le_div_right (by omega))
    have h1 : ((List.range A).map fun c ↦ r1NumSelSuper S c).sum ≤
        ((List.range A).map fun c ↦ S.count c / S1 + 1).sum :=
      list_map_sum_le _ _ _ fun i _ ↦ hle i
    have hdiv_sum : ∀ l : List ℕ, (l.map fun c ↦ S.count c / S1).sum * S1 ≤
        (l.map fun c ↦ S.count c).sum := by
      intro l; induction l with
      | nil => simp
      | cons a as ih =>
        simp only [List.map_cons, List.sum_cons, Nat.add_mul]
        exact Nat.add_le_add (Nat.div_mul_le_self _ _) ih
    have h2 : ((List.range A).map fun c ↦ S.count c / S1).sum ≤ N / S1 :=
      (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [← hsum_cnt]; exact hdiv_sum (List.range A))
    have h3 : ((List.range A).map fun c ↦ S.count c / S1 + 1).sum =
        ((List.range A).map fun c ↦ S.count c / S1).sum + A := by
      clear * -
      have : ∀ l : List ℕ, (l.map fun c ↦ S.count c / S1 + 1).sum =
          (l.map fun c ↦ S.count c / S1).sum + l.length := by
        intro l; induction l with
        | nil => simp
        | cons a as ih => simp [ih]; omega
      rw [this (List.range A), List.length_range]
    omega
  have hlen_sd : D.superDir.length ≤ 4 * (N / S1 + A) := by
    rw [hspec.2.2.2.2.2.2.2.2.2.1, List.length_flatMap]
    have h1 : ∀ c, ((List.range (r1NumSelSuper S c)).flatMap
        (fun g ↦ r1SuperDirEntry A S c g)).length = 4 * r1NumSelSuper S c := by
      intro c; rw [List.length_flatMap]
      have h4 : ∀ g, (r1SuperDirEntry A S c g).length = 4 := by
        intro g; rw [r1SuperDirEntry_eq]; dsimp only; split_ifs <;> rfl
      simp only [h4, List.map_const', sum_replicate_nat, List.length_range, Nat.mul_comm]
    simp only [h1]
    have hmul : ∀ l : List ℕ, (l.map fun c ↦ 4 * r1NumSelSuper S c).sum =
        4 * (l.map fun c ↦ r1NumSelSuper S c).sum := by
      intro l; induction l with
      | nil => simp
      | cons a as ih => simp [ih]; ring
    rw [hmul]; exact Nat.mul_le_mul_left 4 hsum_sup
  have hlen_ls : D.longSuperArr.length ≤ A * (N / T1) * S1 := by
    rw [hspec.2.2.2.2.2.2.2.2.2.2.1, List.length_flatMap]
    have hperC : ∀ c, ((List.range (r1NumSelSuper S c)).flatMap
        (fun g ↦ r1LongSuperChunk S c g)).length ≤ (N / T1) * S1 := by
      intro c
      rw [List.length_flatMap]
      have h1 : ∀ g, (r1LongSuperChunk S c g).length ≤
          if r1IsLongSuper S c g then S1 else 0 := by
        intro g
        simp only [r1LongSuperChunk_eq, List.length_map, List.length_range, r1LongSuperLen_eq]
        split_ifs
        · exact Nat.min_le_right _ _
        · omega
      have h2 : ((List.range (r1NumSelSuper S c)).map
          fun g ↦ (r1LongSuperChunk S c g).length).sum ≤
          ((List.range (r1NumSelSuper S c)).countP (fun g ↦ r1IsLongSuper S c g)) * S1 := by
        have hstep : ∀ l : List ℕ, (l.map fun g ↦ (r1LongSuperChunk S c g).length).sum ≤
            l.countP (fun g ↦ r1IsLongSuper S c g) * S1 := by
          intro l; induction l with
          | nil => simp
          | cons a as ih =>
            simp only [List.map_cons, List.sum_cons, List.countP_cons]
            have ha := h1 a
            cases hca : r1IsLongSuper S c a
            · simp only [hca, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at ha ⊢; omega
            · simp only [hca, ↓reduceIte] at ha ⊢
              have : (as.countP (fun g ↦ r1IsLongSuper S c g) + 1) * S1 =
                  as.countP (fun g ↦ r1IsLongSuper S c g) * S1 + S1 := by ring
              omega
        exact hstep _
      have hcnt_le : (List.range (r1NumSelSuper S c)).countP (fun g ↦ r1IsLongSuper S c g) ≤
          N / T1 := by
        apply (Nat.le_div_iff_mul_le (by omega)).mpr
        have hstep : ∀ l : List ℕ, l.countP (fun g ↦ r1IsLongSuper S c g) * T1 ≤
            (l.map fun g ↦ r1SuperSpan S c g).sum := by
          intro l; induction l with
          | nil => simp
          | cons a as ih =>
            simp only [List.countP_cons, List.map_cons, List.sum_cons]
            cases h : r1IsLongSuper S c a
            · simp; omega
            · have hge : T1 ≤ r1SuperSpan S c a := of_decide_eq_true h
              simp only [↓reduceIte]
              have : (as.countP (fun g ↦ r1IsLongSuper S c g) + 1) * T1 =
                  as.countP (fun g ↦ r1IsLongSuper S c g) * T1 + T1 := by ring
              omega
        exact (hstep _).trans (sum_r1SuperSpan_le S c)
      exact h2.trans (Nat.mul_le_mul_right S1 hcnt_le)
    have hsum : ((List.range A).map fun c ↦ ((List.range (r1NumSelSuper S c)).flatMap
        (fun g ↦ r1LongSuperChunk S c g)).length).sum ≤
        ((List.range A).map fun _ ↦ (N / T1) * S1).sum :=
      list_map_sum_le _ _ _ fun i _ ↦ hperC i
    simp only [List.map_const', sum_replicate_nat, List.length_range] at hsum
    simpa [Nat.mul_assoc] using hsum
  have hlen_md : D.miniDir.length ≤ 3 * (N / S1 + A) * L := by
    rw [hspec.2.2.2.2.2.2.2.2.2.2.2.1, List.length_flatMap]
    have h1 : ∀ c, ((List.range (r1NumSelSuper S c)).flatMap
        (fun g ↦ r1SuperMiniDirChunk A S c g)).length ≤ 3 * r1NumSelSuper S c * L := by
      intro c; rw [List.length_flatMap]
      have hg : ∀ g, (r1SuperMiniDirChunk A S c g).length ≤ 3 * L := by
        intro g; rw [r1SuperMiniDirChunk_eq]; dsimp only; split_ifs
        · simp
        · rw [List.length_flatMap]
          have h3 : ∀ m', (let k0 := g * r1SelS1 S.length + m' * r1SelS2 S.length
              let relStart := if k0 < S.count c then
                strSelect S c k0 - strSelect S c (g * r1SelS1 S.length) else 0
              if r1IsLongMini A S c g m' = true then
                [relStart, 1, r1LocalLongMiniOff A S c g m']
              else [relStart, 0, 0]).length = 3 := by
            intro m'; dsimp only; split_ifs <;> rfl
          simp only [h3, List.map_const', sum_replicate_nat, List.length_range]
          dsimp only [L, N]; omega
      have hsum : ((List.range (r1NumSelSuper S c)).map fun g ↦
          (r1SuperMiniDirChunk A S c g).length).sum ≤
          ((List.range (r1NumSelSuper S c)).map fun _ ↦ 3 * L).sum :=
        list_map_sum_le _ _ _ fun i _ ↦ hg i
      simp only [List.map_const', sum_replicate_nat, List.length_range] at hsum
      have hring : r1NumSelSuper S c * (3 * L) = 3 * r1NumSelSuper S c * L := by ring
      omega
    have hsum : ((List.range A).map fun c ↦ ((List.range (r1NumSelSuper S c)).flatMap
        (fun g ↦ r1SuperMiniDirChunk A S c g)).length).sum ≤
        ((List.range A).map fun c ↦ 3 * r1NumSelSuper S c * L).sum :=
      list_map_sum_le _ _ _ fun i _ ↦ h1 i
    have hfac : ∀ l : List ℕ, (l.map fun c ↦ 3 * r1NumSelSuper S c * L).sum =
        3 * (l.map fun c ↦ r1NumSelSuper S c).sum * L := by
      intro l; induction l with
      | nil => simp
      | cons a as ih => simp [ih]; ring
    rw [hfac] at hsum
    exact hsum.trans (Nat.mul_le_mul_right L (Nat.mul_le_mul_left 3 hsum_sup))
  have hlen_lm : D.longMiniArr.length ≤ A * (N / b) * S2 := by
    rw [hspec.2.2.2.2.2.2.2.2.2.2.2.2.1, List.length_flatMap]
    have hperC : ∀ c, ((List.range (r1NumSelSuper S c)).flatMap
        (fun g ↦ r1SuperLongMiniChunk A S c g)).length ≤ (N / b) * S2 := by
      intro c; rw [List.length_flatMap]
      have h1 : ∀ g, (r1SuperLongMiniChunk A S c g).length ≤
          ((List.range L).countP (fun m ↦ r1IsLongMini A S c g m)) * S2 := by
        intro g; rw [r1SuperLongMiniChunk_eq]; dsimp only; split_ifs
        · simp
        · rw [List.length_flatMap]
          have hstep : ∀ l : List ℕ, (l.map fun m ↦ ((List.range (r1LongMiniLen A S c g m)).map
              fun r ↦ strSelect S c (g * S1 + m * S2 + r) - strSelect S c (g * S1)).length).sum ≤
              l.countP (fun m ↦ r1IsLongMini A S c g m) * S2 := by
            intro l; induction l with
            | nil => simp
            | cons a as ih =>
              simp only [List.map_cons, List.sum_cons, List.countP_cons, List.length_map,
                List.length_range]
              have ha : r1LongMiniLen A S c g a ≤ if r1IsLongMini A S c g a then S2 else 0 := by
                rw [r1LongMiniLen_eq]; dsimp only; split_ifs
                · exact Nat.min_le_right _ _
                · omega
              cases hca : r1IsLongMini A S c g a
              · simp only [hca, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at ha ⊢
                have hzero : r1LongMiniLen A S c g a = 0 := by omega
                have hih : (as.map fun m ↦ r1LongMiniLen A S c g m).sum ≤
                    as.countP (fun m ↦ r1IsLongMini A S c g m) * S2 := by
                  simpa only [List.length_map, List.length_range] using ih
                omega
              · simp only [hca, ↓reduceIte] at ha ⊢
                have hih : (as.map fun m ↦ r1LongMiniLen A S c g m).sum ≤
                    as.countP (fun m ↦ r1IsLongMini A S c g m) * S2 := by
                  simpa only [List.length_map, List.length_range] using ih
                have : (as.countP (fun m ↦ r1IsLongMini A S c g m) + 1) * S2 =
                    as.countP (fun m ↦ r1IsLongMini A S c g m) * S2 + S2 := by ring
                omega
          exact hstep (List.range L)
      have hcnt_le : ((List.range (r1NumSelSuper S c)).map fun g ↦
          (List.range L).countP (fun m ↦ r1IsLongMini A S c g m)).sum ≤ N / b := by
        apply (Nat.le_div_iff_mul_le (by omega)).mpr
        have hstep_m : ∀ g (l : List ℕ), l.countP (fun m ↦ r1IsLongMini A S c g m) * b ≤
            (l.map fun m ↦ r1MiniSpan S c g m).sum := by
          intro g l; induction l with
          | nil => simp
          | cons a as ih =>
            simp only [List.countP_cons, List.map_cons, List.sum_cons]
            cases h : r1IsLongMini A S c g a
            · simp; omega
            · have hge : b ≤ r1MiniSpan S c g a := of_decide_eq_true h
              simp only [↓reduceIte]
              have : (as.countP (fun m ↦ r1IsLongMini A S c g m) + 1) * b =
                  as.countP (fun m ↦ r1IsLongMini A S c g m) * b + b := by ring
              omega
        have hstep_g : ∀ l : List ℕ, (l.map fun g ↦
            (List.range L).countP (fun m ↦ r1IsLongMini A S c g m)).sum * b ≤
            (l.map fun g ↦ ((List.range L).map fun m ↦ r1MiniSpan S c g m).sum).sum := by
          intro l; induction l with
          | nil => simp
          | cons a as ih =>
            simp only [List.map_cons, List.sum_cons, Nat.add_mul]
            exact Nat.add_le_add (hstep_m a (List.range L)) ih
        exact (hstep_g _).trans (sum_r1MiniSpan_le S c)
      have hsum : ((List.range (r1NumSelSuper S c)).map fun g ↦
          (r1SuperLongMiniChunk A S c g).length).sum ≤
          ((List.range (r1NumSelSuper S c)).map fun g ↦
            (List.range L).countP (fun m ↦ r1IsLongMini A S c g m) * S2).sum :=
        list_map_sum_le _ _ _ fun i _ ↦ h1 i
      have hfac : ∀ l : List ℕ, (l.map fun g ↦
          (List.range L).countP (fun m ↦ r1IsLongMini A S c g m) * S2).sum =
          (l.map fun g ↦ (List.range L).countP (fun m ↦ r1IsLongMini A S c g m)).sum * S2 := by
        intro l; induction l with
        | nil => simp
        | cons a as ih => simp [ih]; ring
      rw [hfac] at hsum
      exact hsum.trans (Nat.mul_le_mul_right S2 hcnt_le)
    have hsum : ((List.range A).map fun c ↦ ((List.range (r1NumSelSuper S c)).flatMap
        (fun g ↦ r1SuperLongMiniChunk A S c g)).length).sum ≤
        ((List.range A).map fun _ ↦ (N / b) * S2).sum :=
      list_map_sum_le _ _ _ fun i _ ↦ hperC i
    simp only [List.map_const', sum_replicate_nat, List.length_range] at hsum
    simpa [Nat.mul_assoc] using hsum
  -- Combine all 11 encoded lengths.
  rw [hspec.2.2.2.2.2.2.2.2.2.2.2.2.2]
  simp only [List.length_append, length_encodeArray]
  have hfr_comb : A ^ b * A * (b + 1) * bitWidth b + A ^ b * A * b * bitWidth b =
      A ^ b * A * (2 * b + 1) * bitWidth b := by ring
  have hsd_b := Nat.mul_le_mul_right (r1PtrWidth A N) hlen_sd
  have hls_b := Nat.mul_le_mul_right (bitWidth N) hlen_ls
  have hmd_b := Nat.mul_le_mul_right (bitWidth T1) hlen_md
  have hlm_b := Nat.mul_le_mul_right (bitWidth T1) hlen_lm
  change D.rawBlocks.length * r1BlockWidth A N + D.frAccess.length * bitWidth A +
      D.frRank.length * bitWidth b + D.frSelect.length * bitWidth b +
      D.superRank.length * bitWidth N + D.blockRank.length * bitWidth s1 +
      D.cSuperBase.length * r1PtrWidth A N + D.superDir.length * r1PtrWidth A N +
      D.longSuperArr.length * bitWidth N + D.miniDir.length * bitWidth T1 +
      D.longMiniArr.length * bitWidth T1 ≤ _
  rw [hlen_raw, hlen_frA, hlen_frR, hlen_frS, hlen_sr, hlen_br, hlen_cb]
  omega

/-- Lower bound: the packed Regime 1 bitstring always has length `≥ S.length`. -/
theorem r1_length_le_bits {A : ℕ} {S : List ℕ} (hA : 2 ≤ A) :
    S.length ≤ (buildR1Data A S).bits.length := by
  set N := S.length; set b := r1BlockSize A N; set wBlk := r1BlockWidth A N
  have hb_pos : 1 ≤ b := (r1Params_pos A N).2.2.1
  have hdiv := Nat.div_add_mod N b
  have hmod := Nat.mod_lt N (by omega : 0 < b)
  rw [Nat.mul_comm] at hdiv
  have h2 : (N / b + 1) * b = N / b * b + b := by ring
  have hraw_len : (buildR1Data A S).rawBlocks.length = N / b + 2 := by
    rw [(buildR1Data_spec A S).2.2.1]; simp [r1NumBlocks_eq, N, b]
  have hbits_ge : (buildR1Data A S).rawBlocks.length * wBlk ≤ (buildR1Data A S).bits.length := by
    rw [(buildR1Data_spec A S).2.2.2.2.2.2.2.2.2.2.2.2.2]
    simp only [List.length_append, length_encodeArray]
    change (buildR1Data A S).rawBlocks.length * r1BlockWidth A S.length ≤ _
    omega
  have hbw_ge : b ≤ wBlk := by
    have hbw_eq : wBlk = Nat.log 2 (A ^ b - 1) + 1 := by
      dsimp only [wBlk]; rw [r1BlockWidth_eq, bitWidth_eq]
    have hAb : 2 ^ b ≤ A ^ b := Nat.pow_le_pow_left hA b
    have h1' : 2 ^ (b - 1) ≤ A ^ b - 1 := by
      have h2p : 2 ^ b = 2 * 2 ^ (b - 1) := by
        cases hb' : b with
        | zero => omega
        | succ m => simp only [Nat.add_sub_cancel, pow_succ]; ring
      have hpos : 1 ≤ 2 ^ (b - 1) := Nat.one_le_two_pow
      omega
    have hlog : b - 1 ≤ Nat.log 2 (A ^ b - 1) :=
      (Nat.le_log_iff_pow_le (by omega)
        (by have := Nat.one_le_two_pow (n := b - 1); omega)).mpr h1'
    omega
  have h3 : (N / b + 1) * b ≤ (buildR1Data A S).rawBlocks.length * wBlk := by
    rw [hraw_len]; exact Nat.mul_le_mul (by omega) hbw_ge
  omega

/-- Real-valued leading-term bound on `r1BlockWidth`: `wBlk ≤ b * log₂ A + 1`. -/
theorem r1BlockWidth_le_real {A N : ℕ} (hA : 2 ≤ A) :
    (r1BlockWidth A N : ℝ) ≤ (r1BlockSize A N : ℝ) * Real.logb 2 A + 1 := by
  set b := r1BlockSize A N
  have hb : 1 ≤ b := (r1Params_pos A N).2.2.1
  have hAb : 2 ≤ A ^ b := by
    calc 2 ≤ A := hA
      _ = A ^ 1 := (pow_one A).symm
      _ ≤ A ^ b := Nat.pow_le_pow_right (by omega) hb
  have hpos : 0 < A ^ b - 1 := by omega
  have hbw : r1BlockWidth A N = Nat.log 2 (A ^ b - 1) + 1 := by
    dsimp only [r1BlockWidth]; rw [bitWidth_eq]
  rw [hbw, Nat.cast_add, Nat.cast_one]
  have hpow : (2 : ℝ) ^ (Nat.log 2 (A ^ b - 1)) ≤ (A : ℝ) ^ b := by
    have hnat : 2 ^ Nat.log 2 (A ^ b - 1) ≤ A ^ b :=
      (Nat.pow_log_le_self 2 (by omega)).trans (by omega)
    exact_mod_cast hnat
  have hlog : (Nat.log 2 (A ^ b - 1) : ℝ) ≤ (b : ℝ) * Real.logb 2 A := by
    have hle := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hpow
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one, Real.logb_pow] at hle
    exact hle
  linarith

end

end Papers.arxiv_2311_02427
