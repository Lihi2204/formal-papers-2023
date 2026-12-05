module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hiroto Fujimaru, Yuto Nakashima, Shunsuke
   Inenaga, "Tight bounds for the sensitivity of CDAWGs with left-end edits", arXiv:2303.01726,
   https://arxiv.org/abs/2303.01726. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_01726.LowerBounds
public import Papers.arxiv_2303_01726.Insertion
public import Papers.arxiv_2303_01726.Deletion
public import Papers.arxiv_2303_01726.Substitution

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Fintype.Card
import Mathlib.Order.Interval.Finset.Nat

/-!
# Quadratic Lower Bound for Leftward Online CDAWG Construction (Section 6)

This module formalizes Section 6 (Theorem 7, `theo:lowerbound_leftonline`, and Remark 1) of
Fujimaru, Nakashima, and Inenaga (`arXiv:2303.01726`), together with concrete non-vacuity
witnesses on finite alphabets.

## Main definitions

- `leftOnlineWord`: the family $T_m = (ab)^{2m} c a b (ab)^{2m} d$
  (`altWord a b c 0 (2*m) (2*m+1) [d]`).
- `leftOnlineSuffix`: the intermediate suffixes $T_{k,m} = (ab)^{m+k} c a b (ab)^{2m} d$.
- `leftOnlineEdgeWork`: sum of per-step CDAWG edge-count changes
  $\sum_{i=0}^{|T|-1} |\mathsf{e}(T[i..n]) - \mathsf{e}(T[i+1..n])|$.
- `leftOnlineEdgeUpdates`: sum of per-step symmetric-difference edge updates
  $\sum_{i=0}^{|T|-1} (|\mathsf{E}_{i} \setminus \mathsf{E}_{i+1}| +
  |\mathsf{E}_{i+1} \setminus \mathsf{E}_{i}|)$.

## Main results

- `cdawgSize_leftOnlineSuffix`: $\mathsf{e}(T_{k,m}) = 5m + k + 4$ for $0 \le k \le m$.
- `cdawgSize_cons_b_leftOnlineSuffix`: $\mathsf{e}(b T_{k,m}) = 8m + 4k + 7$ for $0 \le k < m$.
- `leftOnlineEdgeWork_le_updates`: edge-count change work lower-bounds total edge additions and
  deletions.
- `lowerbound_leftonline` and `exists_leftOnline_quadratic` (Theorem 7,
  `theo:lowerbound_leftonline`, `main.tex:796-800`): for all $m \ge 1$, $|T_m| = 8m + 4$,
  $9m^2 + 2m \le \text{leftOnlineEdgeWork}(T_m) \le \text{leftOnlineEdgeUpdates}(T_m)$, and
  $|T_m|^2 \le 16 \cdot \text{leftOnlineEdgeWork}(T_m)$ (hence $\Omega(n^2)$ work even with a
  unique end-marker $d$, Remark 1).
- Concrete non-vacuity witnesses (`witness_figure1_cdawg`, `witness_sensitivity_bounds_fin3`,
  `witness_leftonline_fin4`).
-/

public section

namespace Papers.arxiv_2303_01726

section LeftOnlineConstruction

variable {α : Type*}

/-- The Section 6 lower-bound string $T_m = (ab)^{2m} c ab (ab)^{2m} d$
(note $ab (ab)^{2m} = (ab)^{2m+1}$). -/
@[expose] def leftOnlineWord (a b c d : α) (m : ℕ) : List α :=
  altWord a b c 0 (2 * m) (2 * m + 1) [d]

/-- The intermediate suffix $T_{k,m} = (ab)^{m+k} c ab (ab)^{2m} d$ (`0 ≤ k ≤ m`). -/
@[expose] def leftOnlineSuffix (a b c d : α) (k m : ℕ) : List α :=
  altWord a b c 0 (m + k) (2 * m + 1) [d]

/-- Total per-step CDAWG edge-count change across leftward online construction of `T`:
`∑ i ∈ range |T|, |e(T.drop i) - e(T.drop (i + 1))|`. -/
def leftOnlineEdgeWork [DecidableEq α] (T : List α) : ℕ :=
  ∑ i ∈ Finset.range T.length,
    Int.natAbs ((cdawgSize (T.drop i) : ℤ) - (cdawgSize (T.drop (i + 1)) : ℤ))

/-- Total per-step CDAWG edge additions and removals across leftward online construction of `T`:
`∑ i ∈ range |T|, (|E(T.drop i) \ E(T.drop (i+1))| + |E(T.drop (i+1)) \ E(T.drop i)|)`. -/
def leftOnlineEdgeUpdates [DecidableEq α] (T : List α) : ℕ :=
  ∑ i ∈ Finset.range T.length,
    ((cdawgEdges (T.drop i) \ cdawgEdges (T.drop (i + 1))).card +
      (cdawgEdges (T.drop (i + 1)) \ cdawgEdges (T.drop i)).card)

/-- Length of `leftOnlineWord a b c d m` is `8 * m + 4`. -/
theorem length_leftOnlineWord (a b c d : α) (m : ℕ) :
    (leftOnlineWord a b c d m).length = 8 * m + 4 := by
  unfold leftOnlineWord
  rw [length_altWord]
  simp
  omega

/-- `leftOnlineWord a b c d m` ends with the unique terminal symbol `d`. -/
theorem getLast?_leftOnlineWord (a b c d : α) (m : ℕ) :
    (leftOnlineWord a b c d m).getLast? = some d := by
  unfold leftOnlineWord
  rw [altWord_eq, List.getLast?_concat]

/-- `leftOnlineSuffix a b c d k m` equals `(leftOnlineWord a b c d m).drop (2 * (m - k))`
for `k ≤ m`. -/
theorem drop_leftOnlineWord_even (a b c d : α) {k m : ℕ} (hkm : k ≤ m) :
    (leftOnlineWord a b c d m).drop (2 * (m - k)) = leftOnlineSuffix a b c d k m := by
  unfold leftOnlineWord leftOnlineSuffix
  rw [altWord_eq, altWord_eq]
  have hadd : (m - k) + (m + k) = 2 * m := by omega
  have hsplit : abPow a b (2 * m) = abPow a b (m - k) ++ abPow a b (m + k) := by
    rw [← abPow_add, hadd]
  simp only [List.replicate_zero, List.nil_append]
  rw [hsplit]
  have hrew : abPow a b (m - k) ++ abPow a b (m + k) ++ [c] ++ abPow a b (2 * m + 1) ++ [d] =
      abPow a b (m - k) ++ (abPow a b (m + k) ++ [c] ++ abPow a b (2 * m + 1) ++ [d]) := by
    simp [List.append_assoc]
  rw [hrew]
  exact List.drop_left' (by simp)

/-- `b :: leftOnlineSuffix a b c d k m` equals
`(leftOnlineWord a b c d m).drop (2 * (m - k) - 1)` for `k < m`. -/
theorem drop_leftOnlineWord_odd (a b c d : α) {k m : ℕ} (hkm : k < m) :
    (leftOnlineWord a b c d m).drop (2 * (m - k) - 1) =
      b :: leftOnlineSuffix a b c d k m := by
  unfold leftOnlineWord leftOnlineSuffix
  rw [altWord_eq, altWord_eq]
  have hadd : (m - k - 1) + 1 + (m + k) = 2 * m := by omega
  have hsplit : abPow a b (2 * m) =
      (abPow a b (m - k - 1) ++ [a]) ++ (b :: abPow a b (m + k)) := by
    rw [← hadd, abPow_add, abPow_add]
    simp [List.append_assoc]
  simp only [List.replicate_zero, List.nil_append]
  rw [hsplit]
  have hrew : (abPow a b (m - k - 1) ++ [a]) ++ (b :: abPow a b (m + k)) ++ [c] ++
      abPow a b (2 * m + 1) ++ [d] =
      (abPow a b (m - k - 1) ++ [a]) ++
        (b :: (abPow a b (m + k) ++ [c] ++ abPow a b (2 * m + 1) ++ [d])) := by
    simp [List.append_assoc]
  rw [hrew]
  exact List.drop_left' (by simp; omega)

/-- For any two finite sets `A` and `B`, `|(|A| - |B|)| ≤ |A \ B| + |B \ A|`. -/
private theorem natAbs_card_sub_le_sdiff_add_sdiff {β : Type*} [DecidableEq β] (A B : Finset β) :
    Int.natAbs ((A.card : ℤ) - (B.card : ℤ)) ≤ (A \ B).card + (B \ A).card := by
  have hA : (A \ B).card + (A ∩ B).card = A.card := Finset.card_sdiff_add_card_inter A B
  have hB : (B \ A).card + (B ∩ A).card = B.card := Finset.card_sdiff_add_card_inter B A
  have hinter : (A ∩ B).card = (B ∩ A).card := by rw [Finset.inter_comm]
  omega

/-- Edge-count change work always lower-bounds the total number of CDAWG edge additions and
removals performed across leftward online updates. -/
theorem leftOnlineEdgeWork_le_updates [DecidableEq α] (T : List α) :
    leftOnlineEdgeWork T ≤ leftOnlineEdgeUpdates T := by
  unfold leftOnlineEdgeWork leftOnlineEdgeUpdates
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [cdawgSize_eq_card_cdawgEdges, cdawgSize_eq_card_cdawgEdges]
  exact natAbs_card_sub_le_sdiff_add_sdiff
    (cdawgEdges (T.drop i)) (cdawgEdges (T.drop (i + 1)))

/-- Helper: in `altWord a b c 1 p q [d]` (`p < q`, `a, b, c, d` distinct), `b :: abPow a b i`
is NOT maximal whenever `p < i`. -/
private theorem not_mem_maximal_cons_b_of_gt_p [DecidableEq α] {a b c d : α}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hda : d ≠ a) (hdb : d ≠ b)
    {p q i : ℕ} (hpi : p < i) :
    (b :: abPow a b i) ∉ maximalSubstrings (altWord a b c 1 p q [d]) := by
  intro hu
  have hc_not : c ∉ b :: abPow a b i := by
    simp only [List.mem_cons, not_or]
    refine ⟨hbc.symm, fun hc ↦ ?_⟩
    rcases mem_abPow hc with h | h <;> [exact hac h.symm; exact hbc h.symm]
  have hd_not : d ∉ b :: abPow a b i := by
    simp only [List.mem_cons, not_or]
    refine ⟨hdb, fun hd ↦ ?_⟩
    rcases mem_abPow hd with h | h <;> [exact hda h; exact hdb h]
  rcases (mem_leftMaximal_iff.mp (mem_maximalSubstrings.mp hu).1).2 with hpref | htwo
  · rcases hpref with ⟨s, hs⟩
    have hc_idx : (altWord a b c 1 p q [d])[1 + 2 * p]? = some c :=
      getElem?_altWord_c a b c 1 p q [d]
    rw [← hs, List.getElem?_append_left (by simp; omega)] at hc_idx
    exact hc_not (List.mem_of_getElem? hc_idx)
  · have hsub : leftExts (b :: abPow a b i) (altWord a b c 1 p q [d]) ⊆ {a} := by
      intro x hx
      simp only [Finset.mem_singleton]
      rcases mem_leftExts.mp hx with ⟨p', s', hW⟩
      have hlen_ge : 1 + 2 * p + 1 ≤ p'.length + 1 := by
        by_contra hlt
        have hlt' : p'.length + 1 ≤ 1 + 2 * p := by omega
        have hc_idx : (altWord a b c 1 p q [d])[1 + 2 * p]? = some c :=
          getElem?_altWord_c a b c 1 p q [d]
        rw [← hW] at hc_idx
        have hrew : p' ++ (x :: b :: abPow a b i) ++ s' =
            (p' ++ [x]) ++ (b :: abPow a b i) ++ s' := by simp [List.append_assoc]
        rw [hrew, List.append_assoc, List.getElem?_append_right (by simp; omega),
          List.getElem?_append_left (by simp; omega)] at hc_idx
        exact hc_not (List.mem_of_getElem? hc_idx)
      have hb_idx : (altWord a b c 1 p q [d])[p'.length + 1]? = some b := by
        rw [← hW, List.append_assoc, List.getElem?_append_right (by omega)]
        have : p'.length + 1 - p'.length = 1 := by omega
        simp [this]
      by_cases hpeq : p'.length = 1 + 2 * p
      · exfalso
        have hqpos : 1 ≤ q := by
          by_contra hq0
          have hqz : q = 0 := by omega
          subst hqz
          rw [altWord_eq] at hb_idx
          have hrew : List.replicate 1 b ++ abPow a b p ++ [c] ++ abPow a b 0 ++ [d] =
              (List.replicate 1 b ++ abPow a b p ++ [c]) ++ [d] := by simp [List.append_assoc]
          rw [hpeq, hrew, List.getElem?_append_right (by simp; omega)] at hb_idx
          have hsub0 : 1 + 2 * p + 1 - (List.replicate 1 b ++ abPow a b p ++ [c]).length = 0 := by
            simp; omega
          rw [hsub0] at hb_idx
          exact hdb (Option.some.inj hb_idx)
        rcases q with _ | q'
        · omega
        · rw [altWord_eq] at hb_idx
          have hrew : List.replicate 1 b ++ abPow a b p ++ [c] ++ abPow a b (q' + 1) ++ [d] =
              (List.replicate 1 b ++ abPow a b p ++ [c]) ++ (abPow a b (q' + 1) ++ [d]) := by
            simp [List.append_assoc]
          rw [hpeq, hrew, List.getElem?_append_right (by simp; omega)] at hb_idx
          have hsub0 : 1 + 2 * p + 1 - (List.replicate 1 b ++ abPow a b p ++ [c]).length = 0 := by
            simp; omega
          rw [hsub0] at hb_idx
          exact hab (Option.some.inj (by simpa using hb_idx))
      · have hpge : 1 + 2 * p + 1 ≤ p'.length := by omega
        have hlt_q : p'.length + 1 < 1 + 2 * p + 1 + 2 * q := by
          by_contra hge
          rw [altWord_eq] at hb_idx
          have hrew : List.replicate 1 b ++ abPow a b p ++ [c] ++ abPow a b q ++ [d] =
              (List.replicate 1 b ++ abPow a b p ++ [c] ++ abPow a b q) ++ [d] := by
            simp [List.append_assoc]
          rw [hrew, List.getElem?_append_right (by simp; omega)] at hb_idx
          have hbd : b = d := List.mem_singleton.mp (List.mem_of_getElem? hb_idx)
          exact hdb hbd.symm
        have hdropR : (altWord a b c 1 p q [d]).drop (1 + 2 * p + 1) = abPow a b q ++ [d] :=
          drop_c_altWord a b c 1 p q [d]
        have hsplit : ((p'.drop (1 + 2 * p + 1) ++ [x]) ++ [b]) ++ (abPow a b i ++ s') =
            abPow a b q ++ [d] := by
          have hdr := congrArg (List.drop (1 + 2 * p + 1)) hW
          rw [hdropR, List.append_assoc, List.drop_append_of_le_length hpge] at hdr
          simpa [List.append_assoc] using hdr
        have htk := congrArg (List.take (2 * q)) hsplit
        have htkR : (abPow a b q ++ [d]).take (2 * q) = abPow a b q := List.take_left' (by simp)
        have hle : ((p'.drop (1 + 2 * p + 1) ++ [x]) ++ [b]).length ≤ 2 * q := by simp; omega
        rw [htkR, List.take_append, List.take_of_length_le hle] at htk
        obtain ⟨q', hq'⟩ := prev_eq_a_of_abPow_split hab htk
        exact Option.some.inj (by simpa using congrArg List.getLast? hq')
    have hle1 : (leftExts (b :: abPow a b i) (altWord a b c 1 p q [d])).card ≤ 1 := by
      simpa using Finset.card_le_card hsub
    omega

/-- Helper: `leftExts (abPow a b i) (altWord a b c r p (2 * m + 1) [d])` contains `b` and `c`
for every `1 ≤ i ≤ 2 * m` (uniformly across `r` and `p`). -/
private theorem bc_subset_leftExts_abPow [DecidableEq α] (a b c d : α)
    {r p m i : ℕ} (hi : i ≤ 2 * m) :
    ({b, c} : Finset α) ⊆ leftExts (abPow a b i) (altWord a b c r p (2 * m + 1) [d]) := by
  intro z hz
  simp only [Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with hzb | hzc
  · subst z
    rw [mem_leftExts]
    rcases abPow_isPrefix_abPow a b (show i + 1 ≤ 2 * m + 1 by omega) with ⟨s, hs⟩
    refine ⟨List.replicate r b ++ abPow a b p ++ [c, a], s ++ [d], ?_⟩
    rw [altWord_eq]
    rw [← hs]
    simp [List.append_assoc]
  · subst z
    rw [mem_leftExts]
    rcases abPow_isPrefix_abPow a b (show i ≤ 2 * m + 1 by omega) with ⟨s, hs⟩
    refine ⟨List.replicate r b ++ abPow a b p, s ++ [d], ?_⟩
    rw [altWord_eq]
    rw [← hs]
    simp [List.append_assoc]

/-- Exact CDAWG size of `T_{k,m} = (ab)^{m+k} c (ab)^{2m+1} d` (`1 ≤ m`, `k ≤ m`):
`e(T_{k,m}) = 5m + k + 4` (`main.tex:827`). -/
theorem cdawgSize_leftOnlineSuffix [DecidableEq α] {a b c d : α}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hda : d ≠ a) (hdb : d ≠ b) (hdc : d ≠ c)
    {k m : ℕ} (hm : 1 ≤ m) (hkm : k ≤ m) :
    cdawgSize (leftOnlineSuffix a b c d k m) = 5 * m + k + 4 := by
  let W := leftOnlineSuffix a b c d k m
  have ht : ([d] : List α) = [] ∨ ∃ x, x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ ([d] : List α) = [x] :=
    Or.inr ⟨d, hda, hdb, hdc, rfl⟩
  have hM : maximalSubstrings W =
      insert [] (insert W ((Finset.Icc 1 (2 * m)).image (abPow a b))) := by
    ext u
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_Icc]
    constructor
    · intro hu
      by_cases hu0 : u = []
      · exact Or.inl hu0
      · by_cases huW : u = W
        · exact Or.inr (Or.inl huW)
        · right; right
          rcases mem_maximal_altWord_forms hab hac hbc (by omega) ht hu hu0 huW with
            ⟨i, hi, rfl⟩ | ⟨i, rfl⟩
          · refine ⟨i, ⟨hi, ?_⟩, rfl⟩
            by_contra hgt
            exact not_mem_maximal_abPow_of_gt hab hac hbc ht hi
              (Or.inl ⟨by omega, by omega⟩) hu
          · exact (not_mem_maximal_cons_b_of_r_zero hab hbc (by simp [hdb.symm]) hu).elim
    · rintro (rfl | rfl | ⟨i, ⟨hi1, hi2m⟩, rfl⟩)
      · exact nil_mem_maximalSubstrings W
      · exact self_mem_maximalSubstrings W
      · have hinf : abPow a b i <:+: W := by
          rcases abPow_isPrefix_abPow a b (show i ≤ 2 * m + 1 by omega) with ⟨s, hs⟩
          exact ⟨abPow a b (m + k) ++ [c], s ++ [d], by
            unfold W leftOnlineSuffix; rw [altWord_eq]; rw [← hs]; simp [List.append_assoc]⟩
        rw [mem_maximalSubstrings, mem_leftMaximal_iff, mem_rightMaximal_iff]
        refine ⟨⟨hinf, Or.inr ?_⟩, ⟨hinf, Or.inr ?_⟩⟩
        · dsimp only [W, leftOnlineSuffix]
          simpa [Finset.card_pair hbc] using
            Finset.card_le_card (bc_subset_leftExts_abPow a b c d (r := 0) (p := m + k) hi2m)
        · have ha_in : a ∈ rightExts (abPow a b i) W := by
            rw [mem_rightExts]
            rcases abPow_append_a_isPrefix_abPow a b (show i < 2 * m + 1 by omega) with ⟨s, hs⟩
            exact ⟨abPow a b (m + k) ++ [c], s ++ [d], by
              unfold W leftOnlineSuffix; rw [altWord_eq]; rw [← hs]; simp [List.append_assoc]⟩
          have hd_in : d ∈ rightExts (abPow a b i) W := by
            rw [mem_rightExts]
            rcases abPow_isSuffix_abPow a b (show i ≤ 2 * m + 1 by omega) with ⟨p', hp'⟩
            exact ⟨abPow a b (m + k) ++ [c] ++ p', [], by
              unfold W leftOnlineSuffix; rw [altWord_eq]; rw [← hp']; simp [List.append_assoc]⟩
          have hsub : ({a, d} : Finset α) ⊆ rightExts (abPow a b i) W := by
            intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl <;> assumption
          simpa [Finset.card_pair hda.symm] using Finset.card_le_card hsub
  have hd_lo : ∀ i ∈ Finset.Icc 1 (m + k), outDegree W (abPow a b i) = 3 := by
    intro i hi
    rcases Finset.mem_Icc.mp hi with ⟨hi1, hip⟩
    rw [outDegree_eq_card_rightExts]
    have hre : rightExts (abPow a b i) W = {a, c, d} := by
      ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hx
        rcases mem_rightExts_abPow_altWord hab hac hbc (by omega) hi1 ht hx with
          ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨hxd, _⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (List.mem_singleton.mp hxd))
      · rintro (hxa | hxc | hxd)
        · subst x
          rw [mem_rightExts]
          rcases abPow_append_a_isPrefix_abPow a b (show i < 2 * m + 1 by omega) with ⟨s, hs⟩
          exact ⟨abPow a b (m + k) ++ [c], s ++ [d], by
            unfold W leftOnlineSuffix; rw [altWord_eq]; rw [← hs]; simp [List.append_assoc]⟩
        · subst x
          rw [mem_rightExts]
          rcases abPow_isSuffix_abPow a b hip with ⟨p', hp'⟩
          exact ⟨p', abPow a b (2 * m + 1) ++ [d], by
            unfold W leftOnlineSuffix; rw [altWord_eq]; rw [← hp']; simp [List.append_assoc]⟩
        · subst x
          rw [mem_rightExts]
          rcases abPow_isSuffix_abPow a b (show i ≤ 2 * m + 1 by omega) with ⟨p', hp'⟩
          exact ⟨abPow a b (m + k) ++ [c] ++ p', [], by
            unfold W leftOnlineSuffix; rw [altWord_eq]; rw [← hp']; simp [List.append_assoc]⟩
    rw [hre, Finset.card_insert_of_notMem (by simp [hac, hda.symm]), Finset.card_pair hdc.symm]
  have hd_hi : ∀ i ∈ Finset.Icc (m + k + 1) (2 * m), outDegree W (abPow a b i) = 2 := by
    intro i hi
    rcases Finset.mem_Icc.mp hi with ⟨hlo, hhi⟩
    rw [outDegree_eq_card_rightExts]
    have hre : rightExts (abPow a b i) W = {a, d} := by
      ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hx
        rcases mem_rightExts_abPow_altWord hab hac hbc (by omega) (by omega) ht hx with
          ⟨rfl, _⟩ | ⟨_, hle⟩ | ⟨hxd, _⟩
        · exact Or.inl rfl
        · omega
        · exact Or.inr (List.mem_singleton.mp hxd)
      · rintro (hxa | hxd)
        · subst x
          rw [mem_rightExts]
          rcases abPow_append_a_isPrefix_abPow a b (show i < 2 * m + 1 by omega) with ⟨s, hs⟩
          exact ⟨abPow a b (m + k) ++ [c], s ++ [d], by
            unfold W leftOnlineSuffix; rw [altWord_eq]; rw [← hs]; simp [List.append_assoc]⟩
        · subst x
          rw [mem_rightExts]
          rcases abPow_isSuffix_abPow a b (show i ≤ 2 * m + 1 by omega) with ⟨p', hp'⟩
          exact ⟨abPow a b (m + k) ++ [c] ++ p', [], by
            unfold W leftOnlineSuffix; rw [altWord_eq]; rw [← hp']; simp [List.append_assoc]⟩
    rw [hre, Finset.card_pair hda.symm]
  have hnil_not : [] ∉ insert W ((Finset.Icc 1 (2 * m)).image (abPow a b)) := by
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_Icc, not_or, not_exists, not_and]
    refine ⟨?_, fun i hi heq ↦ ?_⟩
    · intro h; have := congrArg List.length h
      dsimp only [W, leftOnlineSuffix] at this
      rw [length_altWord] at this; simp at this
    · have := congrArg List.length heq; simp at this; omega
  have hW_not : W ∉ (Finset.Icc 1 (2 * m)).image (abPow a b) := by
    simp only [Finset.mem_image, Finset.mem_Icc, not_exists, not_and]
    intro i _ heq
    have hc_in : c ∈ W := by unfold W leftOnlineSuffix; rw [altWord_eq]; simp
    rw [← heq] at hc_in
    rcases mem_abPow hc_in with h | h <;> [exact hac h.symm; exact hbc h.symm]
  have hnil_deg : outDegree W [] = 4 :=
    outDegree_nil_altWord_singleton hab hac hbc hda hdb hdc (by omega)
  rw [cdawgSize_eq_sum_outDegree, hM, Finset.sum_insert hnil_not, Finset.sum_insert hW_not,
    hnil_deg, outDegree_self, zero_add, Finset.sum_image]
  · have hsplit : Finset.Icc 1 (2 * m) = Finset.Icc 1 (m + k) ∪ Finset.Icc (m + k + 1) (2 * m) := by
      ext j; simp only [Finset.mem_union, Finset.mem_Icc]; omega
    have hdisj : Disjoint (Finset.Icc 1 (m + k)) (Finset.Icc (m + k + 1) (2 * m)) := by
      rw [Finset.disjoint_left]; intro j hj1 hj2
      simp only [Finset.mem_Icc] at hj1 hj2; omega
    rw [hsplit, Finset.sum_union hdisj, Finset.sum_congr rfl hd_lo, Finset.sum_congr rfl hd_hi,
      Finset.sum_const_nat (fun _ _ ↦ rfl), Finset.sum_const_nat (fun _ _ ↦ rfl),
      Nat.card_Icc, Nat.card_Icc]
    omega
  · intro i _ j _ heq
    have := congrArg List.length heq; simp at this; omega

/-- Exact CDAWG size of `b :: T_{k,m} = b (ab)^{m+k} c (ab)^{2m+1} d` (`1 ≤ m`, `k < m`):
`e(b :: T_{k,m}) = 8m + 4k + 7` (`main.tex:841`). -/
theorem cdawgSize_cons_b_leftOnlineSuffix [DecidableEq α] {a b c d : α}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hda : d ≠ a) (hdb : d ≠ b) (hdc : d ≠ c)
    {k m : ℕ} (hm : 1 ≤ m) (hkm : k < m) :
    cdawgSize (b :: leftOnlineSuffix a b c d k m) = 8 * m + 4 * k + 7 := by
  have hW_eq : b :: leftOnlineSuffix a b c d k m = altWord a b c 1 (m + k) (2 * m + 1) [d] := by
    unfold leftOnlineSuffix; rw [altWord_eq, altWord_eq]; simp [List.append_assoc]
  rw [hW_eq]
  let W := altWord a b c 1 (m + k) (2 * m + 1) [d]
  let S₁ := (Finset.Icc 1 (2 * m)).image (abPow a b)
  let S₂ := (Finset.range (m + k + 1)).image (fun i ↦ b :: abPow a b i)
  have ht : ([d] : List α) = [] ∨ ∃ x, x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ ([d] : List α) = [x] :=
    Or.inr ⟨d, hda, hdb, hdc, rfl⟩
  have hM : maximalSubstrings W = insert [] (insert W (S₁ ∪ S₂)) := by
    ext u
    simp only [Finset.mem_insert, Finset.mem_union, S₁, S₂, Finset.mem_image, Finset.mem_Icc,
      Finset.mem_range]
    constructor
    · intro hu
      by_cases hu0 : u = []
      · exact Or.inl hu0
      · by_cases huW : u = W
        · exact Or.inr (Or.inl huW)
        · right; right
          rcases mem_maximal_altWord_forms hab hac hbc (by omega) ht hu hu0 huW with
            ⟨i, hi, rfl⟩ | ⟨i, rfl⟩
          · left
            refine ⟨i, ⟨hi, ?_⟩, rfl⟩
            by_contra hgt
            exact not_mem_maximal_abPow_of_gt hab hac hbc ht hi
              (Or.inl ⟨by omega, by omega⟩) hu
          · right
            refine ⟨i, ?_, rfl⟩
            by_contra hge
            exact not_mem_maximal_cons_b_of_gt_p hab hac hbc hda hdb (by omega) hu
    · rintro (rfl | rfl | ⟨i, ⟨hi1, hi2m⟩, rfl⟩ | ⟨i, hi, rfl⟩)
      · exact nil_mem_maximalSubstrings W
      · exact self_mem_maximalSubstrings W
      · have hinf : abPow a b i <:+: W := by
          rcases abPow_isPrefix_abPow a b (show i ≤ 2 * m + 1 by omega) with ⟨s, hs⟩
          exact ⟨b :: abPow a b (m + k) ++ [c], s ++ [d], by
            unfold W; rw [altWord_eq]; rw [← hs]; simp [List.append_assoc]⟩
        rw [mem_maximalSubstrings, mem_leftMaximal_iff, mem_rightMaximal_iff]
        refine ⟨⟨hinf, Or.inr ?_⟩, ⟨hinf, Or.inr ?_⟩⟩
        · simpa [Finset.card_pair hbc] using
            Finset.card_le_card (bc_subset_leftExts_abPow a b c d (r := 1) (p := m + k) hi2m)
        · have ha_in : a ∈ rightExts (abPow a b i) W := by
            rw [mem_rightExts]
            rcases abPow_append_a_isPrefix_abPow a b (show i < 2 * m + 1 by omega) with ⟨s, hs⟩
            exact ⟨b :: abPow a b (m + k) ++ [c], s ++ [d], by
              unfold W; rw [altWord_eq]; rw [← hs]; simp [List.append_assoc]⟩
          have hd_in : d ∈ rightExts (abPow a b i) W := by
            rw [mem_rightExts]
            rcases abPow_isSuffix_abPow a b (show i ≤ 2 * m + 1 by omega) with ⟨p', hp'⟩
            exact ⟨b :: abPow a b (m + k) ++ [c] ++ p', [], by
              unfold W; rw [altWord_eq]; rw [← hp']; simp [List.append_assoc]⟩
          have hsub : ({a, d} : Finset α) ⊆ rightExts (abPow a b i) W := by
            intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl <;> assumption
          simpa [Finset.card_pair hda.symm] using Finset.card_le_card hsub
      · have hpref : b :: abPow a b i <+: W := by
          rcases abPow_isPrefix_abPow a b (show i ≤ m + k by omega) with ⟨s, hs⟩
          exact ⟨s ++ [c] ++ abPow a b (2 * m + 1) ++ [d], by
            unfold W; rw [altWord_eq]; rw [← hs]; simp [List.append_assoc]⟩
        rw [mem_maximalSubstrings, mem_leftMaximal_iff, mem_rightMaximal_iff]
        refine ⟨⟨hpref.isInfix, Or.inl hpref⟩, ⟨hpref.isInfix, Or.inr ?_⟩⟩
        have hc_in : c ∈ rightExts (b :: abPow a b i) W := by
          rw [mem_rightExts]
          by_cases hieq : i = m + k
          · subst hieq
            exact ⟨[], abPow a b (2 * m + 1) ++ [d], by
              unfold W; rw [altWord_eq]; simp [List.append_assoc]⟩
          · rcases cons_b_abPow_isSuffix_abPow a b (show i < m + k by omega) with ⟨p', hp'⟩
            exact ⟨b :: p', abPow a b (2 * m + 1) ++ [d], by
              unfold W; rw [altWord_eq]; rw [← hp']; simp [List.append_assoc]⟩
        have hd_in : d ∈ rightExts (b :: abPow a b i) W := by
          rw [mem_rightExts]
          rcases cons_b_abPow_isSuffix_abPow a b (show i < 2 * m + 1 by omega) with ⟨p', hp'⟩
          exact ⟨b :: abPow a b (m + k) ++ [c] ++ p', [], by
            unfold W; rw [altWord_eq]; rw [← hp']; simp [List.append_assoc]⟩
        have hsub : ({c, d} : Finset α) ⊆ rightExts (b :: abPow a b i) W := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption
        simpa [Finset.card_pair hdc.symm] using Finset.card_le_card hsub
  have hd_S₁_lo : ∀ i ∈ Finset.Icc 1 (m + k), outDegree W (abPow a b i) = 3 := by
    intro i hi
    rcases Finset.mem_Icc.mp hi with ⟨hi1, hip⟩
    rw [outDegree_eq_card_rightExts]
    have hre : rightExts (abPow a b i) W = {a, c, d} := by
      ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hx
        rcases mem_rightExts_abPow_altWord hab hac hbc (by omega) hi1 ht hx with
          ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨hxd, _⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (List.mem_singleton.mp hxd))
      · rintro (hxa | hxc | hxd)
        · subst x
          rw [mem_rightExts]
          rcases abPow_append_a_isPrefix_abPow a b (show i < 2 * m + 1 by omega) with ⟨s, hs⟩
          exact ⟨b :: abPow a b (m + k) ++ [c], s ++ [d], by
            unfold W; rw [altWord_eq]; rw [← hs]; simp [List.append_assoc]⟩
        · subst x
          rw [mem_rightExts]
          rcases abPow_isSuffix_abPow a b hip with ⟨p', hp'⟩
          exact ⟨b :: p', abPow a b (2 * m + 1) ++ [d], by
            unfold W; rw [altWord_eq]; rw [← hp']; simp [List.append_assoc]⟩
        · subst x
          rw [mem_rightExts]
          rcases abPow_isSuffix_abPow a b (show i ≤ 2 * m + 1 by omega) with ⟨p', hp'⟩
          exact ⟨b :: abPow a b (m + k) ++ [c] ++ p', [], by
            unfold W; rw [altWord_eq]; rw [← hp']; simp [List.append_assoc]⟩
    rw [hre, Finset.card_insert_of_notMem (by simp [hac, hda.symm]), Finset.card_pair hdc.symm]
  have hd_S₁_hi : ∀ i ∈ Finset.Icc (m + k + 1) (2 * m), outDegree W (abPow a b i) = 2 := by
    intro i hi
    rcases Finset.mem_Icc.mp hi with ⟨hlo, hhi⟩
    rw [outDegree_eq_card_rightExts]
    have hre : rightExts (abPow a b i) W = {a, d} := by
      ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hx
        rcases mem_rightExts_abPow_altWord hab hac hbc (by omega) (by omega) ht hx with
          ⟨rfl, _⟩ | ⟨_, hle⟩ | ⟨hxd, _⟩
        · exact Or.inl rfl
        · omega
        · exact Or.inr (List.mem_singleton.mp hxd)
      · rintro (hxa | hxd)
        · subst x
          rw [mem_rightExts]
          rcases abPow_append_a_isPrefix_abPow a b (show i < 2 * m + 1 by omega) with ⟨s, hs⟩
          exact ⟨b :: abPow a b (m + k) ++ [c], s ++ [d], by
            unfold W; rw [altWord_eq]; rw [← hs]; simp [List.append_assoc]⟩
        · subst x
          rw [mem_rightExts]
          rcases abPow_isSuffix_abPow a b (show i ≤ 2 * m + 1 by omega) with ⟨p', hp'⟩
          exact ⟨b :: abPow a b (m + k) ++ [c] ++ p', [], by
            unfold W; rw [altWord_eq]; rw [← hp']; simp [List.append_assoc]⟩
    rw [hre, Finset.card_pair hda.symm]
  have hd_S₂ : ∀ i ∈ Finset.range (m + k + 1), outDegree W (b :: abPow a b i) = 3 := by
    intro i hi
    have hilt : i ≤ m + k := by have := Finset.mem_range.mp hi; omega
    rw [outDegree_eq_card_rightExts]
    have hre : rightExts (b :: abPow a b i) W = {a, c, d} := by
      ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hx
        rcases mem_rightExts_cons_b_abPow_altWord hab hac hbc (by omega) ht hx with
          ⟨rfl, _⟩ | ⟨_, hr2, _⟩ | ⟨rfl, _⟩ | ⟨hxd, _⟩
        · exact Or.inl rfl
        · omega
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (List.mem_singleton.mp hxd))
      · rintro (hxa | hxc | hxd)
        · subst x
          rw [mem_rightExts]
          rcases abPow_isPrefix_abPow a b (show i + 2 ≤ 2 * m + 1 by omega) with ⟨s, hs⟩
          have h2 : abPow a b (i + 2) = a :: ((b :: abPow a b i) ++ [a]) ++ [b] := by
            rw [show i + 2 = (i + 1) + 1 from rfl, ← abPow_append_pair, abPow_succ]
            simp [List.append_assoc]
          refine ⟨b :: abPow a b (m + k) ++ [c, a], b :: s ++ [d], ?_⟩
          unfold W; rw [altWord_eq]
          rw [← hs, h2]
          simp [List.append_assoc]
        · subst x
          rw [mem_rightExts]
          by_cases hieq : i = m + k
          · subst hieq
            exact ⟨[], abPow a b (2 * m + 1) ++ [d], by
              unfold W; rw [altWord_eq]; simp [List.append_assoc]⟩
          · rcases cons_b_abPow_isSuffix_abPow a b (show i < m + k by omega) with ⟨p', hp'⟩
            exact ⟨b :: p', abPow a b (2 * m + 1) ++ [d], by
              unfold W; rw [altWord_eq]; rw [← hp']; simp [List.append_assoc]⟩
        · subst x
          rw [mem_rightExts]
          rcases cons_b_abPow_isSuffix_abPow a b (show i < 2 * m + 1 by omega) with ⟨p', hp'⟩
          exact ⟨b :: abPow a b (m + k) ++ [c] ++ p', [], by
            unfold W; rw [altWord_eq]; rw [← hp']; simp [List.append_assoc]⟩
    rw [hre, Finset.card_insert_of_notMem (by simp [hac, hda.symm]), Finset.card_pair hdc.symm]
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro u hu₁ hu₂
    rcases Finset.mem_image.mp hu₁ with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp hu₂ with ⟨j, _, heq⟩
    have := congrArg List.length heq; simp at this; omega
  have hnil_not : [] ∉ insert W (S₁ ∪ S₂) := by
    simp only [Finset.mem_insert, Finset.mem_union, S₁, S₂, Finset.mem_image, Finset.mem_Icc,
      Finset.mem_range, not_or, not_exists, not_and]
    refine ⟨?_, ⟨fun i hi heq ↦ ?_, fun i _ heq ↦ by simp at heq⟩⟩
    · intro h; have := congrArg List.length h
      dsimp only [W] at this
      rw [length_altWord] at this; simp at this
    · have := congrArg List.length heq; simp at this; omega
  have hW_not : W ∉ S₁ ∪ S₂ := by
    simp only [Finset.mem_union, S₁, S₂, Finset.mem_image, Finset.mem_Icc, Finset.mem_range,
      not_or, not_exists, not_and]
    refine ⟨fun i _ heq ↦ ?_, fun i _ heq ↦ ?_⟩
    · have hc_in : c ∈ W := by unfold W; rw [altWord_eq]; simp
      rw [← heq] at hc_in
      rcases mem_abPow hc_in with h | h <;> [exact hac h.symm; exact hbc h.symm]
    · have hc_in : c ∈ W := by unfold W; rw [altWord_eq]; simp
      rw [← heq] at hc_in
      simp only [List.mem_cons] at hc_in
      rcases hc_in with h | h
      · exact hbc h.symm
      · rcases mem_abPow h with h' | h' <;> [exact hac h'.symm; exact hbc h'.symm]
  rw [cdawgSize_eq_sum_outDegree, hM, Finset.sum_insert hnil_not, Finset.sum_insert hW_not,
    Finset.sum_union hdisj, outDegree_nil_altWord_singleton hab hac hbc hda hdb hdc (by omega),
    outDegree_self, zero_add]
  have hsum1 : ∑ u ∈ S₁, outDegree W u = 5 * m + k := by
    rw [Finset.sum_image]
    · have hsplit : Finset.Icc 1 (2 * m) =
          Finset.Icc 1 (m + k) ∪ Finset.Icc (m + k + 1) (2 * m) := by
        ext j; simp only [Finset.mem_union, Finset.mem_Icc]; omega
      have hdisjI : Disjoint (Finset.Icc 1 (m + k)) (Finset.Icc (m + k + 1) (2 * m)) := by
        rw [Finset.disjoint_left]; intro j hj1 hj2
        simp only [Finset.mem_Icc] at hj1 hj2; omega
      rw [hsplit, Finset.sum_union hdisjI, Finset.sum_congr rfl hd_S₁_lo,
        Finset.sum_congr rfl hd_S₁_hi, Finset.sum_const_nat (fun _ _ ↦ rfl),
        Finset.sum_const_nat (fun _ _ ↦ rfl), Nat.card_Icc, Nat.card_Icc]
      omega
    · intro i _ j _ heq; have := congrArg List.length heq; simp at this; omega
  have hsum2 : ∑ u ∈ S₂, outDegree W u = 3 * (m + k + 1) := by
    rw [Finset.sum_image]
    · rw [Finset.sum_congr rfl hd_S₂, Finset.sum_const_nat (fun _ _ ↦ rfl), Finset.card_range]
      omega
    · intro i _ j _ heq; have := congrArg List.length heq; simp at this; omega
  rw [hsum1, hsum2]
  omega

/-- Grouping sum over `Finset.range (2 * n)` into consecutive even/odd pairs. -/
private theorem sum_range_two_mul (f : ℕ → ℕ) (n : ℕ) :
    ∑ i ∈ Finset.range (2 * n), f i = ∑ j ∈ Finset.range n, (f (2 * j) + f (2 * j + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
      ih, Finset.sum_range_succ]
    omega

/-- Closed form `∑ k ∈ range n, (6 * m + 6 * k + 5) = 6 * m * n + 3 * n * (n - 1) + 5 * n`. -/
private theorem sum_range_linear_six (m n : ℕ) :
    ∑ k ∈ Finset.range n, (6 * m + 6 * k + 5) = 6 * m * n + 3 * n * (n - 1) + 5 * n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    rcases n with _ | n'
    · simp
    · have h1 : 6 * m * (n' + 1 + 1) = 6 * m * (n' + 1) + 6 * m := by
        rw [Nat.mul_add, Nat.mul_one]
      have h2 : 3 * (n' + 1 + 1) * (n' + 1) = 3 * (n' + 1) * n' + 6 * (n' + 1) := by
        have h3 : 3 * (n' + 1 + 1) = 3 * (n' + 1) + 3 := by omega
        rw [h3, Nat.add_mul, Nat.mul_add, Nat.mul_one]
        omega
      have h4 : (n' + 1) - 1 = n' := by omega
      have h5 : (n' + 1 + 1) - 1 = n' + 1 := by omega
      rw [h4, h5, h1, h2]
      omega

/-- Theorem 7 (`theo:lowerbound_leftonline`, `main.tex:796-800`, and Remark 1):
for pairwise distinct `a, b, c, d` and any `m ≥ 1`, the string
`T_m = (ab)^{2m} c ab (ab)^{2m} d` has length `n = 8m + 4`, ends with the unique terminal
symbol `d`, and incurs at least `9m^2 + 2m ≥ n^2 / 16` edge-count changes (and therefore at
least `n^2 / 16` total edge additions and removals) during leftward online CDAWG construction. -/
theorem lowerbound_leftonline [DecidableEq α] {a b c d : α}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hda : d ≠ a) (hdb : d ≠ b) (hdc : d ≠ c)
    {m : ℕ} (hm : 1 ≤ m) :
    let T := leftOnlineWord a b c d m
    T.length = 8 * m + 4 ∧
      T.getLast? = some d ∧
      9 * m ^ 2 + 2 * m ≤ leftOnlineEdgeWork T ∧
      T.length ^ 2 ≤ 16 * leftOnlineEdgeWork T ∧
      T.length ^ 2 ≤ 16 * leftOnlineEdgeUpdates T := by
  intro T
  have hlen : T.length = 8 * m + 4 := length_leftOnlineWord a b c d m
  have hlast : T.getLast? = some d := getLast?_leftOnlineWord a b c d m
  let step : ℕ → ℕ := fun i ↦
    Int.natAbs ((cdawgSize (T.drop i) : ℤ) - (cdawgSize (T.drop (i + 1)) : ℤ))
  have hwork_ge_2m : ∑ i ∈ Finset.range (2 * m), step i ≤ leftOnlineEdgeWork T := by
    unfold leftOnlineEdgeWork
    rw [hlen]
    exact Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
  have hpair : ∀ j ∈ Finset.range m,
      step (2 * j) + step (2 * j + 1) = 6 * m + 6 * (m - 1 - j) + 5 := by
    intro j hj
    have hjlt : j < m := Finset.mem_range.mp hj
    let k := m - 1 - j
    have hkm : k < m := by omega
    have he1 : 2 * j = 2 * (m - (k + 1)) := by omega
    have he2 : 2 * j + 1 = 2 * (m - k) - 1 := by omega
    have he3 : (2 * j + 1) + 1 = 2 * (m - k) := by omega
    have hd0 : T.drop (2 * j) = leftOnlineSuffix a b c d (k + 1) m := by
      rw [he1]; exact drop_leftOnlineWord_even a b c d (by omega)
    have hd1 : T.drop (2 * j + 1) = b :: leftOnlineSuffix a b c d k m := by
      rw [he2]; exact drop_leftOnlineWord_odd a b c d hkm
    have hd2 : T.drop (2 * j + 1 + 1) = leftOnlineSuffix a b c d k m := by
      rw [he3]; exact drop_leftOnlineWord_even a b c d (by omega)
    have hs0 : cdawgSize (T.drop (2 * j)) = 5 * m + (k + 1) + 4 := by
      rw [hd0]; exact cdawgSize_leftOnlineSuffix hab hac hbc hda hdb hdc hm (by omega)
    have hs1 : cdawgSize (T.drop (2 * j + 1)) = 8 * m + 4 * k + 7 := by
      rw [hd1]; exact cdawgSize_cons_b_leftOnlineSuffix hab hac hbc hda hdb hdc hm hkm
    have hs2 : cdawgSize (T.drop (2 * j + 1 + 1)) = 5 * m + k + 4 := by
      rw [hd2]; exact cdawgSize_leftOnlineSuffix hab hac hbc hda hdb hdc hm (by omega)
    dsimp only [step]
    rw [hs0, hs1, hs2]
    omega
  have hsum_2m : ∑ i ∈ Finset.range (2 * m), step i = 9 * m ^ 2 + 2 * m := by
    rw [sum_range_two_mul, Finset.sum_congr rfl hpair]
    have href : ∑ j ∈ Finset.range m, (6 * m + 6 * (m - 1 - j) + 5) =
        ∑ k ∈ Finset.range m, (6 * m + 6 * k + 5) := by
      refine Finset.sum_bij (fun j _ ↦ m - 1 - j) ?_ ?_ ?_ ?_
      · intro j hj; simp only [Finset.mem_range] at hj ⊢; omega
      · intro j₁ hj₁ j₂ hj₂ h; simp only [Finset.mem_range] at hj₁ hj₂; omega
      · intro k hk
        simp only [Finset.mem_range] at hk
        exact ⟨m - 1 - k, Finset.mem_range.mpr (by omega), by omega⟩
      · intro _ _; rfl
    rw [href, sum_range_linear_six]
    have hsq : m ^ 2 = m * m := Nat.pow_two m
    have hsub : 3 * m * (m - 1) + 3 * m = 3 * (m * m) := by
      have h1 : 3 * m * (m - 1) + 3 * m = 3 * m * (m - 1) + 3 * m * 1 := by omega
      rw [h1, ← Nat.mul_add, Nat.sub_add_cancel hm, Nat.mul_assoc]
    have h6 : 6 * m * m = 6 * (m * m) := Nat.mul_assoc 6 m m
    omega
  have hwork : 9 * m ^ 2 + 2 * m ≤ leftOnlineEdgeWork T := hsum_2m ▸ hwork_ge_2m
  have hquad : T.length ^ 2 ≤ 16 * leftOnlineEdgeWork T := by
    rw [hlen]
    have hsq1 : (8 * m + 4) ^ 2 = 64 * m ^ 2 + 64 * m + 16 := by
      rw [Nat.pow_two, Nat.pow_two]
      have h1 : (8 * m + 4) * (8 * m + 4) =
          8 * m * (8 * m) + 8 * m * 4 + 4 * (8 * m) + 4 * 4 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
      have h2 : 8 * m * (8 * m) = 64 * (m * m) := by
        calc 8 * m * (8 * m) = 8 * (m * (8 * m)) := Nat.mul_assoc 8 m (8 * m)
          _ = 8 * (8 * (m * m)) := by rw [Nat.mul_left_comm m 8 m]
          _ = 64 * (m * m) := by rw [← Nat.mul_assoc]
      omega
    have hm_le_sq : m ≤ m ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_self m
    omega
  have hupd : T.length ^ 2 ≤ 16 * leftOnlineEdgeUpdates T :=
    le_trans hquad (Nat.mul_le_mul_left 16 (leftOnlineEdgeWork_le_updates T))
  exact ⟨hlen, hlast, hwork, hquad, hupd⟩

/-- Extract four pairwise distinct elements from any finite alphabet of cardinality `≥ 4`. -/
private theorem exists_four_distinct [Fintype α] (hσ : 4 ≤ Fintype.card α) :
    ∃ a b c d : α, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ d ≠ a ∧ d ≠ b ∧ d ≠ c := by
  classical
  have h4 : 3 < (Finset.univ : Finset α).card := by rw [Finset.card_univ]; omega
  obtain ⟨a, _, b, _, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < (Finset.univ : Finset α).card)
  have hne1 : (((Finset.univ : Finset α).erase a).erase b).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : (Finset.univ : Finset α) ⊆ {a, b} := by
      intro x hx; by_contra hnot
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      have : x ∈ ((Finset.univ : Finset α).erase a).erase b :=
        Finset.mem_erase.mpr ⟨hnot.2, Finset.mem_erase.mpr ⟨hnot.1, hx⟩⟩
      rw [hemp] at this; exact Finset.notMem_empty x this
    have hle : (Finset.univ : Finset α).card ≤ 2 := by
      simpa [Finset.card_pair hab] using Finset.card_le_card hsub
    omega
  obtain ⟨c, hc⟩ := hne1
  have hcb : c ≠ b := (Finset.mem_erase.mp hc).1
  have hca : c ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
  have hne2 : ((((Finset.univ : Finset α).erase a).erase b).erase c).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : (Finset.univ : Finset α) ⊆ {a, b, c} := by
      intro x hx; by_contra hnot
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      have : x ∈ (((Finset.univ : Finset α).erase a).erase b).erase c :=
        Finset.mem_erase.mpr ⟨hnot.2.2,
          Finset.mem_erase.mpr ⟨hnot.2.1, Finset.mem_erase.mpr ⟨hnot.1, hx⟩⟩⟩
      rw [hemp] at this; exact Finset.notMem_empty x this
    have hle : (Finset.univ : Finset α).card ≤ 3 := by
      have hcard3 : ({a, b, c} : Finset α).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hab, hca.symm]), Finset.card_pair hcb.symm]
      simpa [hcard3] using Finset.card_le_card hsub
    omega
  obtain ⟨d, hd⟩ := hne2
  have hdc : d ≠ c := (Finset.mem_erase.mp hd).1
  have hdb : d ≠ b := (Finset.mem_erase.mp (Finset.mem_erase.mp hd).2).1
  have hda : d ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hd).2).2).1
  exact ⟨a, b, c, d, hab, hca.symm, hcb.symm, hda, hdb, hdc⟩

/-- Existential formulation of Theorem 7 (`theo:lowerbound_leftonline`, `main.tex:796-800`):
for any finite alphabet `α` with `|α| ≥ 4`, there is a family `T : ℕ → List α` with
`|T m| = 8m + 4` and `|T m|^2 ≤ 16 * leftOnlineEdgeWork (T m) ≤ 16 * leftOnlineEdgeUpdates (T m)`
for every `m ≥ 1`. -/
theorem exists_leftOnline_quadratic [DecidableEq α] [Fintype α] (hσ : 4 ≤ Fintype.card α) :
    ∃ T : ℕ → List α, ∀ m ≥ 1,
      (T m).length = 8 * m + 4 ∧
        (T m).length ^ 2 ≤ 16 * leftOnlineEdgeWork (T m) ∧
        (T m).length ^ 2 ≤ 16 * leftOnlineEdgeUpdates (T m) := by
  obtain ⟨a, b, c, d, hab, hac, hbc, hda, hdb, hdc⟩ := exists_four_distinct hσ
  refine ⟨leftOnlineWord a b c d, fun m hm ↦ ?_⟩
  rcases lowerbound_leftonline hab hac hbc hda hdb hdc hm with ⟨hlen, _, _, hq, hu⟩
  exact ⟨hlen, hq, hu⟩

end LeftOnlineConstruction

section ConcreteWitnesses

/-- Concrete non-vacuity witness matching Figure 1 (`main.tex:188-193`): for
`T = (ab)^4 c (ab)^3` over `Fin 3`, `|T| = 15`, `e(T) = 9`, and the CDAWG node count equals the
number of maximal substrings (Fact 1). -/
theorem witness_figure1_cdawg :
    let T := altWord (0 : Fin 3) 1 2 0 4 3 []
    T.length = 15 ∧
      cdawgSize T = 9 ∧
      (cdawgNodes T).card = (maximalSubstrings T).card := by
  intro T
  have hlen : T.length = 15 := by dsimp only [T]; rw [length_altWord]; simp
  have he : cdawgSize T = 9 :=
    cdawgSize_altWord_base (by decide) (by decide) (by decide) (m := 3) (by omega)
      (Or.inr ⟨rfl, rfl⟩)
  exact ⟨hlen, he, card_cdawgNodes_eq_card_maximalSubstrings T⟩

/-- Concrete non-vacuity witness for Theorems 1–6 on `Fin 3` (`m = 1`, `n = 7`, `e = 5`):
both lower and upper bounds on `asLeftIns`, `asLeftDel`, and `asLeftSub` are jointly inhabited
and non-trivial. -/
theorem witness_sensitivity_bounds_fin3 :
    ((3 : ℤ) : WithBot ℤ) ≤ asLeftIns (Fin 3) 7 5 ∧
      asLeftIns (Fin 3) 7 5 ≤ ((4 : ℤ) : WithBot ℤ) ∧
      ((1 : ℤ) : WithBot ℤ) ≤ asLeftDel (Fin 3) 7 5 ∧
      asLeftDel (Fin 3) 7 5 ≤ ((3 : ℤ) : WithBot ℤ) ∧
      ((2 : ℤ) : WithBot ℤ) ≤ asLeftSub (Fin 3) 7 5 ∧
      asLeftSub (Fin 3) 7 5 ≤ ((5 : ℤ) : WithBot ℤ) := by
  have hcard : 3 ≤ Fintype.card (Fin 3) := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using le_asLeftIns (α := Fin 3) hcard (m := 1) (by omega)
  · simpa using asLeftIns_le (α := Fin 3) (n := 7) (e := 5) (by omega)
  · simpa using le_asLeftDel (α := Fin 3) hcard (m := 1) (by omega)
  · simpa using asLeftDel_le (α := Fin 3) 7 5
  · simpa using le_asLeftSub (α := Fin 3) hcard (m := 1) (by omega)
  · simpa using asLeftSub_le (α := Fin 3) (n := 7) (e := 5) (by omega)

/-- Concrete non-vacuity witness for Theorem 7 on `Fin 4` (`m = 1`, `|T₁| = 12`). -/
theorem witness_leftonline_fin4 :
    let T := leftOnlineWord (0 : Fin 4) 1 2 3 1
    T.length = 12 ∧
      11 ≤ leftOnlineEdgeWork T ∧
      144 ≤ 16 * leftOnlineEdgeUpdates T := by
  have h := lowerbound_leftonline (a := (0 : Fin 4)) (b := 1) (c := 2) (d := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (m := 1) (by omega)
  exact ⟨h.1, h.2.2.1, by simpa [h.1] using h.2.2.2.2⟩

end ConcreteWitnesses

end Papers.arxiv_2303_01726
