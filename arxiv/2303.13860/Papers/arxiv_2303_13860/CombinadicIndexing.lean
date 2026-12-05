module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Madhusudan Kumar Sinha, Arun Pachai Kannu,
   "Generalized Sparse Regression Codes for Short Block Lengths", arXiv:2303.13860 (v1),
   https://arxiv.org/abs/2303.13860v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_13860.LexRanking
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Sort

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Nat.Choose.Sum

/-!
# Combinadic Indexing for Sub-Block Free Encoding (SFE-GSPARC)

This module formalizes Section II-C (Sub-block Free Encoding combinadic indexing) and Appendix A
of Sinha and Pachai Kannu, *"Generalized Sparse Regression Codes for Short Block Lengths"*
(`arXiv:2303.13860v1`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `sfeTupleEquivFinset`, `sfeRankEquiv`: canonical bijection between strictly increasing
  `K`-tuples in `Fin L` and lexicographic indices `Fin (L.choose K)`, built via
  `Finset.lexRankEquiv`.
- `sfe_table_five_choose_three`: verification of all 10 entries of Table I (`L = 5, K = 3`).
- `choose_sub_choose_succ`, `sfeFirstCoord_eq_iff`: counting identity and interval
  characterization for the first coordinate `b_0`.
- `sfeRank_explicit`, `sfeRank_explicit_sub`: explicit combinadic rank formula.
- `sfeTail_eq_unrank_shift`, `sfeRecursive_literal_counterexample`: repaired recursive reduction
  to `L - b_0 - 1` and explicit counterexample to the literal `L - b_0` phrasing.
- `sfeFirstCoord_real_iff`, `sfeRatioBound`, `sfeBound1_lower`, `sfeBound1_upper`: equivalent
  real ratio form of the first-coordinate interval and Appendix A ratio/power bounds.
- `sfeCenteredLength`, `sfeChooseRatio_odd`, `sfeChooseRatio_even`,
  `sfeChooseRatio_centered_bounds`: centered effective block length `\bar{L}`, odd/even symmetric
  factorizations, and unified bounds.
- `sfeBound2`, `sfeBound2_literal_counterexample`: repaired 5-term `\eqref{Bound2}` chain and
  counterexample to the literal `L - m - (L - 1)` numerator.
- `sfeFirstCoord_centered_interval`, `sfeIndexUpperBound`, `sfeFirstCoord_le_upperBound`,
  `sfeFindFirstCoordFrom`, `sfeFindFirstCoord`, `sfeFindFirstCoord_eq`: centered interval
  bounds, `\eqref{ibar}` upper bound, and verified decrement search algorithm.
-/

public section

namespace Papers.arxiv_2303_13860

/-! ### 1. Combinadic Bijection and Table I (`L = 5, K = 3`) -/

section CombinadicBijection

/-- Canonical equivalence between strictly increasing `K`-tuples in `Fin L` and `K`-element
subsets of `Fin L`. -/
def sfeTupleEquivFinset (L K : ℕ) :
    {b : Fin K → Fin L // StrictMono b} ≃ {A : Finset (Fin L) // A.card = K} where
  toFun b := ⟨Finset.univ.image b.1, by
    rw [Finset.card_image_of_injective _ b.2.injective, Finset.card_univ, Fintype.card_fin]⟩
  invFun A := ⟨A.1.orderEmbOfFin A.2, (A.1.orderEmbOfFin A.2).strictMono⟩
  left_inv b := Subtype.ext <|
    (Finset.orderEmbOfFin_unique _
      (fun i ↦ Finset.mem_image_of_mem _ (Finset.mem_univ i)) b.2).symm
  right_inv A := Subtype.ext (Finset.image_orderEmbOfFin_univ A.1 A.2)

/-- Forward evaluation of `sfeTupleEquivFinset`. -/
@[simp]
theorem sfeTupleEquivFinset_apply {L K : ℕ} (b : {b : Fin K → Fin L // StrictMono b}) :
    (sfeTupleEquivFinset L K b).1 = Finset.univ.image b.1 := by rfl

/-- Inverse evaluation of `sfeTupleEquivFinset`. -/
@[simp]
theorem sfeTupleEquivFinset_symm_apply {L K : ℕ} (A : {A : Finset (Fin L) // A.card = K}) :
    ((sfeTupleEquivFinset L K).symm A).1 = A.1.orderEmbOfFin A.2 := by rfl

/-- SFE combinadic bijection between strictly increasing `K`-tuples in `Fin L` and
lexicographic decimal indices `Fin (L.choose K)`, reusing `Finset.lexRankEquiv`. -/
def sfeRankEquiv (L K : ℕ) :
    {b : Fin K → Fin L // StrictMono b} ≃ Fin (L.choose K) :=
  (sfeTupleEquivFinset L K).trans (Finset.lexRankEquiv L K)

/-- Definitional unfolding of `sfeRankEquiv`. -/
theorem sfeRankEquiv_def (L K : ℕ) :
    sfeRankEquiv L K = (sfeTupleEquivFinset L K).trans (Finset.lexRankEquiv L K) := by rfl

/-- Forward evaluation of `sfeRankEquiv` via `Finset.lexRank`. -/
theorem sfeRankEquiv_apply {L K : ℕ} (b : {b : Fin K → Fin L // StrictMono b}) :
    (sfeRankEquiv L K b).1 = Finset.lexRank (Finset.univ.image b.1) := by rfl

/-- Inverse evaluation of `sfeRankEquiv` via `Finset.lexUnrank`. -/
@[simp]
theorem sfeRankEquiv_symm_apply {L K : ℕ} (d : Fin (L.choose K)) :
    ((sfeRankEquiv L K).symm d).1 =
      (Finset.lexUnrank L K d.1).orderEmbOfFin (Finset.card_lexUnrank d.2) := by rfl

/-- Order-preservation of `sfeRankEquiv` with respect to tuple lexicographic order. -/
theorem sfeRankEquiv_lt_iff {L K : ℕ} (a b : {b : Fin K → Fin L // StrictMono b}) :
    sfeRankEquiv L K a < sfeRankEquiv L K b ↔
      ∃ k : Fin K, a.1 k < b.1 k ∧ ∀ j : Fin K, j < k → a.1 j = b.1 j := by
  have fwd : ∀ x y : {b : Fin K → Fin L // StrictMono b},
      (∃ k : Fin K, x.1 k < y.1 k ∧ ∀ j : Fin K, j < k → x.1 j = y.1 j) →
        sfeRankEquiv L K x < sfeRankEquiv L K y := by
    rintro x y ⟨k, hk, hpre⟩
    rw [sfeRankEquiv, Equiv.trans_apply, Equiv.trans_apply, Finset.lexRankEquiv_lt_iff_lexLt,
      sfeTupleEquivFinset_apply, sfeTupleEquivFinset_apply,
      Finset.lexLt_iff_exists_mem_notMem_forall_lt]
    refine ⟨x.1 k, Finset.mem_image_of_mem _ (Finset.mem_univ k), ?_, fun z hz ↦ ?_⟩
    · intro hxB
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hxB
      rcases lt_trichotomy j k with hjk | rfl | hkj
      · exact (x.2 hjk).ne (hpre j hjk ▸ hj)
      · exact hk.ne hj.symm
      · exact (hk.trans (y.2 hkj)).ne hj.symm
    · constructor
      · intro hxA
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hxA
        have hjk : j < k := x.2.lt_iff_lt.mp hz
        rw [hpre j hjk]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
      · intro hxB
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hxB
        have hjk : j < k := y.2.lt_iff_lt.mp (hz.trans hk)
        rw [← hpre j hjk]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
  refine ⟨fun hlt ↦ ?_, fwd a b⟩
  classical
  let s : Finset (Fin K) := Finset.univ.filter fun k ↦ a.1 k ≠ b.1 k
  have hs : s.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hab : a = b := Subtype.ext <| funext fun k ↦ by
      by_contra hne_k
      have hk : k ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hne_k⟩
      rw [hne] at hk
      exact Finset.notMem_empty k hk
    subst hab
    exact lt_irrefl _ hlt
  let k := s.min' hs
  have hpre : ∀ j : Fin K, j < k → a.1 j = b.1 j := fun j hjk ↦ by
    by_contra hne_j
    have hj : j ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne_j⟩
    exact (Finset.min'_le s j hj).not_gt hjk
  have hne_k : a.1 k ≠ b.1 k := (Finset.mem_filter.mp (Finset.min'_mem s hs)).2
  rcases lt_or_gt_of_ne hne_k with hk | hk
  · exact ⟨k, hk, hpre⟩
  · exfalso
    have hlt' : sfeRankEquiv L K b < sfeRankEquiv L K a :=
      fwd b a ⟨k, hk, fun j hjk ↦ (hpre j hjk).symm⟩
    exact lt_asymm hlt hlt'

private lemma sfeRankEquiv_symm_eq_of_eq {L K : ℕ} {b : Fin K → Fin L} (hb : StrictMono b)
    {d : ℕ} (hd : d < L.choose K) (h : (sfeRankEquiv L K ⟨b, hb⟩).1 = d) :
    ((sfeRankEquiv L K).symm ⟨d, hd⟩).1 = b := by
  have hfin : sfeRankEquiv L K ⟨b, hb⟩ = ⟨d, hd⟩ := Fin.ext h
  exact congrArg Subtype.val ((sfeRankEquiv L K).symm_apply_eq.mpr hfin.symm)

/-- Verification of all 10 entries of Table I (`L = 5, K = 3`) in both the ranking and
unranking directions via `sfeRankEquiv`. -/
theorem sfe_table_five_choose_three :
    (sfeRankEquiv 5 3 ⟨![0, 1, 2], by decide⟩).1 = 0 ∧
    (sfeRankEquiv 5 3 ⟨![0, 1, 3], by decide⟩).1 = 1 ∧
    (sfeRankEquiv 5 3 ⟨![0, 1, 4], by decide⟩).1 = 2 ∧
    (sfeRankEquiv 5 3 ⟨![0, 2, 3], by decide⟩).1 = 3 ∧
    (sfeRankEquiv 5 3 ⟨![0, 2, 4], by decide⟩).1 = 4 ∧
    (sfeRankEquiv 5 3 ⟨![0, 3, 4], by decide⟩).1 = 5 ∧
    (sfeRankEquiv 5 3 ⟨![1, 2, 3], by decide⟩).1 = 6 ∧
    (sfeRankEquiv 5 3 ⟨![1, 2, 4], by decide⟩).1 = 7 ∧
    (sfeRankEquiv 5 3 ⟨![1, 3, 4], by decide⟩).1 = 8 ∧
    (sfeRankEquiv 5 3 ⟨![2, 3, 4], by decide⟩).1 = 9 ∧
    ((sfeRankEquiv 5 3).symm ⟨0, by decide⟩).1 = ![0, 1, 2] ∧
    ((sfeRankEquiv 5 3).symm ⟨1, by decide⟩).1 = ![0, 1, 3] ∧
    ((sfeRankEquiv 5 3).symm ⟨2, by decide⟩).1 = ![0, 1, 4] ∧
    ((sfeRankEquiv 5 3).symm ⟨3, by decide⟩).1 = ![0, 2, 3] ∧
    ((sfeRankEquiv 5 3).symm ⟨4, by decide⟩).1 = ![0, 2, 4] ∧
    ((sfeRankEquiv 5 3).symm ⟨5, by decide⟩).1 = ![0, 3, 4] ∧
    ((sfeRankEquiv 5 3).symm ⟨6, by decide⟩).1 = ![1, 2, 3] ∧
    ((sfeRankEquiv 5 3).symm ⟨7, by decide⟩).1 = ![1, 2, 4] ∧
    ((sfeRankEquiv 5 3).symm ⟨8, by decide⟩).1 = ![1, 3, 4] ∧
    ((sfeRankEquiv 5 3).symm ⟨9, by decide⟩).1 = ![2, 3, 4] := by
  refine ⟨by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide,
    sfeRankEquiv_symm_eq_of_eq (by decide) (by decide) (by decide),
    sfeRankEquiv_symm_eq_of_eq (by decide) (by decide) (by decide),
    sfeRankEquiv_symm_eq_of_eq (by decide) (by decide) (by decide),
    sfeRankEquiv_symm_eq_of_eq (by decide) (by decide) (by decide),
    sfeRankEquiv_symm_eq_of_eq (by decide) (by decide) (by decide),
    sfeRankEquiv_symm_eq_of_eq (by decide) (by decide) (by decide),
    sfeRankEquiv_symm_eq_of_eq (by decide) (by decide) (by decide),
    sfeRankEquiv_symm_eq_of_eq (by decide) (by decide) (by decide),
    sfeRankEquiv_symm_eq_of_eq (by decide) (by decide) (by decide),
    sfeRankEquiv_symm_eq_of_eq (by decide) (by decide) (by decide)⟩

end CombinadicBijection

/-! ### 2. Counting, Interval Characterization, Explicit Rank, and Recursive Reduction -/

section CountingAndRank

/-- Pascal counting identity for the number of `K`-combinations starting with object `i`. -/
theorem choose_sub_choose_succ {L K i : ℕ} (hK : 1 ≤ K) (hi : i < L) :
    (L - i).choose K - (L - (i + 1)).choose K = (L - (i + 1)).choose (K - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : K ≠ 0)
  rw [Nat.succ_eq_add_one]
  have hsub : L - i = (L - (i + 1)) + 1 := by omega
  rw [hsub, Nat.choose_succ_succ']
  simp only [Nat.add_sub_cancel]

private def shiftRight (n : ℕ) : (m : ℕ) → Finset (Fin n) → Finset (Fin (n + m))
  | 0, B => B
  | m + 1, B => (shiftRight n m B).map (Fin.succEmb (n + m))

private lemma card_shiftRight (n m : ℕ) (B : Finset (Fin n)) :
    (shiftRight n m B).card = B.card := by
  induction m with
  | zero => rfl
  | succ m ih => simp [shiftRight, ih]

private lemma mem_shiftRight_iff (n m : ℕ) (B : Finset (Fin n)) (x : Fin (n + m)) :
    x ∈ shiftRight n m B ↔ m ≤ x.1 ∧ ∃ h : x.1 - m < n, ⟨x.1 - m, h⟩ ∈ B := by
  induction m with
  | zero =>
    simp only [shiftRight, Nat.zero_le, Nat.sub_zero, Fin.eta, true_and]
    exact ⟨fun h ↦ ⟨x.isLt, h⟩, fun ⟨_, h⟩ ↦ h⟩
  | succ m ih =>
    simp only [shiftRight, Finset.mem_map, Fin.coe_succEmb]
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨hmy, hyn, hyB⟩ := (ih y).mp hy
      simp only [Fin.val_succ]
      refine ⟨by omega, by omega, ?_⟩
      have hfin : (⟨y.1 + 1 - (m + 1), by omega⟩ : Fin n) = ⟨y.1 - m, hyn⟩ :=
        Fin.ext (by dsimp only; omega)
      rwa [hfin]
    · rintro ⟨hmx, hxn, hxB⟩
      refine ⟨⟨x.1 - 1, by omega⟩, (ih _).mpr ⟨by dsimp only; omega, by dsimp only; omega, ?_⟩,
        Fin.ext (by simp only [Fin.val_succ]; omega)⟩
      have hfin : (⟨(⟨x.1 - 1, by omega⟩ : Fin (n + m)).1 - m, by omega⟩ : Fin n) =
          ⟨x.1 - (m + 1), hxn⟩ :=
        Fin.ext (by dsimp only; omega)
      rwa [hfin]

private lemma lexRank_shiftRight {n m : ℕ} {B : Finset (Fin n)} (hpos : 1 ≤ B.card) :
    Finset.lexRank (shiftRight n m B) =
      ((n + m).choose B.card - n.choose B.card) + Finset.lexRank B := by
  induction m with
  | zero => simp [shiftRight]
  | succ m ih =>
    have h0 : (0 : Fin (n + m + 1)) ∉ (shiftRight n m B).map (Fin.succEmb (n + m)) := by
      simp [Fin.succ_ne_zero]
    have hcard : 0 < (shiftRight n (m + 1) B).card := by
      rw [card_shiftRight]
      exact hpos
    change Finset.lexRank ((shiftRight n m B).map (Fin.succEmb (n + m))) = _
    rw [Finset.lexRank_of_notMem_zero h0 hcard, Finset.card_map, card_shiftRight,
      Finset.dropZero_map_succEmb, ih]
    have hBn : B.card ≤ n := by
      simpa using Finset.card_le_univ B
    have hle : n.choose B.card ≤ (n + m).choose B.card :=
      Nat.choose_le_choose B.card (Nat.le_add_right n m)
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : B.card ≠ 0)
    rw [Nat.succ_eq_add_one] at hk
    rw [hk] at hle ⊢
    simp only [Nat.add_one_sub_one]
    conv_rhs => rw [← Nat.add_assoc, Nat.choose_succ_succ' (n + m) k]
    omega

private lemma strictMono_fin_add_le {K L : ℕ} {f : Fin K → Fin L} (hf : StrictMono f)
    (hK : 1 ≤ K) (j : Fin K) :
    (f ⟨0, hK⟩).1 + j.1 ≤ (f j).1 := by
  obtain ⟨m, hm⟩ := j
  induction m with
  | zero => simp
  | succ m ih =>
    have hm' : m < K := Nat.lt_of_succ_lt hm
    have hstep := hf (show (⟨m, hm'⟩ : Fin K) < ⟨m + 1, hm⟩ from Nat.lt_succ_self m)
    have h0 := ih hm'
    exact Nat.le_trans (Nat.succ_le_succ h0) hstep

private lemma add_lt_of_sub_eq {L n i : ℕ} (hLn : L = n + i) {K : ℕ} (hK : 1 ≤ K)
    {b : Fin K → Fin L} (hb : StrictMono b) :
    i = (b ⟨0, hK⟩).1 → K ≤ n := by
  intro hi
  have hlast := strictMono_fin_add_le hb hK ⟨K - 1, by omega⟩
  have hlt : (b ⟨K - 1, by omega⟩).1 < L := (b ⟨K - 1, by omega⟩).isLt
  dsimp only [Fin.val_mk] at hlast
  omega

private lemma tail_decomposition_aux {L n i K : ℕ} (hLn : L = n + i) (hK : 1 ≤ K)
    {b : {b : Fin K → Fin L // StrictMono b}} (hi : (b.1 ⟨0, hK⟩).1 = i) :
    ∃ (tail : Finset (Fin (L - i - 1))) (htail : tail.card = K - 1),
      (sfeRankEquiv L K b).1 = (L.choose K - (L - i).choose K) + Finset.lexRank tail ∧
      ∀ k : Fin (K - 1),
        ((tail.orderEmbOfFin htail) k).1 + (i + 1) =
          (b.1 ⟨k.1 + 1, by omega⟩).1 := by
  subst hLn
  have hKn : K ≤ n := add_lt_of_sub_eq rfl hK b.2 hi.symm
  have hnpos : 1 ≤ n := hK.trans hKn
  let A : Finset (Fin (n + i)) := Finset.univ.image b.1
  have hAcard : A.card = K := by
    rw [Finset.card_image_of_injective _ b.2.injective, Finset.card_univ, Fintype.card_fin]
  let B : Finset (Fin n) := Finset.univ.filter fun y : Fin n ↦ ⟨i + y.1, by omega⟩ ∈ A
  have hB_mem : ∀ y : Fin n, y ∈ B ↔ ⟨i + y.1, by omega⟩ ∈ A := by
    intro y; simp [B]
  have hA_eq : A = shiftRight n i B := by
    ext x
    rw [mem_shiftRight_iff]
    constructor
    · intro hxA
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hxA
      have hge := strictMono_fin_add_le b.2 hK k
      have hix : i ≤ (b.1 k).1 := by omega
      have hsub : (b.1 k).1 - i < n := by omega
      refine ⟨hix, hsub, (hB_mem _).mpr ?_⟩
      convert Finset.mem_image_of_mem b.1 (Finset.mem_univ k) using 1
      exact Fin.ext (by simp; omega)
    · rintro ⟨hix, hsub, hyB⟩
      have hyA := (hB_mem ⟨x.1 - i, hsub⟩).mp hyB
      convert hyA using 1
      exact Fin.ext (by simp; omega)
  have hBcard : B.card = K := by
    rw [← card_shiftRight n i B, ← hA_eq, hAcard]
  have hrank : Finset.lexRank A = ((n + i).choose K - n.choose K) + Finset.lexRank B := by
    rw [hA_eq, lexRank_shiftRight (by omega : 1 ≤ B.card), hBcard]
  have h0B : (⟨0, hnpos⟩ : Fin n) ∈ B := by
    rw [hB_mem]
    convert Finset.mem_image_of_mem b.1 (Finset.mem_univ ⟨0, hK⟩) using 1
    exact Fin.ext (by simp [hi])
  have hne_sub : n + i - i = n := by omega
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hm1 : m = n + i - i - 1 := by omega
  let B' : Finset (Fin (m + 1)) := B.map (Fin.castOrderIso hm).toEmbedding
  have hB'0 : (0 : Fin (m + 1)) ∈ B' := by
    rw [Finset.mem_map]
    exact ⟨⟨0, hnpos⟩, h0B, rfl⟩
  have hB'_rank : Finset.lexRank B = Finset.lexRank (Finset.dropZero B') := by
    have hcast : ∀ {a c : ℕ} (h : a = c) (S : Finset (Fin a)),
        Finset.lexRank (S.map (Fin.castOrderIso h).toEmbedding) = Finset.lexRank S := by
      intro a c h S; subst h; simp
    rw [← hcast hm B, Finset.lexRank_of_mem_zero hB'0]
  let tail : Finset (Fin (n + i - i - 1)) :=
    (Finset.dropZero B').map (Fin.castOrderIso hm1).toEmbedding
  have htail_card : tail.card = K - 1 := by
    rw [Finset.card_map, Finset.card_dropZero_of_mem hB'0, Finset.card_map, hBcard]
  have htail_rank : Finset.lexRank tail = Finset.lexRank (Finset.dropZero B') := by
    have hcast : ∀ {a c : ℕ} (h : a = c) (S : Finset (Fin a)),
        Finset.lexRank (S.map (Fin.castOrderIso h).toEmbedding) = Finset.lexRank S := by
      intro a c h S; subst h; simp
    exact hcast hm1 (Finset.dropZero B')
  refine ⟨tail, htail_card, ?_, fun k ↦ ?_⟩
  · rw [sfeRankEquiv_apply, show Finset.univ.image b.1 = A from rfl, hrank, hB'_rank,
      ← htail_rank]
    rw [show (n + i).choose K - n.choose K = (n + i).choose K - (n + i - i).choose K by
      rw [hne_sub]]
  · let g : Fin (K - 1) → Fin (n + i - i - 1) :=
      fun j ↦ ⟨(b.1 ⟨j.1 + 1, by omega⟩).1 - (i + 1), by
        have hlt := (b.1 ⟨j.1 + 1, by omega⟩).isLt
        have hj := j.isLt
        omega⟩
    have hg_mono : StrictMono g := fun j₁ j₂ hj ↦ by
      have h01 : (b.1 ⟨0, hK⟩).1 < (b.1 ⟨j₁.1 + 1, by omega⟩).1 :=
        b.2 (Fin.mk_lt_mk.mpr (Nat.zero_lt_succ j₁.1))
      have h12 : (b.1 ⟨j₁.1 + 1, by omega⟩).1 < (b.1 ⟨j₂.1 + 1, by omega⟩).1 :=
        b.2 (Fin.mk_lt_mk.mpr (Nat.add_lt_add_right (Fin.lt_def.mp hj) 1))
      change g j₁ < g j₂
      rw [Fin.lt_def]
      dsimp [g]
      omega
    have hg_mem : ∀ j : Fin (K - 1), g j ∈ tail := fun j ↦ by
      rw [Finset.mem_map]
      refine ⟨⟨(g j).1, by omega⟩, ?_, Fin.ext rfl⟩
      rw [Finset.mem_dropZero, Finset.mem_map]
      refine ⟨⟨(g j).1 + 1, by omega⟩, (hB_mem _).mpr ?_, Fin.ext (by simp [Fin.succ])⟩
      have h0j : (b.1 ⟨0, hK⟩).1 < (b.1 ⟨j.1 + 1, by omega⟩).1 :=
        b.2 (Fin.mk_lt_mk.mpr (Nat.zero_lt_succ j.1))
      convert Finset.mem_image_of_mem b.1 (Finset.mem_univ ⟨j.1 + 1, by omega⟩) using 1
      exact Fin.ext (by simp [g]; omega)
    have huniq := Finset.orderEmbOfFin_unique htail_card hg_mem hg_mono
    have hgk := congrFun huniq k
    have h0k : (b.1 ⟨0, hK⟩).1 < (b.1 ⟨k.1 + 1, by omega⟩).1 :=
      b.2 (Fin.mk_lt_mk.mpr (Nat.zero_lt_succ k.1))
    rw [← hgk]
    dsimp [g]
    omega

private theorem sfe_tail_decomposition {L K : ℕ} (hK : 1 ≤ K)
    (b : {b : Fin K → Fin L // StrictMono b}) :
    let i := (b.1 ⟨0, hK⟩).1
    ∃ (tail : Finset (Fin (L - i - 1))) (htail : tail.card = K - 1),
      (sfeRankEquiv L K b).1 = (L.choose K - (L - i).choose K) + Finset.lexRank tail ∧
      ∀ k : Fin (K - 1),
        ((tail.orderEmbOfFin htail) k).1 + (i + 1) =
          (b.1 ⟨k.1 + 1, by omega⟩).1 := by
  have hi_le : (b.1 ⟨0, hK⟩).1 ≤ L := Nat.le_of_lt (b.1 ⟨0, hK⟩).isLt
  obtain ⟨n, hLn⟩ := Nat.exists_eq_add_of_le' hi_le
  exact tail_decomposition_aux hLn hK rfl

/-- Interval characterization for the first coordinate: for `1 ≤ K ≤ L` and
`d : Fin (L.choose K)`, `b.1 0 = i` if and only if
`L.choose K - (L - i).choose K ≤ d.1 ∧ d.1 < L.choose K - (L - (i + 1)).choose K`. -/
theorem sfeFirstCoord_eq_iff {L K : ℕ} (hK : 1 ≤ K)
    (d : Fin (L.choose K)) (i : ℕ) :
    (((sfeRankEquiv L K).symm d).1 ⟨0, hK⟩).1 = i ↔
      L.choose K - (L - i).choose K ≤ d.1 ∧
        d.1 < L.choose K - (L - (i + 1)).choose K := by
  set b := (sfeRankEquiv L K).symm d
  set j := (b.1 ⟨0, hK⟩).1
  have hbd : (sfeRankEquiv L K b).1 = d.1 :=
    congrArg Fin.val ((sfeRankEquiv L K).apply_symm_apply d)
  obtain ⟨tail, htail_card, hrank, _⟩ := sfe_tail_decomposition hK b
  have hj_lt : j < L := (b.1 ⟨0, hK⟩).isLt
  have htail_lt : Finset.lexRank tail < (L - j - 1).choose (K - 1) :=
    Finset.lexRank_lt_choose htail_card
  have htail_lt' : Finset.lexRank tail < (L - (j + 1)).choose (K - 1) := by
    convert htail_lt using 2
  have hchoose_le : (L - j).choose K ≤ L.choose K :=
    Nat.choose_le_choose K (Nat.sub_le L j)
  have hstep : (L - j).choose K - (L - (j + 1)).choose K = (L - (j + 1)).choose (K - 1) :=
    choose_sub_choose_succ hK hj_lt
  have hchoose_le1 : (L - (j + 1)).choose K ≤ (L - j).choose K :=
    Nat.choose_le_choose K (Nat.sub_le_sub_left (Nat.le_succ j) L)
  have hj_bounds :
      L.choose K - (L - j).choose K ≤ d.1 ∧
        d.1 < L.choose K - (L - (j + 1)).choose K := by
    rw [← hbd, hrank]
    change L.choose K - (L - j).choose K ≤
        L.choose K - (L - j).choose K + Finset.lexRank tail ∧
      L.choose K - (L - j).choose K + Finset.lexRank tail <
        L.choose K - (L - (j + 1)).choose K
    omega
  constructor
  · rintro rfl
    exact hj_bounds
  · rintro ⟨hlo, hhi⟩
    rcases lt_trichotomy j i with hji | rfl | hij
    · have hle : (L - i).choose K ≤ (L - (j + 1)).choose K :=
        Nat.choose_le_choose K (by omega)
      omega
    · rfl
    · have hle : (L - j).choose K ≤ (L - (i + 1)).choose K :=
        Nat.choose_le_choose K (by omega)
      omega

/-- Additive combinadic rank identity for strictly increasing `K`-tuples in `Fin L`. -/
theorem sfeRank_explicit_add {L K : ℕ} (hK : 1 ≤ K)
    (b : {b : Fin K → Fin L // StrictMono b}) :
    (sfeRankEquiv L K b).1 +
      (∑ k : Fin (K - 1), (L - (b.1 ⟨k.1, by omega⟩).1 - 1).choose (K - k.1)) +
      (L - (b.1 ⟨K - 1, by omega⟩).1).choose 1 = L.choose K := by
  induction K generalizing L with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      simp only [Nat.sub_self]
      have hsum0 : (∑ k : Fin 0, (L - (b.1 ⟨k.1, by omega⟩).1 - 1).choose (1 - k.1)) = 0 :=
        Fin.sum_univ_zero _
      rw [hsum0, Nat.add_zero]
      have hb1 : ∀ {m : ℕ} (hm : m = 1) (f : {f : Fin m → Fin L // StrictMono f}),
          (sfeRankEquiv L m f).1 + (L - (f.1 ⟨0, by omega⟩).1).choose 1 = L.choose m := by
        intro m hm f
        subst hm
        obtain ⟨tail, htail_card, hrank, _⟩ := sfe_tail_decomposition (by omega) f
        have htail_empty : tail = ∅ := Finset.card_eq_zero.mp htail_card
        rw [htail_empty, Finset.lexRank_empty, Nat.add_zero] at hrank
        have hle : (L - (f.1 ⟨0, by omega⟩).1).choose 1 ≤ L.choose 1 :=
          Nat.choose_le_choose 1 (Nat.sub_le L _)
        conv at hrank => rhs; rw [Nat.choose_one_right, Nat.choose_one_right]
        conv_lhs => arg 2; rw [Nat.choose_one_right]
        conv_rhs => rw [Nat.choose_one_right]
        rw [Nat.choose_one_right, Nat.choose_one_right] at hle
        omega
      exact hb1 rfl b
    | succ k' =>
      set i := (b.1 ⟨0, hK⟩).1
      obtain ⟨tail, htail_card, hrank, htail_emb⟩ := sfe_tail_decomposition hK b
      let b' : {f : Fin (k' + 1) → Fin (L - i - 1) // StrictMono f} :=
        ⟨tail.orderEmbOfFin htail_card, (tail.orderEmbOfFin htail_card).strictMono⟩
      have hb'_rank : (sfeRankEquiv (L - i - 1) (k' + 1) b').1 = Finset.lexRank tail := by
        rw [sfeRankEquiv_apply, Finset.image_orderEmbOfFin_univ tail htail_card]
      have ih_b' := ih (by omega) b'
      rw [hb'_rank] at ih_b'
      simp only [Nat.add_sub_cancel] at ih_b'
      have hih_sum :
          (∑ k : Fin (k' + 1 - 1),
            (L - i - 1 - (b'.1 ⟨k.1, by omega⟩).1 - 1).choose (k' + 1 - k.1)) =
            ∑ j : Fin k',
              (L - i - 1 - (b'.1 ⟨j.1, by omega⟩).1 - 1).choose (k' + 1 - j.1) :=
        Fintype.sum_equiv (Fin.castOrderIso (Nat.add_sub_cancel k' 1)).toEquiv _ _
          fun _ ↦ rfl
      rw [hih_sum] at ih_b'
      have hb_shift : ∀ j : Fin k',
          L - i - 1 - (b'.1 ⟨j.1, by omega⟩).1 = L - (b.1 ⟨j.1 + 1, by omega⟩).1 := by
        intro j
        have heq := htail_emb ⟨j.1, by omega⟩
        dsimp only [b']
        change ((tail.orderEmbOfFin htail_card) ⟨j.1, by omega⟩).1 + (i + 1) =
          (b.1 ⟨j.1 + 1, by omega⟩).1 at heq
        dsimp only [i]
        omega
      have hb_last :
          L - i - 1 - (b'.1 ⟨k', by omega⟩).1 = L - (b.1 ⟨k' + 1, by omega⟩).1 := by
        have heq := htail_emb ⟨k', by omega⟩
        dsimp only [b']
        change ((tail.orderEmbOfFin htail_card) ⟨k', by omega⟩).1 + (i + 1) =
          (b.1 ⟨k' + 1, by omega⟩).1 at heq
        dsimp only [i]
        omega
      have hsum_cast :
          (∑ k : Fin (k' + 1 + 1 - 1),
            (L - (b.1 ⟨k.1, by omega⟩).1 - 1).choose (k' + 1 + 1 - k.1)) =
            ∑ j : Fin (k' + 1), (L - (b.1 ⟨j.1, by omega⟩).1 - 1).choose (k' + 1 + 1 - j.1) :=
        Fintype.sum_equiv (Fin.castOrderIso (Nat.add_sub_cancel (k' + 1) 1)).toEquiv _ _
          fun _ ↦ rfl
      have hsum_split :
          (∑ j : Fin (k' + 1), (L - (b.1 ⟨j.1, by omega⟩).1 - 1).choose (k' + 1 + 1 - j.1)) =
            (L - i - 1).choose (k' + 1 + 1) +
              ∑ j : Fin k', (L - i - 1 - (b'.1 ⟨j.1, by omega⟩).1 - 1).choose (k' + 1 - j.1) := by
        rw [Fin.sum_univ_succ]
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [Fin.val_succ]
        rw [hb_shift j]
        congr 1
        omega
      have hpas : (L - i - 1).choose (k' + 1) + (L - i - 1).choose (k' + 1 + 1) =
          (L - i).choose (k' + 1 + 1) := by
        have hi_lt : i < L := (b.1 ⟨0, hK⟩).isLt
        have hsub : L - i = (L - i - 1) + 1 := by omega
        conv_rhs => rw [hsub, Nat.choose_succ_succ']
      have hle : (L - i).choose (k' + 1 + 1) ≤ L.choose (k' + 1 + 1) :=
        Nat.choose_le_choose (k' + 1 + 1) (Nat.sub_le L i)
      rw [hb_last] at ih_b'
      rw [hrank, hsum_cast, hsum_split]
      change L.choose (k' + 1 + 1) - (L - i).choose (k' + 1 + 1) + Finset.lexRank tail +
          ((L - i - 1).choose (k' + 1 + 1) +
            ∑ j : Fin k', (L - i - 1 - (b'.1 ⟨j.1, by omega⟩).1 - 1).choose (k' + 1 - j.1)) +
          (L - (b.1 ⟨k' + 1, by omega⟩).1).choose 1 = L.choose (k' + 1 + 1)
      omega

/-- Explicit simplified combinadic rank formula:
`d = L.choose K - (∑ k : Fin (K - 1), (L - b_k - 1).choose (K - k)) - (L - b_{K-1}).choose 1`. -/
theorem sfeRank_explicit_sub {L K : ℕ} (hK : 1 ≤ K)
    (b : {b : Fin K → Fin L // StrictMono b}) :
    (sfeRankEquiv L K b).1 =
      L.choose K -
        (∑ k : Fin (K - 1), (L - (b.1 ⟨k.1, by omega⟩).1 - 1).choose (K - k.1)) -
        (L - (b.1 ⟨K - 1, by omega⟩).1).choose 1 := by
  have h := sfeRank_explicit_add hK b
  omega

/-- Explicit combinadic rank formula in Pascal difference form:
`d = L.choose K - ∑ k : Fin (K - 1),`
`  ((L - b_k).choose (K - k) - (L - b_k - 1).choose (K - k - 1)) - (L - b_{K-1}).choose 1`. -/
theorem sfeRank_explicit {L K : ℕ} (hK : 1 ≤ K)
    (b : {b : Fin K → Fin L // StrictMono b}) :
    (sfeRankEquiv L K b).1 =
      L.choose K -
        (∑ k : Fin (K - 1),
          ((L - (b.1 ⟨k.1, by omega⟩).1).choose (K - k.1) -
            (L - (b.1 ⟨k.1, by omega⟩).1 - 1).choose (K - k.1 - 1))) -
        (L - (b.1 ⟨K - 1, by omega⟩).1).choose 1 := by
  rw [sfeRank_explicit_sub hK b]
  congr 2
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk_lt : k.1 < K - 1 := k.isLt
  have hbk_lt : (b.1 ⟨k.1, by omega⟩).1 < L := (b.1 ⟨k.1, by omega⟩).isLt
  have hpas2 :
      (L - (b.1 ⟨k.1, by omega⟩).1).choose (K - k.1) =
        (L - (b.1 ⟨k.1, by omega⟩).1 - 1).choose (K - k.1 - 1) +
          (L - (b.1 ⟨k.1, by omega⟩).1 - 1).choose (K - k.1) := by
    have hsub2 : L - (b.1 ⟨k.1, by omega⟩).1 = (L - (b.1 ⟨k.1, by omega⟩).1 - 1) + 1 := by omega
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : K - k.1 ≠ 0)
    rw [hsub2, hm, Nat.choose_succ_succ']
    simp
  omega

/-- For `K = 1`, the explicit combinadic rank formula evaluates to `(b.1 0).1`. -/
theorem sfeRank_explicit_one {L : ℕ} (b : {b : Fin 1 → Fin L // StrictMono b}) :
    (sfeRankEquiv L 1 b).1 = (b.1 0).1 := by
  have h := sfeRank_explicit_sub (le_refl 1) b
  simp only [Nat.sub_self] at h
  have hsum0 : (∑ k : Fin 0, (L - (b.1 ⟨k.1, by omega⟩).1 - 1).choose (1 - k.1)) = 0 :=
    Fin.sum_univ_zero _
  rw [hsum0, Nat.sub_zero] at h
  conv at h =>
    rhs
    rw [Nat.choose_one_right, Nat.choose_one_right]
  change (sfeRankEquiv L 1 b).1 = L - (L - (b.1 0).1) at h
  have hlt : (b.1 0).1 < L := (b.1 0).isLt
  omega

/-- Repaired recursive reduction: when `2 ≤ K ≤ L` and `b := (sfeRankEquiv L K).symm d` has
`b_0 = i`, the reduced index `d' = d - (L.choose K - (L - i).choose K)` satisfies
`d' < (L - i - 1).choose (K - 1)` and unranking `(L - i - 1, K - 1, d')` shifted by `+(i + 1)`
equals `(b_1, ..., b_{K-1})`. -/
theorem sfeTail_eq_unrank_shift {L K : ℕ} (hK : 2 ≤ K)
    (d : Fin (L.choose K)) {i : ℕ}
    (hi : (((sfeRankEquiv L K).symm d).1 ⟨0, by omega⟩).1 = i) :
    ∃ hd' : d.1 - (L.choose K - (L - i).choose K) < (L - i - 1).choose (K - 1),
      ∀ k : Fin (K - 1),
        (((sfeRankEquiv (L - i - 1) (K - 1)).symm
            ⟨d.1 - (L.choose K - (L - i).choose K), hd'⟩).1 k).1 + (i + 1) =
          (((sfeRankEquiv L K).symm d).1 ⟨k.1 + 1, by omega⟩).1 := by
  set b := (sfeRankEquiv L K).symm d
  have hbd : (sfeRankEquiv L K b).1 = d.1 :=
    congrArg Fin.val ((sfeRankEquiv L K).apply_symm_apply d)
  have hi_le : i ≤ L := Nat.le_of_lt (hi ▸ (b.1 ⟨0, by omega⟩).isLt)
  obtain ⟨n, hLn⟩ := Nat.exists_eq_add_of_le' hi_le
  obtain ⟨tail, htail_card, hrank, htail_emb⟩ := tail_decomposition_aux hLn (by omega) hi
  have htail_lt : Finset.lexRank tail < (L - i - 1).choose (K - 1) :=
    Finset.lexRank_lt_choose htail_card
  have hle_choose : (L - i).choose K ≤ L.choose K :=
    Nat.choose_le_choose K (Nat.sub_le L i)
  have hd'_eq : d.1 - (L.choose K - (L - i).choose K) = Finset.lexRank tail := by
    omega
  refine ⟨hd'_eq ▸ htail_lt, fun k ↦ ?_⟩
  have hfin : (⟨d.1 - (L.choose K - (L - i).choose K), hd'_eq ▸ htail_lt⟩ :
      Fin ((L - i - 1).choose (K - 1))) =
      sfeRankEquiv (L - i - 1) (K - 1)
        ⟨tail.orderEmbOfFin htail_card, (tail.orderEmbOfFin htail_card).strictMono⟩ := by
    apply Fin.ext
    dsimp only [Fin.val_mk]
    rw [sfeRankEquiv_apply, Finset.image_orderEmbOfFin_univ tail htail_card, hd'_eq]
  rw [hfin, Equiv.symm_apply_apply]
  exact htail_emb k

private lemma sfeRankEquiv_symm_congr_L {L₁ L₂ K : ℕ} (hL : L₁ = L₂) {d : ℕ}
    (h₁ : d < L₁.choose K) (h₂ : d < L₂.choose K) :
    Fin.val ∘ ((sfeRankEquiv L₁ K).symm ⟨d, h₁⟩).1 =
      Fin.val ∘ ((sfeRankEquiv L₂ K).symm ⟨d, h₂⟩).1 := by
  subst hL
  rfl

/-- Counterexample to the literal recursive subproblem size `L - b_0`: at `L = 5, K = 3, d = 8`,
`b = (1, 3, 4)` has `b_0 = 1` and `d' = 2`, whereas unranking `(5 - 1, 2, 2)` yields `(0, 3)`,
whose shift by `+1` gives `(1, 4) ≠ (3, 4)` and whose shift by `+(b_0 + 1) = +2` exceeds
`L - 1`. -/
theorem sfeRecursive_literal_counterexample :
    let b := ((sfeRankEquiv 5 3).symm ⟨8, by decide⟩).1
    b = ![1, 3, 4] ∧
      8 - (Nat.choose 5 3 - Nat.choose (5 - (b 0).1) 3) = 2 ∧
      ∀ (h42 : 2 < (5 - (b 0).1).choose 2) (h32 : 2 < (5 - (b 0).1 - 1).choose 2),
        Fin.val ∘ ((sfeRankEquiv (5 - (b 0).1) 2).symm ⟨2, h42⟩).1 = ![0, 3] ∧
        (((sfeRankEquiv (5 - (b 0).1) 2).symm ⟨2, h42⟩).1 0).1 + 1 ≠ (b 1).1 ∧
        5 ≤ (((sfeRankEquiv (5 - (b 0).1) 2).symm ⟨2, h42⟩).1 1).1 + ((b 0).1 + 1) ∧
        Fin.val ∘ ((sfeRankEquiv (5 - (b 0).1 - 1) 2).symm ⟨2, h32⟩).1 = ![1, 2] := by
  have hb : ((sfeRankEquiv 5 3).symm ⟨8, by decide⟩).1 = ![1, 3, 4] :=
    sfeRankEquiv_symm_eq_of_eq (by decide) (by decide) (by decide)
  have hb42 : ((sfeRankEquiv 4 2).symm ⟨2, by decide⟩).1 = ![0, 3] :=
    sfeRankEquiv_symm_eq_of_eq (by decide) (by decide) (by decide)
  have hb32 : ((sfeRankEquiv 3 2).symm ⟨2, by decide⟩).1 = ![1, 2] :=
    sfeRankEquiv_symm_eq_of_eq (by decide) (by decide) (by decide)
  refine ⟨hb, ?_, fun h42 h32 ↦ ?_⟩
  · rw [hb]; decide
  · have hL4 : 5 - (((sfeRankEquiv 5 3).symm ⟨8, by decide⟩).1 0).1 = 4 := by
      rw [hb]; rfl
    have hL3 : 5 - (((sfeRankEquiv 5 3).symm ⟨8, by decide⟩).1 0).1 - 1 = 3 := by
      rw [hb]; rfl
    have hval4 : Fin.val ∘
        ((sfeRankEquiv (5 - (((sfeRankEquiv 5 3).symm ⟨8, by decide⟩).1 0).1) 2).symm
          ⟨2, h42⟩).1 = ![0, 3] := by
      have hc := sfeRankEquiv_symm_congr_L hL4 h42 (by decide)
      ext j
      have hcj := congrFun hc j
      simp only [Function.comp_apply] at hcj ⊢
      rw [hcj, hb42]
      rcases j with ⟨_ | _ | _, hj⟩
      · rfl
      · rfl
      · exfalso; omega
    have hval3 : Fin.val ∘
        ((sfeRankEquiv (5 - (((sfeRankEquiv 5 3).symm ⟨8, by decide⟩).1 0).1 - 1) 2).symm
          ⟨2, h32⟩).1 = ![1, 2] := by
      have hc := sfeRankEquiv_symm_congr_L hL3 h32 (by decide)
      ext j
      have hcj := congrFun hc j
      simp only [Function.comp_apply] at hcj ⊢
      rw [hcj, hb32]
      rcases j with ⟨_ | _ | _, hj⟩
      · rfl
      · rfl
      · exfalso; omega
    refine ⟨hval4, ?_, ?_, hval3⟩
    · have h0 := congrFun hval4 0
      have hb1 : (((sfeRankEquiv 5 3).symm ⟨8, by decide⟩).1 1).1 = 3 := by
        rw [hb]; rfl
      simp only [Function.comp_apply, Matrix.cons_val_zero] at h0
      omega
    · have h1 := congrFun hval4 1
      have hb0 : (((sfeRankEquiv 5 3).symm ⟨8, by decide⟩).1 0).1 = 1 := by
        rw [hb]; rfl
      simp only [Function.comp_apply, Matrix.cons_val_one, Matrix.cons_val_zero] at h1
      omega

end CountingAndRank

/-! ### 3. Appendix A Inequalities, `\bar{i}(L, K)`, and Decrement Search -/

section AppendixA

/-- Equivalent normalized real ratio form of the first-coordinate condition:
`L.choose K - (L - i).choose K ≤ d < L.choose K - (L - (i + 1)).choose K` holds if and only if
`(L - (i + 1)).choose K / L.choose K < 1 - d / L.choose K ≤ (L - i).choose K / L.choose K`. -/
theorem sfeFirstCoord_real_iff {L K : ℕ} (hKL : K ≤ L) (d i : ℕ) :
    (L.choose K - (L - i).choose K ≤ d ∧ d < L.choose K - (L - (i + 1)).choose K) ↔
      (((L - (i + 1)).choose K : ℝ) / L.choose K < 1 - (d : ℝ) / L.choose K ∧
        1 - (d : ℝ) / L.choose K ≤ ((L - i).choose K : ℝ) / L.choose K) := by
  have hposN : 0 < L.choose K := Nat.choose_pos hKL
  have hpos : (0 : ℝ) < L.choose K := Nat.cast_pos.mpr hposN
  have hle0 : (L - i).choose K ≤ L.choose K := Nat.choose_le_choose K (Nat.sub_le L i)
  have hle1 : (L - (i + 1)).choose K ≤ L.choose K :=
    Nat.choose_le_choose K (Nat.sub_le L (i + 1))
  have h1 : L.choose K - (L - i).choose K ≤ d ↔
      1 - (d : ℝ) / L.choose K ≤ ((L - i).choose K : ℝ) / L.choose K := by
    rw [← Nat.cast_le (α := ℝ), Nat.cast_sub hle0]
    constructor <;> intro h
    · rw [le_div_iff₀ hpos]
      nlinarith [div_mul_cancel₀ (d : ℝ) hpos.ne']
    · have hm := mul_le_mul_of_nonneg_right h hpos.le
      rw [sub_mul, one_mul, div_mul_cancel₀ _ hpos.ne', div_mul_cancel₀ _ hpos.ne'] at hm
      linarith
  have h2 : d < L.choose K - (L - (i + 1)).choose K ↔
      ((L - (i + 1)).choose K : ℝ) / L.choose K < 1 - (d : ℝ) / L.choose K := by
    rw [← Nat.cast_lt (α := ℝ), Nat.cast_sub hle1]
    constructor <;> intro h
    · rw [div_lt_iff₀ hpos]
      nlinarith [div_mul_cancel₀ (d : ℝ) hpos.ne']
    · have hm := mul_lt_mul_of_pos_right h hpos
      rw [sub_mul, one_mul, div_mul_cancel₀ _ hpos.ne', div_mul_cancel₀ _ hpos.ne'] at hm
      linarith
  exact (and_congr h1 h2).trans and_comm

/-- Real ratio monotonicity (`\eqref{RatioBound}`): for `0 ≤ m`, `0 ≤ p < L`,
`(L - m - p) / (L - p) = 1 - m / (L - p) ≤ 1 - m / L = (L - m) / L`. -/
theorem sfeRatioBound_real {L m p : ℝ} (hm : 0 ≤ m) (hp : 0 ≤ p) (hpL : p < L) :
    (L - m - p) / (L - p) = 1 - m / (L - p) ∧
      1 - m / (L - p) ≤ 1 - m / L ∧
      1 - m / L = (L - m) / L := by
  have hL : 0 < L := hp.trans_lt hpL
  have hLp : 0 < L - p := sub_pos.mpr hpL
  refine ⟨?_, ?_, ?_⟩
  · field_simp
    ring
  · have hdiv : m / L ≤ m / (L - p) :=
      div_le_div_of_nonneg_left hm hLp (sub_le_self L hp)
    linarith
  · field_simp

/-- Natural-number ratio monotonicity (`\eqref{RatioBound}`): for `p < L` and `m + p ≤ L`,
`(L - m - p : ℝ) / (L - p) = 1 - m / (L - p) ≤ 1 - m / L = (L - m : ℝ) / L`. -/
theorem sfeRatioBound {L m p : ℕ} (hpL : p < L) (hm : m + p ≤ L) :
    ((L - m - p : ℕ) : ℝ) / ((L - p : ℕ) : ℝ) = 1 - (m : ℝ) / ((L - p : ℕ) : ℝ) ∧
      1 - (m : ℝ) / ((L - p : ℕ) : ℝ) ≤ 1 - (m : ℝ) / L ∧
      1 - (m : ℝ) / L = ((L - m : ℕ) : ℝ) / L := by
  have hr := sfeRatioBound_real (m := (m : ℝ)) (p := (p : ℝ)) (L := (L : ℝ))
    (Nat.cast_nonneg m) (Nat.cast_nonneg p) (Nat.cast_lt.mpr hpL)
  rw [Nat.cast_sub (by omega : p ≤ L - m), Nat.cast_sub (by omega : m ≤ L),
    Nat.cast_sub (Nat.le_of_lt hpL)]
  exact hr

private lemma choose_mul_factorial_eq_prod (n K : ℕ) :
    (n.choose K : ℝ) * (K.factorial : ℝ) = ∏ p ∈ Finset.range K, ((n : ℝ) - p) := by
  induction K with
  | zero => simp
  | succ K ih =>
    by_cases hnK : n ≤ K
    · have h0 : n.choose (K + 1) = 0 := Nat.choose_eq_zero_of_lt (Nat.lt_succ_of_le hnK)
      rw [h0, Nat.cast_zero, zero_mul]
      have hmem : n ∈ Finset.range (K + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hnK)
      exact (Finset.prod_eq_zero hmem (sub_self (n : ℝ))).symm
    · have hKn : K < n := Nat.lt_of_not_ge hnK
      rw [Finset.prod_range_succ, ← ih]
      have hdesc : n.choose (K + 1) * (K + 1).factorial = n.descFactorial (K + 1) :=
        (mul_comm _ _).trans (Nat.descFactorial_eq_factorial_mul_choose n (K + 1)).symm
      have hdesc' : n.choose K * K.factorial = n.descFactorial K :=
        (mul_comm _ _).trans (Nat.descFactorial_eq_factorial_mul_choose n K).symm
      have hdesc_r : (n.choose (K + 1) : ℝ) * ((K + 1).factorial : ℝ) =
          (n.descFactorial (K + 1) : ℝ) := by exact_mod_cast hdesc
      have hdesc'_r : (n.choose K : ℝ) * (K.factorial : ℝ) = (n.descFactorial K : ℝ) := by
        exact_mod_cast hdesc'
      rw [hdesc_r, hdesc'_r, Nat.descFactorial_succ, Nat.cast_mul,
        Nat.cast_sub (Nat.le_of_lt hKn)]
      ring

private lemma choose_sub_div_choose_eq_prod {L K m : ℕ} (hKL : K ≤ L) (hm : m ≤ L) :
    ((L - m).choose K : ℝ) / L.choose K =
      ∏ p ∈ Finset.range K, (((L : ℝ) - m - p) / ((L : ℝ) - p)) := by
  have hnum := choose_mul_factorial_eq_prod (L - m) K
  have hden := choose_mul_factorial_eq_prod L K
  have hfac_pos : (0 : ℝ) < K.factorial := Nat.cast_pos.mpr (Nat.factorial_pos K)
  have hden_pos : (0 : ℝ) < L.choose K := Nat.cast_pos.mpr (Nat.choose_pos hKL)
  rw [Nat.cast_sub hm] at hnum
  have hprod_den_ne : (∏ p ∈ Finset.range K, ((L : ℝ) - p)) ≠ 0 := by
    rw [← hden]
    exact mul_ne_zero hden_pos.ne' hfac_pos.ne'
  rw [Finset.prod_div_distrib]
  have hnum' : ∏ p ∈ Finset.range K, ((L : ℝ) - m - p) =
      ((L - m).choose K : ℝ) * (K.factorial : ℝ) := by
    simpa [sub_sub] using hnum.symm
  rw [hnum', ← hden]
  field_simp [hden_pos.ne', hfac_pos.ne']

/-- Upper bound in `\eqref{Bound1}`: for `K ≤ L` and `m ≤ L`,
`(L - m).choose K / L.choose K ≤ ((L - m) / L) ^ K`. -/
theorem sfeBound1_upper {L K m : ℕ} (hKL : K ≤ L) (hm : m ≤ L) :
    ((L - m).choose K : ℝ) / L.choose K ≤ (((L : ℝ) - m) / L) ^ K := by
  by_cases hmK : m ≤ L - K
  · rw [choose_sub_div_choose_eq_prod hKL hm]
    have hpow : (((L : ℝ) - m) / L) ^ K = ∏ _p ∈ Finset.range K, (((L : ℝ) - m) / L) := by
      rw [Finset.prod_const, Finset.card_range]
    rw [hpow]
    refine Finset.prod_le_prod₀ (fun p hp ↦ ?_) (fun p hp ↦ ?_)
    · have hpK : p < K := Finset.mem_range.mp hp
      have hpL : (p : ℝ) ≤ (L : ℝ) - m := by
        exact_mod_cast (by omega : p ≤ L - m)
      have hden : 0 < (L : ℝ) - p := sub_pos.mpr (Nat.cast_lt.mpr (by omega : p < L))
      exact div_nonneg (by linarith) hden.le
    · have hpK : p < K := Finset.mem_range.mp hp
      have hr := sfeRatioBound_real (m := (m : ℝ)) (p := (p : ℝ)) (L := (L : ℝ))
        (Nat.cast_nonneg m) (Nat.cast_nonneg p) (Nat.cast_lt.mpr (by omega : p < L))
      linarith [hr.1, hr.2.1, hr.2.2]
  · have hlt : L - m < K := by omega
    rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, zero_div]
    have hnonneg : 0 ≤ ((L : ℝ) - m) / L :=
      div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hm)) (Nat.cast_nonneg L)
    exact pow_nonneg hnonneg K

private lemma pow_le_choose_sub_div_choose_aux {L K n : ℕ} (hK : 1 ≤ K) (hKL : K ≤ L)
    (hn : n ≤ L - K + 1) :
    (((L : ℝ) - n - (K - 1)) / ((L : ℝ) - (K - 1))) ^ K ≤
      ((L - n).choose K : ℝ) / L.choose K := by
  by_cases hn_eq : n = L - K + 1
  · have hlt : L - n < K := by omega
    rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, zero_div]
    have hnum0 : (L : ℝ) - n - ((K : ℝ) - 1) = 0 := by
      have : (n : ℝ) = (L : ℝ) - K + 1 := by
        have : L - K + 1 ≤ L := by omega
        rw [hn_eq, Nat.cast_add, Nat.cast_sub hKL]
        norm_num
      linarith
    rw [hnum0, zero_div, zero_pow (by omega : K ≠ 0)]
  · have hnK : n ≤ L - K := by omega
    rw [choose_sub_div_choose_eq_prod hKL (by omega : n ≤ L)]
    have hpow : (((L : ℝ) - n - (K - 1)) / ((L : ℝ) - (K - 1))) ^ K =
        ∏ _p ∈ Finset.range K, (((L : ℝ) - n - (K - 1)) / ((L : ℝ) - (K - 1))) := by
      rw [Finset.prod_const, Finset.card_range]
    rw [hpow]
    refine Finset.prod_le_prod₀ (fun p _ ↦ ?_) (fun p hp ↦ ?_)
    · have hnum : 0 ≤ (L : ℝ) - n - (K - 1) := by
        have : (n : ℝ) + (K - 1) ≤ L := by exact_mod_cast (by omega : n + (K - 1) ≤ L)
        linarith
      have hden : 0 < (L : ℝ) - (K - 1) := by
        have : (K : ℝ) - 1 < L := by exact_mod_cast (by omega : K - 1 < L)
        linarith
      exact div_nonneg hnum hden.le
    · have hpK : p < K := Finset.mem_range.mp hp
      have hp_le : (p : ℝ) ≤ (K : ℝ) - 1 := by exact_mod_cast (by omega : p ≤ K - 1)
      have hden1 : 0 < (L : ℝ) - (K - 1) := by
        have : (K : ℝ) - 1 < L := by exact_mod_cast (by omega : K - 1 < L)
        linarith
      have hden2 : 0 < (L : ℝ) - p := sub_pos.mpr (Nat.cast_lt.mpr (by omega : p < L))
      rw [div_le_div_iff₀ hden1 hden2]
      nlinarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]

/-- Lower bound in `\eqref{Bound1}`: for `1 ≤ K ≤ L` and `m ≤ L - K`,
`((L - (m + 1) - (K - 1)) / (L - (K - 1))) ^ K ≤ (L - (m + 1)).choose K / L.choose K`. -/
theorem sfeBound1_lower {L K m : ℕ} (hK : 1 ≤ K) (hKL : K ≤ L) (hm : m ≤ L - K) :
    (((L : ℝ) - (m + 1 : ℕ) - ((K : ℝ) - 1)) / ((L : ℝ) - ((K : ℝ) - 1))) ^ K ≤
      ((L - (m + 1)).choose K : ℝ) / L.choose K :=
  pow_le_choose_sub_div_choose_aux hK hKL (by omega : m + 1 ≤ L - K + 1)

/-- Centered effective block length `\bar{L} := L - (K - 1) / 2` from Appendix A. -/
noncomputable def sfeCenteredLength (L K : ℕ) : ℝ :=
  (L : ℝ) - ((K : ℝ) - 1) / 2

/-- Definitional unfolding of `sfeCenteredLength`. -/
theorem sfeCenteredLength_def (L K : ℕ) :
    sfeCenteredLength L K = (L : ℝ) - ((K : ℝ) - 1) / 2 := by rfl

private lemma prod_odd_symmetric (a b : ℝ) (r : ℕ)
    (hb : ∀ p ∈ Finset.Icc 1 r, b ^ 2 - (p : ℝ) ^ 2 ≠ 0) :
    ∏ i ∈ Finset.range (2 * r + 1), (a + r - i) / (b + r - i) =
      (a / b) * ∏ p ∈ Finset.Icc 1 r, (a ^ 2 - (p : ℝ) ^ 2) / (b ^ 2 - (p : ℝ) ^ 2) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hb_r : ∀ p ∈ Finset.Icc 1 r, b ^ 2 - (p : ℝ) ^ 2 ≠ 0 := fun p hp ↦
      hb p (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hp).1, (Finset.mem_Icc.mp hp).2.trans
        (Nat.le_succ r)⟩)
    have hbr1 : b ^ 2 - ((r + 1 : ℕ) : ℝ) ^ 2 ≠ 0 :=
      hb (r + 1) (Finset.mem_Icc.mpr ⟨Nat.succ_pos r, le_refl (r + 1)⟩)
    have hbp : b + ((r + 1 : ℕ) : ℝ) ≠ 0 := by
      intro h
      have heq : b = -((r + 1 : ℕ) : ℝ) := by linarith
      apply hbr1
      rw [heq]
      ring
    have hbm : b - ((r + 1 : ℕ) : ℝ) ≠ 0 := by
      intro h
      have heq : b = ((r + 1 : ℕ) : ℝ) := by linarith
      apply hbr1
      rw [heq]
      ring
    have hsplit1 : ∏ i ∈ Finset.range (2 * (r + 1) + 1),
        (a + ((r + 1 : ℕ) : ℝ) - i) / (b + ((r + 1 : ℕ) : ℝ) - i) =
        (∏ i ∈ Finset.range (2 * r + 2),
          (a + ((r + 1 : ℕ) : ℝ) - i) / (b + ((r + 1 : ℕ) : ℝ) - i)) *
          ((a - ((r + 1 : ℕ) : ℝ)) / (b - ((r + 1 : ℕ) : ℝ))) := by
      rw [show 2 * (r + 1) + 1 = (2 * r + 2) + 1 by omega, Finset.prod_range_succ]
      congr 1
      push_cast
      ring_nf
    have hsplit2 : ∏ i ∈ Finset.range (2 * r + 2),
        (a + ((r + 1 : ℕ) : ℝ) - i) / (b + ((r + 1 : ℕ) : ℝ) - i) =
        ((a + ((r + 1 : ℕ) : ℝ)) / (b + ((r + 1 : ℕ) : ℝ))) *
          ∏ j ∈ Finset.range (2 * r + 1), (a + (r : ℝ) - j) / (b + (r : ℝ) - j) := by
      rw [show 2 * r + 2 = (2 * r + 1) + 1 by omega, Finset.prod_range_succ']
      simp only [Nat.cast_zero, sub_zero]
      rw [mul_comm]
      congr 1
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      push_cast
      ring_nf
    rw [hsplit1, hsplit2, ih hb_r]
    have hIcc : ∏ p ∈ Finset.Icc 1 (r + 1), (a ^ 2 - (p : ℝ) ^ 2) / (b ^ 2 - (p : ℝ) ^ 2) =
        (∏ p ∈ Finset.Icc 1 r, (a ^ 2 - (p : ℝ) ^ 2) / (b ^ 2 - (p : ℝ) ^ 2)) *
          ((a ^ 2 - ((r + 1 : ℕ) : ℝ) ^ 2) / (b ^ 2 - ((r + 1 : ℕ) : ℝ) ^ 2)) := by
      rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ r + 1)]
    rw [hIcc]
    have hpair : ((a + ((r + 1 : ℕ) : ℝ)) / (b + ((r + 1 : ℕ) : ℝ))) *
        ((a - ((r + 1 : ℕ) : ℝ)) / (b - ((r + 1 : ℕ) : ℝ))) =
        (a ^ 2 - ((r + 1 : ℕ) : ℝ) ^ 2) / (b ^ 2 - ((r + 1 : ℕ) : ℝ) ^ 2) := by
      field_simp [hbp, hbm, hbr1]
      ring
    rw [← hpair]
    ring

private lemma prod_even_symmetric (a b : ℝ) (r : ℕ)
    (hb : ∀ p ∈ Finset.Icc 1 r, b ^ 2 - ((2 * p - 1 : ℝ) / 2) ^ 2 ≠ 0) :
    ∏ i ∈ Finset.range (2 * r),
        (a + (2 * (r : ℝ) - 1) / 2 - i) / (b + (2 * (r : ℝ) - 1) / 2 - i) =
      ∏ p ∈ Finset.Icc 1 r,
        (a ^ 2 - ((2 * (p : ℝ) - 1) / 2) ^ 2) / (b ^ 2 - ((2 * (p : ℝ) - 1) / 2) ^ 2) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hb_r : ∀ p ∈ Finset.Icc 1 r, b ^ 2 - ((2 * p - 1 : ℝ) / 2) ^ 2 ≠ 0 := fun p hp ↦
      hb p (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hp).1, (Finset.mem_Icc.mp hp).2.trans
        (Nat.le_succ r)⟩)
    have hbr1 : b ^ 2 - ((2 * ((r + 1 : ℕ) : ℝ) - 1) / 2) ^ 2 ≠ 0 :=
      hb (r + 1) (Finset.mem_Icc.mpr ⟨Nat.succ_pos r, le_refl (r + 1)⟩)
    have hbp : b + (2 * ((r + 1 : ℕ) : ℝ) - 1) / 2 ≠ 0 := by
      intro h
      have heq : b = -(2 * ((r + 1 : ℕ) : ℝ) - 1) / 2 := by linarith
      apply hbr1
      rw [heq]
      ring
    have hbm : b - (2 * ((r + 1 : ℕ) : ℝ) - 1) / 2 ≠ 0 := by
      intro h
      have heq : b = (2 * ((r + 1 : ℕ) : ℝ) - 1) / 2 := by linarith
      apply hbr1
      rw [heq]
      ring
    have hsplit1 : ∏ i ∈ Finset.range (2 * (r + 1)),
        (a + (2 * ((r + 1 : ℕ) : ℝ) - 1) / 2 - i) /
          (b + (2 * ((r + 1 : ℕ) : ℝ) - 1) / 2 - i) =
        (∏ i ∈ Finset.range (2 * r + 1),
          (a + (2 * ((r + 1 : ℕ) : ℝ) - 1) / 2 - i) /
            (b + (2 * ((r + 1 : ℕ) : ℝ) - 1) / 2 - i)) *
          ((a - (2 * ((r + 1 : ℕ) : ℝ) - 1) / 2) /
            (b - (2 * ((r + 1 : ℕ) : ℝ) - 1) / 2)) := by
      rw [show 2 * (r + 1) = (2 * r + 1) + 1 by omega, Finset.prod_range_succ]
      congr 1
      push_cast
      ring_nf
    have hsplit2 : ∏ i ∈ Finset.range (2 * r + 1),
        (a + (2 * ((r + 1 : ℕ) : ℝ) - 1) / 2 - i) /
          (b + (2 * ((r + 1 : ℕ) : ℝ) - 1) / 2 - i) =
        ((a + (2 * ((r + 1 : ℕ) : ℝ) - 1) / 2) /
            (b + (2 * ((r + 1 : ℕ) : ℝ) - 1) / 2)) *
          ∏ j ∈ Finset.range (2 * r),
            (a + (2 * (r : ℝ) - 1) / 2 - j) / (b + (2 * (r : ℝ) - 1) / 2 - j) := by
      rw [Finset.prod_range_succ']
      simp only [Nat.cast_zero, sub_zero]
      rw [mul_comm]
      congr 1
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      push_cast
      ring_nf
    rw [hsplit1, hsplit2, ih hb_r]
    rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ r + 1)]
    have hpair : ((a + (2 * ((r + 1 : ℕ) : ℝ) - 1) / 2) /
          (b + (2 * ((r + 1 : ℕ) : ℝ) - 1) / 2)) *
        ((a - (2 * ((r + 1 : ℕ) : ℝ) - 1) / 2) /
          (b - (2 * ((r + 1 : ℕ) : ℝ) - 1) / 2)) =
        (a ^ 2 - ((2 * ((r + 1 : ℕ) : ℝ) - 1) / 2) ^ 2) /
          (b ^ 2 - ((2 * ((r + 1 : ℕ) : ℝ) - 1) / 2) ^ 2) := by
      field_simp [hbp, hbm, hbr1]
      ring
    rw [← hpair]
    ring

/-- Odd-`K` symmetric factorization around `\bar{L} = sfeCenteredLength L (2 * r + 1)`. -/
theorem sfeChooseRatio_odd {L r m : ℕ} (hKL : 2 * r + 1 ≤ L) (hm : m ≤ L) :
    let Lbar := sfeCenteredLength L (2 * r + 1)
    ((L - m).choose (2 * r + 1) : ℝ) / L.choose (2 * r + 1) =
      ((Lbar - m) / Lbar) *
        ∏ p ∈ Finset.Icc 1 r, ((Lbar - m) ^ 2 - (p : ℝ) ^ 2) / (Lbar ^ 2 - (p : ℝ) ^ 2) := by
  intro Lbar
  rw [choose_sub_div_choose_eq_prod hKL hm]
  have hLbar_eq : Lbar = (L : ℝ) - r := by
    dsimp [Lbar, sfeCenteredLength]
    push_cast
    ring
  have hb : ∀ p ∈ Finset.Icc 1 r, Lbar ^ 2 - (p : ℝ) ^ 2 ≠ 0 := by
    intro p hp
    have hpr : p ≤ r := (Finset.mem_Icc.mp hp).2
    have h1 : (p : ℝ) < Lbar := by
      have : (r : ℝ) + p < L := by exact_mod_cast (by omega : r + p < L)
      linarith
    have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
    nlinarith
  have hcongr : ∏ i ∈ Finset.range (2 * r + 1), (((L : ℝ) - m - i) / ((L : ℝ) - i)) =
      ∏ i ∈ Finset.range (2 * r + 1), (((Lbar - m) + r - i) / (Lbar + r - i)) := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [hLbar_eq]
    ring_nf
  rw [hcongr]
  exact prod_odd_symmetric (Lbar - m) Lbar r hb

/-- Even-`K` symmetric factorization around `\bar{L} = sfeCenteredLength L (2 * r)`. -/
theorem sfeChooseRatio_even {L r m : ℕ} (hKL : 2 * r ≤ L) (hm : m ≤ L) :
    let Lbar := sfeCenteredLength L (2 * r)
    ((L - m).choose (2 * r) : ℝ) / L.choose (2 * r) =
      ∏ p ∈ Finset.Icc 1 r,
        ((Lbar - m) ^ 2 - ((2 * (p : ℝ) - 1) / 2) ^ 2) /
          (Lbar ^ 2 - ((2 * (p : ℝ) - 1) / 2) ^ 2) := by
  intro Lbar
  rw [choose_sub_div_choose_eq_prod hKL hm]
  have hLbar_eq : Lbar = (L : ℝ) - (2 * (r : ℝ) - 1) / 2 := by
    dsimp [Lbar, sfeCenteredLength]
    push_cast
    ring
  have hb : ∀ p ∈ Finset.Icc 1 r, Lbar ^ 2 - ((2 * (p : ℝ) - 1) / 2) ^ 2 ≠ 0 := by
    intro p hp
    have hp1 : 1 ≤ p := (Finset.mem_Icc.mp hp).1
    have hpr : p ≤ r := (Finset.mem_Icc.mp hp).2
    have hpos_c : (0 : ℝ) < (2 * (p : ℝ) - 1) / 2 := by
      have : (1 : ℝ) ≤ p := Nat.one_le_cast.mpr hp1
      linarith
    have hlt : (2 * (p : ℝ) - 1) / 2 < Lbar := by
      have h2 : (r : ℝ) + p ≤ L := by exact_mod_cast (by omega : r + p ≤ L)
      linarith
    nlinarith
  have hcongr : ∏ i ∈ Finset.range (2 * r), (((L : ℝ) - m - i) / ((L : ℝ) - i)) =
      ∏ i ∈ Finset.range (2 * r),
        (((Lbar - m) + (2 * (r : ℝ) - 1) / 2 - i) / (Lbar + (2 * (r : ℝ) - 1) / 2 - i)) := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [hLbar_eq]
    ring_nf
  rw [hcongr]
  exact prod_even_symmetric (Lbar - m) Lbar r hb

private lemma sq_sub_div_sq_sub_mono {a b t₁ t₂ : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (ht2 : 0 ≤ t₂) (ht21 : t₂ ≤ t₁) (ht1a : t₁ ≤ a ^ 2) (ht1b : t₁ < b ^ 2) :
    0 ≤ (a ^ 2 - t₁) / (b ^ 2 - t₁) ∧
      (a ^ 2 - t₁) / (b ^ 2 - t₁) ≤ (a ^ 2 - t₂) / (b ^ 2 - t₂) ∧
      (a ^ 2 - t₂) / (b ^ 2 - t₂) ≤ a ^ 2 / b ^ 2 := by
  have hb2 : 0 < b ^ 2 := by nlinarith
  have hd1 : 0 < b ^ 2 - t₁ := sub_pos.mpr ht1b
  have hd2 : 0 < b ^ 2 - t₂ := by linarith
  refine ⟨div_nonneg (sub_nonneg.mpr ht1a) hd1.le, ?_, ?_⟩
  · rw [div_le_div_iff₀ hd1 hd2]
    nlinarith [show a ^ 2 ≤ b ^ 2 by nlinarith]
  · rw [div_le_div_iff₀ hd2 hb2]
    nlinarith [show a ^ 2 ≤ b ^ 2 by nlinarith]

/-- Unified centered upper and lower bounds (Appendix A, for both odd and even `K`):
for `1 ≤ K ≤ L` and `m ≤ L - K + 1`, with `\bar{L} = sfeCenteredLength L K`,
`(((\bar{L} - m)^2 - ((K - 1) / 2)^2) / (\bar{L}^2 - ((K - 1) / 2)^2)) ^ (K / 2)`
`≤ (L - m).choose K / L.choose K ≤ ((\bar{L} - m) / \bar{L}) ^ K`. -/
theorem sfeChooseRatio_centered_bounds {L K m : ℕ} (hK : 1 ≤ K) (hKL : K ≤ L)
    (hm : m ≤ L - K + 1) :
    let Lbar := sfeCenteredLength L K
    let c := ((K : ℝ) - 1) / 2
    (((Lbar - m) ^ 2 - c ^ 2) / (Lbar ^ 2 - c ^ 2)) ^ ((K : ℝ) / 2) ≤
      ((L - m).choose K : ℝ) / L.choose K ∧
      ((L - m).choose K : ℝ) / L.choose K ≤ ((Lbar - m) / Lbar) ^ K := by
  intro Lbar c
  have hmL : m ≤ L := by omega
  have ha_ge_c : c ≤ Lbar - m := by
    dsimp [Lbar, c, sfeCenteredLength]
    have : (m : ℝ) + K ≤ L + 1 := by exact_mod_cast (by omega : m + K ≤ L + 1)
    linarith
  have hc0 : 0 ≤ c := by
    dsimp [c]
    have : (1 : ℝ) ≤ K := Nat.one_le_cast.mpr hK
    linarith
  have ha0 : 0 ≤ Lbar - m := hc0.trans ha_ge_c
  have hab : Lbar - m ≤ Lbar := by
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have hc_lt_b : c < Lbar := by
    dsimp [Lbar, c, sfeCenteredLength]
    have : (K : ℝ) ≤ L := Nat.cast_le.mpr hKL
    linarith
  have hQ_parts := sq_sub_div_sq_sub_mono ha0 hab (le_refl 0) (sq_nonneg c)
    (sq_le_sq' (by linarith) ha_ge_c) (sq_lt_sq' (by linarith) hc_lt_b)
  set Q := ((Lbar - m) ^ 2 - c ^ 2) / (Lbar ^ 2 - c ^ 2)
  have hQ0 : 0 ≤ Q := hQ_parts.1
  rcases Nat.even_or_odd K with ⟨r, hrK⟩ | ⟨r, hrK⟩
  · have hr_pos : 1 ≤ r := by omega
    have hK2r : K = 2 * r := by omega
    subst hK2r
    have hfac := sfeChooseRatio_even hKL hmL
    dsimp only at hfac
    rw [hfac]
    have hfactor : ∀ p ∈ Finset.Icc 1 r,
        Q ≤ ((Lbar - m) ^ 2 - ((2 * (p : ℝ) - 1) / 2) ^ 2) /
          (Lbar ^ 2 - ((2 * (p : ℝ) - 1) / 2) ^ 2) ∧
        ((Lbar - m) ^ 2 - ((2 * (p : ℝ) - 1) / 2) ^ 2) /
          (Lbar ^ 2 - ((2 * (p : ℝ) - 1) / 2) ^ 2) ≤ (Lbar - m) ^ 2 / Lbar ^ 2 := by
      intro p hp
      have hp1 : 1 ≤ p := (Finset.mem_Icc.mp hp).1
      have hpr : p ≤ r := (Finset.mem_Icc.mp hp).2
      have hcp0 : 0 ≤ (2 * (p : ℝ) - 1) / 2 := by
        have : (1 : ℝ) ≤ p := Nat.one_le_cast.mpr hp1
        linarith
      have hcp_le : (2 * (p : ℝ) - 1) / 2 ≤ c := by
        dsimp [c]
        have : (p : ℝ) ≤ r := Nat.cast_le.mpr hpr
        push_cast
        linarith
      have hmono := sq_sub_div_sq_sub_mono ha0 hab (sq_nonneg _)
        (sq_le_sq' (by linarith) hcp_le)
        (sq_le_sq' (by linarith) ha_ge_c) (sq_lt_sq' (by linarith) hc_lt_b)
      exact ⟨hmono.2.1, hmono.2.2⟩
    have hIcc_card : (Finset.Icc 1 r).card = r := by simp
    have hpow_exp : Q ^ (((2 * r : ℕ) : ℝ) / 2) = Q ^ r := by
      have he : ((2 * r : ℕ) : ℝ) / 2 = (r : ℝ) := by push_cast; ring
      rw [he, Real.rpow_natCast]
    have hpow_ub : ((Lbar - m) / Lbar) ^ (2 * r) = ((Lbar - m) ^ 2 / Lbar ^ 2) ^ r := by
      rw [div_pow, pow_mul, pow_mul, ← div_pow]
    rw [hpow_exp, hpow_ub]
    constructor
    · calc Q ^ r = ∏ _p ∈ Finset.Icc 1 r, Q := by rw [Finset.prod_const, hIcc_card]
        _ ≤ ∏ p ∈ Finset.Icc 1 r,
            ((Lbar - m) ^ 2 - ((2 * (p : ℝ) - 1) / 2) ^ 2) /
              (Lbar ^ 2 - ((2 * (p : ℝ) - 1) / 2) ^ 2) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ hQ0) (fun p hp ↦ (hfactor p hp).1)
    · calc ∏ p ∈ Finset.Icc 1 r,
            ((Lbar - m) ^ 2 - ((2 * (p : ℝ) - 1) / 2) ^ 2) /
              (Lbar ^ 2 - ((2 * (p : ℝ) - 1) / 2) ^ 2)
          ≤ ∏ _p ∈ Finset.Icc 1 r, ((Lbar - m) ^ 2 / Lbar ^ 2) :=
            Finset.prod_le_prod₀ (fun p hp ↦ hQ0.trans (hfactor p hp).1)
              (fun p hp ↦ (hfactor p hp).2)
        _ = ((Lbar - m) ^ 2 / Lbar ^ 2) ^ r := by rw [Finset.prod_const, hIcc_card]
  · subst hrK
    have hfac := sfeChooseRatio_odd hKL hmL
    dsimp only at hfac
    rw [hfac]
    have hfactor : ∀ p ∈ Finset.Icc 1 r,
        Q ≤ ((Lbar - m) ^ 2 - (p : ℝ) ^ 2) / (Lbar ^ 2 - (p : ℝ) ^ 2) ∧
        ((Lbar - m) ^ 2 - (p : ℝ) ^ 2) / (Lbar ^ 2 - (p : ℝ) ^ 2) ≤
          (Lbar - m) ^ 2 / Lbar ^ 2 := by
      intro p hp
      have hpr : p ≤ r := (Finset.mem_Icc.mp hp).2
      have hp_le : (p : ℝ) ≤ c := by
        dsimp [c]
        have : (p : ℝ) ≤ r := Nat.cast_le.mpr hpr
        push_cast
        linarith
      have hmono := sq_sub_div_sq_sub_mono ha0 hab (sq_nonneg _)
        (sq_le_sq' (by linarith) hp_le)
        (sq_le_sq' (by linarith) ha_ge_c) (sq_lt_sq' (by linarith) hc_lt_b)
      exact ⟨hmono.2.1, hmono.2.2⟩
    have hIcc_card : (Finset.Icc 1 r).card = r := by simp
    have hLbar_pos : 0 < Lbar := hc0.trans_lt hc_lt_b
    have hlin0 : 0 ≤ (Lbar - m) / Lbar := div_nonneg ha0 hLbar_pos.le
    have hsqrt_le : Q ^ (1 / 2 : ℝ) ≤ (Lbar - m) / Lbar := by
      have hq_sq : Q ≤ ((Lbar - m) / Lbar) ^ 2 := by
        rw [div_pow]
        exact hQ_parts.2.1.trans hQ_parts.2.2
      have h2 : Q ^ ((2 : ℝ)⁻¹) ≤ (Lbar - m) / Lbar :=
        (Real.rpow_inv_le_iff_of_pos hQ0 hlin0 (by norm_num : (0 : ℝ) < 2)).mpr (by
          simpa [Real.rpow_two] using hq_sq)
      simpa using h2
    have hpow_exp : Q ^ (((2 * r + 1 : ℕ) : ℝ) / 2) = Q ^ (1 / 2 : ℝ) * Q ^ r := by
      have he : ((2 * r + 1 : ℕ) : ℝ) / 2 = (1 / 2 : ℝ) + (r : ℝ) := by push_cast; ring
      rw [he, Real.rpow_add_of_nonneg hQ0 (by norm_num) (Nat.cast_nonneg r), Real.rpow_natCast]
    have hpow_ub : ((Lbar - m) / Lbar) ^ (2 * r + 1) =
        ((Lbar - m) / Lbar) * ((Lbar - m) ^ 2 / Lbar ^ 2) ^ r := by
      rw [pow_succ', div_pow, pow_mul, pow_mul, ← div_pow]
    rw [hpow_exp, hpow_ub]
    have hprod_lb : Q ^ r ≤
        ∏ p ∈ Finset.Icc 1 r, ((Lbar - m) ^ 2 - (p : ℝ) ^ 2) / (Lbar ^ 2 - (p : ℝ) ^ 2) := by
      calc Q ^ r = ∏ _p ∈ Finset.Icc 1 r, Q := by rw [Finset.prod_const, hIcc_card]
        _ ≤ ∏ p ∈ Finset.Icc 1 r, ((Lbar - m) ^ 2 - (p : ℝ) ^ 2) / (Lbar ^ 2 - (p : ℝ) ^ 2) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ hQ0) (fun p hp ↦ (hfactor p hp).1)
    have hprod_ub :
        (∏ p ∈ Finset.Icc 1 r, ((Lbar - m) ^ 2 - (p : ℝ) ^ 2) / (Lbar ^ 2 - (p : ℝ) ^ 2)) ≤
          ((Lbar - m) ^ 2 / Lbar ^ 2) ^ r := by
      calc ∏ p ∈ Finset.Icc 1 r, ((Lbar - m) ^ 2 - (p : ℝ) ^ 2) / (Lbar ^ 2 - (p : ℝ) ^ 2)
          ≤ ∏ _p ∈ Finset.Icc 1 r, ((Lbar - m) ^ 2 / Lbar ^ 2) :=
            Finset.prod_le_prod₀ (fun p hp ↦ hQ0.trans (hfactor p hp).1)
              (fun p hp ↦ (hfactor p hp).2)
        _ = ((Lbar - m) ^ 2 / Lbar ^ 2) ^ r := by rw [Finset.prod_const, hIcc_card]
    constructor
    · exact mul_le_mul hsqrt_le hprod_lb (pow_nonneg hQ0 r) hlin0
    · exact mul_le_mul_of_nonneg_left hprod_ub hlin0

/-- Repaired 5-term `\eqref{Bound2}` inequality chain (replacing literal `L - m - (L - 1)`
with `L - m - (K - 1)`): for `1 ≤ K ≤ L` and `m ≤ L - K + 1`,
`((L - m - (K - 1)) / (L - (K - 1))) ^ K`
`≤ (((\bar{L} - m)^2 - ((K - 1) / 2)^2) / (\bar{L}^2 - ((K - 1) / 2)^2)) ^ (K / 2)`
`≤ (L - m).choose K / L.choose K ≤ ((\bar{L} - m) / \bar{L}) ^ K ≤ ((L - m) / L) ^ K`. -/
theorem sfeBound2 {L K m : ℕ} (hK : 1 ≤ K) (hKL : K ≤ L) (hm : m ≤ L - K + 1) :
    let Lbar := sfeCenteredLength L K
    let c := ((K : ℝ) - 1) / 2
    (((L : ℝ) - m - (K - 1)) / ((L : ℝ) - (K - 1))) ^ K ≤
        (((Lbar - m) ^ 2 - c ^ 2) / (Lbar ^ 2 - c ^ 2)) ^ ((K : ℝ) / 2) ∧
      (((Lbar - m) ^ 2 - c ^ 2) / (Lbar ^ 2 - c ^ 2)) ^ ((K : ℝ) / 2) ≤
        ((L - m).choose K : ℝ) / L.choose K ∧
      ((L - m).choose K : ℝ) / L.choose K ≤ ((Lbar - m) / Lbar) ^ K ∧
      ((Lbar - m) / Lbar) ^ K ≤ (((L : ℝ) - m) / L) ^ K := by
  intro Lbar c
  have hK1_r : (1 : ℝ) ≤ K := Nat.one_le_cast.mpr hK
  have hKL_r : (K : ℝ) ≤ L := Nat.cast_le.mpr hKL
  have hm_r : (m : ℝ) + K ≤ L + 1 := by exact_mod_cast (by omega : m + K ≤ L + 1)
  have hmid := sfeChooseRatio_centered_bounds hK hKL hm
  dsimp only at hmid
  refine ⟨?_, hmid.1, hmid.2, ?_⟩
  · have hden1 : 0 < (L : ℝ) - ((K : ℝ) - 1) := by linarith
    have hnum1 : 0 ≤ (L : ℝ) - m - ((K : ℝ) - 1) := by linarith
    have hA0 : 0 ≤ ((L : ℝ) - m - ((K : ℝ) - 1)) / ((L : ℝ) - ((K : ℝ) - 1)) :=
      div_nonneg hnum1 hden1.le
    have hr := sfeRatioBound_real (m := (m : ℝ)) (p := (K : ℝ) - 1) (L := (L : ℝ))
      (Nat.cast_nonneg m) (by linarith) (by linarith)
    have hAB : ((L : ℝ) - m - ((K : ℝ) - 1)) / ((L : ℝ) - ((K : ℝ) - 1)) ≤
        ((L : ℝ) - m) / L := by
      linarith [hr.1, hr.2.1, hr.2.2]
    have hsq_le : (((L : ℝ) - m - ((K : ℝ) - 1)) / ((L : ℝ) - ((K : ℝ) - 1))) ^ 2 ≤
        ((Lbar - m) ^ 2 - c ^ 2) / (Lbar ^ 2 - c ^ 2) := by
      have hnum_fac : (Lbar - m) ^ 2 - c ^ 2 =
          ((L : ℝ) - m - ((K : ℝ) - 1)) * ((L : ℝ) - m) := by
        dsimp [Lbar, c, sfeCenteredLength]
        ring
      have hden_fac : Lbar ^ 2 - c ^ 2 = ((L : ℝ) - ((K : ℝ) - 1)) * (L : ℝ) := by
        dsimp [Lbar, c, sfeCenteredLength]
        ring
      rw [hnum_fac, hden_fac, mul_div_mul_comm, sq]
      exact mul_le_mul_of_nonneg_left hAB hA0
    have hpow_rpow :
        ((((L : ℝ) - m - ((K : ℝ) - 1)) / ((L : ℝ) - ((K : ℝ) - 1))) ^ 2) ^ ((K : ℝ) / 2) =
          (((L : ℝ) - m - ((K : ℝ) - 1)) / ((L : ℝ) - ((K : ℝ) - 1))) ^ K := by
      rw [← Real.rpow_two, ← Real.rpow_mul hA0]
      have he : (2 : ℝ) * ((K : ℝ) / 2) = (K : ℝ) := by ring
      rw [he, Real.rpow_natCast]
    rw [← hpow_rpow]
    exact Real.rpow_le_rpow (sq_nonneg _) hsq_le
      (div_nonneg (Nat.cast_nonneg K) (by norm_num))
  · have hc0 : 0 ≤ c := by dsimp [c]; linarith
    have hc_lt_L : c < L := by dsimp [c]; linarith
    have hr := sfeRatioBound_real (m := (m : ℝ)) (p := c) (L := (L : ℝ))
      (Nat.cast_nonneg m) hc0 hc_lt_L
    have h0 : 0 ≤ (Lbar - m) / Lbar := by
      dsimp [Lbar, c, sfeCenteredLength] at *
      exact div_nonneg (by linarith) (by linarith)
    have hle : (Lbar - m) / Lbar ≤ ((L : ℝ) - m) / L := by
      have h1 : (Lbar - m) / Lbar = ((L : ℝ) - m - c) / ((L : ℝ) - c) := by
        dsimp [Lbar, c, sfeCenteredLength]; ring
      rw [h1]
      linarith [hr.1, hr.2.1, hr.2.2]
    exact pow_le_pow_left₀ h0 hle K

/-- Counterexample to the literal lower bound in `\eqref{Bound2}` with `L - m - (L - 1)` instead
of `L - m - (K - 1)`: at `L = 10, K = 2, m = 8`, the literal expression evaluates to `49 / 81`,
which strictly exceeds `((10 - 8).choose 2 : ℝ) / (10 : ℕ).choose 2 = 1 / 45`. -/
theorem sfeBound2_literal_counterexample :
    1 ≤ 2 ∧ 2 ≤ 10 ∧ 8 ≤ 10 - 2 ∧
      (((10 : ℝ) - 8 - (10 - 1)) / ((10 : ℝ) - (2 - 1))) ^ 2 = 49 / 81 ∧
      ((10 - 8).choose 2 : ℝ) / (10 : ℕ).choose 2 = 1 / 45 ∧
      ((10 - 8).choose 2 : ℝ) / (10 : ℕ).choose 2 <
        (((10 : ℝ) - 8 - (10 - 1)) / ((10 : ℝ) - (2 - 1))) ^ 2 := by
  have hc2 : (10 - 8).choose 2 = 1 := by decide
  have hc10 : (10 : ℕ).choose 2 = 45 := by decide
  refine ⟨by omega, by omega, by omega, ?_, ?_, ?_⟩
  · norm_num
  · rw [hc2, hc10]; norm_num
  · rw [hc2, hc10]; norm_num

private lemma sfeFirstCoord_le_sub {L K : ℕ} (hK : 1 ≤ K)
    (b : {b : Fin K → Fin L // StrictMono b}) :
    (b.1 ⟨0, hK⟩).1 ≤ L - K := by
  have hlast := strictMono_fin_add_le b.2 hK ⟨K - 1, by omega⟩
  have hlt : (b.1 ⟨K - 1, by omega⟩).1 < L := (b.1 ⟨K - 1, by omega⟩).isLt
  dsimp only [Fin.val_mk] at hlast
  omega

/-- Combined Appendix A centered interval on `1 - d / L.choose K` for `i = b_0`:
`(((\bar{L} - (i + 1))^2 - ((K - 1) / 2)^2) / (\bar{L}^2 - ((K - 1) / 2)^2)) ^ (K / 2)`
`< 1 - d / L.choose K ≤ ((\bar{L} - i) / \bar{L}) ^ K`. -/
theorem sfeFirstCoord_centered_interval {L K : ℕ} (hK : 1 ≤ K) (hKL : K ≤ L)
    (d : Fin (L.choose K)) :
    let i := (((sfeRankEquiv L K).symm d).1 ⟨0, hK⟩).1
    let Lbar := sfeCenteredLength L K
    let c := ((K : ℝ) - 1) / 2
    (((Lbar - (i + 1 : ℕ)) ^ 2 - c ^ 2) / (Lbar ^ 2 - c ^ 2)) ^ ((K : ℝ) / 2) <
        1 - (d.1 : ℝ) / L.choose K ∧
      1 - (d.1 : ℝ) / L.choose K ≤ ((Lbar - i) / Lbar) ^ K := by
  intro i Lbar c
  have hi_sub : i ≤ L - K := sfeFirstCoord_le_sub hK _
  have hreal := (sfeFirstCoord_real_iff hKL d.1 i).mp ((sfeFirstCoord_eq_iff hK d i).mp rfl)
  have hb_lo := (sfeBound2 hK hKL (by omega : i + 1 ≤ L - K + 1)).2.1
  have hb_hi := (sfeBound2 hK hKL (by omega : i ≤ L - K + 1)).2.2.1
  exact ⟨hb_lo.trans_lt hreal.1, hreal.2.trans hb_hi⟩

/-- Upper bound `\bar{i}(L, K)` from `\eqref{ibar}` on the first coordinate `b_0`. -/
noncomputable def sfeIndexUpperBound (L K d : ℕ) : ℕ :=
  Nat.floor
    (((L : ℝ) - ((K : ℝ) - 1) / 2) * (1 - (1 - (d : ℝ) / L.choose K) ^ (1 / (K : ℝ))))

/-- Definitional unfolding of `sfeIndexUpperBound`. -/
theorem sfeIndexUpperBound_def (L K d : ℕ) :
    sfeIndexUpperBound L K d =
      Nat.floor
        (((L : ℝ) - ((K : ℝ) - 1) / 2) *
          (1 - (1 - (d : ℝ) / L.choose K) ^ (1 / (K : ℝ)))) := by
  rfl

/-- Correctness of the `\eqref{ibar}` upper bound: for `1 ≤ K ≤ L` and `d : Fin (L.choose K)`,
the first coordinate of `b = (sfeRankEquiv L K).symm d` satisfies
`b.1 0 ≤ sfeIndexUpperBound L K d.1`. -/
theorem sfeFirstCoord_le_upperBound {L K : ℕ} (hK : 1 ≤ K) (hKL : K ≤ L)
    (d : Fin (L.choose K)) :
    (((sfeRankEquiv L K).symm d).1 ⟨0, hK⟩).1 ≤ sfeIndexUpperBound L K d.1 := by
  set b := (sfeRankEquiv L K).symm d
  set i := (b.1 ⟨0, hK⟩).1
  have hi_sub : i ≤ L - K := sfeFirstCoord_le_sub hK b
  have hreq := (sfeFirstCoord_eq_iff hK d i).mp rfl
  have hreal := (sfeFirstCoord_real_iff hKL d.1 i).mp hreq
  have hb2 := sfeBound2 hK hKL (by omega : i ≤ L - K + 1)
  have hle_pow : 1 - (d.1 : ℝ) / L.choose K ≤
      ((sfeCenteredLength L K - i) / sfeCenteredLength L K) ^ K :=
    hreal.2.trans hb2.2.2.1
  have hLbar_pos : 0 < sfeCenteredLength L K := by
    dsimp [sfeCenteredLength]
    have : (K : ℝ) ≤ L := Nat.cast_le.mpr hKL
    have : (1 : ℝ) ≤ K := Nat.one_le_cast.mpr hK
    linarith
  have hnum_nonneg : 0 ≤ sfeCenteredLength L K - i := by
    dsimp [sfeCenteredLength]
    have : (i : ℝ) + K ≤ L := by exact_mod_cast (by omega : i + K ≤ L)
    have : (1 : ℝ) ≤ K := Nat.one_le_cast.mpr hK
    linarith
  have hratio_nonneg : 0 ≤ (sfeCenteredLength L K - i) / sfeCenteredLength L K :=
    div_nonneg hnum_nonneg hLbar_pos.le
  have h1d_nonneg : 0 ≤ 1 - (d.1 : ℝ) / L.choose K := by
    have hpos : (0 : ℝ) < L.choose K := Nat.cast_pos.mpr (Nat.choose_pos hKL)
    have hd_lt : (d.1 : ℝ) ≤ L.choose K := Nat.cast_le.mpr (Nat.le_of_lt d.isLt)
    have : (d.1 : ℝ) / L.choose K ≤ 1 := (div_le_one hpos).mpr hd_lt
    linarith
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hrpow : (1 - (d.1 : ℝ) / L.choose K) ^ (1 / (K : ℝ)) ≤
      (sfeCenteredLength L K - i) / sfeCenteredLength L K := by
    rw [one_div]
    rw [Real.rpow_inv_le_iff_of_pos h1d_nonneg hratio_nonneg hK_pos]
    simpa [Real.rpow_natCast] using hle_pow
  have hi_real : (i : ℝ) ≤
      sfeCenteredLength L K * (1 - (1 - (d.1 : ℝ) / L.choose K) ^ (1 / (K : ℝ))) := by
    have h1 : (i : ℝ) / sfeCenteredLength L K ≤
        1 - (1 - (d.1 : ℝ) / L.choose K) ^ (1 / (K : ℝ)) := by
      have : (sfeCenteredLength L K - i) / sfeCenteredLength L K =
          1 - (i : ℝ) / sfeCenteredLength L K := by
        field_simp [hLbar_pos.ne']
      linarith
    have hm := mul_le_mul_of_nonneg_left h1 hLbar_pos.le
    rwa [mul_div_cancel₀ _ hLbar_pos.ne'] at hm
  rw [sfeIndexUpperBound_def]
  exact Nat.le_floor hi_real

/-- Decrement loop starting at `c` to locate the first coordinate `b_0` satisfying the
first-coordinate interval condition `\eqref{require}`. -/
def sfeFindFirstCoordFrom (L K d : ℕ) : ℕ → ℕ
  | 0 => 0
  | c + 1 =>
    if d < L.choose K - (L - (c + 1)).choose K then sfeFindFirstCoordFrom L K d c else c + 1

/-- Base case of `sfeFindFirstCoordFrom` at `0`. -/
@[simp]
theorem sfeFindFirstCoordFrom_zero (L K d : ℕ) : sfeFindFirstCoordFrom L K d 0 = 0 := by rfl

/-- Recursive step of `sfeFindFirstCoordFrom` at `c + 1`. -/
theorem sfeFindFirstCoordFrom_succ (L K d c : ℕ) :
    sfeFindFirstCoordFrom L K d (c + 1) =
      if d < L.choose K - (L - (c + 1)).choose K then sfeFindFirstCoordFrom L K d c else c + 1 := by
  rfl

/-- First-coordinate search algorithm starting from `min (L - K) (sfeIndexUpperBound L K d)` and
decrementing until `\eqref{require}` is satisfied. -/
noncomputable def sfeFindFirstCoord (L K d : ℕ) : ℕ :=
  sfeFindFirstCoordFrom L K d (min (L - K) (sfeIndexUpperBound L K d))

/-- Definitional unfolding of `sfeFindFirstCoord`. -/
theorem sfeFindFirstCoord_def (L K d : ℕ) :
    sfeFindFirstCoord L K d =
      sfeFindFirstCoordFrom L K d (min (L - K) (sfeIndexUpperBound L K d)) := by rfl

/-- Invariance and termination correctness of `sfeFindFirstCoordFrom`: starting at any `c` at
least as large as `b_0`, `sfeFindFirstCoordFrom L K d.1 c` terminates in `c - b_0` steps and
returns `b_0`. -/
theorem sfeFindFirstCoordFrom_eq {L K : ℕ} (hK : 1 ≤ K) (d : Fin (L.choose K))
    {c : ℕ} (hc : (((sfeRankEquiv L K).symm d).1 ⟨0, hK⟩).1 ≤ c) :
    sfeFindFirstCoordFrom L K d.1 c = (((sfeRankEquiv L K).symm d).1 ⟨0, hK⟩).1 := by
  set i := (((sfeRankEquiv L K).symm d).1 ⟨0, hK⟩).1
  have hreq := (sfeFirstCoord_eq_iff hK d i).mp rfl
  induction c with
  | zero =>
    have hi0 : i = 0 := by omega
    rw [sfeFindFirstCoordFrom_zero, hi0]
  | succ c ih =>
    rw [sfeFindFirstCoordFrom_succ]
    rcases eq_or_lt_of_le hc with heq | hlt
    · rw [← heq]
      split_ifs with hcond
      · exfalso; omega
      · rfl
    · split_ifs with hcond
      · exact ih (by omega)
      · exfalso
        have hle : (L - (c + 1)).choose K ≤ (L - (i + 1)).choose K :=
          Nat.choose_le_choose K (by omega)
        omega

/-- Correctness of `sfeFindFirstCoord`: for `1 ≤ K ≤ L` and `d : Fin (L.choose K)`,
`sfeFindFirstCoord L K d.1` equals the first coordinate of `(sfeRankEquiv L K).symm d`. -/
theorem sfeFindFirstCoord_eq {L K : ℕ} (hK : 1 ≤ K) (hKL : K ≤ L) (d : Fin (L.choose K)) :
    sfeFindFirstCoord L K d.1 = (((sfeRankEquiv L K).symm d).1 ⟨0, hK⟩).1 := by
  rw [sfeFindFirstCoord_def]
  apply sfeFindFirstCoordFrom_eq hK d
  exact le_min (sfeFirstCoord_le_sub hK _) (sfeFirstCoord_le_upperBound hK hKL d)

end AppendixA

end Papers.arxiv_2303_13860
