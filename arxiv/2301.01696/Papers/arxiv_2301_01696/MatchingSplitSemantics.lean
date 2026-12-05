module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leslie Ann Goldberg, Marc Roth,
   "Parameterised and Fine-grained Subgraph Counting, modulo $2$", arXiv:2301.01696,
   https://arxiv.org/abs/2301.01696, DOI: https://doi.org/10.1007/s00453-023-01178-0. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_01696.MatchingSplitCore
public import Papers.arxiv_2301_01696.MatchingSplitDet
public import Papers.arxiv_2301_01696.MatchingSplitPoly
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.ZMod.Basic

/-!
# Semantics of Core List Primitives for the Matching-Split Algorithm

This file proves the semantic correspondence between the executable list primitives in
`MatchingSplitPoly` and the abstract graph-theoretic definitions in `MatchingSplitCore`:
* `getD_eq_getElem`, `boundedTuples`, `boundedPow`, `listSumUnary`, `isNodupNat`, `listNatLexLe`,
  `listBoolLexLe`, and `polyMonomial`;
* `canonicalSplitList B H` vs. `canonicalSplit B H.induced`;
* `maskFinset`, `nbrMask`, `isoCountList`, `matchCountList`, `autCorePerms`, and `coreEmbReps`.
-/

public section

namespace Papers.arxiv_2301_01696

open Cslib Cslib.Complexity Polynomial

/-! ### 1. Semantics of Basic List, Lexicographic, and Polynomial Primitives -/

section BasicSemantics

theorem getD_eq_getElem {α : Type*} (l : List α) {i : ℕ} (hi : i < l.length) (d : α) :
    l.getD i d = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

theorem mem_boundedTuples {α : Type} {d k : ℕ} {xs : List α} (hk : k ≤ d) {t : List α} :
    t ∈ boundedTuples d k xs ↔ t.length = k ∧ ∀ x ∈ t, x ∈ xs := by
  induction d generalizing k t with
  | zero =>
    have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
    subst hk0
    simp only [boundedTuples_zero, List.mem_singleton]
    exact ⟨fun h => by subst h; simp, fun ⟨hlen, _⟩ => List.eq_nil_of_length_eq_zero hlen⟩
  | succ d ih =>
    simp only [boundedTuples_succ]
    cases k with
    | zero =>
      simp only [beq_self_eq_true, ↓reduceIte, List.mem_singleton]
      exact ⟨fun h => by subst h; simp, fun ⟨hlen, _⟩ => List.eq_nil_of_length_eq_zero hlen⟩
    | succ k =>
      simp only [Nat.succ_ne_zero, beq_iff_eq, ↓reduceIte, Nat.add_sub_cancel, List.mem_flatMap,
        List.mem_map]
      constructor
      · rintro ⟨x, hx, tl, htl, rfl⟩
        obtain ⟨hlen, hmem⟩ := (ih (Nat.le_of_succ_le_succ hk)).mp htl
        refine ⟨by simp [hlen], fun y hy => ?_⟩
        rcases List.mem_cons.mp hy with rfl | hy
        · exact hx
        · exact hmem y hy
      · rintro ⟨hlen, hmem⟩
        cases t with
        | nil => simp at hlen
        | cons x tl =>
          refine ⟨x, hmem x List.mem_cons_self, tl, ?_, rfl⟩
          exact (ih (Nat.le_of_succ_le_succ hk)).mpr
            ⟨by simpa using hlen, fun y hy => hmem y (List.mem_cons_of_mem x hy)⟩

theorem nodup_boundedTuples {α : Type} {d k : ℕ} {xs : List α}
    (hk : k ≤ d) (hxs : xs.Nodup) : (boundedTuples d k xs).Nodup := by
  induction d generalizing k with
  | zero => simp [boundedTuples_zero]
  | succ d ih =>
    simp only [boundedTuples_succ]
    cases k with
    | zero => simp
    | succ k =>
      simp only [Nat.succ_ne_zero, beq_iff_eq, ↓reduceIte, Nat.add_sub_cancel]
      rw [List.nodup_flatMap]
      refine ⟨fun x _ => (ih (Nat.le_of_succ_le_succ hk)).map (fun _ _ h => (List.cons.inj h).2),
        ?_⟩
      refine hxs.imp_of_mem fun {x y} _ _ hxy t ht1 ht2 => ?_
      rw [List.mem_map] at ht1 ht2
      rcases ht1 with ⟨_, _, rfl⟩
      rcases ht2 with ⟨_, _, hEq⟩
      exact hxy (List.cons.inj hEq).1.symm

theorem length_boundedTuples {α : Type} {d k : ℕ} {xs : List α} (hk : k ≤ d) :
    (boundedTuples d k xs).length = xs.length ^ k := by
  induction d generalizing k with
  | zero =>
    have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
    subst hk0; simp [boundedTuples_zero]
  | succ d ih =>
    simp only [boundedTuples_succ]
    cases k with
    | zero => simp
    | succ k =>
      simp only [Nat.succ_ne_zero, beq_iff_eq, ↓reduceIte, Nat.add_sub_cancel,
        List.length_flatMap, List.length_map, ih (Nat.le_of_succ_le_succ hk), List.map_const',
        List.sum_replicate, smul_eq_mul]
      rw [pow_succ']

theorem boundedPow_eq {d b e : ℕ} (he : e ≤ d) : boundedPow d b e = b ^ e := by
  induction d generalizing e with
  | zero =>
    have he0 : e = 0 := Nat.eq_zero_of_le_zero he
    subst he0; simp [boundedPow_zero]
  | succ d ih =>
    simp only [boundedPow_succ]
    cases e with
    | zero => simp
    | succ e =>
      simp only [Nat.succ_ne_zero, beq_iff_eq, ↓reduceIte, Nat.add_sub_cancel,
        ih (Nat.le_of_succ_le_succ he), pow_succ']

theorem listSumUnary_eq_sum (ns : List ℕ) : listSumUnary ns = ns.sum := by
  have h : ∀ (l : List ℕ) (acc : ℕ), l.foldl (· + ·) acc = acc + l.sum := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons x xs ih => intro acc; simp only [List.foldl_cons, List.sum_cons, ih]; omega
  simpa [listSumUnary_def] using h ns 0

theorem isNodupNat_eq_true_iff (xs : List ℕ) : isNodupNat xs = true ↔ xs.Nodup := by
  simp only [isNodupNat_def]
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, not_lt, beq_eq_false_iff_ne]
  rw [List.nodup_iff_injective_get]
  constructor
  · intro h i j hij
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · rcases h i.1 i.2 j.1 j.2 with hge | hneq
      · omega
      · rw [getD_eq_getElem xs i.2, getD_eq_getElem xs j.2] at hneq
        exact hneq hij
    · rcases h j.1 j.2 i.1 i.2 with hge | hneq
      · omega
      · rw [getD_eq_getElem xs j.2, getD_eq_getElem xs i.2] at hneq
        exact hneq hij.symm
  · intro hinj i hi j hj
    by_cases hlt : i < j
    · right
      rw [getD_eq_getElem xs hi, getD_eq_getElem xs hj]
      intro hEq
      have := hinj (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) hEq
      have : i = j := congrArg Fin.val this
      omega
    · left; omega

private theorem foldl_lexStep_true (l : List (Bool × Bool)) (b : Bool) :
    l.foldl lexStep (true, b) = (true, b) := by
  induction l with
  | nil => rfl
  | cons p ps ih => simpa [List.foldl_cons, lexStep_def] using ih

private theorem lexFold_cons_eq (l : List (Bool × Bool)) :
    lexFold ((false, true) :: l) = lexFold l := by
  simp [lexFold_def, List.foldl_cons, lexStep_def]

private theorem lexFold_cons_lt (b : Bool) (l : List (Bool × Bool)) :
    lexFold ((true, b) :: l) = true := by
  simp [lexFold_def, List.foldl_cons, lexStep_def, foldl_lexStep_true]

private theorem lexFold_cons_gt (l : List (Bool × Bool)) :
    lexFold ((false, false) :: l) = false := by
  simp [lexFold_def, List.foldl_cons, lexStep_def, foldl_lexStep_true]

theorem listNatLexLe_cons (a b : ℕ) (xs ys : List ℕ) :
    listNatLexLe (a :: xs) (b :: ys) =
      if a < b then true else if a = b then listNatLexLe xs ys else false := by
  simp only [listNatLexLe_def]
  rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
  have htl :
      ((List.range xs.length).map
        ((fun i => (decide ((a :: xs).getD i 0 < (b :: ys).getD i 0),
          (a :: xs).getD i 0 == (b :: ys).getD i 0)) ∘ Nat.succ)) =
      (List.range xs.length).map fun i =>
        (decide (xs.getD i 0 < ys.getD i 0), xs.getD i 0 == ys.getD i 0) :=
    List.map_congr_left fun i _ => rfl
  rw [htl]
  simp only [List.getD_cons_zero]
  by_cases hlt : a < b
  · simp [hlt, lexFold_cons_lt]
  · by_cases heq : a = b
    · subst heq; simp [lexFold_cons_eq]
    · have hbeq : (a == b) = false := beq_false_of_ne heq
      simp only [hlt, heq, decide_false, ↓reduceIte, hbeq]
      exact lexFold_cons_gt _

theorem listNatLexLe_refl (xs : List ℕ) : listNatLexLe xs xs = true := by
  induction xs with
  | nil => rfl
  | cons a xs ih => rw [listNatLexLe_cons]; simp [ih]

theorem listNatLexLe_total {xs ys : List ℕ} (h : xs.length = ys.length) :
    listNatLexLe xs ys = true ∨ listNatLexLe ys xs = true := by
  induction xs generalizing ys with
  | nil => left; rfl
  | cons a xs ih =>
    cases ys with
    | nil => simp at h
    | cons b ys =>
      rw [listNatLexLe_cons, listNatLexLe_cons]
      rcases lt_trichotomy a b with hlt | rfl | hgt
      · left; simp [hlt]
      · simp only [lt_self_iff_false, ↓reduceIte]
        exact ih (by simpa using h)
      · right; simp [hgt]

theorem listNatLexLe_antisymm {xs ys : List ℕ} (h : xs.length = ys.length)
    (h1 : listNatLexLe xs ys = true) (h2 : listNatLexLe ys xs = true) : xs = ys := by
  induction xs generalizing ys with
  | nil => exact (List.eq_nil_of_length_eq_zero (by simpa using h.symm)).symm
  | cons a xs ih =>
    cases ys with
    | nil => simp at h
    | cons b ys =>
      rw [listNatLexLe_cons] at h1 h2
      rcases lt_trichotomy a b with hlt | rfl | hgt
      · have hnot : ¬(b < a) := not_lt.mpr (le_of_lt hlt)
        have hne : b ≠ a := ne_of_gt hlt
        simp [hnot, hne] at h2
      · simp only [lt_self_iff_false, ↓reduceIte] at h1 h2
        rw [ih (by simpa using h) h1 h2]
      · have hnot : ¬(a < b) := not_lt.mpr (le_of_lt hgt)
        have hne : a ≠ b := ne_of_gt hgt
        simp [hnot, hne] at h1

theorem listNatLexLe_trans {xs ys zs : List ℕ}
    (hxy : xs.length = ys.length) (hyz : ys.length = zs.length)
    (h1 : listNatLexLe xs ys = true) (h2 : listNatLexLe ys zs = true) :
    listNatLexLe xs zs = true := by
  induction xs generalizing ys zs with
  | nil => rfl
  | cons a xs ih =>
    cases ys with
    | nil => simp at hxy
    | cons b ys =>
      cases zs with
      | nil => simp at hyz
      | cons c zs =>
        rw [listNatLexLe_cons] at h1 h2 ⊢
        rcases lt_trichotomy a b with hab | rfl | hab
        · rcases lt_trichotomy b c with hbc | rfl | hbc
          · simp [lt_trans hab hbc]
          · simp [hab]
          · have h1' : ¬(b < c) := not_lt.mpr (le_of_lt hbc)
            have h2' : b ≠ c := ne_of_gt hbc
            simp [h1', h2'] at h2
        · simp only [lt_self_iff_false, ↓reduceIte] at h1
          rcases lt_trichotomy a c with hac | rfl | hac
          · simp [hac]
          · simp only [lt_self_iff_false, ↓reduceIte] at h2 ⊢
            exact ih (by simpa using hxy) (by simpa using hyz) h1 h2
          · have h1' : ¬(a < c) := not_lt.mpr (le_of_lt hac)
            have h2' : a ≠ c := ne_of_gt hac
            simp [h1', h2'] at h2
        · have h1' : ¬(a < b) := not_lt.mpr (le_of_lt hab)
          have h2' : a ≠ b := ne_of_gt hab
          simp [h1', h2'] at h1

theorem listBoolLexLe_cons (a b : Bool) (xs ys : List Bool) :
    listBoolLexLe (a :: xs) (b :: ys) =
      if !a && b then true else if a == b then listBoolLexLe xs ys else false := by
  simp only [listBoolLexLe_def]
  rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
  have htl :
      ((List.range xs.length).map
        ((fun i => (!(a :: xs).getD i false && (b :: ys).getD i false,
          (a :: xs).getD i false == (b :: ys).getD i false)) ∘ Nat.succ)) =
      (List.range xs.length).map fun i =>
        (!xs.getD i false && ys.getD i false, xs.getD i false == ys.getD i false) :=
    List.map_congr_left fun i _ => rfl
  rw [htl]
  simp only [List.getD_cons_zero]
  cases a <;> cases b <;> simp [lexFold_cons_eq, lexFold_cons_lt, lexFold_cons_gt]

theorem listBoolLexLe_total {xs ys : List Bool} (h : xs.length = ys.length) :
    listBoolLexLe xs ys = true ∨ listBoolLexLe ys xs = true := by
  induction xs generalizing ys with
  | nil => left; rfl
  | cons a xs ih =>
    cases ys with
    | nil => simp at h
    | cons b ys =>
      rw [listBoolLexLe_cons, listBoolLexLe_cons]
      cases a <;> cases b
      · simp only [Bool.not_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte, BEq.rfl]
        exact ih (by simpa using h)
      · left; simp
      · right; simp
      · simp only [Bool.not_true, Bool.and_true, Bool.false_eq_true, ↓reduceIte, BEq.rfl]
        exact ih (by simpa using h)

theorem listBoolLexLe_antisymm {xs ys : List Bool} (h : xs.length = ys.length)
    (h1 : listBoolLexLe xs ys = true) (h2 : listBoolLexLe ys xs = true) : xs = ys := by
  induction xs generalizing ys with
  | nil => exact (List.eq_nil_of_length_eq_zero (by simpa using h.symm)).symm
  | cons a xs ih =>
    cases ys with
    | nil => simp at h
    | cons b ys =>
      rw [listBoolLexLe_cons] at h1 h2
      cases a <;> cases b
      · simp only [Bool.not_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte, BEq.rfl] at h1 h2
        rw [ih (by simpa using h) h1 h2]
      · simp at h2
      · simp at h1
      · simp only [Bool.not_true, Bool.and_true, Bool.false_eq_true, ↓reduceIte, BEq.rfl] at h1 h2
        rw [ih (by simpa using h) h1 h2]

theorem polyMonomial_rep (L d : ℕ) :
    PolyRep L (polyMonomial L d) ((X : Polynomial (ZMod 2)) ^ d) := by
  intro j hj
  rw [polyMonomial_def, getD_eq_getElem _ (by simp [hj]), List.getElem_map, List.getElem_range,
    Polynomial.coeff_X_pow]
  by_cases hjd : j = d
  · subst hjd; simp
  · simp [hjd]

theorem boolListXor_map_eq_sum_zmod {α : Type*} (xs : List α) (f : α → Bool) :
    (if boolListXor (xs.map f) = true then (1 : ZMod 2) else 0) =
      (xs.map fun x => if f x = true then (1 : ZMod 2) else 0).sum := by
  induction xs with
  | nil => simp [boolListXor_nil]
  | cons x xs ih =>
    simp only [List.map_cons, boolListXor_cons, List.sum_cons, ← ih]
    cases f x <;> cases boolListXor (xs.map f) <;> decide

end BasicSemantics

/-! ### 2. `canonicalSplitList` Matches `canonicalSplit` -/

section CanonicalSplitSemantics

theorem mem_canonicalSplitList_iff (B : ℕ) (H : Graph) (v : ℕ) :
    v ∈ canonicalSplitList B H ↔
      ∃ hv : v ∈ H.vertices, ⟨v, hv⟩ ∈ canonicalSplit B H.induced := by
  set vs := H.distinctVertices
  have hvs_nodup : vs.Nodup := H.nodup_distinctVertices
  have hvs_mem : ∀ x, x ∈ vs ↔ x ∈ H.vertices := fun _ => Graph.mem_distinctVertices
  have hdeg : ∀ x (hx : x ∈ H.vertices),
      (vs.filter fun w => H.adjBool x w).length =
        (Finset.univ.filter fun w : {u // u ∈ H.vertices} => H.induced.Adj ⟨x, hx⟩ w).card := by
    intro x hx
    have hnod : (vs.filter fun w => H.adjBool x w).Nodup := hvs_nodup.filter _
    rw [← List.toFinset_card_of_nodup hnod]
    refine Finset.card_bij (fun w hw => ⟨w, (hvs_mem w).mp (List.mem_filter.mp
        (List.mem_toFinset.mp hw)).1⟩) ?_ ?_ ?_
    · intro w hw
      have hw' := List.mem_filter.mp (List.mem_toFinset.mp hw)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Graph.adjBool_eq_true_iff H x w).mp hw'.2⟩
    · intro a _ b _ h; exact congrArg Subtype.val h
    · intro w hw
      have hw' := (Finset.mem_filter.mp hw).2
      refine ⟨w.1, List.mem_toFinset.mpr (List.mem_filter.mpr
        ⟨(hvs_mem w.1).mpr w.2, (Graph.adjBool_eq_true_iff H x w.1).mpr hw'⟩), Subtype.ext rfl⟩
  let high := vs.filter fun v => decide (B + 1 < (vs.filter fun w => H.adjBool v w).length)
  have hhigh : ∀ x, x ∈ high ↔ ∃ hx : x ∈ H.vertices,
      ⟨x, hx⟩ ∈ canonicalSplitHigh B H.induced := by
    intro x
    simp only [high, List.mem_filter, decide_eq_true_eq, canonicalSplitHigh_def, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hx, hlt⟩
      have hx' := (hvs_mem x).mp hx
      exact ⟨hx', by rwa [← hdeg x hx']⟩
    · rintro ⟨hx, hlt⟩
      exact ⟨(hvs_mem x).mpr hx, by rwa [hdeg x hx]⟩
  let deg2 := vs.filter fun u =>
    !high.contains u &&
      vs.any fun x =>
        !high.contains x && H.adjBool u x &&
          vs.any fun y => !high.contains y && !(x == y) && H.adjBool u y
  have hdeg2 : ∀ u, u ∈ deg2 ↔ ∃ hu : u ∈ H.vertices,
      ⟨u, hu⟩ ∈ canonicalSplitDeg2 B H.induced := by
    intro u
    simp only [deg2, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true',
      List.contains_eq_mem, decide_eq_false_iff_not, List.any_eq_true, beq_eq_false_iff_ne,
      canonicalSplitDeg2_def, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hu, hnh, x, hx, ⟨hxnh, hux⟩, y, hy, ⟨hynh, hxy⟩, huy⟩
      have hu' := (hvs_mem u).mp hu
      have hx' := (hvs_mem x).mp hx
      have hy' := (hvs_mem y).mp hy
      refine ⟨hu', fun h => hnh ((hhigh u).mpr ⟨hu', h⟩), ⟨x, hx'⟩, ⟨y, hy'⟩,
        fun h => hxnh ((hhigh x).mpr ⟨hx', h⟩), fun h => hynh ((hhigh y).mpr ⟨hy', h⟩),
        fun h => hxy (congrArg Subtype.val h),
        (Graph.adjBool_eq_true_iff H u x).mp hux, (Graph.adjBool_eq_true_iff H u y).mp huy⟩
    · rintro ⟨hu, hnh, x, y, hxnh, hynh, hxy, hux, huy⟩
      refine ⟨(hvs_mem u).mpr hu, fun h => hnh ((hhigh u).mp h).2,
        x.1, (hvs_mem x.1).mpr x.2, ⟨fun h => hxnh ((hhigh x.1).mp h).2,
          (Graph.adjBool_eq_true_iff H u x.1).mpr hux⟩,
        y.1, (hvs_mem y.1).mpr y.2, ⟨fun h => hynh ((hhigh y.1).mp h).2,
          fun h => hxy (Subtype.ext h)⟩,
        (Graph.adjBool_eq_true_iff H u y.1).mpr huy⟩
  let big := vs.filter fun v =>
    !high.contains v && (deg2.contains v || deg2.any fun u => H.adjBool v u)
  have hbig : ∀ x, x ∈ big ↔ ∃ hx : x ∈ H.vertices,
      ⟨x, hx⟩ ∈ canonicalSplitBig B H.induced := by
    intro x
    simp only [big, List.mem_filter, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      List.contains_eq_mem, decide_eq_true_eq, decide_eq_false_iff_not, List.any_eq_true,
      canonicalSplitBig_def, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hx, hnh, hmem | ⟨u, hu, hxu⟩⟩
      · have hx' := (hvs_mem x).mp hx
        exact ⟨hx', fun h => hnh ((hhigh x).mpr ⟨hx', h⟩), Or.inl ((hdeg2 x).mp hmem).2⟩
      · have hx' := (hvs_mem x).mp hx
        obtain ⟨hu', hu_deg⟩ := (hdeg2 u).mp hu
        exact ⟨hx', fun h => hnh ((hhigh x).mpr ⟨hx', h⟩),
          Or.inr ⟨⟨u, hu'⟩, hu_deg, (Graph.adjBool_eq_true_iff H x u).mp hxu⟩⟩
    · rintro ⟨hx, hnh, hmem | ⟨u, hu_deg, hxu⟩⟩
      · exact ⟨(hvs_mem x).mpr hx, fun h => hnh ((hhigh x).mp h).2,
          Or.inl ((hdeg2 x).mpr ⟨hx, hmem⟩)⟩
      · exact ⟨(hvs_mem x).mpr hx, fun h => hnh ((hhigh x).mp h).2,
          Or.inr ⟨u.1, (hdeg2 u.1).mpr ⟨u.2, hu_deg⟩,
            (Graph.adjBool_eq_true_iff H x u.1).mpr hxu⟩⟩
  change v ∈ vs.filter (fun v => high.contains v || big.contains v) ↔ _
  simp only [List.mem_filter, Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq,
    canonicalSplit_def, Finset.mem_union]
  constructor
  · rintro ⟨_, hh | hb⟩
    · obtain ⟨hx, hmem⟩ := (hhigh v).mp hh
      exact ⟨hx, Or.inl hmem⟩
    · obtain ⟨hx, hmem⟩ := (hbig v).mp hb
      exact ⟨hx, Or.inr hmem⟩
  · rintro ⟨hv, hh | hb⟩
    · exact ⟨(hvs_mem v).mpr hv, Or.inl ((hhigh v).mpr ⟨hv, hh⟩)⟩
    · exact ⟨(hvs_mem v).mpr hv, Or.inr ((hbig v).mpr ⟨hv, hb⟩)⟩

theorem nodup_canonicalSplitList (B : ℕ) (H : Graph) : (canonicalSplitList B H).Nodup :=
  H.nodup_distinctVertices.filter _

/-- Equivalence indexing the canonical splitting set `canonicalSplit B H.induced` by positions in
`canonicalSplitList B H`. -/
noncomputable def canonicalSplitEquiv (B : ℕ) (H : Graph) :
    Fin (canonicalSplitList B H).length ≃ canonicalSplit B H.induced := by
  let uList := canonicalSplitList B H
  have hnod : uList.Nodup := nodup_canonicalSplitList B H
  let e1 : Fin uList.length ≃ {v : ℕ // v ∈ uList} := hnod.getEquiv _
  let e2 : {v : ℕ // v ∈ uList} ≃ canonicalSplit B H.induced :=
    { toFun := fun ⟨v, hv⟩ =>
        let h := (mem_canonicalSplitList_iff B H v).mp hv
        ⟨⟨v, h.1⟩, h.2⟩
      invFun := fun ⟨⟨v, hv⟩, hmem⟩ =>
        ⟨v, (mem_canonicalSplitList_iff B H v).mpr ⟨hv, hmem⟩⟩
      left_inv := fun ⟨_, _⟩ => Subtype.ext rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ => Subtype.ext (Subtype.ext rfl) }
  exact e1.trans e2

theorem canonicalSplitEquiv_val (B : ℕ) (H : Graph)
    (i : Fin (canonicalSplitList B H).length) :
    ((canonicalSplitEquiv B H i).1 : ℕ) = (canonicalSplitList B H).getD i.1 0 := by
  rw [getD_eq_getElem _ i.2]
  rfl

theorem length_canonicalSplitList_eq_card (B : ℕ) (H : Graph) :
    (canonicalSplitList B H).length = (canonicalSplit B H.induced).card := by
  simpa using Fintype.card_congr (canonicalSplitEquiv B H)

end CanonicalSplitSemantics

/-! ### 3. Bitmasks, Type Counts, Automorphisms, and Orbit Representatives -/

section CoreListSemantics

/-- The finite subset of `U` selected by a boolean bitmask `m` along the indexing `eU`. -/
@[expose]
def maskFinset {U : Type*} [Fintype U] {k : ℕ}
    (eU : Fin k ≃ U) (m : List Bool) : Finset U :=
  Finset.univ.filter fun u => m.getD (eU.symm u).1 false = true

theorem maskFinset_def {U : Type*} [Fintype U] {k : ℕ}
    (eU : Fin k ≃ U) (m : List Bool) :
    maskFinset eU m = (Finset.univ.filter fun u => m.getD (eU.symm u).1 false = true) := rfl

theorem maskFinset_injective {U : Type*} [Fintype U] {k : ℕ}
    (eU : Fin k ≃ U) {m₁ m₂ : List Bool} (h₁ : m₁.length = k) (h₂ : m₂.length = k)
    (heq : maskFinset eU m₁ = maskFinset eU m₂) : m₁ = m₂ := by
  refine List.ext_getElem (h₁.trans h₂.symm) fun i hi₁ hi₂ => ?_
  have hi : i < k := h₁ ▸ hi₁
  have hmem := Finset.ext_iff.mp heq (eU ⟨i, hi⟩)
  simp only [maskFinset, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply]
    at hmem
  rw [getD_eq_getElem m₁ hi₁, getD_eq_getElem m₂ hi₂] at hmem
  exact Bool.eq_iff_iff.mpr hmem

theorem exists_maskFinset {U : Type*} [Fintype U] {k : ℕ}
    (eU : Fin k ≃ U) (A : Finset U) :
    ∃ m : List Bool, m.length = k ∧ maskFinset eU m = A := by
  classical
  refine ⟨(List.range k).map fun i => if h : i < k then decide (eU ⟨i, h⟩ ∈ A) else false,
    by simp, ?_⟩
  ext u
  simp only [maskFinset, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [getD_eq_getElem _ (by simp [(eU.symm u).2]), List.getElem_map, List.getElem_range]
  simp [(eU.symm u).2]

theorem mem_allMasks {B k : ℕ} (hk : k ≤ splitBound B) {m : List Bool} :
    m ∈ allMasks B k ↔ m.length = k := by
  simp only [allMasks_def]
  rw [mem_boundedTuples hk]
  exact ⟨fun h => h.1, fun h => ⟨h, fun b _ => by cases b <;> simp⟩⟩

theorem nodup_allMasks {B k : ℕ} (hk : k ≤ splitBound B) : (allMasks B k).Nodup :=
  nodup_boundedTuples hk (by simp)

theorem length_allMasks {B k : ℕ} (hk : k ≤ splitBound B) :
    (allMasks B k).length = 2 ^ k := by
  simpa [allMasks_def] using length_boundedTuples (xs := [false, true]) hk

theorem nbrMask_spec (B : ℕ) (H : Graph) (v : {x // x ∈ H.vertices}) :
    (nbrMask H (canonicalSplitList B H) v.1).length = (canonicalSplitList B H).length ∧
    maskFinset (canonicalSplitEquiv B H) (nbrMask H (canonicalSplitList B H) v.1) =
      nbrInU H.induced (canonicalSplit B H.induced) v := by
  set uList := canonicalSplitList B H
  set eU := canonicalSplitEquiv B H
  refine ⟨by simp [nbrMask_def], ?_⟩
  ext u
  simp only [maskFinset, nbrInU_def, Finset.mem_filter, Finset.mem_univ, true_and]
  have hi : (eU.symm u).1 < uList.length := (eU.symm u).2
  rw [nbrMask_def, getD_eq_getElem _ (by simp), List.getElem_map,
    ← getD_eq_getElem uList hi 0, ← canonicalSplitEquiv_val B H (eU.symm u),
    Equiv.apply_symm_apply]
  exact Graph.adjBool_eq_true_iff H v.1 u.1.1

theorem restVerts_nodup (H : Graph) (uList : List ℕ) : (restVerts H uList).Nodup :=
  H.nodup_distinctVertices.filter _

theorem mem_restVerts_iff (B : ℕ) (H : Graph) (v : ℕ) :
    v ∈ restVerts H (canonicalSplitList B H) ↔
      ∃ hv : v ∈ H.vertices, ⟨v, hv⟩ ∉ canonicalSplit B H.induced := by
  simp only [restVerts_def, List.mem_filter, Bool.not_eq_true', List.contains_eq_mem,
    decide_eq_false_iff_not, Graph.mem_distinctVertices, mem_canonicalSplitList_iff]
  exact ⟨fun ⟨hv, hnot⟩ => ⟨hv, fun h => hnot ⟨hv, h⟩⟩,
    fun ⟨hv, hnot⟩ => ⟨hv, fun ⟨_, h⟩ => hnot h⟩⟩

theorem isoCountList_eq (B : ℕ) (H : Graph) {m : List Bool}
    (hm : m.length = (canonicalSplitList B H).length) :
    isoCountList H (canonicalSplitList B H) m =
      isolatedTypeCount H.induced (canonicalSplit B H.induced)
        (maskFinset (canonicalSplitEquiv B H) m) := by
  set uList := canonicalSplitList B H
  set U := canonicalSplit B H.induced
  set eU := canonicalSplitEquiv B H
  set rest := restVerts H uList
  have hnod : (rest.filter fun v =>
      !(rest.any fun w => H.adjBool v w) && nbrMask H uList v == m).Nodup :=
    (restVerts_nodup H uList).filter _
  simp only [isoCountList_def, isolatedTypeCount_def]
  rw [← List.toFinset_card_of_nodup hnod]
  refine Finset.card_bij (fun v hv =>
      ⟨v, ((mem_restVerts_iff B H v).mp (List.mem_filter.mp (List.mem_toFinset.mp hv)).1).1⟩)
    ?_ ?_ ?_
  · intro v hv
    have hv' := List.mem_filter.mp (List.mem_toFinset.mp hv)
    obtain ⟨hv_mem, hv_notU⟩ := (mem_restVerts_iff B H v).mp hv'.1
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false, beq_iff_eq] at hv'
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv_notU, ?_, ?_⟩
    · intro w hw hadj
      have hw_rest : w.1 ∈ rest := (mem_restVerts_iff B H w.1).mpr ⟨w.2, hw⟩
      exact absurd ((Graph.adjBool_eq_true_iff H v w.1).mpr hadj) (hv'.2.1 w.1 hw_rest)
    · rw [← (nbrMask_spec B H ⟨v, hv_mem⟩).2, hv'.2.2]
  · intro a _ b _ h; exact congrArg Subtype.val h
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    refine ⟨v.1, List.mem_toFinset.mpr (List.mem_filter.mpr ⟨(mem_restVerts_iff B H v.1).mpr
        ⟨v.2, hv.1⟩, ?_⟩), Subtype.ext rfl⟩
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false, beq_iff_eq]
    refine ⟨fun w hw hadj => ?_, ?_⟩
    · obtain ⟨hw_mem, hw_notU⟩ := (mem_restVerts_iff B H w).mp hw
      exact hv.2.1 ⟨w, hw_mem⟩ hw_notU ((Graph.adjBool_eq_true_iff H v.1 w).mp hadj)
    · have hspec := nbrMask_spec B H v
      exact maskFinset_injective eU hspec.1 hm (hspec.2.trans hv.2.2)

theorem matchCountList_eq (B : ℕ) (H : Graph) {m₁ m₂ : List Bool}
    (hm₁ : m₁.length = (canonicalSplitList B H).length)
    (hm₂ : m₂.length = (canonicalSplitList B H).length) :
    matchCountList H (canonicalSplitList B H) m₁ m₂ =
      matchingTypeCount H.induced (canonicalSplit B H.induced)
        s(maskFinset (canonicalSplitEquiv B H) m₁, maskFinset (canonicalSplitEquiv B H) m₂) := by
  set uList := canonicalSplitList B H
  set U := canonicalSplit B H.induced
  set eU := canonicalSplitEquiv B H
  set rest := restVerts H uList
  have hrest_nodup : rest.Nodup := restVerts_nodup H uList
  let pairs := (List.range rest.length).flatMap fun i =>
    ((List.range rest.length).filter fun j =>
      let a := rest.getD i 0
      let b := rest.getD j 0
      let ma := nbrMask H uList a
      let mb := nbrMask H uList b
      decide (i < j) && H.adjBool a b &&
        ((ma == m₁ && mb == m₂) || (ma == m₂ && mb == m₁))).map fun j => (i, j)
  have hlen_eq : matchCountList H uList m₁ m₂ = pairs.length := by
    simp only [matchCountList_def]
    simp only [pairs, List.length_flatMap, List.length_map]
    rfl
  have hpairs_nodup : pairs.Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun i _ => (List.nodup_range.filter _).map fun _ _ h => (Prod.mk.inj h).2, ?_⟩
    refine List.nodup_range.imp_of_mem fun {i₁ i₂} _ _ hne p hp1 hp2 => ?_
    rw [List.mem_map] at hp1 hp2
    rcases hp1 with ⟨_, _, rfl⟩
    rcases hp2 with ⟨_, _, hEq⟩
    exact hne (Prod.mk.inj hEq).1.symm
  rw [hlen_eq, ← List.toFinset_card_of_nodup hpairs_nodup]
  simp only [matchingTypeCount_def]
  have hget_mem : ∀ i (hi : i < rest.length),
      ∃ h : rest.getD i 0 ∈ H.vertices, ⟨rest.getD i 0, h⟩ ∉ U := fun i hi => by
    have hmem : rest.getD i 0 ∈ rest := by
      rw [getD_eq_getElem rest hi]
      exact List.getElem_mem hi
    exact (mem_restVerts_iff B H _).mp hmem
  have hpair_mem : ∀ p, p ∈ pairs.toFinset ↔
      p.1 < rest.length ∧ p.2 < rest.length ∧ p.1 < p.2 ∧
      H.adjBool (rest.getD p.1 0) (rest.getD p.2 0) = true ∧
      ((nbrMask H uList (rest.getD p.1 0) = m₁ ∧ nbrMask H uList (rest.getD p.2 0) = m₂) ∨
       (nbrMask H uList (rest.getD p.1 0) = m₂ ∧ nbrMask H uList (rest.getD p.2 0) = m₁)) := by
    intro ⟨i, j⟩
    simp only [pairs, List.mem_toFinset, List.mem_flatMap, List.mem_range, List.mem_map,
      List.mem_filter, Prod.mk.injEq, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
      beq_iff_eq]
    constructor
    · rintro ⟨i', hi', j', ⟨hj', ⟨hij, hadj⟩, hmasks⟩, rfl, rfl⟩
      exact ⟨hi', hj', hij, hadj, hmasks⟩
    · rintro ⟨hi, hj, hij, hadj, hmasks⟩
      exact ⟨i, hi, j, ⟨hj, ⟨hij, hadj⟩, hmasks⟩, rfl, rfl⟩
  refine Finset.card_bij
    (fun p hp =>
      let h := (hpair_mem p).mp hp
      s(⟨rest.getD p.1 0, (hget_mem p.1 h.1).1⟩, ⟨rest.getD p.2 0, (hget_mem p.2 h.2.1).1⟩))
    ?_ ?_ ?_
  · intro p hp
    have h := (hpair_mem p).mp hp
    let a : {v // v ∈ H.vertices} := ⟨rest.getD p.1 0, (hget_mem p.1 h.1).1⟩
    let b : {v // v ∈ H.vertices} := ⟨rest.getD p.2 0, (hget_mem p.2 h.2.1).1⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
    · intro x hx
      rw [Sym2.mem_iff] at hx
      rcases hx with rfl | rfl
      · exact (hget_mem p.1 h.1).2
      · exact (hget_mem p.2 h.2.1).2
    · exact (Graph.adjBool_eq_true_iff H a.1 b.1).mp h.2.2.2.1
    · rw [Sym2.map_mk, ← (nbrMask_spec B H a).2, ← (nbrMask_spec B H b).2, Sym2.eq_iff]
      rcases h.2.2.2.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨congrArg _ h1, congrArg _ h2⟩
      · exact Or.inr ⟨congrArg _ h1, congrArg _ h2⟩
  · intro p₁ hp₁ p₂ hp₂ hEq
    have h₁ := (hpair_mem p₁).mp hp₁
    have h₂ := (hpair_mem p₂).mp hp₂
    rw [Sym2.eq_iff] at hEq
    have hinj := List.nodup_iff_injective_get.mp hrest_nodup
    rcases hEq with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · have ha' : rest[p₁.1]'(h₁.1) = rest[p₂.1]'(h₂.1) := by
        have h : rest.getD p₁.1 0 = rest.getD p₂.1 0 := congrArg Subtype.val ha
        rwa [getD_eq_getElem rest h₁.1, getD_eq_getElem rest h₂.1] at h
      have hb' : rest[p₁.2]'(h₁.2.1) = rest[p₂.2]'(h₂.2.1) := by
        have h : rest.getD p₁.2 0 = rest.getD p₂.2 0 := congrArg Subtype.val hb
        rwa [getD_eq_getElem rest h₁.2.1, getD_eq_getElem rest h₂.2.1] at h
      exact Prod.ext (Fin.mk.inj (hinj ha')) (Fin.mk.inj (hinj hb'))
    · have ha' : rest[p₁.1]'(h₁.1) = rest[p₂.2]'(h₂.2.1) := by
        have h : rest.getD p₁.1 0 = rest.getD p₂.2 0 := congrArg Subtype.val ha
        rwa [getD_eq_getElem rest h₁.1, getD_eq_getElem rest h₂.2.1] at h
      have hb' : rest[p₁.2]'(h₁.2.1) = rest[p₂.1]'(h₂.1) := by
        have h : rest.getD p₁.2 0 = rest.getD p₂.1 0 := congrArg Subtype.val hb
        rwa [getD_eq_getElem rest h₁.2.1, getD_eq_getElem rest h₂.1] at h
      have h12 : p₁.1 = p₂.2 := Fin.mk.inj (hinj ha')
      have h21 : p₁.2 = p₂.1 := Fin.mk.inj (hinj hb')
      omega
  · intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
    induction e using Sym2.ind with
    | _ a b =>
      have ha_rest : a.1 ∈ rest := (mem_restVerts_iff B H a.1).mpr
        ⟨a.2, he.1 a (Sym2.mem_mk_left _ _)⟩
      have hb_rest : b.1 ∈ rest := (mem_restVerts_iff B H b.1).mpr
        ⟨b.2, he.1 b (Sym2.mem_mk_right _ _)⟩
      obtain ⟨ia, hia, ha_eq⟩ := List.mem_iff_getElem.mp ha_rest
      obtain ⟨ib, hib, hb_eq⟩ := List.mem_iff_getElem.mp hb_rest
      have hne_ab : a ≠ b := H.induced.ne_of_adj he.2.1
      have hne_i : ia ≠ ib := by
        intro hEq; subst hEq
        exact hne_ab (Subtype.ext (ha_eq.symm.trans hb_eq))
      have hmasks : (nbrMask H uList a.1 = m₁ ∧ nbrMask H uList b.1 = m₂) ∨
          (nbrMask H uList a.1 = m₂ ∧ nbrMask H uList b.1 = m₁) := by
        have hsym := he.2.2
        rw [Sym2.map_mk, Sym2.eq_iff] at hsym
        rcases hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨maskFinset_injective eU (nbrMask_spec B H a).1 hm₁
              ((nbrMask_spec B H a).2.trans h1),
            maskFinset_injective eU (nbrMask_spec B H b).1 hm₂
              ((nbrMask_spec B H b).2.trans h2)⟩
        · exact Or.inr ⟨maskFinset_injective eU (nbrMask_spec B H a).1 hm₂
              ((nbrMask_spec B H a).2.trans h1),
            maskFinset_injective eU (nbrMask_spec B H b).1 hm₁
              ((nbrMask_spec B H b).2.trans h2)⟩
      rcases lt_or_gt_of_ne hne_i with hlt | hgt
      · refine ⟨(ia, ib), (hpair_mem (ia, ib)).mpr ⟨hia, hib, hlt, ?_, ?_⟩, ?_⟩
        · rw [getD_eq_getElem rest hia, getD_eq_getElem rest hib, ha_eq, hb_eq]
          exact (Graph.adjBool_eq_true_iff H a.1 b.1).mpr he.2.1
        · rwa [getD_eq_getElem rest hia, getD_eq_getElem rest hib, ha_eq, hb_eq]
        · rw [Sym2.eq_iff]
          left
          exact ⟨Subtype.ext ((getD_eq_getElem rest hia 0).trans ha_eq),
            Subtype.ext ((getD_eq_getElem rest hib 0).trans hb_eq)⟩
      · refine ⟨(ib, ia), (hpair_mem (ib, ia)).mpr ⟨hib, hia, hgt, ?_, ?_⟩, ?_⟩
        · rw [getD_eq_getElem rest hib, getD_eq_getElem rest hia, ha_eq, hb_eq]
          exact (Graph.adjBool_eq_true_iff H b.1 a.1).mpr he.2.1.symm
        · rw [getD_eq_getElem rest hib, getD_eq_getElem rest hia, ha_eq, hb_eq]
          rcases hmasks with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inr ⟨h2, h1⟩
          · exact Or.inl ⟨h2, h1⟩
        · rw [Sym2.eq_iff]
          right
          exact ⟨Subtype.ext ((getD_eq_getElem rest hib 0).trans hb_eq),
            Subtype.ext ((getD_eq_getElem rest hia 0).trans ha_eq)⟩

theorem mem_autCorePerms_iff (B : ℕ) (H : Graph)
    (hk : (canonicalSplitList B H).length ≤ splitBound B) (p : List ℕ) :
    p ∈ autCorePerms B H (canonicalSplitList B H) ↔
      ∃ τ : AutCore H.induced (canonicalSplit B H.induced),
        p = (List.range (canonicalSplitList B H).length).map fun i =>
          if h : i < (canonicalSplitList B H).length then
            ((canonicalSplitEquiv B H).symm (τ.1 (canonicalSplitEquiv B H ⟨i, h⟩))).1
          else 0 := by
  simp only [autCorePerms_def]
  simp only [List.mem_filter, mem_boundedTuples hk, List.mem_range, Bool.and_eq_true,
    isNodupNat_eq_true_iff, List.all_eq_true, beq_iff_eq, mem_allMasks hk, Bool.or_eq_true,
    Bool.not_eq_true', Bool.eq_false_iff]
  let uList := canonicalSplitList B H
  let k := uList.length
  let U := canonicalSplit B H.induced
  let eU := canonicalSplitEquiv B H
  constructor
  · rintro ⟨⟨hlen, hbound⟩, ⟨⟨⟨hnod, hadj⟩, hiso⟩, hmatch⟩⟩
    have hlen' : p.length = k := hlen
    have hfun_lt : ∀ i : Fin k, p.getD i.1 0 < k := fun i => by
      have hi : i.1 < p.length := by rw [hlen']; exact i.2
      have hmem : p.getD i.1 0 ∈ p := by
        rw [getD_eq_getElem p hi]; exact List.getElem_mem hi
      exact hbound _ hmem
    let fFin : Fin k → Fin k := fun i => ⟨p.getD i.1 0, hfun_lt i⟩
    have hfFin_inj : Function.Injective fFin := by
      intro i j hij
      have hi : i.1 < p.length := by rw [hlen']; exact i.2
      have hj : j.1 < p.length := by rw [hlen']; exact j.2
      have hval : p[i.1]'hi = p[j.1]'hj := by
        have h := congrArg Fin.val hij
        dsimp only [fFin] at h
        rwa [getD_eq_getElem p hi, getD_eq_getElem p hj] at h
      exact Fin.ext (Fin.mk.inj (List.nodup_iff_injective_get.mp hnod hval))
    let eFin : Equiv.Perm (Fin k) :=
      Equiv.ofBijective fFin (Finite.injective_iff_bijective.mp hfFin_inj)
    let eU_perm : Equiv.Perm U := (eU.symm.trans eFin).trans eU
    have heU_perm_adj : ∀ a b : U,
        (H.induced.induce (U : Set _)).Adj (eU_perm a) (eU_perm b) ↔
          (H.induced.induce (U : Set _)).Adj a b := by
      intro a b
      let i := eU.symm a
      let j := eU.symm b
      have h1 := hadj i.1 i.2 j.1 j.2
      have ha_val : (a.1 : ℕ) = uList.getD i.1 0 := by
        have h := canonicalSplitEquiv_val B H i
        rwa [Equiv.apply_symm_apply] at h
      have hb_val : (b.1 : ℕ) = uList.getD j.1 0 := by
        have h := canonicalSplitEquiv_val B H j
        rwa [Equiv.apply_symm_apply] at h
      have hea_val : ((eU_perm a).1 : ℕ) = uList.getD (p.getD i.1 0) 0 :=
        canonicalSplitEquiv_val B H (fFin i)
      have heb_val : ((eU_perm b).1 : ℕ) = uList.getD (p.getD j.1 0) 0 :=
        canonicalSplitEquiv_val B H (fFin j)
      change H.toSimpleGraph.Adj (eU_perm a).1.1 (eU_perm b).1.1 ↔ H.toSimpleGraph.Adj a.1.1 b.1.1
      rw [← Graph.adjBool_eq_true_iff, ← Graph.adjBool_eq_true_iff, hea_val, heb_val, ha_val,
        hb_val, h1]
    let τIso : H.induced.induce (U : Set _) ≃g H.induced.induce (U : Set _) :=
      { toEquiv := eU_perm
        map_rel_iff' := fun {a b} => heU_perm_adj a b }
    have hpull : ∀ m : List Bool, m.length = k →
        (pullbackMask p m).length = k ∧
        maskFinset eU (pullbackMask p m) =
          (maskFinset eU m).map τIso.symm.toEquiv.toEmbedding := by
      intro m hm
      refine ⟨by simp [pullbackMask_def, hlen'], ?_⟩
      ext u
      simp only [maskFinset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        RelIso.coe_fn_toEquiv, Function.Embedding.coeFn_mk]
      have hu_lt : (eU.symm u).1 < p.length := by rw [hlen']; exact (eU.symm u).2
      rw [pullbackMask_def, getD_eq_getElem _ (by simp [hu_lt]), List.getElem_map,
        ← getD_eq_getElem p hu_lt 0]
      constructor
      · intro h
        refine ⟨τIso u, ?_, τIso.symm_apply_apply u⟩
        have heq : (eU.symm (τIso u)).1 = p.getD (eU.symm u).1 0 := by
          change (eU.symm (eU (fFin (eU.symm u)))).1 = _
          rw [Equiv.symm_apply_apply]
        rwa [heq]
      · rintro ⟨w, hw, rfl⟩
        have heq : p.getD (eU.symm (τIso.symm w)).1 0 = (eU.symm w).1 := by
          have h1 : eFin (eFin.symm (eU.symm w)) = eU.symm w := eFin.apply_symm_apply _
          have h2 : eU.symm (τIso.symm w) = eFin.symm (eU.symm w) := by
            change eU.symm (eU (eFin.symm (eU.symm w))) = _
            exact Equiv.symm_apply_apply _ _
          rw [h2]
          exact congrArg Fin.val h1
        rwa [heq]
    have hmap_cancel : ∀ A : Finset U,
        (A.map τIso.toEquiv.toEmbedding).map τIso.symm.toEquiv.toEmbedding = A := by
      intro A; ext u
      simp only [Finset.mem_map, RelIso.coe_fn_toEquiv, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
        rwa [τIso.symm_apply_apply]
      · intro hu
        exact ⟨τIso u, ⟨u, hu, rfl⟩, τIso.symm_apply_apply u⟩
    have hc1 : ∀ A : Finset U,
        isolatedTypeCount H.induced U (A.map τIso.toEquiv.toEmbedding) =
          isolatedTypeCount H.induced U A := by
      intro A
      obtain ⟨m, hm, hAm⟩ := exists_maskFinset eU (A.map τIso.toEquiv.toEmbedding)
      have h1 := hiso m hm
      rw [isoCountList_eq B H (hpull m hm).1, isoCountList_eq B H hm, (hpull m hm).2, hAm,
        hmap_cancel] at h1
      exact h1.symm
    have hc2 : ∀ q : Sym2 (Finset U),
        matchingTypeCount H.induced U (Sym2.map (fun A => A.map τIso.toEquiv.toEmbedding) q) =
          matchingTypeCount H.induced U q := by
      intro q
      induction q using Sym2.ind with
      | _ A₁ A₂ =>
        obtain ⟨m₁, hm₁, hAm₁⟩ := exists_maskFinset eU (A₁.map τIso.toEquiv.toEmbedding)
        obtain ⟨m₂, hm₂, hAm₂⟩ := exists_maskFinset eU (A₂.map τIso.toEquiv.toEmbedding)
        have hstep : ∀ a b : List Bool, a.length = k → b.length = k → listBoolLexLe a b = true →
            matchCountList H uList (pullbackMask p a) (pullbackMask p b) =
              matchCountList H uList a b := fun a b ha hb hle => by
          rcases hmatch a ha b hb with hnot | heq
          · exact absurd hle hnot
          · exact heq
        have heq_mc : matchCountList H uList (pullbackMask p m₁) (pullbackMask p m₂) =
            matchCountList H uList m₁ m₂ := by
          rcases listBoolLexLe_total (hm₁.trans hm₂.symm) with hle | hle
          · exact hstep m₁ m₂ hm₁ hm₂ hle
          · have h2 := hstep m₂ m₁ hm₂ hm₁ hle
            rw [matchCountList_eq B H (hpull m₂ hm₂).1 (hpull m₁ hm₁).1,
              matchCountList_eq B H hm₂ hm₁] at h2
            rw [matchCountList_eq B H (hpull m₁ hm₁).1 (hpull m₂ hm₂).1,
              matchCountList_eq B H hm₁ hm₂, Sym2.eq_swap, h2, Sym2.eq_swap]
        rw [matchCountList_eq B H (hpull m₁ hm₁).1 (hpull m₂ hm₂).1,
          matchCountList_eq B H hm₁ hm₂, (hpull m₁ hm₁).2, (hpull m₂ hm₂).2, hAm₁, hAm₂,
          hmap_cancel, hmap_cancel] at heq_mc
        simpa [Sym2.map_mk] using heq_mc.symm
    refine ⟨⟨τIso, hc1, hc2⟩, ?_⟩
    refine List.ext_getElem (by simp [hlen]) fun i hi₁ hi₂ => ?_
    simp only [List.getElem_map, List.getElem_range]
    have hik : i < k := by rw [← hlen']; exact hi₁
    rw [dite_eq_left hik]
    change p[i]'hi₁ = (eU.symm (eU (fFin (eU.symm (eU ⟨i, hik⟩))))).1
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    exact (getD_eq_getElem p hi₁ 0).symm
  · rintro ⟨τ, rfl⟩
    have hlen : ((List.range k).map fun i =>
        if h : i < k then (eU.symm (τ.1 (eU ⟨i, h⟩))).1 else 0).length = k := by simp
    have hget : ∀ i (hi : i < k),
        (((List.range k).map fun j =>
          if h : j < k then (eU.symm (τ.1 (eU ⟨j, h⟩))).1 else 0).getD i 0) =
          (eU.symm (τ.1 (eU ⟨i, hi⟩))).1 := fun i hi => by
      rw [getD_eq_getElem _ (by simp [hi]), List.getElem_map, List.getElem_range]
      simp [hi]
    have hpull_eq : ∀ m : List Bool, m.length = k →
        (pullbackMask ((List.range k).map fun i =>
          if h : i < k then (eU.symm (τ.1 (eU ⟨i, h⟩))).1 else 0) m).length = k ∧
        maskFinset eU (pullbackMask ((List.range k).map fun i =>
          if h : i < k then (eU.symm (τ.1 (eU ⟨i, h⟩))).1 else 0) m) =
          (maskFinset eU m).map τ.1.symm.toEquiv.toEmbedding := by
      intro m hm
      refine ⟨by simp [pullbackMask_def], ?_⟩
      ext u
      simp only [maskFinset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        RelIso.coe_fn_toEquiv, Function.Embedding.coeFn_mk]
      have hu_lt : (eU.symm u).1 < k := (eU.symm u).2
      rw [pullbackMask_def, getD_eq_getElem _ (by simp [hu_lt]), List.getElem_map,
        ← getD_eq_getElem _ (by simp [hu_lt]) 0, hget _ hu_lt, Equiv.apply_symm_apply]
      constructor
      · intro h; exact ⟨τ.1 u, h, τ.1.symm_apply_apply u⟩
      · rintro ⟨w, hw, rfl⟩
        rw [τ.1.apply_symm_apply]
        exact hw
    have hmap_cancel : ∀ A : Finset U,
        (A.map τ.1.symm.toEquiv.toEmbedding).map τ.1.toEquiv.toEmbedding = A := by
      intro A
      ext u
      simp only [Finset.mem_map, RelIso.coe_fn_toEquiv, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
        rwa [τ.1.apply_symm_apply]
      · intro hu
        exact ⟨τ.1.symm u, ⟨u, hu, rfl⟩, τ.1.apply_symm_apply u⟩
    refine ⟨⟨hlen, ?_⟩, ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩⟩
    · intro x hx
      rw [List.mem_map] at hx
      rcases hx with ⟨i, hi, rfl⟩
      rw [List.mem_range] at hi
      simp [hi]
    · rw [List.nodup_iff_injective_get]
      intro i j hij
      have hi : i.1 < k := by simpa using i.2
      have hj : j.1 < k := by simpa using j.2
      simp only [List.get_eq_getElem, List.getElem_map, List.getElem_range] at hij
      rw [dite_eq_left hi, dite_eq_left hj] at hij
      have hfin : eU.symm (τ.1 (eU ⟨i.1, hi⟩)) = eU.symm (τ.1 (eU ⟨j.1, hj⟩)) := Fin.ext hij
      have hfin' : (⟨i.1, hi⟩ : Fin k) = ⟨j.1, hj⟩ :=
        eU.injective (τ.1.injective (eU.symm.injective hfin))
      exact Fin.ext (Fin.mk.inj hfin')
    · intro i hi j hj
      rw [hget i hi, hget j hj]
      have h1 := canonicalSplitEquiv_val B H (eU.symm (τ.1 (eU ⟨i, hi⟩)))
      have h2 := canonicalSplitEquiv_val B H (eU.symm (τ.1 (eU ⟨j, hj⟩)))
      have h3 := canonicalSplitEquiv_val B H ⟨i, hi⟩
      have h4 := canonicalSplitEquiv_val B H ⟨j, hj⟩
      rw [Equiv.apply_symm_apply] at h1 h2
      apply Bool.eq_iff_iff.mpr
      rw [Graph.adjBool_eq_true_iff, Graph.adjBool_eq_true_iff, ← h1, ← h2, ← h3, ← h4]
      exact τ.1.map_rel_iff
    · intro m hm
      rw [isoCountList_eq B H (hpull_eq m hm).1, isoCountList_eq B H hm, (hpull_eq m hm).2]
      have h := τ.2.1 ((maskFinset eU m).map τ.1.symm.toEquiv.toEmbedding)
      rw [hmap_cancel] at h
      exact h.symm
    · intro m₁ hm₁ m₂ hm₂
      right
      rw [matchCountList_eq B H (hpull_eq m₁ hm₁).1 (hpull_eq m₂ hm₂).1,
        matchCountList_eq B H hm₁ hm₂, (hpull_eq m₁ hm₁).2, (hpull_eq m₂ hm₂).2]
      have h := τ.2.2 s((maskFinset eU m₁).map τ.1.symm.toEquiv.toEmbedding,
        (maskFinset eU m₂).map τ.1.symm.toEquiv.toEmbedding)
      rw [Sym2.map_mk, hmap_cancel, hmap_cancel] at h
      exact h.symm

/-- List representation of a core embedding `f`, recording the image of each vertex in
`canonicalSplitList B H`. -/
noncomputable def listOfCoreEmb (B : ℕ) (H G : Graph)
    (f : CoreEmb H.induced (canonicalSplit B H.induced) G.induced) : List ℕ :=
  let k := (canonicalSplitList B H).length
  (List.range k).map fun i =>
    if h : i < k then (f.1 (canonicalSplitEquiv B H ⟨i, h⟩)).1 else 0

theorem listOfCoreEmb_length (B : ℕ) (H G : Graph)
    (f : CoreEmb H.induced (canonicalSplit B H.induced) G.induced) :
    (listOfCoreEmb B H G f).length = (canonicalSplitList B H).length := by
  simp [listOfCoreEmb]

theorem listOfCoreEmb_getD (B : ℕ) (H G : Graph)
    (f : CoreEmb H.induced (canonicalSplit B H.induced) G.induced)
    (i : Fin (canonicalSplitList B H).length) :
    (listOfCoreEmb B H G f).getD i.1 0 = (f.1 (canonicalSplitEquiv B H i)).1 := by
  unfold listOfCoreEmb
  rw [getD_eq_getElem _ (by simp [i.2]), List.getElem_map, List.getElem_range]
  simp [i.2]

theorem listOfCoreEmb_injective (B : ℕ) (H G : Graph) :
    Function.Injective (listOfCoreEmb B H G) := by
  intro f₁ f₂ hEq
  apply Subtype.ext; ext u
  let i := (canonicalSplitEquiv B H).symm u
  have h1 := listOfCoreEmb_getD B H G f₁ i
  have h2 := listOfCoreEmb_getD B H G f₂ i
  rw [hEq] at h1
  simpa [i] using h1.symm.trans h2

theorem listOfCoreEmb_act (B : ℕ) (H G : Graph)
    (f : CoreEmb H.induced (canonicalSplit B H.induced) G.induced)
    (τ : AutCore H.induced (canonicalSplit B H.induced)) :
    listOfCoreEmb B H G (coreEmbAct f τ) =
      ((List.range (canonicalSplitList B H).length).map fun i =>
        if h : i < (canonicalSplitList B H).length then
          ((canonicalSplitEquiv B H).symm (τ.1 (canonicalSplitEquiv B H ⟨i, h⟩))).1
        else 0).map fun j => (listOfCoreEmb B H G f).getD j 0 := by
  set k := (canonicalSplitList B H).length
  set eU := canonicalSplitEquiv B H
  refine List.ext_getElem (by simp [listOfCoreEmb]) fun i hi₁ hi₂ => ?_
  have hi : i < k := by simpa [listOfCoreEmb] using hi₁
  simp only [listOfCoreEmb, List.getElem_map, List.getElem_range]
  rw [dite_eq_left hi, dite_eq_left hi]
  let idx := eU.symm (τ.1 (eU ⟨i, hi⟩))
  change (f.1 (τ.1 (eU ⟨i, hi⟩))).1 = (listOfCoreEmb B H G f).getD idx.1 0
  rw [listOfCoreEmb_getD B H G f idx]
  dsimp only [idx]
  rw [Equiv.apply_symm_apply]

theorem mem_coreEmbReps_iff (B : ℕ) (H G : Graph)
    (hk : (canonicalSplitList B H).length ≤ splitBound B) (f : List ℕ) :
    f ∈ coreEmbReps B H G (canonicalSplitList B H) ↔
      ∃ fEmb : CoreEmb H.induced (canonicalSplit B H.induced) G.induced,
        f = listOfCoreEmb B H G fEmb ∧
        ∀ τ : AutCore H.induced (canonicalSplit B H.induced),
          listNatLexLe (listOfCoreEmb B H G fEmb)
            (listOfCoreEmb B H G (coreEmbAct fEmb τ)) = true := by
  simp only [coreEmbReps_def]
  simp only [List.mem_filter, mem_boundedTuples hk, Graph.mem_distinctVertices, Bool.and_eq_true,
    isNodupNat_eq_true_iff, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    Bool.eq_false_iff, mem_autCorePerms_iff B H hk]
  let uList := canonicalSplitList B H
  let k := uList.length
  let U := canonicalSplit B H.induced
  let eU := canonicalSplitEquiv B H
  constructor
  · rintro ⟨⟨hlen, hmem⟩, ⟨hnod, hadj⟩, hmin⟩
    have hlen' : f.length = k := hlen
    have hv_mem : ∀ i : Fin k, f.getD i.1 0 ∈ G.vertices := fun i => by
      have hi : i.1 < f.length := by rw [hlen']; exact i.2
      have hm : f.getD i.1 0 ∈ f := by
        rw [getD_eq_getElem f hi]; exact List.getElem_mem hi
      exact hmem _ hm
    let toV : U → {w // w ∈ G.vertices} := fun u => ⟨f.getD (eU.symm u).1 0, hv_mem (eU.symm u)⟩
    have htoV_inj : Function.Injective toV := by
      intro a b hab
      have ha : (eU.symm a).1 < f.length := by rw [hlen']; exact (eU.symm a).2
      have hb : (eU.symm b).1 < f.length := by rw [hlen']; exact (eU.symm b).2
      have hval : f[(eU.symm a).1]'ha = f[(eU.symm b).1]'hb := by
        have h := congrArg Subtype.val hab
        dsimp only [toV] at h
        rwa [getD_eq_getElem f ha, getD_eq_getElem f hb] at h
      have hfin := List.nodup_iff_injective_get.mp hnod hval
      have hval_eq : (eU.symm a).1 = (eU.symm b).1 := Fin.mk.inj hfin
      exact eU.symm.injective (Fin.ext hval_eq)
    have htoV_adj : ∀ a b : U, (H.induced.induce (U : Set _)).Adj a b →
        G.induced.Adj (toV a) (toV b) := by
      intro a b hab
      let i := eU.symm a
      let j := eU.symm b
      have ha_val : (a.1 : ℕ) = uList.getD i.1 0 := by
        have h := canonicalSplitEquiv_val B H i
        rwa [Equiv.apply_symm_apply] at h
      have hb_val : (b.1 : ℕ) = uList.getD j.1 0 := by
        have h := canonicalSplitEquiv_val B H j
        rwa [Equiv.apply_symm_apply] at h
      have hadj_bool : H.adjBool (uList.getD i.1 0) (uList.getD j.1 0) = true := by
        rw [← ha_val, ← hb_val, Graph.adjBool_eq_true_iff]
        exact hab
      rcases hadj i.1 i.2 j.1 j.2 with hnot | hg
      · exact absurd hadj_bool hnot
      · exact (Graph.adjBool_eq_true_iff G _ _).mp hg
    let fEmb : CoreEmb H.induced U G.induced :=
      ⟨⟨toV, fun {a b} hab => htoV_adj a b hab⟩, htoV_inj⟩
    have hf_eq : f = listOfCoreEmb B H G fEmb := by
      refine List.ext_getElem (by simp [listOfCoreEmb, hlen]) fun i hi₁ hi₂ => ?_
      have hi : i < k := by rw [← hlen']; exact hi₁
      simp only [listOfCoreEmb, List.getElem_map, List.getElem_range]
      rw [dite_eq_left hi]
      change f[i]'hi₁ = f.getD (eU.symm (eU ⟨i, hi⟩)).1 0
      rw [Equiv.symm_apply_apply]
      exact (getD_eq_getElem f hi₁ 0).symm
    refine ⟨fEmb, hf_eq, fun τ => ?_⟩
    rw [listOfCoreEmb_act, ← hf_eq]
    exact hmin _ ⟨τ, rfl⟩
  · rintro ⟨fEmb, rfl, hmin⟩
    refine ⟨⟨listOfCoreEmb_length B H G fEmb, ?_⟩, ⟨?_, ?_⟩, ?_⟩
    · intro x hx
      rw [listOfCoreEmb, List.mem_map] at hx
      rcases hx with ⟨i, hi, rfl⟩
      rw [List.mem_range] at hi
      simp only [hi, ↓reduceDIte]
      exact (fEmb.1 (eU ⟨i, hi⟩)).2
    · rw [List.nodup_iff_injective_get]
      intro i j hij
      have hi : i.1 < k := by simpa [listOfCoreEmb] using i.2
      have hj : j.1 < k := by simpa [listOfCoreEmb] using j.2
      have h1 : (listOfCoreEmb B H G fEmb).getD i.1 0 = (fEmb.1 (eU ⟨i.1, hi⟩)).1 :=
        listOfCoreEmb_getD B H G fEmb ⟨i.1, hi⟩
      have h2 : (listOfCoreEmb B H G fEmb).getD j.1 0 = (fEmb.1 (eU ⟨j.1, hj⟩)).1 :=
        listOfCoreEmb_getD B H G fEmb ⟨j.1, hj⟩
      rw [getD_eq_getElem _ i.2] at h1
      rw [getD_eq_getElem _ j.2] at h2
      have hEq : (fEmb.1 (eU ⟨i.1, hi⟩)).1 = (fEmb.1 (eU ⟨j.1, hj⟩)).1 := by
        rw [← h1, ← h2]; exact hij
      have hfin : (⟨i.1, hi⟩ : Fin k) = ⟨j.1, hj⟩ :=
        eU.injective (fEmb.2 (Subtype.ext hEq))
      exact Fin.ext (Fin.mk.inj hfin)
    · intro i hi j hj
      by_cases hadj : H.adjBool (uList.getD i 0) (uList.getD j 0) = true
      · right
        rw [listOfCoreEmb_getD B H G fEmb ⟨i, hi⟩, listOfCoreEmb_getD B H G fEmb ⟨j, hj⟩,
          Graph.adjBool_eq_true_iff]
        have h1 := canonicalSplitEquiv_val B H ⟨i, hi⟩
        have h2 := canonicalSplitEquiv_val B H ⟨j, hj⟩
        rw [← h1, ← h2, Graph.adjBool_eq_true_iff] at hadj
        exact fEmb.1.map_rel' hadj
      · left; exact hadj
    · rintro p ⟨τ, rfl⟩
      rw [← listOfCoreEmb_act B H G fEmb τ]
      exact hmin τ

theorem coreEmbReps_nodup (B : ℕ) (H G : Graph)
    (hk : (canonicalSplitList B H).length ≤ splitBound B) :
    (coreEmbReps B H G (canonicalSplitList B H)).Nodup :=
  (nodup_boundedTuples hk G.nodup_distinctVertices).filter _

end CoreListSemantics

end Papers.arxiv_2301_01696
