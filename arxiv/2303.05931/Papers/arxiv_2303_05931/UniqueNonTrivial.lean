module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Adlifard, Sh. Niknejad, R. Nikandish,
   "Metric dimension in a prime ideal sum graph of a commutative ring", arXiv:2303.05931v1,
   https://arxiv.org/abs/2303.05931v1, DOI: https://doi.org/10.1142/s0219498825501300. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_05931.Defs
import Mathlib.Data.Fin.VecNotation

/-!
# Metric Dimension for Products of Rings with a Unique Non-Trivial Ideal

This module determines the exact metric dimension of `primeIdealSumGraph R` when `R` is
isomorphic to a finite direct product `∏ i : Fin n, F i` of commutative unital rings each
having a unique non-trivial ideal.

## Main results

- `edist_le_two_pi_uniqueNonTrivial`: diameter at most `2` for `2 ≤ n`.
- `lemma_3_1_metricDim_le_two_mul`: upper bound `metricDim ≤ 2 * n`.
- `example_3_1_part1`, `example_3_1_part2`: exact values `3` for `n = 2` and `5` for `n = 3`.
- `theorem_3_1_part1`, `theorem_3_1_part2`, `theorem_3_1_part3`: exact metric dimension
  for all `1 ≤ n` (`0` for `n = 1`, `2 * n - 1` for `n ∈ {2, 3}`, and `2 * n` for `4 ≤ n`).

All proofs use only standard Lean axioms.
-/

namespace Papers.arxiv_2303_05931

public section

open SimpleGraph

/-! ### Three-valued combinatorial model and graph isomorphism -/

private lemma fin3_cases (a : Fin 3) : a = 0 ∨ a = 1 ∨ a = 2 := by
  fin_cases a <;> simp

private lemma fin3_le_two (a : Fin 3) : a ≤ 2 := by
  fin_cases a <;> decide

private lemma fin3_max_two_left (a : Fin 3) : max 2 a = 2 :=
  max_eq_left (fin3_le_two a)

private lemma fin3_max_two_right (a : Fin 3) : max a 2 = 2 :=
  max_eq_right (fin3_le_two a)

private lemma fin3_le_one_of_ne_two {a : Fin 3} (h : a ≠ 2) : a ≤ 1 := by
  rcases fin3_cases a with rfl | rfl | rfl
  · decide
  · decide
  · exact (h rfl).elim

private lemma fin3_eq_of_iff {a b : Fin 3} (h1 : a = 1 ↔ b = 1) (h2 : a = 2 ↔ b = 2) :
    a = b := by
  rcases fin3_cases a with rfl | rfl | rfl <;>
  rcases fin3_cases b with rfl | rfl | rfl <;>
  simp_all

private abbrev TriVert (n : ℕ) : Type :=
  {x : Fin n → Fin 3 // x ≠ (fun _ ↦ 0) ∧ x ≠ (fun _ ↦ 2)}

private def triGraph (n : ℕ) : SimpleGraph (TriVert n) where
  Adj x y :=
    x ≠ y ∧ ∃ k : Fin n,
      max (x.1 k) (y.1 k) = 1 ∧ ∀ j : Fin n, j ≠ k → max (x.1 j) (y.1 j) = 2
  symm := ⟨fun _ _ h ↦ by
    obtain ⟨hne, k, hk, hrest⟩ := h
    exact ⟨hne.symm, k, by rw [max_comm]; exact hk,
      fun j hj ↦ by rw [max_comm]; exact hrest j hj⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private lemma iso_edist_eq {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ≃g H) (u v : V) :
    H.edist (f u) (f v) = G.edist u v := by
  refine le_antisymm ?_ ?_
  · refine le_sInf ?_
    rintro _ ⟨p, rfl⟩
    exact (H.edist_le (p.map f.toHom)).trans_eq (by simp)
  · refine le_sInf ?_
    rintro _ ⟨p, rfl⟩
    have hle := G.edist_le (p.map f.symm.toHom)
    simpa using hle

private lemma isMetricGenerator_of_adj_resolves {V : Type*} (G : SimpleGraph V) (W : Finset V)
    (hres : ∀ x ∉ W, ∀ y ∉ W, (∀ w ∈ W, G.Adj w x ↔ G.Adj w y) → x = y) :
    G.IsMetricGenerator (W : Set V) := by
  rw [G.isMetricGenerator_iff]
  intro x y hxy
  by_cases hx : x ∈ W
  · have h0 : G.edist x y = 0 := (hxy x hx).symm.trans (by simp)
    exact edist_eq_zero_iff.mp h0
  · by_cases hy : y ∈ W
    · have h0 : G.edist y x = 0 := (hxy y hy).trans (by simp)
      exact (edist_eq_zero_iff.mp h0).symm
    · refine hres x hx y hy fun w hw ↦ ?_
      rw [← edist_eq_one_iff_adj, ← edist_eq_one_iff_adj, hxy w hw]

private noncomputable def idealEquivFin3 {R : Type*} [CommRing R] [IsLocalRing R]
    (h : HasUniqueNonTrivialIdeal R) : Ideal R ≃o Fin 3 := by
  classical
  have := h.nontrivial
  have hm0 : IsLocalRing.maximalIdeal R ≠ ⊥ := h.maximalIdeal_ne_bot
  have hm2 : IsLocalRing.maximalIdeal R ≠ ⊤ := (IsLocalRing.maximalIdeal.isMaximal R).ne_top
  refine
    { toFun := fun I ↦ if I = ⊥ then 0 else if I = ⊤ then 2 else 1
      invFun := fun c ↦
        match c with
        | ⟨0, _⟩ => ⊥
        | ⟨1, _⟩ => IsLocalRing.maximalIdeal R
        | ⟨2, _⟩ => ⊤
      left_inv := fun I ↦ by
        rcases h.ideal_trichotomy I with rfl | rfl | rfl
        · simp
        · simp [hm0, hm2]
        · simp [top_ne_bot]
      right_inv := fun c ↦ by
        fin_cases c
        · simp
        · simp [hm0, hm2]
        · simp [top_ne_bot]
      map_rel_iff' := fun {I J} ↦ by
        rcases h.ideal_trichotomy I with rfl | rfl | rfl <;>
        rcases h.ideal_trichotomy J with rfl | rfl | rfl
        · simp
        · simp [hm0, hm2]
        · simp [top_ne_bot]
        · simp [hm0, hm2, le_bot_iff]
        · simp [hm0, hm2]
        · simp [hm0, hm2, top_ne_bot]
        · simp [top_ne_bot]
        · simp [hm0, hm2, top_ne_bot, top_le_iff]
        · simp [top_ne_bot] }

private lemma idealEquivFin3_bot {R : Type*} [CommRing R] [IsLocalRing R]
    (h : HasUniqueNonTrivialIdeal R) :
    idealEquivFin3 h ⊥ = 0 :=
  (idealEquivFin3 h).map_bot

private lemma idealEquivFin3_top {R : Type*} [CommRing R] [IsLocalRing R]
    (h : HasUniqueNonTrivialIdeal R) :
    idealEquivFin3 h ⊤ = 2 :=
  (idealEquivFin3 h).map_top

private lemma idealEquivFin3_eq_one_iff_isPrime {R : Type*} [CommRing R] [IsLocalRing R]
    (h : HasUniqueNonTrivialIdeal R) (I : Ideal R) :
    idealEquivFin3 h I = 1 ↔ I.IsPrime := by
  rw [h.isPrime_iff_eq_maximalIdeal]
  constructor
  · intro h1
    rcases h.ideal_trichotomy I with rfl | rfl | rfl
    · rw [idealEquivFin3_bot] at h1; exact (by decide : (0 : Fin 3) ≠ 1) h1 |>.elim
    · rfl
    · rw [idealEquivFin3_top] at h1; exact (by decide : (2 : Fin 3) ≠ 1) h1 |>.elim
  · rintro rfl
    have hm0 : IsLocalRing.maximalIdeal R ≠ ⊥ := h.maximalIdeal_ne_bot
    have hm2 : IsLocalRing.maximalIdeal R ≠ ⊤ := (IsLocalRing.maximalIdeal.isMaximal R).ne_top
    have h0 : idealEquivFin3 h (IsLocalRing.maximalIdeal R) ≠ 0 := fun heq ↦
      hm0 ((idealEquivFin3 h).injective (heq.trans (idealEquivFin3_bot h).symm))
    have h2 : idealEquivFin3 h (IsLocalRing.maximalIdeal R) ≠ 2 := fun heq ↦
      hm2 ((idealEquivFin3 h).injective (heq.trans (idealEquivFin3_top h).symm))
    rcases fin3_cases (idealEquivFin3 h (IsLocalRing.maximalIdeal R)) with h' | h' | h'
    · exact (h0 h').elim
    · exact h'
    · exact (h2 h').elim

private noncomputable def triGraphIso {n : ℕ} (F : Fin n → Type*) [∀ i, CommRing (F i)]
    (hu : ∀ i, HasUniqueNonTrivialIdeal (F i)) :
    primeIdealSumGraph (∀ i : Fin n, F i) ≃g triGraph n := by
  have : ∀ i, IsLocalRing (F i) := fun i ↦ (hu i).isLocalRing
  let eIdeal : Ideal (∀ i, F i) ≃o (Fin n → Fin 3) :=
    (piIdealEquiv F).trans
      { toFun := fun f i ↦ idealEquivFin3 (hu i) (f i)
        invFun := fun g i ↦ (idealEquivFin3 (hu i)).symm (g i)
        left_inv := fun f ↦ funext fun i ↦ (idealEquivFin3 (hu i)).symm_apply_apply (f i)
        right_inv := fun g ↦ funext fun i ↦ (idealEquivFin3 (hu i)).apply_symm_apply (g i)
        map_rel_iff' := fun {f g} ↦ by
          change (∀ i, idealEquivFin3 (hu i) (f i) ≤ idealEquivFin3 (hu i) (g i)) ↔ ∀ i, f i ≤ g i
          simp }
  have hbot : eIdeal ⊥ = (fun _ ↦ 0) := by
    funext i
    change idealEquivFin3 (hu i) (piIdealEquiv F ⊥ i) = 0
    rw [map_bot]
    exact idealEquivFin3_bot (hu i)
  have htop : eIdeal ⊤ = (fun _ ↦ 2) := by
    funext i
    change idealEquivFin3 (hu i) (piIdealEquiv F ⊤ i) = 2
    rw [map_top (piIdealEquiv F)]
    exact idealEquivFin3_top (hu i)
  refine
    { toFun := fun I ↦
        ⟨eIdeal I.1,
          fun h ↦ I.2.1 (eIdeal.injective (h.trans hbot.symm)),
          fun h ↦ I.2.2 (eIdeal.injective (h.trans htop.symm))⟩
      invFun := fun x ↦
        ⟨eIdeal.symm x.1,
          fun h ↦ x.2.1 (eIdeal.symm.injective
            (h.trans (eIdeal.symm_apply_eq.mpr hbot.symm).symm)),
          fun h ↦ x.2.2 (eIdeal.symm.injective
            (h.trans (eIdeal.symm_apply_eq.mpr htop.symm).symm))⟩
      left_inv := fun I ↦ Subtype.ext (eIdeal.symm_apply_apply I.1)
      right_inv := fun x ↦ Subtype.ext (eIdeal.apply_symm_apply x.1)
      map_rel_iff' := fun {I J} ↦ by
        dsimp only [triGraph, Equiv.coe_fn_mk]
        rw [pi_primeIdealSumGraph_adj_iff]
        have hne : ((⟨eIdeal I.1, fun h ↦ I.2.1 (eIdeal.injective (h.trans hbot.symm)),
            fun h ↦ I.2.2 (eIdeal.injective (h.trans htop.symm))⟩ : TriVert n) ≠
            ⟨eIdeal J.1, fun h ↦ J.2.1 (eIdeal.injective (h.trans hbot.symm)),
            fun h ↦ J.2.2 (eIdeal.injective (h.trans htop.symm))⟩) ↔ I ≠ J := by
          simp only [ne_eq, eIdeal.injective.eq_iff, Subtype.ext_iff]
        rw [hne]
        refine and_congr_right fun _ ↦ exists_congr fun k ↦ ?_
        have hsup : ∀ j : Fin n,
            max (eIdeal I.1 j) (eIdeal J.1 j) =
              idealEquivFin3 (hu j) (piIdealEquiv F I.1 j ⊔ piIdealEquiv F J.1 j) := fun j ↦ by
          change (idealEquivFin3 (hu j) (piIdealEquiv F I.1 j) ⊔
            idealEquivFin3 (hu j) (piIdealEquiv F J.1 j)) = _
          exact (map_sup (idealEquivFin3 (hu j)) _ _).symm
        rw [hsup k, idealEquivFin3_eq_one_iff_isPrime (hu k)]
        refine and_congr_right fun _ ↦ forall_congr' fun j ↦ imp_congr_right fun _ ↦ ?_
        rw [hsup j, ← idealEquivFin3_top (hu j)]
        exact (idealEquivFin3 (hu j)).injective.eq_iff }

/-! ### Diameter bound -/

private lemma triGraph_edist_le_two {n : ℕ} (u v : TriVert n) :
    (triGraph n).edist u v ≤ 2 := by
  by_cases huv : u = v
  · subst huv; simp
  by_cases hadj : (triGraph n).Adj u v
  · exact ((edist_eq_one_iff_adj _).mpr hadj).le.trans (by norm_num)
  by_cases hcommon : ∃ k : Fin n, u.1 k ≠ 2 ∧ v.1 k ≠ 2
  · obtain ⟨k, huk, hvk⟩ := hcommon
    let w : TriVert n :=
      ⟨fun i ↦ if i = k then 1 else 2,
        fun h0 ↦ by have := congrFun h0 k; simp at this,
        fun h2 ↦ by have := congrFun h2 k; simp at this⟩
    have huw : u ≠ w := by
      intro hEq
      apply hadj
      refine ⟨huv, k, ?_, fun j hj ↦ ?_⟩
      · have huk1 : u.1 k = 1 := by simpa [w] using congrFun (congrArg Subtype.val hEq) k
        rw [huk1, max_eq_left (fin3_le_one_of_ne_two hvk)]
      · have huj2 : u.1 j = 2 := by simpa [w, hj] using congrFun (congrArg Subtype.val hEq) j
        rw [huj2, fin3_max_two_left]
    have hvw : v ≠ w := by
      intro hEq
      apply hadj
      refine ⟨huv, k, ?_, fun j hj ↦ ?_⟩
      · have hvk1 : v.1 k = 1 := by simpa [w] using congrFun (congrArg Subtype.val hEq) k
        rw [hvk1, max_eq_right (fin3_le_one_of_ne_two huk)]
      · have hvj2 : v.1 j = 2 := by simpa [w, hj] using congrFun (congrArg Subtype.val hEq) j
        rw [hvj2, fin3_max_two_right]
    have hadj_uw : (triGraph n).Adj u w := by
      refine ⟨huw, k, ?_, fun j hj ↦ ?_⟩
      · simp only [w, ↓reduceIte, max_eq_right (fin3_le_one_of_ne_two huk)]
      · simp only [w, hj, ↓reduceIte, fin3_max_two_right]
    have hadj_wv : (triGraph n).Adj w v := by
      refine ⟨hvw.symm, k, ?_, fun j hj ↦ ?_⟩
      · simp only [w, ↓reduceIte, max_eq_left (fin3_le_one_of_ne_two hvk)]
      · simp only [w, hj, ↓reduceIte, fin3_max_two_left]
    exact edist_le_two_of_exists_adj (triGraph n) hadj_uw hadj_wv
  · push Not at hcommon
    have hex_u : ∃ k : Fin n, u.1 k ≠ 2 := by
      by_contra hall; push Not at hall; exact u.2.2 (funext hall)
    have hex_v : ∃ l : Fin n, v.1 l ≠ 2 := by
      by_contra hall; push Not at hall; exact v.2.2 (funext hall)
    obtain ⟨k, huk⟩ := hex_u
    obtain ⟨l, hvl⟩ := hex_v
    have hvk : v.1 k = 2 := hcommon k huk
    have hul : u.1 l = 2 := by
      by_contra h
      exact hvl (hcommon l h)
    let w : TriVert n :=
      ⟨fun i ↦ if i = k ∨ i = l then 1 else 2,
        fun h0 ↦ by have := congrFun h0 k; simp at this,
        fun h2 ↦ by have := congrFun h2 k; simp at this⟩
    have huw : u ≠ w := fun hEq ↦ by
      have := congrFun (congrArg Subtype.val hEq) l
      simp [w, hul] at this
    have hvw : v ≠ w := fun hEq ↦ by
      have := congrFun (congrArg Subtype.val hEq) k
      simp [w, hvk] at this
    have hadj_uw : (triGraph n).Adj u w := by
      refine ⟨huw, k, ?_, fun j hj ↦ ?_⟩
      · simp only [w, true_or, ↓reduceIte, max_eq_right (fin3_le_one_of_ne_two huk)]
      · by_cases hjl : j = l
        · subst hjl; simp only [w, or_true, ↓reduceIte, hul, fin3_max_two_left]
        · simp only [w, hj, hjl, or_self, ↓reduceIte, fin3_max_two_right]
    have hadj_wv : (triGraph n).Adj w v := by
      refine ⟨hvw.symm, l, ?_, fun j hj ↦ ?_⟩
      · simp only [w, or_true, ↓reduceIte, max_eq_left (fin3_le_one_of_ne_two hvl)]
      · by_cases hjk : j = k
        · subst hjk; simp only [w, true_or, ↓reduceIte, hvk, fin3_max_two_right]
        · simp only [w, hj, hjk, or_self, ↓reduceIte, fin3_max_two_left]
    exact edist_le_two_of_exists_adj (triGraph n) hadj_uw hadj_wv

/-- The prime ideal sum graph of a finite direct product of rings each having a unique
non-trivial ideal has diameter at most `2`. -/
theorem edist_le_two_pi_uniqueNonTrivial {n : ℕ}
    (F : Fin n → Type*) [∀ i, CommRing (F i)]
    (hu : ∀ i, HasUniqueNonTrivialIdeal (F i))
    (u v : NonTrivialIdeal (∀ i : Fin n, F i)) :
    (primeIdealSumGraph (∀ i : Fin n, F i)).edist u v ≤ 2 := by
  let iso := triGraphIso F hu
  rw [← iso_edist_eq iso u v]
  exact triGraph_edist_le_two (iso u) (iso v)

/-! ### Canonical resolving sets `A` and `B` and upper bound -/

private def aVert {n : ℕ} (hn : 2 ≤ n) (i : Fin n) : TriVert n :=
  ⟨fun j ↦ if j = i then 0 else 2,
    fun h0 ↦ by
      have hex : ∃ j : Fin n, j ≠ i := by
        by_cases hi : i.1 = 0
        · exact ⟨⟨1, by omega⟩, fun h ↦ by simp [Fin.ext_iff, hi] at h⟩
        · exact ⟨⟨0, by omega⟩, fun h ↦ by simp [Fin.ext_iff] at h; omega⟩
      obtain ⟨j, hj⟩ := hex
      have := congrFun h0 j
      simp [hj] at this,
    fun h2 ↦ by
      have := congrFun h2 i
      simp at this⟩

private def bVert {n : ℕ} (i : Fin n) : TriVert n :=
  ⟨fun j ↦ if j = i then 1 else 2,
    fun h0 ↦ by have := congrFun h0 i; simp at this,
    fun h2 ↦ by have := congrFun h2 i; simp at this⟩

private lemma aVert_injective {n : ℕ} (hn : 2 ≤ n) : Function.Injective (aVert hn) := by
  intro i j hij
  have := congrFun (congrArg Subtype.val hij) i
  simp only [aVert, ↓reduceIte] at this
  by_contra hne
  simp [hne] at this

private lemma triGraph_adj_aVert_iff {n : ℕ} (hn : 2 ≤ n) (i : Fin n) (x : TriVert n) :
    (triGraph n).Adj (aVert hn i) x ↔ x.1 i = 1 := by
  constructor
  · rintro ⟨_, k, hk, _⟩
    by_cases hki : k = i
    · subst hki
      simpa [aVert] using hk
    · exfalso
      simp only [aVert, hki, ↓reduceIte, fin3_max_two_left] at hk
      exact (by decide : (2 : Fin 3) ≠ 1) hk
  · intro hxi
    have hne : aVert hn i ≠ x := fun hEq ↦ by
      have := congrFun (congrArg Subtype.val hEq) i
      simp [aVert, hxi] at this
    refine ⟨hne, i, ?_, fun j hj ↦ ?_⟩
    · simp [aVert, hxi]
    · simp only [aVert, hj, ↓reduceIte, fin3_max_two_left]

private lemma triGraph_adj_bVert_iff {n : ℕ} (i : Fin n) (x : TriVert n) :
    (triGraph n).Adj (bVert i) x ↔ x ≠ bVert i ∧ x.1 i ≠ 2 := by
  constructor
  · rintro ⟨hne, k, hk, _⟩
    refine ⟨hne.symm, ?_⟩
    by_cases hki : k = i
    · subst hki
      intro h2
      simp only [bVert, ↓reduceIte, h2, fin3_max_two_right] at hk
      exact (by decide : (2 : Fin 3) ≠ 1) hk
    · exfalso
      simp only [bVert, hki, ↓reduceIte, fin3_max_two_left] at hk
      exact (by decide : (2 : Fin 3) ≠ 1) hk
  · rintro ⟨hne, hxi⟩
    refine ⟨hne.symm, i, ?_, fun j hj ↦ ?_⟩
    · simp only [bVert, ↓reduceIte, max_eq_left (fin3_le_one_of_ne_two hxi)]
    · simp only [bVert, hj, ↓reduceIte, fin3_max_two_left]

private lemma triGraph_metricDim_eq_zero_of_lt_two {n : ℕ} (hn : n < 2) :
    (triGraph n).metricDim = 0 := by
  have hsub : Subsingleton (TriVert n) := by
    constructor
    intro x y
    apply Subtype.ext
    funext i
    match n, hn with
    | 0, _ => exact Fin.elim0 i
    | 1, _ =>
      have hi : i = 0 := Subsingleton.elim i 0
      subst hi
      have hx1 : x.1 0 = 1 := by
        have hx0 : x.1 0 ≠ 0 := fun h0 ↦ x.2.1 (funext fun j ↦ by
          rw [Subsingleton.elim j 0]; exact h0)
        have hx2 : x.1 0 ≠ 2 := fun h2 ↦ x.2.2 (funext fun j ↦ by
          rw [Subsingleton.elim j 0]; exact h2)
        rcases fin3_cases (x.1 0) with h | h | h
        · exact (hx0 h).elim
        · exact h
        · exact (hx2 h).elim
      have hy1 : y.1 0 = 1 := by
        have hy0 : y.1 0 ≠ 0 := fun h0 ↦ y.2.1 (funext fun j ↦ by
          rw [Subsingleton.elim j 0]; exact h0)
        have hy2 : y.1 0 ≠ 2 := fun h2 ↦ y.2.2 (funext fun j ↦ by
          rw [Subsingleton.elim j 0]; exact h2)
        rcases fin3_cases (y.1 0) with h | h | h
        · exact (hy0 h).elim
        · exact h
        · exact (hy2 h).elim
      rw [hx1, hy1]
    | n + 2, hn => omega
  have hgen : (triGraph n).IsMetricGenerator ((∅ : Finset (TriVert n)) : Set (TriVert n)) := by
    rw [(triGraph n).isMetricGenerator_iff]
    intro x y _
    exact Subsingleton.elim x y
  have hle0 : (triGraph n).metricDim ≤ 0 := by
    simpa using (triGraph n).metricDim_le_of_isMetricGenerator hgen
  omega

private lemma triGraph_metricDim_le_two_mul (n : ℕ) :
    (triGraph n).metricDim ≤ 2 * n := by
  by_cases hn : 2 ≤ n
  · let A : Finset (TriVert n) := Finset.univ.image (aVert hn)
    let B : Finset (TriVert n) := Finset.univ.image bVert
    let W : Finset (TriVert n) := A ∪ B
    have hWgen : (triGraph n).IsMetricGenerator (W : Set (TriVert n)) := by
      refine isMetricGenerator_of_adj_resolves (triGraph n) W fun x hx y hy hxy ↦ ?_
      apply Subtype.ext
      funext i
      have ha_mem : aVert hn i ∈ W :=
        Finset.mem_union_left B (Finset.mem_image_of_mem _ (Finset.mem_univ i))
      have hb_mem : bVert i ∈ W :=
        Finset.mem_union_right A (Finset.mem_image_of_mem _ (Finset.mem_univ i))
      have h1 : x.1 i = 1 ↔ y.1 i = 1 := by
        have := hxy (aVert hn i) ha_mem
        rwa [triGraph_adj_aVert_iff, triGraph_adj_aVert_iff] at this
      have h2 : x.1 i = 2 ↔ y.1 i = 2 := by
        have := hxy (bVert i) hb_mem
        have hxne : x ≠ bVert i := fun h ↦ hx (h ▸ hb_mem)
        have hyne : y ≠ bVert i := fun h ↦ hy (h ▸ hb_mem)
        have hne2 : x.1 i ≠ 2 ↔ y.1 i ≠ 2 := by
          simpa [triGraph_adj_bVert_iff, hxne, hyne] using this
        exact not_iff_not.mp hne2
      exact fin3_eq_of_iff h1 h2
    have hcard : W.card ≤ 2 * n := by
      calc W.card ≤ A.card + B.card := Finset.card_union_le A B
        _ ≤ n + n := by
            have hA : A.card ≤ n := by
              simpa [A] using Finset.card_image_le (s := (Finset.univ : Finset (Fin n)))
                (f := aVert hn)
            have hB : B.card ≤ n := by
              simpa [B] using Finset.card_image_le (s := (Finset.univ : Finset (Fin n)))
                (f := bVert)
            omega
        _ = 2 * n := by omega
    exact ((triGraph n).metricDim_le_of_isMetricGenerator hWgen).trans hcard
  · rw [triGraph_metricDim_eq_zero_of_lt_two (by omega)]
    exact Nat.zero_le _

/-- Upper bound on the metric dimension of the prime ideal sum graph of a finite direct product
of `n` rings each having a unique non-trivial ideal. -/
theorem lemma_3_1_metricDim_le_two_mul {R : Type*} [CommRing R] {n : ℕ}
    (F : Fin n → Type*) [∀ i, CommRing (F i)]
    (e : R ≃+* ∀ i : Fin n, F i)
    (hu : ∀ i, HasUniqueNonTrivialIdeal (F i)) :
    (primeIdealSumGraph R).metricDim ≤ 2 * n := by
  rw [metricDim_primeIdealSumGraph_congr e, (triGraphIso F hu).metricDim_eq]
  exact triGraph_metricDim_le_two_mul n

/-! ### Exact values for `n = 2` and `n = 3` -/

private lemma card_triVert {n : ℕ} (hn : 1 ≤ n) :
    Fintype.card (TriVert n) = 3 ^ n - 2 := by
  have hne : (fun _ : Fin n ↦ (0 : Fin 3)) ≠ (fun _ : Fin n ↦ (2 : Fin 3)) := by
    intro h
    have := congrFun h ⟨0, by omega⟩
    simp at this
  let bad : Finset (Fin n → Fin 3) := {fun _ ↦ 0, fun _ ↦ 2}
  have hbad : bad.card = 2 := by
    rw [Finset.card_insert_of_notMem, Finset.card_singleton]
    simp [hne]
  have hfilt : (Finset.univ.filter fun x : Fin n → Fin 3 ↦ x ≠ (fun _ ↦ 0) ∧ x ≠ (fun _ ↦ 2)) =
      Finset.univ \ bad := by
    ext x
    simp [bad]
  rw [Fintype.card_subtype, hfilt, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, hbad]

private lemma triGraph_metricDim_two : (triGraph 2).metricDim = 3 := by
  have hlower : 3 ≤ (triGraph 2).metricDim := by
    obtain ⟨S, hScard, hS⟩ := (triGraph 2).exists_finset_card_eq_metricDim
    have hpig := card_sdiff_le_pow_of_isMetricGenerator (G := triGraph 2) (S := S) (W₀ := S)
      (U := Finset.univ) hS (Finset.Subset.refl S) (by simp)
      (fun w _ x _ ↦ triGraph_edist_le_two w x)
    have hcardV : Fintype.card (TriVert 2) = 7 := by
      rw [card_triVert (by norm_num)]; norm_num
    have hsdiff : (Finset.univ \ S).card = 7 - S.card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hcardV]
    rw [hsdiff, hScard] at hpig
    by_contra hlt
    push Not at hlt
    have hle2 : (triGraph 2).metricDim ≤ 2 := by omega
    have hpow : 2 ^ (triGraph 2).metricDim ≤ 4 :=
      (Nat.pow_le_pow_right (by norm_num) hle2).trans (by norm_num)
    have h4 : 7 - (triGraph 2).metricDim ≤ 4 := hpig.trans hpow
    omega
  have hupper : (triGraph 2).metricDim ≤ 3 := by
    let w0 : TriVert 2 := aVert (by norm_num) 1
    let w1 : TriVert 2 := aVert (by norm_num) 0
    let w2 : TriVert 2 := bVert 1
    let W : Finset (TriVert 2) := {w0, w1, w2}
    have hgen : (triGraph 2).IsMetricGenerator (W : Set (TriVert 2)) := by
      refine isMetricGenerator_of_adj_resolves (triGraph 2) W fun x hx y hy hxy ↦ ?_
      have hw0 : w0 ∈ W := by simp [W]
      have hw1 : w1 ∈ W := by simp [W]
      have hw2 : w2 ∈ W := by simp [W]
      have h10 : x.1 0 = 1 ↔ y.1 0 = 1 := by
        simpa [w1, triGraph_adj_aVert_iff] using hxy w1 hw1
      have h11 : x.1 1 = 1 ↔ y.1 1 = 1 := by
        simpa [w0, triGraph_adj_aVert_iff] using hxy w0 hw0
      have h21 : x.1 1 = 2 ↔ y.1 1 = 2 := by
        have hxne : x ≠ w2 := fun h ↦ hx (h ▸ hw2)
        have hyne : y ≠ w2 := fun h ↦ hy (h ▸ hw2)
        have hne2 : x.1 1 ≠ 2 ↔ y.1 1 ≠ 2 := by
          simpa [w2, triGraph_adj_bVert_iff, hxne, hyne] using hxy w2 hw2
        exact not_iff_not.mp hne2
      have h1eq : x.1 1 = y.1 1 := fin3_eq_of_iff h11 h21
      have hnot : ∀ z : TriVert 2, z ∉ W →
          (z.1 1 = 0 → z.1 0 = 1) ∧ (z.1 1 = 2 → z.1 0 = 1) ∧ (z.1 1 = 1 → z.1 0 ≠ 2) := by
        intro z hz
        refine ⟨fun hz1 ↦ ?_, fun hz1 ↦ ?_, fun hz1 hz0 ↦ ?_⟩
        · rcases fin3_cases (z.1 0) with hz0 | hz0 | hz0
          · exfalso; exact z.2.1 (funext fun i ↦ by fin_cases i <;> assumption)
          · exact hz0
          · exfalso
            have heq : z = w0 := Subtype.ext (funext fun i ↦ by
              fin_cases i <;> simp [w0, aVert, hz0, hz1])
            exact hz (heq ▸ hw0)
        · rcases fin3_cases (z.1 0) with hz0 | hz0 | hz0
          · exfalso
            have heq : z = w1 := Subtype.ext (funext fun i ↦ by
              fin_cases i <;> simp [w1, aVert, hz0, hz1])
            exact hz (heq ▸ hw1)
          · exact hz0
          · exfalso; exact z.2.2 (funext fun i ↦ by fin_cases i <;> assumption)
        · have heq : z = w2 := Subtype.ext (funext fun i ↦ by
            fin_cases i <;> simp [w2, bVert, hz0, hz1])
          exact hz (heq ▸ hw2)
      have h0eq : x.1 0 = y.1 0 := by
        have hnx := hnot x hx
        have hny := hnot y hy
        rcases fin3_cases (x.1 1) with hx1 | hx1 | hx1
        · rw [hnx.1 hx1, hny.1 (h1eq.symm.trans hx1)]
        · have hx0 : x.1 0 ≠ 2 := hnx.2.2 hx1
          have hy0 : y.1 0 ≠ 2 := hny.2.2 (h1eq.symm.trans hx1)
          exact fin3_eq_of_iff h10 ⟨fun h ↦ (hx0 h).elim, fun h ↦ (hy0 h).elim⟩
        · rw [hnx.2.1 hx1, hny.2.1 (h1eq.symm.trans hx1)]
      apply Subtype.ext
      funext i
      fin_cases i
      · exact h0eq
      · exact h1eq
    have hcard : W.card ≤ 3 :=
      (Finset.card_insert_le _ _).trans
        (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (by simp)) 1)
    exact ((triGraph 2).metricDim_le_of_isMetricGenerator hgen).trans hcard
  omega

private def w3_3 : TriVert 3 :=
  ⟨![2, 1, 1],
    fun h0 ↦ by have := congrFun h0 0; simp at this,
    fun h2 ↦ by have := congrFun h2 1; simp at this⟩

private def w3_4 : TriVert 3 :=
  ⟨![1, 1, 2],
    fun h0 ↦ by have := congrFun h0 0; simp at this,
    fun h2 ↦ by have := congrFun h2 0; simp at this⟩

private lemma triGraph_adj_w3_3_iff (x : TriVert 3) :
    (triGraph 3).Adj w3_3 x ↔ ((x.1 1 = 2 ∧ x.1 2 ≠ 2) ∨ (x.1 1 ≠ 2 ∧ x.1 2 = 2)) := by
  constructor
  · rintro ⟨_, k, hk, hrest⟩
    fin_cases k
    · exfalso
      simp only [w3_3, Fin.zero_eta, Matrix.cons_val_zero, fin3_max_two_left] at hk
      exact (by decide : (2 : Fin 3) ≠ 1) hk
    · have h1 : x.1 1 ≠ 2 := fun h2 ↦ by
        simp only [w3_3, Fin.mk_one, Matrix.cons_val_one, h2, fin3_max_two_right] at hk
        exact (by decide : (2 : Fin 3) ≠ 1) hk
      have h2 : x.1 2 = 2 := by
        have hm := hrest 2 (by decide)
        simp only [w3_3, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at hm
        rcases fin3_cases (x.1 2) with h | h | h
        · rw [h] at hm; exact (by decide : max (1 : Fin 3) 0 ≠ 2) hm |>.elim
        · rw [h] at hm; exact (by decide : max (1 : Fin 3) 1 ≠ 2) hm |>.elim
        · exact h
      exact Or.inr ⟨h1, h2⟩
    · have h2 : x.1 2 ≠ 2 := fun h2 ↦ by
        simp only [w3_3, Fin.reduceFinMk, Matrix.cons_val_two, Matrix.tail_cons,
          Matrix.head_cons, h2, fin3_max_two_right] at hk
        exact (by decide : (2 : Fin 3) ≠ 1) hk
      have h1 : x.1 1 = 2 := by
        have hm := hrest 1 (by decide)
        simp only [w3_3, Matrix.cons_val_one] at hm
        rcases fin3_cases (x.1 1) with h | h | h
        · rw [h] at hm; exact (by decide : max (1 : Fin 3) 0 ≠ 2) hm |>.elim
        · rw [h] at hm; exact (by decide : max (1 : Fin 3) 1 ≠ 2) hm |>.elim
        · exact h
      exact Or.inl ⟨h1, h2⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · have hne : w3_3 ≠ x := fun hEq ↦ by
        have := congrFun (congrArg Subtype.val hEq) 1
        simp [w3_3, h1] at this
      refine ⟨hne, 2, ?_, fun j hj ↦ ?_⟩
      · simp only [w3_3, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
          max_eq_left (fin3_le_one_of_ne_two h2)]
      · fin_cases j
        · simp only [w3_3, Fin.zero_eta, Matrix.cons_val_zero, fin3_max_two_left]
        · simp only [w3_3, Fin.mk_one, Matrix.cons_val_one, h1, fin3_max_two_right]
        · exact (hj rfl).elim
    · have hne : w3_3 ≠ x := fun hEq ↦ by
        have := congrFun (congrArg Subtype.val hEq) 2
        simp [w3_3, h2] at this
      refine ⟨hne, 1, ?_, fun j hj ↦ ?_⟩
      · change max (1 : Fin 3) (x.1 1) = 1
        exact max_eq_left (fin3_le_one_of_ne_two h1)
      · fin_cases j
        · simp only [w3_3, Fin.zero_eta, Matrix.cons_val_zero, fin3_max_two_left]
        · exact (hj rfl).elim
        · simp only [w3_3, Fin.reduceFinMk, Matrix.cons_val_two, Matrix.tail_cons,
            Matrix.head_cons, h2, fin3_max_two_right]

private lemma triGraph_adj_w3_4_iff (x : TriVert 3) :
    (triGraph 3).Adj w3_4 x ↔ ((x.1 0 = 2 ∧ x.1 1 ≠ 2) ∨ (x.1 0 ≠ 2 ∧ x.1 1 = 2)) := by
  constructor
  · rintro ⟨_, k, hk, hrest⟩
    fin_cases k
    · have h0 : x.1 0 ≠ 2 := fun h2 ↦ by
        simp only [w3_4, Fin.zero_eta, Matrix.cons_val_zero, h2, fin3_max_two_right] at hk
        exact (by decide : (2 : Fin 3) ≠ 1) hk
      have h1 : x.1 1 = 2 := by
        have hm := hrest 1 (by decide)
        simp only [w3_4, Matrix.cons_val_one] at hm
        rcases fin3_cases (x.1 1) with h | h | h
        · rw [h] at hm; exact (by decide : max (1 : Fin 3) 0 ≠ 2) hm |>.elim
        · rw [h] at hm; exact (by decide : max (1 : Fin 3) 1 ≠ 2) hm |>.elim
        · exact h
      exact Or.inr ⟨h0, h1⟩
    · have h1 : x.1 1 ≠ 2 := fun h2 ↦ by
        simp only [w3_4, Fin.mk_one, Matrix.cons_val_one, h2, fin3_max_two_right] at hk
        exact (by decide : (2 : Fin 3) ≠ 1) hk
      have h0 : x.1 0 = 2 := by
        have hm := hrest 0 (by decide)
        simp only [w3_4, Matrix.cons_val_zero] at hm
        rcases fin3_cases (x.1 0) with h | h | h
        · rw [h] at hm; exact (by decide : max (1 : Fin 3) 0 ≠ 2) hm |>.elim
        · rw [h] at hm; exact (by decide : max (1 : Fin 3) 1 ≠ 2) hm |>.elim
        · exact h
      exact Or.inl ⟨h0, h1⟩
    · exfalso
      simp only [w3_4, Fin.reduceFinMk, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons, fin3_max_two_left] at hk
      exact (by decide : (2 : Fin 3) ≠ 1) hk
  · rintro (⟨h0, h1⟩ | ⟨h0, h1⟩)
    · have hne : w3_4 ≠ x := fun hEq ↦ by
        have := congrFun (congrArg Subtype.val hEq) 0
        simp [w3_4, h0] at this
      refine ⟨hne, 1, ?_, fun j hj ↦ ?_⟩
      · change max (1 : Fin 3) (x.1 1) = 1
        exact max_eq_left (fin3_le_one_of_ne_two h1)
      · fin_cases j
        · simp only [w3_4, Fin.zero_eta, Matrix.cons_val_zero, h0, fin3_max_two_right]
        · exact (hj rfl).elim
        · simp only [w3_4, Fin.reduceFinMk, Matrix.cons_val_two, Matrix.tail_cons,
            Matrix.head_cons, fin3_max_two_left]
    · have hne : w3_4 ≠ x := fun hEq ↦ by
        have := congrFun (congrArg Subtype.val hEq) 1
        simp [w3_4, h1] at this
      refine ⟨hne, 0, ?_, fun j hj ↦ ?_⟩
      · simp only [w3_4, Matrix.cons_val_zero, max_eq_left (fin3_le_one_of_ne_two h0)]
      · fin_cases j
        · exact (hj rfl).elim
        · simp only [w3_4, Fin.mk_one, Matrix.cons_val_one, h1, fin3_max_two_right]
        · simp only [w3_4, Fin.reduceFinMk, Matrix.cons_val_two, Matrix.tail_cons,
            Matrix.head_cons, fin3_max_two_left]

private lemma xor_iff_prop {p q r s : Prop}
    (h : ((p ∧ ¬q) ∨ (¬p ∧ q)) ↔ ((r ∧ ¬s) ∨ (¬r ∧ s))) :
    ((p ↔ r) → (q ↔ s)) ∧ ((q ↔ s) → (p ↔ r)) ∧
      ((p ↔ ¬r) → (q ↔ ¬s)) ∧ ((q ↔ ¬s) → (p ↔ ¬r)) := by
  tauto

private lemma triGraph_metricDim_three : (triGraph 3).metricDim = 5 := by
  have hlower : 5 ≤ (triGraph 3).metricDim := by
    obtain ⟨S, hScard, hS⟩ := (triGraph 3).exists_finset_card_eq_metricDim
    have hpig := card_sdiff_le_pow_of_isMetricGenerator (G := triGraph 3) (S := S) (W₀ := S)
      (U := Finset.univ) hS (Finset.Subset.refl S) (by simp)
      (fun w _ x _ ↦ triGraph_edist_le_two w x)
    have hcardV : Fintype.card (TriVert 3) = 25 := by
      rw [card_triVert (by norm_num)]; norm_num
    have hsdiff : (Finset.univ \ S).card = 25 - S.card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hcardV]
    rw [hsdiff, hScard] at hpig
    by_contra hlt
    push Not at hlt
    have hle4 : (triGraph 3).metricDim ≤ 4 := by omega
    have hpow : 2 ^ (triGraph 3).metricDim ≤ 16 :=
      (Nat.pow_le_pow_right (by norm_num) hle4).trans (by norm_num)
    have h16 : 25 - (triGraph 3).metricDim ≤ 16 := hpig.trans hpow
    omega
  have hupper : (triGraph 3).metricDim ≤ 5 := by
    let w0 : TriVert 3 := aVert (by norm_num) 0
    let w1 : TriVert 3 := aVert (by norm_num) 1
    let w2 : TriVert 3 := aVert (by norm_num) 2
    let W : Finset (TriVert 3) := {w0, w1, w2, w3_3, w3_4}
    have hgen : (triGraph 3).IsMetricGenerator (W : Set (TriVert 3)) := by
      refine isMetricGenerator_of_adj_resolves (triGraph 3) W fun x hx y hy hxy ↦ ?_
      have hw0 : w0 ∈ W := by simp [W]
      have hw1 : w1 ∈ W := by simp [W]
      have hw2 : w2 ∈ W := by simp [W]
      have hw3 : w3_3 ∈ W := by simp [W]
      have hw4 : w3_4 ∈ W := by simp [W]
      have h1 : ∀ i : Fin 3, x.1 i = 1 ↔ y.1 i = 1 := by
        intro i
        fin_cases i
        · simpa [w0, triGraph_adj_aVert_iff] using hxy w0 hw0
        · simpa [w1, triGraph_adj_aVert_iff] using hxy w1 hw1
        · simpa [w2, triGraph_adj_aVert_iff] using hxy w2 hw2
      have h3 : ((x.1 1 = 2 ∧ x.1 2 ≠ 2) ∨ (x.1 1 ≠ 2 ∧ x.1 2 = 2)) ↔
          ((y.1 1 = 2 ∧ y.1 2 ≠ 2) ∨ (y.1 1 ≠ 2 ∧ y.1 2 = 2)) := by
        simpa [triGraph_adj_w3_3_iff] using hxy w3_3 hw3
      have h4 : ((x.1 0 = 2 ∧ x.1 1 ≠ 2) ∨ (x.1 0 ≠ 2 ∧ x.1 1 = 2)) ↔
          ((y.1 0 = 2 ∧ y.1 1 ≠ 2) ∨ (y.1 0 ≠ 2 ∧ y.1 1 = 2)) := by
        simpa [triGraph_adj_w3_4_iff] using hxy w3_4 hw4
      by_cases hsame : x.1 1 = 2 ↔ y.1 1 = 2
      · have h20 : x.1 0 = 2 ↔ y.1 0 = 2 := (xor_iff_prop h4).2.1 hsame
        have h22 : x.1 2 = 2 ↔ y.1 2 = 2 := (xor_iff_prop h3).1 hsame
        apply Subtype.ext
        funext i
        fin_cases i
        · exact fin3_eq_of_iff (h1 0) h20
        · exact fin3_eq_of_iff (h1 1) hsame
        · exact fin3_eq_of_iff (h1 2) h22
      · exfalso
        have hd1 : x.1 1 = 2 ↔ y.1 1 ≠ 2 := by
          by_cases hx1 : x.1 1 = 2 <;> by_cases hy1 : y.1 1 = 2 <;> simp_all
        have hd0 : x.1 0 = 2 ↔ y.1 0 ≠ 2 := (xor_iff_prop h4).2.2.2 hd1
        have hd2 : x.1 2 = 2 ↔ y.1 2 ≠ 2 := (xor_iff_prop h3).2.2.1 hd1
        have hdiff : ∀ i : Fin 3, x.1 i = 2 ↔ y.1 i ≠ 2 := by
          intro i
          fin_cases i
          · exact hd0
          · exact hd1
          · exact hd2
        have hcomp : ∀ i : Fin 3, (x.1 i = 0 ∧ y.1 i = 2) ∨ (x.1 i = 2 ∧ y.1 i = 0) := by
          intro i
          have h1i := h1 i
          have hdi := hdiff i
          rcases fin3_cases (x.1 i) with hx' | hx' | hx' <;>
          rcases fin3_cases (y.1 i) with hy' | hy' | hy' <;>
          simp_all
        rcases hcomp 0 with ⟨hx0, hy0⟩ | ⟨hx0, hy0⟩ <;>
        rcases hcomp 1 with ⟨hx1, hy1⟩ | ⟨hx1, hy1⟩ <;>
        rcases hcomp 2 with ⟨hx2, hy2⟩ | ⟨hx2, hy2⟩
        · exact x.2.1 (funext fun i ↦ by fin_cases i <;> assumption)
        · exact hy (by
            have : y = w2 := Subtype.ext (funext fun i ↦ by
              fin_cases i <;> simp [w2, aVert, hy0, hy1, hy2])
            exact this ▸ hw2)
        · exact hy (by
            have : y = w1 := Subtype.ext (funext fun i ↦ by
              fin_cases i <;> simp [w1, aVert, hy0, hy1, hy2])
            exact this ▸ hw1)
        · exact hx (by
            have : x = w0 := Subtype.ext (funext fun i ↦ by
              fin_cases i <;> simp [w0, aVert, hx0, hx1, hx2])
            exact this ▸ hw0)
        · exact hy (by
            have : y = w0 := Subtype.ext (funext fun i ↦ by
              fin_cases i <;> simp [w0, aVert, hy0, hy1, hy2])
            exact this ▸ hw0)
        · exact hx (by
            have : x = w1 := Subtype.ext (funext fun i ↦ by
              fin_cases i <;> simp [w1, aVert, hx0, hx1, hx2])
            exact this ▸ hw1)
        · exact hx (by
            have : x = w2 := Subtype.ext (funext fun i ↦ by
              fin_cases i <;> simp [w2, aVert, hx0, hx1, hx2])
            exact this ▸ hw2)
        · exact x.2.2 (funext fun i ↦ by fin_cases i <;> assumption)
    have hcard : W.card ≤ 5 := by
      refine (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
      refine (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
      refine (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
      exact (Finset.card_insert_le _ _).trans (by simp)
    exact ((triGraph 3).metricDim_le_of_isMetricGenerator hgen).trans hcard
  omega

/-- Exact metric dimension `3` for the prime ideal sum graph of a product of two rings
each having a unique non-trivial ideal. -/
theorem example_3_1_part1 {R : Type*} [CommRing R]
    (F : Fin 2 → Type*) [∀ i, CommRing (F i)]
    (e : R ≃+* ∀ i : Fin 2, F i)
    (hu : ∀ i, HasUniqueNonTrivialIdeal (F i)) :
    (primeIdealSumGraph R).metricDim = 3 := by
  rw [metricDim_primeIdealSumGraph_congr e, (triGraphIso F hu).metricDim_eq]
  exact triGraph_metricDim_two

/-- Exact metric dimension `5` for the prime ideal sum graph of a product of three rings
each having a unique non-trivial ideal. -/
theorem example_3_1_part2 {R : Type*} [CommRing R]
    (F : Fin 3 → Type*) [∀ i, CommRing (F i)]
    (e : R ≃+* ∀ i : Fin 3, F i)
    (hu : ∀ i, HasUniqueNonTrivialIdeal (F i)) :
    (primeIdealSumGraph R).metricDim = 5 := by
  rw [metricDim_primeIdealSumGraph_congr e, (triGraphIso F hu).metricDim_eq]
  exact triGraph_metricDim_three

/-! ### Exact values for all `n ≥ 1` -/

private lemma two_pow_add_le_two_pow_add {a m : ℕ} (ham : a ≤ m) :
    2 ^ a + m ≤ 2 ^ m + a := by
  induction m with
  | zero =>
    have : a = 0 := by omega
    subst this; simp
  | succ k ih =>
    rcases eq_or_lt_of_le ham with rfl | hlt
    · rfl
    · have hk : a ≤ k := by omega
      have hih := ih hk
      have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      rw [pow_succ]
      omega

private lemma two_pow_add_le_two_pow_sum (c s : ℕ) :
    2 ^ c + s ≤ 2 ^ (c + s) := by
  induction s with
  | zero => simp
  | succ k ih =>
    have hpos : 1 ≤ 2 ^ (c + k) := Nat.one_le_two_pow
    rw [show c + (k + 1) = (c + k) + 1 by omega, pow_succ]
    omega

private lemma add_three_le_two_pow_pred {n : ℕ} (hn : 4 ≤ n) :
    n + 3 ≤ 2 ^ (n - 1) := by
  induction n with
  | zero => omega
  | succ k ih =>
    by_cases hk : 4 ≤ k
    · have hih := ih hk
      have hsub : k + 1 - 1 = (k - 1) + 1 := by omega
      rw [hsub, pow_succ]
      have hpos : 1 ≤ 2 ^ (k - 1) := Nat.one_le_two_pow
      omega
    · have : k = 3 := by omega
      subst this
      norm_num

private lemma card_jSet {n : ℕ} :
    (Finset.univ.filter fun x : TriVert n ↦ ∀ i, x.1 i ≠ 2).card = 2 ^ n - 1 := by
  let S : Finset (TriVert n) := Finset.univ.filter fun x : TriVert n ↦ ∀ i, x.1 i ≠ 2
  let D : Finset (Fin n → Bool) := Finset.univ.erase (fun _ ↦ false)
  let f : (Fin n → Bool) → (Fin n → Fin 3) := fun g i ↦ if g i then 1 else 0
  have hbij : S.card = D.card := by
    refine Finset.card_bij (fun (x : TriVert n) _ ↦ fun i ↦ decide (x.1 i = 1)) ?_ ?_ ?_
    · intro x hx
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      simp only [D, Finset.mem_erase, Finset.mem_univ, and_true]
      intro hfalse
      apply x.2.1
      funext i
      have hi1 : x.1 i ≠ 1 := by
        have := congrFun hfalse i
        simpa using this
      have hi2 : x.1 i ≠ 2 := hx i
      rcases fin3_cases (x.1 i) with h | h | h
      · exact h
      · exact (hi1 h).elim
      · exact (hi2 h).elim
    · intro x hx y hy hxy
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
      apply Subtype.ext
      funext i
      have h1 : x.1 i = 1 ↔ y.1 i = 1 := by
        have := congrFun hxy i
        simpa using this
      have hx2 := hx i
      have hy2 := hy i
      exact fin3_eq_of_iff h1 ⟨fun h ↦ (hx2 h).elim, fun h ↦ (hy2 h).elim⟩
    · intro g hg
      simp only [D, Finset.mem_erase, Finset.mem_univ, and_true] at hg
      have hf0 : f g ≠ (fun _ ↦ 0) := by
        intro h0
        apply hg
        funext i
        have := congrFun h0 i
        cases hgi : g i
        · rfl
        · simp [f, hgi] at this
      have hf2 : f g ≠ (fun _ ↦ 2) := by
        intro h2
        have hex : ∃ i : Fin n, g i = true := by
          by_contra hall
          push Not at hall
          exact hg (funext fun i ↦ by cases hgi : g i <;> simp_all)
        obtain ⟨i, hi⟩ := hex
        have := congrFun h2 i
        simp [f, hi] at this
      refine ⟨⟨f g, hf0, hf2⟩, ?_, ?_⟩
      · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        intro i
        cases hgi : g i <;> simp [f, hgi]
      · funext i
        cases hgi : g i <;> simp [f, hgi]
  rw [hbij, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

private lemma card_tSet {n : ℕ} (hn : 1 ≤ n) :
    (Finset.univ.filter fun x : TriVert n ↦ ∀ i, x.1 i = 0 ∨ x.1 i = 2).card = 2 ^ n - 2 := by
  let S : Finset (TriVert n) :=
    Finset.univ.filter fun x : TriVert n ↦ ∀ i, x.1 i = 0 ∨ x.1 i = 2
  let bad : Finset (Fin n → Bool) := {fun _ ↦ false, fun _ ↦ true}
  let D : Finset (Fin n → Bool) := Finset.univ \ bad
  let f : (Fin n → Bool) → (Fin n → Fin 3) := fun g i ↦ if g i then 2 else 0
  have hbij : S.card = D.card := by
    refine Finset.card_bij (fun (x : TriVert n) _ ↦ fun i ↦ decide (x.1 i = 2)) ?_ ?_ ?_
    · intro x hx
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      simp only [D, bad, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, not_or]
      constructor
      · intro hfalse
        apply x.2.1
        funext i
        have hi2 : x.1 i ≠ 2 := by
          have := congrFun hfalse i
          simpa using this
        rcases hx i with h0 | h2
        · exact h0
        · exact (hi2 h2).elim
      · intro htrue
        apply x.2.2
        funext i
        have := congrFun htrue i
        simpa using this
    · intro x hx y hy hxy
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
      apply Subtype.ext
      funext i
      have h2 : x.1 i = 2 ↔ y.1 i = 2 := by
        have := congrFun hxy i
        simpa using this
      rcases hx i with hx0 | hx2 <;> rcases hy i with hy0 | hy2 <;> simp_all
    · intro g hg
      simp only [D, bad, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, not_or] at hg
      have hf0 : f g ≠ (fun _ ↦ 0) := by
        intro h0
        apply hg.1
        funext i
        have := congrFun h0 i
        cases hgi : g i
        · rfl
        · simp [f, hgi] at this
      have hf2 : f g ≠ (fun _ ↦ 2) := by
        intro h2
        apply hg.2
        funext i
        have := congrFun h2 i
        cases hgi : g i
        · simp [f, hgi] at this
        · rfl
      refine ⟨⟨f g, hf0, hf2⟩, ?_, ?_⟩
      · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        intro i
        cases hgi : g i <;> simp [f, hgi]
      · funext i
        cases hgi : g i <;> simp [f, hgi]
  have hne : (fun _ : Fin n ↦ false) ≠ (fun _ : Fin n ↦ true) := by
    intro h
    have := congrFun h ⟨0, by omega⟩
    simp at this
  have hbad : bad.card = 2 := by
    rw [Finset.card_insert_of_notMem, Finset.card_singleton]
    simp [hne]
  rw [hbij, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, hbad]

private lemma two_mul_le_triGraph_metricDim {n : ℕ} (hn : 4 ≤ n) :
    2 * n ≤ (triGraph n).metricDim := by
  have hn2 : 2 ≤ n := by omega
  obtain ⟨S, hScard, hS⟩ := (triGraph n).exists_finset_card_eq_metricDim
  rw [← hScard]
  let A : Finset (TriVert n) := Finset.univ.image (aVert hn2)
  let Jset : Finset (TriVert n) := Finset.univ.filter fun x : TriVert n ↦ ∀ i, x.1 i ≠ 2
  let Tset : Finset (TriVert n) :=
    Finset.univ.filter fun x : TriVert n ↦ ∀ i, x.1 i = 0 ∨ x.1 i = 2
  have hAcard : A.card = n := by
    rw [Finset.card_image_of_injective _ (aVert_injective hn2), Finset.card_univ,
      Fintype.card_fin]
  have hJcard : Jset.card = 2 ^ n - 1 := card_jSet
  have hTcard : Tset.card = 2 ^ n - 2 := card_tSet (by omega)
  have hA_disj_J : Disjoint A Jset := by
    rw [Finset.disjoint_left]
    intro x hxA hxJ
    rcases Finset.mem_image.mp hxA with ⟨i, _, rfl⟩
    simp only [Jset, Finset.mem_filter, Finset.mem_univ, true_and] at hxJ
    have hex : ∃ j : Fin n, j ≠ i := by
      by_cases hi : i.1 = 0
      · exact ⟨⟨1, by omega⟩, fun h ↦ by simp [Fin.ext_iff, hi] at h⟩
      · exact ⟨⟨0, by omega⟩, fun h ↦ by simp [Fin.ext_iff] at h; omega⟩
    obtain ⟨j, hj⟩ := hex
    exact hxJ j (by simp [aVert, hj])
  have hA_sub_T : A ⊆ Tset := by
    intro x hxA
    rcases Finset.mem_image.mp hxA with ⟨i, _, rfl⟩
    simp only [Tset, Finset.mem_filter, Finset.mem_univ, true_and]
    intro j
    by_cases hji : j = i
    · left; simp [aVert, hji]
    · right; simp [aVert, hji]
  have hconstJ : ∀ w ∈ S \ (S ∩ A), ∀ x ∈ Jset \ S, ∀ y ∈ Jset \ S,
      (triGraph n).edist w x = (triGraph n).edist w y := by
    intro w hw x hx y hy
    have hwS : w ∈ S := (Finset.mem_sdiff.mp hw).1
    have hwA : w ∉ A := fun hA ↦ (Finset.mem_sdiff.mp hw).2 (Finset.mem_inter.mpr ⟨hwS, hA⟩)
    have hadj_iff : ∀ z ∈ Jset \ S, (triGraph n).Adj w z ↔ ∃ k : Fin n, w = bVert k := by
      intro z hz
      have hzJ : ∀ i, z.1 i ≠ 2 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hz).1).2
      have hwz : w ≠ z := fun h ↦ (Finset.mem_sdiff.mp hz).2 (h ▸ hwS)
      constructor
      · rintro ⟨_, k, hk, hrest⟩
        have hwk_ne2 : w.1 k ≠ 2 := fun h2 ↦ by
          rw [h2, fin3_max_two_left] at hk
          exact (by decide : (2 : Fin 3) ≠ 1) hk
        have hwj2 : ∀ j : Fin n, j ≠ k → w.1 j = 2 := by
          intro j hj
          have hm := hrest j hj
          have hzj := hzJ j
          rcases fin3_cases (w.1 j) with hwj' | hwj' | hwj'
          · rcases fin3_cases (z.1 j) with hzj' | hzj' | hzj'
            · rw [hwj', hzj'] at hm; exact (by decide : max (0 : Fin 3) 0 ≠ 2) hm |>.elim
            · rw [hwj', hzj'] at hm; exact (by decide : max (0 : Fin 3) 1 ≠ 2) hm |>.elim
            · exact (hzj hzj').elim
          · rcases fin3_cases (z.1 j) with hzj' | hzj' | hzj'
            · rw [hwj', hzj'] at hm; exact (by decide : max (1 : Fin 3) 0 ≠ 2) hm |>.elim
            · rw [hwj', hzj'] at hm; exact (by decide : max (1 : Fin 3) 1 ≠ 2) hm |>.elim
            · exact (hzj hzj').elim
          · exact hwj'
        have hwk1 : w.1 k = 1 := by
          rcases fin3_cases (w.1 k) with hwk' | hwk' | hwk'
          · exfalso
            have heq : w = aVert hn2 k := Subtype.ext (funext fun j ↦ by
              by_cases hjk : j = k
              · subst hjk; simp [aVert, hwk']
              · simp [aVert, hjk, hwj2 j hjk])
            exact hwA (heq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ k))
          · exact hwk'
          · exact (hwk_ne2 hwk').elim
        exact ⟨k, Subtype.ext (funext fun j ↦ by
          by_cases hjk : j = k
          · subst hjk; simp [bVert, hwk1]
          · simp [bVert, hjk, hwj2 j hjk])⟩
      · rintro ⟨k, rfl⟩
        exact (triGraph_adj_bVert_iff k z).mpr ⟨hwz.symm, hzJ k⟩
    have hwx : w ≠ x := fun h ↦ (Finset.mem_sdiff.mp hx).2 (h ▸ hwS)
    have hwy : w ≠ y := fun h ↦ (Finset.mem_sdiff.mp hy).2 (h ▸ hwS)
    by_cases hb : ∃ k : Fin n, w = bVert k
    · rw [(edist_eq_one_iff_adj _).mpr ((hadj_iff x hx).mpr hb),
        (edist_eq_one_iff_adj _).mpr ((hadj_iff y hy).mpr hb)]
    · rw [edist_eq_two_of_not_adj _ hwx (fun h ↦ hb ((hadj_iff x hx).mp h))
            (triGraph_edist_le_two w x),
          edist_eq_two_of_not_adj _ hwy (fun h ↦ hb ((hadj_iff y hy).mp h))
            (triGraph_edist_le_two w y)]
  have hJpigeon : (Jset \ S).card ≤ 2 ^ (S ∩ A).card :=
    card_sdiff_le_pow_of_isMetricGenerator (G := triGraph n) (S := S) (W₀ := S ∩ A) (U := Jset)
      hS Finset.inter_subset_left hconstJ
      (fun w _ x _ ↦ triGraph_edist_le_two w x)
  have hS_split : S.card = (S ∩ A).card + (S \ A).card :=
    (Finset.card_inter_add_card_sdiff S A).symm
  have ha_le : (S ∩ A).card ≤ n :=
    (Finset.card_le_card Finset.inter_subset_right).trans_eq hAcard
  by_cases ha : (S ∩ A).card ≤ n - 1
  · have ht_le : (S ∩ Jset).card ≤ (S \ A).card := by
      refine Finset.card_le_card fun x hx ↦ ?_
      rw [Finset.mem_inter] at hx
      rw [Finset.mem_sdiff]
      exact ⟨hx.1, fun hxA ↦ Finset.disjoint_left.mp hA_disj_J hxA hx.2⟩
    have hJsdiff : (Jset \ S).card = 2 ^ n - 1 - (S ∩ Jset).card := by
      rw [Finset.card_sdiff, Finset.inter_comm, hJcard]
    rw [hJsdiff] at hJpigeon
    have hmono := two_pow_add_le_two_pow_add ha
    have hbig := add_three_le_two_pow_pred hn
    have hpow2 : 2 ^ n = 2 ^ (n - 1) + 2 ^ (n - 1) := by
      have : n = (n - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ]
      omega
    omega
  · have ha_eq : (S ∩ A).card = n := by omega
    have hA_sub_S : A ⊆ S := by
      have hEq : S ∩ A = A := Finset.eq_of_subset_of_card_le Finset.inter_subset_right
        (by omega)
      exact hEq ▸ Finset.inter_subset_left
    have hconstT : ∀ w ∈ S \ (S \ Tset), ∀ x ∈ Tset \ S, ∀ y ∈ Tset \ S,
        (triGraph n).edist w x = (triGraph n).edist w y := by
      intro w hw x hx y hy
      have hwS : w ∈ S := (Finset.mem_sdiff.mp hw).1
      have hwT : w ∈ Tset := by
        by_contra hnot
        exact (Finset.mem_sdiff.mp hw).2 (Finset.mem_sdiff.mpr ⟨hwS, hnot⟩)
      have hnadj : ∀ z ∈ Tset \ S, ¬(triGraph n).Adj w z := by
        intro z hz hadj
        obtain ⟨_, k, hk, _⟩ := hadj
        have hwk := (Finset.mem_filter.mp hwT).2 k
        have hzk := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hz).1).2 k
        rcases hwk with h1 | h1 <;> rcases hzk with h2 | h2 <;> simp [h1, h2] at hk
      have hwx : w ≠ x := fun h ↦ (Finset.mem_sdiff.mp hx).2 (h ▸ hwS)
      have hwy : w ≠ y := fun h ↦ (Finset.mem_sdiff.mp hy).2 (h ▸ hwS)
      rw [edist_eq_two_of_not_adj _ hwx (hnadj x hx) (triGraph_edist_le_two w x),
          edist_eq_two_of_not_adj _ hwy (hnadj y hy) (triGraph_edist_le_two w y)]
    have hTpigeon : (Tset \ S).card ≤ 2 ^ (S \ Tset).card :=
      card_sdiff_le_pow_of_isMetricGenerator (G := triGraph n) (S := S) (W₀ := S \ Tset)
        (U := Tset) hS Finset.sdiff_subset hconstT
        (fun w _ x _ ↦ triGraph_edist_le_two w x)
    have hA_sub_ST : A ⊆ S ∩ Tset := Finset.subset_inter hA_sub_S hA_sub_T
    have hST_card : (S ∩ Tset).card = n + ((S ∩ Tset) \ A).card := by
      have := Finset.card_sdiff_add_card_eq_card hA_sub_ST
      omega
    have hS_part : S.card = (S ∩ Tset).card + (S \ Tset).card :=
      (Finset.card_inter_add_card_sdiff S Tset).symm
    have hTsdiff : (Tset \ S).card = 2 ^ n - 2 - (S ∩ Tset).card := by
      rw [Finset.card_sdiff, Finset.inter_comm, hTcard]
    rw [hTsdiff] at hTpigeon
    by_contra hlt
    push Not at hlt
    have hcs_le : (S \ Tset).card + ((S ∩ Tset) \ A).card ≤ n - 1 := by omega
    have hpow_sum := two_pow_add_le_two_pow_sum (S \ Tset).card ((S ∩ Tset) \ A).card
    have hpow_le : 2 ^ ((S \ Tset).card + ((S ∩ Tset) \ A).card) ≤ 2 ^ (n - 1) :=
      Nat.pow_le_pow_right (by norm_num) hcs_le
    have hbig := add_three_le_two_pow_pred hn
    have hpow2 : 2 ^ n = 2 ^ (n - 1) + 2 ^ (n - 1) := by
      have : n = (n - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ]
      omega
    omega

/-- Metric dimension `0` for the prime ideal sum graph of a single ring having a unique
non-trivial ideal. -/
theorem theorem_3_1_part1 {R : Type*} [CommRing R] {n : ℕ}
    (F : Fin n → Type*) [∀ i, CommRing (F i)]
    (e : R ≃+* ∀ i : Fin n, F i)
    (hu : ∀ i, HasUniqueNonTrivialIdeal (F i))
    (hn : n = 1) :
    (primeIdealSumGraph R).metricDim = 0 := by
  subst hn
  rw [metricDim_primeIdealSumGraph_congr e, (triGraphIso F hu).metricDim_eq]
  exact triGraph_metricDim_eq_zero_of_lt_two (by norm_num)

/-- Metric dimension `2 * n - 1` for the prime ideal sum graph of a product of `n ∈ {2, 3}`
rings each having a unique non-trivial ideal. -/
theorem theorem_3_1_part2 {R : Type*} [CommRing R] {n : ℕ}
    (F : Fin n → Type*) [∀ i, CommRing (F i)]
    (e : R ≃+* ∀ i : Fin n, F i)
    (hu : ∀ i, HasUniqueNonTrivialIdeal (F i))
    (hn : n = 2 ∨ n = 3) :
    (primeIdealSumGraph R).metricDim = 2 * n - 1 := by
  rcases hn with rfl | rfl
  · exact example_3_1_part1 F e hu
  · exact example_3_1_part2 F e hu

/-- Exact metric dimension `2 * n` for the prime ideal sum graph of a product of at least four
rings each having a unique non-trivial ideal. -/
theorem theorem_3_1_part3 {R : Type*} [CommRing R] {n : ℕ}
    (F : Fin n → Type*) [∀ i, CommRing (F i)]
    (e : R ≃+* ∀ i : Fin n, F i)
    (hu : ∀ i, HasUniqueNonTrivialIdeal (F i))
    (hn : 4 ≤ n) :
    (primeIdealSumGraph R).metricDim = 2 * n := by
  refine le_antisymm (lemma_3_1_metricDim_le_two_mul F e hu) ?_
  rw [metricDim_primeIdealSumGraph_congr e, (triGraphIso F hu).metricDim_eq]
  exact two_mul_le_triGraph_metricDim hn

end

end Papers.arxiv_2303_05931
