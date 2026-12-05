module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leif Eriksson, Victor Lagerkvist, "A Fast
   Algorithm for Consistency Checking Partially Ordered Time", arXiv:2305.15917,
   https://arxiv.org/abs/2305.15917. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_15917.Defs
public import Papers.arxiv_2305_15917.BasicLemmas
import Mathlib.Data.Finset.Card

/-!
# Rank Invariants, PTOPs, and Linear Extensions of TOPs

This module establishes the rank-based partial-order invariants, canonical PTOP constructors,
and linear-extension machinery on `Fin n` used in the proofs of Exact Lemmas 11 and 12.
-/

public section

namespace Papers.arxiv_2305_15917

/-! ### Rank Invariants, PTOPs, and Linear Extensions of TOPs -/

/-- Strict partial-order rank of `v` in `P`: number of elements strictly below `v`. -/
@[expose]
public noncomputable def poRank {V : Type*} [Fintype V] (P : PartialOrder V) (v : V) : ℕ := by
  classical
  exact (Finset.univ.filter fun w => P.lt w v).card

/-- Card-of-filter characterization of `poRank`. -/
public theorem poRank_eq_card_filter {V : Type*} [Fintype V] (P : PartialOrder V) (v : V)
    [DecidablePred fun w => P.lt w v] :
    poRank P v = (Finset.univ.filter fun w => P.lt w v).card := by
  unfold poRank
  congr 1
  ext w
  simp

/-- Incomparable elements of a TOP have the same `poRank`. -/
public theorem poRank_eq_of_par {V : Type*} [Fintype V] {P : PartialOrder V} (hTOP : IsTOP P)
    {a b : V} (hab : inducedRel P a b = .par) : poRank P a = poRank P b := by
  classical
  unfold poRank
  congr 1
  ext w
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hne : a ≠ b := fun h =>
    (inducedRel_eq_par_iff P a b).mp hab |>.1 (h ▸ P.le_refl a)
  by_cases hwa : w = a
  · subst hwa
    exact ⟨fun h => absurd h (lt_irrefl w),
      fun h => absurd h.le ((inducedRel_eq_par_iff P w b).mp hab).1⟩
  by_cases hwb : w = b
  · subst hwb
    exact ⟨fun h => absurd h.le ((inducedRel_eq_par_iff P a w).mp hab).2,
      fun h => absurd h (lt_irrefl w)⟩
  rcases hTOP.lt_or_gt_of_par hab hwa hwb with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨fun _ => h2, fun _ => h1⟩
  · exact ⟨fun h => absurd (lt_trans h1 h) (lt_irrefl a),
      fun h => absurd (lt_trans h2 h) (lt_irrefl b)⟩

/-- Strict order implies strictly smaller `poRank`. -/
public theorem poRank_lt_of_lt {V : Type*} [Fintype V] {P : PartialOrder V} {a b : V}
    (hab : P.lt a b) : poRank P a < poRank P b := by
  classical
  unfold poRank
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    exact lt_trans hw hab
  · intro heq
    have ha : a ∈ Finset.univ.filter fun w => P.lt w b := by
      simp [hab]
    rw [← heq] at ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    exact lt_irrefl a ha

/-- `orientPair` preserves `poRank` on every other incomparable pair. -/
public theorem poRank_orientPair_eq {V : Type*} [Fintype V] {P : PartialOrder V} (hTOP : IsTOP P)
    {x y : V} (hxy : inducedRel P x y = .par) {a b : V} (_hab : inducedRel P a b = .par)
    (hax : a ≠ x) (hay : a ≠ y) : poRank (orientPair P hTOP hxy) a = poRank P a := by
  classical
  unfold poRank
  congr 1
  ext w
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  let P' := orientPair P hTOP hxy
  have hlt_iff : P'.lt w a ↔ P.lt w a := by
    rw [P'.lt_iff_le_not_ge, P.lt_iff_le_not_ge]
    change (P.le w a ∨ (w = x ∧ a = y)) ∧ ¬ (P.le a w ∨ (a = x ∧ w = y)) ↔
      P.le w a ∧ ¬ P.le a w
    constructor
    · rintro ⟨hwa | ⟨rfl, rfl⟩, hnot⟩
      · exact ⟨hwa, fun haw => hnot (Or.inl haw)⟩
      · exact absurd rfl hay
    · rintro ⟨hwa, hnaw⟩
      refine ⟨Or.inl hwa, ?_⟩
      rintro (haw | ⟨rfl, rfl⟩)
      · exact hnaw haw
      · exact hax rfl
  exact hlt_iff

/-- Number of ordered incomparable pairs in a finite partial order `P`. -/
public noncomputable def numParPairs {V : Type*} [Fintype V] (P : PartialOrder V) : ℕ := by
  classical
  exact (Finset.univ.filter fun p : V × V => inducedRel P p.1 p.2 = .par).card

/-- If `numParPairs P ≤ 0`, then `P` is a total order (no incomparable pairs). -/
public theorem not_par_of_numParPairs_le_zero {V : Type*} [Fintype V] {P : PartialOrder V}
    (h0 : numParPairs P ≤ 0) (u v : V) : inducedRel P u v ≠ .par := by
  classical
  intro hpar
  unfold numParPairs at h0
  have hmem : (u, v) ∈ Finset.univ.filter fun p : V × V => inducedRel P p.1 p.2 = .par := by
    simp [hpar]
  have hpos := Finset.card_pos.mpr ⟨(u, v), hmem⟩
  omega

/-- For any TOP `P` on `V`, `numParPairs P ≤ Fintype.card V`. -/
public theorem numParPairs_le_card {V : Type*} [Fintype V] {P : PartialOrder V} (hTOP : IsTOP P) :
    numParPairs P ≤ Fintype.card V := by
  classical
  unfold numParPairs
  let S := Finset.univ.filter fun p : V × V => inducedRel P p.1 p.2 = .par
  have hinj : ∀ p ∈ S, ∀ q ∈ S, p.1 = q.1 → p = q := by
    intro p hp q hq h1
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
    have hpne : p.2 ≠ p.1 := fun h =>
      (inducedRel_eq_par_iff P p.1 p.2).mp hp |>.1 (h ▸ P.le_refl p.1)
    have hqne : q.2 ≠ q.1 := fun h =>
      (inducedRel_eq_par_iff P q.1 q.2).mp hq |>.1 (h ▸ P.le_refl q.1)
    have h2 : p.2 = q.2 := hTOP p.1 p.2 q.2 hpne (h1 ▸ hqne) hp (h1 ▸ hq)
    exact Prod.ext h1 h2
  have hcard : S.card = (S.image Prod.fst).card :=
    (Finset.card_image_of_injOn (fun p hp q hq h => hinj p hp q hq h)).symm
  rw [hcard]
  exact Finset.card_le_univ _

/-- `orientPair` strictly decreases `numParPairs`. -/
public theorem numParPairs_orientPair_lt {V : Type*} [Fintype V] {P : PartialOrder V}
    (hTOP : IsTOP P) {x y : V} (hxy : inducedRel P x y = .par) :
    numParPairs (orientPair P hTOP hxy) < numParPairs P := by
  classical
  unfold numParPairs
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, inducedRel_eq_par_iff] at hp ⊢
    exact ⟨fun h => hp.1 (Or.inl h), fun h => hp.2 (Or.inl h)⟩
  · intro heq
    have hmem : (x, y) ∈ Finset.univ.filter fun p : V × V => inducedRel P p.1 p.2 = .par := by
      simp [hxy]
    rw [← heq] at hmem
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, inducedRel_eq_par_iff] at hmem
    exact hmem.1 (Or.inr ⟨rfl, rfl⟩)

/-- Canonical PTOP induced by an injective rank function `rank : Fin n → Fin n`:
pairs elements with the same `rank u / 2` (leaving rank `n - 1` as unique max when `n` is odd). -/
@[instance_reducible]
public def ptopOfRank {n : ℕ} (rank : Fin n → Fin n) (_hr : Function.Injective rank) :
    PartialOrder (Fin n) where
  le u v := u = v ∨ (rank u).val / 2 < (rank v).val / 2
  lt u v := (rank u).val / 2 < (rank v).val / 2
  lt_iff_le_not_ge u v := by
    constructor
    · intro h; exact ⟨Or.inr h, by rintro (rfl | h2) <;> omega⟩
    · rintro ⟨rfl | h, hnot⟩
      · exact absurd (Or.inl rfl) hnot
      · exact h
  le_refl _ := Or.inl rfl
  le_trans u v w huv hvw := by
    rcases huv with rfl | h1
    · exact hvw
    · rcases hvw with rfl | h2
      · exact Or.inr h1
      · exact Or.inr (Nat.lt_trans h1 h2)
  le_antisymm u v huv hvu := by
    rcases huv with rfl | h1
    · rfl
    · rcases hvu with rfl | h2
      · rfl
      · omega

/-- Strict order characterization of `ptopOfRank`. -/
public theorem ptopOfRank_lt_iff {n : ℕ} (rank : Fin n → Fin n) (hr : Function.Injective rank)
    (u v : Fin n) :
    (ptopOfRank rank hr).lt u v ↔ (rank u).val / 2 < (rank v).val / 2 :=
  Iff.rfl

/-- Incomparability characterization of `ptopOfRank`. -/
public theorem ptopOfRank_par_iff {n : ℕ} (rank : Fin n → Fin n) (hr : Function.Injective rank)
    (u v : Fin n) :
    inducedRel (ptopOfRank rank hr) u v = .par ↔
      u ≠ v ∧ (rank u).val / 2 = (rank v).val / 2 := by
  rw [inducedRel_eq_par_iff]
  change (¬ (u = v ∨ (rank u).val / 2 < (rank v).val / 2) ∧
      ¬ (v = u ∨ (rank v).val / 2 < (rank u).val / 2)) ↔ _
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun heq => h1 (Or.inl heq), by omega⟩
  · rintro ⟨hne, heq⟩
    exact ⟨by rintro (rfl | h) <;> [exact hne rfl; omega],
      by rintro (rfl | h) <;> [exact hne rfl; omega]⟩

public theorem isPTOP_ptopOfRank {n : ℕ} (rank : Fin n → Fin n) (hr : Function.Injective rank) :
    IsPTOP (ptopOfRank rank hr) := by
  have hbij : Function.Bijective rank := Finite.injective_iff_bijective.mp hr
  have hTOP : IsTOP (ptopOfRank rank hr) := by
    intro x y z hyx hzx hxy hxz
    rw [ptopOfRank_par_iff] at hxy hxz
    apply hr
    apply Fin.ext
    have hneq_xy : (rank x).val ≠ (rank y).val := fun h => hyx (hr (Fin.ext h)).symm
    have hneq_xz : (rank x).val ≠ (rank z).val := fun h => hzx (hr (Fin.ext h)).symm
    omega
  refine ⟨hTOP, fun x => ?_⟩
  by_cases hodd : (rank x).val = n - 1 ∧ n % 2 = 1
  · right
    intro y hyx
    rw [inducedRel_eq_lt_iff]
    change (rank y).val / 2 < (rank x).val / 2
    have hy_lt : (rank y).val < n := (rank y).isLt
    have hy_ne : (rank y).val ≠ (rank x).val := fun h => hyx (hr (Fin.ext h))
    omega
  · left
    let partnerVal : ℕ := if (rank x).val % 2 = 0 then (rank x).val + 1 else (rank x).val - 1
    have hp_lt : partnerVal < n := by
      dsimp only [partnerVal]
      have hx_lt : (rank x).val < n := (rank x).isLt
      split_ifs <;> omega
    obtain ⟨y, hy⟩ := hbij.2 ⟨partnerVal, hp_lt⟩
    have hyx : y ≠ x := by
      intro h; subst h
      have hval := congrArg Fin.val hy
      dsimp only [partnerVal] at hval
      split_ifs at hval <;> omega
    have hpar : inducedRel (ptopOfRank rank hr) x y = .par := by
      rw [ptopOfRank_par_iff]
      refine ⟨hyx.symm, ?_⟩
      have hval := congrArg Fin.val hy
      dsimp only [partnerVal] at hval
      split_ifs at hval <;> omega
    exact ⟨y, ⟨hyx, hpar⟩, fun z ⟨hzx, hxz⟩ => hTOP x z y hzx hyx hxz hpar⟩

public theorem poRank_ptopOfRank {n : ℕ} (rank : Fin n → Fin n) (hr : Function.Injective rank)
    (u : Fin n) : poRank (ptopOfRank rank hr) u = 2 * ((rank u).val / 2) := by
  classical
  have hbij : Function.Bijective rank := Finite.injective_iff_bijective.mp hr
  unfold poRank
  let S := Finset.univ.filter fun w : Fin n => (rank w).val / 2 < (rank u).val / 2
  have hS_eq : (Finset.univ.filter fun w : Fin n => (ptopOfRank rank hr).lt w u) = S := rfl
  refine (show _ = S.card from by convert congrArg Finset.card hS_eq).trans ?_
  have himg : S.image (fun w => (rank w).val) = Finset.range (2 * ((rank u).val / 2)) := by
    ext k
    simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
    constructor
    · rintro ⟨w, hw, rfl⟩; omega
    · intro hk
      have hkn : k < n := by have := (rank u).isLt; omega
      obtain ⟨w, hw⟩ := hbij.2 ⟨k, hkn⟩
      exact ⟨w, by rw [hw]; dsimp only; omega, by rw [hw]⟩
  have hcard : S.card = (S.image (fun w => (rank w).val)).card :=
    (Finset.card_image_of_injective S (fun a b h => hr (Fin.ext h))).symm
  rw [hcard, himg, Finset.card_range]

/-- Extend any TOP `P` on `Fin n` to a `LinearOrder (Fin n)` respected by a consistent `g`. -/
@[instance_reducible]
public noncomputable def linearOrderOfTOP {n : ℕ} (P : PartialOrder (Fin n)) (hTOP : IsTOP P)
    (g : RelNet (Fin n)) (hg : IsConsistentRelNet g) (_hnogt : ∀ u v, P.lt u v → g u v ≠ .gt) :
    LinearOrder (Fin n) := by
  classical
  have hgc := (isConsistentRelNet_iff g).mp hg
  let leT : Fin n → Fin n → Prop := fun u v =>
    P.le u v ∨ (inducedRel P u v = .par ∧ (g u v = .lt ∨ (g u v ≠ .gt ∧ u.val ≤ v.val)))
  have hle_antisymm : ∀ u v, leT u v → leT v u → u = v := by
    intro u v huv hvu
    rcases huv with h1 | ⟨hp1, hg1⟩ <;> rcases hvu with h2 | ⟨hp2, hg2⟩
    · exact P.le_antisymm u v h1 h2
    · exact absurd h1 ((inducedRel_eq_par_iff P v u).mp hp2).2
    · exact absurd h2 ((inducedRel_eq_par_iff P u v).mp hp1).2
    · exfalso
      rcases hg1 with hlt1 | ⟨hng1, hle1⟩ <;> rcases hg2 with hlt2 | ⟨hng2, hle2⟩
      · have : g v u = .gt := by rw [hgc.2.1 u v, hlt1]; rfl
        rw [this] at hlt2; cases hlt2
      · exact hng2 (by rw [hgc.2.1 u v, hlt1]; rfl)
      · exact hng1 (by rw [hgc.2.1 v u, hlt2]; rfl)
      · have heq : u = v := Fin.ext (Nat.le_antisymm hle1 hle2)
        exact ((inducedRel_eq_par_iff P u v).mp hp1).1 (heq ▸ P.le_refl u)
  have hle_trans : ∀ u v w, leT u v → leT v w → leT u w := by
    intro u v w huv hvw
    rcases huv with h1 | ⟨hp1, hg1⟩ <;> rcases hvw with h2 | ⟨hp2, hg2⟩
    · exact Or.inl (P.le_trans u v w h1 h2)
    · by_cases huw : u = v
      · subst huw; exact Or.inr ⟨hp2, hg2⟩
      · have hne_uw : u ≠ w := fun h => by
          subst h; exact ((inducedRel_eq_par_iff P v u).mp hp2).2 h1
        rcases hTOP.lt_or_gt_of_par hp2 huw hne_uw with ⟨_, hlt⟩ | ⟨hlt, _⟩
        · exact Or.inl hlt.le
        · exact absurd (P.le_antisymm u v h1 hlt.le) huw
    · by_cases hvw' : v = w
      · subst hvw'; exact Or.inr ⟨hp1, hg1⟩
      · have hne_uw : w ≠ u := fun h => by
          subst h; exact ((inducedRel_eq_par_iff P w v).mp hp1).2 h2
        rcases hTOP.lt_or_gt_of_par hp1 hne_uw (Ne.symm hvw') with ⟨_, hlt⟩ | ⟨hlt, _⟩
        · exact absurd (P.le_antisymm v w h2 hlt.le) hvw'
        · exact Or.inl hlt.le
    · have hvu_par : inducedRel P v u = .par := by rw [inducedRel_swap, hp1]; rfl
      have hne_vu : u ≠ v := fun h => ((inducedRel_eq_par_iff P u v).mp hp1).1 (h ▸ P.le_refl u)
      have hne_vw : w ≠ v := fun h => ((inducedRel_eq_par_iff P v w).mp hp2).1 (h ▸ P.le_refl v)
      have huw : u = w := hTOP v u w hne_vu hne_vw hvu_par hp2
      subst huw
      exact Or.inl (P.le_refl u)
  have hle_total : ∀ u v, leT u v ∨ leT v u := by
    intro u v
    cases h : inducedRel P u v
    · exact Or.inl (Or.inl ((inducedRel_eq_lt_iff P u v).mp h).le)
    · exact Or.inr (Or.inl ((inducedRel_eq_gt_iff P u v).mp h).le)
    · have hvu : inducedRel P v u = .par := by rw [inducedRel_swap, h]; rfl
      cases hguv : g u v
      · exact Or.inl (Or.inr ⟨h, Or.inl hguv⟩)
      · exact Or.inr (Or.inr ⟨hvu, Or.inl (by rw [hgc.2.1 u v, hguv]; rfl)⟩)
      · rcases Nat.le_total u.val v.val with hle | hle
        · exact Or.inl (Or.inr ⟨h, Or.inr ⟨by rw [hguv]; decide, hle⟩⟩)
        · exact Or.inr (Or.inr ⟨hvu, Or.inr ⟨by rw [hgc.2.1 u v, hguv]; decide, hle⟩⟩)
      · rcases Nat.le_total u.val v.val with hle | hle
        · exact Or.inl (Or.inr ⟨h, Or.inr ⟨by rw [hguv]; decide, hle⟩⟩)
        · exact Or.inr (Or.inr ⟨hvu, Or.inr ⟨by rw [hgc.2.1 u v, hguv]; decide, hle⟩⟩)
    · exact Or.inl (Or.inl ((inducedRel_eq_eq_iff P u v).mp h ▸ P.le_refl u))
  let _ : DecidableRel leT := Classical.decRel leT
  exact
    { le := leT
      lt := fun u v => leT u v ∧ ¬ leT v u
      lt_iff_le_not_ge := fun _ _ => Iff.rfl
      le_refl := fun u => Or.inl (P.le_refl u)
      le_trans := hle_trans
      le_antisymm := hle_antisymm
      le_total := hle_total
      min := fun a b => if leT a b then a else b
      max := fun a b => if leT a b then b else a
      min_def := fun _ _ => rfl
      max_def := fun _ _ => rfl
      compare := fun a b => if leT a b then (if leT b a then .eq else .lt) else .gt
      compare_eq_compareOfLessAndEq := fun a b => by
        dsimp only [compareOfLessAndEq]
        by_cases hab : leT a b <;> by_cases hba : leT b a
        · have heq : a = b := hle_antisymm a b hab hba
          subst heq; simp [hab]
        · simp [hab, hba]
        · have hne : a ≠ b := fun h => hab (h ▸ Or.inl (P.le_refl a))
          simp [hab, hne]
        · exact absurd (hle_total a b) (by simp [hab, hba])
      toDecidableLE := inferInstance }

public theorem linearOrderOfTOP_extends {n : ℕ} (P : PartialOrder (Fin n)) (hTOP : IsTOP P)
    (g : RelNet (Fin n)) (hg : IsConsistentRelNet g) (hnogt : ∀ u v, P.lt u v → g u v ≠ .gt)
    (u v : Fin n) (h : P.le u v) : (linearOrderOfTOP P hTOP g hg hnogt).le u v :=
  Or.inl h

public theorem linearOrderOfTOP_lt_of_lt {n : ℕ} (P : PartialOrder (Fin n)) (hTOP : IsTOP P)
    (g : RelNet (Fin n)) (hg : IsConsistentRelNet g) (hnogt : ∀ u v, P.lt u v → g u v ≠ .gt)
    (u v : Fin n) (h : P.lt u v) : (linearOrderOfTOP P hTOP g hg hnogt).lt u v := by
  have h' := (P.lt_iff_le_not_ge u v).mp h
  refine ⟨Or.inl h'.1, ?_⟩
  rintro (hvu | ⟨hp, _⟩)
  · exact h'.2 hvu
  · exact ((inducedRel_eq_par_iff P v u).mp hp).2 h'.1

/-- An incomparable pair oriented as `<` in `g` is strictly ordered in `linearOrderOfTOP`. -/
public theorem linearOrderOfTOP_lt_of_rel_lt {n : ℕ} (P : PartialOrder (Fin n)) (hTOP : IsTOP P)
    (g : RelNet (Fin n)) (hg : IsConsistentRelNet g) (hnogt : ∀ u v, P.lt u v → g u v ≠ .gt)
    (u v : Fin n) (hpar : inducedRel P u v = .par) (hglt : g u v = .lt) :
    (linearOrderOfTOP P hTOP g hg hnogt).lt u v := by
  have hgc := (isConsistentRelNet_iff g).mp hg
  refine ⟨Or.inr ⟨hpar, Or.inl hglt⟩, ?_⟩
  rintro (hle | ⟨_, hg2⟩)
  · exact ((inducedRel_eq_par_iff P u v).mp hpar).2 hle
  · have hgt : g v u = .gt := by rw [hgc.2.1 u v, hglt]; rfl
    rcases hg2 with hlt | ⟨hng, _⟩
    · rw [hgt] at hlt; cases hlt
    · exact hng hgt

public theorem linearOrderOfTOP_nogt {n : ℕ} (P : PartialOrder (Fin n)) (hTOP : IsTOP P)
    (g : RelNet (Fin n)) (hg : IsConsistentRelNet g) (hnogt : ∀ u v, P.lt u v → g u v ≠ .gt)
    (u v : Fin n) (h : (linearOrderOfTOP P hTOP g hg hnogt).lt u v) : g u v ≠ .gt := by
  rcases h.1 with hle | ⟨_, hg1⟩
  · have hne : u ≠ v := fun heq => h.2 (heq ▸ Or.inl (P.le_refl u))
    exact hnogt u v ((P.lt_iff_le_not_ge u v).mpr ⟨hle, fun hvu => hne (P.le_antisymm u v hle hvu)⟩)
  · rcases hg1 with hlt | ⟨hng, _⟩
    · rw [hlt]; decide
    · exact hng

/-- Rank bijection `Fin n → Fin n` of a `LinearOrder (Fin n)`. -/
public noncomputable def rankOfLinearOrder {n : ℕ} (T : LinearOrder (Fin n)) (u : Fin n) : Fin n :=
  ⟨poRank T.toPartialOrder u, by
    classical
    unfold poRank
    have hsub : (Finset.univ.filter fun w => T.lt w u) ⊂ Finset.univ := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.filter_subset _ _, fun heq => ?_⟩
      have hu : u ∈ Finset.univ.filter fun w => T.lt w u := by rw [heq]; exact Finset.mem_univ u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      exact @lt_irrefl _ T.toPartialOrder.toPreorder u hu
    have hlt := Finset.card_lt_card hsub
    have hcard_lt : (Finset.univ.filter fun w => T.lt w u).card < n := by
      simpa only [Finset.card_univ, Fintype.card_fin] using hlt
    convert hcard_lt⟩

public theorem rankOfLinearOrder_lt_iff {n : ℕ} (T : LinearOrder (Fin n)) (u v : Fin n) :
    (rankOfLinearOrder T u).val < (rankOfLinearOrder T v).val ↔ T.lt u v := by
  constructor
  · intro h
    rcases @lt_trichotomy _ T u v with hlt | rfl | hgt
    · exact hlt
    · omega
    · have := poRank_lt_of_lt (P := T.toPartialOrder) hgt
      change (rankOfLinearOrder T v).val < (rankOfLinearOrder T u).val at this
      omega
  · exact fun h => poRank_lt_of_lt (P := T.toPartialOrder) h

public theorem rankOfLinearOrder_injective {n : ℕ} (T : LinearOrder (Fin n)) :
    Function.Injective (rankOfLinearOrder T) := by
  intro u v h
  rcases @lt_trichotomy _ T u v with hlt | heq | hgt
  · have := (rankOfLinearOrder_lt_iff T u v).mpr hlt; rw [h] at this; omega
  · exact heq
  · have := (rankOfLinearOrder_lt_iff T v u).mpr hgt; rw [h] at this; omega

/-- A finite set with a fixed-point-free involution has even cardinality. -/
private theorem even_card_of_fpf_invol {V : Type*} :
    ∀ (m : ℕ) (s : Finset V), s.card ≤ m →
      (f : V → V) → (∀ x ∈ s, f x ∈ s) → (∀ x ∈ s, f (f x) = x) → (∀ x ∈ s, f x ≠ x) →
      Even s.card := by
  classical
  intro m
  induction m with
  | zero =>
    intro s hs _ _ _ _
    have h0 : s.card = 0 := by omega
    rw [h0]; exact ⟨0, rfl⟩
  | succ m ih =>
    intro s hs f hmem hinv hfpf
    by_cases hne : s.Nonempty
    · rcases hne with ⟨x, hx⟩
      let s' := (s.erase x).erase (f x)
      have hfx : f x ∈ s.erase x := Finset.mem_erase.mpr ⟨hfpf x hx, hmem x hx⟩
      have hcard_s : s.card = s'.card + 2 := by
        have h1 := Finset.card_erase_of_mem hx
        have h2 := Finset.card_erase_of_mem hfx
        have hpos1 : 1 ≤ s.card := Finset.card_pos.mpr ⟨x, hx⟩
        have hpos2 : 1 ≤ (s.erase x).card := Finset.card_pos.mpr ⟨f x, hfx⟩
        dsimp only [s']; omega
      have hmem' : ∀ y ∈ s', f y ∈ s' := by
        intro y hy
        have h1 := Finset.mem_erase.mp hy
        have h2 := Finset.mem_erase.mp h1.2
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hmem y h2.2⟩⟩
        · intro hfy; exact h2.1 (by rw [← hinv y h2.2, hfy, hinv x hx])
        · intro hfy; exact h1.1 (by rw [← hinv y h2.2, hfy])
      have hsub : ∀ y ∈ s', y ∈ s := fun y hy =>
        (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).2
      have hev := ih s' (by omega) f hmem' (fun y hy => hinv y (hsub y hy))
        (fun y hy => hfpf y (hsub y hy))
      rw [hcard_s]
      exact hev.add (by decide : Even 2)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
      exact ⟨0, rfl⟩

/-- If a linear order `T` extends a PTOP `P`, then `ptopOfRank (rankOfLinearOrder T)` equals `P`. -/
public theorem ptopOfRank_rankOfLinearOrder_eq {n : ℕ} {P : PartialOrder (Fin n)} (hPTOP : IsPTOP P)
    (T : LinearOrder (Fin n)) (hext : ∀ u v, P.le u v → T.le u v) :
    ptopOfRank (rankOfLinearOrder T) (rankOfLinearOrder_injective T) = P := by
  classical
  have hT_irrefl : ∀ x : Fin n, ¬ T.lt x x := @lt_irrefl _ T.toPartialOrder.toPreorder
  have hT_trans : ∀ {x y z : Fin n}, T.lt x y → T.lt y z → T.lt x z :=
    @lt_trans _ T.toPartialOrder.toPreorder
  have hP_irrefl : ∀ x : Fin n, ¬ P.lt x x := @lt_irrefl _ P.toPreorder
  have hP_trans : ∀ {x y z : Fin n}, P.lt x y → P.lt y z → P.lt x z :=
    @lt_trans _ P.toPreorder
  have hlt_ext : ∀ u v, P.lt u v → T.lt u v := fun u v h => by
    have h' := (P.lt_iff_le_not_ge u v).mp h
    have hne : u ≠ v := fun heq => h'.2 (heq ▸ P.le_refl u)
    exact (T.lt_iff_le_not_ge u v).mpr
      ⟨hext u v h'.1, fun hvu => hne (T.le_antisymm u v (hext u v h'.1) hvu)⟩
  have hpar_eq : ∀ u v, inducedRel P u v = .par →
      (rankOfLinearOrder T u).val / 2 = (rankOfLinearOrder T v).val / 2 := by
    intro u v huv
    have hne : u ≠ v := fun h => (inducedRel_eq_par_iff P u v).mp huv |>.1 (h ▸ P.le_refl u)
    have hfilter_eq : ∀ a b : Fin n, inducedRel P a b = .par → T.lt a b →
        (Finset.univ.filter fun w => T.lt w b) =
          insert a (Finset.univ.filter fun w => T.lt w a) := by
      intro a b hab hTab
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · intro hwb
        by_cases hwa : w = a
        · exact Or.inl hwa
        · have hwb_ne : w ≠ b := fun h => hT_irrefl w (h ▸ hwb)
          rcases hPTOP.1.lt_or_gt_of_par hab hwa hwb_ne with ⟨hwaP, _⟩ | ⟨_, hbwP⟩
          · exact Or.inr (hlt_ext w a hwaP)
          · exact absurd (hT_trans hwb (hlt_ext b w hbwP)) (hT_irrefl w)
      · rintro (rfl | hwa)
        · exact hTab
        · exact hT_trans hwa hTab
    have hpo_even : ∀ a : Fin n, (∃ b, b ≠ a ∧ inducedRel P a b = .par) →
        poRank P a % 2 = 0 := by
      intro a _
      let below := Finset.univ.filter fun w => P.lt w a
      have hpair_below : ∀ w ∈ below, ∃ w' ∈ below, w' ≠ w ∧ inducedRel P w w' = .par := by
        intro w hw
        simp only [below, Finset.mem_filter, Finset.mem_univ, true_and] at hw
        rcases hPTOP.2 w with ⟨w', ⟨hw'ne, hww'⟩, _⟩ | hmax
        · have hw'lt : P.lt w' a := by
            have hwa_ne : a ≠ w := fun h => hP_irrefl w (h ▸ hw)
            have haw'_ne : a ≠ w' := fun h =>
              ((inducedRel_eq_par_iff P w a).mp (h ▸ hww')).1 hw.le
            rcases hPTOP.1.lt_or_gt_of_par hww' hwa_ne haw'_ne with ⟨h1, _⟩ | ⟨_, hw'a⟩
            · exact absurd (hP_trans hw h1) (hP_irrefl w)
            · exact hw'a
          exact ⟨w', by simp [below, hw'lt], hw'ne, hww'⟩
        · exfalso
          have hwa_ne : a ≠ w := fun h => hP_irrefl w (h ▸ hw)
          have haw : P.lt a w := (inducedRel_eq_lt_iff P a w).mp (hmax a hwa_ne)
          exact hP_irrefl w (hP_trans hw haw)
      have heven : Even below.card := by
        have hinv_ex : ∀ w, ∃ w', (w ∈ below → w' ∈ below ∧ w' ≠ w ∧ inducedRel P w w' = .par) := by
          intro w
          by_cases hw : w ∈ below
          · obtain ⟨w', h1, h2, h3⟩ := hpair_below w hw
            exact ⟨w', fun _ => ⟨h1, h2, h3⟩⟩
          · exact ⟨w, fun h => absurd h hw⟩
        choose partner hpartner using hinv_ex
        refine even_card_of_fpf_invol below.card below le_rfl partner
          (fun w hw => (hpartner w hw).1) (fun w hw => ?_) (fun w hw => (hpartner w hw).2.1)
        have h1 := hpartner w hw
        have h2 := hpartner (partner w) h1.1
        have hpar_sym : inducedRel P (partner w) w = .par := by rw [inducedRel_swap, h1.2.2]; rfl
        exact hPTOP.1 (partner w) (partner (partner w)) w h2.2.1 h1.2.1.symm h2.2.2 hpar_sym
      exact Nat.even_iff.mp heven
    have hrank_eq_po : ∀ a b : Fin n, inducedRel P a b = .par → T.lt a b →
        (rankOfLinearOrder T a).val = poRank P a ∧
        (rankOfLinearOrder T b).val = poRank P a + 1 := by
      intro a b hab hTab
      have h1 : (Finset.univ.filter fun w => T.lt w a) = Finset.univ.filter fun w => P.lt w a := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hwa
          have hwa_ne : w ≠ a := fun h => hT_irrefl w (h ▸ hwa)
          have hwb_ne : w ≠ b := fun h => by
            have hwb := hT_trans hwa hTab
            exact hT_irrefl b (h ▸ hwb)
          rcases hPTOP.1.lt_or_gt_of_par hab hwa_ne hwb_ne with ⟨hwaP, _⟩ | ⟨hawP, _⟩
          · exact hwaP
          · exact absurd (hT_trans hwa (hlt_ext a w hawP)) (hT_irrefl w)
        · exact hlt_ext w a
      have ha_eq : (rankOfLinearOrder T a).val = poRank P a := by
        unfold rankOfLinearOrder poRank
        dsimp only
        convert congrArg Finset.card h1
      have hb_eq : (rankOfLinearOrder T b).val = poRank P a + 1 := by
        unfold rankOfLinearOrder poRank
        dsimp only
        have hcard1 : (Finset.univ.filter fun w => T.lt w b).card =
            (Finset.univ.filter fun w => T.lt w a).card + 1 := by
          rw [hfilter_eq a b hab hTab, Finset.card_insert_of_notMem (by simp [hT_irrefl])]
        have hcard2 : (Finset.univ.filter fun w => T.lt w a).card =
            (Finset.univ.filter fun w => P.lt w a).card := congrArg Finset.card h1
        have hcard3 : (Finset.univ.filter fun w => T.lt w b).card =
            (Finset.univ.filter fun w => P.lt w a).card + 1 := hcard1.trans (by rw [hcard2])
        convert hcard3
      exact ⟨ha_eq, hb_eq⟩
    rcases @lt_trichotomy _ T u v with hlt | heq | hgt
    · have hr := hrank_eq_po u v huv hlt
      have hev := hpo_even u ⟨v, hne.symm, huv⟩
      omega
    · exact absurd heq hne
    · have hvu : inducedRel P v u = .par := by rw [inducedRel_swap, huv]; rfl
      have hr := hrank_eq_po v u hvu hgt
      have hev := hpo_even v ⟨u, hne, hvu⟩
      omega
  apply PartialOrder.ext
  intro u v
  change (u = v ∨ (rankOfLinearOrder T u).val / 2 < (rankOfLinearOrder T v).val / 2) ↔ P.le u v
  constructor
  · rintro (rfl | hlt)
    · exact P.le_refl u
    · cases hrel : inducedRel P u v
      · exact ((inducedRel_eq_lt_iff P u v).mp hrel).le
      · exfalso
        have hT := hlt_ext v u ((inducedRel_eq_gt_iff P u v).mp hrel)
        have := (rankOfLinearOrder_lt_iff T v u).mpr hT
        omega
      · exfalso; have := hpar_eq u v hrel; omega
      · exact ((inducedRel_eq_eq_iff P u v).mp hrel) ▸ P.le_refl u
  · intro hle
    by_cases heq : u = v
    · exact Or.inl heq
    · right
      have hP : P.lt u v := (P.lt_iff_le_not_ge u v).mpr
        ⟨hle, fun hvu => heq (P.le_antisymm u v hle hvu)⟩
      have hT := (rankOfLinearOrder_lt_iff T u v).mpr (hlt_ext u v hP)
      have hdiv : (rankOfLinearOrder T u).val / 2 ≤ (rankOfLinearOrder T v).val / 2 := by omega
      have hne_div : (rankOfLinearOrder T u).val / 2 ≠ (rankOfLinearOrder T v).val / 2 := by
        intro hdiv_eq
        rcases hPTOP.2 u with ⟨w, ⟨hwne, huw⟩, _⟩ | hmax
        · have hdiv_uw := hpar_eq u w huw
          have hdiv_vw : (rankOfLinearOrder T v).val / 2 = (rankOfLinearOrder T w).val / 2 :=
            hdiv_eq.symm.trans hdiv_uw
          have hvw_ne : v ≠ w := fun h =>
            ((inducedRel_eq_par_iff P u v).mp (h ▸ huw)).1 hle
          have h1 : (rankOfLinearOrder T u).val ≠ (rankOfLinearOrder T v).val := by omega
          have h2 : (rankOfLinearOrder T u).val ≠ (rankOfLinearOrder T w).val :=
            fun h => hwne (rankOfLinearOrder_injective T (Fin.ext h)).symm
          have h3 : (rankOfLinearOrder T v).val ≠ (rankOfLinearOrder T w).val :=
            fun h => hvw_ne (rankOfLinearOrder_injective T (Fin.ext h))
          omega
        · have hvu := (inducedRel_eq_lt_iff P v u).mp (hmax v (Ne.symm heq))
          exact hP_irrefl u (hP_trans hP hvu)
      omega


end Papers.arxiv_2305_15917
