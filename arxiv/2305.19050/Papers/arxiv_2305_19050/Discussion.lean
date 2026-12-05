module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: János Barát, Zoltán L. Blázsik, "Improved
   upper bound on the Frank number of $3$-edge-connected graphs", arXiv:2305.19050 (v1),
   https://arxiv.org/abs/2305.19050, DOI: https://doi.org/10.1016/j.ejc.2023.103913. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2305_19050.Defs

/-!
# Superposition Lower Bounds for $(\mathbb{Z}/2\mathbb{Z})^m$-Flows and Optimality of $5$

This module formalizes the combinatorial lower-bound analysis in the Discussion section of
János Barát and Zoltán L. Blázsik, *"Improved upper bound on the Frank number of
$3$-edge-connected graphs"* (`arXiv:2305.19050v1`), under standard Lean axioms.

## Source correspondence
- Lines 276–282 (`SymArcType`, `SymArcType.support`, `SymArcType.weight`, `arcTypesOfWeight`,
  `card_arcTypesOfWeight_one`, `card_arcTypesOfWeight_two`, `card_symArcType_three`,
  `edgeSymArcType`): symbolic arc-orientation types of nowhere-zero $(\mathbb{Z}/2\mathbb{Z})^m$
  flows with fixed Eulerian subgraph orientations, weight classes $A_k$, $|A_1| = m$,
  $|A_2| = 2\binom{m}{2}$, and the $13$ types for $m = 3$ (Table 1).
- Lines 277–280 (`templateVal`, `IsValidTemplate`, `CoversAllSymArcTypes`,
  `IsValidTemplate.injective_weights`, `IsValidTemplate.card_value_one_weight_one_le_one`,
  `CoversAllSymArcTypes.le_of_weight_one`): nowhere-zero positive weighted superpositions,
  pairwise distinctness of coordinate weights $v_i$ forced by $A_2$, at most one value-$1$
  type in $A_1$ per orientation ($v_i = 1$), and the lower bound $m \le r$.
- Lines 282–286 (`unitDiffPairs`, `exists_disjoint_unitDiffPairs`,
  `IsValidTemplate.card_value_one_weight_two_le_two`, `CoversAllSymArcTypes.choose_two_le`,
  `CoversAllSymArcTypes.le_three_of_lt_five`): disjoint unit-difference pairs when at least $3$
  types in $A_2$ receive value $1$, the $A_4$ zero-value obstruction, at most $2$ value-$1$
  types in $A_2$ per orientation, $\binom{m}{2} \le r$, and $r < 5 \implies m \le 3$.
- Lines 288–291 (`IsValidTemplate.card_value_one_weight_two_le_one_of_exists_eq_one`,
  `CoversAllSymArcTypes.five_le_three`, `exists_coversAllSymArcTypes_three_five`,
  `not_exists_coversAllSymArcTypes_three_four`, `exists_coversAllSymArcTypes_two_two`,
  `not_exists_coversAllSymArcTypes_two_one`): for $m = 3$, any orientation with $1 \in \{v_i\}$
  gives value $1$ to at most one type in $A_2$ (by the $1 + 2 - 3 = 0$ obstruction on $A_3$),
  forcing $5 \le r$ and matching the $5$-orientation construction.
-/

public section

namespace Papers.arxiv_2305_19050

open Finset TauCeti.DoubledQuiver

universe u

section SymbolicArcTypes

/-- Canonical representative of a nonzero `{-1, 0, 1}^m` coordinate-orientation sign vector
modulo overall edge reversal (`s ~ -s`), normalized so its minimum active coordinate is `1`. -/
structure SymArcType (m : ℕ) where
  /-- Coordinate sign vector in `{-1, 0, 1}^m`. -/
  val : Fin m → ℤ
  /-- Every coordinate takes value `-1`, `0`, or `1`. -/
  val_mem : ∀ i : Fin m, val i = -1 ∨ val i = 0 ∨ val i = 1
  /-- At least one coordinate is nonzero. -/
  exists_ne_zero : ∃ i : Fin m, val i ≠ 0
  /-- The minimum active coordinate has value `1`. -/
  first_eq_one : ∀ i : Fin m, (∀ j < i, val j = 0) → val i ≠ 0 → val i = 1

@[ext]
theorem SymArcType.ext {m : ℕ} {t₁ t₂ : SymArcType m} (h : ∀ i, t₁.val i = t₂.val i) :
    t₁ = t₂ := by
  cases t₁; cases t₂; simp only [mk.injEq]; exact funext h

instance instDecidableEqSymArcType (m : ℕ) : DecidableEq (SymArcType m) :=
  fun a b ↦ decidable_of_iff (a.val = b.val)
    ⟨fun h ↦ SymArcType.ext (congrFun h), congrArg SymArcType.val⟩

noncomputable instance instFintypeSymArcType (m : ℕ) : Fintype (SymArcType m) := by
  classical
  exact Fintype.ofEquiv
    { f : Fin m → Fin 3 //
        (∃ i, f i ≠ 1) ∧ ∀ i, (∀ j < i, f j = 1) → f i ≠ 1 → f i = 2 }
    { toFun := fun g ↦
        { val := fun i ↦ (g.1 i : ℤ) - 1
          val_mem := fun i ↦ by have := (g.1 i).isLt; omega
          exists_ne_zero := let ⟨i, hi⟩ := g.2.1; ⟨i, by omega⟩
          first_eq_one := fun i hlt hi ↦ by
            have h2 := g.2.2 i (fun j hj ↦ Fin.ext (by have := hlt j hj; omega)) (by omega)
            omega }
      invFun := fun t ↦
        ⟨fun i ↦ ⟨(t.val i + 1).toNat, by rcases t.val_mem i with h | h | h <;> omega⟩,
          ⟨let ⟨i, hi⟩ := t.exists_ne_zero
           ⟨i, fun heq ↦ hi (by have hv := congrArg Fin.val heq; simp at hv; omega)⟩,
           fun i hlt hi ↦ by
             have hlt' : ∀ j < i, t.val j = 0 := fun j hj ↦ by
               have hv := congrArg Fin.val (hlt j hj); simp at hv; omega
             have hi' : t.val i ≠ 0 := fun h0 ↦ hi (Fin.ext (by simp [h0]))
             exact Fin.ext (by simp [t.first_eq_one i hlt' hi'])⟩⟩
      left_inv := fun g ↦ Subtype.ext (funext fun i ↦ Fin.ext (by
        dsimp; have := (g.1 i).isLt; omega))
      right_inv := fun t ↦ SymArcType.ext fun i ↦ by
        dsimp; rcases t.val_mem i with h | h | h <;> omega }

/-- Active coordinate support `{i : Fin m | t.val i ≠ 0}` of a symbolic arc type. -/
def SymArcType.support {m : ℕ} (t : SymArcType m) : Finset (Fin m) :=
  Finset.univ.filter fun i ↦ t.val i ≠ 0

theorem SymArcType.support_def {m : ℕ} :
    SymArcType.support (m := m) = fun t ↦ Finset.univ.filter fun i ↦ t.val i ≠ 0 := by rfl

@[simp, grind =]
theorem SymArcType.mem_support_iff {m : ℕ} (t : SymArcType m) (i : Fin m) :
    i ∈ t.support ↔ t.val i ≠ 0 := by simp [SymArcType.support]

theorem SymArcType.support_nonempty {m : ℕ} (t : SymArcType m) : t.support.Nonempty :=
  let ⟨i, hi⟩ := t.exists_ne_zero; ⟨i, (t.mem_support_iff i).mpr hi⟩

/-- Coordinate Hamming weight (number of active coordinates) of a symbolic arc type. -/
def SymArcType.weight {m : ℕ} (t : SymArcType m) : ℕ := t.support.card

theorem SymArcType.weight_def {m : ℕ} :
    SymArcType.weight (m := m) = fun t ↦ t.support.card := by rfl

@[simp, grind =]
theorem SymArcType.weight_apply {m : ℕ} (t : SymArcType m) : t.weight = t.support.card := by rfl

theorem SymArcType.one_le_weight {m : ℕ} (t : SymArcType m) : 1 ≤ t.weight :=
  Finset.card_pos.mpr t.support_nonempty

theorem SymArcType.weight_le {m : ℕ} (t : SymArcType m) : t.weight ≤ m := by
  rw [SymArcType.weight_apply]; exact (Finset.card_le_card (Finset.subset_univ _)).trans (by simp)

/-- The class `A_k` of symbolic arc types of coordinate weight `k`. -/
noncomputable def arcTypesOfWeight (m k : ℕ) : Finset (SymArcType m) :=
  Finset.univ.filter fun t ↦ t.weight = k

theorem arcTypesOfWeight_def (m k : ℕ) :
    arcTypesOfWeight m k = Finset.univ.filter fun t ↦ t.weight = k := by rfl

@[simp, grind =]
theorem mem_arcTypesOfWeight_iff {m k : ℕ} (t : SymArcType m) :
    t ∈ arcTypesOfWeight m k ↔ t.support.card = k := by simp [arcTypesOfWeight_def]

/-- Normalize a nonzero sign vector `s : Fin m → ℤ` in `{-1, 0, 1}^m` into `SymArcType m`. -/
def SymArcType.ofVec {m : ℕ} (s : Fin m → ℤ)
    (hs : ∀ i, s i = -1 ∨ s i = 0 ∨ s i = 1) (hne : ∃ i, s i ≠ 0) : SymArcType m :=
  let supp : Finset (Fin m) := Finset.univ.filter fun i ↦ s i ≠ 0
  have hsupp : supp.Nonempty := let ⟨i, hi⟩ := hne; ⟨i, by simp [supp, hi]⟩
  let i₀ : Fin m := supp.min' hsupp
  have hi₀_ne : s i₀ ≠ 0 := (Finset.mem_filter.mp (Finset.min'_mem supp hsupp)).2
  have huniq : ∀ i : Fin m, (∀ j < i, s j = 0) → s i ≠ 0 → i = i₀ := fun i hlt hsi ↦ by
    have hle : i₀ ≤ i := Finset.min'_le supp i (by simp [supp, hsi])
    rcases lt_or_eq_of_le hle with hlt' | heq
    · exact False.elim (hi₀_ne (hlt i₀ hlt'))
    · exact heq.symm
  if h1 : s i₀ = 1 then
    { val := s, val_mem := hs, exists_ne_zero := hne,
      first_eq_one := fun i hlt hsi ↦ by rw [huniq i hlt hsi]; exact h1 }
  else
    { val := fun i ↦ -s i, val_mem := fun i ↦ by rcases hs i with h | h | h <;> omega,
      exists_ne_zero := let ⟨i, hi⟩ := hne; ⟨i, neg_ne_zero.mpr hi⟩,
      first_eq_one := fun i hlt hsi ↦ by
        rw [huniq i (fun j hj ↦ neg_eq_zero.mp (hlt j hj)) (neg_ne_zero.mp hsi)]
        rcases hs i₀ with h | h | h <;> omega }

theorem SymArcType.ofVec_def {m : ℕ} (s : Fin m → ℤ)
    (hs : ∀ i, s i = -1 ∨ s i = 0 ∨ s i = 1) (hne : ∃ i, s i ≠ 0) :
    (SymArcType.ofVec s hs hne).val =
      if s ((Finset.univ.filter fun i ↦ s i ≠ 0).min'
          (let ⟨i, hi⟩ := hne; ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩)) = 1
      then s else fun i ↦ -s i := by
  unfold SymArcType.ofVec; dsimp only; split_ifs <;> rfl

theorem SymArcType.ofVec_val_eq_or_eq_neg {m : ℕ} (s : Fin m → ℤ)
    (hs : ∀ i, s i = -1 ∨ s i = 0 ∨ s i = 1) (hne : ∃ i, s i ≠ 0) :
    (SymArcType.ofVec s hs hne).val = s ∨ (SymArcType.ofVec s hs hne).val = fun i ↦ -s i := by
  rw [SymArcType.ofVec_def]; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]

@[simp, grind =]
theorem SymArcType.support_ofVec {m : ℕ} (s : Fin m → ℤ)
    (hs : ∀ i, s i = -1 ∨ s i = 0 ∨ s i = 1) (hne : ∃ i, s i ≠ 0) :
    (SymArcType.ofVec s hs hne).support = Finset.univ.filter fun i ↦ s i ≠ 0 := by
  ext i; rw [SymArcType.mem_support_iff, Finset.mem_filter, and_iff_right (Finset.mem_univ i)]
  rcases SymArcType.ofVec_val_eq_or_eq_neg s hs hne with h | h <;> simp [congrFun h i]

/-- The singleton symbolic arc type supported on coordinate `{i}`. -/
def SymArcType.single {m : ℕ} (i : Fin m) : SymArcType m where
  val k := if k = i then 1 else 0
  val_mem k := by split_ifs <;> omega
  exists_ne_zero := ⟨i, by simp⟩
  first_eq_one k _ hk := by by_cases hki : k = i <;> simp [hki] at hk ⊢

theorem SymArcType.single_def {m : ℕ} (i : Fin m) :
    (SymArcType.single i).val = fun k ↦ if k = i then 1 else 0 := by rfl

@[simp, grind =]
theorem SymArcType.single_val_apply {m : ℕ} (i k : Fin m) :
    (SymArcType.single i).val k = if k = i then 1 else 0 := by rfl

@[simp]
theorem SymArcType.support_single {m : ℕ} (i : Fin m) :
    (SymArcType.single i).support = {i} := by ext k; simp

theorem SymArcType.single_injective (m : ℕ) :
    Function.Injective (SymArcType.single (m := m)) := fun i j hij ↦ by
  have h := congrArg (fun t ↦ t.val i) hij
  simp only [SymArcType.single_val_apply, ↓reduceIte] at h
  split_ifs at h with heq <;> [exact heq; omega]

theorem mem_arcTypesOfWeight_one_iff {m : ℕ} (t : SymArcType m) :
    t ∈ arcTypesOfWeight m 1 ↔ ∃ i : Fin m, t = SymArcType.single i := by
  refine ⟨fun ht ↦ ?_, fun ⟨i, hi⟩ ↦ by simp [hi]⟩
  obtain ⟨i, hi⟩ := Finset.card_eq_one.mp ((mem_arcTypesOfWeight_iff t).mp ht)
  refine ⟨i, SymArcType.ext fun k ↦ ?_⟩
  by_cases hki : k = i
  · subst hki
    have hzero : ∀ j < k, t.val j = 0 := fun j hj ↦ by
      by_contra hne
      have hjmem : j ∈ t.support := (t.mem_support_iff j).mpr hne
      rw [hi, Finset.mem_singleton] at hjmem; omega
    simp [t.first_eq_one k hzero ((t.mem_support_iff k).mp (by rw [hi]; simp))]
  · have hnot : k ∉ t.support := by rw [hi, Finset.mem_singleton]; exact hki
    rw [t.mem_support_iff, not_not] at hnot; simp [hki, hnot]

/-- There are `m` symbolic arc types of coordinate weight `1`. -/
theorem card_arcTypesOfWeight_one (m : ℕ) : (arcTypesOfWeight m 1).card = m := by
  have heq : arcTypesOfWeight m 1 = Finset.univ.image (SymArcType.single (m := m)) := by
    ext t; rw [mem_arcTypesOfWeight_one_iff, Finset.mem_image]; simp [eq_comm]
  rw [heq, Finset.card_image_of_injective _ (SymArcType.single_injective m), Finset.card_fin]

/-- Weight-`2` symbolic arc type on `{i, j}` (`i < j`) with sign `+1` (`true`) or `-1`. -/
def SymArcType.pair {m : ℕ} {i j : Fin m} (hij : i < j) (b : Bool) : SymArcType m where
  val k := if k = i then 1 else if k = j then (if b then 1 else -1) else 0
  val_mem k := by split_ifs <;> omega
  exists_ne_zero := ⟨i, by simp⟩
  first_eq_one k hlt hk := by
    by_cases hki : k = i
    · simp [hki]
    · by_cases hkj : k = j
      · subst hkj; have hi0 := hlt i hij; simp at hi0
      · simp [hki, hkj] at hk

theorem SymArcType.pair_def {m : ℕ} {i j : Fin m} (hij : i < j) (b : Bool) :
    (SymArcType.pair hij b).val =
      fun k ↦ if k = i then 1 else if k = j then (if b then 1 else -1) else 0 := by rfl

@[simp, grind =]
theorem SymArcType.pair_val_apply {m : ℕ} {i j : Fin m} (hij : i < j) (b : Bool) (k : Fin m) :
    (SymArcType.pair hij b).val k =
      if k = i then 1 else if k = j then (if b then 1 else -1) else 0 := by rfl

@[simp]
theorem SymArcType.support_pair {m : ℕ} {i j : Fin m} (hij : i < j) (b : Bool) :
    (SymArcType.pair hij b).support = {i, j} := by
  ext k; simp only [SymArcType.mem_support_iff, Finset.mem_insert, Finset.mem_singleton,
    SymArcType.pair_val_apply]
  by_cases hki : k = i
  · simp [hki]
  · by_cases hkj : k = j
    · subst hkj; cases b <;> simp [hki]
    · simp [hki, hkj]

theorem SymArcType.pair_mem_arcTypesOfWeight_two {m : ℕ} {i j : Fin m} (hij : i < j) (b : Bool) :
    SymArcType.pair hij b ∈ arcTypesOfWeight m 2 := by
  rw [mem_arcTypesOfWeight_iff, SymArcType.support_pair, Finset.card_pair hij.ne]

private theorem eq_pair_of_support_eq {m : ℕ} {i j : Fin m} (hij : i < j) {t : SymArcType m}
    (hsupp : t.support = {i, j}) :
    t = SymArcType.pair hij true ∨ t = SymArcType.pair hij false := by
  have hi_val : t.val i = 1 := by
    refine t.first_eq_one i (fun l hl ↦ ?_) ((t.mem_support_iff i).mp (by rw [hsupp]; simp))
    by_contra hne
    have hl_mem : l ∈ t.support := (t.mem_support_iff l).mpr hne
    rw [hsupp, Finset.mem_insert, Finset.mem_singleton] at hl_mem
    rcases hl_mem with rfl | rfl <;> omega
  have hj_ne : t.val j ≠ 0 := (t.mem_support_iff j).mp (by rw [hsupp]; simp)
  have hout : ∀ k, k ≠ i → k ≠ j → t.val k = 0 := fun k hki hkj ↦ by
    by_contra hne
    have hk_mem : k ∈ t.support := (t.mem_support_iff k).mpr hne
    rw [hsupp, Finset.mem_insert, Finset.mem_singleton] at hk_mem
    exact hk_mem.elim hki hkj
  have hmk : ∀ (b : Bool) (hb : t.val j = if b then 1 else -1), t = SymArcType.pair hij b :=
    fun b hb ↦ SymArcType.ext fun k ↦ by
      by_cases hki : k = i
      · simp [hki, hi_val]
      · by_cases hkj : k = j
        · subst hkj; simp [hij.ne', hb]
        · simp [hki, hkj, hout k hki hkj]
  rcases t.val_mem j with hj | hj | hj
  · exact Or.inr (hmk false hj)
  · exact False.elim (hj_ne hj)
  · exact Or.inl (hmk true hj)

/-- There are `2 * m.choose 2` symbolic arc types of coordinate weight `2`. -/
theorem card_arcTypesOfWeight_two (m : ℕ) :
    (arcTypesOfWeight m 2).card = 2 * m.choose 2 := by
  have hmaps : ∀ t ∈ arcTypesOfWeight m 2,
      t.support ∈ Finset.powersetCard 2 (Finset.univ : Finset (Fin m)) := fun t ht ↦
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (mem_arcTypesOfWeight_iff t).mp ht⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hpair_fiber : ∀ {a b : Fin m}, a < b →
      ((arcTypesOfWeight m 2).filter fun t ↦ t.support = {a, b}).card = 2 := fun {a b} hlt ↦ by
    have hset : ((arcTypesOfWeight m 2).filter fun t ↦ t.support = {a, b}) =
        {SymArcType.pair hlt true, SymArcType.pair hlt false} := by
      ext t; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun ⟨_, hs⟩ ↦ eq_pair_of_support_eq hlt hs, ?_⟩
      rintro (rfl | rfl) <;>
        exact ⟨SymArcType.pair_mem_arcTypesOfWeight_two hlt _, SymArcType.support_pair hlt _⟩
    have hne : SymArcType.pair hlt true ≠ SymArcType.pair hlt false := fun heq ↦ by
      have h := congrArg (fun t ↦ t.val b) heq; simp [hlt.ne'] at h
    rw [hset, Finset.card_pair hne]
  have hfiber : ∀ S ∈ Finset.powersetCard 2 (Finset.univ : Finset (Fin m)),
      ((arcTypesOfWeight m 2).filter fun t ↦ t.support = S).card = 2 := fun S hS ↦ by
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hS).2
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · exact hpair_fiber hlt
    · rw [Finset.pair_comm]; exact hpair_fiber hgt
  rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul,
    Finset.card_powersetCard, Finset.card_fin, mul_comm]

private def tripleSymArcType (p : Bool × Bool) : SymArcType 3 where
  val := ![1, if p.1 then 1 else -1, if p.2 then 1 else -1]
  val_mem i := by fin_cases i <;> simp <;> split_ifs <;> simp
  exists_ne_zero := ⟨0, by simp⟩
  first_eq_one i hlt _ := by
    fin_cases i
    · rfl
    · exact False.elim (by have h0 := hlt 0 (by decide); simp at h0)
    · exact False.elim (by have h0 := hlt 0 (by decide); simp at h0)

/-- For `m = 3`, there are `13` symbolic arc types (`3 + 6 + 4 = 13`). -/
theorem card_symArcType_three : Fintype.card (SymArcType 3) = 13 := by
  have h33 : (arcTypesOfWeight 3 3).card = 4 := by
    have heq : arcTypesOfWeight 3 3 = Finset.univ.image tripleSymArcType := by
      ext t; rw [mem_arcTypesOfWeight_iff, Finset.mem_image]
      refine ⟨fun hcard ↦ ?_, fun ⟨⟨b₁, b₂⟩, _, ht⟩ ↦ ?_⟩
      · have hu : t.support = Finset.univ :=
          Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simp [hcard])
        have h0 : t.val 0 = 1 := t.first_eq_one 0 (fun j hj ↦ absurd hj (Nat.not_lt_zero j.1))
          ((t.mem_support_iff 0).mp (by rw [hu]; simp))
        have h1_ne : t.val 1 ≠ 0 := (t.mem_support_iff 1).mp (by rw [hu]; simp)
        have h2_ne : t.val 2 ≠ 0 := (t.mem_support_iff 2).mp (by rw [hu]; simp)
        refine ⟨(decide (t.val 1 = 1), decide (t.val 2 = 1)), Finset.mem_univ _,
          SymArcType.ext fun i ↦ ?_⟩
        fin_cases i
        · simp [tripleSymArcType, h0]
        · rcases t.val_mem 1 with h1 | h1 | h1 <;>
            [simp [tripleSymArcType, h1]; exact absurd h1 h1_ne; simp [tripleSymArcType, h1]]
        · rcases t.val_mem 2 with h2 | h2 | h2 <;>
            [simp [tripleSymArcType, h2]; exact absurd h2 h2_ne; simp [tripleSymArcType, h2]]
      · rw [← ht]
        have hu : (tripleSymArcType (b₁, b₂)).support = Finset.univ := by
          ext i; fin_cases i <;> cases b₁ <;> cases b₂ <;> simp [tripleSymArcType]
        simp [hu]
    have hinj : Function.Injective tripleSymArcType := by
      rintro ⟨b₁, b₂⟩ ⟨c₁, c₂⟩ heq
      have h1 := congrArg (fun t ↦ t.val 1) heq; have h2 := congrArg (fun t ↦ t.val 2) heq
      cases b₁ <;> cases c₁ <;> cases b₂ <;> cases c₂ <;> simp [tripleSymArcType] at h1 h2 ⊢
    rw [heq, Finset.card_image_of_injective _ hinj]; decide
  have huniv : (Finset.univ : Finset (SymArcType 3)) =
      arcTypesOfWeight 3 1 ∪ (arcTypesOfWeight 3 2 ∪ arcTypesOfWeight 3 3) := by
    ext t; simp only [Finset.mem_univ, Finset.mem_union, mem_arcTypesOfWeight_iff, true_iff]
    have h1 := t.one_le_weight; have h3 := t.weight_le
    simp only [SymArcType.weight_apply] at h1 h3
    omega
  have hd123 : Disjoint (arcTypesOfWeight 3 1) (arcTypesOfWeight 3 2 ∪ arcTypesOfWeight 3 3) :=
    Finset.disjoint_left.mpr fun t ht1 ht23 ↦ by simp at ht1 ht23; omega
  have hd23 : Disjoint (arcTypesOfWeight 3 2) (arcTypesOfWeight 3 3) :=
    Finset.disjoint_left.mpr fun t ht2 ht3 ↦ by simp at ht2 ht3; omega
  rw [← Finset.card_univ, huniv, Finset.card_union_of_disjoint hd123,
    Finset.card_union_of_disjoint hd23, card_arcTypesOfWeight_one, card_arcTypesOfWeight_two, h33]
  decide

end SymbolicArcTypes

section FlowBridge

/-- Canonical symbolic arc type of an edge `e` under coordinate orientations `O` and a
nowhere-zero `(Fin m → ZMod 2)` edge labeling `f`. -/
noncomputable def edgeSymArcType {V : Type u} (G : SimpleGraph V) {m : ℕ}
    (O : Fin m → Orientation G) (f : G.edgeSet → Fin m → ZMod 2) (hf : ∀ e, f e ≠ 0)
    (e : G.edgeSet) : SymArcType m := by
  classical
  have hdart : ∃ d : G.Dart, d.edge = e.1 := by
    rcases e with ⟨e_val, he⟩
    induction e_val using Sym2.ind with
    | _ u v => exact ⟨⟨(u, v), G.mem_edgeSet.mp he⟩, rfl⟩
  let s : Fin m → ℤ := fun i ↦ if f e i = 0 then 0 else if hdart.choose ∈ O i then 1 else -1
  exact SymArcType.ofVec s (fun i ↦ by dsimp [s]; split_ifs <;> omega) (by
    have hfe : ∃ i, f e i ≠ 0 := by by_contra h0; push Not at h0; exact hf e (funext h0)
    obtain ⟨i, hi⟩ := hfe; refine ⟨i, ?_⟩
    dsimp [s]; split_ifs with h0 hd <;> [exact absurd h0 hi; simp; simp])

theorem edgeSymArcType_def {V : Type u} (G : SimpleGraph V) {m : ℕ}
    (O : Fin m → Orientation G) (f : G.edgeSet → Fin m → ZMod 2) (hf : ∀ e, f e ≠ 0)
    (e : G.edgeSet) :
    (edgeSymArcType G O f hf e).support = Finset.univ.filter fun i ↦ f e i ≠ 0 := by
  unfold edgeSymArcType; dsimp only; rw [SymArcType.support_ofVec]
  ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; split_ifs with h0 <;> simp [h0]

@[grind =]
theorem mem_support_edgeSymArcType_iff {V : Type u} (G : SimpleGraph V) {m : ℕ}
    (O : Fin m → Orientation G) (f : G.edgeSet → Fin m → ZMod 2) (hf : ∀ e, f e ≠ 0)
    (e : G.edgeSet) (i : Fin m) :
    i ∈ (edgeSymArcType G O f hf e).support ↔ f e i ≠ 0 := by
  rw [edgeSymArcType_def, Finset.mem_filter, and_iff_right (Finset.mem_univ i)]

/-- An edge of a nowhere-zero `(Fin m → ZMod 2)`-flow lies in `arcTypesOfWeight m k` iff it
has exactly `k` nonzero coordinates. -/
theorem edgeSymArcType_mem_arcTypesOfWeight_iff {V : Type u} [Finite V] (G : SimpleGraph V)
    {m : ℕ} {O₀ : Orientation G} {f : G.edgeSet → Fin m → ZMod 2}
    (hflow : IsNowhereZeroGroupFlow G (Fin m → ZMod 2) O₀ f)
    (O : Fin m → Orientation G) (e : G.edgeSet) (k : ℕ) :
    edgeSymArcType G O f
        ((isNowhereZeroGroupFlow_iff_isGroupFlow_and_ne_zero G _ O₀ f).mp hflow).2 e ∈
      arcTypesOfWeight m k ↔
        (Finset.univ.filter fun i : Fin m ↦ f e i ≠ 0).card = k := by
  rw [mem_arcTypesOfWeight_iff, edgeSymArcType_def]

end FlowBridge

section SuperpositionTemplates

/-- Flow magnitude assigned to `t : SymArcType m` by signs `ε` and weights `v`. -/
def templateVal {m : ℕ} (ε : Fin m → ℤ) (v : Fin m → ℕ) (t : SymArcType m) : ℕ :=
  (∑ i : Fin m, ε i * (v i : ℤ) * t.val i).natAbs

theorem templateVal_def {m : ℕ} (ε : Fin m → ℤ) (v : Fin m → ℕ) :
    templateVal ε v = fun t ↦ (∑ i : Fin m, ε i * (v i : ℤ) * t.val i).natAbs := by rfl

@[simp, grind =]
theorem templateVal_apply {m : ℕ} (ε : Fin m → ℤ) (v : Fin m → ℕ) (t : SymArcType m) :
    templateVal ε v t = (∑ i : Fin m, ε i * (v i : ℤ) * t.val i).natAbs := by rfl

theorem templateVal_ofVec {m : ℕ} (ε : Fin m → ℤ) (v : Fin m → ℕ) (s : Fin m → ℤ)
    (hs : ∀ i, s i = -1 ∨ s i = 0 ∨ s i = 1) (hne : ∃ i, s i ≠ 0) :
    templateVal ε v (SymArcType.ofVec s hs hne) =
      (∑ i : Fin m, ε i * (v i : ℤ) * s i).natAbs := by
  rw [templateVal_apply]
  rcases SymArcType.ofVec_val_eq_or_eq_neg s hs hne with h | h
  · rw [h]
  · rw [h]
    have hsum : (∑ i : Fin m, ε i * (v i : ℤ) * (-s i)) =
        -(∑ i : Fin m, ε i * (v i : ℤ) * s i) := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsum, Int.natAbs_neg]

/-- A superposition template `(ε, v)` is valid if `ε i ∈ {1, -1}`, `1 ≤ v i`, and
`templateVal ε v t ≠ 0` for every `t : SymArcType m`. -/
def IsValidTemplate (m : ℕ) (ε : Fin m → ℤ) (v : Fin m → ℕ) : Prop :=
  (∀ i, (ε i = 1 ∨ ε i = -1) ∧ 1 ≤ v i) ∧ ∀ t : SymArcType m, templateVal ε v t ≠ 0

theorem isValidTemplate_def (m : ℕ) (ε : Fin m → ℤ) (v : Fin m → ℕ) :
    IsValidTemplate m ε v ↔
      (∀ i, (ε i = 1 ∨ ε i = -1) ∧ 1 ≤ v i) ∧ ∀ t : SymArcType m, templateVal ε v t ≠ 0 :=
  Iff.rfl

@[simp, grind =]
theorem isValidTemplate_iff (m : ℕ) (ε : Fin m → ℤ) (v : Fin m → ℕ) :
    IsValidTemplate m ε v ↔
      (∀ i, (ε i = 1 ∨ ε i = -1) ∧ 1 ≤ v i) ∧ ∀ t : SymArcType m, templateVal ε v t ≠ 0 :=
  Iff.rfl

noncomputable instance instDecidableIsValidTemplate (m : ℕ) (ε : Fin m → ℤ) (v : Fin m → ℕ) :
    Decidable (IsValidTemplate m ε v) := by
  classical rw [isValidTemplate_iff]; infer_instance

/-- An `r`-tuple of valid templates covers all symbolic arc types if every `t` attains `1`. -/
def CoversAllSymArcTypes (m : ℕ) {r : ℕ} (ε : Fin r → Fin m → ℤ)
    (v : Fin r → Fin m → ℕ) : Prop :=
  (∀ j, IsValidTemplate m (ε j) (v j)) ∧ ∀ t : SymArcType m, ∃ j, templateVal (ε j) (v j) t = 1

theorem coversAllSymArcTypes_def (m : ℕ) {r : ℕ} (ε : Fin r → Fin m → ℤ)
    (v : Fin r → Fin m → ℕ) :
    CoversAllSymArcTypes m ε v ↔
      (∀ j, IsValidTemplate m (ε j) (v j)) ∧
        ∀ t : SymArcType m, ∃ j, templateVal (ε j) (v j) t = 1 := Iff.rfl

@[simp, grind =]
theorem coversAllSymArcTypes_iff (m : ℕ) {r : ℕ} (ε : Fin r → Fin m → ℤ)
    (v : Fin r → Fin m → ℕ) :
    CoversAllSymArcTypes m ε v ↔
      (∀ j, IsValidTemplate m (ε j) (v j)) ∧
        ∀ t : SymArcType m, ∃ j, templateVal (ε j) (v j) t = 1 := Iff.rfl

noncomputable instance instDecidableCoversAllSymArcTypes (m r : ℕ) (ε : Fin r → Fin m → ℤ)
    (v : Fin r → Fin m → ℕ) : Decidable (CoversAllSymArcTypes m ε v) := by
  classical rw [coversAllSymArcTypes_iff]; infer_instance

private theorem eps_mul_self {z : ℤ} (hz : z = 1 ∨ z = -1) : z * z = 1 := by
  rcases hz with rfl | rfl <;> rfl

theorem templateVal_single {m : ℕ} {ε : Fin m → ℤ} (hε : ∀ i, ε i = 1 ∨ ε i = -1)
    (v : Fin m → ℕ) (i : Fin m) :
    templateVal ε v (SymArcType.single i) = v i := by
  rw [templateVal_apply]
  have hsum : (∑ k : Fin m, ε k * (v k : ℤ) * (SymArcType.single i).val k) =
      ε i * (v i : ℤ) := by simp [SymArcType.single_val_apply]
  rw [hsum, Int.natAbs_mul]; rcases hε i with h | h <;> simp [h]

private theorem templateVal_pair_cases {m : ℕ} {ε : Fin m → ℤ} {v : Fin m → ℕ}
    (hε : ∀ i, ε i = 1 ∨ ε i = -1) {i j : Fin m} (hij : i < j) :
    (templateVal ε v (SymArcType.pair hij true) = v i + v j ∧
        templateVal ε v (SymArcType.pair hij false) = ((v i : ℤ) - v j).natAbs) ∨
      (templateVal ε v (SymArcType.pair hij true) = ((v i : ℤ) - v j).natAbs ∧
        templateVal ε v (SymArcType.pair hij false) = v i + v j) := by
  have hsum : ∀ b : Bool, (∑ k : Fin m, ε k * (v k : ℤ) * (SymArcType.pair hij b).val k) =
      ε i * (v i : ℤ) + ε j * (v j : ℤ) * (if b then 1 else -1) := fun b ↦ by
    have hsub : (∑ k : Fin m, ε k * (v k : ℤ) * (SymArcType.pair hij b).val k) =
        ∑ k ∈ ({i, j} : Finset (Fin m)), ε k * (v k : ℤ) * (SymArcType.pair hij b).val k := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ ?_).symm
      rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hk; simp [hk.1, hk.2]
    rw [hsub, Finset.sum_pair hij.ne]; simp [hij.ne']
  have ht := hsum true; have hf := hsum false
  simp only [↓reduceIte, Bool.false_eq_true] at ht hf
  rcases hε i with hεi | hεi <;> rcases hε j with hεj | hεj <;>
    [left; right; right; left] <;>
    exact ⟨by rw [templateVal_apply, ht, hεi, hεj]; omega,
           by rw [templateVal_apply, hf, hεi, hεj]; omega⟩

end SuperpositionTemplates

section WeightOneBound

/-- In any valid superposition template, the coordinate weights `v i` are pairwise distinct. -/
theorem IsValidTemplate.injective_weights {m : ℕ} {ε : Fin m → ℤ} {v : Fin m → ℕ}
    (h : IsValidTemplate m ε v) : Function.Injective v := by
  have haux : ∀ {a b : Fin m}, a < b → v a = v b → False := fun {a b} hlt hv ↦ by
    rcases templateVal_pair_cases (fun k ↦ (h.1 k).1) hlt with ⟨_, hB⟩ | ⟨hA, _⟩
    · have h0 := h.2 (SymArcType.pair hlt false); rw [hB, hv] at h0; omega
    · have h0 := h.2 (SymArcType.pair hlt true); rw [hA, hv] at h0; omega
  intro i j hv; by_contra hij
  rcases lt_or_gt_of_ne hij with hlt | hgt <;> [exact haux hlt hv; exact haux hgt hv.symm]

/-- In a valid template, the singleton type on `{i}` gets value `1` iff `v i = 1`. -/
theorem IsValidTemplate.templateVal_single_eq_one_iff {m : ℕ} {ε : Fin m → ℤ} {v : Fin m → ℕ}
    (h : IsValidTemplate m ε v) (i : Fin m) :
    templateVal ε v (SymArcType.single i) = 1 ↔ v i = 1 :=
  by rw [templateVal_single (fun k ↦ (h.1 k).1)]

/-- At most one weight-`1` symbolic arc type receives value `1` in any valid template. -/
theorem IsValidTemplate.card_value_one_weight_one_le_one {m : ℕ} {ε : Fin m → ℤ}
    {v : Fin m → ℕ} (h : IsValidTemplate m ε v) :
    ((arcTypesOfWeight m 1).filter fun t ↦ templateVal ε v t = 1).card ≤ 1 := by
  rw [Finset.card_le_one_iff]
  intro t₁ t₂ ht₁ ht₂
  rw [Finset.mem_filter, mem_arcTypesOfWeight_one_iff] at ht₁ ht₂
  obtain ⟨⟨i₁, rfl⟩, hv₁⟩ := ht₁; obtain ⟨⟨i₂, rfl⟩, hv₂⟩ := ht₂
  rw [h.templateVal_single_eq_one_iff] at hv₁ hv₂
  rw [h.injective_weights (hv₁.trans hv₂.symm)]

/-- Covering all weight-`1` symbolic arc types requires at least `m` templates. -/
theorem CoversAllSymArcTypes.le_of_weight_one {m r : ℕ} {ε : Fin r → Fin m → ℤ}
    {v : Fin r → Fin m → ℕ} (h : CoversAllSymArcTypes m ε v) : m ≤ r := by
  have hsub : arcTypesOfWeight m 1 ⊆ Finset.univ.biUnion
      fun j : Fin r ↦ (arcTypesOfWeight m 1).filter fun t ↦ templateVal (ε j) (v j) t = 1 :=
    fun t ht ↦ let ⟨j, hj⟩ := h.2 t
      Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_filter.mpr ⟨ht, hj⟩⟩
  calc m = (arcTypesOfWeight m 1).card := (card_arcTypesOfWeight_one m).symm
    _ ≤ (Finset.univ.biUnion fun j : Fin r ↦
          (arcTypesOfWeight m 1).filter fun t ↦ templateVal (ε j) (v j) t = 1).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ j : Fin r,
          ((arcTypesOfWeight m 1).filter fun t ↦ templateVal (ε j) (v j) t = 1).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _j : Fin r, 1 := Finset.sum_le_sum fun j _ ↦ (h.1 j).card_value_one_weight_one_le_one
    _ = r := by simp

end WeightOneBound

section DisjointPairsAndWeightTwoBound

/-- Ordered coordinate pairs `(i, j)` whose weights differ by `1` (`v i - v j = 1`). -/
def unitDiffPairs {m : ℕ} (v : Fin m → ℕ) : Finset (Fin m × Fin m) :=
  Finset.univ.filter fun q ↦ (v q.1 : ℤ) - v q.2 = 1

theorem unitDiffPairs_def {m : ℕ} (v : Fin m → ℕ) :
    unitDiffPairs v = Finset.univ.filter fun q ↦ (v q.1 : ℤ) - v q.2 = 1 := by rfl

@[simp, grind =]
theorem mem_unitDiffPairs_iff {m : ℕ} (v : Fin m → ℕ) (q : Fin m × Fin m) :
    q ∈ unitDiffPairs v ↔ (v q.1 : ℤ) - v q.2 = 1 := by simp [unitDiffPairs_def]

private theorem unitDiffPairs_nat_eq {m : ℕ} {v : Fin m → ℕ} {a b : Fin m}
    (h : (a, b) ∈ unitDiffPairs v) : v a = v b + 1 := by
  have h0 : (v a : ℤ) - v b = 1 := (mem_unitDiffPairs_iff v (a, b)).mp h; omega

private theorem three_le_add_weights {m : ℕ} {ε : Fin m → ℤ} {v : Fin m → ℕ}
    (h : IsValidTemplate m ε v) {i j : Fin m} (hij : i ≠ j) : 3 ≤ v i + v j := by
  have h1 := (h.1 i).2; have h2 := (h.1 j).2
  have hne : v i ≠ v j := fun heq ↦ hij (h.injective_weights heq)
  omega

/-- On each `2`-element support `{i, j}`, at most one of the two weight-`2` types can receive
value `1`, so `SymArcType.support` is injective on value-`1` weight-`2` types. -/
theorem IsValidTemplate.support_injOn_value_one_weight_two {m : ℕ} {ε : Fin m → ℤ}
    {v : Fin m → ℕ} (h : IsValidTemplate m ε v) :
    Set.InjOn (SymArcType.support (m := m))
      ((arcTypesOfWeight m 2).filter fun t ↦ templateVal ε v t = 1) := by
  have haux : ∀ {a b : Fin m} (hlt : a < b) {t₁ t₂ : SymArcType m},
      t₁.support = {a, b} → t₂.support = {a, b} →
      templateVal ε v t₁ = 1 → templateVal ε v t₂ = 1 → t₁ = t₂ := by
    intro a b hlt t₁ t₂ hs₁ hs₂ hv₁ hv₂
    have h3 : 3 ≤ v a + v b := three_le_add_weights h hlt.ne
    rcases eq_pair_of_support_eq hlt hs₁ with rfl | rfl <;>
      rcases eq_pair_of_support_eq hlt hs₂ with rfl | rfl <;> try rfl
    · rcases templateVal_pair_cases (fun k ↦ (h.1 k).1) hlt with ⟨hA, hB⟩ | ⟨hA, hB⟩ <;>
        [rw [hA] at hv₁; rw [hB] at hv₂] <;> omega
    · rcases templateVal_pair_cases (fun k ↦ (h.1 k).1) hlt with ⟨hA, hB⟩ | ⟨hA, hB⟩ <;>
        [rw [hA] at hv₂; rw [hB] at hv₁] <;> omega
  intro t₁ ht₁ t₂ ht₂ hsupp
  rw [Finset.mem_coe, Finset.mem_filter] at ht₁ ht₂
  obtain ⟨a, b, hab, hs₁⟩ := Finset.card_eq_two.mp ((mem_arcTypesOfWeight_iff t₁).mp ht₁.1)
  have hs₂ : t₂.support = {a, b} := hsupp.symm.trans hs₁
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · exact haux hlt hs₁ hs₂ ht₁.2 ht₂.2
  · rw [Finset.pair_comm] at hs₁ hs₂; exact haux hgt hs₁ hs₂ ht₁.2 ht₂.2

private theorem diff_unit_of_mem_value_one {m : ℕ} {ε : Fin m → ℤ} {v : Fin m → ℕ}
    (h : IsValidTemplate m ε v) {a b : Fin m} (hlt : a < b) {t : SymArcType m}
    (hs : t.support = {a, b}) (hv1 : templateVal ε v t = 1) :
    ((v a : ℤ) - v b).natAbs = 1 := by
  have h3 := three_le_add_weights h hlt.ne
  rcases eq_pair_of_support_eq hlt hs with rfl | rfl <;>
    rcases templateVal_pair_cases (fun k ↦ (h.1 k).1) hlt with ⟨hA, hB⟩ | ⟨hA, hB⟩ <;>
    first | (rw [hA] at hv1; omega) | (rw [hB] at hv1; omega)

private theorem pair_value_one_of_diff_unit {m : ℕ} {ε : Fin m → ℤ} {v : Fin m → ℕ}
    (h : IsValidTemplate m ε v) {a b : Fin m} (hlt : a < b)
    (hdiff : ((v a : ℤ) - v b).natAbs = 1) :
    ∃ t ∈ (arcTypesOfWeight m 2).filter fun t ↦ templateVal ε v t = 1,
      t.support = {a, b} := by
  rcases templateVal_pair_cases (fun k ↦ (h.1 k).1) hlt with ⟨_, hB⟩ | ⟨hA, _⟩
  · exact ⟨SymArcType.pair hlt false, Finset.mem_filter.mpr
      ⟨SymArcType.pair_mem_arcTypesOfWeight_two hlt false, by rw [hB, hdiff]⟩,
      SymArcType.support_pair hlt false⟩
  · exact ⟨SymArcType.pair hlt true, Finset.mem_filter.mpr
      ⟨SymArcType.pair_mem_arcTypesOfWeight_two hlt true, by rw [hA, hdiff]⟩,
      SymArcType.support_pair hlt true⟩

/-- The number of value-`1` weight-`2` types in a valid template equals
`(unitDiffPairs v).card`. -/
theorem IsValidTemplate.card_value_one_weight_two_eq_card_unitDiffPairs {m : ℕ}
    {ε : Fin m → ℤ} {v : Fin m → ℕ} (h : IsValidTemplate m ε v) :
    ((arcTypesOfWeight m 2).filter fun t ↦ templateVal ε v t = 1).card =
      (unitDiffPairs v).card := by
  let A₂_one := (arcTypesOfWeight m 2).filter fun t ↦ templateVal ε v t = 1
  let pairSet : Fin m × Fin m → Finset (Fin m) := fun q ↦ {q.1, q.2}
  have hinj_pair : Set.InjOn pairSet (unitDiffPairs v) := by
    rintro ⟨i₁, j₁⟩ hq₁ ⟨i₂, j₂⟩ hq₂ heq
    have hq1 := unitDiffPairs_nat_eq (Finset.mem_coe.mp hq₁)
    have hq2 := unitDiffPairs_nat_eq (Finset.mem_coe.mp hq₂)
    have hi₁_mem : i₁ ∈ ({i₂, j₂} : Finset (Fin m)) := by
      have : ({i₁, j₁} : Finset (Fin m)) = {i₂, j₂} := heq; rw [← this]; simp
    rcases Finset.mem_insert.mp hi₁_mem with hi₁_eq | hi₁_eq
    · have hj_val : v j₁ = v j₂ := by rw [hi₁_eq] at hq1; omega
      exact Prod.ext hi₁_eq (h.injective_weights hj_val)
    · rw [Finset.mem_singleton] at hi₁_eq
      have hj₁_ne : j₁ ≠ j₂ := fun heq' ↦ by rw [hi₁_eq, heq'] at hq1; omega
      have hj₁_mem : j₁ ∈ ({i₂, j₂} : Finset (Fin m)) := by
        have : ({i₁, j₁} : Finset (Fin m)) = {i₂, j₂} := heq; rw [← this]; simp
      have hj₁_eq : j₁ = i₂ := by simpa [hj₁_ne] using hj₁_mem
      rw [hi₁_eq, hj₁_eq] at hq1; omega
  have himg : A₂_one.image SymArcType.support = (unitDiffPairs v).image pairSet := by
    ext S; simp only [Finset.mem_image, A₂_one, pairSet]
    refine ⟨?_, ?_⟩
    · rintro ⟨t, ht, rfl⟩
      rw [Finset.mem_filter] at ht
      obtain ⟨a, b, hab, hs⟩ := Finset.card_eq_two.mp ((mem_arcTypesOfWeight_iff t).mp ht.1)
      have hdiff_abs : ((v a : ℤ) - v b).natAbs = 1 := by
        rcases lt_or_gt_of_ne hab with hlt | hgt
        · exact diff_unit_of_mem_value_one h hlt hs ht.2
        · rw [Finset.pair_comm] at hs
          have := diff_unit_of_mem_value_one h hgt hs ht.2; omega
      rcases (by omega : (v a : ℤ) - v b = 1 ∨ (v b : ℤ) - v a = 1) with h1 | h2
      · exact ⟨(a, b), (mem_unitDiffPairs_iff v (a, b)).mpr h1, hs.symm⟩
      · exact ⟨(b, a), (mem_unitDiffPairs_iff v (b, a)).mpr h2,
          (Finset.pair_comm b a).trans hs.symm⟩
    · rintro ⟨⟨i, j⟩, hq, rfl⟩
      have hdiff : (v i : ℤ) - v j = 1 := (mem_unitDiffPairs_iff v (i, j)).mp hq
      have hij : i ≠ j := fun heq ↦ by rw [heq] at hdiff; omega
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · obtain ⟨t, ht, hsupp⟩ := pair_value_one_of_diff_unit h hlt (by omega)
        exact ⟨t, ht, hsupp⟩
      · obtain ⟨t, ht, hsupp⟩ := pair_value_one_of_diff_unit h hgt (by omega)
        exact ⟨t, ht, hsupp.trans (Finset.pair_comm j i)⟩
  calc A₂_one.card = (A₂_one.image SymArcType.support).card :=
        (Finset.card_image_of_injOn h.support_injOn_value_one_weight_two).symm
    _ = ((unitDiffPairs v).image pairSet).card := by rw [himg]
    _ = (unitDiffPairs v).card := Finset.card_image_of_injOn hinj_pair

private theorem unitDiffPairs_ne_of_disjoint {m : ℕ} {v : Fin m → ℕ}
    {a b c d : Fin m} (hd1 : v a = v b + 1) (hd2 : v c = v d + 1)
    (hca : c ≠ a) (hcb : c ≠ b) (hda : d ≠ a) (hdb : d ≠ b) :
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d :=
  ⟨fun h ↦ by rw [h] at hd1; omega, hca.symm, hda.symm, hcb.symm, hdb.symm,
   fun h ↦ by rw [h] at hd2; omega⟩

/-- Any `3` distinct unit-difference pairs for an injective `v : Fin m → ℕ` contain two
disjoint unit-difference pairs on `4` pairwise distinct coordinates. -/
theorem exists_disjoint_unitDiffPairs {m : ℕ} {v : Fin m → ℕ} (hv : Function.Injective v)
    (hcard : 3 ≤ (unitDiffPairs v).card) :
    4 ≤ m ∧ ∃ i₁ i₂ j₁ j₂ : Fin m,
      i₁ ≠ i₂ ∧ i₁ ≠ j₁ ∧ i₁ ≠ j₂ ∧ i₂ ≠ j₁ ∧ i₂ ≠ j₂ ∧ j₁ ≠ j₂ ∧
        (v i₁ : ℤ) - v i₂ = 1 ∧ (v j₁ : ℤ) - v j₂ = 1 := by
  obtain ⟨⟨a, b⟩, hab_mem⟩ := Finset.card_pos.mp (by omega : 0 < (unitDiffPairs v).card)
  have hab_diff : v a = v b + 1 := unitDiffPairs_nat_eq hab_mem
  have herase : 1 < ((unitDiffPairs v).erase (a, b)).card := by
    rw [Finset.card_erase_of_mem hab_mem]; omega
  obtain ⟨⟨x₁, y₁⟩, hq₁, ⟨x₂, y₂⟩, hq₂, hq₁₂⟩ := Finset.one_lt_card.mp herase
  rw [Finset.mem_erase] at hq₁ hq₂
  rcases hq₁ with ⟨hne₁, hmem₁⟩; rcases hq₂ with ⟨hne₂, hmem₂⟩
  have hd₁ : v x₁ = v y₁ + 1 := unitDiffPairs_nat_eq hmem₁
  have hd₂ : v x₂ = v y₂ + 1 := unitDiffPairs_nat_eq hmem₂
  have hx₁_a : x₁ ≠ a := fun h ↦
    hne₁ (Prod.ext h (hv (Nat.add_right_cancel (by rw [← hd₁, ← hab_diff, h]))))
  have hy₁_b : y₁ ≠ b := fun h ↦ hne₁ (Prod.ext (hv (by rw [hd₁, hab_diff, h])) h)
  have hx₂_a : x₂ ≠ a := fun h ↦
    hne₂ (Prod.ext h (hv (Nat.add_right_cancel (by rw [← hd₂, ← hab_diff, h]))))
  have hy₂_b : y₂ ≠ b := fun h ↦ hne₂ (Prod.ext (hv (by rw [hd₂, hab_diff, h])) h)
  have hstep : ∀ {p₁ q₁ p₂ q₂ : Fin m}, v p₁ = v q₁ + 1 → v p₂ = v q₂ + 1 →
      q₁ = a → p₂ = b →
      p₁ ≠ q₁ ∧ p₁ ≠ p₂ ∧ p₁ ≠ q₂ ∧ q₁ ≠ p₂ ∧ q₁ ≠ q₂ ∧ p₂ ≠ q₂ := by
    intro p₁ q₁ p₂ q₂ hp₁ hp₂ hq1 hp2
    have hvp₁ : v p₁ = v a + 1 := by rw [hp₁, hq1]
    have hvq₂ : v b = v q₂ + 1 := by rw [← hp2, hp₂]
    exact unitDiffPairs_ne_of_disjoint hp₁ hp₂
      (fun h ↦ by have := congrArg v h; rw [hp2] at this; omega)
      (fun h ↦ by have := congrArg v h; rw [hq1, hp2] at this; omega)
      (fun h ↦ by have := congrArg v h; omega)
      (fun h ↦ by have := congrArg v h; rw [hq1] at this; omega)
  have hex : ∃ i₁ i₂ j₁ j₂ : Fin m,
      i₁ ≠ i₂ ∧ i₁ ≠ j₁ ∧ i₁ ≠ j₂ ∧ i₂ ≠ j₁ ∧ i₂ ≠ j₂ ∧ j₁ ≠ j₂ ∧
        (v i₁ : ℤ) - v i₂ = 1 ∧ (v j₁ : ℤ) - v j₂ = 1 := by
    by_cases h1 : y₁ ≠ a ∧ x₁ ≠ b
    · obtain ⟨h12, h13, h14, h23, h24, h34⟩ :=
        unitDiffPairs_ne_of_disjoint hab_diff hd₁ hx₁_a h1.2 h1.1 hy₁_b
      exact ⟨a, b, x₁, y₁, h12, h13, h14, h23, h24, h34, by omega, by omega⟩
    · by_cases h2 : y₂ ≠ a ∧ x₂ ≠ b
      · obtain ⟨h12, h13, h14, h23, h24, h34⟩ :=
          unitDiffPairs_ne_of_disjoint hab_diff hd₂ hx₂_a h2.2 h2.1 hy₂_b
        exact ⟨a, b, x₂, y₂, h12, h13, h14, h23, h24, h34, by omega, by omega⟩
      · have hor₁ : y₁ = a ∨ x₁ = b := by tauto
        have hor₂ : y₂ = a ∨ x₂ = b := by tauto
        rcases hor₁ with h₁_eq | h₁_eq <;> rcases hor₂ with h₂_eq | h₂_eq
        · exact False.elim (hq₁₂ (Prod.ext
            (hv (by rw [hd₁, hd₂, h₁_eq, h₂_eq])) (h₁_eq.trans h₂_eq.symm)))
        · obtain ⟨h12, h13, h14, h23, h24, h34⟩ := hstep hd₁ hd₂ h₁_eq h₂_eq
          exact ⟨x₁, y₁, x₂, y₂, h12, h13, h14, h23, h24, h34, by omega, by omega⟩
        · obtain ⟨h12, h13, h14, h23, h24, h34⟩ := hstep hd₂ hd₁ h₂_eq h₁_eq
          exact ⟨x₂, y₂, x₁, y₁, h12, h13, h14, h23, h24, h34, by omega, by omega⟩
        · exact False.elim (hq₁₂ (Prod.ext (h₁_eq.trans h₂_eq.symm)
            (hv (Nat.add_right_cancel (by rw [← hd₁, ← hd₂, h₁_eq, h₂_eq])))))
  obtain ⟨i₁, i₂, j₁, j₂, h12, h13, h14, h23, h24, h34, h12d, h34d⟩ := hex
  have hm : 4 ≤ m := by
    calc 4 = ({i₁, i₂, j₁, j₂} : Finset (Fin m)).card := by simp [h12, h13, h14, h23, h24, h34]
      _ ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = m := Finset.card_fin m
  exact ⟨hm, i₁, i₂, j₁, j₂, h12, h13, h14, h23, h24, h34, h12d, h34d⟩

/-- Four pairwise distinct coordinates `i₁, i₂, j₁, j₂` with `v i₁ - v i₂ = 1 = v j₁ - v j₂`
produce a weight-`4` symbolic arc type with `templateVal ε v t = 0`. -/
theorem exists_arcTypesOfWeight_four_templateVal_eq_zero {m : ℕ} {ε : Fin m → ℤ}
    {v : Fin m → ℕ} (hε : ∀ k, ε k = 1 ∨ ε k = -1) {i₁ i₂ j₁ j₂ : Fin m}
    (h12 : i₁ ≠ i₂) (h13 : i₁ ≠ j₁) (h14 : i₁ ≠ j₂) (h23 : i₂ ≠ j₁) (h24 : i₂ ≠ j₂)
    (h34 : j₁ ≠ j₂) (hd₁ : (v i₁ : ℤ) - v i₂ = 1) (hd₂ : (v j₁ : ℤ) - v j₂ = 1) :
    ∃ t ∈ arcTypesOfWeight m 4, templateVal ε v t = 0 := by
  let s : Fin m → ℤ := fun k ↦ if k = i₁ then ε i₁ else if k = i₂ then -ε i₂ else
    if k = j₁ then -ε j₁ else if k = j₂ then ε j₂ else 0
  have hs : ∀ k, s k = -1 ∨ s k = 0 ∨ s k = 1 := fun k ↦ by
    dsimp [s]; split_ifs <;> [rcases hε i₁ with h | h; rcases hε i₂ with h | h;
      rcases hε j₁ with h | h; rcases hε j₂ with h | h; exact Or.inr (Or.inl rfl)] <;> omega
  have hne : ∃ k, s k ≠ 0 := ⟨i₁, by dsimp [s]; rcases hε i₁ with h | h <;> simp [h]⟩
  have hsupp : (Finset.univ.filter fun k ↦ s k ≠ 0) = {i₁, i₂, j₁, j₂} := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, s]
    by_cases hk1 : k = i₁; · subst hk1; rcases hε k with h | h <;> simp [h]
    · by_cases hk2 : k = i₂; · subst hk2; rcases hε k with h | h <;> simp [hk1, h]
      · by_cases hk3 : k = j₁; · subst hk3; rcases hε k with h | h <;> simp [hk1, hk2, h]
        · by_cases hk4 : k = j₂
          · subst hk4; rcases hε k with h | h <;> simp [hk1, hk2, hk3, h]
          · simp [hk1, hk2, hk3, hk4]
  refine ⟨SymArcType.ofVec s hs hne, ?_, ?_⟩
  · rw [mem_arcTypesOfWeight_iff, SymArcType.support_ofVec, hsupp]
    simp [h12, h13, h14, h23, h24, h34]
  · rw [templateVal_ofVec]
    have hsub : (∑ k : Fin m, ε k * (v k : ℤ) * s k) =
        ∑ k ∈ ({i₁, i₂, j₁, j₂} : Finset (Fin m)), ε k * (v k : ℤ) * s k := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ ?_).symm
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      simp [s, hk.1, hk.2.1, hk.2.2.1, hk.2.2.2]
    rw [hsub]; simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, not_or,
      h12, h13, h14, h23, h24, h34, not_false_eq_true, and_self, Finset.sum_singleton]
    have hmul : ∀ (a : Fin m) (sg : ℤ), (sg = 1 ∨ sg = -1) →
        ε a * (v a : ℤ) * (sg * ε a) = sg * (v a : ℤ) := fun a sg _ ↦ by
      calc ε a * (v a : ℤ) * (sg * ε a) = sg * ((ε a * ε a) * (v a : ℤ)) := by ring
        _ = sg * (v a : ℤ) := by rw [eps_mul_self (hε a), one_mul]
    have hv1 : ε i₁ * (v i₁ : ℤ) * s i₁ = v i₁ := by
      dsimp [s]; simp only [↓reduceIte]
      simpa using hmul i₁ 1 (Or.inl rfl)
    have hv2 : ε i₂ * (v i₂ : ℤ) * s i₂ = -(v i₂ : ℤ) := by
      dsimp [s]; simp only [h12.symm, ↓reduceIte]
      simpa [neg_one_mul] using hmul i₂ (-1) (Or.inr rfl)
    have hv3 : ε j₁ * (v j₁ : ℤ) * s j₁ = -(v j₁ : ℤ) := by
      dsimp [s]; simp only [h13.symm, h23.symm, ↓reduceIte]
      simpa [neg_one_mul] using hmul j₁ (-1) (Or.inr rfl)
    have hv4 : ε j₂ * (v j₂ : ℤ) * s j₂ = v j₂ := by
      dsimp [s]; simp only [h14.symm, h24.symm, h34.symm, ↓reduceIte]
      simpa using hmul j₂ 1 (Or.inl rfl)
    rw [hv1, hv2, hv3, hv4]
    have hzero : (v i₁ : ℤ) + (-(v i₂ : ℤ) + (-(v j₁ : ℤ) + (v j₂ : ℤ))) = 0 := by omega
    simp [hzero]

/-- At most `2` weight-`2` symbolic arc types can receive value `1` in any valid template. -/
theorem IsValidTemplate.card_value_one_weight_two_le_two {m : ℕ} {ε : Fin m → ℤ}
    {v : Fin m → ℕ} (h : IsValidTemplate m ε v) :
    ((arcTypesOfWeight m 2).filter fun t ↦ templateVal ε v t = 1).card ≤ 2 := by
  by_contra! hgt
  rw [h.card_value_one_weight_two_eq_card_unitDiffPairs] at hgt
  obtain ⟨_, i₁, i₂, j₁, j₂, h12, h13, h14, h23, h24, h34, hd₁, hd₂⟩ :=
    exists_disjoint_unitDiffPairs h.injective_weights hgt
  obtain ⟨t, _, ht0⟩ := exists_arcTypesOfWeight_four_templateVal_eq_zero
    (fun k ↦ (h.1 k).1) h12 h13 h14 h23 h24 h34 hd₁ hd₂
  exact h.2 t ht0

/-- Covering all weight-`2` symbolic arc types requires at least `m.choose 2` templates. -/
theorem CoversAllSymArcTypes.choose_two_le {m r : ℕ} {ε : Fin r → Fin m → ℤ}
    {v : Fin r → Fin m → ℕ} (h : CoversAllSymArcTypes m ε v) : m.choose 2 ≤ r := by
  have hsub : arcTypesOfWeight m 2 ⊆ Finset.univ.biUnion
      fun j : Fin r ↦ (arcTypesOfWeight m 2).filter fun t ↦ templateVal (ε j) (v j) t = 1 :=
    fun t ht ↦ let ⟨j, hj⟩ := h.2 t
      Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_filter.mpr ⟨ht, hj⟩⟩
  have hbound : 2 * m.choose 2 ≤ 2 * r := by
    calc 2 * m.choose 2 = (arcTypesOfWeight m 2).card := (card_arcTypesOfWeight_two m).symm
      _ ≤ (Finset.univ.biUnion fun j : Fin r ↦
            (arcTypesOfWeight m 2).filter fun t ↦ templateVal (ε j) (v j) t = 1).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ j : Fin r,
            ((arcTypesOfWeight m 2).filter fun t ↦ templateVal (ε j) (v j) t = 1).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _j : Fin r, 2 := Finset.sum_le_sum fun j _ ↦ (h.1 j).card_value_one_weight_two_le_two
      _ = 2 * r := by simp [mul_comm]
  omega

/-- Any universal template family of size `r < 5` forces `m ≤ 3`. -/
theorem CoversAllSymArcTypes.le_three_of_lt_five {m r : ℕ} {ε : Fin r → Fin m → ℤ}
    {v : Fin r → Fin m → ℕ} (h : CoversAllSymArcTypes m ε v) (hr : r < 5) : m ≤ 3 := by
  by_contra! hm
  have h6 : (4 : ℕ).choose 2 ≤ m.choose 2 := Nat.choose_le_choose 2 hm
  have hchoose := h.choose_two_le
  have h42 : (4 : ℕ).choose 2 = 6 := by decide
  omega

end DisjointPairsAndWeightTwoBound

section OptimalityForThreeAndTwo

/-- For `m = 3`, a valid template with `1 ∈ range v` gives value `1` to at most `1` weight-`2`
type (`1 + 2 - 3 = 0` obstruction on weight `3`). -/
theorem IsValidTemplate.card_value_one_weight_two_le_one_of_exists_eq_one
    {ε : Fin 3 → ℤ} {v : Fin 3 → ℕ} (h : IsValidTemplate 3 ε v) (h1 : ∃ i, v i = 1) :
    ((arcTypesOfWeight 3 2).filter fun t ↦ templateVal ε v t = 1).card ≤ 1 := by
  by_contra! hgt
  rw [h.card_value_one_weight_two_eq_card_unitDiffPairs] at hgt
  obtain ⟨⟨x₁, y₁⟩, hq₁, ⟨x₂, y₂⟩, hq₂, hq₁₂⟩ := Finset.one_lt_card.mp hgt
  have hd₁ : v x₁ = v y₁ + 1 := unitDiffPairs_nat_eq hq₁
  have hd₂ : v x₂ = v y₂ + 1 := unitDiffPairs_nat_eq hq₂
  have hx₁₂ : x₁ ≠ x₂ := fun heq ↦ by
    have h1 : v y₁ + 1 = v y₂ + 1 := by rw [← hd₁, ← hd₂, heq]
    exact hq₁₂ (Prod.ext heq (h.injective_weights (Nat.add_right_cancel h1)))
  have hy₁₂ : y₁ ≠ y₂ := fun heq ↦ by
    have h1 : v x₁ = v x₂ := by rw [hd₁, hd₂, heq]
    exact hq₁₂ (Prod.ext (h.injective_weights h1) heq)
  have hchain : ∃ a b c : Fin 3, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      v b = v a + 1 ∧ v c = v a + 2 := by
    have hmeet : y₁ = x₂ ∨ x₁ = y₂ := by
      fin_cases x₁ <;> fin_cases y₁ <;> fin_cases x₂ <;> fin_cases y₂ <;> simp_all
    rcases hmeet with rfl | rfl
    · refine ⟨y₂, y₁, x₁, hy₁₂.symm, ?_, ?_, by omega, by omega⟩ <;>
        (intro heq; subst heq; omega)
    · refine ⟨y₁, x₁, x₂, ?_, ?_, hx₁₂, by omega, by omega⟩ <;>
        (intro heq; subst heq; omega)
  obtain ⟨a, b, c, hab, hac, hbc, hvb, hvc⟩ := hchain; obtain ⟨i₀, hi₀⟩ := h1
  have huniv : ({a, b, c} : Finset (Fin 3)) = Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simp [hab, hac, hbc])
  have hi₀_mem : i₀ ∈ ({a, b, c} : Finset (Fin 3)) := by rw [huniv]; simp
  have hva_ge := (h.1 a).2
  have hva : v a = 1 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi₀_mem
    rcases hi₀_mem with rfl | rfl | rfl <;> omega
  let s : Fin 3 → ℤ := fun k ↦ if k = a then ε a else if k = b then ε b else -ε c
  have hs : ∀ k, s k = -1 ∨ s k = 0 ∨ s k = 1 := fun k ↦ by
    dsimp [s]; split_ifs <;> [rcases (h.1 a).1 with hε | hε;
      rcases (h.1 b).1 with hε | hε; rcases (h.1 c).1 with hε | hε] <;> omega
  have hne : ∃ k, s k ≠ 0 := ⟨a, by dsimp [s]; rcases (h.1 a).1 with hε | hε <;> simp [hε]⟩
  refine h.2 (SymArcType.ofVec s hs hne) ?_
  rw [templateVal_ofVec, ← huniv]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, not_or,
    hab, hac, hbc, not_false_eq_true, and_self, Finset.sum_singleton]
  have h1a : ε a * (v a : ℤ) * s a = v a := by
    dsimp [s]; simp only [↓reduceIte]
    calc ε a * (v a : ℤ) * ε a = (ε a * ε a) * (v a : ℤ) := by ring
      _ = v a := by rw [eps_mul_self (h.1 a).1, one_mul]
  have h1b : ε b * (v b : ℤ) * s b = v b := by
    dsimp [s]; simp only [hab.symm, ↓reduceIte]
    calc ε b * (v b : ℤ) * ε b = (ε b * ε b) * (v b : ℤ) := by ring
      _ = v b := by rw [eps_mul_self (h.1 b).1, one_mul]
  have h1c : ε c * (v c : ℤ) * s c = -(v c : ℤ) := by
    dsimp [s]; simp only [hac.symm, hbc.symm, ↓reduceIte]
    calc ε c * (v c : ℤ) * (-ε c) = -(ε c * ε c) * (v c : ℤ) := by ring
      _ = -(v c : ℤ) := by rw [eps_mul_self (h.1 c).1, neg_one_mul]
  rw [h1a, h1b, h1c]
  have hzero : (v a : ℤ) + ((v b : ℤ) + -(v c : ℤ)) = 0 := by omega
  simp [hzero]

/-- Covering all symbolic arc types for `m = 3` requires at least `5` valid templates. -/
theorem CoversAllSymArcTypes.five_le_three {r : ℕ} {ε : Fin r → Fin 3 → ℤ}
    {v : Fin r → Fin 3 → ℕ} (h : CoversAllSymArcTypes 3 ε v) : 5 ≤ r := by
  let idx : Fin 3 → Fin r := fun i ↦ (h.2 (SymArcType.single i)).choose
  have hidx_val : ∀ i : Fin 3, v (idx i) i = 1 := fun i ↦
    ((h.1 (idx i)).templateVal_single_eq_one_iff i).mp (h.2 (SymArcType.single i)).choose_spec
  have hidx_inj : Function.Injective idx := fun i₁ i₂ heq ↦
    (h.1 (idx i₁)).injective_weights ((hidx_val i₁).trans (by rw [heq]; exact (hidx_val i₂).symm))
  let S₁ : Finset (Fin r) := Finset.univ.image idx
  let S₂ : Finset (Fin r) := Finset.univ \ S₁
  have hS₁_card : S₁.card = 3 := by
    rw [Finset.card_image_of_injective _ hidx_inj, Finset.card_fin]
  have huniv_split : S₁ ∪ S₂ = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ _)
  have hdisj : Disjoint S₁ S₂ := disjoint_sdiff_self_right
  have hr_eq : r = 3 + S₂.card := by
    have hc := congrArg Finset.card huniv_split
    rw [Finset.card_union_of_disjoint hdisj, hS₁_card, Finset.card_fin] at hc; exact hc.symm
  have hsub : arcTypesOfWeight 3 2 ⊆ Finset.univ.biUnion
      fun j : Fin r ↦ (arcTypesOfWeight 3 2).filter fun t ↦ templateVal (ε j) (v j) t = 1 :=
    fun t ht ↦ let ⟨j, hj⟩ := h.2 t
      Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_filter.mpr ⟨ht, hj⟩⟩
  have hsum_bound : 6 ≤ 3 + 2 * S₂.card := by
    calc 6 = 2 * (3 : ℕ).choose 2 := by decide
      _ = (arcTypesOfWeight 3 2).card := (card_arcTypesOfWeight_two 3).symm
      _ ≤ (Finset.univ.biUnion fun j : Fin r ↦
            (arcTypesOfWeight 3 2).filter fun t ↦ templateVal (ε j) (v j) t = 1).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ j : Fin r,
            ((arcTypesOfWeight 3 2).filter fun t ↦ templateVal (ε j) (v j) t = 1).card :=
          Finset.card_biUnion_le
      _ = (∑ j ∈ S₁,
            ((arcTypesOfWeight 3 2).filter fun t ↦ templateVal (ε j) (v j) t = 1).card) +
          (∑ j ∈ S₂,
            ((arcTypesOfWeight 3 2).filter fun t ↦ templateVal (ε j) (v j) t = 1).card) :=
          by rw [← huniv_split, Finset.sum_union hdisj]
      _ ≤ (∑ _j ∈ S₁, 1) + (∑ _j ∈ S₂, 2) := by
          refine add_le_add (Finset.sum_le_sum fun j hj ↦ ?_)
            (Finset.sum_le_sum fun j _ ↦ (h.1 j).card_value_one_weight_two_le_two)
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hj
          exact (h.1 (idx i)).card_value_one_weight_two_le_one_of_exists_eq_one ⟨i, hidx_val i⟩
      _ = 3 + 2 * S₂.card := by simp [hS₁_card, mul_comm]
  omega

/-- Coordinate sign vectors of the `5`-orientation `(ℤ/2ℤ)³` superposition construction. -/
def baratBlazsikSigns : Fin 5 → Fin 3 → ℤ :=
  ![![1, 1, 1], ![1, 1, 1], ![1, 1, -1], ![1, -1, 1], ![1, -1, 1]]

theorem baratBlazsikSigns_def :
    baratBlazsikSigns = ![![1, 1, 1], ![1, 1, 1], ![1, 1, -1], ![1, -1, 1], ![1, -1, 1]] := by
  rfl

@[simp, grind =]
theorem baratBlazsikSigns_apply (j : Fin 5) (i : Fin 3) :
    baratBlazsikSigns j i =
      (![![1, 1, 1], ![1, 1, 1], ![1, 1, -1], ![1, -1, 1], ![1, -1, 1]] :
        Fin 5 → Fin 3 → ℤ) j i := by rfl

/-- Coordinate weight vectors of the `5`-orientation `(ℤ/2ℤ)³` superposition construction. -/
def baratBlazsikWeights : Fin 5 → Fin 3 → ℕ :=
  ![![1, 2, 4], ![4, 2, 3], ![4, 2, 3], ![2, 1, 4], ![2, 4, 1]]

theorem baratBlazsikWeights_def :
    baratBlazsikWeights = ![![1, 2, 4], ![4, 2, 3], ![4, 2, 3], ![2, 1, 4], ![2, 4, 1]] := by
  rfl

@[simp, grind =]
theorem baratBlazsikWeights_apply (j : Fin 5) (i : Fin 3) :
    baratBlazsikWeights j i =
      (![![1, 2, 4], ![4, 2, 3], ![4, 2, 3], ![2, 1, 4], ![2, 4, 1]] :
        Fin 5 → Fin 3 → ℕ) j i := by rfl

/-- The `5` superposition templates `((1,2,4), (4,2,3), (4,2,3), (2,1,4), (2,4,1))` form a valid
universal covering family for `SymArcType 3`. -/
theorem coversAllSymArcTypes_baratBlazsik :
    CoversAllSymArcTypes 3 baratBlazsikSigns baratBlazsikWeights := by
  rw [coversAllSymArcTypes_iff]
  refine ⟨fun j ↦ ?_, fun t ↦ ?_⟩
  · rw [isValidTemplate_iff]
    refine ⟨fun i ↦ by fin_cases j <;> fin_cases i <;> simp, fun t ↦ ?_⟩
    obtain ⟨i₀, hi₀⟩ := t.exists_ne_zero
    fin_cases j <;> fin_cases i₀ <;>
      rcases t.val_mem 0 with h0 | h0 | h0 <;>
      rcases t.val_mem 1 with h1 | h1 | h1 <;>
      rcases t.val_mem 2 with h2 | h2 | h2 <;>
      simp [templateVal_apply, Fin.sum_univ_three, h0, h1, h2] at hi₀ ⊢
  · simp only [Fin.exists_fin_succ, Fin.exists_fin_zero, or_false]
    obtain ⟨i₀, hi₀⟩ := t.exists_ne_zero
    fin_cases i₀ <;>
      rcases t.val_mem 0 with h0 | h0 | h0 <;>
      rcases t.val_mem 1 with h1 | h1 | h1 <;>
      rcases t.val_mem 2 with h2 | h2 | h2 <;>
      simp [templateVal_apply, Fin.sum_univ_three, h0, h1, h2] at hi₀ ⊢

/-- Sharpness for `m = 3`: there exists a universal covering family of `5` templates. -/
theorem exists_coversAllSymArcTypes_three_five :
    ∃ (ε : Fin 5 → Fin 3 → ℤ) (v : Fin 5 → Fin 3 → ℕ), CoversAllSymArcTypes 3 ε v :=
  ⟨baratBlazsikSigns, baratBlazsikWeights, coversAllSymArcTypes_baratBlazsik⟩

/-- Sharpness for `m = 3`: no `4` valid templates cover all `13` symbolic arc types. -/
theorem not_exists_coversAllSymArcTypes_three_four :
    ¬ ∃ (ε : Fin 4 → Fin 3 → ℤ) (v : Fin 4 → Fin 3 → ℕ), CoversAllSymArcTypes 3 ε v := by
  rintro ⟨_, _, h⟩; have h5 := h.five_le_three; omega

/-- Sharpness for `m = 2`: `2` valid templates (`(1, 2)` and `(2, 1)`) cover `(ℤ/2ℤ)²`. -/
theorem exists_coversAllSymArcTypes_two_two :
    ∃ (ε : Fin 2 → Fin 2 → ℤ) (v : Fin 2 → Fin 2 → ℕ), CoversAllSymArcTypes 2 ε v := by
  refine ⟨![![1, 1], ![1, -1]], ![![1, 2], ![2, 1]], ?_⟩
  rw [coversAllSymArcTypes_iff]
  refine ⟨fun j ↦ ?_, fun t ↦ ?_⟩
  · rw [isValidTemplate_iff]
    refine ⟨fun i ↦ by fin_cases j <;> fin_cases i <;> simp, fun t ↦ ?_⟩
    obtain ⟨i₀, hi₀⟩ := t.exists_ne_zero
    fin_cases j <;> fin_cases i₀ <;>
      rcases t.val_mem 0 with h0 | h0 | h0 <;>
      rcases t.val_mem 1 with h1 | h1 | h1 <;>
      simp [templateVal_apply, Fin.sum_univ_two, h0, h1] at hi₀ ⊢
  · simp only [Fin.exists_fin_two]
    obtain ⟨i₀, hi₀⟩ := t.exists_ne_zero
    fin_cases i₀ <;>
      rcases t.val_mem 0 with h0 | h0 | h0 <;>
      rcases t.val_mem 1 with h1 | h1 | h1 <;>
      simp [templateVal_apply, Fin.sum_univ_two, h0, h1] at hi₀ ⊢

/-- Sharpness for `m = 2`: a single template cannot cover all symbolic arc types of `(ℤ/2ℤ)²`. -/
theorem not_exists_coversAllSymArcTypes_two_one :
    ¬ ∃ (ε : Fin 1 → Fin 2 → ℤ) (v : Fin 1 → Fin 2 → ℕ), CoversAllSymArcTypes 2 ε v := by
  rintro ⟨_, _, h⟩; have h2 := h.le_of_weight_one; omega

end OptimalityForThreeAndTwo

end Papers.arxiv_2305_19050
