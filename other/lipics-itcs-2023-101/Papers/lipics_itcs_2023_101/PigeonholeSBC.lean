module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emre Yolcu and Marijn J. H. Heule,
   "Exponential Separations Using Guarded Extension Variables", lipics-itcs-2023-101, DOI:
   https://doi.org/10.4230/LIPIcs.ITCS.2023.101. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_itcs_2023_101.Pigeonhole
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polynomial-Size `SBC⁻` Proofs of the Pigeonhole Principle (Lemma 49)

Formalization of Section 7 (**Lemma 49**) of Yolcu and Heule, *Exponential Separations Using
Guarded Extension Variables*, LIPIcs ITCS 2023: explicit polynomial-size `SBC⁻` proofs of `PHP_n`.

## Main definitions

* `sbcClause`: the set-blocked clause `C_{i, j, k}` (Section 7).
* `sbcLayer`: the layer `Λ_i` of set-blocked clauses for level `i`.

## Main results

* `isSetBlocked_sbcClause`: each `C_{i, j, k} ∈ Λ_i` is set-blocked for
  `L = {¬p_{i, k}, ¬p_{j, i}, p_{i, i}, p_{j, k}}` with respect to `Ψ_{i-1} ∪ Λ_i'`.
* `lemma49_sizeSBCMinus_PHP_le`: Lemma 49 (`size_{SBC⁻}(PHP_n) ≤ 14 * n^4 + 4` for all `n ≥ 1`).
-/

public section

namespace Papers.lipics_itcs_2023_101

open Cslib.Logic.PL

/-- The set-blocked clause `C_{i, j, k}` of Lemma 49 (Section 7) for `0 ≤ i < j ≤ n` and
`0 ≤ i < k < n`. -/
def sbcClause (n : ℕ) (i : Fin n) (j : Fin (n + 1)) (k : Fin n) (_hij : i.1 < j.1)
    (hik : i.1 < k.1) : Clause ℕ :=
  let S : LitSet ℕ :=
    {(phpVar n i.castSucc k, false), (phpVar n j i, false)} ∪
    ((Finset.univ.erase i.castSucc).image fun ℓ => (phpVar n ℓ k, true)) ∪
    ((Finset.univ.erase j).image fun ℓ => (phpVar n ℓ i, true))
  ⟨S, by
    rintro ⟨⟨v, b⟩, h1, h2⟩
    have hmem : ∀ l ∈ S,
        (l.2 = false ∧ (l.1 = phpVar n i.castSucc k ∨ l.1 = phpVar n j i)) ∨
        (l.2 = true ∧ ((∃ ℓ : Fin (n + 1), ℓ ≠ i.castSucc ∧ l.1 = phpVar n ℓ k) ∨
          (∃ ℓ : Fin (n + 1), ℓ ≠ j ∧ l.1 = phpVar n ℓ i))) := by
      intro l hl
      simp only [S, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
        Finset.mem_erase, Finset.mem_univ, and_true] at hl
      rcases hl with ((rfl | rfl) | ⟨ℓ, hℓ, rfl⟩) | ⟨ℓ, hℓ, rfl⟩
      · exact Or.inl ⟨rfl, Or.inl rfl⟩
      · exact Or.inl ⟨rfl, Or.inr rfl⟩
      · exact Or.inr ⟨rfl, Or.inl ⟨ℓ, hℓ, rfl⟩⟩
      · exact Or.inr ⟨rfl, Or.inr ⟨ℓ, hℓ, rfl⟩⟩
    have hcontra : ∀ (u : ℕ),
        (u = phpVar n i.castSucc k ∨ u = phpVar n j i) →
        ((∃ ℓ : Fin (n + 1), ℓ ≠ i.castSucc ∧ u = phpVar n ℓ k) ∨
          (∃ ℓ : Fin (n + 1), ℓ ≠ j ∧ u = phpVar n ℓ i)) → False := by
      intro u hu1 hu2
      rcases hu1 with rfl | rfl <;> rcases hu2 with ⟨ℓ, hℓ, heq⟩ | ⟨ℓ, hℓ, heq⟩
      · exact hℓ (phpVar_eq heq).1.symm
      · have : k.1 = i.1 := congrArg Fin.val (phpVar_eq heq).2
        omega
      · have : i.1 = k.1 := congrArg Fin.val (phpVar_eq heq).2
        omega
      · exact hℓ (phpVar_eq heq).1.symm
    rcases hmem (v, b) h1 with ⟨hb1, hu1⟩ | ⟨hb1, hu1⟩ <;>
      rcases hmem (litNeg (v, b)) h2 with ⟨hb2, hu2⟩ | ⟨hb2, hu2⟩
    · cases b <;> simp at hb1 hb2
    · exact hcontra v hu1 (by simpa using hu2)
    · exact hcontra v (by simpa using hu2) hu1
    · cases b <;> simp at hb1 hb2⟩

theorem lits_sbcClause (n : ℕ) (i : Fin n) (j : Fin (n + 1)) (k : Fin n) (hij : i.1 < j.1)
    (hik : i.1 < k.1) :
    (sbcClause n i j k hij hik).lits =
      {(phpVar n i.castSucc k, false), (phpVar n j i, false)} ∪
      ((Finset.univ.erase i.castSucc).image fun ℓ => (phpVar n ℓ k, true)) ∪
      ((Finset.univ.erase j).image fun ℓ => (phpVar n ℓ i, true)) := by
  simp [sbcClause]

theorem vars_sbcClause_subset (n : ℕ) (i : Fin n) (j : Fin (n + 1)) (k : Fin n)
    (hij : i.1 < j.1) (hik : i.1 < k.1) :
    (sbcClause n i j k hij hik).vars ⊆ (PHP n).vars := by
  intro v hv
  obtain ⟨b, hb⟩ := Clause.mem_vars.1 hv
  rw [lits_sbcClause] at hb
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
    Finset.mem_erase, Finset.mem_univ, and_true] at hb
  rw [vars_PHP]
  rcases hb with ((h | h) | ⟨ℓ, -, h⟩) | ⟨ℓ, -, h⟩
  · exact Finset.mem_image.2 ⟨(i.castSucc, k), Finset.mem_univ _, (congrArg Prod.fst h).symm⟩
  · exact Finset.mem_image.2 ⟨(j, i), Finset.mem_univ _, (congrArg Prod.fst h).symm⟩
  · exact Finset.mem_image.2 ⟨(ℓ, k), Finset.mem_univ _, congrArg Prod.fst h⟩
  · exact Finset.mem_image.2 ⟨(ℓ, i), Finset.mem_univ _, congrArg Prod.fst h⟩

/-- Layer `Λ_i` of set-blocked clauses for level `i` (Section 7). -/
def sbcLayer (n : ℕ) (i : Fin n) : CNF ℕ :=
  (Finset.univ : Finset (Fin (n + 1) × Fin n)).biUnion fun p =>
    if h : i.1 < p.1.1 ∧ i.1 < p.2.1 then {sbcClause n i p.1 p.2 h.1 h.2} else ∅

theorem mem_sbcLayer {n : ℕ} {i : Fin n} {C : Clause ℕ} :
    C ∈ sbcLayer n i ↔
      ∃ (j : Fin (n + 1)) (k : Fin n) (hij : i.1 < j.1) (hik : i.1 < k.1),
        C = sbcClause n i j k hij hik := by
  simp only [sbcLayer, Finset.mem_biUnion, Finset.mem_univ, true_and, Prod.exists]
  constructor
  · rintro ⟨j, k, hC⟩
    by_cases h : i.1 < j.1 ∧ i.1 < k.1
    · rw [dite_eq_left h, Finset.mem_singleton] at hC
      exact ⟨j, k, h.1, h.2, hC⟩
    · rw [dite_eq_right h] at hC; simp at hC
  · rintro ⟨j, k, hij, hik, rfl⟩
    refine ⟨j, k, ?_⟩
    rw [dite_eq_left ⟨hij, hik⟩, Finset.mem_singleton]

/-- Core set-blockedness check of Lemma 49: every `C_{i, j, k} ∈ Λ_i` is set-blocked for
`L = {¬p_{i, k}, ¬p_{j, i}, p_{i, i}, p_{j, k}}` w.r.t. `PHP_n ∪ (⋃_{ℓ < i} Λ_ℓ) ∪ Λ_i'`. -/
theorem isSetBlocked_sbcClause {n : ℕ} (i : Fin n) (j : Fin (n + 1)) (k : Fin n)
    (hij : i.1 < j.1) (hik : i.1 < k.1) {Θ : CNF ℕ}
    (hΘ : ∀ D ∈ Θ, D ∈ PHP n ∨
      ∃ (i' : Fin n), i'.1 ≤ i.1 ∧ D ∈ sbcLayer n i') :
    IsSetBlocked Θ (sbcClause n i j k hij hik) := by
  let L : LitSet ℕ :=
    {(phpVar n i.castSucc k, false), (phpVar n j i, false),
      (phpVar n i.castSucc i, true), (phpVar n j k, true)}
  have hji_ne : j ≠ i.castSucc := fun h => by have := congrArg Fin.val h; simp at this; omega
  have hki_ne : k ≠ i := fun h => by have := congrArg Fin.val h; omega
  refine isSetBlocked_iff.2 ⟨L, isSetBlockedFor_iff.2 ⟨⟨_, Finset.mem_insert_self _ _⟩, ?_, ?_⟩⟩
  · intro l hl
    rw [lits_sbcClause]
    simp only [L, Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_self _ _))
    · exact Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
    · exact Finset.mem_union_right _ (Finset.mem_image.2
        ⟨i.castSucc, Finset.mem_erase.2 ⟨hji_ne.symm, Finset.mem_univ _⟩, rfl⟩)
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.2
        ⟨j, Finset.mem_erase.2 ⟨hji_ne, Finset.mem_univ _⟩, rfl⟩))
  · intro D hD hinter hdisj
    have hLneg_mem : ∀ l, l ∈ L.image litNeg ↔
        l = (phpVar n i.castSucc k, true) ∨ l = (phpVar n j i, true) ∨
        l = (phpVar n i.castSucc i, false) ∨ l = (phpVar n j k, false) := by
      intro l
      simp only [L, Finset.image_insert, Finset.image_singleton, litNeg_mk, Bool.not_false,
        Bool.not_true, Finset.mem_insert, Finset.mem_singleton]
    rcases hΘ D hD with hPHP | ⟨i', hi'le, hDlay⟩
    · rcases mem_PHP.1 hPHP with ⟨a, rfl⟩ | ⟨a, b, h, hab, rfl⟩
      · exfalso
        obtain ⟨l, hl⟩ := hinter
        obtain ⟨hlD, hlL⟩ := Finset.mem_inter.1 hl
        simp only [lits_phpPigeonClause, Finset.mem_image, Finset.mem_univ, true_and] at hlD
        obtain ⟨h, rfl⟩ := hlD
        rw [hLneg_mem] at hlL
        rcases hlL with heq | heq | heq | heq
        · have ha : a = i.castSucc := (phpVar_eq (congrArg Prod.fst heq)).1
          subst a
          have hm : (phpVar n i.castSucc i, true) ∈ (phpPigeonClause n i.castSucc).lits := by simp
          exact Finset.disjoint_left.1 hdisj hm (by simp [L])
        · have ha : a = j := (phpVar_eq (congrArg Prod.fst heq)).1
          subst a
          have hm : (phpVar n j k, true) ∈ (phpPigeonClause n j).lits := by simp
          exact Finset.disjoint_left.1 hdisj hm (by simp [L])
        · simp at heq
        · simp at heq
      · have hcase : (h = i ∧ (∃ i' : Fin (n + 1), i' ≠ i.castSucc ∧ i' ≠ j ∧
              (phpVar n i' i, false) ∈ (phpHoleClause n a b h hab).lits)) ∨
            (h = k ∧ (∃ j' : Fin (n + 1), j' ≠ j ∧ j' ≠ i.castSucc ∧
              (phpVar n j' k, false) ∈ (phpHoleClause n a b h hab).lits)) := by
          obtain ⟨l, hl⟩ := hinter
          obtain ⟨hlD, hlL⟩ := Finset.mem_inter.1 hl
          simp only [lits_phpHoleClause, Finset.mem_insert, Finset.mem_singleton] at hlD
          rw [hLneg_mem] at hlL
          have hpair : ∀ (x y : Fin (n + 1)), x ≠ y →
              (phpVar n x h, false) ∈ (phpHoleClause n a b h hab).lits →
              (phpVar n y h, false) ∈ (phpHoleClause n a b h hab).lits →
              (phpVar n x h, false) = (phpVar n i.castSucc i, false) ∨
                (phpVar n x h, false) = (phpVar n j k, false) →
              (h = i ∧ ∃ i', i' ≠ i.castSucc ∧ i' ≠ j ∧
                  (phpVar n i' i, false) ∈ (phpHoleClause n a b h hab).lits) ∨
                (h = k ∧ ∃ j', j' ≠ j ∧ j' ≠ i.castSucc ∧
                  (phpVar n j' k, false) ∈ (phpHoleClause n a b h hab).lits) := by
            intro x y hxy hx hy heqx
            rcases heqx with heq | heq
            · obtain ⟨hxe, hhe⟩ := phpVar_eq (congrArg Prod.fst heq)
              subst hxe; subst h
              have hyj : y ≠ j := fun hye =>
                Finset.disjoint_left.1 hdisj (hye ▸ hy) (by simp [L])
              exact Or.inl ⟨rfl, y, hxy.symm, hyj, hy⟩
            · obtain ⟨hxe, hhe⟩ := phpVar_eq (congrArg Prod.fst heq)
              subst hxe; subst h
              have hyi : y ≠ i.castSucc := fun hye =>
                Finset.disjoint_left.1 hdisj (hye ▸ hy) (by simp [L])
              exact Or.inr ⟨rfl, y, hxy.symm, hyi, hy⟩
          rcases hlD with rfl | rfl
          · rcases hlL with h1 | h1 | h1 | h1
            · simp at h1
            · simp at h1
            · exact hpair a b hab (by simp) (by simp) (Or.inl h1)
            · exact hpair a b hab (by simp) (by simp) (Or.inr h1)
          · rcases hlL with h1 | h1 | h1 | h1
            · simp at h1
            · simp at h1
            · exact hpair b a hab.symm (by simp) (by simp) (Or.inl h1)
            · exact hpair b a hab.symm (by simp) (by simp) (Or.inr h1)
        rcases hcase with ⟨_, i', hi'i, hi'j, hi'mem⟩ | ⟨_, j', hj'j, hj'i, hj'mem⟩
        · refine ⟨(phpVar n i' i, true), ?_, ?_⟩
          · refine Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨?_, ?_⟩)
            · rw [lits_sbcClause]
              exact Finset.mem_union_right _ (Finset.mem_image.2
                ⟨i', Finset.mem_erase.2 ⟨hi'j, Finset.mem_univ _⟩, rfl⟩)
            · simp only [L, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
                Bool.true_eq_false, and_false, false_or, and_true]
              rintro (h1 | h1)
              · exact hi'i (phpVar_eq h1).1
              · exact hki_ne.symm (phpVar_eq h1).2
          · refine Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨hi'mem, ?_⟩)
            rw [hLneg_mem]
            simp only [litNeg_mk, Bool.not_true, Prod.mk.injEq, Bool.false_eq_true, and_false,
              false_or, and_true]
            rintro (h1 | h1)
            · exact hi'i (phpVar_eq h1).1
            · exact hki_ne.symm (phpVar_eq h1).2
        · refine ⟨(phpVar n j' k, true), ?_, ?_⟩
          · refine Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨?_, ?_⟩)
            · rw [lits_sbcClause]
              exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.2
                ⟨j', Finset.mem_erase.2 ⟨hj'i, Finset.mem_univ _⟩, rfl⟩))
            · simp only [L, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
                Bool.true_eq_false, and_false, false_or, and_true]
              rintro (h1 | h1)
              · exact hki_ne (phpVar_eq h1).2
              · exact hj'j (phpVar_eq h1).1
          · refine Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨hj'mem, ?_⟩)
            rw [hLneg_mem]
            simp only [litNeg_mk, Bool.not_true, Prod.mk.injEq, Bool.false_eq_true, and_false,
              false_or, and_true]
            rintro (h1 | h1)
            · exact hki_ne (phpVar_eq h1).2
            · exact hj'j (phpVar_eq h1).1
    · exfalso
      obtain ⟨j', k', hi'j', hi'k', rfl⟩ := mem_sbcLayer.1 hDlay
      rcases lt_or_eq_of_le hi'le with hi'lt | hi'eq
      · obtain ⟨l, hl⟩ := hinter
        obtain ⟨hlD, hlL⟩ := Finset.mem_inter.1 hl
        rw [lits_sbcClause] at hlD
        rw [hLneg_mem] at hlL
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
          Finset.mem_erase, Finset.mem_univ, and_true] at hlD
        rcases hlD with ((rfl | rfl) | ⟨ℓ, hℓ, rfl⟩) | ⟨ℓ, hℓ, rfl⟩
        · rcases hlL with h | h | h | h
          · simp at h
          · simp at h
          · have : i'.1 = i.1 := by
              simpa using congrArg Fin.val (phpVar_eq (congrArg Prod.fst h)).1
            omega
          · have : i'.1 = j.1 := by
              simpa using congrArg Fin.val (phpVar_eq (congrArg Prod.fst h)).1
            omega
        · rcases hlL with h | h | h | h
          · simp at h
          · simp at h
          · have : i'.1 = i.1 := congrArg Fin.val (phpVar_eq (congrArg Prod.fst h)).2
            omega
          · have : i'.1 = k.1 := congrArg Fin.val (phpVar_eq (congrArg Prod.fst h)).2
            omega
        · rcases hlL with h | h | h | h
          · have hk'k : k' = k := (phpVar_eq (congrArg Prod.fst h)).2
            subst k'
            have hjne : j ≠ i'.castSucc := fun he => by
              have := congrArg Fin.val he; simp at this; omega
            have hm : (phpVar n j k, true) ∈ (sbcClause n i' j' k hi'j' hi'k').lits := by
              rw [lits_sbcClause]
              exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.2
                ⟨j, Finset.mem_erase.2 ⟨hjne, Finset.mem_univ _⟩, rfl⟩))
            exact Finset.disjoint_left.1 hdisj hm (by simp [L])
          · have hk'i : k' = i := (phpVar_eq (congrArg Prod.fst h)).2
            subst k'
            have hine : i.castSucc ≠ i'.castSucc := fun he => by
              have := congrArg Fin.val he; simp at this; omega
            have hm : (phpVar n i.castSucc i, true) ∈ (sbcClause n i' j' i hi'j' hi'k').lits := by
              rw [lits_sbcClause]
              exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.2
                ⟨i.castSucc, Finset.mem_erase.2 ⟨hine, Finset.mem_univ _⟩, rfl⟩))
            exact Finset.disjoint_left.1 hdisj hm (by simp [L])
          · simp at h
          · simp at h
        · rcases hlL with h | h | h | h
          · have : i'.1 = k.1 := congrArg Fin.val (phpVar_eq (congrArg Prod.fst h)).2
            omega
          · have : i'.1 = i.1 := congrArg Fin.val (phpVar_eq (congrArg Prod.fst h)).2
            omega
          · simp at h
          · simp at h
      · have heqi : i' = i := Fin.ext hi'eq
        subst i'
        have hne : i.castSucc ≠ j' := fun h => by
          have := congrArg Fin.val h; simp at this; omega
        have hm : (phpVar n i.castSucc i, true) ∈ (sbcClause n i j' k' hi'j' hi'k').lits := by
          rw [lits_sbcClause]
          exact Finset.mem_union_right _ (Finset.mem_image.2
            ⟨i.castSucc, Finset.mem_erase.2 ⟨hne, Finset.mem_univ _⟩, rfl⟩)
        exact Finset.disjoint_left.1 hdisj hm (by simp [L])

/-- **Lemma 49 (Section 7)**: For every `n ≥ 1`, `PHP_n` admits an `SBC⁻` proof of polynomial size
`≤ 14 * n^4 + 4`. -/
theorem lemma49_sizeSBCMinus_PHP_le {n : ℕ} (hn : 1 ≤ n) :
    sizeSBCMinus (PHP n) ≤ (14 * n ^ 4 + 4 : ℕ) := by
  let allLayers (m : ℕ) : CNF ℕ :=
    (Finset.univ.filter fun i : Fin n => i.1 < m).biUnion (sbcLayer n)
  have hStage1 : ∀ m ≤ n,
      ∃ N, RedDerivNoNewVars .sbc (PHP n) (PHP n ∪ allLayers m) N ∧
        N ≤ m * ((n + 1) * n) + 1 := by
    intro m
    induction m with
    | zero =>
      intro _
      have h0 : allLayers 0 = ∅ := by ext C; simp [allLayers]
      rw [h0, Finset.union_empty]
      exact ⟨1, .refl, by simp⟩
    | succ m ih =>
      intro hmn
      obtain ⟨N1, hder1, hN1⟩ := ih (Nat.le_of_succ_le hmn)
      let i0 : Fin n := ⟨m, hmn⟩
      have hAddSub : ∀ S : CNF ℕ, S ⊆ sbcLayer n i0 →
          RedDerivNoNewVars .sbc (PHP n ∪ allLayers m) (PHP n ∪ allLayers m ∪ S) (S.card + 1) := by
        intro S
        induction S using Finset.induction_on with
        | empty => intro _; simpa using RedDerivNoNewVars.refl
        | @insert C S hCS ihS =>
          intro hSsub
          have hprev := ihS ((Finset.subset_insert C S).trans hSsub)
          have hCmem : C ∈ sbcLayer n i0 := hSsub (Finset.mem_insert_self C S)
          obtain ⟨j, k, hij, hik, rfl⟩ := mem_sbcLayer.1 hCmem
          have hsbc : IsSetBlocked (PHP n ∪ allLayers m ∪ S) (sbcClause n i0 j k hij hik) := by
            refine isSetBlocked_sbcClause i0 j k hij hik fun D hD => ?_
            simp only [Finset.mem_union] at hD
            rcases hD with (hD1 | hD2) | hD3
            · exact Or.inl hD1
            · simp only [allLayers, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
                true_and] at hD2
              obtain ⟨i', hi'lt, hDi'⟩ := hD2
              exact Or.inr ⟨i', Nat.le_of_lt hi'lt, hDi'⟩
            · exact Or.inr ⟨i0, le_rfl, hSsub (Finset.mem_insert_of_mem hD3)⟩
          have hCvars : (sbcClause n i0 j k hij hik).vars ⊆ (PHP n ∪ allLayers m).vars :=
            (vars_sbcClause_subset n i0 j k hij hik).trans (CNF.vars_mono Finset.subset_union_left)
          have hInsEq : insert (sbcClause n i0 j k hij hik) (PHP n ∪ allLayers m ∪ S) =
              PHP n ∪ allLayers m ∪ insert (sbcClause n i0 j k hij hik) S := by
            ext D; simp
          rw [Finset.card_insert_of_notMem hCS, ← hInsEq]
          exact hprev.step (redStep_iff.2 (Or.inr (isRed_sbc_iff.2 hsbc))) hCvars
      have hLayerEq : allLayers (m + 1) = allLayers m ∪ sbcLayer n i0 := by
        ext C
        simp only [allLayers, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter,
          Finset.mem_univ, true_and]
        constructor
        · rintro ⟨i', hi', hC⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 hi' with hlt | heq
          · exact Or.inl ⟨i', hlt, hC⟩
          · have : i' = i0 := Fin.ext heq
            exact Or.inr (this ▸ hC)
        · rintro (⟨i', hi', hC⟩ | hC)
          · exact ⟨i', Nat.lt_succ_of_lt hi', hC⟩
          · exact ⟨i0, Nat.lt_succ_self m, hC⟩
      have hcard_lay : (sbcLayer n i0).card ≤ (n + 1) * n := by
        have h1 : (sbcLayer n i0).card ≤
            ∑ p ∈ (Finset.univ : Finset (Fin (n + 1) × Fin n)),
              (if h : i0.1 < p.1.1 ∧ i0.1 < p.2.1 then ({sbcClause n i0 p.1 p.2 h.1 h.2} : CNF ℕ)
                else ∅).card := Finset.card_biUnion_le
        have h2 : ∑ p ∈ (Finset.univ : Finset (Fin (n + 1) × Fin n)),
            (if h : i0.1 < p.1.1 ∧ i0.1 < p.2.1 then ({sbcClause n i0 p.1 p.2 h.1 h.2} : CNF ℕ)
              else ∅).card ≤
            ∑ _p ∈ (Finset.univ : Finset (Fin (n + 1) × Fin n)), 1 :=
          Finset.sum_le_sum fun p _ => by split_ifs <;> simp
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          smul_eq_mul, mul_one] at h2
        exact h1.trans h2
      have hder2 := hAddSub (sbcLayer n i0) Finset.Subset.rfl
      rw [Finset.union_assoc, ← hLayerEq] at hder2
      refine ⟨N1 + ((sbcLayer n i0).card + 1) - 1, hder1.trans hder2, ?_⟩
      have hpos := hder1.pos
      have hm_mul : (m + 1) * ((n + 1) * n) = m * ((n + 1) * n) + (n + 1) * n := by ring
      omega
  obtain ⟨N1, hder1, hN1⟩ := hStage1 n le_rfl
  let Ψ := PHP n ∪ allLayers n
  let binClause (i : Fin n) (j : Fin (n + 1)) (k : Fin n) (hik : i.1 < k.1) : Clause ℕ :=
    Clause.pair (phpVar n i.castSucc k, false) (phpVar n j i, false) fun h => by
      have : k.1 = i.1 := congrArg Fin.val (phpVar_eq (congrArg Prod.fst h)).2
      omega
  have hDeriveBin : ∀ (i : Fin n) (j : Fin (n + 1)) (k : Fin n)
      (hij : i.1 < j.1) (hik : i.1 < k.1),
      ∃ Δ N, ResDeriv Ψ Δ N ∧ N ≤ 2 * n + 2 ∧ binClause i j k hik ∈ Δ := by
    intro i j k hij hik
    let B0 : LitSet ℕ := (binClause i j k hik).lits
    let S1 : Finset (Fin (n + 1)) := Finset.univ.erase i.castSucc
    let S2 : Finset (Fin (n + 1)) := Finset.univ.erase j
    let BaseMid : LitSet ℕ := B0 ∪ S2.image fun ℓ => (phpVar n ℓ i, true)
    have hntMid : ¬ IsTautological BaseMid := by
      refine not_isTautological_subset ?_ (sbcClause n i j k hij hik).nontaut
      intro l hl
      rw [lits_sbcClause]
      rcases Finset.mem_union.1 hl with h1 | h2
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (by simpa [B0, binClause] using h1))
      · exact Finset.mem_union_right _ h2
    have hCmem : sbcClause n i j k hij hik ∈ Ψ :=
      Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨i,
        Finset.mem_filter.2 ⟨Finset.mem_univ i, i.2⟩, mem_sbcLayer.2 ⟨j, k, hij, hik, rfl⟩⟩)
    obtain ⟨Δ1, M1, R1, hΔ1, hM1, hR1mem, hR1sub⟩ :=
      resDeriv_strip_finset (Γ := Ψ) hntMid (fun ℓ => (phpVar n ℓ k, true)) S1
        (fun ℓ hℓ => by
          have hℓi : ℓ ≠ i.castSucc := (Finset.mem_erase.1 hℓ).1
          simp only [BaseMid, B0, binClause, Clause.lits_pair, S2, Finset.mem_union,
            Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, Finset.mem_erase,
            Finset.mem_univ, and_true, litNeg_mk, Bool.not_true, not_or, not_exists, not_and]
          refine ⟨⟨⟨by simp, by simp⟩, fun ℓ' _ h => ?_⟩,
            ⟨⟨fun h => ?_, fun h => ?_⟩, fun _ _ h => by simp at h⟩⟩
          · have : i.1 = k.1 := congrArg Fin.val (phpVar_eq (congrArg Prod.fst h)).2
            omega
          · exact hℓi (phpVar_eq (congrArg Prod.fst h)).1
          · have : k.1 = i.1 := congrArg Fin.val (phpVar_eq (congrArg Prod.fst h)).2
            omega)
        (fun ℓ₁ _ ℓ₂ _ hv => (phpVar_eq hv).1)
        (fun ℓ hℓ => by
          have hℓi : ℓ ≠ i.castSucc := (Finset.mem_erase.1 hℓ).1
          refine ⟨phpHoleClause n ℓ i.castSucc k hℓi,
            Finset.mem_union_left _ (mem_PHP.2 (Or.inr ⟨ℓ, i.castSucc, k, hℓi, rfl⟩)),
            by simp, fun l hl => ?_⟩
          obtain ⟨hne, hl⟩ := Finset.mem_erase.1 hl
          simp only [lits_phpHoleClause, Finset.mem_insert, Finset.mem_singleton] at hl
          rcases hl with rfl | rfl
          · exact absurd rfl hne
          · exact Finset.mem_union_left _ (by simp [B0, binClause]))
        hCmem (by
          intro l hl
          rw [lits_sbcClause] at hl
          rcases Finset.mem_union.1 hl with h1 | h2
          · rcases Finset.mem_union.1 h1 with h1a | h1b
            · exact Finset.mem_union_left _
                (Finset.mem_union_left _ (by simpa [B0, binClause] using h1a))
            · exact Finset.mem_union_right _ h1b
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ h2))
    obtain ⟨Δ2, M2, R2, hΔ2, hM2, hR2mem, hR2sub⟩ :=
      resDeriv_strip_finset (Γ := Δ1) (binClause i j k hik).nontaut
        (fun ℓ => (phpVar n ℓ i, true)) S2
        (fun ℓ hℓ => by
          have hℓj : ℓ ≠ j := (Finset.mem_erase.1 hℓ).1
          simp only [binClause, Clause.lits_pair, Finset.mem_insert, Finset.mem_singleton,
            litNeg_mk, Bool.not_true, not_or]
          refine ⟨⟨by simp, by simp⟩, ⟨fun h => ?_, fun h => ?_⟩⟩
          · have : i.1 = k.1 := congrArg Fin.val (phpVar_eq (congrArg Prod.fst h)).2
            omega
          · exact hℓj (phpVar_eq (congrArg Prod.fst h)).1)
        (fun ℓ₁ _ ℓ₂ _ hv => (phpVar_eq hv).1)
        (fun ℓ hℓ => by
          have hℓj : ℓ ≠ j := (Finset.mem_erase.1 hℓ).1
          refine ⟨phpHoleClause n ℓ j i hℓj,
            hΔ1.subset (Finset.mem_union_left _ (mem_PHP.2 (Or.inr ⟨ℓ, j, i, hℓj, rfl⟩))),
            by simp, fun l hl => ?_⟩
          obtain ⟨hne, hl⟩ := Finset.mem_erase.1 hl
          simp only [lits_phpHoleClause, Finset.mem_insert, Finset.mem_singleton] at hl
          rcases hl with rfl | rfl
          · exact absurd rfl hne
          · simp [binClause])
        hR1mem hR1sub
    have hweak : ResStep Δ2 (binClause i j k hik) :=
      resStep_iff.2 (Or.inr ⟨R2, hR2mem, isWeakening_iff.2 hR2sub⟩)
    refine ⟨insert (binClause i j k hik) Δ2, M1 + M2 - 1 + 1, (hΔ1.trans hΔ2).step hweak, ?_,
      Finset.mem_insert_self _ _⟩
    have hS1c : S1.card = n := by simp [S1]
    have hS2c : S2.card = n := by simp [S2]
    have h1 := hΔ1.pos; have h2 := hΔ2.pos
    omega
  have hStage2 : ∀ S : Finset (Fin n × Fin (n + 1) × Fin n),
      ∃ Δ N, ResDeriv Ψ Δ N ∧ N ≤ S.card * (2 * n + 1) + 1 ∧
        ∀ t ∈ S, ∀ (hij : t.1.1 < t.2.1.1) (hik : t.1.1 < t.2.2.1),
          binClause t.1 t.2.1 t.2.2 hik ∈ Δ := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨Ψ, 1, .refl, by simp, fun _ h => absurd h (Finset.notMem_empty _)⟩
    | @insert t S htS ih =>
      obtain ⟨Δ, N, hΔ, hNle, hmem⟩ := ih
      by_cases hcond : t.1.1 < t.2.1.1 ∧ t.1.1 < t.2.2.1
      · obtain ⟨Δt, Nt, hΔt, hNtle, htmem⟩ := hDeriveBin t.1 t.2.1 t.2.2 hcond.1 hcond.2
        have hΔt' : ResDeriv Δ (Δt ∪ Δ) Nt := by
          have h1 := hΔt.mono_union Δ
          rwa [Finset.union_eq_right.2 hΔ.subset] at h1
        refine ⟨Δt ∪ Δ, N + Nt - 1, hΔ.trans hΔt', ?_, fun u hu hu1 hu2 => ?_⟩
        · rw [Finset.card_insert_of_notMem htS, Nat.add_mul, one_mul]
          have h1 := hΔ.pos; have h2 := hΔt.pos; omega
        · rcases Finset.mem_insert.1 hu with rfl | huS
          · exact Finset.mem_union_left _ htmem
          · exact Finset.mem_union_right _ (hmem u huS hu1 hu2)
      · refine ⟨Δ, N, hΔ, ?_, fun u hu hu1 hu2 => ?_⟩
        · rw [Finset.card_insert_of_notMem htS, Nat.add_mul, one_mul]; omega
        · rcases Finset.mem_insert.1 hu with rfl | huS
          · exact absurd ⟨hu1, hu2⟩ hcond
          · exact hmem u huS hu1 hu2
  obtain ⟨Ψ1, N2, hder2, hN2, hBin⟩ := hStage2 Finset.univ
  have hStage3 : ∀ m ≤ n,
      ∃ Δ N, ResDeriv Ψ1 Δ N ∧ N ≤ m * (n + 1) * (n + 1) + 1 ∧
        ∀ (i : Fin n) (j : Fin (n + 1)), i.1 < m → i.1 < j.1 →
          Clause.unit (phpVar n j i, false) ∈ Δ := by
    intro m
    induction m with
    | zero => exact fun _ => ⟨Ψ1, 1, .refl, by simp, fun _ _ h => by omega⟩
    | succ m ih =>
      intro hmn
      obtain ⟨Δ0, M0, hΔ0, hM0, hUnits⟩ := ih (Nat.le_of_succ_le hmn)
      let i0 : Fin n := ⟨m, hmn⟩
      have hForJ : ∀ S : Finset (Fin (n + 1)),
          ∃ Δ N, ResDeriv Δ0 Δ N ∧ N ≤ S.card * (n + 1) + 1 ∧
            ∀ j ∈ S, i0.1 < j.1 → Clause.unit (phpVar n j i0, false) ∈ Δ := by
        intro S
        induction S using Finset.induction_on with
        | empty => exact ⟨Δ0, 1, .refl, by simp, fun _ h => absurd h (Finset.notMem_empty _)⟩
        | @insert j S hjS ihS =>
          obtain ⟨Δ, N, hΔ, hNle, hmem⟩ := ihS
          by_cases hij : i0.1 < j.1
          · let U : Clause ℕ := Clause.unit (phpVar n j i0, false)
            obtain ⟨Δj, Nj, R, hΔj, hNj, hRmem, hRsub⟩ :=
              resDeriv_strip_finset (Γ := Δ) U.nontaut
                (fun k : Fin n => (phpVar n i0.castSucc k, true)) Finset.univ
                (fun k _ => by
                  simp only [U, Clause.lits_unit, Finset.mem_singleton, litNeg_mk, Bool.not_true]
                  refine ⟨by simp, fun h => ?_⟩
                  have : i0.1 = j.1 := by
                    simpa using congrArg Fin.val (phpVar_eq (congrArg Prod.fst h)).1
                  omega)
                (fun k₁ _ k₂ _ hv => (phpVar_eq hv).2)
                (fun k _ => by
                  rcases lt_trichotomy k.1 i0.1 with hlt | heq | hgt
                  · refine ⟨Clause.unit (phpVar n i0.castSucc k, false),
                      hΔ.subset (hUnits k i0.castSucc (by dsimp [i0] at hlt; omega) hlt),
                      by simp, by simp⟩
                  · have hkeq : k = i0 := Fin.ext heq
                    subst k
                    have hne : i0.castSucc ≠ j := fun h => by
                      have := congrArg Fin.val h; simp at this; omega
                    refine ⟨phpHoleClause n i0.castSucc j i0 hne,
                      hΔ.subset (hΔ0.subset (hder2.subset (Finset.mem_union_left _
                        (mem_PHP.2 (Or.inr ⟨i0.castSucc, j, i0, hne, rfl⟩))))),
                      by simp, fun l hl => ?_⟩
                    obtain ⟨hne', hl⟩ := Finset.mem_erase.1 hl
                    simp only [lits_phpHoleClause, Finset.mem_insert, Finset.mem_singleton] at hl
                    rcases hl with rfl | rfl
                    · exact absurd rfl hne'
                    · simp [U]
                  · refine ⟨binClause i0 j k hgt,
                      hΔ.subset (hΔ0.subset (hBin (i0, j, k) (Finset.mem_univ _) hij hgt)),
                      by simp [binClause], fun l hl => ?_⟩
                    obtain ⟨hne', hl⟩ := Finset.mem_erase.1 hl
                    simp only [binClause, Clause.lits_pair, Finset.mem_insert,
                      Finset.mem_singleton] at hl
                    rcases hl with rfl | rfl
                    · exact absurd rfl hne'
                    · simp [U])
                (hΔ.subset (hΔ0.subset (hder2.subset (Finset.mem_union_left _
                  (mem_PHP.2 (Or.inl ⟨i0.castSucc, rfl⟩))))))
                (by
                  intro l hl
                  rw [lits_phpPigeonClause] at hl
                  exact Finset.mem_union_right _ hl)
            have hweak : ResStep Δj U := resStep_iff.2 (Or.inr ⟨R, hRmem, isWeakening_iff.2 hRsub⟩)
            refine ⟨insert U Δj, N + (Nj + 1) - 1, hΔ.trans (hΔj.step hweak), ?_,
              fun j' hj' hj'gt => ?_⟩
            · rw [Finset.card_insert_of_notMem hjS, Nat.add_mul, one_mul]
              simp only [Finset.card_univ, Fintype.card_fin] at hNj
              have h1 := hΔ.pos; have h2 := hΔj.pos; omega
            · rcases Finset.mem_insert.1 hj' with rfl | hj'S
              · exact Finset.mem_insert_self _ _
              · exact Finset.mem_insert_of_mem (hΔj.subset (hmem j' hj'S hj'gt))
          · refine ⟨Δ, N, hΔ, ?_, fun j' hj' hj'gt => ?_⟩
            · rw [Finset.card_insert_of_notMem hjS, Nat.add_mul, one_mul]; omega
            · rcases Finset.mem_insert.1 hj' with rfl | hj'S
              · exact absurd hj'gt hij
              · exact hmem j' hj'S hj'gt
      obtain ⟨Δ1, M1, hΔ1, hM1, hNewUnits⟩ := hForJ Finset.univ
      refine ⟨Δ1, M0 + M1 - 1, hΔ0.trans hΔ1, ?_, fun i j him hij => ?_⟩
      · simp only [Finset.card_univ, Fintype.card_fin] at hM1
        have h1 := hΔ0.pos; have h2 := hΔ1.pos
        have hmul : (m + 1) * (n + 1) * (n + 1) =
            m * (n + 1) * (n + 1) + (n + 1) * (n + 1) := by ring
        omega
      · rcases Nat.lt_succ_iff_lt_or_eq.1 him with hlt | heq
        · exact hΔ1.subset (hUnits i j hlt hij)
        · have : i = i0 := Fin.ext heq
          subst this
          exact hNewUnits j (Finset.mem_univ j) hij
  obtain ⟨Ψ2, N3, hder3, hN3, hAllUnits⟩ := hStage3 n le_rfl
  let lastP : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
  obtain ⟨Ψ3, N4, Rfin, hder4, hN4, hRfinmem, hRfinsub⟩ :=
    resDeriv_strip_finset (Γ := Ψ2) Clause.empty.nontaut (fun i : Fin n => (phpVar n lastP i, true))
      Finset.univ (fun _ _ => by simp)
      (fun k₁ _ k₂ _ hv => (phpVar_eq hv).2)
      (fun i _ => ⟨Clause.unit (phpVar n lastP i, false),
        hAllUnits i lastP i.2 i.2, by simp, by simp⟩)
      (hder3.subset (hder2.subset (Finset.mem_union_left _ (mem_PHP.2 (Or.inl ⟨lastP, rfl⟩)))))
      (by
        intro l hl
        rw [lits_phpPigeonClause] at hl
        exact Finset.mem_union_right _ hl)
  have hRempty : Rfin = Clause.empty :=
    Clause.eq_empty_iff.2 (Finset.subset_empty.1 (by simpa using hRfinsub))
  have hResTot : ResProof Ψ (N2 + N3 - 1 + N4 - 1) :=
    resProof_iff.2 ⟨Ψ3, (hder2.trans hder3).trans hder4, hRempty ▸ hRfinmem⟩
  obtain ⟨Θ, Nres, hNres_le, hΘ, hemptyΘ⟩ := exists_weakeningFree_resProof hResTot
  have hSBCtot := hder1.trans (hΘ.toRedDerivNoNewVars .sbc)
  refine (sizeRedMinus_le_of_proof (redProofNoNewVars_iff.2 ⟨Θ, hSBCtot, hemptyΘ⟩)).trans ?_
  rw [Nat.cast_le]
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at hN2 hN4
  have h1 := hder1.pos; have h2 := hder2.pos; have h3 := hder3.pos; have h4 := hder4.pos
  have h5 := hΘ.pos
  have hn2 : 1 ≤ n ^ 2 := by nlinarith
  have hn3 : 1 ≤ n ^ 3 := by nlinarith
  have hpoly1 : n * ((n + 1) * n) ≤ 2 * n ^ 4 := by nlinarith
  have hpoly2 : n * ((n + 1) * n) * (2 * n + 1) ≤ 6 * n ^ 4 := by nlinarith
  have hpoly3 : n * (n + 1) * (n + 1) ≤ 4 * n ^ 4 := by nlinarith
  have hpoly4 : n ≤ 2 * n ^ 4 := by nlinarith
  omega

end Papers.lipics_itcs_2023_101
