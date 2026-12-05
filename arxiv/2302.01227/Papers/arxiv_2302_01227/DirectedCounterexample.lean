module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alice Paul, Susan Martonosi, "The All-Pairs
   Vitality-Maximization (VIMAX) Problem", arXiv:2302.01227, https://arxiv.org/abs/2302.01227v1,
   DOI: https://doi.org/10.1007/s10479-024-06022-4. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_01227.SubnetworkWitness

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.IntervalCases

/-!
# Directed-Path Counterexample to Literal Theorem 2 (`README.md` §1)

Formalizes the 5-vertex strongly connected, loop-free, unit-capacity directed network
`DirCounterHom` (`arXiv:2302.01227v1`, Theorem 2, ): every directed walk from
`3` to `2` visits `1`, so there do not exist two internally vertex-disjoint directed `3`–`2`
paths, yet deleting `3` strictly increases `allPairsVitality` of key vertex `2` from `1` to `3`.

## Main declarations

- `DirCounterHom`, `dirCounterCap`, `dirCounterCap_nonneg`, `dirCounterHom_loopless`,
  `dirCounterHom_isStronglyConnected`.
- `not_two_directed_paths_dirCounter`, `allPairsVitality_dirCounterCap`,
  `allPairsVitality_deleteVertsCap_dirCounterCap`,
  `exists_not_two_directed_paths_strict_vitality_increase`.

## Formalization Notes

- Theorem 2 (, `Networks.tex`, lines 563–566)
  refers to "two vertex-disjoint paths starting at $i$ and ending at $k$" in a directed graph
  without specifying underlying undirected paths; the theorem
  `exists_not_two_directed_paths_strict_vitality_increase` demonstrates that the literal directed
  reading fails on `DirCounterHom`.
-/

public section

namespace Papers.arxiv_2302_01227

open TauCeti Finset

/-! ### Counterexample to the Literal Directed-Path Wording (`README.md` §1) -/

section DirectedCounterexample

/-- Directed arrow family of the 5-vertex strongly connected counterexample network (`Fin 5`):
`0 → 1`, `1 → 2`, `2 → 4`, `1 → 3`, `3 → 4`, `4 → 0`. -/
inductive DirCounterHom : Fin 5 → Fin 5 → Type
  | e01 : DirCounterHom 0 1
  | e12 : DirCounterHom 1 2
  | e24 : DirCounterHom 2 4
  | e13 : DirCounterHom 1 3
  | e34 : DirCounterHom 3 4
  | e40 : DirCounterHom 4 0

/-- Explicit finite enumeration of arrows in `DirCounterHom u v`. -/
scoped instance instFintypeDirCounterHom : ∀ u v : Fin 5, Fintype (DirCounterHom u v)
  | 0, 1 => ⟨{.e01}, fun e ↦ by cases e; simp⟩
  | 1, 2 => ⟨{.e12}, fun e ↦ by cases e; simp⟩
  | 2, 4 => ⟨{.e24}, fun e ↦ by cases e; simp⟩
  | 1, 3 => ⟨{.e13}, fun e ↦ by cases e; simp⟩
  | 3, 4 => ⟨{.e34}, fun e ↦ by cases e; simp⟩
  | 4, 0 => ⟨{.e40}, fun e ↦ by cases e; simp⟩
  | 0, 0 | 0, 2 | 0, 3 | 0, 4 | 1, 0 | 1, 1 | 1, 4 | 2, 0 | 2, 1 | 2, 2 | 2, 3
  | 3, 0 | 3, 1 | 3, 2 | 3, 3 | 4, 1 | 4, 2 | 4, 3 | 4, 4 => ⟨{}, fun e ↦ nomatch e⟩

/-- Unit capacity assignment on `DirCounterHom`. -/
def dirCounterCap : Assignment DirCounterHom ℤ :=
  fun _ _ _ ↦ 1

theorem dirCounterCap_nonneg : 0 ≤ dirCounterCap :=
  fun _ _ _ ↦ zero_le_one

theorem dirCounterHom_loopless (u : Fin 5) : IsEmpty (DirCounterHom u u) :=
  ⟨fun e ↦ nomatch e⟩

theorem dirCounterHom_isStronglyConnected :
    @Quiver.IsStronglyConnected (Fin 5) ⟨DirCounterHom⟩ := by
  intro u v
  have to0 : ∀ x : Fin 5, Nonempty (ArrowWalk DirCounterHom x 0)
    | 0 => ⟨ArrowWalk.nil 0⟩
    | 1 => ⟨((ArrowWalk.nil 1).cons .e13).cons .e34 |>.cons .e40⟩
    | 2 => ⟨((ArrowWalk.nil 2).cons .e24).cons .e40⟩
    | 3 => ⟨((ArrowWalk.nil 3).cons .e34).cons .e40⟩
    | 4 => ⟨(ArrowWalk.nil 4).cons .e40⟩
  have from0 : ∀ y : Fin 5, Nonempty (ArrowWalk DirCounterHom 0 y)
    | 0 => ⟨ArrowWalk.nil 0⟩
    | 1 => ⟨(ArrowWalk.nil 0).cons .e01⟩
    | 2 => ⟨((ArrowWalk.nil 0).cons .e01).cons .e12⟩
    | 3 => ⟨((ArrowWalk.nil 0).cons .e01).cons .e13⟩
    | 4 => ⟨(((ArrowWalk.nil 0).cons .e01).cons .e12).cons .e24⟩
  obtain ⟨p1⟩ := to0 u
  obtain ⟨p2⟩ := from0 v
  exact ⟨p1.comp p2⟩

private lemma dirCounter_mem_vertices_two {x : Fin 5} (hx : x ≠ 2)
    (p : ArrowWalk DirCounterHom x 2) :
    (1 : Fin 5) ∈ p.vertices := by
  cases p with
  | nil => exact False.elim (hx rfl)
  | cons q e =>
    cases e
    simp

/-- On the 5-vertex strongly connected directed network `DirCounterHom` (`0 → 1 → 2 → 4 → 0` and
`1 → 3 → 4`), every directed walk from `3` to `2` must enter `2` via its unique incoming arrow
`1 → 2`, so there do not exist two internally vertex-disjoint directed paths from `3` to `2`. -/
theorem not_two_directed_paths_dirCounter :
    ¬ ∃ P : Fin 2 → ArrowWalk DirCounterHom 3 2,
      (∀ r, (P r).IsPath) ∧ (P 0).InternallyDisjoint (P 1) := by
  rintro ⟨P, _, hDisj⟩
  have h10 : (1 : Fin 5) ∈ (P 0).vertices := dirCounter_mem_vertices_two (by decide) (P 0)
  have h11 : (1 : Fin 5) ∈ (P 1).vertices := dirCounter_mem_vertices_two (by decide) (P 1)
  have hEq := ArrowWalk.internallyDisjoint_def.mp hDisj 1 h10 h11
  omega

private lemma sum_dirCounterHom (f : ∀ u v, DirCounterHom u v → ℤ) :
    (∑ u : Fin 5, ∑ v : Fin 5, ∑ e : DirCounterHom u v, f u v e) =
      f 0 1 .e01 + f 1 2 .e12 + f 2 4 .e24 +
      f 1 3 .e13 + f 3 4 .e34 + f 4 0 .e40 := by
  simp only [Fin.sum_univ_five]
  have h0 : ∀ u v, (univ : Finset (DirCounterHom u v)) = ∅ →
      (∑ e : DirCounterHom u v, f u v e) = 0 := fun u v h ↦ by simp [h]
  have h1 : ∀ u v (e₀ : DirCounterHom u v), (univ : Finset (DirCounterHom u v)) = {e₀} →
      (∑ e : DirCounterHom u v, f u v e) = f u v e₀ := fun u v e₀ h ↦ by simp [h]
  rw [h0 0 0 rfl, h1 0 1 .e01 rfl, h0 0 2 rfl, h0 0 3 rfl, h0 0 4 rfl,
    h0 1 0 rfl, h0 1 1 rfl, h1 1 2 .e12 rfl, h1 1 3 .e13 rfl, h0 1 4 rfl,
    h0 2 0 rfl, h0 2 1 rfl, h0 2 2 rfl, h0 2 3 rfl, h1 2 4 .e24 rfl,
    h0 3 0 rfl, h0 3 1 rfl, h0 3 2 rfl, h0 3 3 rfl, h1 3 4 .e34 rfl,
    h1 4 0 .e40 rfl, h0 4 1 rfl, h0 4 2 rfl, h0 4 3 rfl, h0 4 4 rfl]
  omega

private lemma arrowSum_dirCounter_eq (c : Assignment DirCounterHom ℤ) (S : Finset (Fin 5)) :
    arrowSum c S Sᶜ =
      (if (0 : Fin 5) ∈ S ∧ (1 : Fin 5) ∉ S then c .e01 else 0) +
      (if (1 : Fin 5) ∈ S ∧ (2 : Fin 5) ∉ S then c .e12 else 0) +
      (if (2 : Fin 5) ∈ S ∧ (4 : Fin 5) ∉ S then c .e24 else 0) +
      (if (1 : Fin 5) ∈ S ∧ (3 : Fin 5) ∉ S then c .e13 else 0) +
      (if (3 : Fin 5) ∈ S ∧ (4 : Fin 5) ∉ S then c .e34 else 0) +
      (if (4 : Fin 5) ∈ S ∧ (0 : Fin 5) ∉ S then c .e40 else 0) := by
  rw [arrowSum_eq_sum_ite, sum_dirCounterHom]
  simp only [mem_compl]

private def dirDelCap (P : Fin 5 → Bool) : Assignment DirCounterHom ℤ :=
  fun x y _ ↦ if P x || P y then 0 else 1

private lemma dirDelCap_nonneg (P : Fin 5 → Bool) : 0 ≤ dirDelCap P := by
  intro x y _
  change (0 : ℤ) ≤ if P x || P y then 0 else 1
  split_ifs <;> omega

private lemma deleteVertsCap_dirCounter_eq (S : Set (Fin 5)) (P : Fin 5 → Bool)
    (hP : ∀ x, P x = true ↔ x ∈ S) :
    deleteVertsCap dirCounterCap S = dirDelCap P := by
  classical
  funext x y e
  rw [deleteVertsCap_apply]
  simp only [dirDelCap, dirCounterCap, Bool.or_eq_true, hP]

private lemma forall_fin5' {P : Fin 5 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) : ∀ x : Fin 5, P x := by
  intro ⟨x, hx⟩
  interval_cases x <;> assumption

private lemma dirWalk_arrows_comp {u v w : Fin 5} (p₁ : ArrowWalk DirCounterHom u v)
    (p₂ : ArrowWalk DirCounterHom v w) :
    (p₁.comp p₂).arrows = p₁.arrows ++ p₂.arrows := by
  induction p₂ with
  | nil => simp [ArrowWalk.comp]
  | cons _ _ => simp [ArrowWalk.comp, List.append_assoc]

private lemma sum_erase_two_fin5' (g : Fin 5 → ℤ) (hg : g 2 = 0) :
    (∑ x ∈ (univ : Finset (Fin 5)).erase 2, g x) = ∑ x : Fin 5, g x := by
  have h := sum_erase_add (s := (univ : Finset (Fin 5))) (f := g) (mem_univ (2 : Fin 5))
  omega

private lemma maxFlowVal_dirCounter_one_four : maxFlowVal dirCounterCap 1 4 = 2 := by
  rw [maxFlowVal_eq_iff_forall_le_and_exists_le dirCounterCap_nonneg (by decide)]
  refine ⟨fun S h1 h4 ↦ ?_, ⟨{1, 2, 3}, by simp, by simp, ?_⟩⟩
  · rw [arrowSum_dirCounter_eq]
    simp only [dirCounterCap]
    by_cases h2 : (2 : Fin 5) ∈ S <;> by_cases h3 : (3 : Fin 5) ∈ S <;>
      simp [h1, h4, h2, h3]
  · rw [arrowSum_dirCounter_eq]
    simp [dirCounterCap]

private lemma maxFlowVal_dirCounterDel2 {s t : Fin 5} (hst : s ≠ t) (hs : s ≠ 2) (ht : t ≠ 2) :
    maxFlowVal (deleteVertsCap dirCounterCap ({2} : Set (Fin 5))) s t = 1 := by
  rw [deleteVertsCap_dirCounter_eq ({2} : Set (Fin 5)) (· == 2) (by simp)]
  refine le_antisymm ?_ ?_
  · suffices ∀ (a b : Fin 5), a ≠ b → a ≠ 2 → b ≠ 2 →
        maxFlowVal (dirDelCap (· == 2)) a b ≤ 1 from this s t hst hs ht
    refine forall_fin5' ?_ ?_ ?_ ?_ ?_ <;> refine forall_fin5' ?_ ?_ ?_ ?_ ?_ <;>
      intro hst hs ht
    all_goals try contradiction
    all_goals
      first
      | exact (maxFlowVal_le_arrowSum (dirDelCap_nonneg _) (S := {0}) (by decide)
          (by decide)).trans (by rw [arrowSum_dirCounter_eq]; decide)
      | exact (maxFlowVal_le_arrowSum (dirDelCap_nonneg _) (S := {1}) (by decide)
          (by decide)).trans (by rw [arrowSum_dirCounter_eq]; decide)
      | exact (maxFlowVal_le_arrowSum (dirDelCap_nonneg _) (S := {3}) (by decide)
          (by decide)).trans (by rw [arrowSum_dirCounter_eq]; decide)
      | exact (maxFlowVal_le_arrowSum (dirDelCap_nonneg _) (S := {4}) (by decide)
          (by decide)).trans (by rw [arrowSum_dirCounter_eq]; decide)
  · have to0 : ∀ x : Fin 5, x ≠ 2 →
        ∃ p : ArrowWalk DirCounterHom x 0, ∀ a ∈ p.arrows, 1 ≤ dirDelCap (· == 2) a.2.2 := by
      refine forall_fin5' ?_ ?_ ?_ ?_ ?_
      · exact fun _ ↦ ⟨ArrowWalk.nil 0, by simp⟩
      · exact fun _ ↦ ⟨(((ArrowWalk.nil 1).cons .e13).cons .e34).cons .e40, by simp [dirDelCap]⟩
      · exact fun h ↦ False.elim (h rfl)
      · exact fun _ ↦ ⟨((ArrowWalk.nil 3).cons .e34).cons .e40, by simp [dirDelCap]⟩
      · exact fun _ ↦ ⟨(ArrowWalk.nil 4).cons .e40, by simp [dirDelCap]⟩
    have from0 : ∀ y : Fin 5, y ≠ 2 →
        ∃ p : ArrowWalk DirCounterHom 0 y, ∀ a ∈ p.arrows, 1 ≤ dirDelCap (· == 2) a.2.2 := by
      refine forall_fin5' ?_ ?_ ?_ ?_ ?_
      · exact fun _ ↦ ⟨ArrowWalk.nil 0, by simp⟩
      · exact fun _ ↦ ⟨(ArrowWalk.nil 0).cons .e01, by simp [dirDelCap]⟩
      · exact fun h ↦ False.elim (h rfl)
      · exact fun _ ↦ ⟨((ArrowWalk.nil 0).cons .e01).cons .e13, by simp [dirDelCap]⟩
      · exact fun _ ↦ ⟨(((ArrowWalk.nil 0).cons .e01).cons .e13).cons .e34, by simp [dirDelCap]⟩
    obtain ⟨p1, hp1⟩ := to0 s hs
    obtain ⟨p2, hp2⟩ := from0 t ht
    refine le_maxFlowVal_of_arrowWalk (dirDelCap_nonneg _) hst (p1.comp p2) fun a ha ↦ ?_
    rw [dirWalk_arrows_comp, List.mem_append] at ha
    exact ha.elim (hp1 a) (hp2 a)

private lemma maxFlowVal_dirCounter_other {s t : Fin 5} (hst : s ≠ t) (hs : s ≠ 2) (ht : t ≠ 2)
    (h14 : ¬ (s = 1 ∧ t = 4)) :
    maxFlowVal dirCounterCap s t = 1 := by
  refine le_antisymm ?_ ?_
  · suffices ∀ (a b : Fin 5), a ≠ b → a ≠ 2 → b ≠ 2 → ¬ (a = 1 ∧ b = 4) →
        maxFlowVal dirCounterCap a b ≤ 1 from this s t hst hs ht h14
    refine forall_fin5' ?_ ?_ ?_ ?_ ?_ <;> refine forall_fin5' ?_ ?_ ?_ ?_ ?_ <;>
      intro hst hs ht h14
    all_goals try contradiction
    all_goals
      first
      | exact (maxFlowVal_le_arrowSum dirCounterCap_nonneg (S := {0}) (by decide)
          (by decide)).trans (by rw [arrowSum_dirCounter_eq]; decide)
      | exact (maxFlowVal_le_arrowSum dirCounterCap_nonneg (S := {3}) (by decide)
          (by decide)).trans (by rw [arrowSum_dirCounter_eq]; decide)
      | exact (maxFlowVal_le_arrowSum dirCounterCap_nonneg (S := {4}) (by decide)
          (by decide)).trans (by rw [arrowSum_dirCounter_eq]; decide)
      | exact (maxFlowVal_le_arrowSum dirCounterCap_nonneg (S := {0}ᶜ) (by decide)
          (by decide)).trans (by rw [arrowSum_dirCounter_eq]; decide)
      | exact (maxFlowVal_le_arrowSum dirCounterCap_nonneg (S := {3}ᶜ) (by decide)
          (by decide)).trans (by rw [arrowSum_dirCounter_eq]; decide)
  · calc
      (1 : ℤ) = maxFlowVal (deleteVertsCap dirCounterCap ({2} : Set (Fin 5))) s t :=
        (maxFlowVal_dirCounterDel2 hst hs ht).symm
      _ ≤ maxFlowVal dirCounterCap s t :=
        maxFlowVal_mono (deleteVertsCap_nonneg dirCounterCap_nonneg _)
          (deleteVertsCap_le dirCounterCap_nonneg _) s t

/-- All-pairs vitality of key vertex `2` in `DirCounterHom` is `1`. -/
theorem allPairsVitality_dirCounterCap : allPairsVitality dirCounterCap 2 = 1 := by
  rw [allPairsVitality_eq_sum_erase]
  have hPV : ∀ s ∈ (univ : Finset (Fin 5)).erase 2,
      ∀ t ∈ (univ : Finset (Fin 5)).erase 2,
      pairVitality dirCounterCap 2 s t = if s = 1 ∧ t = 4 then 1 else 0 := by
    intro s hs t ht
    rcases eq_or_ne s t with rfl | hst
    · have : ¬ (s = 1 ∧ s = 4) := by omega
      simp [this]
    · have hs2 : s ≠ 2 := (mem_erase.mp hs).1
      have ht2 : t ≠ 2 := (mem_erase.mp ht).1
      rw [pairVitality_def, maxFlowVal_dirCounterDel2 hst hs2 ht2]
      split_ifs with h14
      · rcases h14 with ⟨rfl, rfl⟩
        rw [maxFlowVal_dirCounter_one_four]
        norm_num
      · rw [maxFlowVal_dirCounter_other hst hs2 ht2 h14, sub_self]
  calc
    ∑ s ∈ (univ : Finset (Fin 5)).erase 2,
        ∑ t ∈ (univ : Finset (Fin 5)).erase 2, pairVitality dirCounterCap 2 s t
      = ∑ s ∈ (univ : Finset (Fin 5)).erase 2,
          ∑ t ∈ (univ : Finset (Fin 5)).erase 2, (if s = 1 ∧ t = 4 then (1 : ℤ) else 0) :=
        sum_congr rfl fun s hs ↦ sum_congr rfl fun t ht ↦ hPV s hs t ht
    _ = ∑ s ∈ (univ : Finset (Fin 5)).erase 2,
          ∑ t : Fin 5, (if s = 1 ∧ t = 4 then (1 : ℤ) else 0) :=
        sum_congr rfl fun s _ ↦ sum_erase_two_fin5' _ (by simp)
    _ = ∑ s : Fin 5, ∑ t : Fin 5, (if s = 1 ∧ t = 4 then (1 : ℤ) else 0) :=
        sum_erase_two_fin5' _ (by simp only [Fin.sum_univ_five]; decide)
    _ = 1 := by simp only [Fin.sum_univ_five]; decide

private lemma maxFlowVal_dirCounterDel3 {s t : Fin 5} (hst : s ≠ t) (hs2 : s ≠ 2) (ht2 : t ≠ 2)
    (hs3 : s ≠ 3) (ht3 : t ≠ 3) :
    maxFlowVal (deleteVertsCap dirCounterCap ({3} : Set (Fin 5))) s t = 1 := by
  rw [deleteVertsCap_dirCounter_eq ({3} : Set (Fin 5)) (· == 3) (by simp)]
  refine le_antisymm ?_ ?_
  · suffices ∀ (a b : Fin 5), a ≠ b → a ≠ 2 → b ≠ 2 → a ≠ 3 → b ≠ 3 →
        maxFlowVal (dirDelCap (· == 3)) a b ≤ 1 from this s t hst hs2 ht2 hs3 ht3
    refine forall_fin5' ?_ ?_ ?_ ?_ ?_ <;> refine forall_fin5' ?_ ?_ ?_ ?_ ?_ <;>
      intro hst hs2 ht2 hs3 ht3
    all_goals try contradiction
    all_goals
      first
      | exact (maxFlowVal_le_arrowSum (dirDelCap_nonneg _) (S := {0}) (by decide)
          (by decide)).trans (by rw [arrowSum_dirCounter_eq]; decide)
      | exact (maxFlowVal_le_arrowSum (dirDelCap_nonneg _) (S := {1}) (by decide)
          (by decide)).trans (by rw [arrowSum_dirCounter_eq]; decide)
      | exact (maxFlowVal_le_arrowSum (dirDelCap_nonneg _) (S := {4}) (by decide)
          (by decide)).trans (by rw [arrowSum_dirCounter_eq]; decide)
  · have to0 : ∀ x : Fin 5, x ≠ 2 → x ≠ 3 →
        ∃ p : ArrowWalk DirCounterHom x 0, ∀ a ∈ p.arrows, 1 ≤ dirDelCap (· == 3) a.2.2 := by
      refine forall_fin5' ?_ ?_ ?_ ?_ ?_
      · exact fun _ _ ↦ ⟨ArrowWalk.nil 0, by simp⟩
      · exact fun _ _ ↦
          ⟨(((ArrowWalk.nil 1).cons .e12).cons .e24).cons .e40, by simp [dirDelCap]⟩
      · exact fun h _ ↦ False.elim (h rfl)
      · exact fun _ h ↦ False.elim (h rfl)
      · exact fun _ _ ↦ ⟨(ArrowWalk.nil 4).cons .e40, by simp [dirDelCap]⟩
    have from0 : ∀ y : Fin 5, y ≠ 2 → y ≠ 3 →
        ∃ p : ArrowWalk DirCounterHom 0 y, ∀ a ∈ p.arrows, 1 ≤ dirDelCap (· == 3) a.2.2 := by
      refine forall_fin5' ?_ ?_ ?_ ?_ ?_
      · exact fun _ _ ↦ ⟨ArrowWalk.nil 0, by simp⟩
      · exact fun _ _ ↦ ⟨(ArrowWalk.nil 0).cons .e01, by simp [dirDelCap]⟩
      · exact fun h _ ↦ False.elim (h rfl)
      · exact fun _ h ↦ False.elim (h rfl)
      · exact fun _ _ ↦
          ⟨(((ArrowWalk.nil 0).cons .e01).cons .e12).cons .e24, by simp [dirDelCap]⟩
    obtain ⟨p1, hp1⟩ := to0 s hs2 hs3
    obtain ⟨p2, hp2⟩ := from0 t ht2 ht3
    refine le_maxFlowVal_of_arrowWalk (dirDelCap_nonneg _) hst (p1.comp p2) fun a ha ↦ ?_
    rw [dirWalk_arrows_comp, List.mem_append] at ha
    exact ha.elim (hp1 a) (hp2 a)

private lemma maxFlowVal_dirCounterDel32 {s t : Fin 5} (hst : s ≠ t) (hs2 : s ≠ 2) (ht2 : t ≠ 2)
    (hs3 : s ≠ 3) (ht3 : t ≠ 3) :
    maxFlowVal (deleteVertsCap (deleteVertsCap dirCounterCap ({3} : Set (Fin 5))) {2}) s t =
      if (s = 0 ∧ t = 4) ∨ (s = 1 ∧ t = 0) ∨ (s = 1 ∧ t = 4) then 0 else 1 := by
  rw [deleteVertsCap_deleteVertsCap,
    deleteVertsCap_dirCounter_eq (({3} : Set (Fin 5)) ∪ {2})
      (fun x ↦ (x == 3) || (x == 2)) (fun x ↦ by simp [Bool.or_eq_true, or_comm])]
  let P23 : Fin 5 → Bool := fun x ↦ (x == 3) || (x == 2)
  suffices ∀ (a b : Fin 5), a ≠ b → a ≠ 2 → b ≠ 2 → a ≠ 3 → b ≠ 3 →
      maxFlowVal (dirDelCap P23) a b =
        if (a = 0 ∧ b = 4) ∨ (a = 1 ∧ b = 0) ∨ (a = 1 ∧ b = 4) then 0 else 1 from
    this s t hst hs2 ht2 hs3 ht3
  refine forall_fin5' ?_ ?_ ?_ ?_ ?_ <;> refine forall_fin5' ?_ ?_ ?_ ?_ ?_ <;>
    intro hst hs2 ht2 hs3 ht3
  all_goals try contradiction
  · split_ifs with hC; · exact absurd hC (by decide)
    exact le_antisymm ((maxFlowVal_le_arrowSum (dirDelCap_nonneg P23) (S := {0}) (by decide)
      (by decide)).trans (by rw [arrowSum_dirCounter_eq]; decide))
      (le_maxFlowVal_of_arrowWalk (dirDelCap_nonneg P23) (by decide)
        ((ArrowWalk.nil 0).cons .e01) (by simp [dirDelCap, P23]))
  · split_ifs with hC; swap; · exact absurd (by decide) hC
    exact le_antisymm ((maxFlowVal_le_arrowSum (dirDelCap_nonneg P23) (S := {0, 1})
      (by decide) (by decide)).trans (by rw [arrowSum_dirCounter_eq]; decide))
      (maxFlowVal_nonneg _ _ _)
  · split_ifs with hC; swap; · exact absurd (by decide) hC
    exact le_antisymm ((maxFlowVal_le_arrowSum (dirDelCap_nonneg P23) (S := {1})
      (by decide) (by decide)).trans (by rw [arrowSum_dirCounter_eq]; decide))
      (maxFlowVal_nonneg _ _ _)
  · split_ifs with hC; swap; · exact absurd (by decide) hC
    exact le_antisymm ((maxFlowVal_le_arrowSum (dirDelCap_nonneg P23) (S := {1})
      (by decide) (by decide)).trans (by rw [arrowSum_dirCounter_eq]; decide))
      (maxFlowVal_nonneg _ _ _)
  · split_ifs with hC; · exact absurd hC (by decide)
    exact le_antisymm ((maxFlowVal_le_arrowSum (dirDelCap_nonneg P23) (S := {4}) (by decide)
      (by decide)).trans (by rw [arrowSum_dirCounter_eq]; decide))
      (le_maxFlowVal_of_arrowWalk (dirDelCap_nonneg P23) (by decide)
        ((ArrowWalk.nil 4).cons .e40) (by simp [dirDelCap, P23]))
  · split_ifs with hC; · exact absurd hC (by decide)
    exact le_antisymm ((maxFlowVal_le_arrowSum (dirDelCap_nonneg P23) (S := {4}) (by decide)
      (by decide)).trans (by rw [arrowSum_dirCounter_eq]; decide))
      (le_maxFlowVal_of_arrowWalk (dirDelCap_nonneg P23) (by decide)
        (((ArrowWalk.nil 4).cons .e40).cons .e01) (by simp [dirDelCap, P23]))

/-- Deleting vertex `3` increases the all-pairs vitality of key vertex `2` in `DirCounterHom`
from `1` to `3`. -/
theorem allPairsVitality_deleteVertsCap_dirCounterCap :
    allPairsVitality (deleteVertsCap dirCounterCap ({3} : Set (Fin 5))) 2 = 3 := by
  rw [allPairsVitality_eq_sum_erase]
  have hPV : ∀ s ∈ (univ : Finset (Fin 5)).erase 2,
      ∀ t ∈ (univ : Finset (Fin 5)).erase 2,
      pairVitality (deleteVertsCap dirCounterCap ({3} : Set (Fin 5))) 2 s t =
        if (s = 0 ∧ t = 4) ∨ (s = 1 ∧ t = 0) ∨ (s = 1 ∧ t = 4) then 1 else 0 := by
    intro s hs t ht
    rcases eq_or_ne s t with rfl | hst
    · have : ¬ ((s = 0 ∧ s = 4) ∨ (s = 1 ∧ s = 0) ∨ (s = 1 ∧ s = 4)) := by omega
      simp [this]
    · by_cases hs3 : s = 3
      · subst hs3
        have : ¬ (((3 : Fin 5) = 0 ∧ t = 4) ∨ ((3 : Fin 5) = 1 ∧ t = 0) ∨
            ((3 : Fin 5) = 1 ∧ t = 4)) := by omega
        simp only [this, ite_false]
        exact pairVitality_deleteVertsCap_of_mem_left dirCounterCap_nonneg 2 (Set.mem_singleton 3) t
      · by_cases ht3 : t = 3
        · subst ht3
          have : ¬ ((s = 0 ∧ (3 : Fin 5) = 4) ∨ (s = 1 ∧ (3 : Fin 5) = 0) ∨
              (s = 1 ∧ (3 : Fin 5) = 4)) := by omega
          simp only [this, ite_false]
          exact pairVitality_deleteVertsCap_of_mem_right dirCounterCap_nonneg 2 s
            (Set.mem_singleton 3)
        · have hs2 : s ≠ 2 := (mem_erase.mp hs).1
          have ht2 : t ≠ 2 := (mem_erase.mp ht).1
          rw [pairVitality_def,
            maxFlowVal_dirCounterDel3 hst hs2 ht2 hs3 ht3,
            maxFlowVal_dirCounterDel32 hst hs2 ht2 hs3 ht3]
          split_ifs <;> norm_num
  calc
    ∑ s ∈ (univ : Finset (Fin 5)).erase 2,
        ∑ t ∈ (univ : Finset (Fin 5)).erase 2,
          pairVitality (deleteVertsCap dirCounterCap ({3} : Set (Fin 5))) 2 s t
      = ∑ s ∈ (univ : Finset (Fin 5)).erase 2,
          ∑ t ∈ (univ : Finset (Fin 5)).erase 2,
            (if (s = 0 ∧ t = 4) ∨ (s = 1 ∧ t = 0) ∨ (s = 1 ∧ t = 4) then (1 : ℤ) else 0) :=
        sum_congr rfl fun s hs ↦ sum_congr rfl fun t ht ↦ hPV s hs t ht
    _ = ∑ s ∈ (univ : Finset (Fin 5)).erase 2,
          ∑ t : Fin 5,
            (if (s = 0 ∧ t = 4) ∨ (s = 1 ∧ t = 0) ∨ (s = 1 ∧ t = 4) then (1 : ℤ) else 0) :=
        sum_congr rfl fun s _ ↦ sum_erase_two_fin5' _ (by simp)
    _ = ∑ s : Fin 5, ∑ t : Fin 5,
          (if (s = 0 ∧ t = 4) ∨ (s = 1 ∧ t = 0) ∨ (s = 1 ∧ t = 4) then (1 : ℤ) else 0) :=
        sum_erase_two_fin5' _ (by simp only [Fin.sum_univ_five]; decide)
    _ = 3 := by simp only [Fin.sum_univ_five]; decide

/-- **Directed-path erratum witness (`arXiv:2302.01227v1`, Theorem 2, )**:
there exists a finite strongly connected, loop-free, nonnegative-capacity directed network where
vertices `i = 3` and `k = 2` do not have two internally vertex-disjoint directed `3`–`2` paths,
yet deleting `3` strictly increases the all-pairs vitality of `2` (`1 < 3`). -/
theorem exists_not_two_directed_paths_strict_vitality_increase :
    ∃ (Q : Fin 5 → Fin 5 → Type) (_ : ∀ u v, Fintype (Q u v)) (cap : Assignment Q ℤ)
      (i k : Fin 5),
      0 ≤ cap ∧ (∀ u, IsEmpty (Q u u)) ∧ @Quiver.IsStronglyConnected (Fin 5) ⟨Q⟩ ∧
      (¬ ∃ P : Fin 2 → ArrowWalk Q i k, (∀ r, (P r).IsPath) ∧ (P 0).InternallyDisjoint (P 1)) ∧
      allPairsVitality cap k < allPairsVitality (deleteVertsCap cap ({i} : Set (Fin 5))) k := by
  refine ⟨DirCounterHom, inferInstance, dirCounterCap, 3, 2,
    dirCounterCap_nonneg, dirCounterHom_loopless, dirCounterHom_isStronglyConnected,
    not_two_directed_paths_dirCounter, ?_⟩
  rw [allPairsVitality_dirCounterCap, allPairsVitality_deleteVertsCap_dirCounterCap]
  omega

end DirectedCounterexample

end Papers.arxiv_2302_01227
