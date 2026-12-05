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

public import Papers.arxiv_2301_01696.Defs
public import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div

/-!
# Bounded-Occurrence 3-CNF Splitting

This module constructs a polynomial-time transformation `splitCNF : CNF ℕ → CNF ℕ` that converts
any `3`-CNF `φ` with `m` clauses into an equisatisfiable `3`-CNF `ψ` with:
- at most `4 * m` clauses (`splitCNF_length_le`),
- all variable indices strictly below `3 * m` (`splitCNF_var_lt`),
- every variable appearing in at most `3` literal occurrences (`splitCNF_occ_le_three`).
-/

public section

namespace Papers.arxiv_2301_01696

open Cslib Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM

private theorem getD_eq_getElem {α : Type*} (l : List α) (d : α) {i : ℕ} (hi : i < l.length) :
    l.getD i d = l[i] := by
  simp [List.getD_eq_getElem?_getD, hi]

private theorem sum_map_le_sum_map {α : Type*} (l : List α) (f g : α → ℕ)
    (h : ∀ x ∈ l, f x ≤ g x) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h a List.mem_cons_self)
      (ih fun x hx => h x (List.mem_cons_of_mem _ hx))

/-- All fresh slot IDs `3 * i + j` where variable `v` occurs in `φ`. -/
def varSlots (φ : CNF ℕ) (v : ℕ) : List ℕ :=
  (List.range φ.length).flatMap fun i =>
    let c := φ.getD i []
    ((List.range c.length).filter fun j => (c.getD j (0, false)).1 == v).map fun j => 3 * i + j

/-- Cycle of implication 2-clauses forcing all variables in `L` to be equal. -/
def eqCycleClauses (L : List ℕ) : CNF ℕ :=
  if L.length ≤ 1 then []
  else (List.range L.length).map fun r =>
    [(L.getD r 0, false), (L.getD ((r + 1) % L.length) 0, true)]

/-- Renamed original clauses using fresh slot variable IDs `3 * i + j`. -/
def renamedClauses (φ : CNF ℕ) : CNF ℕ :=
  (List.range φ.length).map fun i =>
    let c := φ.getD i []
    (List.range c.length).map fun j => (3 * i + j, (c.getD j (0, false)).2)

/-- Bounded-occurrence `3`-CNF equivalent to `φ` (or `[[]]` if `φ` has a clause wider than 3). -/
def splitCNF (φ : CNF ℕ) : CNF ℕ :=
  if φ.all (fun c => decide (c.length ≤ 3)) then
    renamedClauses φ ++ φ.distinctVars.flatMap fun v => eqCycleClauses (varSlots φ v)
  else [[]]

theorem mem_varSlots_iff (φ : CNF ℕ) (v u : ℕ) :
    u ∈ varSlots φ v ↔
      ∃ i < φ.length, ∃ j < (φ.getD i []).length,
        ((φ.getD i []).getD j (0, false)).1 = v ∧ 3 * i + j = u := by
  unfold varSlots
  simp only [List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter, beq_iff_eq]
  constructor
  · rintro ⟨i, hi, j, ⟨hj, hv⟩, rfl⟩; exact ⟨i, hi, j, hj, hv, rfl⟩
  · rintro ⟨i, hi, j, hj, hv, rfl⟩; exact ⟨i, hi, j, ⟨hj, hv⟩, rfl⟩

theorem varSlots_nodup {φ : CNF ℕ} (h3 : ∀ c ∈ φ, c.length ≤ 3) (v : ℕ) :
    (varSlots φ v).Nodup := by
  unfold varSlots
  rw [List.nodup_flatMap]
  refine ⟨fun i _ => ?_, ?_⟩
  · refine (List.nodup_range.filter _).map_on ?_
    intro j₁ _ j₂ _ hEq; omega
  · refine List.nodup_range.imp_of_mem fun {i₁ i₂} hi₁ hi₂ hne => ?_
    intro u hu₁ hu₂
    simp only [List.mem_map, List.mem_filter, List.mem_range] at hu₁ hu₂
    rcases hu₁ with ⟨j₁, ⟨hj₁, _⟩, rfl⟩
    rcases hu₂ with ⟨j₂, ⟨hj₂, _⟩, hEq⟩
    have hc₁ : (φ.getD i₁ []).length ≤ 3 := by
      have hi1 := List.mem_range.mp hi₁
      rw [getD_eq_getElem _ _ hi1]; exact h3 _ (List.getElem_mem hi1)
    have hc₂ : (φ.getD i₂ []).length ≤ 3 := by
      have hi2 := List.mem_range.mp hi₂
      rw [getD_eq_getElem _ _ hi2]; exact h3 _ (List.getElem_mem hi2)
    omega

theorem varSlots_disjoint {φ : CNF ℕ} (h3 : ∀ c ∈ φ, c.length ≤ 3) {v₁ v₂ : ℕ} (hne : v₁ ≠ v₂)
    {u : ℕ} (h1 : u ∈ varSlots φ v₁) (h2 : u ∈ varSlots φ v₂) : False := by
  obtain ⟨i₁, hi₁, j₁, hj₁, hv₁, rfl⟩ := (mem_varSlots_iff φ v₁ u).mp h1
  obtain ⟨i₂, hi₂, j₂, hj₂, hv₂, hEq⟩ := (mem_varSlots_iff φ v₂ _).mp h2
  have hc₁ : (φ.getD i₁ []).length ≤ 3 := by
    rw [getD_eq_getElem _ _ hi₁]; exact h3 _ (List.getElem_mem hi₁)
  have hc₂ : (φ.getD i₂ []).length ≤ 3 := by
    rw [getD_eq_getElem _ _ hi₂]; exact h3 _ (List.getElem_mem hi₂)
  have hi_eq : i₁ = i₂ := by omega
  have hj_eq : j₁ = j₂ := by omega
  subst hi_eq; subst hj_eq
  exact hne (hv₁.symm.trans hv₂)

theorem splitCNF_width_le (φ : CNF ℕ) : ∀ c ∈ splitCNF φ, c.length ≤ 3 := by
  unfold splitCNF
  split_ifs with h3
  · have h3' : ∀ c ∈ φ, c.length ≤ 3 := by simpa [List.all_eq_true] using h3
    intro c hc
    rcases List.mem_append.mp hc with h1 | h2
    · unfold renamedClauses at h1
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h1
      have hi' := List.mem_range.mp hi
      rw [List.length_map, List.length_range, getD_eq_getElem _ _ hi']
      exact h3' _ (List.getElem_mem hi')
    · obtain ⟨v, _, hv⟩ := List.mem_flatMap.mp h2
      unfold eqCycleClauses at hv
      split_ifs at hv
      · simp at hv
      · obtain ⟨r, _, rfl⟩ := List.mem_map.mp hv
        simp
  · intro c hc; simp only [List.mem_singleton] at hc; subst hc; decide

theorem splitCNF_length_le (φ : CNF ℕ) : (splitCNF φ).length ≤ 4 * φ.length := by
  unfold splitCNF
  split_ifs with h3
  · have h3' : ∀ c ∈ φ, c.length ≤ 3 := by simpa [List.all_eq_true] using h3
    rw [List.length_append, renamedClauses, List.length_map, List.length_range]
    have hsum_cyc : (φ.distinctVars.flatMap fun v => eqCycleClauses (varSlots φ v)).length ≤
        (φ.distinctVars.flatMap fun v => varSlots φ v).length := by
      simp only [List.length_flatMap]
      refine sum_map_le_sum_map φ.distinctVars _ _ fun v _ => ?_
      unfold eqCycleClauses
      split_ifs <;> simp
    have hnod_all : (φ.distinctVars.flatMap fun v => varSlots φ v).Nodup := by
      rw [List.nodup_flatMap]
      refine ⟨fun v _ => varSlots_nodup h3' v, ?_⟩
      refine (CNF.nodup_distinctVars φ).imp_of_mem fun {v₁ v₂} _ _ hne => ?_
      intro u h1 h2
      exact varSlots_disjoint h3' hne h1 h2
    have hsub : (φ.distinctVars.flatMap fun v => varSlots φ v).toFinset ⊆
        (List.range (3 * φ.length)).toFinset := by
      intro u hu
      rw [List.mem_toFinset] at hu ⊢
      obtain ⟨v, _, hv⟩ := List.mem_flatMap.mp hu
      obtain ⟨i, hi, j, hj, _, rfl⟩ := (mem_varSlots_iff φ v u).mp hv
      have hc : (φ.getD i []).length ≤ 3 := by
        rw [getD_eq_getElem _ _ hi]; exact h3' _ (List.getElem_mem hi)
      exact List.mem_range.mpr (by omega)
    have hcard := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup hnod_all, List.toFinset_card_of_nodup List.nodup_range,
      List.length_range] at hcard
    omega
  · have hne : φ ≠ [] := by
      intro hempty; subst hempty; simp at h3
    have hpos : 1 ≤ φ.length := List.length_pos_of_ne_nil hne
    simp; omega

theorem splitCNF_var_lt (φ : CNF ℕ) : ∀ c ∈ splitCNF φ, ∀ l ∈ c, l.1 < 3 * φ.length := by
  unfold splitCNF
  split_ifs with h3
  · have h3' : ∀ c ∈ φ, c.length ≤ 3 := by simpa [List.all_eq_true] using h3
    intro c hc l hl
    rcases List.mem_append.mp hc with h1 | h2
    · unfold renamedClauses at h1
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h1
      have hi' := List.mem_range.mp hi
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hl
      have hj' := List.mem_range.mp hj
      have hc' : (φ.getD i []).length ≤ 3 := by
        rw [getD_eq_getElem _ _ hi']; exact h3' _ (List.getElem_mem hi')
      dsimp only; omega
    · obtain ⟨v, _, hv⟩ := List.mem_flatMap.mp h2
      unfold eqCycleClauses at hv
      split_ifs at hv with hlen
      · simp at hv
      · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hv
        have hr' := List.mem_range.mp hr
        have hmem_slot : l.1 ∈ varSlots φ v := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl
          · rw [getD_eq_getElem _ _ hr']; exact List.getElem_mem hr'
          · have hmod : (r + 1) % (varSlots φ v).length < (varSlots φ v).length :=
              Nat.mod_lt _ (by omega)
            rw [getD_eq_getElem _ _ hmod]; exact List.getElem_mem hmod
        obtain ⟨i, hi, j, hj, _, hEq⟩ := (mem_varSlots_iff φ v l.1).mp hmem_slot
        have hc' : (φ.getD i []).length ≤ 3 := by
          rw [getD_eq_getElem _ _ hi]; exact h3' _ (List.getElem_mem hi)
        omega
  · intro c hc l hl; simp only [List.mem_singleton] at hc; subst hc; simp at hl

/-- Every variable `u` occurs at most `3` times across all clauses of `splitCNF φ`. -/
theorem splitCNF_occ_le_three (φ : CNF ℕ) (u : ℕ) :
    ((splitCNF φ).flatMap fun c => c.filter fun l => l.1 == u).length ≤ 3 := by
  unfold splitCNF
  split_ifs with h3
  · have h3' : ∀ c ∈ φ, c.length ≤ 3 := by simpa [List.all_eq_true] using h3
    rw [List.flatMap_append, List.length_append]
    have h1 : ((renamedClauses φ).flatMap fun c => c.filter fun l => l.1 == u).length ≤ 1 := by
      have hsub : ((renamedClauses φ).flatMap fun c => c.filter fun l => l.1 == u).length =
          ((List.range φ.length).flatMap fun i =>
            ((List.range (φ.getD i []).length).filter fun j => (3 * i + j) == u)).length := by
        unfold renamedClauses
        rw [List.flatMap_map]
        simp only [List.length_flatMap]
        congr 1
        refine List.map_congr_left fun i _ => ?_
        rw [List.filter_map, List.length_map]; rfl
      rw [hsub]
      set L := (List.range φ.length).flatMap fun i =>
        ((List.range (φ.getD i []).length).filter fun j => (3 * i + j) == u)
      have hlen : L.length ≤ 1 := by
        have hpair : L.length =
            ((List.range φ.length).flatMap fun i =>
              ((List.range (φ.getD i []).length).filter fun j => (3 * i + j) == u).map
                fun j => (i, j)).length := by
          dsimp only [L]
          simp only [List.length_flatMap]
          congr 1; refine List.map_congr_left fun i _ => by rw [List.length_map]
        rw [hpair]
        set P := (List.range φ.length).flatMap fun i =>
          ((List.range (φ.getD i []).length).filter fun j => (3 * i + j) == u).map
            fun j => (i, j)
        have hnod : P.Nodup := by
          rw [List.nodup_flatMap]
          refine ⟨fun i _ => (List.nodup_range.filter _).map (fun _ _ h => (Prod.mk.inj h).2), ?_⟩
          refine List.nodup_range.imp_of_mem fun {i₁ i₂} _ _ hne => ?_
          intro p hp1 hp2
          simp only [List.mem_map, List.mem_filter] at hp1 hp2
          rcases hp1 with ⟨_, _, rfl⟩; rcases hp2 with ⟨_, _, hEq⟩
          exact hne (Prod.mk.inj hEq).1.symm
        have huniq : ∀ p₁ ∈ P, ∀ p₂ ∈ P, p₁ = p₂ := fun p₁ hp1 p₂ hp2 => by
          simp only [P, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
            beq_iff_eq] at hp1 hp2
          rcases hp1 with ⟨i₁, hi₁, j₁, ⟨hj₁, heq₁⟩, rfl⟩
          rcases hp2 with ⟨i₂, hi₂, j₂, ⟨hj₂, heq₂⟩, rfl⟩
          have hc₁ : (φ.getD i₁ []).length ≤ 3 := by
            rw [getD_eq_getElem _ _ hi₁]; exact h3' _ (List.getElem_mem hi₁)
          have hc₂ : (φ.getD i₂ []).length ≤ 3 := by
            rw [getD_eq_getElem _ _ hi₂]; exact h3' _ (List.getElem_mem hi₂)
          exact Prod.ext (by omega) (by omega)
        cases hP : P with
        | nil => simp
        | cons a t =>
          have hnil : t = [] := by
            cases t with
            | nil => rfl
            | cons b t' =>
              rw [hP] at hnod
              have hne : a ≠ b := (List.nodup_cons.mp hnod).1 ∘ fun h => h ▸ List.mem_cons_self
              have heq := huniq a (hP ▸ List.mem_cons_self) b
                (hP ▸ List.mem_cons_of_mem _ List.mem_cons_self)
              exact absurd heq hne
          simp [hnil]
      exact hlen
    have hsum_ite : ∀ (xs : List ℕ) (p : ℕ → Prop) [DecidablePred p],
        (xs.map fun r => if p r then 1 else 0).sum = (xs.filter fun r => decide (p r)).length := by
      intro xs p _
      induction xs with
      | nil => simp
      | cons a t ih =>
        simp only [List.map_cons, List.sum_cons, List.filter_cons]
        by_cases h : p a <;> simp [h, ih, Nat.add_comm]
    have hcyc_le : ∀ (L : List ℕ), L.Nodup →
        ((eqCycleClauses L).flatMap fun c => c.filter fun l => l.1 == u).length ≤
          if u ∈ L then 2 else 0 := fun L hnod => by
      unfold eqCycleClauses
      split_ifs with hlen hu hu
      · simp
      · simp
      · rw [List.flatMap_map, List.length_flatMap]
        have hstep : ∀ r ∈ List.range L.length,
            ([(L.getD r 0, false), (L.getD ((r + 1) % L.length) 0, true)].filter
              fun l => l.1 == u).length =
            (if L.getD r 0 = u then 1 else 0) +
              (if L.getD ((r + 1) % L.length) 0 = u then 1 else 0) := fun r _ => by
          set a := L.getD r 0
          set b := L.getD ((r + 1) % L.length) 0
          by_cases hA : a = u <;> by_cases hB : b = u <;> simp [hA, hB]
        have hmap_eq : ((List.range L.length).map fun r =>
            ([(L.getD r 0, false), (L.getD ((r + 1) % L.length) 0, true)].filter
              fun l => l.1 == u).length).sum =
            ((List.range L.length).map fun r => if L.getD r 0 = u then 1 else 0).sum +
            ((List.range L.length).map fun r =>
              if L.getD ((r + 1) % L.length) 0 = u then 1 else 0).sum := by
          rw [← List.sum_map_add]
          congr 1; exact List.map_congr_left hstep
        rw [hmap_eq]
        have hcount1 : ((List.range L.length).map fun r =>
            if L.getD r 0 = u then 1 else 0).sum ≤ 1 := by
          rw [hsum_ite]
          set F := (List.range L.length).filter fun r => decide (L.getD r 0 = u)
          have hnodF : F.Nodup := List.nodup_range.filter _
          have huniqF : ∀ r₁ ∈ F, ∀ r₂ ∈ F, r₁ = r₂ := fun r₁ hr1 r₂ hr2 => by
            simp only [F, List.mem_filter, List.mem_range, decide_eq_true_eq] at hr1 hr2
            have he1 : L[r₁]'hr1.1 = u := by rw [← getD_eq_getElem L 0 hr1.1]; exact hr1.2
            have he2 : L[r₂]'hr2.1 = u := by rw [← getD_eq_getElem L 0 hr2.1]; exact hr2.2
            exact (List.Nodup.getElem_inj_iff hnod).mp (he1.trans he2.symm)
          cases hF : F with
          | nil => simp
          | cons a t =>
            cases t with
            | nil => simp
            | cons b t' =>
              rw [hF] at hnodF
              have hne : a ≠ b := (List.nodup_cons.mp hnodF).1 ∘ fun h => h ▸ List.mem_cons_self
              exact absurd (huniqF a (hF ▸ List.mem_cons_self) b
                (hF ▸ List.mem_cons_of_mem _ List.mem_cons_self)) hne
        have hcount2 : ((List.range L.length).map fun r =>
            if L.getD ((r + 1) % L.length) 0 = u then 1 else 0).sum ≤ 1 := by
          rw [hsum_ite]
          set F := (List.range L.length).filter fun r => decide (L.getD ((r + 1) % L.length) 0 = u)
          have hnodF : F.Nodup := List.nodup_range.filter _
          have huniqF : ∀ r₁ ∈ F, ∀ r₂ ∈ F, r₁ = r₂ := fun r₁ hr1 r₂ hr2 => by
            simp only [F, List.mem_filter, List.mem_range, decide_eq_true_eq] at hr1 hr2
            have hm1 : (r₁ + 1) % L.length < L.length := Nat.mod_lt _ (by omega)
            have hm2 : (r₂ + 1) % L.length < L.length := Nat.mod_lt _ (by omega)
            have he1 : L[(r₁ + 1) % L.length]'hm1 = u := by
              rw [← getD_eq_getElem L 0 hm1]; exact hr1.2
            have he2 : L[(r₂ + 1) % L.length]'hm2 = u := by
              rw [← getD_eq_getElem L 0 hm2]; exact hr2.2
            have hmod_eq : (r₁ + 1) % L.length = (r₂ + 1) % L.length :=
              (List.Nodup.getElem_inj_iff hnod).mp (he1.trans he2.symm)
            by_cases h1 : r₁ + 1 = L.length <;> by_cases h2 : r₂ + 1 = L.length
            · omega
            · rw [h1, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hmod_eq; omega
            · rw [h2, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hmod_eq; omega
            · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod_eq; omega
          cases hF : F with
          | nil => simp
          | cons a t =>
            cases t with
            | nil => simp
            | cons b t' =>
              rw [hF] at hnodF
              have hne : a ≠ b := (List.nodup_cons.mp hnodF).1 ∘ fun h => h ▸ List.mem_cons_self
              exact absurd (huniqF a (hF ▸ List.mem_cons_self) b
                (hF ▸ List.mem_cons_of_mem _ List.mem_cons_self)) hne
        omega
      · rw [List.flatMap_map, List.length_flatMap]
        have hzero : ∀ r ∈ List.range L.length,
            ([(L.getD r 0, false), (L.getD ((r + 1) % L.length) 0, true)].filter
              fun l => l.1 == u).length = 0 := fun r hr => by
          have hr' := List.mem_range.mp hr
          have hm : (r + 1) % L.length < L.length := Nat.mod_lt _ (by omega)
          set a := L.getD r 0
          set b := L.getD ((r + 1) % L.length) 0
          have hne1 : a ≠ u := fun h => by
            apply hu
            rw [← h, show a = L.getD r 0 from rfl, getD_eq_getElem _ _ hr']
            exact List.getElem_mem hr'
          have hne2 : b ≠ u := fun h => by
            apply hu
            rw [← h, show b = L.getD ((r + 1) % L.length) 0 from rfl, getD_eq_getElem _ _ hm]
            exact List.getElem_mem hm
          simp [hne1, hne2]
        have hmap0 : ((List.range L.length).map fun r =>
            ([(L.getD r 0, false), (L.getD ((r + 1) % L.length) 0, true)].filter
              fun l => l.1 == u).length) = List.replicate L.length 0 := by
          apply List.ext_getElem (by simp)
          intro i hi _
          simp only [List.getElem_map, List.getElem_range, List.getElem_replicate]
          exact hzero i (List.mem_range.mpr (by simpa using hi))
        rw [hmap0, List.sum_replicate, smul_zero]
    have h2 : ((φ.distinctVars.flatMap fun v => eqCycleClauses (varSlots φ v)).flatMap
        fun c => c.filter fun l => l.1 == u).length ≤ 2 := by
      rw [List.flatMap_assoc, List.length_flatMap]
      have hsum_le : (φ.distinctVars.map fun v =>
          ((eqCycleClauses (varSlots φ v)).flatMap fun c =>
            c.filter fun l => l.1 == u).length).sum ≤
          (φ.distinctVars.map fun v => if u ∈ varSlots φ v then 2 else 0).sum :=
        sum_map_le_sum_map φ.distinctVars _ _ fun v _ => hcyc_le _ (varSlots_nodup h3' v)
      have hsum_at_most_one : (φ.distinctVars.map fun v => if u ∈ varSlots φ v then 2 else 0).sum ≤
        2 := by
        have hnod_vs := CNF.nodup_distinctVars φ
        have hfilt : (φ.distinctVars.map fun v => if u ∈ varSlots φ v then 2 else 0).sum =
            2 * (φ.distinctVars.filter fun v => decide (u ∈ varSlots φ v)).length := by
          clear hnod_vs hsum_le hcyc_le h1 hsum_ite
          induction φ.distinctVars with
          | nil => simp
          | cons a t ih =>
            simp only [List.map_cons, List.sum_cons, List.filter_cons]
            by_cases h : u ∈ varSlots φ a <;> simp [h, ih]; omega
        rw [hfilt]
        set F := φ.distinctVars.filter fun v => decide (u ∈ varSlots φ v)
        have hnodF : F.Nodup := hnod_vs.filter _
        cases hF : F with
        | nil => simp
        | cons v₁ t =>
          cases t with
          | nil => simp
          | cons v₂ t' =>
            rw [hF] at hnodF
            have hne : v₁ ≠ v₂ := (List.nodup_cons.mp hnodF).1 ∘ fun h => h ▸ List.mem_cons_self
            have hmem1 : u ∈ varSlots φ v₁ := by
              have : v₁ ∈ F := hF ▸ List.mem_cons_self
              exact decide_eq_true_eq.mp (List.mem_filter.mp this).2
            have hmem2 : u ∈ varSlots φ v₂ := by
              have : v₂ ∈ F := hF ▸ List.mem_cons_of_mem _ List.mem_cons_self
              exact decide_eq_true_eq.mp (List.mem_filter.mp this).2
            exact absurd (varSlots_disjoint h3' hne hmem1 hmem2) id
      omega
    omega
  · simp

/-- `splitCNF φ` is equisatisfiable with `φ` as a `ThreeSAT` instance. -/
theorem splitCNF_mem_threeSAT_iff (φ : CNF ℕ) :
    splitCNF φ ∈ ThreeSAT ↔ φ ∈ ThreeSAT := by
  unfold splitCNF
  split_ifs with h3
  · have h3' : ∀ c ∈ φ, c.length ≤ 3 := by simpa [List.all_eq_true] using h3
    constructor
    · rintro ⟨_, y, hy⟩
      refine ⟨h3', fun v => y ((varSlots φ v).headD 0), ?_⟩
      rw [CNF.eval_eq_true_iff] at hy ⊢
      have hconst : ∀ v ∈ φ.distinctVars, ∀ r < (varSlots φ v).length,
          y ((varSlots φ v).getD r 0) = y ((varSlots φ v).headD 0) := by
        intro v hv
        set L := varSlots φ v
        by_cases hlen : L.length ≤ 1
        · intro r hr
          have hr0 : r = 0 := by omega
          subst hr0
          cases hL : L with
          | nil => rw [hL] at hr; simp at hr
          | cons a _ => simp
        · have himp : ∀ r < L.length,
              y (L.getD r 0) = true → y (L.getD ((r + 1) % L.length) 0) = true := by
            intro r hr hyr
            have hcmem : [(L.getD r 0, false), (L.getD ((r + 1) % L.length) 0, true)] ∈
                renamedClauses φ ++ φ.distinctVars.flatMap fun v => eqCycleClauses (varSlots φ v) :=
              List.mem_append_right _ (List.mem_flatMap.mpr ⟨v, hv, by
                unfold eqCycleClauses
                have hlen' : ¬(varSlots φ v).length ≤ 1 := hlen
                simp only [hlen', ↓reduceIte]
                exact List.mem_map.mpr ⟨r, List.mem_range.mpr hr, rfl⟩⟩)
            have heval := hy _ hcmem
            simp only [Clause.eval, List.any_cons, List.any_nil, Bool.or_false,
              Literal.eval, hyr] at heval
            simpa using heval
          have hstep_k : ∀ k r, r < L.length →
              y (L.getD r 0) = true → y (L.getD ((r + k) % L.length) 0) = true := by
            intro k
            induction k with
            | zero => intro r hr h; rwa [Nat.add_zero, Nat.mod_eq_of_lt hr]
            | succ k ih =>
              intro r hr h
              have h1 := ih r hr h
              have h2 := himp _ (Nat.mod_lt _ (by omega)) h1
              have hmod : ((r + k) % L.length + 1) % L.length = (r + (k + 1)) % L.length := by
                rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
              rwa [hmod] at h2
          intro r hr
          have hhead : L.headD 0 = L.getD 0 0 := by cases L <;> rfl
          rw [hhead]
          apply Bool.eq_iff_iff.mpr
          constructor
          · intro hyr
            have h := hstep_k (L.length - r) r hr hyr
            have hmod : (r + (L.length - r)) % L.length = 0 := by
              rw [Nat.add_sub_of_le hr.le, Nat.mod_self]
            rwa [hmod] at h
          · intro hy0
            have h := hstep_k r 0 (by omega) hy0
            rwa [Nat.zero_add, Nat.mod_eq_of_lt hr] at h
      intro c hc
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
      have hcmem : (List.range (φ.getD i []).length).map
          (fun j => (3 * i + j, ((φ.getD i []).getD j (0, false)).2)) ∈
          renamedClauses φ ++ φ.distinctVars.flatMap fun v => eqCycleClauses (varSlots φ v) :=
        List.mem_append_left _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)
      have heval := hy _ hcmem
      rw [Clause.eval_eq_true_iff] at heval ⊢
      obtain ⟨l, hl, hly⟩ := heval
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hl
      have hj' : j < (φ.getD i []).length := List.mem_range.mp hj
      have hget_c : φ.getD i [] = φ[i] := getD_eq_getElem φ [] hi
      rw [hget_c] at hj'
      refine ⟨φ[i][j], List.getElem_mem hj', ?_⟩
      set v := (φ[i][j]).1
      have hv_mem : v ∈ φ.distinctVars := by
        rw [CNF.mem_distinctVars, CNF.mem_vars]
        exact ⟨φ[i], List.getElem_mem hi, (φ[i][j]).2, List.getElem_mem hj'⟩
      have hslot_mem : 3 * i + j ∈ varSlots φ v :=
        (mem_varSlots_iff φ v (3 * i + j)).mpr ⟨i, hi, j, by rwa [hget_c],
          by rw [hget_c, getD_eq_getElem _ _ hj'], rfl⟩
      obtain ⟨r, hr, hr_eq⟩ := List.mem_iff_getElem.mp hslot_mem
      have hyeq : y ((varSlots φ v).headD 0) = y (3 * i + j) := by
        have := hconst v hv_mem r hr
        rw [getD_eq_getElem _ _ hr, hr_eq] at this
        exact this.symm
      dsimp only [Literal.eval] at hly ⊢
      rw [hyeq]
      rw [hget_c, getD_eq_getElem _ _ hj'] at hly
      exact hly
    · rintro ⟨_, x, hx⟩
      refine ⟨splitCNF_width_le φ |> fun h => by simpa [splitCNF, h3] using h,
        fun u => x (((φ.getD (u / 3) []).getD (u % 3) (0, false)).1), ?_⟩
      rw [CNF.eval_eq_true_iff] at hx ⊢
      intro c hc
      rcases List.mem_append.mp hc with h1 | h2
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h1
        have hi' := List.mem_range.mp hi
        have hget_c : φ.getD i [] = φ[i] := getD_eq_getElem φ [] hi'
        have hci : φ[i].length ≤ 3 := h3' _ (List.getElem_mem hi')
        have heval := hx _ (List.getElem_mem hi')
        rw [Clause.eval_eq_true_iff] at heval ⊢
        obtain ⟨l, hl, hlx⟩ := heval
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hl
        refine ⟨(3 * i + j, (φ[i][j]).2), ?_, ?_⟩
        · refine List.mem_map.mpr ⟨j, List.mem_range.mpr (by rwa [hget_c]), ?_⟩
          rw [hget_c, getD_eq_getElem _ _ hj]
        · dsimp only [Literal.eval] at hlx ⊢
          have hdiv : (3 * i + j) / 3 = i := by omega
          have hmod : (3 * i + j) % 3 = j := by omega
          rw [hdiv, hmod, hget_c, getD_eq_getElem _ _ hj]
          exact hlx
      · obtain ⟨v, _, hv⟩ := List.mem_flatMap.mp h2
        unfold eqCycleClauses at hv
        split_ifs at hv with hlen
        · simp at hv
        · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hv
          have hr' := List.mem_range.mp hr
          have hm : (r + 1) % (varSlots φ v).length < (varSlots φ v).length :=
            Nat.mod_lt _ (by omega)
          have hval : ∀ u ∈ varSlots φ v,
              ((φ.getD (u / 3) []).getD (u % 3) (0, false)).1 = v := fun u hu => by
            obtain ⟨i, hi, j, hj, hveq, rfl⟩ := (mem_varSlots_iff φ v u).mp hu
            have hci : (φ.getD i []).length ≤ 3 := by
              rw [getD_eq_getElem _ _ hi]; exact h3' _ (List.getElem_mem hi)
            have hdiv : (3 * i + j) / 3 = i := by omega
            have hmod : (3 * i + j) % 3 = j := by omega
            rw [hdiv, hmod]; exact hveq
          have hm1 : (varSlots φ v).getD r 0 ∈ varSlots φ v := by
            rw [getD_eq_getElem _ _ hr']; exact List.getElem_mem hr'
          have hm2 : (varSlots φ v).getD ((r + 1) % (varSlots φ v).length) 0 ∈ varSlots φ v := by
            rw [getD_eq_getElem _ _ hm]; exact List.getElem_mem hm
          have hv1 := hval _ hm1
          have hv2 := hval _ hm2
          simp only [Clause.eval, List.any_cons, List.any_nil, Bool.or_false,
            Literal.eval, hv1, hv2]
          cases x v <;> decide
  · constructor
    · rintro ⟨_, x, hx⟩; simp [CNF.eval, Clause.eval] at hx
    · rintro ⟨h3', _, _⟩
      have hall : φ.all (fun c => decide (c.length ≤ 3)) = true :=
        List.all_eq_true.mpr fun c hc => decide_eq_true (h3' c hc)
      exact absurd hall h3

theorem computableInPolyTime_splitCNF :
    ComputableInPolyTime splitCNF encCNF encCNF := by
  have hcond : ComputableInPolyTime
      (fun φ : CNF ℕ => φ.all fun c => decide (c.length ≤ 3)) encCNF encBool := by
    unfold encCNF
    exact ComputableInPolyTime.allWithInput
      (test := fun (_ : CNF ℕ) (c : Clause ℕ) => decide (c.length ≤ 3))
      (ComputableInPolyTime.id' (encIn := encList (encList (encPair encNat encBool))))
      (ComputableInPolyTime.unary_le'
        ((ComputableInPolyTime.length (enc := encPair encNat encBool)).comp
          (ComputableInPolyTime.snd (encList (encList (encPair encNat encBool)))
            (encList (encPair encNat encBool))))
        (ComputableInPolyTime.const 3))
  have hren : ComputableInPolyTime renamedClauses encCNF encCNF := by
    unfold renamedClauses encCNF
    let encC := encList (encPair encNat encBool)
    let encF := encList encC
    have hrange : ComputableInPolyTime (fun φ : CNF ℕ => List.range φ.length)
        encF (encList encUnary) :=
      ComputableInPolyTime.range.comp (ComputableInPolyTime.length (enc := encC))
    refine ComputableInPolyTime.mapWithInput
      (f := fun (φ : CNF ℕ) (i : ℕ) =>
        let c := φ.getD i []
        (List.range c.length).map fun j => (3 * i + j, (c.getD j (0, false)).2)) hrange ?_
    let encP := encPair encF encUnary
    have hφ := ComputableInPolyTime.fst encF encUnary
    have hi := ComputableInPolyTime.snd encF encUnary
    have hc : ComputableInPolyTime (fun p : CNF ℕ × ℕ => p.1.getD p.2 []) encP encC :=
      ComputableInPolyTime.listGetDWithInput hφ hi []
    have hcrange : ComputableInPolyTime (fun p : CNF ℕ × ℕ => List.range (p.1.getD p.2 []).length)
        encP (encList encUnary) :=
      ComputableInPolyTime.range.comp
        ((ComputableInPolyTime.length (enc := encPair encNat encBool)).comp hc)
    refine ComputableInPolyTime.mapWithInput
      (f := fun (p : CNF ℕ × ℕ) (j : ℕ) => (3 * p.2 + j, ((p.1.getD p.2 []).getD j (0, false)).2))
      hcrange ?_
    let encQ := encPair encP encUnary
    have hiQ := hi.comp (ComputableInPolyTime.fst encP encUnary)
    have hjQ := ComputableInPolyTime.snd encP encUnary
    have hcQ := hc.comp (ComputableInPolyTime.fst encP encUnary)
    have hslot : ComputableInPolyTime (fun q : (CNF ℕ × ℕ) × ℕ => 3 * q.1.2 + q.2) encQ encNat :=
      ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.unary_add'
          (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 3) hiQ) hjQ)
    have hpol : ComputableInPolyTime
        (fun q : (CNF ℕ × ℕ) × ℕ => ((q.1.1.getD q.1.2 []).getD q.2 (0, false)).2) encQ encBool :=
      (ComputableInPolyTime.snd encNat encBool).comp
        (ComputableInPolyTime.listGetDWithInput hcQ hjQ (0, false))
    exact hslot.prod hpol
  have hslots : ComputableInPolyTime (fun p : CNF ℕ × ℕ => varSlots p.1 p.2)
      (encPair encCNF encNat) (encList encNat) := by
    unfold varSlots encCNF
    let encC := encList (encPair encNat encBool)
    let encF := encList encC
    let encP := encPair encF encNat
    have hφ := ComputableInPolyTime.fst encF encNat
    have hv := ComputableInPolyTime.snd encF encNat
    have hrange : ComputableInPolyTime (fun p : CNF ℕ × ℕ => List.range p.1.length)
        encP (encList encUnary) :=
      ComputableInPolyTime.range.comp ((ComputableInPolyTime.length (enc := encC)).comp hφ)
    refine ComputableInPolyTime.flatMapWithInput
      (f := fun (p : CNF ℕ × ℕ) (i : ℕ) =>
        let c := p.1.getD i []
        ((List.range c.length).filter fun j => (c.getD j (0, false)).1 == p.2).map
          fun j => 3 * i + j) hrange ?_
    let encQ := encPair encP encUnary
    have hφQ := hφ.comp (ComputableInPolyTime.fst encP encUnary)
    have hvQ := hv.comp (ComputableInPolyTime.fst encP encUnary)
    have hiQ := ComputableInPolyTime.snd encP encUnary
    have hcQ := ComputableInPolyTime.listGetDWithInput hφQ hiQ []
    have hcrange := ComputableInPolyTime.range.comp
      ((ComputableInPolyTime.length (enc := encPair encNat encBool)).comp hcQ)
    have hfilt : ComputableInPolyTime
        (fun q : (CNF ℕ × ℕ) × ℕ =>
          (List.range (q.1.1.getD q.2 []).length).filter fun j =>
            ((q.1.1.getD q.2 []).getD j (0, false)).1 == q.1.2) encQ (encList encUnary) := by
      refine ComputableInPolyTime.filterWithInput
        (test := fun (q : (CNF ℕ × ℕ) × ℕ) (j : ℕ) =>
          ((q.1.1.getD q.2 []).getD j (0, false)).1 == q.1.2) hcrange ?_
      have hcR := hcQ.comp (ComputableInPolyTime.fst encQ encUnary)
      have hvR := hvQ.comp (ComputableInPolyTime.fst encQ encUnary)
      have hjR := ComputableInPolyTime.snd encQ encUnary
      have hvar := (ComputableInPolyTime.fst encNat encBool).comp
        (ComputableInPolyTime.listGetDWithInput hcR hjR (0, false))
      exact (ComputableInPolyTime.decide_eq' hvar hvR).of_enc_eq fun _ =>
        congrArg encBool (by rw [Bool.eq_iff_iff]; simp)
    refine ComputableInPolyTime.mapWithInput
      (f := fun (q : (CNF ℕ × ℕ) × ℕ) (j : ℕ) => 3 * q.2 + j) hfilt ?_
    exact ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 3)
          (hiQ.comp (ComputableInPolyTime.fst encQ encUnary)))
        (ComputableInPolyTime.snd encQ encUnary))
  have hcyc : ComputableInPolyTime eqCycleClauses (encList encNat) encCNF := by
    unfold eqCycleClauses encCNF
    let encC := encList (encPair encNat encBool)
    have hlen : ComputableInPolyTime (List.length (α := ℕ)) (encList encNat) encUnary :=
      ComputableInPolyTime.length encNat
    have hle1 : ComputableInPolyTime (fun L : List ℕ => decide (L.length ≤ 1))
        (encList encNat) encBool :=
      ComputableInPolyTime.unary_le' hlen (ComputableInPolyTime.const 1)
    have hbody : ComputableInPolyTime
        (fun L : List ℕ => (List.range L.length).map fun r =>
          [(L.getD r 0, false), (L.getD ((r + 1) % L.length) 0, true)])
        (encList encNat) (encList encC) := by
      refine ComputableInPolyTime.mapWithInput
        (f := fun (L : List ℕ) (r : ℕ) =>
          [(L.getD r 0, false), (L.getD ((r + 1) % L.length) 0, true)])
        (ComputableInPolyTime.range.comp hlen) ?_
      let encQ := encPair (encList encNat) encUnary
      have hLQ := ComputableInPolyTime.fst (encList encNat) encUnary
      have hrQ := ComputableInPolyTime.snd (encList encNat) encUnary
      have hlenQ := hlen.comp hLQ
      have h1 := ComputableInPolyTime.listGetDWithInput hLQ hrQ 0
      have hmod : ComputableInPolyTime (fun q : List ℕ × ℕ => (q.2 + 1) % q.1.length)
          encQ encUnary :=
        ComputableInPolyTime.unary_mod'
          (ComputableInPolyTime.unary_add' hrQ (ComputableInPolyTime.const 1)) hlenQ
      have h2 := ComputableInPolyTime.listGetDWithInput hLQ hmod 0
      have hl1 := h1.prod (ComputableInPolyTime.const (encOut := encBool) false)
      have hl2 := h2.prod (ComputableInPolyTime.const (encOut := encBool) true)
      exact ComputableInPolyTime.cons' hl1
        (ComputableInPolyTime.cons' hl2 (ComputableInPolyTime.const []))
    refine (ComputableInPolyTime.ite hle1 (ComputableInPolyTime.const []) hbody).of_enc_eq
      fun _ => by simp only [decide_eq_true_eq]; rfl
  have hall_cyc : ComputableInPolyTime
      (fun φ : CNF ℕ => φ.distinctVars.flatMap fun v => eqCycleClauses (varSlots φ v))
      encCNF encCNF :=
    ComputableInPolyTime.flatMapWithInput
      (f := fun (φ : CNF ℕ) (v : ℕ) => eqCycleClauses (varSlots φ v))
      SAT.computableInPolyTime_distinctVars (hcyc.comp hslots)
  have hmain : ComputableInPolyTime
      (fun φ : CNF ℕ => renamedClauses φ ++
        φ.distinctVars.flatMap fun v => eqCycleClauses (varSlots φ v)) encCNF encCNF := by
    unfold encCNF at hren hall_cyc ⊢
    exact ComputableInPolyTime.listAppend' hren hall_cyc
  refine (ComputableInPolyTime.ite hcond hmain (ComputableInPolyTime.const [[]])).of_enc_eq
    fun φ => by unfold splitCNF; simp

end Papers.arxiv_2301_01696
