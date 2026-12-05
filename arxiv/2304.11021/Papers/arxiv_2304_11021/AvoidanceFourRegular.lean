module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grahame Erskine, Terry Griggs, Robert
   Lewis, James Tuite, "Mutually avoiding Eulerian circuits", arXiv:2304.11021,
   https://arxiv.org/abs/2304.11021. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_11021.AvoidanceCutVertex

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# General 4-Regular Non-Doubly-Eulerian Graphs (`thm:4regind1`) (`arXiv:2304.11021`)

This module proves Theorem `thm:4regind1` (`Eulerian.tex:872-879`) of G. Erskine, T. Griggs, R.
Lewis, and J. Tuite, *Mutually avoiding Eulerian circuits* (`arXiv:2304.11021`): for every
`n ≥ 5`, there exists a 4-regular Eulerian graph of order `n` that is not doubly Eulerian.

## Main declarations

- `Papers.arxiv_2304_11021.circTwoStepGraph`, `Papers.arxiv_2304_11021.circMinusOneEdge`,
  `Papers.arxiv_2304_11021.circMinusTwoPlusOne`
- `Papers.arxiv_2304_11021.cutJoinGraph`
- `Papers.arxiv_2304_11021.fourRegIndOneWitness`,
  `Papers.arxiv_2304_11021.fourRegIndOneWitness_spec`,
  `Papers.arxiv_2304_11021.thm_4regind1`

## Source correspondence

`Eulerian.tex` (`arXiv:2304.11021`, Section 5 `sec:index`):
- `thm:4regind1` (`Eulerian.tex:872-879`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2304_11021

open SimpleGraph
/-! ### General `n ≥ 11` Cut-Vertex Constructions and Theorem `thm:4regind1` -/

section Thm4RegInd1

/-- Circulant graph on `Fin s` with connection set `{±1, ±2}` (`4`-regular for `s ≥ 5`). -/
def circTwoStepGraph (s : ℕ) : SimpleGraph (Fin s) where
  Adj u v :=
    u ≠ v ∧
      (v.1 = (u.1 + 1) % s ∨ v.1 = (u.1 + 2) % s ∨
       u.1 = (v.1 + 1) % s ∨ u.1 = (v.1 + 2) % s)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by tauto⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp]
theorem circTwoStepGraph_adj {s : ℕ} {u v : Fin s} :
    (circTwoStepGraph s).Adj u v ↔
      u ≠ v ∧
        (v.1 = (u.1 + 1) % s ∨ v.1 = (u.1 + 2) % s ∨
         u.1 = (v.1 + 1) % s ∨ u.1 = (v.1 + 2) % s) :=
  Iff.rfl

instance instDecidableRelCircTwoStepAdj (s : ℕ) : DecidableRel (circTwoStepGraph s).Adj :=
  fun _ _ ↦ decidable_of_iff' _ circTwoStepGraph_adj

/-- `circTwoStepGraph s` with the single edge `s(0, 1)` deleted (`H` in `thm:4regind1`). -/
def circMinusOneEdge (s : ℕ) : SimpleGraph (Fin s) where
  Adj u v := (circTwoStepGraph s).Adj u v ∧ s(u.1, v.1) ≠ s(0, 1)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by simpa only [Sym2.eq_swap] using h.2⟩⟩
  loopless := ⟨fun _ h ↦ (circTwoStepGraph s).loopless.irrefl _ h.1⟩

@[simp]
theorem circMinusOneEdge_adj {s : ℕ} {u v : Fin s} :
    (circMinusOneEdge s).Adj u v ↔ (circTwoStepGraph s).Adj u v ∧ s(u.1, v.1) ≠ s(0, 1) :=
  Iff.rfl

instance instDecidableRelCircMinusOneEdgeAdj (s : ℕ) :
    DecidableRel (circMinusOneEdge s).Adj :=
  fun _ _ ↦ decidable_of_iff' _ circMinusOneEdge_adj

/-- `circTwoStepGraph s` with `s(0, s - 1)` and `s(1, 2)` deleted and `s(s - 1, 2)` added (`K` in
`thm:4regind1` for `n = 2 * s`, `s ≥ 6`). -/
def circMinusTwoPlusOne (s : ℕ) : SimpleGraph (Fin s) where
  Adj u v :=
    u ≠ v ∧
      (((circTwoStepGraph s).Adj u v ∧ s(u.1, v.1) ≠ s(0, s - 1) ∧ s(u.1, v.1) ≠ s(1, 2)) ∨
        s(u.1, v.1) = s(s - 1, 2))
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by
    rcases h.2 with ⟨h1, h2, h3⟩ | h4
    · exact Or.inl ⟨h1.symm, by simpa only [Sym2.eq_swap] using h2,
        by simpa only [Sym2.eq_swap] using h3⟩
    · exact Or.inr (by simpa only [Sym2.eq_swap] using h4)⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp]
theorem circMinusTwoPlusOne_adj {s : ℕ} {u v : Fin s} :
    (circMinusTwoPlusOne s).Adj u v ↔
      u ≠ v ∧
        (((circTwoStepGraph s).Adj u v ∧ s(u.1, v.1) ≠ s(0, s - 1) ∧ s(u.1, v.1) ≠ s(1, 2)) ∨
          s(u.1, v.1) = s(s - 1, 2)) :=
  Iff.rfl

instance instDecidableRelCircMinusTwoPlusOneAdj (s : ℕ) :
    DecidableRel (circMinusTwoPlusOne s).Adj :=
  fun _ _ ↦ decidable_of_iff' _ circMinusTwoPlusOne_adj

private lemma add_mod_eq_iff {s a b k : ℕ} (ha : a < s) (hb : b < s) (hk : k < s) :
    (a + k) % s = b ↔ a + k = b ∨ a + k = b + s := by
  by_cases h : a + k < s
  · rw [Nat.mod_eq_of_lt h]; omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega

private lemma add_mod_eq_add_mod_iff {s a i j : ℕ} (ha : a < s) (hi : i < s) (hj : j < s) :
    (a + i) % s = (a + j) % s ↔ i = j := by
  have h1 := (add_mod_eq_iff ha (Nat.mod_lt (a + i) (by omega)) hi).mp rfl
  have h2 := (add_mod_eq_iff ha (Nat.mod_lt (a + j) (by omega)) hj).mp rfl
  exact ⟨fun h ↦ by omega, fun h ↦ by rw [h]⟩

private lemma circTwoStep_neighborFinset {s : ℕ} (hs : 5 ≤ s) (u : Fin s) :
    (circTwoStepGraph s).neighborFinset u =
      {⟨(u.1 + 1) % s, Nat.mod_lt _ (by omega)⟩,
       ⟨(u.1 + 2) % s, Nat.mod_lt _ (by omega)⟩,
       ⟨(u.1 + (s - 1)) % s, Nat.mod_lt _ (by omega)⟩,
       ⟨(u.1 + (s - 2)) % s, Nat.mod_lt _ (by omega)⟩} ∧
      (circTwoStepGraph s).degree u = 4 := by
  let p1 : Fin s := ⟨(u.1 + 1) % s, Nat.mod_lt _ (by omega)⟩
  let p2 : Fin s := ⟨(u.1 + 2) % s, Nat.mod_lt _ (by omega)⟩
  let m1 : Fin s := ⟨(u.1 + (s - 1)) % s, Nat.mod_lt _ (by omega)⟩
  let m2 : Fin s := ⟨(u.1 + (s - 2)) % s, Nat.mod_lt _ (by omega)⟩
  have hp1_ne : p1 ≠ u := Fin.ext_iff.not.mpr (by
    dsimp [p1]; rw [add_mod_eq_iff u.2 u.2 (by omega)]; omega)
  have hp2_ne : p2 ≠ u := Fin.ext_iff.not.mpr (by
    dsimp [p2]; rw [add_mod_eq_iff u.2 u.2 (by omega)]; omega)
  have hm1_ne : m1 ≠ u := Fin.ext_iff.not.mpr (by
    dsimp [m1]; rw [add_mod_eq_iff u.2 u.2 (by omega)]; omega)
  have hm2_ne : m2 ≠ u := Fin.ext_iff.not.mpr (by
    dsimp [m2]; rw [add_mod_eq_iff u.2 u.2 (by omega)]; omega)
  have hnb : (circTwoStepGraph s).neighborFinset u = {p1, p2, m1, m2} := by
    ext v
    simp only [mem_neighborFinset, circTwoStepGraph_adj, Finset.mem_insert,
      Finset.mem_singleton, Fin.ext_iff]
    have e1 : (v.1 = (u.1 + 1) % s) ↔ v.1 = p1.1 := Iff.rfl
    have e2 : (v.1 = (u.1 + 2) % s) ↔ v.1 = p2.1 := Iff.rfl
    have e3 : (u.1 = (v.1 + 1) % s) ↔ v.1 = m1.1 := by
      dsimp [m1]
      rw [eq_comm (a := u.1), add_mod_eq_iff v.2 u.2 (by omega), eq_comm (a := v.1),
        add_mod_eq_iff u.2 v.2 (by omega)]
      omega
    have e4 : (u.1 = (v.1 + 2) % s) ↔ v.1 = m2.1 := by
      dsimp [m2]
      rw [eq_comm (a := u.1), add_mod_eq_iff v.2 u.2 (by omega), eq_comm (a := v.1),
        add_mod_eq_iff u.2 v.2 (by omega)]
      omega
    rw [e1, e2, e3, e4]
    constructor
    · rintro ⟨_, h⟩; exact h
    · rintro (h | h | h | h)
      · exact ⟨(Fin.ext h ▸ hp1_ne).symm, Or.inl h⟩
      · exact ⟨(Fin.ext h ▸ hp2_ne).symm, Or.inr (Or.inl h)⟩
      · exact ⟨(Fin.ext h ▸ hm1_ne).symm, Or.inr (Or.inr (Or.inl h))⟩
      · exact ⟨(Fin.ext h ▸ hm2_ne).symm, Or.inr (Or.inr (Or.inr h))⟩
  have d12 : p1 ≠ p2 := Fin.ext_iff.not.mpr (by
    dsimp [p1, p2]; rw [add_mod_eq_add_mod_iff u.2 (by omega) (by omega)]; omega)
  have d13 : p1 ≠ m1 := Fin.ext_iff.not.mpr (by
    dsimp [p1, m1]; rw [add_mod_eq_add_mod_iff u.2 (by omega) (by omega)]; omega)
  have d14 : p1 ≠ m2 := Fin.ext_iff.not.mpr (by
    dsimp [p1, m2]; rw [add_mod_eq_add_mod_iff u.2 (by omega) (by omega)]; omega)
  have d23 : p2 ≠ m1 := Fin.ext_iff.not.mpr (by
    dsimp [p2, m1]; rw [add_mod_eq_add_mod_iff u.2 (by omega) (by omega)]; omega)
  have d24 : p2 ≠ m2 := Fin.ext_iff.not.mpr (by
    dsimp [p2, m2]; rw [add_mod_eq_add_mod_iff u.2 (by omega) (by omega)]; omega)
  have d34 : m1 ≠ m2 := Fin.ext_iff.not.mpr (by
    dsimp [m1, m2]; rw [add_mod_eq_add_mod_iff u.2 (by omega) (by omega)]; omega)
  refine ⟨hnb, ?_⟩
  rw [← card_neighborFinset_eq_degree, hnb, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_pair d34]
  · simp [d23, d24]
  · simp [d12, d13, d14]

private lemma circMinusOneEdge_degrees {s : ℕ} (hs : 5 ≤ s) :
    (circMinusOneEdge s).degree ⟨0, by omega⟩ = 3 ∧
    (circMinusOneEdge s).degree ⟨1, by omega⟩ = 3 ∧
    ∀ u : Fin s, u.1 ≠ 0 → u.1 ≠ 1 → (circMinusOneEdge s).degree u = 4 := by
  have hnb_eq : ∀ u : Fin s, (circMinusOneEdge s).neighborFinset u =
      if u.1 = 0 then ((circTwoStepGraph s).neighborFinset u).erase ⟨1, by omega⟩
      else if u.1 = 1 then ((circTwoStepGraph s).neighborFinset u).erase ⟨0, by omega⟩
      else (circTwoStepGraph s).neighborFinset u := fun u ↦ by
    ext v
    simp only [mem_neighborFinset, circMinusOneEdge_adj]
    split_ifs with h0 h1
    · rw [Finset.mem_erase, mem_neighborFinset]
      refine ⟨fun ⟨ha, hn⟩ ↦ ⟨fun h ↦ hn (by rw [h, h0]), ha⟩,
        fun ⟨hn, ha⟩ ↦ ⟨ha, fun h ↦ hn (Fin.ext (show v.1 = 1 by
          rw [Sym2.eq_iff, h0] at h; omega))⟩⟩
    · rw [Finset.mem_erase, mem_neighborFinset]
      refine ⟨fun ⟨ha, hn⟩ ↦ ⟨fun h ↦ hn (by rw [h, h1]; exact Sym2.eq_swap), ha⟩,
        fun ⟨hn, ha⟩ ↦ ⟨ha, fun h ↦ hn (Fin.ext (show v.1 = 0 by
          rw [Sym2.eq_iff, h1] at h; omega))⟩⟩
    · rw [mem_neighborFinset]
      refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, ?_⟩⟩
      rw [ne_eq, Sym2.eq_iff]
      rintro (⟨ha, _⟩ | ⟨ha, _⟩) <;> [exact h0 ha; exact h1 ha]
  have h01 : (circTwoStepGraph s).Adj ⟨0, by omega⟩ ⟨1, by omega⟩ := by
    refine ⟨Fin.ext_iff.not.mpr (by dsimp; omega), Or.inl ?_⟩
    dsimp; rw [Nat.mod_eq_of_lt (by omega)]
  refine ⟨?_, ?_, ?_⟩
  · have hite : (circMinusOneEdge s).neighborFinset ⟨0, by omega⟩ =
        ((circTwoStepGraph s).neighborFinset ⟨0, by omega⟩).erase ⟨1, by omega⟩ := by
      rw [hnb_eq]; simp
    rw [← card_neighborFinset_eq_degree, hite,
      Finset.card_erase_of_mem ((mem_neighborFinset _ _ _).mpr h01),
      card_neighborFinset_eq_degree, (circTwoStep_neighborFinset hs _).2]
  · have hite : (circMinusOneEdge s).neighborFinset ⟨1, by omega⟩ =
        ((circTwoStepGraph s).neighborFinset ⟨1, by omega⟩).erase ⟨0, by omega⟩ := by
      rw [hnb_eq]; simp
    rw [← card_neighborFinset_eq_degree, hite,
      Finset.card_erase_of_mem ((mem_neighborFinset _ _ _).mpr h01.symm),
      card_neighborFinset_eq_degree, (circTwoStep_neighborFinset hs _).2]
  · intro u hu0 hu1
    have hite : (circMinusOneEdge s).neighborFinset u =
        (circTwoStepGraph s).neighborFinset u := by
      rw [hnb_eq, ite_eq_right_iff.mpr (fun h ↦ (hu0 h).elim),
        ite_eq_right_iff.mpr (fun h ↦ (hu1 h).elim)]
    rw [← card_neighborFinset_eq_degree, hite, card_neighborFinset_eq_degree,
      (circTwoStep_neighborFinset hs u).2]

private lemma circMinusOneEdge_reachable_zero {s : ℕ} (hs : 5 ≤ s) :
    ∀ u : Fin s, (circMinusOneEdge s).Reachable ⟨0, by omega⟩ u := by
  have step_succ : ∀ (k : ℕ), 2 ≤ k → ∀ (hks : k + 1 < s),
      (circMinusOneEdge s).Adj ⟨k, by omega⟩ ⟨k + 1, hks⟩ := fun k hk hks ↦ by
    refine ⟨⟨Fin.ext_iff.not.mpr (by dsimp; omega),
      Or.inl (by dsimp; rw [Nat.mod_eq_of_lt hks])⟩, ?_⟩
    rw [ne_eq, Sym2.eq_iff]
    dsimp
    omega
  have h02 : (circMinusOneEdge s).Adj ⟨0, by omega⟩ ⟨2, by omega⟩ := by
    refine ⟨⟨Fin.ext_iff.not.mpr (by dsimp; omega),
      Or.inr (Or.inl (by dsimp; rw [Nat.mod_eq_of_lt (by omega)]))⟩, ?_⟩
    rw [ne_eq, Sym2.eq_iff]
    dsimp
    omega
  have h21 : (circMinusOneEdge s).Adj ⟨2, by omega⟩ ⟨1, by omega⟩ := by
    refine ⟨⟨Fin.ext_iff.not.mpr (by dsimp; omega),
      Or.inr (Or.inr (Or.inl (by dsimp; rw [Nat.mod_eq_of_lt (by omega)])))⟩, ?_⟩
    rw [ne_eq, Sym2.eq_iff]
    dsimp
    omega
  have hreach_k : ∀ k : ℕ, (hk : k < s) →
      (circMinusOneEdge s).Reachable ⟨0, by omega⟩ ⟨k, hk⟩ := fun k ↦ by
    induction k with
    | zero => intro _; exact .rfl
    | succ k ih =>
      intro hks
      rcases eq_or_ne k 0 with rfl | hk0
      · exact h02.reachable.trans h21.reachable
      · rcases eq_or_ne k 1 with rfl | hk1
        · exact h02.reachable
        · exact (ih (by omega)).trans (step_succ k (by omega) hks).reachable
  intro u
  exact hreach_k u.1 u.2

private lemma circMinusTwoPlusOne_degrees {s : ℕ} (hs : 6 ≤ s) :
    (circMinusTwoPlusOne s).degree ⟨0, by omega⟩ = 3 ∧
    (circMinusTwoPlusOne s).degree ⟨1, by omega⟩ = 3 ∧
    (∀ u : Fin s, u.1 ≠ 0 → u.1 ≠ 1 → (circMinusTwoPlusOne s).degree u = 4) ∧
    (circMinusTwoPlusOne s).Adj ⟨0, by omega⟩ ⟨1, by omega⟩ := by
  let u0 : Fin s := ⟨0, by omega⟩
  let u1 : Fin s := ⟨1, by omega⟩
  let u2 : Fin s := ⟨2, by omega⟩
  let ul : Fin s := ⟨s - 1, by omega⟩
  have h0l : (circTwoStepGraph s).Adj u0 ul := by
    refine ⟨Fin.ext_iff.not.mpr (by dsimp [u0, ul]; omega),
      Or.inr (Or.inr (Or.inl ?_))⟩
    dsimp [u0, ul]
    rw [show s - 1 + 1 = s by omega, Nat.mod_self]
  have h12 : (circTwoStepGraph s).Adj u1 u2 := by
    refine ⟨Fin.ext_iff.not.mpr (by dsimp [u1, u2]; omega), Or.inl ?_⟩
    dsimp [u1, u2]
    rw [Nat.mod_eq_of_lt (by omega)]
  have hl2_nadj : ¬ (circTwoStepGraph s).Adj ul u2 := by
    rintro ⟨_, h | h | h | h⟩
    · rw [eq_comm, add_mod_eq_iff ul.2 u2.2 (by omega)] at h; dsimp [ul, u2] at h; omega
    · rw [eq_comm, add_mod_eq_iff ul.2 u2.2 (by omega)] at h; dsimp [ul, u2] at h; omega
    · rw [eq_comm, add_mod_eq_iff u2.2 ul.2 (by omega)] at h; dsimp [ul, u2] at h; omega
    · rw [eq_comm, add_mod_eq_iff u2.2 ul.2 (by omega)] at h; dsimp [ul, u2] at h; omega
  have hnb_0 : (circMinusTwoPlusOne s).neighborFinset u0 =
      ((circTwoStepGraph s).neighborFinset u0).erase ul := by
    ext v
    simp only [mem_neighborFinset, Finset.mem_erase, circMinusTwoPlusOne_adj]
    constructor
    · rintro ⟨_, ⟨h2, hs0, _⟩ | hs2⟩
      · refine ⟨fun h ↦ hs0 (by rw [h]), h2⟩
      · rw [Sym2.eq_iff] at hs2
        dsimp [u0] at hs2; omega
    · rintro ⟨hvl, h2⟩
      refine ⟨h2.ne, Or.inl ⟨h2, ?_, ?_⟩⟩
      · rw [ne_eq, Sym2.eq_iff]
        rintro (⟨_, h⟩ | ⟨h, _⟩)
        · exact hvl (Fin.ext h)
        · dsimp [u0] at h; omega
      · rw [ne_eq, Sym2.eq_iff]
        dsimp [u0]; omega
  have hnb_1 : (circMinusTwoPlusOne s).neighborFinset u1 =
      ((circTwoStepGraph s).neighborFinset u1).erase u2 := by
    ext v
    simp only [mem_neighborFinset, Finset.mem_erase, circMinusTwoPlusOne_adj]
    constructor
    · rintro ⟨_, ⟨h2, _, hs1⟩ | hs2⟩
      · refine ⟨fun h ↦ hs1 (by rw [h]), h2⟩
      · rw [Sym2.eq_iff] at hs2
        dsimp [u1] at hs2; omega
    · rintro ⟨hv2, h2⟩
      refine ⟨h2.ne, Or.inl ⟨h2, ?_, ?_⟩⟩
      · rw [ne_eq, Sym2.eq_iff]
        dsimp [u1]; omega
      · rw [ne_eq, Sym2.eq_iff]
        rintro (⟨_, h⟩ | ⟨h, _⟩)
        · exact hv2 (Fin.ext h)
        · dsimp [u1] at h; omega
  have hnb_2 : (circMinusTwoPlusOne s).neighborFinset u2 =
      insert ul (((circTwoStepGraph s).neighborFinset u2).erase u1) := by
    ext v
    simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_erase, circMinusTwoPlusOne_adj]
    constructor
    · rintro ⟨_, ⟨h2, _, hs1⟩ | hs2⟩
      · right; exact ⟨fun h ↦ hs1 (by rw [h]; exact Sym2.eq_swap), h2⟩
      · left
        rw [Sym2.eq_iff] at hs2
        rcases hs2 with ⟨h, _⟩ | ⟨_, h⟩
        · dsimp [u2] at h; omega
        · exact Fin.ext h
    · rintro (rfl | ⟨hv1, h2⟩)
      · exact ⟨Fin.ext_iff.not.mpr (by dsimp [u2, ul]; omega), Or.inr Sym2.eq_swap⟩
      · refine ⟨h2.ne, Or.inl ⟨h2, ?_, ?_⟩⟩
        · rw [ne_eq, Sym2.eq_iff]
          dsimp [u2]; omega
        · rw [ne_eq, Sym2.eq_iff]
          rintro (⟨h, _⟩ | ⟨_, h⟩)
          · dsimp [u2] at h; omega
          · exact hv1 (Fin.ext h)
  have hnb_l : (circMinusTwoPlusOne s).neighborFinset ul =
      insert u2 (((circTwoStepGraph s).neighborFinset ul).erase u0) := by
    ext v
    simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_erase, circMinusTwoPlusOne_adj]
    constructor
    · rintro ⟨_, ⟨h2, hs0, _⟩ | hs2⟩
      · right; exact ⟨fun h ↦ hs0 (by rw [h]; exact Sym2.eq_swap), h2⟩
      · left
        rw [Sym2.eq_iff] at hs2
        rcases hs2 with ⟨_, h⟩ | ⟨h, _⟩
        · exact Fin.ext h
        · dsimp [ul] at h; omega
    · rintro (rfl | ⟨hv0, h2⟩)
      · exact ⟨Fin.ext_iff.not.mpr (by dsimp [ul, u2]; omega), Or.inr rfl⟩
      · refine ⟨h2.ne, Or.inl ⟨h2, ?_, ?_⟩⟩
        · rw [ne_eq, Sym2.eq_iff]
          rintro (⟨h, _⟩ | ⟨_, h⟩)
          · dsimp [ul] at h; omega
          · exact hv0 (Fin.ext h)
        · rw [ne_eq, Sym2.eq_iff]
          dsimp [ul]; omega
  have hnb_other : ∀ u : Fin s, u.1 ≠ 0 → u.1 ≠ 1 → u.1 ≠ 2 → u.1 ≠ s - 1 →
      (circMinusTwoPlusOne s).neighborFinset u = (circTwoStepGraph s).neighborFinset u := by
    intro u h0 h1 h2 hl
    ext v
    simp only [mem_neighborFinset, circMinusTwoPlusOne_adj]
    constructor
    · rintro ⟨_, ⟨hadj, _⟩ | hs2⟩
      · exact hadj
      · rw [Sym2.eq_iff] at hs2
        rcases hs2 with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact absurd h hl; exact absurd h h2]
    · intro hadj
      refine ⟨hadj.ne, Or.inl ⟨hadj, ?_, ?_⟩⟩
      · rw [ne_eq, Sym2.eq_iff]
        rintro (⟨h, _⟩ | ⟨h, _⟩) <;> [exact h0 h; exact hl h]
      · rw [ne_eq, Sym2.eq_iff]
        rintro (⟨h, _⟩ | ⟨h, _⟩) <;> [exact h1 h; exact h2 h]
  have d0 : (circMinusTwoPlusOne s).degree u0 = 3 := by
    rw [← card_neighborFinset_eq_degree, hnb_0,
      Finset.card_erase_of_mem ((mem_neighborFinset _ _ _).mpr h0l),
      card_neighborFinset_eq_degree, (circTwoStep_neighborFinset (by omega) u0).2]
  have d1 : (circMinusTwoPlusOne s).degree u1 = 3 := by
    rw [← card_neighborFinset_eq_degree, hnb_1,
      Finset.card_erase_of_mem ((mem_neighborFinset _ _ _).mpr h12),
      card_neighborFinset_eq_degree, (circTwoStep_neighborFinset (by omega) u1).2]
  have d2 : (circMinusTwoPlusOne s).degree u2 = 4 := by
    have hnot : ul ∉ ((circTwoStepGraph s).neighborFinset u2).erase u1 := by
      rw [Finset.mem_erase, mem_neighborFinset]
      exact fun h ↦ hl2_nadj h.2.symm
    rw [← card_neighborFinset_eq_degree, hnb_2, Finset.card_insert_of_notMem hnot,
      Finset.card_erase_of_mem ((mem_neighborFinset _ _ _).mpr h12.symm),
      card_neighborFinset_eq_degree, (circTwoStep_neighborFinset (by omega) u2).2]
  have dl : (circMinusTwoPlusOne s).degree ul = 4 := by
    have hnot : u2 ∉ ((circTwoStepGraph s).neighborFinset ul).erase u0 := by
      rw [Finset.mem_erase, mem_neighborFinset]
      exact fun h ↦ hl2_nadj h.2
    rw [← card_neighborFinset_eq_degree, hnb_l, Finset.card_insert_of_notMem hnot,
      Finset.card_erase_of_mem ((mem_neighborFinset _ _ _).mpr h0l.symm),
      card_neighborFinset_eq_degree, (circTwoStep_neighborFinset (by omega) ul).2]
  refine ⟨d0, d1, fun u hu0 hu1 ↦ ?_, ?_⟩
  · by_cases hu2 : u.1 = 2
    · rw [show u = u2 from Fin.ext hu2]; exact d2
    · by_cases hul : u.1 = s - 1
      · rw [show u = ul from Fin.ext hul]; exact dl
      · rw [← card_neighborFinset_eq_degree, hnb_other u hu0 hu1 hu2 hul,
          card_neighborFinset_eq_degree, (circTwoStep_neighborFinset (by omega) u).2]
  · refine ⟨Fin.ext_iff.not.mpr (by dsimp; omega),
      Or.inl ⟨⟨Fin.ext_iff.not.mpr (by dsimp; omega),
        Or.inl (by dsimp; rw [Nat.mod_eq_of_lt (by omega)])⟩, ?_, ?_⟩⟩
    · rw [ne_eq, Sym2.eq_iff]; dsimp; omega
    · rw [ne_eq, Sym2.eq_iff]; dsimp; omega

private lemma circMinusTwoPlusOne_reachable_zero {s : ℕ} (hs : 6 ≤ s) :
    ∀ u : Fin s, (circMinusTwoPlusOne s).Reachable ⟨0, by omega⟩ u := by
  have h01 := (circMinusTwoPlusOne_degrees hs).2.2.2
  have h02 : (circMinusTwoPlusOne s).Adj ⟨0, by omega⟩ ⟨2, by omega⟩ := by
    refine ⟨Fin.ext_iff.not.mpr (by dsimp; omega),
      Or.inl ⟨⟨Fin.ext_iff.not.mpr (by dsimp; omega),
        Or.inr (Or.inl (by dsimp; rw [Nat.mod_eq_of_lt (by omega)]))⟩, ?_, ?_⟩⟩
    · rw [ne_eq, Sym2.eq_iff]; dsimp; omega
    · rw [ne_eq, Sym2.eq_iff]; dsimp; omega
  have step_succ : ∀ (k : ℕ), 2 ≤ k → ∀ (hks : k + 1 < s),
      (circMinusTwoPlusOne s).Adj ⟨k, by omega⟩ ⟨k + 1, hks⟩ := fun k hk hks ↦ by
    refine ⟨Fin.ext_iff.not.mpr (by dsimp; omega),
      Or.inl ⟨⟨Fin.ext_iff.not.mpr (by dsimp; omega),
        Or.inl (by dsimp; rw [Nat.mod_eq_of_lt hks])⟩, ?_, ?_⟩⟩
    · rw [ne_eq, Sym2.eq_iff]; dsimp; omega
    · rw [ne_eq, Sym2.eq_iff]; dsimp; omega
  have hreach_k : ∀ k : ℕ, (hk : k < s) →
      (circMinusTwoPlusOne s).Reachable ⟨0, by omega⟩ ⟨k, hk⟩ := fun k ↦ by
    induction k with
    | zero => intro _; exact .rfl
    | succ k ih =>
      intro hks
      rcases eq_or_ne k 0 with rfl | hk0
      · exact h01.reachable
      · rcases eq_or_ne k 1 with rfl | hk1
        · exact h02.reachable
        · exact (ih (by omega)).trans (step_succ k (by omega) hks).reachable
  intro u
  exact hreach_k u.1 u.2

/-- Cut-vertex join of `G₁` on `Fin a` and `G₂` on `Fin b` via a new vertex `none` adjacent to
`a0, a1` in `G₁` and `b0, b1` in `G₂`. -/
@[expose] def cutJoinGraph {a b : ℕ} (G₁ : SimpleGraph (Fin a)) (G₂ : SimpleGraph (Fin b))
    (a0 a1 : Fin a) (b0 b1 : Fin b) : SimpleGraph (Option (Fin a ⊕ Fin b)) where
  Adj u v :=
    match u, v with
    | none, some (.inl i) => i = a0 ∨ i = a1
    | some (.inl i), none => i = a0 ∨ i = a1
    | none, some (.inr j) => j = b0 ∨ j = b1
    | some (.inr j), none => j = b0 ∨ j = b1
    | some (.inl i), some (.inl i') => G₁.Adj i i'
    | some (.inr j), some (.inr j') => G₂.Adj j j'
    | _, _ => False
  symm := ⟨fun u v h ↦ by
    rcases u with _ | (i | j) <;> rcases v with _ | (i' | j') <;> simp_all only
    · exact h.symm
    · exact h.symm⟩
  loopless := ⟨fun u h ↦ by
    rcases u with _ | (i | j) <;> simp_all only
    · exact G₁.loopless.irrefl i h
    · exact G₂.loopless.irrefl j h⟩

instance instDecidableRelCutJoinGraphAdj {a b : ℕ} (G₁ : SimpleGraph (Fin a))
    (G₂ : SimpleGraph (Fin b)) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (a0 a1 : Fin a) (b0 b1 : Fin b) :
    DecidableRel (cutJoinGraph G₁ G₂ a0 a1 b0 b1).Adj
  | none, none => inferInstanceAs (Decidable False)
  | none, some (.inl i) => inferInstanceAs (Decidable (i = a0 ∨ i = a1))
  | none, some (.inr j) => inferInstanceAs (Decidable (j = b0 ∨ j = b1))
  | some (.inl i), none => inferInstanceAs (Decidable (i = a0 ∨ i = a1))
  | some (.inr j), none => inferInstanceAs (Decidable (j = b0 ∨ j = b1))
  | some (.inl i), some (.inl i') => inferInstanceAs (Decidable (G₁.Adj i i'))
  | some (.inr j), some (.inr j') => inferInstanceAs (Decidable (G₂.Adj j j'))
  | some (.inl _), some (.inr _) => inferInstanceAs (Decidable False)
  | some (.inr _), some (.inl _) => inferInstanceAs (Decidable False)

private lemma cutJoinGraph_isEulerianGraph {a b : ℕ}
    {G₁ : SimpleGraph (Fin a)} {G₂ : SimpleGraph (Fin b)}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    {a0 a1 : Fin a} {b0 b1 : Fin b} (ha : a0 ≠ a1) (hb : b0 ≠ b1)
    (hG1_deg : G₁.degree a0 = 3 ∧ G₁.degree a1 = 3 ∧
      ∀ i, i ≠ a0 → i ≠ a1 → G₁.degree i = 4)
    (hG2_deg : G₂.degree b0 = 3 ∧ G₂.degree b1 = 3 ∧
      ∀ j, j ≠ b0 → j ≠ b1 → G₂.degree j = 4)
    (hG1_reach : ∀ i : Fin a, G₁.Reachable a0 i)
    (hG2_reach : ∀ j : Fin b, G₂.Reachable b0 j) :
    let G := cutJoinGraph G₁ G₂ a0 a1 b0 b1
    G.IsRegularOfDegree 4 ∧ G.IsEulerianGraph ∧
      (edgeSide G (Finset.univ.image (some ∘ Sum.inl))).card = 2 * a + 1 ∧
      (edgeSide G (Finset.univ.image (some ∘ Sum.inr))).card = 2 * b + 1 := by
  intro G
  have hnb_none : G.neighborFinset none =
      {some (.inl a0), some (.inl a1), some (.inr b0), some (.inr b1)} := by
    ext x
    rw [mem_neighborFinset]
    rcases x with _ | (i | j) <;>
      simp [G, cutJoinGraph, Finset.mem_insert, Finset.mem_singleton]
  have hdeg_none : G.degree none = 4 := by
    rw [← card_neighborFinset_eq_degree, hnb_none, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_pair]
    · simp [hb]
    · simp
    · simp [ha]
  have hdeg_inl : ∀ i : Fin a, G.degree (some (.inl i)) = 4 := fun i ↦ by
    let emb : Fin a ↪ Option (Fin a ⊕ Fin b) :=
      ⟨some ∘ Sum.inl, fun _ _ h ↦ Sum.inl.inj (Option.some.inj h)⟩
    have hemb : ∀ x : Fin a, emb x = some (.inl x) := fun _ ↦ rfl
    have hsub : G.neighborFinset (some (.inl i)) =
        (G₁.neighborFinset i).map emb ∪
          (if i = a0 ∨ i = a1 then {none} else ∅) := by
      ext x
      rw [Finset.mem_union, Finset.mem_map, mem_neighborFinset]
      rcases x with _ | (i' | j')
      · split_ifs with h <;> simp [G, cutJoinGraph, hemb, h]
      · split_ifs with h <;> simp [G, cutJoinGraph, hemb]
      · split_ifs <;> simp [G, cutJoinGraph, hemb]
    have hdisj : Disjoint ((G₁.neighborFinset i).map emb)
        (if i = a0 ∨ i = a1 then {none} else ∅) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp hx1
      split_ifs at hx2 with h
      · simp only [Finset.mem_singleton] at hx2
        cases hx2
      · simp at hx2
    rw [← card_neighborFinset_eq_degree, hsub, Finset.card_union_of_disjoint hdisj,
      Finset.card_map, card_neighborFinset_eq_degree]
    split_ifs with h
    · rw [Finset.card_singleton]
      rcases h with rfl | rfl <;> [omega; omega]
    · push Not at h
      rw [Finset.card_empty, add_zero]
      exact hG1_deg.2.2 i h.1 h.2
  have hdeg_inr : ∀ j : Fin b, G.degree (some (.inr j)) = 4 := fun j ↦ by
    let emb : Fin b ↪ Option (Fin a ⊕ Fin b) :=
      ⟨some ∘ Sum.inr, fun _ _ h ↦ Sum.inr.inj (Option.some.inj h)⟩
    have hemb : ∀ x : Fin b, emb x = some (.inr x) := fun _ ↦ rfl
    have hsub : G.neighborFinset (some (.inr j)) =
        (G₂.neighborFinset j).map emb ∪
          (if j = b0 ∨ j = b1 then {none} else ∅) := by
      ext x
      rw [Finset.mem_union, Finset.mem_map, mem_neighborFinset]
      rcases x with _ | (i' | j')
      · split_ifs with h <;> simp [G, cutJoinGraph, hemb, h]
      · split_ifs <;> simp [G, cutJoinGraph, hemb]
      · split_ifs with h <;> simp [G, cutJoinGraph, hemb]
    have hdisj : Disjoint ((G₂.neighborFinset j).map emb)
        (if j = b0 ∨ j = b1 then {none} else ∅) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp hx1
      split_ifs at hx2 with h
      · simp only [Finset.mem_singleton] at hx2
        cases hx2
      · simp at hx2
    rw [← card_neighborFinset_eq_degree, hsub, Finset.card_union_of_disjoint hdisj,
      Finset.card_map, card_neighborFinset_eq_degree]
    split_ifs with h
    · rw [Finset.card_singleton]
      rcases h with rfl | rfl <;> [omega; omega]
    · push Not at h
      rw [Finset.card_empty, add_zero]
      exact hG2_deg.2.2 j h.1 h.2
  have hreg : G.IsRegularOfDegree 4 := fun v ↦ by
    rcases v with _ | (i | j)
    exacts [hdeg_none, hdeg_inl i, hdeg_inr j]
  have hconn : G.Connected := by
    refine Connected.mk fun u v ↦ ?_
    suffices h0 : ∀ w : Option (Fin a ⊕ Fin b), G.Reachable none w from (h0 u).symm.trans (h0 v)
    intro w
    let hom1 : G₁ →g G := ⟨some ∘ Sum.inl, fun h ↦ h⟩
    let hom2 : G₂ →g G := ⟨some ∘ Sum.inr, fun h ↦ h⟩
    rcases w with _ | (i | j)
    · exact .rfl
    · have ha0 : G.Adj none (some (.inl a0)) := by simp [G, cutJoinGraph]
      exact ha0.reachable.trans ((hG1_reach i).map hom1)
    · have hb0 : G.Adj none (some (.inr b0)) := by simp [G, cutJoinGraph]
      exact hb0.reachable.trans ((hG2_reach j).map hom2)
  have heul : G.IsEulerianGraph := isEulerianGraph_iff.mpr ⟨hconn, fun v ↦ by
    rw [hreg v]; exact ⟨2, rfl⟩⟩
  let A : Finset (Option (Fin a ⊕ Fin b)) := Finset.univ.image (some ∘ Sum.inl)
  let B : Finset (Option (Fin a ⊕ Fin b)) := Finset.univ.image (some ∘ Sum.inr)
  have hsumA : (∑ x ∈ A, G.degree x) = 4 * a := by
    have hinj : Function.Injective (some ∘ Sum.inl : Fin a → Option (Fin a ⊕ Fin b)) :=
      fun _ _ h ↦ Sum.inl.inj (Option.some.inj h)
    rw [Finset.sum_image (fun x _ y _ h ↦ hinj h)]
    simp_rw [Function.comp_apply, hdeg_inl, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
    ring
  have hcutA : (A.filter (G.Adj none ·)).card = 2 := by
    have hfilt : A.filter (G.Adj none ·) = {some (.inl a0), some (.inl a1)} := by
      ext x
      rw [Finset.mem_filter, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
      rcases x with _ | (i | j)
      · simp
      · simp [G, cutJoinGraph]
      · simp [G, cutJoinGraph]
    rw [hfilt, Finset.card_pair]
    simp [ha]
  have h2EA := two_mul_card_edgeSide_eq_sum_degree_add_cut (G := G) (v₀ := none) (S := A)
    (by simp [A]) (fun s hs w hsw ↦ by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hs
      rcases w with _ | (i' | j')
      · exact Or.inl rfl
      · exact Or.inr (Finset.mem_image.mpr ⟨i', Finset.mem_univ _, rfl⟩)
      · simp [G, cutJoinGraph] at hsw)
  have hsumB : (∑ x ∈ B, G.degree x) = 4 * b := by
    have hinj : Function.Injective (some ∘ Sum.inr : Fin b → Option (Fin a ⊕ Fin b)) :=
      fun _ _ h ↦ Sum.inr.inj (Option.some.inj h)
    rw [Finset.sum_image (fun x _ y _ h ↦ hinj h)]
    simp_rw [Function.comp_apply, hdeg_inr, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
    ring
  have hcutB : (B.filter (G.Adj none ·)).card = 2 := by
    have hfilt : B.filter (G.Adj none ·) = {some (.inr b0), some (.inr b1)} := by
      ext x
      rw [Finset.mem_filter, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
      rcases x with _ | (i | j)
      · simp
      · simp [G, cutJoinGraph]
      · simp [G, cutJoinGraph]
    rw [hfilt, Finset.card_pair]
    simp [hb]
  have h2EB := two_mul_card_edgeSide_eq_sum_degree_add_cut (G := G) (v₀ := none) (S := B)
    (by simp [B]) (fun s hs w hsw ↦ by
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hs
      rcases w with _ | (i' | j')
      · exact Or.inl rfl
      · simp [G, cutJoinGraph] at hsw
      · exact Or.inr (Finset.mem_image.mpr ⟨j', Finset.mem_univ _, rfl⟩))
  have hEA : (edgeSide G A).card = 2 * a + 1 := by omega
  have hEB : (edgeSide G B).card = 2 * b + 1 := by omega
  exact ⟨hreg, heul, hEA, hEB⟩

/-- Equivalence `Option (Fin a ⊕ Fin b) ≃ Fin n` whenever `a + b + 1 = n`. -/
@[expose] def finOptionSumEquiv (n a b : ℕ) (h : a + b + 1 = n) :
    Option (Fin a ⊕ Fin b) ≃ Fin n where
  toFun
    | none => ⟨0, by omega⟩
    | some (.inl i) => ⟨i.1 + 1, by omega⟩
    | some (.inr j) => ⟨a + 1 + j.1, by omega⟩
  invFun k :=
    if h0 : k.1 = 0 then none
    else if hl : k.1 ≤ a then some (.inl ⟨k.1 - 1, by omega⟩)
    else some (.inr ⟨k.1 - a - 1, by omega⟩)
  left_inv x := by
    rcases x with _ | (i | j)
    · simp
    · simp [show i.1 + 1 ≤ a from i.2]
    · have hna : ¬ (a + 1 + j.1 ≤ a) := by omega
      simp only [show a + 1 + j.1 ≠ 0 by omega, ↓reduceDIte, hna,
        Option.some.injEq, Sum.inr.injEq, Fin.ext_iff]
      omega
  right_inv k := by
    apply Fin.ext
    dsimp only
    split_ifs <;> dsimp only <;> omega

/-- Explicit computable 4-regular Eulerian witness of order `n` (`n ≥ 5`) that is not doubly
Eulerian (`thm:4regind1`, `Eulerian.tex:872-879`). -/
@[expose] def fourRegIndOneWitness (n : ℕ) : SimpleGraph (Fin n) :=
  if h5 : n = 5 then h5 ▸ (⊤ : SimpleGraph (Fin 5))
  else if h6 : n = 6 then h6 ▸ fourRegSix
  else if h7 : n = 7 then h7 ▸ fourRegSeven
  else if h8 : n = 8 then h8 ▸ complementCube
  else if h9 : n = 9 then h9 ▸ fourRegNine
  else if h10 : n = 10 then h10 ▸ fourRegTen
  else if hge : 11 ≤ n then
    if hodd : n % 2 = 1 then
      let s := n / 2
      let G := cutJoinGraph (circMinusOneEdge s) (circMinusOneEdge s)
        ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨0, by omega⟩ ⟨1, by omega⟩
      G.comap (finOptionSumEquiv n s s (by omega)).symm
    else
      let s := n / 2
      let G := cutJoinGraph (circMinusOneEdge (s - 1)) (circMinusTwoPlusOne s)
        ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨0, by omega⟩ ⟨1, by omega⟩
      G.comap (finOptionSumEquiv n (s - 1) s (by omega)).symm
  else ⊥

/-- Local decidability instance for `complementCube.Adj`. -/
local instance instDecComplementCubeAdjFourReg : DecidableRel complementCube.Adj := by
  change DecidableRel (graphFromPairs 8 _).Adj
  exact instDecidableRelGraphFromPairsAdj _ _

instance instDecidableRelFourRegIndOneWitnessAdj (n : ℕ) :
    DecidableRel (fourRegIndOneWitness n).Adj := by
  dsimp only [fourRegIndOneWitness]
  split_ifs with h5 h6 h7 h8 h9 h10 hge hodd
  · subst h5; exact inferInstance
  · subst h6; exact instDecidableRelFourRegSixAdj
  · subst h7; exact instDecidableRelFourRegSevenAdj
  · subst h8; exact instDecComplementCubeAdjFourReg
  · subst h9; exact instDecidableRelFourRegNineAdj
  · subst h10; exact instDecidableRelFourRegTenAdj
  · exact fun u v ↦ inferInstanceAs (Decidable ((cutJoinGraph _ _ _ _ _ _).Adj _ _))
  · exact fun u v ↦ inferInstanceAs (Decidable ((cutJoinGraph _ _ _ _ _ _).Adj _ _))
  · exact inferInstance

private lemma fourRegSpec_of_eq {n : ℕ} {G₁ G₂ : SimpleGraph (Fin n)}
    [inst₁ : DecidableRel G₁.Adj] [inst₂ : DecidableRel G₂.Adj] (heq : G₁ = G₂)
    (h : G₂.IsRegularOfDegree 4 ∧ G₂.IsEulerianGraph ∧ ¬ G₂.IsDoublyEulerian) :
    G₁.IsRegularOfDegree 4 ∧ G₁.IsEulerianGraph ∧ ¬ G₁.IsDoublyEulerian := by
  subst heq
  have hinst : inst₁ = inst₂ := Subsingleton.elim _ _
  subst hinst
  exact h

private lemma comap_equiv_spec {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] {G : SimpleGraph V} [DecidableRel G.Adj]
    (e : V ≃ W) {G' : SimpleGraph W} [DecidableRel G'.Adj]
    (hG' : G' = G.comap e.symm)
    (hspec : G.IsRegularOfDegree 4 ∧ G.IsEulerianGraph ∧ ¬ G.IsDoublyEulerian) :
    G'.IsRegularOfDegree 4 ∧ G'.IsEulerianGraph ∧ ¬ G'.IsDoublyEulerian := by
  subst hG'
  let φ : G ≃g G.comap e.symm :=
    ⟨e, fun {u v} ↦ by simp [SimpleGraph.comap_adj, Equiv.symm_apply_apply]⟩
  refine ⟨fun w ↦ ?_, φ.isEulerianGraph_iff.mp hspec.2.1, fun hd ↦
    hspec.2.2 (φ.isDoublyEulerian_iff.mpr hd)⟩
  obtain ⟨u, rfl⟩ := φ.surjective w
  have hdeg : (G.comap e.symm).degree (φ u) = G.degree u := by
    rw [← G.ncard_neighborSet, ← (G.comap e.symm).ncard_neighborSet, ← φ.image_neighborSet]
    exact Set.ncard_image_of_injective _ φ.injective
  rw [hdeg]
  exact hspec.1 u

/-- `fourRegIndOneWitness n` is 4-regular, Eulerian, and not doubly Eulerian for every `n ≥ 5`.
-/
theorem fourRegIndOneWitness_spec {n : ℕ} (hn : 5 ≤ n) :
    (fourRegIndOneWitness n).IsRegularOfDegree 4 ∧
    (fourRegIndOneWitness n).IsEulerianGraph ∧
    ¬ (fourRegIndOneWitness n).IsDoublyEulerian := by
  by_cases h5 : n = 5
  · subst h5
    have heq : fourRegIndOneWitness 5 = (⊤ : SimpleGraph (Fin 5)) := by
      simp [fourRegIndOneWitness]
    have hnot := not_isDoublyEulerian_top_fin_five
    have hreg : (⊤ : SimpleGraph (Fin 5)).IsRegularOfDegree 4 := fun v ↦ by
      rw [complete_graph_degree, Fintype.card_fin]
    have hres : (⊤ : SimpleGraph (Fin 5)).IsRegularOfDegree 4 ∧
        (⊤ : SimpleGraph (Fin 5)).IsEulerianGraph ∧
        ¬ (⊤ : SimpleGraph (Fin 5)).IsDoublyEulerian := ⟨hreg, hnot.1, hnot.2⟩
    exact fourRegSpec_of_eq heq hres
  by_cases h6 : n = 6
  · subst h6
    have heq : fourRegIndOneWitness 6 = fourRegSix := by simp [fourRegIndOneWitness]
    exact fourRegSpec_of_eq heq fourRegSix_spec
  by_cases h7 : n = 7
  · subst h7
    have heq : fourRegIndOneWitness 7 = fourRegSeven := by simp [fourRegIndOneWitness]
    exact fourRegSpec_of_eq heq fourRegSeven_spec
  by_cases h8 : n = 8
  · subst h8
    have heq : fourRegIndOneWitness 8 = complementCube := by simp [fourRegIndOneWitness]
    have hres : complementCube.IsRegularOfDegree 4 ∧ complementCube.IsEulerianGraph ∧
        ¬ complementCube.IsDoublyEulerian :=
      ⟨complementCube_isRegularOfDegree_four, complementCube_isEulerianGraph,
        not_isDoublyEulerian_complementCube⟩
    exact fourRegSpec_of_eq heq hres
  by_cases h9 : n = 9
  · subst h9
    have heq : fourRegIndOneWitness 9 = fourRegNine := by simp [fourRegIndOneWitness]
    exact fourRegSpec_of_eq heq fourRegNine_spec
  by_cases h10 : n = 10
  · subst h10
    have heq : fourRegIndOneWitness 10 = fourRegTen := by simp [fourRegIndOneWitness]
    exact fourRegSpec_of_eq heq fourRegTen_spec
  have h11 : 11 ≤ n := by omega
  by_cases hodd : n % 2 = 1
  · let s := n / 2
    have hs5 : 5 ≤ s := by dsimp [s]; omega
    let a0 : Fin s := ⟨0, by omega⟩
    let a1 : Fin s := ⟨1, by omega⟩
    have ha01 : a0 ≠ a1 := Fin.ext_iff.not.mpr (by dsimp [a0, a1]; omega)
    let G := cutJoinGraph (circMinusOneEdge s) (circMinusOneEdge s) a0 a1 a0 a1
    have hdeg := circMinusOneEdge_degrees hs5
    have hG_deg : (circMinusOneEdge s).degree a0 = 3 ∧ (circMinusOneEdge s).degree a1 = 3 ∧
        ∀ i, i ≠ a0 → i ≠ a1 → (circMinusOneEdge s).degree i = 4 :=
      ⟨hdeg.1, hdeg.2.1, fun i hi0 hi1 ↦ hdeg.2.2 i
        (fun h ↦ hi0 (Fin.ext h)) (fun h ↦ hi1 (Fin.ext h))⟩
    have hres := cutJoinGraph_isEulerianGraph ha01 ha01 hG_deg hG_deg
      (circMinusOneEdge_reachable_zero hs5) (circMinusOneEdge_reachable_zero hs5)
    let A : Finset (Option (Fin s ⊕ Fin s)) := Finset.univ.image (some ∘ Sum.inl)
    let B : Finset (Option (Fin s ⊕ Fin s)) := Finset.univ.image (some ∘ Sum.inr)
    have hEA : (edgeSide G A).card = 2 * s + 1 := hres.2.2.1
    have hEB : (edgeSide G B).card = 2 * s + 1 := hres.2.2.2
    have hnot : ¬ G.IsDoublyEulerian := cut_vertex_not_doubly_eq (v₀ := none) (A := A) (B := B)
      (by simp [A]) (by simp [B]) (Finset.disjoint_left.mpr fun x hxA hxB ↦ by
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hxA
        simp [B] at hxB)
      (fun x ↦ by
        rcases x with _ | (i | j)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))
        · exact Or.inr (Or.inr (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)))
      (fun a ha b hb ↦ by
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hb
        simp [G, cutJoinGraph])
      (hres.1 none) (by omega) (by omega)
    have heq : fourRegIndOneWitness n = G.comap (finOptionSumEquiv n s s (by omega)).symm := by
      simp [fourRegIndOneWitness, h5, h6, h7, h8, h9, h10, h11, hodd, G, s, a0, a1]
    exact comap_equiv_spec (finOptionSumEquiv n s s (by omega)) heq ⟨hres.1, hres.2.1, hnot⟩
  · let s := n / 2
    have hs6 : 6 ≤ s := by dsimp [s]; omega
    let a0 : Fin (s - 1) := ⟨0, by omega⟩
    let a1 : Fin (s - 1) := ⟨1, by omega⟩
    let b0 : Fin s := ⟨0, by omega⟩
    let b1 : Fin s := ⟨1, by omega⟩
    have ha01 : a0 ≠ a1 := Fin.ext_iff.not.mpr (by dsimp [a0, a1]; omega)
    have hb01 : b0 ≠ b1 := Fin.ext_iff.not.mpr (by dsimp [b0, b1]; omega)
    let G := cutJoinGraph (circMinusOneEdge (s - 1)) (circMinusTwoPlusOne s) a0 a1 b0 b1
    have hdeg1 := circMinusOneEdge_degrees (by omega : 5 ≤ s - 1)
    have hG1_deg : (circMinusOneEdge (s - 1)).degree a0 = 3 ∧
        (circMinusOneEdge (s - 1)).degree a1 = 3 ∧
        ∀ i, i ≠ a0 → i ≠ a1 → (circMinusOneEdge (s - 1)).degree i = 4 :=
      ⟨hdeg1.1, hdeg1.2.1, fun i hi0 hi1 ↦ hdeg1.2.2 i
        (fun h ↦ hi0 (Fin.ext h)) (fun h ↦ hi1 (Fin.ext h))⟩
    have hdeg2 := circMinusTwoPlusOne_degrees hs6
    have hG2_deg : (circMinusTwoPlusOne s).degree b0 = 3 ∧
        (circMinusTwoPlusOne s).degree b1 = 3 ∧
        ∀ j, j ≠ b0 → j ≠ b1 → (circMinusTwoPlusOne s).degree j = 4 :=
      ⟨hdeg2.1, hdeg2.2.1, fun j hj0 hj1 ↦ hdeg2.2.2.1 j
        (fun h ↦ hj0 (Fin.ext h)) (fun h ↦ hj1 (Fin.ext h))⟩
    have hres := cutJoinGraph_isEulerianGraph ha01 hb01 hG1_deg hG2_deg
      (circMinusOneEdge_reachable_zero (by omega : 5 ≤ s - 1))
      (circMinusTwoPlusOne_reachable_zero hs6)
    let A : Finset (Option (Fin (s - 1) ⊕ Fin s)) := Finset.univ.image (some ∘ Sum.inl)
    let B : Finset (Option (Fin (s - 1) ⊕ Fin s)) := Finset.univ.image (some ∘ Sum.inr)
    have hEA : (edgeSide G A).card = 2 * (s - 1) + 1 := hres.2.2.1
    have hEB : (edgeSide G B).card = 2 * s + 1 := hres.2.2.2
    have hnot : ¬ G.IsDoublyEulerian := cut_vertex_not_doubly_adj_two (v₀ := none) (A := A)
      (B := B) (by simp [A]) (by simp [B])
      (Finset.disjoint_left.mpr fun x hxA hxB ↦ by
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hxA
        simp [B] at hxB)
      (fun x ↦ by
        rcases x with _ | (i | j)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))
        · exact Or.inr (Or.inr (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)))
      (fun a ha b hb ↦ by
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hb
        simp [G, cutJoinGraph])
      (hres.1 none) (by omega) (by omega)
      (show G.Adj (some (.inr b0)) (some (.inr b1)) from hdeg2.2.2.2)
      (fun b hb hnone ↦ by
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hb
        simpa [G, cutJoinGraph] using hnone)
    have heq : fourRegIndOneWitness n =
        G.comap (finOptionSumEquiv n (s - 1) s (by omega)).symm := by
      simp [fourRegIndOneWitness, h5, h6, h7, h8, h9, h10, h11, hodd, G, s, a0, a1, b0, b1]
    exact comap_equiv_spec (finOptionSumEquiv n (s - 1) s (by omega)) heq
      ⟨hres.1, hres.2.1, hnot⟩

/-- **Theorem `thm:4regind1`** (`Eulerian.tex:872-879`): for every `n ≥ 5`, there exists a
4-regular Eulerian graph of order `n` that is not doubly Eulerian (hence has avoidance index `1`).
-/
theorem thm_4regind1 {n : ℕ} (hn : 5 ≤ n) :
    ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      G.IsRegularOfDegree 4 ∧ G.IsEulerianGraph ∧ ¬ G.IsDoublyEulerian ∧
        G.avoidanceIndex = 1 := by
  have hs := fourRegIndOneWitness_spec hn
  have hne : (fourRegIndOneWitness n).edgeFinset.Nonempty := by
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    have h0 : 0 < (fourRegIndOneWitness n).degree ⟨0, by omega⟩ := by
      rw [hs.1 ⟨0, by omega⟩]; omega
    obtain ⟨w, hw⟩ := ((fourRegIndOneWitness n).degree_pos_iff_exists_adj ⟨0, by omega⟩).mp h0
    exact ⟨s(⟨0, by omega⟩, w), mem_edgeFinset.mpr ((fourRegIndOneWitness n).mem_edgeSet.mpr hw)⟩
  have h1 := one_le_avoidanceIndex hs.2.1 hne
  have hlt2 : ¬ 2 ≤ (fourRegIndOneWitness n).avoidanceIndex := by
    intro h2
    exact hs.2.2 ((isDoublyEulerian_iff_two_le_avoidanceIndex hne).mpr ⟨hs.2.1, h2⟩)
  exact ⟨fourRegIndOneWitness n, inferInstance, hs.1, hs.2.1, hs.2.2, by omega⟩

end Thm4RegInd1

end Papers.arxiv_2304_11021
