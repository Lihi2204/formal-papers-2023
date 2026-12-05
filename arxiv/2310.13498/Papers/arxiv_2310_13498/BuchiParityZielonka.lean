module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keya Prakash, "Checking History-Determinism
   is NP-hard for Parity Automata", arXiv:2310.13498, https://arxiv.org/abs/2310.13498. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_13498.ZielonkaTree
import Mathlib.Tactic.Linarith

/-!
# Zielonka Tree and Explicit Automaton for the Büchi-Parity Muller Condition

Formalizes Section 5 and Appendix B (`lem:Appendix2`) of Keya Prakash, *"Checking
History-Determinism is NP-hard for Parity Automata"* (`arXiv:2310.13498`):

* Refutes the off-by-one leaf count `⌈d₂ / 2⌉` stated in `lem:Appendix2`
  (`zielonka_buchiParity_counterexample`).
* Proves the sharp repaired leaf count `⌈d₂ / 2⌉ + 1 = (d₂ + 1) / 2 + 1` and height `d₂`
  (`zielonka_buchiParity_leaves_and_height`).
* Constructs and verifies the explicit polynomial-time `((d₂ + 1) / 2 + 1)`-state deterministic
  parity automaton `buchiParityZielonkaStep` recognizing the Büchi-parity condition.
-/

public section

namespace Papers.arxiv_2310_13498

open Filter

/-! ### The Büchi-Parity Muller Condition `Z_{d₂}` (§5, Appendix B `lem:Appendix2`) -/

/-- Colour type `{1, 2} × [0, d₂]` of the Muller condition in §5:
`0 : Fin 2` represents colour `1` (odd) and `1 : Fin 2` represents colour `2` (even). -/
abbrev BuchiParityColor (d₂ : ℕ) : Type := Fin 2 × Fin (d₂ + 1)

/-- The Muller condition `([1, 2] × [d₂], F)` of §5 (L519):
a subset `S ⊆ {1, 2} × [d₂]` belongs to `F` iff whenever `max (S|_1) = 2` (i.e. some `(1, c) ∈ S`),
`max (S|_2)` is even. -/
@[expose] def buchiParityAccept (d₂ : ℕ) : Finset (Finset (BuchiParityColor d₂)) :=
  Finset.univ.filter fun S ↦
    (∃ p ∈ S, p.1 = 1) →
      ∃ m : Fin (d₂ + 1), Even m.1 ∧ (∃ p ∈ S, p.2 = m) ∧ ∀ p ∈ S, p.2.1 ≤ m.1

/-- The Muller condition `([1, 2] × [d₂], F)` as a `MullerCondition`. -/
@[expose] def buchiParityMuller (d₂ : ℕ) : MullerCondition (BuchiParityColor d₂) :=
  ⟨buchiParityAccept d₂⟩

/-- The accepting family of `buchiParityMuller d₂` is `buchiParityAccept d₂`. -/
@[simp] theorem buchiParityMuller_accept (d₂ : ℕ) :
    (buchiParityMuller d₂).accept = buchiParityAccept d₂ := rfl

/-- Membership characterization for `buchiParityAccept d₂`. -/
theorem mem_buchiParityAccept_iff {d₂ : ℕ} {S : Finset (BuchiParityColor d₂)} :
    S ∈ buchiParityAccept d₂ ↔
      ((∃ p ∈ S, p.1 = 1) →
        ∃ m : Fin (d₂ + 1), Even m.1 ∧ (∃ p ∈ S, p.2 = m) ∧ ∀ p ∈ S, p.2.1 ≤ m.1) := by
  simp only [buchiParityAccept, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Full rectangle `{1, 2} × [0, k]` inside `BuchiParityColor d₂`. -/
@[expose] def rectFull (d₂ k : ℕ) : Finset (BuchiParityColor d₂) :=
  Finset.univ.filter fun p ↦ p.2.1 ≤ k

/-- Odd-first-component rectangle `{1} × [0, k]` inside `BuchiParityColor d₂`. -/
@[expose] def rectOdd (d₂ k : ℕ) : Finset (BuchiParityColor d₂) :=
  Finset.univ.filter fun p ↦ p.1 = 0 ∧ p.2.1 ≤ k

/-- Membership of `rectFull d₂ k` in `buchiParityAccept d₂` (for `k ≤ d₂`): holds iff `Even k`. -/
theorem rectFull_mem_accept_iff {d₂ k : ℕ} (hk : k ≤ d₂) :
    rectFull d₂ k ∈ buchiParityAccept d₂ ↔ Even k := by
  simp only [buchiParityAccept, Finset.mem_filter, Finset.mem_univ, true_and, rectFull]
  constructor
  · intro h
    obtain ⟨m, hm_ev, ⟨p, hp, hpm⟩, hmax⟩ := h ⟨(1, ⟨k, by omega⟩), le_rfl, rfl⟩
    have hkm : k ≤ m.1 := hmax (1, ⟨k, by omega⟩) le_rfl
    have hple : p.2.1 ≤ k := hp
    have heq : m.1 = k := by rw [← hpm]; omega
    exact heq ▸ hm_ev
  · intro hev _
    exact ⟨⟨k, by omega⟩, hev, ⟨(1, ⟨k, by omega⟩), le_rfl, rfl⟩, fun p hp ↦ hp⟩

/-- Every nonempty subset of `rectOdd d₂ k` belongs to `buchiParityAccept d₂`. -/
theorem subset_rectOdd_mem_accept {d₂ k : ℕ} {S : Finset (BuchiParityColor d₂)}
    (hS : S ⊆ rectOdd d₂ k) : S ∈ buchiParityAccept d₂ := by
  simp only [buchiParityAccept, Finset.mem_filter, Finset.mem_univ, true_and]
  rintro ⟨p, hpS, hp1⟩
  have h0 := (Finset.mem_filter.mp (hS hpS)).2.1
  rw [h0] at hp1
  exact absurd hp1 (by decide)

/-- `rectOdd d₂ k` is always a leaf of the Zielonka tree (has no Zielonka children). -/
theorem zielonkaChildren_rectOdd (d₂ k : ℕ) :
    zielonkaChildren (buchiParityAccept d₂) (rectOdd d₂ k) = ∅ := by
  ext S
  simp only [mem_zielonkaChildren_iff, Finset.notMem_empty, iff_false, not_and]
  intro hsub _ _ hopp
  have h1 : rectOdd d₂ k ∈ buchiParityAccept d₂ := subset_rectOdd_mem_accept Finset.Subset.rfl
  have h2 : S ∈ buchiParityAccept d₂ := subset_rectOdd_mem_accept hsub
  exact False.elim ((hopp.mp h1) h2)

/-- For `k = 0`, `rectFull d₂ 0` has no Zielonka children (it is a leaf). -/
theorem zielonkaChildren_rectFull_zero (d₂ : ℕ) :
    zielonkaChildren (buchiParityAccept d₂) (rectFull d₂ 0) = ∅ := by
  ext S
  simp only [mem_zielonkaChildren_iff, Finset.notMem_empty, iff_false, not_and]
  intro hsub hne _ hopp
  have h1 : rectFull d₂ 0 ∈ buchiParityAccept d₂ :=
    (rectFull_mem_accept_iff (Nat.zero_le d₂)).mpr Even.zero
  have h2 : S ∈ buchiParityAccept d₂ := by
    simp only [buchiParityAccept, Finset.mem_filter, Finset.mem_univ, true_and]
    rintro ⟨p, hpS, _⟩
    have hp0 : p.2 = ⟨0, Nat.zero_lt_succ d₂⟩ :=
      Fin.ext (Nat.eq_zero_of_le_zero (Finset.mem_filter.mp (hsub hpS)).2)
    exact ⟨⟨0, Nat.zero_lt_succ d₂⟩, Even.zero, ⟨p, hpS, hp0⟩,
      fun q hqS ↦ (Finset.mem_filter.mp (hsub hqS)).2⟩
  exact False.elim ((hopp.mp h1) h2)

/-- For even `k = 2 * m + 2 ≤ d₂`, the unique Zielonka child of `rectFull d₂ (2 * m + 2)` is
`rectFull d₂ (2 * m + 1)`. -/
theorem zielonkaChildren_rectFull_even {d₂ m : ℕ} (hk : 2 * m + 2 ≤ d₂) :
    zielonkaChildren (buchiParityAccept d₂) (rectFull d₂ (2 * m + 2)) =
      {rectFull d₂ (2 * m + 1)} := by
  have hpar_in : rectFull d₂ (2 * m + 2) ∈ buchiParityAccept d₂ :=
    (rectFull_mem_accept_iff hk).mpr ⟨m + 1, by omega⟩
  have hchild_not : rectFull d₂ (2 * m + 1) ∉ buchiParityAccept d₂ := by
    rw [rectFull_mem_accept_iff (by omega), Nat.even_iff]; omega
  have hsub_child : rectFull d₂ (2 * m + 1) ⊂ rectFull d₂ (2 * m + 2) := by
    unfold rectFull
    rw [Finset.ssubset_iff_of_subset (fun p hp ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := (Finset.mem_filter.mp hp).2; omega⟩)]
    exact ⟨(1, ⟨2 * m + 2, by omega⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩,
      by simp⟩
  -- Every subset `Y ⊆ rectFull d₂ (2 * m + 2)` not in `accept` lies in `rectFull d₂ (2*m+1)`.
  have hnot_sub : ∀ Y ⊆ rectFull d₂ (2 * m + 2), Y ∉ buchiParityAccept d₂ →
      Y ⊆ rectFull d₂ (2 * m + 1) := by
    intro Y hYsub hYnot p hpY
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hp_le : p.2.1 ≤ 2 * m + 2 := (Finset.mem_filter.mp (hYsub hpY)).2
    by_contra hgt
    have hp_eq : p.2.1 = 2 * m + 2 := by omega
    apply hYnot
    simp only [buchiParityAccept, Finset.mem_filter, Finset.mem_univ, true_and]
    intro _
    exact ⟨⟨2 * m + 2, by omega⟩, show Even (2 * m + 2) from ⟨m + 1, by omega⟩,
      ⟨p, hpY, Fin.ext hp_eq⟩, fun q hq ↦ (Finset.mem_filter.mp (hYsub hq)).2⟩
  ext S
  simp only [mem_zielonkaChildren_iff, Finset.mem_powerset, Finset.mem_singleton]
  constructor
  · rintro ⟨hSsub, _, _, hopp, hmax⟩
    have hSnot : S ∉ buchiParityAccept d₂ := hopp.mp hpar_in
    have hSle : S ⊆ rectFull d₂ (2 * m + 1) := hnot_sub S hSsub hSnot
    by_contra hne
    have hSlt : S ⊂ rectFull d₂ (2 * m + 1) := Finset.ssubset_iff_subset_ne.mpr ⟨hSle, hne⟩
    exact hmax (rectFull d₂ (2 * m + 1)) hsub_child.subset
      hSlt hsub_child (by simp [hpar_in, hchild_not])
  · rintro rfl
    refine ⟨hsub_child.subset, ⟨(0, ⟨0, by omega⟩), by simp [rectFull]⟩, hsub_child,
      by simp [hpar_in, hchild_not], ?_⟩
    intro Y hYsub hlt _ hopp
    have hYnot : Y ∉ buchiParityAccept d₂ := hopp.mp hpar_in
    have hYle := hnot_sub Y hYsub hYnot
    exact hlt.not_subset hYle

/-- For odd `k = 2 * m + 1 ≤ d₂`, the Zielonka children of `rectFull d₂ (2 * m + 1)` are
precisely `rectFull d₂ (2 * m)` and `rectOdd d₂ (2 * m + 1)`. -/
theorem zielonkaChildren_rectFull_odd {d₂ m : ℕ} (hk : 2 * m + 1 ≤ d₂) :
    zielonkaChildren (buchiParityAccept d₂) (rectFull d₂ (2 * m + 1)) =
      {rectFull d₂ (2 * m), rectOdd d₂ (2 * m + 1)} := by
  have hpar_not : rectFull d₂ (2 * m + 1) ∉ buchiParityAccept d₂ := by
    rw [rectFull_mem_accept_iff hk, Nat.even_iff]; omega
  have hch1_in : rectFull d₂ (2 * m) ∈ buchiParityAccept d₂ :=
    (rectFull_mem_accept_iff (by omega)).mpr ⟨m, by omega⟩
  have hch2_in : rectOdd d₂ (2 * m + 1) ∈ buchiParityAccept d₂ :=
    subset_rectOdd_mem_accept Finset.Subset.rfl
  have hsub1 : rectFull d₂ (2 * m) ⊂ rectFull d₂ (2 * m + 1) := by
    unfold rectFull
    rw [Finset.ssubset_iff_of_subset (fun p hp ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := (Finset.mem_filter.mp hp).2; omega⟩)]
    exact ⟨(1, ⟨2 * m + 1, by omega⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩,
      by simp⟩
  have hsub2 : rectOdd d₂ (2 * m + 1) ⊂ rectFull d₂ (2 * m + 1) := by
    unfold rectOdd rectFull
    rw [Finset.ssubset_iff_of_subset (fun p hp ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2.2⟩)]
    exact ⟨(1, ⟨2 * m + 1, by omega⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩,
      by simp⟩
  -- Every `Y ⊆ rectFull d₂ (2 * m + 1)` in `accept` lies in `rectFull (2*m)` or `rectOdd (2*m+1)`.
  have hin_sub : ∀ Y ⊆ rectFull d₂ (2 * m + 1), Y ∈ buchiParityAccept d₂ →
      Y ⊆ rectFull d₂ (2 * m) ∨ Y ⊆ rectOdd d₂ (2 * m + 1) := by
    intro Y hYsub hYin
    by_cases hhas1 : ∃ p ∈ Y, p.1 = 1
    · left
      simp only [buchiParityAccept, Finset.mem_filter, Finset.mem_univ, true_and] at hYin
      obtain ⟨M, hMev, ⟨q, hqY, hqM⟩, hmax⟩ := hYin hhas1
      intro p hpY
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hMle : M.1 ≤ 2 * m + 1 := hqM ▸ (Finset.mem_filter.mp (hYsub hqY)).2
      have hMne : M.1 ≠ 2 * m + 1 := fun heq ↦ by
        rw [heq, Nat.even_iff] at hMev; omega
      have hpM := hmax p hpY
      omega
    · right
      push Not at hhas1
      intro p hpY
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, (Finset.mem_filter.mp (hYsub hpY)).2⟩
      have hne := hhas1 p hpY
      have hp1 : p.1.1 = 0 := by
        have hlt := p.1.isLt
        have hne1 : p.1.1 ≠ 1 := fun h ↦ hne (Fin.ext h)
        omega
      exact Fin.ext hp1
  have hnot12 : ¬ rectFull d₂ (2 * m) ⊆ rectOdd d₂ (2 * m + 1) := by
    intro h
    have hmem : (1, ⟨0, by omega⟩) ∈ rectFull d₂ (2 * m) := by simp [rectFull]
    have h10 : (1 : Fin 2) = 0 := (Finset.mem_filter.mp (h hmem)).2.1
    exact absurd h10 (by decide)
  have hnot21 : ¬ rectOdd d₂ (2 * m + 1) ⊆ rectFull d₂ (2 * m) := by
    intro h
    have hmem : (0, ⟨2 * m + 1, by omega⟩) ∈ rectOdd d₂ (2 * m + 1) := by simp [rectOdd]
    have hle : (⟨2 * m + 1, by omega⟩ : Fin (d₂ + 1)).1 ≤ 2 * m := (Finset.mem_filter.mp (h hmem)).2
    dsimp only at hle
    omega
  ext S
  simp only [mem_zielonkaChildren_iff, Finset.mem_powerset, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · rintro ⟨hSsub, _, _, hopp, hmax⟩
    have hSin : S ∈ buchiParityAccept d₂ := by tauto
    rcases hin_sub S hSsub hSin with h1 | h2
    · left
      by_contra hne
      exact hmax _ hsub1.subset
        (Finset.ssubset_iff_subset_ne.mpr ⟨h1, hne⟩) hsub1 (by simp [hpar_not, hch1_in])
    · right
      by_contra hne
      exact hmax _ hsub2.subset
        (Finset.ssubset_iff_subset_ne.mpr ⟨h2, hne⟩) hsub2 (by simp [hpar_not, hch2_in])
  · rintro (rfl | rfl)
    · refine ⟨hsub1.subset, ⟨(0, ⟨0, by omega⟩), by simp [rectFull]⟩, hsub1,
        by simp [hpar_not, hch1_in], ?_⟩
      intro Y hYsub hlt _ hopp
      have hYin : Y ∈ buchiParityAccept d₂ := by tauto
      rcases hin_sub Y hYsub hYin with h1 | h2
      · exact hlt.not_subset h1
      · exact hnot12 (hlt.subset.trans h2)
    · refine ⟨hsub2.subset, ⟨(0, ⟨0, by omega⟩), by simp [rectOdd]⟩, hsub2,
        by simp [hpar_not, hch2_in], ?_⟩
      intro Y hYsub hlt _ hopp
      have hYin : Y ∈ buchiParityAccept d₂ := by tauto
      rcases hin_sub Y hYsub hYin with h1 | h2
      · exact hnot21 (hlt.subset.trans h1)
      · exact hlt.not_subset h2

/-- Exact leaves and height of `rectFull d₂ k` for all `k ≤ d₂`. -/
theorem zielonka_rectFull_leaves_and_height (d₂ : ℕ) :
    ∀ k ≤ d₂,
      zielonkaLeaves (buchiParityAccept d₂) (rectFull d₂ k) = (k + 1) / 2 + 1 ∧
      zielonkaHeight (buchiParityAccept d₂) (rectFull d₂ k) = k := by
  intro k
  induction k with
  | zero =>
    intro _
    rw [zielonkaLeaves_eq, zielonkaHeight_eq, zielonkaChildren_rectFull_zero]
    simp
  | succ k ih =>
    intro hk
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · -- `k + 1 = 2 * m + 1` (odd)
      have h2m : m + m = 2 * m := by omega
      rw [h2m] at hk ih ⊢
      have hne : rectFull d₂ (2 * m) ≠ rectOdd d₂ (2 * m + 1) := by
        intro heq
        have hmem : (1, ⟨0, by omega⟩) ∈ rectFull d₂ (2 * m) := by simp [rectFull]
        rw [heq] at hmem
        simp [rectOdd] at hmem
      have hodd_l : zielonkaLeaves (buchiParityAccept d₂) (rectOdd d₂ (2 * m + 1)) = 1 := by
        rw [zielonkaLeaves_eq, zielonkaChildren_rectOdd]; simp
      have hodd_h : zielonkaHeight (buchiParityAccept d₂) (rectOdd d₂ (2 * m + 1)) = 0 := by
        rw [zielonkaHeight_eq, zielonkaChildren_rectOdd]; simp
      obtain ⟨ihl, ihh⟩ := ih (by omega)
      rw [zielonkaLeaves_eq, zielonkaHeight_eq, zielonkaChildren_rectFull_odd hk]
      simp only [Finset.insert_ne_empty, ↓reduceIte, Finset.sum_pair hne, Finset.sup_insert,
        Finset.sup_singleton, ihl, ihh, hodd_l, hodd_h]
      exact ⟨by omega, by omega⟩
    · -- `k + 1 = 2 * m + 2` (even)
      have h2m2 : 2 * m + 1 + 1 = 2 * m + 2 := by omega
      rw [h2m2] at hk ⊢
      obtain ⟨ihl, ihh⟩ := ih (by omega)
      rw [zielonkaLeaves_eq, zielonkaHeight_eq, zielonkaChildren_rectFull_even hk]
      simp only [Finset.singleton_ne_empty, ↓reduceIte, Finset.sum_singleton, Finset.sup_singleton,
        ihl, ihh]
      exact ⟨by omega, by omega⟩

/-- **Sharp Repaired Lemma `lem:Appendix2` (§5 & Appendix B):**
The Zielonka tree `Z_{d₂}` of the Büchi-parity Muller condition `([1, 2] × [d₂], F)` has
`⌈d₂ / 2⌉ + 1` (i.e. `(d₂ + 1) / 2 + 1`) leaves and height `d₂`. -/
theorem zielonka_buchiParity_leaves_and_height (d₂ : ℕ) :
    zielonkaLeaves (buchiParityAccept d₂) Finset.univ = (d₂ + 1) / 2 + 1 ∧
      zielonkaHeight (buchiParityAccept d₂) Finset.univ = d₂ := by
  have huniv : (Finset.univ : Finset (BuchiParityColor d₂)) = rectFull d₂ d₂ := by
    ext p; simp [rectFull, Nat.le_of_lt_succ p.2.2]
  rw [huniv]
  exact zielonka_rectFull_leaves_and_height d₂ d₂ le_rfl

/-- **Counterexample to the literal leaf count `⌈d₂ / 2⌉` in `lem:Appendix2` (`arXiv:2310.13498`,
main.tex:521-523):**
For every `d₂ : ℕ`, the Zielonka tree `Z_{d₂}` has `(d₂ + 1) / 2 + 1` leaves, which strictly
exceeds `⌈d₂ / 2⌉ = (d₂ + 1) / 2` (e.g. `Z_0` has `1 ≠ 0` leaf and `Z_1` has `2 ≠ 1` leaves). -/
theorem zielonka_buchiParity_counterexample (d₂ : ℕ) :
    zielonkaLeaves (buchiParityAccept d₂) Finset.univ ≠ (d₂ + 1) / 2 := by
  rw [(zielonka_buchiParity_leaves_and_height d₂).1]
  omega

/-! ### Explicit Polynomial-Time Zielonka Automaton for `buchiParityMuller d₂` (§5) -/

/-- Explicit transition function `(nextState, priority)` of the `((d₂ + 1) / 2 + 1)`-state
deterministic parity automaton `D_{Z_{d₂}}` recognizing `buchiParityMuller d₂` on colours
`(a, c) ∈ {1, 2} × [0, d₂]` (represented as `a : ℕ` in `{1, 2}` and `c : ℕ` in `[0, d₂]`). -/
@[expose] def buchiParityZielonkaStep (q : ℕ) (a c : ℕ) : ℕ × ℕ :=
  if q = 0 then
    if c % 2 = 0 then (0, c) else (c / 2 + 1, c)
  else if c ≤ 2 * (q - 1) + 1 then
    if a = 1 then (q, 2 * (q - 1)) else (0, 2 * (q - 1) + 1)
  else if c % 2 = 0 then (0, c) else (c / 2 + 1, c)

/-- Transition of `buchiParityZielonkaStep` from the root state `q = 0`. -/
@[simp] theorem buchiParityZielonkaStep_zero (a c : ℕ) :
    buchiParityZielonkaStep 0 a c = if c % 2 = 0 then (0, c) else (c / 2 + 1, c) := by
  simp [buchiParityZielonkaStep]

/-- Transition of `buchiParityZielonkaStep` from `q ≠ 0` when `c ≤ 2 * (q - 1) + 1`. -/
theorem buchiParityZielonkaStep_pos_le {q a c : ℕ} (hq : q ≠ 0) (hle : c ≤ 2 * (q - 1) + 1) :
    buchiParityZielonkaStep q a c =
      if a = 1 then (q, 2 * (q - 1)) else (0, 2 * (q - 1) + 1) := by
  simp [buchiParityZielonkaStep, hq, hle]

/-- Transition of `buchiParityZielonkaStep` from `q ≠ 0` when `¬ c ≤ 2 * (q - 1) + 1`. -/
theorem buchiParityZielonkaStep_pos_gt {q a c : ℕ} (hq : q ≠ 0) (hgt : ¬ c ≤ 2 * (q - 1) + 1) :
    buchiParityZielonkaStep q a c = if c % 2 = 0 then (0, c) else (c / 2 + 1, c) := by
  simp [buchiParityZielonkaStep, hq, hgt]

/-- State and priority bounds of `buchiParityZielonkaStep`. -/
theorem buchiParityZielonkaStep_bounds {d₂ q a c : ℕ}
    (hq : q < (d₂ + 1) / 2 + 1) (hc : c ≤ d₂) :
    (buchiParityZielonkaStep q a c).1 < (d₂ + 1) / 2 + 1 ∧
      (buchiParityZielonkaStep q a c).2 ≤ d₂ := by
  unfold buchiParityZielonkaStep
  split_ifs <;> omega

/-- **Correctness of the explicit polynomial-time Zielonka automaton `D_{Z_{d₂}}`:**
For every infinite sequence `w : ℕ → ℕ × ℕ` with `w n.1 ∈ {1, 2}` and `w n.2 ≤ d₂`, the run of
`buchiParityZielonkaStep` starting at state `0` satisfies the parity condition iff
`SatisfiesParity (fun n ↦ (w n).1) → SatisfiesParity (fun n ↦ (w n).2)`. -/
theorem buchiParityZielonkaStep_accepts_iff (d₂ : ℕ) (w : ℕ → ℕ × ℕ)
    (hw1 : ∀ n, (w n).1 = 1 ∨ (w n).1 = 2) (hw2 : ∀ n, (w n).2 ≤ d₂) :
    let st : ℕ → ℕ := Nat.rec 0 fun n q ↦ (buchiParityZielonkaStep q (w n).1 (w n).2).1
    SatisfiesParity (fun n ↦ (buchiParityZielonkaStep (st n) (w n).1 (w n).2).2) ↔
      (SatisfiesParity (fun n ↦ (w n).1) → SatisfiesParity (fun n ↦ (w n).2)) := by
  intro st
  have hst_lt : ∀ n, st n < (d₂ + 1) / 2 + 1 := fun n ↦ by
    induction n with
    | zero => change 0 < (d₂ + 1) / 2 + 1; omega
    | succ n ih => exact (buchiParityZielonkaStep_bounds ih (hw2 n)).1
  have hprio_le : ∀ n, (buchiParityZielonkaStep (st n) (w n).1 (w n).2).2 ≤ d₂ := fun n ↦
    (buchiParityZielonkaStep_bounds (hst_lt n) (hw2 n)).2
  have hbdd1 : ∀ n, (w n).1 ≤ 2 := fun n ↦ by rcases hw1 n with h | h <;> omega
  obtain ⟨m₁, hm₁f, hm₁b⟩ := exists_max_infOcc_of_bdd hbdd1
  obtain ⟨m₂, hm₂f, hm₂b⟩ := exists_max_infOcc_of_bdd hw2
  have hm₁_mem : m₁ = 1 ∨ m₁ = 2 := by obtain ⟨k, hk⟩ := hm₁f.exists; exact hk ▸ hw1 k
  have hm₂_le : m₂ ≤ d₂ := by obtain ⟨k, hk⟩ := hm₂f.exists; exact hk ▸ hw2 k
  -- Helper: characterise RHS in terms of `m₁` and `m₂`.
  have hrhs : (SatisfiesParity (fun n ↦ (w n).1) → SatisfiesParity (fun n ↦ (w n).2)) ↔
      (m₁ = 2 → Even m₂) := by
    constructor
    · intro himp hm12
      have h1 : SatisfiesParity (fun n ↦ (w n).1) := ⟨2, ⟨1, rfl⟩, hm12 ▸ hm₁f, hm12 ▸ hm₁b⟩
      obtain ⟨m, hev, hmf, hmb⟩ := himp h1
      have := eq_of_max_infOcc hmf hmb hm₂f hm₂b
      exact this ▸ hev
    · intro himp ⟨m, hev, hmf, hmb⟩
      have hm_eq := eq_of_max_infOcc hmf hmb hm₁f hm₁b
      have hm12 : m₁ = 2 := by
        rcases hm₁_mem with h1 | h2
        · exfalso; rw [hm_eq, h1] at hev; exact Nat.not_even_one hev
        · exact h2
      exact ⟨m₂, himp hm12, hm₂f, hm₂b⟩
  rw [hrhs]
  -- Pick `N` after which `(w n).1 ≤ m₁` and `(w n).2 ≤ m₂`.
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hm₁b
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp hm₂b
  let N := max N₁ N₂
  have hle1 : ∀ n ≥ N, (w n).1 ≤ m₁ := fun n hn ↦ hN₁ n (le_trans (le_max_left _ _) hn)
  have hle2 : ∀ n ≥ N, (w n).2 ≤ m₂ := fun n hn ↦ hN₂ n (le_trans (le_max_right _ _) hn)
  -- Case split on whether `m₂` is even or odd!
  rcases Nat.even_or_odd m₂ with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · -- `m₂ = k + k` (even): RHS is trivially true; max inf-occ priority is `2 * k`.
    have h2k : k + k = 2 * k := by omega
    rw [h2k] at hm₂f hm₂b hm₂_le hle2 ⊢
    simp only [show Even (2 * k) from ⟨k, by omega⟩, implies_true, iff_true]
    -- Show every `n ≥ N` has priority `≤ 2 * k`, EXCEPT if `st n` has `2 * (st n - 1) + 1 > 2 * k`
    -- (which can only persist until `a = 2` or never changes!). Wait: if `st N = j + 1` with
    -- `2 * j + 1 > 2 * k` and `w n.1 = 1` forever after `N`, then `st n` STAYS at `j + 1` with
    -- priority `2 * j` (EVEN!!) forever!!
    by_cases hstuck : ∃ j, (∀ᶠ n in atTop, st n = j + 1) ∧ 2 * k < 2 * j + 1
    · obtain ⟨j, hj_ev, hgt⟩ := hstuck
      obtain ⟨M, hM⟩ := eventually_atTop.mp hj_ev
      have hprio_ev : ∀ᶠ n in atTop,
          (buchiParityZielonkaStep (st n) (w n).1 (w n).2).2 = 2 * j := by
        refine eventually_atTop.mpr ⟨max M N, fun n hn ↦ ?_⟩
        have hst_n : st n = j + 1 := hM n (le_trans (le_max_left _ _) hn)
        have hst_n1 : st (n + 1) = j + 1 := hM (n + 1) (by omega)
        have hw_le : (w n).2 ≤ 2 * k := hle2 n (le_trans (le_max_right _ _) hn)
        have ha1 : (w n).1 = 1 := by
          by_contra hne
          have hst_zero : st (n + 1) = 0 := by
            change (buchiParityZielonkaStep (st n) (w n).1 (w n).2).1 = 0
            rw [hst_n]; unfold buchiParityZielonkaStep
            simp [show (w n).2 ≤ 2 * j + 1 by omega, hne]
          omega
        rw [hst_n]; unfold buchiParityZielonkaStep
        simp [show (w n).2 ≤ 2 * j + 1 by omega, ha1]
      exact ⟨2 * j, ⟨j, by omega⟩, hprio_ev.frequently, hprio_ev.mono fun _ h ↦ le_of_eq h⟩
    · -- Otherwise, eventually `st n = 0 ∨ 2 * (st n - 1) + 1 ≤ 2 * k`.
      have hsmall : ∀ᶠ n in atTop, st n = 0 ∨ 2 * (st n - 1) + 1 ≤ 2 * k := by
        -- Once `st n` is small at some `M ≥ N`, it stays small forever (since `(w n).2 ≤ 2 * k`)!
        have hpres : ∀ n ≥ N, (st n = 0 ∨ 2 * (st n - 1) + 1 ≤ 2 * k) →
            st (n + 1) = 0 ∨ 2 * (st (n + 1) - 1) + 1 ≤ 2 * k := by
          intro n hn hsm
          have hw_le := hle2 n hn
          have hstep : st (n + 1) = (buchiParityZielonkaStep (st n) (w n).1 (w n).2).1 := rfl
          rw [hstep]
          unfold buchiParityZielonkaStep
          split_ifs with h0 hc hle ha1 hc2
          · exact Or.inl rfl
          · right; omega
          · exact hsm
          · exact Or.inl rfl
          · exact Or.inl rfl
          · right; omega
        have hex : ∃ M ≥ N, st M = 0 ∨ 2 * (st M - 1) + 1 ≤ 2 * k := by
          by_contra hall
          push Not at hall
          -- Then for ALL `n ≥ N`, `st n ≠ 0` and `2 * k < 2 * (st n - 1) + 1`!
          -- So `(w n).2 ≤ 2 * k < 2 * (st n - 1) + 1`, so `st` can ONLY stay fixed (if `a = 1`)
          -- or jump to `0` (impossible!) — hence `st n = st N` for all `n ≥ N`!
          have hconst : ∀ m, st (N + m) = st N := by
            intro m; induction m with
            | zero => rfl
            | succ m ih =>
              have hne0 := (hall (N + m) (by omega)).1
              have hgt := (hall (N + m) (by omega)).2
              have hne0' := (hall (N + m + 1) (by omega)).1
              have hw_le := hle2 (N + m) (by omega)
              have hstep : st (N + m + 1) =
                  (buchiParityZielonkaStep (st (N + m)) (w (N + m)).1 (w (N + m)).2).1 := rfl
              unfold buchiParityZielonkaStep at hstep
              rw [ite_eq_right hne0, ite_eq_left (by omega)] at hstep
              split_ifs at hstep
              · rw [show N + (m + 1) = N + m + 1 by omega, hstep, ih]
              · exact absurd hstep hne0'
          apply hstuck
          refine ⟨st N - 1, eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩, (hall N le_rfl).2⟩
          have := hconst (n - N)
          rw [Nat.add_sub_of_le hn] at this
          have hne0 := (hall N le_rfl).1
          omega
        obtain ⟨M, hMN, hM⟩ := hex
        refine eventually_atTop.mpr ⟨M, fun n hn ↦ ?_⟩
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
        induction d with
        | zero => exact hM
        | succ d ih =>
          rw [show M + (d + 1) = (M + d) + 1 by omega]
          exact hpres (M + d) (by omega) (ih (by omega))
      obtain ⟨M, hM⟩ := eventually_atTop.mp hsmall
      refine ⟨2 * k, ⟨k, by omega⟩, ?_, ?_⟩
      · -- Whenever `n ≥ max M N` and `(w n).2 = 2 * k`, priority is `2 * k`!
        rw [frequently_atTop] at hm₂f ⊢
        intro K
        obtain ⟨n, hn, hwn⟩ := hm₂f (max K (max M N))
        refine ⟨n, by omega, ?_⟩
        have hsm := hM n (by omega)
        dsimp only
        unfold buchiParityZielonkaStep
        rcases hsm with h0 | hle
        · rw [ite_eq_left h0, ite_eq_left (by rw [hwn]; omega), hwn]
        · split_ifs with h0' hc' hle'
          · exact hwn
          · omega
          · omega
          · omega
          · exact hwn
          · omega
      · refine eventually_atTop.mpr ⟨max M N, fun n hn ↦ ?_⟩
        have hsm := hM n (by omega)
        have hw_le := hle2 n (by omega)
        dsimp only
        unfold buchiParityZielonkaStep
        rcases hsm with h0 | hle
        · rw [ite_eq_left h0]; split_ifs <;> omega
        · split_ifs <;> omega
  · -- `m₂ = 2 * k + 1` (odd): RHS holds iff `m₁ ≠ 2` (i.e. `m₁ = 1`)!
    have hnot_ev : ¬ Even (2 * k + 1) := by rw [Nat.even_iff]; omega
    rcases hm₁_mem with rfl | rfl
    · -- `m₁ = 1`: RHS is true (`1 = 2 → ...` vacuously!). Show LHS is true!
      simp only [show (1 : ℕ) ≠ 2 by decide, false_implies, iff_true]
      -- From `N` onward, `(w n).1 = 1` ALWAYS and `(w n).2 ≤ 2 * k + 1`!
      have ha1 : ∀ n ≥ N, (w n).1 = 1 := fun n hn ↦ by
        rcases hw1 n with h | h
        · exact h
        · have := hle1 n hn; omega
      -- Wait until either `st` is already stuck at `j + 1` with `2 * j + 1 ≥ 2 * k + 1`,
      -- OR the first step `n₀ ≥ N` where `(w n₀).2 = 2 * k + 1` sends `st` to `k + 1`!
      obtain ⟨n₀, hn₀, hwn₀⟩ := frequently_atTop.mp hm₂f N
      have hbig : st (n₀ + 1) ≠ 0 ∧ 2 * k + 1 ≤ 2 * (st (n₀ + 1) - 1) + 1 := by
        have hstep : st (n₀ + 1) = (buchiParityZielonkaStep (st n₀) (w n₀).1 (w n₀).2).1 := rfl
        rw [hstep]
        unfold buchiParityZielonkaStep
        have ha := ha1 n₀ hn₀
        rw [hwn₀, ha]
        by_cases h0 : st n₀ = 0
        · rw [ite_eq_left h0, ite_eq_right (by omega)]; omega
        · rw [ite_eq_right h0]
          by_cases hle : 2 * k + 1 ≤ 2 * (st n₀ - 1) + 1
          · rw [ite_eq_left hle, ite_eq_left rfl]; exact ⟨h0, hle⟩
          · rw [ite_eq_right hle, ite_eq_right (by omega)]; omega
      -- From `n₀ + 1` onward, `st n` stays CONSTANT at `q* = st (n₀ + 1) = j + 1` and emits
      -- constant EVEN priority `2 * j` forever!
      have hconst : ∀ m, st (n₀ + 1 + m) = st (n₀ + 1) ∧
          (buchiParityZielonkaStep (st (n₀ + 1 + m))
            (w (n₀ + 1 + m)).1 (w (n₀ + 1 + m)).2).2 =
            2 * (st (n₀ + 1) - 1) := by
        intro m
        induction m with
        | zero =>
          refine ⟨rfl, ?_⟩
          simp only [Nat.add_zero]
          have ha := ha1 (n₀ + 1) (by omega)
          have hw_le := hle2 (n₀ + 1) (by omega)
          unfold buchiParityZielonkaStep
          rw [ite_eq_right hbig.1, ite_eq_left (by omega), ite_eq_left ha]
        | succ m ih =>
          have hst_eq : st (n₀ + 1 + (m + 1)) = st (n₀ + 1) := by
            rw [show n₀ + 1 + (m + 1) = (n₀ + 1 + m) + 1 by omega]
            change (buchiParityZielonkaStep (st (n₀ + 1 + m)) (w (n₀ + 1 + m)).1
              (w (n₀ + 1 + m)).2).1 = st (n₀ + 1)
            rw [ih.1]
            have ha := ha1 (n₀ + 1 + m) (by omega)
            have hw_le := hle2 (n₀ + 1 + m) (by omega)
            unfold buchiParityZielonkaStep
            rw [ite_eq_right hbig.1, ite_eq_left (by omega), ite_eq_left ha]
          refine ⟨hst_eq, ?_⟩
          rw [hst_eq]
          have ha := ha1 (n₀ + 1 + (m + 1)) (by omega)
          have hw_le := hle2 (n₀ + 1 + (m + 1)) (by omega)
          unfold buchiParityZielonkaStep
          rw [ite_eq_right hbig.1, ite_eq_left (by omega), ite_eq_left ha]
      have hev_p : ∀ᶠ n in atTop,
          (buchiParityZielonkaStep (st n) (w n).1 (w n).2).2 = 2 * (st (n₀ + 1) - 1) :=
        eventually_atTop.mpr ⟨n₀ + 1, fun n hn ↦ by
          have := (hconst (n - (n₀ + 1))).2
          rwa [Nat.add_sub_of_le hn] at this⟩
      exact ⟨2 * (st (n₀ + 1) - 1), ⟨st (n₀ + 1) - 1, by omega⟩, hev_p.frequently,
        hev_p.mono fun _ h ↦ le_of_eq h⟩
    · -- `m₁ = 2` and `m₂ = 2 * k + 1`: RHS is false; max inf-occ priority is `2 * k + 1`.
      simp only [true_implies, hnot_ev, iff_false]
      -- First, after the first `n₁ ≥ N` where `(w n₁).1 = 2` (exists since `m₁ = 2` occurs i.o.!),
      -- `st (n₁ + 1)` is small (`= 0` or `2 * (st - 1) + 1 ≤ 2 * k + 1`), and STAYS small forever!
      obtain ⟨n₁, hn₁, hwa2⟩ := frequently_atTop.mp hm₁f N
      have hsm_init : st (n₁ + 1) = 0 ∨ 2 * (st (n₁ + 1) - 1) + 1 ≤ 2 * k + 1 := by
        have hw_le := hle2 n₁ hn₁
        have hstep : st (n₁ + 1) = (buchiParityZielonkaStep (st n₁) (w n₁).1 (w n₁).2).1 := rfl
        rw [hstep]
        unfold buchiParityZielonkaStep
        split_ifs with h0 hc hle ha1 hc2
        · exact Or.inl rfl
        · right; omega
        · omega
        · exact Or.inl rfl
        · exact Or.inl rfl
        · right; omega
      have hsm_all : ∀ n ≥ n₁ + 1, st n = 0 ∨ 2 * (st n - 1) + 1 ≤ 2 * k + 1 := by
        intro n hn
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
        induction d with
        | zero => exact hsm_init
        | succ d ih =>
          have hsm := ih (by omega)
          have hw_le := hle2 (n₁ + 1 + d) (by omega)
          rw [show n₁ + 1 + (d + 1) = (n₁ + 1 + d) + 1 by omega]
          have hstep : st ((n₁ + 1 + d) + 1) =
              (buchiParityZielonkaStep (st (n₁ + 1 + d)) (w (n₁ + 1 + d)).1
                (w (n₁ + 1 + d)).2).1 := rfl
          rw [hstep]
          unfold buchiParityZielonkaStep
          split_ifs with h0 hc hle ha1 hc2
          · exact Or.inl rfl
          · right; omega
          · exact hsm
          · exact Or.inl rfl
          · exact Or.inl rfl
          · right; omega
      have hprio_le_odd : ∀ᶠ n in atTop,
          (buchiParityZielonkaStep (st n) (w n).1 (w n).2).2 ≤ 2 * k + 1 :=
        eventually_atTop.mpr ⟨n₁ + 1, fun n hn ↦ by
          have hsm := hsm_all n hn
          have hw_le := hle2 n (by omega)
          unfold buchiParityZielonkaStep
          rcases hsm with h0 | hle
          · rw [ite_eq_left h0]; split_ifs <;> omega
          · split_ifs <;> omega⟩
      -- Show priority `2 * k + 1` occurs INFINITELY OFTEN!
      have hprio_freq_odd : ∃ᶠ n in atTop,
          (buchiParityZielonkaStep (st n) (w n).1 (w n).2).2 = 2 * k + 1 := by
        rw [frequently_atTop]
        intro K
        obtain ⟨t₁, ht₁, hwt₁⟩ := frequently_atTop.mp hm₂f (max K (n₁ + 1))
        -- At `t₁`: if `st t₁ ≠ k + 1`, then step `t₁` emits priority `2 * k + 1` immediately!
        by_cases hst_eq : st t₁ = k + 1
        · -- `st t₁ = k + 1`; wait for the next step `t₂ ≥ t₁` where `(w t₂).1 = 2`!
          have hex2 : ∃ m, (w (t₁ + m)).1 = 2 := by
            obtain ⟨t₂, ht₂, hwt₂⟩ := frequently_atTop.mp hm₁f t₁
            exact ⟨t₂ - t₁, by rwa [Nat.add_sub_of_le ht₂]⟩
          let m := Nat.find hex2
          have hm2 : (w (t₁ + m)).1 = 2 := Nat.find_spec hex2
          have hstay_k : ∀ s ≤ m, st (t₁ + s) = k + 1 := by
            intro s hs
            induction s with
            | zero => exact hst_eq
            | succ s ihs =>
              have hne2 : (w (t₁ + s)).1 ≠ 2 := Nat.find_min hex2 (by omega)
              have ha1 : (w (t₁ + s)).1 = 1 := (hw1 _).resolve_right hne2
              have hw_le := hle2 (t₁ + s) (by omega)
              rw [show t₁ + (s + 1) = (t₁ + s) + 1 by omega]
              change (buchiParityZielonkaStep (st (t₁ + s))
                (w (t₁ + s)).1 (w (t₁ + s)).2).1 = k + 1
              rw [ihs (by omega)]
              unfold buchiParityZielonkaStep
              simp [show (w (t₁ + s)).2 ≤ 2 * k + 1 by omega, ha1]
          refine ⟨t₁ + m, by omega, ?_⟩
          rw [hstay_k m le_rfl]
          have hw_le := hle2 (t₁ + m) (by omega)
          unfold buchiParityZielonkaStep
          simp [show (w (t₁ + m)).2 ≤ 2 * k + 1 by omega, hm2]
        · refine ⟨t₁, by omega, ?_⟩
          have hsm := hsm_all t₁ (by omega)
          unfold buchiParityZielonkaStep
          rcases hsm with h0 | hle
          · rw [ite_eq_left h0, ite_eq_right (by omega), hwt₁]
          · split_ifs with h0' hc' hle' ha1' hc2'
            · exact hwt₁
            · exact hwt₁
            · omega
            · omega
            · omega
            · exact hwt₁
      rintro ⟨m, hm_ev, hmf, hmb⟩
      have hm_eq := eq_of_max_infOcc hmf hmb hprio_freq_odd hprio_le_odd
      rw [hm_eq] at hm_ev
      exact hnot_ev hm_ev

end Papers.arxiv_2310_13498
