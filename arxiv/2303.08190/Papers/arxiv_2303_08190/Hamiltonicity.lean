module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. C. Brewster, C. M. Mynhardt, L. E.
   Teshima, "The $i$-Graphs of Paths and Cycles", arXiv:2303.08190,
   https://arxiv.org/abs/2303.08190. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_08190.CyclesCount
public import Papers.arxiv_2303_08190.CyclesBracelet
public import PaperLib.Combinatorics.ExtremalGraphTheory.HamiltonianExtremal
public import PaperLib.Combinatorics.SimpleGraph.CayleyHamiltonian

/-!
# Classification and Hamiltonicity of Cycle $i$-Graphs $\mathscr{I}(C_n)$

Formalization of Theorem 3.7, Section 3.3 (`\label{sec:i:hamCycle}`,
Theorem 3.8 `\label{thm:i:Ham}`), the small Hamiltonian witnesses for $C_7$ and $C_{13}$
(Figures 7 and 9), and non-Hamiltonicity for
$n \equiv 1 \pmod 6$ with $n \ge 19$ of Brewster, Mynhardt, and
Teshima, *The $i$-Graphs of Paths and Cycles* (`arXiv:2303.08190`), proved under standard Lean
axioms.

## Main declarations

- **Classification of $\mathscr{I}(C_n)$**: `iGraph_cycleGraph_classification`.
- **Bipartite imbalance obstruction & Hamiltonicity trichotomy**:
  `not_hasHamiltonianPath_of_bipartition`, `not_isHamiltonian_of_bipartition`,
  `iGraph_cycleGraph_not_connected_of_mod_three_zero`,
  `iGraph_cycleGraph_isHamiltonian_of_mod_three_two_or_three`,
  `iGraph_cycleGraph_not_hamiltonian_not_traceable_of_mod_six_four`,
  `iGraph_cycleGraph_hamiltonian_classification`.
- **Small $n \equiv 1 \pmod 6$ Hamiltonian witnesses**:
  `braceletGraph_two_isHamiltonian`, `iGraph_cycleGraph_seven_isHamiltonian`,
  `braceletGraph_four_isHamiltonian`, `iGraph_cycleGraph_thirteen_isHamiltonian`.
- **Non-Hamiltonicity for $n \equiv 1 \pmod 6$, $n \ge 19$**:
  `type1Vertices`, `type2aVertices`, `card_type1Vertices`, `card_type2aVertices`,
  `type1_adj_subset_type2a`, `type2a_neighbors_characterization`, `type2b_neighbors_all_type2`,
  `type1_type2a_induced_two_regular`, `braceletGraph_two_mul_not_isHamiltonian`,
  `iGraph_cycleGraph_mod_six_one_not_isHamiltonian`, `iGraph_cycleGraph_isHamiltonian_iff`.

## Formalization Notes

None for the theorems formalized in this module.
-/

@[expose] public section

namespace Papers.arxiv_2303_08190

open SimpleGraph

/-! ### 1. Classification of $\mathscr{I}(C_n)$ -/

section Classification

/-- Complete classification of the $i$-graph of the $n$-cycle `cycleGraph n` for `3 ≤ n`. -/
theorem iGraph_cycleGraph_classification {n : ℕ} (hn : 3 ≤ n) :
    (n = 3 → Nonempty (iGraph (cycleGraph n) ≃g completeGraph (Fin 3))) ∧
    (n % 3 = 0 → 6 ≤ n → Nonempty (iGraph (cycleGraph n) ≃g (⊥ : SimpleGraph (Fin 3)))) ∧
    (n % 3 = 1 → Nonempty (iGraph (cycleGraph n) ≃g braceletGraph (n / 3))) ∧
    (n % 3 = 2 → Nonempty (iGraph (cycleGraph n) ≃g cycleGraph n)) := by
  obtain ⟨h3, h0, h2⟩ := iGraph_cycleGraph_nonOne_classification hn
  refine ⟨h3, h0, fun h1 ↦ ?_, h2⟩
  obtain ⟨k, hk, rfl⟩ : ∃ k : ℕ, 1 ≤ k ∧ n = 3 * k + 1 := ⟨n / 3, by omega, by omega⟩
  rw [show (3 * k + 1) / 3 = k by omega]
  exact iGraph_cycleGraph_mod_one_iso_bracelet hk

end Classification

/-! ### 2. Bipartite Imbalance Obstruction and Hamiltonicity Trichotomy -/

section BipartiteObstruction

private lemma walk_countP_bipartite_le {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {A B : Finset V} (hdisj : Disjoint A B)
    (hadj : ∀ ⦃u v : V⦄, G.Adj u v → (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A))
    {u v : V} (p : G.Walk u v) :
    (u ∈ A → p.support.countP (· ∈ A) ≤ p.support.countP (· ∈ B) + 1) ∧
    (u ∈ B → p.support.countP (· ∈ A) ≤ p.support.countP (· ∈ B)) := by
  induction p with
  | nil =>
    rename_i w
    simp only [Walk.support_nil, List.countP_cons, List.countP_nil, zero_add]
    refine ⟨fun hwA ↦ ?_, fun hwB ↦ ?_⟩
    · have hwB : w ∉ B := Finset.disjoint_left.mp hdisj hwA
      simp [hwA, hwB]
    · have hwA : w ∉ A := Finset.disjoint_right.mp hdisj hwB
      simp [hwA, hwB]
  | @cons u w v huw q ih =>
    simp only [Walk.support_cons, List.countP_cons]
    refine ⟨fun huA ↦ ?_, fun huB ↦ ?_⟩
    · have huB : u ∉ B := Finset.disjoint_left.mp hdisj huA
      have hwB : w ∈ B := by
        rcases hadj huw with ⟨_, hB⟩ | ⟨huB', _⟩
        · exact hB
        · exact absurd huB' huB
      have hq := ih.2 hwB
      simp [huA, huB]
      omega
    · have huA : u ∉ A := Finset.disjoint_right.mp hdisj huB
      have hwA : w ∈ A := by
        rcases hadj huw with ⟨huA', _⟩ | ⟨_, hA⟩
        · exact absurd huA' huA
        · exact hA
      have hq := ih.1 hwA
      simp [huA, huB]
      omega

private lemma list_countP_mem_finset_eq_card {V : Type*} [DecidableEq V]
    {L : List V} (hnd : L.Nodup) (hmem : ∀ x : V, x ∈ L) (S : Finset V) :
    L.countP (· ∈ S) = S.card := by
  rw [List.countP_eq_length_filter]
  have hndf : (L.filter (· ∈ S)).Nodup := hnd.filter _
  have hts : (L.filter (· ∈ S)).toFinset = S := by
    ext x
    simp [hmem x]
  rw [← List.toFinset_card_of_nodup hndf, hts]

/-- Bipartite imbalance obstruction: if `A` and `B` partition the vertices of a finite graph `G`
such that every edge joins `A` to `B` and `B.card + 1 < A.card`, then `G` has no Hamiltonian
path. -/
theorem not_hasHamiltonianPath_of_bipartition {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {A B : Finset V} (hdisj : Disjoint A B) (huniv : A ∪ B = Finset.univ)
    (hadj : ∀ ⦃u v : V⦄, G.Adj u v → (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A))
    (hcard : B.card + 1 < A.card) : ¬ G.HasHamiltonianPath := by
  rintro ⟨u, v, p, hp⟩
  have hle := walk_countP_bipartite_le hdisj hadj p
  have hA : p.support.countP (· ∈ A) = A.card :=
    list_countP_mem_finset_eq_card hp.isPath.support_nodup hp.mem_support A
  have hB : p.support.countP (· ∈ B) = B.card :=
    list_countP_mem_finset_eq_card hp.isPath.support_nodup hp.mem_support B
  have hu : u ∈ A ∨ u ∈ B := Finset.mem_union.mp (huniv ▸ Finset.mem_univ u)
  rcases hu with huA | huB
  · have := hle.1 huA; omega
  · have := hle.2 huB; omega

/-- Under the bipartite imbalance hypothesis `B.card + 1 < A.card`, `G` is not Hamiltonian. -/
theorem not_isHamiltonian_of_bipartition {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {A B : Finset V} (hdisj : Disjoint A B) (huniv : A ∪ B = Finset.univ)
    (hadj : ∀ ⦃u v : V⦄, G.Adj u v → (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A))
    (hcard : B.card + 1 < A.card) : ¬ G.IsHamiltonian :=
  fun hH ↦ not_hasHamiltonianPath_of_bipartition hdisj huniv hadj hcard hH.hasHamiltonianPath

end BipartiteObstruction

section HamiltonianTrichotomy

/-- Boolean predicate testing whether an unordered pair in `Sym2 (Fin N)` has endpoints of the
same parity modulo `2`. -/
def sameParitySym2 {N : ℕ} : Sym2 (Fin N) → Bool :=
  Sym2.lift ⟨fun a b ↦ decide (a.val % 2 = b.val % 2), fun _ _ ↦ by simp [eq_comm]⟩

/-- Evaluation of `sameParitySym2` on `s(a, b)`. -/
@[simp]
lemma sameParitySym2_mk {N : ℕ} (a b : Fin N) :
    sameParitySym2 s(a, b) = decide (a.val % 2 = b.val % 2) :=
  rfl

/-- Even-parity-difference vertices of `braceletGraph (2 * k + 1)`: pairs `{j, l}` with
`j.val % 2 = l.val % 2`. -/
def braceletEvenPart (k : ℕ) : Finset (BraceletVertex (2 * k + 1)) :=
  Finset.univ.filter fun p ↦ sameParitySym2 p.1 = true

/-- Odd-parity-difference vertices of `braceletGraph (2 * k + 1)`: pairs `{j, l}` with
`j.val % 2 ≠ l.val % 2`. -/
def braceletOddPart (k : ℕ) : Finset (BraceletVertex (2 * k + 1)) :=
  Finset.univ.filter fun p ↦ sameParitySym2 p.1 = false

/-- Membership characterization for `braceletEvenPart k`. -/
lemma mem_braceletEvenPart_iff {k : ℕ} {p : BraceletVertex (2 * k + 1)} :
    p ∈ braceletEvenPart k ↔ ∃ j l, p.1 = s(j, l) ∧ j.val % 2 = l.val % 2 := by
  simp only [braceletEvenPart, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hp
    obtain ⟨j, s, hjs⟩ := p.2
    rw [hjs, sameParitySym2_mk, decide_eq_true_eq] at hp
    exact ⟨j, j + ⟨3 * s.val + 2, by have := s.isLt; omega⟩, hjs, hp⟩
  · rintro ⟨j, l, hj, hmod⟩
    rw [hj, sameParitySym2_mk, decide_eq_true_eq]
    exact hmod

/-- Membership characterization for `braceletOddPart k`. -/
lemma mem_braceletOddPart_iff {k : ℕ} {p : BraceletVertex (2 * k + 1)} :
    p ∈ braceletOddPart k ↔ ∃ j l, p.1 = s(j, l) ∧ j.val % 2 ≠ l.val % 2 := by
  simp only [braceletOddPart, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hp
    obtain ⟨j, s, hjs⟩ := p.2
    rw [hjs, sameParitySym2_mk, decide_eq_false_iff_not] at hp
    exact ⟨j, j + ⟨3 * s.val + 2, by have := s.isLt; omega⟩, hjs, hp⟩
  · rintro ⟨j, l, hj, hmod⟩
    rw [hj, sameParitySym2_mk, decide_eq_false_iff_not]
    exact hmod

private lemma braceletEvenPart_disjoint_oddPart (k : ℕ) :
    Disjoint (braceletEvenPart k) (braceletOddPart k) :=
  Finset.disjoint_left.mpr fun p hpE hpO ↦ by
    simp only [braceletEvenPart, braceletOddPart, Finset.mem_filter, Finset.mem_univ,
      true_and] at hpE hpO
    rw [hpE] at hpO
    exact Bool.noConfusion hpO

private lemma braceletEvenPart_union_oddPart (k : ℕ) :
    braceletEvenPart k ∪ braceletOddPart k = Finset.univ := by
  ext p
  simp only [Finset.mem_union, braceletEvenPart, braceletOddPart, Finset.mem_filter,
    Finset.mem_univ, true_and]
  cases sameParitySym2 p.1 <;> simp

private lemma braceletGraph_even_odd_adj {k : ℕ} {p q : BraceletVertex (2 * k + 1)}
    (hadj : (braceletGraph (2 * k + 1)).Adj p q) :
    (p ∈ braceletEvenPart k ∧ q ∈ braceletOddPart k) ∨
      (p ∈ braceletOddPart k ∧ q ∈ braceletEvenPart k) := by
  obtain ⟨a, b, c, hp, hq, hstep⟩ := braceletGraph_adj.mp hadj
  have h3v : (3 : Fin (3 * (2 * k + 1) + 1)).val = 3 :=
    Nat.mod_eq_of_lt (by omega : 3 < 3 * (2 * k + 1) + 1)
  have hdvd : 2 ∣ 3 * (2 * k + 1) + 1 := ⟨3 * k + 2, by omega⟩
  have hflip : ∀ x : Fin (3 * (2 * k + 1) + 1), (x + 3).val % 2 ≠ x.val % 2 := fun x ↦ by
    rw [Fin.val_add, h3v, Nat.mod_mod_of_dvd _ hdvd]
    omega
  have hbc : b.val % 2 ≠ c.val % 2 := by
    rcases hstep with rfl | rfl
    · exact (hflip b).symm
    · exact hflip c
  by_cases hab : a.val % 2 = b.val % 2
  · left
    refine ⟨mem_braceletEvenPart_iff.mpr ⟨a, b, hp, hab⟩,
      mem_braceletOddPart_iff.mpr ⟨a, c, hq, ?_⟩⟩
    omega
  · right
    refine ⟨mem_braceletOddPart_iff.mpr ⟨a, b, hp, hab⟩,
      mem_braceletEvenPart_iff.mpr ⟨a, c, hq, ?_⟩⟩
    omega

private lemma card_braceletEvenPart (k : ℕ) :
    (braceletEvenPart k).card = (k + 1) * (3 * k + 2) := by
  let N := 3 * (2 * k + 1) + 1
  have hdvd : 2 ∣ N := ⟨3 * k + 2, by dsimp [N]; omega⟩
  let step : Fin (k + 1) → Fin N := fun t ↦ ⟨3 * (2 * t.val) + 2, by have := t.isLt; omega⟩
  have hstep_ne0 : ∀ t : Fin (k + 1), step t ≠ 0 := fun t h ↦ by
    have hv := congrArg Fin.val h; dsimp [step] at hv; omega
  have hstep_inj : Function.Injective step := fun t₁ t₂ h ↦ Fin.ext <| by
    have hv := congrArg Fin.val h; dsimp [step] at hv; omega
  have hp_mem : ∀ (j : Fin N) (t : Fin (k + 1)),
      (⟨s(j, j + step t), j, ⟨2 * t.val, by have := t.isLt; omega⟩, rfl⟩ :
        BraceletVertex (2 * k + 1)) ∈ braceletEvenPart k := fun j t ↦ by
    rw [mem_braceletEvenPart_iff]
    refine ⟨j, j + step t, rfl, ?_⟩
    rw [Fin.val_add, Nat.mod_mod_of_dvd _ hdvd]
    dsimp [step]; omega
  let f : Fin N × Fin (k + 1) →
      {p : BraceletVertex (2 * k + 1) // p ∈ braceletEvenPart k} × Bool :=
    fun x ↦ (⟨⟨s(x.1, x.1 + step x.2), x.1, ⟨2 * x.2.val, by have := x.2.isLt; omega⟩, rfl⟩,
      hp_mem x.1 x.2⟩, decide (x.1 < x.1 + step x.2))
  have hbij : Function.Bijective f := by
    constructor
    · intro x₁ x₂ heq
      have hp := congrArg (fun z ↦ z.1.1.1) heq
      have hb := congrArg Prod.snd heq
      simp only [f] at hp hb
      have hne₁ : x₁.1 ≠ x₁.1 + step x₁.2 := fun h ↦ hstep_ne0 x₁.2 (left_eq_add.mp h)
      rcases Sym2.eq_iff.mp hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Prod.ext h1 (hstep_inj (add_left_cancel (a := x₁.1) (h1 ▸ h2)))
      · exfalso
        rw [← h1, ← h2] at hb
        rcases lt_or_gt_of_ne hne₁ with h | h <;> simp [h, lt_asymm] at hb
    · rintro ⟨⟨p, hpE⟩, b⟩
      obtain ⟨j, s, hjs⟩ := p.2
      have hs_lt := s.isLt
      let l : Fin N := j + ⟨3 * s.val + 2, by omega⟩
      have heven : j.val % 2 = l.val % 2 := by
        obtain ⟨j', l', hp', hmod⟩ := mem_braceletEvenPart_iff.mp hpE
        rcases Sym2.eq_iff.mp (hjs.symm.trans hp') with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hmod
        · exact hmod.symm
      have hs_even : s.val % 2 = 0 := by
        have hl : l.val % 2 = (j.val + 3 * s.val + 2) % 2 := by
          dsimp [l]; rw [Fin.val_add, Nat.mod_mod_of_dvd _ hdvd]; ring_nf
        omega
      let t : Fin (k + 1) := ⟨s.val / 2, by omega⟩
      have ht_eq : step t = ⟨3 * s.val + 2, by omega⟩ := Fin.ext (by dsimp [step, t]; omega)
      have hl_eq : l = j + step t := by dsimp [l]; rw [ht_eq]
      have hjl_ne : j ≠ j + step t := fun h ↦ hstep_ne0 t (left_eq_add.mp h)
      by_cases hbl : b = decide (j < j + step t)
      · exact ⟨(j, t), Prod.ext (Subtype.ext (Subtype.ext (by
          dsimp [f]; rw [← hl_eq]; exact hjs.symm))) hbl.symm⟩
      · let t' : Fin (k + 1) := ⟨k - t.val, by have := t.isLt; omega⟩
        have hstep_add : step t + step t' = 0 := Fin.ext <| by
          have htlt := t.isLt
          change ((3 * (2 * t.val) + 2) + (3 * (2 * (k - t.val)) + 2)) % N = 0
          rw [show (3 * (2 * t.val) + 2) + (3 * (2 * (k - t.val)) + 2) = N by
            dsimp [N]; omega, Nat.mod_self]
        have hback : (j + step t) + step t' = j := by rw [add_assoc, hstep_add, add_zero]
        have hb' : decide (j + step t < (j + step t) + step t') = b := by
          rw [hback]
          rcases lt_or_gt_of_ne hjl_ne with h1 | h2 <;> cases b <;> simp_all [lt_asymm]
        exact ⟨(j + step t, t'), Prod.ext (Subtype.ext (Subtype.ext <| by
          dsimp [f]; rw [hback, ← hl_eq, hjs, Sym2.eq_swap])) hb'⟩
  have hcard := Fintype.card_of_bijective hbij
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe, Fintype.card_bool] at hcard
  have hmul : 2 * ((k + 1) * (3 * k + 2)) = N * (k + 1) := by dsimp [N]; ring
  omega

private lemma card_braceletOddPart (k : ℕ) :
    (braceletOddPart k).card = k * (3 * k + 2) := by
  have hsum : (braceletEvenPart k).card + (braceletOddPart k).card =
      Fintype.card (BraceletVertex (2 * k + 1)) := by
    rw [← Finset.card_union_of_disjoint (braceletEvenPart_disjoint_oddPart k),
      braceletEvenPart_union_oddPart, Finset.card_univ]
  have htot : Fintype.card (BraceletVertex (2 * k + 1)) = (2 * k + 1) * (3 * k + 2) := by
    rw [card_braceletVertex (2 * k + 1) (by omega)]
    have hmul : (2 * k + 1) * (3 * (2 * k + 1) + 1) = 2 * ((2 * k + 1) * (3 * k + 2)) := by ring
    omega
  rw [card_braceletEvenPart, htot] at hsum
  have hsplit : (2 * k + 1) * (3 * k + 2) = (k + 1) * (3 * k + 2) + k * (3 * k + 2) := by ring
  omega

/-- For `n ≥ 3` with `n % 3 = 0` and `n ≠ 3`, `iGraph (cycleGraph n)` is disconnected. -/
theorem iGraph_cycleGraph_not_connected_of_mod_three_zero {n : ℕ} (hn : 3 ≤ n)
    (hmod : n % 3 = 0) (hne : n ≠ 3) : ¬ (iGraph (cycleGraph n)).Connected := by
  obtain ⟨e⟩ := (iGraph_cycleGraph_nonOne_classification hn).2.1 hmod (by omega)
  intro hconn
  obtain ⟨w⟩ := (e.connected_iff.mp hconn).preconnected 0 1
  cases w with
  | cons hadj _ => exact hadj

/-- For `n ≥ 3` with `n % 3 = 2` or `n = 3`, `iGraph (cycleGraph n)` is Hamiltonian. -/
theorem iGraph_cycleGraph_isHamiltonian_of_mod_three_two_or_three {n : ℕ} (hn : 3 ≤ n)
    (h : n % 3 = 2 ∨ n = 3) : (iGraph (cycleGraph n)).IsHamiltonian := by
  rcases h with hmod | rfl
  · obtain ⟨e⟩ := (iGraph_cycleGraph_nonOne_classification hn).2.2 hmod
    exact e.isHamiltonian_iff.mpr (isHamiltonian_cycleGraph hn)
  · obtain ⟨e⟩ := iGraph_cycleGraph_three
    exact e.isHamiltonian_iff.mpr (isHamiltonian_top (by decide : 3 ≤ Fintype.card (Fin 3)))

/-- For `n ≥ 3` with `n % 6 = 4`, `iGraph (cycleGraph n)` is neither Hamiltonian nor Hamilton
traceable. -/
theorem iGraph_cycleGraph_not_hamiltonian_not_traceable_of_mod_six_four {n : ℕ} (hn : 3 ≤ n)
    (hmod : n % 6 = 4) :
    ¬ (iGraph (cycleGraph n)).IsHamiltonian ∧ ¬ (iGraph (cycleGraph n)).HasHamiltonianPath := by
  suffices hpath : ¬ (iGraph (cycleGraph n)).HasHamiltonianPath from
    ⟨fun hH ↦ hpath hH.hasHamiltonianPath, hpath⟩
  by_cases hn4 : n = 4
  · subst hn4
    obtain ⟨ebot⟩ := braceletGraph_one_iso_bot
    let e : iGraph (cycleGraph 4) ≃g (⊥ : SimpleGraph (Fin 2)) :=
      (cycleModOneIGraphIsoBracelet (k := 1) le_rfl).trans ebot
    rw [e.hasHamiltonianPath_iff]
    exact not_hasHamiltonianPath_bot
  · obtain ⟨k, hk, rfl⟩ : ∃ k : ℕ, 1 ≤ k ∧ n = 3 * (2 * k + 1) + 1 :=
      ⟨(n - 4) / 6, by omega, by omega⟩
    rw [(cycleModOneIGraphIsoBracelet (k := 2 * k + 1) (by omega)).hasHamiltonianPath_iff]
    refine not_hasHamiltonianPath_of_bipartition (braceletEvenPart_disjoint_oddPart k)
      (braceletEvenPart_union_oddPart k) (fun _ _ h ↦ braceletGraph_even_odd_adj h) ?_
    rw [card_braceletEvenPart, card_braceletOddPart]
    nlinarith

/-- Hamiltonicity and traceability classification for `iGraph (cycleGraph n)` (`3 ≤ n`) in the
cases `n ≡ 0 (mod 3)` (`n ≠ 3`), `n ≡ 2 (mod 3)` or `n = 3`, and `n ≡ 4 (mod 6)`. -/
theorem iGraph_cycleGraph_hamiltonian_classification {n : ℕ} (hn : 3 ≤ n) :
    (n % 3 = 0 → n ≠ 3 → ¬ (iGraph (cycleGraph n)).Connected ∧
      ¬ (iGraph (cycleGraph n)).IsHamiltonian ∧ ¬ (iGraph (cycleGraph n)).HasHamiltonianPath) ∧
    ((n % 3 = 2 ∨ n = 3) → (iGraph (cycleGraph n)).IsHamiltonian) ∧
    (n % 6 = 4 → ¬ (iGraph (cycleGraph n)).IsHamiltonian ∧
      ¬ (iGraph (cycleGraph n)).HasHamiltonianPath) := by
  refine ⟨fun hmod hne ↦ ?_,
    fun h ↦ iGraph_cycleGraph_isHamiltonian_of_mod_three_two_or_three hn h,
    fun hmod ↦ iGraph_cycleGraph_not_hamiltonian_not_traceable_of_mod_six_four hn hmod⟩
  have hnc := iGraph_cycleGraph_not_connected_of_mod_three_zero hn hmod hne
  exact ⟨hnc, fun hH ↦ hnc hH.connected, fun ⟨_, _, _, hp⟩ ↦ hnc hp.connected⟩

end HamiltonianTrichotomy

/-! ### 3. Small $n \equiv 1 \pmod 6$ Hamiltonian Witnesses ($C_7$ and $C_{13}$) -/

section SmallModSixOneWitnesses

private lemma isHamiltonian_of_fin_equiv {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {N : ℕ} [NeZero N] (hN : Fintype.card V = N) (h3 : 3 ≤ N)
    (e : Fin N ≃ V) (hadj : ∀ i : Fin N, G.Adj (e i) (e (i + 1))) :
    G.IsHamiltonian := by
  subst hN
  rw [isHamiltonian_iff_cycleGraph_isContained h3]
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' h3
  have hm' : Fintype.card V = (m + 1) + 2 := by omega
  let e' : Fin ((m + 1) + 2) ≃ V := (finCongr hm').symm.trans e
  have hadj' : ∀ i : Fin ((m + 1) + 2), G.Adj (e' i) (e' (i + 1)) := fun i ↦ by
    have h1 : (finCongr hm').symm (i + 1) = (finCongr hm').symm i + 1 := Fin.ext <| by
      simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < (m + 1) + 2), hm']
    change G.Adj (e ((finCongr hm').symm i)) (e ((finCongr hm').symm (i + 1)))
    rw [h1]
    exact hadj ((finCongr hm').symm i)
  let f : cycleGraph ((m + 1) + 2) →g G :=
    ⟨e', fun {u v} huv ↦ by
      rw [cycleGraph_adj] at huv
      rcases huv with huv | hvu
      · rw [sub_eq_iff_eq_add'.mp huv]; exact (hadj' v).symm
      · rw [sub_eq_iff_eq_add'.mp hvu]; exact hadj' u⟩
  have hcont : cycleGraph ((m + 1) + 2) ⊑ G := ⟨⟨f, e'.injective⟩⟩
  exact hm' ▸ hcont

private def rawBraceletAdj {N : ℕ} [NeZero N] (p q : Fin N × Fin N) : Bool :=
  (p.1 == q.1 && (q.2 == p.2 + 3 || p.2 == q.2 + 3)) ||
  (p.1 == q.2 && (q.1 == p.2 + 3 || p.2 == q.1 + 3)) ||
  (p.2 == q.1 && (q.2 == p.1 + 3 || p.1 == q.2 + 3)) ||
  (p.2 == q.2 && (q.1 == p.1 + 3 || p.1 == q.1 + 3))

private lemma braceletGraph_adj_of_raw {k : ℕ} {p q : BraceletVertex k}
    {a₁ b₁ a₂ b₂ : Fin (3 * k + 1)} (hp : p.1 = s(a₁, b₁)) (hq : q.1 = s(a₂, b₂))
    (hr : rawBraceletAdj (a₁, b₁) (a₂, b₂) = true) : (braceletGraph k).Adj p q := by
  simp only [rawBraceletAdj, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hr
  rcases hr with (((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩)
  · exact ⟨a₁, b₁, b₂, hp, h1 ▸ hq, h2⟩
  · exact ⟨a₁, b₁, a₂, hp, h1 ▸ hq.trans Sym2.eq_swap, h2⟩
  · exact ⟨b₁, a₁, b₂, hp.trans Sym2.eq_swap, h1 ▸ hq, h2⟩
  · exact ⟨b₁, a₁, a₂, hp.trans Sym2.eq_swap, h1 ▸ hq.trans Sym2.eq_swap, h2⟩

private def canonPair {N : ℕ} (p : Fin N × Fin N) : Fin N × Fin N :=
  if p.1 ≤ p.2 then p else (p.2, p.1)

private lemma sym2_eq_of_canonPair_eq {N : ℕ} {a₁ b₁ a₂ b₂ : Fin N}
    (h : s(a₁, b₁) = s(a₂, b₂)) : canonPair (a₁, b₁) = canonPair (a₂, b₂) := by
  dsimp only [canonPair]
  rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · split_ifs with h1 h2 h2
    · exact Prod.ext (le_antisymm h1 h2) (le_antisymm h2 h1)
    · rfl
    · rfl
    · exfalso; exact h1 (le_of_not_ge h2)

private lemma injective_of_canonPair_nodup {k N : ℕ}
    (pair : Fin N → Fin (3 * k + 1) × Fin (3 * k + 1))
    (f : Fin N → BraceletVertex k)
    (hf : ∀ i : Fin N, (f i).1 = s((pair i).1, (pair i).2))
    (hnodup : ((List.finRange N).map fun i ↦ canonPair (pair i)).Nodup) :
    Function.Injective f := by
  intro i j hij
  have hcanon := sym2_eq_of_canonPair_eq
    ((hf i).symm.trans ((congrArg Subtype.val hij).trans (hf j)))
  have hget : ((List.finRange N).map fun t ↦ canonPair (pair t))[i.val]'(by simp) =
      ((List.finRange N).map fun t ↦ canonPair (pair t))[j.val]'(by simp) := by
    simp only [List.getElem_map, List.getElem_finRange]
    exact hcanon
  exact Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp hget)

private def c7Data (i : Fin 7) : Fin 7 × Fin 2 :=
  [(0, 0), (0, 1), (3, 0), (3, 1), (6, 0), (6, 1), (2, 0)].getD i.val (0, 0)

private def c7Pair (i : Fin 7) : Fin 7 × Fin 7 :=
  let d := c7Data i
  (d.1, d.1 + ⟨3 * d.2.val + 2, by have := d.2.isLt; omega⟩)

private def c7Vert (i : Fin 7) : BraceletVertex 2 :=
  ⟨s((c7Pair i).1, (c7Pair i).2), (c7Data i).1, (c7Data i).2, rfl⟩

/-- The bracelet graph $\mathfrak{B}_2$ is Hamiltonian. -/
theorem braceletGraph_two_isHamiltonian : (braceletGraph 2).IsHamiltonian := by
  have hinj : Function.Injective c7Vert :=
    injective_of_canonPair_nodup c7Pair c7Vert (fun _ ↦ rfl) (by decide)
  have hcard : Fintype.card (BraceletVertex 2) = 7 := by rw [card_braceletVertex 2 (by omega)]
  have hbij : Function.Bijective c7Vert :=
    (Fintype.bijective_iff_injective_and_card c7Vert).mpr ⟨hinj, by rw [Fintype.card_fin, hcard]⟩
  have hadj : ∀ i : Fin 7, (braceletGraph 2).Adj (c7Vert i) (c7Vert (i + 1)) := fun i ↦
    braceletGraph_adj_of_raw rfl rfl (by revert i; decide)
  exact isHamiltonian_of_fin_equiv hcard (by omega) (Equiv.ofBijective c7Vert hbij) hadj

/-- The $i$-graph $\mathscr{I}(C_7)$ is Hamiltonian. -/
theorem iGraph_cycleGraph_seven_isHamiltonian : (iGraph (cycleGraph 7)).IsHamiltonian :=
  (cycleModOneIGraphIsoBracelet (k := 2) (by omega)).isHamiltonian_iff.mpr
    braceletGraph_two_isHamiltonian

private def c13Data (i : Fin 26) : Fin 13 × Fin 4 :=
  [(2, 2), (0, 0), (0, 1), (3, 0), (3, 1), (6, 0), (6, 1), (9, 0), (9, 1), (12, 0),
   (4, 2), (2, 0), (2, 1), (5, 0), (5, 1), (8, 0), (0, 2), (0, 3), (3, 2), (1, 0),
   (1, 1), (4, 0), (4, 1), (7, 0), (7, 1), (10, 0)].getD i.val (0, 0)

private def c13Pair (i : Fin 26) : Fin 13 × Fin 13 :=
  let d := c13Data i
  (d.1, d.1 + ⟨3 * d.2.val + 2, by have := d.2.isLt; omega⟩)

private def c13Vert (i : Fin 26) : BraceletVertex 4 :=
  ⟨s((c13Pair i).1, (c13Pair i).2), (c13Data i).1, (c13Data i).2, rfl⟩

/-- The bracelet graph $\mathfrak{B}_4$ is Hamiltonian. -/
theorem braceletGraph_four_isHamiltonian : (braceletGraph 4).IsHamiltonian := by
  have hinj : Function.Injective c13Vert :=
    injective_of_canonPair_nodup c13Pair c13Vert (fun _ ↦ rfl) (by decide)
  have hcard : Fintype.card (BraceletVertex 4) = 26 := by
    rw [card_braceletVertex 4 (by omega)]
  have hbij : Function.Bijective c13Vert :=
    (Fintype.bijective_iff_injective_and_card c13Vert).mpr ⟨hinj, by rw [Fintype.card_fin, hcard]⟩
  have hadj : ∀ i : Fin 26, (braceletGraph 4).Adj (c13Vert i) (c13Vert (i + 1)) := fun i ↦
    braceletGraph_adj_of_raw rfl rfl (by revert i; decide)
  exact isHamiltonian_of_fin_equiv hcard (by omega) (Equiv.ofBijective c13Vert hbij) hadj

/-- The $i$-graph $\mathscr{I}(C_{13})$ is Hamiltonian. -/
theorem iGraph_cycleGraph_thirteen_isHamiltonian : (iGraph (cycleGraph 13)).IsHamiltonian :=
  (cycleModOneIGraphIsoBracelet (k := 4) (by omega)).isHamiltonian_iff.mpr
    braceletGraph_four_isHamiltonian

end SmallModSixOneWitnesses

/-! ### 4. Non-Hamiltonicity for $n \equiv 1 \pmod 6$ with $n \ge 19$ -/

section NonHamiltonianModSixOne

/-- Type 1 vertices `{j, j + 2}` of `braceletGraph (2 * k)`. -/
def type1Vertices (k : ℕ) : Finset (BraceletVertex (2 * k)) :=
  Finset.univ.filter fun p ↦ ∃ j : Fin (3 * (2 * k) + 1), p.1 = s(j, j + 2)

/-- Type 2a vertices `{j, j + 5}` of `braceletGraph (2 * k)`. -/
def type2aVertices (k : ℕ) : Finset (BraceletVertex (2 * k)) :=
  Finset.univ.filter fun p ↦ ∃ j : Fin (3 * (2 * k) + 1), p.1 = s(j, j + 5)

/-- Membership characterization for `type1Vertices k`. -/
@[simp]
lemma mem_type1Vertices {k : ℕ} {p : BraceletVertex (2 * k)} :
    p ∈ type1Vertices k ↔ ∃ j : Fin (3 * (2 * k) + 1), p.1 = s(j, j + 2) := by
  simp [type1Vertices]

/-- Membership characterization for `type2aVertices k`. -/
@[simp]
lemma mem_type2aVertices {k : ℕ} {p : BraceletVertex (2 * k)} :
    p ∈ type2aVertices k ↔ ∃ j : Fin (3 * (2 * k) + 1), p.1 = s(j, j + 5) := by
  simp [type2aVertices]

private lemma finOfNat_ne_zero {N m : ℕ} [NeZero N] (hm0 : 0 < m) (hm : m < N) :
    Fin.ofNat N m ≠ 0 := fun h ↦ by
  have hv := congrArg Fin.val h
  simp only [Fin.val_ofNat, Fin.val_zero] at hv; rw [Nat.mod_eq_of_lt hm] at hv; omega

private lemma finOfNat_add {N a b : ℕ} [NeZero N] :
    Fin.ofNat N (a + b) = Fin.ofNat N a + Fin.ofNat N b :=
  Fin.ext <| by simp [Fin.val_add, Nat.add_mod]

private lemma isBraceletPair_add_two {k : ℕ} (hk : 1 ≤ k) (j : Fin (3 * (2 * k) + 1)) :
    isBraceletPair (2 * k) s(j, j + 2) :=
  ⟨j, ⟨0, by omega⟩, by
    congr 1; refine congrArg (j + ·) (Fin.ext ?_)
    change 2 % (3 * (2 * k) + 1) = 3 * 0 + 2; exact Nat.mod_eq_of_lt (by omega)⟩

private lemma isBraceletPair_add_five {k : ℕ} (hk : 1 ≤ k) (j : Fin (3 * (2 * k) + 1)) :
    isBraceletPair (2 * k) s(j, j + 5) :=
  ⟨j, ⟨1, by omega⟩, by
    congr 1; refine congrArg (j + ·) (Fin.ext ?_)
    change 5 % (3 * (2 * k) + 1) = 3 * 1 + 2; exact Nat.mod_eq_of_lt (by omega)⟩

/-- For `1 ≤ k`, there are exactly `6 * k + 1` Type 1 vertices in `braceletGraph (2 * k)`. -/
theorem card_type1Vertices {k : ℕ} (hk : 1 ≤ k) : (type1Vertices k).card = 6 * k + 1 := by
  let f : Fin (3 * (2 * k) + 1) → BraceletVertex (2 * k) :=
    fun j ↦ ⟨s(j, j + 2), isBraceletPair_add_two hk j⟩
  have hinj : Function.Injective f := fun j₁ j₂ h ↦ by
    rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact h1
    · exfalso
      have h4 : Fin.ofNat (3 * (2 * k) + 1) 4 = 0 := by
        calc Fin.ofNat (3 * (2 * k) + 1) 4 = (2 : Fin _) + 2 := finOfNat_add (a := 2) (b := 2)
          _ = (j₂ + 2 + 2) - j₂ := by abel
          _ = 0 := by rw [← h1, h2, sub_self]
      exact finOfNat_ne_zero (by omega) (by omega : 4 < 3 * (2 * k) + 1) h4
  have himg : Finset.univ.image f = type1Vertices k := by
    ext p
    simp only [Finset.mem_image, Finset.mem_univ, true_and, mem_type1Vertices, Subtype.ext_iff]
    exact ⟨fun ⟨j, hj⟩ ↦ ⟨j, hj.symm⟩, fun ⟨j, hj⟩ ↦ ⟨j, hj.symm⟩⟩
  rw [← himg, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]; omega

/-- For `2 ≤ k`, there are exactly `6 * k + 1` Type 2a vertices in `braceletGraph (2 * k)`. -/
theorem card_type2aVertices {k : ℕ} (hk : 2 ≤ k) : (type2aVertices k).card = 6 * k + 1 := by
  let f : Fin (3 * (2 * k) + 1) → BraceletVertex (2 * k) :=
    fun j ↦ ⟨s(j, j + 5), isBraceletPair_add_five (by omega) j⟩
  have hinj : Function.Injective f := fun j₁ j₂ h ↦ by
    rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact h1
    · exfalso
      have h10 : Fin.ofNat (3 * (2 * k) + 1) 10 = 0 := by
        calc Fin.ofNat (3 * (2 * k) + 1) 10 = (5 : Fin _) + 5 := finOfNat_add (a := 5) (b := 5)
          _ = (j₂ + 5 + 5) - j₂ := by abel
          _ = 0 := by rw [← h1, h2, sub_self]
      exact finOfNat_ne_zero (by omega) (by omega : 10 < 3 * (2 * k) + 1) h10
  have himg : Finset.univ.image f = type2aVertices k := by
    ext p
    simp only [Finset.mem_image, Finset.mem_univ, true_and, mem_type2aVertices, Subtype.ext_iff]
    exact ⟨fun ⟨j, hj⟩ ↦ ⟨j, hj.symm⟩, fun ⟨j, hj⟩ ↦ ⟨j, hj.symm⟩⟩
  rw [← himg, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]; omega

/-- For `2 ≤ k`, `type1Vertices k` and `type2aVertices k` are disjoint. -/
theorem type1_disjoint_type2a {k : ℕ} (hk : 2 ≤ k) :
    Disjoint (type1Vertices k) (type2aVertices k) := by
  rw [Finset.disjoint_left]; intro p h1 h2
  obtain ⟨j₁, hj₁⟩ := mem_type1Vertices.mp h1
  obtain ⟨j₂, hj₂⟩ := mem_type2aVertices.mp h2
  rcases Sym2.eq_iff.mp (hj₁.symm.trans hj₂) with ⟨rfl, h⟩ | ⟨rfl, h⟩
  · have h3 : Fin.ofNat (3 * (2 * k) + 1) 3 = 0 := by
      have h5 : (5 : Fin (3 * (2 * k) + 1)) = Fin.ofNat (3 * (2 * k) + 1) 3 + 2 :=
        finOfNat_add (a := 3) (b := 2)
      calc Fin.ofNat (3 * (2 * k) + 1) 3 =
            (j₁ + (Fin.ofNat (3 * (2 * k) + 1) 3 + 2)) - (j₁ + 2) := by abel
        _ = (j₁ + 5) - (j₁ + 2) := by rw [← h5]
        _ = 0 := by rw [← h, sub_self]
    exact finOfNat_ne_zero (by omega) (by omega : 3 < 3 * (2 * k) + 1) h3
  · have h7 : Fin.ofNat (3 * (2 * k) + 1) 7 = 0 := by
      calc Fin.ofNat (3 * (2 * k) + 1) 7 = (5 : Fin _) + 2 := finOfNat_add (a := 5) (b := 2)
        _ = (j₂ + 5 + 2) - j₂ := by abel
        _ = 0 := by rw [h, sub_self]
    exact finOfNat_ne_zero (by omega) (by omega : 7 < 3 * (2 * k) + 1) h7

/-- For `1 ≤ k`, every neighbor of a Type 1 vertex in `braceletGraph (2 * k)` is a Type 2a
vertex. -/
theorem type1_adj_subset_type2a {k : ℕ} (hk : 1 ≤ k) :
    ∀ u ∈ type1Vertices k, ∀ v : BraceletVertex (2 * k),
      (braceletGraph (2 * k)).Adj u v → v ∈ type2aVertices k := by
  intro u hu v huv
  obtain ⟨j, hj⟩ := mem_type1Vertices.mp hu
  obtain ⟨_, _, hadj⟩ := braceletGraph_adj_type1 (by omega : 2 ≤ 2 * k) hj
  rw [mem_type2aVertices]
  rcases (hadj v).mp huv with hv | hv
  · exact ⟨j, hv⟩
  · refine ⟨j - 3, hv.trans ?_⟩
    rw [show (5 : Fin (3 * (2 * k) + 1)) = 3 + 2 from finOfNat_add (a := 3) (b := 2)]
    congr 1; abel

private lemma not_mem_type1_of_step_range {k t : ℕ} (hk : 3 ≤ k) (ht1 : 1 ≤ t)
    (ht2 : t ≤ 2 * k - 2) {p : BraceletVertex (2 * k)} {j : Fin (3 * (2 * k) + 1)}
    (hp : p.1 = s(j, j + Fin.ofNat (3 * (2 * k) + 1) (3 * t + 2))) :
    p ∉ type1Vertices k := by
  intro h1
  obtain ⟨m, hm⟩ := mem_type1Vertices.mp h1
  have hlt : 3 * t + 4 < 3 * (2 * k) + 1 := by omega
  rcases Sym2.eq_iff.mp (hp.symm.trans hm) with ⟨rfl, h⟩ | ⟨rfl, h⟩
  · have hsub : Fin.ofNat (3 * (2 * k) + 1) (3 * t) = 0 := by
      have hcast : Fin.ofNat (3 * (2 * k) + 1) (3 * t + 2) =
          Fin.ofNat (3 * (2 * k) + 1) (3 * t) + 2 := finOfNat_add (a := 3 * t) (b := 2)
      rw [hcast] at h
      calc Fin.ofNat (3 * (2 * k) + 1) (3 * t) =
            (j + (Fin.ofNat (3 * (2 * k) + 1) (3 * t) + 2)) - (j + 2) := by abel
        _ = 0 := by rw [h, sub_self]
    exact finOfNat_ne_zero (by omega) (by omega : 3 * t < 3 * (2 * k) + 1) hsub
  · have hadd : Fin.ofNat (3 * (2 * k) + 1) (3 * t + 4) = 0 := by
      calc Fin.ofNat (3 * (2 * k) + 1) (3 * t + 4) =
            Fin.ofNat (3 * (2 * k) + 1) (2 + (3 * t + 2)) := by
              rw [show 3 * t + 4 = 2 + (3 * t + 2) by omega]
        _ = (2 : Fin _) + Fin.ofNat (3 * (2 * k) + 1) (3 * t + 2) :=
            finOfNat_add (a := 2) (b := 3 * t + 2)
        _ = (m + 2 + Fin.ofNat (3 * (2 * k) + 1) (3 * t + 2)) - m := by abel
        _ = 0 := by rw [h, sub_self]
    exact finOfNat_ne_zero (by omega) hlt hadd

private lemma not_mem_type2a_of_step_range {k t : ℕ} (hk : 3 ≤ k) (ht1 : 2 ≤ t)
    (ht2 : t ≤ 2 * k - 3) {p : BraceletVertex (2 * k)} {j : Fin (3 * (2 * k) + 1)}
    (hp : p.1 = s(j, j + Fin.ofNat (3 * (2 * k) + 1) (3 * t + 2))) :
    p ∉ type2aVertices k := by
  intro h2
  obtain ⟨m, hm⟩ := mem_type2aVertices.mp h2
  have hlt : 3 * t + 7 < 3 * (2 * k) + 1 := by omega
  rcases Sym2.eq_iff.mp (hp.symm.trans hm) with ⟨rfl, h⟩ | ⟨rfl, h⟩
  · have hsub : Fin.ofNat (3 * (2 * k) + 1) (3 * t - 3) = 0 := by
      have hcast : Fin.ofNat (3 * (2 * k) + 1) (3 * t + 2) =
          Fin.ofNat (3 * (2 * k) + 1) (3 * t - 3) + 5 := by
        rw [show 3 * t + 2 = (3 * t - 3) + 5 by omega]
        exact finOfNat_add (a := 3 * t - 3) (b := 5)
      rw [hcast] at h
      calc Fin.ofNat (3 * (2 * k) + 1) (3 * t - 3) =
            (j + (Fin.ofNat (3 * (2 * k) + 1) (3 * t - 3) + 5)) - (j + 5) := by abel
        _ = 0 := by rw [h, sub_self]
    exact finOfNat_ne_zero (by omega) (by omega : 3 * t - 3 < 3 * (2 * k) + 1) hsub
  · have hadd : Fin.ofNat (3 * (2 * k) + 1) (3 * t + 7) = 0 := by
      calc Fin.ofNat (3 * (2 * k) + 1) (3 * t + 7) =
            Fin.ofNat (3 * (2 * k) + 1) (5 + (3 * t + 2)) := by
              rw [show 3 * t + 7 = 5 + (3 * t + 2) by omega]
        _ = (5 : Fin _) + Fin.ofNat (3 * (2 * k) + 1) (3 * t + 2) :=
            finOfNat_add (a := 5) (b := 3 * t + 2)
        _ = (m + 5 + Fin.ofNat (3 * (2 * k) + 1) (3 * t + 2)) - m := by abel
        _ = 0 := by rw [h, sub_self]
    exact finOfNat_ne_zero (by omega) hlt hadd

/-- For `3 ≤ k`, a Type 2a vertex `{j, j + 5}` in `braceletGraph (2 * k)` has exact degree `4`:
two neighbors `{j, j + 2}` and `{j + 3, j + 5}` belong to `type1Vertices k`, while the other
two neighbors `{j, j + 8}` and `{j - 3, j + 5}` belong to neither `type1Vertices k` nor
`type2aVertices k`. -/
theorem type2a_neighbors_characterization {k : ℕ} (hk : 3 ≤ k)
    {p : BraceletVertex (2 * k)} {j : Fin (3 * (2 * k) + 1)} (hp : p.1 = s(j, j + 5)) :
    (braceletGraph (2 * k)).degree p = 4 ∧
      isBraceletPair (2 * k) s(j, j + 8) ∧
      isBraceletPair (2 * k) s(j, j + 2) ∧
      isBraceletPair (2 * k) s(j + 3, j + 5) ∧
      isBraceletPair (2 * k) s(j - 3, j + 5) ∧
      (∀ q : BraceletVertex (2 * k),
        (braceletGraph (2 * k)).Adj p q ↔
          q.1 = s(j, j + 8) ∨ q.1 = s(j, j + 2) ∨
            q.1 = s(j + 3, j + 5) ∨ q.1 = s(j - 3, j + 5)) ∧
      (∀ q : BraceletVertex (2 * k),
        (q.1 = s(j, j + 2) ∨ q.1 = s(j + 3, j + 5)) → q ∈ type1Vertices k) ∧
      (∀ q : BraceletVertex (2 * k),
        (q.1 = s(j, j + 8) ∨ q.1 = s(j - 3, j + 5)) →
          q ∉ type1Vertices k ∧ q ∉ type2aVertices k) := by
  have hnot : ¬ ∃ m : Fin (3 * (2 * k) + 1), p.1 = s(m, m + 2) := fun h ↦
    Finset.disjoint_left.mp (type1_disjoint_type2a (by omega))
      (mem_type1Vertices.mpr h) (mem_type2aVertices.mpr ⟨j, hp⟩)
  obtain ⟨h1, h2, h3, h4, hadj⟩ := braceletGraph_adj_type2 (by omega : 2 ≤ 2 * k) hnot hp
  have h53 : (j + 5) + 3 = j + 8 := by
    rw [show (8 : Fin (3 * (2 * k) + 1)) = 5 + 3 from finOfNat_add (a := 5) (b := 3)]; abel
  have h5m3 : (j + 5) - 3 = j + 2 := by
    rw [show (5 : Fin (3 * (2 * k) + 1)) = 2 + 3 from finOfNat_add (a := 2) (b := 3),
      ← add_assoc, add_sub_cancel_right]
  have h32 : (j + 3) + 2 = j + 5 := by
    rw [show (5 : Fin (3 * (2 * k) + 1)) = 3 + 2 from finOfNat_add (a := 3) (b := 2)]; abel
  have hm38 : (j - 3) + 8 = j + 5 := by
    rw [show (8 : Fin (3 * (2 * k) + 1)) = 3 + 5 from finOfNat_add (a := 3) (b := 5)]; abel
  have h8cast : (8 : Fin (3 * (2 * k) + 1)) = Fin.ofNat (3 * (2 * k) + 1) (3 * 2 + 2) := rfl
  rw [h53] at h1; rw [h5m3] at h2; simp_rw [h53, h5m3] at hadj
  refine ⟨braceletGraph_degree_type2 (by omega : 2 ≤ 2 * k) hnot, h1, h2, h3, h4, hadj, ?_, ?_⟩
  · rintro q (hq | hq)
    · exact mem_type1Vertices.mpr ⟨j, hq⟩
    · exact mem_type1Vertices.mpr ⟨j + 3, hq.trans (by rw [h32])⟩
  · rintro q (hq | hq)
    · have hq' : q.1 = s(j, j + Fin.ofNat (3 * (2 * k) + 1) (3 * 2 + 2)) := by rwa [← h8cast]
      exact ⟨not_mem_type1_of_step_range hk (by omega) (by omega) hq',
        not_mem_type2a_of_step_range hk (by omega) (by omega) hq'⟩
    · have hq' : q.1 = s(j - 3, (j - 3) + Fin.ofNat (3 * (2 * k) + 1) (3 * 2 + 2)) := by
        rw [hq, ← h8cast, hm38]
      exact ⟨not_mem_type1_of_step_range hk (by omega) (by omega) hq',
        not_mem_type2a_of_step_range hk (by omega) (by omega) hq'⟩

/-- For `3 ≤ k`, the subgraph of `braceletGraph (2 * k)` induced by `type1Vertices k ∪
type2aVertices k` is `2`-regular. -/
theorem type1_type2a_induced_two_regular {k : ℕ} (hk : 3 ≤ k)
    {p : BraceletVertex (2 * k)} (hp : p ∈ type1Vertices k ∪ type2aVertices k) :
    ((braceletGraph (2 * k)).neighborFinset p ∩
      (type1Vertices k ∪ type2aVertices k)).card = 2 := by
  rcases Finset.mem_union.mp hp with hp1 | hp2
  · have hsub : (braceletGraph (2 * k)).neighborFinset p ⊆ type1Vertices k ∪ type2aVertices k :=
      fun q hq ↦ Finset.mem_union_right _
        (type1_adj_subset_type2a (by omega) p hp1 q ((mem_neighborFinset _ _ _).mp hq))
    rw [Finset.inter_eq_left.mpr hsub, card_neighborFinset_eq_degree]
    exact braceletGraph_degree_type1 (by omega : 2 ≤ 2 * k) (mem_type1Vertices.mp hp1)
  · obtain ⟨j, hj⟩ := mem_type2aVertices.mp hp2
    obtain ⟨_, _, h2, h3, _, hadj, hT1, hnot⟩ := type2a_neighbors_characterization hk hj
    let q₁ : BraceletVertex (2 * k) := ⟨s(j, j + 2), h2⟩
    let q₂ : BraceletVertex (2 * k) := ⟨s(j + 3, j + 5), h3⟩
    have hne : q₁ ≠ q₂ := fun heq ↦ by
      rcases Sym2.eq_iff.mp (congrArg Subtype.val heq) with ⟨h, _⟩ | ⟨h, _⟩
      · exact finOfNat_ne_zero (by omega) (by omega : 3 < 3 * (2 * k) + 1)
          (left_eq_add.mp h : Fin.ofNat (3 * (2 * k) + 1) 3 = 0)
      · exact finOfNat_ne_zero (by omega) (by omega : 5 < 3 * (2 * k) + 1) (by
          calc (5 : Fin _) = (j + 5) - j := by abel
            _ = (j + 5) - (j + 5) := by rw [← h]
            _ = 0 := sub_self _)
    have hinter :
        (braceletGraph (2 * k)).neighborFinset p ∩ (type1Vertices k ∪ type2aVertices k) =
          {q₁, q₂} := by
      ext q
      rw [Finset.mem_inter, mem_neighborFinset, hadj q, Finset.mem_insert, Finset.mem_singleton,
        Subtype.ext_iff, Subtype.ext_iff]
      constructor
      · rintro ⟨hqadj, hmem⟩
        rcases hqadj with hq | hq | hq | hq
        · have hn := hnot q (Or.inl hq)
          rcases Finset.mem_union.mp hmem with hm | hm <;>
            [exact absurd hm hn.1; exact absurd hm hn.2]
        · exact Or.inl hq
        · exact Or.inr hq
        · have hn := hnot q (Or.inr hq)
          rcases Finset.mem_union.mp hmem with hm | hm <;>
            [exact absurd hm hn.1; exact absurd hm hn.2]
      · rintro (hq | hq)
        · exact ⟨Or.inr (Or.inl hq), Finset.mem_union_left _ (hT1 q (Or.inl hq))⟩
        · exact ⟨Or.inr (Or.inr (Or.inl hq)), Finset.mem_union_left _ (hT1 q (Or.inr hq))⟩
    rw [hinter, Finset.card_pair hne]

/-- For `3 ≤ k` and `2 ≤ s ≤ 2 * k - 3`, every Type 2b vertex `{j, j + 2 + 3 * s}` of
`braceletGraph (2 * k)` lies outside `type1Vertices k ∪ type2aVertices k`, has degree `4`, and all
four of its neighbors are Type 2 vertices (`∉ type1Vertices k`). -/
theorem type2b_neighbors_all_type2 {k s : ℕ} (hk : 3 ≤ k) (hs1 : 2 ≤ s) (hs2 : s ≤ 2 * k - 3)
    {p : BraceletVertex (2 * k)} {j : Fin (3 * (2 * k) + 1)}
    (hp : p.1 = s(j, j + Fin.ofNat (3 * (2 * k) + 1) (3 * s + 2))) :
    p ∉ type1Vertices k ∧ p ∉ type2aVertices k ∧
      (braceletGraph (2 * k)).degree p = 4 ∧
      (∀ q : BraceletVertex (2 * k),
        (braceletGraph (2 * k)).Adj p q ↔
          q.1 = s(j, j + Fin.ofNat (3 * (2 * k) + 1) (3 * (s + 1) + 2)) ∨
            q.1 = s(j, j + Fin.ofNat (3 * (2 * k) + 1) (3 * (s - 1) + 2)) ∨
            q.1 = s(j + 3, j + Fin.ofNat (3 * (2 * k) + 1) (3 * s + 2)) ∨
            q.1 = s(j - 3, j + Fin.ofNat (3 * (2 * k) + 1) (3 * s + 2))) ∧
      (∀ q : BraceletVertex (2 * k), (braceletGraph (2 * k)).Adj p q → q ∉ type1Vertices k) := by
  have hp1 : p ∉ type1Vertices k := not_mem_type1_of_step_range hk (by omega) (by omega) hp
  have hp2a : p ∉ type2aVertices k := not_mem_type2a_of_step_range hk hs1 hs2 hp
  have hnot : ¬ ∃ m : Fin (3 * (2 * k) + 1), p.1 = s(m, m + 2) :=
    fun h ↦ hp1 (mem_type1Vertices.mpr h)
  obtain ⟨_, _, _, _, hadj⟩ := braceletGraph_adj_type2 (by omega : 2 ≤ 2 * k) hnot hp
  have hadd3 : Fin.ofNat (3 * (2 * k) + 1) (3 * s + 2) + 3 =
      Fin.ofNat (3 * (2 * k) + 1) (3 * (s + 1) + 2) := by
    rw [show 3 * (s + 1) + 2 = (3 * s + 2) + 3 by omega]
    exact (finOfNat_add (N := 3 * (2 * k) + 1) (a := 3 * s + 2) (b := 3)).symm
  have hsub3 : Fin.ofNat (3 * (2 * k) + 1) (3 * s + 2) - 3 =
      Fin.ofNat (3 * (2 * k) + 1) (3 * (s - 1) + 2) := by
    apply sub_eq_iff_eq_add.mpr
    rw [show 3 * s + 2 = (3 * (s - 1) + 2) + 3 by omega]
    exact finOfNat_add (N := 3 * (2 * k) + 1) (a := 3 * (s - 1) + 2) (b := 3)
  have hadj' : ∀ q : BraceletVertex (2 * k),
      (braceletGraph (2 * k)).Adj p q ↔
        q.1 = s(j, j + Fin.ofNat (3 * (2 * k) + 1) (3 * (s + 1) + 2)) ∨
          q.1 = s(j, j + Fin.ofNat (3 * (2 * k) + 1) (3 * (s - 1) + 2)) ∨
          q.1 = s(j + 3, j + Fin.ofNat (3 * (2 * k) + 1) (3 * s + 2)) ∨
          q.1 = s(j - 3, j + Fin.ofNat (3 * (2 * k) + 1) (3 * s + 2)) := fun q ↦ by
    rw [hadj q, add_assoc, hadd3, add_sub_assoc, hsub3]
  refine ⟨hp1, hp2a, braceletGraph_degree_type2 (by omega : 2 ≤ 2 * k) hnot, hadj', ?_⟩
  intro q hq
  rcases (hadj' q).mp hq with h | h | h | h
  · exact not_mem_type1_of_step_range hk (by omega) (by omega) h
  · exact not_mem_type1_of_step_range hk (by omega) (by omega) h
  · have hq' : q.1 = s(j + 3, (j + 3) + Fin.ofNat (3 * (2 * k) + 1) (3 * (s - 1) + 2)) := by
      rw [h, add_assoc, ← hsub3]; congr 1; abel
    exact not_mem_type1_of_step_range hk (by omega) (by omega) hq'
  · have hq' : q.1 = s(j - 3, (j - 3) + Fin.ofNat (3 * (2 * k) + 1) (3 * (s + 1) + 2)) := by
      rw [h, ← hadd3]; congr 1; abel
    exact not_mem_type1_of_step_range hk (by omega) (by omega) hq'

/-- For `3 ≤ k`, the bracelet graph $\mathfrak{B}_{2k}$ is not Hamiltonian. -/
theorem braceletGraph_two_mul_not_isHamiltonian {k : ℕ} (hk : 3 ≤ k) :
    ¬ (braceletGraph (2 * k)).IsHamiltonian := by
  have hcard3 : 3 ≤ Fintype.card (BraceletVertex (2 * k)) := by
    have h2 := two_mul_card_braceletVertex (2 * k) (by omega)
    have hmul : 2 * 3 ≤ (2 * k) * (3 * (2 * k) + 1) := by nlinarith
    omega
  have hS : (type1Vertices k).Nonempty :=
    ⟨⟨s(0, 0 + 2), isBraceletPair_add_two (k := k) (by omega) 0⟩,
      mem_type1Vertices.mpr ⟨0, rfl⟩⟩
  let z : BraceletVertex (2 * k) :=
    ⟨s(0, 0 + Fin.ofNat (3 * (2 * k) + 1) (3 * 2 + 2)), 0, ⟨2, by omega⟩, by
      congr 1; refine congrArg (0 + ·) (Fin.ext ?_)
      rw [Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)]⟩
  have hz1 : z ∉ type1Vertices k := not_mem_type1_of_step_range hk (by omega) (by omega) rfl
  have hz2a : z ∉ type2aVertices k := not_mem_type2a_of_step_range hk (by omega) (by omega) rfl
  exact not_isHamiltonian_of_neighbor_subset hcard3 hS (type1_adj_subset_type2a (by omega))
    (Or.inr ⟨(card_type2aVertices (by omega)).trans (card_type1Vertices (by omega)).symm,
      z, hz1, hz2a⟩)

private def cycleGraphCastIso {m n : ℕ} (h : m = n) : cycleGraph m ≃g cycleGraph n where
  toEquiv := Equiv.cast (congrArg Fin h)
  map_rel_iff' := by subst h; intro a b; rfl

/-- For `3 ≤ k`, `iGraph (cycleGraph (6 * k + 1))` is not Hamiltonian. -/
theorem iGraph_cycleGraph_six_mul_add_one_not_isHamiltonian {k : ℕ} (hk : 3 ≤ k) :
    ¬ (iGraph (cycleGraph (6 * k + 1))).IsHamiltonian := by
  let e1 : iGraph (cycleGraph (3 * (2 * k) + 1)) ≃g braceletGraph (2 * k) :=
    cycleModOneIGraphIsoBracelet (k := 2 * k) (by omega)
  let e2 : iGraph (cycleGraph (3 * (2 * k) + 1)) ≃g iGraph (cycleGraph (6 * k + 1)) :=
    iGraphIso (cycleGraphCastIso (by omega : 3 * (2 * k) + 1 = 6 * k + 1))
  rw [Iso.isHamiltonian_iff (e2.symm.trans e1)]
  exact braceletGraph_two_mul_not_isHamiltonian hk

/-- For `19 ≤ n` with `n % 6 = 1`, `iGraph (cycleGraph n)` is not Hamiltonian. -/
theorem iGraph_cycleGraph_mod_six_one_not_isHamiltonian {n : ℕ} (hn : 19 ≤ n)
    (hmod : n % 6 = 1) : ¬ (iGraph (cycleGraph n)).IsHamiltonian := by
  obtain ⟨k, hk, rfl⟩ : ∃ k : ℕ, 3 ≤ k ∧ n = 6 * k + 1 := ⟨n / 6, by omega, by omega⟩
  exact iGraph_cycleGraph_six_mul_add_one_not_isHamiltonian hk

/-- Complete characterization of Hamiltonicity of `iGraph (cycleGraph n)` for all `3 ≤ n`:
`iGraph (cycleGraph n)` is Hamiltonian if and only if `n = 3`, `n ≡ 2 (mod 3)`, `n = 7`, or
`n = 13`. -/
theorem iGraph_cycleGraph_isHamiltonian_iff {n : ℕ} (hn : 3 ≤ n) :
    (iGraph (cycleGraph n)).IsHamiltonian ↔ n = 3 ∨ n % 3 = 2 ∨ n = 7 ∨ n = 13 := by
  constructor
  · intro hH
    by_cases h3 : n = 3
    · exact Or.inl h3
    · by_cases hmod2 : n % 3 = 2
      · exact Or.inr (Or.inl hmod2)
      · by_cases hmod0 : n % 3 = 0
        · exact absurd hH.connected
            (iGraph_cycleGraph_not_connected_of_mod_three_zero hn hmod0 h3)
        · by_cases hmod4 : n % 6 = 4
          · exact absurd hH
              (iGraph_cycleGraph_not_hamiltonian_not_traceable_of_mod_six_four hn hmod4).1
          · have hmod1 : n % 6 = 1 := by omega
            by_cases h7 : n = 7
            · exact Or.inr (Or.inr (Or.inl h7))
            · by_cases h13 : n = 13
              · exact Or.inr (Or.inr (Or.inr h13))
              · exact absurd hH (iGraph_cycleGraph_mod_six_one_not_isHamiltonian (by omega) hmod1)
  · rintro (rfl | hmod2 | rfl | rfl)
    · exact iGraph_cycleGraph_isHamiltonian_of_mod_three_two_or_three hn (Or.inr rfl)
    · exact iGraph_cycleGraph_isHamiltonian_of_mod_three_two_or_three hn (Or.inl hmod2)
    · exact iGraph_cycleGraph_seven_isHamiltonian
    · exact iGraph_cycleGraph_thirteen_isHamiltonian

end NonHamiltonianModSixOne

end Papers.arxiv_2303_08190
