/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Itai Benjamini, Elad Tzalik, "On the Number
   of Shortest Paths in Graphs", arXiv:2311.10014, https://arxiv.org/abs/2311.10014. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_10014.Defs

/-!
# Tight Examples and Conjecture 2 for Shortest-Path Counting

This module constructs the alternating multigraph cycle `altCycleGraph t Δ` (`C_{2t, Δ}`) from
the comments section of `arXiv:2311.10014`, verifies that it is `Δ`-regular and loopless with
antipodal distance `t`, enumerates all antipodal geodesic walks, establishes sharpness of Theorem 1
when `Δ` is even or `t` is odd, exhibits the strict gap when `Δ` is odd and `t` is even, defines
`OddDeltaEvenTConjecture`, and proves the `t = 2` case unconditionally.

## Main declarations

* `Papers.arxiv_2311_10014.altStepMult`: alternating edge multiplicities `⌊Δ/2⌋` and `⌈Δ/2⌉`.
* `Papers.arxiv_2311_10014.altCycleGraph`: the `Δ`-regular alternating multigraph cycle
  `C_{2t, Δ}` on `Fin (2 * t)`.
* `Papers.arxiv_2311_10014.antipodalVertex`, `dist_altCycleGraph_zero_antipodal`: the antipodal
  vertex at distance `t` from `0`.
* `Papers.arxiv_2311_10014.shortestPathCount_altCycleGraph_even_t`,
  `shortestPathCount_altCycleGraph_odd_t`: exact counts of antipodal shortest walks.
* `Papers.arxiv_2311_10014.theorem1Bound_attained_of_even_delta_or_odd_dist`,
  `altCycleGraph_odd_delta_even_t_count`: attainment and strict gap relative to `theorem1Bound`.
* `Papers.arxiv_2311_10014.OddDeltaEvenTConjecture`: Conjecture 2 for odd `Δ` and even `t`.
* `Papers.arxiv_2311_10014.counting_shortest_paths_odd_delta_dist_two`: unconditional proof of
  Conjecture 2 at distance `t = 2`.
-/

public section

namespace Papers.arxiv_2311_10014

open Graph Set

universe u v

section AltCycleDef

/-- Alternating step multiplicity `⌊Δ/2⌋` on even-indexed edges and `⌈Δ/2⌉` on odd-indexed
edges of the `2t`-cycle. -/
def altStepMult (Δ : ℕ) {t : ℕ} (i : Fin (2 * t)) : ℕ :=
  if Even i.1 then Δ / 2 else (Δ + 1) / 2

/-- Definitional unfolding of `altStepMult`. -/
theorem altStepMult_def (Δ : ℕ) {t : ℕ} (i : Fin (2 * t)) :
    altStepMult Δ i = if Even i.1 then Δ / 2 else (Δ + 1) / 2 := (rfl)

/-- On an even index, `altStepMult Δ i = Δ / 2`. -/
@[simp]
theorem altStepMult_of_even (Δ : ℕ) {t : ℕ} {i : Fin (2 * t)} (hi : Even i.1) :
    altStepMult Δ i = Δ / 2 := by
  rw [altStepMult_def, ite_eq_left_iff.mpr (fun h ↦ absurd hi h)]

/-- On an odd index, `altStepMult Δ i = (Δ + 1) / 2`. -/
@[simp]
theorem altStepMult_of_odd (Δ : ℕ) {t : ℕ} {i : Fin (2 * t)} (hi : ¬ Even i.1) :
    altStepMult Δ i = (Δ + 1) / 2 := by
  rw [altStepMult_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hi)]

/-- Every alternating multiplicity is positive whenever `2 ≤ Δ`. -/
theorem altStepMult_pos {Δ : ℕ} (hΔ : 2 ≤ Δ) {t : ℕ} (i : Fin (2 * t)) :
    0 < altStepMult Δ i := by
  rw [altStepMult_def]
  split_ifs <;> omega

/-- Cyclic successor on `Fin (2 * t)`. -/
def cycleNext {t : ℕ} (i : Fin (2 * t)) : Fin (2 * t) :=
  ⟨(i.1 + 1) % (2 * t), Nat.mod_lt _ (Fin.pos i)⟩

/-- Definitional unfolding of `cycleNext`. -/
theorem cycleNext_def {t : ℕ} (i : Fin (2 * t)) :
    cycleNext i = ⟨(i.1 + 1) % (2 * t), Nat.mod_lt _ (Fin.pos i)⟩ := (rfl)

/-- Cyclic predecessor on `Fin (2 * t)`. -/
def cyclePrev {t : ℕ} (i : Fin (2 * t)) : Fin (2 * t) :=
  ⟨(i.1 + (2 * t - 1)) % (2 * t), Nat.mod_lt _ (Fin.pos i)⟩

/-- Definitional unfolding of `cyclePrev`. -/
theorem cyclePrev_def {t : ℕ} (i : Fin (2 * t)) :
    cyclePrev i = ⟨(i.1 + (2 * t - 1)) % (2 * t), Nat.mod_lt _ (Fin.pos i)⟩ := (rfl)

/-- Value of `cycleNext i`. -/
@[simp]
theorem cycleNext_val {t : ℕ} (i : Fin (2 * t)) :
    (cycleNext i).1 = (i.1 + 1) % (2 * t) := by
  rw [cycleNext_def]

/-- Value of `cyclePrev i`. -/
@[simp]
theorem cyclePrev_val {t : ℕ} (i : Fin (2 * t)) :
    (cyclePrev i).1 = (i.1 + (2 * t - 1)) % (2 * t) := by
  rw [cyclePrev_def]

/-- In `Fin (2 * t)`, the cyclic successor is always distinct from `i`. -/
theorem cycleNext_ne {t : ℕ} (i : Fin (2 * t)) : cycleNext i ≠ i := by
  intro h
  have hv := congrArg Fin.val h
  rw [cycleNext_val] at hv
  have hi : i.1 < 2 * t := i.2
  have h2 : 2 ≤ 2 * t := by omega
  by_cases hlt : i.1 + 1 < 2 * t
  · rw [Nat.mod_eq_of_lt hlt] at hv; omega
  · rw [show i.1 + 1 = 2 * t by omega, Nat.mod_self] at hv; omega

/-- In `Fin (2 * t)`, `cyclePrev` is the left inverse of `cycleNext`. -/
@[simp]
theorem cyclePrev_cycleNext {t : ℕ} (i : Fin (2 * t)) : cyclePrev (cycleNext i) = i := by
  ext
  rw [cyclePrev_val, cycleNext_val]
  have hi : i.1 < 2 * t := i.2
  have h2 : 2 ≤ 2 * t := by omega
  by_cases hlt : i.1 + 1 < 2 * t
  · rw [Nat.mod_eq_of_lt hlt, show i.1 + 1 + (2 * t - 1) = 2 * t + i.1 by omega,
      Nat.add_mod_left, Nat.mod_eq_of_lt hi]
  · rw [show i.1 + 1 = 2 * t by omega, Nat.mod_self, Nat.zero_add,
      Nat.mod_eq_of_lt (show 2 * t - 1 < 2 * t by omega)]
    omega

/-- In `Fin (2 * t)`, `cycleNext` is the left inverse of `cyclePrev`. -/
@[simp]
theorem cycleNext_cyclePrev {t : ℕ} (i : Fin (2 * t)) : cycleNext (cyclePrev i) = i := by
  ext
  rw [cycleNext_val, cyclePrev_val]
  have hi : i.1 < 2 * t := i.2
  have h2 : 2 ≤ 2 * t := by omega
  by_cases hz : i.1 = 0
  · rw [hz, Nat.zero_add, Nat.mod_eq_of_lt (show 2 * t - 1 < 2 * t by omega),
      show 2 * t - 1 + 1 = 2 * t by omega, Nat.mod_self]
  · rw [show i.1 + (2 * t - 1) = 2 * t + (i.1 - 1) by omega, Nat.add_mod_left,
      Nat.mod_eq_of_lt (show i.1 - 1 < 2 * t by omega),
      show i.1 - 1 + 1 = i.1 by omega, Nat.mod_eq_of_lt hi]

/-- In `Fin (2 * t)`, the cyclic predecessor is always distinct from `i`. -/
theorem cyclePrev_ne {t : ℕ} (i : Fin (2 * t)) : cyclePrev i ≠ i := by
  intro h
  have h1 := congrArg cycleNext h
  rw [cycleNext_cyclePrev] at h1
  exact cycleNext_ne i h1.symm

/-- Equivalence characterizing `cycleNext i = v` via `cyclePrev v`. -/
theorem cycleNext_eq_iff_eq_cyclePrev {t : ℕ} (i v : Fin (2 * t)) :
    cycleNext i = v ↔ i = cyclePrev v := by
  constructor
  · rintro rfl; exact (cyclePrev_cycleNext i).symm
  · rintro rfl; exact cycleNext_cyclePrev v

/-- Because `2 * t` is even, `cyclePrev i` always has opposite parity to `i`. -/
theorem even_cyclePrev_iff {t : ℕ} (i : Fin (2 * t)) :
    Even (cyclePrev i).1 ↔ ¬ Even i.1 := by
  rw [cyclePrev_val]
  have hi : i.1 < 2 * t := i.2
  have h2 : 2 ≤ 2 * t := by omega
  by_cases hz : i.1 = 0
  · rw [hz, Nat.zero_add, Nat.mod_eq_of_lt (show 2 * t - 1 < 2 * t by omega)]
    have hodd : ¬ Even (2 * t - 1) := by rintro ⟨k, hk⟩; omega
    have he0 : Even 0 := ⟨0, rfl⟩
    simp [hodd, he0]
  · rw [show i.1 + (2 * t - 1) = 2 * t + (i.1 - 1) by omega, Nat.add_mod_left,
      Nat.mod_eq_of_lt (show i.1 - 1 < 2 * t by omega)]
    constructor
    · rintro ⟨k, hk⟩ ⟨m, hm⟩; omega
    · intro hnot
      rcases Nat.not_even_iff_odd.mp hnot with ⟨k, hk⟩
      exact ⟨k, by omega⟩

/-- At every vertex `v`, the sum of multiplicities of the two incident edge blocks is `Δ`. -/
theorem altStepMult_cyclePrev_add (Δ : ℕ) {t : ℕ} (v : Fin (2 * t)) :
    altStepMult Δ (cyclePrev v) + altStepMult Δ v = Δ := by
  by_cases hv : Even v.1
  · have hprev : ¬ Even (cyclePrev v).1 := (even_cyclePrev_iff v).not.mpr (not_not.mpr hv)
    rw [altStepMult_of_odd Δ hprev, altStepMult_of_even Δ hv]
    omega
  · have hprev : Even (cyclePrev v).1 := (even_cyclePrev_iff v).mpr hv
    rw [altStepMult_of_even Δ hprev, altStepMult_of_odd Δ hv]
    omega

/-- The alternating multigraph cycle `C_{2t, Δ}` on `Fin (2 * t)` with edge type
`Σ i : Fin (2 * t), Fin (altStepMult Δ i)` where `⟨i, r⟩` links `i` and `cycleNext i`. -/
def altCycleGraph (t Δ : ℕ) :
    Graph (Fin (2 * t)) (Σ i : Fin (2 * t), Fin (altStepMult Δ i)) where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink e x y :=
    (x = e.1 ∧ y = cycleNext e.1) ∨ (x = cycleNext e.1 ∧ y = e.1)
  isLink_symm _ _ := ⟨fun _ _ h ↦ by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp⟩
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h1 h2 := by
    rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  edge_mem_iff_exists_isLink e :=
    ⟨fun _ ↦ ⟨e.1, cycleNext e.1, Or.inl ⟨rfl, rfl⟩⟩, fun _ ↦ Set.mem_univ e⟩
  left_mem_of_isLink _ _ _ _ := Set.mem_univ _

/-- Definitional unfolding of `altCycleGraph`. -/
theorem altCycleGraph_def (t Δ : ℕ) :
    altCycleGraph t Δ =
      { vertexSet := Set.univ
        edgeSet := Set.univ
        IsLink := fun e x y ↦
          (x = e.1 ∧ y = cycleNext e.1) ∨ (x = cycleNext e.1 ∧ y = e.1)
        isLink_symm := fun _ _ ↦
          ⟨fun _ _ h ↦ by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp⟩
        eq_or_eq_of_isLink_of_isLink := fun _ _ _ _ _ h1 h2 ↦ by
          rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
        edge_mem_iff_exists_isLink := fun e ↦
          ⟨fun _ ↦ ⟨e.1, cycleNext e.1, Or.inl ⟨rfl, rfl⟩⟩, fun _ ↦ Set.mem_univ e⟩
        left_mem_of_isLink := fun _ _ _ _ ↦ Set.mem_univ _ } := (rfl)

/-- The vertex set of `altCycleGraph t Δ` is `Set.univ`. -/
@[simp]
theorem altCycleGraph_vertexSet (t Δ : ℕ) : V(altCycleGraph t Δ) = Set.univ := by
  rw [altCycleGraph_def]

/-- The edge set of `altCycleGraph t Δ` is `Set.univ`. -/
@[simp]
theorem altCycleGraph_edgeSet (t Δ : ℕ) : E(altCycleGraph t Δ) = Set.univ := by
  rw [altCycleGraph_def]

/-- Characterization of `IsLink` in `altCycleGraph t Δ`. -/
@[simp]
theorem altCycleGraph_isLink_iff (t Δ : ℕ)
    (e : Σ i : Fin (2 * t), Fin (altStepMult Δ i)) (x y : Fin (2 * t)) :
    (altCycleGraph t Δ).IsLink e x y ↔
      (x = e.1 ∧ y = cycleNext e.1) ∨ (x = cycleNext e.1 ∧ y = e.1) := by
  rw [altCycleGraph_def]

/-- Characterization of unary incidence in `altCycleGraph t Δ`. -/
@[simp]
theorem altCycleGraph_inc_iff (t Δ : ℕ)
    (e : Σ i : Fin (2 * t), Fin (altStepMult Δ i)) (v : Fin (2 * t)) :
    (altCycleGraph t Δ).Inc e v ↔ v = e.1 ∨ v = cycleNext e.1 := by
  constructor
  · rintro ⟨w, hw⟩
    rw [altCycleGraph_isLink_iff] at hw
    rcases hw with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
  · rintro (rfl | rfl)
    · exact ⟨cycleNext e.1, (altCycleGraph_isLink_iff t Δ e e.1 (cycleNext e.1)).mpr
        (Or.inl ⟨rfl, rfl⟩)⟩
    · exact ⟨e.1, (altCycleGraph_isLink_iff t Δ e (cycleNext e.1) e.1).mpr
        (Or.inr ⟨rfl, rfl⟩)⟩

/-- `altCycleGraph t Δ` is loopless for all `t` and `Δ`. -/
instance instLooplessAltCycleGraph (t Δ : ℕ) : (altCycleGraph t Δ).Loopless where
  not_isLoopAt e x h := by
    rw [← Graph.isLink_self_iff, altCycleGraph_isLink_iff] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact cycleNext_ne e.1 (h2.symm.trans h1)
    · exact cycleNext_ne e.1 (h1.symm.trans h2)

/-- `altCycleGraph t Δ` is loopless. -/
theorem altCycleGraph_loopless (t Δ : ℕ) : (altCycleGraph t Δ).Loopless := inferInstance

private def altCycleIncidenceEquiv (t Δ : ℕ) (v : Fin (2 * t)) :
    (altCycleGraph t Δ).incidenceSet v ≃
      Fin (altStepMult Δ v) ⊕ Fin (altStepMult Δ (cyclePrev v)) where
  toFun e :=
    if h : e.1.1 = v then Sum.inl (Fin.cast (by rw [h]) e.1.2)
    else
      have hprev : e.1.1 = cyclePrev v := by
        have hinc : (altCycleGraph t Δ).Inc e.1 v := e.2
        rw [altCycleGraph_inc_iff] at hinc
        rcases hinc with h1 | h2
        · exact absurd h1.symm h
        · exact (cycleNext_eq_iff_eq_cyclePrev e.1.1 v).mp h2.symm
      Sum.inr (Fin.cast (by rw [hprev]) e.1.2)
  invFun
    | Sum.inl r => ⟨⟨v, r⟩, by simp⟩
    | Sum.inr r => ⟨⟨cyclePrev v, r⟩, by simp⟩
  left_inv e := by
    rcases e with ⟨⟨i, r⟩, hi⟩
    dsimp only
    split_ifs with h
    · subst h; rfl
    · have hprev : i = cyclePrev v := by
        have hinc : (altCycleGraph t Δ).Inc ⟨i, r⟩ v := hi
        rw [altCycleGraph_inc_iff] at hinc
        rcases hinc with h1 | h2
        · exact absurd h1.symm h
        · exact (cycleNext_eq_iff_eq_cyclePrev i v).mp h2.symm
      subst hprev; rfl
  right_inv s := by
    rcases s with r | r
    · simp
    · simp [cyclePrev_ne v]

/-- Every vertex in `altCycleGraph t Δ` has extended degree `Δ`. -/
theorem altCycleGraph_eDegree_eq (t Δ : ℕ) (v : Fin (2 * t)) :
    (altCycleGraph t Δ).eDegree v = (Δ : ℕ∞) := by
  rw [Graph.eDegree_eq_encard_incidenceSet]
  have hfin : ((altCycleGraph t Δ).incidenceSet v).Finite := Set.toFinite _
  rw [← hfin.cast_ncard_eq, ← Nat.card_coe_set_eq,
    Nat.card_congr (altCycleIncidenceEquiv t Δ v), Nat.card_eq_fintype_card,
    Fintype.card_sum, Fintype.card_fin, Fintype.card_fin,
    add_comm, altStepMult_cyclePrev_add]

/-- Every vertex in `altCycleGraph t Δ` has degree `Δ`. -/
theorem altCycleGraph_degree_eq (t Δ : ℕ) (v : Fin (2 * t)) :
    (altCycleGraph t Δ).degree v = Δ := by
  rw [Graph.degree_def, altCycleGraph_eDegree_eq, ENat.toNat_natCast]

end AltCycleDef

section AltCycleDistance

/-- The antipodal vertex `t` in `Fin (2 * t)` for `1 ≤ t`. -/
def antipodalVertex (t : ℕ) (ht : 1 ≤ t) : Fin (2 * t) :=
  ⟨t, by omega⟩

/-- Definitional unfolding of `antipodalVertex`. -/
theorem antipodalVertex_def (t : ℕ) (ht : 1 ≤ t) :
    antipodalVertex t ht = ⟨t, by omega⟩ := (rfl)

/-- The underlying natural number value of `antipodalVertex t ht` is `t`. -/
@[simp]
theorem antipodalVertex_val (t : ℕ) (ht : 1 ≤ t) :
    (antipodalVertex t ht).1 = t := by
  rw [antipodalVertex_def]

private def circDist {t : ℕ} (v : Fin (2 * t)) : ℕ :=
  min v.1 (2 * t - v.1)

private theorem circDist_zero {t : ℕ} (ht : 1 ≤ t) :
    circDist (⟨0, by omega⟩ : Fin (2 * t)) = 0 := by
  simp [circDist]

private theorem circDist_antipodal {t : ℕ} (ht : 1 ≤ t) :
    circDist (antipodalVertex t ht) = t := by
  simp only [circDist, antipodalVertex_val]
  omega

private theorem circDist_cycleNext_le {t : ℕ} (u : Fin (2 * t)) :
    circDist (cycleNext u) ≤ circDist u + 1 := by
  simp only [circDist, cycleNext_val]
  have hu : u.1 < 2 * t := u.2
  by_cases hlt : u.1 + 1 < 2 * t
  · rw [Nat.mod_eq_of_lt hlt]; omega
  · rw [show u.1 + 1 = 2 * t by omega, Nat.mod_self]; omega

private theorem circDist_le_cycleNext_add_one {t : ℕ} (u : Fin (2 * t)) :
    circDist u ≤ circDist (cycleNext u) + 1 := by
  simp only [circDist, cycleNext_val]
  have hu : u.1 < 2 * t := u.2
  by_cases hlt : u.1 + 1 < 2 * t
  · rw [Nat.mod_eq_of_lt hlt]; omega
  · rw [show u.1 + 1 = 2 * t by omega, Nat.mod_self]; omega

private theorem circDist_le_of_isLink {t Δ : ℕ} {e : Σ i : Fin (2 * t), Fin (altStepMult Δ i)}
    {u w : Fin (2 * t)} (h : (altCycleGraph t Δ).IsLink e u w) :
    circDist w ≤ circDist u + 1 := by
  rw [altCycleGraph_isLink_iff] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact circDist_cycleNext_le e.1
  · exact circDist_le_cycleNext_add_one e.1

private theorem circDist_le_of_walk {t Δ : ℕ} {x y : Fin (2 * t)}
    (p : (altCycleGraph t Δ).Walk x y) :
    circDist y ≤ circDist x + p.length := by
  induction p with
  | nil => simp
  | cons e h q ih =>
    have hstep : circDist _ ≤ circDist _ + 1 := circDist_le_of_isLink h
    rw [Graph.Walk.length_cons]
    omega

private theorem circDist_walkVertex_eq {t Δ : ℕ} (ht : 1 ≤ t)
    {p : (altCycleGraph t Δ).Walk ⟨0, by omega⟩ (antipodalVertex t ht)}
    (hp : p.length = t) (j : Fin (p.length + 1)) :
    circDist (walkVertex p j) = j.1 := by
  have hj : j.1 ≤ t := by have := j.2; omega
  have h1 : circDist (walkVertex p j) ≤ j.1 := by
    have hw := circDist_le_of_walk (walkTake p j)
    rw [length_walkTake, circDist_zero ht] at hw
    simpa using hw
  have hdrop_len : (walkDrop p j).length = t - j.1 :=
    (length_walkDrop p j).trans (congrArg (· - j.1) hp)
  have h2 : t ≤ circDist (walkVertex p j) + (t - j.1) := by
    have hw := circDist_le_of_walk (walkDrop p j)
    rwa [hdrop_len, circDist_antipodal ht] at hw
  omega

private def fwdIdx {t : ℕ} (j : Fin t) : Fin (2 * t) :=
  ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.le_mul_of_pos_left t Nat.two_pos)⟩

private def bwdEdgeIdx {t : ℕ} (j : Fin t) : Fin (2 * t) :=
  ⟨2 * t - (j.1 + 1), Nat.sub_lt (Nat.mul_pos Nat.two_pos (Fin.pos j)) (Nat.succ_pos j.1)⟩

private def forwardWalkFrom (t Δ : ℕ) (ht : 1 ≤ t)
    (r : ∀ j : Fin t, Fin (altStepMult Δ (fwdIdx j))) :
    ∀ (k m : ℕ) (hkm : k + m = t),
      (altCycleGraph t Δ).Walk ⟨k, by omega⟩ (antipodalVertex t ht)
  | k, 0, hkm =>
    Graph.Walk.nil.copy (by ext; simp [antipodalVertex]; omega) rfl
  | k, m + 1, hkm =>
    have hlink : (altCycleGraph t Δ).IsLink
        ⟨fwdIdx ⟨k, by omega⟩, r ⟨k, by omega⟩⟩ ⟨k, by omega⟩ ⟨k + 1, by omega⟩ := by
      rw [altCycleGraph_isLink_iff]
      refine Or.inl ⟨rfl, ?_⟩
      ext
      simp [fwdIdx, Nat.mod_eq_of_lt (show k + 1 < 2 * t by omega)]
    Graph.Walk.cons ⟨fwdIdx ⟨k, by omega⟩, r ⟨k, by omega⟩⟩ hlink
      (forwardWalkFrom t Δ ht r (k + 1) m (by omega))

private theorem edges_forwardWalkFrom (t Δ : ℕ) (ht : 1 ≤ t)
    (r : ∀ j : Fin t, Fin (altStepMult Δ (fwdIdx j))) :
    ∀ (k m : ℕ) (hkm : k + m = t),
      (forwardWalkFrom t Δ ht r k m hkm).edges =
        List.ofFn fun i : Fin m ↦ ⟨fwdIdx ⟨k + i.1, by have := i.2; omega⟩,
          r ⟨k + i.1, by have := i.2; omega⟩⟩
  | _, 0, _ => by
    simp [forwardWalkFrom, Graph.Walk.edges_copy, Graph.Walk.edges_nil]
  | k, m + 1, hkm => by
    dsimp only [forwardWalkFrom]
    rw [Graph.Walk.edges_cons, edges_forwardWalkFrom t Δ ht r (k + 1) m (by omega),
      List.ofFn_succ]
    refine congrArg₂ List.cons ?_ (congrArg List.ofFn (funext fun i ↦ ?_))
    · simp
    · have hfin : (⟨k + 1 + i.1, by have := i.2; omega⟩ : Fin t) =
          ⟨k + i.succ.1, by have := i.succ.2; omega⟩ := Fin.ext (by simp; omega)
      rw [hfin]

private def forwardGeodesic (t Δ : ℕ) (ht : 1 ≤ t)
    (r : ∀ j : Fin t, Fin (altStepMult Δ (fwdIdx j))) :
    (altCycleGraph t Δ).Walk ⟨0, by omega⟩ (antipodalVertex t ht) :=
  forwardWalkFrom t Δ ht r 0 t (by omega)

private theorem edges_forwardGeodesic (t Δ : ℕ) (ht : 1 ≤ t)
    (r : ∀ j : Fin t, Fin (altStepMult Δ (fwdIdx j))) :
    (forwardGeodesic t Δ ht r).edges = List.ofFn fun i : Fin t ↦ ⟨fwdIdx i, r i⟩ := by
  rw [forwardGeodesic, edges_forwardWalkFrom]
  congr 1
  funext i
  have hfin : (⟨0 + i.1, by have := i.2; omega⟩ : Fin t) = i := Fin.ext (Nat.zero_add i.1)
  rw [hfin]

private theorem length_forwardGeodesic (t Δ : ℕ) (ht : 1 ≤ t)
    (r : ∀ j : Fin t, Fin (altStepMult Δ (fwdIdx j))) :
    (forwardGeodesic t Δ ht r).length = t := by
  rw [← Graph.Walk.length_edges, edges_forwardGeodesic, List.length_ofFn]

private def bwdIdx (t k : ℕ) : ℕ :=
  if k = 0 then 0 else 2 * t - k

private theorem bwdIdx_lt {t k : ℕ} (ht : 1 ≤ t) (hk : k ≤ t) : bwdIdx t k < 2 * t := by
  dsimp only [bwdIdx]
  split_ifs <;> omega

private def backwardWalkFrom (t Δ : ℕ) (ht : 1 ≤ t)
    (s : ∀ j : Fin t, Fin (altStepMult Δ (bwdEdgeIdx j))) :
    ∀ (k m : ℕ) (hkm : k + m = t),
      (altCycleGraph t Δ).Walk ⟨bwdIdx t k, bwdIdx_lt ht (by omega)⟩ (antipodalVertex t ht)
  | k, 0, hkm =>
    Graph.Walk.nil.copy (by
      ext
      simp only [bwdIdx, antipodalVertex_val]
      split_ifs <;> omega) rfl
  | k, m + 1, hkm =>
    have hlink : (altCycleGraph t Δ).IsLink
        ⟨bwdEdgeIdx ⟨k, by omega⟩, s ⟨k, by omega⟩⟩
        ⟨bwdIdx t k, bwdIdx_lt ht (by omega)⟩
        ⟨bwdIdx t (k + 1), bwdIdx_lt ht (by omega)⟩ := by
      rw [altCycleGraph_isLink_iff]
      refine Or.inr ⟨?_, ?_⟩
      · ext
        simp only [cycleNext_val, bwdEdgeIdx, bwdIdx]
        by_cases hk : k = 0
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hk h), hk, Nat.zero_add,
            show 2 * t - 1 + 1 = 2 * t by omega, Nat.mod_self]
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk),
            Nat.mod_eq_of_lt (show 2 * t - (k + 1) + 1 < 2 * t by omega)]
          omega
      · ext
        simp [bwdEdgeIdx, bwdIdx]
    Graph.Walk.cons ⟨bwdEdgeIdx ⟨k, by omega⟩, s ⟨k, by omega⟩⟩ hlink
      (backwardWalkFrom t Δ ht s (k + 1) m (by omega))

private theorem edges_backwardWalkFrom (t Δ : ℕ) (ht : 1 ≤ t)
    (s : ∀ j : Fin t, Fin (altStepMult Δ (bwdEdgeIdx j))) :
    ∀ (k m : ℕ) (hkm : k + m = t),
      (backwardWalkFrom t Δ ht s k m hkm).edges =
        List.ofFn fun i : Fin m ↦ ⟨bwdEdgeIdx ⟨k + i.1, by have := i.2; omega⟩,
          s ⟨k + i.1, by have := i.2; omega⟩⟩
  | _, 0, _ => by
    simp [backwardWalkFrom, Graph.Walk.edges_copy, Graph.Walk.edges_nil]
  | k, m + 1, hkm => by
    dsimp only [backwardWalkFrom]
    rw [Graph.Walk.edges_cons, edges_backwardWalkFrom t Δ ht s (k + 1) m (by omega),
      List.ofFn_succ]
    refine congrArg₂ List.cons ?_ (congrArg List.ofFn (funext fun i ↦ ?_))
    · simp
    · have hfin : (⟨k + 1 + i.1, by have := i.2; omega⟩ : Fin t) =
          ⟨k + i.succ.1, by have := i.succ.2; omega⟩ := Fin.ext (by simp; omega)
      rw [hfin]

private def backwardGeodesic (t Δ : ℕ) (ht : 1 ≤ t)
    (s : ∀ j : Fin t, Fin (altStepMult Δ (bwdEdgeIdx j))) :
    (altCycleGraph t Δ).Walk ⟨0, by omega⟩ (antipodalVertex t ht) :=
  (backwardWalkFrom t Δ ht s 0 t (by omega)).copy (by ext; simp [bwdIdx]) rfl

private theorem edges_backwardGeodesic (t Δ : ℕ) (ht : 1 ≤ t)
    (s : ∀ j : Fin t, Fin (altStepMult Δ (bwdEdgeIdx j))) :
    (backwardGeodesic t Δ ht s).edges = List.ofFn fun i : Fin t ↦ ⟨bwdEdgeIdx i, s i⟩ := by
  rw [backwardGeodesic, Graph.Walk.edges_copy, edges_backwardWalkFrom]
  congr 1
  funext i
  have hfin : (⟨0 + i.1, by have := i.2; omega⟩ : Fin t) = i := Fin.ext (Nat.zero_add i.1)
  rw [hfin]

private theorem length_backwardGeodesic (t Δ : ℕ) (ht : 1 ≤ t)
    (s : ∀ j : Fin t, Fin (altStepMult Δ (bwdEdgeIdx j))) :
    (backwardGeodesic t Δ ht s).length = t := by
  rw [← Graph.Walk.length_edges, edges_backwardGeodesic, List.length_ofFn]

/-- For `1 ≤ t` and `2 ≤ Δ`, the distance from `0` to `antipodalVertex t ht` in
`altCycleGraph t Δ` is `t`. -/
theorem dist_altCycleGraph_zero_antipodal (t Δ : ℕ) (ht : 1 ≤ t) (hΔ : 2 ≤ Δ) :
    (altCycleGraph t Δ).dist ⟨0, by omega⟩ (antipodalVertex t ht) = t := by
  let r0 : ∀ j : Fin t, Fin (altStepMult Δ (fwdIdx j)) := fun j ↦ ⟨0, altStepMult_pos hΔ _⟩
  let w := forwardGeodesic t Δ ht r0
  have hle : (altCycleGraph t Δ).dist ⟨0, by omega⟩ (antipodalVertex t ht) ≤ t := by
    calc (altCycleGraph t Δ).dist ⟨0, by omega⟩ (antipodalVertex t ht)
        ≤ w.length := Graph.dist_le (by simp) w
      _ = t := length_forwardGeodesic t Δ ht r0
  have hge : t ≤ (altCycleGraph t Δ).dist ⟨0, by omega⟩ (antipodalVertex t ht) := by
    have hr : (altCycleGraph t Δ).Reachable ⟨0, by omega⟩ (antipodalVertex t ht) :=
      w.reachable (by simp)
    obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
    have hcirc := circDist_le_of_walk p
    rw [circDist_zero ht, circDist_antipodal ht, Nat.zero_add, hp] at hcirc
    exact hcirc
  exact le_antisymm hle hge

end AltCycleDistance

section AltCycleCounting

private theorem walkVertex_congr {α : Type u} {β : Type v} {G : Graph α β} {x y : α}
    (p : G.Walk x y) {i j : Fin (p.length + 1)} (h : i.1 = j.1) :
    walkVertex p i = walkVertex p j := by
  congr 1
  exact Fin.ext h

private theorem isLink_cycleNext_inv {t Δ : ℕ} (ht2 : 2 ≤ t)
    {e : Σ i : Fin (2 * t), Fin (altStepMult Δ i)} {a b : Fin (2 * t)}
    (hb : b = cycleNext a) (h : (altCycleGraph t Δ).IsLink e a b) :
    e.1 = a := by
  rw [altCycleGraph_isLink_iff] at h
  rcases h with ⟨ha, _⟩ | ⟨ha, hbe⟩
  · exact ha.symm
  · exfalso
    have h1 : cycleNext (cycleNext e.1) = e.1 := by
      calc cycleNext (cycleNext e.1) = cycleNext a := by rw [← ha]
        _ = b := hb.symm
        _ = e.1 := hbe
    have hval := congrArg Fin.val h1
    simp only [cycleNext_val] at hval
    have he : e.1.1 < 2 * t := e.1.2
    have h4 : 4 ≤ 2 * t := by omega
    by_cases hlt1 : e.1.1 + 1 < 2 * t
    · rw [Nat.mod_eq_of_lt hlt1] at hval
      by_cases hlt2 : e.1.1 + 1 + 1 < 2 * t
      · rw [Nat.mod_eq_of_lt hlt2] at hval; omega
      · rw [show e.1.1 + 1 + 1 = 2 * t by omega, Nat.mod_self] at hval; omega
    · rw [show e.1.1 + 1 = 2 * t by omega, Nat.mod_self, Nat.zero_add,
        Nat.mod_eq_of_lt (by omega)] at hval
      omega

private theorem forward_walkVertex_of_step1 {t Δ : ℕ} (ht2 : 2 ≤ t)
    {p : (altCycleGraph t Δ).Walk ⟨0, by omega⟩ (antipodalVertex t (by omega))}
    (hp : p.length = t)
    (h1 : (walkVertex p ⟨1, by rw [hp]; omega⟩).1 = 1) :
    ∀ (k : ℕ) (hk : k ≤ t),
      (walkVertex p ⟨k, by rw [hp]; omega⟩).1 = k := by
  intro k
  induction k with
  | zero =>
    intro _
    rw [walkVertex_congr p (show (⟨0, by rw [hp]; omega⟩ : Fin (p.length + 1)).1 = (0 : Fin _).1
      from rfl), walkVertex_zero]
  | succ k ih =>
    intro hk
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · exact h1
    · have ihk := ih (by omega)
      have hlink := isLink_walkEdge p ⟨k, by rw [hp]; omega⟩
      have ha_eq : walkVertex p (⟨k, by rw [hp]; omega⟩ : Fin p.length).castSucc =
          walkVertex p ⟨k, by rw [hp]; omega⟩ := walkVertex_congr p rfl
      have hb_eq : walkVertex p (⟨k, by rw [hp]; omega⟩ : Fin p.length).succ =
          walkVertex p ⟨k + 1, by rw [hp]; omega⟩ := walkVertex_congr p rfl
      rw [ha_eq, hb_eq] at hlink
      have hcirc := circDist_walkVertex_eq (by omega) hp ⟨k + 1, by rw [hp]; omega⟩
      rw [altCycleGraph_isLink_iff] at hlink
      rcases hlink with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · have hv := congrArg Fin.val (hb.trans (congrArg cycleNext ha.symm))
        rw [cycleNext_val, ihk, Nat.mod_eq_of_lt (by omega)] at hv
        exact hv
      · exfalso
        have hv := congrArg Fin.val (ha.trans (congrArg cycleNext hb.symm))
        rw [cycleNext_val, ihk] at hv
        set w := (walkVertex p ⟨k + 1, by rw [hp]; omega⟩).1
        have hwlt : w < 2 * t := (walkVertex p ⟨k + 1, by rw [hp]; omega⟩).2
        have hw_cases : w + 1 = k := by
          by_cases hlt : w + 1 < 2 * t
          · rw [Nat.mod_eq_of_lt hlt] at hv; omega
          · rw [show w + 1 = 2 * t by omega, Nat.mod_self] at hv; omega
        have hmin : min w (2 * t - w) = k + 1 := hcirc
        omega

private theorem backward_walkVertex_of_step1 {t Δ : ℕ} (ht2 : 2 ≤ t)
    {p : (altCycleGraph t Δ).Walk ⟨0, by omega⟩ (antipodalVertex t (by omega))}
    (hp : p.length = t)
    (h1 : (walkVertex p ⟨1, by rw [hp]; omega⟩).1 = 2 * t - 1) :
    ∀ (k : ℕ) (hk : k ≤ t),
      (walkVertex p ⟨k, by rw [hp]; omega⟩).1 = bwdIdx t k := by
  intro k
  induction k with
  | zero =>
    intro _
    rw [walkVertex_congr p (show (⟨0, by rw [hp]; omega⟩ : Fin (p.length + 1)).1 = (0 : Fin _).1
      from rfl), walkVertex_zero]
    simp [bwdIdx]
  | succ k ih =>
    intro hk
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · simpa [bwdIdx] using h1
    · have ihk := ih (by omega)
      have hbwd : bwdIdx t k = 2 * t - k :=
        ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))
      rw [hbwd] at ihk
      have hlink := isLink_walkEdge p ⟨k, by rw [hp]; omega⟩
      have ha_eq : walkVertex p (⟨k, by rw [hp]; omega⟩ : Fin p.length).castSucc =
          walkVertex p ⟨k, by rw [hp]; omega⟩ := walkVertex_congr p rfl
      have hb_eq : walkVertex p (⟨k, by rw [hp]; omega⟩ : Fin p.length).succ =
          walkVertex p ⟨k + 1, by rw [hp]; omega⟩ := walkVertex_congr p rfl
      rw [ha_eq, hb_eq] at hlink
      have hcirc := circDist_walkVertex_eq (by omega) hp ⟨k + 1, by rw [hp]; omega⟩
      have hbwd1 : bwdIdx t (k + 1) = 2 * t - (k + 1) :=
        ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero k))
      rw [hbwd1]
      set w := (walkVertex p ⟨k + 1, by rw [hp]; omega⟩).1
      have hwlt : w < 2 * t := (walkVertex p ⟨k + 1, by rw [hp]; omega⟩).2
      have hmin : min w (2 * t - w) = k + 1 := hcirc
      rw [altCycleGraph_isLink_iff] at hlink
      rcases hlink with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exfalso
        have hv := congrArg Fin.val (hb.trans (congrArg cycleNext ha.symm))
        rw [cycleNext_val, ihk] at hv
        by_cases hk1 : k = 1
        · subst hk1
          rw [show 2 * t - 1 + 1 = 2 * t by omega, Nat.mod_self] at hv
          omega
        · rw [Nat.mod_eq_of_lt (show 2 * t - k + 1 < 2 * t by omega)] at hv
          omega
      · have hv := congrArg Fin.val (ha.trans (congrArg cycleNext hb.symm))
        rw [cycleNext_val, ihk] at hv
        by_cases hlt : w + 1 < 2 * t
        · rw [Nat.mod_eq_of_lt hlt] at hv; omega
        · rw [show w + 1 = 2 * t by omega, Nat.mod_self] at hv; omega

private theorem fin_cast_heq {n m : ℕ} (h : n = m) (x : Fin n) : x ≍ x.cast h := by
  subst h; rfl

private noncomputable def altCycleGeodesicEquiv (t Δ : ℕ) (ht : 1 ≤ t) (hΔ : 2 ≤ Δ) :
    ((∀ j : Fin t, Fin (altStepMult Δ (fwdIdx j))) ⊕
        (∀ j : Fin t, Fin (altStepMult Δ (bwdEdgeIdx j)))) ≃
      {p : (altCycleGraph t Δ).Walk ⟨0, by omega⟩ (antipodalVertex t ht) | p.IsGeodesic} := by
  classical
  have hdist := dist_altCycleGraph_zero_antipodal t Δ ht hΔ
  let f :
      ((∀ j : Fin t, Fin (altStepMult Δ (fwdIdx j))) ⊕
          (∀ j : Fin t, Fin (altStepMult Δ (bwdEdgeIdx j)))) →
        {p : (altCycleGraph t Δ).Walk ⟨0, by omega⟩ (antipodalVertex t ht) | p.IsGeodesic}
    | Sum.inl r => ⟨forwardGeodesic t Δ ht r, by
        rw [Set.mem_ofPred_eq, Graph.Walk.isGeodesic_iff]
        exact ⟨by simp, (length_forwardGeodesic t Δ ht r).trans hdist.symm⟩⟩
    | Sum.inr s => ⟨backwardGeodesic t Δ ht s, by
        rw [Set.mem_ofPred_eq, Graph.Walk.isGeodesic_iff]
        exact ⟨by simp, (length_backwardGeodesic t Δ ht s).trans hdist.symm⟩⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro x y hxy
    have hwalk := congrArg (fun z ↦ z.1.edges) hxy
    rcases x with r1 | s1 <;> rcases y with r2 | s2
    · congr 1
      funext j
      dsimp only [f] at hwalk
      rw [edges_forwardGeodesic, edges_forwardGeodesic] at hwalk
      have he := congrArg (fun l : List _ ↦ l[j.1]?) hwalk
      simp only [List.getElem?_ofFn, j.2, ↓reduceDIte, Option.some.injEq] at he
      simpa only [Fin.eta] using eq_of_heq (Sigma.mk.inj_iff.mp he).2
    · exfalso
      dsimp only [f] at hwalk
      rw [edges_forwardGeodesic, edges_backwardGeodesic] at hwalk
      have h0t : 0 < t := by omega
      have he := congrArg (fun l : List _ ↦ l[0]?) hwalk
      simp only [List.getElem?_ofFn, h0t, ↓reduceDIte, Option.some.injEq] at he
      have hfst := congrArg (fun e ↦ e.1.1) he
      simp [fwdIdx, bwdEdgeIdx] at hfst
      omega
    · exfalso
      dsimp only [f] at hwalk
      rw [edges_backwardGeodesic, edges_forwardGeodesic] at hwalk
      have h0t : 0 < t := by omega
      have he := congrArg (fun l : List _ ↦ l[0]?) hwalk
      simp only [List.getElem?_ofFn, h0t, ↓reduceDIte, Option.some.injEq] at he
      have hfst := congrArg (fun e ↦ e.1.1) he
      simp [fwdIdx, bwdEdgeIdx] at hfst
      omega
    · congr 1
      funext j
      dsimp only [f] at hwalk
      rw [edges_backwardGeodesic, edges_backwardGeodesic] at hwalk
      have he := congrArg (fun l : List _ ↦ l[j.1]?) hwalk
      simp only [List.getElem?_ofFn, j.2, ↓reduceDIte, Option.some.injEq] at he
      simpa only [Fin.eta] using eq_of_heq (Sigma.mk.inj_iff.mp he).2
  · rintro ⟨p, hp⟩
    have hlen : p.length = t := hp.length_eq_dist.trans hdist
    have hlink0 := isLink_walkEdge p ⟨0, by rw [hlen]; omega⟩
    rw [altCycleGraph_isLink_iff] at hlink0
    have hv0 : walkVertex p (⟨0, by rw [hlen]; omega⟩ : Fin p.length).castSucc = ⟨0, by omega⟩ := by
      rw [walkVertex_congr p (show (⟨0, by rw [hlen]; omega⟩ : Fin p.length).castSucc.1 =
        (0 : Fin (p.length + 1)).1 from rfl), walkVertex_zero]
    rw [hv0] at hlink0
    rcases Nat.eq_or_lt_of_le ht with rfl | ht2
    · rcases hlink0 with ⟨h0, _⟩ | ⟨h0, _⟩
      · have he0 : (walkEdge p ⟨0, by rw [hlen]; omega⟩).1 = fwdIdx ⟨0, ht⟩ := by
          ext; simp [fwdIdx, ← h0]
        let r : ∀ j : Fin 1, Fin (altStepMult Δ (fwdIdx j)) :=
          fun j ↦ Fin.cast (congrArg (altStepMult Δ) (he0.trans (congrArg fwdIdx (by ext; simp))))
            (walkEdge p ⟨0, by rw [hlen]; omega⟩).2
        refine ⟨Sum.inl r, Subtype.ext (Graph.Walk.ext_edges ?_)⟩
        rw [edges_forwardGeodesic]
        refine List.ext_getElem (by rw [List.length_ofFn, Graph.Walk.length_edges, hlen]) ?_
        intro n hn1 hn2
        have hn0 : n = 0 := by rw [List.length_ofFn] at hn1; omega
        subst hn0
        simp only [List.getElem_ofFn]
        rw [← walkEdge_def p ⟨0, by rw [hlen]; exact hn1⟩]
        refine (Sigma.ext he0 ?_).symm
        exact fin_cast_heq (congrArg (altStepMult Δ) he0) _
      · have he0 : (walkEdge p ⟨0, by rw [hlen]; omega⟩).1 = bwdEdgeIdx ⟨0, ht⟩ := by
          have hcyc := (cycleNext_eq_iff_eq_cyclePrev _ _).mp h0.symm
          ext
          rw [hcyc, cyclePrev_val]
          simp [bwdEdgeIdx]
        let s : ∀ j : Fin 1, Fin (altStepMult Δ (bwdEdgeIdx j)) :=
          fun j ↦ Fin.cast (congrArg (altStepMult Δ)
            (he0.trans (congrArg bwdEdgeIdx (by ext; simp))))
            (walkEdge p ⟨0, by rw [hlen]; omega⟩).2
        refine ⟨Sum.inr s, Subtype.ext (Graph.Walk.ext_edges ?_)⟩
        rw [edges_backwardGeodesic]
        refine List.ext_getElem (by rw [List.length_ofFn, Graph.Walk.length_edges, hlen]) ?_
        intro n hn1 hn2
        have hn0 : n = 0 := by rw [List.length_ofFn] at hn1; omega
        subst hn0
        simp only [List.getElem_ofFn]
        rw [← walkEdge_def p ⟨0, by rw [hlen]; exact hn1⟩]
        refine (Sigma.ext he0 ?_).symm
        exact fin_cast_heq (congrArg (altStepMult Δ) he0) _
    · rcases hlink0 with ⟨h0, h1⟩ | ⟨h0, h1⟩
      · have hv1 : (walkVertex p ⟨1, by rw [hlen]; omega⟩).1 = 1 := by
          have hv := congrArg Fin.val
            ((walkVertex_congr p (show (⟨1, by rw [hlen]; omega⟩ : Fin (p.length + 1)).1 =
              (⟨0, by rw [hlen]; omega⟩ : Fin p.length).succ.1 from rfl)).trans h1)
          rw [cycleNext_val, ← h0] at hv
          simpa [Nat.mod_eq_of_lt (by omega : 1 < 2 * t)] using hv
        have hv_all := forward_walkVertex_of_step1 ht2 hlen hv1
        have he_all : ∀ j : Fin t, (walkEdge p (j.cast hlen.symm)).1 = fwdIdx j := by
          intro j
          have hj := j.2
          have hlj := isLink_walkEdge p (j.cast hlen.symm)
          have ha_eq : walkVertex p (j.cast hlen.symm).castSucc = fwdIdx j := by
            ext
            rw [walkVertex_congr p (show (j.cast hlen.symm).castSucc.1 =
              (⟨j.1, by rw [hlen]; omega⟩ : Fin (p.length + 1)).1 from rfl),
              hv_all j.1 (by omega)]
            rfl
          have hb_eq : walkVertex p (j.cast hlen.symm).succ = cycleNext (fwdIdx j) := by
            ext
            rw [cycleNext_val, walkVertex_congr p (show (j.cast hlen.symm).succ.1 =
              (⟨j.1 + 1, by rw [hlen]; omega⟩ : Fin (p.length + 1)).1 from rfl),
              hv_all (j.1 + 1) (by omega)]
            simp [fwdIdx, Nat.mod_eq_of_lt (by omega : j.1 + 1 < 2 * t)]
          rw [ha_eq, hb_eq] at hlj
          exact isLink_cycleNext_inv ht2 rfl hlj
        let r : ∀ j : Fin t, Fin (altStepMult Δ (fwdIdx j)) :=
          fun j ↦ Fin.cast (congrArg (altStepMult Δ) (he_all j))
            (walkEdge p (j.cast hlen.symm)).2
        refine ⟨Sum.inl r, Subtype.ext (Graph.Walk.ext_edges ?_)⟩
        rw [edges_forwardGeodesic]
        refine List.ext_getElem (by rw [List.length_ofFn, Graph.Walk.length_edges, hlen]) ?_
        intro n hn1 hn2
        rw [List.length_ofFn] at hn1
        simp only [List.getElem_ofFn]
        rw [← walkEdge_def p ⟨n, by rw [hlen]; exact hn1⟩]
        refine (Sigma.ext (he_all ⟨n, hn1⟩) ?_).symm
        exact fin_cast_heq (congrArg (altStepMult Δ) (he_all ⟨n, hn1⟩)) _
      · have hv1 : (walkVertex p ⟨1, by rw [hlen]; omega⟩).1 = 2 * t - 1 := by
          have hcyc := (cycleNext_eq_iff_eq_cyclePrev _ _).mp h0.symm
          have hv := congrArg Fin.val
            ((walkVertex_congr p (show (⟨1, by rw [hlen]; omega⟩ : Fin (p.length + 1)).1 =
              (⟨0, by rw [hlen]; omega⟩ : Fin p.length).succ.1 from rfl)).trans (h1.trans hcyc))
          rw [cyclePrev_val] at hv
          simpa [Nat.mod_eq_of_lt (show 2 * t - 1 < 2 * t by omega)] using hv
        have hv_all := backward_walkVertex_of_step1 ht2 hlen hv1
        have he_all : ∀ j : Fin t, (walkEdge p (j.cast hlen.symm)).1 = bwdEdgeIdx j := by
          intro j
          have hj := j.2
          have hlj := isLink_walkEdge p (j.cast hlen.symm)
          have ha_eq : walkVertex p (j.cast hlen.symm).succ = bwdEdgeIdx j := by
            ext
            rw [walkVertex_congr p (show (j.cast hlen.symm).succ.1 =
              (⟨j.1 + 1, by rw [hlen]; omega⟩ : Fin (p.length + 1)).1 from rfl),
              hv_all (j.1 + 1) (by omega)]
            simp [bwdIdx, bwdEdgeIdx]
          have hb_eq : walkVertex p (j.cast hlen.symm).castSucc = cycleNext (bwdEdgeIdx j) := by
            ext
            rw [cycleNext_val, walkVertex_congr p (show (j.cast hlen.symm).castSucc.1 =
              (⟨j.1, by rw [hlen]; omega⟩ : Fin (p.length + 1)).1 from rfl),
              hv_all j.1 (by omega)]
            simp only [bwdEdgeIdx, bwdIdx]
            by_cases hj0 : j.1 = 0
            · rw [hj0]; simp [show 2 * t - 1 + 1 = 2 * t by omega]
            · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hj0),
                Nat.mod_eq_of_lt (by omega)]
              omega
          rw [hb_eq, ha_eq] at hlj
          exact isLink_cycleNext_inv ht2 rfl hlj.symm
        let s : ∀ j : Fin t, Fin (altStepMult Δ (bwdEdgeIdx j)) :=
          fun j ↦ Fin.cast (congrArg (altStepMult Δ) (he_all j))
            (walkEdge p (j.cast hlen.symm)).2
        refine ⟨Sum.inr s, Subtype.ext (Graph.Walk.ext_edges ?_)⟩
        rw [edges_backwardGeodesic]
        refine List.ext_getElem (by rw [List.length_ofFn, Graph.Walk.length_edges, hlen]) ?_
        intro n hn1 hn2
        rw [List.length_ofFn] at hn1
        simp only [List.getElem_ofFn]
        rw [← walkEdge_def p ⟨n, by rw [hlen]; exact hn1⟩]
        refine (Sigma.ext (he_all ⟨n, hn1⟩) ?_).symm
        exact fin_cast_heq (congrArg (altStepMult Δ) (he_all ⟨n, hn1⟩)) _

private theorem prod_altStep_fwd (Δ : ℕ) : ∀ n : ℕ,
    (∏ j : Fin n, (if Even j.1 then Δ / 2 else (Δ + 1) / 2)) =
      (if Even n then 1 else Δ / 2) * (floorCeilProd Δ) ^ (n / 2)
  | 0 => by simp
  | 1 => by simp [floorCeilProd_def]
  | n + 2 => by
      have ih := prod_altStep_fwd Δ n
      rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih]
      have hpair :
          (if Even n then Δ / 2 else (Δ + 1) / 2) *
            (if Even (n + 1) then Δ / 2 else (Δ + 1) / 2) = floorCeilProd Δ := by
        rw [floorCeilProd_def]
        by_cases hn : Even n
        · have hn1 : ¬ Even (n + 1) := by
            rintro ⟨k, hk⟩; rcases hn with ⟨m, hm⟩; omega
          simp [hn, hn1]
        · have hn1 : Even (n + 1) := by
            rcases Nat.not_even_iff_odd.mp hn with ⟨k, hk⟩
            exact ⟨k + 1, by omega⟩
          simp [hn, hn1, mul_comm]
      have hev : Even (n + 2) ↔ Even n := by
        constructor <;> rintro ⟨k, hk⟩
        · exact ⟨k - 1, by omega⟩
        · exact ⟨k + 1, by omega⟩
      have hdiv : (n + 2) / 2 = n / 2 + 1 := by omega
      rw [mul_assoc, hpair, hdiv, pow_succ]
      simp only [hev]
      ring

private theorem prod_altStep_bwd (Δ : ℕ) : ∀ n : ℕ,
    (∏ j : Fin n, (if ¬ Even j.1 then Δ / 2 else (Δ + 1) / 2)) =
      (if Even n then 1 else (Δ + 1) / 2) * (floorCeilProd Δ) ^ (n / 2)
  | 0 => by simp
  | 1 => by simp [floorCeilProd_def]
  | n + 2 => by
      have ih := prod_altStep_bwd Δ n
      rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih]
      have hpair :
          (if ¬ Even n then Δ / 2 else (Δ + 1) / 2) *
            (if ¬ Even (n + 1) then Δ / 2 else (Δ + 1) / 2) = floorCeilProd Δ := by
        rw [floorCeilProd_def]
        by_cases hn : Even n
        · have hn1 : ¬ Even (n + 1) := by
            rintro ⟨k, hk⟩; rcases hn with ⟨m, hm⟩; omega
          simp [hn, hn1, mul_comm]
        · have hn1 : Even (n + 1) := by
            rcases Nat.not_even_iff_odd.mp hn with ⟨k, hk⟩
            exact ⟨k + 1, by omega⟩
          simp [hn, hn1]
      have hev : Even (n + 2) ↔ Even n := by
        constructor <;> rintro ⟨k, hk⟩
        · exact ⟨k - 1, by omega⟩
        · exact ⟨k + 1, by omega⟩
      have hdiv : (n + 2) / 2 = n / 2 + 1 := by omega
      rw [mul_assoc, hpair, hdiv, pow_succ]
      simp only [hev]
      ring

private theorem shortestPathCount_altCycleGraph_formula (t Δ : ℕ) (ht : 1 ≤ t) (hΔ : 2 ≤ Δ) :
    shortestPathCount (altCycleGraph t Δ) ⟨0, by omega⟩ (antipodalVertex t ht) =
      ((if Even t then 1 else Δ / 2) + (if Even t then 1 else (Δ + 1) / 2)) *
        (floorCeilProd Δ) ^ (t / 2) := by
  rw [shortestPathCount_def, shortestPathSet_def, ← Nat.card_coe_set_eq,
    ← Nat.card_congr (altCycleGeodesicEquiv t Δ ht hΔ), Nat.card_eq_fintype_card,
    Fintype.card_sum, Fintype.card_pi, Fintype.card_pi]
  simp only [Fintype.card_fin, altStepMult_def, fwdIdx, bwdEdgeIdx]
  have hbwd :
      (∏ j : Fin t, (if Even (2 * t - (j.1 + 1)) then Δ / 2 else (Δ + 1) / 2)) =
        ∏ j : Fin t, (if ¬ Even j.1 then Δ / 2 else (Δ + 1) / 2) := by
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hpar : Even (2 * t - (j.1 + 1)) ↔ ¬ Even j.1 := by
      have hj : j.1 + 1 ≤ 2 * t := by have := j.2; omega
      constructor
      · rintro ⟨k, hk⟩ ⟨m, hm⟩; omega
      · intro hnot
        rcases Nat.not_even_iff_odd.mp hnot with ⟨m, hm⟩
        exact ⟨t - (m + 1), by omega⟩
    simp [hpar]
  rw [hbwd, prod_altStep_fwd, prod_altStep_bwd]
  ring

/-- For even `t ≥ 1` and `2 ≤ Δ`, `C_{2t, Δ}` has exactly `2 * (floorCeilProd Δ) ^ (t / 2)`
shortest antipodal paths. -/
theorem shortestPathCount_altCycleGraph_even_t (t Δ : ℕ) (ht : 1 ≤ t) (hΔ : 2 ≤ Δ)
    (heven : Even t) :
    shortestPathCount (altCycleGraph t Δ) ⟨0, by omega⟩ (antipodalVertex t ht) =
      2 * (floorCeilProd Δ) ^ (t / 2) := by
  rw [shortestPathCount_altCycleGraph_formula t Δ ht hΔ]
  simp only [ite_eq_left_iff.mpr (fun h ↦ absurd heven h)]

/-- For odd `t ≥ 1` and `2 ≤ Δ`, `C_{2t, Δ}` has exactly
`Δ * (floorCeilProd Δ) ^ ((t - 1) / 2)` shortest antipodal paths. -/
theorem shortestPathCount_altCycleGraph_odd_t (t Δ : ℕ) (ht : 1 ≤ t) (hΔ : 2 ≤ Δ)
    (hodd : Odd t) :
    shortestPathCount (altCycleGraph t Δ) ⟨0, by omega⟩ (antipodalVertex t ht) =
      Δ * (floorCeilProd Δ) ^ ((t - 1) / 2) := by
  have hnot : ¬ Even t := Nat.not_even_iff_odd.mpr hodd
  rw [shortestPathCount_altCycleGraph_formula t Δ ht hΔ]
  simp only [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot)]
  have hsum : Δ / 2 + (Δ + 1) / 2 = Δ := by omega
  have hdiv : t / 2 = (t - 1) / 2 := by rcases hodd with ⟨m, rfl⟩; omega
  rw [hsum, hdiv]

/-- `C_{2t, Δ}` attains the bound of Theorem 1 whenever `Δ` is even or `t` is odd. -/
theorem theorem1Bound_attained_of_even_delta_or_odd_dist (t Δ : ℕ) (ht : 1 ≤ t) (hΔ : 2 ≤ Δ)
    (h : Even Δ ∨ Odd t) :
    (shortestPathCount (altCycleGraph t Δ) ⟨0, by omega⟩ (antipodalVertex t ht) : ℝ) =
      theorem1Bound Δ t := by
  rw [theorem1Bound_def]
  rcases h with hΔeven | htodd
  · rcases Nat.even_or_odd t with hteven | htodd
    · rw [shortestPathCount_altCycleGraph_even_t t Δ ht hΔ hteven]
      rcases hΔeven with ⟨k, rfl⟩
      have hk : 1 ≤ k := by omega
      have hfc : floorCeilProd (k + k) = k * k := by
        rw [← two_mul]; exact floorCeilProd_two_mul k
      rw [hfc]
      rcases hteven with ⟨m, rfl⟩
      have hm : 1 ≤ m := by omega
      have hdiv : (m + m) / 2 = m := by omega
      rw [hdiv]
      push_cast
      have hkr : (0 : ℝ) < (k : ℝ) := by positivity
      have hrhs : ((k : ℝ) * (k : ℝ)) ^ (((m : ℝ) + (m : ℝ) - 1) / 2) =
          (k : ℝ) ^ (2 * m - 1) := by
        rw [show (k : ℝ) * (k : ℝ) = (k : ℝ) ^ (2 : ℕ) by ring,
          ← Real.rpow_natCast (k : ℝ) 2, ← Real.rpow_mul hkr.le]
        have hexp : ((2 : ℕ) : ℝ) * (((m : ℝ) + (m : ℝ) - 1) / 2) = ((2 * m - 1 : ℕ) : ℝ) := by
          rw [Nat.cast_sub (by omega)]
          push_cast; ring
        rw [hexp, Real.rpow_natCast]
      rw [hrhs]
      have hpow : (k : ℝ) * (k : ℝ) ^ (2 * m - 1) = (k : ℝ) ^ (2 * m) := by
        conv_lhs => lhs; rw [← pow_one (k : ℝ)]
        rw [← pow_add, show 1 + (2 * m - 1) = 2 * m by omega]
      calc (2 : ℝ) * ((k : ℝ) * (k : ℝ)) ^ m
          = 2 * ((k : ℝ) ^ 2) ^ m := by ring
        _ = 2 * (k : ℝ) ^ (2 * m) := by rw [← pow_mul]
        _ = ((k : ℝ) + (k : ℝ)) * (k : ℝ) ^ (2 * m - 1) := by rw [← hpow]; ring
    · rw [shortestPathCount_altCycleGraph_odd_t t Δ ht hΔ htodd]
      rcases htodd with ⟨m, rfl⟩
      have hsub : (2 * m + 1 - 1) / 2 = m := by omega
      rw [hsub]; push_cast
      rw [show (2 * (m : ℝ) + 1 - 1) / 2 = (m : ℝ) by ring, Real.rpow_natCast]
  · rw [shortestPathCount_altCycleGraph_odd_t t Δ ht hΔ htodd]
    rcases htodd with ⟨m, rfl⟩
    have hsub : (2 * m + 1 - 1) / 2 = m := by omega
    rw [hsub]; push_cast
    rw [show (2 * (m : ℝ) + 1 - 1) / 2 = (m : ℝ) by ring, Real.rpow_natCast]

/-- When `Δ` is odd and `t` is even (`1 ≤ t`, `2 ≤ Δ`), `C_{2t, Δ}` has
`2 * (floorCeilProd Δ) ^ (t / 2)` shortest antipodal paths, strictly fewer than
`theorem1Bound Δ t`. -/
theorem altCycleGraph_odd_delta_even_t_count (t Δ : ℕ) (ht : 1 ≤ t) (hΔ : 2 ≤ Δ)
    (hΔodd : Odd Δ) (hteven : Even t) :
    (shortestPathCount (altCycleGraph t Δ) ⟨0, by omega⟩ (antipodalVertex t ht) : ℝ) =
        2 * (floorCeilProd Δ : ℝ) ^ ((t : ℝ) / 2) ∧
      (shortestPathCount (altCycleGraph t Δ) ⟨0, by omega⟩ (antipodalVertex t ht) : ℝ) <
        theorem1Bound Δ t := by
  rw [shortestPathCount_altCycleGraph_even_t t Δ ht hΔ hteven]
  rcases hteven with ⟨m, rfl⟩
  have hm : 1 ≤ m := by omega
  have hdiv : (m + m) / 2 = m := by omega
  rw [hdiv]
  have heq : ((2 * (floorCeilProd Δ) ^ m : ℕ) : ℝ) =
      2 * (floorCeilProd Δ : ℝ) ^ (((m + m : ℕ) : ℝ) / 2) := by
    rw [show (((m + m : ℕ) : ℝ) / 2) = (m : ℝ) by push_cast; ring, Real.rpow_natCast]
    push_cast; rfl
  refine ⟨heq, ?_⟩
  rw [heq, theorem1Bound_def]
  rcases hΔodd with ⟨k, rfl⟩
  have hk : 1 ≤ k := by omega
  rw [floorCeilProd_two_mul_add_one k]
  set F : ℝ := ((k * (k + 1) : ℕ) : ℝ)
  have hFpos : 0 < F := by dsimp [F]; positivity
  have hsplit : (((m + m : ℕ) : ℝ) / 2) = (1 / 2 : ℝ) + (((m + m : ℕ) : ℝ) - 1) / 2 := by
    push_cast; ring
  rw [hsplit, Real.rpow_add hFpos, ← mul_assoc]
  refine mul_lt_mul_of_pos_right ?_ (Real.rpow_pos_of_pos hFpos _)
  rw [← Real.sqrt_eq_rpow]
  have hlt : 4 * F < (((2 * k + 1 : ℕ) : ℝ)) ^ 2 := by dsimp [F]; push_cast; nlinarith
  have hsq : (2 * Real.sqrt F) ^ 2 < (((2 * k + 1 : ℕ) : ℝ)) ^ 2 := by
    calc (2 * Real.sqrt F) ^ 2 = 4 * (Real.sqrt F) ^ 2 := by ring
      _ = 4 * F := by rw [Real.sq_sqrt hFpos.le]
      _ < (((2 * k + 1 : ℕ) : ℝ)) ^ 2 := hlt
  nlinarith [Real.sqrt_nonneg F]

end AltCycleCounting

section ConjectureOne

/-- Conjecture 2 of Benjamini–Tzalik (`arXiv:2311.10014`): when `Δ` is odd and `t` is even,
any multigraph of maximum degree `≤ Δ` has at most `2 * (⌊Δ/2⌋ * ⌈Δ/2⌉)^(t/2)` shortest walks
between any two reachable vertices at distance `t`. -/
def OddDeltaEvenTConjecture.{w, z} : Prop :=
  ∀ {α : Type w} {β : Type z} (G : Graph α β) (Δ t : ℕ) (x y : α),
    Odd Δ → Even t → (∀ v ∈ V(G), G.eDegree v ≤ (Δ : ℕ∞)) →
    G.Reachable x y → G.dist x y = t →
    shortestPathCount G x y ≤ 2 * (floorCeilProd Δ) ^ (t / 2)

/-- Definitional unfolding of `OddDeltaEvenTConjecture`. -/
theorem oddDeltaEvenTConjecture_def :
    OddDeltaEvenTConjecture.{u, v} =
      ∀ {α : Type u} {β : Type v} (G : Graph α β) (Δ t : ℕ) (x y : α),
        Odd Δ → Even t → (∀ v ∈ V(G), G.eDegree v ≤ (Δ : ℕ∞)) →
        G.Reachable x y → G.dist x y = t →
        shortestPathCount G x y ≤ 2 * (floorCeilProd Δ) ^ (t / 2) := (rfl)

/-- Characterization of `OddDeltaEvenTConjecture`. -/
@[simp]
theorem oddDeltaEvenTConjecture_iff :
    OddDeltaEvenTConjecture.{u, v} ↔
      ∀ {α : Type u} {β : Type v} (G : Graph α β) (Δ t : ℕ) (x y : α),
        Odd Δ → Even t → (∀ v ∈ V(G), G.eDegree v ≤ (Δ : ℕ∞)) →
        G.Reachable x y → G.dist x y = t →
        shortestPathCount G x y ≤ 2 * (floorCeilProd Δ) ^ (t / 2) := Iff.rfl

/-- Real-exponent characterization of `OddDeltaEvenTConjecture`. -/
theorem oddDeltaEvenTConjecture_iff_real :
    OddDeltaEvenTConjecture.{u, v} ↔
      ∀ {α : Type u} {β : Type v} (G : Graph α β) (Δ t : ℕ) (x y : α),
        Odd Δ → Even t → (∀ v ∈ V(G), G.eDegree v ≤ (Δ : ℕ∞)) →
        G.Reachable x y → G.dist x y = t →
        (shortestPathCount G x y : ℝ) ≤ 2 * (floorCeilProd Δ : ℝ) ^ ((t : ℝ) / 2) := by
  rw [oddDeltaEvenTConjecture_iff]
  constructor <;> intro h α β G Δ t x y hΔ ht hdeg hr hdist
  · have hnat := h G Δ t x y hΔ ht hdeg hr hdist
    rcases ht with ⟨m, rfl⟩
    have hdiv : (m + m) / 2 = m := by omega
    rw [hdiv] at hnat
    rw [show (((m + m : ℕ) : ℝ) / 2) = (m : ℝ) by push_cast; ring, Real.rpow_natCast]
    exact_mod_cast hnat
  · have hreal := h G Δ t x y hΔ ht hdeg hr hdist
    rcases ht with ⟨m, rfl⟩
    have hdiv : (m + m) / 2 = m := by omega
    rw [hdiv]
    rw [show (((m + m : ℕ) : ℝ) / 2) = (m : ℝ) by push_cast; ring, Real.rpow_natCast] at hreal
    exact_mod_cast hreal

/-- At distance `t = 0`, `shortestPathCount G x y ≤ 1 ≤ 2 * (floorCeilProd Δ)^0`. -/
theorem counting_shortest_paths_dist_zero {α : Type u} {β : Type v}
    (G : Graph α β) (Δ : ℕ) {x y : α} (hr : G.Reachable x y) (ht : G.dist x y = 0) :
    shortestPathCount G x y ≤ 2 * (floorCeilProd Δ) ^ (0 / 2) := by
  obtain rfl : x = y := hr.dist_eq_zero_iff.mp ht
  have hsub : shortestPathSet G x x ⊆ ({Graph.Walk.nil} : Set (G.Walk x x)) := by
    intro p hp
    rw [mem_shortestPathSet_iff] at hp
    have hlen : p.length = 0 := hp.length_eq_dist.trans ht
    rw [Set.mem_singleton_iff, Graph.Walk.eq_nil_iff_nil, ← Graph.Walk.length_eq_zero_iff]
    exact hlen
  have hle : shortestPathCount G x x ≤ ({Graph.Walk.nil} : Set (G.Walk x x)).ncard := by
    rw [shortestPathCount_def]
    exact Set.ncard_le_ncard hsub (Set.finite_singleton _)
  rw [Set.ncard_singleton] at hle
  simpa using hle.trans (by omega)

private theorem finset_sum_ncard_le_of_disjoint {α : Type u} {β : Type v}
    (S : Finset α) (f : α → Set β) (T : Set β) (hT : T.Finite)
    (hsub : ∀ v ∈ S, f v ⊆ T)
    (hdisj : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → Disjoint (f u) (f v)) :
    ∑ v ∈ S, (f v).ncard ≤ T.ncard := by
  classical
  have hunion_sub : (⋃ v ∈ S, f v) ⊆ T := by
    intro e he
    simp only [Set.mem_iUnion, exists_prop] at he
    rcases he with ⟨v, hv, hev⟩
    exact hsub v hv hev
  suffices hcard : ∑ v ∈ S, (f v).ncard = (⋃ v ∈ S, f v).ncard by
    rw [hcard]
    exact Set.ncard_le_ncard hunion_sub hT
  clear hunion_sub
  induction S using Finset.induction with
  | empty => simp
  | @insert a S ha ih =>
    have hdisj_a : Disjoint (f a) (⋃ v ∈ S, f v) := by
      rw [Set.disjoint_left]
      intro e hea heS
      simp only [Set.mem_iUnion, exists_prop] at heS
      rcases heS with ⟨v, hv, hev⟩
      have hne : a ≠ v := fun heq ↦ ha (heq ▸ hv)
      exact (hdisj a (Finset.mem_insert_self a S) v
        (Finset.mem_insert_of_mem hv) hne).notMem_of_mem_left hea hev
    have hsub' : ∀ v ∈ S, f v ⊆ T := fun v hv ↦ hsub v (Finset.mem_insert_of_mem hv)
    have hdisj' : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → Disjoint (f u) (f v) :=
      fun u hu v hv hne ↦ hdisj u (Finset.mem_insert_of_mem hu)
        v (Finset.mem_insert_of_mem hv) hne
    have hfin_a : (f a).Finite := hT.subset (hsub a (Finset.mem_insert_self a S))
    have hfin_S : (⋃ v ∈ S, f v).Finite := by
      refine hT.subset fun e he ↦ ?_
      simp only [Set.mem_iUnion, exists_prop] at he
      rcases he with ⟨v, hv, hev⟩
      exact hsub' v hv hev
    have hunion : (⋃ v ∈ insert a S, f v) = f a ∪ ⋃ v ∈ S, f v := by
      ext e
      simp
    rw [Finset.sum_insert ha, ih hsub' hdisj', hunion,
      ← Set.ncard_union_eq hdisj_a hfin_a hfin_S]

private theorem sum_mul_le_two_mul_floorCeilProd_odd {α : Type u}
    (S : Finset α) (a b : α → ℕ) (k : ℕ)
    (ha : ∑ v ∈ S, a v ≤ 2 * k + 1)
    (hb : ∑ v ∈ S, b v ≤ 2 * k + 1)
    (hab : ∀ v ∈ S, a v + b v ≤ 2 * k + 1) :
    ∑ v ∈ S, a v * b v ≤ 2 * (k * (k + 1)) := by
  classical
  by_cases hle : ∀ v ∈ S, a v ≤ k
  · calc ∑ v ∈ S, a v * b v
        ≤ ∑ v ∈ S, k * b v := by
          refine Finset.sum_le_sum fun v hv ↦ Nat.mul_le_mul_right _ (hle v hv)
      _ = k * ∑ v ∈ S, b v := (Finset.mul_sum S b k).symm
      _ ≤ k * (2 * k + 1) := Nat.mul_le_mul_left k hb
      _ ≤ 2 * (k * (k + 1)) := by nlinarith
  · push Not at hle
    rcases hle with ⟨v₀, hv₀, hk1⟩
    have ha_split := Finset.add_sum_erase S a hv₀
    have hb_split := Finset.add_sum_erase S b hv₀
    have hab_split := Finset.add_sum_erase S (fun v ↦ a v * b v) hv₀
    set A := ∑ v ∈ S.erase v₀, a v
    set B := ∑ v ∈ S.erase v₀, b v
    have hA : A ≤ 2 * k + 1 - a v₀ := by omega
    have hB : B ≤ 2 * k + 1 - b v₀ := by omega
    have hsum_erase : ∑ v ∈ S.erase v₀, a v * b v ≤ A * B := by
      calc ∑ v ∈ S.erase v₀, a v * b v
          ≤ ∑ v ∈ S.erase v₀, a v * B := by
            refine Finset.sum_le_sum fun v hv ↦ Nat.mul_le_mul_left _ ?_
            exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hv
        _ = A * B := (Finset.sum_mul (S.erase v₀) a B).symm
    have hAB : A * B ≤ (2 * k + 1 - a v₀) * (2 * k + 1 - b v₀) :=
      Nat.mul_le_mul hA hB
    have hv₀_ab : a v₀ + b v₀ ≤ 2 * k + 1 := hab v₀ hv₀
    have hcore :
        a v₀ * b v₀ + (2 * k + 1 - a v₀) * (2 * k + 1 - b v₀) ≤ 2 * (k * (k + 1)) := by
      have ha_le : a v₀ ≤ 2 * k + 1 := by omega
      have hb_le : b v₀ ≤ 2 * k + 1 := by omega
      zify [ha_le, hb_le]
      set k' : ℤ := (k : ℤ)
      set c : ℤ := 2 * k' + 1 - (a v₀ : ℤ)
      set b' : ℤ := (b v₀ : ℤ)
      have hc0 : 0 ≤ c := by dsimp [c, k']; omega
      have hck : c ≤ k' := by dsimp [c, k']; omega
      have hbc : b' ≤ c := by dsimp [b', c, k']; omega
      have hid : 2 * k' * (k' + 1) - ((2 * k' + 1 - c) * b' + c * (2 * k' + 1 - b')) =
          2 * (k' - c) * (k' + 1 - c) + (2 * k' + 1 - 2 * c) * (c - b') := by ring
      have hnn1 : 0 ≤ 2 * (k' - c) * (k' + 1 - c) :=
        mul_nonneg (mul_nonneg (by omega) (by omega)) (by omega)
      have hnn2 : 0 ≤ (2 * k' + 1 - 2 * c) * (c - b') :=
        mul_nonneg (by omega) (by omega)
      have hsub : (a v₀ : ℤ) = 2 * k' + 1 - c := by dsimp [c, k']; ring
      rw [hsub]
      linarith
    omega

private theorem walk_cons_cons_length {α : Type u} {β : Type v} {G : Graph α β}
    {x v y : α} (e₁ e₂ : β) (h₁ : G.IsLink e₁ x v) (h₂ : G.IsLink e₂ v y) :
    (Graph.Walk.cons e₁ h₁ (Graph.Walk.cons e₂ h₂ .nil)).length = 2 := by
  simp

/-- Unconditional proof of Conjecture 2 at distance `t = 2`: for any multigraph `G` with all
degrees bounded by odd `Δ`, two reachable vertices at distance `2` have at most
`2 * floorCeilProd Δ` shortest walks between them. -/
theorem counting_shortest_paths_odd_delta_dist_two {α : Type u} {β : Type v}
    (G : Graph α β) (Δ : ℕ) {x y : α}
    (hΔ : Odd Δ) (hdeg : ∀ v ∈ V(G), G.eDegree v ≤ (Δ : ℕ∞))
    (hr : G.Reachable x y) (ht : G.dist x y = 2) :
    shortestPathCount G x y ≤ 2 * floorCeilProd Δ := by
  classical
  have hfin_geo : (shortestPathSet G x y).Finite := finite_shortestPathSet G Δ hdeg x y
  let F : Finset (G.Walk x y) := hfin_geo.toFinset
  let mid : G.Walk x y → α := fun p ↦
    if h : 1 < p.length + 1 then walkVertex p ⟨1, h⟩ else x
  let Vmid : Finset α := F.image mid
  let leftE : α → Set β := fun v ↦ {e : β | G.IsLink e x v}
  let rightE : α → Set β := fun v ↦ {e : β | G.IsLink e v y}
  have hfin_x : (G.incidenceSet x).Finite :=
    (G.finite_incidenceSet_iff_eDegree_lt_top x).mpr
      (lt_of_le_of_lt (hdeg x hr.left_mem) (ENat.natCast_lt_top Δ))
  have hfin_y : (G.incidenceSet y).Finite :=
    (G.finite_incidenceSet_iff_eDegree_lt_top y).mpr
      (lt_of_le_of_lt (hdeg y hr.right_mem) (ENat.natCast_lt_top Δ))
  have hmid_prop : ∀ v ∈ Vmid,
      v ∈ V(G) ∧ G.dist x v = 1 ∧ G.dist v y = 1 ∧
        G.Reachable x v ∧ G.Reachable v y ∧ G.edist x v + G.edist v y = G.edist x y := by
    intro v hv
    rw [Finset.mem_image] at hv
    rcases hv with ⟨p, hpF, rfl⟩
    have hp : p.IsGeodesic := by
      have hmem : p ∈ shortestPathSet G x y := hfin_geo.mem_toFinset.mp hpF
      rwa [mem_shortestPathSet_iff] at hmem
    have hlen : p.length = 2 := hp.length_eq_dist.trans ht
    have hlt : 1 < p.length + 1 := by omega
    have hmid_eq : mid p = walkVertex p ⟨1, hlt⟩ := by
      dsimp only [mid]; split_ifs; rfl
    rw [hmid_eq]
    have hmemV : x ∈ V(G) := (Graph.Walk.isGeodesic_iff p).mp hp |>.1
    have hd_r : G.dist (walkVertex p ⟨1, hlt⟩) y = p.length - 1 :=
      dist_walkVertex_right_of_isGeodesic hp ⟨1, hlt⟩
    refine ⟨walkVertex_mem_vertexSet p hmemV _, ?_, ?_,
      (isGeodesic_walkTake hp ⟨1, hlt⟩).reachable,
      (isGeodesic_walkDrop hp ⟨1, hlt⟩).reachable,
      edist_walkVertex_add_of_isGeodesic hp ⟨1, hlt⟩⟩
    · exact dist_left_walkVertex_of_isGeodesic hp ⟨1, hlt⟩
    · rw [hd_r, hlen]
  have hleft_sub : ∀ v ∈ Vmid, leftE v ⊆ G.incidenceSet x := by
    intro v _ e he; exact (G.mem_incidenceSet x e).mpr he.inc_left
  have hright_sub : ∀ v ∈ Vmid, rightE v ⊆ G.incidenceSet y := by
    intro v _ e he; exact (G.mem_incidenceSet y e).mpr he.inc_right
  have hleft_disj : ∀ u ∈ Vmid, ∀ v ∈ Vmid, u ≠ v → Disjoint (leftE u) (leftE v) := by
    intro u _ v _ huv; rw [Set.disjoint_left]; intro e heu hev; exact huv (heu.right_unique hev)
  have hright_disj : ∀ u ∈ Vmid, ∀ v ∈ Vmid, u ≠ v → Disjoint (rightE u) (rightE v) := by
    intro u _ v _ huv; rw [Set.disjoint_left]; intro e heu hev; exact huv (heu.left_unique hev)
  have hsum_left : ∑ v ∈ Vmid, (leftE v).ncard ≤ Δ := by
    have h1 := finset_sum_ncard_le_of_disjoint Vmid leftE (G.incidenceSet x) hfin_x
      hleft_sub hleft_disj
    have h2 : (G.incidenceSet x).ncard ≤ G.degree x := by
      rw [Graph.degree_eq_ncard_add_ncard hfin_x]; exact Nat.le_add_right _ _
    have h3 : G.degree x ≤ Δ := by
      rw [← ENat.natCast_le_natCast, Graph.cast_degree_eq hfin_x]; exact hdeg x hr.left_mem
    omega
  have hsum_right : ∑ v ∈ Vmid, (rightE v).ncard ≤ Δ := by
    have h1 := finset_sum_ncard_le_of_disjoint Vmid rightE (G.incidenceSet y) hfin_y
      hright_sub hright_disj
    have h2 : (G.incidenceSet y).ncard ≤ G.degree y := by
      rw [Graph.degree_eq_ncard_add_ncard hfin_y]; exact Nat.le_add_right _ _
    have h3 : G.degree y ≤ Δ := by
      rw [← ENat.natCast_le_natCast, Graph.cast_degree_eq hfin_y]; exact hdeg y hr.right_mem
    omega
  have hpair_le : ∀ v ∈ Vmid, (leftE v).ncard + (rightE v).ncard ≤ Δ := by
    intro v hv
    obtain ⟨hvV, hdxv, hdvy, hrxv, hrvy, hadd⟩ := hmid_prop v hv
    have hfin_v : (G.incidenceSet v).Finite :=
      (G.finite_incidenceSet_iff_eDegree_lt_top v).mpr
        (lt_of_le_of_lt (hdeg v hvV) (ENat.natCast_lt_top Δ))
    have hsub_l : leftE v ⊆ towardEdgeSet G x v := by
      intro e he; rw [mem_towardEdgeSet_iff]; refine ⟨x, he.symm, ?_⟩
      rw [Graph.edist_self hr.left_mem, ← hrxv.coe_dist_eq_edist, hdxv]; simp
    have hsub_r : rightE v ⊆ towardEdgeSet G y v := by
      intro e he; rw [mem_towardEdgeSet_iff]; refine ⟨y, he, ?_⟩
      rw [Graph.edist_self hr.right_mem, Graph.edist_comm (x := y) (y := v),
        ← hrvy.coe_dist_eq_edist, hdvy]; simp
    have hl_le : (leftE v).ncard ≤ towardDegree G x v := by
      rw [towardDegree_def]
      exact Set.ncard_le_ncard hsub_l (hfin_v.subset (towardEdgeSet_subset_incidenceSet G x v))
    have hr_le : (rightE v).ncard ≤ towardDegree G y v := by
      rw [towardDegree_def]
      exact Set.ncard_le_ncard hsub_r (hfin_v.subset (towardEdgeSet_subset_incidenceSet G y v))
    have htd := towardDegree_add_towardDegree_le hr hadd hfin_v
    have hdeg_v : G.degree v ≤ Δ := by
      rw [← ENat.natCast_le_natCast, Graph.cast_degree_eq hfin_v]; exact hdeg v hvV
    omega
  let leftF : α → Finset β := fun v ↦
    (hfin_x.subset (show leftE v ⊆ G.incidenceSet x from
      fun e h ↦ (G.mem_incidenceSet x e).mpr h.inc_left)).toFinset
  let rightF : α → Finset β := fun v ↦
    (hfin_y.subset (show rightE v ⊆ G.incidenceSet y from
      fun e h ↦ (G.mem_incidenceSet y e).mpr h.inc_right)).toFinset
  let Fprod : Finset (Σ _ : α, β × β) := Vmid.sigma fun v ↦ leftF v ×ˢ rightF v
  let toTriple : (shortestPathSet G x y) → Fprod := fun ⟨p, hp⟩ ↦
    have hpgeo : p.IsGeodesic := (mem_shortestPathSet_iff).mp hp
    have hlen : p.length = 2 := hpgeo.length_eq_dist.trans ht
    have hlt : 1 < p.length + 1 := by omega
    have hv : walkVertex p ⟨1, hlt⟩ ∈ Vmid := by
      refine Finset.mem_image.mpr ⟨p, hfin_geo.mem_toFinset.mpr hp, ?_⟩
      dsimp only [mid]; split_ifs; rfl
    have he1 : walkEdge p ⟨0, by omega⟩ ∈ leftF (walkVertex p ⟨1, hlt⟩) := by
      rw [Set.Finite.mem_toFinset]
      have hlink := isLink_walkEdge p ⟨0, by omega⟩
      have h0 : walkVertex p (⟨0, by omega⟩ : Fin p.length).castSucc = x := by
        change walkVertex p 0 = x; exact walkVertex_zero p
      have h1 : walkVertex p (⟨0, by omega⟩ : Fin p.length).succ = walkVertex p ⟨1, hlt⟩ := by
        congr 1
      rwa [h0, h1] at hlink
    have he2 : walkEdge p ⟨1, by omega⟩ ∈ rightF (walkVertex p ⟨1, hlt⟩) := by
      rw [Set.Finite.mem_toFinset]
      have hlink := isLink_walkEdge p ⟨1, by omega⟩
      have h1 : walkVertex p (⟨1, by omega⟩ : Fin p.length).castSucc =
          walkVertex p ⟨1, hlt⟩ := by congr 1
      have h2 : walkVertex p (⟨1, by omega⟩ : Fin p.length).succ = y := by
        have hlast : (⟨1, by omega⟩ : Fin p.length).succ = Fin.last p.length := by
          ext; simp [hlen]
        rw [hlast, walkVertex_last]
      rwa [h1, h2] at hlink
    ⟨⟨walkVertex p ⟨1, hlt⟩, walkEdge p ⟨0, by omega⟩, walkEdge p ⟨1, by omega⟩⟩,
      Finset.mem_sigma.mpr ⟨hv, Finset.mem_product.mpr ⟨he1, he2⟩⟩⟩
  have hbij : Function.Bijective toTriple := by
    refine ⟨?_, ?_⟩
    · rintro ⟨p, hp⟩ ⟨q, hq⟩ heq
      apply Subtype.ext
      have hpgeo : p.IsGeodesic := (mem_shortestPathSet_iff).mp hp
      have hqgeo : q.IsGeodesic := (mem_shortestPathSet_iff).mp hq
      have hlenp : p.length = 2 := hpgeo.length_eq_dist.trans ht
      have hlenq : q.length = 2 := hqgeo.length_eq_dist.trans ht
      have he1_eq : walkEdge p ⟨0, by omega⟩ = walkEdge q ⟨0, by omega⟩ :=
        congrArg (fun z : Fprod ↦ z.1.2.1) heq
      have he2_eq : walkEdge p ⟨1, by omega⟩ = walkEdge q ⟨1, by omega⟩ :=
        congrArg (fun z : Fprod ↦ z.1.2.2) heq
      refine isGeodesic_eq_of_walkEdge_eq hpgeo hqgeo fun i ↦ ?_
      have hi : i.1 < 2 := by rw [← ht]; exact i.2
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi0 | hi1
      · have hi0' : i.1 = 0 := by omega
        have hip : i.cast hpgeo.length_eq_dist.symm = ⟨0, by omega⟩ := Fin.ext hi0'
        have hiq : i.cast hqgeo.length_eq_dist.symm = ⟨0, by omega⟩ := Fin.ext hi0'
        rw [hip, hiq, he1_eq]
      · have hip : i.cast hpgeo.length_eq_dist.symm = ⟨1, by omega⟩ := Fin.ext hi1
        have hiq : i.cast hqgeo.length_eq_dist.symm = ⟨1, by omega⟩ := Fin.ext hi1
        rw [hip, hiq, he2_eq]
    · rintro ⟨⟨v, e₁, e₂⟩, hmem⟩
      have hv_mem := Finset.mem_sigma.mp hmem
      have he_mem := Finset.mem_product.mp hv_mem.2
      have he1 : G.IsLink e₁ x v := (Set.Finite.mem_toFinset _).mp he_mem.1
      have he2 : G.IsLink e₂ v y := (Set.Finite.mem_toFinset _).mp he_mem.2
      let q : G.Walk x y := Graph.Walk.cons e₁ he1 (Graph.Walk.cons e₂ he2 .nil)
      have hq : q ∈ shortestPathSet G x y := by
        rw [mem_shortestPathSet_iff, Graph.Walk.isGeodesic_iff]
        exact ⟨hr.left_mem, (walk_cons_cons_length e₁ e₂ he1 he2).trans ht.symm⟩
      refine ⟨⟨q, hq⟩, Subtype.ext ?_⟩
      have hv_eq : walkVertex q ⟨1, by simp [q]⟩ = v := by
        change walkVertex (.cons e₁ he1 (.cons e₂ he2 .nil))
            ((⟨0, by simp⟩ : Fin ((Graph.Walk.cons e₂ he2 .nil).length + 1)).cast
              (by simp) |>.succ) = v
        rw [walkVertex_cons_succ]
        change walkVertex (.cons e₂ he2 .nil) 0 = v
        exact walkVertex_zero _
      have he1_eq : walkEdge q ⟨0, by simp [q]⟩ = e₁ := walkEdge_cons_zero _ _ _
      have he2_eq : walkEdge q ⟨1, by simp [q]⟩ = e₂ := by
        change walkEdge (.cons e₁ he1 (.cons e₂ he2 .nil))
            ((⟨0, by simp⟩ : Fin (Graph.Walk.cons e₂ he2 .nil).length).succ.cast
              (by simp)) = e₂
        rw [walkEdge_cons_succ, walkEdge_cons_zero]
      exact Sigma.ext hv_eq (heq_of_eq (Prod.ext he1_eq he2_eq))
  have hcount : shortestPathCount G x y = ∑ v ∈ Vmid, (leftE v).ncard * (rightE v).ncard := by
    rw [shortestPathCount_def, ← Nat.card_coe_set_eq,
      Nat.card_congr (Equiv.ofBijective toTriple hbij), Nat.card_eq_fintype_card,
      Fintype.card_coe, Finset.card_sigma]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Finset.card_product]
    have hl : (leftF v).card = (leftE v).ncard := by
      rw [← Set.ncard_coe_finset (leftF v)]; congr 1; ext e; simp [leftF, leftE]
    have hr : (rightF v).card = (rightE v).ncard := by
      rw [← Set.ncard_coe_finset (rightF v)]; congr 1; ext e; simp [rightF, rightE]
    rw [hl, hr]
  rcases hΔ with ⟨k, rfl⟩
  rw [hcount, floorCeilProd_two_mul_add_one]
  exact sum_mul_le_two_mul_floorCeilProd_odd Vmid
    (fun v ↦ (leftE v).ncard) (fun v ↦ (rightE v).ncard) k hsum_left hsum_right hpair_le

end ConjectureOne

end Papers.arxiv_2311_10014
