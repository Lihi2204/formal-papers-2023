module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: António Girão, Freddie Illingworth, Lukas
   Michel, Michael Savery, Alex Scott, "Flashes and Rainbows in Tournaments", arXiv:2305.13422,
   https://arxiv.org/abs/2305.13422, DOI: https://doi.org/10.1007/s00493-024-00090-7. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Ramsey.WalkRamsey.Numbers
public import Mathlib.Analysis.Real.Sqrt

import PaperLib.Combinatorics.Enumerative.Bisnomial.CentralSlice
import Mathlib.Tactic.Positivity

/-!
# Extremal Colorings of Arbitrary Tournaments and Open Problems

This module formalizes the arbitrary-tournament coloring results and open problems of Girão,
Illingworth, Michel, Savery, and Scott:

1. **Forcing predicate (`IsWalkRamseyForcing`)**:
   forcing of an `l`-flash or a `k`-rainbow in every edge coloring, with universe-polymorphic
   finite-carrier equivalence (`isWalkRamseyForcing_iff_forall_type`), isomorphism invariance
   (`isWalkRamseyForcing_iff_of_iso`), and the non-transitive `k = 2` criterion
   (`isWalkRamseyForcing_two_of_not_isTrans`).
2. **Reversed-span tournaments (`reversedSpanTournament`)**:
   reversing `(0, m - 1)` in the transitive tournament on `Fin m` produces an `(l, k)`-forcing
   tournament on `f(l, k) - 1` vertices for all `2 ≤ l` and `3 ≤ k`
   (`isWalkRamseyForcing_reversedSpanTournament`,
   `exists_tournament_card_transitiveWalkRamseyNumber_sub_one_forcing`).
3. **General tournament coloring lower bound**:
   every finite tournament on at most `(11 / 36) * l^(k - 2) / √k` vertices admits an edge coloring
   avoiding both `l`-flashes and `k`-rainbows via Anderson's central grid-slice antichain bound
   (`exists_coloring_avoiding_of_card_le_centralSlice_bound`,
   `exists_const_forall_tournament_coloring_avoiding`).
4. **Open problems and uniform random-tournament forcing fraction**:
   `SublinearTransitiveWalkRamseyProblem` (with its conditional implication from
   `Digraph.LefmannRodlThomasConjecture`) and `walkRamseyForcingFraction` over the
   `2 ^ n.choose 2` labeled tournaments on `Fin n`.
5. **Concrete `[Nontrivial]` witnesses**: `exists_tournamentColorings_witnesses`.

## Main declarations

- `IsWalkRamseyForcing`, `IsWalkRamseyForcing.forall_type`,
  `isWalkRamseyForcing_iff_forall_type`, `isWalkRamseyForcing_iff_of_iso`,
  `isWalkRamseyForcing_two_of_not_isTrans`
- `reversedSpanTournament`, `isTournament_reversedSpanTournament`,
  `isWalkRamseyForcing_reversedSpanTournament`,
  `exists_tournament_card_transitiveWalkRamseyNumber_sub_one_forcing`
- `exists_coloring_avoiding_of_card_le_centralSlice_bound`,
  `exists_const_forall_tournament_coloring_avoiding`,
  `unshiftedGridSlice`, `card_unshiftedGridSlice_two`,
  `not_exists_const_card_unshiftedGridSlice_ge`
- `SublinearTransitiveWalkRamseyProblem`,
  `sublinearTransitiveWalkRamseyProblem_of_lefmannRodlThomasConjecture`,
  `finite_setOf_isTournament`, `ncard_setOf_isTournament`,
  `walkRamseyForcingFraction`, `walkRamseyForcingFraction_nonneg`,
  `walkRamseyForcingFraction_le_one`,
  `walkRamseyForcingFraction_eq_zero_of_le_anderson_bound`,
  `walkRamseyForcingFraction_eq_one_of_tournamentWalkRamseyNumber_lt`,
  `walkRamseyForcingFraction_pos_at_transitive_sub_one`
- `exists_tournamentColorings_witnesses`

## Source correspondence

- `main.tex`:
  - `\label{thm:tworse}` (Section 1 / Section 4, lines 251–253 and 590–599):
    `reversedSpanTournament`, `isTournament_reversedSpanTournament`,
    `isWalkRamseyForcing_reversedSpanTournament`,
    `exists_tournament_card_transitiveWalkRamseyNumber_sub_one_forcing`.
  - `\label{thm:tlowerbound}` (Section 1 / Section 4, lines 257–259 and 603–613):
    `exists_coloring_avoiding_of_card_le_centralSlice_bound`,
    `exists_const_forall_tournament_coloring_avoiding`, together with proof-step disproofs
    `unshiftedGridSlice`, `card_unshiftedGridSlice_two`, and
    `not_exists_const_card_unshiftedGridSlice_ge`.
  - Section 4 remark on non-transitive tournaments at `k = 2` (line 588):
    `isWalkRamseyForcing_two_of_not_isTrans`.
  - Section 5 Problem 1 (lines 625–627): `SublinearTransitiveWalkRamseyProblem`,
    `sublinearTransitiveWalkRamseyProblem_of_lefmannRodlThomasConjecture`.
  - Section 5 Problem 2 (lines 631–633): `walkRamseyForcingFraction`,
    `ncard_setOf_isTournament`, `walkRamseyForcingFraction_nonneg`,
    `walkRamseyForcingFraction_le_one`,
    `walkRamseyForcingFraction_eq_zero_of_le_anderson_bound`,
    `walkRamseyForcingFraction_eq_one_of_tournamentWalkRamseyNumber_lt`,
    `walkRamseyForcingFraction_pos_at_transitive_sub_one`.
  - Conjectures `\label{conj:fequality}`, and the Section 5 path
    conjecture (lines 188–190, 230–232, and 637–639) are imported directly from
    `PaperLib.Combinatorics.WalkRamsey.Numbers` as `Digraph.LefmannRodlThomasConjecture`,
    `Digraph.TournamentWalkRamseyConjecture`, and `Digraph.TournamentPathRamseyConjecture`.

## Formalization Notes

In the proof of `\label{thm:tlowerbound}` (`main.tex` lines
606–608), the slice `X = {x ∈ [l]^(k - 1) | ∑ x_i = ⌊l (k - 1) / 2⌋}` is written without the
`+ 1` shift from `1`-indexed `[l] = {1, …, l}`, and claimed to satisfy `|X| ≥ C l^(k - 2) / √k`.
At `l = 2`, `⌊2 (k - 1) / 2⌋ = k - 1` admits only `(1, …, 1)`, so `|X| = 1` for all `k ≥ 1`
(`card_unshiftedGridSlice_two`, `not_exists_const_card_unshiftedGridSlice_ge`). Using the central
sum `⌊(l + 1) (k - 1) / 2⌋` (`Combinatorics.centralGridSlice`), the statement of
`\label{thm:tlowerbound}` holds unchanged (`exists_const_forall_tournament_coloring_avoiding`). See
`README.md#formalization-notes` Section 2.
-/

@[expose] public section

open TauCeti _root_.Digraph PaperLib.Digraph

namespace Papers.arxiv_2305_13422

/-! ### 1. Walk-Ramsey Forcing Predicate -/

section Forcing

/-- A digraph `D` on `V` is `(l, k)`-walk-Ramsey forcing if every `ℕ`-coloring of its arcs
contains an `l`-flash or a `k`-rainbow. -/
def IsWalkRamseyForcing {V : Type*} (D : Digraph V) (l k : ℕ) : Prop :=
  ∀ c : TauCeti.Assignment D.AdjHom ℕ, HasFlash D c l ∨ HasRainbow D c k

lemma isWalkRamseyForcing_def {V : Type*} (D : Digraph V) (l k : ℕ) :
    IsWalkRamseyForcing D l k =
      (∀ c : TauCeti.Assignment D.AdjHom ℕ, HasFlash D c l ∨ HasRainbow D c k) := rfl

@[grind =] theorem isWalkRamseyForcing_iff {V : Type*} {D : Digraph V} {l k : ℕ} :
    IsWalkRamseyForcing D l k ↔
      ∀ c : TauCeti.Assignment D.AdjHom ℕ, HasFlash D c l ∨ HasRainbow D c k := .rfl

/-- On a finite vertex type, `(l, k)`-walk-Ramsey forcing extends from `ℕ`-colorings to
colorings taking values in any palette `κ`. -/
theorem IsWalkRamseyForcing.forall_type {V : Type*} [Finite V] {D : Digraph V} {l k : ℕ}
    (h : IsWalkRamseyForcing D l k) {κ : Type*} (c : TauCeti.Assignment D.AdjHom κ) :
    HasFlash D c l ∨ HasRainbow D c k := by
  obtain ⟨c₀, -, hF₀, hR₀, -, -, -, -, -, -⟩ := exists_nat_assignment_iff c
  exact (h c₀).imp (hF₀ l).mp (hR₀ k).mp

/-- Universe-polymorphic characterization of `IsWalkRamseyForcing` on a finite vertex type over
arbitrary color palettes `κ : Type u`. -/
theorem isWalkRamseyForcing_iff_forall_type.{u} {V : Type*} [Finite V] {D : Digraph V}
    {l k : ℕ} :
    IsWalkRamseyForcing D l k ↔
      ∀ (κ : Type u) (c : TauCeti.Assignment D.AdjHom κ),
        HasFlash D c l ∨ HasRainbow D c k := by
  refine ⟨fun h _ c ↦ h.forall_type c, fun h c ↦ ?_⟩
  rcases h (ULift.{u} ℕ) (c.map ULift.up) with ⟨s, t, w, hlen, hw⟩ | ⟨s, t, w, hlen, hw⟩
  · refine Or.inl ⟨s, t, w, hlen, fun x hx y hy ↦ ULift.up_injective ?_⟩
    exact hw _ (by rw [walkColors_assignment_map]; exact List.mem_map_of_mem hx)
      _ (by rw [walkColors_assignment_map]; exact List.mem_map_of_mem hy)
  · exact Or.inr ⟨s, t, w, hlen, (isWalkRainbow_assignment_map_iff c ULift.up_injective w).mp hw⟩

/-- Digraph isomorphisms preserve and reflect `(l, k)`-walk-Ramsey forcing. -/
theorem isWalkRamseyForcing_iff_of_iso {V W : Type*} {D : Digraph V} {E : Digraph W} (φ : D.Iso E)
    (l k : ℕ) : IsWalkRamseyForcing D l k ↔ IsWalkRamseyForcing E l k := by
  let ψ : E.Iso D := φ.symm
  exact ⟨fun h c ↦ (h (Iso.pullbackAssignment φ c)).imp
      (Iso.hasFlash_iff φ c l).mp (Iso.hasRainbow_iff φ c k).mp,
    fun h c ↦ (h (Iso.pullbackAssignment ψ c)).imp
      (Iso.hasFlash_iff ψ c l).mp (Iso.hasRainbow_iff ψ c k).mp⟩

/-- Every non-transitive tournament forces an `l`-flash or a `2`-rainbow for every `l : ℕ`. -/
theorem isWalkRamseyForcing_two_of_not_isTrans {V : Type*} {T : Digraph V} (hT : T.IsTournament)
    (hnt : ¬ IsTrans V T.Adj) (l : ℕ) : IsWalkRamseyForcing T l 2 := by
  intro c
  by_contra hno
  push Not at hno
  exact hnt (isTrans_of_not_hasFlash_not_hasRainbow_two hT hno.1 hno.2)

end Forcing

/-! ### 2. Reversed-Span Tournaments Worse Than Transitive Tournaments -/

section ReversedSpan

/-- The digraph on `Fin m` obtained from the increasing transitive tournament by reversing the
spanning arc `(0, m - 1)` to `(m - 1, 0)`. -/
def reversedSpanTournament (m : ℕ) : Digraph (Fin m) where
  Adj u v := (u < v ∧ ¬ (u.1 = 0 ∧ v.1 = m - 1)) ∨ (u.1 = m - 1 ∧ v.1 = 0)

lemma reversedSpanTournament_def (m : ℕ) :
    reversedSpanTournament m =
      ⟨fun u v ↦ (u < v ∧ ¬ (u.1 = 0 ∧ v.1 = m - 1)) ∨ (u.1 = m - 1 ∧ v.1 = 0)⟩ := rfl

@[simp, grind =] theorem reversedSpanTournament_adj (m : ℕ) (u v : Fin m) :
    (reversedSpanTournament m).Adj u v ↔
      (u < v ∧ ¬ (u.1 = 0 ∧ v.1 = m - 1)) ∨ (u.1 = m - 1 ∧ v.1 = 0) := .rfl

/-- For every `m ≥ 2`, `reversedSpanTournament m` is a tournament on `Fin m`. -/
theorem isTournament_reversedSpanTournament {m : ℕ} (hm : 2 ≤ m) :
    (reversedSpanTournament m).IsTournament := by
  rw [isTournament_iff_isLoopless_and_forall_ne, isLoopless_iff]
  refine ⟨fun u h ↦ ?_, fun u v hne ↦ ?_⟩
  · rw [reversedSpanTournament_adj] at h
    rcases h with ⟨hlt, _⟩ | ⟨hu, hv⟩
    · exact lt_irrefl u hlt
    · omega
  · have hval : u.1 ≠ v.1 := fun h ↦ hne (Fin.ext h)
    simp only [reversedSpanTournament_adj, Fin.lt_def]
    by_cases h1 : u.1 = 0 ∧ v.1 = m - 1
    · constructor <;> intro <;> omega
    · by_cases h2 : u.1 = m - 1 ∧ v.1 = 0
      · constructor <;> intro <;> omega
      · constructor <;> intro <;> omega

private lemma fin_linearOrder_walk_add_length_le {m : ℕ} {s t : Fin m}
    (w : TauCeti.ArrowWalk (ofLinearOrder (inferInstance : LinearOrder (Fin m))).AdjHom s t) :
    s.1 + w.length ≤ t.1 := by
  induction w with
  | nil => simp
  | @cons x y p e ih =>
    have hxy : x.1 < y.1 := (ofLinearOrder_adj _ x y).mp e.down
    change s.1 + (TauCeti.ArrowWalk.length p + 1) ≤ y.1
    omega

private lemma revSpanArc {n : ℕ} (hn : 4 ≤ n) :
    (reversedSpanTournament (n - 1)).Adj ⟨n - 2, by omega⟩ ⟨0, by omega⟩ :=
  (reversedSpanTournament_adj (n - 1) _ _).mpr (Or.inr ⟨by simp; omega, rfl⟩)

section LiftColoring
variable {n : ℕ} (hn : 4 ≤ n)
variable (c : TauCeti.Assignment (reversedSpanTournament (n - 1)).AdjHom ℕ)

private def liftColoring :
    TauCeti.Assignment (ofLinearOrder (inferInstance : LinearOrder (Fin (n + 1)))).AdjHom
      (ℕ ⊕ Fin 2) :=
  Assignment.ofAdjFun fun u v h ↦
    have hlt : u.1 < v.1 := (ofLinearOrder_adj _ u v).mp h
    if hu0 : u.1 = 0 then
      if hvn : v.1 = n then Sum.inr 1
      else if hv1 : v.1 = 1 then Sum.inl (c ⟨revSpanArc hn⟩)
      else Sum.inl (c ⟨(reversedSpanTournament_adj (n - 1)
          ⟨v.1 - 2, by omega⟩ ⟨v.1 - 1, by omega⟩).mpr
          (Or.inl ⟨by simp only [Fin.lt_def]; omega, by simp; omega⟩)⟩)
    else if hvn : v.1 = n then
      if hun : u.1 = n - 1 then Sum.inl (c ⟨revSpanArc hn⟩)
      else Sum.inl (c ⟨(reversedSpanTournament_adj (n - 1)
          ⟨u.1 - 1, by omega⟩ ⟨u.1, by omega⟩).mpr
          (Or.inl ⟨by simp only [Fin.lt_def]; omega, by simp; omega⟩)⟩)
    else if hspan : u.1 = 1 ∧ v.1 = n - 1 then Sum.inr 0
    else Sum.inl (c ⟨(reversedSpanTournament_adj (n - 1)
        ⟨u.1 - 1, by omega⟩ ⟨v.1 - 1, by omega⟩).mpr
        (Or.inl ⟨by simp only [Fin.lt_def]; omega, by simp; omega⟩)⟩)

private lemma liftColoring_eq_inr_one_iff {u v : Fin (n + 1)}
    (e : (ofLinearOrder (inferInstance : LinearOrder (Fin (n + 1)))).AdjHom u v) :
    liftColoring hn c e = Sum.inr 1 ↔ u.1 = 0 ∧ v.1 = n := by
  simp only [liftColoring, Assignment.ofAdjFun_apply]
  split_ifs <;> simp_all

private lemma liftColoring_eq_inr_zero_iff {u v : Fin (n + 1)}
    (e : (ofLinearOrder (inferInstance : LinearOrder (Fin (n + 1)))).AdjHom u v) :
    liftColoring hn c e = Sum.inr 0 ↔ u.1 = 1 ∧ v.1 = n - 1 := by
  simp only [liftColoring, Assignment.ofAdjFun_apply]
  split_ifs <;> simp_all; omega

private lemma liftColoring_zero_one {u v : Fin (n + 1)}
    (e : (ofLinearOrder (inferInstance : LinearOrder (Fin (n + 1)))).AdjHom u v)
    (hu : u.1 = 0) (hv : v.1 = 1) :
    liftColoring hn c e = Sum.inl (c ⟨revSpanArc hn⟩) := by
  have h1n : (1 : ℕ) ≠ n := by omega
  simp only [liftColoring, Assignment.ofAdjFun_apply, hu, hv, h1n, ↓reduceDIte]

private lemma liftColoring_sub_one_last {u v : Fin (n + 1)}
    (e : (ofLinearOrder (inferInstance : LinearOrder (Fin (n + 1)))).AdjHom u v)
    (hu : u.1 = n - 1) (hv : v.1 = n) :
    liftColoring hn c e = Sum.inl (c ⟨revSpanArc hn⟩) := by
  have hnm : n - 1 ≠ 0 := by omega
  simp only [liftColoring, Assignment.ofAdjFun_apply, hu, hv, hnm, ↓reduceDIte]

private lemma liftColoring_exists_in_arc {u v : Fin (n + 1)}
    (e : (ofLinearOrder (inferInstance : LinearOrder (Fin (n + 1)))).AdjHom u v)
    (hu : u.1 = 0) (hv : v.1 < n) :
    ∃ (s₀ : Fin (n - 1))
      (e₀ : (reversedSpanTournament (n - 1)).AdjHom s₀ ⟨v.1 - 1, by omega⟩),
      liftColoring hn c e = Sum.inl (c e₀) := by
  have hlt : u.1 < v.1 := (ofLinearOrder_adj _ u v).mp e.down
  have hvn : v.1 ≠ n := by omega
  by_cases hv1 : v.1 = 1
  · have hEq : (⟨v.1 - 1, by omega⟩ : Fin (n - 1)) = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hEq]
    exact ⟨⟨n - 2, by omega⟩, ⟨revSpanArc hn⟩, liftColoring_zero_one hn c e hu hv1⟩
  · refine ⟨⟨v.1 - 2, by omega⟩, ⟨(reversedSpanTournament_adj (n - 1) _ _).mpr
      (Or.inl ⟨by simp only [Fin.lt_def]; omega, fun ⟨h1, h2⟩ ↦ by dsimp at h1 h2; omega⟩)⟩, ?_⟩
    simp only [liftColoring, Assignment.ofAdjFun_apply, hu, hvn, hv1, ↓reduceDIte]

private lemma liftColoring_exists_mid_arc {u v : Fin (n + 1)}
    (e : (ofLinearOrder (inferInstance : LinearOrder (Fin (n + 1)))).AdjHom u v)
    (hu : 1 ≤ u.1) (hv : v.1 < n) (hspan : ¬ (u.1 = 1 ∧ v.1 = n - 1)) :
    ∃ e₀ : (reversedSpanTournament (n - 1)).AdjHom
      ⟨u.1 - 1, by have hlt : u.1 < v.1 := (ofLinearOrder_adj _ u v).mp e.down; omega⟩
      ⟨v.1 - 1, by omega⟩,
      liftColoring hn c e = Sum.inl (c e₀) := by
  have hlt : u.1 < v.1 := (ofLinearOrder_adj _ u v).mp e.down
  have hu0 : u.1 ≠ 0 := by omega
  have hvn : v.1 ≠ n := by omega
  refine ⟨⟨(reversedSpanTournament_adj (n - 1) _ _).mpr
    (Or.inl ⟨by simp only [Fin.lt_def]; omega,
      fun ⟨h1, h2⟩ ↦ hspan ⟨by dsimp at h1; omega, by dsimp at h2; omega⟩⟩)⟩, ?_⟩
  simp only [liftColoring, Assignment.ofAdjFun_apply, hu0, hvn, hspan, ↓reduceDIte]

private lemma liftColoring_exists_out_arc {u v : Fin (n + 1)}
    (e : (ofLinearOrder (inferInstance : LinearOrder (Fin (n + 1)))).AdjHom u v)
    (hu : 1 ≤ u.1) (hv : v.1 = n) :
    ∃ (t₀ : Fin (n - 1))
      (e₀ : (reversedSpanTournament (n - 1)).AdjHom
        ⟨u.1 - 1, by have hlt : u.1 < v.1 := (ofLinearOrder_adj _ u v).mp e.down; omega⟩ t₀),
      liftColoring hn c e = Sum.inl (c e₀) := by
  have hlt : u.1 < v.1 := (ofLinearOrder_adj _ u v).mp e.down
  have hu0 : u.1 ≠ 0 := by omega
  by_cases hun : u.1 = n - 1
  · have hEq : (⟨u.1 - 1, by omega⟩ : Fin (n - 1)) = ⟨n - 2, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hEq]
    exact ⟨⟨0, by omega⟩, ⟨revSpanArc hn⟩, liftColoring_sub_one_last hn c e hun hv⟩
  · refine ⟨⟨u.1, by omega⟩, ⟨(reversedSpanTournament_adj (n - 1) _ _).mpr
      (Or.inl ⟨by simp only [Fin.lt_def]; omega, fun ⟨h1, h2⟩ ↦ by dsimp at h1 h2; omega⟩)⟩, ?_⟩
    simp only [liftColoring, Assignment.ofAdjFun_apply, hu0, hv, hun, ↓reduceDIte]

private lemma length_eq_one_of_inr_one_mem_walkColors {s t : Fin (n + 1)}
    (w : TauCeti.ArrowWalk (ofLinearOrder (inferInstance : LinearOrder (Fin (n + 1)))).AdjHom s t)
    (hmem : Sum.inr 1 ∈ walkColors (liftColoring hn c) w) :
    t.1 = n ∧ w.length = 1 := by
  induction w with
  | nil => simp at hmem
  | @cons x y p e ih =>
    have hxy : x.1 < y.1 := (ofLinearOrder_adj _ x y).mp e.down
    rw [walkColors_cons, List.mem_append, List.mem_singleton] at hmem
    rcases hmem with hp | hce
    · have hx := (ih hp).1
      omega
    · obtain ⟨hx0, hyn⟩ := (liftColoring_eq_inr_one_iff hn c e).mp hce.symm
      have hlen := fin_linearOrder_walk_add_length_le p
      have hp0 : TauCeti.ArrowWalk.length p = 0 := by omega
      exact ⟨hyn, by change TauCeti.ArrowWalk.length p + 1 = 1; omega⟩

private lemma walkColors_of_inr_zero_mem {s t : Fin (n + 1)}
    (w : TauCeti.ArrowWalk (ofLinearOrder (inferInstance : LinearOrder (Fin (n + 1)))).AdjHom s t)
    (hmem : Sum.inr 0 ∈ walkColors (liftColoring hn c) w) :
    (t.1 = n - 1 ∧
      (walkColors (liftColoring hn c) w = [Sum.inr 0] ∨
        walkColors (liftColoring hn c) w = [Sum.inl (c ⟨revSpanArc hn⟩), Sum.inr 0])) ∨
    (t.1 = n ∧
      (walkColors (liftColoring hn c) w = [Sum.inr 0, Sum.inl (c ⟨revSpanArc hn⟩)] ∨
        walkColors (liftColoring hn c) w =
          [Sum.inl (c ⟨revSpanArc hn⟩), Sum.inr 0, Sum.inl (c ⟨revSpanArc hn⟩)])) := by
  induction w with
  | nil => simp at hmem
  | @cons x y p e ih =>
    have hxy : x.1 < y.1 := (ofLinearOrder_adj _ x y).mp e.down
    rw [walkColors_cons, List.mem_append, List.mem_singleton] at hmem
    rcases hmem with hp | hce
    · rcases ih hp with ⟨hx, hcols⟩ | ⟨hx, _⟩
      · have hyn : y.1 = n := by omega
        have hce' := liftColoring_sub_one_last hn c e hx hyn
        refine Or.inr ⟨hyn, ?_⟩
        rw [walkColors_cons, hce']
        rcases hcols with hcols | hcols <;> simp [hcols]
      · omega
    · obtain ⟨hx1, hyn1⟩ := (liftColoring_eq_inr_zero_iff hn c e).mp hce.symm
      refine Or.inl ⟨hyn1, ?_⟩
      cases p with
      | nil => exact Or.inl (by simp [hce.symm])
      | @cons z _ q e' =>
        have hzx : z.1 < x.1 := (ofLinearOrder_adj _ z x).mp e'.down
        have hz0 : z.1 = 0 := by omega
        have hqlen := fin_linearOrder_walk_add_length_le q
        have hq0 : TauCeti.ArrowWalk.length q = 0 := by omega
        have hqnil : walkColors (liftColoring hn c) q = [] :=
          List.eq_nil_of_length_eq_zero (by rw [length_walkColors, hq0])
        have hce' := liftColoring_zero_one hn c e' hz0 hx1
        exact Or.inr (by simp [hqnil, hce', hce.symm])

private lemma exists_walk_in_reversedSpan_of_lt_n {s t : Fin (n + 1)}
    (w : TauCeti.ArrowWalk (ofLinearOrder (inferInstance : LinearOrder (Fin (n + 1)))).AdjHom s t)
    (hpos : 0 < w.length) (ht : t.1 < n)
    (hno : ∀ b : Fin 2, Sum.inr b ∉ walkColors (liftColoring hn c) w) :
    ∃ (s₀ : Fin (n - 1))
      (w₀ : TauCeti.ArrowWalk (reversedSpanTournament (n - 1)).AdjHom s₀ ⟨t.1 - 1, by omega⟩),
      walkColors (liftColoring hn c) w = (walkColors c w₀).map Sum.inl := by
  induction w with
  | nil => simp at hpos
  | @cons x y p e ih =>
    have hxy : x.1 < y.1 := (ofLinearOrder_adj _ x y).mp e.down
    have hce0 : liftColoring hn c e ≠ Sum.inr 0 := fun h ↦
      hno 0 (by rw [walkColors_cons, List.mem_append, List.mem_singleton]; exact Or.inr h.symm)
    have hnotSpan : ¬ (x.1 = 1 ∧ y.1 = n - 1) :=
      fun h ↦ hce0 ((liftColoring_eq_inr_zero_iff hn c e).mpr h)
    cases p with
    | nil =>
      by_cases hs0 : s.1 = 0
      · obtain ⟨s₀, e₀, hce⟩ := liftColoring_exists_in_arc hn c e hs0 ht
        exact ⟨s₀, (TauCeti.ArrowWalk.nil s₀).cons e₀, by simp [hce]⟩
      · obtain ⟨e₀, hce⟩ := liftColoring_exists_mid_arc hn c e (by omega) ht hnotSpan
        exact ⟨⟨s.1 - 1, by omega⟩, (TauCeti.ArrowWalk.nil _).cons e₀, by simp [hce]⟩
    | @cons z _ q e' =>
      have hzx : z.1 < x.1 := (ofLinearOrder_adj _ z x).mp e'.down
      have hno_p : ∀ b : Fin 2,
          Sum.inr b ∉ walkColors (liftColoring hn c) (TauCeti.ArrowWalk.cons q e') := fun b hb ↦
        hno b (by rw [walkColors_cons, List.mem_append]; exact Or.inl hb)
      obtain ⟨s₀, p₀, hp₀⟩ := ih (by simp) (by omega) hno_p
      obtain ⟨e₀, hce⟩ := liftColoring_exists_mid_arc hn c e (by omega) ht hnotSpan
      exact ⟨s₀, p₀.cons e₀, by simp [hp₀, hce]⟩

private lemma exists_walk_in_reversedSpan {s t : Fin (n + 1)}
    (w : TauCeti.ArrowWalk (ofLinearOrder (inferInstance : LinearOrder (Fin (n + 1)))).AdjHom s t)
    (hpos : 0 < w.length)
    (hno : ∀ b : Fin 2, Sum.inr b ∉ walkColors (liftColoring hn c) w) :
    ∃ (s₀ t₀ : Fin (n - 1))
      (w₀ : TauCeti.ArrowWalk (reversedSpanTournament (n - 1)).AdjHom s₀ t₀),
      walkColors (liftColoring hn c) w = (walkColors c w₀).map Sum.inl := by
  by_cases ht : t.1 < n
  · obtain ⟨s₀, w₀, hw₀⟩ := exists_walk_in_reversedSpan_of_lt_n hn c w hpos ht hno
    exact ⟨s₀, ⟨t.1 - 1, by omega⟩, w₀, hw₀⟩
  · have htn : t.1 = n := by omega
    cases w with
    | nil => simp at hpos
    | @cons x _ p e =>
      have hxt : x.1 < t.1 := (ofLinearOrder_adj _ x t).mp e.down
      have hce1 : liftColoring hn c e ≠ Sum.inr 1 := fun h ↦
        hno 1 (by rw [walkColors_cons, List.mem_append, List.mem_singleton]; exact Or.inr h.symm)
      have hx0 : x.1 ≠ 0 := fun h ↦ hce1 ((liftColoring_eq_inr_one_iff hn c e).mpr ⟨h, htn⟩)
      obtain ⟨t₀, e₀, hce⟩ := liftColoring_exists_out_arc hn c e (by omega) htn
      cases p with
      | nil =>
        exact ⟨⟨s.1 - 1, by omega⟩, t₀, (TauCeti.ArrowWalk.nil _).cons e₀, by simp [hce]⟩
      | @cons z _ q e' =>
        have hno_p : ∀ b : Fin 2,
            Sum.inr b ∉ walkColors (liftColoring hn c) (TauCeti.ArrowWalk.cons q e') := fun b hb ↦
          hno b (by rw [walkColors_cons, List.mem_append]; exact Or.inl hb)
        obtain ⟨s₀, p₀, hp₀⟩ := exists_walk_in_reversedSpan_of_lt_n hn c
          (TauCeti.ArrowWalk.cons q e') (by simp) (by omega) hno_p
        refine ⟨s₀, t₀, p₀.cons e₀, ?_⟩
        rw [walkColors_cons, hp₀, hce, walkColors_cons, List.map_append, List.map_singleton]

end LiftColoring

private lemma four_le_transitiveWalkRamseyNumber {l k : ℕ} (hl : 2 ≤ l) (hk : 3 ≤ k) :
    4 ≤ transitiveWalkRamseyNumber l k := by
  have hpow := pow_le_transitiveWalkRamseyNumber (l := l) (k := k) (by omega) (by omega)
  have h4 : 4 ≤ l ^ (k - 1) := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ l ^ 2 := Nat.pow_le_pow_left hl 2
      _ ≤ l ^ (k - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  exact h4.trans hpow

/-- For all `l ≥ 2` and `k ≥ 3`, the reversed-span tournament on `f(l, k) - 1` vertices forces an
`l`-flash or a `k`-rainbow under every `ℕ`-coloring of its arcs. -/
theorem isWalkRamseyForcing_reversedSpanTournament {l k : ℕ} (hl : 2 ≤ l) (hk : 3 ≤ k) :
    IsWalkRamseyForcing (reversedSpanTournament (transitiveWalkRamseyNumber l k - 1)) l k := by
  set n := transitiveWalkRamseyNumber l k with hn_def
  have hn : 4 ≤ n := four_le_transitiveWalkRamseyNumber hl hk
  intro c
  by_contra hno
  push Not at hno
  obtain ⟨hnoF, hnoR⟩ := hno
  let D' := ofLinearOrder (inferInstance : LinearOrder (Fin (n + 1)))
  have hnoF' : ¬ HasFlash D' (liftColoring hn c) l := by
    rintro ⟨s, t, w, hlen, hw⟩
    by_cases h1 : Sum.inr 1 ∈ walkColors (liftColoring hn c) w
    · have := (length_eq_one_of_inr_one_mem_walkColors hn c w h1).2; omega
    · by_cases h0 : Sum.inr 0 ∈ walkColors (liftColoring hn c) w
      · rcases walkColors_of_inr_zero_mem hn c w h0 with ⟨_, hcols | hcols⟩ | ⟨_, hcols | hcols⟩
        · have hlen' : (walkColors (liftColoring hn c) w).length = 1 := by rw [hcols]; rfl
          rw [length_walkColors] at hlen'; omega
        all_goals
          exact Sum.inl_ne_inr
            (hw (Sum.inl (c ⟨revSpanArc hn⟩)) (by simp [hcols]) (Sum.inr 0) (by simp [hcols]))
      · have hno_inr : ∀ b : Fin 2, Sum.inr b ∉ walkColors (liftColoring hn c) w := by
          intro b; fin_cases b <;> assumption
        obtain ⟨s₀, t₀, w₀, hw₀⟩ := exists_walk_in_reversedSpan hn c w (by omega) hno_inr
        have hlen₀ : w₀.length = l := by
          have := congrArg List.length hw₀; simpa [length_walkColors, hlen] using this.symm
        refine hnoF ⟨s₀, t₀, w₀, hlen₀, fun x hx y hy ↦ Sum.inl_injective (β := Fin 2) ?_⟩
        exact hw (Sum.inl x) (by rw [hw₀]; exact List.mem_map_of_mem hx)
          (Sum.inl y) (by rw [hw₀]; exact List.mem_map_of_mem hy)
  have hnoR' : ¬ HasRainbow D' (liftColoring hn c) k := by
    rintro ⟨s, t, w, hlen, hw⟩
    by_cases h1 : Sum.inr 1 ∈ walkColors (liftColoring hn c) w
    · have := (length_eq_one_of_inr_one_mem_walkColors hn c w h1).2; omega
    · by_cases h0 : Sum.inr 0 ∈ walkColors (liftColoring hn c) w
      · rcases walkColors_of_inr_zero_mem hn c w h0 with ⟨_, hcols | hcols⟩ | ⟨_, hcols | hcols⟩
        · have hlen' : (walkColors (liftColoring hn c) w).length = 1 := by rw [hcols]; rfl
          rw [length_walkColors] at hlen'; omega
        · have hlen' : (walkColors (liftColoring hn c) w).length = 2 := by rw [hcols]; rfl
          rw [length_walkColors] at hlen'; omega
        · have hlen' : (walkColors (liftColoring hn c) w).length = 2 := by rw [hcols]; rfl
          rw [length_walkColors] at hlen'; omega
        · rw [isWalkRainbow_iff, hcols] at hw; simp at hw
      · have hno_inr : ∀ b : Fin 2, Sum.inr b ∉ walkColors (liftColoring hn c) w := by
          intro b; fin_cases b <;> assumption
        obtain ⟨s₀, t₀, w₀, hw₀⟩ := exists_walk_in_reversedSpan hn c w (by omega) hno_inr
        have hlen₀ : w₀.length = k := by
          have := congrArg List.length hw₀; simpa [length_walkColors, hlen] using this.symm
        rw [isWalkRainbow_iff, hw₀, List.nodup_map_iff Sum.inl_injective] at hw
        exact hnoR ⟨s₀, t₀, w₀, hlen₀, hw⟩
  have hcard := card_le_transitiveWalkRamseyNumber_of_not_hasFlash_not_hasRainbow
    (isTournament_ofLinearOrder _) (isTrans_ofLinearOrder _) hnoF' hnoR'
  simp only [Fintype.card_fin, ← hn_def] at hcard
  omega

/-- For all `l ≥ 2` and `k ≥ 3`, there exists a tournament on `f(l, k) - 1` vertices such that
every edge coloring in any color palette `κ : Type u` contains an `l`-flash or a `k`-rainbow. -/
theorem exists_tournament_card_transitiveWalkRamseyNumber_sub_one_forcing.{u}
    {l k : ℕ} (hl : 2 ≤ l) (hk : 3 ≤ k) :
    ∃ T : Digraph (Fin (transitiveWalkRamseyNumber l k - 1)),
      T.IsTournament ∧
        ∀ (κ : Type u) (c : TauCeti.Assignment T.AdjHom κ),
          HasFlash T c l ∨ HasRainbow T c k := by
  have hn : 4 ≤ transitiveWalkRamseyNumber l k := four_le_transitiveWalkRamseyNumber hl hk
  exact ⟨reversedSpanTournament (transitiveWalkRamseyNumber l k - 1),
    isTournament_reversedSpanTournament (by omega),
    (isWalkRamseyForcing_iff_forall_type.{u}).mp
      (isWalkRamseyForcing_reversedSpanTournament hl hk)⟩

end ReversedSpan

/-! ### 3. General Tournament Coloring Lower Bound via Central Grid Slices -/

section LowerBound

private lemma grid_colorFlash_len_add_le {V : Type*} {T : Digraph V} {l n : ℕ}
    (x : V → PaperLib.Combinatorics.centralGridSlice l n)
    {c : TauCeti.Assignment T.AdjHom ℕ}
    (hstep : ∀ ⦃u v : V⦄ (e : T.AdjHom u v) (i : Fin n), c e = i.1 → (x u).1 i < (x v).1 i)
    (i : Fin n) {s t : V} (w : TauCeti.ArrowWalk T.AdjHom s t)
    (hw : IsWalkColorFlash c i.1 w) : (x s).1 i + w.length ≤ (x t).1 i := by
  induction w with
  | nil => simp
  | @cons u v p e ih =>
    obtain ⟨hp, hce⟩ := (isWalkColorFlash_cons_iff c i.1 p e).mp hw
    have hlt : (x u).1 i < (x v).1 i := hstep e i hce
    have hih := ih hp
    change (x s).1 i + (TauCeti.ArrowWalk.length p + 1) ≤ (x v).1 i
    omega

/-- Explicit Anderson-constant tournament coloring lower bound: for all `1 ≤ l` and `1 ≤ k`, every
finite tournament on at most `(11 / 36) * l^(k - 2) / √k` vertices admits an `ℕ`-coloring of its
arcs with neither `l`-flashes nor `k`-rainbows. -/
theorem exists_coloring_avoiding_of_card_le_centralSlice_bound
    {l k : ℕ} (hl : 1 ≤ l) (hk : 1 ≤ k) {V : Type*} [Fintype V]
    {T : Digraph V} (hT : T.IsTournament)
    (hcard : (Fintype.card V : ℝ) ≤
      (11 / 36 : ℝ) * (l : ℝ) ^ ((k : ℤ) - 2) / Real.sqrt k) :
    ∃ c : TauCeti.Assignment T.AdjHom ℕ, ¬ HasFlash T c l ∧ ¬ HasRainbow T c k := by
  rcases eq_or_lt_of_le hk with rfl | hk1
  · have hl_ge : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
    have hlinv : (l : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hl_ge
    have hrhs : (11 / 36 : ℝ) * (l : ℝ) ^ (((1 : ℕ) : ℤ) - 2) / Real.sqrt (1 : ℕ) < 1 := by
      have hexp : ((1 : ℕ) : ℤ) - 2 = -1 := by norm_num
      rw [hexp, zpow_neg_one, Nat.cast_one, Real.sqrt_one, div_one]
      nlinarith
    have hlt1 : Fintype.card V < 1 := by exact_mod_cast hcard.trans_lt hrhs
    have hempty : IsEmpty V := Fintype.card_eq_zero_iff.mp (by omega)
    exact ⟨Assignment.ofRelFun fun _ _ ↦ 0,
      fun ⟨s, _⟩ ↦ hempty.false s, fun ⟨s, _⟩ ↦ hempty.false s⟩
  · let n := k - 1
    have hn : 1 ≤ n := by omega
    have hslice := PaperLib.Combinatorics.card_centralGridSlice_ge hl hn
    have hzpow : (l : ℝ) ^ ((k : ℤ) - 2) = (l : ℝ) ^ (n - 1) := by
      have hexp : ((k : ℤ) - 2) = ((n - 1 : ℕ) : ℤ) := by omega
      rw [hexp, zpow_natCast]
    have hsqrt_le : Real.sqrt (n : ℕ) ≤ Real.sqrt (k : ℕ) :=
      Real.sqrt_le_sqrt (Nat.cast_le.mpr (by omega))
    have hsqrt_pos : (0 : ℝ) < Real.sqrt (n : ℕ) :=
      Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
    have hdiv_le : (l : ℝ) ^ (n - 1) / Real.sqrt (k : ℕ) ≤
        (l : ℝ) ^ (n - 1) / Real.sqrt (n : ℕ) :=
      div_le_div_of_nonneg_left (by positivity) hsqrt_pos hsqrt_le
    have hcard_le_real :
        (Fintype.card V : ℝ) ≤ ((PaperLib.Combinatorics.centralGridSlice l n).card : ℝ) := by
      calc (Fintype.card V : ℝ)
          ≤ (11 / 36 : ℝ) * (l : ℝ) ^ ((k : ℤ) - 2) / Real.sqrt k := hcard
        _ = (11 / 36 : ℝ) * ((l : ℝ) ^ (n - 1) / Real.sqrt k) := by rw [hzpow, mul_div_assoc]
        _ ≤ (11 / 36 : ℝ) * ((l : ℝ) ^ (n - 1) / Real.sqrt n) :=
            mul_le_mul_of_nonneg_left hdiv_le (by norm_num)
        _ ≤ ((PaperLib.Combinatorics.centralGridSlice l n).card : ℝ) := hslice
    have hcard_le :
        Fintype.card V ≤ Fintype.card (PaperLib.Combinatorics.centralGridSlice l n) := by
      rw [Fintype.card_coe]; exact_mod_cast hcard_le_real
    obtain ⟨x⟩ := Function.Embedding.nonempty_of_card_le hcard_le
    have hex : ∀ ⦃u v : V⦄, T.Adj u v → ∃ i : Fin n, (x u).1 i < (x v).1 i :=
      fun _ _ h ↦ PaperLib.Combinatorics.centralGridSlice_antichain (x _).2 (x _).2
        (Subtype.coe_ne_coe.mpr (x.injective.ne (hT.isLoopless.ne_of_adj h)))
    let c : TauCeti.Assignment T.AdjHom ℕ :=
      Assignment.ofAdjFun fun _ _ h ↦ (hex h).choose.1
    have hlt_n : ∀ ⦃u v : V⦄ (e : T.AdjHom u v), c e < n := fun _ _ e ↦ by
      simp only [c, Assignment.ofAdjFun_apply]; exact (hex e.down).choose.2
    have hstep : ∀ ⦃u v : V⦄ (e : T.AdjHom u v) (i : Fin n), c e = i.1 → (x u).1 i < (x v).1 i := by
      intro u v e i hce
      simp only [c, Assignment.ofAdjFun_apply] at hce
      have hi : (hex e.down).choose = i := Fin.ext hce
      rw [← hi]; exact (hex e.down).choose_spec
    refine ⟨c, ?_, ?_⟩
    · intro hF
      obtain ⟨a, s, t, w, hlen, hw⟩ :=
        (hasFlash_iff_exists_hasColorFlash c (Or.inl (by omega))).mp hF
      have hne : walkColors c w ≠ [] := by
        rw [← List.length_pos_iff, length_walkColors, hlen]; omega
      obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil _ hne
      have hab : b = a := hw b hb
      have ha_lt : a < n := by
        subst hab
        rw [walkColors_def, List.mem_map] at hb
        obtain ⟨arr, _, rfl⟩ := hb
        exact hlt_n arr.2.2
      let i : Fin n := ⟨a, ha_lt⟩
      have hlen_le := grid_colorFlash_len_add_le x hstep i w hw
      have hlo : 1 ≤ (x s).1 i :=
        ((PaperLib.Combinatorics.mem_centralGridSlice_iff.mp (x s).2).1 i).1
      have hhi : (x t).1 i ≤ l :=
        ((PaperLib.Combinatorics.mem_centralGridSlice_iff.mp (x t).2).1 i).2
      omega
    · rintro ⟨s, t, w, hlen, hw⟩
      have hsub : (walkColors c w).toFinset ⊆ Finset.range n := by
        intro a ha
        rw [List.mem_toFinset, walkColors_def, List.mem_map] at ha
        obtain ⟨arr, _, rfl⟩ := ha
        exact Finset.mem_range.mpr (hlt_n arr.2.2)
      have hcard_c : (walkColors c w).toFinset.card ≤ n := by
        simpa [Finset.card_range] using Finset.card_le_card hsub
      rw [List.toFinset_card_of_nodup (isWalkRainbow_iff c w |>.mp hw), length_walkColors,
        hlen] at hcard_c
      omega

/-- There exists a universal constant `C > 0` such that for all `1 ≤ l` and `1 ≤ k`, every finite
tournament on at most `C * l^(k - 2) / √k` vertices admits an `ℕ`-coloring of its arcs with neither
`l`-flashes nor `k`-rainbows. -/
theorem exists_const_forall_tournament_coloring_avoiding.{u} :
    ∃ C : ℝ, 0 < C ∧
      ∀ l k : ℕ, 1 ≤ l → 1 ≤ k →
        ∀ (V : Type u) [Fintype V] (T : Digraph V), T.IsTournament →
          (Fintype.card V : ℝ) ≤ C * (l : ℝ) ^ ((k : ℤ) - 2) / Real.sqrt k →
          ∃ c : TauCeti.Assignment T.AdjHom ℕ, ¬ HasFlash T c l ∧ ¬ HasRainbow T c k :=
  ⟨11 / 36, by norm_num, fun _ _ hl hk _ _ _ hT hcard ↦
    exists_coloring_avoiding_of_card_le_centralSlice_bound hl hk hT hcard⟩

/-- The literal unshifted `1`-indexed slice `{x ∈ [l]^n | ∑ x_i = ⌊l n / 2⌋}` written in
`main.tex` line 606 (at `n = k - 1`), omitting the `+ 1` shift of `centralGridSlice`. -/
def unshiftedGridSlice (l n : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset fun _ : Fin n ↦ Finset.Icc 1 l).filter
    fun x ↦ ∑ i : Fin n, x i = (l * n) / 2

lemma unshiftedGridSlice_def (l n : ℕ) :
    unshiftedGridSlice l n =
      (Fintype.piFinset fun _ : Fin n ↦ Finset.Icc 1 l).filter
        fun x ↦ ∑ i : Fin n, x i = (l * n) / 2 := rfl

@[simp, grind =]
theorem mem_unshiftedGridSlice_iff {l n : ℕ} {x : Fin n → ℕ} :
    x ∈ unshiftedGridSlice l n ↔ (∀ i, 1 ≤ x i ∧ x i ≤ l) ∧ ∑ i, x i = (l * n) / 2 := by
  simp [unshiftedGridSlice]

/-- At `l = 2`, the unshifted slice `{x ∈ {1, 2}^n | ∑ x_i = ⌊2 n / 2⌋ = n}` contains only the
all-ones tuple `fun _ ↦ 1`, hence has cardinality `1` for every `n : ℕ`. -/
theorem card_unshiftedGridSlice_two (n : ℕ) : (unshiftedGridSlice 2 n).card = 1 := by
  have heq : unshiftedGridSlice 2 n = {fun _ ↦ 1} := by
    ext x
    simp only [mem_unshiftedGridSlice_iff, Finset.mem_singleton, funext_iff,
      Nat.mul_div_right _ (by decide : 0 < 2)]
    refine ⟨fun ⟨hb, hsum⟩ i ↦ ?_, fun hx ↦ ?_⟩
    · by_contra hne
      have hgt : 1 < x i := lt_of_le_of_ne (hb i).1 (Ne.symm hne)
      have hsum_gt : ∑ _j : Fin n, 1 < ∑ j : Fin n, x j :=
        Finset.sum_lt_sum (fun j _ ↦ (hb j).1) ⟨i, Finset.mem_univ i, hgt⟩
      have hones : (∑ _j : Fin n, 1) = n := by simp [Finset.sum_const, smul_eq_mul]
      omega
    · refine ⟨fun i ↦ by rw [hx i]; decide, ?_⟩
      simp [hx, Finset.sum_const, smul_eq_mul]
  rw [heq, Finset.card_singleton]

/-- Proof-step counterexample for `main.tex` lines 606–608: there is **no** constant `C > 0` such
that the unshifted slice `X = unshiftedGridSlice l (k - 1)` satisfies `|X| ≥ C l^(k - 2) / √k` for
all positive integers `l` and `k` (at `l = 2`, `|X| = 1` whereas `2^(k - 2) / √k → ∞`). -/
theorem not_exists_const_card_unshiftedGridSlice_ge :
    ¬ ∃ C : ℝ, 0 < C ∧ ∀ l k : ℕ, 1 ≤ l → 1 ≤ k →
      C * (l : ℝ) ^ ((k : ℤ) - 2) / Real.sqrt k ≤
        ((unshiftedGridSlice l (k - 1)).card : ℝ) := by
  rintro ⟨C, hC, hbound⟩
  obtain ⟨d, hd⟩ := exists_nat_gt (1 / C)
  let m := d + 1
  let k := 2 ^ (2 * m) + 2
  have hk : 1 ≤ k := Nat.le_add_left 1 _
  have hle := hbound 2 k (by decide) hk
  have hcard : ((unshiftedGridSlice 2 (k - 1)).card : ℝ) = 1 := by
    exact_mod_cast card_unshiftedGridSlice_two (k - 1)
  rw [hcard] at hle
  have hsqrt_pos : (0 : ℝ) < Real.sqrt k := Real.sqrt_pos.mpr (by exact_mod_cast hk)
  have hle_mul : C * (2 : ℝ) ^ ((k : ℤ) - 2) ≤ Real.sqrt k := (div_le_one hsqrt_pos).mp hle
  have hzpow : (2 : ℝ) ^ ((k : ℤ) - 2) = (2 : ℝ) ^ (2 ^ (2 * m)) := by
    have hexp : ((k : ℤ) - 2) = ((2 ^ (2 * m) : ℕ) : ℤ) := by dsimp [k]; omega
    rw [hexp, zpow_natCast]
  have hsqrt_le : Real.sqrt k ≤ (2 : ℝ) ^ m + 1 := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ m + 1)]
    refine Real.sqrt_le_sqrt ?_
    have hk_cast : (k : ℝ) = ((2 : ℝ) ^ m) ^ 2 + 2 := by
      dsimp [k]; push_cast; rw [← pow_mul, mul_comm]
    have hpow_ge : (2 : ℝ) ≤ (2 : ℝ) ^ m := by
      exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_pos d)
    rw [hk_cast]; nlinarith
  have hnat_step : m * (2 ^ m + 1) ≤ 2 ^ (2 ^ (2 * m)) := by
    have hsucc : 2 ^ m + 1 ≤ 2 ^ (m + 1) := by
      have hpos : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
      calc 2 ^ m + 1 ≤ 2 ^ m + 2 ^ m := Nat.add_le_add_left hpos _
        _ = 2 ^ (m + 1) := by ring
    have hexp_le : 2 * m + 1 ≤ 2 ^ (2 * m) := by
      have hlt := Nat.lt_two_pow_self (n := 2 * m)
      omega
    calc m * (2 ^ m + 1)
        ≤ 2 ^ m * (2 ^ m + 1) := Nat.mul_le_mul_right _ (Nat.lt_two_pow_self (n := m)).le
      _ ≤ 2 ^ m * 2 ^ (m + 1) := Nat.mul_le_mul_left _ hsucc
      _ = 2 ^ (2 * m + 1) := by rw [← pow_add]; ring_nf
      _ ≤ 2 ^ (2 ^ (2 * m)) := Nat.pow_le_pow_right (by decide) hexp_le
  have hreal_step : (m : ℝ) * ((2 : ℝ) ^ m + 1) ≤ (2 : ℝ) ^ (2 ^ (2 * m)) := by
    exact_mod_cast hnat_step
  have hmC : 1 < C * (m : ℝ) := by
    have hdC : 1 < (d : ℝ) * C := (div_lt_iff₀ hC).mp hd
    have hm_gt : (d : ℝ) < (m : ℝ) := by exact_mod_cast Nat.lt_succ_self d
    nlinarith
  have hpos_rhs : (0 : ℝ) < (2 : ℝ) ^ m + 1 := by positivity
  have hlt_prod : (2 : ℝ) ^ m + 1 < (C * (m : ℝ)) * ((2 : ℝ) ^ m + 1) := by
    simpa only [one_mul] using mul_lt_mul_of_pos_right hmC hpos_rhs
  have hle_prod : (C * (m : ℝ)) * ((2 : ℝ) ^ m + 1) ≤ C * (2 : ℝ) ^ (2 ^ (2 * m)) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hreal_step hC.le
  rw [hzpow] at hle_mul
  linarith

end LowerBound

/-! ### 4. Open Problems and Random-Tournament Forcing Fraction -/

section OpenProblems

/-- The sublinear-in-`k` upper bound problem for transitive walk-Ramsey numbers: whether
`f(l, k) = o(k) · l^(k - 1)` uniformly over `l ≥ 1` as `k → ∞`. -/
def SublinearTransitiveWalkRamseyProblem : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ k₀ : ℕ, ∀ k, k₀ ≤ k → ∀ l, 1 ≤ l →
    (transitiveWalkRamseyNumber l k : ℝ) ≤ ε * (k : ℝ) * (l : ℝ) ^ (k - 1)

lemma sublinearTransitiveWalkRamseyProblem_def :
    SublinearTransitiveWalkRamseyProblem =
      (∀ ε : ℝ, 0 < ε → ∃ k₀ : ℕ, ∀ k, k₀ ≤ k → ∀ l, 1 ≤ l →
        (transitiveWalkRamseyNumber l k : ℝ) ≤ ε * (k : ℝ) * (l : ℝ) ^ (k - 1)) := rfl

@[grind =] theorem sublinearTransitiveWalkRamseyProblem_iff :
    SublinearTransitiveWalkRamseyProblem ↔
      ∀ ε : ℝ, 0 < ε → ∃ k₀ : ℕ, ∀ k, k₀ ≤ k → ∀ l, 1 ≤ l →
        (transitiveWalkRamseyNumber l k : ℝ) ≤ ε * (k : ℝ) * (l : ℝ) ^ (k - 1) := .rfl

/-- Conditional implication in standard Lean axioms: the Lefmann–Rödl–Thomas conjecture implies an
affirmative answer to `SublinearTransitiveWalkRamseyProblem`. -/
theorem sublinearTransitiveWalkRamseyProblem_of_lefmannRodlThomasConjecture
    (h : LefmannRodlThomasConjecture) : SublinearTransitiveWalkRamseyProblem := by
  rw [sublinearTransitiveWalkRamseyProblem_iff]
  intro ε hε
  obtain ⟨k₀, hk₀⟩ := exists_nat_gt (1 / ε)
  refine ⟨max 1 k₀, fun k hk l hl ↦ ?_⟩
  have hk1 : 1 ≤ k := (le_max_left 1 k₀).trans hk
  have hkk₀ : k₀ ≤ k := (le_max_right 1 k₀).trans hk
  rw [lefmannRodlThomasConjecture_iff.mp h l k hl hk1]
  push_cast
  have h1 : 1 ≤ ε * (k : ℝ) := by
    have hlt : 1 / ε < (k : ℝ) := hk₀.trans_le (Nat.cast_le.mpr hkk₀)
    have hmul := mul_lt_mul_of_pos_left hlt hε
    rw [mul_one_div_cancel hε.ne'] at hmul
    exact hmul.le
  have hpow : (0 : ℝ) ≤ (l : ℝ) ^ (k - 1) := by positivity
  simpa only [one_mul] using mul_le_mul_of_nonneg_right h1 hpow

private lemma finite_digraph_fin (n : ℕ) : Finite (Digraph (Fin n)) := by
  classical
  exact Finite.of_injective (fun D : Digraph (Fin n) ↦ D.Adj) fun D₁ D₂ h ↦ by
    cases D₁; cases D₂; cases h; rfl

/-- The set of labeled tournaments on `Fin n` is finite. -/
theorem finite_setOf_isTournament (n : ℕ) :
    ({T : Digraph (Fin n) | T.IsTournament}).Finite := by
  have := finite_digraph_fin n
  exact Set.toFinite _

/-- There are exactly `2 ^ n.choose 2` labeled tournaments on `Fin n`. -/
theorem ncard_setOf_isTournament (n : ℕ) :
    ({T : Digraph (Fin n) | T.IsTournament}).ncard = 2 ^ (n.choose 2) := by
  classical
  let D₀ := ofLinearOrder (inferInstance : LinearOrder (Fin n))
  let P := {p : Fin n × Fin n // p.1 < p.2}
  let mkAdj (b : P → Bool) (u v : Fin n) : Prop :=
    (∃ h : u < v, b ⟨(u, v), h⟩ = true) ∨ (∃ h : v < u, b ⟨(v, u), h⟩ = false)
  have hlt_fwd : ∀ (b : P → Bool) {u v : Fin n} (h : u < v),
      mkAdj b u v ↔ b ⟨(u, v), h⟩ = true := fun b _ _ h ↦
    ⟨fun hor ↦ hor.elim (fun ⟨_, hb⟩ ↦ hb) (fun ⟨hvu, _⟩ ↦ (lt_asymm h hvu).elim),
      fun hb ↦ Or.inl ⟨h, hb⟩⟩
  have hlt_bwd : ∀ (b : P → Bool) {u v : Fin n} (h : u < v),
      mkAdj b v u ↔ b ⟨(u, v), h⟩ = false := fun b _ _ h ↦
    ⟨fun hor ↦ hor.elim (fun ⟨hvu, _⟩ ↦ (lt_asymm h hvu).elim) (fun ⟨_, hb⟩ ↦ hb),
      fun hb ↦ Or.inr ⟨h, hb⟩⟩
  let e : {T : Digraph (Fin n) // T.IsTournament} ≃ (P → Bool) :=
    { toFun := fun T p ↦ if T.1.Adj p.1.1 p.1.2 then true else false
      invFun := fun b ↦ ⟨⟨mkAdj b⟩, by
        rw [isTournament_iff_isLoopless_and_forall_ne, isLoopless_iff]
        refine ⟨fun u hu ↦ hu.elim (fun ⟨h, _⟩ ↦ lt_irrefl u h) (fun ⟨h, _⟩ ↦ lt_irrefl u h),
          fun u v hne ↦ ?_⟩
        rcases lt_or_gt_of_ne hne with h | h
        · change mkAdj b u v ↔ ¬ mkAdj b v u
          rw [hlt_fwd b h, hlt_bwd b h]; cases b ⟨(u, v), h⟩ <;> simp
        · change mkAdj b u v ↔ ¬ mkAdj b v u
          rw [hlt_bwd b h, hlt_fwd b h]; cases b ⟨(v, u), h⟩ <;> simp⟩
      left_inv := fun ⟨T, hT⟩ ↦ by
        apply Subtype.ext; ext u v
        dsimp only
        rcases lt_trichotomy u v with h | rfl | h
        · exact (hlt_fwd (fun p ↦ if T.Adj p.1.1 p.1.2 then true else false) h).trans (by simp)
        · simp [mkAdj, hT.isLoopless.not_adj_self u]
        · exact (hlt_bwd (fun p ↦ if T.Adj p.1.1 p.1.2 then true else false) h).trans
            (by simp [hT.adj_iff_not_adj (ne_of_gt h)])
      right_inv := fun b ↦ by
        funext ⟨⟨u, v⟩, huv⟩
        dsimp only
        simp only [hlt_fwd b huv]
        cases b ⟨(u, v), huv⟩ <;> simp }
  have hP : Nat.card P = n.choose 2 := by
    have heq : D₀.arcSet = {p : Fin n × Fin n | p.1 < p.2} := by
      ext ⟨u, v⟩; exact ofLinearOrder_adj _ u v
    have hcard :=
      (isTournament_ofLinearOrder (inferInstance : LinearOrder (Fin n))).arcCount_eq_choose_two
    rw [arcCount_def, Fintype.card_fin, heq, Set.ncard_def] at hcard
    exact hcard
  rw [Set.ncard_def]
  calc Nat.card {T : Digraph (Fin n) | T.IsTournament}
      = Nat.card (P → Bool) := Nat.card_congr e
    _ = Nat.card Bool ^ Nat.card P := Nat.card_fun
    _ = 2 ^ (n.choose 2) := by rw [Nat.card_eq_fintype_card, Fintype.card_bool, hP]

/-- The fraction of labeled tournaments on `Fin n` that are `(l, k)`-walk-Ramsey forcing,
measuring the probability that a uniformly random labeled tournament on `n` vertices forces an
`l`-flash or a `k`-rainbow in every edge coloring. -/
noncomputable def walkRamseyForcingFraction (n l k : ℕ) : ℝ :=
  (({T : Digraph (Fin n) | T.IsTournament ∧ IsWalkRamseyForcing T l k}).ncard : ℝ) /
    (({T : Digraph (Fin n) | T.IsTournament}).ncard : ℝ)

lemma walkRamseyForcingFraction_def (n l k : ℕ) :
    walkRamseyForcingFraction n l k =
      (({T : Digraph (Fin n) | T.IsTournament ∧ IsWalkRamseyForcing T l k}).ncard : ℝ) /
        (({T : Digraph (Fin n) | T.IsTournament}).ncard : ℝ) := rfl

/-- The forcing fraction is always nonnegative. -/
theorem walkRamseyForcingFraction_nonneg (n l k : ℕ) :
    0 ≤ walkRamseyForcingFraction n l k := by
  rw [walkRamseyForcingFraction_def]
  positivity

/-- The forcing fraction is always at most `1`. -/
theorem walkRamseyForcingFraction_le_one (n l k : ℕ) :
    walkRamseyForcingFraction n l k ≤ 1 := by
  rw [walkRamseyForcingFraction_def]
  have hle : ({T : Digraph (Fin n) | T.IsTournament ∧ IsWalkRamseyForcing T l k}).ncard ≤
      ({T : Digraph (Fin n) | T.IsTournament}).ncard :=
    Set.ncard_le_ncard (fun _ h ↦ h.1) (finite_setOf_isTournament n)
  exact div_le_one_of_le₀ (Nat.cast_le.mpr hle) (Nat.cast_nonneg _)

/-- Below Anderson's central-slice threshold, no tournament on `Fin n` is `(l, k)`-walk-Ramsey
forcing, so the forcing fraction vanishes. -/
theorem walkRamseyForcingFraction_eq_zero_of_le_anderson_bound {n l k : ℕ}
    (hl : 1 ≤ l) (hk : 1 ≤ k)
    (hn : (n : ℝ) ≤ (11 / 36 : ℝ) * (l : ℝ) ^ ((k : ℤ) - 2) / Real.sqrt k) :
    walkRamseyForcingFraction n l k = 0 := by
  rw [walkRamseyForcingFraction_def]
  have hempty : {T : Digraph (Fin n) | T.IsTournament ∧ IsWalkRamseyForcing T l k} = ∅ := by
    ext T
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hT hforce
    obtain ⟨c, hnoF, hnoR⟩ := exists_coloring_avoiding_of_card_le_centralSlice_bound hl hk hT
      (by simpa [Fintype.card_fin] using hn)
    exact (hforce c).elim hnoF hnoR
  rw [hempty, Set.ncard_empty, Nat.cast_zero, zero_div]

/-- Strictly above `t(l, k)`, every tournament on `Fin n` is `(l, k)`-walk-Ramsey forcing, so the
forcing fraction equals `1`. -/
theorem walkRamseyForcingFraction_eq_one_of_tournamentWalkRamseyNumber_lt {n l k : ℕ}
    (hn : tournamentWalkRamseyNumber l k < n) :
    walkRamseyForcingFraction n l k = 1 := by
  rw [walkRamseyForcingFraction_def]
  have hram : IsTournamentWalkRamsey n l k := tournamentWalkRamseyNumber_lt_iff.mp hn
  have heq : {T : Digraph (Fin n) | T.IsTournament ∧ IsWalkRamseyForcing T l k} =
      {T : Digraph (Fin n) | T.IsTournament} := by
    ext T
    simp only [Set.mem_ofPred_eq, and_iff_left_iff_imp]
    exact fun hT c ↦ (isTournamentWalkRamsey_iff.mp hram) T hT c
  rw [heq, ncard_setOf_isTournament]
  exact div_self (by positivity)

/-- For all `l ≥ 2` and `k ≥ 3`, the forcing fraction at `f(l, k) - 1` is strictly positive,
witnessed by `reversedSpanTournament (f(l, k) - 1)`. -/
theorem walkRamseyForcingFraction_pos_at_transitive_sub_one {l k : ℕ} (hl : 2 ≤ l) (hk : 3 ≤ k) :
    0 < walkRamseyForcingFraction (transitiveWalkRamseyNumber l k - 1) l k := by
  rw [walkRamseyForcingFraction_def, ncard_setOf_isTournament]
  have hn : 4 ≤ transitiveWalkRamseyNumber l k := four_le_transitiveWalkRamseyNumber hl hk
  have hfin : ({T : Digraph (Fin (transitiveWalkRamseyNumber l k - 1)) |
      T.IsTournament ∧ IsWalkRamseyForcing T l k}).Finite :=
    (finite_setOf_isTournament _).subset fun _ h ↦ h.1
  have hne : ({T : Digraph (Fin (transitiveWalkRamseyNumber l k - 1)) |
      T.IsTournament ∧ IsWalkRamseyForcing T l k}).Nonempty :=
    ⟨reversedSpanTournament (transitiveWalkRamseyNumber l k - 1),
      isTournament_reversedSpanTournament (by omega),
      isWalkRamseyForcing_reversedSpanTournament hl hk⟩
  exact div_pos (Nat.cast_pos.mpr ((Set.ncard_pos hfin).mpr hne)) (by positivity)

end OpenProblems

/-! ### 5. Concrete `[Nontrivial]` Witnesses -/

section Witnesses

/-- Concrete positive and negative `[Nontrivial]` witnesses on `Fin 2` and `Fin 3` for
`reversedSpanTournament`, `IsWalkRamseyForcing`, and `walkRamseyForcingFraction`. -/
theorem exists_tournamentColorings_witnesses :
    Nontrivial (Fin 2) ∧ Nontrivial (Fin 3) ∧
      (reversedSpanTournament 3).IsTournament ∧
      ¬ (reversedSpanTournament 1).IsTournament ∧
      IsWalkRamseyForcing cycTournamentFinThree 2 2 ∧
      IsWalkRamseyForcing (reversedSpanTournament 3) 2 3 ∧
      ¬ IsWalkRamseyForcing (ofLinearOrder (inferInstance : LinearOrder (Fin 2))) 2 2 ∧
      walkRamseyForcingFraction 2 2 2 = 0 ∧
      0 < walkRamseyForcingFraction 3 2 3 ∧
      walkRamseyForcingFraction 3 2 2 = 1 := by
  have hf23 : transitiveWalkRamseyNumber 2 3 = 4 := by
    simpa using transitiveWalkRamseyNumber_two_left (k := 3) (by omega)
  have hrev1 : ¬ (reversedSpanTournament 1).IsTournament := fun h ↦
    h.isLoopless.not_adj_self 0 ((reversedSpanTournament_adj 1 0 0).mpr (Or.inr ⟨rfl, rfl⟩))
  have hrev3_force : IsWalkRamseyForcing (reversedSpanTournament 3) 2 3 := by
    have h := isWalkRamseyForcing_reversedSpanTournament (l := 2) (k := 3) (by omega) (by omega)
    rw [hf23] at h; exact h
  have hnot_force2 :
      ¬ IsWalkRamseyForcing (ofLinearOrder (inferInstance : LinearOrder (Fin 2))) 2 2 := by
    have h := (le_transitiveWalkRamseyNumber_iff (n := 2) (l := 2) (k := 2)).mp
      (by rw [transitiveWalkRamseyNumber_two_right])
    exact fun hf ↦ h (isTransitiveWalkRamsey_iff.mpr hf)
  have hfrac222 : walkRamseyForcingFraction 2 2 2 = 0 := by
    rw [walkRamseyForcingFraction_def]
    have hempty : {T : Digraph (Fin 2) | T.IsTournament ∧ IsWalkRamseyForcing T 2 2} = ∅ := by
      ext T
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro hT hforce
      have hno2 : ∀ {s t : Fin 2} (w : TauCeti.ArrowWalk T.AdjHom s t), w.length ≠ 2 := by
        intro s t w hlen
        cases w with
        | nil => simp at hlen
        | @cons x _ p e =>
          cases p with
          | nil => simp at hlen
          | @cons z _ q e' =>
            have hzx : z ≠ x := hT.isLoopless.ne_of_adj e'.down
            have hxt : x ≠ t := hT.isLoopless.ne_of_adj e.down
            have hzt : z = t := by fin_cases z <;> fin_cases x <;> fin_cases t <;> simp_all
            exact hT.isOriented.not_adj_symm e'.down (hzt ▸ e.down)
      rcases hforce (Assignment.ofRelFun fun _ _ ↦ 0) with ⟨_, _, w, hlen, _⟩ | ⟨_, _, w, hlen, _⟩
      exacts [hno2 w hlen, hno2 w hlen]
    rw [hempty, Set.ncard_empty, Nat.cast_zero, zero_div]
  have hfrac323 : 0 < walkRamseyForcingFraction 3 2 3 := by
    have h := walkRamseyForcingFraction_pos_at_transitive_sub_one (l := 2) (k := 3)
      (by omega) (by omega)
    simpa [hf23] using h
  have hfrac322 : walkRamseyForcingFraction 3 2 2 = 1 :=
    walkRamseyForcingFraction_eq_one_of_tournamentWalkRamseyNumber_lt
      (by rw [tournamentWalkRamseyNumber_two_right]; omega)
  exact ⟨inferInstance, inferInstance,
    isTournament_reversedSpanTournament (by omega),
    hrev1,
    isWalkRamseyForcing_two_of_not_isTrans isTournament_cycTournamentFinThree
      not_isTrans_cycTournamentFinThree 2,
    hrev3_force,
    hnot_force2,
    hfrac222,
    hfrac323,
    hfrac322⟩

end Witnesses

end Papers.arxiv_2305_13422
