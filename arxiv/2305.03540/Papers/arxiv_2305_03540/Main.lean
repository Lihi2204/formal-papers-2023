module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. Ravindra, Sanghita Ghosh, and
   Abraham V. M., "Odd sun-free Triangulated Graphs are $S$-perfect", arXiv:2305.03540 (v1),
   https://arxiv.org/abs/2305.03540v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.Chordal.Defs
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import Papers.arxiv_2305_03540.Defs
public import Papers.arxiv_2305_03540.Errata.ExtendedSunRemark
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.Block

import Papers.arxiv_2305_03540.BalancedNeighborhood
import Papers.arxiv_2305_03540.ChordalBalanced
import Papers.arxiv_2305_03540.CyclesAndPaths
import Papers.arxiv_2305_03540.Errata.BipartiteCounterexample
import Papers.arxiv_2305_03540.Errata.EvenSunAndMainLemma
import Papers.arxiv_2305_03540.Errata.SimplicialAndNeighborhood
import Papers.arxiv_2305_03540.StructuralLemmas

/-!
# Main Characterization Theorem, Repaired Structural Corollaries, and Section 3 Conjecture

Main characterization theorem of G. Ravindra, Sanghita Ghosh, and Abraham V. M.,
*Odd sun-free Triangulated Graphs are $S$-perfect* (`main.tex`,
`arXiv:2305.03540v1`), proved under standard Lean axioms together with chordal repairs of
Lemmas `\ref{l3}` and `\ref{hamiltonian}`, the Section 3 Conjecture predicate (`\ref{main}`),
and non-vacuity checks on canonical chordal graphs and suns.

## Main declarations

- **Main characterization theorem (`\ref{main}`)**:
  `isSPerfect_of_isChordal_of_isOddSunFree`,
  `isSPerfect_iff_isOddSunFree_of_isChordal`,
  `isSPerfect_iff_isOddExtendedSunFree_of_isChordal`,
  `IsMinimalSImperfect.isSun_of_odd_of_isChordal`.
- **Chordal structural corollaries (`\ref{l3}`, `\ref{hamiltonian}`)**:
  `IsMinimalSImperfect.isBlock_univ_of_isChordal`,
  `IsMinimalSImperfect.isHamiltonian_of_isChordal`.
- **Section 3 Conjecture & refutation**:
  `SPerfectionConjecture`, `SPerfectionConjecture_def`, `SPerfectionConjecture_iff`,
  `not_sPerfectionConjecture`.
- **Intended-domain non-vacuity checks**:
  `isOddSunFree_completeSunFin_four`, `isSPerfect_completeSunFin_four`,
  `completeSunFin_five_chordal_sun_block_hamiltonian`,
  `sunGraphFin_three_chordal_sun_block_hamiltonian`.

## Source correspondence

`main.tex` (`arXiv:2305.03540v1`):
- Main Theorem `\ref{main}` (lines 121–123, 251–258).
- Lemma `\ref{l3}` under chordality (lines 154–156) and Lemma `\ref{hamiltonian}` (lines 178–185).
- Section 3 Conjecture (lines 262–270).

## Formalization Notes

- Lemma `\ref{l3}` fails for general minimal $S$-imperfect graphs (`g12Graph`) and is proved
  here under the chordality hypothesis (`IsMinimalSImperfect.isBlock_univ_of_isChordal`).
- The Section 3 Conjecture (`SPerfectionConjecture`) is refuted by `g18Graph`.
- `completeSunFin 5` provides an explicit minimal $S$-imperfect chordal odd $5$-sun without an
  induced $3$-sun.
-/

public section

namespace Papers.arxiv_2305_03540

open SimpleGraph

/-! ### 1. Main Characterization Theorem for Triangulated $S$-Perfect Graphs -/

section MainTheorem

/-- Every odd sun-free chordal (triangulated) graph is $S$-perfect. -/
theorem isSPerfect_of_isChordal_of_isOddSunFree {V : Type*} {G : SimpleGraph V}
    (hG : G.IsChordal) (hsun : IsOddSunFree G) : IsSPerfect G :=
  isSPerfect_of_isBalanced_closedNeighborMatrix
    (isBalanced_closedNeighborMatrix_of_isOddSunFree hG hsun)

/-- A chordal (triangulated) graph is $S$-perfect iff it is odd sun-free. -/
theorem isSPerfect_iff_isOddSunFree_of_isChordal {V : Type*} {G : SimpleGraph V}
    (hG : G.IsChordal) : IsSPerfect G ↔ IsOddSunFree G :=
  ⟨IsSPerfect.isOddSunFree, isSPerfect_of_isChordal_of_isOddSunFree hG⟩

/-- A chordal (triangulated) graph is $S$-perfect iff it is odd extended sun-free. -/
theorem isSPerfect_iff_isOddExtendedSunFree_of_isChordal {V : Type*} {G : SimpleGraph V}
    (hG : G.IsChordal) : IsSPerfect G ↔ IsOddExtendedSunFree G :=
  (isSPerfect_iff_isOddSunFree_of_isChordal hG).trans
    (isOddExtendedSunFree_iff_isOddSunFree G).symm

/-- Every finite chordal minimal $S$-imperfect graph is an odd $k$-sun. -/
theorem IsMinimalSImperfect.isSun_of_odd_of_isChordal {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hmin : IsMinimalSImperfect G) (hG : G.IsChordal) :
    ∃ k : ℕ, Odd k ∧ IsSun G k := by
  have hnot_free : ¬ IsOddSunFree G := fun hfree ↦
    hmin.not_isSPerfect (isSPerfect_of_isChordal_of_isOddSunFree hG hfree)
  rw [isOddSunFree_iff] at hnot_free
  push Not at hnot_free
  obtain ⟨k, hk, S, hS⟩ := hnot_free
  have hSuniv : S = Set.univ := by
    by_contra hne
    have hnot : ∃ v : V, v ∉ S := by
      by_contra! hall
      exact hne (Set.eq_univ_iff_forall.mpr hall)
    obtain ⟨v, hv⟩ := hnot
    let f : G.induce S ↪g G.deleteVertex v :=
      { toFun := fun x ↦ ⟨x.1, fun heq ↦ hv (heq ▸ x.2)⟩
        inj' := fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)
        map_rel_iff' := Iff.rfl }
    exact hS.not_isSPerfect_of_odd hk ((hmin.2 v).of_embedding f)
  subst hSuniv
  exact ⟨k, hk, (iso_isSun_iff G.induceUnivIso k).mp hS⟩

end MainTheorem

/-! ### 2. Chordal Block and Hamiltonicity Corollaries -/

section ChordalBlockAndHamiltonian

/-- Every finite chordal minimal $S$-imperfect graph forms a single block (`IsBlock Set.univ`). -/
theorem IsMinimalSImperfect.isBlock_univ_of_isChordal {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hmin : IsMinimalSImperfect G) (hG : G.IsChordal) :
    G.IsBlock Set.univ :=
  let ⟨_, _, hsun⟩ := hmin.isSun_of_odd_of_isChordal hG
  hsun.isBlock_univ

/-- Every finite chordal minimal $S$-imperfect graph is Hamiltonian. -/
theorem IsMinimalSImperfect.isHamiltonian_of_isChordal {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hmin : IsMinimalSImperfect G) (hG : G.IsChordal) :
    G.IsHamiltonian :=
  let ⟨_, _, hsun⟩ := hmin.isSun_of_odd_of_isChordal hG
  hsun.isHamiltonian

end ChordalBlockAndHamiltonian

/-! ### 3. Section 3 Conjecture and Refutation -/

section Conjecture

universe u

/-- The structural characterization conjecture for $S$-perfect graphs: a finite graph is
$S$-perfect iff it contains no induced cycle of length `3 * k + 1` or `3 * k + 2` (`1 ≤ k`) and
is odd super sun-free. -/
@[expose] def SPerfectionConjecture : Prop :=
  ∀ (V : Type u) [Finite V] (G : SimpleGraph V),
    IsSPerfect G ↔
      (∀ k : ℕ, 1 ≤ k →
        ¬ G.HasInducedCycle (3 * k + 1) ∧ ¬ G.HasInducedCycle (3 * k + 2)) ∧
      IsOddSuperSunFree G

lemma SPerfectionConjecture_def :
    SPerfectionConjecture.{u} =
      (∀ (V : Type u) [Finite V] (G : SimpleGraph V),
        IsSPerfect G ↔
          (∀ k : ℕ, 1 ≤ k →
            ¬ G.HasInducedCycle (3 * k + 1) ∧ ¬ G.HasInducedCycle (3 * k + 2)) ∧
          IsOddSuperSunFree G) := rfl

lemma SPerfectionConjecture_iff :
    SPerfectionConjecture.{u} ↔
      ∀ (V : Type u) [Finite V] (G : SimpleGraph V),
        IsSPerfect G ↔
          (∀ k : ℕ, 1 ≤ k →
            ¬ G.HasInducedCycle (3 * k + 1) ∧ ¬ G.HasInducedCycle (3 * k + 2)) ∧
          IsOddSuperSunFree G := Iff.rfl

/-- The `SPerfectionConjecture` fails in every universe, witnessed by `g18Graph` lifted to
`ULift.{u} (Fin 18)`. -/
theorem not_sPerfectionConjecture : ¬ SPerfectionConjecture.{u} := by
  intro hconj
  let G : SimpleGraph (ULift.{u} (Fin 18)) := g18Graph.comap ULift.down
  let e : G ≃g g18Graph :=
    { toEquiv := Equiv.ulift
      map_rel_iff' := Iff.rfl }
  have hrhs : (∀ k : ℕ, 1 ≤ k →
        ¬ G.HasInducedCycle (3 * k + 1) ∧ ¬ G.HasInducedCycle (3 * k + 2)) ∧
      IsOddSuperSunFree G := by
    refine ⟨fun k hk ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩,
      (iso_isOddSuperSunFree_iff e).mpr isOddSuperSunFree_g18Graph⟩
    · have h6 := eq_six_of_hasInducedCycle_g18Graph (by omega) ((e.hasInducedCycle_iff).mp h)
      omega
    · have h6 := eq_six_of_hasInducedCycle_g18Graph (by omega) ((e.hasInducedCycle_iff).mp h)
      omega
  have hsp : IsSPerfect G := ((SPerfectionConjecture_iff.mp hconj) _ G).mpr hrhs
  exact not_isSPerfect_g18Graph ((iso_isSPerfect_iff e).mp hsp)

end Conjecture

/-! ### 4. Intended-Domain Non-Vacuity Checks -/

section NonVacuity

/-- `completeSunFin 4` is odd sun-free. -/
theorem isOddSunFree_completeSunFin_four : IsOddSunFree (completeSunFin 4) := by
  classical
  rintro k hk ⟨S, hS⟩
  obtain ⟨hk3, v, u, hbij, -, -⟩ := (isSun_iff _ k).mp hS
  let _ : Fintype S := Fintype.ofFinite S
  have hcardS : Fintype.card S = 2 * k := by
    have hc := Fintype.card_of_bijective hbij
    rw [Fintype.card_sum, Fintype.card_fin] at hc
    omega
  have hle8 : Fintype.card S ≤ 8 := by
    have hle := Fintype.card_le_of_injective (Subtype.val : S → Fin 4 ⊕ Fin 4)
      Subtype.coe_injective
    simpa using hle
  have hk3_eq : k = 3 := by
    obtain ⟨m, rfl⟩ := hk
    omega
  subst hk3_eq
  exact not_hasInducedSun_three_completeSunFin (by decide) ⟨S, hS⟩

/-- `completeSunFin 4` is chordal, odd sun-free, and $S$-perfect (positive witness). -/
theorem isSPerfect_completeSunFin_four :
    (completeSunFin 4).IsChordal ∧
      IsOddSunFree (completeSunFin 4) ∧
      IsSPerfect (completeSunFin 4) :=
  ⟨isChordal_completeSunFin, isOddSunFree_completeSunFin_four,
    isSPerfect_of_isChordal_of_isOddSunFree isChordal_completeSunFin
      isOddSunFree_completeSunFin_four⟩

/-- `completeSunFin 5` is a finite chordal minimal $S$-imperfect odd $5$-sun that forms a
single block and is Hamiltonian (negative/imperfection witness). -/
theorem completeSunFin_five_chordal_sun_block_hamiltonian :
    (completeSunFin 5).IsChordal ∧
      IsMinimalSImperfect (completeSunFin 5) ∧
      IsSun (completeSunFin 5) 5 ∧
      (completeSunFin 5).IsBlock Set.univ ∧
      (completeSunFin 5).IsHamiltonian := by
  refine ⟨isChordal_completeSunFin_five, isMinimalSImperfect_completeSunFin_five, ?_,
    isMinimalSImperfect_completeSunFin_five.isBlock_univ_of_isChordal
      isChordal_completeSunFin_five,
    isMinimalSImperfect_completeSunFin_five.isHamiltonian_of_isChordal
      isChordal_completeSunFin_five⟩
  refine (isSun_iff _ 5).mpr ⟨by decide, Sum.inl, Sum.inr, ?_, by decide, fun i w ↦ ?_⟩
  · rw [show Sum.elim (Sum.inl : Fin 5 → Fin 5 ⊕ Fin 5) Sum.inr = id by ext (i | i) <;> rfl]
    exact Function.bijective_id
  · rcases w with w | w <;> simp

/-- `sunGraphFin 3` is a finite chordal minimal $S$-imperfect odd $3$-sun that forms a single
block and is Hamiltonian. -/
theorem sunGraphFin_three_chordal_sun_block_hamiltonian :
    (sunGraphFin 3).IsChordal ∧
      IsMinimalSImperfect (sunGraphFin 3) ∧
      IsSun (sunGraphFin 3) 3 ∧
      (sunGraphFin 3).IsBlock Set.univ ∧
      (sunGraphFin 3).IsHamiltonian :=
  ⟨isChordal_sunGraphFin_three, isMinimalSImperfect_sunGraphFin_three,
    isSun_sunGraphFin (by decide),
    isMinimalSImperfect_sunGraphFin_three.isBlock_univ_of_isChordal isChordal_sunGraphFin_three,
    isMinimalSImperfect_sunGraphFin_three.isHamiltonian_of_isChordal isChordal_sunGraphFin_three⟩

end NonVacuity

end Papers.arxiv_2305_03540
