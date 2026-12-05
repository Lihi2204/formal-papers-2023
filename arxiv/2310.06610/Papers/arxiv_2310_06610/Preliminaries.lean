module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shun-ichi Kimura, Takahiro Yamashita, "On
   variations of Yama Nim and Triangular Nim", arXiv:2310.06610,
   https://arxiv.org/abs/2310.06610v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ImpartialGame.Grundy
public import PaperLib.Combinatorics.ImpartialGame.Misere
public import PaperLib.Combinatorics.ImpartialGame.Yamasaki

/-!
# Preliminaries on Impartial Short Games, Grundy Numbers, and Yamasaki Misère Theory

This module formalizes Section 1 (`Preliminary`) of *On variations of Yama Nim and Triangular Nim*
(`arXiv:2310.06610`), connecting the paper's impartial short games to the canonical `Digraph`
infrastructure in `PaperLib.Combinatorics.ImpartialGame`.

## Main declarations

- `Papers.arxiv_2310_06610.prop_grundy`: partition characterization of Grundy values proved via
  disjunctive sum with the Nim-heap digraph `Digraph.nimHeap`.
- `Papers.arxiv_2310_06610.IsUniversallyMisereAdmissibleLiteral` and
  `Papers.arxiv_2310_06610.exists_fin_five_literalUniversal_not_universal`: counterexample on
  `Fin 5` documenting the source index typo in conditions `(i)` and `(ii)` of universal
  admissibility.
- `Papers.arxiv_2310_06610.not_remark_misere2_literal` and
  `Papers.arxiv_2310_06610.remark_misere2_repaired`: vacuity disproof of the unguarded literal
  formulation of Remark 2 (which omits `¬ G.IsSink m`) and the non-sink repaired version.
- `Papers.arxiv_2310_06610.remark_misere1` and
  `Papers.arxiv_2310_06610.prop_misereP`: Yamasaki's misère kernel and disjunctive sum results.

## Source correspondence

- `main.tex` Section 1 (`Preliminary`, lines 102–159):
  - Definition (impartial short game, lines 107–113): modeled by `G : Digraph V` with
    `WellFounded (flip G.Adj)` (loopfree) and `G.IsOutLocallyFinite` (finite options).
  - Proposition `\label{grundy}` (lines 126–130): `prop_grundy`.
  - Definition (final/normal phase, admissible, universally admissible, lines 134–149):
    `Digraph.IsFinalPhase`, `Digraph.IsNormalPhase`, `Digraph.IsMisereAdmissible`,
    `Digraph.IsUniversallyMisereAdmissible`, plus literal typo analysis in
    `IsUniversallyMisereAdmissibleLiteral` and `exists_fin_five_literalUniversal_not_universal`.
  - Remark `\label{misere1}` (line 151): `remark_misere1`.
  - Remark `\label{misere2}` (line 153): `not_remark_misere2_literal`, `remark_misere2_repaired`.
  - Proposition `\label{misereP}` (lines 155–159): `prop_misereP`.

## Formalization Notes

- Definition of universal admissibility (`main.tex:145-146`): conditions `(i)` and `(ii)` write
  `g(m) = 0` and `g(m) = 1` instead of `g(m') = 0` (`m'` normal) and `g(m') = 1` (`m'` final).
  The literal conditions become vacuously satisfied, separated on `Fin 5` by
  `exists_fin_five_literalUniversal_not_universal`.
- Remark `\ref{misere2}` (`main.tex:153`): literal statement omits `f(m) ≠ ∅` (`¬ G.IsSink m`); on
  any nonempty well-founded digraph a sink has `g(m) = 0` and empty options
  (`not_remark_misere2_literal`). Adding `¬ G.IsSink m` recovers the result
  (`remark_misere2_repaired`), matching the paper's subsequent applications.
-/

public section

namespace Papers.arxiv_2310_06610

open Function

section GrundyPartition

variable {V : Type*}

/-- Partition characterization of Grundy numbers: if `S : ℕ → Set V` partitions `V`
(`∀ s, ∃! i, s ∈ S i`) such that no move stays in the same part `S i` and every position in `S i`
can move to `S j` for every `j < i`, then `s ∈ S i ↔ G.grundy hwf hfin s = i`. Proved by
identifying `{(s, i) | s ∈ S i}` as the P-position kernel of the disjunctive sum
`G.cartSum Digraph.nimHeap`. -/
theorem prop_grundy {G : Digraph V} {hwf : WellFounded (flip G.Adj)} {hfin : G.IsOutLocallyFinite}
    (S : ℕ → Set V) (hpart : ∀ s : V, ∃! i : ℕ, s ∈ S i)
    (hstab : ∀ i : ℕ, ∀ s ∈ S i, ∀ t : V, G.Adj s t → t ∉ S i)
    (hdom : ∀ i : ℕ, ∀ s ∈ S i, ∀ j : ℕ, j < i → ∃ t : V, G.Adj s t ∧ t ∈ S j)
    (i : ℕ) (s : V) :
    s ∈ S i ↔ G.grundy hwf hfin s = i := by
  let GH := G.cartSum Digraph.nimHeap
  let hwfGH : WellFounded (flip GH.Adj) :=
    G.cartSum_wellFounded_flip hwf Digraph.nimHeap_wellFounded_flip
  let K : V × ℕ → Prop := fun p ↦ p.1 ∈ S p.2
  have hK : ∀ p : V × ℕ, GH.IsPPosition hwfGH p ↔ K p := by
    refine Digraph.isPPosition_iff_of_kernel hwfGH (K := K) ?_ ?_
    · rintro ⟨u, a⟩ ⟨v, b⟩ hua huv hvb
      rcases Digraph.cartSum_adj_iff.mp huv with ⟨huv', hab⟩ | ⟨huv', hab⟩
      · dsimp only at huv' hab
        rw [← hab] at hvb
        exact hstab a u hua v huv' hvb
      · dsimp only at huv' hab
        rw [Digraph.nimHeap_adj_iff] at hab
        rw [← huv'] at hvb
        obtain ⟨_, _, huniq⟩ := hpart u
        have heq : b = a := (huniq b hvb).trans (huniq a hua).symm
        omega
    · rintro ⟨u, k⟩ hnK
      obtain ⟨j, huj, _⟩ := hpart u
      have hne : j ≠ k := by
        intro hjk
        subst hjk
        exact hnK huj
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · refine ⟨(u, j), Digraph.cartSum_adj_iff.mpr (.inr ⟨rfl, ?_⟩), huj⟩
        exact Digraph.nimHeap_adj_iff.mpr hlt
      · obtain ⟨t, hut, htj⟩ := hdom j u huj k hgt
        exact ⟨(t, k), Digraph.cartSum_adj_iff.mpr (.inl ⟨hut, rfl⟩), htj⟩
  have hP : GH.IsPPosition hwfGH (s, i) ↔ G.grundy hwf hfin s = i := by
    rw [Digraph.isPPosition_cartSum_iff (hwfG := hwf) (hfinG := hfin)
      (hwfH := Digraph.nimHeap_wellFounded_flip)
      (hfinH := Digraph.nimHeap_isOutLocallyFinite) s i, Digraph.grundy_nimHeap i]
  exact (hK (s, i)).symm.trans hP

end GrundyPartition

section YamasakiNotes

variable {V : Type*}

/-- Literal variant of Yamasaki universal admissibility with unprimed `g(s) = 0` (`s` normal) in
condition `(i)` and `g(s) = 1` (`s` final) in condition `(ii)`, making both conditions vacuous. -/
def IsUniversallyMisereAdmissibleLiteral (G : Digraph V) (hwf : WellFounded (flip G.Adj))
    (hfin : G.IsOutLocallyFinite) : Prop :=
  (∀ s : V, G.grundy hwf hfin s = 1 → ¬ G.IsFinalPhase hwf hfin s →
    ∀ t : V, G.Adj s t → G.grundy hwf hfin s = 0 → ¬ G.IsFinalPhase hwf hfin s) ∧
  (∀ s : V, G.grundy hwf hfin s = 0 → G.IsFinalPhase hwf hfin s →
    ∀ t : V, G.Adj s t → G.grundy hwf hfin s = 1 → G.IsFinalPhase hwf hfin s) ∧
  (∀ s : V, 1 < G.grundy hwf hfin s →
    ∃ t₀ t₁ : V, G.Adj s t₀ ∧ G.Adj s t₁ ∧
      G.grundy hwf hfin t₀ = 0 ∧ G.grundy hwf hfin t₁ = 1 ∧
      (G.IsFinalPhase hwf hfin t₀ ↔ G.IsFinalPhase hwf hfin t₁))

private def finFiveLitAdj (i j : Fin 5) : Prop :=
  (i = 1 ∧ j = 0) ∨ (i = 2 ∧ (j = 0 ∨ j = 1)) ∨ (i = 3 ∧ j = 2) ∨ (i = 4 ∧ (j = 0 ∨ j = 3))

private def finFiveLitDigraph : Digraph (Fin 5) := ⟨finFiveLitAdj⟩

private lemma finFiveLit_wellFounded_flip : WellFounded (flip finFiveLitDigraph.Adj) :=
  Digraph.wellFounded_flip_of_measure (f := fun i : Fin 5 ↦ i.1) fun {i j} hij ↦ by
    change finFiveLitAdj i j at hij
    rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ <;> decide

private lemma finFiveLit_isOutLocallyFinite : finFiveLitDigraph.IsOutLocallyFinite :=
  fun _ ↦ Set.toFinite _

/-- Separating counterexample on `Fin 5` showing that `IsUniversallyMisereAdmissibleLiteral` does
not imply `Digraph.IsUniversallyMisereAdmissible`. -/
theorem exists_fin_five_literalUniversal_not_universal :
    ∃ (G : Digraph (Fin 5)) (hwf : WellFounded (flip G.Adj)) (hfin : G.IsOutLocallyFinite),
      IsUniversallyMisereAdmissibleLiteral G hwf hfin ∧
        ¬ G.IsUniversallyMisereAdmissible hwf hfin := by
  refine ⟨finFiveLitDigraph, finFiveLit_wellFounded_flip, finFiveLit_isOutLocallyFinite, ?_, ?_⟩
  · have hg0 : finFiveLitDigraph.grundy finFiveLit_wellFounded_flip
        finFiveLit_isOutLocallyFinite 0 = 0 :=
      finFiveLitDigraph.grundy_eq_zero_of_isSink <| Digraph.isSink_iff.mpr fun j hj ↦ by
        rcases hj with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> contradiction
    have hg1 : finFiveLitDigraph.grundy finFiveLit_wellFounded_flip
        finFiveLit_isOutLocallyFinite 1 = 1 := by
      refine finFiveLitDigraph.grundy_eq_iff.mpr ⟨fun j hj ↦ ?_, fun b hb ↦ ?_⟩
      · rcases hj with ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
        · simp [hg0]
        all_goals contradiction
      · have : b = 0 := by omega
        subst this
        exact ⟨0, Or.inl ⟨rfl, rfl⟩, hg0⟩
    have hg2 : finFiveLitDigraph.grundy finFiveLit_wellFounded_flip
        finFiveLit_isOutLocallyFinite 2 = 2 := by
      refine finFiveLitDigraph.grundy_eq_iff.mpr ⟨fun j hj ↦ ?_, fun b hb ↦ ?_⟩
      · rcases hj with ⟨h, _⟩ | ⟨_, rfl | rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩
        · contradiction
        · simp [hg0]
        · simp [hg1]
        all_goals contradiction
      · interval_cases b
        · exact ⟨0, Or.inr (.inl ⟨rfl, .inl rfl⟩), hg0⟩
        · exact ⟨1, Or.inr (.inl ⟨rfl, .inr rfl⟩), hg1⟩
    have hg3 : finFiveLitDigraph.grundy finFiveLit_wellFounded_flip
        finFiveLit_isOutLocallyFinite 3 = 0 := by
      refine finFiveLitDigraph.grundy_eq_iff.mpr ⟨fun j hj ↦ ?_, fun b hb ↦ ?_⟩
      · rcases hj with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨h, _⟩
        · contradiction
        · contradiction
        · simp [hg2]
        · contradiction
      · omega
    have hg4 : finFiveLitDigraph.grundy finFiveLit_wellFounded_flip
        finFiveLit_isOutLocallyFinite 4 = 1 := by
      refine finFiveLitDigraph.grundy_eq_iff.mpr ⟨fun j hj ↦ ?_, fun b hb ↦ ?_⟩
      · rcases hj with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl | rfl⟩
        · contradiction
        · contradiction
        · contradiction
        · simp [hg0]
        · simp [hg3]
      · have : b = 0 := by omega
        subst this
        exact ⟨0, Or.inr (.inr (.inr ⟨rfl, .inl rfl⟩)), hg0⟩
    have hf0 : finFiveLitDigraph.IsFinalPhase finFiveLit_wellFounded_flip
        finFiveLit_isOutLocallyFinite 0 :=
      Digraph.isFinalPhase_of_isSink <| Digraph.isSink_iff.mpr fun j hj ↦ by
        rcases hj with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> contradiction
    have hf1 : finFiveLitDigraph.IsFinalPhase finFiveLit_wellFounded_flip
        finFiveLit_isOutLocallyFinite 1 := by
      refine (Digraph.isFinalPhase_iff_of_grundy_eq_one hg1).mpr fun j hj _ ↦ ?_
      rcases hj with ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
      · exact hf0
      all_goals contradiction
    refine ⟨fun s hs1 _ _ _ hs0 ↦ by omega, fun s hs0 _ _ _ hs1 ↦ by omega, fun s hgs ↦ ?_⟩
    fin_cases s
    · rw [show (fun i : Fin 5 ↦ i) ⟨0, by decide⟩ = 0 from rfl, hg0] at hgs; omega
    · rw [show (fun i : Fin 5 ↦ i) ⟨1, by decide⟩ = 1 from rfl, hg1] at hgs; omega
    · exact ⟨0, 1, Or.inr (.inl ⟨rfl, .inl rfl⟩), Or.inr (.inl ⟨rfl, .inr rfl⟩),
        hg0, hg1, iff_of_true hf0 hf1⟩
    · rw [show (fun i : Fin 5 ↦ i) ⟨3, by decide⟩ = 3 from rfl, hg3] at hgs; omega
    · rw [show (fun i : Fin 5 ↦ i) ⟨4, by decide⟩ = 4 from rfl, hg4] at hgs; omega
  · have hg0 : finFiveLitDigraph.grundy finFiveLit_wellFounded_flip
        finFiveLit_isOutLocallyFinite 0 = 0 :=
      finFiveLitDigraph.grundy_eq_zero_of_isSink <| Digraph.isSink_iff.mpr fun j hj ↦ by
        rcases hj with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> contradiction
    have hg1 : finFiveLitDigraph.grundy finFiveLit_wellFounded_flip
        finFiveLit_isOutLocallyFinite 1 = 1 := by
      refine finFiveLitDigraph.grundy_eq_iff.mpr ⟨fun j hj ↦ ?_, fun b hb ↦ ?_⟩
      · rcases hj with ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
        · simp [hg0]
        all_goals contradiction
      · have : b = 0 := by omega
        subst this
        exact ⟨0, Or.inl ⟨rfl, rfl⟩, hg0⟩
    have hg2 : finFiveLitDigraph.grundy finFiveLit_wellFounded_flip
        finFiveLit_isOutLocallyFinite 2 = 2 := by
      refine finFiveLitDigraph.grundy_eq_iff.mpr ⟨fun j hj ↦ ?_, fun b hb ↦ ?_⟩
      · rcases hj with ⟨h, _⟩ | ⟨_, rfl | rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩
        · contradiction
        · simp [hg0]
        · simp [hg1]
        all_goals contradiction
      · interval_cases b
        · exact ⟨0, Or.inr (.inl ⟨rfl, .inl rfl⟩), hg0⟩
        · exact ⟨1, Or.inr (.inl ⟨rfl, .inr rfl⟩), hg1⟩
    have hg3 : finFiveLitDigraph.grundy finFiveLit_wellFounded_flip
        finFiveLit_isOutLocallyFinite 3 = 0 := by
      refine finFiveLitDigraph.grundy_eq_iff.mpr ⟨fun j hj ↦ ?_, fun b hb ↦ ?_⟩
      · rcases hj with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨h, _⟩
        · contradiction
        · contradiction
        · simp [hg2]
        · contradiction
      · omega
    have hg4 : finFiveLitDigraph.grundy finFiveLit_wellFounded_flip
        finFiveLit_isOutLocallyFinite 4 = 1 := by
      refine finFiveLitDigraph.grundy_eq_iff.mpr ⟨fun j hj ↦ ?_, fun b hb ↦ ?_⟩
      · rcases hj with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl | rfl⟩
        · contradiction
        · contradiction
        · contradiction
        · simp [hg0]
        · simp [hg3]
      · have : b = 0 := by omega
        subst this
        exact ⟨0, Or.inr (.inr (.inr ⟨rfl, .inl rfl⟩)), hg0⟩
    have hf0 : finFiveLitDigraph.IsFinalPhase finFiveLit_wellFounded_flip
        finFiveLit_isOutLocallyFinite 0 :=
      Digraph.isFinalPhase_of_isSink <| Digraph.isSink_iff.mpr fun j hj ↦ by
        rcases hj with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> contradiction
    have hnf3 : ¬ finFiveLitDigraph.IsFinalPhase finFiveLit_wellFounded_flip
        finFiveLit_isOutLocallyFinite 3 := by
      rw [Digraph.isFinalPhase_iff_of_grundy_eq_zero hg3]
      rintro (hsk | ⟨j, hj, hgj, _⟩)
      · exact hsk 2 (Or.inr (.inr (.inl ⟨rfl, rfl⟩)))
      · rcases hj with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨h, _⟩
        · contradiction
        · contradiction
        · omega
        · contradiction
    have hnf4 : ¬ finFiveLitDigraph.IsFinalPhase finFiveLit_wellFounded_flip
        finFiveLit_isOutLocallyFinite 4 := by
      rw [Digraph.isFinalPhase_iff_of_grundy_eq_one hg4]
      intro hf
      exact hnf3 (hf 3 (Or.inr (.inr (.inr ⟨rfl, .inr rfl⟩))) hg3)
    intro hu
    exact (Digraph.isUniversallyMisereAdmissible_iff.mp hu).1 4 hg4 hnf4 0
      (Or.inr (.inr (.inr ⟨rfl, .inl rfl⟩))) hg0 hf0

/-- Every universally misère-admissible game digraph is misère-admissible. -/
theorem remark_misere1 {G : Digraph V} {hwf : WellFounded (flip G.Adj)}
    {hfin : G.IsOutLocallyFinite} (hu : G.IsUniversallyMisereAdmissible hwf hfin) :
    G.IsMisereAdmissible hwf hfin :=
  hu.isMisereAdmissible

/-- Vacuity disproof for the unguarded non-sinkless hypothesis: on every nonempty well-founded
game digraph, there exists a sink position `s`, which has `G.grundy hwf hfin s = 0` and no options,
so the unguarded assumption `∀ s, G.grundy hwf hfin s = 0 → ∃ t, G.Adj s t ∧ ...` never holds. -/
theorem not_remark_misere2_literal [Nonempty V] (G : Digraph V) (hwf : WellFounded (flip G.Adj))
    (hfin : G.IsOutLocallyFinite) :
    ¬ (∀ s : V, G.grundy hwf hfin s = 0 → ∃ t : V, G.Adj s t ∧ G.grundy hwf hfin t = 1) := by
  intro hstep
  obtain ⟨s, _, hs⟩ := hwf.has_min Set.univ Set.univ_nonempty
  have hsk : G.IsSink s := Digraph.isSink_iff.mpr fun t ht ↦ hs t trivial ht
  obtain ⟨t, hst, _⟩ := hstep s (G.grundy_eq_zero_of_isSink hsk)
  exact hsk t hst

/-- Repaired phase-and-universality criterion with the required non-sink hypothesis `¬ G.IsSink s`:
if every non-sink position with Grundy value `0` has an option with Grundy value `1`, then every
position with Grundy value `≤ 1` is in the final phase, and misère admissibility implies
universal misère admissibility. -/
theorem remark_misere2_repaired {G : Digraph V} {hwf : WellFounded (flip G.Adj)}
    {hfin : G.IsOutLocallyFinite}
    (hstep : ∀ s : V, ¬ G.IsSink s → G.grundy hwf hfin s = 0 →
      ∃ t : V, G.Adj s t ∧ G.grundy hwf hfin t = 1) :
    (∀ s : V, G.grundy hwf hfin s ≤ 1 → G.IsFinalPhase hwf hfin s) ∧
      (G.IsMisereAdmissible hwf hfin → G.IsUniversallyMisereAdmissible hwf hfin) :=
  ⟨fun _ hs ↦ Digraph.isFinalPhase_of_forall_grundy_eq_zero hstep hs,
    fun hadm ↦ hadm.isUniversallyMisereAdmissible_of_forall_grundy_eq_zero hstep⟩

/-- Yamasaki's misère P-position characterization for misère-admissible game digraphs together with
preservation of universal misère admissibility under disjunctive sums `G.cartSum H`. -/
theorem prop_misereP :
    (∀ {V : Type*} {G : Digraph V} {hwf : WellFounded (flip G.Adj)} {hfin : G.IsOutLocallyFinite},
      G.IsMisereAdmissible hwf hfin → ∀ s : V,
        G.IsMiserePPosition hwf s ↔
          (G.grundy hwf hfin s = 0 ∧ ¬ G.IsFinalPhase hwf hfin s) ∨
            (G.grundy hwf hfin s = 1 ∧ G.IsFinalPhase hwf hfin s)) ∧
    (∀ {V W : Type*} {G : Digraph V} {H : Digraph W}
      {hwfG : WellFounded (flip G.Adj)} {hfinG : G.IsOutLocallyFinite}
      {hwfH : WellFounded (flip H.Adj)} {hfinH : H.IsOutLocallyFinite},
      G.IsUniversallyMisereAdmissible hwfG hfinG →
        H.IsUniversallyMisereAdmissible hwfH hfinH →
          (G.cartSum H).IsUniversallyMisereAdmissible
            (G.cartSum_wellFounded_flip hwfG hwfH) (hfinG.cartSum hfinH) ∧
            ∀ p : V × W,
              (G.cartSum H).IsFinalPhase
                (G.cartSum_wellFounded_flip hwfG hwfH) (hfinG.cartSum hfinH) p ↔
                G.IsFinalPhase hwfG hfinG p.1 ∧ H.IsFinalPhase hwfH hfinH p.2) :=
  ⟨fun hadm s ↦ Digraph.isMiserePPosition_iff_of_isMisereAdmissible hadm s,
    fun huG huH ↦ ⟨huG.cartSum huH, fun p ↦ Digraph.isFinalPhase_cartSum_iff huG huH p⟩⟩

end YamasakiNotes

end Papers.arxiv_2310_06610
