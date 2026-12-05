module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guangjun Zhu, Hong Wang, "Projective
   dimension and regularity of edge ideals of some vertex-weighted oriented unicyclic graphs",
   arXiv:2309.10317v1, https://arxiv.org/abs/2309.10317v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_10317.SquarefreeEval

/-!
# Polarization Example and Weight-Condition Counterexample (`exm:1`, `exm:3`)

This module formalizes:

1. `exm_1_polarization` (`exm:1`, `main.tex:849-851`): explicit polarization of the edge ideal of
   a vertex-weighted directed 4-cycle with weights `(5, 3, 2, 4)`, plus `reg = 11` and `pd = 3`.
2. `exm_3_counterexample_weight` (`exm:3`, `main.tex:1126-1131`): 8-vertex oriented unicyclic
   graph with `w_6 = w_7 = 1` at vertices of degree `2`, proving `reg(I(D)) = 8 ≠ 7` and
   `pd(I(D)) = 6 ≠ 7` via Betti splitting.

## Source correspondence (`main.tex`)

* Section 2 (`exm:1`, `main.tex:849-851`): `exm_1_polarization`.
* Section 3 (`exm:3`, `main.tex:1126-1131`): `exm_3_counterexample_weight`.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2309_10317

private theorem squarefreeFamilyIdeal_eq_span {V k : Type} [Field k] {r : ℕ}
    (m : Fin r → Finset V) :
    TauCeti.squarefreeFamilyIdeal (k := k) m =
      Ideal.span (Set.range fun t : Fin r ↦ MvPolynomial.squarefreeMonomial k (m t)) := rfl

/-! ### 1. Example 2.9 (`exm:1`, `main.tex:849-851`): explicit polarization of a 4-cycle -/

section Example1

attribute [local instance] TauCeti.mvPolynomialGradedAlgebra

/-- Directed 4-cycle `0 → 1 → 2 → 3 → 0` of `exm:1` (`main.tex:849-851`). -/
def exm1Digraph : Digraph (Fin 4) where
  Adj i j := j = i + 1

/-- Vertex weights `(5, 3, 2, 4)` of `exm:1` (`main.tex:849-851`). -/
def exm1Weight : Fin 4 → ℕ := ![5, 3, 2, 4]

/-- **Example 2.9** (`exm:1`, `main.tex:849-851`): explicit weighted edge ideal, explicit
squarefree polarization generators, and `reg = 11`, `pd = 3` for the 4-cycle with weights
`(5, 3, 2, 4)`. -/
theorem exm_1_polarization {k : Type} [Field k] :
    IsDirectedCycle exm1Digraph ∧
    MvPolynomial.weightedEdgeIdeal k exm1Digraph exm1Weight =
      Ideal.span
        ({ MvPolynomial.X 0 * MvPolynomial.X 1 ^ 3,
           MvPolynomial.X 1 * MvPolynomial.X 2 ^ 2,
           MvPolynomial.X 2 * MvPolynomial.X 3 ^ 4,
           MvPolynomial.X 3 * MvPolynomial.X 0 ^ 5 } : Set (MvPolynomial (Fin 4) k)) ∧
    MvPolynomial.polarizeIdeal k exm1Weight
        (MvPolynomial.weightedEdgeIdeal k exm1Digraph exm1Weight) =
      Ideal.span
        ({ MvPolynomial.X (⟨0, ⟨0, by decide⟩⟩ : MvPolynomial.PolarVar exm1Weight) *
             MvPolynomial.X ⟨1, ⟨0, by decide⟩⟩ * MvPolynomial.X ⟨1, ⟨1, by decide⟩⟩ *
             MvPolynomial.X ⟨1, ⟨2, by decide⟩⟩,
           MvPolynomial.X ⟨1, ⟨0, by decide⟩⟩ * MvPolynomial.X ⟨2, ⟨0, by decide⟩⟩ *
             MvPolynomial.X ⟨2, ⟨1, by decide⟩⟩,
           MvPolynomial.X ⟨2, ⟨0, by decide⟩⟩ * MvPolynomial.X ⟨3, ⟨0, by decide⟩⟩ *
             MvPolynomial.X ⟨3, ⟨1, by decide⟩⟩ * MvPolynomial.X ⟨3, ⟨2, by decide⟩⟩ *
             MvPolynomial.X ⟨3, ⟨3, by decide⟩⟩,
           MvPolynomial.X ⟨3, ⟨0, by decide⟩⟩ * MvPolynomial.X ⟨0, ⟨0, by decide⟩⟩ *
             MvPolynomial.X ⟨0, ⟨1, by decide⟩⟩ * MvPolynomial.X ⟨0, ⟨2, by decide⟩⟩ *
             MvPolynomial.X ⟨0, ⟨3, by decide⟩⟩ * MvPolynomial.X ⟨0, ⟨4, by decide⟩⟩ } :
          Set (MvPolynomial (MvPolynomial.PolarVar exm1Weight) k)) ∧
    TauCeti.polyReg (TauCeti.ofIdealObj (Fin 4) k
      (MvPolynomial.weightedEdgeIdeal k exm1Digraph exm1Weight)
      (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal (Fin 4) k
        (MvPolynomial.isMonomialIdeal_weightedEdgeIdeal k exm1Digraph exm1Weight))) = 11 ∧
    TauCeti.polyPd (TauCeti.ofIdealObj (Fin 4) k
      (MvPolynomial.weightedEdgeIdeal k exm1Digraph exm1Weight)
      (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal (Fin 4) k
        (MvPolynomial.isMonomialIdeal_weightedEdgeIdeal k exm1Digraph exm1Weight))) = 3 := by
  have hcyc : IsDirectedCycle exm1Digraph := by
    refine ⟨by decide, exists_zmodEquiv_adj (R := exm1Digraph.Adj) (n := 4)
      (Fintype.card_fin 4) (by decide) (Equiv.refl (Fin 4)) fun i j ↦ by simp [exm1Digraph]⟩
  have hedge : MvPolynomial.weightedEdgeIdeal k exm1Digraph exm1Weight =
      Ideal.span
        ({ MvPolynomial.X 0 * MvPolynomial.X 1 ^ 3,
           MvPolynomial.X 1 * MvPolynomial.X 2 ^ 2,
           MvPolynomial.X 2 * MvPolynomial.X 3 ^ 4,
           MvPolynomial.X 3 * MvPolynomial.X 0 ^ 5 } : Set (MvPolynomial (Fin 4) k)) := by
    rw [MvPolynomial.weightedEdgeIdeal_def]
    congr 1; ext m
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨u, v, huv, rfl⟩
      fin_cases u <;> fin_cases v <;> simp [exm1Digraph, exm1Weight,
        MvPolynomial.weightedEdgeMonomial_def] at huv ⊢
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨0, 1, rfl, rfl⟩
      · exact ⟨1, 2, rfl, rfl⟩
      · exact ⟨2, 3, rfl, rfl⟩
      · exact ⟨3, 0, rfl, rfl⟩
  let e : Fin 4 ≃ {p : Fin 4 × Fin 4 // exm1Digraph.Adj p.1 p.2} :=
    { toFun := fun i ↦ ⟨(i, i + 1), rfl⟩
      invFun := fun p ↦ p.1.1
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨⟨u, v⟩, huv⟩ ↦ Subtype.ext (Prod.ext rfl huv.symm) }
  have hpol_fam := polarizeIdeal_weightedEdgeIdeal_eq_squarefreeFamily (k := k)
    hcyc.isLoopless exm1Weight exm1Weight e
  have gprod0 : MvPolynomial.squarefreeMonomial k (arcPolarFinset exm1Weight exm1Weight 0 1) =
      MvPolynomial.X (⟨0, ⟨0, by decide⟩⟩ : MvPolynomial.PolarVar exm1Weight) *
        MvPolynomial.X ⟨1, ⟨0, by decide⟩⟩ * MvPolynomial.X ⟨1, ⟨1, by decide⟩⟩ *
        MvPolynomial.X ⟨1, ⟨2, by decide⟩⟩ := by
    have hset : arcPolarFinset exm1Weight exm1Weight 0 1 =
        ({ ⟨0, ⟨0, by decide⟩⟩, ⟨1, ⟨0, by decide⟩⟩, ⟨1, ⟨1, by decide⟩⟩,
           ⟨1, ⟨2, by decide⟩⟩ } : Finset (MvPolynomial.PolarVar exm1Weight)) := by
      rw [arcPolarFinset_eq_comp]; decide
    rw [MvPolynomial.squarefreeMonomial_def, hset,
      Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_singleton]
    ring
  have gprod1 : MvPolynomial.squarefreeMonomial k (arcPolarFinset exm1Weight exm1Weight 1 2) =
      MvPolynomial.X (⟨1, ⟨0, by decide⟩⟩ : MvPolynomial.PolarVar exm1Weight) *
        MvPolynomial.X ⟨2, ⟨0, by decide⟩⟩ * MvPolynomial.X ⟨2, ⟨1, by decide⟩⟩ := by
    have hset : arcPolarFinset exm1Weight exm1Weight 1 2 =
        ({ ⟨1, ⟨0, by decide⟩⟩, ⟨2, ⟨0, by decide⟩⟩,
           ⟨2, ⟨1, by decide⟩⟩ } : Finset (MvPolynomial.PolarVar exm1Weight)) := by
      rw [arcPolarFinset_eq_comp]; decide
    rw [MvPolynomial.squarefreeMonomial_def, hset,
      Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
    ring
  have gprod2 : MvPolynomial.squarefreeMonomial k (arcPolarFinset exm1Weight exm1Weight 2 3) =
      MvPolynomial.X (⟨2, ⟨0, by decide⟩⟩ : MvPolynomial.PolarVar exm1Weight) *
        MvPolynomial.X ⟨3, ⟨0, by decide⟩⟩ * MvPolynomial.X ⟨3, ⟨1, by decide⟩⟩ *
        MvPolynomial.X ⟨3, ⟨2, by decide⟩⟩ * MvPolynomial.X ⟨3, ⟨3, by decide⟩⟩ := by
    have hset : arcPolarFinset exm1Weight exm1Weight 2 3 =
        ({ ⟨2, ⟨0, by decide⟩⟩, ⟨3, ⟨0, by decide⟩⟩, ⟨3, ⟨1, by decide⟩⟩,
           ⟨3, ⟨2, by decide⟩⟩, ⟨3, ⟨3, by decide⟩⟩ } :
          Finset (MvPolynomial.PolarVar exm1Weight)) := by
      rw [arcPolarFinset_eq_comp]; decide
    rw [MvPolynomial.squarefreeMonomial_def, hset,
      Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
    ring
  have gprod3 : MvPolynomial.squarefreeMonomial k (arcPolarFinset exm1Weight exm1Weight 3 0) =
      MvPolynomial.X (⟨3, ⟨0, by decide⟩⟩ : MvPolynomial.PolarVar exm1Weight) *
        MvPolynomial.X ⟨0, ⟨0, by decide⟩⟩ * MvPolynomial.X ⟨0, ⟨1, by decide⟩⟩ *
        MvPolynomial.X ⟨0, ⟨2, by decide⟩⟩ * MvPolynomial.X ⟨0, ⟨3, by decide⟩⟩ *
        MvPolynomial.X ⟨0, ⟨4, by decide⟩⟩ := by
    have hset : arcPolarFinset exm1Weight exm1Weight 3 0 =
        ({ ⟨3, ⟨0, by decide⟩⟩, ⟨0, ⟨0, by decide⟩⟩, ⟨0, ⟨1, by decide⟩⟩,
           ⟨0, ⟨2, by decide⟩⟩, ⟨0, ⟨3, by decide⟩⟩, ⟨0, ⟨4, by decide⟩⟩ } :
          Finset (MvPolynomial.PolarVar exm1Weight)) := by
      rw [arcPolarFinset_eq_comp]; decide
    rw [MvPolynomial.squarefreeMonomial_def, hset,
      Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_singleton]
    ring
  have hpol : MvPolynomial.polarizeIdeal k exm1Weight
      (MvPolynomial.weightedEdgeIdeal k exm1Digraph exm1Weight) =
      Ideal.span
        ({ MvPolynomial.X (⟨0, ⟨0, by decide⟩⟩ : MvPolynomial.PolarVar exm1Weight) *
             MvPolynomial.X ⟨1, ⟨0, by decide⟩⟩ * MvPolynomial.X ⟨1, ⟨1, by decide⟩⟩ *
             MvPolynomial.X ⟨1, ⟨2, by decide⟩⟩,
           MvPolynomial.X ⟨1, ⟨0, by decide⟩⟩ * MvPolynomial.X ⟨2, ⟨0, by decide⟩⟩ *
             MvPolynomial.X ⟨2, ⟨1, by decide⟩⟩,
           MvPolynomial.X ⟨2, ⟨0, by decide⟩⟩ * MvPolynomial.X ⟨3, ⟨0, by decide⟩⟩ *
             MvPolynomial.X ⟨3, ⟨1, by decide⟩⟩ * MvPolynomial.X ⟨3, ⟨2, by decide⟩⟩ *
             MvPolynomial.X ⟨3, ⟨3, by decide⟩⟩,
           MvPolynomial.X ⟨3, ⟨0, by decide⟩⟩ * MvPolynomial.X ⟨0, ⟨0, by decide⟩⟩ *
             MvPolynomial.X ⟨0, ⟨1, by decide⟩⟩ * MvPolynomial.X ⟨0, ⟨2, by decide⟩⟩ *
             MvPolynomial.X ⟨0, ⟨3, by decide⟩⟩ * MvPolynomial.X ⟨0, ⟨4, by decide⟩⟩ } :
          Set (MvPolynomial (MvPolynomial.PolarVar exm1Weight) k)) := by
    rw [hpol_fam, squarefreeFamilyIdeal_eq_span]
    congr 1; ext f
    simp only [Set.mem_range, Fin.exists_fin_succ, Fin.isValue, Set.mem_insert_iff,
      Set.mem_singleton_iff, Fin.exists_fin_zero, or_false]
    dsimp [e]
    rw [gprod0, gprod1, gprod2, gprod3]
    tauto
  have ⟨hreg, hpd⟩ := lem_9_weightedDirectedCycle (k := k) (w := exm1Weight)
    hcyc (by intro v; fin_cases v <;> decide)
  have harc : exm1Digraph.arcCount = 4 :=
    arcsAdjBool_arcCount ![(0, 1), (1, 2), (2, 3), (3, 0)] (by decide) fun u v ↦ by
      simp only [exm1Digraph]
      fin_cases u <;> fin_cases v <;> decide
  have hwsum : ∑ v : Fin 4, (exm1Weight v : ℤ) = 14 := by decide
  rw [harc, hwsum] at hreg
  rw [harc] at hpd
  exact ⟨hcyc, hedge, hpol, hreg, hpd⟩

end Example1

/-! ### 2. Example 3.7 (`exm:3`, `main.tex:1126-1131`): weight assumption cannot be dropped -/

section Example3

attribute [local instance] TauCeti.mvPolynomialGradedAlgebra

private theorem polyReg_of_ideal_eq_ex {V k : Type} [Field k] [Finite V]
    {I₁ I₂ : Ideal (MvPolynomial V k)}
    (h₁ : I₁.IsHomogeneous (TauCeti.mvPolynomialGrade V k))
    (h₂ : I₂.IsHomogeneous (TauCeti.mvPolynomialGrade V k))
    (heq : I₁ = I₂) :
    TauCeti.polyReg (TauCeti.ofIdealObj V k I₁ h₁) =
      TauCeti.polyReg (TauCeti.ofIdealObj V k I₂ h₂) :=
  TauCeti.polyReg_of_iso (CategoryTheory.eqToIso (by subst heq; rfl))

private theorem polyPd_of_ideal_eq_ex {V k : Type} [Field k] [Finite V]
    {I₁ I₂ : Ideal (MvPolynomial V k)}
    (h₁ : I₁.IsHomogeneous (TauCeti.mvPolynomialGrade V k))
    (h₂ : I₂.IsHomogeneous (TauCeti.mvPolynomialGrade V k))
    (heq : I₁ = I₂) :
    TauCeti.polyPd (TauCeti.ofIdealObj V k I₁ h₁) =
      TauCeti.polyPd (TauCeti.ofIdealObj V k I₂ h₂) :=
  TauCeti.polyPd_of_iso (CategoryTheory.eqToIso (by subst heq; rfl))

private def exm3Arcs : Fin 8 → Fin 8 × Fin 8 :=
  ![(0, 1), (1, 2), (2, 3), (3, 4), (4, 0), (0, 5), (5, 6), (6, 7)]

private theorem exm3Arcs_inj : Function.Injective exm3Arcs := by decide

/-- 8-vertex oriented unicyclic graph of `exm:3` (`main.tex:1126-1131`). -/
def exm3Digraph : Digraph (Fin 8) where
  Adj u v := arcsAdjBool exm3Arcs u v = true

/-- Vertex weights `(2, 2, 2, 2, 2, 1, 1, 2)` of `exm:3` (`main.tex:1126-1131`). -/
def exm3Weight : Fin 8 → ℕ := ![2, 2, 2, 2, 2, 1, 1, 2]

private def pvar3 (i : Fin 8) (j : ℕ) (hj : j < max 1 (exm3Weight i)) :
    MvPolynomial.PolarVar exm3Weight :=
  ⟨i, ⟨j, hj⟩⟩

private def exm3Gens : Fin 8 → Finset (MvPolynomial.PolarVar exm3Weight) :=
  ![ {pvar3 0 0 (by decide), pvar3 1 0 (by decide), pvar3 1 1 (by decide)},
     {pvar3 1 0 (by decide), pvar3 2 0 (by decide), pvar3 2 1 (by decide)},
     {pvar3 2 0 (by decide), pvar3 3 0 (by decide), pvar3 3 1 (by decide)},
     {pvar3 3 0 (by decide), pvar3 4 0 (by decide), pvar3 4 1 (by decide)},
     {pvar3 4 0 (by decide), pvar3 0 0 (by decide), pvar3 0 1 (by decide)},
     {pvar3 0 0 (by decide), pvar3 5 0 (by decide)},
     {pvar3 5 0 (by decide), pvar3 6 0 (by decide)},
     {pvar3 6 0 (by decide), pvar3 7 0 (by decide), pvar3 7 1 (by decide)} ]

private def exm3C5Digraph : Digraph (Fin 5) where
  Adj i j := j = i + 1

private def exm3C5Weight : Fin 5 → ℕ := fun _ ↦ 2

/-- Arc list of the 6-vertex subgraph `C_5 + (0 → 5)` inside `exm:3`. -/
@[expose] def exm3J2Arcs : Fin 6 → Fin 6 × Fin 6 :=
  ![(0, 1), (1, 2), (2, 3), (3, 4), (4, 0), (0, 5)]

/-- Injectivity of the arc list `exm3J2Arcs`. -/
theorem exm3J2Arcs_inj : Function.Injective exm3J2Arcs := by decide

/-- 6-vertex connected attached unicyclic graph `C_5` plus pendant arc `0 → 5`. -/
@[expose] def exm3J2Digraph : Digraph (Fin 6) where
  Adj u v := arcsAdjBool exm3J2Arcs u v = true

/-- Adjacency characterization for `exm3J2Digraph`. -/
theorem exm3J2Digraph_adj (u v : Fin 6) :
    exm3J2Digraph.Adj u v ↔ arcsAdjBool exm3J2Arcs u v = true :=
  Iff.rfl

/-- Vertex weights `(2, 2, 2, 2, 2, 1)` on `exm3J2Digraph`. -/
@[expose] def exm3J2Weight : Fin 6 → ℕ := ![2, 2, 2, 2, 2, 1]

/-- Definitional equation for `exm3J2Weight`. -/
theorem exm3J2Weight_def : exm3J2Weight = ![2, 2, 2, 2, 2, 1] :=
  rfl

/-- Proof that `exm3J2Digraph` satisfies `IsAttachedUnicyclic` with cycle `{0, 1, 2, 3, 4}`. -/
theorem exm3J2Digraph_isAttachedUnicyclic :
    IsAttachedUnicyclic exm3J2Digraph ({0, 1, 2, 3, 4} : Finset (Fin 6)) := by
  let C : Finset (Fin 6) := {0, 1, 2, 3, 4}
  have hCcard : C.card = 5 := by decide
  let e₀ : C ≃ Fin 5 :=
    { toFun := fun x ↦ ⟨x.1.val, by
        have hx := x.2
        simp only [C, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with hx | hx | hx | hx | hx <;> simp [hx]⟩
      invFun := fun i ↦ ⟨i.castLE (by omega), by fin_cases i <;> decide⟩
      left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (Fin.ext rfl)
      right_inv := fun _ ↦ Fin.ext rfl }
  have hcyc_C := exists_zmodEquiv_adj (R := fun u v : C ↦ exm3J2Digraph.Adj u.1 v.1)
    hCcard (by decide) e₀ fun i j ↦ by
      simp only [e₀, Equiv.coe_fn_symm_mk, exm3J2Digraph]
      fin_cases i <;> fin_cases j <;> decide
  let F := deleteSetArcs exm3J2Digraph C
  have hF_or : F.IsOriented := by
    intro u v huv hvu
    simp only [F, deleteSetArcs_adj, exm3J2Digraph] at huv hvu
    revert u v huv hvu
    decide
  have hF_acyc : F.toSimpleGraphInclusive.IsAcyclic := by
    refine isAcyclic_of_card_le_two ?_
    have hsub : F.toSimpleGraphInclusive.edgeSet ⊆ ({s((0 : Fin 6), 5)} : Set _) := by
      intro p hp
      induction p using Sym2.ind with
      | h x y =>
          rw [SimpleGraph.mem_edgeSet, Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj]
            at hp
          have hor : (x = 0 ∧ y = 5) ∨ (x = 5 ∧ y = 0) := by
            revert x y hp
            simp only [F, deleteSetArcs_adj, exm3J2Digraph]
            decide
          rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [Sym2.eq_swap]
    have hnc : F.toSimpleGraphInclusive.edgeSet.ncard ≤ 1 :=
      (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (by simp)
    rw [Nat.card_coe_set_eq]
    exact hnc.trans (by decide)
  have hF_sub : ∀ v : Fin 6, (F.inNeighborSet v).Subsingleton := by
    intro v x hx y hy
    simp only [F, Digraph.mem_inNeighborSet_iff, deleteSetArcs_adj, exm3J2Digraph] at hx hy
    revert v x y hx hy
    decide
  have hsrc : ∀ c ∈ C, F.IsSource c := by
    intro c hc x hxc
    simp only [F, deleteSetArcs_adj, exm3J2Digraph] at hxc
    revert c hc x hxc
    decide
  have hnsrc : ∀ v : Fin 6, v ∉ C → ¬ F.IsSource v := by
    intro v hv hs
    have hv5 : v = 5 := by clear hs; revert v hv; decide
    subst hv5
    exact hs.not_adj 0 (by simp only [F, C, deleteSetArcs_adj, exm3J2Digraph]; decide)
  exact ⟨by decide, hcyc_C, ⟨⟨hF_or, hF_acyc⟩, hF_sub⟩, hsrc, hnsrc⟩

private def exm3C5F1 : MvPolynomial.PolarVar exm3C5Weight → MvPolynomial.PolarVar exm3Weight
  | ⟨i, j⟩ => ⟨i.castLE (by omega), ⟨j.1, by fin_cases i <;> exact j.2⟩⟩

private theorem exm3C5F1_inj : Function.Injective exm3C5F1 := by
  rintro ⟨i₁, ⟨j₁, hj₁⟩⟩ ⟨i₂, ⟨j₂, hj₂⟩⟩ hab
  have hi : i₁ = i₂ :=
    Fin.ext (congrArg (fun p : MvPolynomial.PolarVar exm3Weight ↦ p.1.val) hab)
  subst hi
  have hj : j₁ = j₂ := congrArg (fun p : MvPolynomial.PolarVar exm3Weight ↦ p.2.val) hab
  subst hj
  rfl

private def exm3J2F : MvPolynomial.PolarVar exm3J2Weight → MvPolynomial.PolarVar exm3Weight
  | ⟨i, j⟩ => ⟨i.castLE (by omega), ⟨j.1, by fin_cases i <;> exact j.2⟩⟩

private theorem exm3J2F_inj : Function.Injective exm3J2F := by
  rintro ⟨i₁, ⟨j₁, hj₁⟩⟩ ⟨i₂, ⟨j₂, hj₂⟩⟩ hab
  have hi : i₁ = i₂ :=
    Fin.ext (congrArg (fun p : MvPolynomial.PolarVar exm3Weight ↦ p.1.val) hab)
  subst hi
  have hj : j₁ = j₂ := congrArg (fun p : MvPolynomial.PolarVar exm3Weight ↦ p.2.val) hab
  subst hj
  rfl

/-- **Example 3.7** (`exm:3`, `main.tex:1126-1131`): 8-vertex oriented unicyclic graph with
`w_6 = w_7 = 1` at vertices of degree `2`. While `exm3Digraph` has `8` arcs and weight sum `14`
(where `thm:3` would predict `reg = 7, pd = 7`), its true graded invariants are `reg = 8` and
`pd = 6`, demonstrating that `w(x) ≥ 2` when `d(x) ≠ 1` cannot be dropped. -/
theorem exm_3_counterexample_weight {k : Type} [Field k] :
    exm3Digraph.IsOriented ∧
    exm3Digraph.arcCount = 8 ∧
    ∑ v : Fin 8, (exm3Weight v : ℤ) = 14 ∧
    MvPolynomial.weightedEdgeIdeal k exm3Digraph exm3Weight =
      Ideal.span
        ({ MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2, MvPolynomial.X 1 * MvPolynomial.X 2 ^ 2,
           MvPolynomial.X 2 * MvPolynomial.X 3 ^ 2, MvPolynomial.X 3 * MvPolynomial.X 4 ^ 2,
           MvPolynomial.X 4 * MvPolynomial.X 0 ^ 2, MvPolynomial.X 0 * MvPolynomial.X 5,
           MvPolynomial.X 5 * MvPolynomial.X 6, MvPolynomial.X 6 * MvPolynomial.X 7 ^ 2 } :
          Set (MvPolynomial (Fin 8) k)) ∧
    TauCeti.polyReg (TauCeti.ofIdealObj (Fin 8) k
      (MvPolynomial.weightedEdgeIdeal k exm3Digraph exm3Weight)
      (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal (Fin 8) k
        (MvPolynomial.isMonomialIdeal_weightedEdgeIdeal k exm3Digraph exm3Weight))) = 8 ∧
    TauCeti.polyPd (TauCeti.ofIdealObj (Fin 8) k
      (MvPolynomial.weightedEdgeIdeal k exm3Digraph exm3Weight)
      (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal (Fin 8) k
        (MvPolynomial.isMonomialIdeal_weightedEdgeIdeal k exm3Digraph exm3Weight))) = 6 := by
  have hor : exm3Digraph.IsOriented := by
    intro u v huv hvu
    simp only [exm3Digraph] at huv hvu
    revert u v huv hvu; decide
  have harc : exm3Digraph.arcCount = 8 :=
    arcsAdjBool_arcCount exm3Arcs exm3Arcs_inj fun _ _ ↦ Iff.rfl
  have hwsum : ∑ v : Fin 8, (exm3Weight v : ℤ) = 14 := by decide
  have hedge : MvPolynomial.weightedEdgeIdeal k exm3Digraph exm3Weight =
      Ideal.span
        ({ MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2, MvPolynomial.X 1 * MvPolynomial.X 2 ^ 2,
           MvPolynomial.X 2 * MvPolynomial.X 3 ^ 2, MvPolynomial.X 3 * MvPolynomial.X 4 ^ 2,
           MvPolynomial.X 4 * MvPolynomial.X 0 ^ 2, MvPolynomial.X 0 * MvPolynomial.X 5,
           MvPolynomial.X 5 * MvPolynomial.X 6, MvPolynomial.X 6 * MvPolynomial.X 7 ^ 2 } :
          Set (MvPolynomial (Fin 8) k)) := by
    have hm0 : MvPolynomial.weightedEdgeMonomial k exm3Weight (exm3Arcs 0).1 (exm3Arcs 0).2 =
        MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2 := by
      simp [exm3Arcs, MvPolynomial.weightedEdgeMonomial_def, show exm3Weight 1 = 2 by decide]
    have hm1 : MvPolynomial.weightedEdgeMonomial k exm3Weight (exm3Arcs 1).1 (exm3Arcs 1).2 =
        MvPolynomial.X 1 * MvPolynomial.X 2 ^ 2 := by
      simp [exm3Arcs, MvPolynomial.weightedEdgeMonomial_def, show exm3Weight 2 = 2 by decide]
    have hm2 : MvPolynomial.weightedEdgeMonomial k exm3Weight (exm3Arcs 2).1 (exm3Arcs 2).2 =
        MvPolynomial.X 2 * MvPolynomial.X 3 ^ 2 := by
      simp [exm3Arcs, MvPolynomial.weightedEdgeMonomial_def, show exm3Weight 3 = 2 by decide]
    have hm3 : MvPolynomial.weightedEdgeMonomial k exm3Weight (exm3Arcs 3).1 (exm3Arcs 3).2 =
        MvPolynomial.X 3 * MvPolynomial.X 4 ^ 2 := by
      simp [exm3Arcs, MvPolynomial.weightedEdgeMonomial_def, show exm3Weight 4 = 2 by decide]
    have hm4 : MvPolynomial.weightedEdgeMonomial k exm3Weight (exm3Arcs 4).1 (exm3Arcs 4).2 =
        MvPolynomial.X 4 * MvPolynomial.X 0 ^ 2 := by
      simp [exm3Arcs, MvPolynomial.weightedEdgeMonomial_def, show exm3Weight 0 = 2 by decide]
    have hm5 : MvPolynomial.weightedEdgeMonomial k exm3Weight (exm3Arcs 5).1 (exm3Arcs 5).2 =
        MvPolynomial.X 0 * MvPolynomial.X 5 := by
      simp [exm3Arcs, MvPolynomial.weightedEdgeMonomial_def, show exm3Weight 5 = 1 by decide]
    have hm6 : MvPolynomial.weightedEdgeMonomial k exm3Weight (exm3Arcs 6).1 (exm3Arcs 6).2 =
        MvPolynomial.X 5 * MvPolynomial.X 6 := by
      simp [exm3Arcs, MvPolynomial.weightedEdgeMonomial_def, show exm3Weight 6 = 1 by decide]
    have hm7 : MvPolynomial.weightedEdgeMonomial k exm3Weight (exm3Arcs 7).1 (exm3Arcs 7).2 =
        MvPolynomial.X 6 * MvPolynomial.X 7 ^ 2 := by
      simp [exm3Arcs, MvPolynomial.weightedEdgeMonomial_def, show exm3Weight 7 = 2 by decide]
    rw [weightedEdgeIdeal_eq_span_arcs exm3Arcs exm3Weight fun _ _ ↦ Iff.rfl]
    congr 1; ext m
    simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨t, rfl⟩
      fin_cases t
      · exact Or.inl hm0
      · exact Or.inr (Or.inl hm1)
      · exact Or.inr (Or.inr (Or.inl hm2))
      · exact Or.inr (Or.inr (Or.inr (Or.inl hm3)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hm4))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hm5)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hm6))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hm7))))))
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact ⟨0, hm0⟩
      · exact ⟨1, hm1⟩
      · exact ⟨2, hm2⟩
      · exact ⟨3, hm3⟩
      · exact ⟨4, hm4⟩
      · exact ⟨5, hm5⟩
      · exact ⟨6, hm6⟩
      · exact ⟨7, hm7⟩
  let e : Fin 8 ≃ {p : Fin 8 × Fin 8 // exm3Digraph.Adj p.1 p.2} :=
    arcsEquiv exm3Arcs exm3Arcs_inj fun _ _ ↦ Iff.rfl
  have hpol_fam := polarizeIdeal_weightedEdgeIdeal_eq_squarefreeFamily (k := k)
    hor.isLoopless exm3Weight exm3Weight e
  have hm_arc : ∀ t : Fin 8,
      arcPolarFinset exm3Weight exm3Weight (e t).1.1 (e t).1.2 = exm3Gens t := fun t ↦ by
    have he_t : (e t).1 = exm3Arcs t := arcsEquiv_apply_fst _ _ _ t
    rw [arcPolarFinset_eq_comp, he_t]
    fin_cases t <;> decide
  have hpol : MvPolynomial.polarizeIdeal k exm3Weight
      (MvPolynomial.weightedEdgeIdeal k exm3Digraph exm3Weight) =
      TauCeti.squarefreeFamilyIdeal (k := k) exm3Gens := by
    rw [hpol_fam]; simp_rw [hm_arc]
  have hb := weightedEdge_minimalExponents_le (k := k) (w := exm3Weight) hor
    (by intro v; fin_cases v <;> decide)
  have ⟨_, hreg_pol, hpd_pol⟩ := lem_6_polarization_invariance (k := k) exm3Weight
    (MvPolynomial.isMonomialIdeal_weightedEdgeIdeal k exm3Digraph exm3Weight) hb
  -- Step 1: split on `pvar3 7 1` separating `U = exm3Gens 7` (`g₈`) from `J₁Gens` (`g₁..g₇`).
  let J₁Gens : Fin 7 → Finset (MvPolynomial.PolarVar exm3Weight) := fun t ↦ exm3Gens t.castSucc
  -- Step 2: evaluate `J₁ : g₈` = `C₅` + `(x₅₀)` (`reg = 6`, `pd = 5`).
  have hC5_cyc : IsDirectedCycle exm3C5Digraph := by
    refine ⟨by decide, exists_zmodEquiv_adj (R := exm3C5Digraph.Adj) (n := 5)
      (Fintype.card_fin 5) (by decide) (Equiv.refl (Fin 5)) fun i j ↦ by simp [exm3C5Digraph]⟩
  have ⟨hreg_C5, hpd_C5⟩ := lem_9_weightedDirectedCycle (k := k) (w := exm3C5Weight)
    hC5_cyc (fun _ ↦ le_rfl)
  have harc_C5 : exm3C5Digraph.arcCount = 5 :=
    arcsAdjBool_arcCount ![(0, 1), (1, 2), (2, 3), (3, 4), (4, 0)] (by decide) fun u v ↦ by
      simp only [exm3C5Digraph]
      fin_cases u <;> fin_cases v <;> decide
  have hw_C5 : ∑ v : Fin 5, (exm3C5Weight v : ℤ) = 10 := by decide
  rw [harc_C5, hw_C5] at hreg_C5
  rw [harc_C5] at hpd_C5
  have hb_C5 := weightedEdge_minimalExponents_le (k := k) (w := exm3C5Weight)
    hC5_cyc.isOriented (fun _ ↦ Nat.le_succ 1)
  have ⟨_, hreg_C5p, hpd_C5p⟩ := lem_6_polarization_invariance (k := k) exm3C5Weight
    (MvPolynomial.isMonomialIdeal_weightedEdgeIdeal k exm3C5Digraph exm3C5Weight) hb_C5
  let e_C5 : Fin 5 ≃ {p : Fin 5 × Fin 5 // exm3C5Digraph.Adj p.1 p.2} :=
    { toFun := fun i ↦ ⟨(i, i + 1), rfl⟩
      invFun := fun p ↦ p.1.1
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨⟨u, v⟩, huv⟩ ↦ Subtype.ext (Prod.ext rfl huv.symm) }
  have hC5_pol := polarizeIdeal_weightedEdgeIdeal_eq_squarefreeFamily (k := k)
    hC5_cyc.isLoopless exm3C5Weight exm3C5Weight e_C5
  let f₂ : Unit → MvPolynomial.PolarVar exm3Weight := fun _ ↦ pvar3 5 0 (by decide)
  have hf₂ : Function.Injective f₂ := fun _ _ _ ↦ rfl
  have hdisj12 : ∀ x y, exm3C5F1 x ≠ f₂ y := fun ⟨i, j⟩ _ h ↦ by
    have : i.val = 5 := congrArg Fin.val (congrArg Sigma.fst h)
    omega
  let I₁_C5 := MvPolynomial.polarizeIdeal k exm3C5Weight
    (MvPolynomial.weightedEdgeIdeal k exm3C5Digraph exm3C5Weight)
  let I₂_x5 : Ideal (MvPolynomial Unit k) := Ideal.span {MvPolynomial.X ()}
  have hI₁_hom := TauCeti.isHomogeneous_polarizeIdeal (k := k) exm3C5Weight
    (MvPolynomial.weightedEdgeIdeal k exm3C5Digraph exm3C5Weight)
  have hI₂_hom : I₂_x5.IsHomogeneous (TauCeti.mvPolynomialGrade Unit k) :=
    TauCeti.isHomogeneous_ideal_of_isMonomialIdeal Unit k
      (TauCeti.isMonomialIdeal_span_singleton_monomial (Finsupp.single () 1))
  have hI₁_bot : I₁_C5 ≠ ⊥ := by
    dsimp only [I₁_C5]
    rw [hC5_pol]; exact squarefreeFamilyIdeal_ne_bot (by decide) _
  have hI₁_top : I₁_C5 ≠ ⊤ := by
    dsimp only [I₁_C5]
    rw [hC5_pol]
    exact squarefreeFamilyIdeal_ne_top _ fun t ↦
      ⟨⟨t, ⟨0, lt_of_lt_of_le zero_lt_one (le_max_left 1 _)⟩⟩,
        by rw [mem_arcPolarFinset_iff]; exact Or.inl ⟨rfl, rfl⟩⟩
  have hI₂_bot : I₂_x5 ≠ ⊥ := by
    intro hb'
    have hX : (MvPolynomial.X () : MvPolynomial Unit k) = 0 :=
      (Submodule.eq_bot_iff _).mp hb' _ (Ideal.subset_span rfl)
    exact MvPolynomial.X_ne_zero () hX
  have hI₂_top : I₂_x5 ≠ ⊤ := by
    intro ht
    have h1 : (1 : MvPolynomial Unit k) ∈ I₂_x5 := ht ▸ Submodule.mem_top
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton'.mp h1
    have hcc := congrArg (MvPolynomial.constantCoeff (σ := Unit) (R := k)) hq
    simp at hcc
  have hJ1_col_eq :
      Ideal.map (MvPolynomial.rename exm3C5F1).toRingHom I₁_C5 ⊔
        Ideal.map (MvPolynomial.rename f₂).toRingHom I₂_x5 =
      TauCeti.squarefreeFamilyIdeal (k := k) (fun t ↦ J₁Gens t \ exm3Gens 7) := by
    let mC5 : Fin 5 → Finset (MvPolynomial.PolarVar exm3Weight) :=
      fun t ↦ exm3Gens (t.castLE (by omega))
    have hm_C5_eq : Ideal.map (MvPolynomial.rename exm3C5F1).toRingHom I₁_C5 =
        TauCeti.squarefreeFamilyIdeal (k := k) mC5 := by
      dsimp only [I₁_C5]
      rw [hC5_pol, squarefreeFamilyIdeal_eq_span, Ideal.map_span, squarefreeFamilyIdeal_eq_span]
      congr 1; ext f
      simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and]
      refine exists_congr fun t ↦ ?_
      have hset : (arcPolarFinset exm3C5Weight exm3C5Weight (e_C5 t).1.1 (e_C5 t).1.2).map
          ⟨exm3C5F1, exm3C5F1_inj⟩ = mC5 t := by
        rw [arcPolarFinset_eq_comp]
        change (arcPolarFinsetComp exm3C5Weight exm3C5Weight t (t + 1)).map
          ⟨exm3C5F1, exm3C5F1_inj⟩ = exm3Gens (t.castLE (by omega))
        fin_cases t <;> decide
      have hprod : (MvPolynomial.rename exm3C5F1).toRingHom
          (MvPolynomial.squarefreeMonomial k
            (arcPolarFinset exm3C5Weight exm3C5Weight (e_C5 t).1.1 (e_C5 t).1.2)) =
          MvPolynomial.squarefreeMonomial k (mC5 t) := by
        rw [← hset, MvPolynomial.squarefreeMonomial_def, MvPolynomial.squarefreeMonomial_def,
          Finset.prod_map, show (MvPolynomial.rename exm3C5F1).toRingHom =
            (MvPolynomial.rename (R := k) exm3C5F1).toRingHom from rfl, AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe, map_prod]
        simp [MvPolynomial.rename_X]
      rw [hprod]
    let m_x5 : Fin 1 → Finset (MvPolynomial.PolarVar exm3Weight) :=
      fun _ ↦ {pvar3 5 0 (by decide)}
    have hx5_eq : Ideal.map (MvPolynomial.rename f₂).toRingHom I₂_x5 =
        TauCeti.squarefreeFamilyIdeal (k := k) m_x5 := by
      rw [show I₂_x5 = Ideal.span {MvPolynomial.X ()} from rfl, Ideal.map_span,
        squarefreeFamilyIdeal_eq_span]
      congr 1; ext f
      simp [m_x5, f₂, MvPolynomial.squarefreeMonomial_def]
    rw [hm_C5_eq, hx5_eq]
    let mRed : Fin 6 → Finset (MvPolynomial.PolarVar exm3Weight) :=
      ![mC5 0, mC5 1, mC5 2, mC5 3, mC5 4, {pvar3 5 0 (by decide)}]
    have hsup_red : TauCeti.squarefreeFamilyIdeal (k := k) mC5 ⊔
        TauCeti.squarefreeFamilyIdeal (k := k) m_x5 =
        TauCeti.squarefreeFamilyIdeal (k := k) mRed := by
      refine le_antisymm (sup_le ?_ ?_) ?_
      · rw [squarefreeFamilyIdeal_eq_span, Ideal.span_le]
        rintro _ ⟨t, rfl⟩; dsimp only
        rw [squarefreeFamilyIdeal_eq_span]
        exact Ideal.subset_span ⟨t.castSucc, by fin_cases t <;> rfl⟩
      · rw [squarefreeFamilyIdeal_eq_span, Ideal.span_le]
        rintro _ ⟨_, rfl⟩; dsimp only
        rw [squarefreeFamilyIdeal_eq_span]
        exact Ideal.subset_span ⟨5, rfl⟩
      · rw [squarefreeFamilyIdeal_eq_span, Ideal.span_le]
        rintro _ ⟨t, rfl⟩; dsimp only
        fin_cases t
        · exact Ideal.mem_sup_left
            (by rw [squarefreeFamilyIdeal_eq_span]; exact Ideal.subset_span ⟨0, rfl⟩)
        · exact Ideal.mem_sup_left
            (by rw [squarefreeFamilyIdeal_eq_span]; exact Ideal.subset_span ⟨1, rfl⟩)
        · exact Ideal.mem_sup_left
            (by rw [squarefreeFamilyIdeal_eq_span]; exact Ideal.subset_span ⟨2, rfl⟩)
        · exact Ideal.mem_sup_left
            (by rw [squarefreeFamilyIdeal_eq_span]; exact Ideal.subset_span ⟨3, rfl⟩)
        · exact Ideal.mem_sup_left
            (by rw [squarefreeFamilyIdeal_eq_span]; exact Ideal.subset_span ⟨4, rfl⟩)
        · exact Ideal.mem_sup_right
            (by rw [squarefreeFamilyIdeal_eq_span]; exact Ideal.subset_span ⟨0, rfl⟩)
    rw [hsup_red]
    exact squarefreeFamilyIdeal_eq_of_cover mRed (fun t ↦ J₁Gens t \ exm3Gens 7)
      (by decide) (by decide)
  have ⟨hreg_J1c, hpd_J1c⟩ := two_blocks_injective_reg_pd exm3C5F1 exm3C5F1_inj f₂ hf₂ hdisj12
    hI₁_hom hI₁_bot hI₁_top hI₂_hom hI₂_bot hI₂_top
    (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal _ k
      (TauCeti.isMonomialIdeal_squarefreeFamilyIdeal _))
    hJ1_col_eq
  have hreg_I2 : TauCeti.polyReg (TauCeti.ofIdealObj Unit k I₂_x5 hI₂_hom) = 1 := by
    have hu : (MvPolynomial.X () : MvPolynomial Unit k) ∈ TauCeti.mvPolynomialGrade Unit k 1 :=
      TauCeti.X_mem_mvPolynomialGrade_one Unit k ()
    exact TauCeti.polyReg_ofIdealObj_span_singleton hu (MvPolynomial.X_ne_zero ()) hI₂_hom
  have hpd_I2 : TauCeti.polyPd (TauCeti.ofIdealObj Unit k I₂_x5 hI₂_hom) = 0 := by
    have hu : (MvPolynomial.X () : MvPolynomial Unit k) ∈ TauCeti.mvPolynomialGrade Unit k 1 :=
      TauCeti.X_mem_mvPolynomialGrade_one Unit k ()
    exact TauCeti.polyPd_ofIdealObj_span_singleton hu (MvPolynomial.X_ne_zero ()) hI₂_hom
  rw [hreg_C5p, hreg_C5, hreg_I2] at hreg_J1c
  rw [hpd_C5p, hpd_C5, hpd_I2] at hpd_J1c
  have hreg_J1c_val : TauCeti.polyReg (TauCeti.ofIdealObj _ k
      (TauCeti.squarefreeFamilyIdeal (k := k) (fun t ↦ J₁Gens t \ exm3Gens 7))
      (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal _ k
        (TauCeti.isMonomialIdeal_squarefreeFamilyIdeal _))) = (6 : WithBot ℤ) := by
    cases hr : TauCeti.polyReg (TauCeti.ofIdealObj _ k
        (TauCeti.squarefreeFamilyIdeal (k := k) (fun t ↦ J₁Gens t \ exm3Gens 7))
        (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal _ k
          (TauCeti.isMonomialIdeal_squarefreeFamilyIdeal _))) with
    | bot =>
        rw [hr, WithBot.bot_add, ← WithBot.coe_one, ← WithBot.coe_add] at hreg_J1c
        exact (WithBot.bot_ne_coe hreg_J1c).elim
    | coe r =>
        rw [hr] at hreg_J1c
        have h : r + 1 = 6 + 1 := WithBot.coe_eq_coe.mp hreg_J1c
        have hr6 : r = 6 := by omega
        rw [hr6]; rfl
  have hpd_J1c_val : TauCeti.polyPd (TauCeti.ofIdealObj _ k
      (TauCeti.squarefreeFamilyIdeal (k := k) (fun t ↦ J₁Gens t \ exm3Gens 7))
      (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal _ k
        (TauCeti.isMonomialIdeal_squarefreeFamilyIdeal _))) = (5 : WithBot ℕ) := by
    rw [hpd_J1c]; rfl
  -- Step 3: evaluate `J₁` (`g₁..g₇`) by splitting on `pvar3 6 0` into `g₇` and `J₂ = (g₁..g₆)`.
  let J₂Gens : Fin 6 → Finset (MvPolynomial.PolarVar exm3Weight) :=
    fun t ↦ exm3Gens t.castSucc.castSucc
  have hor_J2 : exm3J2Digraph.IsOriented := exm3J2Digraph_isAttachedUnicyclic.isOriented
  have harc_J2 : exm3J2Digraph.arcCount = 6 :=
    arcsAdjBool_arcCount exm3J2Arcs exm3J2Arcs_inj exm3J2Digraph_adj
  have hw_J2 : ∑ v : Fin 6, (exm3J2Weight v : ℤ) = 11 := by decide
  have ⟨hreg_J2t, hpd_J2t⟩ := thm_3_isAttachedUnicyclic (k := k) (w := exm3J2Weight)
    exm3J2Digraph_isAttachedUnicyclic (by intro v; fin_cases v <;> decide)
    (by
      intro v hdeg
      by_cases hv : v = 5
      · subst hv
        have hout : exm3J2Digraph.outDegree 5 = 0 := by
          rw [Digraph.outDegree_eq_zero_iff]
          intro y hy; simp only [exm3J2Digraph_adj] at hy; revert y hy; decide
        have hin : exm3J2Digraph.inDegree 5 = 1 := by
          have hin_set : exm3J2Digraph.inNeighborSet 5 = ({0} : Set (Fin 6)) := by
            ext x
            simp only [Digraph.mem_inNeighborSet_iff, Set.mem_singleton_iff, exm3J2Digraph_adj]
            fin_cases x <;> decide
          rw [Digraph.inDegree_def, hin_set, Set.ncard_singleton]
        omega
      · fin_cases v <;> first | exact absurd rfl hv | decide)
  rw [harc_J2, hw_J2] at hreg_J2t
  rw [harc_J2] at hpd_J2t
  have hb_J2 := weightedEdge_minimalExponents_le (k := k) (w := exm3J2Weight) hor_J2
    (by intro v; fin_cases v <;> decide)
  have ⟨_, hreg_J2p, hpd_J2p⟩ := lem_6_polarization_invariance (k := k) exm3J2Weight
    (MvPolynomial.isMonomialIdeal_weightedEdgeIdeal k exm3J2Digraph exm3J2Weight) hb_J2
  let e_J2 : Fin 6 ≃ {p : Fin 6 × Fin 6 // exm3J2Digraph.Adj p.1 p.2} :=
    arcsEquiv exm3J2Arcs exm3J2Arcs_inj exm3J2Digraph_adj
  have hJ2_pol := polarizeIdeal_weightedEdgeIdeal_eq_squarefreeFamily (k := k)
    hor_J2.isLoopless exm3J2Weight exm3J2Weight e_J2
  have hJ2_map : Ideal.map (MvPolynomial.rename exm3J2F).toRingHom
      (MvPolynomial.polarizeIdeal k exm3J2Weight
        (MvPolynomial.weightedEdgeIdeal k exm3J2Digraph exm3J2Weight)) =
      TauCeti.squarefreeFamilyIdeal (k := k) J₂Gens := by
    rw [hJ2_pol, squarefreeFamilyIdeal_eq_span, Ideal.map_span, squarefreeFamilyIdeal_eq_span]
    congr 1; ext f
    simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and]
    refine exists_congr fun t ↦ ?_
    have hset : (arcPolarFinset exm3J2Weight exm3J2Weight (e_J2 t).1.1 (e_J2 t).1.2).map
        ⟨exm3J2F, exm3J2F_inj⟩ = J₂Gens t := by
      have he_t : (e_J2 t).1 = exm3J2Arcs t := arcsEquiv_apply_fst _ _ _ t
      rw [arcPolarFinset_eq_comp, he_t]
      dsimp only [J₂Gens]
      fin_cases t <;> decide
    have hprod : (MvPolynomial.rename exm3J2F).toRingHom
        (MvPolynomial.squarefreeMonomial k
          (arcPolarFinset exm3J2Weight exm3J2Weight (e_J2 t).1.1 (e_J2 t).1.2)) =
        MvPolynomial.squarefreeMonomial k (J₂Gens t) := by
      rw [← hset, MvPolynomial.squarefreeMonomial_def, MvPolynomial.squarefreeMonomial_def,
        Finset.prod_map, show (MvPolynomial.rename exm3J2F).toRingHom =
          (MvPolynomial.rename (R := k) exm3J2F).toRingHom from rfl, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, map_prod]
      simp [MvPolynomial.rename_X]
    rw [hprod]
  have ⟨hreg_J2, hpd_J2⟩ := one_block_injective_reg_pd exm3J2F exm3J2F_inj
    (TauCeti.isHomogeneous_polarizeIdeal exm3J2Weight _)
    (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal _ k
      (TauCeti.isMonomialIdeal_squarefreeFamilyIdeal J₂Gens)) hJ2_map
  rw [hreg_J2p, hreg_J2t] at hreg_J2
  rw [hpd_J2p, hpd_J2t] at hpd_J2
  -- Evaluate `J₂ : g₇` = `({00}, g₂, g₃, g₄)` (`reg = 5`, `pd = 3`).
  let J₂ColRed : Fin 4 → Finset (MvPolynomial.PolarVar exm3Weight) :=
    ![ {pvar3 0 0 (by decide)}, exm3Gens 1, exm3Gens 2, exm3Gens 3 ]
  have hJ2_col_cover : TauCeti.squarefreeFamilyIdeal (k := k) (fun t ↦ J₂Gens t \ exm3Gens 6) =
      TauCeti.squarefreeFamilyIdeal (k := k) J₂ColRed :=
    squarefreeFamilyIdeal_eq_of_cover _ _ (by decide) (by decide)
  let S_J2 : Fin 2 → Finset (MvPolynomial.PolarVar exm3Weight) :=
    ![ {pvar3 0 0 (by decide)},
       { pvar3 1 0 (by decide), pvar3 2 0 (by decide), pvar3 2 1 (by decide),
         pvar3 3 0 (by decide), pvar3 3 1 (by decide), pvar3 4 0 (by decide),
         pvar3 4 1 (by decide) } ]
  let r_J2 : Fin 2 → ℕ := ![1, 3]
  let m_J2 : ∀ i : Fin 2, Fin (r_J2 i) → Finset (MvPolynomial.PolarVar exm3Weight)
    | 0 => ![ {pvar3 0 0 (by decide)} ]
    | 1 => ![ exm3Gens 1, exm3Gens 2, exm3Gens 3 ]
  have ⟨hreg_J2c_red, hpd_J2c_red⟩ := squarefreeFamilyIdeal_disjointBlocks_reg_pd (k := k)
    S_J2
    (fun i j hij ↦ Finset.disjoint_iff_inter_eq_empty.mpr
      (by fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide))
    r_J2 (by intro i; fin_cases i <;> decide) m_J2
    (by intro i t; fin_cases i <;> fin_cases t <;> decide)
    (by intro i t; fin_cases i <;> fin_cases t <;> decide)
    J₂ColRed (by decide) (by decide) ![1, 5] ![0, 2]
    (fun i ↦ by
      fin_cases i
      · exact (restrictFinset_one_reg_pd (S_J2 0) (m_J2 0) (by decide) (c := 1) (by decide)).1
      · exact (restrictFinset_privateVar_reg_pd (S_J2 1) (by decide) (m_J2 1)
          (fun t ↦ by fin_cases t <;> decide)
          ![pvar3 2 1 (by decide), pvar3 3 1 (by decide), pvar3 4 1 (by decide)]
          (fun t ↦ by fin_cases t <;> decide)
          (fun s t hst ↦ by
            fin_cases s <;> fin_cases t <;> first | exact absurd rfl hst | decide)
          (c := 7) (by decide)).1)
    (fun i ↦ by
      fin_cases i
      · exact (restrictFinset_one_reg_pd (S_J2 0) (m_J2 0) (by decide) (c := 1) (by decide)).2
      · exact (restrictFinset_privateVar_reg_pd (S_J2 1) (by decide) (m_J2 1)
          (fun t ↦ by fin_cases t <;> decide)
          ![pvar3 2 1 (by decide), pvar3 3 1 (by decide), pvar3 4 1 (by decide)]
          (fun t ↦ by fin_cases t <;> decide)
          (fun s t hst ↦ by
            fin_cases s <;> fin_cases t <;> first | exact absurd rfl hst | decide)
          (c := 7) (by decide)).2)
  have hreg_J2c : TauCeti.polyReg (TauCeti.ofIdealObj _ k
      (TauCeti.squarefreeFamilyIdeal (k := k) (fun t ↦ J₂Gens t \ exm3Gens 6))
      (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal _ k
        (TauCeti.isMonomialIdeal_squarefreeFamilyIdeal _))) = (5 : WithBot ℤ) := by
    rw [polyReg_of_ideal_eq_ex _ (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal _ k
      (TauCeti.isMonomialIdeal_squarefreeFamilyIdeal _)) hJ2_col_cover, hreg_J2c_red]; rfl
  have hpd_J2c : TauCeti.polyPd (TauCeti.ofIdealObj _ k
      (TauCeti.squarefreeFamilyIdeal (k := k) (fun t ↦ J₂Gens t \ exm3Gens 6))
      (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal _ k
        (TauCeti.isMonomialIdeal_squarefreeFamilyIdeal _))) = (3 : WithBot ℕ) := by
    rw [polyPd_of_ideal_eq_ex _ (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal _ k
      (TauCeti.isMonomialIdeal_squarefreeFamilyIdeal _)) hJ2_col_cover, hpd_J2c_red]; rfl
  have ⟨hreg_J1, hpd_J1⟩ := squarefreeFamilyIdeal_split_var (k := k) J₁Gens (exm3Gens 6) J₂Gens
    (squarefreeFamilyIdeal_eq_singleton_sup J₁Gens (exm3Gens 6) J₂Gens (by decide) (by decide))
    (pvar3 6 0 (by decide)) (by decide) (by decide) (by decide)
    hreg_J2 hpd_J2 hreg_J2c hpd_J2c
  have hreg_J1' : TauCeti.polyReg (TauCeti.ofIdealObj _ k
      (TauCeti.squarefreeFamilyIdeal (k := k) J₁Gens)
      (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal _ k
        (TauCeti.isMonomialIdeal_squarefreeFamilyIdeal J₁Gens))) = ((6 : ℤ) : WithBot ℤ) := by
    rw [hreg_J1, show (exm3Gens 6).card = 2 from by decide]; rfl
  have hpd_J1' : TauCeti.polyPd (TauCeti.ofIdealObj _ k
      (TauCeti.squarefreeFamilyIdeal (k := k) J₁Gens)
      (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal _ k
        (TauCeti.isMonomialIdeal_squarefreeFamilyIdeal J₁Gens))) = ((5 : ℕ) : WithBot ℕ) := by
    rw [hpd_J1]; rfl
  have ⟨hreg_tot, hpd_tot⟩ := squarefreeFamilyIdeal_split_var (k := k) exm3Gens (exm3Gens 7)
    J₁Gens (squarefreeFamilyIdeal_eq_singleton_sup exm3Gens (exm3Gens 7) J₁Gens
      (by decide) (by decide))
    (pvar3 7 1 (by decide)) (by decide) (by decide) (by decide)
    hreg_J1' hpd_J1' hreg_J1c_val hpd_J1c_val
  refine ⟨hor, harc, hwsum, hedge, ?_, ?_⟩
  · rw [← hreg_pol, polyReg_of_ideal_eq_ex _ (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal _ k
      (TauCeti.isMonomialIdeal_squarefreeFamilyIdeal _)) hpol, hreg_tot,
      show (exm3Gens 7).card = 3 from by decide]
    rfl
  · rw [← hpd_pol, polyPd_of_ideal_eq_ex _ (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal _ k
      (TauCeti.isMonomialIdeal_squarefreeFamilyIdeal _)) hpol, hpd_tot]
    rfl

end Example3

end Papers.arxiv_2309_10317
