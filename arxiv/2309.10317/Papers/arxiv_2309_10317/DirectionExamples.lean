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
# Direction-Selection Counterexamples (`exm:6`, `example7`)

This module formalizes the two direction-selection examples from Section 3 of
`main.tex`, showing that the invariants of a vertex-weighted
unicyclic graph depend on edge orientation and that non-directed cycles need not satisfy the
`thm:3` / `thm:4` formulas:

1. `exm_6_counterexample_direction` (`exm:6`, `main.tex:1136-1140`): 5-vertex unicyclic graph
   whose cycle is non-directed (`x_4` source, `x_3` sink), proving `reg(I(D)) = 9 ≠ 8` and
   `pd(I(D)) = 3 ≠ 4`.
2. `example_7_counterexample_direction` (`example7`, `main.tex:1142-1146`): 8-vertex unicyclic
   graph whose cycle is non-directed (`x_1` source, `x_4` sink), proving `reg(I(D)) = 11 ≠ 10` and
   `pd(I(D)) = 6 ≠ 7`.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2309_10317

section IdealTransport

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

end IdealTransport

/-! ### 1. Example 3.8 (`exm:6`, `main.tex:1136-1140`): 5-vertex non-directed unicyclic graph -/

section Example6

attribute [local instance] TauCeti.mvPolynomialGradedAlgebra

private def exm6Arcs : Fin 5 → Fin 5 × Fin 5 :=
  ![(0, 1), (1, 2), (3, 2), (3, 0), (0, 4)]

private theorem exm6Arcs_inj : Function.Injective exm6Arcs := by decide

/-- 5-vertex unicyclic graph of `exm:6` (`main.tex:1136-1140`). -/
def exm6Digraph : Digraph (Fin 5) where
  Adj u v := arcsAdjBool exm6Arcs u v = true

/-- Vertex weights `(4, 3, 2, 1, 2)` of `exm:6` (`main.tex:1136-1140`). -/
def exm6Weight : Fin 5 → ℕ := ![4, 3, 2, 1, 2]

private def pvar6 (i : Fin 5) (j : ℕ) (hj : j < max 1 (exm6Weight i)) :
    MvPolynomial.PolarVar exm6Weight :=
  ⟨i, ⟨j, hj⟩⟩

private def exm6Gens : Fin 5 → Finset (MvPolynomial.PolarVar exm6Weight) :=
  ![ {pvar6 0 0 (by decide), pvar6 1 0 (by decide), pvar6 1 1 (by decide), pvar6 1 2 (by decide)},
     {pvar6 1 0 (by decide), pvar6 2 0 (by decide), pvar6 2 1 (by decide)},
     {pvar6 3 0 (by decide), pvar6 2 0 (by decide), pvar6 2 1 (by decide)},
     {pvar6 3 0 (by decide), pvar6 0 0 (by decide), pvar6 0 1 (by decide),
      pvar6 0 2 (by decide), pvar6 0 3 (by decide)},
     {pvar6 0 0 (by decide), pvar6 4 0 (by decide), pvar6 4 1 (by decide)} ]

/-- **Example 3.8** (`exm:6`, `main.tex:1136-1140`): 5-vertex unicyclic graph whose cycle is not
a directed cycle (`x_4` source, `x_3` sink). While `|E| = 5` and `∑ w = 12` (so the formula
would give `8` and `4`), its true invariants are `reg(I(D)) = 9` and `pd(I(D)) = 3`. -/
theorem exm_6_counterexample_direction {k : Type} [Field k] :
    exm6Digraph.IsOriented ∧
    exm6Digraph.arcCount = 5 ∧
    ∑ v : Fin 5, (exm6Weight v : ℤ) = 12 ∧
    MvPolynomial.weightedEdgeIdeal k exm6Digraph exm6Weight =
      Ideal.span
        ({ MvPolynomial.X 0 * MvPolynomial.X 1 ^ 3,
           MvPolynomial.X 1 * MvPolynomial.X 2 ^ 2,
           MvPolynomial.X 3 * MvPolynomial.X 2 ^ 2,
           MvPolynomial.X 3 * MvPolynomial.X 0 ^ 4,
           MvPolynomial.X 0 * MvPolynomial.X 4 ^ 2 } : Set (MvPolynomial (Fin 5) k)) ∧
    TauCeti.polyReg (TauCeti.ofIdealObj (Fin 5) k
      (MvPolynomial.weightedEdgeIdeal k exm6Digraph exm6Weight)
      (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal (Fin 5) k
        (MvPolynomial.isMonomialIdeal_weightedEdgeIdeal k exm6Digraph exm6Weight))) = 9 ∧
    TauCeti.polyPd (TauCeti.ofIdealObj (Fin 5) k
      (MvPolynomial.weightedEdgeIdeal k exm6Digraph exm6Weight)
      (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal (Fin 5) k
        (MvPolynomial.isMonomialIdeal_weightedEdgeIdeal k exm6Digraph exm6Weight))) = 3 := by
  have hor : exm6Digraph.IsOriented := by
    intro u v huv hvu
    simp only [exm6Digraph] at huv hvu
    revert u v huv hvu; decide
  have harc : exm6Digraph.arcCount = 5 :=
    arcsAdjBool_arcCount exm6Arcs exm6Arcs_inj fun _ _ ↦ Iff.rfl
  have hwsum : ∑ v : Fin 5, (exm6Weight v : ℤ) = 12 := by decide
  have hedge : MvPolynomial.weightedEdgeIdeal k exm6Digraph exm6Weight =
      Ideal.span
        ({ MvPolynomial.X 0 * MvPolynomial.X 1 ^ 3,
           MvPolynomial.X 1 * MvPolynomial.X 2 ^ 2,
           MvPolynomial.X 3 * MvPolynomial.X 2 ^ 2,
           MvPolynomial.X 3 * MvPolynomial.X 0 ^ 4,
           MvPolynomial.X 0 * MvPolynomial.X 4 ^ 2 } : Set (MvPolynomial (Fin 5) k)) := by
    have hm0 : MvPolynomial.weightedEdgeMonomial k exm6Weight (exm6Arcs 0).1 (exm6Arcs 0).2 =
        MvPolynomial.X 0 * MvPolynomial.X 1 ^ 3 := by
      simp [exm6Arcs, MvPolynomial.weightedEdgeMonomial_def, show exm6Weight 1 = 3 by decide]
    have hm1 : MvPolynomial.weightedEdgeMonomial k exm6Weight (exm6Arcs 1).1 (exm6Arcs 1).2 =
        MvPolynomial.X 1 * MvPolynomial.X 2 ^ 2 := by
      simp [exm6Arcs, MvPolynomial.weightedEdgeMonomial_def, show exm6Weight 2 = 2 by decide]
    have hm2 : MvPolynomial.weightedEdgeMonomial k exm6Weight (exm6Arcs 2).1 (exm6Arcs 2).2 =
        MvPolynomial.X 3 * MvPolynomial.X 2 ^ 2 := by
      simp [exm6Arcs, MvPolynomial.weightedEdgeMonomial_def, show exm6Weight 2 = 2 by decide]
    have hm3 : MvPolynomial.weightedEdgeMonomial k exm6Weight (exm6Arcs 3).1 (exm6Arcs 3).2 =
        MvPolynomial.X 3 * MvPolynomial.X 0 ^ 4 := by
      simp [exm6Arcs, MvPolynomial.weightedEdgeMonomial_def, show exm6Weight 0 = 4 by decide]
    have hm4 : MvPolynomial.weightedEdgeMonomial k exm6Weight (exm6Arcs 4).1 (exm6Arcs 4).2 =
        MvPolynomial.X 0 * MvPolynomial.X 4 ^ 2 := by
      simp [exm6Arcs, MvPolynomial.weightedEdgeMonomial_def, show exm6Weight 4 = 2 by decide]
    rw [weightedEdgeIdeal_eq_span_arcs exm6Arcs exm6Weight fun _ _ ↦ Iff.rfl]
    congr 1; ext m
    simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨t, rfl⟩
      fin_cases t
      · exact Or.inl hm0
      · exact Or.inr (Or.inl hm1)
      · exact Or.inr (Or.inr (Or.inl hm2))
      · exact Or.inr (Or.inr (Or.inr (Or.inl hm3)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr hm4)))
    · rintro (rfl | rfl | rfl | rfl | rfl)
      · exact ⟨0, hm0⟩
      · exact ⟨1, hm1⟩
      · exact ⟨2, hm2⟩
      · exact ⟨3, hm3⟩
      · exact ⟨4, hm4⟩
  let e : Fin 5 ≃ {p : Fin 5 × Fin 5 // exm6Digraph.Adj p.1 p.2} :=
    arcsEquiv exm6Arcs exm6Arcs_inj fun _ _ ↦ Iff.rfl
  have hpol_fam := polarizeIdeal_weightedEdgeIdeal_eq_squarefreeFamily (k := k)
    hor.isLoopless exm6Weight exm6Weight e
  have hm_arc : ∀ t : Fin 5,
      arcPolarFinset exm6Weight exm6Weight (e t).1.1 (e t).1.2 = exm6Gens t := fun t ↦ by
    have he_t : (e t).1 = exm6Arcs t := arcsEquiv_apply_fst _ _ _ t
    rw [arcPolarFinset_eq_comp, he_t]
    fin_cases t <;> decide
  have hpol : MvPolynomial.polarizeIdeal k exm6Weight
      (MvPolynomial.weightedEdgeIdeal k exm6Digraph exm6Weight) =
      TauCeti.squarefreeFamilyIdeal (k := k) exm6Gens := by
    rw [hpol_fam]; simp_rw [hm_arc]
  have hb := weightedEdge_minimalExponents_le (k := k) (w := exm6Weight) hor
    (by intro v; fin_cases v <;> decide)
  have ⟨_, hreg_pol, hpd_pol⟩ := lem_6_polarization_invariance (k := k) exm6Weight
    (MvPolynomial.isMonomialIdeal_weightedEdgeIdeal k exm6Digraph exm6Weight) hb
  -- Split 1: `g₅` (`exm6Gens 4`) on `pvar6 4 1` vs `J₁ = (g₁..g₄)`.
  let J₁Gens : Fin 4 → Finset (MvPolynomial.PolarVar exm6Weight) := fun t ↦ exm6Gens t.castSucc
  -- Branch A: evaluate `J₁ : g₅` (`reg = 7`, `pd = 2`).
  let AGens : Fin 4 → Finset (MvPolynomial.PolarVar exm6Weight) :=
    fun t ↦ J₁Gens t \ exm6Gens 4
  let B₁Gens : Fin 3 → Finset (MvPolynomial.PolarVar exm6Weight) :=
    fun t ↦ AGens t.succ
  let JbGens : Fin 2 → Finset (MvPolynomial.PolarVar exm6Weight) :=
    fun t ↦ B₁Gens t.succ
  have ⟨hreg_Jb, hpd_Jb⟩ := squarefreeFamilyIdeal_privateVar_reg_pd (k := k) (by decide) JbGens
    ![pvar6 2 0 (by decide), pvar6 0 1 (by decide)] (by decide) (by decide)
  rw [show (Finset.univ.biUnion JbGens).card = 6 from by decide] at hreg_Jb
  have hJb_col : TauCeti.squarefreeFamilyIdeal (k := k) (fun t ↦ JbGens t \ B₁Gens 0) =
      TauCeti.squarefreeFamilyIdeal (k := k) (fun _ : Fin 1 ↦ {pvar6 3 0 (by decide)}) :=
    squarefreeFamilyIdeal_eq_of_cover _ _ (by decide) (by decide)
  have ⟨hreg_Jbc0, hpd_Jbc0⟩ := squarefreeFamilyIdeal_one_reg_pd (k := k)
    (fun _ : Fin 1 ↦ {pvar6 3 0 (by decide)})
  have hreg_Jbc : TauCeti.polyReg (TauCeti.ofIdealObj _ k
      (TauCeti.squarefreeFamilyIdeal (k := k) (fun t ↦ JbGens t \ B₁Gens 0))
      (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal _ k
        (TauCeti.isMonomialIdeal_squarefreeFamilyIdeal _))) = (1 : WithBot ℤ) := by
    rw [polyReg_of_ideal_eq_ex _ (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal _ k
      (TauCeti.isMonomialIdeal_squarefreeFamilyIdeal _)) hJb_col, hreg_Jbc0]; decide
  have hpd_Jbc : TauCeti.polyPd (TauCeti.ofIdealObj _ k
      (TauCeti.squarefreeFamilyIdeal (k := k) (fun t ↦ JbGens t \ B₁Gens 0))
      (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal _ k
        (TauCeti.isMonomialIdeal_squarefreeFamilyIdeal _))) = (0 : WithBot ℕ) := by
    rw [polyPd_of_ideal_eq_ex _ (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal _ k
      (TauCeti.isMonomialIdeal_squarefreeFamilyIdeal _)) hJb_col, hpd_Jbc0]
  have ⟨hreg_B1, hpd_B1⟩ := squarefreeFamilyIdeal_split_var (k := k) B₁Gens (B₁Gens 0) JbGens
    (squarefreeFamilyIdeal_eq_singleton_sup B₁Gens (B₁Gens 0) JbGens (by decide) (by decide))
    (pvar6 1 0 (by decide)) (by decide) (by decide) (by decide)
    hreg_Jb hpd_Jb hreg_Jbc hpd_Jbc
  rw [show (B₁Gens 0).card = 3 from by decide] at hreg_B1
  let B1ColRed : Fin 2 → Finset (MvPolynomial.PolarVar exm6Weight) :=
    ![ {pvar6 2 0 (by decide), pvar6 2 1 (by decide)},
       {pvar6 3 0 (by decide), pvar6 0 1 (by decide), pvar6 0 2 (by decide),
        pvar6 0 3 (by decide)} ]
  have hB1_col : TauCeti.squarefreeFamilyIdeal (k := k) (fun t ↦ B₁Gens t \ AGens 0) =
      TauCeti.squarefreeFamilyIdeal (k := k) B1ColRed :=
    squarefreeFamilyIdeal_eq_of_cover _ _ (by decide) (by decide)
  let S_B1 : Fin 2 → Finset (MvPolynomial.PolarVar exm6Weight) :=
    ![ {pvar6 2 0 (by decide), pvar6 2 1 (by decide)},
       {pvar6 3 0 (by decide), pvar6 0 1 (by decide), pvar6 0 2 (by decide),
        pvar6 0 3 (by decide)} ]
  let r_B1 : Fin 2 → ℕ := ![1, 1]
  let m_B1 : ∀ i : Fin 2, Fin (r_B1 i) → Finset (MvPolynomial.PolarVar exm6Weight)
    | 0 => ![ S_B1 0 ]
    | 1 => ![ S_B1 1 ]
  have ⟨hreg_B1c0, hpd_B1c0⟩ := squarefreeFamilyIdeal_disjointBlocks_reg_pd (k := k)
    S_B1
    (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide)
    r_B1 (by intro i; fin_cases i <;> decide) m_B1
    (by intro i t; fin_cases i <;> fin_cases t <;> decide)
    (by intro i t; fin_cases i <;> fin_cases t <;> decide)
    B1ColRed (by decide) (by decide) ![2, 4] ![0, 0]
    (fun i ↦ by
      fin_cases i
      · exact (restrictFinset_one_reg_pd (S_B1 0) (m_B1 0) (by decide) (c := 2) (by decide)).1
      · exact (restrictFinset_one_reg_pd (S_B1 1) (m_B1 1) (by decide) (c := 4) (by decide)).1)
    (fun i ↦ by
      fin_cases i
      · exact (restrictFinset_one_reg_pd (S_B1 0) (m_B1 0) (by decide) (c := 2) (by decide)).2
      · exact (restrictFinset_one_reg_pd (S_B1 1) (m_B1 1) (by decide) (c := 4) (by decide)).2)
  have hreg_B1c : TauCeti.polyReg (TauCeti.ofIdealObj _ k
      (TauCeti.squarefreeFamilyIdeal (k := k) (fun t ↦ B₁Gens t \ AGens 0))
      (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal _ k
        (TauCeti.isMonomialIdeal_squarefreeFamilyIdeal _))) = (5 : WithBot ℤ) := by
    rw [polyReg_of_ideal_eq_ex _ (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal _ k
      (TauCeti.isMonomialIdeal_squarefreeFamilyIdeal _)) hB1_col, hreg_B1c0]; rfl
  have hpd_B1c : TauCeti.polyPd (TauCeti.ofIdealObj _ k
      (TauCeti.squarefreeFamilyIdeal (k := k) (fun t ↦ B₁Gens t \ AGens 0))
      (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal _ k
        (TauCeti.isMonomialIdeal_squarefreeFamilyIdeal _))) = (1 : WithBot ℕ) := by
    rw [polyPd_of_ideal_eq_ex _ (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal _ k
      (TauCeti.isMonomialIdeal_squarefreeFamilyIdeal _)) hB1_col, hpd_B1c0]; rfl
  have ⟨hreg_A, hpd_A⟩ := squarefreeFamilyIdeal_split_var (k := k) AGens (AGens 0) B₁Gens
    (squarefreeFamilyIdeal_eq_singleton_sup AGens (AGens 0) B₁Gens (by decide) (by decide))
    (pvar6 1 1 (by decide)) (by decide) (by decide) (by decide)
    hreg_B1 hpd_B1 hreg_B1c hpd_B1c
  rw [show (AGens 0).card = 3 from by decide] at hreg_A
  -- Branch B: evaluate `J₁ = (g₁..g₄)` (`reg = 8`, `pd = 2`).
  let D₁Gens : Fin 3 → Finset (MvPolynomial.PolarVar exm6Weight) :=
    fun t ↦ J₁Gens t.castSucc
  let JcGens : Fin 2 → Finset (MvPolynomial.PolarVar exm6Weight) :=
    fun t ↦ D₁Gens t.succ
  have ⟨hreg_Jc, hpd_Jc⟩ := squarefreeFamilyIdeal_privateVar_reg_pd (k := k) (by decide) JcGens
    ![pvar6 1 0 (by decide), pvar6 3 0 (by decide)] (by decide) (by decide)
  rw [show (Finset.univ.biUnion JcGens).card = 4 from by decide] at hreg_Jc
  have hJc_col : TauCeti.squarefreeFamilyIdeal (k := k) (fun t ↦ JcGens t \ D₁Gens 0) =
      TauCeti.squarefreeFamilyIdeal (k := k)
        (fun _ : Fin 1 ↦ {pvar6 2 0 (by decide), pvar6 2 1 (by decide)}) :=
    squarefreeFamilyIdeal_eq_of_cover _ _ (by decide) (by decide)
  have ⟨hreg_Jcc0, hpd_Jcc0⟩ := squarefreeFamilyIdeal_one_reg_pd (k := k)
    (fun _ : Fin 1 ↦ {pvar6 2 0 (by decide), pvar6 2 1 (by decide)})
  have hreg_Jcc : TauCeti.polyReg (TauCeti.ofIdealObj _ k
      (TauCeti.squarefreeFamilyIdeal (k := k) (fun t ↦ JcGens t \ D₁Gens 0))
      (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal _ k
        (TauCeti.isMonomialIdeal_squarefreeFamilyIdeal _))) = (2 : WithBot ℤ) := by
    rw [polyReg_of_ideal_eq_ex _ (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal _ k
      (TauCeti.isMonomialIdeal_squarefreeFamilyIdeal _)) hJc_col, hreg_Jcc0]; decide
  have hpd_Jcc : TauCeti.polyPd (TauCeti.ofIdealObj _ k
      (TauCeti.squarefreeFamilyIdeal (k := k) (fun t ↦ JcGens t \ D₁Gens 0))
      (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal _ k
        (TauCeti.isMonomialIdeal_squarefreeFamilyIdeal _))) = (0 : WithBot ℕ) := by
    rw [polyPd_of_ideal_eq_ex _ (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal _ k
      (TauCeti.isMonomialIdeal_squarefreeFamilyIdeal _)) hJc_col, hpd_Jcc0]
  have ⟨hreg_D1, hpd_D1⟩ := squarefreeFamilyIdeal_split_var (k := k) D₁Gens (D₁Gens 0) JcGens
    (squarefreeFamilyIdeal_eq_singleton_sup D₁Gens (D₁Gens 0) JcGens (by decide) (by decide))
    (pvar6 0 0 (by decide)) (by decide) (by decide) (by decide)
    hreg_Jc hpd_Jc hreg_Jcc hpd_Jcc
  rw [show (D₁Gens 0).card = 4 from by decide] at hreg_D1
  let D1ColRed : Fin 2 → Finset (MvPolynomial.PolarVar exm6Weight) :=
    ![ {pvar6 1 0 (by decide), pvar6 1 1 (by decide), pvar6 1 2 (by decide)},
       {pvar6 2 0 (by decide), pvar6 2 1 (by decide)} ]
  have hD1_col : TauCeti.squarefreeFamilyIdeal (k := k) (fun t ↦ D₁Gens t \ J₁Gens 3) =
      TauCeti.squarefreeFamilyIdeal (k := k) D1ColRed :=
    squarefreeFamilyIdeal_eq_of_cover _ _ (by decide) (by decide)
  let S_D1 : Fin 2 → Finset (MvPolynomial.PolarVar exm6Weight) :=
    ![ {pvar6 1 0 (by decide), pvar6 1 1 (by decide), pvar6 1 2 (by decide)},
       {pvar6 2 0 (by decide), pvar6 2 1 (by decide)} ]
  let r_D1 : Fin 2 → ℕ := ![1, 1]
  let m_D1 : ∀ i : Fin 2, Fin (r_D1 i) → Finset (MvPolynomial.PolarVar exm6Weight)
    | 0 => ![ S_D1 0 ]
    | 1 => ![ S_D1 1 ]
  have ⟨hreg_D1c0, hpd_D1c0⟩ := squarefreeFamilyIdeal_disjointBlocks_reg_pd (k := k)
    S_D1
    (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide)
    r_D1 (by intro i; fin_cases i <;> decide) m_D1
    (by intro i t; fin_cases i <;> fin_cases t <;> decide)
    (by intro i t; fin_cases i <;> fin_cases t <;> decide)
    D1ColRed (by decide) (by decide) ![3, 2] ![0, 0]
    (fun i ↦ by
      fin_cases i
      · exact (restrictFinset_one_reg_pd (S_D1 0) (m_D1 0) (by decide) (c := 3) (by decide)).1
      · exact (restrictFinset_one_reg_pd (S_D1 1) (m_D1 1) (by decide) (c := 2) (by decide)).1)
    (fun i ↦ by
      fin_cases i
      · exact (restrictFinset_one_reg_pd (S_D1 0) (m_D1 0) (by decide) (c := 3) (by decide)).2
      · exact (restrictFinset_one_reg_pd (S_D1 1) (m_D1 1) (by decide) (c := 2) (by decide)).2)
  have hreg_D1c : TauCeti.polyReg (TauCeti.ofIdealObj _ k
      (TauCeti.squarefreeFamilyIdeal (k := k) (fun t ↦ D₁Gens t \ J₁Gens 3))
      (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal _ k
        (TauCeti.isMonomialIdeal_squarefreeFamilyIdeal _))) = (4 : WithBot ℤ) := by
    rw [polyReg_of_ideal_eq_ex _ (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal _ k
      (TauCeti.isMonomialIdeal_squarefreeFamilyIdeal _)) hD1_col, hreg_D1c0]; rfl
  have hpd_D1c : TauCeti.polyPd (TauCeti.ofIdealObj _ k
      (TauCeti.squarefreeFamilyIdeal (k := k) (fun t ↦ D₁Gens t \ J₁Gens 3))
      (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal _ k
        (TauCeti.isMonomialIdeal_squarefreeFamilyIdeal _))) = (1 : WithBot ℕ) := by
    rw [polyPd_of_ideal_eq_ex _ (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal _ k
      (TauCeti.isMonomialIdeal_squarefreeFamilyIdeal _)) hD1_col, hpd_D1c0]; rfl
  have ⟨hreg_J1, hpd_J1⟩ := squarefreeFamilyIdeal_split_var (k := k) J₁Gens (J₁Gens 3) D₁Gens
    (squarefreeFamilyIdeal_eq_singleton_sup J₁Gens (J₁Gens 3) D₁Gens (by decide) (by decide))
    (pvar6 0 1 (by decide)) (by decide) (by decide) (by decide)
    hreg_D1 hpd_D1 hreg_D1c hpd_D1c
  rw [show (J₁Gens 3).card = 5 from by decide] at hreg_J1
  have ⟨hreg_tot, hpd_tot⟩ := squarefreeFamilyIdeal_split_var (k := k) exm6Gens (exm6Gens 4)
    J₁Gens (squarefreeFamilyIdeal_eq_singleton_sup exm6Gens (exm6Gens 4) J₁Gens
      (by decide) (by decide))
    (pvar6 4 1 (by decide)) (by decide) (by decide) (by decide)
    hreg_J1 hpd_J1 hreg_A hpd_A
  refine ⟨hor, harc, hwsum, hedge, ?_, ?_⟩
  · rw [← hreg_pol, polyReg_of_ideal_eq_ex _ (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal _ k
      (TauCeti.isMonomialIdeal_squarefreeFamilyIdeal _)) hpol, hreg_tot,
      show (exm6Gens 4).card = 3 from by decide]
    rfl
  · rw [← hpd_pol, polyPd_of_ideal_eq_ex _ (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal _ k
      (TauCeti.isMonomialIdeal_squarefreeFamilyIdeal _)) hpol, hpd_tot]
    rfl

end Example6

/-! ### 2. Example 3.9 (`example7`, `main.tex:1142-1146`): 8-vertex non-directed unicyclic graph -/

section Example7

attribute [local instance] TauCeti.mvPolynomialGradedAlgebra

private def exm7Arcs : Fin 8 → Fin 8 × Fin 8 :=
  ![(0, 1), (1, 2), (2, 3), (0, 3), (1, 4), (4, 5), (2, 6), (6, 7)]

private theorem exm7Arcs_inj : Function.Injective exm7Arcs := by decide

/-- 8-vertex unicyclic graph of `example7` (`main.tex:1142-1146`). -/
def exm7Digraph : Digraph (Fin 8) where
  Adj u v := arcsAdjBool exm7Arcs u v = true

/-- Vertex weights `(1, 2, 2, 4, 2, 2, 2, 2)` of `example7` (`main.tex:1142-1146`). -/
def exm7Weight : Fin 8 → ℕ := ![1, 2, 2, 4, 2, 2, 2, 2]

private def pvar7 (i : Fin 8) (j : ℕ) (hj : j < max 1 (exm7Weight i)) :
    MvPolynomial.PolarVar exm7Weight :=
  ⟨i, ⟨j, hj⟩⟩

private def exm7Gens : Fin 8 → Finset (MvPolynomial.PolarVar exm7Weight) :=
  ![ {pvar7 0 0 (by decide), pvar7 1 0 (by decide), pvar7 1 1 (by decide)},
     {pvar7 1 0 (by decide), pvar7 2 0 (by decide), pvar7 2 1 (by decide)},
     {pvar7 2 0 (by decide), pvar7 3 0 (by decide), pvar7 3 1 (by decide),
      pvar7 3 2 (by decide), pvar7 3 3 (by decide)},
     {pvar7 0 0 (by decide), pvar7 3 0 (by decide), pvar7 3 1 (by decide),
      pvar7 3 2 (by decide), pvar7 3 3 (by decide)},
     {pvar7 1 0 (by decide), pvar7 4 0 (by decide), pvar7 4 1 (by decide)},
     {pvar7 4 0 (by decide), pvar7 5 0 (by decide), pvar7 5 1 (by decide)},
     {pvar7 2 0 (by decide), pvar7 6 0 (by decide), pvar7 6 1 (by decide)},
     {pvar7 6 0 (by decide), pvar7 7 0 (by decide), pvar7 7 1 (by decide)} ]

/-- **Example 3.9** (`example7`, `main.tex:1142-1146`): 8-vertex unicyclic graph whose cycle is
not a directed cycle (`x_1` source, `x_4` sink). While `|E| = 8` and `∑ w = 17` (so the formula
would give `10` and `7`), its true invariants are `reg(I(D)) = 11` and `pd(I(D)) = 6`. -/
theorem example_7_counterexample_direction {k : Type} [Field k] :
    exm7Digraph.IsOriented ∧
    exm7Digraph.arcCount = 8 ∧
    ∑ v : Fin 8, (exm7Weight v : ℤ) = 17 ∧
    MvPolynomial.weightedEdgeIdeal k exm7Digraph exm7Weight =
      Ideal.span
        ({ MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2, MvPolynomial.X 1 * MvPolynomial.X 2 ^ 2,
           MvPolynomial.X 2 * MvPolynomial.X 3 ^ 4, MvPolynomial.X 0 * MvPolynomial.X 3 ^ 4,
           MvPolynomial.X 1 * MvPolynomial.X 4 ^ 2, MvPolynomial.X 4 * MvPolynomial.X 5 ^ 2,
           MvPolynomial.X 2 * MvPolynomial.X 6 ^ 2, MvPolynomial.X 6 * MvPolynomial.X 7 ^ 2 } :
          Set (MvPolynomial (Fin 8) k)) ∧
    TauCeti.polyReg (TauCeti.ofIdealObj (Fin 8) k
      (MvPolynomial.weightedEdgeIdeal k exm7Digraph exm7Weight)
      (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal (Fin 8) k
        (MvPolynomial.isMonomialIdeal_weightedEdgeIdeal k exm7Digraph exm7Weight))) = 11 ∧
    TauCeti.polyPd (TauCeti.ofIdealObj (Fin 8) k
      (MvPolynomial.weightedEdgeIdeal k exm7Digraph exm7Weight)
      (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal (Fin 8) k
        (MvPolynomial.isMonomialIdeal_weightedEdgeIdeal k exm7Digraph exm7Weight))) = 6 := by
  have hor : exm7Digraph.IsOriented := by
    intro u v huv hvu
    simp only [exm7Digraph] at huv hvu
    revert u v huv hvu; decide
  have harc : exm7Digraph.arcCount = 8 :=
    arcsAdjBool_arcCount exm7Arcs exm7Arcs_inj fun _ _ ↦ Iff.rfl
  have hwsum : ∑ v : Fin 8, (exm7Weight v : ℤ) = 17 := by decide
  have hedge : MvPolynomial.weightedEdgeIdeal k exm7Digraph exm7Weight =
      Ideal.span
        ({ MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2, MvPolynomial.X 1 * MvPolynomial.X 2 ^ 2,
           MvPolynomial.X 2 * MvPolynomial.X 3 ^ 4, MvPolynomial.X 0 * MvPolynomial.X 3 ^ 4,
           MvPolynomial.X 1 * MvPolynomial.X 4 ^ 2, MvPolynomial.X 4 * MvPolynomial.X 5 ^ 2,
           MvPolynomial.X 2 * MvPolynomial.X 6 ^ 2, MvPolynomial.X 6 * MvPolynomial.X 7 ^ 2 } :
          Set (MvPolynomial (Fin 8) k)) := by
    have hm0 : MvPolynomial.weightedEdgeMonomial k exm7Weight (exm7Arcs 0).1 (exm7Arcs 0).2 =
        MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2 := by
      simp [exm7Arcs, MvPolynomial.weightedEdgeMonomial_def, show exm7Weight 1 = 2 by decide]
    have hm1 : MvPolynomial.weightedEdgeMonomial k exm7Weight (exm7Arcs 1).1 (exm7Arcs 1).2 =
        MvPolynomial.X 1 * MvPolynomial.X 2 ^ 2 := by
      simp [exm7Arcs, MvPolynomial.weightedEdgeMonomial_def, show exm7Weight 2 = 2 by decide]
    have hm2 : MvPolynomial.weightedEdgeMonomial k exm7Weight (exm7Arcs 2).1 (exm7Arcs 2).2 =
        MvPolynomial.X 2 * MvPolynomial.X 3 ^ 4 := by
      simp [exm7Arcs, MvPolynomial.weightedEdgeMonomial_def, show exm7Weight 3 = 4 by decide]
    have hm3 : MvPolynomial.weightedEdgeMonomial k exm7Weight (exm7Arcs 3).1 (exm7Arcs 3).2 =
        MvPolynomial.X 0 * MvPolynomial.X 3 ^ 4 := by
      simp [exm7Arcs, MvPolynomial.weightedEdgeMonomial_def, show exm7Weight 3 = 4 by decide]
    have hm4 : MvPolynomial.weightedEdgeMonomial k exm7Weight (exm7Arcs 4).1 (exm7Arcs 4).2 =
        MvPolynomial.X 1 * MvPolynomial.X 4 ^ 2 := by
      simp [exm7Arcs, MvPolynomial.weightedEdgeMonomial_def, show exm7Weight 4 = 2 by decide]
    have hm5 : MvPolynomial.weightedEdgeMonomial k exm7Weight (exm7Arcs 5).1 (exm7Arcs 5).2 =
        MvPolynomial.X 4 * MvPolynomial.X 5 ^ 2 := by
      simp [exm7Arcs, MvPolynomial.weightedEdgeMonomial_def, show exm7Weight 5 = 2 by decide]
    have hm6 : MvPolynomial.weightedEdgeMonomial k exm7Weight (exm7Arcs 6).1 (exm7Arcs 6).2 =
        MvPolynomial.X 2 * MvPolynomial.X 6 ^ 2 := by
      simp [exm7Arcs, MvPolynomial.weightedEdgeMonomial_def, show exm7Weight 6 = 2 by decide]
    have hm7 : MvPolynomial.weightedEdgeMonomial k exm7Weight (exm7Arcs 7).1 (exm7Arcs 7).2 =
        MvPolynomial.X 6 * MvPolynomial.X 7 ^ 2 := by
      simp [exm7Arcs, MvPolynomial.weightedEdgeMonomial_def, show exm7Weight 7 = 2 by decide]
    rw [weightedEdgeIdeal_eq_span_arcs exm7Arcs exm7Weight fun _ _ ↦ Iff.rfl]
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
  let e : Fin 8 ≃ {p : Fin 8 × Fin 8 // exm7Digraph.Adj p.1 p.2} :=
    arcsEquiv exm7Arcs exm7Arcs_inj fun _ _ ↦ Iff.rfl
  have hpol_fam := polarizeIdeal_weightedEdgeIdeal_eq_squarefreeFamily (k := k)
    hor.isLoopless exm7Weight exm7Weight e
  have hm_arc : ∀ t : Fin 8,
      arcPolarFinset exm7Weight exm7Weight (e t).1.1 (e t).1.2 = exm7Gens t := fun t ↦ by
    have he_t : (e t).1 = exm7Arcs t := arcsEquiv_apply_fst _ _ _ t
    rw [arcPolarFinset_eq_comp, he_t]
    fin_cases t <;> decide
  have hpol : MvPolynomial.polarizeIdeal k exm7Weight
      (MvPolynomial.weightedEdgeIdeal k exm7Digraph exm7Weight) =
      TauCeti.squarefreeFamilyIdeal (k := k) exm7Gens := by
    rw [hpol_fam]; simp_rw [hm_arc]
  have hb := weightedEdge_minimalExponents_le (k := k) (w := exm7Weight) hor
    (by intro v; fin_cases v <;> decide)
  have ⟨_, hreg_pol, hpd_pol⟩ := lem_6_polarization_invariance (k := k) exm7Weight
    (MvPolynomial.isMonomialIdeal_weightedEdgeIdeal k exm7Digraph exm7Weight) hb
  let J₁Gens : Fin 7 → Finset (MvPolynomial.PolarVar exm7Weight) := fun t ↦ exm7Gens t.succ
  -- Branch 1: `J₁ : g₀` (`reg = 9`, `pd = 5`).
  let u₃ : Finset (MvPolynomial.PolarVar exm7Weight) :=
    {pvar7 3 0 (by decide), pvar7 3 1 (by decide), pvar7 3 2 (by decide), pvar7 3 3 (by decide)}
  let J₁ColRed : Fin 6 → Finset (MvPolynomial.PolarVar exm7Weight) :=
    ![ u₃,
       {pvar7 4 0 (by decide), pvar7 4 1 (by decide)}, exm7Gens 5,
       {pvar7 2 0 (by decide), pvar7 2 1 (by decide)}, exm7Gens 6, exm7Gens 7 ]
  have hJ1_col : TauCeti.squarefreeFamilyIdeal (k := k) (fun t ↦ J₁Gens t \ exm7Gens 0) =
      TauCeti.squarefreeFamilyIdeal (k := k) J₁ColRed :=
    squarefreeFamilyIdeal_eq_of_cover _ _ (by decide) (by decide)
  let S₁ : Fin 3 → Finset (MvPolynomial.PolarVar exm7Weight) :=
    ![ u₃,
       {pvar7 4 0 (by decide), pvar7 4 1 (by decide), pvar7 5 0 (by decide),
        pvar7 5 1 (by decide)},
       {pvar7 2 0 (by decide), pvar7 2 1 (by decide), pvar7 6 0 (by decide),
        pvar7 6 1 (by decide), pvar7 7 0 (by decide), pvar7 7 1 (by decide)} ]
  let r₁ : Fin 3 → ℕ := ![1, 2, 3]
  let m₁ : ∀ i : Fin 3, Fin (r₁ i) → Finset (MvPolynomial.PolarVar exm7Weight)
    | 0 => ![ J₁ColRed 0 ]
    | 1 => ![ J₁ColRed 1, J₁ColRed 2 ]
    | 2 => ![ J₁ColRed 3, J₁ColRed 4, J₁ColRed 5 ]
  have ⟨hreg_J1c0, hpd_J1c0⟩ := squarefreeFamilyIdeal_disjointBlocks_reg_pd (k := k)
    S₁ (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide)
    r₁ (by intro i; fin_cases i <;> decide) m₁
    (by intro i t; fin_cases i <;> fin_cases t <;> decide)
    (by intro i t; fin_cases i <;> fin_cases t <;> decide)
    J₁ColRed (by decide) (by decide) ![4, 3, 4] ![0, 1, 2]
    (fun i ↦ by
      fin_cases i
      · exact (restrictFinset_one_reg_pd (S₁ 0) (m₁ 0) (by decide) (c := 4) (by decide)).1
      · exact (restrictFinset_privateVar_reg_pd (S₁ 1) (by decide) (m₁ 1)
          (fun t ↦ by fin_cases t <;> decide)
          ![pvar7 4 1 (by decide), pvar7 5 1 (by decide)]
          (fun t ↦ by fin_cases t <;> decide)
          (fun s t hst ↦ by
            fin_cases s <;> fin_cases t <;> first | exact absurd rfl hst | decide)
          (c := 4) (by decide)).1
      · exact (restrictFinset_privateVar_reg_pd (S₁ 2) (by decide) (m₁ 2)
          (fun t ↦ by fin_cases t <;> decide)
          ![pvar7 2 1 (by decide), pvar7 6 1 (by decide), pvar7 7 1 (by decide)]
          (fun t ↦ by fin_cases t <;> decide)
          (fun s t hst ↦ by
            fin_cases s <;> fin_cases t <;> first | exact absurd rfl hst | decide)
          (c := 6) (by decide)).1)
    (fun i ↦ by
      fin_cases i
      · exact (restrictFinset_one_reg_pd (S₁ 0) (m₁ 0) (by decide) (c := 4) (by decide)).2
      · exact (restrictFinset_privateVar_reg_pd (S₁ 1) (by decide) (m₁ 1)
          (fun t ↦ by fin_cases t <;> decide)
          ![pvar7 4 1 (by decide), pvar7 5 1 (by decide)]
          (fun t ↦ by fin_cases t <;> decide)
          (fun s t hst ↦ by
            fin_cases s <;> fin_cases t <;> first | exact absurd rfl hst | decide)
          (c := 4) (by decide)).2
      · exact (restrictFinset_privateVar_reg_pd (S₁ 2) (by decide) (m₁ 2)
          (fun t ↦ by fin_cases t <;> decide)
          ![pvar7 2 1 (by decide), pvar7 6 1 (by decide), pvar7 7 1 (by decide)]
          (fun t ↦ by fin_cases t <;> decide)
          (fun s t hst ↦ by
            fin_cases s <;> fin_cases t <;> first | exact absurd rfl hst | decide)
          (c := 6) (by decide)).2)
  have hreg_J1c : TauCeti.polyReg (TauCeti.ofIdealObj _ k
      (TauCeti.squarefreeFamilyIdeal (k := k) (fun t ↦ J₁Gens t \ exm7Gens 0))
      (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal _ k
        (TauCeti.isMonomialIdeal_squarefreeFamilyIdeal _))) = (9 : WithBot ℤ) := by
    rw [polyReg_of_ideal_eq_ex _ (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal _ k
      (TauCeti.isMonomialIdeal_squarefreeFamilyIdeal _)) hJ1_col, hreg_J1c0]; rfl
  have hpd_J1c : TauCeti.polyPd (TauCeti.ofIdealObj _ k
      (TauCeti.squarefreeFamilyIdeal (k := k) (fun t ↦ J₁Gens t \ exm7Gens 0))
      (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal _ k
        (TauCeti.isMonomialIdeal_squarefreeFamilyIdeal _))) = (5 : WithBot ℕ) := by
    rw [polyPd_of_ideal_eq_ex _ (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal _ k
      (TauCeti.isMonomialIdeal_squarefreeFamilyIdeal _)) hJ1_col, hpd_J1c0]; rfl
  -- Branch 2: split `J₁` on `pvar7 2 1` into `g₁` and `J₂ = (g₂..g₇)`.
  let J₂Gens : Fin 6 → Finset (MvPolynomial.PolarVar exm7Weight) := fun t ↦ J₁Gens t.succ
  let J₂ColRed : Fin 5 → Finset (MvPolynomial.PolarVar exm7Weight) :=
    ![ u₃,
       {pvar7 4 0 (by decide), pvar7 4 1 (by decide)}, exm7Gens 5,
       {pvar7 6 0 (by decide), pvar7 6 1 (by decide)}, exm7Gens 7 ]
  have hJ2_col : TauCeti.squarefreeFamilyIdeal (k := k) (fun t ↦ J₂Gens t \ exm7Gens 1) =
      TauCeti.squarefreeFamilyIdeal (k := k) J₂ColRed :=
    squarefreeFamilyIdeal_eq_of_cover _ _ (by decide) (by decide)
  let S₂c : Fin 3 → Finset (MvPolynomial.PolarVar exm7Weight) :=
    ![ u₃,
       {pvar7 4 0 (by decide), pvar7 4 1 (by decide), pvar7 5 0 (by decide),
        pvar7 5 1 (by decide)},
       {pvar7 6 0 (by decide), pvar7 6 1 (by decide), pvar7 7 0 (by decide),
        pvar7 7 1 (by decide)} ]
  let r₂c : Fin 3 → ℕ := ![1, 2, 2]
  let m₂c : ∀ i : Fin 3, Fin (r₂c i) → Finset (MvPolynomial.PolarVar exm7Weight)
    | 0 => ![ J₂ColRed 0 ]
    | 1 => ![ J₂ColRed 1, J₂ColRed 2 ]
    | 2 => ![ J₂ColRed 3, J₂ColRed 4 ]
  have ⟨hreg_J2c0, hpd_J2c0⟩ := squarefreeFamilyIdeal_disjointBlocks_reg_pd (k := k)
    S₂c (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide)
    r₂c (by intro i; fin_cases i <;> decide) m₂c
    (by intro i t; fin_cases i <;> fin_cases t <;> decide)
    (by intro i t; fin_cases i <;> fin_cases t <;> decide)
    J₂ColRed (by decide) (by decide) ![4, 3, 3] ![0, 1, 1]
    (fun i ↦ by
      fin_cases i
      · exact (restrictFinset_one_reg_pd (S₂c 0) (m₂c 0) (by decide) (c := 4) (by decide)).1
      · exact (restrictFinset_privateVar_reg_pd (S₂c 1) (by decide) (m₂c 1)
          (fun t ↦ by fin_cases t <;> decide)
          ![pvar7 4 1 (by decide), pvar7 5 1 (by decide)]
          (fun t ↦ by fin_cases t <;> decide)
          (fun s t hst ↦ by
            fin_cases s <;> fin_cases t <;> first | exact absurd rfl hst | decide)
          (c := 4) (by decide)).1
      · exact (restrictFinset_privateVar_reg_pd (S₂c 2) (by decide) (m₂c 2)
          (fun t ↦ by fin_cases t <;> decide)
          ![pvar7 6 1 (by decide), pvar7 7 1 (by decide)]
          (fun t ↦ by fin_cases t <;> decide)
          (fun s t hst ↦ by
            fin_cases s <;> fin_cases t <;> first | exact absurd rfl hst | decide)
          (c := 4) (by decide)).1)
    (fun i ↦ by
      fin_cases i
      · exact (restrictFinset_one_reg_pd (S₂c 0) (m₂c 0) (by decide) (c := 4) (by decide)).2
      · exact (restrictFinset_privateVar_reg_pd (S₂c 1) (by decide) (m₂c 1)
          (fun t ↦ by fin_cases t <;> decide)
          ![pvar7 4 1 (by decide), pvar7 5 1 (by decide)]
          (fun t ↦ by fin_cases t <;> decide)
          (fun s t hst ↦ by
            fin_cases s <;> fin_cases t <;> first | exact absurd rfl hst | decide)
          (c := 4) (by decide)).2
      · exact (restrictFinset_privateVar_reg_pd (S₂c 2) (by decide) (m₂c 2)
          (fun t ↦ by fin_cases t <;> decide)
          ![pvar7 6 1 (by decide), pvar7 7 1 (by decide)]
          (fun t ↦ by fin_cases t <;> decide)
          (fun s t hst ↦ by
            fin_cases s <;> fin_cases t <;> first | exact absurd rfl hst | decide)
          (c := 4) (by decide)).2)
  have hreg_J2c : TauCeti.polyReg (TauCeti.ofIdealObj _ k
      (TauCeti.squarefreeFamilyIdeal (k := k) (fun t ↦ J₂Gens t \ exm7Gens 1))
      (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal _ k
        (TauCeti.isMonomialIdeal_squarefreeFamilyIdeal _))) = (8 : WithBot ℤ) := by
    rw [polyReg_of_ideal_eq_ex _ (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal _ k
      (TauCeti.isMonomialIdeal_squarefreeFamilyIdeal _)) hJ2_col, hreg_J2c0]; rfl
  have hpd_J2c : TauCeti.polyPd (TauCeti.ofIdealObj _ k
      (TauCeti.squarefreeFamilyIdeal (k := k) (fun t ↦ J₂Gens t \ exm7Gens 1))
      (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal _ k
        (TauCeti.isMonomialIdeal_squarefreeFamilyIdeal _))) = (4 : WithBot ℕ) := by
    rw [polyPd_of_ideal_eq_ex _ (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal _ k
      (TauCeti.isMonomialIdeal_squarefreeFamilyIdeal _)) hJ2_col, hpd_J2c0]; rfl
  -- Evaluate `J₂` (`reg = 10`, `pd = 4`) as 2 disjoint blocks: `(g₄, g₅)` and `(g₂, g₃, g₆, g₇)`.
  let S₂ : Fin 2 → Finset (MvPolynomial.PolarVar exm7Weight) :=
    ![ {pvar7 1 0 (by decide), pvar7 4 0 (by decide), pvar7 4 1 (by decide),
        pvar7 5 0 (by decide), pvar7 5 1 (by decide)},
       {pvar7 0 0 (by decide), pvar7 2 0 (by decide), pvar7 3 0 (by decide),
        pvar7 3 1 (by decide), pvar7 3 2 (by decide), pvar7 3 3 (by decide),
        pvar7 6 0 (by decide), pvar7 6 1 (by decide), pvar7 7 0 (by decide),
        pvar7 7 1 (by decide)} ]
  let r₂ : Fin 2 → ℕ := ![2, 4]
  let m₂ : ∀ i : Fin 2, Fin (r₂ i) → Finset (MvPolynomial.PolarVar exm7Weight)
    | 0 => ![ exm7Gens 4, exm7Gens 5 ]
    | 1 => ![ exm7Gens 2, exm7Gens 3, exm7Gens 6, exm7Gens 7 ]
  let b₂M := fun t : Fin 4 ↦ restrictFinset (S₂ 1) (m₂ 1 t)
  let b₂J3 : Fin 3 → Finset {v : MvPolynomial.PolarVar exm7Weight // v ∈ S₂ 1} :=
    ![ b₂M 0, b₂M 2, b₂M 3 ]
  have ⟨hreg_b2J3, hpd_b2J3⟩ := squarefreeFamilyIdeal_privateVar_reg_pd (k := k) (by decide) b₂J3
    ![ ⟨pvar7 3 3 (by decide), by decide⟩,
       ⟨pvar7 6 1 (by decide), by decide⟩,
       ⟨pvar7 7 1 (by decide), by decide⟩ ]
    (by decide) (by decide)
  rw [show (Finset.univ.biUnion b₂J3).card = 9 from by decide] at hreg_b2J3
  let b₂ColRed : Fin 2 → Finset {v : MvPolynomial.PolarVar exm7Weight // v ∈ S₂ 1} :=
    ![ {⟨pvar7 2 0 (by decide), by decide⟩},
       restrictFinset (S₂ 1) (exm7Gens 7) ]
  have hb2_col : TauCeti.squarefreeFamilyIdeal (k := k) (fun t ↦ b₂J3 t \ b₂M 1) =
      TauCeti.squarefreeFamilyIdeal (k := k) b₂ColRed :=
    squarefreeFamilyIdeal_eq_of_cover _ _ (by decide) (by decide)
  let S_b2 : Fin 2 → Finset {v : MvPolynomial.PolarVar exm7Weight // v ∈ S₂ 1} :=
    ![ {⟨pvar7 2 0 (by decide), by decide⟩},
       restrictFinset (S₂ 1) (exm7Gens 7) ]
  let r_b2 : Fin 2 → ℕ := ![1, 1]
  let m_b2 : ∀ i : Fin 2, Fin (r_b2 i) → Finset {v : MvPolynomial.PolarVar exm7Weight // v ∈ S₂ 1}
    | 0 => ![ S_b2 0 ]
    | 1 => ![ S_b2 1 ]
  have ⟨hreg_b2c0, hpd_b2c0⟩ := squarefreeFamilyIdeal_disjointBlocks_reg_pd (k := k)
    S_b2 (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide)
    r_b2 (by intro i; fin_cases i <;> decide) m_b2
    (by intro i t; fin_cases i <;> fin_cases t <;> decide)
    (by intro i t; fin_cases i <;> fin_cases t <;> decide)
    b₂ColRed (by decide) (by decide) ![1, 3] ![0, 0]
    (fun i ↦ by
      fin_cases i
      · exact (restrictFinset_one_reg_pd (S_b2 0) (m_b2 0) (by decide) (c := 1) (by decide)).1
      · exact (restrictFinset_one_reg_pd (S_b2 1) (m_b2 1) (by decide) (c := 3) (by decide)).1)
    (fun i ↦ by
      fin_cases i
      · exact (restrictFinset_one_reg_pd (S_b2 0) (m_b2 0) (by decide) (c := 1) (by decide)).2
      · exact (restrictFinset_one_reg_pd (S_b2 1) (m_b2 1) (by decide) (c := 3) (by decide)).2)
  have hreg_b2c : TauCeti.polyReg (TauCeti.ofIdealObj _ k
      (TauCeti.squarefreeFamilyIdeal (k := k) (fun t ↦ b₂J3 t \ b₂M 1))
      (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal _ k
        (TauCeti.isMonomialIdeal_squarefreeFamilyIdeal _))) = (3 : WithBot ℤ) := by
    rw [polyReg_of_ideal_eq_ex _ (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal _ k
      (TauCeti.isMonomialIdeal_squarefreeFamilyIdeal _)) hb2_col, hreg_b2c0]; rfl
  have hpd_b2c : TauCeti.polyPd (TauCeti.ofIdealObj _ k
      (TauCeti.squarefreeFamilyIdeal (k := k) (fun t ↦ b₂J3 t \ b₂M 1))
      (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal _ k
        (TauCeti.isMonomialIdeal_squarefreeFamilyIdeal _))) = (1 : WithBot ℕ) := by
    rw [polyPd_of_ideal_eq_ex _ (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal _ k
      (TauCeti.isMonomialIdeal_squarefreeFamilyIdeal _)) hb2_col, hpd_b2c0]; rfl
  have ⟨hreg_b2, hpd_b2⟩ := squarefreeFamilyIdeal_split_var (k := k) b₂M (b₂M 1) b₂J3
    (squarefreeFamilyIdeal_eq_singleton_sup b₂M (b₂M 1) b₂J3 (by decide) (by decide))
    ⟨pvar7 0 0 (by decide), by decide⟩ (by decide) (by decide) (by decide)
    hreg_b2J3 hpd_b2J3 hreg_b2c hpd_b2c
  rw [show (b₂M 1).card = 5 from by decide] at hreg_b2
  have ⟨hreg_J2, hpd_J2⟩ := squarefreeFamilyIdeal_disjointBlocks_reg_pd (k := k)
    S₂ (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide)
    r₂ (by intro i; fin_cases i <;> decide) m₂
    (by intro i t; fin_cases i <;> fin_cases t <;> decide)
    (by intro i t; fin_cases i <;> fin_cases t <;> decide)
    J₂Gens (by decide) (by decide) ![4, 7] ![1, 2]
    (fun i ↦ by
      fin_cases i
      · exact (restrictFinset_privateVar_reg_pd (S₂ 0) (by decide) (m₂ 0)
          (fun t ↦ by fin_cases t <;> decide)
          ![pvar7 1 0 (by decide), pvar7 5 1 (by decide)]
          (fun t ↦ by fin_cases t <;> decide)
          (fun s t hst ↦ by
            fin_cases s <;> fin_cases t <;> first | exact absurd rfl hst | decide)
          (c := 5) (by decide)).1
      · exact hreg_b2)
    (fun i ↦ by
      fin_cases i
      · exact (restrictFinset_privateVar_reg_pd (S₂ 0) (by decide) (m₂ 0)
          (fun t ↦ by fin_cases t <;> decide)
          ![pvar7 1 0 (by decide), pvar7 5 1 (by decide)]
          (fun t ↦ by fin_cases t <;> decide)
          (fun s t hst ↦ by
            fin_cases s <;> fin_cases t <;> first | exact absurd rfl hst | decide)
          (c := 5) (by decide)).2
      · exact hpd_b2)
  have hreg_J2' : TauCeti.polyReg (TauCeti.ofIdealObj _ k
      (TauCeti.squarefreeFamilyIdeal (k := k) J₂Gens)
      (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal _ k
        (TauCeti.isMonomialIdeal_squarefreeFamilyIdeal J₂Gens))) = (10 : WithBot ℤ) := by
    rw [hreg_J2]; rfl
  have hpd_J2' : TauCeti.polyPd (TauCeti.ofIdealObj _ k
      (TauCeti.squarefreeFamilyIdeal (k := k) J₂Gens)
      (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal _ k
        (TauCeti.isMonomialIdeal_squarefreeFamilyIdeal J₂Gens))) = (4 : WithBot ℕ) := by
    rw [hpd_J2]; rfl
  have ⟨hreg_J1, hpd_J1⟩ := squarefreeFamilyIdeal_split_var (k := k) J₁Gens (exm7Gens 1) J₂Gens
    (squarefreeFamilyIdeal_eq_singleton_sup J₁Gens (exm7Gens 1) J₂Gens (by decide) (by decide))
    (pvar7 2 1 (by decide)) (by decide) (by decide) (by decide)
    hreg_J2' hpd_J2' hreg_J2c hpd_J2c
  rw [show (exm7Gens 1).card = 3 from by decide] at hreg_J1
  have ⟨hreg_tot, hpd_tot⟩ := squarefreeFamilyIdeal_split_var (k := k) exm7Gens (exm7Gens 0)
    J₁Gens (squarefreeFamilyIdeal_eq_singleton_sup exm7Gens (exm7Gens 0) J₁Gens
      (by decide) (by decide))
    (pvar7 1 1 (by decide)) (by decide) (by decide) (by decide)
    hreg_J1 hpd_J1 hreg_J1c hpd_J1c
  refine ⟨hor, harc, hwsum, hedge, ?_, ?_⟩
  · rw [← hreg_pol, polyReg_of_ideal_eq_ex _ (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal _ k
      (TauCeti.isMonomialIdeal_squarefreeFamilyIdeal _)) hpol, hreg_tot,
      show (exm7Gens 0).card = 3 from by decide]
    rfl
  · rw [← hpd_pol, polyPd_of_ideal_eq_ex _ (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal _ k
      (TauCeti.isMonomialIdeal_squarefreeFamilyIdeal _)) hpol, hpd_tot]
    rfl

end Example7

end Papers.arxiv_2309_10317
