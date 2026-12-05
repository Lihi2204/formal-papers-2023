module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prosenjit Howlader, Churn-Jung Liau,
   "Two-sorted Modal Logic for Formal and Rough Concepts", arXiv:2309.04115 (v1),
   https://arxiv.org/abs/2309.04115v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_04115.ConceptLattices

/-!
# Quotient Concept Lattices (Section 3, Theorem 7)

This module formalizes the quotient sets and lattice structures of Section 3 of Howlader and Liau
(*Two-sorted Modal Logic for Formal and Rough Concepts*, `arXiv:2309.04115` v1, lines 479–560):

- **Quotient sets & Lattice structures (Theorem 7)**:
  - `pcSetoid`, `LogicalPCQuot`, `instLatticeLogicalPCQuot` for $(Fm_{PC}/\equiv_1, \vee_1,
    \wedge_1)$ (using the repaired join $[(\phi, \psi)] \vee_1 [(\phi', \psi')] :=
    [(\square^{-1}(\psi \vee \psi'), \psi \vee \psi')]$).
  - `ocSetoid`, `LogicalOCQuot`, `instLatticeLogicalOCQuot` for $(Fm_{OC}/\equiv_2, \vee_2,
    \wedge_2)$ (using $[(\phi, \psi)] \wedge_2 [(\phi', \psi')] := [(\lozenge^{-1}(\psi \wedge
    \psi'), \psi \wedge \psi')]$ and $[(\phi, \psi)] \vee_2 [(\phi', \psi')] := [(\phi \vee \phi',
    \square(\phi \vee \phi'))]$).
  - `fcSetoid`, `LogicalFCQuot`, `instLatticeLogicalFCQuot` for $(Fm_{FC}/\equiv_3, \vee_3,
    \wedge_3)$.
  - `logicalPCQuot_le_iff`, `logicalOCQuot_le_iff`, `logicalFCQuot_le_iff`: order
    characterizations on the three quotient lattices.
  - `logicalConceptQuotients_are_lattices`: explicit Theorem 7 bundle pinning `sup` and `inf` to
    `pcSup`/`pcInf`, `ocSup`/`ocInf`, and `fcSup`/`fcInf`.
  - `logicalConceptQuotients_nontrivial_witness`: unconditional non-degeneracy witness on
    `Fin 2 × Fin 2` producing strictly ordered pairs in all three quotient lattices.

## Source correspondence

- `main.tex` (Section 3, lines 479–560): Theorem 7.

## Formalization notes

All results in this module are proved under standard Lean axioms.

- On lines 526 and 534–535 of `main.tex` (`arXiv:2309.04115` v1), the source paper writes
  $\wedge$ instead of $\vee$ in $\vee_1$ (inheriting the Corollary 1(a) typo falsified by
  `not_prop9a_and_not_corollary1a_literal`) and swaps the meet and join formulas with $\wedge$ in
  place of $\vee$ for $Fm_{OC}/\equiv_2$ (falsified by `not_prop9a_oc_and_not_corollary1b_literal`).
  Using the repaired interior-closed disjunction operations from `fmPC_and_ext_and_or_int_mem` and
  `fmOC_or_ext_and_and_int_mem`, Theorem 7 holds in full generality.
-/

@[expose] public section

namespace Papers.arxiv_2309_04115

universe u w

section QuotientLatticesTheorem7

variable {G M : Type u} [Nonempty G] [Nonempty M]

/-- Setoid induced by $\equiv_1$ on $Fm_{PC}(I)$. -/
def pcSetoid (I : SetRel G M) (P : Sort₂ → Type w) : Setoid (fmPC (P := P) I) where
  r := pcEquiv I
  iseqv :=
    { refl := fun _ ↦ by rw [pcEquiv_def, rsValidOnFrame_iff_iff]; intro _; rfl
      symm := fun h ↦ by
        rw [pcEquiv_def, rsValidOnFrame_iff_iff] at h ⊢; intro v; exact (h v).symm
      trans := fun h₁ h₂ ↦ by
        rw [pcEquiv_def, rsValidOnFrame_iff_iff] at h₁ h₂ ⊢; intro v; exact (h₁ v).trans (h₂ v) }

/-- Setoid induced by $\equiv_2$ on $Fm_{OC}(I)$. -/
def ocSetoid (I : SetRel G M) (P : Sort₂ → Type w) : Setoid (fmOC (P := P) I) where
  r := ocEquiv I
  iseqv :=
    { refl := fun _ ↦ by rw [ocEquiv_def, rsValidOnFrame_iff_iff]; intro _; rfl
      symm := fun h ↦ by
        rw [ocEquiv_def, rsValidOnFrame_iff_iff] at h ⊢; intro v; exact (h v).symm
      trans := fun h₁ h₂ ↦ by
        rw [ocEquiv_def, rsValidOnFrame_iff_iff] at h₁ h₂ ⊢; intro v; exact (h₁ v).trans (h₂ v) }

/-- Setoid induced by $\equiv_3$ on $Fm_{FC}(I)$. -/
def fcSetoid (I : SetRel G M) (P : Sort₂ → Type w) : Setoid (fmFC (P := P) I) where
  r := fcEquiv I
  iseqv :=
    { refl := fun _ ↦ by rw [fcEquiv_def, kfValidOnFrame_iff_iff]; intro _; rfl
      symm := fun h ↦ by
        rw [fcEquiv_def, kfValidOnFrame_iff_iff] at h ⊢; intro v; exact (h v).symm
      trans := fun h₁ h₂ ↦ by
        rw [fcEquiv_def, kfValidOnFrame_iff_iff] at h₁ h₂ ⊢; intro v; exact (h₁ v).trans (h₂ v) }

/-- Quotient $Fm_{PC}/\equiv_1$ of logical property-oriented concepts. -/
abbrev LogicalPCQuot (I : SetRel G M) (P : Sort₂ → Type w) :=
  Quotient (pcSetoid (P := P) I)

/-- Quotient $Fm_{OC}/\equiv_2$ of logical object-oriented concepts. -/
abbrev LogicalOCQuot (I : SetRel G M) (P : Sort₂ → Type w) :=
  Quotient (ocSetoid (P := P) I)

/-- Quotient $Fm_{FC}/\equiv_3$ of logical formal concepts. -/
abbrev LogicalFCQuot (I : SetRel G M) (P : Sort₂ → Type w) :=
  Quotient (fcSetoid (P := P) I)

section PCStructure

variable {P : Sort₂ → Type w}

/-- Representative meet operation $(\phi \wedge \phi', \lozenge(\phi \wedge \phi'))$ on
$Fm_{PC}(I)$. -/
def pcInfRep (I : SetRel G M) (x y : fmPC (P := P) I) : fmPC (P := P) I :=
  ⟨(x.1.1.and y.1.1, rsDia (x.1.1.and y.1.1)), (fmPC_and_ext_and_or_int_mem I x.2 y.2).1⟩

/-- Representative join operation $(\square^{-1}(\psi \vee \psi'), \psi \vee \psi')$ on
$Fm_{PC}(I)$. -/
def pcSupRep (I : SetRel G M) (x y : fmPC (P := P) I) : fmPC (P := P) I :=
  ⟨(rsBoxInv (x.1.2.or y.1.2), x.1.2.or y.1.2), (fmPC_and_ext_and_or_int_mem I x.2 y.2).2⟩

theorem pcInfRep_wellDefined (I : SetRel G M) {x₁ x₂ y₁ y₂ : fmPC (P := P) I}
    (hx : pcEquiv I x₁ x₂) (hy : pcEquiv I y₁ y₂) :
    pcEquiv I (pcInfRep I x₁ y₁) (pcInfRep I x₂ y₂) := by
  simp only [pcEquiv_def, pcInfRep, rsValidOnFrame_iff_iff, rsTruthSet_and] at hx hy ⊢
  intro v; rw [hx v, hy v]

theorem pcSupRep_wellDefined (I : SetRel G M) {x₁ x₂ y₁ y₂ : fmPC (P := P) I}
    (hx : pcEquiv I x₁ x₂) (hy : pcEquiv I y₁ y₂) :
    pcEquiv I (pcSupRep I x₁ y₁) (pcSupRep I x₂ y₂) := by
  rw [pcEquiv_iff_intent] at hx hy ⊢
  simp only [pcSupRep, rsValidOnFrame_iff_iff, rsTruthSet_or] at hx hy ⊢
  intro v; rw [hx v, hy v]

/-- Meet $\wedge_1$ on $Fm_{PC}/\equiv_1$: $[(\phi, \psi)] \wedge_1 [(\phi', \psi')] :=
[(\phi \wedge \phi', \lozenge(\phi \wedge \phi'))]$. -/
def pcInf (I : SetRel G M) : LogicalPCQuot I P → LogicalPCQuot I P → LogicalPCQuot I P :=
  Quotient.map₂ (pcInfRep I) fun _ _ hx _ _ hy ↦ pcInfRep_wellDefined I hx hy

/-- Join $\vee_1$ on $Fm_{PC}/\equiv_1$ (repaired): $[(\phi, \psi)] \vee_1 [(\phi', \psi')] :=
[(\square^{-1}(\psi \vee \psi'), \psi \vee \psi')]$. -/
def pcSup (I : SetRel G M) : LogicalPCQuot I P → LogicalPCQuot I P → LogicalPCQuot I P :=
  Quotient.map₂ (pcSupRep I) fun _ _ hx _ _ hy ↦ pcSupRep_wellDefined I hx hy

theorem pcInf_idem (I : SetRel G M) (a : LogicalPCQuot I P) : pcInf I a a = a :=
  Quotient.inductionOn a fun x ↦ Quotient.sound <| by
    change pcEquiv I (pcInfRep I x x) x
    simp only [pcEquiv_def, pcInfRep, rsValidOnFrame_iff_iff, rsTruthSet_and]
    intro v; exact Set.inter_self _

theorem pcInf_comm (I : SetRel G M) (a b : LogicalPCQuot I P) : pcInf I a b = pcInf I b a :=
  Quotient.inductionOn₂ a b fun x y ↦ Quotient.sound <| by
    change pcEquiv I (pcInfRep I x y) (pcInfRep I y x)
    simp only [pcEquiv_def, pcInfRep, rsValidOnFrame_iff_iff, rsTruthSet_and]
    intro v; exact Set.inter_comm _ _

theorem pcInf_assoc (I : SetRel G M) (a b c : LogicalPCQuot I P) :
    pcInf I (pcInf I a b) c = pcInf I a (pcInf I b c) :=
  Quotient.inductionOn₃ a b c fun x y z ↦ Quotient.sound <| by
    change pcEquiv I (pcInfRep I (pcInfRep I x y) z) (pcInfRep I x (pcInfRep I y z))
    simp only [pcEquiv_def, pcInfRep, rsValidOnFrame_iff_iff, rsTruthSet_and]
    intro v; exact Set.inter_assoc _ _ _

theorem pcInf_sup_self (I : SetRel G M) (a b : LogicalPCQuot I P) :
    pcInf I a (pcSup I a b) = a :=
  Quotient.inductionOn₂ a b fun x y ↦ Quotient.sound <| by
    change pcEquiv I (pcInfRep I x (pcSupRep I x y)) x
    simp only [pcEquiv_def, pcInfRep, pcSupRep, rsValidOnFrame_iff_iff, rsTruthSet_and,
      truthSet_rsBoxInv_eq, rsTruthSet_or]
    intro v
    apply Set.inter_eq_left.mpr
    have hx1 := x.2.2.2.1
    rw [rsValidOnFrame_iff_iff] at hx1
    have hx1v := hx1 v
    rw [truthSet_rsBoxInv_eq] at hx1v
    calc (MSModel.mk (contextToBidirectionalFrame I).toMSFrame v).truthSet x.1.1
        = approxBoxInv I
            ((MSModel.mk (contextToBidirectionalFrame I).toMSFrame v).truthSet x.1.2) := hx1v
      _ ⊆ approxBoxInv I
            ((MSModel.mk (contextToBidirectionalFrame I).toMSFrame v).truthSet x.1.2 ∪
              (MSModel.mk (contextToBidirectionalFrame I).toMSFrame v).truthSet y.1.2) :=
          (galoisConnection_approxDia_approxBoxInv I).monotone_u Set.subset_union_left

theorem pcSup_comm (I : SetRel G M) (a b : LogicalPCQuot I P) : pcSup I a b = pcSup I b a :=
  Quotient.inductionOn₂ a b fun x y ↦ Quotient.sound <| by
    change pcEquiv I (pcSupRep I x y) (pcSupRep I y x)
    rw [pcEquiv_iff_intent]
    simp only [pcSupRep, rsValidOnFrame_iff_iff, rsTruthSet_or]
    intro v; exact Set.union_comm _ _

/-- Theorem 7 (`Fm_PC/≡₁`): $(Fm_{PC}/\equiv_1, \vee_1, \wedge_1)$ is a lattice. -/
instance instLatticeLogicalPCQuot (I : SetRel G M) (P : Sort₂ → Type w) :
    Lattice (LogicalPCQuot I P) where
  sup := pcSup I
  inf := pcInf I
  le a b := pcInf I a b = a
  le_refl a := pcInf_idem I a
  le_trans a b c hab hbc := by
    rw [← hab, pcInf_assoc, hbc]
  le_antisymm a b hab hba := by
    calc a = pcInf I a b := hab.symm
      _ = pcInf I b a := pcInf_comm I a b
      _ = b := hba
  le_sup_left a b := pcInf_sup_self I a b
  le_sup_right a b := by
    rw [pcSup_comm]; exact pcInf_sup_self I b a
  sup_le a b c := by
    refine Quotient.inductionOn₃ a b c fun x y z hxz hyz ↦ Quotient.sound ?_
    change pcEquiv I (pcInfRep I (pcSupRep I x y) z) (pcSupRep I x y)
    have hxz' : pcEquiv I (pcInfRep I x z) x := Quotient.exact hxz
    have hyz' : pcEquiv I (pcInfRep I y z) y := Quotient.exact hyz
    simp only [pcEquiv_def, pcInfRep, pcSupRep, rsValidOnFrame_iff_iff, rsTruthSet_and,
      truthSet_rsBoxInv_eq, rsTruthSet_or] at hxz' hyz' ⊢
    intro v
    apply Set.inter_eq_left.mpr
    have hz1 := z.2.2.2.1; rw [rsValidOnFrame_iff_iff] at hz1
    have hz1v := hz1 v; rw [truthSet_rsBoxInv_eq] at hz1v
    have hx_sub : (MSModel.mk (contextToBidirectionalFrame I).toMSFrame v).truthSet x.1.2 ⊆
        (MSModel.mk (contextToBidirectionalFrame I).toMSFrame v).truthSet z.1.2 := by
      have hx2 := x.2.2.2.2; rw [rsValidOnFrame_iff_iff] at hx2
      have hx2v := hx2 v; rw [truthSet_rsDia_eq] at hx2v
      rw [← hx2v]
      have hz2 := z.2.2.2.2; rw [rsValidOnFrame_iff_iff] at hz2
      have hz2v := hz2 v; rw [truthSet_rsDia_eq] at hz2v
      rw [← hz2v]
      exact (galoisConnection_approxDia_approxBoxInv I).monotone_l (Set.inter_eq_left.mp (hxz' v))
    have hy_sub : (MSModel.mk (contextToBidirectionalFrame I).toMSFrame v).truthSet y.1.2 ⊆
        (MSModel.mk (contextToBidirectionalFrame I).toMSFrame v).truthSet z.1.2 := by
      have hy2 := y.2.2.2.2; rw [rsValidOnFrame_iff_iff] at hy2
      have hy2v := hy2 v; rw [truthSet_rsDia_eq] at hy2v
      rw [← hy2v]
      have hz2 := z.2.2.2.2; rw [rsValidOnFrame_iff_iff] at hz2
      have hz2v := hz2 v; rw [truthSet_rsDia_eq] at hz2v
      rw [← hz2v]
      exact (galoisConnection_approxDia_approxBoxInv I).monotone_l (Set.inter_eq_left.mp (hyz' v))
    calc approxBoxInv I
          ((MSModel.mk (contextToBidirectionalFrame I).toMSFrame v).truthSet x.1.2 ∪
            (MSModel.mk (contextToBidirectionalFrame I).toMSFrame v).truthSet y.1.2)
        ⊆ approxBoxInv I
            ((MSModel.mk (contextToBidirectionalFrame I).toMSFrame v).truthSet z.1.2) :=
          (galoisConnection_approxDia_approxBoxInv I).monotone_u (Set.union_subset hx_sub hy_sub)
      _ = (MSModel.mk (contextToBidirectionalFrame I).toMSFrame v).truthSet z.1.1 := hz1v.symm
  inf_le_left a b := by
    calc pcInf I (pcInf I a b) a = pcInf I (pcInf I b a) a := by rw [pcInf_comm I a b]
      _ = pcInf I b (pcInf I a a) := pcInf_assoc I b a a
      _ = pcInf I b a := by rw [pcInf_idem]
      _ = pcInf I a b := pcInf_comm I b a
  inf_le_right a b := by
    rw [pcInf_assoc, pcInf_idem]
  le_inf a b c hab hac := by
    rw [← pcInf_assoc, hab, hac]

theorem logicalPCQuot_le_iff (I : SetRel G M) (x y : fmPC (P := P) I) :
    (Quotient.mk (pcSetoid (P := P) I) x ≤ Quotient.mk (pcSetoid (P := P) I) y) ↔
      ValidOnFrame (contextToBidirectionalFrame I).toMSFrame (x.1.1.imp y.1.1) := by
  change Quotient.mk (pcSetoid (P := P) I) (pcInfRep I x y) =
    Quotient.mk (pcSetoid (P := P) I) x ↔ _
  rw [Quotient.eq]
  change pcEquiv I (pcInfRep I x y) x ↔ _
  simp only [pcEquiv_def, pcInfRep, rsValidOnFrame_iff_iff, rsValidOnFrame_imp_iff, rsTruthSet_and]
  exact ⟨fun h v ↦ Set.inter_eq_left.mp (h v), fun h v ↦ Set.inter_eq_left.mpr (h v)⟩

end PCStructure

section OCStructure

variable {P : Sort₂ → Type w}

/-- Representative meet operation $(\lozenge^{-1}(\psi \wedge \psi'), \psi \wedge \psi')$ on
$Fm_{OC}(I)$. -/
def ocInfRep (I : SetRel G M) (x y : fmOC (P := P) I) : fmOC (P := P) I :=
  ⟨(rsDiaInv (x.1.2.and y.1.2), x.1.2.and y.1.2), (fmOC_or_ext_and_and_int_mem I x.2 y.2).2⟩

/-- Representative join operation $(\phi \vee \phi', \square(\phi \vee \phi'))$ on
$Fm_{OC}(I)$. -/
def ocSupRep (I : SetRel G M) (x y : fmOC (P := P) I) : fmOC (P := P) I :=
  ⟨(x.1.1.or y.1.1, rsBox (x.1.1.or y.1.1)), (fmOC_or_ext_and_and_int_mem I x.2 y.2).1⟩

theorem ocInfRep_wellDefined (I : SetRel G M) {x₁ x₂ y₁ y₂ : fmOC (P := P) I}
    (hx : ocEquiv I x₁ x₂) (hy : ocEquiv I y₁ y₂) :
    ocEquiv I (ocInfRep I x₁ y₁) (ocInfRep I x₂ y₂) := by
  rw [ocEquiv_iff_intent] at hx hy ⊢
  simp only [ocInfRep, rsValidOnFrame_iff_iff, rsTruthSet_and] at hx hy ⊢
  intro v; rw [hx v, hy v]

theorem ocSupRep_wellDefined (I : SetRel G M) {x₁ x₂ y₁ y₂ : fmOC (P := P) I}
    (hx : ocEquiv I x₁ x₂) (hy : ocEquiv I y₁ y₂) :
    ocEquiv I (ocSupRep I x₁ y₁) (ocSupRep I x₂ y₂) := by
  simp only [ocEquiv_def, ocSupRep, rsValidOnFrame_iff_iff, rsTruthSet_or] at hx hy ⊢
  intro v; rw [hx v, hy v]

/-- Meet $\wedge_2$ on $Fm_{OC}/\equiv_2$: $[(\phi, \psi)] \wedge_2 [(\phi', \psi')] :=
[(\lozenge^{-1}(\psi \wedge \psi'), \psi \wedge \psi')]$. -/
def ocInf (I : SetRel G M) : LogicalOCQuot I P → LogicalOCQuot I P → LogicalOCQuot I P :=
  Quotient.map₂ (ocInfRep I) fun _ _ hx _ _ hy ↦ ocInfRep_wellDefined I hx hy

/-- Join $\vee_2$ on $Fm_{OC}/\equiv_2$: $[(\phi, \psi)] \vee_2 [(\phi', \psi')] :=
[(\phi \vee \phi', \square(\phi \vee \phi'))]$. -/
def ocSup (I : SetRel G M) : LogicalOCQuot I P → LogicalOCQuot I P → LogicalOCQuot I P :=
  Quotient.map₂ (ocSupRep I) fun _ _ hx _ _ hy ↦ ocSupRep_wellDefined I hx hy

theorem ocInf_idem (I : SetRel G M) (a : LogicalOCQuot I P) : ocInf I a a = a :=
  Quotient.inductionOn a fun x ↦ Quotient.sound <| by
    change ocEquiv I (ocInfRep I x x) x
    rw [ocEquiv_iff_intent]
    simp only [ocInfRep, rsValidOnFrame_iff_iff, rsTruthSet_and]
    intro v; exact Set.inter_self _

theorem ocInf_comm (I : SetRel G M) (a b : LogicalOCQuot I P) : ocInf I a b = ocInf I b a :=
  Quotient.inductionOn₂ a b fun x y ↦ Quotient.sound <| by
    change ocEquiv I (ocInfRep I x y) (ocInfRep I y x)
    rw [ocEquiv_iff_intent]
    simp only [ocInfRep, rsValidOnFrame_iff_iff, rsTruthSet_and]
    intro v; exact Set.inter_comm _ _

theorem ocInf_assoc (I : SetRel G M) (a b c : LogicalOCQuot I P) :
    ocInf I (ocInf I a b) c = ocInf I a (ocInf I b c) :=
  Quotient.inductionOn₃ a b c fun x y z ↦ Quotient.sound <| by
    change ocEquiv I (ocInfRep I (ocInfRep I x y) z) (ocInfRep I x (ocInfRep I y z))
    rw [ocEquiv_iff_intent]
    simp only [ocInfRep, rsValidOnFrame_iff_iff, rsTruthSet_and]
    intro v; exact Set.inter_assoc _ _ _

theorem ocSup_comm (I : SetRel G M) (a b : LogicalOCQuot I P) : ocSup I a b = ocSup I b a :=
  Quotient.inductionOn₂ a b fun x y ↦ Quotient.sound <| by
    change ocEquiv I (ocSupRep I x y) (ocSupRep I y x)
    simp only [ocEquiv_def, ocSupRep, rsValidOnFrame_iff_iff, rsTruthSet_or]
    intro v; exact Set.union_comm _ _

theorem ocInf_sup_self (I : SetRel G M) (a b : LogicalOCQuot I P) :
    ocInf I a (ocSup I a b) = a :=
  Quotient.inductionOn₂ a b fun x y ↦ Quotient.sound <| by
    change ocEquiv I (ocInfRep I x (ocSupRep I x y)) x
    rw [ocEquiv_iff_intent]
    simp only [ocInfRep, ocSupRep, rsValidOnFrame_iff_iff, rsTruthSet_and, truthSet_rsBox_eq,
      rsTruthSet_or]
    intro v
    apply Set.inter_eq_left.mpr
    have hx2 := x.2.2.2.2; rw [rsValidOnFrame_iff_iff] at hx2
    have hx2v := hx2 v; rw [truthSet_rsBox_eq] at hx2v
    calc (MSModel.mk (contextToBidirectionalFrame I).toMSFrame v).truthSet x.1.2
        = approxBox I
            ((MSModel.mk (contextToBidirectionalFrame I).toMSFrame v).truthSet x.1.1) :=
          hx2v.symm
      _ ⊆ approxBox I
            ((MSModel.mk (contextToBidirectionalFrame I).toMSFrame v).truthSet x.1.1 ∪
              (MSModel.mk (contextToBidirectionalFrame I).toMSFrame v).truthSet y.1.1) :=
          (galoisConnection_approxDiaInv_approxBox I).monotone_u Set.subset_union_left

/-- Theorem 7 (`Fm_OC/≡₂`): $(Fm_{OC}/\equiv_2, \vee_2, \wedge_2)$ is a lattice. -/
instance instLatticeLogicalOCQuot (I : SetRel G M) (P : Sort₂ → Type w) :
    Lattice (LogicalOCQuot I P) where
  sup := ocSup I
  inf := ocInf I
  le a b := ocInf I a b = a
  le_refl a := ocInf_idem I a
  le_trans a b c hab hbc := by
    rw [← hab, ocInf_assoc, hbc]
  le_antisymm a b hab hba := by
    calc a = ocInf I a b := hab.symm
      _ = ocInf I b a := ocInf_comm I a b
      _ = b := hba
  le_sup_left a b := ocInf_sup_self I a b
  le_sup_right a b := by
    rw [ocSup_comm]; exact ocInf_sup_self I b a
  sup_le a b c := by
    refine Quotient.inductionOn₃ a b c fun x y z hxz hyz ↦ Quotient.sound ?_
    change ocEquiv I (ocInfRep I (ocSupRep I x y) z) (ocSupRep I x y)
    have hxz' : ocEquiv I (ocInfRep I x z) x := Quotient.exact hxz
    have hyz' : ocEquiv I (ocInfRep I y z) y := Quotient.exact hyz
    rw [ocEquiv_iff_intent] at hxz' hyz' ⊢
    simp only [ocInfRep, ocSupRep, rsValidOnFrame_iff_iff, truthSet_rsBox_eq, rsTruthSet_and,
      rsTruthSet_or] at hxz' hyz' ⊢
    intro v
    apply Set.inter_eq_left.mpr
    have hz2 := z.2.2.2.2; rw [rsValidOnFrame_iff_iff] at hz2
    have hz2v := hz2 v; rw [truthSet_rsBox_eq] at hz2v
    have hx_sub : (MSModel.mk (contextToBidirectionalFrame I).toMSFrame v).truthSet x.1.1 ⊆
        (MSModel.mk (contextToBidirectionalFrame I).toMSFrame v).truthSet z.1.1 := by
      have hx1 := x.2.2.2.1; rw [rsValidOnFrame_iff_iff] at hx1
      have hx1v := hx1 v; rw [truthSet_rsDiaInv_eq] at hx1v
      rw [hx1v]
      have hz1 := z.2.2.2.1; rw [rsValidOnFrame_iff_iff] at hz1
      have hz1v := hz1 v; rw [truthSet_rsDiaInv_eq] at hz1v
      rw [hz1v]
      exact (galoisConnection_approxDiaInv_approxBox I).monotone_l (Set.inter_eq_left.mp (hxz' v))
    have hy_sub : (MSModel.mk (contextToBidirectionalFrame I).toMSFrame v).truthSet y.1.1 ⊆
        (MSModel.mk (contextToBidirectionalFrame I).toMSFrame v).truthSet z.1.1 := by
      have hy1 := y.2.2.2.1; rw [rsValidOnFrame_iff_iff] at hy1
      have hy1v := hy1 v; rw [truthSet_rsDiaInv_eq] at hy1v
      rw [hy1v]
      have hz1 := z.2.2.2.1; rw [rsValidOnFrame_iff_iff] at hz1
      have hz1v := hz1 v; rw [truthSet_rsDiaInv_eq] at hz1v
      rw [hz1v]
      exact (galoisConnection_approxDiaInv_approxBox I).monotone_l (Set.inter_eq_left.mp (hyz' v))
    calc approxBox I
          ((MSModel.mk (contextToBidirectionalFrame I).toMSFrame v).truthSet x.1.1 ∪
            (MSModel.mk (contextToBidirectionalFrame I).toMSFrame v).truthSet y.1.1)
        ⊆ approxBox I
            ((MSModel.mk (contextToBidirectionalFrame I).toMSFrame v).truthSet z.1.1) :=
          (galoisConnection_approxDiaInv_approxBox I).monotone_u (Set.union_subset hx_sub hy_sub)
      _ = (MSModel.mk (contextToBidirectionalFrame I).toMSFrame v).truthSet z.1.2 := hz2v
  inf_le_left a b := by
    calc ocInf I (ocInf I a b) a = ocInf I (ocInf I b a) a := by rw [ocInf_comm I a b]
      _ = ocInf I b (ocInf I a a) := ocInf_assoc I b a a
      _ = ocInf I b a := by rw [ocInf_idem]
      _ = ocInf I a b := ocInf_comm I b a
  inf_le_right a b := by
    rw [ocInf_assoc, ocInf_idem]
  le_inf a b c hab hac := by
    rw [← ocInf_assoc, hab, hac]

theorem logicalOCQuot_le_iff (I : SetRel G M) (x y : fmOC (P := P) I) :
    (Quotient.mk (ocSetoid (P := P) I) x ≤ Quotient.mk (ocSetoid (P := P) I) y) ↔
      ValidOnFrame (contextToBidirectionalFrame I).toMSFrame (x.1.1.imp y.1.1) := by
  change Quotient.mk (ocSetoid (P := P) I) (ocInfRep I x y) =
    Quotient.mk (ocSetoid (P := P) I) x ↔ _
  rw [Quotient.eq]
  change ocEquiv I (ocInfRep I x y) x ↔ _
  rw [ocEquiv_iff_intent]
  simp only [ocInfRep, rsValidOnFrame_iff_iff, rsValidOnFrame_imp_iff, rsTruthSet_and]
  have hx1 := x.2.2.2.1; rw [rsValidOnFrame_iff_iff] at hx1
  have hy1 := y.2.2.2.1; rw [rsValidOnFrame_iff_iff] at hy1
  have hx2 := x.2.2.2.2; rw [rsValidOnFrame_iff_iff] at hx2
  have hy2 := y.2.2.2.2; rw [rsValidOnFrame_iff_iff] at hy2
  constructor
  · intro h v
    have hx1v := hx1 v; rw [truthSet_rsDiaInv_eq] at hx1v
    have hy1v := hy1 v; rw [truthSet_rsDiaInv_eq] at hy1v
    rw [hx1v, hy1v]
    exact (galoisConnection_approxDiaInv_approxBox I).monotone_l (Set.inter_eq_left.mp (h v))
  · intro h v
    apply Set.inter_eq_left.mpr
    have hx2v := hx2 v; rw [truthSet_rsBox_eq] at hx2v
    have hy2v := hy2 v; rw [truthSet_rsBox_eq] at hy2v
    rw [← hx2v, ← hy2v]
    exact (galoisConnection_approxDiaInv_approxBox I).monotone_u (h v)

end OCStructure

section FCStructure

variable {P : Sort₂ → Type w}

/-- Representative meet operation $(\phi \wedge \phi', \boxminus(\phi \wedge \phi'))$ on
$Fm_{FC}(I)$. -/
def fcInfRep (I : SetRel G M) (x y : fmFC (P := P) I) : fmFC (P := P) I :=
  ⟨(x.1.1.and y.1.1, KFFormula.win (x.1.1.and y.1.1)),
    (fmFC_and_ext_and_and_int_mem I x.2 y.2).1⟩

/-- Representative join operation $(\boxminus^{-1}(\psi \wedge \psi'), \psi \wedge \psi')$ on
$Fm_{FC}(I)$. -/
def fcSupRep (I : SetRel G M) (x y : fmFC (P := P) I) : fmFC (P := P) I :=
  ⟨(KFFormula.winInv (x.1.2.and y.1.2), x.1.2.and y.1.2),
    (fmFC_and_ext_and_and_int_mem I x.2 y.2).2⟩

theorem fcInfRep_wellDefined (I : SetRel G M) {x₁ x₂ y₁ y₂ : fmFC (P := P) I}
    (hx : fcEquiv I x₁ x₂) (hy : fcEquiv I y₁ y₂) :
    fcEquiv I (fcInfRep I x₁ y₁) (fcInfRep I x₂ y₂) := by
  simp only [fcEquiv_def, fcInfRep, kfValidOnFrame_iff_iff, kfTruthSet_and] at hx hy ⊢
  intro v; rw [hx v, hy v]

theorem fcSupRep_wellDefined (I : SetRel G M) {x₁ x₂ y₁ y₂ : fmFC (P := P) I}
    (hx : fcEquiv I x₁ x₂) (hy : fcEquiv I y₁ y₂) :
    fcEquiv I (fcSupRep I x₁ y₁) (fcSupRep I x₂ y₂) := by
  rw [fcEquiv_iff_intent] at hx hy ⊢
  simp only [fcSupRep, kfValidOnFrame_iff_iff, kfTruthSet_and] at hx hy ⊢
  intro v; rw [hx v, hy v]

/-- Meet $\wedge_3$ on $Fm_{FC}/\equiv_3$: $[(\phi, \psi)] \wedge_3 [(\phi', \psi')] :=
[(\phi \wedge \phi', \boxminus(\phi \wedge \phi'))]$. -/
def fcInf (I : SetRel G M) : LogicalFCQuot I P → LogicalFCQuot I P → LogicalFCQuot I P :=
  Quotient.map₂ (fcInfRep I) fun _ _ hx _ _ hy ↦ fcInfRep_wellDefined I hx hy

/-- Join $\vee_3$ on $Fm_{FC}/\equiv_3$: $[(\phi, \psi)] \vee_3 [(\phi', \psi')] :=
[(\boxminus^{-1}(\psi \wedge \psi'), \psi \wedge \psi')]$. -/
def fcSup (I : SetRel G M) : LogicalFCQuot I P → LogicalFCQuot I P → LogicalFCQuot I P :=
  Quotient.map₂ (fcSupRep I) fun _ _ hx _ _ hy ↦ fcSupRep_wellDefined I hx hy

theorem fcInf_idem (I : SetRel G M) (a : LogicalFCQuot I P) : fcInf I a a = a :=
  Quotient.inductionOn a fun x ↦ Quotient.sound <| by
    change fcEquiv I (fcInfRep I x x) x
    simp only [fcEquiv_def, fcInfRep, kfValidOnFrame_iff_iff, kfTruthSet_and]
    intro v; exact Set.inter_self _

theorem fcInf_comm (I : SetRel G M) (a b : LogicalFCQuot I P) : fcInf I a b = fcInf I b a :=
  Quotient.inductionOn₂ a b fun x y ↦ Quotient.sound <| by
    change fcEquiv I (fcInfRep I x y) (fcInfRep I y x)
    simp only [fcEquiv_def, fcInfRep, kfValidOnFrame_iff_iff, kfTruthSet_and]
    intro v; exact Set.inter_comm _ _

theorem fcInf_assoc (I : SetRel G M) (a b c : LogicalFCQuot I P) :
    fcInf I (fcInf I a b) c = fcInf I a (fcInf I b c) :=
  Quotient.inductionOn₃ a b c fun x y z ↦ Quotient.sound <| by
    change fcEquiv I (fcInfRep I (fcInfRep I x y) z) (fcInfRep I x (fcInfRep I y z))
    simp only [fcEquiv_def, fcInfRep, kfValidOnFrame_iff_iff, kfTruthSet_and]
    intro v; exact Set.inter_assoc _ _ _

theorem fcSup_comm (I : SetRel G M) (a b : LogicalFCQuot I P) : fcSup I a b = fcSup I b a :=
  Quotient.inductionOn₂ a b fun x y ↦ Quotient.sound <| by
    change fcEquiv I (fcSupRep I x y) (fcSupRep I y x)
    rw [fcEquiv_iff_intent]
    simp only [fcSupRep, kfValidOnFrame_iff_iff, kfTruthSet_and]
    intro v; exact Set.inter_comm _ _

theorem fcInf_sup_self (I : SetRel G M) (a b : LogicalFCQuot I P) :
    fcInf I a (fcSup I a b) = a :=
  Quotient.inductionOn₂ a b fun x y ↦ Quotient.sound <| by
    change fcEquiv I (fcInfRep I x (fcSupRep I x y)) x
    simp only [fcEquiv_def, fcInfRep, fcSupRep, kfValidOnFrame_iff_iff, kfTruthSet_and,
      kfTruthSet_winInv_eq]
    intro v
    apply Set.inter_eq_left.mpr
    have hx1 := x.2.2.2.1; rw [kfValidOnFrame_iff_iff] at hx1
    have hx1v := hx1 v; rw [kfTruthSet_winInv_eq] at hx1v
    calc kfTruthSet (MSModel.mk (contextToBidirectionalFrame I).toMSFrame v) x.1.1
        = polarNeg I (kfTruthSet (MSModel.mk (contextToBidirectionalFrame I).toMSFrame v) x.1.2) :=
          hx1v
      _ ⊆ polarNeg I
            (kfTruthSet (MSModel.mk (contextToBidirectionalFrame I).toMSFrame v) x.1.2 ∩
              kfTruthSet (MSModel.mk (contextToBidirectionalFrame I).toMSFrame v) y.1.2) := by
          intro g hg m hm; exact hg hm.1

/-- Theorem 7 (`Fm_FC/≡₃`): $(Fm_{FC}/\equiv_3, \vee_3, \wedge_3)$ is a lattice. -/
instance instLatticeLogicalFCQuot (I : SetRel G M) (P : Sort₂ → Type w) :
    Lattice (LogicalFCQuot I P) where
  sup := fcSup I
  inf := fcInf I
  le a b := fcInf I a b = a
  le_refl a := fcInf_idem I a
  le_trans a b c hab hbc := by
    rw [← hab, fcInf_assoc, hbc]
  le_antisymm a b hab hba := by
    calc a = fcInf I a b := hab.symm
      _ = fcInf I b a := fcInf_comm I a b
      _ = b := hba
  le_sup_left a b := fcInf_sup_self I a b
  le_sup_right a b := by
    rw [fcSup_comm]; exact fcInf_sup_self I b a
  sup_le a b c := by
    refine Quotient.inductionOn₃ a b c fun x y z hxz hyz ↦ Quotient.sound ?_
    change fcEquiv I (fcInfRep I (fcSupRep I x y) z) (fcSupRep I x y)
    have hxz' : fcEquiv I (fcInfRep I x z) x := Quotient.exact hxz
    have hyz' : fcEquiv I (fcInfRep I y z) y := Quotient.exact hyz
    simp only [fcEquiv_def, fcInfRep, fcSupRep, kfValidOnFrame_iff_iff, kfTruthSet_and,
      kfTruthSet_winInv_eq] at hxz' hyz' ⊢
    intro v
    apply Set.inter_eq_left.mpr
    have hz1 := z.2.2.2.1; rw [kfValidOnFrame_iff_iff] at hz1
    have hz1v := hz1 v; rw [kfTruthSet_winInv_eq] at hz1v
    have hz_sub_x : kfTruthSet (MSModel.mk (contextToBidirectionalFrame I).toMSFrame v) z.1.2 ⊆
        kfTruthSet (MSModel.mk (contextToBidirectionalFrame I).toMSFrame v) x.1.2 := by
      have hx2 := x.2.2.2.2; rw [kfValidOnFrame_iff_iff] at hx2
      have hx2v := hx2 v; rw [kfTruthSet_win_eq] at hx2v
      rw [← hx2v]
      have hz2 := z.2.2.2.2; rw [kfValidOnFrame_iff_iff] at hz2
      have hz2v := hz2 v; rw [kfTruthSet_win_eq] at hz2v
      rw [← hz2v]
      have hsub := Set.inter_eq_left.mp (hxz' v)
      intro m hm g hg
      exact hm (hsub hg)
    have hz_sub_y : kfTruthSet (MSModel.mk (contextToBidirectionalFrame I).toMSFrame v) z.1.2 ⊆
        kfTruthSet (MSModel.mk (contextToBidirectionalFrame I).toMSFrame v) y.1.2 := by
      have hy2 := y.2.2.2.2; rw [kfValidOnFrame_iff_iff] at hy2
      have hy2v := hy2 v; rw [kfTruthSet_win_eq] at hy2v
      rw [← hy2v]
      have hz2 := z.2.2.2.2; rw [kfValidOnFrame_iff_iff] at hz2
      have hz2v := hz2 v; rw [kfTruthSet_win_eq] at hz2v
      rw [← hz2v]
      have hsub := Set.inter_eq_left.mp (hyz' v)
      intro m hm g hg
      exact hm (hsub hg)
    calc polarNeg I
          (kfTruthSet (MSModel.mk (contextToBidirectionalFrame I).toMSFrame v) x.1.2 ∩
            kfTruthSet (MSModel.mk (contextToBidirectionalFrame I).toMSFrame v) y.1.2)
        ⊆ polarNeg I
            (kfTruthSet (MSModel.mk (contextToBidirectionalFrame I).toMSFrame v) z.1.2) := by
          intro g hg m hm; exact hg ⟨hz_sub_x hm, hz_sub_y hm⟩
      _ = kfTruthSet (MSModel.mk (contextToBidirectionalFrame I).toMSFrame v) z.1.1 := hz1v.symm
  inf_le_left a b := by
    calc fcInf I (fcInf I a b) a = fcInf I (fcInf I b a) a := by rw [fcInf_comm I a b]
      _ = fcInf I b (fcInf I a a) := fcInf_assoc I b a a
      _ = fcInf I b a := by rw [fcInf_idem]
      _ = fcInf I a b := fcInf_comm I b a
  inf_le_right a b := by
    rw [fcInf_assoc, fcInf_idem]
  le_inf a b c hab hac := by
    rw [← fcInf_assoc, hab, hac]

theorem logicalFCQuot_le_iff (I : SetRel G M) (x y : fmFC (P := P) I) :
    (Quotient.mk (fcSetoid (P := P) I) x ≤ Quotient.mk (fcSetoid (P := P) I) y) ↔
      KFValidOnFrame (contextToBidirectionalFrame I).toMSFrame (x.1.1.imp y.1.1) := by
  change Quotient.mk (fcSetoid (P := P) I) (fcInfRep I x y) =
    Quotient.mk (fcSetoid (P := P) I) x ↔ _
  rw [Quotient.eq]
  change fcEquiv I (fcInfRep I x y) x ↔ _
  simp only [fcEquiv_def, fcInfRep, kfValidOnFrame_iff_iff, kfValidOnFrame_imp_iff, kfTruthSet_and]
  exact ⟨fun h v ↦ Set.inter_eq_left.mp (h v), fun h v ↦ Set.inter_eq_left.mpr (h v)⟩

end FCStructure

/-- Theorem 7 (`Fm_PC/≡₁`, `Fm_OC/≡₂`, `Fm_FC/≡₃` are lattices): explicit summary bundle pinning
each lattice's `sup` and `inf` operations to `pcSup`/`pcInf`, `ocSup`/`ocInf`, and
`fcSup`/`fcInf`. -/
theorem logicalConceptQuotients_are_lattices (I : SetRel G M) (P : Sort₂ → Type w) :
    (∃ L : Lattice (LogicalPCQuot I P), L.sup = pcSup I ∧ L.inf = pcInf I) ∧
    (∃ L : Lattice (LogicalOCQuot I P), L.sup = ocSup I ∧ L.inf = ocInf I) ∧
    (∃ L : Lattice (LogicalFCQuot I P), L.sup = fcSup I ∧ L.inf = fcInf I) :=
  ⟨⟨instLatticeLogicalPCQuot I P, rfl, rfl⟩,
   ⟨instLatticeLogicalOCQuot I P, rfl, rfl⟩,
   ⟨instLatticeLogicalFCQuot I P, rfl, rfl⟩⟩

end QuotientLatticesTheorem7

section QuotientNonDegeneracyWitness

/-- Unconditional finite non-degeneracy witness for `LogicalPCQuot`, `LogicalOCQuot`, and
`LogicalFCQuot` on the proper nonempty context
$I = \{(g, m) \in \mathrm{Fin}\,2 \times \mathrm{Fin}\,2 \mid g = 0 \lor m = 0\}$ over any
variable family `P : Sort₂ → Type w` with `p : P .s₁` and `q : P .s₂`: each quotient lattice
contains a strictly ordered pair $a < b$. -/
theorem logicalConceptQuotients_nontrivial_witness {P : Sort₂ → Type w}
    (p : P .s₁) (q : P .s₂) :
    let I : SetRel (Fin 2) (Fin 2) := {r | r.1 = 0 ∨ r.2 = 0}
    I ≠ ⊥ ∧ I ≠ ⊤ ∧
    (∃ a b : LogicalPCQuot I P, a < b) ∧
    (∃ a b : LogicalOCQuot I P, a < b) ∧
    (∃ a b : LogicalFCQuot I P, a < b) := by
  intro I
  rcases conceptEquiv_nontrivial_witness p q with
    ⟨hne_bot, hne_top, ⟨x₁, x₂, -, -, hne_pc, himp_pc⟩, ⟨y₁, y₂, -, -, hne_oc, himp_oc⟩,
      ⟨z₁, z₂, -, -, hne_fc, himp_fc⟩⟩
  refine ⟨hne_bot, hne_top,
    ⟨Quotient.mk (pcSetoid (P := P) I) x₁, Quotient.mk (pcSetoid (P := P) I) x₂, ?_⟩,
    ⟨Quotient.mk (ocSetoid (P := P) I) y₁, Quotient.mk (ocSetoid (P := P) I) y₂, ?_⟩,
    ⟨Quotient.mk (fcSetoid (P := P) I) z₁, Quotient.mk (fcSetoid (P := P) I) z₂, ?_⟩⟩
  · exact lt_of_le_of_ne ((logicalPCQuot_le_iff I x₁ x₂).mpr himp_pc)
      (fun h ↦ hne_pc (Quotient.exact h))
  · exact lt_of_le_of_ne ((logicalOCQuot_le_iff I y₁ y₂).mpr himp_oc)
      (fun h ↦ hne_oc (Quotient.exact h))
  · exact lt_of_le_of_ne ((logicalFCQuot_le_iff I z₁ z₂).mpr himp_fc)
      (fun h ↦ hne_fc (Quotient.exact h))

end QuotientNonDegeneracyWitness

end Papers.arxiv_2309_04115
