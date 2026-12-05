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

public import Papers.arxiv_2309_04115.ConceptLatticeQuotients

/-!
# Quotient Concept Lattice Isomorphisms and Semantic Embeddings (Section 3, Theorem 8)

This module formalizes Theorem 8(a)–(c) of Howlader and Liau (*Two-sorted Modal Logic for Formal
and Rough Concepts*, `arXiv:2309.04115` v1, lines 562–583), together with the valuation-indexed
monotone embeddings from the syntactic quotient concept lattices into the semantic concept lattices
of Theorem 1 (`ContextOperators`):

- `rsSatisfies_toKF_toRS_iff`: semantic round-trip $\rho(\tau(\chi)) \leftrightarrow \chi$ for
  the inverse translation $\tau : Fm(\mathbf{RS}) \to Fm(\mathbf{KF})$.
- `logicalFCQuotIsoPCQuotCompl`, `logicalFCQuotIsoPCQuotCompl_map_inf`,
  `logicalFCQuotIsoPCQuotCompl_map_sup`: Theorem 8(a), $(Fm_{FC}(\mathbb{K})/\equiv_3, \vee_3,
  \wedge_3) \simeq (Fm_{PC}(\mathbb{K}^c)/\equiv_1, \vee_1, \wedge_1)$ via $[(\phi, \psi)]
  \mapsto [(\rho(\phi), \neg\rho(\psi))]$.
- `logicalPCQuotIsoOCQuotDual`, `logicalPCQuotIsoOCQuotDual_map_inf`,
  `logicalPCQuotIsoOCQuotDual_map_sup`: Theorem 8(b), $(Fm_{PC}/\equiv_1, \vee_1, \wedge_1)
  \simeq^{\mathrm{op}} (Fm_{OC}/\equiv_2, \vee_2, \wedge_2)$ via $[(\phi, \psi)] \mapsto
  [(\neg\phi, \neg\psi)]$.
- `logicalFCQuotIsoOCQuotComplDual`, `logicalFCQuotIsoOCQuotComplDual_map_inf`,
  `logicalFCQuotIsoOCQuotComplDual_map_sup`: Theorem 8(c), $(Fm_{FC}(\mathbb{K})/\equiv_3,
  \vee_3, \wedge_3) \simeq^{\mathrm{op}} (Fm_{OC}(\mathbb{K}^c)/\equiv_2, \vee_2, \wedge_2)$
  via $[(\phi, \psi)] \mapsto [(\neg\rho(\phi), \rho(\psi))]$.
- `logicalConceptQuotient_lattice_isos`: combined Theorem 8(a)–(c) bundle explicitly asserting
  preservation/duality of `fcInf`/`fcSup`, `pcInf`/`pcSup`, and `ocInf`/`ocSup`.
- `logicalPCQuotToPropertyConcept`, `logicalOCQuotToObjectConcept`,
  `logicalFCQuotToFormalConcept`: valuation-indexed monotone homomorphisms into
  `PropertyOrientedConcept I`, `ObjectOrientedConcept I` (`Concept.ObjOrientedConcept`), and
  `FormalConcept I` (`Concept`).

## Source correspondence

- `main.tex` (Section 3, lines 562–583): Theorem 8(a)–(c).

## Formalization notes

All results in this module are proved under standard Lean axioms. No additional source divergences
occur beyond the Theorem 7 lattice operations documented in `ConceptLatticeQuotients`.
-/

@[expose] public section

namespace Papers.arxiv_2309_04115

universe u w

section LatticeIsomorphismsTheorem8

variable {G M : Type u} [Nonempty G] [Nonempty M] {P : Sort₂ → Type w}

/-- Semantic round-trip property of the inverse translation $\tau : Fm(\mathbf{RS}) \to
Fm(\mathbf{KF})$: for every $\mathbf{RS}$-formula $\chi$, $\rho(\tau(\chi))$ is satisfied at the
same worlds as $\chi$ in every two-sorted relational model. -/
theorem rsSatisfies_toKF_toRS_iff (M₀ : MSModel.{0, 0, w, u} rsSig P) :
    ∀ {s : Sort₂} (χ : RSFormula P s) (w : M₀.frame.W s),
      M₀.Satisfies w (RSFormula.toKF χ).toRS ↔ M₀.Satisfies w χ
  | _, .var _, _ => Iff.rfl
  | _, .neg χ, w => not_iff_not.mpr (rsSatisfies_toKF_toRS_iff M₀ χ w)
  | _, .and χ₁ χ₂, w =>
      and_congr (rsSatisfies_toKF_toRS_iff M₀ χ₁ w) (rsSatisfies_toKF_toRS_iff M₀ χ₂ w)
  | _, .box (Sum.inl ()) us, w => by
      conv_rhs => rw [← singTuple_eq us]
      change M₀.Satisfies w (rsBox (RSFormula.toKF (us ⟨0, by simp⟩)).toRS.neg.neg) ↔
        M₀.Satisfies w (rsBox (us ⟨0, by simp⟩))
      simp only [rsBox, satisfies_biBox, MSModel.Satisfies, not_not]
      exact forall₂_congr fun w' _ ↦ rsSatisfies_toKF_toRS_iff M₀ (us ⟨0, by simp⟩) w'
  | _, .box (Sum.inr ()) us, w => by
      conv_rhs => rw [← singTuple_eq us]
      change M₀.Satisfies w (rsBoxInv (RSFormula.toKF (us ⟨0, by simp⟩)).toRS.neg.neg) ↔
        M₀.Satisfies w (rsBoxInv (us ⟨0, by simp⟩))
      simp only [rsBoxInv, satisfies_biBoxInv, MSModel.Satisfies, not_not]
      exact forall₂_congr fun w' _ ↦ rsSatisfies_toKF_toRS_iff M₀ (us ⟨0, by simp⟩) w'
  | _, .dia (Sum.inl ()) us, w => by
      conv_rhs => rw [← singTuple_eq us]
      change M₀.Satisfies w (rsBox (RSFormula.toKF (us ⟨0, by simp⟩)).toRS.neg.neg.neg).neg ↔
        M₀.Satisfies w (rsDia (us ⟨0, by simp⟩))
      simp only [rsBox, rsDia, satisfies_biBox, satisfies_biDia, MSModel.Satisfies, not_not,
        not_forall, exists_prop]
      exact exists_congr fun w' ↦ and_congr_right fun _ ↦
        rsSatisfies_toKF_toRS_iff M₀ (us ⟨0, by simp⟩) w'
  | _, .dia (Sum.inr ()) us, w => by
      conv_rhs => rw [← singTuple_eq us]
      change M₀.Satisfies w (rsBoxInv (RSFormula.toKF (us ⟨0, by simp⟩)).toRS.neg.neg.neg).neg ↔
        M₀.Satisfies w (rsDiaInv (us ⟨0, by simp⟩))
      simp only [rsBoxInv, rsDiaInv, satisfies_biBoxInv, satisfies_biDiaInv, MSModel.Satisfies,
        not_not, not_forall, exists_prop]
      exact exists_congr fun w' ↦ and_congr_right fun _ ↦
        rsSatisfies_toKF_toRS_iff M₀ (us ⟨0, by simp⟩) w'

private lemma truthSet_toKF_toRS_eq (M₀ : MSModel.{0, 0, w, u} rsSig P)
    {s : Sort₂} (χ : RSFormula P s) :
    M₀.truthSet (RSFormula.toKF χ).toRS = M₀.truthSet χ := by
  ext w
  exact rsSatisfies_toKF_toRS_iff M₀ χ w

private lemma kfValidOnContext_iff_iff_rs (I : SetRel G M)
    {s : Sort₂} (φ ψ : KFFormula P s) :
    KFValidOnFrame (contextToBidirectionalFrame I).toMSFrame (φ.iff ψ) ↔
      ValidOnFrame (contextToBidirectionalFrame Iᶜ).toMSFrame (φ.toRS.iff ψ.toRS) :=
  kfValidOnContext_iff_rsValidOnCompl I (φ.iff ψ)

/-- Representative map $h([(\phi, \psi)]) := [(\rho(\phi), \neg\rho(\psi))]$ from
$Fm_{FC}(\mathbb{K})$ to $Fm_{PC}(\mathbb{K}^c)$. -/
def fcToPCComplRep (I : SetRel G M) (x : fmFC (P := P) I) : fmPC (P := P) Iᶜ :=
  ⟨(x.1.1.toRS, x.1.2.toRS.neg),
    (isLogicalFormalConcept_iff_toRS_isLogicalPropertyConcept_compl I x.1.1 x.1.2).mp x.2⟩

/-- Representative inverse map $[(\alpha, \beta)] \mapsto [(\tau(\alpha), \tau(\neg\beta))]$ from
$Fm_{PC}(\mathbb{K}^c)$ to $Fm_{FC}(\mathbb{K})$. -/
def pcComplToFCRep (I : SetRel G M) (y : fmPC (P := P) Iᶜ) : fmFC (P := P) I :=
  ⟨(RSFormula.toKF y.1.1, RSFormula.toKF y.1.2.neg), by
    have hy := y.2
    rw [← IsLogicalFormalConcept_def,
      isLogicalFormalConcept_iff_toRS_isLogicalPropertyConcept_compl]
    simp only [IsLogicalPropertyConcept_def, mem_fmPC_iff, mem_fmPCExt_iff, mem_fmPCInt_iff,
      rsValidOnFrame_iff_iff, truthSet_rsDia_eq, truthSet_rsBoxInv_eq, rsTruthSet_neg,
      truthSet_toKF_toRS_eq, compl_compl] at hy ⊢
    exact hy⟩

/-- Theorem 8(a): $(Fm_{FC}(\mathbb{K})/\equiv_3, \vee_3, \wedge_3)$ and
$(Fm_{PC}(\mathbb{K}^c)/\equiv_1, \vee_1, \wedge_1)$ are order- and lattice-isomorphic via
$[(\phi, \psi)] \mapsto [(\rho(\phi), \neg\rho(\psi))]$. -/
def logicalFCQuotIsoPCQuotCompl (I : SetRel G M) (P : Sort₂ → Type w) :
    LogicalFCQuot I P ≃o LogicalPCQuot Iᶜ P where
  toFun := Quotient.map (fcToPCComplRep I) fun x y hxy ↦ by
    change pcEquiv Iᶜ (fcToPCComplRep I x) (fcToPCComplRep I y)
    change fcEquiv I x y at hxy
    simp only [pcEquiv_def, fcToPCComplRep, ← kfValidOnContext_iff_iff_rs]
    exact hxy
  invFun := Quotient.map (pcComplToFCRep I) fun x y hxy ↦ by
    change fcEquiv I (pcComplToFCRep I x) (pcComplToFCRep I y)
    change pcEquiv Iᶜ x y at hxy
    simp only [fcEquiv_def, pcEquiv_def, pcComplToFCRep, kfValidOnContext_iff_iff_rs,
      rsValidOnFrame_iff_iff] at hxy ⊢
    intro v
    rw [truthSet_toKF_toRS_eq, truthSet_toKF_toRS_eq, hxy v]
  left_inv a := Quotient.inductionOn a fun x ↦ Quotient.sound <| by
    change fcEquiv I (pcComplToFCRep I (fcToPCComplRep I x)) x
    simp only [fcEquiv_def, pcComplToFCRep, fcToPCComplRep, kfValidOnContext_iff_iff_rs,
      rsValidOnFrame_iff_iff, truthSet_toKF_toRS_eq]
    intro _; trivial
  right_inv b := Quotient.inductionOn b fun y ↦ Quotient.sound <| by
    change pcEquiv Iᶜ (fcToPCComplRep I (pcComplToFCRep I y)) y
    simp only [pcEquiv_def, fcToPCComplRep, pcComplToFCRep, rsValidOnFrame_iff_iff,
      truthSet_toKF_toRS_eq]
    intro _; trivial
  map_rel_iff' {a b} := Quotient.inductionOn₂ a b fun x y ↦ by
    change Quotient.mk (pcSetoid (P := P) Iᶜ) (fcToPCComplRep I x) ≤
        Quotient.mk (pcSetoid (P := P) Iᶜ) (fcToPCComplRep I y) ↔
      Quotient.mk (fcSetoid (P := P) I) x ≤ Quotient.mk (fcSetoid (P := P) I) y
    rw [logicalPCQuot_le_iff, logicalFCQuot_le_iff]
    simp only [fcToPCComplRep, kfValidOnContext_iff_rsValidOnCompl]
    rfl

/-- Representative negation map $f([(\phi, \psi)]) := [(\neg\phi, \neg\psi)]$ from
$Fm_{PC}(\mathbb{K})$ to $Fm_{OC}(\mathbb{K})$. -/
def pcToOCNegRep (I : SetRel G M) (x : fmPC (P := P) I) : fmOC (P := P) I :=
  ⟨(x.1.1.neg, x.1.2.neg),
    (isLogicalPropertyConcept_iff_neg_isLogicalObjectConcept I x.1.1 x.1.2).mp x.2⟩

/-- Representative negation inverse map $[(\alpha, \beta)] \mapsto [(\neg\alpha, \neg\beta)]$
from $Fm_{OC}(\mathbb{K})$ to $Fm_{PC}(\mathbb{K})$. -/
def ocToPCNegRep (I : SetRel G M) (y : fmOC (P := P) I) : fmPC (P := P) I :=
  ⟨(y.1.1.neg, y.1.2.neg), by
    have hy := y.2
    rw [← IsLogicalPropertyConcept_def, isLogicalPropertyConcept_iff_neg_isLogicalObjectConcept]
    simp only [IsLogicalObjectConcept_def, mem_fmOC_iff, mem_fmOCExt_iff, mem_fmOCInt_iff,
      rsValidOnFrame_iff_iff, truthSet_rsDiaInv_eq, truthSet_rsBox_eq, rsTruthSet_neg,
      compl_compl] at hy ⊢
    exact hy⟩

/-- Theorem 8(b): $(Fm_{PC}(\mathbb{K})/\equiv_1, \vee_1, \wedge_1)$ and
$(Fm_{OC}(\mathbb{K})/\equiv_2, \vee_2, \wedge_2)$ are dually order- and lattice-isomorphic via
$[(\phi, \psi)] \mapsto [(\neg\phi, \neg\psi)]$. -/
def logicalPCQuotIsoOCQuotDual (I : SetRel G M) (P : Sort₂ → Type w) :
    LogicalPCQuot I P ≃o (LogicalOCQuot I P)ᵒᵈ where
  toFun a := OrderDual.toDual <| Quotient.map (pcToOCNegRep I) (fun x y hxy ↦ by
    change ocEquiv I (pcToOCNegRep I x) (pcToOCNegRep I y)
    change pcEquiv I x y at hxy
    simp only [ocEquiv_def, pcEquiv_def, pcToOCNegRep, rsValidOnFrame_iff_iff,
      rsTruthSet_neg] at hxy ⊢
    intro v; rw [hxy v]) a
  invFun b := Quotient.map (ocToPCNegRep I) (fun x y hxy ↦ by
    change pcEquiv I (ocToPCNegRep I x) (ocToPCNegRep I y)
    change ocEquiv I x y at hxy
    simp only [pcEquiv_def, ocEquiv_def, ocToPCNegRep, rsValidOnFrame_iff_iff,
      rsTruthSet_neg] at hxy ⊢
    intro v; rw [hxy v]) (OrderDual.ofDual b)
  left_inv a := Quotient.inductionOn a fun x ↦ Quotient.sound <| by
    change pcEquiv I (ocToPCNegRep I (pcToOCNegRep I x)) x
    simp only [pcEquiv_def, ocToPCNegRep, pcToOCNegRep, rsValidOnFrame_iff_iff, rsTruthSet_neg,
      compl_compl]
    intro _; trivial
  right_inv b := Quotient.inductionOn b fun y ↦ Quotient.sound <| by
    change ocEquiv I (pcToOCNegRep I (ocToPCNegRep I y)) y
    simp only [ocEquiv_def, pcToOCNegRep, ocToPCNegRep, rsValidOnFrame_iff_iff, rsTruthSet_neg,
      compl_compl]
    intro _; trivial
  map_rel_iff' {a b} := Quotient.inductionOn₂ a b fun x y ↦ by
    change Quotient.mk (ocSetoid (P := P) I) (pcToOCNegRep I y) ≤
        Quotient.mk (ocSetoid (P := P) I) (pcToOCNegRep I x) ↔
      Quotient.mk (pcSetoid (P := P) I) x ≤ Quotient.mk (pcSetoid (P := P) I) y
    rw [logicalOCQuot_le_iff, logicalPCQuot_le_iff]
    simp only [pcToOCNegRep, rsValidOnFrame_imp_iff, rsTruthSet_neg, Set.compl_subset_compl]

/-- Theorem 8(c): $(Fm_{FC}(\mathbb{K})/\equiv_3, \vee_3, \wedge_3)$ and
$(Fm_{OC}(\mathbb{K}^c)/\equiv_2, \vee_2, \wedge_2)$ are dually order- and lattice-isomorphic via
$[(\phi, \psi)] \mapsto [(\neg\rho(\phi), \rho(\psi))]$. -/
def logicalFCQuotIsoOCQuotComplDual (I : SetRel G M) (P : Sort₂ → Type w) :
    LogicalFCQuot I P ≃o (LogicalOCQuot Iᶜ P)ᵒᵈ :=
  (logicalFCQuotIsoPCQuotCompl I P).trans (logicalPCQuotIsoOCQuotDual Iᶜ P)

/-- Theorem 8(a), meet preservation: `logicalFCQuotIsoPCQuotCompl` preserves meets ($\wedge_3$ to
$\wedge_1$). -/
theorem logicalFCQuotIsoPCQuotCompl_map_inf (I : SetRel G M)
    (a b : LogicalFCQuot I P) :
    logicalFCQuotIsoPCQuotCompl I P (a ⊓ b) =
      logicalFCQuotIsoPCQuotCompl I P a ⊓ logicalFCQuotIsoPCQuotCompl I P b :=
  (logicalFCQuotIsoPCQuotCompl I P).map_inf a b

/-- Theorem 8(a), join preservation: `logicalFCQuotIsoPCQuotCompl` preserves joins ($\vee_3$ to
$\vee_1$). -/
theorem logicalFCQuotIsoPCQuotCompl_map_sup (I : SetRel G M)
    (a b : LogicalFCQuot I P) :
    logicalFCQuotIsoPCQuotCompl I P (a ⊔ b) =
      logicalFCQuotIsoPCQuotCompl I P a ⊔ logicalFCQuotIsoPCQuotCompl I P b :=
  (logicalFCQuotIsoPCQuotCompl I P).map_sup a b

/-- Theorem 8(b), meet-to-join duality: `logicalPCQuotIsoOCQuotDual` sends meets ($\wedge_1$) to
joins ($\vee_2$). -/
theorem logicalPCQuotIsoOCQuotDual_map_inf (I : SetRel G M)
    (a b : LogicalPCQuot I P) :
    OrderDual.ofDual (logicalPCQuotIsoOCQuotDual I P (a ⊓ b)) =
      OrderDual.ofDual (logicalPCQuotIsoOCQuotDual I P a) ⊔
        OrderDual.ofDual (logicalPCQuotIsoOCQuotDual I P b) :=
  congrArg OrderDual.ofDual ((logicalPCQuotIsoOCQuotDual I P).map_inf a b)

/-- Theorem 8(b), join-to-meet duality: `logicalPCQuotIsoOCQuotDual` sends joins ($\vee_1$) to
meets ($\wedge_2$). -/
theorem logicalPCQuotIsoOCQuotDual_map_sup (I : SetRel G M)
    (a b : LogicalPCQuot I P) :
    OrderDual.ofDual (logicalPCQuotIsoOCQuotDual I P (a ⊔ b)) =
      OrderDual.ofDual (logicalPCQuotIsoOCQuotDual I P a) ⊓
        OrderDual.ofDual (logicalPCQuotIsoOCQuotDual I P b) :=
  congrArg OrderDual.ofDual ((logicalPCQuotIsoOCQuotDual I P).map_sup a b)

/-- Theorem 8(c), meet-to-join duality: `logicalFCQuotIsoOCQuotComplDual` sends meets ($\wedge_3$)
to joins ($\vee_2$). -/
theorem logicalFCQuotIsoOCQuotComplDual_map_inf (I : SetRel G M)
    (a b : LogicalFCQuot I P) :
    OrderDual.ofDual (logicalFCQuotIsoOCQuotComplDual I P (a ⊓ b)) =
      OrderDual.ofDual (logicalFCQuotIsoOCQuotComplDual I P a) ⊔
        OrderDual.ofDual (logicalFCQuotIsoOCQuotComplDual I P b) :=
  congrArg OrderDual.ofDual ((logicalFCQuotIsoOCQuotComplDual I P).map_inf a b)

/-- Theorem 8(c), join-to-meet duality: `logicalFCQuotIsoOCQuotComplDual` sends joins ($\vee_3$)
to meets ($\wedge_2$). -/
theorem logicalFCQuotIsoOCQuotComplDual_map_sup (I : SetRel G M)
    (a b : LogicalFCQuot I P) :
    OrderDual.ofDual (logicalFCQuotIsoOCQuotComplDual I P (a ⊔ b)) =
      OrderDual.ofDual (logicalFCQuotIsoOCQuotComplDual I P a) ⊓
        OrderDual.ofDual (logicalFCQuotIsoOCQuotComplDual I P b) :=
  congrArg OrderDual.ofDual ((logicalFCQuotIsoOCQuotComplDual I P).map_sup a b)

/-- Theorem 8(a)–(c) bundled as stated in `main.tex` lines 562–568: for a context $\mathbb{K}$
and its complement $\mathbb{K}^c$, the three quotient concept lattices
`LogicalFCQuot I P`, `LogicalPCQuot Iᶜ P`, and `LogicalOCQuot Iᶜ P` satisfy the lattice
isomorphism and dual lattice isomorphism laws with explicit preservation/duality of
`fcInf`/`fcSup`, `pcInf`/`pcSup`, and `ocInf`/`ocSup`. -/
theorem logicalConceptQuotient_lattice_isos (I : SetRel G M) (P : Sort₂ → Type w) :
    (∃ h : LogicalFCQuot I P ≃o LogicalPCQuot Iᶜ P,
      (∀ a b, h (fcInf I a b) = pcInf Iᶜ (h a) (h b)) ∧
      (∀ a b, h (fcSup I a b) = pcSup Iᶜ (h a) (h b))) ∧
    (∃ f : LogicalPCQuot Iᶜ P ≃o (LogicalOCQuot Iᶜ P)ᵒᵈ,
      (∀ a b, OrderDual.ofDual (f (pcInf Iᶜ a b)) =
        ocSup Iᶜ (OrderDual.ofDual (f a)) (OrderDual.ofDual (f b))) ∧
      (∀ a b, OrderDual.ofDual (f (pcSup Iᶜ a b)) =
        ocInf Iᶜ (OrderDual.ofDual (f a)) (OrderDual.ofDual (f b)))) ∧
    (∃ g : LogicalFCQuot I P ≃o (LogicalOCQuot Iᶜ P)ᵒᵈ,
      (∀ a b, OrderDual.ofDual (g (fcInf I a b)) =
        ocSup Iᶜ (OrderDual.ofDual (g a)) (OrderDual.ofDual (g b))) ∧
      (∀ a b, OrderDual.ofDual (g (fcSup I a b)) =
        ocInf Iᶜ (OrderDual.ofDual (g a)) (OrderDual.ofDual (g b)))) :=
  ⟨⟨logicalFCQuotIsoPCQuotCompl I P,
    fun a b ↦ logicalFCQuotIsoPCQuotCompl_map_inf I a b,
    fun a b ↦ logicalFCQuotIsoPCQuotCompl_map_sup I a b⟩,
   ⟨logicalPCQuotIsoOCQuotDual Iᶜ P,
    fun a b ↦ logicalPCQuotIsoOCQuotDual_map_inf Iᶜ a b,
    fun a b ↦ logicalPCQuotIsoOCQuotDual_map_sup Iᶜ a b⟩,
   ⟨logicalFCQuotIsoOCQuotComplDual I P,
    fun a b ↦ logicalFCQuotIsoOCQuotComplDual_map_inf I a b,
    fun a b ↦ logicalFCQuotIsoOCQuotComplDual_map_sup I a b⟩⟩

/-- Valuation-indexed monotone map from the quotient lattice $Fm_{PC}/\equiv_1$ into the
complete lattice `PropertyOrientedConcept I`. -/
def logicalPCQuotToPropertyConcept (I : SetRel G M)
    (v : MSValuation rsSig P (contextToBidirectionalFrame I).toMSFrame) :
    LogicalPCQuot I P →o PropertyOrientedConcept I where
  toFun := Quotient.lift (fun x ↦ fmPCToPropertyConcept I v x.2) fun x y hxy ↦ by
    change pcEquiv I x y at hxy
    have hintent := (pcEquiv_iff_intent I x y).mp hxy
    simp only [pcEquiv_def, rsValidOnFrame_iff_iff] at hxy hintent
    ext1
    · exact hxy v
    · exact hintent v
  monotone' a b hab := Quotient.inductionOn₂ a b (fun x y hxy ↦ by
    rw [logicalPCQuot_le_iff, rsValidOnFrame_imp_iff] at hxy
    exact hxy v) hab

/-- Valuation-indexed monotone map from the quotient lattice $Fm_{OC}/\equiv_2$ into the
canonical complete lattice `ObjectOrientedConcept I` (`Concept.ObjOrientedConcept`). -/
def logicalOCQuotToObjectConcept (I : SetRel G M)
    (v : MSValuation rsSig P (contextToBidirectionalFrame I).toMSFrame) :
    LogicalOCQuot I P →o ObjectOrientedConcept I where
  toFun := Quotient.lift (fun x ↦ fmOCToObjectConcept I v x.2) fun x y hxy ↦ by
    change ocEquiv I x y at hxy
    simp only [ocEquiv_def, rsValidOnFrame_iff_iff] at hxy
    exact Concept.ObjOrientedConcept.ext (hxy v)
  monotone' a b hab := Quotient.inductionOn₂ a b (fun x y hxy ↦ by
    rw [logicalOCQuot_le_iff, rsValidOnFrame_imp_iff] at hxy
    exact hxy v) hab

/-- Valuation-indexed monotone map from the quotient lattice $Fm_{FC}/\equiv_3$ into the
canonical complete lattice `FormalConcept I` (`Concept`). -/
def logicalFCQuotToFormalConcept (I : SetRel G M)
    (v : MSValuation rsSig P (contextToBidirectionalFrame I).toMSFrame) :
    LogicalFCQuot I P →o FormalConcept I where
  toFun := Quotient.lift (fun x ↦ fmFCToFormalConcept I v x.2) fun x y hxy ↦ by
    change fcEquiv I x y at hxy
    simp only [fcEquiv_def, kfValidOnFrame_iff_iff] at hxy
    exact Concept.ext (hxy v)
  monotone' a b hab := Quotient.inductionOn₂ a b (fun x y hxy ↦ by
    rw [logicalFCQuot_le_iff, kfValidOnFrame_imp_iff] at hxy
    exact hxy v) hab

end LatticeIsomorphismsTheorem8

end Papers.arxiv_2309_04115
