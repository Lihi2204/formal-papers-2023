module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asier Estevan Muguerza, "A new approach on
   distributed systems: orderings and representability", arXiv:2306.16888 (v1),
   https://arxiv.org/abs/2306.16888. Original paper copyright (c) 2023 Asier Estevan Muguerza,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see Section 5 of CC BY 4.0, https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Order.Extension.RichterPeleg
public import Papers.arxiv_2306_16888.ProcessDefs

/-!
# Trace Quotients, Quasi-Finite Partial Orders, and Multi-Utility Synthesis (`arXiv:2306.16888v1`)

This module develops the quotient-trace theory, quasi-finite partial order characterizations, and
additive finite Richter--Peleg multi-utility synthesis of Section 5 of Asier Estevan Muguerza,
*A new approach on distributed systems: orderings and representability* (`arXiv:2306.16888v1`),
proved under standard Lean axioms:

1. **Process trace-intersection equivalences and quotient chains**: the intersection equivalence
   $\mathcal{I}_i$ of all outgoing left traces and incoming right traces on process $X_i$
   (`processTraceEquiv`, `processTraceSetoid`), order-convexity of classes
   (`processTraceEquiv_of_le_of_le`), the induced linear order on $\overline{X}_i = X_i /
   \mathcal{I}_i$ (`ProcessTraceQuotient`, `instLinearOrderProcessTraceQuotient`), and finiteness
   of quotient chains under inter-process communications (`finite_processTraceQuotient`).
2. **Induced quotient communications and causal invariance**: the quotient relation
   `quotientProcessComm`, finiteness of the quotient causal event poset
   (`finite_causalEvent_processTraceQuotient`), exact preservation of `commClosure`
   (`commClosure_quotientProcessComm_mk_iff`), acyclicity transfer
   (`instStdIrreflCausalPrecedenceQuotientProcessComm`), and inter-process causal equivalence
   (`causalPrecedence_quotientProcessComm_ne_iff`).
3. **Quasi-finite partial orders and near-completeness**: `IsQuasiFiniteOrder`, canonical
   inhabitation on `CausalEvent X P` (`isQuasiFiniteOrder_causalEvent`), and finite antichain width
   (`IsQuasiFiniteOrder.isNearCompletePreorder`, `IsQuasiFiniteOrder.exists_pos_hasPreorderWidth`).
4. **Additive Richter--Peleg multi-utility synthesis**: $v_l(i, x) = u_l(\langle i, \bar{x}
   \rangle) + w_i(x)$ (`quasiFiniteUtility`) yielding Richter--Peleg multi-utilities and causal
   process representations (`isRichterPelegMultiUtility_quasiFiniteUtility`,
   `isCausalProcessRep_quasiFiniteUtility`,
   `isRichterPelegMultiUtility_orderIso_quasiFiniteUtility`,
   `exists_finite_isRichterPelegMultiUtility_of_isProcessComm`).

## Main declarations

- `Papers.arxiv_2306_16888.processTraceEquiv`, `Papers.arxiv_2306_16888.processTraceSetoid`,
  `Papers.arxiv_2306_16888.ProcessTraceQuotient`,
  `Papers.arxiv_2306_16888.mkProcessTraceQuotient`,
  `Papers.arxiv_2306_16888.instLinearOrderProcessTraceQuotient`,
  `Papers.arxiv_2306_16888.finite_processTraceQuotient`.
- `Papers.arxiv_2306_16888.quotientProcessComm`,
  `Papers.arxiv_2306_16888.finite_causalEvent_processTraceQuotient`,
  `Papers.arxiv_2306_16888.commClosure_quotientProcessComm_mk_iff`,
  `Papers.arxiv_2306_16888.causalPrecedence_of_quotientProcessComm`,
  `Papers.arxiv_2306_16888.causalPrecedence_quotientProcessComm_ne_iff`.
- `Papers.arxiv_2306_16888.IsQuasiFiniteOrder`,
  `Papers.arxiv_2306_16888.isQuasiFiniteOrder_causalEvent`,
  `Papers.arxiv_2306_16888.IsQuasiFiniteOrder.isNearCompletePreorder`,
  `Papers.arxiv_2306_16888.IsQuasiFiniteOrder.exists_pos_hasPreorderWidth`.
- `Papers.arxiv_2306_16888.quasiFiniteUtility`,
  `Papers.arxiv_2306_16888.isRichterPelegMultiUtility_quasiFiniteUtility`,
  `Papers.arxiv_2306_16888.isCausalProcessRep_quasiFiniteUtility`,
  `Papers.arxiv_2306_16888.isRichterPelegMultiUtility_orderIso_quasiFiniteUtility`,
  `Papers.arxiv_2306_16888.exists_finite_isRichterPelegMultiUtility_of_isProcessComm`.

## Source correspondence

Makes explicit the trace-quotient, quasi-finiteness, and additive synthesis statements of Section 5
(`\label{snf}`, lines 1524--1599) of `arxiv.tex`
(`arXiv:2306.16888v1`):
- Trace-intersection equivalence $\mathcal{I}_i$ & finite quotient chains (lines 1532--1536):
  `processTraceEquiv`, `processTraceEquiv_of_le_of_le`, `processTraceSetoid`,
  `ProcessTraceQuotient`, `mkProcessTraceQuotient`, `instLinearOrderProcessTraceQuotient`,
  `finite_processTraceQuotient`.
- Definition 22 (`\label{Dnearfinite}`, lines 1545--1547) & Remark 23(1)--(2) (lines 1549--1556):
  `IsQuasiFiniteOrder`, `isQuasiFiniteOrder_causalEvent`,
  `IsQuasiFiniteOrder.isNearCompletePreorder`, `IsQuasiFiniteOrder.exists_pos_hasPreorderWidth`,
  `quotientProcessComm`, `finite_causalEvent_processTraceQuotient`,
  `commClosure_quotientProcessComm_mk_iff`, `causalPrecedence_of_quotientProcessComm`,
  `instStdIrreflCausalPrecedenceQuotientProcessComm`,
  `causalWeakOrder_quotientProcessComm_of_causalPrecedence`,
  `causalPrecedence_quotientProcessComm_ne_iff`.
- Theorem 24 (`\label{Prprep}`, lines 1562--1599): `quasiFiniteUtility`,
  `isRichterPelegMultiUtility_quasiFiniteUtility`, `isCausalProcessRep_quasiFiniteUtility`,
  `isRichterPelegMultiUtility_orderIso_quasiFiniteUtility`,
  `exists_finite_isRichterPelegMultiUtility_of_isProcessComm`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2306_16888

open Order

universe u

section ProcessTraceQuotient

variable {ι : Type*} {X : ι → Type*}

/-- On process $i$, two events $x, y \in X_i$ satisfy `processTraceEquiv P i x y`
($x \mathrel{\mathcal{I}_i} y$) if for every process $j \neq i$ they are simultaneously left-trace
equivalent under `commClosure (P i j)` and right-trace equivalent under `commClosure (P j i)`. -/
def processTraceEquiv [∀ k, Preorder (X k)] (P : ∀ i j : ι, X i → X j → Prop) (i : ι)
    (x y : X i) : Prop :=
  ∀ j : ι, j ≠ i →
    leftTraceEquiv (commClosure (P i j)) x y ∧ rightTraceEquiv (commClosure (P j i)) x y

theorem processTraceEquiv_def [∀ k, Preorder (X k)] (P : ∀ i j : ι, X i → X j → Prop) (i : ι)
    (x y : X i) :
    processTraceEquiv P i x y = ∀ j : ι, j ≠ i →
      leftTraceEquiv (commClosure (P i j)) x y ∧ rightTraceEquiv (commClosure (P j i)) x y := by
  rfl

@[grind =] theorem processTraceEquiv_iff [∀ k, Preorder (X k)] {P : ∀ i j : ι, X i → X j → Prop}
    {i : ι} {x y : X i} :
    processTraceEquiv P i x y ↔ ∀ j : ι, j ≠ i →
      leftTraceEquiv (commClosure (P i j)) x y ∧ rightTraceEquiv (commClosure (P j i)) x y :=
  Iff.rfl

@[simp] theorem processTraceEquiv_refl [∀ k, Preorder (X k)] (P : ∀ i j : ι, X i → X j → Prop)
    (i : ι) (x : X i) : processTraceEquiv P i x x :=
  fun _ _ ↦ ⟨leftTraceEquiv_refl _ x, rightTraceEquiv_refl _ x⟩

@[symm] theorem processTraceEquiv_symm [∀ k, Preorder (X k)] {P : ∀ i j : ι, X i → X j → Prop}
    {i : ι} {x y : X i} (h : processTraceEquiv P i x y) : processTraceEquiv P i y x :=
  fun j hji ↦ ⟨leftTraceEquiv_symm (h j hji).1, rightTraceEquiv_symm (h j hji).2⟩

theorem processTraceEquiv_trans [∀ k, Preorder (X k)] {P : ∀ i j : ι, X i → X j → Prop} {i : ι}
    {x y z : X i} (hxy : processTraceEquiv P i x y) (hyz : processTraceEquiv P i y z) :
    processTraceEquiv P i x z :=
  fun j hji ↦ ⟨leftTraceEquiv_trans (hxy j hji).1 (hyz j hji).1,
    rightTraceEquiv_trans (hxy j hji).2 (hyz j hji).2⟩

/-- `processTraceEquiv P i` is an equivalence relation on $X_i$. -/
theorem equivalence_processTraceEquiv [∀ k, Preorder (X k)] (P : ∀ i j : ι, X i → X j → Prop)
    (i : ι) : Equivalence (processTraceEquiv P i) :=
  ⟨processTraceEquiv_refl P i, processTraceEquiv_symm, processTraceEquiv_trans⟩

/-- Order-convexity of `processTraceEquiv` classes: if $x \le y \le z$ in $X_i$ and
$x \mathrel{\mathcal{I}_i} z$, then $x \mathrel{\mathcal{I}_i} y$. -/
theorem processTraceEquiv_of_le_of_le [∀ k, Preorder (X k)] {P : ∀ i j : ι, X i → X j → Prop}
    {i : ι} {x y z : X i} (hxy : x ≤ y) (hyz : y ≤ z) (hxz : processTraceEquiv P i x z) :
    processTraceEquiv P i x y := fun j hji ↦
  ⟨leftTraceEquiv_iff.mpr ⟨weakLeftTrace_commClosure_of_le (P i j) hxy,
      weakLeftTrace_trans (weakLeftTrace_commClosure_of_le (P i j) hyz)
        (leftTraceEquiv_iff.mp (hxz j hji).1).2⟩,
    rightTraceEquiv_iff.mpr ⟨weakRightTrace_commClosure_of_le (P j i) hxy,
      weakRightTrace_trans (weakRightTrace_commClosure_of_le (P j i) hyz)
        (rightTraceEquiv_iff.mp (hxz j hji).2).2⟩⟩

/-- The `Setoid` on $X_i$ induced by `processTraceEquiv P i`. -/
def processTraceSetoid [∀ k, Preorder (X k)] (P : ∀ i j : ι, X i → X j → Prop) (i : ι) :
    Setoid (X i) := ⟨processTraceEquiv P i, equivalence_processTraceEquiv P i⟩

theorem processTraceSetoid_def [∀ k, Preorder (X k)] (P : ∀ i j : ι, X i → X j → Prop) (i : ι) :
    processTraceSetoid P i = ⟨processTraceEquiv P i, equivalence_processTraceEquiv P i⟩ := by rfl

@[simp] theorem processTraceSetoid_rel [∀ k, Preorder (X k)] {P : ∀ i j : ι, X i → X j → Prop}
    {i : ι} {x y : X i} : (processTraceSetoid P i).r x y ↔ processTraceEquiv P i x y := Iff.rfl

/-- Quotient carrier $\overline{X}_i = X_i / \mathcal{I}_i$ of process $i$ modulo
`processTraceSetoid P i`. -/
@[expose] def ProcessTraceQuotient [∀ k, Preorder (X k)] (P : ∀ i j : ι, X i → X j → Prop)
    (i : ι) : Type _ := Quotient (processTraceSetoid P i)

/-- Canonical quotient projection $X_i \to \overline{X}_i$. -/
def mkProcessTraceQuotient [∀ k, Preorder (X k)] (P : ∀ i j : ι, X i → X j → Prop) (i : ι)
    (x : X i) : ProcessTraceQuotient P i := Quotient.mk (processTraceSetoid P i) x

theorem mkProcessTraceQuotient_def [∀ k, Preorder (X k)] (P : ∀ i j : ι, X i → X j → Prop) (i : ι)
    (x : X i) : mkProcessTraceQuotient P i x = Quotient.mk (processTraceSetoid P i) x := by rfl

/-- Surjectivity of `mkProcessTraceQuotient P i`. -/
theorem mkProcessTraceQuotient_surjective [∀ k, Preorder (X k)]
    (P : ∀ i j : ι, X i → X j → Prop) (i : ι) :
    Function.Surjective (mkProcessTraceQuotient P i) := Quotient.mk_surjective

@[simp, grind =] theorem mkProcessTraceQuotient_eq_iff [∀ k, Preorder (X k)]
    {P : ∀ i j : ι, X i → X j → Prop} {i : ι} {x y : X i} :
    mkProcessTraceQuotient P i x = mkProcessTraceQuotient P i y ↔ processTraceEquiv P i x y :=
  Quotient.eq

instance instNonemptyProcessTraceQuotient [∀ k, Preorder (X k)] (P : ∀ i j : ι, X i → X j → Prop)
    (i : ι) [Nonempty (X i)] : Nonempty (ProcessTraceQuotient P i) :=
  ⟨mkProcessTraceQuotient P i (Classical.arbitrary (X i))⟩

private lemma processTraceQuotient_le_wd [∀ k, LinearOrder (X k)]
    {P : ∀ i j : ι, X i → X j → Prop} {i : ι} {x x' y y' : X i}
    (hxx' : processTraceEquiv P i x x') (hyy' : processTraceEquiv P i y y')
    (h : processTraceEquiv P i x y ∨ x ≤ y) :
    processTraceEquiv P i x' y' ∨ x' ≤ y' := by
  by_cases heqv : processTraceEquiv P i x' y'
  · exact Or.inl heqv
  · refine Or.inr ?_
    have hnxy : ¬ processTraceEquiv P i x y := fun hxy ↦
      heqv (processTraceEquiv_trans (processTraceEquiv_symm hxx')
        (processTraceEquiv_trans hxy hyy'))
    have hxy : x ≤ y := h.resolve_left hnxy
    by_contra hlt'
    have hy'x' : y' < x' := not_le.mp hlt'
    rcases le_or_gt x y' with hxy' | hy'x
    · exact heqv (processTraceEquiv_trans (processTraceEquiv_symm hxx')
        (processTraceEquiv_of_le_of_le hxy' hy'x'.le hxx'))
    · exact heqv (processTraceEquiv_symm (processTraceEquiv_trans
        (processTraceEquiv_of_le_of_le hy'x.le hxy (processTraceEquiv_symm hyy')) hxx'))

/-- Canonical `LinearOrder` induced on `ProcessTraceQuotient P i` when every process $X_k$ is
linearly ordered. -/
noncomputable instance instLinearOrderProcessTraceQuotient [∀ k, LinearOrder (X k)]
    (P : ∀ i j : ι, X i → X j → Prop) (i : ι) : LinearOrder (ProcessTraceQuotient P i) where
  le := Quotient.lift₂ (s₁ := processTraceSetoid P i) (s₂ := processTraceSetoid P i)
    (fun x y ↦ processTraceEquiv P i x y ∨ x ≤ y)
    (by
      intro _ _ _ _ hx hy
      exact propext ⟨processTraceQuotient_le_wd hx hy,
        processTraceQuotient_le_wd (processTraceEquiv_symm hx) (processTraceEquiv_symm hy)⟩)
  le_refl q := by induction q using Quotient.ind; exact Or.inl (processTraceEquiv_refl P i _)
  le_trans qa qb qc hab hbc := by
    induction qa using Quotient.ind; induction qb using Quotient.ind
    induction qc using Quotient.ind; rename_i a b c
    rcases hab with hab_eq | hab_le
    · exact processTraceQuotient_le_wd (processTraceEquiv_symm hab_eq)
        (processTraceEquiv_refl P i c) hbc
    · rcases hbc with hbc_eq | hbc_le
      · exact processTraceQuotient_le_wd (processTraceEquiv_refl P i a) hbc_eq (Or.inr hab_le)
      · exact Or.inr (hab_le.trans hbc_le)
  le_antisymm qa qb hab hba := by
    induction qa using Quotient.ind; induction qb using Quotient.ind; rename_i a b
    rcases hab with hab_eq | hab_le
    · exact Quotient.sound hab_eq
    · rcases hba with hba_eq | hba_le
      exacts [(Quotient.sound hba_eq).symm,
        congrArg (mkProcessTraceQuotient P i) (le_antisymm hab_le hba_le)]
  le_total qa qb := by
    induction qa using Quotient.ind; induction qb using Quotient.ind; rename_i a b
    exact (le_total a b).imp Or.inr Or.inr
  toDecidableLE := Classical.decRel _

@[simp, grind =] theorem mkProcessTraceQuotient_le_iff [∀ k, LinearOrder (X k)]
    {P : ∀ i j : ι, X i → X j → Prop} {i : ι} {x y : X i} :
    mkProcessTraceQuotient P i x ≤ mkProcessTraceQuotient P i y ↔
      processTraceEquiv P i x y ∨ x ≤ y := by rfl

@[simp, grind =] theorem mkProcessTraceQuotient_lt_iff [∀ k, LinearOrder (X k)]
    {P : ∀ i j : ι, X i → X j → Prop} {i : ι} {x y : X i} :
    mkProcessTraceQuotient P i x < mkProcessTraceQuotient P i y ↔
      ¬ processTraceEquiv P i x y ∧ x < y := by
  rw [lt_iff_le_not_ge, mkProcessTraceQuotient_le_iff, mkProcessTraceQuotient_le_iff]
  refine ⟨fun ⟨_, h2⟩ ↦ ⟨fun heq ↦ h2 (Or.inl (processTraceEquiv_symm heq)),
    not_le.mp fun hyx ↦ h2 (Or.inr hyx)⟩, fun ⟨hne, hlt⟩ ↦ ⟨Or.inr hlt.le, ?_⟩⟩
  rintro (hyx_eq | hyx_le)
  exacts [hne (processTraceEquiv_symm hyx_eq), not_le_of_gt hlt hyx_le]

/-- The quotient projection `mkProcessTraceQuotient P i` is monotone on $X_i$. -/
theorem monotone_mkProcessTraceQuotient [∀ k, LinearOrder (X k)] (P : ∀ i j : ι, X i → X j → Prop)
    (i : ι) : Monotone (mkProcessTraceQuotient P i) :=
  fun _ _ hxy ↦ mkProcessTraceQuotient_le_iff.mpr (Or.inr hxy)

/-- When the index type $\iota$ is finite and $P$ is an inter-process communication family, every
quotient chain $\overline{X}_i = X_i / \mathcal{I}_i$ is finite. -/
theorem finite_processTraceQuotient [Finite ι] [∀ k, Preorder (X k)]
    {P : ∀ i j : ι, X i → X j → Prop} (hP : IsProcessComm P) (i : ι) :
    Finite (ProcessTraceQuotient P i) := by
  let OutPair (j : {j : ι // j ≠ i}) := {p : X i × X j.1 | P i j.1 p.1 p.2}
  let InPair (j : {j : ι // j ≠ i}) := {p : X j.1 × X i | P j.1 i p.1 p.2}
  have _ (j : {j : ι // j ≠ i}) : Finite (OutPair j) := (hP.isCommunication j.2.symm).finite
  have _ (j : {j : ι // j ≠ i}) : Finite (InPair j) := (hP.isCommunication j.2).finite
  let sig : ProcessTraceQuotient P i →
      ∀ j : {j : ι // j ≠ i}, Set (OutPair j) × Set (InPair j) :=
    fun q j ↦ ({p | @Quotient.out _ (processTraceSetoid P i) q ≤ p.1.1},
      {p | p.1.2 ≤ @Quotient.out _ (processTraceSetoid P i) q})
  refine Finite.of_injective sig fun q₁ q₂ hsig ↦ ?_
  have heqv : processTraceEquiv P i
      (@Quotient.out _ (processTraceSetoid P i) q₁)
      (@Quotient.out _ (processTraceSetoid P i) q₂) := by
    intro j hji
    have hj := congrFun hsig ⟨j, hji⟩
    have hout (p : OutPair ⟨j, hji⟩) := Set.ext_iff.mp (Prod.ext_iff.mp hj).1 p
    have hin (p : InPair ⟨j, hji⟩) := Set.ext_iff.mp (Prod.ext_iff.mp hj).2 p
    refine ⟨leftTraceEquiv_iff_forall.mpr fun _ ↦ ?_, rightTraceEquiv_iff_forall.mpr fun _ ↦ ?_⟩
    · simp only [commClosure_iff]
      exact ⟨fun ⟨x', z', hx', hPxz, hz'⟩ ↦ ⟨x', z', (hout ⟨(x', z'), hPxz⟩).mp hx', hPxz, hz'⟩,
        fun ⟨x', z', hx', hPxz, hz'⟩ ↦ ⟨x', z', (hout ⟨(x', z'), hPxz⟩).mpr hx', hPxz, hz'⟩⟩
    · simp only [commClosure_iff]
      exact ⟨fun ⟨w', x', hw', hPwx, hx'⟩ ↦ ⟨w', x', hw', hPwx, (hin ⟨(w', x'), hPwx⟩).mp hx'⟩,
        fun ⟨w', x', hw', hPwx, hx'⟩ ↦ ⟨w', x', hw', hPwx, (hin ⟨(w', x'), hPwx⟩).mpr hx'⟩⟩
  exact (@Quotient.out_eq _ (processTraceSetoid P i) q₁).symm.trans
    ((mkProcessTraceQuotient_eq_iff.mpr heqv).trans
      (@Quotient.out_eq _ (processTraceSetoid P i) q₂))

end ProcessTraceQuotient

section QuotientProcessComm

variable {ι : Type*} {X : ι → Type*}

/-- Induced inter-process relation on the trace quotients $\overline{X}_i \to \overline{X}_j$,
holding at $(\bar{x}, \bar{y})$ when some representatives $x \in \bar{x}$ and $y \in \bar{y}$
satisfy $P_{ij}(x, y)$. -/
def quotientProcessComm [∀ k, Preorder (X k)] (P : ∀ i j : ι, X i → X j → Prop) (i j : ι)
    (qx : ProcessTraceQuotient P i) (qy : ProcessTraceQuotient P j) : Prop :=
  ∃ x : X i, ∃ y : X j,
    mkProcessTraceQuotient P i x = qx ∧ mkProcessTraceQuotient P j y = qy ∧ P i j x y

theorem quotientProcessComm_def [∀ k, Preorder (X k)] (P : ∀ i j : ι, X i → X j → Prop) (i j : ι)
    (qx : ProcessTraceQuotient P i) (qy : ProcessTraceQuotient P j) :
    quotientProcessComm P i j qx qy = (∃ x : X i, ∃ y : X j,
      mkProcessTraceQuotient P i x = qx ∧ mkProcessTraceQuotient P j y = qy ∧ P i j x y) := by rfl

@[grind =] theorem quotientProcessComm_iff [∀ k, Preorder (X k)] {P : ∀ i j : ι, X i → X j → Prop}
    {i j : ι} {qx : ProcessTraceQuotient P i} {qy : ProcessTraceQuotient P j} :
    quotientProcessComm P i j qx qy ↔ ∃ x : X i, ∃ y : X j,
      mkProcessTraceQuotient P i x = qx ∧ mkProcessTraceQuotient P j y = qy ∧ P i j x y := Iff.rfl

theorem quotientProcessComm_of_rel [∀ k, Preorder (X k)] {P : ∀ i j : ι, X i → X j → Prop} {i j : ι}
    {x : X i} {y : X j} (h : P i j x y) :
    quotientProcessComm P i j (mkProcessTraceQuotient P i x) (mkProcessTraceQuotient P j y) :=
  ⟨x, y, rfl, rfl, h⟩

/-- Finiteness of the quotient causal event carrier
`CausalEvent (ProcessTraceQuotient P) (quotientProcessComm P)` under `[Finite ι]` and
`IsProcessComm P`. -/
theorem finite_causalEvent_processTraceQuotient [Finite ι] [∀ k, Preorder (X k)]
    {P : ∀ i j : ι, X i → X j → Prop} (hP : IsProcessComm P) :
    Finite (CausalEvent (ProcessTraceQuotient P) (quotientProcessComm P)) :=
  have _ : ∀ i : ι, Finite (ProcessTraceQuotient P i) := finite_processTraceQuotient hP
  Finite.of_equiv (Σ i : ι, ProcessTraceQuotient P i)
    (toCausalEvent (ProcessTraceQuotient P) (quotientProcessComm P))

/-- Exact invariance of `commClosure` under passing to `ProcessTraceQuotient` across distinct
processes $i \neq j$. -/
@[simp, grind =]
theorem commClosure_quotientProcessComm_mk_iff [∀ k, LinearOrder (X k)]
    {P : ∀ i j : ι, X i → X j → Prop} {i j : ι} (hij : i ≠ j) {x : X i} {y : X j} :
    commClosure (quotientProcessComm P i j)
        (mkProcessTraceQuotient P i x) (mkProcessTraceQuotient P j y) ↔
      commClosure (P i j) x y := by
  rw [commClosure_iff, commClosure_iff]
  refine ⟨?_, fun ⟨x', y', hx', hP, hy'⟩ ↦
    ⟨mkProcessTraceQuotient P i x', mkProcessTraceQuotient P j y',
      monotone_mkProcessTraceQuotient P i hx', quotientProcessComm_of_rel hP,
      monotone_mkProcessTraceQuotient P j hy'⟩⟩
  rintro ⟨_, _, hqx, ⟨x₁, y₁, rfl, rfl, hP₁⟩, hqy⟩
  have hwl : weakLeftTrace (commClosure (P i j)) x x₁ := by
    rcases mkProcessTraceQuotient_le_iff.mp hqx with heq | hle
    · exact (leftTraceEquiv_iff.mp (heq j hij.symm).1).1
    · exact weakLeftTrace_commClosure_of_le (P i j) hle
  have hwr : weakRightTrace (commClosure (P i j)) y₁ y := by
    rcases mkProcessTraceQuotient_le_iff.mp hqy with heq | hle
    · exact (rightTraceEquiv_iff.mp (heq i hij).2).1
    · exact weakRightTrace_commClosure_of_le (P i j) hle
  exact commClosure_iff.mp
    (r_of_weakLeftTrace_of_r_of_weakRightTrace hwl (commClosure_of_rel hP₁) hwr)

/-- Every causal precedence path in `(ProcessTraceQuotient P, quotientProcessComm P)` reflects to
`causalPrecedence X P` on arbitrary representatives. -/
theorem causalPrecedence_of_quotientProcessComm [∀ k, LinearOrder (X k)]
    {P : ∀ i j : ι, X i → X j → Prop} {i j : ι} {x : X i} {y : X j}
    (h : causalPrecedence (ProcessTraceQuotient P) (quotientProcessComm P)
      ⟨i, mkProcessTraceQuotient P i x⟩ ⟨j, mkProcessTraceQuotient P j y⟩) :
    causalPrecedence X P ⟨i, x⟩ ⟨j, y⟩ := by
  let R : (Σ k, ProcessTraceQuotient P k) → (Σ k, ProcessTraceQuotient P k) → Prop :=
    fun p q ↦ ∀ (xp : X p.1) (yq : X q.1),
      mkProcessTraceQuotient P p.1 xp = p.2 → mkProcessTraceQuotient P q.1 yq = q.2 →
        causalPrecedence X P ⟨p.1, xp⟩ ⟨q.1, yq⟩
  have _ : IsTrans (Σ k, ProcessTraceQuotient P k) R :=
    ⟨fun p q r hpq hqr xp zr hxp hzr ↦ by
      obtain ⟨yq, hyq⟩ := mkProcessTraceQuotient_surjective P q.1 q.2
      exact causalPrecedence_trans (hpq xp yq hxp hyq) (hqr yq zr hyq hzr)⟩
  have hall : ∀ p q,
      causalPrecedence (ProcessTraceQuotient P) (quotientProcessComm P) p q → R p q := by
    rw [causalPrecedence_le_iff]
    refine ⟨fun k qa qb hlt xp yq hxp hyq ↦ ?_, fun a b hab qa qb hcomm xp yq hxp hyq ↦ ?_⟩
    · dsimp at xp yq hxp hyq ⊢; subst hxp hyq
      exact causalPrecedence_of_lt (mkProcessTraceQuotient_lt_iff.mp hlt).2
    · dsimp at xp yq hxp hyq ⊢; subst hxp hyq
      exact commClosure_imp_causalPrecedence hab
        ((commClosure_quotientProcessComm_mk_iff hab).mp (commClosure_of_rel hcomm))
  exact hall _ _ h x y rfl rfl

/-- Acyclicity (`Std.Irrefl`) transfers from `(X, P)` to the quotient system
`(ProcessTraceQuotient P, quotientProcessComm P)`. -/
instance instStdIrreflCausalPrecedenceQuotientProcessComm [∀ k, LinearOrder (X k)]
    (P : ∀ i j : ι, X i → X j → Prop) [hirr : Std.Irrefl (causalPrecedence X P)] :
    Std.Irrefl (causalPrecedence (ProcessTraceQuotient P) (quotientProcessComm P)) where
  irrefl
    | ⟨i, qx⟩, h => by
      obtain ⟨x, rfl⟩ := mkProcessTraceQuotient_surjective P i qx
      exact hirr.irrefl ⟨i, x⟩ (causalPrecedence_of_quotientProcessComm h)

/-- Forward projection of `causalPrecedence X P` to `causalWeakOrder` in the quotient system
`(ProcessTraceQuotient P, quotientProcessComm P)`. -/
theorem causalWeakOrder_quotientProcessComm_of_causalPrecedence [∀ k, LinearOrder (X k)]
    {P : ∀ i j : ι, X i → X j → Prop} {p q : Σ k, X k} (h : causalPrecedence X P p q) :
    causalWeakOrder (ProcessTraceQuotient P) (quotientProcessComm P)
      ⟨p.1, mkProcessTraceQuotient P p.1 p.2⟩ ⟨q.1, mkProcessTraceQuotient P q.1 q.2⟩ := by
  let R : (Σ k, X k) → (Σ k, X k) → Prop := fun a b ↦
    causalWeakOrder (ProcessTraceQuotient P) (quotientProcessComm P)
      ⟨a.1, mkProcessTraceQuotient P a.1 a.2⟩ ⟨b.1, mkProcessTraceQuotient P b.1 b.2⟩
  have _ : IsTrans (Σ k, X k) R := ⟨fun _ _ _ ↦ causalWeakOrder_trans⟩
  have hall : ∀ a b, causalPrecedence X P a b → R a b := by
    rw [causalPrecedence_le_iff]
    refine ⟨fun i x y hlt ↦ ?_, fun i j hij x y hP ↦ ?_⟩
    · rcases eq_or_lt_of_le (monotone_mkProcessTraceQuotient P i hlt.le) with heq | hqlt
      · exact causalWeakOrder_iff.mpr (Or.inl (congrArg (Sigma.mk i) heq))
      · exact causalWeakOrder_iff.mpr (Or.inr (causalPrecedence_of_lt hqlt))
    · exact causalWeakOrder_iff.mpr
        (Or.inr (causalPrecedence_of_comm hij (quotientProcessComm_of_rel hP)))
  exact hall p q h

/-- Across distinct processes $i \neq j$, causal precedence in the quotient system coincides with
causal precedence in the original system. -/
@[simp, grind =]
theorem causalPrecedence_quotientProcessComm_ne_iff [∀ k, LinearOrder (X k)]
    {P : ∀ i j : ι, X i → X j → Prop} {i j : ι} (hij : i ≠ j) {x : X i} {y : X j} :
    causalPrecedence (ProcessTraceQuotient P) (quotientProcessComm P)
        ⟨i, mkProcessTraceQuotient P i x⟩ ⟨j, mkProcessTraceQuotient P j y⟩ ↔
      causalPrecedence X P ⟨i, x⟩ ⟨j, y⟩ := by
  refine ⟨causalPrecedence_of_quotientProcessComm, fun h ↦ ?_⟩
  rcases causalWeakOrder_iff.mp (causalWeakOrder_quotientProcessComm_of_causalPrecedence h) with
      heq | hprec
  · exact False.elim (hij (congrArg Sigma.fst heq))
  · exact hprec

end QuotientProcessComm

section QuasiFiniteOrder

/-- A partial order $Y$ is *quasi-finite* if it is order-isomorphic to the causal event poset of a
finite family of nonempty linearly ordered processes equipped with an acyclic inter-process
communication family. -/
def IsQuasiFiniteOrder (Y : Type u) [PartialOrder Y] : Prop :=
  ∃ (n : ℕ) (X : Fin n → Type u) (hLin : ∀ i, LinearOrder (X i)) (_ : ∀ i, Nonempty (X i))
    (P : ∀ i j : Fin n, X i → X j → Prop),
    IsProcessComm P ∧
      ∃ hIrrefl : @Std.Irrefl _ (@causalPrecedence (Fin n) X (fun i ↦ (hLin i).toPreorder) P),
        let _ : PartialOrder (CausalEvent X P) :=
          @instPartialOrderCausalEvent (Fin n) X (fun i ↦ (hLin i).toPreorder) P hIrrefl
        Nonempty (Y ≃o CausalEvent X P)

theorem isQuasiFiniteOrder_def (Y : Type u) [PartialOrder Y] :
    IsQuasiFiniteOrder Y =
      ∃ (n : ℕ) (X : Fin n → Type u) (hLin : ∀ i, LinearOrder (X i)) (_ : ∀ i, Nonempty (X i))
        (P : ∀ i j : Fin n, X i → X j → Prop),
        IsProcessComm P ∧
          ∃ hIrrefl : @Std.Irrefl _ (@causalPrecedence (Fin n) X (fun i ↦ (hLin i).toPreorder) P),
            let _ : PartialOrder (CausalEvent X P) :=
              @instPartialOrderCausalEvent (Fin n) X (fun i ↦ (hLin i).toPreorder) P hIrrefl
            Nonempty (Y ≃o CausalEvent X P) := by rfl

/-- Canonical inhabitation: for any finite family of nonempty linearly ordered processes $X_i$ with
acyclic inter-process communication family $P$, `CausalEvent X P` is a quasi-finite partial
order. -/
theorem isQuasiFiniteOrder_causalEvent {n : ℕ} (X : Fin n → Type u) [∀ i, LinearOrder (X i)]
    [∀ i, Nonempty (X i)] {P : ∀ i j : Fin n, X i → X j → Prop} (hP : IsProcessComm P)
    [hirr : Std.Irrefl (causalPrecedence X P)] :
    IsQuasiFiniteOrder (CausalEvent X P) :=
  ⟨n, X, inferInstance, inferInstance, P, hP, hirr, ⟨OrderIso.refl _⟩⟩

/-- Every quasi-finite partial order is near-complete (admits a finite antichain width). -/
theorem IsQuasiFiniteOrder.isNearCompletePreorder {Y : Type u} [PartialOrder Y]
    (hY : IsQuasiFiniteOrder Y) :
    IsNearCompletePreorder (· ≤ · : Y → Y → Prop) := by
  obtain ⟨n, X, hLin, _, P, _, hIrrefl, ⟨e⟩⟩ := hY
  let _ : ∀ i, LinearOrder (X i) := hLin
  let _ : Std.Irrefl (causalPrecedence X P) := hIrrefl
  let C : Fin n → Set Y := fun i ↦ Set.range (fun x : X i ↦ e.symm (toCausalEvent X P ⟨i, x⟩))
  have hcov : (⋃ i : Fin n, C i) = Set.univ := by
    ext y; simp only [Set.mem_iUnion, Set.mem_univ, iff_true, C, Set.mem_range]
    rcases hp : (toCausalEvent X P).symm (e y) with ⟨i, x⟩
    refine ⟨i, x, ?_⟩
    have h1 : toCausalEvent X P ⟨i, x⟩ = e y := by rw [← hp, (toCausalEvent X P).apply_symm_apply]
    rw [h1, e.symm_apply_apply]
  have hchain : ∀ i : Fin n, (C i).Pairwise fun y₁ y₂ ↦ y₁ ≤ y₂ ∨ y₂ ≤ y₁ := by
    rintro i _ ⟨x₁, rfl⟩ _ ⟨x₂, rfl⟩ _
    rcases le_total x₁ x₂ with h12 | h21
    · exact Or.inl (e.symm.monotone
        (toCausalEvent_le_iff.mpr (causalWeakOrder_same_iff_le.mpr h12)))
    · exact Or.inr (e.symm.monotone
        (toCausalEvent_le_iff.mpr (causalWeakOrder_same_iff_le.mpr h21)))
  exact isNearCompletePreorder_of_chain_cover hcov hchain

/-- Every nonempty quasi-finite partial order has positive finite antichain width $m \ge 1$. -/
theorem IsQuasiFiniteOrder.exists_pos_hasPreorderWidth {Y : Type u} [PartialOrder Y] [Nonempty Y]
    (hY : IsQuasiFiniteOrder Y) :
    ∃ m : ℕ, 1 ≤ m ∧ HasPreorderWidth (· ≤ · : Y → Y → Prop) m := by
  obtain ⟨m, hm⟩ := isNearCompletePreorder_iff.mp hY.isNearCompletePreorder
  exact ⟨m, hm.one_le, hm⟩

end QuasiFiniteOrder

section QuasiFiniteMultiUtility

/-- Additive utility synthesis $v_l(i, x) = u_l(\langle i, \bar{x} \rangle) + w_i(x)$ combining a
family $u_l$ on the quotient causal poset with local utilities $w_i : X_i \to \mathbb{R}$. -/
def quasiFiniteUtility {κ ι : Type*} {X : ι → Type*} [∀ i, Preorder (X i)]
    (P : ∀ i j : ι, X i → X j → Prop)
    (u : κ → CausalEvent (ProcessTraceQuotient P) (quotientProcessComm P) → ℝ)
    (w : ∀ i : ι, X i → ℝ) (l : κ) (i : ι) (x : X i) : ℝ :=
  u l (toCausalEvent (ProcessTraceQuotient P) (quotientProcessComm P)
    ⟨i, mkProcessTraceQuotient P i x⟩) + w i x

theorem quasiFiniteUtility_def {κ ι : Type*} {X : ι → Type*} [∀ i, Preorder (X i)]
    (P : ∀ i j : ι, X i → X j → Prop)
    (u : κ → CausalEvent (ProcessTraceQuotient P) (quotientProcessComm P) → ℝ)
    (w : ∀ i : ι, X i → ℝ) :
    quasiFiniteUtility P u w = fun l i x ↦
      u l (toCausalEvent (ProcessTraceQuotient P) (quotientProcessComm P)
        ⟨i, mkProcessTraceQuotient P i x⟩) + w i x := by rfl

@[simp, grind =] theorem quasiFiniteUtility_apply {κ ι : Type*} {X : ι → Type*}
    [∀ i, Preorder (X i)] (P : ∀ i j : ι, X i → X j → Prop)
    (u : κ → CausalEvent (ProcessTraceQuotient P) (quotientProcessComm P) → ℝ)
    (w : ∀ i : ι, X i → ℝ) (l : κ) (i : ι) (x : X i) :
    quasiFiniteUtility P u w l i x =
      u l (toCausalEvent (ProcessTraceQuotient P) (quotientProcessComm P)
        ⟨i, mkProcessTraceQuotient P i x⟩) + w i x := by rfl

private lemma quasiFiniteUtility_lt_of_causalPrecedence {κ ι : Type*} {X : ι → Type*}
    [∀ i, LinearOrder (X i)] {P : ∀ i j : ι, X i → X j → Prop}
    [Std.Irrefl (causalPrecedence X P)]
    {u : κ → CausalEvent (ProcessTraceQuotient P) (quotientProcessComm P) → ℝ}
    (hu : IsBijectiveRichterPelegMultiUtility (Set.range u))
    {w : ∀ i : ι, X i → ℝ} (hw_range : ∀ i x, w i x ∈ Set.Ioo (0 : ℝ) 1)
    (hw_rep : ∀ i, RepresentsTotalPreorder (· ≤ ·) (w i)) (l : κ) {i j : ι}
    {x : X i} {y : X j} (hprec : causalPrecedence X P ⟨i, x⟩ ⟨j, y⟩) :
    quasiFiniteUtility P u w l i x < quasiFiniteUtility P u w l j y := by
  let qx := toCausalEvent (ProcessTraceQuotient P) (quotientProcessComm P)
    ⟨i, mkProcessTraceQuotient P i x⟩
  let qy := toCausalEvent (ProcessTraceQuotient P) (quotientProcessComm P)
    ⟨j, mkProcessTraceQuotient P j y⟩
  by_cases hij : i = j
  · subst hij
    have hlt : x < y := causalPrecedence_same_iff_lt.mp hprec
    have hw_lt : w i x < w i y := (hw_rep i).strict_iff.mp (lt_iff_le_not_ge.mp hlt)
    have hq_le : qx ≤ qy := toCausalEvent_le_iff.mpr
      (causalWeakOrder_same_iff_le.mpr (monotone_mkProcessTraceQuotient P i hlt.le))
    have hu_le : u l qx ≤ u l qy :=
      (hu.isRichterPelegMultiUtility.isMultiUtility.isIsotonic ⟨l, rfl⟩).le_of_rel hq_le
    dsimp only [quasiFiniteUtility]; linarith
  · have hq_lt : qx < qy :=
      toCausalEvent_lt_iff.mpr ((causalPrecedence_quotientProcessComm_ne_iff hij).mpr hprec)
    have hu_lt : u l qx < u l qy :=
      (hu.isRichterPelegMultiUtility.isRichterPelegUtility ⟨l, rfl⟩).lt_of_strict
        (lt_iff_le_not_ge.mp hq_lt)
    have hu_gap : u l qx + 1 ≤ u l qy := hu.add_one_le_of_lt ⟨l, rfl⟩ hu_lt
    dsimp only [quasiFiniteUtility]; linarith [(hw_range i x).2, (hw_range j y).1]

private lemma causalWeakOrder_of_forall_quasiFiniteUtility_le {κ ι : Type*} [Nonempty κ]
    {X : ι → Type*} [∀ i, LinearOrder (X i)] {P : ∀ i j : ι, X i → X j → Prop}
    [Std.Irrefl (causalPrecedence X P)]
    {u : κ → CausalEvent (ProcessTraceQuotient P) (quotientProcessComm P) → ℝ}
    (hu : IsBijectiveRichterPelegMultiUtility (Set.range u))
    {w : ∀ i : ι, X i → ℝ} (hw_range : ∀ i x, w i x ∈ Set.Ioo (0 : ℝ) 1)
    (hw_rep : ∀ i, RepresentsTotalPreorder (· ≤ ·) (w i)) {i j : ι} {x : X i} {y : X j}
    (hle : ∀ l : κ, quasiFiniteUtility P u w l i x ≤ quasiFiniteUtility P u w l j y) :
    causalWeakOrder X P ⟨i, x⟩ ⟨j, y⟩ := by
  let qx := toCausalEvent (ProcessTraceQuotient P) (quotientProcessComm P)
    ⟨i, mkProcessTraceQuotient P i x⟩
  let qy := toCausalEvent (ProcessTraceQuotient P) (quotientProcessComm P)
    ⟨j, mkProcessTraceQuotient P j y⟩
  have hu_le : ∀ l : κ, u l qx ≤ u l qy := fun l ↦ by
    by_contra hlt'
    have hgap : u l qy + 1 ≤ u l qx := hu.add_one_le_of_lt ⟨l, rfl⟩ (not_le.mp hlt')
    have hvl := hle l
    dsimp only [quasiFiniteUtility] at hvl; linarith [(hw_range i x).1, (hw_range j y).2]
  have hq_weak := toCausalEvent_le_iff.mp
    ((hu.isRichterPelegMultiUtility.isMultiUtility.rel_iff_forall_le).mpr
      (by rintro _ ⟨l, rfl⟩; exact hu_le l))
  by_cases hij : i = j
  · subst hij
    rcases eq_or_lt_of_le (causalWeakOrder_same_iff_le.mp hq_weak) with heq | hlt
    · obtain ⟨l₀⟩ := ‹Nonempty κ›
      have hu_eq : u l₀ qx = u l₀ qy := by dsimp only [qx, qy]; rw [heq]
      have hvl₀ := hle l₀; dsimp only [quasiFiniteUtility] at hvl₀
      exact causalWeakOrder_same_iff_le.mpr
        ((representsTotalPreorder_iff.mp (hw_rep i) x y).mpr (by linarith))
    · exact causalWeakOrder_same_iff_le.mpr (mkProcessTraceQuotient_lt_iff.mp hlt).2.le
  · rcases causalWeakOrder_iff.mp hq_weak with heq | hq_prec
    exacts [False.elim (hij (congrArg Sigma.fst heq)),
      causalWeakOrder_iff.mpr (Or.inr ((causalPrecedence_quotientProcessComm_ne_iff hij).mp
        hq_prec))]

/-- **Richter--Peleg Multi-Utility Synthesis for Quasi-Finite Causal Posets**: combining any
nonempty bijective Richter--Peleg multi-utility $\{u_l\}$ on the quotient causal poset with
$(0, 1)$-valued utilities $w_i$ of the local chains produces a Richter--Peleg multi-utility of the
causal partial order `CausalEvent X P`. -/
theorem isRichterPelegMultiUtility_quasiFiniteUtility {κ ι : Type*} [Nonempty κ]
    {X : ι → Type*} [∀ i, LinearOrder (X i)] {P : ∀ i j : ι, X i → X j → Prop}
    [Std.Irrefl (causalPrecedence X P)]
    {u : κ → CausalEvent (ProcessTraceQuotient P) (quotientProcessComm P) → ℝ}
    (hu : IsBijectiveRichterPelegMultiUtility (Set.range u))
    {w : ∀ i : ι, X i → ℝ} (hw_range : ∀ i x, w i x ∈ Set.Ioo (0 : ℝ) 1)
    (hw_rep : ∀ i, RepresentsTotalPreorder (· ≤ ·) (w i)) :
    IsRichterPelegMultiUtility (· ≤ · : CausalEvent X P → CausalEvent X P → Prop)
      (Set.range fun l : κ ↦ fun e : CausalEvent X P ↦
        glueProcessMap (quasiFiniteUtility P u w l) ((toCausalEvent X P).symm e)) := by
  let V : κ → CausalEvent X P → ℝ :=
    fun l e ↦ glueProcessMap (quasiFiniteUtility P u w l) ((toCausalEvent X P).symm e)
  have hsm : ∀ l : κ, StrictMono (V l) := by
    intro l e₁ e₂ hlt
    rcases hp₁ : (toCausalEvent X P).symm e₁ with ⟨i, x⟩
    rcases hp₂ : (toCausalEvent X P).symm e₂ with ⟨j, y⟩
    have he₁ : e₁ = toCausalEvent X P ⟨i, x⟩ := by rw [← hp₁, (toCausalEvent X P).apply_symm_apply]
    have he₂ : e₂ = toCausalEvent X P ⟨j, y⟩ := by rw [← hp₂, (toCausalEvent X P).apply_symm_apply]
    rw [he₁, he₂] at hlt; dsimp only [V]
    rw [hp₁, hp₂, glueProcessMap_mk, glueProcessMap_mk]
    exact quasiFiniteUtility_lt_of_causalPrecedence hu hw_range hw_rep l
      (toCausalEvent_lt_iff.mp hlt)
  refine isRichterPelegMultiUtility_iff.mpr ⟨IsMultiUtility.of_forall_iff fun e₁ e₂ ↦ ⟨?_, ?_⟩, ?_⟩
  · rintro hle _ ⟨l, rfl⟩; exact (hsm l).monotone hle
  · intro hforall
    rcases hp₁ : (toCausalEvent X P).symm e₁ with ⟨i, x⟩
    rcases hp₂ : (toCausalEvent X P).symm e₂ with ⟨j, y⟩
    have hle : ∀ l : κ, quasiFiniteUtility P u w l i x ≤ quasiFiniteUtility P u w l j y := by
      intro l; have hl := hforall (V l) ⟨l, rfl⟩; dsimp only [V] at hl
      rwa [hp₁, hp₂, glueProcessMap_mk, glueProcessMap_mk] at hl
    rw [causalEvent_le_iff, hp₁, hp₂]
    exact causalWeakOrder_of_forall_quasiFiniteUtility_le hu hw_range hw_rep hle
  · rintro _ ⟨l, rfl⟩; exact isRichterPelegUtility_le_iff_strictMono.mpr (hsm l)

/-- **Causal Process Representation Synthesis**: under the hypotheses of
`isRichterPelegMultiUtility_quasiFiniteUtility`, `quasiFiniteUtility P u w` forms an
`IsCausalProcessRep` of the distributed system $(X, P)$. -/
theorem isCausalProcessRep_quasiFiniteUtility {κ ι : Type*} [Nonempty κ]
    {X : ι → Type*} [∀ i, LinearOrder (X i)] {P : ∀ i j : ι, X i → X j → Prop}
    [Std.Irrefl (causalPrecedence X P)]
    {u : κ → CausalEvent (ProcessTraceQuotient P) (quotientProcessComm P) → ℝ}
    (hu : IsBijectiveRichterPelegMultiUtility (Set.range u))
    {w : ∀ i : ι, X i → ℝ} (hw_range : ∀ i x, w i x ∈ Set.Ioo (0 : ℝ) 1)
    (hw_rep : ∀ i, RepresentsTotalPreorder (· ≤ ·) (w i)) :
    IsCausalProcessRep X P (quasiFiniteUtility P u w) := by
  rw [isCausalProcessRep_iff]
  refine ⟨inferInstance, fun l ↦ isWeakProcessRep_iff.mpr ⟨fun i ↦ ?_, fun i j hij x y hcl ↦ ?_⟩,
    fun i j hij x y ↦ ⟨fun hprec l ↦ ?_, fun hle ↦ ?_⟩⟩
  · rw [representsTotalPreorder_le_iff_strictMono]
    exact fun _ _ hlt ↦ quasiFiniteUtility_lt_of_causalPrecedence hu hw_range hw_rep l
      (causalPrecedence_of_lt hlt)
  · exact quasiFiniteUtility_lt_of_causalPrecedence hu hw_range hw_rep l
      (commClosure_imp_causalPrecedence hij hcl)
  · exact (quasiFiniteUtility_lt_of_causalPrecedence hu hw_range hw_rep l hprec).le
  · rcases causalWeakOrder_iff.mp
        (causalWeakOrder_of_forall_quasiFiniteUtility_le hu hw_range hw_rep hle) with heq | hp
    · exact False.elim (hij (congrArg Sigma.fst heq))
    · exact hp

/-- Transporting `isRichterPelegMultiUtility_quasiFiniteUtility` along an order isomorphism
$e : Y \simeq_o \mathrm{CausalEvent}\,X\,P$ onto an arbitrary quasi-finite partial order $Y$. -/
theorem isRichterPelegMultiUtility_orderIso_quasiFiniteUtility {Y : Type*} [PartialOrder Y]
    {κ ι : Type*} [Nonempty κ] {X : ι → Type*} [∀ i, LinearOrder (X i)]
    {P : ∀ i j : ι, X i → X j → Prop} [Std.Irrefl (causalPrecedence X P)]
    (e : Y ≃o CausalEvent X P)
    {u : κ → CausalEvent (ProcessTraceQuotient P) (quotientProcessComm P) → ℝ}
    (hu : IsBijectiveRichterPelegMultiUtility (Set.range u))
    {w : ∀ i : ι, X i → ℝ} (hw_range : ∀ i x, w i x ∈ Set.Ioo (0 : ℝ) 1)
    (hw_rep : ∀ i, RepresentsTotalPreorder (· ≤ ·) (w i)) :
    IsRichterPelegMultiUtility (· ≤ · : Y → Y → Prop)
      (Set.range fun l : κ ↦ fun y : Y ↦
        glueProcessMap (quasiFiniteUtility P u w l) ((toCausalEvent X P).symm (e y))) := by
  have hbase := isRichterPelegMultiUtility_quasiFiniteUtility hu hw_range hw_rep
  refine isRichterPelegMultiUtility_iff.mpr
    ⟨IsMultiUtility.of_forall_iff fun y₁ y₂ ↦ ?_, ?_⟩
  · refine e.le_iff_le.symm.trans
      (hbase.isMultiUtility.rel_iff_forall_le.trans ⟨?_, ?_⟩)
    · rintro h _ ⟨l, rfl⟩; exact h _ ⟨l, rfl⟩
    · rintro h _ ⟨l, rfl⟩; exact h _ ⟨l, rfl⟩
  · rintro _ ⟨l, rfl⟩
    rw [isRichterPelegUtility_le_iff_strictMono]
    exact (isRichterPelegUtility_le_iff_strictMono.mp
      (hbase.isRichterPelegUtility ⟨l, rfl⟩)).comp e.strictMono

/-- Finite Richter--Peleg multi-utility existence for any acyclic finite distributed system whose
local chains admit real utility representations (without requiring $(0, 1)$-bounded codomains in
advance). -/
theorem exists_finite_isRichterPelegMultiUtility_of_isProcessComm {ι : Type*} [Finite ι]
    {X : ι → Type*} [∀ i, LinearOrder (X i)] {P : ∀ i j : ι, X i → X j → Prop}
    (hP : IsProcessComm P) [Std.Irrefl (causalPrecedence X P)]
    {w : ∀ i : ι, X i → ℝ} (hw_rep : ∀ i, RepresentsTotalPreorder (· ≤ ·) (w i)) :
    ∃ (k : ℕ) (_ : 0 < k) (V : Fin k → CausalEvent X P → ℝ),
      IsRichterPelegMultiUtility (· ≤ · : CausalEvent X P → CausalEvent X P → Prop)
        (Set.range V) := by
  have _ : Finite (CausalEvent (ProcessTraceQuotient P) (quotientProcessComm P)) :=
    finite_causalEvent_processTraceQuotient hP
  obtain ⟨k, hk, u, hu⟩ := exists_finite_bijectiveRichterPelegMultiUtility
    (CausalEvent (ProcessTraceQuotient P) (quotientProcessComm P))
  let _ : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  let w' : ∀ i : ι, X i → ℝ := fun i ↦ unitOpenScale ∘ w i
  exact ⟨k, hk, fun l e ↦ glueProcessMap (quasiFiniteUtility P u w' l) ((toCausalEvent X P).symm e),
    isRichterPelegMultiUtility_quasiFiniteUtility hu (fun i x ↦ unitOpenScale_mem_Ioo (w i x))
      (fun i ↦ (hw_rep i).unitOpenScale_comp)⟩

end QuasiFiniteMultiUtility

end Papers.arxiv_2306_16888
