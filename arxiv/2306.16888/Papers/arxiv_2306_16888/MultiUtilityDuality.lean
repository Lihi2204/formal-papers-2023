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
# Multi-Utility Duality and Weak Process Representations (`arXiv:2306.16888v1`)

This module establishes the Lamport-clock properties of weak process representations and the
duality between distributed-system causal/vector representations and Richter--Peleg/isotonic
multi-utilities in Section 4 of Asier Estevan Muguerza, *A new approach on
distributed systems: orderings and representability* (`arXiv:2306.16888v1`), proved under standard
Lean axioms:

1. **Weak process representations and Lamport clocks**: gluing a weak process representation
   yields a Lamport clock on $\Sigma i,\, X_i$ (`IsWeakProcessRep.isLamportClock_glueProcessMap`),
   forcing acyclicity of causal precedence (`IsWeakProcessRep.irrefl_causalPrecedence`), and every
   `IsCausalProcessRep` satisfies `IsStrictCausalProcessRep`.
2. **Duality with Richter--Peleg and isotonic multi-utilities**: equivalence between
   `IsCausalProcessRep` (at family, existential, and finite-existential levels) and
   `Order.IsRichterPelegMultiUtility` on `CausalEvent X P`, strict-inequality characterization of
   `IsStrictCausalProcessRep`, and equivalence between `Order.IsMultiUtility` with local chain
   representations and inter-process point-separating `IsVectorProcessRep`, accompanied by
   explicit finite counterexamples for the literal one-hop and non-separating formulations.

## Main declarations

All declarations below reside in `namespace Papers.arxiv_2306_16888`:
- `IsWeakProcessRep.isLamportClock_glueProcessMap`,
  `IsWeakProcessRep.irrefl_causalPrecedence`, `IsWeakProcessRepLe.le_of_causalWeakOrder`,
  `IsCausalProcessRep.isStrictCausalProcessRep`, `glueCausalEvent`.
- `threeHopUnitComm`, `exists_finite_isRichterPelegMultiUtility_threeHopUnitComm`,
  `not_exists_isLiteralOneHopProcessRep_threeHopUnitComm`,
  `exists_isStrictCausalProcessRep_not_isMultiUtility`,
  `isCausalProcessRep_iff_isRichterPelegMultiUtility`,
  `exists_isCausalProcessRep_iff_exists_isRichterPelegMultiUtility`,
  `exists_finite_isCausalProcessRep_iff_exists_finite_isRichterPelegMultiUtility`,
  `isStrictCausalProcessRep_iff_forall_lt`,
  `isMultiUtility_glueCausalEvent_iff_isVectorProcessRep`.

## Source correspondence

Makes explicit the representation properties, multi-utility dualities, and sharpness examples of
Section 4 of `arxiv.tex` (`arXiv:2306.16888v1`):
- Definition 16 & Remark (`\label{weakly}`, lines 1194--1209):
  `IsWeakProcessRep.isLamportClock_glueProcessMap`, `IsWeakProcessRep.irrefl_causalPrecedence`,
  `IsWeakProcessRepLe.le_of_causalWeakOrder`, `IsCausalProcessRep.isStrictCausalProcessRep`.
- Definition 17, Proposition 18, & Definition 19
  (`\label{vrepresentable}`, lines 1214--1262): `glueCausalEvent`, `threeHopUnitComm`,
  `exists_finite_isRichterPelegMultiUtility_threeHopUnitComm`,
  `not_exists_isLiteralOneHopProcessRep_threeHopUnitComm`,
  `exists_isStrictCausalProcessRep_not_isMultiUtility`,
  `isCausalProcessRep_iff_isRichterPelegMultiUtility`,
  `exists_isCausalProcessRep_iff_exists_isRichterPelegMultiUtility`,
  `exists_finite_isCausalProcessRep_iff_exists_finite_isRichterPelegMultiUtility`,
  `isStrictCausalProcessRep_iff_forall_lt`,
  `isMultiUtility_glueCausalEvent_iff_isVectorProcessRep`.

## Formalization Notes

A statement discrepancy in `arXiv:2306.16888v1` Section 4 is recorded with concrete finite
counterexamples satisfying all standing assumptions and sharp repaired theorems:
- **Proposition 18 (`\label{Pduality}`, lines 1217--1239) and Definition 19
  (`\label{vrepresentable}`, lines 1250--1255)**:
  - Definition 17 tests single-hop closures
    $x_i \mathrel{\overline{P}_{ij}} x_j$ rather than transitive causal precedence
    $\langle i, x_i \rangle \rightarrow \langle j, x_j \rangle$, and uses strict inequality $<$
    across distinct processes rather than weak inequality $\le$ over a nonempty index set. On
    three singleton chains with line communication $0 \to 1 \to 2$ (`threeHopUnitComm`), a
    one-function Richter--Peleg multi-utility exists while no family satisfies the literal one-hop
    condition (`not_exists_isLiteralOneHopProcessRep_threeHopUnitComm`). On two singleton chains
    with empty communication, the constant zero family satisfies both the literal one-hop and
    strict inter-process conditions, as well as `IsVectorProcessRep`, while its glued image fails
    to be a multi-utility (`exists_isStrictCausalProcessRep_not_isMultiUtility`).
  - Replacing single-hop $\overline{P}_{ij}$ by transitive `causalPrecedence` and requiring a
    nonempty family with weak inter-process characterization (`IsCausalProcessRep`) restores the
    exact equivalence with `Order.IsRichterPelegMultiUtility`
    (`isCausalProcessRep_iff_isRichterPelegMultiUtility`), and adding inter-process point
    separation to `IsVectorProcessRep` restores the exact equivalence with `Order.IsMultiUtility`
    (`isMultiUtility_glueCausalEvent_iff_isVectorProcessRep`).
-/

public section

namespace Papers.arxiv_2306_16888

open Order

section WeakRepresentationsAndLamportClocks

/-- Gluing any weak process representation $u$ into a single map on $\Sigma i,\, X_i$ yields a
Lamport clock for $(X, P)$. -/
theorem IsWeakProcessRep.isLamportClock_glueProcessMap {ι : Type*} {X : ι → Type*}
    [∀ i, Preorder (X i)] {P : ∀ i j : ι, X i → X j → Prop} {u : ∀ i : ι, X i → ℝ}
    (hu : IsWeakProcessRep X P u) : IsLamportClock X P (glueProcessMap u) := by
  obtain ⟨hloc, hcomm⟩ := isWeakProcessRep_iff.mp hu
  refine isLamportClock_iff.mpr fun p q hpq ↦
    (causalPrecedence_le_iff (R := fun a b ↦ glueProcessMap u a < glueProcessMap u b)).mpr
      ⟨fun i x y hlt ↦ ?_, fun i j hij x y hP ↦ ?_⟩ p q hpq
  · rw [glueProcessMap_mk, glueProcessMap_mk]
    exact (hloc i).strict_iff.mp (lt_iff_le_not_ge.mp hlt)
  · rw [glueProcessMap_mk, glueProcessMap_mk]
    exact hcomm hij (commClosure_of_rel hP)

/-- Existence of a weak process representation forces causal precedence to be irreflexive
(cycle-free). -/
theorem IsWeakProcessRep.irrefl_causalPrecedence {ι : Type*} {X : ι → Type*}
    [∀ i, Preorder (X i)] {P : ∀ i j : ι, X i → X j → Prop} {u : ∀ i : ι, X i → ℝ}
    (hu : IsWeakProcessRep X P u) : Std.Irrefl (causalPrecedence X P) where
  irrefl p hp := lt_irrefl (glueProcessMap u p) (isLamportClock_iff.mp
    hu.isLamportClock_glueProcessMap hp)

/-- Gluing a $\le$-weak process representation yields a monotone map with respect to
`causalWeakOrder`. -/
theorem IsWeakProcessRepLe.le_of_causalWeakOrder {ι : Type*} {X : ι → Type*}
    [∀ i, Preorder (X i)] {P : ∀ i j : ι, X i → X j → Prop} {u : ∀ i : ι, X i → ℝ}
    (hu : IsWeakProcessRepLe X P u) {p q : Σ i, X i} (hpq : causalWeakOrder X P p q) :
    glueProcessMap u p ≤ glueProcessMap u q := by
  rcases causalWeakOrder_iff.mp hpq with rfl | hstrict
  · exact le_rfl
  · obtain ⟨hloc, hcomm⟩ := isWeakProcessRepLe_iff.mp hu
    refine (causalPrecedence_le_iff
      (R := fun a b ↦ glueProcessMap u a ≤ glueProcessMap u b)).mpr
      ⟨fun i x y hlt ↦ ?_, fun i j hij x y hP ↦ ?_⟩ p q hstrict
    · rw [glueProcessMap_mk, glueProcessMap_mk]
      exact (representsTotalPreorder_iff.mp (hloc i) x y).mp hlt.le
    · rw [glueProcessMap_mk, glueProcessMap_mk]
      exact hcomm hij (commClosure_of_rel hP)

/-- Every `IsCausalProcessRep` family also satisfies the strict inter-process condition
`IsStrictCausalProcessRep`. -/
theorem IsCausalProcessRep.isStrictCausalProcessRep {κ ι : Type*} {X : ι → Type*}
    [∀ i, Preorder (X i)] {P : ∀ i j : ι, X i → X j → Prop} {u : κ → ∀ i : ι, X i → ℝ}
    (hu : IsCausalProcessRep X P u) : IsStrictCausalProcessRep X P u := by
  obtain ⟨_, hw, hiff⟩ := isCausalProcessRep_iff.mp hu
  refine isStrictCausalProcessRep_iff.mpr ⟨hw, fun i j hij x y ↦ ⟨fun hpq k ↦ ?_, fun hlt ↦ ?_⟩⟩
  · have hclk := isLamportClock_iff.mp (hw k).isLamportClock_glueProcessMap hpq
    rwa [glueProcessMap_mk, glueProcessMap_mk] at hclk
  · exact (hiff hij x y).mpr fun k ↦ (hlt k).le

/-- Glues a process-indexed family of functions $u_i : X_i \to \mathbb{R}$ onto the bundled causal
carrier `CausalEvent X P`. -/
def glueCausalEvent {ι : Type*} {X : ι → Type*} {P : ∀ i j : ι, X i → X j → Prop}
    (u : ∀ i : ι, X i → ℝ) (p : CausalEvent X P) : ℝ :=
  glueProcessMap u ((toCausalEvent X P).symm p)

/-- Definitional equality expanding `glueCausalEvent`. -/
theorem glueCausalEvent_def {ι : Type*} {X : ι → Type*} {P : ∀ i j : ι, X i → X j → Prop}
    (u : ∀ i : ι, X i → ℝ) (p : CausalEvent X P) :
    glueCausalEvent (X := X) (P := P) u p = glueProcessMap u ((toCausalEvent X P).symm p) := by
  rfl

/-- Evaluation of `glueCausalEvent` on `toCausalEvent X P ⟨i, x⟩`. -/
@[simp, grind =] theorem glueCausalEvent_toCausalEvent {ι : Type*} {X : ι → Type*}
    {P : ∀ i j : ι, X i → X j → Prop} (u : ∀ i : ι, X i → ℝ) (i : ι) (x : X i) :
    glueCausalEvent (X := X) (P := P) u (toCausalEvent X P ⟨i, x⟩) = u i x := by
  rw [glueCausalEvent_def, Equiv.symm_apply_apply, glueProcessMap_mk]

end WeakRepresentationsAndLamportClocks

section MultiUtilityDualityAndCounterexamples

/-- Three-process line communication on singleton chains `Unit` with messages $0 \to 1$ and
$1 \to 2$, separating transitive causal precedence from literal one-hop closure. -/
def threeHopUnitComm (i j : Fin 3) (_ _ : Unit) : Prop :=
  (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2)

/-- Definitional equality expanding `threeHopUnitComm`. -/
theorem threeHopUnitComm_def (i j : Fin 3) (x y : Unit) :
    threeHopUnitComm i j x y = ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2)) := by rfl

/-- Evaluation of `threeHopUnitComm`. -/
@[simp, grind =] theorem threeHopUnitComm_iff {i j : Fin 3} {x y : Unit} :
    threeHopUnitComm i j x y ↔ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) := Iff.rfl

/-- `threeHopUnitComm` is an inter-process communication family. -/
theorem isProcessComm_threeHopUnitComm :
    IsProcessComm (X := fun _ : Fin 3 ↦ Unit) threeHopUnitComm :=
  isProcessComm_iff.mpr ⟨fun i _ _ h ↦ by simp only [threeHopUnitComm_iff] at h; omega,
    fun _ _ _ ↦ IsCommunication.of_finite (fun _ _ _ _ _ ↦ rfl) (fun _ _ _ _ _ ↦ rfl)⟩

/-- `threeHopUnitComm` is a line communication on three processes. -/
theorem isLineComm_threeHopUnitComm :
    IsLineComm (X := fun _ : Fin 3 ↦ Unit) threeHopUnitComm := by
  rw [isLineComm_iff_forall_imp_succ]
  intro i j _ _ h
  rcases threeHopUnitComm_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl

/-- `threeHopUnitComm` satisfies causal ordering of messages. -/
theorem isCausalMessageFamily_threeHopUnitComm :
    IsCausalMessageFamily (X := fun _ : Fin 3 ↦ Unit) threeHopUnitComm :=
  isCausalMessageFamily_iff.mpr fun _ _ _ ↦
    isCausalMessageOrder_iff.mpr fun a _ _ _ _ _ hlt ↦ False.elim (lt_irrefl a hlt)

/-- Acyclicity (`Std.Irrefl`) instance for `threeHopUnitComm`. -/
instance instStdIrreflThreeHopUnitComm :
    Std.Irrefl (causalPrecedence (fun _ : Fin 3 ↦ Unit) threeHopUnitComm) :=
  isLineComm_threeHopUnitComm.irrefl_causalPrecedence

private lemma finThree_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  match i with
  | ⟨0, _⟩ => exact Or.inl rfl
  | ⟨1, _⟩ => exact Or.inr (Or.inl rfl)
  | ⟨2, _⟩ => exact Or.inr (Or.inr rfl)

/-- The causal partial order of `threeHopUnitComm` admits a singleton (hence finite)
Richter--Peleg multi-utility representation given by the process index
$i \mapsto (i : \mathbb{R})$. -/
theorem exists_finite_isRichterPelegMultiUtility_threeHopUnitComm :
    ∃ U : Set (CausalEvent (fun _ : Fin 3 ↦ Unit) threeHopUnitComm → ℝ),
      U.Finite ∧ IsRichterPelegMultiUtility (· ≤ ·) U := by
  let w : CausalEvent (fun _ : Fin 3 ↦ Unit) threeHopUnitComm → ℝ :=
    glueCausalEvent fun i _ ↦ (i : ℕ)
  have hw_iff : ∀ p q : CausalEvent (fun _ : Fin 3 ↦ Unit) threeHopUnitComm,
      p ≤ q ↔ w p ≤ w q := by
    intro p q
    obtain ⟨⟨i, ⟨⟩⟩, rfl⟩ := (toCausalEvent (fun _ : Fin 3 ↦ Unit) threeHopUnitComm).surjective p
    obtain ⟨⟨j, ⟨⟩⟩, rfl⟩ := (toCausalEvent (fun _ : Fin 3 ↦ Unit) threeHopUnitComm).surjective q
    rw [toCausalEvent_le_iff, causalWeakOrder_iff]
    simp only [w, glueCausalEvent_toCausalEvent, Nat.cast_le]
    rcases finThree_cases i with rfl | rfl | rfl <;>
      rcases finThree_cases j with rfl | rfl | rfl
    · simp
    · refine ⟨fun _ ↦ by decide, fun _ ↦ Or.inr
        (causalPrecedence_of_comm (by decide) (Or.inl ⟨rfl, rfl⟩))⟩
    · refine ⟨fun _ ↦ by decide, fun _ ↦ Or.inr (causalPrecedence_trans (q := ⟨1, ()⟩)
        (causalPrecedence_of_comm (by decide) (Or.inl ⟨rfl, rfl⟩))
        (causalPrecedence_of_comm (by decide) (Or.inr ⟨rfl, rfl⟩)))⟩
    · refine ⟨fun h ↦ False.elim ?_, fun h ↦ absurd h (by decide)⟩
      rcases h with h | h
      · cases h
      · have hidx : (1 : Fin 3) ≤ 0 := isLineComm_threeHopUnitComm.le_index_of_causalPrecedence h
        exact absurd hidx (by decide)
    · simp
    · refine ⟨fun _ ↦ by decide, fun _ ↦ Or.inr
        (causalPrecedence_of_comm (by decide) (Or.inr ⟨rfl, rfl⟩))⟩
    · refine ⟨fun h ↦ False.elim ?_, fun h ↦ absurd h (by decide)⟩
      rcases h with h | h
      · cases h
      · have hidx : (2 : Fin 3) ≤ 0 := isLineComm_threeHopUnitComm.le_index_of_causalPrecedence h
        exact absurd hidx (by decide)
    · refine ⟨fun h ↦ False.elim ?_, fun h ↦ absurd h (by decide)⟩
      rcases h with h | h
      · cases h
      · have hidx : (2 : Fin 3) ≤ 1 := isLineComm_threeHopUnitComm.le_index_of_causalPrecedence h
        exact absurd hidx (by decide)
    · simp
  have hrep : RepresentsTotalPreorder (· ≤ ·) w := representsTotalPreorder_iff.mpr hw_iff
  refine ⟨{w}, Set.finite_singleton w, isRichterPelegMultiUtility_iff.mpr
    ⟨IsMultiUtility.of_forall_iff fun p q ↦ ?_, fun u hu ↦ ?_⟩⟩
  · rw [Set.forall_mem_singleton]; exact hw_iff p q
  · rw [Set.mem_singleton_iff.mp hu]; exact hrep.isRichterPelegUtility

/-- Counterexample to the literal one-hop multi-representation condition: despite admitting a
singleton Richter--Peleg multi-utility, `threeHopUnitComm` admits no family satisfying
`IsLiteralOneHopProcessRep` over any index type $\kappa$. -/
theorem not_exists_isLiteralOneHopProcessRep_threeHopUnitComm.{u} :
    ¬ ∃ (κ : Type u) (u : κ → ∀ _ : Fin 3, Unit → ℝ),
      IsLiteralOneHopProcessRep (fun _ : Fin 3 ↦ Unit) threeHopUnitComm u := by
  rintro ⟨κ, u, hlit⟩
  obtain ⟨hw, hiff⟩ := isLiteralOneHopProcessRep_iff.mp hlit
  by_cases hne : Nonempty κ
  · have hlt02 : ∀ k : κ, u k 0 () < u k 2 () := by
      intro k
      obtain ⟨_, hcomm⟩ := isWeakProcessRep_iff.mp (hw k)
      have h01 : u k 0 () < u k 1 () :=
        hcomm (by decide) (commClosure_of_rel (Or.inl ⟨rfl, rfl⟩))
      have h12 : u k 1 () < u k 2 () :=
        hcomm (by decide) (commClosure_of_rel (Or.inr ⟨rfl, rfl⟩))
      exact h01.trans h12
    obtain ⟨_, _, _, hP, _⟩ :=
      commClosure_iff.mp ((hiff (by decide : (0 : Fin 3) ≠ 2) () ()).mpr hlt02)
    rcases threeHopUnitComm_iff.mp hP with ⟨_, h⟩ | ⟨h, _⟩ <;> exact absurd h (by decide)
  · have hlt20 : ∀ k : κ, u k 2 () < u k 0 () := fun k ↦ False.elim (hne ⟨k⟩)
    obtain ⟨_, _, _, hP, _⟩ :=
      commClosure_iff.mp ((hiff (by decide : (2 : Fin 3) ≠ 0) () ()).mpr hlt20)
    rcases threeHopUnitComm_iff.mp hP with ⟨h, _⟩ | ⟨h, _⟩ <;> exact absurd h (by decide)

/-- Counterexample showing that strict inter-process $<$-characterizations and non-separating
vector representations do not automatically glue to a multi-utility: on two singleton chains with
empty communication, the constant zero family satisfies `IsStrictCausalProcessRep`,
`IsLiteralOneHopProcessRep`, and `IsVectorProcessRep`, while its glued image fails
`Order.IsMultiUtility`. -/
theorem exists_isStrictCausalProcessRep_not_isMultiUtility :
    let X : Fin 2 → Type := fun _ ↦ Unit
    let P : ∀ i j : Fin 2, X i → X j → Prop := fun _ _ _ _ ↦ False
    let u : Fin 1 → ∀ i : Fin 2, X i → ℝ := fun _ _ _ ↦ 0
    Std.Irrefl (causalPrecedence X P) ∧
      IsProcessComm P ∧ IsLineComm P ∧ IsCausalMessageFamily P ∧
      IsStrictCausalProcessRep X P u ∧ IsLiteralOneHopProcessRep X P u ∧
      IsVectorProcessRep X P u ∧
      ¬ IsMultiUtility (· ≤ · : CausalEvent X P → CausalEvent X P → Prop)
        (Set.range fun k : Fin 1 ↦ glueCausalEvent (X := X) (P := P) (u k)) := by
  dsimp only
  let X : Fin 2 → Type := fun _ ↦ Unit
  let P : ∀ i j : Fin 2, X i → X j → Prop := fun _ _ _ _ ↦ False
  let u : Fin 1 → ∀ i : Fin 2, X i → ℝ := fun _ _ _ ↦ 0
  have hL : IsLineComm P := isLineComm_iff.mpr ⟨fun _ _ _ h ↦ h, fun _ _ _ _ _ _ h ↦ h⟩
  have hno_prec : ∀ p q : Σ i, X i, ¬ causalPrecedence X P p q := fun p q hpq ↦
    (causalPrecedence_le_iff (R := fun _ _ ↦ False)).mpr
      ⟨fun _ x _ hlt ↦ lt_irrefl x hlt, fun _ _ _ _ _ hP ↦ hP⟩ p q hpq
  have hrep_loc : ∀ (k : Fin 1) (i : Fin 2), RepresentsTotalPreorder (· ≤ ·) (u k i) :=
    fun _ _ ↦ representsTotalPreorder_iff.mpr fun _ _ ↦ ⟨fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩
  have hw : ∀ k : Fin 1, IsWeakProcessRep X P (u k) := fun k ↦
    isWeakProcessRep_iff.mpr ⟨hrep_loc k, fun _ _ _ _ _ hcl ↦ False.elim (commClosure_empty hcl)⟩
  have hw_le : ∀ k : Fin 1, IsWeakProcessRepLe X P (u k) := fun k ↦
    isWeakProcessRepLe_iff.mpr
      ⟨hrep_loc k, fun _ _ _ _ _ hcl ↦ False.elim (commClosure_empty hcl)⟩
  refine ⟨hL.irrefl_causalPrecedence,
    isProcessComm_iff.mpr ⟨fun _ _ _ h ↦ h, fun _ _ _ ↦ isCommunication_empty⟩,
    hL, isCausalMessageFamily_iff.mpr fun _ _ _ ↦ isCausalMessageOrder_empty,
    isStrictCausalProcessRep_iff.mpr ⟨hw, fun _ _ _ _ _ ↦
      ⟨fun h ↦ False.elim (hno_prec _ _ h), fun h ↦ False.elim (lt_irrefl (0 : ℝ) (h 0))⟩⟩,
    isLiteralOneHopProcessRep_iff.mpr ⟨hw, fun _ _ _ _ _ ↦
      ⟨fun h ↦ False.elim (commClosure_empty h), fun h ↦ False.elim (lt_irrefl (0 : ℝ) (h 0))⟩⟩,
    isVectorProcessRep_iff.mpr ⟨⟨0⟩, hw_le, fun _ _ _ _ _ ↦
      ⟨fun h ↦ False.elim (hno_prec _ _ h), fun ⟨_, _, hl⟩ ↦ False.elim (lt_irrefl (0 : ℝ) hl)⟩⟩,
    fun hMU ↦ ?_⟩
  have hle : toCausalEvent X P ⟨0, ()⟩ ≤ toCausalEvent X P ⟨1, ()⟩ := by
    refine ((isMultiUtility_iff.mp hMU).2 _ _).mpr ?_
    rintro _ ⟨k, rfl⟩
    dsimp only [u]; rw [glueCausalEvent_toCausalEvent, glueCausalEvent_toCausalEvent]
  rcases causalWeakOrder_iff.mp (toCausalEvent_le_iff.mp hle) with heq | hprec
  · exact absurd (congrArg Sigma.fst heq) (by decide)
  · exact hno_prec _ _ hprec

/-- **Duality between causal process representations and Richter--Peleg multi-utilities**: for a
nonempty index type $\kappa$ and linearly ordered processes $X_i$ with cycle-free causal
precedence, a family $u : \kappa \to \forall i,\, X_i \to \mathbb{R}$ satisfies
`IsCausalProcessRep X P u` if and only if its glued range on `CausalEvent X P` is a Richter--Peleg
multi-utility representation of the causal partial order. -/
theorem isCausalProcessRep_iff_isRichterPelegMultiUtility {κ ι : Type*} [Nonempty κ]
    (X : ι → Type*) [∀ i, LinearOrder (X i)] (P : ∀ i j : ι, X i → X j → Prop)
    [Std.Irrefl (causalPrecedence X P)] (u : κ → ∀ i : ι, X i → ℝ) :
    IsCausalProcessRep X P u ↔
      IsRichterPelegMultiUtility (· ≤ · : CausalEvent X P → CausalEvent X P → Prop)
        (Set.range fun k : κ ↦ glueCausalEvent (X := X) (P := P) (u k)) := by
  let U : Set (CausalEvent X P → ℝ) :=
    Set.range fun k : κ ↦ glueCausalEvent (X := X) (P := P) (u k)
  refine ⟨fun h ↦ ?_, fun hU ↦ ?_⟩
  · obtain ⟨⟨k₀⟩, hw, hiff⟩ := isCausalProcessRep_iff.mp h
    have hsm : ∀ k : κ, StrictMono (glueCausalEvent (X := X) (P := P) (u k)) := by
      intro k p' q' hlt
      obtain ⟨⟨i, x⟩, rfl⟩ := (toCausalEvent X P).surjective p'
      obtain ⟨⟨j, y⟩, rfl⟩ := (toCausalEvent X P).surjective q'
      rw [glueCausalEvent_toCausalEvent, glueCausalEvent_toCausalEvent]
      have hclk := isLamportClock_iff.mp (hw k).isLamportClock_glueProcessMap
        (toCausalEvent_lt_iff.mp hlt)
      rwa [glueProcessMap_mk, glueProcessMap_mk] at hclk
    have hRP : ∀ w ∈ U, IsRichterPelegUtility (· ≤ ·) w := by
      rintro _ ⟨k, rfl⟩
      exact isRichterPelegUtility_le_iff_strictMono.mpr (hsm k)
    refine isRichterPelegMultiUtility_iff.mpr ⟨IsMultiUtility.of_forall_iff fun p' q' ↦
      ⟨fun hpq w hwU ↦ (hRP w hwU).le_of_rel hpq, fun hle ↦ ?_⟩, hRP⟩
    obtain ⟨⟨i, x⟩, rfl⟩ := (toCausalEvent X P).surjective p'
    obtain ⟨⟨j, y⟩, rfl⟩ := (toCausalEvent X P).surjective q'
    have hle_k : ∀ k : κ, u k i x ≤ u k j y := fun k ↦ by
      simpa only [glueCausalEvent_toCausalEvent] using
        hle (glueCausalEvent (X := X) (P := P) (u k)) ⟨k, rfl⟩
    rw [toCausalEvent_le_iff]
    by_cases hij : i = j
    · subst hij
      have hloc := (isWeakProcessRep_iff.mp (hw k₀)).1 i
      exact causalWeakOrder_same_iff_le.mpr
        ((representsTotalPreorder_iff.mp hloc x y).mpr (hle_k k₀))
    · exact causalWeakOrder_iff.mpr (Or.inr ((hiff hij x y).mpr hle_k))
  · obtain ⟨hMU, hRP⟩ := isRichterPelegMultiUtility_iff.mp hU
    have hMU_iff := (isMultiUtility_iff.mp hMU).2
    have hsm : ∀ k : κ, StrictMono (glueCausalEvent (X := X) (P := P) (u k)) := fun k ↦
      isRichterPelegUtility_le_iff_strictMono.mp (hRP _ ⟨k, rfl⟩)
    refine isCausalProcessRep_iff.mpr ⟨inferInstance, fun k ↦ isWeakProcessRep_iff.mpr ⟨?_, ?_⟩,
      fun i j hij x y ↦ ?_⟩
    · intro i
      rw [representsTotalPreorder_le_iff_strictMono]
      intro x y hxy
      simpa only [glueCausalEvent_toCausalEvent] using
        hsm k (toCausalEvent_lt_iff.mpr (causalPrecedence_of_lt hxy))
    · intro i j hij x y hcl
      simpa only [glueCausalEvent_toCausalEvent] using
        hsm k (toCausalEvent_lt_iff.mpr (commClosure_imp_causalPrecedence hij hcl))
    · have hle_iff : toCausalEvent X P ⟨i, x⟩ ≤ toCausalEvent X P ⟨j, y⟩ ↔
          ∀ k : κ, u k i x ≤ u k j y := by
        rw [hMU_iff]
        refine ⟨fun h k ↦ by simpa only [glueCausalEvent_toCausalEvent] using h _ ⟨k, rfl⟩,
          fun h w hwU ↦ ?_⟩
        obtain ⟨k, rfl⟩ := hwU
        simpa only [glueCausalEvent_toCausalEvent] using h k
      refine ⟨fun hpq ↦
          hle_iff.mp (toCausalEvent_le_iff.mpr (causalWeakOrder_iff.mpr (Or.inr hpq))),
        fun hk ↦ ?_⟩
      rcases causalWeakOrder_iff.mp (toCausalEvent_le_iff.mp (hle_iff.mpr hk)) with heq | hpq
      · exact False.elim (hij (congrArg Sigma.fst heq))
      · exact hpq

private lemma isCausalProcessRep_zero_of_subsingleton {ι : Type*} (X : ι → Type*)
    [∀ i, LinearOrder (X i)] (P : ∀ i j : ι, X i → X j → Prop)
    [Std.Irrefl (causalPrecedence X P)] (hsub : ∀ p q : CausalEvent X P, p ≤ q) :
    IsCausalProcessRep X P (fun (_ : Fin 1) (_ : ι) (_ : _) ↦ (0 : ℝ)) := by
  have heq_all : ∀ p q : Σ i, X i, p = q := fun p q ↦
    (toCausalEvent X P).injective (le_antisymm (hsub _ _) (hsub _ _))
  refine isCausalProcessRep_iff.mpr ⟨⟨0⟩, fun _ ↦ isWeakProcessRep_iff.mpr
    ⟨fun i ↦ representsTotalPreorder_iff.mpr fun x y ↦ ?_,
      fun i j hij x y _ ↦ False.elim (hij (congrArg Sigma.fst (heq_all ⟨i, x⟩ ⟨j, y⟩)))⟩,
    fun i j hij x y ↦ False.elim (hij (congrArg Sigma.fst (heq_all ⟨i, x⟩ ⟨j, y⟩)))⟩
  have hxy : x = y := eq_of_heq (Sigma.mk.inj_iff.mp (heq_all ⟨i, x⟩ ⟨i, y⟩)).2
  subst hxy; simp

/-- **Existential Richter--Peleg multi-utility duality**: $(X, P)$ admits a causal process
representation if and only if `CausalEvent X P` admits a Richter--Peleg multi-utility
representation. -/
theorem exists_isCausalProcessRep_iff_exists_isRichterPelegMultiUtility.{u, v}
    {ι : Type v} (X : ι → Type u) [∀ i, LinearOrder (X i)] (P : ∀ i j : ι, X i → X j → Prop)
    [Std.Irrefl (causalPrecedence X P)] :
    (∃ (κ : Type (max u v)) (u : κ → ∀ i : ι, X i → ℝ), IsCausalProcessRep X P u) ↔
      ∃ U : Set (CausalEvent X P → ℝ), IsRichterPelegMultiUtility (· ≤ ·) U := by
  refine ⟨fun ⟨κ, u, hu⟩ ↦ ?_, fun ⟨U, hU⟩ ↦ ?_⟩
  · obtain ⟨k₀⟩ := (isCausalProcessRep_iff.mp hu).1
    have : Nonempty κ := ⟨k₀⟩
    exact ⟨_, (isCausalProcessRep_iff_isRichterPelegMultiUtility X P u).mp hu⟩
  · classical
    rcases U.eq_empty_or_nonempty with rfl | hne
    · have hsub : ∀ p q : CausalEvent X P, p ≤ q := fun p q ↦
        ((isMultiUtility_iff.mp (isRichterPelegMultiUtility_iff.mp hU).1).2 p q).mpr
          fun _ hm ↦ False.elim hm
      obtain ⟨_, hw0, hiff0⟩ := isCausalProcessRep_iff.mp
        (isCausalProcessRep_zero_of_subsingleton X P hsub)
      exact ⟨PUnit, fun _ _ _ ↦ 0, isCausalProcessRep_iff.mpr ⟨⟨PUnit.unit⟩, fun _ ↦ hw0 0,
        fun i j hij x y ↦ (hiff0 hij x y).trans ⟨fun h _ ↦ h 0, fun h _ ↦ h PUnit.unit⟩⟩⟩
    · have : Nonempty U := hne.to_subtype
      let u : U → ∀ i : ι, X i → ℝ := fun k i x ↦ k.1 (toCausalEvent X P ⟨i, x⟩)
      have hrange : (Set.range fun k : U ↦ glueCausalEvent (X := X) (P := P) (u k)) = U := by
        ext w
        refine ⟨?_, fun hw ↦ ⟨⟨w, hw⟩, ?_⟩⟩
        · rintro ⟨⟨v, hv⟩, rfl⟩
          have heq : glueCausalEvent (X := X) (P := P) (u ⟨v, hv⟩) = v := by
            ext p
            obtain ⟨⟨i, x⟩, rfl⟩ := (toCausalEvent X P).surjective p
            exact glueCausalEvent_toCausalEvent _ i x
          dsimp only; rw [heq]; exact hv
        · ext p
          obtain ⟨⟨i, x⟩, rfl⟩ := (toCausalEvent X P).surjective p
          exact glueCausalEvent_toCausalEvent _ i x
      refine ⟨U, u, (isCausalProcessRep_iff_isRichterPelegMultiUtility X P u).mpr ?_⟩
      rwa [hrange]

/-- **Finite Richter--Peleg multi-utility duality**: $(X, P)$ admits a finite `Fin k`-indexed
causal process representation if and only if `CausalEvent X P` admits a finite Richter--Peleg
multi-utility representation. -/
theorem exists_finite_isCausalProcessRep_iff_exists_finite_isRichterPelegMultiUtility
    {ι : Type*} (X : ι → Type*) [∀ i, LinearOrder (X i)] (P : ∀ i j : ι, X i → X j → Prop)
    [Std.Irrefl (causalPrecedence X P)] :
    (∃ (k : ℕ) (u : Fin k → ∀ i : ι, X i → ℝ), IsCausalProcessRep X P u) ↔
      ∃ U : Set (CausalEvent X P → ℝ), U.Finite ∧ IsRichterPelegMultiUtility (· ≤ ·) U := by
  refine ⟨fun ⟨k, u, hu⟩ ↦ ?_, fun ⟨U, hU_fin, hU⟩ ↦ ?_⟩
  · obtain ⟨k₀⟩ := (isCausalProcessRep_iff.mp hu).1
    have : Nonempty (Fin k) := ⟨k₀⟩
    exact ⟨_, Set.finite_range _,
      (isCausalProcessRep_iff_isRichterPelegMultiUtility X P u).mp hu⟩
  · classical
    rcases U.eq_empty_or_nonempty with rfl | hne
    · have hsub : ∀ p q : CausalEvent X P, p ≤ q := fun p q ↦
        ((isMultiUtility_iff.mp (isRichterPelegMultiUtility_iff.mp hU).1).2 p q).mpr
          fun _ hm ↦ False.elim hm
      exact ⟨1, _, isCausalProcessRep_zero_of_subsingleton X P hsub⟩
    · let ft : Fintype U := hU_fin.fintype
      let e : Fin ft.card ≃ U := (Fintype.equivFin U).symm
      have : Nonempty (Fin ft.card) := ⟨e.symm ⟨hne.some, hne.some_mem⟩⟩
      let u : Fin ft.card → ∀ i : ι, X i → ℝ := fun m i x ↦ (e m).1 (toCausalEvent X P ⟨i, x⟩)
      have hrange :
          (Set.range fun m : Fin ft.card ↦ glueCausalEvent (X := X) (P := P) (u m)) = U := by
        ext w
        refine ⟨?_, fun hw ↦ ⟨e.symm ⟨w, hw⟩, ?_⟩⟩
        · rintro ⟨m, rfl⟩
          have heq : glueCausalEvent (X := X) (P := P) (u m) = (e m).1 := by
            ext p
            obtain ⟨⟨i, x⟩, rfl⟩ := (toCausalEvent X P).surjective p
            exact glueCausalEvent_toCausalEvent _ i x
          dsimp only; rw [heq]; exact (e m).2
        · ext p
          obtain ⟨⟨i, x⟩, rfl⟩ := (toCausalEvent X P).surjective p
          simp only [u, glueCausalEvent_toCausalEvent, Equiv.apply_symm_apply]
      refine ⟨ft.card, u, (isCausalProcessRep_iff_isRichterPelegMultiUtility X P u).mpr ?_⟩
      rwa [hrange]

/-- Strict-inequality global characterization of `IsStrictCausalProcessRep` over a nonempty index
type $\kappa$. -/
theorem isStrictCausalProcessRep_iff_forall_lt {κ ι : Type*} [Nonempty κ]
    (X : ι → Type*) [∀ i, LinearOrder (X i)] (P : ∀ i j : ι, X i → X j → Prop)
    [Std.Irrefl (causalPrecedence X P)] (u : κ → ∀ i : ι, X i → ℝ) :
    IsStrictCausalProcessRep X P u ↔
      (∀ (k : κ) (i : ι), RepresentsTotalPreorder (· ≤ ·) (u k i)) ∧
        ∀ p q : Σ i, X i,
          causalPrecedence X P p q ↔
            ∀ k : κ, glueProcessMap (u k) p < glueProcessMap (u k) q := by
  obtain ⟨k₀⟩ := (inferInstance : Nonempty κ)
  refine ⟨fun h ↦ ?_, fun ⟨hloc, hall⟩ ↦ ?_⟩
  · obtain ⟨hw, hiff⟩ := isStrictCausalProcessRep_iff.mp h
    refine ⟨fun k i ↦ (isWeakProcessRep_iff.mp (hw k)).1 i, fun ⟨i, x⟩ ⟨j, y⟩ ↦ ?_⟩
    simp only [glueProcessMap_mk]
    by_cases hij : i = j
    · subst hij
      rw [causalPrecedence_same_iff_lt]
      exact ⟨fun hxy k ↦ ((isWeakProcessRep_iff.mp (hw k)).1 i).strict_iff.mp
        (lt_iff_le_not_ge.mp hxy),
        fun hk ↦ lt_iff_le_not_ge.mpr
          (((isWeakProcessRep_iff.mp (hw k₀)).1 i).strict_iff.mpr (hk k₀))⟩
    · exact hiff hij x y
  · refine isStrictCausalProcessRep_iff.mpr ⟨fun k ↦ isWeakProcessRep_iff.mpr ⟨hloc k, ?_⟩,
      fun i j _ x y ↦ ?_⟩
    · intro i j hij x y hcl
      have hk := (hall ⟨i, x⟩ ⟨j, y⟩).mp (commClosure_imp_causalPrecedence hij hcl) k
      rwa [glueProcessMap_mk, glueProcessMap_mk] at hk
    · simpa only [glueProcessMap_mk] using hall ⟨i, x⟩ ⟨j, y⟩

/-- **Vector clock multi-utility duality**: for a nonempty index type $\kappa$ and linearly
ordered processes $X_i$ with cycle-free causal precedence, each $u_i^k$ represents `(X i, ≤)` and
the glued family is an isotonic multi-utility on `CausalEvent X P` if and only if $u$ satisfies
`IsVectorProcessRep X P u` and separates events of distinct processes. -/
theorem isMultiUtility_glueCausalEvent_iff_isVectorProcessRep {κ ι : Type*} [Nonempty κ]
    (X : ι → Type*) [∀ i, LinearOrder (X i)] (P : ∀ i j : ι, X i → X j → Prop)
    [Std.Irrefl (causalPrecedence X P)] (u : κ → ∀ i : ι, X i → ℝ) :
    ((∀ (k : κ) (i : ι), RepresentsTotalPreorder (· ≤ ·) (u k i)) ∧
      IsMultiUtility (· ≤ · : CausalEvent X P → CausalEvent X P → Prop)
        (Set.range fun k : κ ↦ glueCausalEvent (X := X) (P := P) (u k))) ↔
      IsVectorProcessRep X P u ∧
        ∀ ⦃i j : ι⦄, i ≠ j → ∀ (x : X i) (y : X j), ∃ k : κ, u k i x ≠ u k j y := by
  obtain ⟨k₀⟩ := (inferInstance : Nonempty κ)
  let U : Set (CausalEvent X P → ℝ) :=
    Set.range fun k : κ ↦ glueCausalEvent (X := X) (P := P) (u k)
  refine ⟨fun ⟨hloc, hMU⟩ ↦ ?_, fun ⟨hvec, hsep⟩ ↦ ?_⟩
  · obtain ⟨hiso, hMU_iff⟩ := isMultiUtility_iff.mp hMU
    have hsep : ∀ ⦃i j : ι⦄, i ≠ j → ∀ (x : X i) (y : X j), ∃ k : κ, u k i x ≠ u k j y := by
      intro i j hij x y
      by_contra hcon
      have heq_all : ∀ k : κ, u k i x = u k j y :=
        fun k ↦ Classical.byContradiction fun hne ↦ hcon ⟨k, hne⟩
      have h₁ : toCausalEvent X P ⟨i, x⟩ ≤ toCausalEvent X P ⟨j, y⟩ := by
        refine (hMU_iff _ _).mpr ?_; rintro _ ⟨k, rfl⟩; simp [heq_all k]
      have h₂ : toCausalEvent X P ⟨j, y⟩ ≤ toCausalEvent X P ⟨i, x⟩ := by
        refine (hMU_iff _ _).mpr ?_; rintro _ ⟨k, rfl⟩; simp [heq_all k]
      exact hij (congrArg Sigma.fst ((toCausalEvent X P).injective (le_antisymm h₁ h₂)))
    refine ⟨isVectorProcessRep_iff.mpr ⟨⟨k₀⟩, fun k ↦ isWeakProcessRepLe_iff.mpr ⟨hloc k, ?_⟩,
      fun i j hij x y ↦ ?_⟩, hsep⟩
    · intro i j hij x y hcl
      have hle : toCausalEvent X P ⟨i, x⟩ ≤ toCausalEvent X P ⟨j, y⟩ :=
        toCausalEvent_le_iff.mpr (causalWeakOrder_iff.mpr
          (Or.inr (commClosure_imp_causalPrecedence hij hcl)))
      simpa only [glueCausalEvent_toCausalEvent] using (hiso _ ⟨k, rfl⟩).le_of_rel hle
    · rw [← toCausalEvent_lt_iff, lt_iff_le_not_ge, hMU_iff, hMU_iff]
      have hle_rew : ∀ {a b : Σ m, X m},
          (∀ w ∈ Set.range (fun k : κ ↦ glueCausalEvent (X := X) (P := P) (u k)),
            w (toCausalEvent X P a) ≤ w (toCausalEvent X P b)) ↔
            ∀ k : κ, glueProcessMap (u k) a ≤ glueProcessMap (u k) b := by
        intro ⟨ia, xa⟩ ⟨ib, xb⟩
        refine ⟨fun h k ↦ ?_, fun h w hwU ↦ ?_⟩
        · simpa only [glueCausalEvent_toCausalEvent, glueProcessMap_mk] using h _ ⟨k, rfl⟩
        · obtain ⟨k, rfl⟩ := hwU
          simpa only [glueCausalEvent_toCausalEvent, glueProcessMap_mk] using h k
      rw [hle_rew, hle_rew]
      simp only [glueProcessMap_mk]
      exact and_congr Iff.rfl
        ⟨fun hn ↦ Classical.byContradiction fun hno ↦
          hn fun k ↦ le_of_not_gt fun hlt ↦ hno ⟨k, hlt⟩,
          fun ⟨l, hlt⟩ hall ↦ not_le_of_gt hlt (hall l)⟩
  · obtain ⟨_, hw_le, hiff⟩ := isVectorProcessRep_iff.mp hvec
    refine ⟨fun k i ↦ (isWeakProcessRepLe_iff.mp (hw_le k)).1 i,
      IsMultiUtility.of_forall_iff fun p' q' ↦ ?_⟩
    obtain ⟨⟨i, x⟩, rfl⟩ := (toCausalEvent X P).surjective p'
    obtain ⟨⟨j, y⟩, rfl⟩ := (toCausalEvent X P).surjective q'
    rw [toCausalEvent_le_iff]
    refine ⟨fun hpq ↦ ?_, fun hle ↦ ?_⟩
    · rintro _ ⟨k, rfl⟩
      simpa only [glueCausalEvent_toCausalEvent, glueProcessMap_mk] using
        (hw_le k).le_of_causalWeakOrder hpq
    · have hle_k : ∀ k : κ, u k i x ≤ u k j y := fun k ↦ by
        simpa only [glueCausalEvent_toCausalEvent] using hle _ ⟨k, rfl⟩
      by_cases hij : i = j
      · subst hij
        exact causalWeakOrder_same_iff_le.mpr
          ((representsTotalPreorder_iff.mp
            ((isWeakProcessRepLe_iff.mp (hw_le k₀)).1 i) x y).mpr (hle_k k₀))
      · obtain ⟨l, hne⟩ := hsep hij x y
        exact causalWeakOrder_iff.mpr (Or.inr ((hiff hij x y).mpr
          ⟨hle_k, l, lt_of_le_of_ne (hle_k l) hne⟩))

end MultiUtilityDualityAndCounterexamples

end Papers.arxiv_2306_16888
