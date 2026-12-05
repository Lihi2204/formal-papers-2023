module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Jipsen, Jaš Šemrl, "Representable and
   diagonally representable weakening relation algebras", arXiv:2301.02213 (v1),
   https://arxiv.org/abs/2301.02213. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_02213.PointAlgebra
public import Papers.arxiv_2301_02213.GameCompleteness
public import Papers.arxiv_2301_02213.DiagGameFormulas

import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith

/-!
# Representations of Small Algebras ($\mathbf{1}$, $\mathbf{2}$, $\mathbf{2}^2$, $\mathbf{A}_2$,
$\mathbf{A}_3$, $\mathbf{S}_4$, $\mathbf{W}_{6,1}$, $\mathbf{W}_{6,2}$, $\mathbf{W}_{6,3}$)

Formalization of the first part of Section 6 (`main.tex:922-932`, Figure 2) of Peter Jipsen and
Jaš Šemrl, *Representable and diagonally representable weakening relation algebras*
(`arXiv:2301.02213v1`), establishing explicit representations and diagonal/non-diagonal
representability status for $\mathbf{1}$, $\mathbf{2}$, $\mathbf{2}^2$, $\mathbf{A}_2$,
$\mathbf{A}_3$, $\mathbf{S}_4$, $\mathbf{W}_{6,1}$, $\mathbf{W}_{6,2}$, and $\mathbf{W}_{6,3}$.
Representations of $\mathbf{W}_{6,4}$, $\mathbf{W}_{6,5}$, $\mathbf{W}_{6,6}$, and $\mathbf{S}_6$
are formalized in `SmallAlgebrasRep2.lean`.

## Main declarations

- `alg1_isRepresentableDiagonal`, `alg2_isRepresentableDiagonal`,
  `alg2Sq_isGeneralDiagonalRepresentable`, `alg2Sq_not_isRepresentable`,
  `algA2_isRepresentableDiagonal`, `algA3_isRepresentableDiagonal`,
  `algS4_isRepresentable`, `algW61_isRepresentableDiagonal`,
  `algW62_isRepresentableDiagonal`, `algW63_isRepresentable`: representations of the first 9
  small algebras in Figure 2 (`main.tex:922-932`).

## Source correspondence

From `main.tex` (`arXiv:2301.02213v1`), Section 6:
- Representations of $\mathbf{1}, \mathbf{2}, \mathbf{2}^2, \mathbf{A}_2, \mathbf{A}_3,
  \mathbf{S}_4, \mathbf{W}_{6,1}, \mathbf{W}_{6,2}, \mathbf{W}_{6,3}$ (`main.tex:922-932`):
  `alg1_isRepresentableDiagonal` through `algW63_not_isRepresentableDiagonal`.

## Formalization notes

None.

## Standard axioms

All proofs in this module use only standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2301_02213

open CyclicInvolutiveUnitalDLatticeMagma

/-! ### Representations of $\mathbf{1}$ through $\mathbf{W}_{6,3}$ (`main.tex:922-932`) -/

section SmallAlgebrasRepresentationsPart1

/-! #### $\mathbf{1}$, $\mathbf{2}$, $\mathbf{2}^2$, $\mathbf{A}_2$, $\mathbf{A}_3$,
$\mathbf{S}_4$, $\mathbf{W}_{6,1}$ -/

private def alg1HomEmpty : Hom Alg1 (WeakeningRel (DiscreteOrder Empty)) where
  toFun _ := ⊥
  map_inf' _ _ := by ext ⟨x, _⟩; exact x.val.elim
  map_sup' _ _ := by ext ⟨x, _⟩; exact x.val.elim
  map_bot' := rfl
  map_top' := by ext ⟨x, _⟩; exact x.val.elim
  map_mul' _ _ := by ext ⟨x, _⟩; exact x.val.elim
  map_one' := by ext ⟨x, _⟩; exact x.val.elim
  map_tilde' _ := by ext ⟨x, _⟩; exact x.val.elim

/-- $\mathbf{1}$ is diagonally representable over $\emptyset$ (`main.tex:922-923`). -/
theorem alg1_isRepresentableDiagonal : IsRepresentableDiagonal Alg1 := by
  rw [isRepresentableDiagonal_def]
  refine ⟨DiscreteOrder Empty, inferInstance, alg1HomEmpty, ⟨fun x y _ ↦ ?_, ?_⟩,
    DiscreteOrder.le_iff⟩
  · cases x
    cases y
    rfl
  · exact ⟨fun x ↦ x.val.elim, fun {x} _ ↦ x.val.elim, fun {x} _ _ ↦ x.val.elim⟩

/-- $\mathbf{1}$ is representable (`main.tex:922-923`). -/
theorem alg1_isRepresentable : IsRepresentable Alg1 :=
  let ⟨X, instPO, h, hh, _⟩ := (isRepresentableDiagonal_def Alg1).mp alg1_isRepresentableDiagonal
  ⟨X, instPO, h, hh⟩

private def alg2ToUnitFun : Alg2 → WeakeningRel (DiscreteOrder Unit)
  | .zero => ⊥
  | .one => ⊤

private lemma alg2_inf_val (x y : Alg2) :
    x ⊓ y = match x, y with
      | .zero, _ | _, .zero => .zero
      | .one, .one => .one := by
  cases x <;> cases y <;> decide

private lemma alg2_sup_val (x y : Alg2) :
    x ⊔ y = match x, y with
      | .one, _ | _, .one => .one
      | .zero, .zero => .zero := by
  cases x <;> cases y <;> decide

private lemma alg2_mul_val (x y : Alg2) :
    x * y = match x, y with
      | .zero, _ | _, .zero => .zero
      | .one, .one => .one := by
  cases x <;> cases y <;> decide

private lemma alg2_tilde_val (x : Alg2) :
    ~x = match x with
      | .zero => .one
      | .one => .zero := by
  cases x <;> decide

private lemma alg2_bot_val : (⊥ : Alg2) = .zero := by decide
private lemma alg2_top_val : (⊤ : Alg2) = .one := by decide
private lemma alg2_one_val : (1 : Alg2) = .one := by decide

private def alg2HomUnit : Hom Alg2 (WeakeningRel (DiscreteOrder Unit)) where
  toFun := alg2ToUnitFun
  map_inf' x y := by
    rw [alg2_inf_val]
    cases x <;> cases y <;> simp [alg2ToUnitFun]
  map_sup' x y := by
    rw [alg2_sup_val]
    cases x <;> cases y <;> simp [alg2ToUnitFun]
  map_bot' := by
    rw [alg2_bot_val]
    rfl
  map_top' := by
    rw [alg2_top_val]
    rfl
  map_mul' x y := by
    ext ⟨u, v⟩
    change (u, v) ∈ alg2ToUnitFun (x * y) ↔ (u, v) ∈ alg2ToUnitFun x * alg2ToUnitFun y
    rw [WeakeningRel.mem_mul, alg2_mul_val]
    cases x <;> cases y
    · simp [alg2ToUnitFun]
    · simp [alg2ToUnitFun]
    · simp [alg2ToUnitFun]
    · refine ⟨fun _ ↦ ⟨u, ?_, ?_⟩, fun _ ↦ ?_⟩ <;> simp [alg2ToUnitFun]
  map_one' := by
    ext ⟨⟨u⟩, ⟨v⟩⟩
    change ({ val := u }, { val := v }) ∈ alg2ToUnitFun 1 ↔
      ({ val := u }, { val := v }) ∈ (1 : WeakeningRel (DiscreteOrder Unit))
    rw [alg2_one_val, WeakeningRel.mem_one, DiscreteOrder.le_iff]
    simp [alg2ToUnitFun, Unit.ext u v]
  map_tilde' x := by
    ext ⟨u, v⟩
    change (u, v) ∈ alg2ToUnitFun (~x) ↔ (u, v) ∈ ~(alg2ToUnitFun x)
    rw [WeakeningRel.mem_tilde, alg2_tilde_val]
    cases x <;> simp [alg2ToUnitFun]

/-- $\mathbf{2}$ is diagonally representable over $\{0\}$ (`main.tex:922-923`). -/
theorem alg2_isRepresentableDiagonal : IsRepresentableDiagonal Alg2 := by
  rw [isRepresentableDiagonal_def]
  refine ⟨DiscreteOrder Unit, inferInstance, alg2HomUnit, ⟨?_, ?_⟩, DiscreteOrder.le_iff⟩
  · intro x y h
    have h0 : ((⟨()⟩, ⟨()⟩) : DiscreteOrder Unit × DiscreteOrder Unit) ∈ alg2ToUnitFun x ↔
        (⟨()⟩, ⟨()⟩) ∈ alg2ToUnitFun y := by
      change (⟨()⟩, ⟨()⟩) ∈ alg2HomUnit x ↔ (⟨()⟩, ⟨()⟩) ∈ alg2HomUnit y
      rw [h]
    cases x <;> cases y <;> simp_all [alg2ToUnitFun]
  · rw [alg2HomUnit.map_top]
    exact ⟨fun _ ↦ trivial, fun _ ↦ trivial, fun _ _ ↦ trivial⟩

/-- $\mathbf{2}$ is representable (`main.tex:922-923`). -/
theorem alg2_isRepresentable : IsRepresentable Alg2 :=
  let ⟨X, instPO, h, hh, _⟩ := (isRepresentableDiagonal_def Alg2).mp alg2_isRepresentableDiagonal
  ⟨X, instPO, h, hh⟩

/-- $\mathbf{2}^2$ has $1 = \top$ and cardinality $4$, so no single-component representation
`h : Hom Alg2Sq (WeakeningRel X)` with `h ⊤ = X × X` exists (`main.tex:923`). -/
theorem alg2Sq_not_isRepresentable : ¬ IsRepresentable Alg2Sq := by
  rintro ⟨X, instPO, h, hh⟩
  have h1top : (1 : Alg2Sq) = (⊤ : Alg2Sq) := by decide
  have hle_all : ∀ x y : X, x ≤ y := by
    intro x y
    have hmem : (x, y) ∈ (⊤ : WeakeningRel X) := trivial
    rw [← h.map_top, ← h1top, h.map_one, WeakeningRel.mem_one] at hmem
    exact hmem
  have hsub : Subsingleton X := ⟨fun x y ↦ le_antisymm (hle_all x y) (hle_all y x)⟩
  have ha_ne_bot : (Alg2Sq.a : Alg2Sq) ≠ ⊥ := by decide
  have ha_ne_top : (Alg2Sq.a : Alg2Sq) ≠ ⊤ := by decide
  by_cases hempty : IsEmpty X
  · have hbot : h Alg2Sq.a = h ⊥ := by
      ext ⟨x, _⟩
      exact hempty.elim x
    exact ha_ne_bot (hh.injective hbot)
  · rw [not_isEmpty_iff] at hempty
    obtain ⟨x₀⟩ := hempty
    by_cases hmem : (x₀, x₀) ∈ h Alg2Sq.a
    · have htop : h Alg2Sq.a = h ⊤ := by
        ext ⟨x, y⟩
        rw [Subsingleton.elim x x₀, Subsingleton.elim y x₀, h.map_top]
        exact iff_of_true hmem trivial
      exact ha_ne_top (hh.injective htop)
    · have hbot : h Alg2Sq.a = h ⊥ := by
        ext ⟨x, y⟩
        rw [Subsingleton.elim x x₀, Subsingleton.elim y x₀, h.map_bot]
        exact iff_of_false hmem id
      exact ha_ne_bot (hh.injective hbot)

/-- $\mathbf{2}^2$ is not single-component diagonally representable (`main.tex:923`). -/
theorem alg2Sq_not_isRepresentableDiagonal : ¬ IsRepresentableDiagonal Alg2Sq :=
  fun h ↦ alg2Sq_not_isRepresentable ((isRepresentableDiagonal_iff).mp h).1

private def alg2SqProjFun (i : Bool) : Alg2Sq → Alg2
  | .bot => .zero
  | .a => if i then .zero else .one
  | .tildeA => if i then .one else .zero
  | .top => .one

private def alg2SqProj (i : Bool) : Hom Alg2Sq (WeakeningRel (DiscreteOrder Unit)) :=
  Hom.comp alg2HomUnit
    { toFun := alg2SqProjFun i
      map_inf' := fun x y ↦ by cases i <;> cases x <;> cases y <;> decide
      map_sup' := fun x y ↦ by cases i <;> cases x <;> cases y <;> decide
      map_bot' := by cases i <;> decide
      map_top' := by cases i <;> decide
      map_mul' := fun x y ↦ by cases i <;> cases x <;> cases y <;> decide
      map_one' := by cases i <;> decide
      map_tilde' := fun x ↦ by cases i <;> cases x <;> decide }

/-- $\mathbf{2}^2$ is subdirectly representable over $\mathbf{wk}(\{0\}) \times \mathbf{wk}(\{0\})$
(equivalently $\mathbf{wk}(\{0, 1\})$ with $h(\top) = h(1) = \mathrm{id}_{\{0, 1\}}$,
`main.tex:923`). -/
theorem alg2Sq_isSubdirectWeakeningRep : IsSubdirectWeakeningRep Alg2Sq := by
  rw [isSubdirectWeakeningRep_iff]
  refine ⟨Bool, fun _ ↦ DiscreteOrder Unit, fun _ ↦ inferInstance, alg2SqProj, ?_⟩
  intro x y h
  have hf : ((⟨()⟩, ⟨()⟩) : DiscreteOrder Unit × DiscreteOrder Unit) ∈
      alg2ToUnitFun (alg2SqProjFun false x) ↔
      (⟨()⟩, ⟨()⟩) ∈ alg2ToUnitFun (alg2SqProjFun false y) := by
    change (⟨()⟩, ⟨()⟩) ∈ alg2SqProj false x ↔ (⟨()⟩, ⟨()⟩) ∈ alg2SqProj false y
    rw [h false]
  have ht : ((⟨()⟩, ⟨()⟩) : DiscreteOrder Unit × DiscreteOrder Unit) ∈
      alg2ToUnitFun (alg2SqProjFun true x) ↔
      (⟨()⟩, ⟨()⟩) ∈ alg2ToUnitFun (alg2SqProjFun true y) := by
    change (⟨()⟩, ⟨()⟩) ∈ alg2SqProj true x ↔ (⟨()⟩, ⟨()⟩) ∈ alg2SqProj true y
    rw [h true]
  clear h
  cases x <;> cases y <;> simp_all [alg2SqProjFun, alg2ToUnitFun]

/-- $\mathbf{2}^2$ is generally diagonally representable (`main.tex:923`). -/
theorem alg2Sq_isGeneralDiagonalRepresentable : IsGeneralDiagonalRepresentable Alg2Sq := by
  rw [isGeneralDiagonalRepresentable_def]
  refine ⟨Bool, fun _ ↦ DiscreteOrder Unit, fun _ ↦ inferInstance,
    fun _ ↦ DiscreteOrder.le_iff, ⟨?_⟩⟩
  refine
    { toFun := fun el i ↦ alg2SqProj i el
      inj' := fun x y h ↦ by
        have hfalse : (fun el i ↦ alg2SqProj i el) x false = (fun el i ↦ alg2SqProj i el) y false :=
          congrFun h false
        have htrue : (fun el i ↦ alg2SqProj i el) x true = (fun el i ↦ alg2SqProj i el) y true :=
          congrFun h true
        have hf : ((⟨()⟩, ⟨()⟩) : DiscreteOrder Unit × DiscreteOrder Unit) ∈
            alg2ToUnitFun (alg2SqProjFun false x) ↔
            (⟨()⟩, ⟨()⟩) ∈ alg2ToUnitFun (alg2SqProjFun false y) := by
          change (⟨()⟩, ⟨()⟩) ∈ (fun el i ↦ alg2SqProj i el) x false ↔
            (⟨()⟩, ⟨()⟩) ∈ (fun el i ↦ alg2SqProj i el) y false
          rw [hfalse]
        have ht : ((⟨()⟩, ⟨()⟩) : DiscreteOrder Unit × DiscreteOrder Unit) ∈
            alg2ToUnitFun (alg2SqProjFun true x) ↔
            (⟨()⟩, ⟨()⟩) ∈ alg2ToUnitFun (alg2SqProjFun true y) := by
          change (⟨()⟩, ⟨()⟩) ∈ (fun el i ↦ alg2SqProj i el) x true ↔
            (⟨()⟩, ⟨()⟩) ∈ (fun el i ↦ alg2SqProj i el) y true
          rw [htrue]
        clear h hfalse htrue
        cases x <;> cases y <;> simp_all [alg2SqProjFun, alg2ToUnitFun]
      map_fun' := fun {_} g v ↦ funext fun i ↦ by
        cases g
        · exact (alg2SqProj i).map_bot
        · exact (alg2SqProj i).map_top
        · exact (alg2SqProj i).map_one
        · exact (alg2SqProj i).map_tilde (v 0)
        · exact (alg2SqProj i).map_inf (v 0) (v 1)
        · exact (alg2SqProj i).map_sup (v 0) (v 1)
        · exact (alg2SqProj i).map_mul (v 0) (v 1) }

private def algA2ToFin2Fun : AlgA2 → WeakeningRel (DiscreteOrder (Fin 2))
  | .bot => ⊥
  | .one => 1
  | .zero => ~(1 : WeakeningRel (DiscreteOrder (Fin 2)))
  | .top => ⊤

private lemma mem_algA2ToFin2Fun_iff (x : AlgA2) (u v : DiscreteOrder (Fin 2)) :
    (u, v) ∈ algA2ToFin2Fun x ↔
      match x with
      | .bot => False
      | .one => u.val = v.val
      | .zero => u.val ≠ v.val
      | .top => True := by
  cases x
  · exact WeakeningRel.mem_bot (u, v)
  · rw [algA2ToFin2Fun, WeakeningRel.mem_one, DiscreteOrder.le_iff, DiscreteOrder.ext_iff]
  · rw [algA2ToFin2Fun, WeakeningRel.mem_tilde, WeakeningRel.mem_one, DiscreteOrder.le_iff,
      DiscreteOrder.ext_iff, eq_comm]
  · exact WeakeningRel.mem_top (u, v)

private lemma algA2_inf_val (x y : AlgA2) :
    x ⊓ y = match x, y with
      | .bot, _ | _, .bot => .bot
      | .top, z | z, .top => z
      | .one, .one => .one
      | .one, .zero | .zero, .one => .bot
      | .zero, .zero => .zero := by
  cases x <;> cases y <;> decide

private lemma algA2_sup_val (x y : AlgA2) :
    x ⊔ y = match x, y with
      | .top, _ | _, .top => .top
      | .bot, z | z, .bot => z
      | .one, .one => .one
      | .one, .zero | .zero, .one => .top
      | .zero, .zero => .zero := by
  cases x <;> cases y <;> decide

private lemma algA2_mul_val (x y : AlgA2) :
    x * y = match x, y with
      | .bot, _ | _, .bot => .bot
      | .one, z | z, .one => z
      | .zero, .zero => .one
      | .zero, .top | .top, .zero | .top, .top => .top := by
  cases x <;> cases y <;> decide

private lemma algA2_tilde_val (x : AlgA2) :
    ~x = match x with
      | .bot => .top
      | .one => .zero
      | .zero => .one
      | .top => .bot := by
  cases x <;> decide

private lemma discreteOrder_exists_iff {α : Type*} (P : DiscreteOrder α → Prop) :
    (∃ z : DiscreteOrder α, P z) ↔ ∃ z : α, P ⟨z⟩ :=
  ⟨fun ⟨⟨z⟩, hz⟩ ↦ ⟨z, hz⟩, fun ⟨z, hz⟩ ↦ ⟨⟨z⟩, hz⟩⟩

private def algA2HomFin2 : Hom AlgA2 (WeakeningRel (DiscreteOrder (Fin 2))) where
  toFun := algA2ToFin2Fun
  map_inf' x y := by
    ext ⟨⟨u⟩, ⟨v⟩⟩
    change (⟨u⟩, ⟨v⟩) ∈ algA2ToFin2Fun (x ⊓ y) ↔
      (⟨u⟩, ⟨v⟩) ∈ algA2ToFin2Fun x ⊓ algA2ToFin2Fun y
    rw [WeakeningRel.mem_inf, algA2_inf_val]
    simp only [mem_algA2ToFin2Fun_iff]
    cases x <;> cases y <;> revert u v <;> decide
  map_sup' x y := by
    ext ⟨⟨u⟩, ⟨v⟩⟩
    change (⟨u⟩, ⟨v⟩) ∈ algA2ToFin2Fun (x ⊔ y) ↔
      (⟨u⟩, ⟨v⟩) ∈ algA2ToFin2Fun x ⊔ algA2ToFin2Fun y
    rw [WeakeningRel.mem_sup, algA2_sup_val]
    simp only [mem_algA2ToFin2Fun_iff]
    cases x <;> cases y <;> revert u v <;> decide
  map_bot' := rfl
  map_top' := rfl
  map_mul' x y := by
    ext ⟨⟨u⟩, ⟨v⟩⟩
    change (⟨u⟩, ⟨v⟩) ∈ algA2ToFin2Fun (x * y) ↔
      (⟨u⟩, ⟨v⟩) ∈ algA2ToFin2Fun x * algA2ToFin2Fun y
    rw [WeakeningRel.mem_mul, algA2_mul_val]
    simp only [mem_algA2ToFin2Fun_iff, discreteOrder_exists_iff]
    cases x <;> cases y <;> revert u v <;> decide
  map_one' := rfl
  map_tilde' x := by
    ext ⟨⟨u⟩, ⟨v⟩⟩
    change (⟨u⟩, ⟨v⟩) ∈ algA2ToFin2Fun (~x) ↔ (⟨u⟩, ⟨v⟩) ∈ ~(algA2ToFin2Fun x)
    rw [WeakeningRel.mem_tilde, algA2_tilde_val]
    simp only [mem_algA2ToFin2Fun_iff]
    cases x <;> revert u v <;> decide

/-- $\mathbf{A}_2$ is diagonally representable over $\mathbb{Z}_2$ (`main.tex:922, 925-927`). -/
theorem algA2_isRepresentableDiagonal : IsRepresentableDiagonal AlgA2 := by
  rw [isRepresentableDiagonal_def]
  refine ⟨DiscreteOrder (Fin 2), inferInstance, algA2HomFin2, ⟨?_, ?_⟩, DiscreteOrder.le_iff⟩
  · intro x y h
    have h00 : ((⟨0⟩, ⟨0⟩) : DiscreteOrder (Fin 2) × DiscreteOrder (Fin 2)) ∈ algA2HomFin2 x ↔
        (⟨0⟩, ⟨0⟩) ∈ algA2HomFin2 y := by rw [h]
    have h01 : ((⟨0⟩, ⟨1⟩) : DiscreteOrder (Fin 2) × DiscreteOrder (Fin 2)) ∈ algA2HomFin2 x ↔
        (⟨0⟩, ⟨1⟩) ∈ algA2HomFin2 y := by rw [h]
    change (⟨0⟩, ⟨0⟩) ∈ algA2ToFin2Fun x ↔ (⟨0⟩, ⟨0⟩) ∈ algA2ToFin2Fun y at h00
    change (⟨0⟩, ⟨1⟩) ∈ algA2ToFin2Fun x ↔ (⟨0⟩, ⟨1⟩) ∈ algA2ToFin2Fun y at h01
    simp only [mem_algA2ToFin2Fun_iff] at h00 h01
    revert h00 h01
    cases x <;> cases y <;> decide
  · rw [algA2HomFin2.map_top]
    exact ⟨fun _ ↦ trivial, fun _ ↦ trivial, fun _ _ ↦ trivial⟩

/-- $\mathbf{A}_2$ is representable (`main.tex:922, 925-927`). -/
theorem algA2_isRepresentable : IsRepresentable AlgA2 :=
  let ⟨X, instPO, h, hh, _⟩ := (isRepresentableDiagonal_def AlgA2).mp algA2_isRepresentableDiagonal
  ⟨X, instPO, h, hh⟩

private def algA3ToFin3Fun : AlgA3 → WeakeningRel (DiscreteOrder (Fin 3))
  | .bot => ⊥
  | .one => 1
  | .zero => ~(1 : WeakeningRel (DiscreteOrder (Fin 3)))
  | .top => ⊤

private lemma mem_algA3ToFin3Fun_iff (x : AlgA3) (u v : DiscreteOrder (Fin 3)) :
    (u, v) ∈ algA3ToFin3Fun x ↔
      match x with
      | .bot => False
      | .one => u.val = v.val
      | .zero => u.val ≠ v.val
      | .top => True := by
  cases x
  · exact WeakeningRel.mem_bot (u, v)
  · rw [algA3ToFin3Fun, WeakeningRel.mem_one, DiscreteOrder.le_iff, DiscreteOrder.ext_iff]
  · rw [algA3ToFin3Fun, WeakeningRel.mem_tilde, WeakeningRel.mem_one, DiscreteOrder.le_iff,
      DiscreteOrder.ext_iff, eq_comm]
  · exact WeakeningRel.mem_top (u, v)

private lemma algA3_inf_val (x y : AlgA3) :
    x ⊓ y = match x, y with
      | .bot, _ | _, .bot => .bot
      | .top, z | z, .top => z
      | .one, .one => .one
      | .one, .zero | .zero, .one => .bot
      | .zero, .zero => .zero := by
  cases x <;> cases y <;> decide

private lemma algA3_sup_val (x y : AlgA3) :
    x ⊔ y = match x, y with
      | .top, _ | _, .top => .top
      | .bot, z | z, .bot => z
      | .one, .one => .one
      | .one, .zero | .zero, .one => .top
      | .zero, .zero => .zero := by
  cases x <;> cases y <;> decide

private lemma algA3_mul_val (x y : AlgA3) :
    x * y = match x, y with
      | .bot, _ | _, .bot => .bot
      | .one, z | z, .one => z
      | .zero, .zero | .zero, .top | .top, .zero | .top, .top => .top := by
  cases x <;> cases y <;> decide

private lemma algA3_tilde_val (x : AlgA3) :
    ~x = match x with
      | .bot => .top
      | .one => .zero
      | .zero => .one
      | .top => .bot := by
  cases x <;> decide

private def algA3HomFin3 : Hom AlgA3 (WeakeningRel (DiscreteOrder (Fin 3))) where
  toFun := algA3ToFin3Fun
  map_inf' x y := by
    ext ⟨⟨u⟩, ⟨v⟩⟩
    change (⟨u⟩, ⟨v⟩) ∈ algA3ToFin3Fun (x ⊓ y) ↔
      (⟨u⟩, ⟨v⟩) ∈ algA3ToFin3Fun x ⊓ algA3ToFin3Fun y
    rw [WeakeningRel.mem_inf, algA3_inf_val]
    simp only [mem_algA3ToFin3Fun_iff]
    cases x <;> cases y <;> revert u v <;> decide
  map_sup' x y := by
    ext ⟨⟨u⟩, ⟨v⟩⟩
    change (⟨u⟩, ⟨v⟩) ∈ algA3ToFin3Fun (x ⊔ y) ↔
      (⟨u⟩, ⟨v⟩) ∈ algA3ToFin3Fun x ⊔ algA3ToFin3Fun y
    rw [WeakeningRel.mem_sup, algA3_sup_val]
    simp only [mem_algA3ToFin3Fun_iff]
    cases x <;> cases y <;> revert u v <;> decide
  map_bot' := rfl
  map_top' := rfl
  map_mul' x y := by
    ext ⟨⟨u⟩, ⟨v⟩⟩
    change (⟨u⟩, ⟨v⟩) ∈ algA3ToFin3Fun (x * y) ↔
      (⟨u⟩, ⟨v⟩) ∈ algA3ToFin3Fun x * algA3ToFin3Fun y
    rw [WeakeningRel.mem_mul, algA3_mul_val]
    simp only [mem_algA3ToFin3Fun_iff, discreteOrder_exists_iff]
    cases x <;> cases y <;> revert u v <;> decide
  map_one' := rfl
  map_tilde' x := by
    ext ⟨⟨u⟩, ⟨v⟩⟩
    change (⟨u⟩, ⟨v⟩) ∈ algA3ToFin3Fun (~x) ↔ (⟨u⟩, ⟨v⟩) ∈ ~(algA3ToFin3Fun x)
    rw [WeakeningRel.mem_tilde, algA3_tilde_val]
    simp only [mem_algA3ToFin3Fun_iff]
    cases x <;> revert u v <;> decide

/-- $\mathbf{A}_3$ is diagonally representable over $\mathbb{Z}_3$ (`main.tex:922, 925-927`). -/
theorem algA3_isRepresentableDiagonal : IsRepresentableDiagonal AlgA3 := by
  rw [isRepresentableDiagonal_def]
  refine ⟨DiscreteOrder (Fin 3), inferInstance, algA3HomFin3, ⟨?_, ?_⟩, DiscreteOrder.le_iff⟩
  · intro x y h
    have h00 : ((⟨0⟩, ⟨0⟩) : DiscreteOrder (Fin 3) × DiscreteOrder (Fin 3)) ∈ algA3HomFin3 x ↔
        (⟨0⟩, ⟨0⟩) ∈ algA3HomFin3 y := by rw [h]
    have h01 : ((⟨0⟩, ⟨1⟩) : DiscreteOrder (Fin 3) × DiscreteOrder (Fin 3)) ∈ algA3HomFin3 x ↔
        (⟨0⟩, ⟨1⟩) ∈ algA3HomFin3 y := by rw [h]
    change (⟨0⟩, ⟨0⟩) ∈ algA3ToFin3Fun x ↔ (⟨0⟩, ⟨0⟩) ∈ algA3ToFin3Fun y at h00
    change (⟨0⟩, ⟨1⟩) ∈ algA3ToFin3Fun x ↔ (⟨0⟩, ⟨1⟩) ∈ algA3ToFin3Fun y at h01
    simp only [mem_algA3ToFin3Fun_iff] at h00 h01
    revert h00 h01
    cases x <;> cases y <;> decide
  · rw [algA3HomFin3.map_top]
    exact ⟨fun _ ↦ trivial, fun _ ↦ trivial, fun _ _ ↦ trivial⟩

/-- $\mathbf{A}_3$ is representable (`main.tex:922, 925-927`). -/
theorem algA3_isRepresentable : IsRepresentable AlgA3 :=
  let ⟨X, instPO, h, hh, _⟩ := (isRepresentableDiagonal_def AlgA3).mp algA3_isRepresentableDiagonal
  ⟨X, instPO, h, hh⟩

/-- $\mathbf{S}_4$ (`AlgS4`) is representable (`main.tex:928`). -/
theorem algS4_isRepresentable : IsRepresentable AlgS4 := subS4_isRepresentable

/-- $\mathbf{S}_4$ (`AlgS4`) is not diagonally representable (`main.tex:749-750`). -/
theorem algS4_not_isRepresentableDiagonal : ¬ IsRepresentableDiagonal AlgS4 :=
  subS4_not_isRepresentableDiagonal

/-- $\mathbf{W}_{6,1}$ (`AlgW61`) is diagonally representable (`main.tex:749, 928`). -/
theorem algW61_isRepresentableDiagonal : IsRepresentableDiagonal AlgW61 :=
  w61_isRepresentableDiagonal

/-- $\mathbf{W}_{6,1}$ (`AlgW61`) is representable (`main.tex:746, 928`). -/
theorem algW61_isRepresentable : IsRepresentable AlgW61 := w61_isRepresentable

/-! #### $\mathbf{W}_{6,2}$ over $\mathbb{Z}_7$ (`main.tex:929`) -/

private def w62A : WeakeningRel (DiscreteOrder (Fin 7)) where
  carrier := {p : DiscreteOrder (Fin 7) × DiscreteOrder (Fin 7) |
    p.2.val - p.1.val = 1 ∨ p.2.val - p.1.val = 2 ∨ p.2.val - p.1.val = 4}
  isWeakening := DiscreteOrder.isWeakeningRelation _

private lemma mem_w62A (p : DiscreteOrder (Fin 7) × DiscreteOrder (Fin 7)) :
    p ∈ w62A ↔ p.2.val - p.1.val = 1 ∨ p.2.val - p.1.val = 2 ∨ p.2.val - p.1.val = 4 :=
  Iff.rfl

private def algW62ToFin7Fun : AlgW62 → WeakeningRel (DiscreteOrder (Fin 7))
  | .bot => ⊥
  | .one => 1
  | .a => w62A
  | .tildeA => ~w62A
  | .zero => ~(1 : WeakeningRel (DiscreteOrder (Fin 7)))
  | .top => ⊤

private lemma mem_algW62ToFin7Fun_iff (x : AlgW62) (u v : DiscreteOrder (Fin 7)) :
    (u, v) ∈ algW62ToFin7Fun x ↔
      match x with
      | .bot => False
      | .one => u.val = v.val
      | .a => v.val - u.val = 1 ∨ v.val - u.val = 2 ∨ v.val - u.val = 4
      | .tildeA => ¬ (u.val - v.val = 1 ∨ u.val - v.val = 2 ∨ u.val - v.val = 4)
      | .zero => u.val ≠ v.val
      | .top => True := by
  cases x
  · exact WeakeningRel.mem_bot (u, v)
  · rw [algW62ToFin7Fun, WeakeningRel.mem_one, DiscreteOrder.le_iff, DiscreteOrder.ext_iff]
  · exact mem_w62A (u, v)
  · simp [algW62ToFin7Fun, WeakeningRel.mem_tilde, mem_w62A]
  · rw [algW62ToFin7Fun, WeakeningRel.mem_tilde, WeakeningRel.mem_one, DiscreteOrder.le_iff,
      DiscreteOrder.ext_iff, eq_comm]
  · exact WeakeningRel.mem_top (u, v)

private lemma algW62_inf_val (x y : AlgW62) :
    x ⊓ y = match x, y with
      | .bot, _ | _, .bot => .bot
      | .top, z | z, .top => z
      | .one, .one | .one, .tildeA | .tildeA, .one => .one
      | .one, .a | .a, .one | .one, .zero | .zero, .one => .bot
      | .a, .a | .a, .tildeA | .tildeA, .a | .a, .zero | .zero, .a => .a
      | .tildeA, .tildeA => .tildeA
      | .tildeA, .zero | .zero, .tildeA => .a
      | .zero, .zero => .zero := by
  cases x <;> cases y <;> decide

private lemma algW62_sup_val (x y : AlgW62) :
    x ⊔ y = match x, y with
      | .top, _ | _, .top => .top
      | .bot, z | z, .bot => z
      | .one, .one => .one
      | .one, .a | .a, .one | .one, .tildeA | .tildeA, .one | .tildeA, .tildeA => .tildeA
      | .one, .zero | .zero, .one => .top
      | .a, .a => .a
      | .a, .tildeA | .tildeA, .a => .tildeA
      | .a, .zero | .zero, .a | .zero, .zero => .zero
      | .tildeA, .zero | .zero, .tildeA => .top := by
  cases x <;> cases y <;> decide

private lemma algW62_mul_val (x y : AlgW62) :
    x * y = match x, y with
      | .bot, _ | _, .bot => .bot
      | .one, z | z, .one => z
      | .a, .a | .a, .tildeA | .tildeA, .a => .zero
      | .tildeA, .tildeA | .a, .zero | .zero, .a | .tildeA, .zero | .zero, .tildeA
      | .zero, .zero | .top, _ | _, .top => .top := by
  cases x <;> cases y <;> decide

private lemma algW62_tilde_val (x : AlgW62) :
    ~x = match x with
      | .bot => .top
      | .one => .zero
      | .a => .tildeA
      | .tildeA => .a
      | .zero => .one
      | .top => .bot := by
  cases x <;> decide

private def algW62HomFin7 : Hom AlgW62 (WeakeningRel (DiscreteOrder (Fin 7))) where
  toFun := algW62ToFin7Fun
  map_inf' x y := by
    ext ⟨⟨u⟩, ⟨v⟩⟩
    change (⟨u⟩, ⟨v⟩) ∈ algW62ToFin7Fun (x ⊓ y) ↔
      (⟨u⟩, ⟨v⟩) ∈ algW62ToFin7Fun x ⊓ algW62ToFin7Fun y
    rw [WeakeningRel.mem_inf, algW62_inf_val]
    simp only [mem_algW62ToFin7Fun_iff]
    cases x <;> cases y <;> revert u v <;> decide
  map_sup' x y := by
    ext ⟨⟨u⟩, ⟨v⟩⟩
    change (⟨u⟩, ⟨v⟩) ∈ algW62ToFin7Fun (x ⊔ y) ↔
      (⟨u⟩, ⟨v⟩) ∈ algW62ToFin7Fun x ⊔ algW62ToFin7Fun y
    rw [WeakeningRel.mem_sup, algW62_sup_val]
    simp only [mem_algW62ToFin7Fun_iff]
    cases x <;> cases y <;> revert u v <;> decide
  map_bot' := rfl
  map_top' := rfl
  map_mul' x y := by
    ext ⟨⟨u⟩, ⟨v⟩⟩
    change (⟨u⟩, ⟨v⟩) ∈ algW62ToFin7Fun (x * y) ↔
      (⟨u⟩, ⟨v⟩) ∈ algW62ToFin7Fun x * algW62ToFin7Fun y
    rw [WeakeningRel.mem_mul, algW62_mul_val]
    simp only [mem_algW62ToFin7Fun_iff, discreteOrder_exists_iff]
    cases x <;> cases y <;> revert u v <;> decide
  map_one' := rfl
  map_tilde' x := by
    ext ⟨⟨u⟩, ⟨v⟩⟩
    change (⟨u⟩, ⟨v⟩) ∈ algW62ToFin7Fun (~x) ↔ (⟨u⟩, ⟨v⟩) ∈ ~(algW62ToFin7Fun x)
    rw [WeakeningRel.mem_tilde, algW62_tilde_val]
    simp only [mem_algW62ToFin7Fun_iff]
    cases x <;> revert u v <;> decide

/-- $\mathbf{W}_{6,2}$ is diagonally representable over $\mathbb{Z}_7$ (`main.tex:929`), with
$1 = \{0\}$ and $a = \{1, 2, 4\}$. -/
theorem algW62_isRepresentableDiagonal : IsRepresentableDiagonal AlgW62 := by
  rw [isRepresentableDiagonal_def]
  refine ⟨DiscreteOrder (Fin 7), inferInstance, algW62HomFin7, ⟨?_, ?_⟩, DiscreteOrder.le_iff⟩
  · intro x y h
    have h00 : ((⟨0⟩, ⟨0⟩) : DiscreteOrder (Fin 7) × DiscreteOrder (Fin 7)) ∈ algW62HomFin7 x ↔
        (⟨0⟩, ⟨0⟩) ∈ algW62HomFin7 y := by rw [h]
    have h01 : ((⟨0⟩, ⟨1⟩) : DiscreteOrder (Fin 7) × DiscreteOrder (Fin 7)) ∈ algW62HomFin7 x ↔
        (⟨0⟩, ⟨1⟩) ∈ algW62HomFin7 y := by rw [h]
    have h10 : ((⟨1⟩, ⟨0⟩) : DiscreteOrder (Fin 7) × DiscreteOrder (Fin 7)) ∈ algW62HomFin7 x ↔
        (⟨1⟩, ⟨0⟩) ∈ algW62HomFin7 y := by rw [h]
    change (⟨0⟩, ⟨0⟩) ∈ algW62ToFin7Fun x ↔ (⟨0⟩, ⟨0⟩) ∈ algW62ToFin7Fun y at h00
    change (⟨0⟩, ⟨1⟩) ∈ algW62ToFin7Fun x ↔ (⟨0⟩, ⟨1⟩) ∈ algW62ToFin7Fun y at h01
    change (⟨1⟩, ⟨0⟩) ∈ algW62ToFin7Fun x ↔ (⟨1⟩, ⟨0⟩) ∈ algW62ToFin7Fun y at h10
    simp only [mem_algW62ToFin7Fun_iff] at h00 h01 h10
    revert h00 h01 h10
    cases x <;> cases y <;> decide
  · rw [algW62HomFin7.map_top]
    exact ⟨fun _ ↦ trivial, fun _ ↦ trivial, fun _ _ ↦ trivial⟩

/-- $\mathbf{W}_{6,2}$ is representable (`main.tex:929`). -/
theorem algW62_isRepresentable : IsRepresentable AlgW62 :=
  let ⟨X, instPO, h, hh, _⟩ :=
    (isRepresentableDiagonal_def AlgW62).mp algW62_isRepresentableDiagonal
  ⟨X, instPO, h, hh⟩

/-! #### $\mathbf{W}_{6,3}$ (`main.tex:931`) -/

private def algW63ProjS4Fun (i : Bool) : AlgW63 → SubS4
  | .bot => .bot
  | .zero => .zero
  | .a => if i then .zero else .one
  | .tildeA => if i then .one else .zero
  | .one => .one
  | .top => .top

private def algW63ProjRat (i : Bool) : Hom AlgW63 (WeakeningRel ℚ) :=
  Hom.comp subS4ToWeakeningRelRat
    { toFun := algW63ProjS4Fun i
      map_inf' := fun x y ↦ by cases i <;> cases x <;> cases y <;> decide
      map_sup' := fun x y ↦ by cases i <;> cases x <;> cases y <;> decide
      map_bot' := by cases i <;> decide
      map_top' := by cases i <;> decide
      map_mul' := fun x y ↦ by cases i <;> cases x <;> cases y <;> decide
      map_one' := by cases i <;> decide
      map_tilde' := fun x ↦ by cases i <;> cases x <;> decide }

/-- $\mathbf{W}_{6,3}$ is subdirectly representable over two disjoint copies of $(\mathbb{Q}, \le)$
via its subdirect embedding into $\mathbf{S}_4 \times \mathbf{S}_4$ (`main.tex:931`). -/
theorem algW63_isSubdirectWeakeningRep : IsSubdirectWeakeningRep AlgW63 := by
  rw [isSubdirectWeakeningRep_iff]
  refine ⟨Bool, fun _ ↦ ℚ, fun _ ↦ inferInstance, algW63ProjRat, ?_⟩
  intro x y h
  have hf00 : ((0, 0) : ℚ × ℚ) ∈ subS4ToWeakeningRelRat (algW63ProjS4Fun false x) ↔
      (0, 0) ∈ subS4ToWeakeningRelRat (algW63ProjS4Fun false y) := by
    change (0, 0) ∈ algW63ProjRat false x ↔ (0, 0) ∈ algW63ProjRat false y
    rw [h false]
  have hf01 : ((0, 1) : ℚ × ℚ) ∈ subS4ToWeakeningRelRat (algW63ProjS4Fun false x) ↔
      (0, 1) ∈ subS4ToWeakeningRelRat (algW63ProjS4Fun false y) := by
    change (0, 1) ∈ algW63ProjRat false x ↔ (0, 1) ∈ algW63ProjRat false y
    rw [h false]
  have hf10 : ((1, 0) : ℚ × ℚ) ∈ subS4ToWeakeningRelRat (algW63ProjS4Fun false x) ↔
      (1, 0) ∈ subS4ToWeakeningRelRat (algW63ProjS4Fun false y) := by
    change (1, 0) ∈ algW63ProjRat false x ↔ (1, 0) ∈ algW63ProjRat false y
    rw [h false]
  have ht00 : ((0, 0) : ℚ × ℚ) ∈ subS4ToWeakeningRelRat (algW63ProjS4Fun true x) ↔
      (0, 0) ∈ subS4ToWeakeningRelRat (algW63ProjS4Fun true y) := by
    change (0, 0) ∈ algW63ProjRat true x ↔ (0, 0) ∈ algW63ProjRat true y
    rw [h true]
  simp only [mem_subS4ToWeakeningRelRat_iff, algW63ProjS4Fun] at hf00 hf01 hf10 ht00
  norm_num at hf00 hf01 hf10 ht00
  revert hf00 hf01 hf10 ht00
  cases x <;> cases y <;> decide

private structure W63Poset : Type where
  side : Bool
  val : ℚ
  deriving DecidableEq

private def w63Lt (u v : W63Poset) : Prop :=
  (u.side = false ∧ v.side = true) ∨ (u.side = v.side ∧ u.val < v.val)

private instance : PartialOrder W63Poset where
  le u v := w63Lt u v ∨ u = v
  le_refl _ := Or.inr rfl
  le_trans u v w huv hvw := by
    rcases huv with (⟨hu, hv⟩ | ⟨hs1, hlt1⟩) | rfl
    · rcases hvw with (⟨hv', _⟩ | ⟨hs2, hlt2⟩) | rfl
      · simp [hv] at hv'
      · exact Or.inl (Or.inl ⟨hu, hs2.symm.trans hv⟩)
      · exact Or.inl (Or.inl ⟨hu, hv⟩)
    · rcases hvw with (⟨hv', hw⟩ | ⟨hs2, hlt2⟩) | rfl
      · exact Or.inl (Or.inl ⟨hs1.trans hv', hw⟩)
      · exact Or.inl (Or.inr ⟨hs1.trans hs2, lt_trans hlt1 hlt2⟩)
      · exact Or.inl (Or.inr ⟨hs1, hlt1⟩)
    · exact hvw
  le_antisymm u v huv hvu := by
    rcases huv with (⟨hu, hv⟩ | ⟨hs1, hlt1⟩) | rfl
    · rcases hvu with (⟨hv', _⟩ | ⟨hs2, _⟩) | rfl
      · simp [hv] at hv'
      · simp [hu, hv] at hs2
      · rfl
    · rcases hvu with (⟨hv', hu'⟩ | ⟨_, hlt2⟩) | rfl
      · simp [hu', hv'] at hs1
      · exact False.elim (lt_asymm hlt1 hlt2)
      · rfl
    · rfl

private lemma w63Lt_iff_lt (u v : W63Poset) : w63Lt u v ↔ u < v := by
  rw [lt_iff_le_not_ge]
  change w63Lt u v ↔ (w63Lt u v ∨ u = v) ∧ ¬ (w63Lt v u ∨ v = u)
  rcases u with ⟨su, pu⟩
  rcases v with ⟨sv, pv⟩
  rcases lt_trichotomy pu pv with hlt | rfl | hgt
  · cases su <;> cases sv <;> simp [w63Lt, hlt, hlt.not_gt, hlt.ne, hlt.ne']
  · cases su <;> cases sv <;> simp [w63Lt]
  · cases su <;> cases sv <;> simp [w63Lt, hgt, hgt.not_gt, hgt.ne, hgt.ne']

private def w63Zero : WeakeningRel W63Poset where
  carrier := {p : W63Poset × W63Poset | w63Lt p.1 p.2}
  isWeakening := (isWeakeningRelation_def _).mpr fun u' u v v' hu'u huv hvv' ↦ by
    change u' ≤ u at hu'u
    change w63Lt u v at huv
    change v ≤ v' at hvv'
    exact (w63Lt_iff_lt u' v').mpr
      (lt_of_le_of_lt hu'u (lt_of_lt_of_le ((w63Lt_iff_lt u v).mp huv) hvv'))

private lemma mem_w63Zero (p : W63Poset × W63Poset) : p ∈ w63Zero ↔ w63Lt p.1 p.2 := Iff.rfl

private def w63A : WeakeningRel W63Poset where
  carrier := {p : W63Poset × W63Poset | w63Lt p.1 p.2 ∨ (p.1 = p.2 ∧ p.1.side = false)}
  isWeakening := (isWeakeningRelation_def _).mpr fun u' u v v' hu'u huv hvv' ↦ by
    change u' ≤ u at hu'u
    change w63Lt u v ∨ (u = v ∧ u.side = false) at huv
    change v ≤ v' at hvv'
    rcases huv with hlt | ⟨huv_eq, hs⟩
    · exact Or.inl ((w63Lt_iff_lt u' v').mpr
        (lt_of_le_of_lt hu'u (lt_of_lt_of_le ((w63Lt_iff_lt u v).mp hlt) hvv')))
    · subst huv_eq
      rcases lt_or_eq_of_le (hu'u.trans hvv') with hlt' | heq'
      · exact Or.inl ((w63Lt_iff_lt u' v').mpr hlt')
      · subst heq'
        have heq : u' = u := le_antisymm hu'u hvv'
        exact Or.inr ⟨rfl, heq ▸ hs⟩

private lemma mem_w63A (p : W63Poset × W63Poset) :
    p ∈ w63A ↔ w63Lt p.1 p.2 ∨ (p.1 = p.2 ∧ p.1.side = false) := Iff.rfl

private def algW63ToPosetFun : AlgW63 → WeakeningRel W63Poset
  | .bot => ⊥
  | .zero => w63Zero
  | .a => w63A
  | .tildeA => ~w63A
  | .one => 1
  | .top => ⊤

private lemma mem_algW63ToPosetFun_iff (x : AlgW63) (u v : W63Poset) :
    (u, v) ∈ algW63ToPosetFun x ↔
      match x with
      | .bot => False
      | .zero => w63Lt u v
      | .a => w63Lt u v ∨ (u = v ∧ u.side = false)
      | .tildeA => w63Lt u v ∨ (u = v ∧ u.side = true)
      | .one => w63Lt u v ∨ u = v
      | .top => True := by
  cases x
  · rfl
  · rfl
  · rfl
  · rw [algW63ToPosetFun, WeakeningRel.mem_tilde, mem_w63A]
    change ¬ (w63Lt v u ∨ (v = u ∧ v.side = false)) ↔ _
    rcases u with ⟨su, pu⟩
    rcases v with ⟨sv, pv⟩
    rcases lt_trichotomy pu pv with hlt | rfl | hgt
    · cases su <;> cases sv <;> simp [w63Lt, hlt, hlt.not_gt, hlt.ne, hlt.ne']
    · cases su <;> cases sv <;> simp [w63Lt]
    · cases su <;> cases sv <;> simp [w63Lt, hgt, hgt.not_gt, hgt.ne, hgt.ne']
  · exact WeakeningRel.mem_one (u, v)
  · exact WeakeningRel.mem_top (u, v)

private theorem w63Zero_mul_w63Zero : w63Zero * w63Zero = w63Zero := by
  ext ⟨u, v⟩
  change (u, v) ∈ w63Zero * w63Zero ↔ (u, v) ∈ w63Zero
  simp only [WeakeningRel.mem_mul, mem_w63Zero]
  constructor
  · rintro ⟨z, huz, hzv⟩
    exact (w63Lt_iff_lt u v).mpr (lt_trans ((w63Lt_iff_lt u z).mp huz) ((w63Lt_iff_lt z v).mp hzv))
  · intro huv
    rcases huv with ⟨hu, hv⟩ | ⟨hs, hlt⟩
    · refine ⟨⟨false, u.val + 1⟩, Or.inr ⟨hu, by linarith⟩, Or.inl ⟨rfl, hv⟩⟩
    · refine ⟨⟨u.side, (u.val + v.val) / 2⟩,
        Or.inr ⟨rfl, by linarith⟩, Or.inr ⟨hs, by linarith⟩⟩

private lemma algW63_inf_val (x y : AlgW63) :
    x ⊓ y = match x, y with
      | .bot, _ | _, .bot => .bot
      | .top, z | z, .top => z
      | .one, z | z, .one => z
      | .a, .a => .a
      | .a, .tildeA | .tildeA, .a => .zero
      | .tildeA, .tildeA => .tildeA
      | .zero, _ | _, .zero => .zero := by
  cases x <;> cases y <;> decide

private lemma algW63_sup_val (x y : AlgW63) :
    x ⊔ y = match x, y with
      | .top, _ | _, .top => .top
      | .bot, z | z, .bot => z
      | .zero, z | z, .zero => z
      | .a, .a => .a
      | .a, .tildeA | .tildeA, .a => .one
      | .tildeA, .tildeA => .tildeA
      | .one, _ | _, .one => .one := by
  cases x <;> cases y <;> decide

private lemma algW63_tilde_val (x : AlgW63) :
    ~x = match x with
      | .bot => .top
      | .zero => .one
      | .a => .tildeA
      | .tildeA => .a
      | .one => .zero
      | .top => .bot := by
  cases x <;> decide

private lemma algW63_mul_val (x y : AlgW63) :
    x * y = match x, y with
      | .bot, _ | _, .bot => .bot
      | .one, z | z, .one => z
      | .zero, .zero | .zero, .a | .a, .zero | .zero, .tildeA | .tildeA, .zero
      | .a, .tildeA | .tildeA, .a => .zero
      | .a, .a => .a
      | .tildeA, .tildeA => .tildeA
      | .top, _ | _, .top => .top := by
  cases x <;> cases y <;> decide

private lemma w63Zero_le_alg (x : AlgW63) (u v : W63Poset)
    (hx : AlgW63.zero ≤ x) (huv : w63Lt u v) : (u, v) ∈ algW63ToPosetFun x := by
  rw [mem_algW63ToPosetFun_iff]
  cases x
  · exact absurd hx (by decide)
  · exact huv
  · exact Or.inl huv
  · exact Or.inl huv
  · exact Or.inl huv
  · trivial

private lemma algW63_mul_mem_of_lt (x y : AlgW63) (u v : W63Poset)
    (hx0 : AlgW63.zero ≤ x) (hy0 : AlgW63.zero ≤ y) (huv : w63Lt u v) :
    ∃ z, (u, z) ∈ algW63ToPosetFun x ∧ (z, v) ∈ algW63ToPosetFun y := by
  have hz : (u, v) ∈ w63Zero * w63Zero := by
    rw [w63Zero_mul_w63Zero]
    exact huv
  obtain ⟨z, huz, hzv⟩ := (WeakeningRel.mem_mul _ _ _).mp hz
  rw [mem_w63Zero] at huz hzv
  exact ⟨z, w63Zero_le_alg x u z hx0 huz, w63Zero_le_alg y z v hy0 hzv⟩

private def algW63HomPoset : Hom AlgW63 (WeakeningRel W63Poset) where
  toFun := algW63ToPosetFun
  map_inf' x y := by
    ext ⟨u, v⟩
    change (u, v) ∈ algW63ToPosetFun (x ⊓ y) ↔
      (u, v) ∈ algW63ToPosetFun x ⊓ algW63ToPosetFun y
    rw [WeakeningRel.mem_inf, algW63_inf_val]
    simp only [mem_algW63ToPosetFun_iff]
    rcases u with ⟨su, pu⟩
    rcases v with ⟨sv, pv⟩
    rcases lt_trichotomy pu pv with hlt | rfl | hgt
    · cases su <;> cases sv <;> cases x <;> cases y <;> simp [w63Lt, hlt]
    · cases su <;> cases sv <;> cases x <;> cases y <;> simp [w63Lt]
    · cases su <;> cases sv <;> cases x <;> cases y <;> simp [w63Lt, hgt.not_gt]
  map_sup' x y := by
    ext ⟨u, v⟩
    change (u, v) ∈ algW63ToPosetFun (x ⊔ y) ↔
      (u, v) ∈ algW63ToPosetFun x ⊔ algW63ToPosetFun y
    rw [WeakeningRel.mem_sup, algW63_sup_val]
    simp only [mem_algW63ToPosetFun_iff]
    rcases u with ⟨su, pu⟩
    rcases v with ⟨sv, pv⟩
    rcases lt_trichotomy pu pv with hlt | rfl | hgt
    · cases su <;> cases sv <;> cases x <;> cases y <;> simp [w63Lt, hlt]
    · cases su <;> cases sv <;> cases x <;> cases y <;> simp [w63Lt]
    · cases su <;> cases sv <;> cases x <;> cases y <;> simp [w63Lt, hgt.not_gt]
  map_bot' := rfl
  map_top' := rfl
  map_mul' x y := by
    ext p
    rcases p with ⟨u, v⟩
    change (u, v) ∈ algW63ToPosetFun (x * y) ↔
      (u, v) ∈ algW63ToPosetFun x * algW63ToPosetFun y
    rw [WeakeningRel.mem_mul, algW63_mul_val]
    constructor
    · intro hxy
      rw [mem_algW63ToPosetFun_iff] at hxy
      cases x <;> cases y
      case bot.bot | bot.zero | bot.a | bot.tildeA | bot.one | bot.top
      | zero.bot | a.bot | tildeA.bot | one.bot | top.bot =>
        exact False.elim hxy
      case one.zero | one.a | one.tildeA | one.one | one.top =>
        exact ⟨u, (mem_algW63ToPosetFun_iff .one u u).mpr (Or.inr rfl),
          (mem_algW63ToPosetFun_iff _ u v).mpr hxy⟩
      case zero.one | a.one | tildeA.one | top.one =>
        exact ⟨v, (mem_algW63ToPosetFun_iff _ u v).mpr hxy,
          (mem_algW63ToPosetFun_iff .one v v).mpr (Or.inr rfl)⟩
      case zero.zero =>
        exact algW63_mul_mem_of_lt .zero .zero u v (by decide) (by decide) hxy
      case zero.a =>
        exact algW63_mul_mem_of_lt .zero .a u v (by decide) (by decide) hxy
      case a.zero =>
        exact algW63_mul_mem_of_lt .a .zero u v (by decide) (by decide) hxy
      case zero.tildeA =>
        exact algW63_mul_mem_of_lt .zero .tildeA u v (by decide) (by decide) hxy
      case tildeA.zero =>
        exact algW63_mul_mem_of_lt .tildeA .zero u v (by decide) (by decide) hxy
      case a.tildeA =>
        exact algW63_mul_mem_of_lt .a .tildeA u v (by decide) (by decide) hxy
      case tildeA.a =>
        exact algW63_mul_mem_of_lt .tildeA .a u v (by decide) (by decide) hxy
      case a.a =>
        rcases hxy with hlt | ⟨rfl, hs⟩
        · exact algW63_mul_mem_of_lt .a .a u v (by decide) (by decide) hlt
        · exact ⟨u, (mem_algW63ToPosetFun_iff .a u u).mpr (Or.inr ⟨rfl, hs⟩),
            (mem_algW63ToPosetFun_iff .a u u).mpr (Or.inr ⟨rfl, hs⟩)⟩
      case tildeA.tildeA =>
        rcases hxy with hlt | ⟨rfl, hs⟩
        · exact algW63_mul_mem_of_lt .tildeA .tildeA u v (by decide) (by decide) hlt
        · exact ⟨u, (mem_algW63ToPosetFun_iff .tildeA u u).mpr (Or.inr ⟨rfl, hs⟩),
            (mem_algW63ToPosetFun_iff .tildeA u u).mpr (Or.inr ⟨rfl, hs⟩)⟩
      case zero.top =>
        have huz : w63Lt u ⟨true, u.val + 1⟩ := by
          rcases h : u.side with _ | _
          · exact Or.inl ⟨h, rfl⟩
          · exact Or.inr ⟨h, by linarith⟩
        exact ⟨⟨true, u.val + 1⟩, w63Zero_le_alg .zero u ⟨true, u.val + 1⟩ (by decide) huz,
          trivial⟩
      case a.top =>
        have huz : w63Lt u ⟨true, u.val + 1⟩ := by
          rcases h : u.side with _ | _
          · exact Or.inl ⟨h, rfl⟩
          · exact Or.inr ⟨h, by linarith⟩
        exact ⟨⟨true, u.val + 1⟩, w63Zero_le_alg .a u ⟨true, u.val + 1⟩ (by decide) huz,
          trivial⟩
      case tildeA.top =>
        have huz : w63Lt u ⟨true, u.val + 1⟩ := by
          rcases h : u.side with _ | _
          · exact Or.inl ⟨h, rfl⟩
          · exact Or.inr ⟨h, by linarith⟩
        exact ⟨⟨true, u.val + 1⟩, w63Zero_le_alg .tildeA u ⟨true, u.val + 1⟩ (by decide) huz,
          trivial⟩
      case top.top =>
        exact ⟨u, trivial, trivial⟩
      case top.zero =>
        have hzv : w63Lt ⟨false, v.val - 1⟩ v := by
          rcases h : v.side with _ | _
          · exact Or.inr ⟨h.symm, by linarith⟩
          · exact Or.inl ⟨rfl, h⟩
        exact ⟨⟨false, v.val - 1⟩, trivial,
          w63Zero_le_alg .zero ⟨false, v.val - 1⟩ v (by decide) hzv⟩
      case top.a =>
        have hzv : w63Lt ⟨false, v.val - 1⟩ v := by
          rcases h : v.side with _ | _
          · exact Or.inr ⟨h.symm, by linarith⟩
          · exact Or.inl ⟨rfl, h⟩
        exact ⟨⟨false, v.val - 1⟩, trivial,
          w63Zero_le_alg .a ⟨false, v.val - 1⟩ v (by decide) hzv⟩
      case top.tildeA =>
        have hzv : w63Lt ⟨false, v.val - 1⟩ v := by
          rcases h : v.side with _ | _
          · exact Or.inr ⟨h.symm, by linarith⟩
          · exact Or.inl ⟨rfl, h⟩
        exact ⟨⟨false, v.val - 1⟩, trivial,
          w63Zero_le_alg .tildeA ⟨false, v.val - 1⟩ v (by decide) hzv⟩
    · rintro ⟨z, hxz, hzy⟩
      cases x <;> cases y
      case bot.bot | bot.zero | bot.a | bot.tildeA | bot.one | bot.top
      | zero.bot | a.bot | tildeA.bot | one.bot | top.bot =>
        rw [mem_algW63ToPosetFun_iff] at hxz hzy
        first | exact False.elim hxz | exact False.elim hzy
      case one.zero =>
        rw [mem_algW63ToPosetFun_iff] at hxz hzy ⊢
        exact (w63Lt_iff_lt u v).mpr (lt_of_le_of_lt hxz ((w63Lt_iff_lt z v).mp hzy))
      case zero.one =>
        rw [mem_algW63ToPosetFun_iff] at hxz hzy ⊢
        exact (w63Lt_iff_lt u v).mpr (lt_of_lt_of_le ((w63Lt_iff_lt u z).mp hxz) hzy)
      case one.a =>
        rw [mem_algW63ToPosetFun_iff] at hxz hzy ⊢
        rcases hxz with h1 | huz <;> rcases hzy with h2 | ⟨hzv, hs2⟩
        · exact Or.inl ((w63Lt_iff_lt u v).mpr (lt_trans ((w63Lt_iff_lt u z).mp h1)
            ((w63Lt_iff_lt z v).mp h2)))
        · rw [hzv] at h1
          exact Or.inl h1
        · rw [← huz] at h2
          exact Or.inl h2
        · exact Or.inr ⟨huz.trans hzv, by rw [← huz] at hs2; exact hs2⟩
      case a.one =>
        rw [mem_algW63ToPosetFun_iff] at hxz hzy ⊢
        rcases hxz with h1 | ⟨huz, hs1⟩ <;> rcases hzy with h2 | hzv
        · exact Or.inl ((w63Lt_iff_lt u v).mpr (lt_trans ((w63Lt_iff_lt u z).mp h1)
            ((w63Lt_iff_lt z v).mp h2)))
        · rw [hzv] at h1
          exact Or.inl h1
        · rw [← huz] at h2
          exact Or.inl h2
        · exact Or.inr ⟨huz.trans hzv, hs1⟩
      case one.tildeA =>
        rw [mem_algW63ToPosetFun_iff] at hxz hzy ⊢
        rcases hxz with h1 | huz <;> rcases hzy with h2 | ⟨hzv, hs2⟩
        · exact Or.inl ((w63Lt_iff_lt u v).mpr (lt_trans ((w63Lt_iff_lt u z).mp h1)
            ((w63Lt_iff_lt z v).mp h2)))
        · rw [hzv] at h1
          exact Or.inl h1
        · rw [← huz] at h2
          exact Or.inl h2
        · exact Or.inr ⟨huz.trans hzv, by rw [← huz] at hs2; exact hs2⟩
      case tildeA.one =>
        rw [mem_algW63ToPosetFun_iff] at hxz hzy ⊢
        rcases hxz with h1 | ⟨huz, hs1⟩ <;> rcases hzy with h2 | hzv
        · exact Or.inl ((w63Lt_iff_lt u v).mpr (lt_trans ((w63Lt_iff_lt u z).mp h1)
            ((w63Lt_iff_lt z v).mp h2)))
        · rw [hzv] at h1
          exact Or.inl h1
        · rw [← huz] at h2
          exact Or.inl h2
        · exact Or.inr ⟨huz.trans hzv, hs1⟩
      case one.one =>
        rw [mem_algW63ToPosetFun_iff] at hxz hzy ⊢
        exact le_trans (show u ≤ z from hxz) (show z ≤ v from hzy)
      case zero.zero =>
        rw [mem_algW63ToPosetFun_iff] at hxz hzy ⊢
        exact (w63Lt_iff_lt u v).mpr
          (lt_trans ((w63Lt_iff_lt u z).mp hxz) ((w63Lt_iff_lt z v).mp hzy))
      case zero.a | zero.tildeA =>
        rw [mem_algW63ToPosetFun_iff] at hxz hzy ⊢
        have hzv : z ≤ v := by
          rcases hzy with h2 | ⟨hzv, _⟩
          · exact le_of_lt ((w63Lt_iff_lt z v).mp h2)
          · exact le_of_eq hzv
        exact (w63Lt_iff_lt u v).mpr (lt_of_lt_of_le ((w63Lt_iff_lt u z).mp hxz) hzv)
      case a.zero | tildeA.zero =>
        rw [mem_algW63ToPosetFun_iff] at hxz hzy ⊢
        have huz : u ≤ z := by
          rcases hxz with h1 | ⟨huz, _⟩
          · exact le_of_lt ((w63Lt_iff_lt u z).mp h1)
          · exact le_of_eq huz
        exact (w63Lt_iff_lt u v).mpr (lt_of_le_of_lt huz ((w63Lt_iff_lt z v).mp hzy))
      case a.tildeA | tildeA.a =>
        rw [mem_algW63ToPosetFun_iff] at hxz hzy ⊢
        rcases hxz with h1 | ⟨huz, hs1⟩ <;> rcases hzy with h2 | ⟨hzv, hs2⟩
        · exact (w63Lt_iff_lt u v).mpr (lt_trans ((w63Lt_iff_lt u z).mp h1)
            ((w63Lt_iff_lt z v).mp h2))
        · rw [hzv] at h1
          exact h1
        · rw [← huz] at h2
          exact h2
        · cases hside : u.side <;> simp_all
      case a.a | tildeA.tildeA =>
        rw [mem_algW63ToPosetFun_iff] at hxz hzy ⊢
        rcases hxz with h1 | ⟨huz, hs1⟩ <;> rcases hzy with h2 | ⟨hzv, hs2⟩
        · exact Or.inl ((w63Lt_iff_lt u v).mpr (lt_trans ((w63Lt_iff_lt u z).mp h1)
            ((w63Lt_iff_lt z v).mp h2)))
        · rw [hzv] at h1
          exact Or.inl h1
        · rw [← huz] at h2
          exact Or.inl h2
        · exact Or.inr ⟨huz.trans hzv, hs1⟩
      case one.top | zero.top | a.top | tildeA.top | top.one | top.zero | top.a | top.tildeA
      | top.top =>
        rw [mem_algW63ToPosetFun_iff]
        trivial
  map_one' := rfl
  map_tilde' x := by
    ext ⟨u, v⟩
    change (u, v) ∈ algW63ToPosetFun (~x) ↔ (u, v) ∈ ~(algW63ToPosetFun x)
    rw [WeakeningRel.mem_tilde, algW63_tilde_val]
    simp only [mem_algW63ToPosetFun_iff]
    rcases u with ⟨su, pu⟩
    rcases v with ⟨sv, pv⟩
    rcases lt_trichotomy pu pv with hlt | rfl | hgt
    · cases su <;> cases sv <;> cases x <;> simp [w63Lt, hlt, hlt.le, hlt.ne, hlt.ne']
    · cases su <;> cases sv <;> cases x <;> simp [w63Lt]
    · cases su <;> cases sv <;> cases x <;> simp [w63Lt, hgt.not_gt, hgt.not_ge, hgt.ne, hgt.ne']

/-- $\mathbf{W}_{6,3}$ is representable over the ordinal sum $\mathbb{Q} + \mathbb{Q}$
(`main.tex:931`). -/
theorem algW63_isRepresentable : IsRepresentable AlgW63 := by
  refine ⟨W63Poset, inferInstance, algW63HomPoset, ?_, ?_⟩
  · intro x y h
    have hf0 : (⟨false, 0⟩, ⟨false, 0⟩) ∈ algW63ToPosetFun x ↔
        (⟨false, 0⟩, ⟨false, 0⟩) ∈ algW63ToPosetFun y := by
      change (⟨false, 0⟩, ⟨false, 0⟩) ∈ algW63HomPoset x ↔
        (⟨false, 0⟩, ⟨false, 0⟩) ∈ algW63HomPoset y
      rw [h]
    have ht0 : (⟨true, 0⟩, ⟨true, 0⟩) ∈ algW63ToPosetFun x ↔
        (⟨true, 0⟩, ⟨true, 0⟩) ∈ algW63ToPosetFun y := by
      change (⟨true, 0⟩, ⟨true, 0⟩) ∈ algW63HomPoset x ↔
        (⟨true, 0⟩, ⟨true, 0⟩) ∈ algW63HomPoset y
      rw [h]
    have hft : (⟨false, 0⟩, ⟨true, 0⟩) ∈ algW63ToPosetFun x ↔
        (⟨false, 0⟩, ⟨true, 0⟩) ∈ algW63ToPosetFun y := by
      change (⟨false, 0⟩, ⟨true, 0⟩) ∈ algW63HomPoset x ↔
        (⟨false, 0⟩, ⟨true, 0⟩) ∈ algW63HomPoset y
      rw [h]
    have htf : (⟨true, 0⟩, ⟨false, 0⟩) ∈ algW63ToPosetFun x ↔
        (⟨true, 0⟩, ⟨false, 0⟩) ∈ algW63ToPosetFun y := by
      change (⟨true, 0⟩, ⟨false, 0⟩) ∈ algW63HomPoset x ↔
        (⟨true, 0⟩, ⟨false, 0⟩) ∈ algW63HomPoset y
      rw [h]
    simp only [mem_algW63ToPosetFun_iff, w63Lt] at hf0 ht0 hft htf
    norm_num at hf0 ht0 hft htf
    revert hf0 ht0 hft htf
    cases x <;> cases y <;> decide
  · rw [algW63HomPoset.map_top]
    exact ⟨fun _ ↦ trivial, fun _ ↦ trivial, fun _ _ ↦ trivial⟩

/-- $\mathbf{W}_{6,3}$ is not diagonal ($1 \cdot 0 = 0 \ne \bot$). -/
theorem algW63_not_isDiagonal : ¬ IsDiagonal AlgW63 := by
  rw [isDiagonal_iff]
  decide

/-- $\mathbf{W}_{6,3}$ is not diagonally representable. -/
theorem algW63_not_isRepresentableDiagonal : ¬ IsRepresentableDiagonal AlgW63 :=
  fun h ↦ algW63_not_isDiagonal ((isRepresentableDiagonal_iff).mp h).2

end SmallAlgebrasRepresentationsPart1

end Papers.arxiv_2301_02213
