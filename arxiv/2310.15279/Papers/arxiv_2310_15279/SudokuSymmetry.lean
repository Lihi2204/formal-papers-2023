module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter J. Dukes, Kate Nimegeers,
   "The linear system for Sudoku and a fractional completion threshold",
   arXiv:2310.15279 (arXiv:2310.15279v3), https://arxiv.org/abs/2310.15279,
   DOI: https://doi.org/10.5802/alco.375. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_15279.EdgeRelations
public import PaperLib.Combinatorics.AssociationScheme.CoherentAlgebra
public import TauCeti.GroupTheory.Perm.WreathProduct.Basic
public import Mathlib.Algebra.Group.Action.Prod
public import Mathlib.Algebra.Order.Group.End
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.GroupTheory.GroupAction.Defs
public import Mathlib.GroupTheory.Perm.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases

/-!
# Sudoku Symmetry Group, 2-Orbits, and Coherent Algebra (Proposition 3.1)

Symmetry group $\Gamma_{hw}$, its 2-orbit characterization of the 69 edge relations, structure
constants, and Proposition 3.1 (`arXiv:2310.15279v3`,
`linear-sudoku-arxiv3.tex` lines 615--940), under standard Lean axioms, re-exporting
`Papers.arxiv_2310_15279.EdgeRelations`:
- `SudokuSymGroup` ($\Gamma_{hw} = (\mathrm{Sym}_h \wr \mathrm{Sym}_w) \times
  (\mathrm{Sym}_w \wr \mathrm{Sym}_h) \times \mathrm{Sym}_n$), `SudokuSymGroup.rowToPerm`,
  `colToPerm`, `boxToPerm`, `vertexToPerm`, `toHostAut` ($\Gamma_{hw} \le \mathrm{Aut}(G_{hw})$),
  `edgeToPerm`, `edgeRelIdx_smul`, and `exists_sudokuSym`.
- `edgeStructureConst`, `edgeRelAdj_mul_eq_sum_structureConst`, `edgeRelTranspose`,
  `transpose_edgeRelAdj`, and `one_eq_sum_diag_edgeRelAdj`.
- `orbit_eq_edgeRel_edgeRelIdx`, `orbit_eq_edgeRel`, `edgeRel_eq_orbit`,
  `range_edgeRel_eq_range_orbit`, `edgeRel_injective`, `isCoherentConfig_edgeRel`
  (Proposition 3.1 relational axioms), `isCoherentBasis_edgeRelAdj`,
  `isCoherentAlgebra_sudokuAdjacencyAlgebra`, and `finrank_sudokuAdjacencyAlgebra`.
-/

public section

namespace Papers.arxiv_2310_15279

open scoped Matrix

/-! ### Symmetry group $\Gamma_{hw}$, 2-orbits, structure constants, and Proposition 3.1 -/

private lemma exists_perm_pair {α : Type*} [DecidableEq α] {x₁ x₂ y₁ y₂ : α}
    (h : eqBit x₁ x₂ = eqBit y₁ y₂) : ∃ π : Equiv.Perm α, π x₁ = y₁ ∧ π x₂ = y₂ := by
  by_cases hx : x₁ = x₂ <;> by_cases hy : y₁ = y₂ <;>
    simp only [eqBit_def, hx, hy, ↓reduceIte] at h
  · subst hx hy; exact ⟨Equiv.swap x₁ y₁, Equiv.swap_apply_left _ _, Equiv.swap_apply_left _ _⟩
  · nomatch h
  · nomatch h
  · let π₁ := Equiv.swap x₁ y₁
    have hne : π₁ x₂ ≠ y₁ := by
      rw [← Equiv.swap_apply_left x₁ y₁]; exact π₁.injective.ne (Ne.symm hx)
    exact ⟨Equiv.swap (π₁ x₂) y₂ * π₁,
      by simp [π₁, Equiv.swap_apply_of_ne_of_ne hne.symm hy], by simp⟩

private def wreathL {α β : Type*} (π₁ : Equiv.Perm α) (π₂ : α → Equiv.Perm β) :
    Equiv.Perm (α × β) where
  toFun pq := (π₁ pq.1, π₂ pq.1 pq.2)
  invFun pq := (π₁.symm pq.1, (π₂ (π₁.symm pq.1)).symm pq.2)
  left_inv _ := by simp
  right_inv _ := by simp

private def wreathR {α β : Type*} (π₁ : β → Equiv.Perm α) (π₂ : Equiv.Perm β) :
    Equiv.Perm (α × β) :=
  (Equiv.prodComm α β).trans ((wreathL π₂ π₁).trans (Equiv.prodComm β α))

private lemma exists_wreathL {α β : Type*} [DecidableEq α] [DecidableEq β]
    {x₁ x₂ y₁ y₂ : α × β} (h : rowCoordRel x₁ x₂ = rowCoordRel y₁ y₂) :
    ∃ π₁ π₂, wreathL π₁ π₂ x₁ = y₁ ∧ wreathL π₁ π₂ x₂ = y₂ := by
  by_cases hx : x₁.1 = x₂.1 <;> by_cases hy : y₁.1 = y₂.1 <;>
    simp only [rowCoordRel_def, eqBit_def, hx, hy, ↓reduceIte] at h
  · obtain ⟨π₁, hp₁, hp₂⟩ := exists_perm_pair (x₁ := x₁.1) (x₂ := x₂.1)
      (y₁ := y₁.1) (y₂ := y₂.1) (by simp [eqBit_def, hx, hy])
    obtain ⟨τ, hq₁, hq₂⟩ := exists_perm_pair (x₁ := x₁.2) (x₂ := x₂.2) (y₁ := y₁.2) (y₂ := y₂.2)
      (by by_cases hx2 : x₁.2 = x₂.2 <;> by_cases hy2 : y₁.2 = y₂.2 <;> simp_all [eqBit_def])
    exact ⟨π₁, fun _ ↦ τ, Prod.ext hp₁ hq₁, Prod.ext hp₂ hq₂⟩
  · split_ifs at h <;> simp_all
  · split_ifs at h <;> simp_all
  · obtain ⟨π₁, hp₁, hp₂⟩ := exists_perm_pair (x₁ := x₁.1) (x₂ := x₂.1)
      (y₁ := y₁.1) (y₂ := y₂.1) (by simp [eqBit_def, hx, hy])
    exact ⟨π₁, fun a ↦ if a = x₁.1 then Equiv.swap x₁.2 y₁.2 else Equiv.swap x₂.2 y₂.2,
      Prod.ext hp₁ (by simp [wreathL]), Prod.ext hp₂ (by simp [wreathL, Ne.symm hx])⟩

private inductive AxisVal (α β : Type) | none | bd (a : α) | full (u : α × β)

private def AxisVal.kind {α β : Type} : AxisVal α β → Fin 3
  | .none => 0 | .bd _ => 1 | .full _ => 2

private def AxisVal.rel {α β : Type} [DecidableEq α] [DecidableEq β] :
    AxisVal α β → AxisVal α β → Fin 3
  | .full u₁, .full u₂ => rowCoordRel u₁ u₂ | .full u₁, .bd a₂ => ⟨(eqBit u₁.1 a₂).1, by omega⟩
  | .bd a₁, .full u₂ => ⟨(eqBit a₁ u₂.1).1, by omega⟩
  | .bd a₁, .bd a₂ => ⟨(eqBit a₁ a₂).1, by omega⟩ | _, _ => 0

private def AxisVal.act {α β : Type} (π₁ : Equiv.Perm α) (π₂ : α → Equiv.Perm β) :
    AxisVal α β → AxisVal α β
  | .none => .none | .bd a => .bd (π₁ a) | .full u => .full (wreathL π₁ π₂ u)

private lemma AxisVal.rel_act {α β : Type} [DecidableEq α] [DecidableEq β]
    (π₁ : Equiv.Perm α) (π₂ : α → Equiv.Perm β) (r₁ r₂ : AxisVal α β) :
    (r₁.act π₁ π₂).rel (r₂.act π₁ π₂) = r₁.rel r₂ := by
  rcases r₁ with _ | a₁ | ⟨p₁, q₁⟩ <;> rcases r₂ with _ | a₂ | ⟨p₂, q₂⟩ <;>
    simp only [AxisVal.act, AxisVal.rel, wreathL, Equiv.coe_fn_mk, eqBit_perm]
  rw [rowCoordRel_def, rowCoordRel_def, eqBit_perm]
  by_cases hp : p₁ = p₂
  · subst hp; rw [eqBit_perm]
  · simp [eqBit_def, hp]

private lemma exists_axis_sym {α β : Type} [DecidableEq α] [DecidableEq β]
    {r₁ r₂ r₁' r₂' : AxisVal α β} (hk₁ : r₁.kind = r₁'.kind) (hk₂ : r₂.kind = r₂'.kind)
    (hr : r₁.rel r₂ = r₁'.rel r₂') : ∃ π₁ π₂, r₁.act π₁ π₂ = r₁' ∧ r₂.act π₁ π₂ = r₂' := by
  have bit_eq {b₁ b₂ : Fin 2} (h : (⟨b₁.1, by omega⟩ : Fin 3) = ⟨b₂.1, by omega⟩) : b₁ = b₂ :=
    Fin.ext (Fin.mk.inj h)
  rcases r₁ with _ | a₁ | u₁ <;> rcases r₁' with _ | a₁' | u₁' <;>
    dsimp only [AxisVal.kind] at hk₁ <;> try (exfalso; revert hk₁; decide)
  all_goals rcases r₂ with _ | a₂ | u₂ <;> rcases r₂' with _ | a₂' | u₂' <;>
    dsimp only [AxisVal.kind] at hk₂ <;> try (exfalso; revert hk₂; decide)
  · exact ⟨1, fun _ ↦ 1, rfl, rfl⟩
  · exact ⟨Equiv.swap a₂ a₂', fun _ ↦ 1, rfl, by simp [AxisVal.act]⟩
  · exact ⟨Equiv.swap u₂.1 u₂'.1, fun _ ↦ Equiv.swap u₂.2 u₂'.2, rfl,
      by simp [AxisVal.act, wreathL]⟩
  · exact ⟨Equiv.swap a₁ a₁', fun _ ↦ 1, by simp [AxisVal.act], rfl⟩
  · obtain ⟨π₁, h1, h2⟩ := exists_perm_pair (bit_eq hr)
    exact ⟨π₁, fun _ ↦ 1, by simp [AxisVal.act, h1], by simp [AxisVal.act, h2]⟩
  · obtain ⟨π₁, h1, h2⟩ := exists_perm_pair (bit_eq hr)
    exact ⟨π₁, fun _ ↦ Equiv.swap u₂.2 u₂'.2, by simp [AxisVal.act, h1],
      by simp [AxisVal.act, wreathL, h2]⟩
  · exact ⟨Equiv.swap u₁.1 u₁'.1, fun _ ↦ Equiv.swap u₁.2 u₁'.2,
      by simp [AxisVal.act, wreathL], rfl⟩
  · obtain ⟨π₁, h1, h2⟩ := exists_perm_pair (bit_eq hr)
    exact ⟨π₁, fun _ ↦ Equiv.swap u₁.2 u₁'.2, by simp [AxisVal.act, wreathL, h1],
      by simp [AxisVal.act, h2]⟩
  · obtain ⟨π₁, π₂, h1, h2⟩ := exists_wreathL hr
    exact ⟨π₁, π₂, by simp [AxisVal.act, h1], by simp [AxisVal.act, h2]⟩

private def rowAxis {α β : Type} (x : EdgeCoord α β) : AxisVal α β :=
  match x.1.1 with | 0 | 1 => .full x.2.1 | 2 => .none | _ => .bd x.2.1.1
private def colAxis {α β : Type} (x : EdgeCoord α β) : AxisVal β α :=
  match x.1.1 with | 0 => .full x.2.2.swap | 1 => .none | 2 => .full x.2.1.swap | _ => .bd x.2.1.2
private def symAxis {α β : Type} (x : EdgeCoord α β) : AxisVal (α × β) (Fin 1) :=
  match x.1.1 with | 0 => .none | _ => .bd x.2.2

private lemma colCoordRel_eq_rowCoordRel_swap {α β : Type} [DecidableEq α] [DecidableEq β]
    (u v : α × β) : colCoordRel u v = rowCoordRel u.swap v.swap := rfl

private lemma boxCoordRel_eq_iff {α β : Type} [DecidableEq α] [DecidableEq β]
    (p q p' q' : α × β) : boxCoordRel p q = boxCoordRel p' q' ↔
      eqBit p.1 q.1 = eqBit p'.1 q'.1 ∧ eqBit p.2 q.2 = eqBit p'.2 q'.2 := by
  have := (eqBit p.1 q.1).2; have := (eqBit p.2 q.2).2
  have := (eqBit p'.1 q'.1).2; have := (eqBit p'.2 q'.2).2
  simp only [boxCoordRel_def, Fin.ext_iff]; omega

private lemma coordRelCode_eq_iff_axes {α β : Type} [DecidableEq α] [DecidableEq β]
    (x y x' y' : EdgeCoord α β) :
    coordRelCode x y = coordRelCode x' y' ↔ x.1 = x'.1 ∧ y.1 = y'.1 ∧
      (rowAxis x).rel (rowAxis y) = (rowAxis x').rel (rowAxis y') ∧
      (colAxis x).rel (colAxis y) = (colAxis x').rel (colAxis y') ∧
      (symAxis x).rel (symAxis y) = (symAxis x').rel (symAxis y') := by
  have fin23 {a b : Fin 2} : (⟨a.1, by omega⟩ : Fin 3) = ⟨b.1, by omega⟩ ↔ a = b :=
    ⟨fun h ↦ Fin.ext (Fin.mk.inj h), fun h ↦ by subst h; rfl⟩
  rcases x with ⟨t₁, u₁, v₁⟩; rcases y with ⟨t₂, u₂, v₂⟩
  rcases x' with ⟨t₁', u₁', v₁'⟩; rcases y' with ⟨t₂', u₂', v₂'⟩
  by_cases hxy : t₁ = t₁' ∧ t₂ = t₂'
  · rcases hxy with ⟨rfl, rfl⟩
    fin_cases t₁ <;> fin_cases t₂ <;> simp only [coordRelCode_def] <;>
      dsimp only [rowAxis, colAxis, symAxis, AxisVal.rel, colCoordRel_eq_rowCoordRel_swap] <;>
      simp only [true_and, Prod.fst_swap, fin23, boxCoordRel_eq_iff, RelCode.rc_rc.injEq,
        RelCode.rc_rs.injEq, RelCode.rs_rc.injEq, RelCode.rs_rs.injEq, RelCode.rc_cs.injEq,
        RelCode.cs_rc.injEq, RelCode.rs_cs.injEq, RelCode.cs_rs.injEq, RelCode.cs_cs.injEq,
        RelCode.rc_bs.injEq, RelCode.bs_rc.injEq, RelCode.rs_bs.injEq, RelCode.bs_rs.injEq,
        RelCode.cs_bs.injEq, RelCode.bs_cs.injEq, RelCode.bs_bs.injEq] <;> tauto
  · refine ⟨fun hc ↦ False.elim (hxy ?_), fun ⟨h1, h2, _⟩ ↦ False.elim (hxy ⟨h1, h2⟩)⟩
    fin_cases t₁ <;> fin_cases t₂ <;> fin_cases t₁' <;> fin_cases t₂' <;>
      first | exact ⟨rfl, rfl⟩ | nomatch hc

/-- The Sudoku symmetry group $\Gamma_{hw} = (\mathrm{Sym}_h \wr \mathrm{Sym}_w) \times
(\mathrm{Sym}_w \wr \mathrm{Sym}_h) \times \mathrm{Sym}_n$ (`arXiv:2310.15279v3`).
-/
@[ext]
structure SudokuSymGroup (h w : ℕ) where
  /-- Wreath product $\mathrm{Sym}_h \wr \mathrm{Sym}_w$ acting on rows and row bundles. -/
  rowAct : TauCeti.WreathProduct (Equiv.Perm (Fin h)) (Fin w)
  /-- Wreath product $\mathrm{Sym}_w \wr \mathrm{Sym}_h$ acting on columns and column bundles. -/
  colAct : TauCeti.WreathProduct (Equiv.Perm (Fin w)) (Fin h)
  /-- Symmetric group $\mathrm{Sym}_n$ acting on symbols. -/
  symAct : Equiv.Perm (Fin (h * w))

/-- Componentwise product group structure on `SudokuSymGroup h w`. -/
instance (h w : ℕ) : Group (SudokuSymGroup h w) where
  one := ⟨1, 1, 1⟩
  mul g₁ g₂ := ⟨g₁.rowAct * g₂.rowAct, g₁.colAct * g₂.colAct, g₁.symAct * g₂.symAct⟩
  inv g := ⟨g.rowAct⁻¹, g.colAct⁻¹, g.symAct⁻¹⟩
  mul_assoc _ _ _ := SudokuSymGroup.ext (mul_assoc _ _ _) (mul_assoc _ _ _) (mul_assoc _ _ _)
  one_mul _ := SudokuSymGroup.ext (one_mul _) (one_mul _) (one_mul _)
  mul_one _ := SudokuSymGroup.ext (mul_one _) (mul_one _) (mul_one _)
  inv_mul_cancel _ := SudokuSymGroup.ext (inv_mul_cancel _) (inv_mul_cancel _) (inv_mul_cancel _)

@[simp] lemma SudokuSymGroup.one_symAct (h w : ℕ) : (1 : SudokuSymGroup h w).symAct = 1 := rfl
@[simp] lemma SudokuSymGroup.mul_symAct {h w : ℕ} (g₁ g₂ : SudokuSymGroup h w) :
    (g₁ * g₂).symAct = g₁.symAct * g₂.symAct := rfl
@[simp] lemma SudokuSymGroup.inv_symAct {h w : ℕ} (g : SudokuSymGroup h w) :
    g⁻¹.symAct = g.symAct⁻¹ := rfl

private def colWreathEquiv (h w : ℕ) : Fin (h * w) ≃ Fin h × Fin w :=
  (colProdEquiv h w).trans (Equiv.prodComm (Fin w) (Fin h))

/-- Row-permutation homomorphism induced by the $\mathrm{Sym}_h \wr \mathrm{Sym}_w$ factor. -/
def SudokuSymGroup.rowToPerm (h w : ℕ) : SudokuSymGroup h w →* Equiv.Perm (Fin (h * w)) :=
  ((boxProdEquiv h w).symm.permCongrHom.toMonoidHom.comp
    (TauCeti.WreathProduct.imprimitiveToPerm (Equiv.Perm (Fin h)) (Fin w) (Fin h))).comp
    { toFun := fun g ↦ g.rowAct, map_one' := rfl, map_mul' := fun _ _ ↦ rfl }

/-- Column-permutation homomorphism induced by the $\mathrm{Sym}_w \wr \mathrm{Sym}_h$ factor. -/
def SudokuSymGroup.colToPerm (h w : ℕ) : SudokuSymGroup h w →* Equiv.Perm (Fin (h * w)) :=
  ((colWreathEquiv h w).symm.permCongrHom.toMonoidHom.comp
    (TauCeti.WreathProduct.imprimitiveToPerm (Equiv.Perm (Fin w)) (Fin h) (Fin w))).comp
    { toFun := fun g ↦ g.colAct, map_one' := rfl, map_mul' := fun _ _ ↦ rfl }

/-- Box-permutation homomorphism induced by the top factors $\mathrm{Sym}_w \times \mathrm{Sym}_h$.
-/
def SudokuSymGroup.boxToPerm (h w : ℕ) : SudokuSymGroup h w →* Equiv.Perm (Fin (h * w)) :=
  (boxProdEquiv h w).symm.permCongrHom.toMonoidHom.comp
    { toFun := fun g ↦ g.rowAct.right.prodCongr g.colAct.right
      map_one' := by ext ⟨p, q⟩ <;> rfl
      map_mul' := fun _ _ ↦ by ext ⟨p, q⟩ <;> rfl }

private lemma boxProdEquiv_rowToPerm {h w : ℕ} (g : SudokuSymGroup h w) (i : Fin (h * w)) :
    boxProdEquiv h w (SudokuSymGroup.rowToPerm h w g i) =
      wreathL g.rowAct.right (fun p ↦ g.rowAct.left (g.rowAct.right p)) (boxProdEquiv h w i) := by
  simp [SudokuSymGroup.rowToPerm, Equiv.permCongrHom_coe, wreathL]

private lemma colProdEquiv_colToPerm {h w : ℕ} (g : SudokuSymGroup h w) (j : Fin (h * w)) :
    colProdEquiv h w (SudokuSymGroup.colToPerm h w g j) =
      wreathR (fun q ↦ g.colAct.left (g.colAct.right q)) g.colAct.right (colProdEquiv h w j) := by
  simp [SudokuSymGroup.colToPerm, colWreathEquiv, Equiv.permCongrHom_coe, wreathR, wreathL]

private lemma boxProdEquiv_boxToPerm {h w : ℕ} (g : SudokuSymGroup h w) (ℓ : Fin (h * w)) :
    boxProdEquiv h w (SudokuSymGroup.boxToPerm h w g ℓ) =
      (g.rowAct.right (boxProdEquiv h w ℓ).1, g.colAct.right (boxProdEquiv h w ℓ).2) := by
  simp [SudokuSymGroup.boxToPerm, Equiv.permCongrHom_coe]; rfl

/-- `SudokuSymGroup.rowToPerm` acts on row-bundle indices via `g.rowAct.right`. -/
@[simp] theorem SudokuSymGroup.rowBundle_rowToPerm {h w : ℕ} (g : SudokuSymGroup h w)
    (i : Fin (h * w)) :
    rowBundle (SudokuSymGroup.rowToPerm h w g i) = g.rowAct.right (rowBundle i) := by
  have hrb (x : Fin (h * w)) : rowBundle x = (boxProdEquiv h w x).1 := by
    rw [boxProdEquiv_apply]; ext; simp [val_boxRowBundle, val_rowBundle]
  rw [hrb, boxProdEquiv_rowToPerm, wreathL, Equiv.coe_fn_mk, ← hrb]

/-- `SudokuSymGroup.colToPerm` acts on column-bundle indices via `g.colAct.right`. -/
@[simp] theorem SudokuSymGroup.colBundle_colToPerm {h w : ℕ} (g : SudokuSymGroup h w)
    (j : Fin (h * w)) :
    colBundle (SudokuSymGroup.colToPerm h w g j) = g.colAct.right (colBundle j) := by
  change (colProdEquiv h w (SudokuSymGroup.colToPerm h w g j)).2 = _
  rw [colProdEquiv_colToPerm, wreathR]; simp [wreathL, colProdEquiv_snd]

/-- `SudokuSymGroup.boxToPerm` acts on box row-bundle indices via `g.rowAct.right`. -/
@[simp] theorem SudokuSymGroup.boxRowBundle_boxToPerm {h w : ℕ} (g : SudokuSymGroup h w)
    (ℓ : Fin (h * w)) :
    boxRowBundle (SudokuSymGroup.boxToPerm h w g ℓ) = g.rowAct.right (boxRowBundle ℓ) := by
  rw [show boxRowBundle (SudokuSymGroup.boxToPerm h w g ℓ) =
      (boxProdEquiv h w (SudokuSymGroup.boxToPerm h w g ℓ)).1 from
    (congrArg Prod.fst (boxProdEquiv_apply h w _)).symm, boxProdEquiv_boxToPerm]; rfl

/-- `SudokuSymGroup.boxToPerm` acts on box column-bundle indices via `g.colAct.right`. -/
@[simp] theorem SudokuSymGroup.boxColBundle_boxToPerm {h w : ℕ} (g : SudokuSymGroup h w)
    (ℓ : Fin (h * w)) :
    boxColBundle (SudokuSymGroup.boxToPerm h w g ℓ) = g.colAct.right (boxColBundle ℓ) := by
  rw [show boxColBundle (SudokuSymGroup.boxToPerm h w g ℓ) =
      (boxProdEquiv h w (SudokuSymGroup.boxToPerm h w g ℓ)).2 from
    (congrArg Prod.snd (boxProdEquiv_apply h w _)).symm, boxProdEquiv_boxToPerm]; rfl

/-- Compatibility of the row and column symmetry homomorphisms with rectangular boxes. -/
theorem SudokuSymGroup.sudokuBox_rowToPerm_colToPerm {h w : ℕ} (g : SudokuSymGroup h w)
    (i j : Fin (h * w)) :
    sudokuBox (SudokuSymGroup.rowToPerm h w g i) (SudokuSymGroup.colToPerm h w g j) =
      SudokuSymGroup.boxToPerm h w g (sudokuBox i j) := by rw [sudokuBox_eq_iff]; simp

private def vertexFun {h w : ℕ} (g : SudokuSymGroup h w) : SudokuVertex h w → SudokuVertex h w
  | .row i => .row (SudokuSymGroup.rowToPerm h w g i)
  | .col j => .col (SudokuSymGroup.colToPerm h w g j)
  | .box ℓ => .box (SudokuSymGroup.boxToPerm h w g ℓ) | .sym k => .sym (g.symAct k)

/-- Permutation representation of $\Gamma_{hw}$ on `SudokuVertex h w`. -/
def SudokuSymGroup.vertexToPerm (h w : ℕ) :
    SudokuSymGroup h w →* Equiv.Perm (SudokuVertex h w) where
  toFun g :=
    { toFun := vertexFun g, invFun := vertexFun g⁻¹
      left_inv v := by cases v <;> simp [vertexFun, map_inv]
      right_inv v := by cases v <;> simp [vertexFun, map_inv] }
  map_one' := by ext v; cases v <;> simp [vertexFun]
  map_mul' g₁ g₂ := by ext v; cases v <;> simp [vertexFun, map_mul]

/-- Left group action of `SudokuSymGroup h w` on `SudokuVertex h w` via `vertexToPerm`. -/
instance (h w : ℕ) : MulAction (SudokuSymGroup h w) (SudokuVertex h w) :=
  MulAction.compHom (SudokuVertex h w) (SudokuSymGroup.vertexToPerm h w)

@[simp] lemma SudokuSymGroup.smul_row {h w : ℕ} (g : SudokuSymGroup h w) (i : Fin (h * w)) :
    g • SudokuVertex.row i = .row (SudokuSymGroup.rowToPerm h w g i) := by rfl
@[simp] lemma SudokuSymGroup.smul_col {h w : ℕ} (g : SudokuSymGroup h w) (j : Fin (h * w)) :
    g • SudokuVertex.col j = .col (SudokuSymGroup.colToPerm h w g j) := by rfl
@[simp] lemma SudokuSymGroup.smul_box {h w : ℕ} (g : SudokuSymGroup h w) (ℓ : Fin (h * w)) :
    g • SudokuVertex.box ℓ = .box (SudokuSymGroup.boxToPerm h w g ℓ) := by rfl
@[simp] lemma SudokuSymGroup.smul_sym {h w : ℕ} (g : SudokuSymGroup h w) (k : Fin (h * w)) :
    g • SudokuVertex.sym k = .sym (g.symAct k) := by rfl

/-- Group homomorphism $\Gamma_{hw} \to \mathrm{Aut}(G_{hw})$ embedding `SudokuSymGroup h w` into
the automorphism group `(sudokuHostGraph h w) ≃g (sudokuHostGraph h w)`. -/
def SudokuSymGroup.toHostAut (h w : ℕ) :
    SudokuSymGroup h w →* (sudokuHostGraph h w) ≃g (sudokuHostGraph h w) where
  toFun g :=
    { toEquiv := SudokuSymGroup.vertexToPerm h w g
      map_rel_iff' {u v} := by cases u <;> cases v <;> rfl }
  map_one' := RelIso.ext fun v ↦ by simp [map_one]
  map_mul' _ _ := RelIso.ext fun _ ↦ by simp [map_mul]

@[simp] lemma SudokuSymGroup.toHostAut_apply {h w : ℕ} (g : SudokuSymGroup h w)
    (v : SudokuVertex h w) : SudokuSymGroup.toHostAut h w g v = g • v := by rfl

/-- For $h, w \ge 1$, `SudokuSymGroup.toHostAut` is injective
($\Gamma_{hw} \le \mathrm{Aut}(G_{hw})$). -/
theorem SudokuSymGroup.toHostAut_injective {h w : ℕ} (hh : 1 ≤ h) (hw : 1 ≤ w) :
    Function.Injective (SudokuSymGroup.toHostAut h w) := by
  intro g₁ g₂ heq
  have hv : ∀ v, g₁ • v = g₂ • v := fun v ↦ congrArg (fun φ ↦ φ v) heq
  have : Nonempty (Fin h) := ⟨⟨0, hh⟩⟩; have : Nonempty (Fin w) := ⟨⟨0, hw⟩⟩
  exact SudokuSymGroup.ext
    (TauCeti.WreathProduct.imprimitiveToPerm_injective (Equiv.Perm (Fin h)) (Fin w) (Fin h)
      ((boxProdEquiv h w).symm.permCongrHom.injective
        (Equiv.ext fun i ↦ SudokuVertex.row.inj (hv (.row i)))))
    (TauCeti.WreathProduct.imprimitiveToPerm_injective (Equiv.Perm (Fin w)) (Fin h) (Fin w)
      ((colWreathEquiv h w).symm.permCongrHom.injective
        (Equiv.ext fun j ↦ SudokuVertex.col.inj (hv (.col j)))))
    (Equiv.ext fun k ↦ SudokuVertex.sym.inj (hv (.sym k)))

private def edgeFun {h w : ℕ} (g : SudokuSymGroup h w) : SudokuEdge h w → SudokuEdge h w
  | .rc i j => .rc (SudokuSymGroup.rowToPerm h w g i) (SudokuSymGroup.colToPerm h w g j)
  | .rs i k => .rs (SudokuSymGroup.rowToPerm h w g i) (g.symAct k)
  | .cs j k => .cs (SudokuSymGroup.colToPerm h w g j) (g.symAct k)
  | .bs ℓ k => .bs (SudokuSymGroup.boxToPerm h w g ℓ) (g.symAct k)

/-- Permutation representation of $\Gamma_{hw}$ on `SudokuEdge h w`. -/
def SudokuSymGroup.edgeToPerm (h w : ℕ) : SudokuSymGroup h w →* Equiv.Perm (SudokuEdge h w) where
  toFun g :=
    { toFun := edgeFun g, invFun := edgeFun g⁻¹
      left_inv e := by cases e <;> simp [edgeFun, map_inv]
      right_inv e := by cases e <;> simp [edgeFun, map_inv] }
  map_one' := by ext e; cases e <;> simp [edgeFun]
  map_mul' g₁ g₂ := by ext e; cases e <;> simp [edgeFun, map_mul]

/-- Left group action of `SudokuSymGroup h w` on `SudokuEdge h w` via `edgeToPerm`. -/
instance (h w : ℕ) : MulAction (SudokuSymGroup h w) (SudokuEdge h w) :=
  MulAction.compHom (SudokuEdge h w) (SudokuSymGroup.edgeToPerm h w)

@[simp] lemma SudokuSymGroup.smul_rc {h w : ℕ} (g : SudokuSymGroup h w) (i j : Fin (h * w)) :
    g • SudokuEdge.rc i j =
      .rc (SudokuSymGroup.rowToPerm h w g i) (SudokuSymGroup.colToPerm h w g j) := by rfl
@[simp] lemma SudokuSymGroup.smul_rs {h w : ℕ} (g : SudokuSymGroup h w) (i k : Fin (h * w)) :
    g • SudokuEdge.rs i k = .rs (SudokuSymGroup.rowToPerm h w g i) (g.symAct k) := by rfl
@[simp] lemma SudokuSymGroup.smul_cs {h w : ℕ} (g : SudokuSymGroup h w) (j k : Fin (h * w)) :
    g • SudokuEdge.cs j k = .cs (SudokuSymGroup.colToPerm h w g j) (g.symAct k) := by rfl
@[simp] lemma SudokuSymGroup.smul_bs {h w : ℕ} (g : SudokuSymGroup h w) (ℓ k : Fin (h * w)) :
    g • SudokuEdge.bs ℓ k = .bs (SudokuSymGroup.boxToPerm h w g ℓ) (g.symAct k) := by rfl

/-- Equivariance of `sudokuEdgeEquiv` under the edge and host-graph actions of `SudokuSymGroup h w`.
-/
theorem SudokuSymGroup.sudokuEdgeEquiv_smul {h w : ℕ} (g : SudokuSymGroup h w)
    (e : SudokuEdge h w) : sudokuEdgeEquiv h w (g • e) =
      SimpleGraph.Iso.mapEdgeSet (SudokuSymGroup.toHostAut h w g) (sudokuEdgeEquiv h w e) := by
  apply Subtype.ext
  cases e <;> simp [val_sudokuEdgeEquiv, Sym2.map_mk]

private lemma SudokuSymGroup.axes_smul {h w : ℕ} (g : SudokuSymGroup h w) (e : SudokuEdge h w) :
    let x := edgeCoordEquiv h w e; let x' := edgeCoordEquiv h w (g • e)
    x'.1 = x.1 ∧
    rowAxis x' = (rowAxis x).act g.rowAct.right (fun p ↦ g.rowAct.left (g.rowAct.right p)) ∧
    colAxis x' = (colAxis x).act g.colAct.right (fun q ↦ g.colAct.left (g.colAct.right q)) ∧
    symAxis x' = (symAxis x).act ((boxProdEquiv h w).permCongr g.symAct) (fun _ ↦ 1) := by
  cases e <;> simp [rowAxis, colAxis, symAxis, AxisVal.act, boxProdEquiv_rowToPerm,
    colProdEquiv_colToPerm, boxProdEquiv_boxToPerm, wreathL, wreathR, Equiv.permCongr_apply]

/-- The action of `SudokuSymGroup h w` on `SudokuEdge h w` preserves every relation `edgeRelIdx`. -/
@[simp] theorem edgeRelIdx_smul {h w : ℕ} (g : SudokuSymGroup h w) (e₁ e₂ : SudokuEdge h w) :
    edgeRelIdx (g • e₁) (g • e₂) = edgeRelIdx e₁ e₂ := by
  rw [edgeRelIdx_eq_coord, edgeRelIdx_eq_coord]; congr 1; rw [coordRelCode_eq_iff_axes]
  obtain ⟨h1, hr1, hc1, hs1⟩ := g.axes_smul e₁; obtain ⟨h2, hr2, hc2, hs2⟩ := g.axes_smul e₂
  exact ⟨h1, h2, by rw [hr1, hr2, AxisVal.rel_act], by rw [hc1, hc2, AxisVal.rel_act],
    by rw [hs1, hs2, AxisVal.rel_act]⟩

/-- Any two pairs of Sudoku edges sharing the same relation index lie in the same 2-orbit of
`SudokuSymGroup h w`. -/
theorem exists_sudokuSym {h w : ℕ} {e₁ e₂ e₁' e₂' : SudokuEdge h w}
    (hc : edgeRelIdx e₁ e₂ = edgeRelIdx e₁' e₂') :
    ∃ g : SudokuSymGroup h w, g • e₁ = e₁' ∧ g • e₂ = e₂' := by
  let x := edgeCoordEquiv h w e₁; let y := edgeCoordEquiv h w e₂
  let x' := edgeCoordEquiv h w e₁'; let y' := edgeCoordEquiv h w e₂'
  have hcode : coordRelCode x y = coordRelCode x' y' :=
    ((edgeRelIdx_eq_iff_coord e₁ e₂ _).mp rfl).trans
      ((edgeRelIdx_eq_iff_coord e₁' e₂' _).mp hc.symm).symm
  rw [coordRelCode_eq_iff_axes] at hcode; rcases hcode with ⟨hx1, hy1, hr, hcl, hs⟩
  have kind_eq {a b : EdgeCoord (Fin w) (Fin h)} (hab : a.1 = b.1) :
      (rowAxis a).kind = (rowAxis b).kind ∧ (colAxis a).kind = (colAxis b).kind ∧
      (symAxis a).kind = (symAxis b).kind := by
    rcases a with ⟨ta, _, _⟩; rcases b with ⟨tb, _, _⟩; subst hab
    fin_cases ta <;> simp [rowAxis, colAxis, symAxis, AxisVal.kind]
  obtain ⟨π_rb, π_rin, rx, ry⟩ := exists_axis_sym (kind_eq hx1).1 (kind_eq hy1).1 hr
  obtain ⟨π_cb, π_cin, cx, cy⟩ := exists_axis_sym (kind_eq hx1).2.1 (kind_eq hy1).2.1 hcl
  obtain ⟨π_s, π_u, sx, sy⟩ := exists_axis_sym (kind_eq hx1).2.2 (kind_eq hy1).2.2 hs
  have axes_inj {a b : EdgeCoord (Fin w) (Fin h)} (h1 : a.1 = b.1) (hr' : rowAxis a = rowAxis b)
      (hc' : colAxis a = colAxis b) (hs' : symAxis a = symAxis b) : a = b := by
    rcases a with ⟨ta, ⟨_, _⟩, ⟨_, _⟩⟩; rcases b with ⟨tb, ⟨_, _⟩, ⟨_, _⟩⟩
    subst h1; fin_cases ta <;> dsimp [rowAxis, colAxis, symAxis] at hr' hc' hs' <;>
      simp only [AxisVal.full.injEq, AxisVal.bd.injEq, Prod.mk.injEq] at hr' hc' hs' <;>
      (simp only [Prod.mk.injEq]; tauto)
  have hsym_u (u : EdgeCoord (Fin w) (Fin h)) :
      (symAxis u).act π_s (fun _ ↦ 1) = (symAxis u).act π_s π_u := by
    rcases u with ⟨tu, _, _⟩; fin_cases tu <;> rfl
  let g : SudokuSymGroup h w :=
    ⟨⟨fun p ↦ π_rin (π_rb.symm p), π_rb⟩, ⟨fun q ↦ π_cin (π_cb.symm q), π_cb⟩,
      (boxProdEquiv h w).symm.permCongr π_s⟩
  obtain ⟨ax1, axr, axc, axs⟩ := g.axes_smul e₁; obtain ⟨ay1, ayr, ayc, ays⟩ := g.axes_smul e₂
  have hrow : (fun p ↦ g.rowAct.left (g.rowAct.right p)) = π_rin := by ext p; simp [g]
  have hcol : (fun q ↦ g.colAct.left (g.colAct.right q)) = π_cin := by ext q; simp [g]
  have hsym : (boxProdEquiv h w).permCongr g.symAct = π_s := by ext ⟨p, q⟩ <;> simp [g]
  rw [hrow] at axr ayr; rw [hcol] at axc ayc; rw [hsym] at axs ays
  exact ⟨g, (edgeCoordEquiv h w).injective (axes_inj (ax1.trans hx1) (axr.trans rx) (axc.trans cx)
    (axs.trans ((hsym_u x).trans sx))), (edgeCoordEquiv h w).injective (axes_inj (ay1.trans hy1)
    (ayr.trans ry) (ayc.trans cy) (ays.trans ((hsym_u y).trans sy)))⟩

/-- Structure constant $p_{ij}^k$ of the Sudoku edge coherent configuration. -/
noncomputable def edgeStructureConst (h w : ℕ) (i j k : Fin 69) : ℕ :=
  @dite _ (edgeRel h w k).Nonempty (Classical.dec _)
    (fun hne ↦ ((Finset.univ : Finset (SudokuEdge h w)).filter
      (fun y ↦ edgeRelIdx hne.some.1 y = i ∧ edgeRelIdx y hne.some.2 = j)).card)
    (fun _ ↦ 0)

/-- Fiber cardinality characterization of `edgeStructureConst h w i j k` for any `(x, z)` in
relation `k`. -/
theorem edgeStructureConst_eq_card_of_mem {h w : ℕ} {i j k : Fin 69} {x z : SudokuEdge h w}
    (hxz : edgeRelIdx x z = k) :
    ((Finset.univ : Finset (SudokuEdge h w)).filter
      (fun y ↦ edgeRelIdx x y = i ∧ edgeRelIdx y z = j)).card = edgeStructureConst h w i j k := by
  have hne : (edgeRel h w k).Nonempty := ⟨(x, z), mem_edgeRel_iff.mpr hxz⟩
  simp only [edgeStructureConst, hne, ↓reduceDIte]
  obtain ⟨g, hx, hz⟩ := exists_sudokuSym (hxz.trans (mem_edgeRel_iff.mp hne.some_mem).symm)
  rw [card_filter_equiv (SudokuSymGroup.edgeToPerm h w g)]
  refine card_filter_congr fun y' ↦ ?_
  have hsmul : ∀ u : SudokuEdge h w, (SudokuSymGroup.edgeToPerm h w g).symm u = g⁻¹ • u :=
    fun _ ↦ rfl
  rw [← edgeRelIdx_smul g x _, ← edgeRelIdx_smul g _ z, hsmul,
    show g • x = hne.some.1 from hx, show g • z = hne.some.2 from hz, smul_inv_smul]

/-- Product decomposition $A_i A_j = \sum_k p_{ij}^k A_k$ in the Sudoku adjacency algebra. -/
theorem edgeRelAdj_mul_eq_sum_structureConst (h w : ℕ) (i j : Fin 69) :
    edgeRelAdj h w i * edgeRelAdj h w j =
      ∑ k : Fin 69, (edgeStructureConst h w i j k : ℝ) • edgeRelAdj h w k := by
  ext x z; rw [Matrix.mul_apply, Matrix.sum_apply, Finset.sum_eq_single (edgeRelIdx x z)]
  · simp only [Matrix.smul_apply, edgeRelAdj_apply, ↓reduceIte, smul_eq_mul, mul_one,
      ← edgeStructureConst_eq_card_of_mem rfl, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hi : edgeRelIdx x y = i <;> by_cases hj : edgeRelIdx y z = j <;> simp [hi, hj]
  · simp +contextual [edgeRelAdj_apply, Ne.symm]
  · exact fun habs ↦ False.elim (habs (Finset.mem_univ _))

private def RelCode.swap : RelCode → RelCode
  | .rc_rc a b => .rc_rc a b | .rc_rs a => .rs_rc a | .rs_rc a => .rc_rs a
  | .rs_rs a s => .rs_rs a s | .rc_cs b => .cs_rc b | .cs_rc b => .rc_cs b
  | .rs_cs s => .cs_rs s | .cs_rs s => .rs_cs s | .cs_cs b s => .cs_cs b s
  | .rc_bs b => .bs_rc b | .bs_rc b => .rc_bs b | .rs_bs u s => .bs_rs u s
  | .bs_rs u s => .rs_bs u s | .cs_bs v s => .bs_cs v s | .bs_cs v s => .cs_bs v s
  | .bs_bs b s => .bs_bs b s

/-- Transpose index map $r \mapsto r^\top$ on `Fin 69` satisfying $(A_r)^\top = A_{r^\top}$. -/
def edgeRelTranspose (r : Fin 69) : Fin 69 := (RelCode.ofFin r).swap.toFin

private lemma edgeRelIdx_swap {h w : ℕ} (e₁ e₂ : SudokuEdge h w) :
    edgeRelIdx e₂ e₁ = edgeRelTranspose (edgeRelIdx e₁ e₂) := by
  rw [edgeRelIdx_eq_coord e₁ e₂, edgeRelTranspose, RelCode.ofFin_toFin, edgeRelIdx_eq_coord]
  congr 1; rcases edgeCoordEquiv h w e₁ with ⟨t₁, _, _⟩; rcases edgeCoordEquiv h w e₂ with ⟨t₂, _,
    _⟩
  fin_cases t₁ <;> fin_cases t₂ <;> simp [coordRelCode_def, RelCode.swap, rowCoordRel_def,
    colCoordRel_def, boxCoordRel_def, eqBit_symm]

/-- Transposing `edgeRelAdj h w r` yields `edgeRelAdj h w (edgeRelTranspose r)`. -/
@[simp] theorem transpose_edgeRelAdj (h w : ℕ) (r : Fin 69) :
    (edgeRelAdj h w r)ᵀ = edgeRelAdj h w (edgeRelTranspose r) := by
  have hinv : ∀ r', edgeRelTranspose (edgeRelTranspose r') = r' := by decide
  ext e₁ e₂; simp only [Matrix.transpose_apply, edgeRelAdj_apply, edgeRelIdx_swap e₁ e₂]
  simp [show (edgeRelTranspose (edgeRelIdx e₁ e₂) = r) ↔ edgeRelIdx e₁ e₂ = edgeRelTranspose r from
    ⟨fun h ↦ by rw [← h, hinv], fun h ↦ by rw [h, hinv]⟩]

private lemma edgeRelIdx_mem_diag_iff {h w : ℕ} (e₁ e₂ : SudokuEdge h w) :
    edgeRelIdx e₁ e₂ ∈ ({0, 15, 31, 61} : Finset (Fin 69)) ↔ e₁ = e₂ := by
  cases e₁ <;> cases e₂ <;> simp only [edgeRelIdx_rc_rc, edgeRelIdx_rc_rs, edgeRelIdx_rs_rc,
    edgeRelIdx_rs_rs, edgeRelIdx_rc_cs, edgeRelIdx_cs_rc, edgeRelIdx_rs_cs, edgeRelIdx_cs_rs,
    edgeRelIdx_cs_cs, edgeRelIdx_rc_bs, edgeRelIdx_bs_rc, edgeRelIdx_rs_bs, edgeRelIdx_bs_rs,
    edgeRelIdx_cs_bs, edgeRelIdx_bs_cs, edgeRelIdx_bs_bs, rowRel_def, colRel_def, boxRel_def,
    eqBit_def, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, SudokuEdge.rc.injEq,
    SudokuEdge.rs.injEq, SudokuEdge.cs.injEq, SudokuEdge.bs.injEq, reduceCtorEq] <;>
    repeat split_ifs <;> first | omega | tauto

/-- Decomposition $I = A_1 + A_{16} + A_{32} + A_{62}$ of the identity matrix into the four
diagonal edge relations (`0`, `15`, `31`, `61`). -/
theorem one_eq_sum_diag_edgeRelAdj (h w : ℕ) :
    (1 : Matrix (SudokuEdge h w) (SudokuEdge h w) ℝ) =
      edgeRelAdj h w 0 + edgeRelAdj h w 15 + edgeRelAdj h w 31 + edgeRelAdj h w 61 := by
  ext e₁ e₂; by_cases h : e₁ = e₂
  · subst h; cases e₁ <;> simp [edgeRelAdj_apply, rowRel_def, colRel_def, boxRel_def, eqBit_def]
  · have hmem := mt (edgeRelIdx_mem_diag_iff e₁ e₂).mp h
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hmem
    simp [Matrix.one_apply_ne h, edgeRelAdj_apply, hmem.1, hmem.2.1, hmem.2.2.1, hmem.2.2.2]

/-- Every 2-orbit of `SudokuSymGroup h w` on `SudokuEdge h w × SudokuEdge h w` equals the
relation `edgeRel h w (edgeRelIdx p.1 p.2)`. -/
theorem orbit_eq_edgeRel_edgeRelIdx {h w : ℕ} (p : SudokuEdge h w × SudokuEdge h w) :
    MulAction.orbit (SudokuSymGroup h w) p = edgeRel h w (edgeRelIdx p.1 p.2) := by
  ext q; simp only [MulAction.mem_orbit_iff, mem_edgeRel_iff]
  exact ⟨by rintro ⟨g, rfl⟩; exact edgeRelIdx_smul g p.1 p.2,
    fun hq ↦ let ⟨g, h1, h2⟩ := exists_sudokuSym hq.symm; ⟨g, Prod.ext h1 h2⟩⟩

/-- Every 2-orbit of `SudokuSymGroup h w` on `SudokuEdge h w × SudokuEdge h w` is one of the 69
relations `edgeRel h w r`. -/
theorem orbit_eq_edgeRel {h w : ℕ} (p : SudokuEdge h w × SudokuEdge h w) :
    ∃ r : Fin 69, MulAction.orbit (SudokuSymGroup h w) p = edgeRel h w r :=
  ⟨edgeRelIdx p.1 p.2, orbit_eq_edgeRel_edgeRelIdx p⟩

/-- For $h, w \ge 2$, each relation $R_{r.1 + 1}$ is a 2-orbit of `SudokuSymGroup h w` on
`SudokuEdge h w × SudokuEdge h w`. -/
theorem edgeRel_eq_orbit {h w : ℕ} (hh : 2 ≤ h) (hw : 2 ≤ w) (r : Fin 69) :
    ∃ p : SudokuEdge h w × SudokuEdge h w,
      edgeRel h w r = MulAction.orbit (SudokuSymGroup h w) p :=
  let ⟨p, hp⟩ := edgeRel_nonempty hh hw r
  ⟨p, by rw [orbit_eq_edgeRel_edgeRelIdx p, mem_edgeRel_iff.mp hp]⟩

/-- For $h, w \ge 2$, the 69 relations `edgeRel h w` coincide with the set of 2-orbits of
`SudokuSymGroup h w` acting on `SudokuEdge h w × SudokuEdge h w`. -/
theorem range_edgeRel_eq_range_orbit {h w : ℕ} (hh : 2 ≤ h) (hw : 2 ≤ w) :
    Set.range (edgeRel h w) =
      Set.range (MulAction.orbit (SudokuSymGroup h w) :
        SudokuEdge h w × SudokuEdge h w → Set (SudokuEdge h w × SudokuEdge h w)) := by
  ext s; simp only [Set.mem_range]
  exact ⟨fun ⟨r, hr⟩ ↦ let ⟨p, hp⟩ := edgeRel_eq_orbit hh hw r; ⟨p, hr ▸ hp.symm⟩,
    fun ⟨p, hp⟩ ↦ let ⟨r, hr⟩ := orbit_eq_edgeRel p; ⟨r, hp ▸ hr.symm⟩⟩

/-- For $h, w \ge 2$, the 69 edge relations `edgeRel h w r` are pairwise distinct. -/
theorem edgeRel_injective {h w : ℕ} (hh : 2 ≤ h) (hw : 2 ≤ w) :
    Function.Injective (edgeRel h w) := fun r₁ r₂ hr ↦ by
  obtain ⟨p, hp⟩ := edgeRel_nonempty hh hw r₁
  exact (mem_edgeRel_iff.mp hp).symm.trans (mem_edgeRel_iff.mp (hr ▸ hp))

/-- Proposition 3.1 (`linear-sudoku-arxiv3.tex`, lines 615--624, 927--936): the 69 relations
$R_1, \dots, R_{69}$ (`edgeRel h w`) partition `SudokuEdge h w × SudokuEdge h w`, contain the
diagonal as the union of $\{0, 15, 31, 61\}$, are closed under transpose via `edgeRelTranspose`,
and have constant intersection numbers `edgeStructureConst h w i j k`. (Paired with
`isCoherentBasis_edgeRelAdj` and `isCoherentAlgebra_sudokuAdjacencyAlgebra` from
`PaperLib.Combinatorics.AssociationScheme.CoherentAlgebra`.) -/
theorem isCoherentConfig_edgeRel (h w : ℕ) :
    (∀ r₁ r₂ : Fin 69, r₁ ≠ r₂ → Disjoint (edgeRel h w r₁) (edgeRel h w r₂)) ∧
    (⋃ r : Fin 69, edgeRel h w r) = Set.univ ∧
    {p : SudokuEdge h w × SudokuEdge h w | p.1 = p.2} =
      ⋃ r ∈ ({0, 15, 31, 61} : Finset (Fin 69)), edgeRel h w r ∧
    (∀ r : Fin 69, Prod.swap '' edgeRel h w r = edgeRel h w (edgeRelTranspose r)) ∧
    (∀ i j k : Fin 69, ∀ x z : SudokuEdge h w, (x, z) ∈ edgeRel h w k →
      Nat.card {y : SudokuEdge h w |
        (x, y) ∈ edgeRel h w i ∧ (y, z) ∈ edgeRel h w j} =
        edgeStructureConst h w i j k) := by
  have hdisj : ∀ r₁ r₂ : Fin 69, r₁ ≠ r₂ → Disjoint (edgeRel h w r₁) (edgeRel h w r₂) :=
    fun r₁ r₂ hne ↦ Set.disjoint_left.mpr fun ⟨e₁, e₂⟩ h1 h2 ↦
      hne ((mem_edgeRel_iff.mp h1).symm.trans (mem_edgeRel_iff.mp h2))
  have huniv : (⋃ r : Fin 69, edgeRel h w r) = Set.univ :=
    Set.eq_univ_of_forall fun ⟨e₁, e₂⟩ ↦
      Set.mem_iUnion.mpr ⟨edgeRelIdx e₁ e₂, mem_edgeRel_iff.mpr rfl⟩
  have hdiag : {p : SudokuEdge h w × SudokuEdge h w | p.1 = p.2} =
      ⋃ r ∈ ({0, 15, 31, 61} : Finset (Fin 69)), edgeRel h w r := by
    ext ⟨e₁, e₂⟩
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, mem_edgeRel_iff,
      ← edgeRelIdx_mem_diag_iff e₁ e₂]
    exact ⟨fun h ↦ ⟨_, h, rfl⟩, fun ⟨_, hr, hidx⟩ ↦ hidx ▸ hr⟩
  have htrans : ∀ r : Fin 69, Prod.swap '' edgeRel h w r = edgeRel h w (edgeRelTranspose r) := by
    have hinv : ∀ r' : Fin 69, edgeRelTranspose (edgeRelTranspose r') = r' := by decide
    intro r; ext ⟨e₁, e₂⟩
    simp only [Set.mem_image, Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq, mem_edgeRel_iff]
    exact ⟨by rintro ⟨a, b, hab, rfl, rfl⟩; rw [edgeRelIdx_swap, hab],
      fun h ↦ ⟨e₂, e₁, by rw [edgeRelIdx_swap, h, hinv], rfl, rfl⟩⟩
  have hinter : ∀ i j k : Fin 69, ∀ x z : SudokuEdge h w, (x, z) ∈ edgeRel h w k →
      Nat.card {y : SudokuEdge h w |
        (x, y) ∈ edgeRel h w i ∧ (y, z) ∈ edgeRel h w j} =
        edgeStructureConst h w i j k := by
    intro i j k x z hxz
    have heq : Nat.card {y : SudokuEdge h w |
        (x, y) ∈ edgeRel h w i ∧ (y, z) ∈ edgeRel h w j} =
        Nat.card {y : SudokuEdge h w // edgeRelIdx x y = i ∧ edgeRelIdx y z = j} :=
      Nat.card_congr (Equiv.subtypeEquivRight fun y ↦ by
        simp only [Set.mem_ofPred_eq, mem_edgeRel_iff])
    rw [heq, Nat.card_eq_fintype_card, Fintype.card_subtype,
      edgeStructureConst_eq_card_of_mem (mem_edgeRel_iff.mp hxz)]
  exact ⟨hdisj, huniv, hdiag, htrans, hinter⟩

/-- The 69 relation adjacency matrices form a standard coherent basis of
`sudokuAdjacencyAlgebra`. -/
theorem isCoherentBasis_edgeRelAdj {h w : ℕ} (hh : 2 ≤ h) (hw : 2 ≤ w) :
    AssociationScheme.IsCoherentBasis (sudokuAdjacencyAlgebra h w) (edgeRelAdj h w) where
  isZeroOne r e₁ e₂ := by by_cases h : edgeRelIdx e₁ e₂ = r <;> simp [h]
  ne_zero r hr := by
    obtain ⟨⟨e₁, e₂⟩, he⟩ := edgeRel_nonempty hh hw r
    have h1 : edgeRelAdj h w r e₁ e₂ = 1 := by simp [mem_edgeRel_iff.mp he]
    rw [hr, Matrix.zero_apply] at h1; norm_num at h1
  sum_eq_allOnes := by
    ext e₁ e₂; rw [Matrix.sum_apply, AssociationScheme.allOnes_apply,
      Finset.sum_eq_single (edgeRelIdx e₁ e₂)] <;> simp +contextual [Ne.symm]
  transpose_closed r := ⟨edgeRelTranspose r, transpose_edgeRelAdj h w r⟩
  span_eq := (sudokuAdjacencyAlgebra_def h w).symm
  diag_split r := by
    by_cases hr : r ∈ ({0, 15, 31, 61} : Finset (Fin 69))
    · left; ext e₁ e₂; by_cases h : edgeRelIdx e₁ e₂ = r
      · subst r; rw [(edgeRelIdx_mem_diag_iff e₁ e₂).mp hr]; simp [Matrix.hadamard_apply]
      · simp [Matrix.hadamard_apply, h]
    · right; ext e₁ e₂; by_cases heq : e₁ = e₂
      · simp [Matrix.hadamard_apply,
          show edgeRelIdx e₁ e₂ ≠ r from fun h ↦ hr (h ▸ (edgeRelIdx_mem_diag_iff e₁ e₂).mpr heq)]
      · simp [Matrix.hadamard_apply, heq]

/-- The Sudoku adjacency algebra $\mathfrak{A}$ is a real coherent algebra for $h, w \ge 2$. -/
theorem isCoherentAlgebra_sudokuAdjacencyAlgebra {h w : ℕ} (hh : 2 ≤ h) (hw : 2 ≤ w) :
    AssociationScheme.IsCoherentAlgebra (sudokuAdjacencyAlgebra h w) := by
  refine (isCoherentBasis_edgeRelAdj hh hw).isCoherentAlgebra_of_mul_closed fun i j ↦ ?_
  rw [edgeRelAdj_mul_eq_sum_structureConst]
  exact Submodule.sum_mem _ fun k _ ↦
    Submodule.smul_mem _ _ (edgeRelAdj_mem_sudokuAdjacencyAlgebra h w k)

/-- For $h, w \ge 2$, the real dimension of `sudokuAdjacencyAlgebra h w` is `69`. -/
@[simp] theorem finrank_sudokuAdjacencyAlgebra {h w : ℕ} (hh : 2 ≤ h) (hw : 2 ≤ w) :
    Module.finrank ℝ (sudokuAdjacencyAlgebra h w) = 69 := by
  simpa using (isCoherentBasis_edgeRelAdj hh hw).finrank_eq

end Papers.arxiv_2310_15279
