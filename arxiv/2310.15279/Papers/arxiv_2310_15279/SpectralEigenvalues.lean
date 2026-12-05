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

public import Papers.arxiv_2310_15279.RankAndKernel
public import Papers.arxiv_2310_15279.EdgeRelations
public import Mathlib.LinearAlgebra.Eigenspace.Basic

import Papers.arxiv_2310_15279.CoherentConfig
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.Submodule.EqLocus
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Dimension.DirectSum

/-!
# Spectral Decomposition, Eigenvector Bases, and Projectors of the Sudoku Normal Matrix

Sections 4.1 and 4.2 (`\label{sec:spectral}` through `\eqref{eq:A-inv}`) of Dukes and Nimegeers
(`arXiv:2310.15279v3`), formalized under standard Lean axioms:

- **Eigenvalues and `{0, ±1}` eigenspace bases (Section 4.1)**:
  `normalMatrix_mulVec_ones`, `hasEigenvalue_normalMatrix_iff`,
  `exists_zero_pm_one_basis_eigenspace`, `eq_of_eq_on_normalMatrix_eigenbasis`.
- **Spectral projectors and generalized inverse (Section 4.2,
  `\eqref{eq:A-inv}`)**:
  `eigenProj`, `eigenProj_def`, `transpose_eigenProj`, `eigenProj_mem_sudokuAdjacencyAlgebra`,
  `eigenProj_mul_eigenProj`, `sum_eigenProj`, `spectral_normalMatrix`,
  `eigenProj_zero_eq_kernelProj`, `eigenProj_four_eq_allOnes`, `normalGenInv`, `normalGenInv_def`,
  `shiftedNormalMatrix`, `shiftedNormalMatrix_def`, `normalMatrix_mul_normalGenInv`,
  `normalMatrix_mul_normalGenInv_mul_normalMatrix`, `isUnit_shiftedNormalMatrix`,
  `shiftedNormalMatrix_inv_eq`, `shiftedNormalMatrix_mulVec_ones`,
  `shiftedNormalMatrix_inv_mulVec_ones`.
-/

public section

namespace Papers.arxiv_2310_15279

open scoped Matrix

/-! ### Row-sum eigenvalue `4n` and action of `normalMatrix` on edge classes -/

/-- Every edge belongs to `n = h * w` tiles and every tile has `4` edges, so `M *ᵥ 1 = 4n • 1`. -/
theorem normalMatrix_mulVec_ones (h w : ℕ) :
    normalMatrix h w *ᵥ 1 = (4 * (h * w : ℝ)) • 1 := by
  have ht : (tileIncidenceMatrix h w)ᵀ *ᵥ (1 : SudokuEdge h w → ℝ) = (4 : ℝ) • 1 := by
    ext t; simp [transpose_tileIncidenceMatrix_mulVec_apply]; ring
  rw [normalMatrix_def, ← Matrix.mulVec_mulVec, ht, Matrix.mulVec_smul,
    tileIncidenceMatrix_mulVec_ones, smul_smul]
  congr 1; push_cast; ring

private lemma sum_ite_const' {α : Type*} [Fintype α] (P : Prop) [Decidable P] (g : α → ℝ) :
    (∑ x : α, if P then g x else 0) = if P then ∑ x : α, g x else 0 := by
  split_ifs <;> simp

private lemma normalMatrix_mulVec_eq_sum_tiles {h w : ℕ} (v : SudokuEdge h w → ℝ)
    (e : SudokuEdge h w) :
    (normalMatrix h w *ᵥ v) e = ∑ t : SudokuTile h w, if e ∈ tileEdges t then
      v (.rc t.1 t.2.1) + v (.rs t.1 t.2.2) + v (.cs t.2.1 t.2.2) +
        v (.bs (sudokuBox t.1 t.2.1) t.2.2) else 0 := by
  rw [normalMatrix_def, ← Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [tileIncidenceMatrix_apply, transpose_tileIncidenceMatrix_mulVec_apply]
  split_ifs <;> simp

private lemma normalMatrix_mulVec_rc {h w : ℕ} (v : SudokuEdge h w → ℝ) (i j : Fin (h * w)) :
    (normalMatrix h w *ᵥ v) (.rc i j) =
      (h * w : ℝ) * v (.rc i j) + (∑ k, v (.rs i k)) + (∑ k, v (.cs j k)) +
        ∑ k, v (.bs (sudokuBox i j) k) := by
  rw [normalMatrix_mulVec_eq_sum_tiles]
  simp_rw [Fintype.sum_prod_type, mem_tileEdges_iff, SudokuEdge.rc.injEq, reduceCtorEq, or_false,
    ite_and, sum_ite_const']
  simp [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, add_assoc]

private lemma normalMatrix_mulVec_rs {h w : ℕ} (v : SudokuEdge h w → ℝ) (i k : Fin (h * w)) :
    (normalMatrix h w *ᵥ v) (.rs i k) =
      (∑ j, v (.rc i j)) + (h * w : ℝ) * v (.rs i k) + (∑ j, v (.cs j k)) +
        ∑ j, v (.bs (sudokuBox i j) k) := by
  rw [normalMatrix_mulVec_eq_sum_tiles]
  simp_rw [Fintype.sum_prod_type, mem_tileEdges_iff, SudokuEdge.rs.injEq, reduceCtorEq, false_or,
    or_false, ite_and, sum_ite_const']
  simp [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, add_assoc]

private lemma normalMatrix_mulVec_cs {h w : ℕ} (v : SudokuEdge h w → ℝ) (j k : Fin (h * w)) :
    (normalMatrix h w *ᵥ v) (.cs j k) =
      (∑ i, v (.rc i j)) + (∑ i, v (.rs i k)) + (h * w : ℝ) * v (.cs j k) +
        ∑ i, v (.bs (sudokuBox i j) k) := by
  rw [normalMatrix_mulVec_eq_sum_tiles]
  simp_rw [Fintype.sum_prod_type, mem_tileEdges_iff, SudokuEdge.cs.injEq, reduceCtorEq, false_or,
    or_false, ite_and, sum_ite_const']
  simp [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, add_assoc]

private lemma normalMatrix_mulVec_bs {h w : ℕ} (v : SudokuEdge h w → ℝ) (ℓ k : Fin (h * w)) :
    (normalMatrix h w *ᵥ v) (.bs ℓ k) =
      (∑ p ∈ boxCells ℓ, v (.rc p.1 p.2)) + (∑ p ∈ boxCells ℓ, v (.rs p.1 k)) +
        (∑ p ∈ boxCells ℓ, v (.cs p.2 k)) + (h * w : ℝ) * v (.bs ℓ k) := by
  rw [normalMatrix_mulVec_eq_sum_tiles]
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, mem_tileEdges_iff, SudokuEdge.bs.injEq, reduceCtorEq, false_or,
    ite_and, eq_comm (a := ℓ)]
  simp only [sum_ite_const', Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [← Fintype.sum_prod_type (f := fun p : Fin (h * w) × Fin (h * w) ↦ if sudokuBox p.1 p.2 = ℓ
    then v (.rc p.1 p.2) + v (.rs p.1 k) + v (.cs p.2 k) + v (.bs (sudokuBox p.1 p.2) k) else 0),
    ← Finset.sum_filter, ← boxCells_def]
  simp only [Finset.sum_add_distrib]
  have hbs : ∑ p ∈ boxCells ℓ, v (.bs (sudokuBox p.1 p.2) k) = (h * w : ℝ) * v (.bs ℓ k) := by
    rw [Finset.sum_congr rfl fun p hp ↦ by rw [mem_boxCells_iff.mp hp]]
    simp [Finset.sum_const, card_boxCells, nsmul_eq_mul]
  rw [hbs]

/-! ### Combinatorial helpers for `{0, ±1}` eigenvectors and bundle sums -/

private abbrev NzFin (m : ℕ) : Type := {x : Fin m // x.1 ≠ 0}

private lemma card_nzFin {m : ℕ} (hm : 0 < m) : Fintype.card (NzFin m) = m - 1 := by
  have heq : (Finset.univ.filter fun x : Fin m ↦ x.1 ≠ 0) = Finset.univ.erase ⟨0, hm⟩ := by
    ext x; simp [Fin.ext_iff]
  rw [Fintype.card_subtype, heq, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]

private def deltaDiff {m : ℕ} (a b x : Fin m) : ℝ :=
  (if x = a then 1 else 0) - (if x = b then 1 else 0)

@[simp] private lemma sum_deltaDiff {m : ℕ} (a b : Fin m) :
    ∑ x : Fin m, deltaDiff a b x = 0 := by simp [deltaDiff, Finset.sum_sub_distrib]

private lemma deltaDiff_mem {m : ℕ} {a b : Fin m} (hab : a ≠ b) (x : Fin m) :
    deltaDiff a b x ∈ ({-1, 0, 1} : Set ℝ) := by
  by_cases ha : x = a
  · subst ha; simp [deltaDiff, hab]
  · by_cases hb : x = b <;> simp [deltaDiff, ha, hb, hab.symm]

private lemma mul_mem_zero_pm_one {a b : ℝ}
    (ha : a ∈ ({-1, 0, 1} : Set ℝ)) (hb : b ∈ ({-1, 0, 1} : Set ℝ)) :
    a * b ∈ ({-1, 0, 1} : Set ℝ) := by
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> simp

private lemma deltaDiff_zero_nz {m : ℕ} (hm : 0 < m) (a c : NzFin m) :
    deltaDiff ⟨0, hm⟩ a.1 c.1 = if a = c then -1 else 0 := by
  have hc0 : c.1 ≠ ⟨0, hm⟩ := fun h ↦ c.2 (congrArg Fin.val h)
  by_cases hac : a = c
  · subst hac; simp [deltaDiff, hc0]
  · have hca : c.1 ≠ a.1 := fun h ↦ hac (Subtype.ext h.symm)
    simp [deltaDiff, hc0, hca, hac]

private lemma sum_ite_eq_neg {α : Type*} [Fintype α] [DecidableEq α] (f : α → ℝ) (a : α) :
    ∑ x : α, f x * (if x = a then (-1 : ℝ) else 0) = -f a := by simp [mul_ite]

private lemma sum_prod_ite_eq_one {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (f : α × β → ℝ) (a : α) (b : β) :
    ∑ x : α × β, f x * ((if x.1 = a then (-1 : ℝ) else 0) * (if x.2 = b then -1 else 0)) =
      f (a, b) := by
  rw [Fintype.sum_prod_type]; simp [mul_ite]

private lemma sum_prod3_ite_eq_one {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ] (f : α × β × γ → ℝ) (a : α) (b : β)
    (c : γ) :
    ∑ x : α × β × γ, f x * ((if x.1 = a ∧ x.2.1 = b then (-1 : ℝ) else 0) *
      (if x.2.2 = c then -1 else 0)) = f (a, b, c) := by
  rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]; simp [ite_and, mul_ite]

private lemma sum_prod3_ite_eq_neg {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ] (f : α × β × γ → ℝ) (a : α) (b : β)
    (c : γ) :
    ∑ x : α × β × γ, f x * ((if x.1 = a then (-1 : ℝ) else 0) * (if x.2.1 = b then -1 else 0) *
      (if x.2.2 = c then -1 else 0)) = -f (a, b, c) := by
  rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]; simp [mul_ite]

private lemma mul_lt_hw {a b : ℕ} (p : Fin b) (q : Fin a) : a * p.1 + q.1 < a * b := by
  nlinarith [p.2, q.2]

private lemma mul_add_div_eq {m a b : ℕ} (hb : b < m) : (m * a + b) / m = a := by
  rw [Nat.add_comm, Nat.add_mul_div_left _ _ (Nat.zero_le b |>.trans_lt hb),
    Nat.div_eq_of_lt hb, Nat.zero_add]

private lemma mul_add_mod_eq {m a b : ℕ} (hb : b < m) : (m * a + b) % m = b := by
  rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]

private def rowPt {h w : ℕ} (p : Fin w) (u : Fin h) : Fin (h * w) :=
  ⟨h * p.1 + u.1, mul_lt_hw p u⟩

private def colPt {h w : ℕ} (q : Fin h) (v : Fin w) : Fin (h * w) :=
  ⟨w * q.1 + v.1, by linarith [mul_lt_hw q v]⟩

private def boxPt {h w : ℕ} (p : Fin w) (q : Fin h) : Fin (h * w) :=
  ⟨h * p.1 + q.1, mul_lt_hw p q⟩

private lemma rowBundle_rowPt {h w : ℕ} (p : Fin w) (u : Fin h) : rowBundle (rowPt p u) = p := by
  ext; simp [rowPt, mul_add_div_eq u.2]

private lemma colBundle_colPt {h w : ℕ} (q : Fin h) (v : Fin w) : colBundle (colPt q v) = q := by
  ext; simp [colPt, mul_add_div_eq v.2]

private lemma boxRowBundle_boxPt {h w : ℕ} (p : Fin w) (q : Fin h) :
    boxRowBundle (boxPt p q) = p := by ext; simp [boxPt, mul_add_div_eq q.2]

private lemma boxColBundle_boxPt {h w : ℕ} (p : Fin w) (q : Fin h) :
    boxColBundle (boxPt p q) = q := by ext; simp [boxPt, mul_add_mod_eq q.2]

private lemma rowPt_eq_iff {h w : ℕ} {p₁ p₂ : Fin w} {u₁ u₂ : Fin h} :
    rowPt p₁ u₁ = rowPt p₂ u₂ ↔ p₁ = p₂ ∧ u₁ = u₂ := by
  constructor
  · intro h0
    have hp : p₁ = p₂ := by rw [← rowBundle_rowPt p₁ u₁, ← rowBundle_rowPt p₂ u₂, h0]
    subst hp; have hv := congrArg Fin.val h0; simp only [rowPt] at hv
    exact ⟨rfl, Fin.ext (by omega)⟩
  · rintro ⟨rfl, rfl⟩; rfl

private lemma colPt_eq_iff {h w : ℕ} {q₁ q₂ : Fin h} {v₁ v₂ : Fin w} :
    colPt q₁ v₁ = colPt q₂ v₂ ↔ q₁ = q₂ ∧ v₁ = v₂ := by
  constructor
  · intro h0
    have hq : q₁ = q₂ := by rw [← colBundle_colPt q₁ v₁, ← colBundle_colPt q₂ v₂, h0]
    subst hq; have hv := congrArg Fin.val h0; simp only [colPt] at hv
    exact ⟨rfl, Fin.ext (by omega)⟩
  · rintro ⟨rfl, rfl⟩; rfl

private lemma rowPt_zero {h w : ℕ} (hh : 0 < h) (hw : 0 < w) :
    rowPt ⟨0, hw⟩ ⟨0, hh⟩ = ⟨0, Nat.mul_pos hh hw⟩ := by ext; simp [rowPt]

private lemma deltaDiff_rowPt_rowPt {h w : ℕ} (p p' : Fin w) (u₀ u₁ u' : Fin h) :
    deltaDiff (rowPt p u₀) (rowPt p u₁) (rowPt p' u') =
      if p' = p then deltaDiff u₀ u₁ u' else 0 := by
  by_cases hp : p' = p
  · subst hp; simp [deltaDiff, rowPt_eq_iff]
  · simp [deltaDiff, rowPt_eq_iff, hp]

private lemma deltaDiff_colPt_colPt {h w : ℕ} (q q' : Fin h) (v₀ v₁ v' : Fin w) :
    deltaDiff (colPt q v₀) (colPt q v₁) (colPt q' v') =
      if q' = q then deltaDiff v₀ v₁ v' else 0 := by
  by_cases hq : q' = q
  · subst hq; simp [deltaDiff, colPt_eq_iff]
  · simp [deltaDiff, colPt_eq_iff, hq]

private lemma deltaDiff_rowPt_nz {h w : ℕ} (hh : 0 < h) (p p' : Fin w) (u u' : NzFin h) :
    deltaDiff (rowPt p' ⟨0, hh⟩) (rowPt p' u'.1) (rowPt p u.1) =
      if p' = p ∧ u' = u then -1 else 0 := by
  rw [deltaDiff_rowPt_rowPt]; by_cases hp : p' = p
  · subst hp; simp [deltaDiff_zero_nz hh u' u]
  · simp [hp, Ne.symm hp]

private lemma deltaDiff_colPt_nz {h w : ℕ} (hw : 0 < w) (q q' : Fin h) (v v' : NzFin w) :
    deltaDiff (colPt q' ⟨0, hw⟩) (colPt q' v'.1) (colPt q v.1) =
      if q' = q ∧ v' = v then -1 else 0 := by
  rw [deltaDiff_colPt_colPt]; by_cases hq : q' = q
  · subst hq; simp [deltaDiff_zero_nz hw v' v]
  · simp [hq, Ne.symm hq]

private lemma deltaDiff_zero_rowPt_nz {h w : ℕ} (hh : 0 < h) (hw : 0 < w)
    (p' : NzFin w) (p : Fin w) (u : NzFin h) :
    deltaDiff ⟨0, Nat.mul_pos hh hw⟩ (rowPt p'.1 ⟨0, hh⟩) (rowPt p u.1) = 0 := by
  have h1 : rowPt p u.1 ≠ ⟨0, Nat.mul_pos hh hw⟩ := by
    rw [← rowPt_zero hh hw]; intro h0; exact u.2 (congrArg Fin.val (rowPt_eq_iff.mp h0).2)
  have h2 : rowPt p u.1 ≠ rowPt p'.1 ⟨0, hh⟩ :=
    fun h0 ↦ u.2 (congrArg Fin.val (rowPt_eq_iff.mp h0).2)
  simp [deltaDiff, h1, h2]

private lemma deltaDiff_zero_rowPt_zero {h w : ℕ} (hh : 0 < h) (hw : 0 < w) (p p' : NzFin w) :
    deltaDiff ⟨0, Nat.mul_pos hh hw⟩ (rowPt p'.1 ⟨0, hh⟩) (rowPt p.1 ⟨0, hh⟩) =
      if p' = p then -1 else 0 := by
  rw [← rowPt_zero hh hw]
  have hne0 : rowPt p.1 ⟨0, hh⟩ ≠ rowPt ⟨0, hw⟩ ⟨0, hh⟩ :=
    fun h0 ↦ p.2 (congrArg Fin.val (rowPt_eq_iff.mp h0).1)
  by_cases hpp : p' = p
  · subst hpp; simp [deltaDiff, hne0]
  · have hne' : rowPt p.1 ⟨0, hh⟩ ≠ rowPt p'.1 ⟨0, hh⟩ :=
      fun h0 ↦ hpp (Subtype.ext (rowPt_eq_iff.mp h0).1.symm)
    simp [deltaDiff, hne0, hne', hpp]

private lemma sum_rows_eq {h w : ℕ} (f : Fin (h * w) → ℝ) :
    ∑ i : Fin (h * w), f i = ∑ p : Fin w, ∑ u : Fin h, f (rowPt p u) := by
  let e : Fin w × Fin h ≃ Fin (h * w) :=
    { toFun := fun pu ↦ rowPt pu.1 pu.2
      invFun := fun i ↦ (rowBundle i, ⟨i.1 % h, Nat.mod_lt _ (Nat.pos_of_ne_zero fun h0 ↦ by
        subst h0; rw [Nat.zero_mul] at i; exact i.elim0)⟩)
      left_inv := fun pu ↦ by
        ext
        · exact congrArg Fin.val (rowBundle_rowPt pu.1 pu.2)
        · exact mul_add_mod_eq pu.2.2
      right_inv := fun i ↦ by ext; dsimp [rowPt]; rw [val_rowBundle]; exact Nat.div_add_mod i.1 h }
  rw [← Equiv.sum_comp e f, Fintype.sum_prod_type]; rfl

private lemma sum_cols_eq {h w : ℕ} (f : Fin (h * w) → ℝ) :
    ∑ j : Fin (h * w), f j = ∑ q : Fin h, ∑ v : Fin w, f (colPt q v) := by
  let e : Fin h × Fin w ≃ Fin (h * w) :=
    { toFun := fun qv ↦ colPt qv.1 qv.2
      invFun := fun j ↦ (colBundle j, ⟨j.1 % w, Nat.mod_lt _ (Nat.pos_of_ne_zero fun w0 ↦ by
        subst w0; rw [Nat.mul_zero] at j; exact j.elim0)⟩)
      left_inv := fun qv ↦ by
        ext
        · exact congrArg Fin.val (colBundle_colPt qv.1 qv.2)
        · exact mul_add_mod_eq qv.2.2
      right_inv := fun j ↦ by ext; dsimp [colPt]; rw [val_colBundle]; exact Nat.div_add_mod j.1 w }
  rw [← Equiv.sum_comp e f, Fintype.sum_prod_type]; rfl

private lemma sum_boxCells_eq {h w : ℕ} (ℓ : Fin (h * w)) (f : Fin (h * w) → Fin (h * w) → ℝ) :
    ∑ p ∈ boxCells ℓ, f p.1 p.2 =
      ∑ u : Fin h, ∑ v : Fin w, f (rowPt (boxRowBundle ℓ) u) (colPt (boxColBundle ℓ) v) := by
  let e : Fin h × Fin w ≃ ↥(boxCells ℓ) :=
    { toFun := fun uv ↦ ⟨(rowPt (boxRowBundle ℓ) uv.1, colPt (boxColBundle ℓ) uv.2), by
        rw [mem_boxCells_iff, sudokuBox_eq_iff, rowBundle_rowPt, colBundle_colPt]; exact ⟨rfl, rfl⟩⟩
      invFun := fun p ↦
        (⟨p.1.1.1 % h, Nat.mod_lt _ (Nat.pos_of_ne_zero fun h0 ↦ by
          subst h0; rw [Nat.zero_mul] at ℓ; exact ℓ.elim0)⟩,
         ⟨p.1.2.1 % w, Nat.mod_lt _ (Nat.pos_of_ne_zero fun w0 ↦ by
          subst w0; rw [Nat.mul_zero] at ℓ; exact ℓ.elim0)⟩)
      left_inv := fun uv ↦ by ext <;> [exact mul_add_mod_eq uv.1.2; exact mul_add_mod_eq uv.2.2]
      right_inv := fun p ↦ by
        rcases p with ⟨⟨i, j⟩, hp⟩; rw [mem_boxCells_iff, sudokuBox_eq_iff] at hp
        ext
        · dsimp [rowPt]; rw [← hp.1, val_rowBundle]; exact Nat.div_add_mod i.1 h
        · dsimp [colPt]; rw [← hp.2, val_colBundle]; exact Nat.div_add_mod j.1 w }
  rw [← Finset.sum_coe_sort (boxCells ℓ) (fun p ↦ f p.1 p.2),
    ← Equiv.sum_comp e (fun p ↦ f p.1.1 p.1.2), Fintype.sum_prod_type]
  rfl

private lemma sum_boxCells_row {h w : ℕ} (ℓ : Fin (h * w)) (f : Fin (h * w) → ℝ) :
    ∑ p ∈ boxCells ℓ, f p.1 = (w : ℝ) * ∑ u : Fin h, f (rowPt (boxRowBundle ℓ) u) := by
  rw [sum_boxCells_eq (f := fun r _ ↦ f r)]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← Finset.mul_sum]

private lemma sum_boxCells_col {h w : ℕ} (ℓ : Fin (h * w)) (f : Fin (h * w) → ℝ) :
    ∑ p ∈ boxCells ℓ, f p.2 = (h : ℝ) * ∑ v : Fin w, f (colPt (boxColBundle ℓ) v) := by
  rw [sum_boxCells_eq (f := fun _ c ↦ f c), Finset.sum_comm]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← Finset.mul_sum]

private lemma sum_rows_rowBundle {h w : ℕ} (φ : Fin w → ℝ) :
    ∑ i : Fin (h * w), φ (rowBundle i) = (h : ℝ) * ∑ p : Fin w, φ p := by
  rw [sum_rows_eq]; simp [rowBundle_rowPt, ← Finset.mul_sum]

private lemma sum_cols_colBundle {h w : ℕ} (ψ : Fin h → ℝ) :
    ∑ j : Fin (h * w), ψ (colBundle j) = (w : ℝ) * ∑ q : Fin h, ψ q := by
  rw [sum_cols_eq]; simp [colBundle_colPt, ← Finset.mul_sum]

private lemma sum_boxCells_rowBundle {h w : ℕ} (ℓ : Fin (h * w)) (φ : Fin w → ℝ) :
    ∑ p ∈ boxCells ℓ, φ (rowBundle p.1) = (h * w : ℝ) * φ (boxRowBundle ℓ) := by
  rw [sum_boxCells_row (f := fun i ↦ φ (rowBundle i))]; simp [rowBundle_rowPt]; ring

private lemma sum_boxCells_colBundle {h w : ℕ} (ℓ : Fin (h * w)) (ψ : Fin h → ℝ) :
    ∑ p ∈ boxCells ℓ, ψ (colBundle p.2) = (h * w : ℝ) * ψ (boxColBundle ℓ) := by
  rw [sum_boxCells_col (f := fun j ↦ ψ (colBundle j))]; simp [colBundle_colPt]; ring

private lemma sum_rows_deltaDiff_rowPt {h w : ℕ} (p : Fin w) (u₀ u₁ : Fin h) :
    ∑ i : Fin (h * w), deltaDiff (rowPt p u₀) (rowPt p u₁) i = 0 := by
  rw [sum_rows_eq]; simp [deltaDiff_rowPt_rowPt]

private lemma sum_cols_deltaDiff_colPt {h w : ℕ} (q : Fin h) (v₀ v₁ : Fin w) :
    ∑ j : Fin (h * w), deltaDiff (colPt q v₀) (colPt q v₁) j = 0 := by
  rw [sum_cols_eq]; simp [deltaDiff_colPt_colPt]

private lemma sum_boxCells_deltaDiff_rowPt {h w : ℕ} (ℓ : Fin (h * w))
    (p : Fin w) (u₀ u₁ : Fin h) :
    ∑ q ∈ boxCells ℓ, deltaDiff (rowPt p u₀) (rowPt p u₁) q.1 = 0 := by
  rw [sum_boxCells_row]; simp [deltaDiff_rowPt_rowPt]

private lemma sum_boxCells_deltaDiff_colPt {h w : ℕ} (ℓ : Fin (h * w))
    (q : Fin h) (v₀ v₁ : Fin w) :
    ∑ p ∈ boxCells ℓ, deltaDiff (colPt q v₀) (colPt q v₁) p.2 = 0 := by
  rw [sum_boxCells_col]; simp [deltaDiff_colPt_colPt]

/-! ### Explicit `{0, ±1}` eigenvector families for `θ₃ = 3n`, `θ₂ = 2n`, and `θ₁ = n` -/

private abbrev EigIdx3 (h w : ℕ) : Type := NzFin (h * w) ⊕ NzFin w ⊕ NzFin h

private def eigVec3 {h w : ℕ} (hh : 0 < h) (hw : 0 < w) :
    EigIdx3 h w → (SudokuEdge h w → ℝ)
  | .inl k, .rs _ s | .inl k, .cs _ s | .inl k, .bs _ s =>
      deltaDiff ⟨0, Nat.mul_pos hh hw⟩ k.1 s
  | .inl _, .rc _ _ => 0
  | .inr (.inl p), .rc i _ | .inr (.inl p), .rs i _ => deltaDiff ⟨0, hw⟩ p.1 (rowBundle i)
  | .inr (.inl _), .cs _ _ => 0
  | .inr (.inl p), .bs ℓ _ => deltaDiff ⟨0, hw⟩ p.1 (boxRowBundle ℓ)
  | .inr (.inr q), .rc _ j | .inr (.inr q), .cs j _ => deltaDiff ⟨0, hh⟩ q.1 (colBundle j)
  | .inr (.inr _), .rs _ _ => 0
  | .inr (.inr q), .bs ℓ _ => deltaDiff ⟨0, hh⟩ q.1 (boxColBundle ℓ)

private lemma eigVec3_mem {h w : ℕ} (hh : 0 < h) (hw : 0 < w)
    (idx : EigIdx3 h w) (e : SudokuEdge h w) : eigVec3 hh hw idx e ∈ ({-1, 0, 1} : Set ℝ) := by
  have hd : ∀ {m : ℕ} (hm : 0 < m) (a : NzFin m) (x : Fin m),
      deltaDiff ⟨0, hm⟩ a.1 x ∈ ({-1, 0, 1} : Set ℝ) := fun hm a x ↦
    deltaDiff_mem (fun h0 ↦ a.2 (congrArg Fin.val h0.symm)) x
  rcases idx with k | p | q <;> cases e <;> simp only [eigVec3]
  · simp
  · exact hd (Nat.mul_pos hh hw) k _
  · exact hd (Nat.mul_pos hh hw) k _
  · exact hd (Nat.mul_pos hh hw) k _
  · exact hd hw p _
  · exact hd hw p _
  · simp
  · exact hd hw p _
  · exact hd hh q _
  · simp
  · exact hd hh q _
  · exact hd hh q _

private lemma eigVec3_mulVec {h w : ℕ} (hh : 0 < h) (hw : 0 < w) (idx : EigIdx3 h w) :
    normalMatrix h w *ᵥ eigVec3 hh hw idx = (3 * (h * w : ℝ)) • eigVec3 hh hw idx := by
  ext e
  rcases idx with k | p | q <;> rcases e with ⟨i, j⟩ | ⟨i, s⟩ | ⟨j, s⟩ | ⟨ℓ, s⟩ <;>
    simp only [Pi.smul_apply, smul_eq_mul, eigVec3]
  · rw [normalMatrix_mulVec_rc]; simp [eigVec3]
  · rw [normalMatrix_mulVec_rs]; simp [eigVec3]; ring
  · rw [normalMatrix_mulVec_cs]; simp [eigVec3]; ring
  · rw [normalMatrix_mulVec_bs]; simp [eigVec3]; ring
  · rw [normalMatrix_mulVec_rc]; simp [eigVec3, boxRowBundle_sudokuBox]; ring
  · rw [normalMatrix_mulVec_rs]; simp [eigVec3, boxRowBundle_sudokuBox]; ring
  · rw [normalMatrix_mulVec_cs]; simp [eigVec3, sum_rows_rowBundle]
  · rw [normalMatrix_mulVec_bs]; simp [eigVec3, sum_boxCells_rowBundle]; ring
  · rw [normalMatrix_mulVec_rc]; simp [eigVec3, boxColBundle_sudokuBox]; ring
  · rw [normalMatrix_mulVec_rs]; simp [eigVec3, sum_cols_colBundle]
  · rw [normalMatrix_mulVec_cs]; simp [eigVec3, boxColBundle_sudokuBox]; ring
  · rw [normalMatrix_mulVec_bs]; simp [eigVec3, sum_boxCells_colBundle]; ring

private lemma linearIndependent_eigVec3 {h w : ℕ} (hh : 0 < h) (hw : 0 < w) :
    LinearIndependent ℝ (eigVec3 hh hw) := by
  have hn : 0 < h * w := Nat.mul_pos hh hw
  rw [Fintype.linearIndependent_iff]; intro c hc
  have h1 : ∀ k : NzFin (h * w), c (.inl k) = 0 := fun k ↦ by
    have hsum := congr_arg (fun v : SudokuEdge h w → ℝ ↦ ∑ i : Fin (h * w), v (.rs i k.1)) hc
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, Finset.sum_const_zero,
      Fintype.sum_sum_type, smul_eq_mul, eigVec3, deltaDiff_zero_nz hn, mul_zero,
      Finset.sum_const_zero, add_zero] at hsum
    simp_rw [Finset.sum_add_distrib] at hsum
    have hrb : (∑ i : Fin (h * w), ∑ p : NzFin w,
        c (.inr (.inl p)) * deltaDiff ⟨0, hw⟩ p.1 (rowBundle i)) = 0 := by
      rw [Finset.sum_comm]; exact Finset.sum_eq_zero fun p _ ↦ by
        rw [← Finset.mul_sum, sum_rows_rowBundle, sum_deltaDiff, mul_zero, mul_zero]
    rw [hrb, add_zero, Finset.sum_comm] at hsum
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_ite,
      mul_neg, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hsum
    push_cast at hsum
    have hn0 : (h * w : ℝ) ≠ 0 := by positivity
    have hmul : (h * w : ℝ) * c (.inl k) = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left hn0
  have h2 : ∀ p : NzFin w, c (.inr (.inl p)) = 0 := fun p ↦ by
    have hev := congr_fun hc (.rs (rowPt p.1 ⟨0, hh⟩) ⟨0, hn⟩)
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, Fintype.sum_sum_type, smul_eq_mul,
      h1, zero_mul, Finset.sum_const_zero, zero_add, eigVec3, rowBundle_rowPt,
      deltaDiff_zero_nz hw, mul_zero, add_zero, sum_ite_eq_neg] at hev
    linarith
  have h3 : ∀ q : NzFin h, c (.inr (.inr q)) = 0 := fun q ↦ by
    have hev := congr_fun hc (.cs (colPt q.1 ⟨0, hw⟩) ⟨0, hn⟩)
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, Fintype.sum_sum_type, smul_eq_mul,
      h1, h2, zero_mul, Finset.sum_const_zero, zero_add, eigVec3, colBundle_colPt,
      deltaDiff_zero_nz hh, sum_ite_eq_neg] at hev
    linarith
  rintro (k | p | q)
  exacts [h1 k, h2 p, h3 q]

private lemma card_eigIdx3 {h w : ℕ} (hh : 0 < h) (hw : 0 < w) :
    Fintype.card (EigIdx3 h w) = h * w + h + w - 3 := by
  have hn : 0 < h * w := Nat.mul_pos hh hw
  simp only [EigIdx3, Fintype.card_sum, card_nzFin hn, card_nzFin hw, card_nzFin hh]
  omega

private abbrev EigIdx2 (h w : ℕ) : Type :=
  (Fin w × NzFin h) ⊕ (Fin h × NzFin w) ⊕ (NzFin w × NzFin (h * w)) ⊕
    (NzFin h × NzFin (h * w)) ⊕ (NzFin w × NzFin h)

private def eigVec2 {h w : ℕ} (hh : 0 < h) (hw : 0 < w) :
    EigIdx2 h w → (SudokuEdge h w → ℝ)
  | .inl (p, u), .rc i _ | .inl (p, u), .rs i _ => deltaDiff (rowPt p ⟨0, hh⟩) (rowPt p u.1) i
  | .inl _, .cs _ _ | .inl _, .bs _ _ => 0
  | .inr (.inl (q, v)), .rc _ j | .inr (.inl (q, v)), .cs j _ =>
      deltaDiff (colPt q ⟨0, hw⟩) (colPt q v.1) j
  | .inr (.inl _), .rs _ _ | .inr (.inl _), .bs _ _ => 0
  | .inr (.inr (.inl (p, k))), .rs i s =>
      deltaDiff ⟨0, hw⟩ p.1 (rowBundle i) * deltaDiff ⟨0, Nat.mul_pos hh hw⟩ k.1 s
  | .inr (.inr (.inl (p, k))), .bs ℓ s =>
      deltaDiff ⟨0, hw⟩ p.1 (boxRowBundle ℓ) * deltaDiff ⟨0, Nat.mul_pos hh hw⟩ k.1 s
  | .inr (.inr (.inl _)), .rc _ _ | .inr (.inr (.inl _)), .cs _ _ => 0
  | .inr (.inr (.inr (.inl (q, k)))), .cs j s =>
      deltaDiff ⟨0, hh⟩ q.1 (colBundle j) * deltaDiff ⟨0, Nat.mul_pos hh hw⟩ k.1 s
  | .inr (.inr (.inr (.inl (q, k)))), .bs ℓ s =>
      deltaDiff ⟨0, hh⟩ q.1 (boxColBundle ℓ) * deltaDiff ⟨0, Nat.mul_pos hh hw⟩ k.1 s
  | .inr (.inr (.inr (.inl _))), .rc _ _ | .inr (.inr (.inr (.inl _))), .rs _ _ => 0
  | .inr (.inr (.inr (.inr (p, q)))), .rc i j =>
      deltaDiff ⟨0, hw⟩ p.1 (rowBundle i) * deltaDiff ⟨0, hh⟩ q.1 (colBundle j)
  | .inr (.inr (.inr (.inr (p, q)))), .bs ℓ _ =>
      deltaDiff ⟨0, hw⟩ p.1 (boxRowBundle ℓ) * deltaDiff ⟨0, hh⟩ q.1 (boxColBundle ℓ)
  | .inr (.inr (.inr (.inr _))), .rs _ _ | .inr (.inr (.inr (.inr _))), .cs _ _ => 0

private lemma eigVec2_mem {h w : ℕ} (hh : 0 < h) (hw : 0 < w)
    (idx : EigIdx2 h w) (e : SudokuEdge h w) : eigVec2 hh hw idx e ∈ ({-1, 0, 1} : Set ℝ) := by
  have hnz : ∀ {m : ℕ} (hm : 0 < m) (a : NzFin m) (x : Fin m),
      deltaDiff ⟨0, hm⟩ a.1 x ∈ ({-1, 0, 1} : Set ℝ) := fun hm a x ↦
    deltaDiff_mem (fun h0 ↦ a.2 (congrArg Fin.val h0.symm)) x
  have hr : ∀ (p : Fin w) (u : NzFin h) (i : Fin (h * w)),
      deltaDiff (rowPt p ⟨0, hh⟩) (rowPt p u.1) i ∈ ({-1, 0, 1} : Set ℝ) := fun p u i ↦
    deltaDiff_mem (fun h0 ↦ u.2 (congrArg Fin.val (rowPt_eq_iff.mp h0).2.symm)) i
  have hc : ∀ (q : Fin h) (v : NzFin w) (j : Fin (h * w)),
      deltaDiff (colPt q ⟨0, hw⟩) (colPt q v.1) j ∈ ({-1, 0, 1} : Set ℝ) := fun q v j ↦
    deltaDiff_mem (fun h0 ↦ v.2 (congrArg Fin.val (colPt_eq_iff.mp h0).2.symm)) j
  rcases idx with ⟨p, u⟩ | ⟨q, v⟩ | ⟨p, k⟩ | ⟨q, k⟩ | ⟨p, q⟩ <;> cases e <;> simp only [eigVec2]
  · exact hr p u _
  · exact hr p u _
  · simp
  · simp
  · exact hc q v _
  · simp
  · exact hc q v _
  · simp
  · simp
  · exact mul_mem_zero_pm_one (hnz hw p _) (hnz (Nat.mul_pos hh hw) k _)
  · simp
  · exact mul_mem_zero_pm_one (hnz hw p _) (hnz (Nat.mul_pos hh hw) k _)
  · simp
  · simp
  · exact mul_mem_zero_pm_one (hnz hh q _) (hnz (Nat.mul_pos hh hw) k _)
  · exact mul_mem_zero_pm_one (hnz hh q _) (hnz (Nat.mul_pos hh hw) k _)
  · exact mul_mem_zero_pm_one (hnz hw p _) (hnz hh q _)
  · simp
  · simp
  · exact mul_mem_zero_pm_one (hnz hw p _) (hnz hh q _)

private lemma eigVec2_mulVec {h w : ℕ} (hh : 0 < h) (hw : 0 < w) (idx : EigIdx2 h w) :
    normalMatrix h w *ᵥ eigVec2 hh hw idx = (2 * (h * w : ℝ)) • eigVec2 hh hw idx := by
  ext e
  rcases idx with ⟨p, u⟩ | ⟨q, v⟩ | ⟨p, k⟩ | ⟨q, k⟩ | ⟨p, q⟩ <;>
    rcases e with ⟨i, j⟩ | ⟨i, s⟩ | ⟨j, s⟩ | ⟨ℓ, s⟩ <;>
    simp only [Pi.smul_apply, smul_eq_mul, eigVec2]
  · rw [normalMatrix_mulVec_rc]; simp [eigVec2]; ring
  · rw [normalMatrix_mulVec_rs]; simp [eigVec2]; ring
  · rw [normalMatrix_mulVec_cs]; simp [eigVec2]
  · rw [normalMatrix_mulVec_bs]; simp [eigVec2, sum_boxCells_deltaDiff_rowPt]
  · rw [normalMatrix_mulVec_rc]; simp [eigVec2]; ring
  · rw [normalMatrix_mulVec_rs]; simp [eigVec2]
  · rw [normalMatrix_mulVec_cs]; simp [eigVec2]; ring
  · rw [normalMatrix_mulVec_bs]; simp [eigVec2, sum_boxCells_deltaDiff_colPt]
  · rw [normalMatrix_mulVec_rc]; simp [eigVec2, ← Finset.mul_sum]
  · rw [normalMatrix_mulVec_rs]; simp [eigVec2, boxRowBundle_sudokuBox]; ring
  · rw [normalMatrix_mulVec_cs]; simp [eigVec2, ← Finset.sum_mul, sum_rows_rowBundle]
  · rw [normalMatrix_mulVec_bs]; simp [eigVec2, ← Finset.sum_mul, sum_boxCells_rowBundle]; ring
  · rw [normalMatrix_mulVec_rc]; simp [eigVec2, ← Finset.mul_sum]
  · rw [normalMatrix_mulVec_rs]; simp [eigVec2, ← Finset.sum_mul, sum_cols_colBundle]
  · rw [normalMatrix_mulVec_cs]; simp [eigVec2, boxColBundle_sudokuBox]; ring
  · rw [normalMatrix_mulVec_bs]; simp [eigVec2, ← Finset.sum_mul, sum_boxCells_colBundle]; ring
  · rw [normalMatrix_mulVec_rc]
    simp [eigVec2, boxRowBundle_sudokuBox, boxColBundle_sudokuBox]; ring
  · rw [normalMatrix_mulVec_rs]; simp [eigVec2, ← Finset.mul_sum, sum_cols_colBundle]
  · rw [normalMatrix_mulVec_cs]; simp [eigVec2, ← Finset.sum_mul, sum_rows_rowBundle]
  · rw [normalMatrix_mulVec_bs]
    have hbox : ∑ c ∈ boxCells ℓ, deltaDiff ⟨0, hw⟩ p.1 (rowBundle c.1) *
        deltaDiff ⟨0, hh⟩ q.1 (colBundle c.2) =
        (h * w : ℝ) * (deltaDiff ⟨0, hw⟩ p.1 (boxRowBundle ℓ) *
          deltaDiff ⟨0, hh⟩ q.1 (boxColBundle ℓ)) := by
      rw [sum_boxCells_eq (f := fun r c ↦ deltaDiff ⟨0, hw⟩ p.1 (rowBundle r) *
        deltaDiff ⟨0, hh⟩ q.1 (colBundle c))]
      simp only [rowBundle_rowPt, colBundle_colPt, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      ring
    simp [eigVec2, hbox]; ring

private lemma linearIndependent_eigVec2 {h w : ℕ} (hh : 0 < h) (hw : 0 < w) :
    LinearIndependent ℝ (eigVec2 hh hw) := by
  have hn : 0 < h * w := Nat.mul_pos hh hw
  rw [Fintype.linearIndependent_iff]; intro c hc
  have h5 : ∀ p : NzFin w, ∀ q : NzFin h, c (.inr (.inr (.inr (.inr (p, q))))) = 0 := fun p q ↦ by
    have hsum := congr_arg (fun v : SudokuEdge h w → ℝ ↦
      ∑ s : Fin (h * w), v (.bs (boxPt p.1 q.1) s)) hc
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, Finset.sum_const_zero,
      Fintype.sum_sum_type, smul_eq_mul, eigVec2, mul_zero, zero_add] at hsum
    simp_rw [Finset.sum_add_distrib] at hsum
    have hb1 : (∑ s : Fin (h * w), ∑ x : NzFin w × NzFin (h * w), c (.inr (.inr (.inl x))) *
        (deltaDiff ⟨0, hw⟩ x.1.1 (boxRowBundle (boxPt p.1 q.1)) *
          deltaDiff ⟨0, hn⟩ x.2.1 s)) = 0 := by
      rw [Finset.sum_comm]; exact Finset.sum_eq_zero fun x _ ↦ by
        simp only [← mul_assoc, ← Finset.mul_sum, sum_deltaDiff, mul_zero]
    have hb2 : (∑ s : Fin (h * w), ∑ y : NzFin h × NzFin (h * w),
        c (.inr (.inr (.inr (.inl y)))) *
          (deltaDiff ⟨0, hh⟩ y.1.1 (boxColBundle (boxPt p.1 q.1)) *
            deltaDiff ⟨0, hn⟩ y.2.1 s)) = 0 := by
      rw [Finset.sum_comm]; exact Finset.sum_eq_zero fun y _ ↦ by
        simp only [← mul_assoc, ← Finset.mul_sum, sum_deltaDiff, mul_zero]
    rw [hb1, hb2, zero_add, zero_add] at hsum
    simp only [boxRowBundle_boxPt, boxColBundle_boxPt, deltaDiff_zero_nz hw,
      deltaDiff_zero_nz hh, sum_prod_ite_eq_one, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at hsum
    have hn0 : ((h * w : ℕ) : ℝ) ≠ 0 := by positivity
    exact (mul_eq_zero.mp hsum).resolve_left hn0
  have h3 : ∀ p : NzFin w, ∀ k : NzFin (h * w), c (.inr (.inr (.inl (p, k)))) = 0 := fun p k ↦ by
    have hsum := congr_arg (fun v : SudokuEdge h w → ℝ ↦
      ∑ u : Fin h, v (.rs (rowPt p.1 u) k.1)) hc
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, Finset.sum_const_zero,
      Fintype.sum_sum_type, smul_eq_mul, h5, Finset.sum_const_zero, add_zero, eigVec2,
      mul_zero] at hsum
    simp_rw [Finset.sum_add_distrib] at hsum
    have ha1 : (∑ u : Fin h, ∑ x : Fin w × NzFin h,
        c (.inl x) * deltaDiff (rowPt x.1 ⟨0, hh⟩) (rowPt x.1 x.2.1) (rowPt p.1 u)) = 0 := by
      rw [Finset.sum_comm]; exact Finset.sum_eq_zero fun x _ ↦ by
        rw [← Finset.mul_sum]; simp [deltaDiff_rowPt_rowPt]
    simp only [ha1, Finset.sum_const_zero, zero_add, rowBundle_rowPt, deltaDiff_zero_nz hw,
      deltaDiff_zero_nz hn, sum_prod_ite_eq_one, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at hsum
    have hh0 : (h : ℝ) ≠ 0 := by positivity
    exact (mul_eq_zero.mp hsum).resolve_left hh0
  have h4 : ∀ q : NzFin h, ∀ k : NzFin (h * w),
      c (.inr (.inr (.inr (.inl (q, k))))) = 0 := fun q k ↦ by
    have hsum := congr_arg (fun v : SudokuEdge h w → ℝ ↦
      ∑ v₀ : Fin w, v (.cs (colPt q.1 v₀) k.1)) hc
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, Finset.sum_const_zero,
      Fintype.sum_sum_type, smul_eq_mul, h3, h5, Finset.sum_const_zero, add_zero, zero_add,
      eigVec2, mul_zero] at hsum
    simp_rw [Finset.sum_add_distrib] at hsum
    have ha2 : (∑ v₀ : Fin w, ∑ y : Fin h × NzFin w,
        c (.inr (.inl y)) * deltaDiff (colPt y.1 ⟨0, hw⟩) (colPt y.1 y.2.1) (colPt q.1 v₀)) =
        0 := by
      rw [Finset.sum_comm]; exact Finset.sum_eq_zero fun y _ ↦ by
        rw [← Finset.mul_sum]; simp [deltaDiff_colPt_colPt]
    simp only [ha2, zero_add, colBundle_colPt, deltaDiff_zero_nz hh, deltaDiff_zero_nz hn,
      sum_prod_ite_eq_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hsum
    have hw0 : (w : ℝ) ≠ 0 := by positivity
    exact (mul_eq_zero.mp hsum).resolve_left hw0
  have h1 : ∀ p : Fin w, ∀ u : NzFin h, c (.inl (p, u)) = 0 := fun p u ↦ by
    have hev := congr_fun hc (.rs (rowPt p u.1) ⟨0, hn⟩)
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, Fintype.sum_sum_type, smul_eq_mul,
      h3, h4, h5, zero_mul, Finset.sum_const_zero, add_zero, eigVec2, mul_zero,
      deltaDiff_rowPt_nz hh, Fintype.sum_prod_type, ite_and, mul_ite, mul_neg, mul_one,
      sum_ite_const', Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hev
    linarith
  have h2 : ∀ q : Fin h, ∀ v : NzFin w, c (.inr (.inl (q, v))) = 0 := fun q v ↦ by
    have hev := congr_fun hc (.cs (colPt q v.1) ⟨0, hn⟩)
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, Fintype.sum_sum_type, smul_eq_mul,
      h1, h3, h4, h5, zero_mul, mul_zero, Finset.sum_const_zero, zero_add, add_zero, eigVec2,
      deltaDiff_colPt_nz hw, Fintype.sum_prod_type, ite_and, mul_ite, mul_neg, mul_one,
      sum_ite_const', Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hev
    linarith
  rintro (⟨p, u⟩ | ⟨q, v⟩ | ⟨p, k⟩ | ⟨q, k⟩ | ⟨p, q⟩)
  exacts [h1 p u, h2 q v, h3 p k, h4 q k, h5 p q]

private lemma card_eigIdx2 {h w : ℕ} (hh : 0 < h) (hw : 0 < w) :
    Fintype.card (EigIdx2 h w) =
      w * (h - 1) + h * (w - 1) + (w - 1) * (h * w - 1) + (h - 1) * (h * w - 1) +
        (w - 1) * (h - 1) := by
  simp only [EigIdx2, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    card_nzFin (Nat.mul_pos hh hw), card_nzFin hw, card_nzFin hh]
  ring

private abbrev EigIdx1 (h w : ℕ) : Type :=
  (Fin w × NzFin h × NzFin (h * w)) ⊕ (NzFin w × Fin h × NzFin w) ⊕
    (Fin w × NzFin h × NzFin (h * w)) ⊕ (Fin h × NzFin w × NzFin (h * w)) ⊕
    (NzFin w × NzFin h × NzFin (h * w))

private def eigVec1 {h w : ℕ} (hh : 0 < h) (hw : 0 < w) :
    EigIdx1 h w → (SudokuEdge h w → ℝ)
  | .inl (p, u, j₁), .rc i j =>
      deltaDiff (rowPt p ⟨0, hh⟩) (rowPt p u.1) i * deltaDiff ⟨0, Nat.mul_pos hh hw⟩ j₁.1 j
  | .inl _, .rs _ _ | .inl _, .cs _ _ | .inl _, .bs _ _ => 0
  | .inr (.inl (p, q, v)), .rc i j =>
      deltaDiff ⟨0, Nat.mul_pos hh hw⟩ (rowPt p.1 ⟨0, hh⟩) i *
        deltaDiff (colPt q ⟨0, hw⟩) (colPt q v.1) j
  | .inr (.inl _), .rs _ _ | .inr (.inl _), .cs _ _ | .inr (.inl _), .bs _ _ => 0
  | .inr (.inr (.inl (p, u, k))), .rs i s =>
      deltaDiff (rowPt p ⟨0, hh⟩) (rowPt p u.1) i * deltaDiff ⟨0, Nat.mul_pos hh hw⟩ k.1 s
  | .inr (.inr (.inl _)), .rc _ _ | .inr (.inr (.inl _)), .cs _ _ |
      .inr (.inr (.inl _)), .bs _ _ => 0
  | .inr (.inr (.inr (.inl (q, v, k)))), .cs j s =>
      deltaDiff (colPt q ⟨0, hw⟩) (colPt q v.1) j * deltaDiff ⟨0, Nat.mul_pos hh hw⟩ k.1 s
  | .inr (.inr (.inr (.inl _))), .rc _ _ | .inr (.inr (.inr (.inl _))), .rs _ _ |
      .inr (.inr (.inr (.inl _))), .bs _ _ => 0
  | .inr (.inr (.inr (.inr (p, q, k)))), .bs ℓ s =>
      deltaDiff ⟨0, hw⟩ p.1 (boxRowBundle ℓ) * deltaDiff ⟨0, hh⟩ q.1 (boxColBundle ℓ) *
        deltaDiff ⟨0, Nat.mul_pos hh hw⟩ k.1 s
  | .inr (.inr (.inr (.inr _))), .rc _ _ | .inr (.inr (.inr (.inr _))), .rs _ _ |
      .inr (.inr (.inr (.inr _))), .cs _ _ => 0

private lemma eigVec1_mem {h w : ℕ} (hh : 0 < h) (hw : 0 < w)
    (idx : EigIdx1 h w) (e : SudokuEdge h w) : eigVec1 hh hw idx e ∈ ({-1, 0, 1} : Set ℝ) := by
  have hnz : ∀ {m : ℕ} (hm : 0 < m) (a : NzFin m) (x : Fin m),
      deltaDiff ⟨0, hm⟩ a.1 x ∈ ({-1, 0, 1} : Set ℝ) := fun hm a x ↦
    deltaDiff_mem (fun h0 ↦ a.2 (congrArg Fin.val h0.symm)) x
  have hr : ∀ (p : Fin w) (u : NzFin h) (i : Fin (h * w)),
      deltaDiff (rowPt p ⟨0, hh⟩) (rowPt p u.1) i ∈ ({-1, 0, 1} : Set ℝ) := fun p u i ↦
    deltaDiff_mem (fun h0 ↦ u.2 (congrArg Fin.val (rowPt_eq_iff.mp h0).2.symm)) i
  have h0r : ∀ (p : NzFin w) (i : Fin (h * w)),
      deltaDiff ⟨0, Nat.mul_pos hh hw⟩ (rowPt p.1 ⟨0, hh⟩) i ∈ ({-1, 0, 1} : Set ℝ) := fun p i ↦
    deltaDiff_mem (fun h0 ↦ p.2 (congrArg Fin.val
      (rowPt_eq_iff.mp (h0.symm.trans (rowPt_zero hh hw).symm)).1)) i
  have hc : ∀ (q : Fin h) (v : NzFin w) (j : Fin (h * w)),
      deltaDiff (colPt q ⟨0, hw⟩) (colPt q v.1) j ∈ ({-1, 0, 1} : Set ℝ) := fun q v j ↦
    deltaDiff_mem (fun h0 ↦ v.2 (congrArg Fin.val (colPt_eq_iff.mp h0).2.symm)) j
  rcases idx with ⟨p, u, j₁⟩ | ⟨p, q, v⟩ | ⟨p, u, k⟩ | ⟨q, v, k⟩ | ⟨p, q, k⟩ <;>
    cases e <;> simp only [eigVec1]
  · exact mul_mem_zero_pm_one (hr p u _) (hnz (Nat.mul_pos hh hw) j₁ _)
  · simp
  · simp
  · simp
  · exact mul_mem_zero_pm_one (h0r p _) (hc q v _)
  · simp
  · simp
  · simp
  · simp
  · exact mul_mem_zero_pm_one (hr p u _) (hnz (Nat.mul_pos hh hw) k _)
  · simp
  · simp
  · simp
  · simp
  · exact mul_mem_zero_pm_one (hc q v _) (hnz (Nat.mul_pos hh hw) k _)
  · simp
  · simp
  · simp
  · simp
  · exact mul_mem_zero_pm_one
      (mul_mem_zero_pm_one (hnz hw p _) (hnz hh q _)) (hnz (Nat.mul_pos hh hw) k _)

private lemma eigVec1_mulVec {h w : ℕ} (hh : 0 < h) (hw : 0 < w) (idx : EigIdx1 h w) :
    normalMatrix h w *ᵥ eigVec1 hh hw idx = (h * w : ℝ) • eigVec1 hh hw idx := by
  ext e
  rcases idx with ⟨p, u, j₁⟩ | ⟨p, q, v⟩ | ⟨p, u, k⟩ | ⟨q, v, k⟩ | ⟨p, q, k⟩ <;>
    rcases e with ⟨i, j⟩ | ⟨i, s⟩ | ⟨j, s⟩ | ⟨ℓ, s⟩ <;>
    simp only [Pi.smul_apply, smul_eq_mul, eigVec1]
  · rw [normalMatrix_mulVec_rc]; simp [eigVec1]
  · rw [normalMatrix_mulVec_rs]; simp [eigVec1, ← Finset.mul_sum]
  · rw [normalMatrix_mulVec_cs]; simp [eigVec1, ← Finset.sum_mul]
  · rw [normalMatrix_mulVec_bs]
    have hsum : ∑ c ∈ boxCells ℓ, deltaDiff (rowPt p ⟨0, hh⟩) (rowPt p u.1) c.1 *
        deltaDiff ⟨0, Nat.mul_pos hh hw⟩ j₁.1 c.2 = 0 := by
      rw [sum_boxCells_eq (f := fun r c ↦ deltaDiff (rowPt p ⟨0, hh⟩) (rowPt p u.1) r *
        deltaDiff ⟨0, Nat.mul_pos hh hw⟩ j₁.1 c)]
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul, deltaDiff_rowPt_rowPt]
      simp
    simp [eigVec1, hsum]
  · rw [normalMatrix_mulVec_rc]; simp [eigVec1]
  · rw [normalMatrix_mulVec_rs]; simp [eigVec1, ← Finset.mul_sum]
  · rw [normalMatrix_mulVec_cs]; simp [eigVec1, ← Finset.sum_mul]
  · rw [normalMatrix_mulVec_bs]
    have hsum : ∑ c ∈ boxCells ℓ, deltaDiff ⟨0, Nat.mul_pos hh hw⟩ (rowPt p.1 ⟨0, hh⟩) c.1 *
        deltaDiff (colPt q ⟨0, hw⟩) (colPt q v.1) c.2 = 0 := by
      rw [sum_boxCells_eq (f := fun r c ↦ deltaDiff ⟨0, Nat.mul_pos hh hw⟩ (rowPt p.1 ⟨0, hh⟩) r *
        deltaDiff (colPt q ⟨0, hw⟩) (colPt q v.1) c)]
      simp_rw [← Finset.mul_sum, deltaDiff_colPt_colPt, sum_ite_const']
      simp
    simp [eigVec1, hsum]
  · rw [normalMatrix_mulVec_rc]; simp [eigVec1, ← Finset.mul_sum]
  · rw [normalMatrix_mulVec_rs]; simp [eigVec1]
  · rw [normalMatrix_mulVec_cs]; simp [eigVec1, ← Finset.sum_mul]
  · rw [normalMatrix_mulVec_bs]; simp [eigVec1, ← Finset.sum_mul, sum_boxCells_deltaDiff_rowPt]
  · rw [normalMatrix_mulVec_rc]; simp [eigVec1, ← Finset.mul_sum]
  · rw [normalMatrix_mulVec_rs]; simp [eigVec1, ← Finset.sum_mul]
  · rw [normalMatrix_mulVec_cs]; simp [eigVec1]
  · rw [normalMatrix_mulVec_bs]; simp [eigVec1, ← Finset.sum_mul, sum_boxCells_deltaDiff_colPt]
  · rw [normalMatrix_mulVec_rc]; simp [eigVec1, ← Finset.mul_sum]
  · rw [normalMatrix_mulVec_rs]
    simp [eigVec1, ← Finset.mul_sum, ← Finset.sum_mul, sum_cols_colBundle]
  · rw [normalMatrix_mulVec_cs]; simp [eigVec1, ← Finset.sum_mul, sum_rows_rowBundle]
  · rw [normalMatrix_mulVec_bs]; simp [eigVec1]

private lemma linearIndependent_eigVec1 {h w : ℕ} (hh : 0 < h) (hw : 0 < w) :
    LinearIndependent ℝ (eigVec1 hh hw) := by
  have hn : 0 < h * w := Nat.mul_pos hh hw
  rw [Fintype.linearIndependent_iff]; intro c hc
  have h1 : ∀ p u j₁, c (.inl (p, u, j₁)) = 0 := fun p u j₁ ↦ by
    have hev := congr_fun hc (.rc (rowPt p u.1) j₁.1)
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, Fintype.sum_sum_type, smul_eq_mul,
      eigVec1, mul_zero, Finset.sum_const_zero, add_zero, deltaDiff_zero_rowPt_nz hh hw,
      deltaDiff_rowPt_nz hh, deltaDiff_zero_nz hn, zero_mul, Fintype.sum_prod_type, ite_and,
      mul_ite, mul_neg, mul_one, Finset.sum_neg_distrib, sum_ite_const', Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte] at hev
    linarith
  have h2 : ∀ p q v, c (.inr (.inl (p, q, v))) = 0 := fun p q v ↦ by
    have hev := congr_fun hc (.rc (rowPt p.1 ⟨0, hh⟩) (colPt q v.1))
    simpa [eigVec1, h1, deltaDiff_zero_rowPt_zero hh hw, deltaDiff_colPt_nz hw,
      Fintype.sum_prod_type, ite_and, mul_ite] using hev
  have h3 : ∀ p u k, c (.inr (.inr (.inl (p, u, k)))) = 0 := fun p u k ↦ by
    have hev := congr_fun hc (.rs (rowPt p u.1) k.1)
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, Fintype.sum_sum_type, smul_eq_mul,
      eigVec1, mul_zero, Finset.sum_const_zero, zero_add, add_zero, deltaDiff_rowPt_nz hh,
      deltaDiff_zero_nz hn, Fintype.sum_prod_type, ite_and, mul_ite, mul_neg, mul_one,
      Finset.sum_neg_distrib, sum_ite_const', Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte] at hev
    linarith
  have h4 : ∀ q v k, c (.inr (.inr (.inr (.inl (q, v, k))))) = 0 := fun q v k ↦ by
    have hev := congr_fun hc (.cs (colPt q v.1) k.1)
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, Fintype.sum_sum_type, smul_eq_mul,
      eigVec1, mul_zero, Finset.sum_const_zero, zero_add, add_zero, deltaDiff_colPt_nz hw,
      deltaDiff_zero_nz hn, Fintype.sum_prod_type, ite_and, mul_ite, mul_neg, mul_one,
      Finset.sum_neg_distrib, sum_ite_const', Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte] at hev
    linarith
  have h5 : ∀ p q k, c (.inr (.inr (.inr (.inr (p, q, k))))) = 0 := fun p q k ↦ by
    have hev := congr_fun hc (.bs (boxPt p.1 q.1) k.1)
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, Fintype.sum_sum_type, smul_eq_mul,
      eigVec1, mul_zero, Finset.sum_const_zero, zero_add, boxRowBundle_boxPt,
      boxColBundle_boxPt, deltaDiff_zero_nz hw, deltaDiff_zero_nz hh, deltaDiff_zero_nz hn,
      sum_prod3_ite_eq_neg] at hev
    linarith
  rintro (⟨p, u, j₁⟩ | ⟨p, q, v⟩ | ⟨p, u, k⟩ | ⟨q, v, k⟩ | ⟨p, q, k⟩)
  exacts [h1 p u j₁, h2 p q v, h3 p u k, h4 q v k, h5 p q k]

private lemma card_eigIdx1 {h w : ℕ} (hh : 0 < h) (hw : 0 < w) :
    Fintype.card (EigIdx1 h w) =
      w * (h - 1) * (h * w - 1) + (w - 1) * h * (w - 1) + w * (h - 1) * (h * w - 1) +
        h * (w - 1) * (h * w - 1) + (w - 1) * (h - 1) * (h * w - 1) := by
  simp only [EigIdx1, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    card_nzFin (Nat.mul_pos hh hw), card_nzFin hw, card_nzFin hh]
  ring

/-! ### Dimension sum, Proposition 4.1 (`prop:Mspec`), and eigenbasis extensionality -/

private lemma eigenspace_normalMatrix_pinch {h w : ℕ} (hh : 2 ≤ h) (hw : 2 ≤ w) :
    let E : Fin 5 → Submodule ℝ (SudokuEdge h w → ℝ) :=
      fun j ↦ Module.End.eigenspace (Matrix.toLin' (normalMatrix h w)) ((j.1 : ℝ) * (h * w : ℝ))
    Module.finrank ℝ (E 0) = 3 * (h * w) + (h + w) * (h * w - 1) ∧
    Module.finrank ℝ (E 1) = Fintype.card (EigIdx1 h w) ∧
    Module.finrank ℝ (E 2) = Fintype.card (EigIdx2 h w) ∧
    Module.finrank ℝ (E 3) = Fintype.card (EigIdx3 h w) ∧
    Module.finrank ℝ (E 4) = 1 ∧ ⨆ j : Fin 5, E j = ⊤ := by
  have hh0 : 0 < h := by omega
  have hw0 : 0 < w := by omega
  have hn0 : 0 < h * w := Nat.mul_pos hh0 hw0
  let T := Matrix.toLin' (normalMatrix h w)
  let E : Fin 5 → Submodule ℝ (SudokuEdge h w → ℝ) :=
    fun j ↦ Module.End.eigenspace T ((j.1 : ℝ) * (h * w : ℝ))
  have hT (v) : T v = normalMatrix h w *ᵥ v := Matrix.toLin'_apply _ v
  have hE0 : Module.finrank ℝ (E 0) = 3 * (h * w) + (h + w) * (h * w - 1) := by
    have h0 : E 0 = LinearMap.ker T := by simp [E, Module.End.eigenspace_zero]
    rw [h0]; exact finrank_ker_normalMatrix hh hw
  have hE1 : Fintype.card (EigIdx1 h w) ≤ Module.finrank ℝ (E 1) := by
    rw [← finrank_span_eq_card (linearIndependent_eigVec1 hh0 hw0)]
    refine Submodule.finrank_mono (Submodule.span_le.mpr ?_)
    rintro _ ⟨i, rfl⟩; change eigVec1 hh0 hw0 i ∈ E 1
    rw [Module.End.mem_eigenspace_iff, hT, eigVec1_mulVec]; simp
  have hE2 : Fintype.card (EigIdx2 h w) ≤ Module.finrank ℝ (E 2) := by
    rw [← finrank_span_eq_card (linearIndependent_eigVec2 hh0 hw0)]
    refine Submodule.finrank_mono (Submodule.span_le.mpr ?_)
    rintro _ ⟨i, rfl⟩; change eigVec2 hh0 hw0 i ∈ E 2
    rw [Module.End.mem_eigenspace_iff, hT, eigVec2_mulVec]; simp
  have hE3 : Fintype.card (EigIdx3 h w) ≤ Module.finrank ℝ (E 3) := by
    rw [← finrank_span_eq_card (linearIndependent_eigVec3 hh0 hw0)]
    refine Submodule.finrank_mono (Submodule.span_le.mpr ?_)
    rintro _ ⟨i, rfl⟩; change eigVec3 hh0 hw0 i ∈ E 3
    rw [Module.End.mem_eigenspace_iff, hT, eigVec3_mulVec]; simp
  have hE4 : 1 ≤ Module.finrank ℝ (E 4) := by
    have hmem : (1 : SudokuEdge h w → ℝ) ∈ E 4 := by
      rw [Module.End.mem_eigenspace_iff, hT, normalMatrix_mulVec_ones]; simp
    have hne : (1 : SudokuEdge h w → ℝ) ≠ 0 := fun h0 ↦ by
      simpa using congr_fun h0 (.rc ⟨0, hn0⟩ ⟨0, hn0⟩)
    rw [← finrank_span_singleton (K := ℝ) hne]
    exact Submodule.finrank_mono ((Submodule.span_singleton_le_iff_mem _ _).mpr hmem)
  have hinj : Function.Injective (fun j : Fin 5 ↦ (j.1 : ℝ) * (h * w : ℝ)) := fun a b hab ↦
    Fin.ext (Nat.cast_injective (mul_right_cancel₀ (by positivity : (h * w : ℝ) ≠ 0) hab))
  have hind : iSupIndep E := (Module.End.eigenspaces_iSupIndep T).comp hinj
  have hsum_le : Module.finrank ℝ (E 0) + Module.finrank ℝ (E 1) + Module.finrank ℝ (E 2) +
      Module.finrank ℝ (E 3) + Module.finrank ℝ (E 4) ≤ 4 * (h * w) ^ 2 := by
    have hsum : ∑ j : Fin 5, Module.finrank ℝ (E j) = Module.finrank ℝ ↥(⨆ j : Fin 5, E j) :=
      (TauCeti.finrank_iSup_eq_sum_finrank_of_iSupIndep hind).symm
    have hle : Module.finrank ℝ ↥(⨆ j : Fin 5, E j) ≤ 4 * (h * w) ^ 2 :=
      (Submodule.finrank_le _).trans_eq (by rw [Module.finrank_pi, card_sudokuEdge])
    rw [Fin.sum_univ_five] at hsum; omega
  have htot : (3 * (h * w) + (h + w) * (h * w - 1)) + Fintype.card (EigIdx1 h w) +
      Fintype.card (EigIdx2 h w) + Fintype.card (EigIdx3 h w) + 1 = 4 * (h * w) ^ 2 := by
    rw [card_eigIdx1 hh0 hw0, card_eigIdx2 hh0 hw0, card_eigIdx3 hh0 hw0]
    have h3 : 3 ≤ h * w + h + w := by omega
    zify [hh0, hw0, hn0, h3]; ring
  have h1 : Module.finrank ℝ (E 1) = Fintype.card (EigIdx1 h w) := by omega
  have h2 : Module.finrank ℝ (E 2) = Fintype.card (EigIdx2 h w) := by omega
  have h3 : Module.finrank ℝ (E 3) = Fintype.card (EigIdx3 h w) := by omega
  have h4 : Module.finrank ℝ (E 4) = 1 := by omega
  have htop : ⨆ j : Fin 5, E j = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [TauCeti.finrank_iSup_eq_sum_finrank_of_iSupIndep hind, Fin.sum_univ_five,
      Module.finrank_pi, card_sudokuEdge]
    omega
  exact ⟨hE0, h1, h2, h3, h4, htop⟩

/-- Proposition 4.1: for `h, w ≥ 2`, the eigenvalues of `normalMatrix h w`
are precisely `0, n, 2n, 3n, 4n` (`n = h * w`). -/
theorem hasEigenvalue_normalMatrix_iff {h w : ℕ} (hh : 2 ≤ h) (hw : 2 ≤ w) (μ : ℝ) :
    Module.End.HasEigenvalue (Matrix.toLin' (normalMatrix h w)) μ ↔
      ∃ j : Fin 5, μ = (j.1 : ℝ) * (h * w : ℝ) := by
  have hpinch := eigenspace_normalMatrix_pinch hh hw
  let T := Matrix.toLin' (normalMatrix h w)
  let E : Fin 5 → Submodule ℝ (SudokuEdge h w → ℝ) :=
    fun j ↦ Module.End.eigenspace T ((j.1 : ℝ) * (h * w : ℝ))
  constructor
  · intro hμ; by_contra hnot
    have hnot_mem : μ ∉ Set.range (fun j : Fin 5 ↦ (j.1 : ℝ) * (h * w : ℝ)) := by
      simpa [Set.mem_range, eq_comm] using hnot
    have hdisj : Disjoint (Module.End.eigenspace T μ)
        (⨆ a ∈ Set.range (fun j : Fin 5 ↦ (j.1 : ℝ) * (h * w : ℝ)), Module.End.eigenspace T a) :=
      (Module.End.eigenspaces_iSupIndep T).disjoint_biSup hnot_mem
    rw [iSup_range] at hdisj
    change Disjoint (Module.End.eigenspace T μ) (⨆ j : Fin 5, E j) at hdisj
    rw [hpinch.2.2.2.2.2, disjoint_top] at hdisj
    exact (Module.End.hasEigenvalue_iff.mp hμ) hdisj
  · rintro ⟨j, rfl⟩; rw [Module.End.hasEigenvalue_iff]
    have hpos : 0 < Module.finrank ℝ (E j) := by
      fin_cases j
      · change 0 < Module.finrank ℝ (E 0); rw [hpinch.1]; positivity
      · have h1 := hpinch.2.1; rw [card_eigIdx1 (by omega) (by omega)] at h1
        have hn4 : 4 ≤ h * w := by nlinarith
        have hpos1 : 0 < w * (h - 1) * (h * w - 1) :=
          Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
        change 0 < Module.finrank ℝ (E 1); rw [h1]; exact Nat.add_pos_left (by positivity) _
      · have h2 := hpinch.2.2.1; rw [card_eigIdx2 (by omega) (by omega)] at h2
        have hpos2 : 0 < w * (h - 1) := Nat.mul_pos (by omega) (by omega)
        change 0 < Module.finrank ℝ (E 2); rw [h2]; exact Nat.add_pos_left (by positivity) _
      · have h3 := hpinch.2.2.2.1; rw [card_eigIdx3 (by omega) (by omega)] at h3
        have hn4 : 4 ≤ h * w := by nlinarith
        change 0 < Module.finrank ℝ (E 3); rw [h3]; omega
      · change 0 < Module.finrank ℝ (E 4); rw [hpinch.2.2.2.2.1]; omega
    intro hbot; change E j = ⊥ at hbot; rw [hbot, finrank_bot] at hpos; omega

private lemma kernelGenerators_mem_zero_pm_one {h w : ℕ} {v : SudokuEdge h w → ℝ}
    (hv : v ∈ kernelGenerators h w) (e : SudokuEdge h w) : v e ∈ ({-1, 0, 1} : Set ℝ) := by
  have hite {P : Prop} [Decidable P] (a : ℝ) (ha : a ∈ ({-1, 0, 1} : Set ℝ)) :
      (if P then a else 0) ∈ ({-1, 0, 1} : Set ℝ) := by split_ifs <;> simp [ha]
  rw [kernelGenerators_def] at hv
  rcases hv with ((((⟨i, rfl⟩ | ⟨j, rfl⟩) | ⟨k, rfl⟩) | ⟨ℓ, rfl⟩) | hv) | hv
  · cases e <;> simp [kerVecRow_rc, kerVecRow_rs, kerVecRow_cs, kerVecRow_bs, hite]
  · cases e <;> simp [kerVecCol_rc, kerVecCol_rs, kerVecCol_cs, kerVecCol_bs, hite]
  · cases e <;> simp [kerVecSym_rc, kerVecSym_rs, kerVecSym_cs, kerVecSym_bs, hite]
  · cases e <;> simp [kerVecBox_rc, kerVecBox_rs, kerVecBox_cs, kerVecBox_bs, hite]
  · rcases Set.mem_iUnion.mp hv with ⟨p, k, rfl⟩
    cases e <;> simp [kerVecRowBundle_rc, kerVecRowBundle_rs, kerVecRowBundle_cs,
      kerVecRowBundle_bs, hite]
  · rcases Set.mem_iUnion.mp hv with ⟨q, k, rfl⟩
    cases e <;> simp [kerVecColBundle_rc, kerVecColBundle_rs, kerVecColBundle_cs,
      kerVecColBundle_bs, hite]

private lemma exists_basis_of_zero_pm_one {h w : ℕ} {ι : Type} [Fintype ι] (μ : ℝ)
    (v : ι → SudokuEdge h w → ℝ) (hv_eig : ∀ i, normalMatrix h w *ᵥ v i = μ • v i)
    (hv_li : LinearIndependent ℝ v)
    (hv_card : Fintype.card ι =
      Module.finrank ℝ (Module.End.eigenspace (Matrix.toLin' (normalMatrix h w)) μ))
    (hv_mem : ∀ i e, v i e ∈ ({-1, 0, 1} : Set ℝ)) :
    ∃ (κ : Type) (_ : Fintype κ)
      (B : Module.Basis κ ℝ (Module.End.eigenspace (Matrix.toLin' (normalMatrix h w)) μ)),
      ∀ i e, (B i : SudokuEdge h w → ℝ) e ∈ ({-1, 0, 1} : Set ℝ) := by
  let E := Module.End.eigenspace (Matrix.toLin' (normalMatrix h w)) μ
  let f : ι → E := fun i ↦ ⟨v i, by rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply, hv_eig]⟩
  have hli : LinearIndependent ℝ f := hv_li.of_comp E.subtype
  let B := basisOfLinearIndependentOfCardEqFinrank' f hli hv_card
  refine ⟨ι, inferInstance, B, fun i e ↦ ?_⟩
  have hcoe : (B i : SudokuEdge h w → ℝ) = v i :=
    congrArg E.subtype (congrFun (coe_basisOfLinearIndependentOfCardEqFinrank' f hli hv_card) i)
  rw [hcoe]; exact hv_mem i e

/-- Proposition 4.1: every eigenspace of `normalMatrix h w` (`h, w ≥ 2`)
admits a basis of eigenvectors with entries in `{-1, 0, 1}`. -/
theorem exists_zero_pm_one_basis_eigenspace {h w : ℕ} (hh : 2 ≤ h) (hw : 2 ≤ w) (j : Fin 5) :
    ∃ (ι : Type) (_ : Fintype ι)
      (B : Module.Basis ι ℝ (Module.End.eigenspace (Matrix.toLin' (normalMatrix h w))
        ((j.1 : ℝ) * (h * w : ℝ)))),
      ∀ i e, (B i : SudokuEdge h w → ℝ) e ∈ ({-1, 0, 1} : Set ℝ) := by
  have hh0 : 0 < h := by omega
  have hw0 : 0 < w := by omega
  have hpinch := eigenspace_normalMatrix_pinch hh hw
  fin_cases j
  · obtain ⟨b, hb_sub, hb_span, hb_li⟩ := exists_linearIndependent ℝ (kernelGenerators h w)
    let _ : Fintype b := hb_li.setFinite.fintype
    have heq : Submodule.span ℝ (Set.range ((↑) : b → SudokuEdge h w → ℝ)) =
        Module.End.eigenspace (Matrix.toLin' (normalMatrix h w))
          (((0 : Fin 5).1 : ℝ) * (h * w : ℝ)) := by
      simp [hb_span, span_kernelGenerators_eq_ker, Module.End.eigenspace_zero]
    refine ⟨b, inferInstance, (Module.Basis.span hb_li).map (LinearEquiv.ofEq _ _ heq),
      fun x e ↦ ?_⟩
    simpa [Module.Basis.map_apply, Module.Basis.span_apply] using
      kernelGenerators_mem_zero_pm_one (hb_sub x.2) e
  · exact exists_basis_of_zero_pm_one _ (eigVec1 hh0 hw0)
      (fun i ↦ by simpa using eigVec1_mulVec hh0 hw0 i)
      (linearIndependent_eigVec1 hh0 hw0) hpinch.2.1.symm (eigVec1_mem hh0 hw0)
  · exact exists_basis_of_zero_pm_one _ (eigVec2 hh0 hw0)
      (fun i ↦ by simpa using eigVec2_mulVec hh0 hw0 i)
      (linearIndependent_eigVec2 hh0 hw0) hpinch.2.2.1.symm (eigVec2_mem hh0 hw0)
  · exact exists_basis_of_zero_pm_one _ (eigVec3 hh0 hw0)
      (fun i ↦ by simpa using eigVec3_mulVec hh0 hw0 i)
      (linearIndependent_eigVec3 hh0 hw0) hpinch.2.2.2.1.symm (eigVec3_mem hh0 hw0)
  · refine exists_basis_of_zero_pm_one _ (fun _ : Unit ↦ (1 : SudokuEdge h w → ℝ))
      (fun _ ↦ by simpa using normalMatrix_mulVec_ones h w) ?_ ?_ (fun _ _ ↦ by simp)
    · rw [Fintype.linearIndependent_iff]; intro c hc _
      simpa using congr_fun hc (.rc ⟨0, Nat.mul_pos hh0 hw0⟩ ⟨0, Nat.mul_pos hh0 hw0⟩)
    · simpa using hpinch.2.2.2.2.1.symm

/-- Two square matrices indexed by `SudokuEdge h w` are equal if they agree on all vectors in the
five eigenspaces `θ_j = j * n` (`j = 0, ..., 4`) of `normalMatrix h w`. -/
theorem eq_of_eq_on_normalMatrix_eigenbasis {h w : ℕ} (hh : 2 ≤ h) (hw : 2 ≤ w)
    {X Y : Matrix (SudokuEdge h w) (SudokuEdge h w) ℝ}
    (h_eq : ∀ j : Fin 5, ∀ v ∈ Module.End.eigenspace (Matrix.toLin' (normalMatrix h w))
      ((j.1 : ℝ) * (h * w : ℝ)), X *ᵥ v = Y *ᵥ v) : X = Y := by
  apply Matrix.toLin'.injective
  refine LinearMap.ext fun v ↦ ?_
  have hle : (⨆ j : Fin 5, Module.End.eigenspace (Matrix.toLin' (normalMatrix h w))
      ((j.1 : ℝ) * (h * w : ℝ))) ≤ LinearMap.eqLocus (Matrix.toLin' X) (Matrix.toLin' Y) :=
    iSup_le fun j w hw ↦ by simpa [Matrix.toLin'_apply] using h_eq j w hw
  rw [(eigenspace_normalMatrix_pinch hh hw).2.2.2.2.2] at hle
  exact hle trivial

/-! ### Spectral projectors `E₀, ..., E₄`, generalized inverse `M⁺`, and `\eqref{eq:A-inv}` -/

private noncomputable def lagrangeFactor (h w : ℕ) (j m : Fin 5) :
    Matrix (SudokuEdge h w) (SudokuEdge h w) ℝ :=
  (((j.1 : ℝ) - (m.1 : ℝ)) * (h * w : ℝ))⁻¹ •
    (normalMatrix h w - ((m.1 : ℝ) * (h * w : ℝ)) • 1)

/-- Spectral projector `E_j` onto the `θ_j = j * n` eigenspace of `normalMatrix h w`, defined as
the Lagrange interpolating polynomial in `normalMatrix h w`. -/
noncomputable def eigenProj (h w : ℕ) (j : Fin 5) :
    Matrix (SudokuEdge h w) (SudokuEdge h w) ℝ :=
  (((List.finRange 5).filter (· ≠ j)).map (lagrangeFactor h w j)).prod

/-- Definitional expansion of `eigenProj h w j` as a Lagrange interpolating product. -/
theorem eigenProj_def (h w : ℕ) (j : Fin 5) :
    eigenProj h w j =
      (((List.finRange 5).filter (· ≠ j)).map fun m ↦
        (((j.1 : ℝ) - (m.1 : ℝ)) * (h * w : ℝ))⁻¹ •
          (normalMatrix h w - ((m.1 : ℝ) * (h * w : ℝ)) • 1)).prod := by rfl

private lemma commute_lagrangeFactor (h w : ℕ) (j m₁ m₂ : Fin 5) :
    Commute (lagrangeFactor h w j m₁) (lagrangeFactor h w j m₂) :=
  (((Commute.refl (normalMatrix h w)).sub_right
    (Commute.smul_right (Commute.one_right _) _)).sub_left
    ((Commute.one_left _).smul_left _)).smul_left _ |>.smul_right _

private lemma list_prod_transpose_of_symm_comm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : List (Matrix ι ι ℝ))
    (hsym : ∀ A ∈ L, Aᵀ = A) (hcomm : ∀ A ∈ L, ∀ B ∈ L, Commute A B) : (L.prod)ᵀ = L.prod := by
  induction L with
  | nil => simp
  | cons A L ih =>
    have hAL : Commute A L.prod :=
      Commute.list_prod_right L A fun B hB ↦ hcomm A (by simp) B (by simp [hB])
    rw [List.prod_cons, Matrix.transpose_mul, hsym A (by simp),
      ih (fun B hB ↦ hsym B (by simp [hB]))
        (fun B hB C hC ↦ hcomm B (by simp [hB]) C (by simp [hC])),
      ← hAL.eq]

/-- Every spectral projector `eigenProj h w j` is symmetric. -/
@[simp] theorem transpose_eigenProj (h w : ℕ) (j : Fin 5) :
    (eigenProj h w j)ᵀ = eigenProj h w j := by
  refine list_prod_transpose_of_symm_comm _ ?_ ?_
  · intro A hA; rw [List.mem_map] at hA; rcases hA with ⟨m, _, rfl⟩
    simp [lagrangeFactor, transpose_normalMatrix]
  · intro A hA B hB
    rw [List.mem_map] at hA hB
    rcases hA with ⟨m₁, _, rfl⟩; rcases hB with ⟨m₂, _, rfl⟩
    exact commute_lagrangeFactor h w j m₁ m₂

/-- Every spectral projector `E_j` belongs to the Sudoku adjacency algebra `𝔄`. -/
theorem eigenProj_mem_sudokuAdjacencyAlgebra {h w : ℕ} (hh : 2 ≤ h) (hw : 2 ≤ w) (j : Fin 5) :
    eigenProj h w j ∈ sudokuAdjacencyAlgebra h w := by
  have hcoh := isCoherentAlgebra_sudokuAdjacencyAlgebra hh hw
  have hfac : ∀ m : Fin 5, lagrangeFactor h w j m ∈ sudokuAdjacencyAlgebra h w := fun m ↦
    Submodule.smul_mem _ _ (Submodule.sub_mem _ (normalMatrix_mem_sudokuAdjacencyAlgebra h w)
      (Submodule.smul_mem _ _ hcoh.one_mem))
  have hprod : ∀ L : List (Matrix (SudokuEdge h w) (SudokuEdge h w) ℝ),
      (∀ A ∈ L, A ∈ sudokuAdjacencyAlgebra h w) → L.prod ∈ sudokuAdjacencyAlgebra h w := by
    intro L hL; induction L with
    | nil => exact hcoh.one_mem
    | cons A L ih =>
      rw [List.prod_cons]
      exact hcoh.mul_mem A (hL A (by simp)) L.prod (ih fun B hB ↦ hL B (by simp [hB]))
  refine hprod _ fun A hA ↦ ?_
  rw [List.mem_map] at hA; rcases hA with ⟨m, _, rfl⟩; exact hfac m

private lemma eigenProj_mulVec_of_mem_eigenspace {h w : ℕ} (hh : 2 ≤ h) (hw : 2 ≤ w)
    (j i : Fin 5) {v : SudokuEdge h w → ℝ}
    (hv : v ∈ Module.End.eigenspace (Matrix.toLin' (normalMatrix h w))
      ((i.1 : ℝ) * (h * w : ℝ))) :
    eigenProj h w j *ᵥ v = if i = j then v else 0 := by
  have hMv : normalMatrix h w *ᵥ v = ((i.1 : ℝ) * (h * w : ℝ)) • v := by
    simpa [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply] using hv
  let c : Fin 5 → ℝ := fun m ↦
    (((j.1 : ℝ) - (m.1 : ℝ)) * (h * w : ℝ))⁻¹ * (((i.1 : ℝ) - (m.1 : ℝ)) * (h * w : ℝ))
  have hfac : ∀ m : Fin 5, lagrangeFactor h w j m *ᵥ v = c m • v := fun m ↦ by
    rw [lagrangeFactor, Matrix.smul_mulVec, Matrix.sub_mulVec, hMv, Matrix.smul_mulVec,
      Matrix.one_mulVec, ← sub_smul, smul_smul]
    congr 1; simp only [c]; ring
  have hlist : ∀ L : List (Fin 5),
      (L.map (lagrangeFactor h w j)).prod *ᵥ v = (L.map c).prod • v := by
    intro L; induction L with
    | nil => simp
    | cons m L ih =>
      rw [List.map_cons, List.prod_cons, ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hfac,
        smul_smul, List.map_cons, List.prod_cons, mul_comm]
  rw [eigenProj, hlist]
  have hn0 : (h * w : ℝ) ≠ 0 := by positivity
  by_cases hij : i = j
  · subst hij
    have hall : ∀ x ∈ (((List.finRange 5).filter (· ≠ i)).map c), x = 1 := by
      intro x hx; rw [List.mem_map] at hx; rcases hx with ⟨m, hm, rfl⟩
      have hne : m ≠ i := by simpa [List.mem_filter] using hm
      have hsub : (i.1 : ℝ) - (m.1 : ℝ) ≠ 0 := sub_ne_zero.mpr
        (Nat.cast_injective.ne (Fin.val_injective.ne hne.symm))
      exact inv_mul_cancel₀ (mul_ne_zero hsub hn0)
    rw [ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), List.prod_eq_one hall, one_smul]
  · have hmem : 0 ∈ (((List.finRange 5).filter (· ≠ j)).map c) :=
      List.mem_map.mpr ⟨i, List.mem_filter.mpr ⟨List.mem_finRange i, by simpa using hij⟩,
        by simp [c]⟩
    rw [ite_eq_right_iff.mpr (fun h ↦ (hij h).elim), List.prod_eq_zero hmem, zero_smul]

/-- Spectral projectors are pairwise orthogonal idempotents: `E_i * E_j = δ_{i,j} E_i`. -/
theorem eigenProj_mul_eigenProj {h w : ℕ} (hh : 2 ≤ h) (hw : 2 ≤ w) (i j : Fin 5) :
    eigenProj h w i * eigenProj h w j = if i = j then eigenProj h w i else 0 := by
  refine eq_of_eq_on_normalMatrix_eigenbasis hh hw fun k v hv ↦ ?_
  rw [← Matrix.mulVec_mulVec, eigenProj_mulVec_of_mem_eigenspace hh hw j k hv]
  by_cases hkj : k = j
  · subst hkj; simp only [↓reduceIte, eigenProj_mulVec_of_mem_eigenspace hh hw i k hv]
    by_cases hik : i = k
    · subst hik; simp [eigenProj_mulVec_of_mem_eigenspace hh hw i i hv]
    · simp [hik, Ne.symm hik]
  · simp only [hkj, ↓reduceIte, Matrix.mulVec_zero]
    split_ifs with hij
    · subst hij; rw [eigenProj_mulVec_of_mem_eigenspace hh hw i k hv, ite_eq_right_iff.mpr
        fun h ↦ (hkj h).elim]
    · simp

/-- Resolution of the identity: `∑_{j=0}^4 E_j = I`. -/
theorem sum_eigenProj {h w : ℕ} (hh : 2 ≤ h) (hw : 2 ≤ w) :
    ∑ j : Fin 5, eigenProj h w j = 1 := by
  refine eq_of_eq_on_normalMatrix_eigenbasis hh hw fun k v hv ↦ ?_
  rw [Matrix.sum_mulVec, Matrix.one_mulVec]
  simp_rw [eigenProj_mulVec_of_mem_eigenspace hh hw _ k hv]; simp

/-- Spectral decomposition: `M = ∑_{j=0}^4 (j * n) • E_j`. -/
theorem spectral_normalMatrix {h w : ℕ} (hh : 2 ≤ h) (hw : 2 ≤ w) :
    normalMatrix h w = ∑ j : Fin 5, ((j.1 : ℝ) * (h * w : ℝ)) • eigenProj h w j := by
  refine eq_of_eq_on_normalMatrix_eigenbasis hh hw fun k v hv ↦ ?_
  have hMv : normalMatrix h w *ᵥ v = ((k.1 : ℝ) * (h * w : ℝ)) • v := by
    simpa [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply] using hv
  rw [hMv, Matrix.sum_mulVec]
  simp_rw [Matrix.smul_mulVec, eigenProj_mulVec_of_mem_eigenspace hh hw _ k hv, smul_ite, smul_zero]
  simp

/-- Identification `E₀ = K` (`kernelProj h w`). -/
theorem eigenProj_zero_eq_kernelProj {h w : ℕ} (hh : 2 ≤ h) (hw : 2 ≤ w) :
    eigenProj h w 0 = kernelProj h w := by
  refine eq_of_eq_on_normalMatrix_eigenbasis hh hw fun k v hv ↦ ?_
  rw [eigenProj_mulVec_of_mem_eigenspace hh hw 0 k hv]
  have hMv : normalMatrix h w *ᵥ v = ((k.1 : ℝ) * (h * w : ℝ)) • v := by
    simpa [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply] using hv
  by_cases hk : k = 0
  · subst hk; simp only [↓reduceIte]
    exact (kernelProj_mulVec_eq_self_iff.mpr (by simpa using hMv)).symm
  · simp only [hk, ↓reduceIte]
    have hk_ne : (k.1 : ℝ) * (h * w : ℝ) ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.mpr (fun h0 ↦ hk (Fin.ext h0))) (by positivity)
    have hv_eq : v = ((k.1 : ℝ) * (h * w : ℝ))⁻¹ • (normalMatrix h w *ᵥ v) := by
      rw [hMv, smul_smul, inv_mul_cancel₀ hk_ne, one_smul]
    rw [hv_eq, Matrix.mulVec_smul, Matrix.mulVec_mulVec, kernelProj_mul_normalMatrix,
      Matrix.zero_mulVec, smul_zero]

/-- Identification `E₄ = (1 / (4n^2)) • J`. -/
theorem eigenProj_four_eq_allOnes {h w : ℕ} (hh : 2 ≤ h) (hw : 2 ≤ w) :
    eigenProj h w 4 = (1 / (4 * ((h * w : ℝ) ^ 2))) • Matrix.of (fun _ _ ↦ 1) := by
  let J : Matrix (SudokuEdge h w) (SudokuEdge h w) ℝ := Matrix.of (fun _ _ ↦ 1)
  have hJ_mulVec : ∀ v : SudokuEdge h w → ℝ, J *ᵥ v = (1 ⬝ᵥ v) • 1 := fun v ↦ by
    ext e; simp [J, Matrix.mulVec, dotProduct]
  refine eq_of_eq_on_normalMatrix_eigenbasis hh hw fun k v hv ↦ ?_
  rw [eigenProj_mulVec_of_mem_eigenspace hh hw 4 k hv, Matrix.smul_mulVec, hJ_mulVec]
  have hMv : normalMatrix h w *ᵥ v = ((k.1 : ℝ) * (h * w : ℝ)) • v := by
    simpa [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply] using hv
  by_cases hk : k = 4
  · subst hk
    let E4 := Module.End.eigenspace (Matrix.toLin' (normalMatrix h w))
      (((4 : Fin 5).1 : ℝ) * (h * w : ℝ))
    have h1_mem : (1 : SudokuEdge h w → ℝ) ∈ E4 := by
      dsimp only [E4]; rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply,
        normalMatrix_mulVec_ones]
      simp
    have h1_ne : (1 : SudokuEdge h w → ℝ) ≠ 0 := fun h0 ↦ by
      simpa using congr_fun h0 (.rc ⟨0, by nlinarith⟩ ⟨0, by nlinarith⟩)
    have hspan : Submodule.span ℝ {(⟨1, h1_mem⟩ : E4)} = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [finrank_span_singleton (K := ℝ) (by simpa [Subtype.ext_iff] using h1_ne),
        (eigenspace_normalMatrix_pinch hh hw).2.2.2.2.1]
    have hv_mem : (⟨v, hv⟩ : E4) ∈ Submodule.span ℝ {(⟨1, h1_mem⟩ : E4)} := by
      rw [hspan]; trivial
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hv_mem
    have hvc : v = c • 1 := by simpa using (congrArg Subtype.val hc).symm
    have hdot : (1 : SudokuEdge h w → ℝ) ⬝ᵥ (c • 1) = (4 * (h * w : ℝ) ^ 2) * c := by
      simp [dotProduct, card_sudokuEdge]
    have hn4 : (4 * (h * w : ℝ) ^ 2) ≠ 0 := by positivity
    simp only [↓reduceIte]; rw [hvc, hdot, smul_smul]; congr 1; field_simp [hn4]
  · simp only [hk, ↓reduceIte]
    have hdot_eq : (4 * (h * w : ℝ)) * (1 ⬝ᵥ v) = ((k.1 : ℝ) * (h * w : ℝ)) * (1 ⬝ᵥ v) := by
      calc (4 * (h * w : ℝ)) * (1 ⬝ᵥ v)
          = ((4 * (h * w : ℝ)) • (1 : SudokuEdge h w → ℝ)) ⬝ᵥ v := by
              rw [smul_dotProduct, smul_eq_mul]
        _ = (normalMatrix h w *ᵥ 1) ⬝ᵥ v := by rw [normalMatrix_mulVec_ones]
        _ = (1 ᵥ* (normalMatrix h w)ᵀ) ⬝ᵥ v := by rw [Matrix.vecMul_transpose]
        _ = (1 ᵥ* normalMatrix h w) ⬝ᵥ v := by rw [transpose_normalMatrix]
        _ = (1 : SudokuEdge h w → ℝ) ⬝ᵥ (normalMatrix h w *ᵥ v) :=
              (Matrix.dotProduct_mulVec _ _ _).symm
        _ = ((k.1 : ℝ) * (h * w : ℝ)) * (1 ⬝ᵥ v) := by
              rw [hMv, dotProduct_smul, smul_eq_mul]
    have hcoeff_ne : (4 * (h * w : ℝ)) ≠ (k.1 : ℝ) * (h * w : ℝ) := by
      have hk4 : (4 : ℝ) ≠ (k.1 : ℝ) := fun h4 ↦ hk (Fin.ext (Nat.cast_injective h4.symm))
      exact fun h ↦ hk4 (mul_right_cancel₀ (by positivity) h)
    have hdot0 : (1 : SudokuEdge h w → ℝ) ⬝ᵥ v = 0 := by
      by_contra hnz; exact hcoeff_ne (mul_right_cancel₀ hnz hdot_eq)
    simp [hdot0]

/-- Spectral generalized inverse `M⁺ = (1 / n) * (E₁ + (1/2) E₂ + (1/3) E₃ + (1/4) E₄)` of
`normalMatrix h w`. -/
noncomputable def normalGenInv (h w : ℕ) : Matrix (SudokuEdge h w) (SudokuEdge h w) ℝ :=
  (1 / (h * w : ℝ)) •
    ((1 : ℝ) • eigenProj h w 1 + (1 / 2 : ℝ) • eigenProj h w 2 +
     (1 / 3 : ℝ) • eigenProj h w 3 + (1 / 4 : ℝ) • eigenProj h w 4)

/-- Definitional formula for the spectral generalized inverse `normalGenInv h w`. -/
theorem normalGenInv_def (h w : ℕ) :
    normalGenInv h w =
      (1 / (h * w : ℝ)) •
        ((1 : ℝ) • eigenProj h w 1 + (1 / 2 : ℝ) • eigenProj h w 2 +
         (1 / 3 : ℝ) • eigenProj h w 3 + (1 / 4 : ℝ) • eigenProj h w 4) := by rfl

/-- Shifted normal matrix `A = M + η K` (`normalMatrix h w + η • kernelProj h w`). -/
noncomputable def shiftedNormalMatrix (h w : ℕ) (η : ℝ) :
    Matrix (SudokuEdge h w) (SudokuEdge h w) ℝ :=
  normalMatrix h w + η • kernelProj h w

/-- Definitional formula for the shifted normal matrix `shiftedNormalMatrix h w η`. -/
theorem shiftedNormalMatrix_def (h w : ℕ) (η : ℝ) :
    shiftedNormalMatrix h w η = normalMatrix h w + η • kernelProj h w := by rfl

private lemma normalGenInv_mulVec_of_mem_eigenspace {h w : ℕ} (hh : 2 ≤ h) (hw : 2 ≤ w)
    (k : Fin 5) {v : SudokuEdge h w → ℝ}
    (hv : v ∈ Module.End.eigenspace (Matrix.toLin' (normalMatrix h w))
      ((k.1 : ℝ) * (h * w : ℝ))) :
    normalGenInv h w *ᵥ v = if k = 0 then 0 else ((k.1 : ℝ) * (h * w : ℝ))⁻¹ • v := by
  rw [normalGenInv_def, Matrix.smul_mulVec]
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, eigenProj_mulVec_of_mem_eigenspace hh hw _ k hv]
  fin_cases k <;> simp [smul_smul, mul_comm]

/-- `M * M⁺ = I - K`. -/
theorem normalMatrix_mul_normalGenInv {h w : ℕ} (hh : 2 ≤ h) (hw : 2 ≤ w) :
    normalMatrix h w * normalGenInv h w = 1 - kernelProj h w := by
  have hn0 : (h * w : ℝ) ≠ 0 := by positivity
  refine eq_of_eq_on_normalMatrix_eigenbasis hh hw fun k v hv ↦ ?_
  have hMv : normalMatrix h w *ᵥ v = ((k.1 : ℝ) * (h * w : ℝ)) • v := by
    simpa [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply] using hv
  have hKv : kernelProj h w *ᵥ v = if k = 0 then v else 0 := by
    rw [← eigenProj_zero_eq_kernelProj hh hw, eigenProj_mulVec_of_mem_eigenspace hh hw 0 k hv]
  rw [← Matrix.mulVec_mulVec, normalGenInv_mulVec_of_mem_eigenspace hh hw k hv,
    Matrix.sub_mulVec, Matrix.one_mulVec, hKv]
  fin_cases k
  · simp
  all_goals
    dsimp; simp only [Matrix.mulVec_smul, hMv, smul_smul, sub_zero]
    push_cast; rw [inv_mul_cancel₀ (by positivity), one_smul]

/-- `M⁺` is a reflexive/generalized inverse of `M`: `M * M⁺ * M = M`. -/
theorem normalMatrix_mul_normalGenInv_mul_normalMatrix {h w : ℕ} (hh : 2 ≤ h) (hw : 2 ≤ w) :
    normalMatrix h w * normalGenInv h w * normalMatrix h w = normalMatrix h w := by
  rw [normalMatrix_mul_normalGenInv hh hw, sub_mul, one_mul, kernelProj_mul_normalMatrix, sub_zero]

private lemma shiftedNormalMatrix_mul_cand {h w : ℕ} (hh : 2 ≤ h) (hw : 2 ≤ w)
    {η : ℝ} (hη : η ≠ 0) :
    shiftedNormalMatrix h w η * (η⁻¹ • kernelProj h w + normalGenInv h w) = 1 := by
  have hKN : kernelProj h w * normalGenInv h w = 0 := by
    rw [← eigenProj_zero_eq_kernelProj hh hw, normalGenInv_def]
    simp [Matrix.mul_add, eigenProj_mul_eigenProj hh hw]
  rw [shiftedNormalMatrix_def, add_mul, mul_add, mul_add, Matrix.mul_smul,
    normalMatrix_mul_kernelProj, smul_zero, zero_add, normalMatrix_mul_normalGenInv hh hw,
    Matrix.smul_mul, Matrix.mul_smul, kernelProj_mul_self, smul_smul, mul_inv_cancel₀ hη,
    one_smul, Matrix.smul_mul, hKN, smul_zero, add_zero, sub_add_cancel]

/-- For `h, w ≥ 2` and `η ≠ 0`, `M + η K` is invertible. -/
theorem isUnit_shiftedNormalMatrix {h w : ℕ} (hh : 2 ≤ h) (hw : 2 ≤ w) {η : ℝ} (hη : η ≠ 0) :
    IsUnit (shiftedNormalMatrix h w η) :=
  Matrix.isUnit_iff_isUnit_det _ |>.mpr <| by
    have hdet : (shiftedNormalMatrix h w η).det *
        (η⁻¹ • kernelProj h w + normalGenInv h w).det = 1 := by
      rw [← Matrix.det_mul, shiftedNormalMatrix_mul_cand hh hw hη, Matrix.det_one]
    exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one hdet)

/-- Equation `\eqref{eq:A-inv}`: `(M + η K)⁻¹ = η⁻¹ K + M⁺` for `h, w ≥ 2` and `η ≠ 0`. -/
theorem shiftedNormalMatrix_inv_eq {h w : ℕ} (hh : 2 ≤ h) (hw : 2 ≤ w) {η : ℝ} (hη : η ≠ 0) :
    (shiftedNormalMatrix h w η)⁻¹ = η⁻¹ • kernelProj h w + normalGenInv h w :=
  Matrix.inv_eq_right_inv (shiftedNormalMatrix_mul_cand hh hw hη)

/-- Row sum of `M + η K`: `(M + η K) *ᵥ 1 = (4 * n) • 1`. -/
theorem shiftedNormalMatrix_mulVec_ones (h w : ℕ) (η : ℝ) :
    shiftedNormalMatrix h w η *ᵥ 1 = (4 * (h * w : ℝ)) • 1 := by
  rw [shiftedNormalMatrix_def, Matrix.add_mulVec, normalMatrix_mulVec_ones,
    Matrix.smul_mulVec, kernelProj_mulVec_ones, smul_zero, add_zero]

/-- Row sum of `(M + η K)⁻¹`: `(M + η K)⁻¹ *ᵥ 1 = (1 / (4 * n)) • 1`. -/
theorem shiftedNormalMatrix_inv_mulVec_ones {h w : ℕ} (hh : 2 ≤ h) (hw : 2 ≤ w)
    {η : ℝ} (hη : η ≠ 0) :
    (shiftedNormalMatrix h w η)⁻¹ *ᵥ 1 = (1 / (4 * (h * w : ℝ))) • 1 := by
  have hn : (4 * (h * w : ℝ)) ≠ 0 := by positivity
  have h1 : (shiftedNormalMatrix h w η)⁻¹ *ᵥ ((4 * (h * w : ℝ)) • 1) = 1 := by
    rw [← shiftedNormalMatrix_mulVec_ones h w η, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _
        ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_shiftedNormalMatrix hh hw hη)),
      Matrix.one_mulVec]
  rw [Matrix.mulVec_smul] at h1
  have h2 := congrArg (fun v : SudokuEdge h w → ℝ ↦ (4 * (h * w : ℝ))⁻¹ • v) h1
  rw [smul_smul, inv_mul_cancel₀ hn, one_smul] at h2
  simpa [one_div] using h2

end Papers.arxiv_2310_15279
