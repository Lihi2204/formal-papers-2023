module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ken Trotti, "A domain splitting strategy
   for solving PDEs", arXiv:2303.01163v1, https://arxiv.org/abs/2303.01163. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_01163.Meshes
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Basic.NNReal.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Logic.Equiv.Fin.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Grid Ordering and Restriction/Prolongation Projectors for ASDSM

This module formalizes Section 2.2 of Trotti (2023): the column-major grid ordering, the
1-based indexing conventions of Remark 2.2, the grid index embeddings, the restriction and
prolongation projector matrices of Definition 2.3, and their algebraic and norm properties
in Proposition 2.4.

## Main declarations

* `colMajorEquiv`: equivalence `Fin ny × Fin nx ≃ Fin (ny * nx)` mapping `(j, i)` to the
  `x`-fastest column-major linear index `j * nx + i`.
* `colMajorOneBasedPos`, `paperRemarkOrderingPos`: 1-based `x`-fastest column-major position
  `(j - 1) * nfx + i` versus the transposed formula `(i - 1) * nfy + j` written in Remark 2.2.
* `indicatorProj`: general 0-1 restriction matrix induced by an index map `emb : α → β`.
* `matrixOneNorm`, `matrixInfNorm`: induced matrix `1`-norm and `∞`-norm.
* `MeshParams2D.fcToFineIdx`, `MeshParams2D.cfToFineIdx`, `MeshParams2D.ccToFineIdx`,
  `MeshParams2D.ccToFCIdx`, `MeshParams2D.ccToCFIdx`, `MeshParams2D.holeToFineIdx`,
  `MeshParams2D.singleHoleToFineIdx`: injective grid index embeddings between submeshes.
* `MeshParams2D.projFFToFC`, `MeshParams2D.projFFToCF`, `MeshParams2D.projFFToCC`,
  `MeshParams2D.projFFToHoles`, `MeshParams2D.projFCToCC`, `MeshParams2D.projCFToCC`,
  `MeshParams2D.projFFToSingleHole` and their transposes `projFCToFF`, `projCFToFF`,
  `projCCToFF`, `projHolesToFF`, `projCCToFC`, `projCCToCF`, `projSingleHoleToFF`.
* `MeshParams2D.projFFToFC_mul_transpose`, `MeshParams2D.projFFToCF_mul_transpose`,
  `MeshParams2D.projFFToCC_mul_transpose`, `MeshParams2D.projFFToHoles_mul_transpose`,
  `MeshParams2D.partition_of_identity`, and the `1`-norm / `∞`-norm unit identities
  (Proposition 2.4).

## Source correspondence

* `asdsm.tex`:
  * Section 2.2: `colMajorEquiv`, `colMajorOneBasedPos`, and
    `paperRemarkOrderingPos`.
  * Definition 2.3: `indicatorProj` and the restriction/prolongation
    matrices `P_{ff}^{fc}`, `P_{ff}^{cf}`, `P_{ff}^{cc}`, `P_{ff}^{holes}`, `P_{fc}^{cc}`,
    `P_{cf}^{cc}`, `P_{ff}^{(ij)}` and their transposes.
  * Proposition 2.4: items (1)–(5), composition identities,
    orthogonality of holes to the skeleton, and the partition of identity on the fine grid.
-/

public section

namespace Papers.arxiv_2303_01163

open scoped Matrix

/-! ### 1. Grid Vector Ordering (Remark 2.2) -/

/-- The `x`-fastest column-major equivalence `Fin ny × Fin nx ≃ Fin (ny * nx)` sending `(j, i)`
to the linear index `j * nx + i`. -/
def colMajorEquiv (nx ny : ℕ) : Fin ny × Fin nx ≃ Fin (ny * nx) :=
  finProdFinEquiv

/-- Definitional evaluation of `colMajorEquiv` on `(j, i)`. -/
@[simp]
theorem colMajorEquiv_apply (nx ny : ℕ) (j : Fin ny) (i : Fin nx) :
    (colMajorEquiv nx ny (j, i)).1 = j.1 * nx + i.1 := by
  simp [colMajorEquiv, finProdFinEquiv, Nat.add_comm, Nat.mul_comm]

/-- 1-based `x`-fastest column-major position `(j - 1) * nfx + i` matching the vector layout
`[v_{1,1}, v_{2,1}, ..., v_{N_f^{(x)},1}, v_{1,2}, ..., v_{N_f^{(x)},N_f^{(y)}}]^T`. -/
def colMajorOneBasedPos (nfx i j : ℕ) : ℕ :=
  (j - 1) * nfx + i

/-- Definitional evaluation of `colMajorOneBasedPos`. -/
@[simp]
theorem colMajorOneBasedPos_apply (nfx i j : ℕ) :
    colMajorOneBasedPos nfx i j = (j - 1) * nfx + i := by
  rw [colMajorOneBasedPos]

/-- The 1-based indexing expression `(i - 1) * nfy + j` written in Remark 2.2 of the paper. -/
def paperRemarkOrderingPos (nfy i j : ℕ) : ℕ :=
  (i - 1) * nfy + j

/-- Definitional evaluation of `paperRemarkOrderingPos`. -/
@[simp]
theorem paperRemarkOrderingPos_apply (nfy i j : ℕ) :
    paperRemarkOrderingPos nfy i j = (i - 1) * nfy + j := by
  rw [paperRemarkOrderingPos]

/-! ### 2. Induced Matrix Norms and General Indicator Projectors -/

/-- Induced `1`-norm `‖A‖₁ = max_j ∑_i |A i j|` of a finite real matrix. -/
noncomputable def matrixOneNorm {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) : ℝ :=
  (((Finset.univ.sup fun j : n ↦ ∑ i : m, Real.toNNReal |A i j|) : NNReal) : ℝ)

/-- Induced `∞`-norm `‖A‖_∞ = max_i ∑_j |A i j|` of a finite real matrix. -/
noncomputable def matrixInfNorm {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) : ℝ :=
  (((Finset.univ.sup fun i : m ↦ ∑ j : n, Real.toNNReal |A i j|) : NNReal) : ℝ)

/-- Definitional equation for `matrixOneNorm`. -/
theorem matrixOneNorm_def {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    matrixOneNorm A =
      (((Finset.univ.sup fun j : n ↦ ∑ i : m, Real.toNNReal |A i j|) : NNReal) : ℝ) := by
  rw [matrixOneNorm]

/-- Definitional equation for `matrixInfNorm`. -/
theorem matrixInfNorm_def {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    matrixInfNorm A =
      (((Finset.univ.sup fun i : m ↦ ∑ j : n, Real.toNNReal |A i j|) : NNReal) : ℝ) := by
  rw [matrixInfNorm]

/-- Transposing exchanges `matrixOneNorm` and `matrixInfNorm`. -/
@[simp]
theorem matrixOneNorm_transpose {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    matrixOneNorm Aᵀ = matrixInfNorm A := by
  rw [matrixOneNorm, matrixInfNorm]
  rfl

/-- Transposing exchanges `matrixInfNorm` and `matrixOneNorm`. -/
@[simp]
theorem matrixInfNorm_transpose {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    matrixInfNorm Aᵀ = matrixOneNorm A := by
  rw [matrixOneNorm, matrixInfNorm]
  rfl

/-- Column-sum supremum characterization of `matrixOneNorm` on nonempty column index types. -/
theorem matrixOneNorm_eq_sup'_colSum {m n : Type*} [Fintype m] [Fintype n] [Nonempty n]
    (A : Matrix m n ℝ) :
    matrixOneNorm A =
      Finset.univ.sup' Finset.univ_nonempty (fun j : n ↦ ∑ i : m, |A i j|) := by
  rw [matrixOneNorm_def, ← Finset.sup'_eq_sup Finset.univ_nonempty]
  have hcoe :
      ((Finset.univ.sup' Finset.univ_nonempty
          (fun j : n ↦ ∑ i : m, Real.toNNReal |A i j|) : NNReal) : ℝ) =
        Finset.univ.sup' Finset.univ_nonempty
          (fun j : n ↦ ((∑ i : m, Real.toNNReal |A i j| : NNReal) : ℝ)) := by
    simpa only [Function.comp_def] using
      Finset.apply_sup'_eq_sup'_comp (f := fun j : n ↦ ∑ i : m, Real.toNNReal |A i j|)
        (g := ((↑) : NNReal → ℝ)) Finset.univ_nonempty (fun _ _ ↦ rfl)
  rw [hcoe]
  refine Finset.sup'_congr Finset.univ_nonempty rfl fun j _ ↦ ?_
  simp [NNReal.coe_sum]

/-- Row-sum supremum characterization of `matrixInfNorm` on nonempty row index types. -/
theorem matrixInfNorm_eq_sup'_rowSum {m n : Type*} [Fintype m] [Fintype n] [Nonempty m]
    (A : Matrix m n ℝ) :
    matrixInfNorm A =
      Finset.univ.sup' Finset.univ_nonempty (fun i : m ↦ ∑ j : n, |A i j|) := by
  rw [← matrixOneNorm_transpose, matrixOneNorm_eq_sup'_colSum]
  rfl

/-- General 0-1 restriction matrix induced by an index map `emb : α → β`, having entry `1` at
`(a, b)` when `emb a = b` and `0` otherwise. -/
def indicatorProj {α β : Type*} [DecidableEq β]
    (emb : α → β) : Matrix α β ℝ :=
  Matrix.of fun a b ↦ if emb a = b then 1 else 0

/-- Entry evaluation of `indicatorProj`. -/
@[simp]
theorem indicatorProj_apply {α β : Type*} [DecidableEq β]
    (emb : α → β) (a : α) (b : β) :
    indicatorProj emb a b = if emb a = b then 1 else 0 := by
  rw [indicatorProj, Matrix.of_apply]

/-- When `emb : α → β` is injective, `indicatorProj emb * (indicatorProj emb)ᵀ = 1`. -/
theorem indicatorProj_mul_transpose {α β : Type*} [Fintype β]
    [DecidableEq α] [DecidableEq β] {emb : α → β} (hemb : Function.Injective emb) :
    indicatorProj emb * (indicatorProj emb)ᵀ = 1 := by
  ext a₁ a₂
  simp [Matrix.mul_apply, Matrix.one_apply, hemb.eq_iff, eq_comm]

/-- Composition of two indicator restriction projectors corresponds to composition of their
underlying index maps. -/
theorem indicatorProj_comp {α β γ : Type*} [Fintype β]
    [DecidableEq β] [DecidableEq γ] (emb₁ : β → γ) (emb₂ : α → β) :
    indicatorProj emb₂ * indicatorProj emb₁ = indicatorProj (emb₁ ∘ emb₂) := by
  ext a c
  simp only [Matrix.mul_apply, indicatorProj_apply, Function.comp_apply]
  rw [Finset.sum_eq_single (emb₂ a)]
  · simp
  · intro b _ hb
    simp [Ne.symm hb]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

/-- Indicator restriction projectors with disjoint images have zero product `P₁ * P₂ᵀ = 0`. -/
theorem indicatorProj_mul_transpose_eq_zero {α β γ : Type*} [Fintype β]
    [DecidableEq β] {emb₁ : α → β} {emb₂ : γ → β} (hdisj : ∀ a c, emb₁ a ≠ emb₂ c) :
    indicatorProj emb₁ * (indicatorProj emb₂)ᵀ = 0 := by
  ext a c
  simp [Matrix.mul_apply, hdisj a c]

/-- Entrywise characterization of `(indicatorProj emb)ᵀ * indicatorProj emb` for injective
embeddings `emb`. -/
theorem transpose_mul_indicatorProj_apply {α β : Type*} [Fintype α]
    [DecidableEq β] {emb : α → β} (hemb : Function.Injective emb) (x y : β) :
    ((indicatorProj emb)ᵀ * indicatorProj emb) x y =
      if x = y ∧ ∃ a : α, emb a = x then 1 else 0 := by
  classical
  rw [Matrix.mul_apply]
  by_cases hxy : x = y
  · subst hxy
    simp only [Matrix.transpose_apply, indicatorProj_apply, true_and]
    by_cases hex : ∃ a : α, emb a = x
    · obtain ⟨a₀, ha₀⟩ := hex
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨a₀, ha₀⟩ h)]
      have hsingle : ∀ a ∈ Finset.univ,
          (if emb a = x then (1 : ℝ) else 0) * (if emb a = x then 1 else 0) =
            if a = a₀ then 1 else 0 := by
        intro a _
        by_cases ha : a = a₀
        · subst ha
          simp [ha₀]
        · have hne : emb a ≠ x := fun h ↦ ha (hemb (h.trans ha₀.symm))
          simp [ha, hne]
      rw [Finset.sum_congr rfl hsingle]
      simp
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hex)]
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      have hne : emb a ≠ x := fun h ↦ hex ⟨a, h⟩
      simp [hne]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.1 hxy)]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    simp only [Matrix.transpose_apply, indicatorProj_apply]
    by_cases hax : emb a = x
    · simp [hax, hxy]
    · simp [hax]

/-- Fiber-product identity `indicatorProj f * (indicatorProj g)ᵀ = (indicatorProj f')ᵀ *
indicatorProj g'` when `f a = g b ↔ ∃ c, f' c = a ∧ g' c = b` with `f'` injective. -/
theorem indicatorProj_mul_transpose_eq_transpose_mul {α β γ δ : Type*}
    [Fintype γ] [Fintype δ]
    [DecidableEq α] [DecidableEq β] [DecidableEq δ]
    {f : α → δ} {g : β → δ} {f' : γ → α} {g' : γ → β}
    (hf' : Function.Injective f')
    (h : ∀ a b, f a = g b ↔ ∃ c, f' c = a ∧ g' c = b) :
    indicatorProj f * (indicatorProj g)ᵀ = (indicatorProj f')ᵀ * indicatorProj g' := by
  classical
  ext a b
  rw [Matrix.mul_apply, Matrix.mul_apply]
  have hL : (∑ d : δ, indicatorProj f a d * (indicatorProj g)ᵀ d b) =
      if f a = g b then 1 else 0 := by
    simp [eq_comm]
  rw [hL]
  by_cases hfg : f a = g b
  · rw [ite_eq_left_iff.mpr (fun h' ↦ absurd hfg h')]
    obtain ⟨c₀, hf0, hg0⟩ := (h a b).mp hfg
    have hsingle : ∀ c ∈ Finset.univ,
        (indicatorProj f')ᵀ a c * indicatorProj g' c b = if c = c₀ then 1 else 0 := by
      intro c _
      simp only [Matrix.transpose_apply, indicatorProj_apply]
      by_cases hc : c = c₀
      · subst hc
        simp [hf0, hg0]
      · have hne : f' c ≠ a := fun h1 ↦ hc (hf' (h1.trans hf0.symm))
        simp [hc, hne]
    rw [Finset.sum_congr rfl hsingle]
    simp
  · rw [ite_eq_right_iff.mpr (fun h' ↦ absurd h' hfg)]
    symm
    refine Finset.sum_eq_zero fun c _ ↦ ?_
    simp only [Matrix.transpose_apply, indicatorProj_apply]
    by_cases hf : f' c = a
    · have hg : g' c ≠ b := fun h2 ↦ hfg ((h a b).mpr ⟨c, hf, h2⟩)
      simp [hf, hg]
    · simp [hf]

/-- Any `indicatorProj emb` on a nonempty domain has `matrixInfNorm` equal to `1`. -/
theorem matrixInfNorm_indicatorProj {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq β] [Nonempty α] (emb : α → β) :
    matrixInfNorm (indicatorProj emb) = 1 := by
  rw [matrixInfNorm_eq_sup'_rowSum]
  have hrow : ∀ a : α, ∑ b : β, |indicatorProj emb a b| = 1 := by
    intro a
    have hterm : ∀ b ∈ Finset.univ, |indicatorProj emb a b| = if emb a = b then 1 else 0 := by
      intro b _
      simp only [indicatorProj_apply]
      split_ifs <;> norm_num
    rw [Finset.sum_congr rfl hterm]
    simp
  have hcongr :
      Finset.univ.sup' Finset.univ_nonempty (fun a : α ↦ ∑ b : β, |indicatorProj emb a b|) =
        Finset.univ.sup' Finset.univ_nonempty (fun _ : α ↦ (1 : ℝ)) :=
    Finset.sup'_congr Finset.univ_nonempty rfl fun a _ ↦ hrow a
  rw [hcongr]
  simp

/-- Any `indicatorProj emb` for an injective map `emb` on a nonempty domain has
`matrixOneNorm` equal to `1`. -/
theorem matrixOneNorm_indicatorProj {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq β] [Nonempty α] {emb : α → β} (hemb : Function.Injective emb) :
    matrixOneNorm (indicatorProj emb) = 1 := by
  classical
  obtain ⟨a₀⟩ := ‹Nonempty α›
  have hnonempty_β : Nonempty β := ⟨emb a₀⟩
  rw [matrixOneNorm_eq_sup'_colSum]
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le _ _ fun b _ ↦ ?_
    by_cases hex : ∃ a : α, emb a = b
    · obtain ⟨a₁, ha₁⟩ := hex
      have hterm : ∀ a ∈ Finset.univ, |indicatorProj emb a b| = if a = a₁ then 1 else 0 := by
        intro a _
        simp only [indicatorProj_apply]
        by_cases ha : a = a₁
        · subst ha
          simp [ha₁]
        · have hne : emb a ≠ b := fun h ↦ ha (hemb (h.trans ha₁.symm))
          simp [ha, hne]
      rw [Finset.sum_congr rfl hterm]
      simp
    · have hzero : ∑ a : α, |indicatorProj emb a b| = 0 := by
        refine Finset.sum_eq_zero fun a _ ↦ ?_
        have hne : emb a ≠ b := fun h ↦ hex ⟨a, h⟩
        simp [hne]
      linarith
  · have hcol0 : ∑ a : α, |indicatorProj emb a (emb a₀)| = 1 := by
      have hterm :
          ∀ a ∈ Finset.univ, |indicatorProj emb a (emb a₀)| = if a = a₀ then 1 else 0 := by
        intro a _
        simp only [indicatorProj_apply, hemb.eq_iff]
        split_ifs <;> norm_num
      rw [Finset.sum_congr rfl hterm]
      simp
    calc (1 : ℝ) = ∑ a : α, |indicatorProj emb a (emb a₀)| := hcol0.symm
      _ ≤ Finset.univ.sup' Finset.univ_nonempty
            (fun b : β ↦ ∑ a : α, |indicatorProj emb a b|) :=
          Finset.le_sup' (fun b : β ↦ ∑ a : α, |indicatorProj emb a b|)
            (Finset.mem_univ (emb a₀))

/-! ### 3. Grid Index Embeddings on `MeshParams2D` -/

namespace MeshParams2D

variable (p : MeshParams2D)

/-- Index embedding of the `x`-dense / `y`-coarse grid `Fin ncy × Fin nfx` into the fine grid
`Fin nfy × Fin nfx`, mapping `(j, i) ↦ ((j + 1) * ny - 1, i)`. -/
def fcToFineIdx (idx : Fin p.ncy × Fin p.nfx) : Fin p.nfy × Fin p.nfx :=
  (⟨(idx.1.1 + 1) * p.ny - 1, by
    have hle : (idx.1.1 + 1) * p.ny ≤ p.nfy := p.mul_ny_le_nfy (Nat.succ_le_of_lt idx.1.2)
    have hpos : 0 < (idx.1.1 + 1) * p.ny := Nat.mul_pos (Nat.succ_pos _) p.ny_pos
    omega⟩, idx.2)

/-- First-coordinate evaluation of `fcToFineIdx`. -/
@[simp]
theorem fcToFineIdx_fst_val (j : Fin p.ncy) (i : Fin p.nfx) :
    (p.fcToFineIdx (j, i)).1.1 = (j.1 + 1) * p.ny - 1 := by
  rw [fcToFineIdx]

/-- Second-coordinate evaluation of `fcToFineIdx`. -/
@[simp]
theorem fcToFineIdx_snd (j : Fin p.ncy) (i : Fin p.nfx) :
    (p.fcToFineIdx (j, i)).2 = i := by
  rw [fcToFineIdx]

/-- `fcToFineIdx` is injective. -/
theorem fcToFineIdx_injective : Function.Injective p.fcToFineIdx := by
  rintro ⟨j₁, i₁⟩ ⟨j₂, i₂⟩ h
  have h1 : (j₁.1 + 1) * p.ny - 1 = (j₂.1 + 1) * p.ny - 1 := congrArg (fun x ↦ x.1.1) h
  have h2 : i₁ = i₂ := congrArg Prod.snd h
  have hp1 : 0 < (j₁.1 + 1) * p.ny := Nat.mul_pos (Nat.succ_pos _) p.ny_pos
  have hp2 : 0 < (j₂.1 + 1) * p.ny := Nat.mul_pos (Nat.succ_pos _) p.ny_pos
  have hmul : (j₁.1 + 1) * p.ny = (j₂.1 + 1) * p.ny := by omega
  have hj : j₁.1 + 1 = j₂.1 + 1 := Nat.eq_of_mul_eq_mul_right p.ny_pos hmul
  exact Prod.ext (Fin.ext (Nat.succ.inj hj)) h2

/-- Index embedding of the `x`-coarse / `y`-dense grid `Fin nfy × Fin ncx` into the fine grid
`Fin nfy × Fin nfx`, mapping `(j, i) ↦ (j, (i + 1) * nx - 1)`. -/
def cfToFineIdx (idx : Fin p.nfy × Fin p.ncx) : Fin p.nfy × Fin p.nfx :=
  (idx.1, ⟨(idx.2.1 + 1) * p.nx - 1, by
    have hle : (idx.2.1 + 1) * p.nx ≤ p.nfx := p.mul_nx_le_nfx (Nat.succ_le_of_lt idx.2.2)
    have hpos : 0 < (idx.2.1 + 1) * p.nx := Nat.mul_pos (Nat.succ_pos _) p.nx_pos
    omega⟩)

/-- First-coordinate evaluation of `cfToFineIdx`. -/
@[simp]
theorem cfToFineIdx_fst (j : Fin p.nfy) (i : Fin p.ncx) :
    (p.cfToFineIdx (j, i)).1 = j := by
  rw [cfToFineIdx]

/-- Second-coordinate evaluation of `cfToFineIdx`. -/
@[simp]
theorem cfToFineIdx_snd_val (j : Fin p.nfy) (i : Fin p.ncx) :
    (p.cfToFineIdx (j, i)).2.1 = (i.1 + 1) * p.nx - 1 := by
  rw [cfToFineIdx]

/-- `cfToFineIdx` is injective. -/
theorem cfToFineIdx_injective : Function.Injective p.cfToFineIdx := by
  rintro ⟨j₁, i₁⟩ ⟨j₂, i₂⟩ h
  have h1 : j₁ = j₂ := congrArg Prod.fst h
  have h2 : (i₁.1 + 1) * p.nx - 1 = (i₂.1 + 1) * p.nx - 1 := congrArg (fun x ↦ x.2.1) h
  have hp1 : 0 < (i₁.1 + 1) * p.nx := Nat.mul_pos (Nat.succ_pos _) p.nx_pos
  have hp2 : 0 < (i₂.1 + 1) * p.nx := Nat.mul_pos (Nat.succ_pos _) p.nx_pos
  have hmul : (i₁.1 + 1) * p.nx = (i₂.1 + 1) * p.nx := by omega
  have hi : i₁.1 + 1 = i₂.1 + 1 := Nat.eq_of_mul_eq_mul_right p.nx_pos hmul
  exact Prod.ext h1 (Fin.ext (Nat.succ.inj hi))

/-- Index embedding of the coarse grid `Fin ncy × Fin ncx` into the fine grid
`Fin nfy × Fin nfx`, mapping `(j, i) ↦ ((j + 1) * ny - 1, (i + 1) * nx - 1)`. -/
def ccToFineIdx (idx : Fin p.ncy × Fin p.ncx) : Fin p.nfy × Fin p.nfx :=
  (⟨(idx.1.1 + 1) * p.ny - 1, by
    have hle : (idx.1.1 + 1) * p.ny ≤ p.nfy := p.mul_ny_le_nfy (Nat.succ_le_of_lt idx.1.2)
    have hpos : 0 < (idx.1.1 + 1) * p.ny := Nat.mul_pos (Nat.succ_pos _) p.ny_pos
    omega⟩,
   ⟨(idx.2.1 + 1) * p.nx - 1, by
    have hle : (idx.2.1 + 1) * p.nx ≤ p.nfx := p.mul_nx_le_nfx (Nat.succ_le_of_lt idx.2.2)
    have hpos : 0 < (idx.2.1 + 1) * p.nx := Nat.mul_pos (Nat.succ_pos _) p.nx_pos
    omega⟩)

/-- First-coordinate evaluation of `ccToFineIdx`. -/
@[simp]
theorem ccToFineIdx_fst_val (j : Fin p.ncy) (i : Fin p.ncx) :
    (p.ccToFineIdx (j, i)).1.1 = (j.1 + 1) * p.ny - 1 := by
  rw [ccToFineIdx]

/-- Second-coordinate evaluation of `ccToFineIdx`. -/
@[simp]
theorem ccToFineIdx_snd_val (j : Fin p.ncy) (i : Fin p.ncx) :
    (p.ccToFineIdx (j, i)).2.1 = (i.1 + 1) * p.nx - 1 := by
  rw [ccToFineIdx]

/-- `ccToFineIdx` is injective. -/
theorem ccToFineIdx_injective : Function.Injective p.ccToFineIdx := by
  rintro ⟨j₁, i₁⟩ ⟨j₂, i₂⟩ h
  have h1 : (j₁.1 + 1) * p.ny - 1 = (j₂.1 + 1) * p.ny - 1 := congrArg (fun x ↦ x.1.1) h
  have h2 : (i₁.1 + 1) * p.nx - 1 = (i₂.1 + 1) * p.nx - 1 := congrArg (fun x ↦ x.2.1) h
  have hp1 : 0 < (j₁.1 + 1) * p.ny := Nat.mul_pos (Nat.succ_pos _) p.ny_pos
  have hp2 : 0 < (j₂.1 + 1) * p.ny := Nat.mul_pos (Nat.succ_pos _) p.ny_pos
  have hq1 : 0 < (i₁.1 + 1) * p.nx := Nat.mul_pos (Nat.succ_pos _) p.nx_pos
  have hq2 : 0 < (i₂.1 + 1) * p.nx := Nat.mul_pos (Nat.succ_pos _) p.nx_pos
  have hj : j₁.1 + 1 = j₂.1 + 1 := Nat.eq_of_mul_eq_mul_right p.ny_pos (by omega)
  have hi : i₁.1 + 1 = i₂.1 + 1 := Nat.eq_of_mul_eq_mul_right p.nx_pos (by omega)
  exact Prod.ext (Fin.ext (Nat.succ.inj hj)) (Fin.ext (Nat.succ.inj hi))

/-- Index embedding of the coarse grid `Fin ncy × Fin ncx` into the `x`-dense / `y`-coarse
grid `Fin ncy × Fin nfx`. -/
def ccToFCIdx (idx : Fin p.ncy × Fin p.ncx) : Fin p.ncy × Fin p.nfx :=
  (idx.1, ⟨(idx.2.1 + 1) * p.nx - 1, by
    have hle : (idx.2.1 + 1) * p.nx ≤ p.nfx := p.mul_nx_le_nfx (Nat.succ_le_of_lt idx.2.2)
    have hpos : 0 < (idx.2.1 + 1) * p.nx := Nat.mul_pos (Nat.succ_pos _) p.nx_pos
    omega⟩)

/-- First-coordinate evaluation of `ccToFCIdx`. -/
@[simp]
theorem ccToFCIdx_fst (j : Fin p.ncy) (i : Fin p.ncx) :
    (p.ccToFCIdx (j, i)).1 = j := by
  rw [ccToFCIdx]

/-- Second-coordinate evaluation of `ccToFCIdx`. -/
@[simp]
theorem ccToFCIdx_snd_val (j : Fin p.ncy) (i : Fin p.ncx) :
    (p.ccToFCIdx (j, i)).2.1 = (i.1 + 1) * p.nx - 1 := by
  rw [ccToFCIdx]

/-- `ccToFCIdx` is injective. -/
theorem ccToFCIdx_injective : Function.Injective p.ccToFCIdx := by
  rintro ⟨j₁, i₁⟩ ⟨j₂, i₂⟩ h
  have h1 : j₁ = j₂ := congrArg Prod.fst h
  have h2 : (i₁.1 + 1) * p.nx - 1 = (i₂.1 + 1) * p.nx - 1 := congrArg (fun x ↦ x.2.1) h
  have hp1 : 0 < (i₁.1 + 1) * p.nx := Nat.mul_pos (Nat.succ_pos _) p.nx_pos
  have hp2 : 0 < (i₂.1 + 1) * p.nx := Nat.mul_pos (Nat.succ_pos _) p.nx_pos
  have hi : i₁.1 + 1 = i₂.1 + 1 := Nat.eq_of_mul_eq_mul_right p.nx_pos (by omega)
  exact Prod.ext h1 (Fin.ext (Nat.succ.inj hi))

/-- Index embedding of the coarse grid `Fin ncy × Fin ncx` into the `x`-coarse / `y`-dense
grid `Fin nfy × Fin ncx`. -/
def ccToCFIdx (idx : Fin p.ncy × Fin p.ncx) : Fin p.nfy × Fin p.ncx :=
  (⟨(idx.1.1 + 1) * p.ny - 1, by
    have hle : (idx.1.1 + 1) * p.ny ≤ p.nfy := p.mul_ny_le_nfy (Nat.succ_le_of_lt idx.1.2)
    have hpos : 0 < (idx.1.1 + 1) * p.ny := Nat.mul_pos (Nat.succ_pos _) p.ny_pos
    omega⟩, idx.2)

/-- First-coordinate evaluation of `ccToCFIdx`. -/
@[simp]
theorem ccToCFIdx_fst_val (j : Fin p.ncy) (i : Fin p.ncx) :
    (p.ccToCFIdx (j, i)).1.1 = (j.1 + 1) * p.ny - 1 := by
  rw [ccToCFIdx]

/-- Second-coordinate evaluation of `ccToCFIdx`. -/
@[simp]
theorem ccToCFIdx_snd (j : Fin p.ncy) (i : Fin p.ncx) :
    (p.ccToCFIdx (j, i)).2 = i := by
  rw [ccToCFIdx]

/-- `ccToCFIdx` is injective. -/
theorem ccToCFIdx_injective : Function.Injective p.ccToCFIdx := by
  rintro ⟨j₁, i₁⟩ ⟨j₂, i₂⟩ h
  have h1 : (j₁.1 + 1) * p.ny - 1 = (j₂.1 + 1) * p.ny - 1 := congrArg (fun x ↦ x.1.1) h
  have h2 : i₁ = i₂ := congrArg Prod.snd h
  have hp1 : 0 < (j₁.1 + 1) * p.ny := Nat.mul_pos (Nat.succ_pos _) p.ny_pos
  have hp2 : 0 < (j₂.1 + 1) * p.ny := Nat.mul_pos (Nat.succ_pos _) p.ny_pos
  have hj : j₁.1 + 1 = j₂.1 + 1 := Nat.eq_of_mul_eq_mul_right p.ny_pos (by omega)
  exact Prod.ext (Fin.ext (Nat.succ.inj hj)) h2

/-- Factoring `ccToFineIdx` through `fcToFineIdx ∘ ccToFCIdx`. -/
theorem fcToFineIdx_comp_ccToFCIdx :
    p.fcToFineIdx ∘ p.ccToFCIdx = p.ccToFineIdx := by
  ext ⟨j, i⟩
  · simp only [Function.comp_apply]
    rw [fcToFineIdx, ccToFCIdx, ccToFineIdx]
  · simp only [Function.comp_apply]
    rw [fcToFineIdx, ccToFCIdx, ccToFineIdx]

/-- Factoring `ccToFineIdx` through `cfToFineIdx ∘ ccToCFIdx`. -/
theorem cfToFineIdx_comp_ccToCFIdx :
    p.cfToFineIdx ∘ p.ccToCFIdx = p.ccToFineIdx := by
  ext ⟨j, i⟩
  · simp only [Function.comp_apply]
    rw [cfToFineIdx, ccToCFIdx, ccToFineIdx]
  · simp only [Function.comp_apply]
    rw [cfToFineIdx, ccToCFIdx, ccToFineIdx]

/-- Index embedding of the disjoint union of all hole grids
`(Fin (ncy + 1) × Fin (ncx + 1)) × (Fin (ny - 1) × Fin (nx - 1))` into `Fin nfy × Fin nfx`,
mapping `((j, i), (l, k)) ↦ (j * ny + l, i * nx + k)`. -/
def holeToFineIdx
    (idx : (Fin (p.ncy + 1) × Fin (p.ncx + 1)) × (Fin (p.ny - 1) × Fin (p.nx - 1))) :
    Fin p.nfy × Fin p.nfx :=
  (⟨idx.1.1.1 * p.ny + idx.2.1.1, by
    have hj : idx.1.1.1 ≤ p.ncy := Nat.le_of_lt_succ idx.1.1.2
    have hl : idx.2.1.1 + 1 < p.ny := by have := idx.2.1.2; omega
    have hle : idx.1.1.1 * p.ny + (idx.2.1.1 + 1) ≤ p.nfy := p.hole_y_le_nfy hj hl
    omega⟩,
   ⟨idx.1.2.1 * p.nx + idx.2.2.1, by
    have hi : idx.1.2.1 ≤ p.ncx := Nat.le_of_lt_succ idx.1.2.2
    have hk : idx.2.2.1 + 1 < p.nx := by have := idx.2.2.2; omega
    have hle : idx.1.2.1 * p.nx + (idx.2.2.1 + 1) ≤ p.nfx := p.hole_x_le_nfx hi hk
    omega⟩)

/-- First-coordinate evaluation of `holeToFineIdx`. -/
@[simp]
theorem holeToFineIdx_fst_val (j : Fin (p.ncy + 1)) (i : Fin (p.ncx + 1))
    (l : Fin (p.ny - 1)) (k : Fin (p.nx - 1)) :
    (p.holeToFineIdx ((j, i), (l, k))).1.1 = j.1 * p.ny + l.1 := by
  rw [holeToFineIdx]

/-- Second-coordinate evaluation of `holeToFineIdx`. -/
@[simp]
theorem holeToFineIdx_snd_val (j : Fin (p.ncy + 1)) (i : Fin (p.ncx + 1))
    (l : Fin (p.ny - 1)) (k : Fin (p.nx - 1)) :
    (p.holeToFineIdx ((j, i), (l, k))).2.1 = i.1 * p.nx + k.1 := by
  rw [holeToFineIdx]

/-- `holeToFineIdx` is injective. -/
theorem holeToFineIdx_injective : Function.Injective p.holeToFineIdx := by
  rintro ⟨⟨j₁, i₁⟩, ⟨l₁, k₁⟩⟩ ⟨⟨j₂, i₂⟩, ⟨l₂, k₂⟩⟩ h
  have hy : p.ny * j₁.1 + l₁.1 = p.ny * j₂.1 + l₂.1 := by
    have h1 : j₁.1 * p.ny + l₁.1 = j₂.1 * p.ny + l₂.1 := congrArg (fun x ↦ x.1.1) h
    linarith [mul_comm j₁.1 p.ny, mul_comm j₂.1 p.ny]
  have hx : p.nx * i₁.1 + k₁.1 = p.nx * i₂.1 + k₂.1 := by
    have h2 : i₁.1 * p.nx + k₁.1 = i₂.1 * p.nx + k₂.1 := congrArg (fun x ↦ x.2.1) h
    linarith [mul_comm i₁.1 p.nx, mul_comm i₂.1 p.nx]
  have hl1 : l₁.1 < p.ny := by have := l₁.2; omega
  have hl2 : l₂.1 < p.ny := by have := l₂.2; omega
  have hk1 : k₁.1 < p.nx := by have := k₁.2; omega
  have hk2 : k₂.1 < p.nx := by have := k₂.2; omega
  have hj_eq : j₁.1 = j₂.1 := by
    have hd := congrArg (· / p.ny) hy
    rw [Nat.mul_add_div p.ny_pos, Nat.mul_add_div p.ny_pos,
      Nat.div_eq_of_lt hl1, Nat.div_eq_of_lt hl2, add_zero, add_zero] at hd
    exact hd
  have hl_eq : l₁.1 = l₂.1 := by
    have hm := congrArg (· % p.ny) hy
    rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt hl1, Nat.mod_eq_of_lt hl2] at hm
    exact hm
  have hi_eq : i₁.1 = i₂.1 := by
    have hd := congrArg (· / p.nx) hx
    rw [Nat.mul_add_div p.nx_pos, Nat.mul_add_div p.nx_pos,
      Nat.div_eq_of_lt hk1, Nat.div_eq_of_lt hk2, add_zero, add_zero] at hd
    exact hd
  have hk_eq : k₁.1 = k₂.1 := by
    have hm := congrArg (· % p.nx) hx
    rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt hk1, Nat.mod_eq_of_lt hk2] at hm
    exact hm
  exact Prod.ext (Prod.ext (Fin.ext hj_eq) (Fin.ext hi_eq))
    (Prod.ext (Fin.ext hl_eq) (Fin.ext hk_eq))

/-- Index embedding of a single hole `(j, i)` into `Fin nfy × Fin nfx`. -/
def singleHoleToFineIdx (j : Fin (p.ncy + 1)) (i : Fin (p.ncx + 1))
    (lk : Fin (p.ny - 1) × Fin (p.nx - 1)) : Fin p.nfy × Fin p.nfx :=
  p.holeToFineIdx ((j, i), lk)

/-- Evaluation of `singleHoleToFineIdx`. -/
@[simp]
theorem singleHoleToFineIdx_apply (j : Fin (p.ncy + 1)) (i : Fin (p.ncx + 1))
    (lk : Fin (p.ny - 1) × Fin (p.nx - 1)) :
    p.singleHoleToFineIdx j i lk = p.holeToFineIdx ((j, i), lk) := by
  rw [singleHoleToFineIdx]

/-- `singleHoleToFineIdx j i` is injective. -/
theorem singleHoleToFineIdx_injective (j : Fin (p.ncy + 1)) (i : Fin (p.ncx + 1)) :
    Function.Injective (p.singleHoleToFineIdx j i) := by
  intro lk₁ lk₂ h
  rw [singleHoleToFineIdx_apply, singleHoleToFineIdx_apply] at h
  exact congrArg Prod.snd (p.holeToFineIdx_injective h)

/-- No hole fine-grid index lies in the image of `fcToFineIdx`. -/
theorem holeToFineIdx_ne_fcToFineIdx
    (h : (Fin (p.ncy + 1) × Fin (p.ncx + 1)) × (Fin (p.ny - 1) × Fin (p.nx - 1)))
    (a : Fin p.ncy × Fin p.nfx) :
    p.holeToFineIdx h ≠ p.fcToFineIdx a := by
  intro heq
  rcases h with ⟨⟨j, i⟩, ⟨l, k⟩⟩
  rcases a with ⟨ja, ia⟩
  have h1 : j.1 * p.ny + l.1 = (ja.1 + 1) * p.ny - 1 := congrArg (fun x ↦ x.1.1) heq
  have hp : 0 < (ja.1 + 1) * p.ny := Nat.mul_pos (Nat.succ_pos _) p.ny_pos
  have hc1 : j.1 * p.ny = p.ny * j.1 := mul_comm _ _
  have hc2 : (ja.1 + 1) * p.ny = p.ny * (ja.1 + 1) := mul_comm _ _
  have h1' : p.ny * j.1 + (l.1 + 1) = p.ny * (ja.1 + 1) := by omega
  have hl : l.1 + 1 < p.ny := by have := l.2; omega
  have hm := congrArg (· % p.ny) h1'
  rw [Nat.mul_add_mod, Nat.mul_mod_right, Nat.mod_eq_of_lt hl] at hm
  omega

/-- No hole fine-grid index lies in the image of `cfToFineIdx`. -/
theorem holeToFineIdx_ne_cfToFineIdx
    (h : (Fin (p.ncy + 1) × Fin (p.ncx + 1)) × (Fin (p.ny - 1) × Fin (p.nx - 1)))
    (a : Fin p.nfy × Fin p.ncx) :
    p.holeToFineIdx h ≠ p.cfToFineIdx a := by
  intro heq
  rcases h with ⟨⟨j, i⟩, ⟨l, k⟩⟩
  rcases a with ⟨ja, ia⟩
  have h2 : i.1 * p.nx + k.1 = (ia.1 + 1) * p.nx - 1 := congrArg (fun x ↦ x.2.1) heq
  have hp : 0 < (ia.1 + 1) * p.nx := Nat.mul_pos (Nat.succ_pos _) p.nx_pos
  have hc1 : i.1 * p.nx = p.nx * i.1 := mul_comm _ _
  have hc2 : (ia.1 + 1) * p.nx = p.nx * (ia.1 + 1) := mul_comm _ _
  have h2' : p.nx * i.1 + (k.1 + 1) = p.nx * (ia.1 + 1) := by omega
  have hk : k.1 + 1 < p.nx := by have := k.2; omega
  have hm := congrArg (· % p.nx) h2'
  rw [Nat.mul_add_mod, Nat.mul_mod_right, Nat.mod_eq_of_lt hk] at hm
  omega

/-- No hole fine-grid index lies in the image of `ccToFineIdx`. -/
theorem holeToFineIdx_ne_ccToFineIdx
    (h : (Fin (p.ncy + 1) × Fin (p.ncx + 1)) × (Fin (p.ny - 1) × Fin (p.nx - 1)))
    (a : Fin p.ncy × Fin p.ncx) :
    p.holeToFineIdx h ≠ p.ccToFineIdx a := by
  intro heq
  have heq' : p.holeToFineIdx h = p.fcToFineIdx (p.ccToFCIdx a) := by
    rw [heq]
    exact (congrFun p.fcToFineIdx_comp_ccToFCIdx a).symm
  exact p.holeToFineIdx_ne_fcToFineIdx h (p.ccToFCIdx a) heq'

/-! ### 4. Restriction and Prolongation Projectors (Definition 2.3) -/

/-- Restriction projector `P_{ff}^{fc}` from `V^{h_x, h_y}` to `V^{h_x, H_y}`. -/
def projFFToFC : Matrix (Fin p.ncy × Fin p.nfx) (Fin p.nfy × Fin p.nfx) ℝ :=
  indicatorProj p.fcToFineIdx

/-- Restriction projector `P_{ff}^{cf}` from `V^{h_x, h_y}` to `V^{H_x, h_y}`. -/
def projFFToCF : Matrix (Fin p.nfy × Fin p.ncx) (Fin p.nfy × Fin p.nfx) ℝ :=
  indicatorProj p.cfToFineIdx

/-- Restriction projector `P_{ff}^{cc}` from `V^{h_x, h_y}` to `V^{H_x, H_y}`. -/
def projFFToCC : Matrix (Fin p.ncy × Fin p.ncx) (Fin p.nfy × Fin p.nfx) ℝ :=
  indicatorProj p.ccToFineIdx

/-- Restriction projector `P_{ff}^{holes}` from `V^{h_x, h_y}` to `V^{h_x, h_y}_{holes}`. -/
def projFFToHoles :
    Matrix ((Fin (p.ncy + 1) × Fin (p.ncx + 1)) × (Fin (p.ny - 1) × Fin (p.nx - 1)))
      (Fin p.nfy × Fin p.nfx) ℝ :=
  indicatorProj p.holeToFineIdx

/-- Restriction projector `P_{fc}^{cc}` from `V^{h_x, H_y}` to `V^{H_x, H_y}`. -/
def projFCToCC : Matrix (Fin p.ncy × Fin p.ncx) (Fin p.ncy × Fin p.nfx) ℝ :=
  indicatorProj p.ccToFCIdx

/-- Restriction projector `P_{cf}^{cc}` from `V^{H_x, h_y}` to `V^{H_x, H_y}`. -/
def projCFToCC : Matrix (Fin p.ncy × Fin p.ncx) (Fin p.nfy × Fin p.ncx) ℝ :=
  indicatorProj p.ccToCFIdx

/-- Restriction projector `P_{ff}^{(j, i)}` from `V^{h_x, h_y}` to the single hole `(j, i)`. -/
def projFFToSingleHole (j : Fin (p.ncy + 1)) (i : Fin (p.ncx + 1)) :
    Matrix (Fin (p.ny - 1) × Fin (p.nx - 1)) (Fin p.nfy × Fin p.nfx) ℝ :=
  indicatorProj (p.singleHoleToFineIdx j i)

/-- Prolongation projector `P_{fc}^{ff} = (P_{ff}^{fc})^T`. -/
def projFCToFF : Matrix (Fin p.nfy × Fin p.nfx) (Fin p.ncy × Fin p.nfx) ℝ :=
  p.projFFToFCᵀ

/-- Prolongation projector `P_{cf}^{ff} = (P_{ff}^{cf})^T`. -/
def projCFToFF : Matrix (Fin p.nfy × Fin p.nfx) (Fin p.nfy × Fin p.ncx) ℝ :=
  p.projFFToCFᵀ

/-- Prolongation projector `P_{cc}^{ff} = (P_{ff}^{cc})^T`. -/
def projCCToFF : Matrix (Fin p.nfy × Fin p.nfx) (Fin p.ncy × Fin p.ncx) ℝ :=
  p.projFFToCCᵀ

/-- Prolongation projector `P_{holes}^{ff} = (P_{ff}^{holes})^T`. -/
def projHolesToFF :
    Matrix (Fin p.nfy × Fin p.nfx)
      ((Fin (p.ncy + 1) × Fin (p.ncx + 1)) × (Fin (p.ny - 1) × Fin (p.nx - 1))) ℝ :=
  p.projFFToHolesᵀ

/-- Prolongation projector `P_{cc}^{fc} = (P_{fc}^{cc})^T`. -/
def projCCToFC : Matrix (Fin p.ncy × Fin p.nfx) (Fin p.ncy × Fin p.ncx) ℝ :=
  p.projFCToCCᵀ

/-- Prolongation projector `P_{cc}^{cf} = (P_{cf}^{cc})^T`. -/
def projCCToCF : Matrix (Fin p.nfy × Fin p.ncx) (Fin p.ncy × Fin p.ncx) ℝ :=
  p.projCFToCCᵀ

/-- Prolongation projector `P_{(j, i)}^{ff} = (P_{ff}^{(j, i)})^T`. -/
def projSingleHoleToFF (j : Fin (p.ncy + 1)) (i : Fin (p.ncx + 1)) :
    Matrix (Fin p.nfy × Fin p.nfx) (Fin (p.ny - 1) × Fin (p.nx - 1)) ℝ :=
  (p.projFFToSingleHole j i)ᵀ

@[simp]
theorem projFFToFC_apply (a : Fin p.ncy × Fin p.nfx) (b : Fin p.nfy × Fin p.nfx) :
    p.projFFToFC a b = if p.fcToFineIdx a = b then 1 else 0 := by
  rw [projFFToFC, indicatorProj_apply]

@[simp]
theorem projFFToCF_apply (a : Fin p.nfy × Fin p.ncx) (b : Fin p.nfy × Fin p.nfx) :
    p.projFFToCF a b = if p.cfToFineIdx a = b then 1 else 0 := by
  rw [projFFToCF, indicatorProj_apply]

@[simp]
theorem projFFToCC_apply (a : Fin p.ncy × Fin p.ncx) (b : Fin p.nfy × Fin p.nfx) :
    p.projFFToCC a b = if p.ccToFineIdx a = b then 1 else 0 := by
  rw [projFFToCC, indicatorProj_apply]

@[simp]
theorem projFFToHoles_apply
    (a : (Fin (p.ncy + 1) × Fin (p.ncx + 1)) × (Fin (p.ny - 1) × Fin (p.nx - 1)))
    (b : Fin p.nfy × Fin p.nfx) :
    p.projFFToHoles a b = if p.holeToFineIdx a = b then 1 else 0 := by
  rw [projFFToHoles, indicatorProj_apply]

@[simp]
theorem projFCToCC_apply (a : Fin p.ncy × Fin p.ncx) (b : Fin p.ncy × Fin p.nfx) :
    p.projFCToCC a b = if p.ccToFCIdx a = b then 1 else 0 := by
  rw [projFCToCC, indicatorProj_apply]

@[simp]
theorem projCFToCC_apply (a : Fin p.ncy × Fin p.ncx) (b : Fin p.nfy × Fin p.ncx) :
    p.projCFToCC a b = if p.ccToCFIdx a = b then 1 else 0 := by
  rw [projCFToCC, indicatorProj_apply]

@[simp]
theorem projFFToSingleHole_apply (j : Fin (p.ncy + 1)) (i : Fin (p.ncx + 1))
    (a : Fin (p.ny - 1) × Fin (p.nx - 1)) (b : Fin p.nfy × Fin p.nfx) :
    p.projFFToSingleHole j i a b = if p.singleHoleToFineIdx j i a = b then 1 else 0 := by
  rw [projFFToSingleHole, indicatorProj_apply]

@[simp]
theorem projFCToFF_apply (b : Fin p.nfy × Fin p.nfx) (a : Fin p.ncy × Fin p.nfx) :
    p.projFCToFF b a = if p.fcToFineIdx a = b then 1 else 0 := by
  rw [projFCToFF, Matrix.transpose_apply, projFFToFC_apply]

@[simp]
theorem projCFToFF_apply (b : Fin p.nfy × Fin p.nfx) (a : Fin p.nfy × Fin p.ncx) :
    p.projCFToFF b a = if p.cfToFineIdx a = b then 1 else 0 := by
  rw [projCFToFF, Matrix.transpose_apply, projFFToCF_apply]

@[simp]
theorem projCCToFF_apply (b : Fin p.nfy × Fin p.nfx) (a : Fin p.ncy × Fin p.ncx) :
    p.projCCToFF b a = if p.ccToFineIdx a = b then 1 else 0 := by
  rw [projCCToFF, Matrix.transpose_apply, projFFToCC_apply]

@[simp]
theorem projHolesToFF_apply (b : Fin p.nfy × Fin p.nfx)
    (a : (Fin (p.ncy + 1) × Fin (p.ncx + 1)) × (Fin (p.ny - 1) × Fin (p.nx - 1))) :
    p.projHolesToFF b a = if p.holeToFineIdx a = b then 1 else 0 := by
  rw [projHolesToFF, Matrix.transpose_apply, projFFToHoles_apply]

@[simp]
theorem projCCToFC_apply (b : Fin p.ncy × Fin p.nfx) (a : Fin p.ncy × Fin p.ncx) :
    p.projCCToFC b a = if p.ccToFCIdx a = b then 1 else 0 := by
  rw [projCCToFC, Matrix.transpose_apply, projFCToCC_apply]

@[simp]
theorem projCCToCF_apply (b : Fin p.nfy × Fin p.ncx) (a : Fin p.ncy × Fin p.ncx) :
    p.projCCToCF b a = if p.ccToCFIdx a = b then 1 else 0 := by
  rw [projCCToCF, Matrix.transpose_apply, projCFToCC_apply]

@[simp]
theorem projSingleHoleToFF_apply (j : Fin (p.ncy + 1)) (i : Fin (p.ncx + 1))
    (b : Fin p.nfy × Fin p.nfx) (a : Fin (p.ny - 1) × Fin (p.nx - 1)) :
    p.projSingleHoleToFF j i b a = if p.singleHoleToFineIdx j i a = b then 1 else 0 := by
  rw [projSingleHoleToFF, Matrix.transpose_apply, projFFToSingleHole_apply]

/-! ### 5. Algebraic Identities and Norms (Proposition 2.4) -/

/-- Proposition 2.4(1): `P_{ff}^{fc} (P_{ff}^{fc})^T = P_{ff}^{fc} P_{fc}^{ff} = I`. -/
theorem projFFToFC_mul_transpose : p.projFFToFC * p.projFCToFF = 1 := by
  rw [projFFToFC, projFCToFF, projFFToFC]
  exact indicatorProj_mul_transpose p.fcToFineIdx_injective

/-- Proposition 2.4(2): `P_{ff}^{cf} (P_{ff}^{cf})^T = P_{ff}^{cf} P_{cf}^{ff} = I`. -/
theorem projFFToCF_mul_transpose : p.projFFToCF * p.projCFToFF = 1 := by
  rw [projFFToCF, projCFToFF, projFFToCF]
  exact indicatorProj_mul_transpose p.cfToFineIdx_injective

/-- Proposition 2.4(3): `P_{ff}^{cc} (P_{ff}^{cc})^T = P_{ff}^{cc} P_{cc}^{ff} = I`. -/
theorem projFFToCC_mul_transpose : p.projFFToCC * p.projCCToFF = 1 := by
  rw [projFFToCC, projCCToFF, projFFToCC]
  exact indicatorProj_mul_transpose p.ccToFineIdx_injective

/-- Proposition 2.4(4): `P_{ff}^{holes} (P_{ff}^{holes})^T = P_{ff}^{holes} P_{holes}^{ff} = I`. -/
theorem projFFToHoles_mul_transpose : p.projFFToHoles * p.projHolesToFF = 1 := by
  rw [projFFToHoles, projHolesToFF, projFFToHoles]
  exact indicatorProj_mul_transpose p.holeToFineIdx_injective

/-- Right-invertibility of `P_{fc}^{cc}`: `P_{fc}^{cc} P_{cc}^{fc} = I`. -/
theorem projFCToCC_mul_transpose : p.projFCToCC * p.projCCToFC = 1 := by
  rw [projFCToCC, projCCToFC, projFCToCC]
  exact indicatorProj_mul_transpose p.ccToFCIdx_injective

/-- Right-invertibility of `P_{cf}^{cc}`: `P_{cf}^{cc} P_{cc}^{cf} = I`. -/
theorem projCFToCC_mul_transpose : p.projCFToCC * p.projCCToCF = 1 := by
  rw [projCFToCC, projCCToCF, projCFToCC]
  exact indicatorProj_mul_transpose p.ccToCFIdx_injective

/-- Right-invertibility of each single-hole projector: `P_{ff}^{(j, i)} P_{(j, i)}^{ff} = I`. -/
theorem projFFToSingleHole_mul_transpose (j : Fin (p.ncy + 1)) (i : Fin (p.ncx + 1)) :
    p.projFFToSingleHole j i * p.projSingleHoleToFF j i = 1 := by
  rw [projFFToSingleHole, projSingleHoleToFF, projFFToSingleHole]
  exact indicatorProj_mul_transpose (p.singleHoleToFineIdx_injective j i)

/-- Transitivity of restriction through `Ω^{h_x, H_y}`: `P_{fc}^{cc} P_{ff}^{fc} = P_{ff}^{cc}`. -/
theorem projFCToCC_mul_projFFToFC : p.projFCToCC * p.projFFToFC = p.projFFToCC := by
  rw [projFCToCC, projFFToFC, indicatorProj_comp p.fcToFineIdx p.ccToFCIdx,
    p.fcToFineIdx_comp_ccToFCIdx, projFFToCC]

/-- Transitivity of restriction through `Ω^{H_x, h_y}`: `P_{cf}^{cc} P_{ff}^{cf} = P_{ff}^{cc}`. -/
theorem projCFToCC_mul_projFFToCF : p.projCFToCC * p.projFFToCF = p.projFFToCC := by
  rw [projCFToCC, projFFToCF, indicatorProj_comp p.cfToFineIdx p.ccToCFIdx,
    p.cfToFineIdx_comp_ccToCFIdx, projFFToCC]

/-- Cross-grid overlap identity `P_{ff}^{fc} P_{cf}^{ff} = P_{cc}^{fc} P_{cf}^{cc}`. -/
theorem projFFToFC_mul_projCFToFF :
    p.projFFToFC * p.projCFToFF = p.projCCToFC * p.projCFToCC := by
  rw [projFFToFC, projCFToFF, projFFToCF, projCCToFC, projFCToCC, projCFToCC]
  refine indicatorProj_mul_transpose_eq_transpose_mul p.ccToFCIdx_injective ?_
  rintro ⟨ja, ia⟩ ⟨jb, ib⟩
  constructor
  · intro heq
    have h1 : (ja.1 + 1) * p.ny - 1 = jb.1 := congrArg (fun x ↦ x.1.1) heq
    have h2 : ia.1 = (ib.1 + 1) * p.nx - 1 := congrArg (fun x ↦ x.2.1) heq
    refine ⟨(ja, ib), Prod.ext rfl (Fin.ext h2.symm), Prod.ext (Fin.ext h1) rfl⟩
  · rintro ⟨⟨jc, ic⟩, hfc, hcf⟩
    have hjc : jc = ja := congrArg Prod.fst hfc
    have hic : ic = ib := congrArg Prod.snd hcf
    subst hjc hic
    have h2 : (ic.1 + 1) * p.nx - 1 = ia.1 := congrArg (fun x ↦ x.2.1) hfc
    have h1 : (jc.1 + 1) * p.ny - 1 = jb.1 := congrArg (fun x ↦ x.1.1) hcf
    exact Prod.ext (Fin.ext h1) (Fin.ext h2.symm)

/-- Cross-grid overlap identity `P_{ff}^{cf} P_{fc}^{ff} = P_{cc}^{cf} P_{fc}^{cc}`. -/
theorem projFFToCF_mul_projFCToFF :
    p.projFFToCF * p.projFCToFF = p.projCCToCF * p.projFCToCC := by
  rw [projFFToCF, projFCToFF, projFFToFC, projCCToCF, projCFToCC, projFCToCC]
  refine indicatorProj_mul_transpose_eq_transpose_mul p.ccToCFIdx_injective ?_
  rintro ⟨ja, ia⟩ ⟨jb, ib⟩
  constructor
  · intro heq
    have h1 : ja.1 = (jb.1 + 1) * p.ny - 1 := congrArg (fun x ↦ x.1.1) heq
    have h2 : (ia.1 + 1) * p.nx - 1 = ib.1 := congrArg (fun x ↦ x.2.1) heq
    refine ⟨(jb, ia), Prod.ext (Fin.ext h1.symm) rfl, Prod.ext rfl (Fin.ext h2)⟩
  · rintro ⟨⟨jc, ic⟩, hcf, hfc⟩
    have hjc : jc = jb := congrArg Prod.fst hfc
    have hic : ic = ia := congrArg Prod.snd hcf
    subst hjc hic
    have h1 : (jc.1 + 1) * p.ny - 1 = ja.1 := congrArg (fun x ↦ x.1.1) hcf
    have h2 : (ic.1 + 1) * p.nx - 1 = ib.1 := congrArg (fun x ↦ x.2.1) hfc
    exact Prod.ext (Fin.ext h1.symm) (Fin.ext h2)

/-- Holes are orthogonal to `Ω^{h_x, H_y}`: `P_{ff}^{holes} P_{fc}^{ff} = 0`. -/
theorem projFFToHoles_mul_projFCToFF : p.projFFToHoles * p.projFCToFF = 0 := by
  rw [projFFToHoles, projFCToFF, projFFToFC]
  exact indicatorProj_mul_transpose_eq_zero p.holeToFineIdx_ne_fcToFineIdx

/-- Holes are orthogonal to `Ω^{H_x, h_y}`: `P_{ff}^{holes} P_{cf}^{ff} = 0`. -/
theorem projFFToHoles_mul_projCFToFF : p.projFFToHoles * p.projCFToFF = 0 := by
  rw [projFFToHoles, projCFToFF, projFFToCF]
  exact indicatorProj_mul_transpose_eq_zero p.holeToFineIdx_ne_cfToFineIdx

/-- Holes are orthogonal to `Ω^{H_x, H_y}`: `P_{ff}^{holes} P_{cc}^{ff} = 0`. -/
theorem projFFToHoles_mul_projCCToFF : p.projFFToHoles * p.projCCToFF = 0 := by
  rw [projFFToHoles, projCCToFF, projFFToCC]
  exact indicatorProj_mul_transpose_eq_zero p.holeToFineIdx_ne_ccToFineIdx

private theorem mem_range_fcToFineIdx_iff (r : Fin p.nfy) (c : Fin p.nfx) :
    (∃ a : Fin p.ncy × Fin p.nfx, p.fcToFineIdx a = (r, c)) ↔ (r.1 + 1) % p.ny = 0 := by
  constructor
  · rintro ⟨⟨j, i⟩, h⟩
    have hr : (j.1 + 1) * p.ny - 1 = r.1 := congrArg (fun x ↦ x.1.1) h
    have hp : 0 < (j.1 + 1) * p.ny := Nat.mul_pos (Nat.succ_pos _) p.ny_pos
    have hr' : r.1 + 1 = (j.1 + 1) * p.ny := by omega
    rw [hr', Nat.mul_mod_left]
  · intro hmod
    have hdvd : p.ny ∣ r.1 + 1 := Nat.dvd_of_mod_eq_zero hmod
    have hdiv_mul : (r.1 + 1) / p.ny * p.ny = r.1 + 1 := Nat.div_mul_cancel hdvd
    have hq_pos : 1 ≤ (r.1 + 1) / p.ny := by
      by_contra h0
      have hq0 : (r.1 + 1) / p.ny = 0 := Nat.eq_zero_of_not_pos h0
      rw [hq0, zero_mul] at hdiv_mul
      omega
    have hq_le : (r.1 + 1) / p.ny ≤ p.ncy := by
      have hlt : (r.1 + 1) / p.ny * p.ny < (p.ncy + 1) * p.ny := by
        linarith [r.2, p.hy_compat, mul_comm p.ny (p.ncy + 1)]
      have hlt' : (r.1 + 1) / p.ny < p.ncy + 1 := Nat.lt_of_mul_lt_mul_right hlt
      omega
    refine ⟨(⟨(r.1 + 1) / p.ny - 1, by omega⟩, c), Prod.ext (Fin.ext ?_) rfl⟩
    simp only [fcToFineIdx_fst_val]
    have hsub : (r.1 + 1) / p.ny - 1 + 1 = (r.1 + 1) / p.ny := by omega
    rw [hsub, hdiv_mul]
    omega

private theorem mem_range_cfToFineIdx_iff (r : Fin p.nfy) (c : Fin p.nfx) :
    (∃ a : Fin p.nfy × Fin p.ncx, p.cfToFineIdx a = (r, c)) ↔ (c.1 + 1) % p.nx = 0 := by
  constructor
  · rintro ⟨⟨j, i⟩, h⟩
    have hc : (i.1 + 1) * p.nx - 1 = c.1 := congrArg (fun x ↦ x.2.1) h
    have hp : 0 < (i.1 + 1) * p.nx := Nat.mul_pos (Nat.succ_pos _) p.nx_pos
    have hc' : c.1 + 1 = (i.1 + 1) * p.nx := by omega
    rw [hc', Nat.mul_mod_left]
  · intro hmod
    have hdvd : p.nx ∣ c.1 + 1 := Nat.dvd_of_mod_eq_zero hmod
    have hdiv_mul : (c.1 + 1) / p.nx * p.nx = c.1 + 1 := Nat.div_mul_cancel hdvd
    have hq_pos : 1 ≤ (c.1 + 1) / p.nx := by
      by_contra h0
      have hq0 : (c.1 + 1) / p.nx = 0 := Nat.eq_zero_of_not_pos h0
      rw [hq0, zero_mul] at hdiv_mul
      omega
    have hq_le : (c.1 + 1) / p.nx ≤ p.ncx := by
      have hlt : (c.1 + 1) / p.nx * p.nx < (p.ncx + 1) * p.nx := by
        linarith [c.2, p.hx_compat, mul_comm p.nx (p.ncx + 1)]
      have hlt' : (c.1 + 1) / p.nx < p.ncx + 1 := Nat.lt_of_mul_lt_mul_right hlt
      omega
    refine ⟨(r, ⟨(c.1 + 1) / p.nx - 1, by omega⟩), Prod.ext rfl (Fin.ext ?_)⟩
    simp only [cfToFineIdx_snd_val]
    have hsub : (c.1 + 1) / p.nx - 1 + 1 = (c.1 + 1) / p.nx := by omega
    rw [hsub, hdiv_mul]
    omega

private theorem mem_range_ccToFineIdx_iff (r : Fin p.nfy) (c : Fin p.nfx) :
    (∃ a : Fin p.ncy × Fin p.ncx, p.ccToFineIdx a = (r, c)) ↔
      (r.1 + 1) % p.ny = 0 ∧ (c.1 + 1) % p.nx = 0 := by
  constructor
  · rintro ⟨⟨j, i⟩, h⟩
    refine ⟨(p.mem_range_fcToFineIdx_iff r c).mp ⟨p.ccToFCIdx (j, i), ?_⟩,
      (p.mem_range_cfToFineIdx_iff r c).mp ⟨p.ccToCFIdx (j, i), ?_⟩⟩
    · rw [← h]
      exact congrFun p.fcToFineIdx_comp_ccToFCIdx (j, i)
    · rw [← h]
      exact congrFun p.cfToFineIdx_comp_ccToCFIdx (j, i)
  · rintro ⟨hr, hc⟩
    obtain ⟨⟨ja, ia'⟩, hfc⟩ := (p.mem_range_fcToFineIdx_iff r c).mpr hr
    obtain ⟨⟨ja', ia⟩, hcf⟩ := (p.mem_range_cfToFineIdx_iff r c).mpr hc
    have hr_eq : (ja.1 + 1) * p.ny - 1 = r.1 := congrArg (fun x ↦ x.1.1) hfc
    have hc_eq : (ia.1 + 1) * p.nx - 1 = c.1 := congrArg (fun x ↦ x.2.1) hcf
    refine ⟨(ja, ia), Prod.ext (Fin.ext ?_) (Fin.ext ?_)⟩
    · simp only [ccToFineIdx_fst_val]
      exact hr_eq
    · simp only [ccToFineIdx_snd_val]
      exact hc_eq

private theorem mem_range_holeToFineIdx_iff (r : Fin p.nfy) (c : Fin p.nfx) :
    (∃ h, p.holeToFineIdx h = (r, c)) ↔
      (r.1 + 1) % p.ny ≠ 0 ∧ (c.1 + 1) % p.nx ≠ 0 := by
  constructor
  · rintro ⟨h, heq⟩
    refine ⟨fun hr ↦ ?_, fun hc ↦ ?_⟩
    · obtain ⟨a, ha⟩ := (p.mem_range_fcToFineIdx_iff r c).mpr hr
      exact p.holeToFineIdx_ne_fcToFineIdx h a (heq.trans ha.symm)
    · obtain ⟨a, ha⟩ := (p.mem_range_cfToFineIdx_iff r c).mpr hc
      exact p.holeToFineIdx_ne_cfToFineIdx h a (heq.trans ha.symm)
  · rintro ⟨hr, hc⟩
    have hj_le : (r.1 + 1) / p.ny ≤ p.ncy := by
      have hmul : (r.1 + 1) / p.ny * p.ny ≤ r.1 + 1 := Nat.div_mul_le_self (r.1 + 1) p.ny
      have hlt : (r.1 + 1) / p.ny * p.ny < (p.ncy + 1) * p.ny := by
        linarith [r.2, p.hy_compat, mul_comm p.ny (p.ncy + 1)]
      have hlt' : (r.1 + 1) / p.ny < p.ncy + 1 := Nat.lt_of_mul_lt_mul_right hlt
      omega
    have hi_le : (c.1 + 1) / p.nx ≤ p.ncx := by
      have hmul : (c.1 + 1) / p.nx * p.nx ≤ c.1 + 1 := Nat.div_mul_le_self (c.1 + 1) p.nx
      have hlt : (c.1 + 1) / p.nx * p.nx < (p.ncx + 1) * p.nx := by
        linarith [c.2, p.hx_compat, mul_comm p.nx (p.ncx + 1)]
      have hlt' : (c.1 + 1) / p.nx < p.ncx + 1 := Nat.lt_of_mul_lt_mul_right hlt
      omega
    have hrmod_lt : (r.1 + 1) % p.ny < p.ny := Nat.mod_lt (r.1 + 1) p.ny_pos
    have hcmod_lt : (c.1 + 1) % p.nx < p.nx := Nat.mod_lt (c.1 + 1) p.nx_pos
    have hr_eucl : (r.1 + 1) / p.ny * p.ny + (r.1 + 1) % p.ny = r.1 + 1 := by
      linarith [Nat.div_add_mod (r.1 + 1) p.ny, mul_comm p.ny ((r.1 + 1) / p.ny)]
    have hc_eucl : (c.1 + 1) / p.nx * p.nx + (c.1 + 1) % p.nx = c.1 + 1 := by
      linarith [Nat.div_add_mod (c.1 + 1) p.nx, mul_comm p.nx ((c.1 + 1) / p.nx)]
    refine ⟨((⟨(r.1 + 1) / p.ny, by omega⟩, ⟨(c.1 + 1) / p.nx, by omega⟩),
      (⟨(r.1 + 1) % p.ny - 1, by omega⟩, ⟨(c.1 + 1) % p.nx - 1, by omega⟩)),
      Prod.ext (Fin.ext ?_) (Fin.ext ?_)⟩
    · simp only [holeToFineIdx_fst_val]
      omega
    · simp only [holeToFineIdx_snd_val]
      omega

/-- Partition of the identity matrix on the fine mesh `V^{h_x, h_y}`:
`P_{fc}^{ff} P_{ff}^{fc} + P_{cf}^{ff} P_{ff}^{cf} - P_{cc}^{ff} P_{ff}^{cc}
  + P_{holes}^{ff} P_{ff}^{holes} = I`. -/
theorem partition_of_identity :
    p.projFCToFF * p.projFFToFC + p.projCFToFF * p.projFFToCF -
      p.projCCToFF * p.projFFToCC + p.projHolesToFF * p.projFFToHoles = 1 := by
  ext ⟨r₁, c₁⟩ ⟨r₂, c₂⟩
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply]
  rw [projFCToFF, projFFToFC, projCFToFF, projFFToCF, projCCToFF, projFFToCC,
    projHolesToFF, projFFToHoles]
  rw [transpose_mul_indicatorProj_apply p.fcToFineIdx_injective,
    transpose_mul_indicatorProj_apply p.cfToFineIdx_injective,
    transpose_mul_indicatorProj_apply p.ccToFineIdx_injective,
    transpose_mul_indicatorProj_apply p.holeToFineIdx_injective]
  by_cases hrc : (r₁, c₁) = (r₂, c₂)
  · rcases Prod.mk.inj hrc with ⟨rfl, rfl⟩
    simp only [true_and, ↓reduceIte, p.mem_range_fcToFineIdx_iff, p.mem_range_cfToFineIdx_iff,
      p.mem_range_ccToFineIdx_iff, p.mem_range_holeToFineIdx_iff]
    by_cases hr : (r₁.1 + 1) % p.ny = 0 <;> by_cases hc : (c₁.1 + 1) % p.nx = 0 <;>
      simp [hr, hc]
  · simp [hrc]

/-- Proposition 2.4(5): `‖P_{ff}^{fc}‖_∞ = 1` when `1 ≤ ncy` and `1 ≤ nfx`. -/
theorem matrixInfNorm_projFFToFC (hcy : 1 ≤ p.ncy) (hfx : 1 ≤ p.nfx) :
    matrixInfNorm p.projFFToFC = 1 := by
  have : Nonempty (Fin p.ncy × Fin p.nfx) := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩)⟩
  exact matrixInfNorm_indicatorProj p.fcToFineIdx

/-- Proposition 2.4(5): `‖P_{ff}^{fc}‖₁ = 1` when `1 ≤ ncy` and `1 ≤ nfx`. -/
theorem matrixOneNorm_projFFToFC (hcy : 1 ≤ p.ncy) (hfx : 1 ≤ p.nfx) :
    matrixOneNorm p.projFFToFC = 1 := by
  have : Nonempty (Fin p.ncy × Fin p.nfx) := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩)⟩
  exact matrixOneNorm_indicatorProj p.fcToFineIdx_injective

/-- Proposition 2.4(5): `‖P_{fc}^{ff}‖₁ = 1` when `1 ≤ ncy` and `1 ≤ nfx`. -/
theorem matrixOneNorm_projFCToFF (hcy : 1 ≤ p.ncy) (hfx : 1 ≤ p.nfx) :
    matrixOneNorm p.projFCToFF = 1 :=
  p.matrixInfNorm_projFFToFC hcy hfx

/-- Proposition 2.4(5): `‖P_{fc}^{ff}‖_∞ = 1` when `1 ≤ ncy` and `1 ≤ nfx`. -/
theorem matrixInfNorm_projFCToFF (hcy : 1 ≤ p.ncy) (hfx : 1 ≤ p.nfx) :
    matrixInfNorm p.projFCToFF = 1 :=
  p.matrixOneNorm_projFFToFC hcy hfx

/-- Proposition 2.4(5): `‖P_{ff}^{cf}‖_∞ = 1` when `1 ≤ nfy` and `1 ≤ ncx`. -/
theorem matrixInfNorm_projFFToCF (hfy : 1 ≤ p.nfy) (hcx : 1 ≤ p.ncx) :
    matrixInfNorm p.projFFToCF = 1 := by
  have : Nonempty (Fin p.nfy × Fin p.ncx) := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩)⟩
  exact matrixInfNorm_indicatorProj p.cfToFineIdx

/-- Proposition 2.4(5): `‖P_{ff}^{cf}‖₁ = 1` when `1 ≤ nfy` and `1 ≤ ncx`. -/
theorem matrixOneNorm_projFFToCF (hfy : 1 ≤ p.nfy) (hcx : 1 ≤ p.ncx) :
    matrixOneNorm p.projFFToCF = 1 := by
  have : Nonempty (Fin p.nfy × Fin p.ncx) := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩)⟩
  exact matrixOneNorm_indicatorProj p.cfToFineIdx_injective

/-- Proposition 2.4(5): `‖P_{cf}^{ff}‖₁ = 1` when `1 ≤ nfy` and `1 ≤ ncx`. -/
theorem matrixOneNorm_projCFToFF (hfy : 1 ≤ p.nfy) (hcx : 1 ≤ p.ncx) :
    matrixOneNorm p.projCFToFF = 1 :=
  p.matrixInfNorm_projFFToCF hfy hcx

/-- Proposition 2.4(5): `‖P_{cf}^{ff}‖_∞ = 1` when `1 ≤ nfy` and `1 ≤ ncx`. -/
theorem matrixInfNorm_projCFToFF (hfy : 1 ≤ p.nfy) (hcx : 1 ≤ p.ncx) :
    matrixInfNorm p.projCFToFF = 1 :=
  p.matrixOneNorm_projFFToCF hfy hcx

/-- Proposition 2.4(5): `‖P_{ff}^{cc}‖_∞ = 1` when `1 ≤ ncy` and `1 ≤ ncx`. -/
theorem matrixInfNorm_projFFToCC (hcy : 1 ≤ p.ncy) (hcx : 1 ≤ p.ncx) :
    matrixInfNorm p.projFFToCC = 1 := by
  have : Nonempty (Fin p.ncy × Fin p.ncx) := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩)⟩
  exact matrixInfNorm_indicatorProj p.ccToFineIdx

/-- Proposition 2.4(5): `‖P_{ff}^{cc}‖₁ = 1` when `1 ≤ ncy` and `1 ≤ ncx`. -/
theorem matrixOneNorm_projFFToCC (hcy : 1 ≤ p.ncy) (hcx : 1 ≤ p.ncx) :
    matrixOneNorm p.projFFToCC = 1 := by
  have : Nonempty (Fin p.ncy × Fin p.ncx) := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩)⟩
  exact matrixOneNorm_indicatorProj p.ccToFineIdx_injective

/-- Proposition 2.4(5): `‖P_{cc}^{ff}‖₁ = 1` when `1 ≤ ncy` and `1 ≤ ncx`. -/
theorem matrixOneNorm_projCCToFF (hcy : 1 ≤ p.ncy) (hcx : 1 ≤ p.ncx) :
    matrixOneNorm p.projCCToFF = 1 :=
  p.matrixInfNorm_projFFToCC hcy hcx

/-- Proposition 2.4(5): `‖P_{cc}^{ff}‖_∞ = 1` when `1 ≤ ncy` and `1 ≤ ncx`. -/
theorem matrixInfNorm_projCCToFF (hcy : 1 ≤ p.ncy) (hcx : 1 ≤ p.ncx) :
    matrixInfNorm p.projCCToFF = 1 :=
  p.matrixOneNorm_projFFToCC hcy hcx

/-- Proposition 2.4(5): `‖P_{ff}^{holes}‖_∞ = 1` when `2 ≤ ny` and `2 ≤ nx`. -/
theorem matrixInfNorm_projFFToHoles (hy : 2 ≤ p.ny) (hx : 2 ≤ p.nx) :
    matrixInfNorm p.projFFToHoles = 1 := by
  have : Nonempty ((Fin (p.ncy + 1) × Fin (p.ncx + 1)) × (Fin (p.ny - 1) × Fin (p.nx - 1))) :=
    ⟨((⟨0, Nat.succ_pos _⟩, ⟨0, Nat.succ_pos _⟩), (⟨0, by omega⟩, ⟨0, by omega⟩))⟩
  exact matrixInfNorm_indicatorProj p.holeToFineIdx

/-- Proposition 2.4(5): `‖P_{ff}^{holes}‖₁ = 1` when `2 ≤ ny` and `2 ≤ nx`. -/
theorem matrixOneNorm_projFFToHoles (hy : 2 ≤ p.ny) (hx : 2 ≤ p.nx) :
    matrixOneNorm p.projFFToHoles = 1 := by
  have : Nonempty ((Fin (p.ncy + 1) × Fin (p.ncx + 1)) × (Fin (p.ny - 1) × Fin (p.nx - 1))) :=
    ⟨((⟨0, Nat.succ_pos _⟩, ⟨0, Nat.succ_pos _⟩), (⟨0, by omega⟩, ⟨0, by omega⟩))⟩
  exact matrixOneNorm_indicatorProj p.holeToFineIdx_injective

/-- Proposition 2.4(5): `‖P_{holes}^{ff}‖₁ = 1` when `2 ≤ ny` and `2 ≤ nx`. -/
theorem matrixOneNorm_projHolesToFF (hy : 2 ≤ p.ny) (hx : 2 ≤ p.nx) :
    matrixOneNorm p.projHolesToFF = 1 :=
  p.matrixInfNorm_projFFToHoles hy hx

/-- Proposition 2.4(5): `‖P_{holes}^{ff}‖_∞ = 1` when `2 ≤ ny` and `2 ≤ nx`. -/
theorem matrixInfNorm_projHolesToFF (hy : 2 ≤ p.ny) (hx : 2 ≤ p.nx) :
    matrixInfNorm p.projHolesToFF = 1 :=
  p.matrixOneNorm_projFFToHoles hy hx

end MeshParams2D

end Papers.arxiv_2303_01163
