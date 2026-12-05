module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shuaifeng Li, Yasuhiro Miyazawa, Koshiro Yamaguchi, Panayotis G. Kevrekidis, and Jinkyu Yang,
"Geometry-informed dynamic mode decomposition in origami dynamics", arXiv:2303.04323 (v1),
https://arxiv.org/abs/2303.04323v1. Original paper copyright (c) 2023 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.Matrix.KrylovBogoliubov
public import Papers.arxiv_2303_04323.BoundaryBulkGap
public import Papers.arxiv_2303_04323.BoundarySpectrum
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.Tactic.Positivity

/-!
# Spatial Boundary Localization in the Finite Kresling Chain (`2 ≤ L`, Fig. 2(d))

This module formalizes spatial boundary localization of the topological in-gap eigenmodes of the
truncated alternating-chirality Kresling chain (`2 ≤ L`, Section III, , Fig. 2(d))
of Li, Miyazawa, Yamaguchi, Kevrekidis, and Yang (`arXiv:2303.04323v1`) on top of
`Papers.arxiv_2303_04323.BoundaryBulkGap` and `Papers.arxiv_2303_04323.BoundarySpectrum`:

1. **Boundary Subspace & Orthonormal Orthogonal Complement**: definitions of the left and right
   stiff boundary vectors `leftBoundaryVec` and `rightBoundaryVec`, the `2`-dimensional boundary
   subspace `boundarySubspace`, the explicit orthonormal basis `perpBoundaryBasisVec`, and the
   isometric embedding `perpBoundaryIso` onto `(boundarySubspace c L)ᗮ`.
2. **Compressed `(4 L - 2) × (4 L - 2)` Matrix & Gap Avoidance**: definition of the real symmetric
   compressed dynamical matrix `perpChainMat` on `(boundarySubspace c L)ᗮ` and proof of
   `perpChainMat_eigenvaluesInc_avoid_gap_paperChain`, showing every eigenvalue of
   `perpChainMat paperChain L` avoids `(19000, 1509000)`.
3. **Spatial Boundary Localization (`boundary_mode_localization_paperChain` &
   `exists_orthogonal_localized_boundary_modes_paperChain`)**: every in-gap eigenmode `z` with
   eigenvalue `μ ∈ [760000, 925000]` splits orthogonally as `z = u + w` (`u ∈ boundarySubspace`,
   `w ∈ (boundarySubspace)ᗮ`) with `584000 * ‖w‖ ≤ 107000 * ‖z‖`, `‖w‖ ≤ (1 / 4) * ‖z‖`, and
   strictly more than `(15 / 16) * ‖z‖²` of its squared modal energy supported on the boundary
   separators `{0, 2 L - 1}`; combining this with `exists_orthogonal_boundary_modes_paperChain`
   yields two nonzero orthogonal boundary-localized eigenmodes for all `2 ≤ L`.

All results are proved under standard Lean axioms.
-/

public section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2303_04323

/-! ### Spatial Boundary Localization (`2 ≤ L`, Fig. 2(d)) -/

section SpatialLocalization

/-- Left boundary vector placing `e_-` at separator `0` and `0` elsewhere. -/
noncomputable def leftBoundaryVec (c : AlternatingChainParams) (L : ℕ) :
    EuclideanSpace ℝ (Fin (2 * L) × Fin 2) :=
  WithLp.toLp 2 (fun p ↦ if p.1.1 = 0 then cellStiffVec c (-1) p.2 else 0)

/-- Right boundary vector placing `e_-` at separator `2 L - 1` and `0` elsewhere. -/
noncomputable def rightBoundaryVec (c : AlternatingChainParams) (L : ℕ) :
    EuclideanSpace ℝ (Fin (2 * L) × Fin 2) :=
  WithLp.toLp 2 (fun p ↦ if p.1.1 = 2 * L - 1 then cellStiffVec c (-1) p.2 else 0)

/-- Two-dimensional boundary subspace `span {leftBoundaryVec c L, rightBoundaryVec c L}`. -/
noncomputable def boundarySubspace (c : AlternatingChainParams) (L : ℕ) :
    Submodule ℝ (EuclideanSpace ℝ (Fin (2 * L) × Fin 2)) :=
  Submodule.span ℝ {leftBoundaryVec c L, rightBoundaryVec c L}

private lemma leftBoundaryVec_inner (c : AlternatingChainParams) {L : ℕ} (hL : 1 ≤ L)
    (w : EuclideanSpace ℝ (Fin (2 * L) × Fin 2)) :
    ⟪leftBoundaryVec c L, w⟫_ℝ = (fun α ↦ w.ofLp (⟨0, by omega⟩, α)) ⬝ᵥ cellStiffVec c (-1) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  have heq : (leftBoundaryVec c L).ofLp =
      fun p ↦ if p.1 = (⟨0, by omega⟩ : Fin (2 * L)) then cellStiffVec c (-1) p.2 else 0 := by
    ext p; simp [leftBoundaryVec, Fin.ext_iff]
  rw [heq, dotProduct_site_eq, dotProduct_comm]

private lemma rightBoundaryVec_inner (c : AlternatingChainParams) {L : ℕ} (hL : 1 ≤ L)
    (w : EuclideanSpace ℝ (Fin (2 * L) × Fin 2)) :
    ⟪rightBoundaryVec c L, w⟫_ℝ =
      (fun α ↦ w.ofLp (⟨2 * L - 1, by omega⟩, α)) ⬝ᵥ cellStiffVec c (-1) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  have heq : (rightBoundaryVec c L).ofLp =
      fun p ↦ if p.1 = (⟨2 * L - 1, by omega⟩ : Fin (2 * L)) then
        cellStiffVec c (-1) p.2 else 0 := by
    ext p; simp [rightBoundaryVec, Fin.ext_iff]
  rw [heq, dotProduct_site_eq, dotProduct_comm]

private lemma boundaryVecs_orthonormal (c : AlternatingChainParams) (hm : 0 < c.m)
    (hj : 0 < c.j) (hγ : c.γ ≠ 0) {L : ℕ} (hL : 1 ≤ L) :
    Orthonormal ℝ ![leftBoundaryVec c L, rightBoundaryVec c L] := by
  rw [orthonormal_iff_ite]
  have he : cellStiffVec c (-1) ⬝ᵥ cellStiffVec c (-1) = 1 :=
    (cellVec_orthonormal c hm hj hγ (sgn := -1) (by norm_num)).1
  have h0_ne : (0 : ℕ) ≠ 2 * L - 1 := by omega
  have h00 : ⟪leftBoundaryVec c L, leftBoundaryVec c L⟫_ℝ = 1 := by
    rw [leftBoundaryVec_inner c hL]; simpa [leftBoundaryVec] using he
  have h01 : ⟪leftBoundaryVec c L, rightBoundaryVec c L⟫_ℝ = 0 := by
    rw [leftBoundaryVec_inner c hL]; simp [rightBoundaryVec, h0_ne]
  have h10 : ⟪rightBoundaryVec c L, leftBoundaryVec c L⟫_ℝ = 0 := by
    rw [real_inner_comm, h01]
  have h11 : ⟪rightBoundaryVec c L, rightBoundaryVec c L⟫_ℝ = 1 := by
    rw [rightBoundaryVec_inner c hL]; simpa [rightBoundaryVec] using he
  intro i j
  fin_cases i <;> fin_cases j
  · simpa using h00
  · simpa using h01
  · simpa using h10
  · simpa using h11

/-- Dimension `2` of `boundarySubspace c L` for `1 ≤ L`. -/
theorem boundarySubspace_finrank (c : AlternatingChainParams) (hm : 0 < c.m) (hj : 0 < c.j)
    (hγ : c.γ ≠ 0) {L : ℕ} (hL : 1 ≤ L) :
    Module.finrank ℝ (boundarySubspace c L) = 2 := by
  have hrange : Set.range ![leftBoundaryVec c L, rightBoundaryVec c L] =
      {leftBoundaryVec c L, rightBoundaryVec c L} := by
    ext x
    simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  rw [boundarySubspace, ← hrange,
    finrank_span_eq_card (boundaryVecs_orthonormal c hm hj hγ hL).linearIndependent,
    Fintype.card_fin]

private lemma mem_orthogonal_boundarySubspace_iff (c : AlternatingChainParams) {L : ℕ}
    (hL : 1 ≤ L) (w : EuclideanSpace ℝ (Fin (2 * L) × Fin 2)) :
    w ∈ (boundarySubspace c L)ᗮ ↔
      (fun α ↦ w.ofLp (⟨0, by omega⟩, α)) ⬝ᵥ cellStiffVec c (-1) = 0 ∧
        (fun α ↦ w.ofLp (⟨2 * L - 1, by omega⟩, α)) ⬝ᵥ cellStiffVec c (-1) = 0 := by
  rw [boundarySubspace, Submodule.mem_orthogonal]
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨h0, h1⟩ u hu ↦ ?_⟩
  · simpa [leftBoundaryVec_inner c hL] using h _ (Submodule.subset_span (Set.mem_insert _ _))
  · simpa [rightBoundaryVec_inner c hL] using
      h _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl))
  · induction hu using Submodule.span_induction with
    | mem x hx =>
      rcases hx with rfl | rfl
      · simpa [leftBoundaryVec_inner c hL] using h0
      · simpa [rightBoundaryVec_inner c hL] using h1
    | zero => exact inner_zero_left w
    | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
    | smul a x _ hx => rw [inner_smul_left, RCLike.conj_to_real, hx, mul_zero]

/-- Explicit orthonormal basis vectors of `(boundarySubspace c L)ᗮ` indexed by
`Fin 2 ⊕ (Fin (2 * L - 2) × Fin 2)`. -/
noncomputable def perpBoundaryBasisVec (c : AlternatingChainParams) (L : ℕ)
    (idx : Fin 2 ⊕ (Fin (2 * L - 2) × Fin 2)) : EuclideanSpace ℝ (Fin (2 * L) × Fin 2) :=
  WithLp.toLp 2 fun p ↦
    match idx with
    | Sum.inl 0 => if p.1.1 = 0 then cellSoftVec c (-1) p.2 else 0
    | Sum.inl 1 => if p.1.1 = 2 * L - 1 then cellSoftVec c (-1) p.2 else 0
    | Sum.inr (j, α) => if p.1.1 = j.1 + 1 ∧ p.2 = α then 1 else 0

private lemma perpBoundaryBasisVec_inner (c : AlternatingChainParams) {L : ℕ} (hL : 1 ≤ L)
    (idx : Fin 2 ⊕ (Fin (2 * L - 2) × Fin 2))
    (w : EuclideanSpace ℝ (Fin (2 * L) × Fin 2)) :
    ⟪perpBoundaryBasisVec c L idx, w⟫_ℝ =
      match idx with
      | Sum.inl 0 => (fun α ↦ w.ofLp (⟨0, by omega⟩, α)) ⬝ᵥ cellSoftVec c (-1)
      | Sum.inl 1 => (fun α ↦ w.ofLp (⟨2 * L - 1, by omega⟩, α)) ⬝ᵥ cellSoftVec c (-1)
      | Sum.inr (j, α) => w.ofLp (⟨j.1 + 1, by omega⟩, α) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  rcases idx with i | ⟨j, α⟩
  · have hi : i = 0 ∨ i = 1 := by fin_cases i <;> [left; right] <;> rfl
    rcases hi with rfl | rfl
    · have heq : (perpBoundaryBasisVec c L (Sum.inl 0)).ofLp =
          fun p ↦ if p.1 = (⟨0, by omega⟩ : Fin (2 * L)) then cellSoftVec c (-1) p.2 else 0 := by
        ext p; simp [perpBoundaryBasisVec, Fin.ext_iff]
      rw [heq, dotProduct_site_eq, dotProduct_comm]
    · have heq : (perpBoundaryBasisVec c L (Sum.inl 1)).ofLp =
          fun p ↦ if p.1 = (⟨2 * L - 1, by omega⟩ : Fin (2 * L)) then
            cellSoftVec c (-1) p.2 else 0 := by
        ext p; simp [perpBoundaryBasisVec, Fin.ext_iff]
      rw [heq, dotProduct_site_eq, dotProduct_comm]
  · have heq : (perpBoundaryBasisVec c L (Sum.inr (j, α))).ofLp =
        fun p ↦ if p = (⟨j.1 + 1, by omega⟩, α) then (1 : ℝ) else 0 := by
      ext p; simp [perpBoundaryBasisVec, Prod.ext_iff, Fin.ext_iff]
    rw [heq]
    simp only [dotProduct]
    rw [Finset.sum_eq_single (⟨j.1 + 1, by omega⟩, α)]
    · simp
    · intro p _ hp; simp [hp]
    · intro h; exact absurd (Finset.mem_univ _) h

private lemma perpBoundaryBasisVec_orthonormal (c : AlternatingChainParams) (hm : 0 < c.m)
    (hj : 0 < c.j) (hγ : c.γ ≠ 0) {L : ℕ} (hL : 1 ≤ L) :
    Orthonormal ℝ (perpBoundaryBasisVec c L) := by
  rw [orthonormal_iff_ite]
  have hs : cellSoftVec c (-1) ⬝ᵥ cellSoftVec c (-1) = 1 :=
    (cellVec_orthonormal c hm hj hγ (sgn := -1) (by norm_num)).2.1
  have h0_ne : (0 : ℕ) ≠ 2 * L - 1 := by omega
  intro i₁ i₂
  rcases i₁ with a | ⟨j₁, α₁⟩ <;> rcases i₂ with b | ⟨j₂, α₂⟩
  · have ha : a = 0 ∨ a = 1 := by fin_cases a <;> [left; right] <;> rfl
    have hb : b = 0 ∨ b = 1 := by fin_cases b <;> [left; right] <;> rfl
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      rw [perpBoundaryBasisVec_inner c hL]
    · simp [perpBoundaryBasisVec, hs]
    · simp [perpBoundaryBasisVec, h0_ne]
    · simp [perpBoundaryBasisVec, h0_ne.symm]
    · simp [perpBoundaryBasisVec, hs]
  · have ha : a = 0 ∨ a = 1 := by fin_cases a <;> [left; right] <;> rfl
    rcases ha with rfl | rfl <;> rw [perpBoundaryBasisVec_inner c hL]
    · simp [perpBoundaryBasisVec]
    · have hne : 2 * L ≠ j₂.1 + 2 := by omega
      simp [perpBoundaryBasisVec, hne]
  · have hb : b = 0 ∨ b = 1 := by fin_cases b <;> [left; right] <;> rfl
    rcases hb with rfl | rfl <;> rw [perpBoundaryBasisVec_inner c hL]
    · simp [perpBoundaryBasisVec]
    · simp [perpBoundaryBasisVec, show j₁.1 + 1 ≠ 2 * L - 1 by omega]
  · rw [perpBoundaryBasisVec_inner c hL]; dsimp [perpBoundaryBasisVec]
    by_cases h : (j₁, α₁) = (j₂, α₂)
    · rcases h with ⟨rfl, rfl⟩; simp
    · have hne : ¬((j₁.1 + 1 : ℕ) = j₂.1 + 1 ∧ α₁ = α₂) :=
        fun ⟨h1, h2⟩ ↦ h (Prod.ext (Fin.ext (Nat.succ.inj h1)) h2)
      rw [ite_eq_right hne, ite_eq_right (by simpa using h)]

/-- Linear map synthesizing vectors in `(boundarySubspace c L)ᗮ` from coordinates in
`Fin 2 ⊕ (Fin (2 * L - 2) × Fin 2)`. -/
noncomputable def perpBoundaryLin (c : AlternatingChainParams) (L : ℕ) :
    EuclideanSpace ℝ (Fin 2 ⊕ (Fin (2 * L - 2) × Fin 2)) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin (2 * L) × Fin 2) where
  toFun y := ∑ idx, y.ofLp idx • perpBoundaryBasisVec c L idx
  map_add' y₁ y₂ := by simp only [PiLp.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' r y := by
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, ← smul_smul, Finset.smul_sum]

/-- Isometric embedding of `EuclideanSpace ℝ (Fin 2 ⊕ (Fin (2 * L - 2) × Fin 2))` onto
`(boundarySubspace c L)ᗮ`. -/
noncomputable def perpBoundaryIso (c : AlternatingChainParams) (hm : 0 < c.m) (hj : 0 < c.j)
    (hγ : c.γ ≠ 0) {L : ℕ} (hL : 1 ≤ L) :
    EuclideanSpace ℝ (Fin 2 ⊕ (Fin (2 * L - 2) × Fin 2)) →ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin (2 * L) × Fin 2) :=
  (perpBoundaryLin c L).isometryOfInner fun x y ↦ by
    have hor := orthonormal_iff_ite.mp (perpBoundaryBasisVec_orthonormal c hm hj hγ hL)
    simp only [perpBoundaryLin, LinearMap.coe_mk, AddHom.coe_mk, sum_inner, inner_sum,
      inner_smul_left, inner_smul_right, RCLike.conj_to_real, hor, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    simp [dotProduct, mul_comm]

private lemma perpBoundaryLin_single (c : AlternatingChainParams) (L : ℕ)
    (idx : Fin 2 ⊕ (Fin (2 * L - 2) × Fin 2)) :
    perpBoundaryLin c L (EuclideanSpace.single idx 1) = perpBoundaryBasisVec c L idx := by
  simp only [perpBoundaryLin, LinearMap.coe_mk, AddHom.coe_mk, EuclideanSpace.single,
    PiLp.single_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]

private noncomputable def perpBoundaryCoord (c : AlternatingChainParams) (L : ℕ) :
    EuclideanSpace ℝ (Fin (2 * L) × Fin 2) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin 2 ⊕ (Fin (2 * L - 2) × Fin 2)) where
  toFun x := WithLp.toLp 2 (fun idx ↦ ⟪perpBoundaryBasisVec c L idx, x⟫_ℝ)
  map_add' x₁ x₂ := by ext idx; simp [inner_add_right]
  map_smul' r x := by ext idx; simp [inner_smul_right]

private lemma perpBoundaryCoord_lin (c : AlternatingChainParams) (hm : 0 < c.m) (hj : 0 < c.j)
    (hγ : c.γ ≠ 0) {L : ℕ} (hL : 1 ≤ L)
    (y : EuclideanSpace ℝ (Fin 2 ⊕ (Fin (2 * L - 2) × Fin 2))) :
    perpBoundaryCoord c L (perpBoundaryLin c L y) = y := by
  have hor := orthonormal_iff_ite.mp (perpBoundaryBasisVec_orthonormal c hm hj hγ hL)
  ext idx
  simp only [perpBoundaryCoord, perpBoundaryLin, LinearMap.coe_mk, AddHom.coe_mk, inner_sum,
    inner_smul_right, hor, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte]

private lemma perpBoundaryLin_range (c : AlternatingChainParams) (hm : 0 < c.m) (hj : 0 < c.j)
    (hγ : c.γ ≠ 0) {L : ℕ} (hL : 1 ≤ L) :
    LinearMap.range (perpBoundaryLin c L) = (boundarySubspace c L)ᗮ := by
  have hle : LinearMap.range (perpBoundaryLin c L) ≤ (boundarySubspace c L)ᗮ := by
    rintro _ ⟨y, rfl⟩
    rw [perpBoundaryLin]
    refine Submodule.sum_mem _ fun idx _ ↦ Submodule.smul_mem _ _ ?_
    rw [mem_orthogonal_boundarySubspace_iff c hL]
    have hes : cellSoftVec c (-1) ⬝ᵥ cellStiffVec c (-1) = 0 := by
      rw [dotProduct_comm]; exact (cellVec_orthonormal c hm hj hγ (sgn := -1) (by norm_num)).2.2
    have h0_ne : (0 : ℕ) ≠ 2 * L - 1 := by omega
    rcases idx with a | ⟨j, α⟩
    · have ha : a = 0 ∨ a = 1 := by fin_cases a <;> [left; right] <;> rfl
      rcases ha with rfl | rfl
      · simp [perpBoundaryBasisVec, hes, h0_ne.symm]
      · simp [perpBoundaryBasisVec, hes, h0_ne]
    · have hne : 2 * L ≠ j.1 + 2 := by omega
      simp [perpBoundaryBasisVec, hne]
  have hdim_range : Module.finrank ℝ (LinearMap.range (perpBoundaryLin c L)) = 4 * L - 2 := by
    have hinj : Function.Injective (perpBoundaryLin c L) :=
      (perpBoundaryIso c hm hj hγ hL).injective
    rw [LinearMap.finrank_range_of_inj hinj, finrank_euclideanSpace, Fintype.card_sum,
      Fintype.card_fin, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    omega
  have hdim_orth : Module.finrank ℝ (boundarySubspace c L)ᗮ = 4 * L - 2 := by
    have hsum := Submodule.finrank_add_finrank_orthogonal (boundarySubspace c L)
    rw [boundarySubspace_finrank c hm hj hγ hL, finrank_euclideanSpace, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin] at hsum
    omega
  exact Submodule.eq_of_le_of_finrank_eq hle (hdim_range.trans hdim_orth.symm)

private lemma perpBoundaryLin_coord_of_mem (c : AlternatingChainParams) (hm : 0 < c.m)
    (hj : 0 < c.j) (hγ : c.γ ≠ 0) {L : ℕ} (hL : 1 ≤ L)
    {w : EuclideanSpace ℝ (Fin (2 * L) × Fin 2)} (hw : w ∈ (boundarySubspace c L)ᗮ) :
    perpBoundaryLin c L (perpBoundaryCoord c L w) = w := by
  have hw' : w ∈ LinearMap.range (perpBoundaryLin c L) := (perpBoundaryLin_range c hm hj hγ hL) ▸ hw
  rcases hw' with ⟨y, rfl⟩
  rw [perpBoundaryCoord_lin c hm hj hγ hL]

/-- `(4 L - 2) × (4 L - 2)` real symmetric matrix obtained by compressing `truncatedChainMat c L`
onto `(boundarySubspace c L)ᗮ` along the explicit orthonormal basis `perpBoundaryBasisVec c L`. -/
noncomputable def perpChainMat (c : AlternatingChainParams) (L : ℕ) :
    Matrix (Fin 2 ⊕ (Fin (2 * L - 2) × Fin 2)) (Fin 2 ⊕ (Fin (2 * L - 2) × Fin 2)) ℝ :=
  fun p q ↦ ⟪perpBoundaryBasisVec c L p,
    (truncatedChainMat c L).toEuclideanLin (perpBoundaryBasisVec c L q)⟫_ℝ

/-- `perpChainMat c L` is real symmetric. -/
theorem perpChainMat_isHermitian (c : AlternatingChainParams) (L : ℕ) :
    (perpChainMat c L).IsHermitian := by
  ext p q
  simp only [Matrix.conjTranspose_apply, star_trivial, perpChainMat,
    EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply]
  have hT : (truncatedChainMat c L)ᵀ = truncatedChainMat c L := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (truncatedChainMat_isHermitian c L).eq
  rw [dotProduct_comm _ (perpBoundaryBasisVec c L q).ofLp, Matrix.dotProduct_mulVec,
    ← Matrix.vecMul_transpose, hT]

private lemma perpChainMat_quadForm (c : AlternatingChainParams) (L : ℕ)
    (y : Fin 2 ⊕ (Fin (2 * L - 2) × Fin 2) → ℝ) :
    y ⬝ᵥ (perpChainMat c L *ᵥ y) =
      (perpBoundaryLin c L (WithLp.toLp 2 y)).ofLp ⬝ᵥ
        (truncatedChainMat c L *ᵥ (perpBoundaryLin c L (WithLp.toLp 2 y)).ofLp) := by
  have hlhs : y ⬝ᵥ (perpChainMat c L *ᵥ y) =
      ∑ p, y p * ∑ q, ⟪perpBoundaryBasisVec c L p,
        (truncatedChainMat c L).toEuclideanLin (perpBoundaryBasisVec c L q)⟫_ℝ * y q := rfl
  have hrhs : (perpBoundaryLin c L (WithLp.toLp 2 y)).ofLp ⬝ᵥ
        (truncatedChainMat c L *ᵥ (perpBoundaryLin c L (WithLp.toLp 2 y)).ofLp) =
      ⟪perpBoundaryLin c L (WithLp.toLp 2 y),
        (truncatedChainMat c L).toEuclideanLin (perpBoundaryLin c L (WithLp.toLp 2 y))⟫_ℝ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.toLpLin_apply,
      dotProduct_comm]
  rw [hlhs, hrhs]
  dsimp [perpBoundaryLin]
  simp only [sum_inner, map_sum, map_smul, inner_sum, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real]
  have hsym : ∀ a b, ⟪perpBoundaryBasisVec c L a,
      (truncatedChainMat c L).toEuclideanLin (perpBoundaryBasisVec c L b)⟫_ℝ =
      ⟪perpBoundaryBasisVec c L b,
        (truncatedChainMat c L).toEuclideanLin (perpBoundaryBasisVec c L a)⟫_ℝ := fun a b ↦ by
    simpa [perpChainMat] using congrFun (congrFun
      (show (perpChainMat c L)ᴴ = perpChainMat c L from (perpChainMat_isHermitian c L).eq) b) a
  exact Finset.sum_congr rfl fun p _ ↦
    congrArg (y p * ·) (Finset.sum_congr rfl fun q _ ↦ by rw [hsym p q, mul_comm])

private lemma perpBoundaryLin_toEuclideanLin_eq (c : AlternatingChainParams) (hm : 0 < c.m)
    (hj : 0 < c.j) (hγ : c.γ ≠ 0) {L : ℕ} (hL : 1 ≤ L)
    (y : EuclideanSpace ℝ (Fin 2 ⊕ (Fin (2 * L - 2) × Fin 2))) :
    perpBoundaryLin c L ((perpChainMat c L).toEuclideanLin y) =
      (boundarySubspace c L)ᗮ.orthogonalProjectionOnto
        ((truncatedChainMat c L).toEuclideanLin (perpBoundaryLin c L y)) := by
  set lhs := perpBoundaryLin c L ((perpChainMat c L).toEuclideanLin y)
  set v := (truncatedChainMat c L).toEuclideanLin (perpBoundaryLin c L y)
  set rhs : EuclideanSpace ℝ (Fin (2 * L) × Fin 2) :=
    ((boundarySubspace c L)ᗮ.orthogonalProjectionOnto v : EuclideanSpace ℝ (Fin (2 * L) × Fin 2))
  have hrhs_mem : rhs ∈ (boundarySubspace c L)ᗮ := Submodule.coe_mem _
  have hcoord : perpBoundaryCoord c L lhs = perpBoundaryCoord c L rhs := by
    ext idx
    have h1 : (perpBoundaryCoord c L lhs).ofLp idx =
        ((perpChainMat c L).toEuclideanLin y).ofLp idx :=
      congrArg (fun t ↦ t.ofLp idx) (perpBoundaryCoord_lin c hm hj hγ hL _)
    have h2 : ((perpChainMat c L).toEuclideanLin y).ofLp idx =
        ⟪perpBoundaryBasisVec c L idx, v⟫_ℝ := by
      have hv : v = ∑ q, y.ofLp q •
          (truncatedChainMat c L).toEuclideanLin (perpBoundaryBasisVec c L q) := by
        dsimp [v, perpBoundaryLin]; simp only [map_sum, map_smul]
      rw [hv, inner_sum]
      simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, perpChainMat, inner_smul_right]
      exact Finset.sum_congr rfl fun q _ ↦ by ring
    have hidx_mem : perpBoundaryBasisVec c L idx ∈ (boundarySubspace c L)ᗮ := by
      rw [← perpBoundaryLin_range c hm hj hγ hL]
      exact ⟨EuclideanSpace.single idx 1, perpBoundaryLin_single c L idx⟩
    have h3 : (perpBoundaryCoord c L rhs).ofLp idx = ⟪perpBoundaryBasisVec c L idx, v⟫_ℝ := by
      have horth : ⟪perpBoundaryBasisVec c L idx, v - rhs⟫_ℝ = 0 := by
        have hsub : v - rhs = v - (boundarySubspace c L)ᗮ.starProjection v := by
          rw [Submodule.starProjection_apply]
        rw [hsub]
        exact (Submodule.mem_orthogonal _ _).mp
          (Submodule.sub_starProjection_mem_orthogonal v) _ hidx_mem
      rw [inner_sub_right] at horth
      exact (eq_of_sub_eq_zero horth).symm
    rw [h1, h2, h3]
  calc lhs = perpBoundaryLin c L (perpBoundaryCoord c L lhs) :=
        congrArg (perpBoundaryLin c L) (perpBoundaryCoord_lin c hm hj hγ hL _).symm
    _ = perpBoundaryLin c L (perpBoundaryCoord c L rhs) := by rw [hcoord]
    _ = rhs := perpBoundaryLin_coord_of_mem c hm hj hγ hL hrhs_mem

private noncomputable def fullToPerp (c : AlternatingChainParams) (L : ℕ) :
    (Fin (2 * L) × Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 ⊕ (Fin (2 * L - 2) × Fin 2) → ℝ) where
  toFun x := (perpBoundaryCoord c L (WithLp.toLp 2 x)).ofLp
  map_add' x₁ x₂ := by ext idx; simp [perpBoundaryCoord, inner_add_right]
  map_smul' r x := by ext idx; simp [perpBoundaryCoord]

private noncomputable def perpToFull (c : AlternatingChainParams) (L : ℕ) :
    (Fin 2 ⊕ (Fin (2 * L - 2) × Fin 2) → ℝ) →ₗ[ℝ] (Fin (2 * L) × Fin 2 → ℝ) where
  toFun y := (perpBoundaryLin c L (WithLp.toLp 2 y)).ofLp
  map_add' y₁ y₂ := by
    ext p; exact congrArg (fun t ↦ t.ofLp p) ((perpBoundaryLin c L).map_add _ _)
  map_smul' r y := by
    ext p; exact congrArg (fun t ↦ t.ofLp p) ((perpBoundaryLin c L).map_smul r _)

private lemma boundaryOrthProj_eq (c : AlternatingChainParams) (hm : 0 < c.m) (hj : 0 < c.j)
    (hγ : c.γ ≠ 0) {L : ℕ} (hL : 1 ≤ L) (x : EuclideanSpace ℝ (Fin (2 * L) × Fin 2)) :
    perpBoundaryLin c L (perpBoundaryCoord c L x) =
      x - ⟪leftBoundaryVec c L, x⟫_ℝ • leftBoundaryVec c L -
        ⟪rightBoundaryVec c L, x⟫_ℝ • rightBoundaryVec c L := by
  set p := x - ⟪leftBoundaryVec c L, x⟫_ℝ • leftBoundaryVec c L -
    ⟪rightBoundaryVec c L, x⟫_ℝ • rightBoundaryVec c L
  have hor := orthonormal_iff_ite.mp (boundaryVecs_orthonormal c hm hj hγ hL)
  have h00 : ⟪leftBoundaryVec c L, leftBoundaryVec c L⟫_ℝ = 1 := hor 0 0
  have h01 : ⟪leftBoundaryVec c L, rightBoundaryVec c L⟫_ℝ = 0 := hor 0 1
  have h10 : ⟪rightBoundaryVec c L, leftBoundaryVec c L⟫_ℝ = 0 := hor 1 0
  have h11 : ⟪rightBoundaryVec c L, rightBoundaryVec c L⟫_ℝ = 1 := hor 1 1
  have hp_mem : p ∈ (boundarySubspace c L)ᗮ := by
    rw [mem_orthogonal_boundarySubspace_iff c hL]
    rw [← leftBoundaryVec_inner c hL, ← rightBoundaryVec_inner c hL]
    simp only [p, inner_sub_right, inner_smul_right, h00, h01, h10, h11]
    constructor <;> ring
  have hcoord : perpBoundaryCoord c L x = perpBoundaryCoord c L p := by
    ext idx
    have hidx_mem : perpBoundaryBasisVec c L idx ∈ (boundarySubspace c L)ᗮ := by
      rw [← perpBoundaryLin_range c hm hj hγ hL]
      exact ⟨EuclideanSpace.single idx 1, perpBoundaryLin_single c L idx⟩
    have hl : ⟪perpBoundaryBasisVec c L idx, leftBoundaryVec c L⟫_ℝ = 0 := by
      rw [real_inner_comm]
      exact (Submodule.mem_orthogonal _ _).mp hidx_mem _
        (Submodule.subset_span (Set.mem_insert _ _))
    have hr : ⟪perpBoundaryBasisVec c L idx, rightBoundaryVec c L⟫_ℝ = 0 := by
      rw [real_inner_comm]
      exact (Submodule.mem_orthogonal _ _).mp hidx_mem _
        (Submodule.subset_span (Set.mem_insert_of_mem _ rfl))
    dsimp [perpBoundaryCoord, p]
    rw [inner_sub_right, inner_sub_right, inner_smul_right, inner_smul_right, hl, hr]
    ring
  rw [hcoord, perpBoundaryLin_coord_of_mem c hm hj hγ hL hp_mem]

private lemma sum_fin_bond_lo {L : ℕ} (hL : 1 ≤ L) (f : Fin (2 * L - 1) → ℝ) :
    (∑ b : Fin (2 * L - 1), f b) =
      ∑ k : Fin (2 * L), if hk : k.1 < 2 * L - 1 then f ⟨k.1, hk⟩ else 0 := by
  symm
  rw [Fintype.sum_equiv (finCongr (show 2 * L = (2 * L - 1) + 1 by omega))
      (fun k : Fin (2 * L) ↦ if hk : k.1 < 2 * L - 1 then f ⟨k.1, hk⟩ else 0)
      (fun m : Fin ((2 * L - 1) + 1) ↦ if hm : m.1 < 2 * L - 1 then f ⟨m.1, hm⟩ else 0)
      (fun _ ↦ rfl),
    Fin.sum_univ_castSucc, dite_eq_right (by simp), add_zero]
  exact Finset.sum_congr rfl fun b _ ↦ by simp

private lemma sum_fin_bond_hi {L : ℕ} (hL : 1 ≤ L) (f : Fin (2 * L - 1) → ℝ) :
    (∑ b : Fin (2 * L - 1), f b) =
      ∑ k : Fin (2 * L), if hk : 0 < k.1 then f ⟨k.1 - 1, by omega⟩ else 0 := by
  symm
  rw [Fintype.sum_equiv (finCongr (show 2 * L = (2 * L - 1) + 1 by omega))
      (fun k : Fin (2 * L) ↦ if hk : 0 < k.1 then f ⟨k.1 - 1, by omega⟩ else 0)
      (fun m : Fin ((2 * L - 1) + 1) ↦ if hm : 0 < m.1 then f ⟨m.1 - 1, by omega⟩ else 0)
      (fun _ ↦ rfl),
    Fin.sum_univ_succ, dite_eq_right (by simp), zero_add]
  exact Finset.sum_congr rfl fun b _ ↦ by simp

private lemma cellStiffVec_bondSgn_succ (c : AlternatingChainParams) (hm : 0 < c.m)
    (hj : 0 < c.j) (hγ : c.γ ≠ 0) (k : ℕ) :
    cellStiffVec c (bondSgn k) ⬝ᵥ cellStiffVec c (bondSgn (k + 1)) = cellStiffOverlap c := by
  by_cases hk : Even k
  · have hk1 : ¬Even (k + 1) := by rcases hk with ⟨m, rfl⟩; intro ⟨n, hn⟩; omega
    simp [bondSgn_def, hk, hk1, cellStiffVec_overlap c hm hj hγ]
  · have hk1 : Even (k + 1) := (Nat.not_even_iff_odd.mp hk).add_one
    simp [bondSgn_def, hk, hk1, dotProduct_comm, cellStiffVec_overlap c hm hj hγ]

private noncomputable def interiorStiffBondProjOp (c : AlternatingChainParams) (L : ℕ) :
    (Fin 2 ⊕ (Fin (2 * L - 2) × Fin 2) → ℝ) →ₗ[ℝ] (Fin (2 * L - 1) → ℝ) where
  toFun y b :=
    if hL : 0 < L then
      (fun α ↦ perpToFull c L y (⟨b.1, by omega⟩, α) -
        perpToFull c L y (⟨b.1 + 1, by omega⟩, α)) ⬝ᵥ cellStiffVec c (bondSgn b.1)
    else 0
  map_add' y₁ y₂ := by
    ext b
    by_cases hL : 0 < L
    · have hadd : (fun α ↦ perpToFull c L (y₁ + y₂) (⟨b.1, by omega⟩, α) -
            perpToFull c L (y₁ + y₂) (⟨b.1 + 1, by omega⟩, α)) =
          (fun α ↦ perpToFull c L y₁ (⟨b.1, by omega⟩, α) -
            perpToFull c L y₁ (⟨b.1 + 1, by omega⟩, α)) +
          (fun α ↦ perpToFull c L y₂ (⟨b.1, by omega⟩, α) -
            perpToFull c L y₂ (⟨b.1 + 1, by omega⟩, α)) := by
        ext α; rw [LinearMap.map_add]; simp only [Pi.add_apply]; ring
      simp only [hL, ↓reduceDIte, Pi.add_apply]
      rw [hadd, add_dotProduct]
    · simp [hL]
  map_smul' r y := by
    ext b
    by_cases hL : 0 < L
    · have hsmul : (fun α ↦ perpToFull c L (r • y) (⟨b.1, by omega⟩, α) -
            perpToFull c L (r • y) (⟨b.1 + 1, by omega⟩, α)) =
          r • (fun α ↦ perpToFull c L y (⟨b.1, by omega⟩, α) -
            perpToFull c L y (⟨b.1 + 1, by omega⟩, α)) := by
        ext α; rw [LinearMap.map_smul]; simp only [Pi.smul_apply, smul_eq_mul]; ring
      simp only [hL, ↓reduceDIte, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
      rw [hsmul, smul_dotProduct, smul_eq_mul]
    · simp [hL]

private lemma soft_sum_le_of_chain (c : AlternatingChainParams) (hm : 0 < c.m)
    (hj : 0 < c.j) (hγ : c.γ ≠ 0) {L : ℕ} (hL : 1 ≤ L) (x : Fin (2 * L) × Fin 2 → ℝ) :
    (cellSoftVec c (-1) ⬝ᵥ fun α ↦ x (⟨0, by omega⟩, α)) ^ 2 +
      (∑ b : Fin (2 * L - 1),
        (cellSoftVec c (bondSgn b.1) ⬝ᵥ
          fun α ↦ x (⟨b.1, by omega⟩, α) - x (⟨b.1 + 1, by omega⟩, α)) ^ 2) +
      (cellSoftVec c (-1) ⬝ᵥ fun α ↦ x (⟨2 * L - 1, by omega⟩, α)) ^ 2 ≤
      2 * (1 + |cellStiffOverlap c|) * (x ⬝ᵥ x) := by
  have hsum_le :
      ∑ b : Fin (2 * L - 1),
        (cellSoftVec c (bondSgn b.1) ⬝ᵥ
          fun α ↦ x (⟨b.1, by omega⟩, α) - x (⟨b.1 + 1, by omega⟩, α)) ^ 2 ≤
      (∑ b : Fin (2 * L - 1),
        2 * (cellSoftVec c (bondSgn b.1) ⬝ᵥ fun α ↦ x (⟨b.1, by omega⟩, α)) ^ 2) +
      (∑ b : Fin (2 * L - 1),
        2 * (cellSoftVec c (bondSgn b.1) ⬝ᵥ fun α ↦ x (⟨b.1 + 1, by omega⟩, α)) ^ 2) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun b _ ↦ ?_
    have hdiff : (fun α ↦ x (⟨b.1, by omega⟩, α) - x (⟨b.1 + 1, by omega⟩, α)) =
        (fun α ↦ x (⟨b.1, by omega⟩, α)) - (fun α ↦ x (⟨b.1 + 1, by omega⟩, α)) := rfl
    rw [hdiff, dotProduct_sub]
    nlinarith [sq_nonneg ((cellSoftVec c (bondSgn b.1) ⬝ᵥ fun α ↦ x (⟨b.1, by omega⟩, α)) +
      (cellSoftVec c (bondSgn b.1) ⬝ᵥ fun α ↦ x (⟨b.1 + 1, by omega⟩, α)))]
  have hA := sum_fin_bond_lo hL
    fun b ↦ 2 * (cellSoftVec c (bondSgn b.1) ⬝ᵥ fun α ↦ x (⟨b.1, by omega⟩, α)) ^ 2
  have hB := sum_fin_bond_hi hL
    fun b ↦ 2 * (cellSoftVec c (bondSgn b.1) ⬝ᵥ fun α ↦ x (⟨b.1 + 1, by omega⟩, α)) ^ 2
  have hL0 : (cellSoftVec c (-1) ⬝ᵥ fun α ↦ x (⟨0, by omega⟩, α)) ^ 2 =
      ∑ k : Fin (2 * L), if k.1 = 0 then
        (cellSoftVec c (-1) ⬝ᵥ fun α ↦ x (k, α)) ^ 2 else 0 := by
    rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin (2 * L))]
    · simp
    · intro k _ hk; have hne : k.1 ≠ 0 := fun h ↦ hk (Fin.ext h); simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hL1 : (cellSoftVec c (-1) ⬝ᵥ fun α ↦ x (⟨2 * L - 1, by omega⟩, α)) ^ 2 =
      ∑ k : Fin (2 * L), if k.1 = 2 * L - 1 then
        (cellSoftVec c (-1) ⬝ᵥ fun α ↦ x (k, α)) ^ 2 else 0 := by
    rw [Finset.sum_eq_single (⟨2 * L - 1, by omega⟩ : Fin (2 * L))]
    · simp
    · intro k _ hk; have hne : k.1 ≠ 2 * L - 1 := fun h ↦ hk (Fin.ext h); simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hsite_sum :
      (cellSoftVec c (-1) ⬝ᵥ fun α ↦ x (⟨0, by omega⟩, α)) ^ 2 +
        ((∑ b : Fin (2 * L - 1),
          2 * (cellSoftVec c (bondSgn b.1) ⬝ᵥ fun α ↦ x (⟨b.1, by omega⟩, α)) ^ 2) +
        (∑ b : Fin (2 * L - 1),
          2 * (cellSoftVec c (bondSgn b.1) ⬝ᵥ fun α ↦ x (⟨b.1 + 1, by omega⟩, α)) ^ 2)) +
        (cellSoftVec c (-1) ⬝ᵥ fun α ↦ x (⟨2 * L - 1, by omega⟩, α)) ^ 2 ≤
      ∑ k : Fin (2 * L),
        2 * ((cellSoftVec c 1 ⬝ᵥ fun α ↦ x (k, α)) ^ 2 +
          (cellSoftVec c (-1) ⬝ᵥ fun α ↦ x (k, α)) ^ 2) := by
    rw [hA, hB, hL0, hL1, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hA_k : (if hk : k.1 < 2 * L - 1 then
          2 * (cellSoftVec c (bondSgn (⟨k.1, hk⟩ : Fin (2 * L - 1)).1) ⬝ᵥ
            fun α ↦ x (⟨(⟨k.1, hk⟩ : Fin (2 * L - 1)).1, by omega⟩, α)) ^ 2 else 0) =
        if k.1 < 2 * L - 1 then
          2 * (cellSoftVec c (bondSgn k.1) ⬝ᵥ fun α ↦ x (k, α)) ^ 2 else 0 := by
      split_ifs <;> rfl
    have hB_k : (if hk : 0 < k.1 then
          2 * (cellSoftVec c (bondSgn (⟨k.1 - 1, by omega⟩ : Fin (2 * L - 1)).1) ⬝ᵥ
            fun α ↦ x (⟨(⟨k.1 - 1, by omega⟩ : Fin (2 * L - 1)).1 + 1, by omega⟩, α)) ^ 2
          else 0) =
        if 0 < k.1 then
          2 * (cellSoftVec c (bondSgn (k.1 - 1)) ⬝ᵥ fun α ↦ x (k, α)) ^ 2 else 0 := by
      split_ifs with hk
      · have heq : (⟨k.1 - 1 + 1, by omega⟩ : Fin (2 * L)) = k :=
          Fin.ext (show k.1 - 1 + 1 = k.1 by omega)
        simp [heq]
      · rfl
    rw [hA_k, hB_k]
    by_cases hk0 : k.1 = 0
    · have hs0 : bondSgn k.1 = 1 := by rw [hk0]; exact bondSgn_zero
      have h_lt : k.1 < 2 * L - 1 := by omega
      have h_npos : ¬0 < k.1 := by omega
      have h_nlast : k.1 ≠ 2 * L - 1 := by omega
      simp only [h_lt, h_npos, h_nlast, hs0, ↓reduceIte]
      simp only [hk0, ↓reduceIte]
      nlinarith [sq_nonneg (cellSoftVec c (-1) ⬝ᵥ fun α ↦ x (k, α))]
    · by_cases hk1 : k.1 = 2 * L - 1
      · have hs1 : bondSgn (k.1 - 1) = 1 := by
          rw [hk1, show 2 * L - 1 - 1 = 2 * L - 2 by omega]
          exact bondSgn_two_mul_sub_two L hL
        have h_nlt : ¬k.1 < 2 * L - 1 := by omega
        have h_pos : 0 < k.1 := by omega
        simp only [hk0, h_nlt, h_pos, hs1, ↓reduceIte]
        simp only [hk1, ↓reduceIte]
        nlinarith [sq_nonneg (cellSoftVec c (-1) ⬝ᵥ fun α ↦ x (k, α))]
      · have h_lt : k.1 < 2 * L - 1 := by omega
        have h_pos : 0 < k.1 := by omega
        simp only [hk0, h_lt, h_pos, hk1, ↓reduceIte]
        by_cases hev : Even k.1
        · have hev1 : ¬Even (k.1 - 1) := by rcases hev with ⟨m, hm⟩; intro ⟨n, hn⟩; omega
          have hs0 : bondSgn k.1 = 1 := by simp [bondSgn_def, hev]
          have hs1 : bondSgn (k.1 - 1) = -1 := by simp [bondSgn_def, hev1]
          rw [hs0, hs1]; ring_nf; rfl
        · have hev1 : Even (k.1 - 1) := by
            rcases Nat.not_even_iff_odd.mp hev with ⟨m, hm⟩; exact ⟨m, by omega⟩
          have hs0 : bondSgn k.1 = -1 := by simp [bondSgn_def, hev]
          have hs1 : bondSgn (k.1 - 1) = 1 := by simp [bondSgn_def, hev1]
          rw [hs0, hs1]; ring_nf; rfl
  calc _ ≤ _ := by linarith
    _ ≤ ∑ k : Fin (2 * L),
          2 * ((cellSoftVec c 1 ⬝ᵥ fun α ↦ x (k, α)) ^ 2 +
            (cellSoftVec c (-1) ⬝ᵥ fun α ↦ x (k, α)) ^ 2) := hsite_sum
    _ ≤ ∑ k : Fin (2 * L), 2 * (1 + |cellStiffOverlap c|) *
          ((fun α ↦ x (k, α)) ⬝ᵥ (fun α ↦ x (k, α))) := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        nlinarith [cellSoftVec_sq_sum_le c hm hj hγ (fun α ↦ x (k, α))]
    _ = 2 * (1 + |cellStiffOverlap c|) * (x ⬝ᵥ x) := by
        rw [← Finset.mul_sum, dotProduct_site_split]

private lemma quadForm_le_of_stiff_zero (c : AlternatingChainParams) (hm : 0 < c.m)
    (hj : 0 < c.j) (hγ : c.γ ≠ 0) (hsoft_nn : 0 ≤ cellSoftEig c) {L : ℕ} (hL : 1 ≤ L)
    {x : Fin (2 * L) × Fin 2 → ℝ}
    (hx0 : cellStiffVec c (-1) ⬝ᵥ (fun α ↦ x (⟨0, by omega⟩, α)) = 0)
    (hx1 : cellStiffVec c (-1) ⬝ᵥ (fun α ↦ x (⟨2 * L - 1, by omega⟩, α)) = 0)
    (hxb : ∀ b : Fin (2 * L - 1), cellStiffVec c (bondSgn b.1) ⬝ᵥ
      (fun α ↦ x (⟨b.1, by omega⟩, α) - x (⟨b.1 + 1, by omega⟩, α)) = 0) :
    x ⬝ᵥ (truncatedChainMat c L *ᵥ x) ≤
      2 * (1 + |cellStiffOverlap c|) * cellSoftEig c * (x ⬝ᵥ x) := by
  have hpos : 0 < L := hL
  rw [truncatedChainMat_quadForm c hpos,
    cellDynMat_quadForm_spectral c hm hj hγ (sgn := -1) (by norm_num),
    cellDynMat_quadForm_spectral c hm hj hγ (sgn := -1) (by norm_num), hx0, hx1]
  have hsum : ∑ b : Fin (2 * L - 1),
      (fun α ↦ x (⟨b.1, by omega⟩, α) - x (⟨b.1 + 1, by omega⟩, α)) ⬝ᵥ
        (cellDynMat c (bondSgn b.1) *ᵥ
          fun α ↦ x (⟨b.1, by omega⟩, α) - x (⟨b.1 + 1, by omega⟩, α)) =
      cellSoftEig c * ∑ b : Fin (2 * L - 1),
        (cellSoftVec c (bondSgn b.1) ⬝ᵥ
          fun α ↦ x (⟨b.1, by omega⟩, α) - x (⟨b.1 + 1, by omega⟩, α)) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [cellDynMat_quadForm_spectral c hm hj hγ (bondSgn_sq b.1), hxb b]
    ring
  rw [hsum]
  have hbound := soft_sum_le_of_chain c hm hj hγ hL x
  nlinarith

private noncomputable def interiorBondDipoleLoc (c : AlternatingChainParams) (L : ℕ)
    (b : Fin (2 * L - 1)) : Fin (2 * L) × Fin 2 → ℝ :=
  fun p ↦
    (if p.1.1 = b.1 then cellStiffVec c (bondSgn b.1) p.2 else 0) -
      (if p.1.1 = b.1 + 1 then cellStiffVec c (bondSgn b.1) p.2 else 0)

private noncomputable def interiorBondStiffOpLoc (c : AlternatingChainParams) (L : ℕ) :
    (Fin (2 * L - 1) → ℝ) →ₗ[ℝ] (Fin (2 * L) × Fin 2 → ℝ) where
  toFun y := ∑ b : Fin (2 * L - 1), y b • interiorBondDipoleLoc c L b
  map_add' y₁ y₂ := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' r y := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ← smul_smul, Finset.smul_sum]

private lemma interiorBondDipoleLoc_dotProduct {c : AlternatingChainParams} {L : ℕ} (hL : 1 ≤ L)
    (b : Fin (2 * L - 1)) (x : Fin (2 * L) × Fin 2 → ℝ) :
    interiorBondDipoleLoc c L b ⬝ᵥ x =
      cellStiffVec c (bondSgn b.1) ⬝ᵥ
        (fun α ↦ x (⟨b.1, by omega⟩, α) - x (⟨b.1 + 1, by omega⟩, α)) := by
  have heq : interiorBondDipoleLoc c L b =
      (fun p ↦ if p.1 = (⟨b.1, by omega⟩ : Fin (2 * L)) then
        cellStiffVec c (bondSgn b.1) p.2 else 0) -
      (fun p ↦ if p.1 = (⟨b.1 + 1, by omega⟩ : Fin (2 * L)) then
        cellStiffVec c (bondSgn b.1) p.2 else 0) := by
    ext p; simp only [interiorBondDipoleLoc, Pi.sub_apply, Fin.ext_iff]
  rw [heq, sub_dotProduct, dotProduct_site_eq, dotProduct_site_eq, ← dotProduct_sub]
  rfl

private lemma interiorBondStiffOpLoc_site (c : AlternatingChainParams) {L : ℕ} (hL : 1 ≤ L)
    (y : Fin (2 * L - 1) → ℝ) (k : Fin (2 * L)) :
    (fun α ↦ interiorBondStiffOpLoc c L y (k, α)) =
      (if hk : k.1 < 2 * L - 1 then
          y ⟨k.1, hk⟩ • cellStiffVec c (bondSgn k.1)
        else 0) -
      (if hk : 0 < k.1 then
          y ⟨k.1 - 1, by omega⟩ • cellStiffVec c (bondSgn (k.1 - 1))
        else 0) := by
  ext α
  simp only [interiorBondStiffOpLoc, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, interiorBondDipoleLoc, Pi.sub_apply, mul_sub,
    Finset.sum_sub_distrib]
  rw [sum_fin_bond_lo hL, sum_fin_bond_hi hL]
  congr 1
  · rw [Finset.sum_eq_single k]
    · by_cases hk : k.1 < 2 * L - 1 <;> simp [hk]
    · intro i _ hi
      have hne : k.1 ≠ i.1 := fun h ↦ hi (Fin.ext h.symm)
      split_ifs <;> simp
    · intro h; exact absurd (Finset.mem_univ k) h
  · rw [Finset.sum_eq_single k]
    · by_cases hk : 0 < k.1
      · have hsucc : k.1 - 1 + 1 = k.1 := by omega
        simp [hk, hsucc]
      · simp [hk]
    · intro i _ hi
      by_cases hi0 : 0 < i.1
      · have hne : k.1 ≠ i.1 - 1 + 1 := fun h ↦ hi (Fin.ext (by omega))
        simp [hi0, hne]
      · simp [hi0]
    · intro h; exact absurd (Finset.mem_univ k) h

private lemma interiorBondStiffOpLoc_norm_sq_ge (c : AlternatingChainParams) (hm : 0 < c.m)
    (hj : 0 < c.j) (hγ : c.γ ≠ 0) {L : ℕ} (hL : 1 ≤ L) (y : Fin (2 * L - 1) → ℝ) :
    2 * (1 - |cellStiffOverlap c|) * (y ⬝ᵥ y) ≤
      interiorBondStiffOpLoc c L y ⬝ᵥ interiorBondStiffOpLoc c L y := by
  have hsite_ge : ∀ k : Fin (2 * L),
      (if hk : k.1 < 2 * L - 1 then (1 - |cellStiffOverlap c|) * y ⟨k.1, hk⟩ ^ 2 else 0) +
      (if hk : 0 < k.1 then (1 - |cellStiffOverlap c|) * y ⟨k.1 - 1, by omega⟩ ^ 2 else 0) ≤
      (fun α ↦ interiorBondStiffOpLoc c L y (k, α)) ⬝ᵥ
        (fun α ↦ interiorBondStiffOpLoc c L y (k, α)) := by
    intro k
    rw [interiorBondStiffOpLoc_site c hL y k]
    by_cases hk0 : k.1 = 0
    · have hk_lt : k.1 < 2 * L - 1 := by omega
      have hnot_pos : ¬(0 < k.1) := by omega
      simp only [hk_lt, ↓reduceDIte, hnot_pos, sub_zero, add_zero, smul_dotProduct,
        dotProduct_smul, smul_eq_mul, (cellVec_orthonormal c hm hj hγ (bondSgn_sq k.1)).1]
      nlinarith [abs_nonneg (cellStiffOverlap c), sq_nonneg (y ⟨k.1, hk_lt⟩)]
    · by_cases hk1 : k.1 = 2 * L - 1
      · have hnot_lt : ¬(k.1 < 2 * L - 1) := by omega
        have hk_pos : 0 < k.1 := by omega
        simp only [hnot_lt, ↓reduceDIte, hk_pos, zero_sub, zero_add, neg_dotProduct,
          dotProduct_neg, smul_dotProduct, dotProduct_smul, smul_eq_mul,
          (cellVec_orthonormal c hm hj hγ (bondSgn_sq (k.1 - 1))).1]
        nlinarith [abs_nonneg (cellStiffOverlap c), sq_nonneg (y ⟨k.1 - 1, by omega⟩)]
      · have hk_lt : k.1 < 2 * L - 1 := by omega
        have hk_pos : 0 < k.1 := by omega
        simp only [hk_lt, ↓reduceDIte, hk_pos]
        have hsucc : k.1 - 1 + 1 = k.1 := by omega
        have hov : cellStiffVec c (bondSgn k.1) ⬝ᵥ cellStiffVec c (bondSgn (k.1 - 1)) =
            cellStiffOverlap c := by
          rw [dotProduct_comm]
          simpa only [hsucc] using cellStiffVec_bondSgn_succ c hm hj hγ (k.1 - 1)
        have hcross : 2 * cellStiffOverlap c * (y ⟨k.1, hk_lt⟩ * y ⟨k.1 - 1, by omega⟩) ≤
            |cellStiffOverlap c| * (y ⟨k.1, hk_lt⟩ ^ 2 + y ⟨k.1 - 1, by omega⟩ ^ 2) := by
          have habs : -|cellStiffOverlap c| ≤ cellStiffOverlap c ∧
              cellStiffOverlap c ≤ |cellStiffOverlap c| := abs_le.mp le_rfl
          nlinarith [sq_nonneg (y ⟨k.1, hk_lt⟩ - y ⟨k.1 - 1, by omega⟩),
            sq_nonneg (y ⟨k.1, hk_lt⟩ + y ⟨k.1 - 1, by omega⟩),
            abs_nonneg (cellStiffOverlap c)]
        rw [sub_dotProduct, dotProduct_sub, dotProduct_sub]
        simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul,
          (cellVec_orthonormal c hm hj hγ (bondSgn_sq k.1)).1,
          (cellVec_orthonormal c hm hj hγ (bondSgn_sq (k.1 - 1))).1,
          dotProduct_comm (cellStiffVec c (bondSgn (k.1 - 1))) (cellStiffVec c (bondSgn k.1)),
          hov]
        linarith
  have hsumA := sum_fin_bond_lo hL fun b ↦ (1 - |cellStiffOverlap c|) * y b ^ 2
  have hsumB := sum_fin_bond_hi hL fun b ↦ (1 - |cellStiffOverlap c|) * y b ^ 2
  have hyy : ∑ b : Fin (2 * L - 1), (1 - |cellStiffOverlap c|) * y b ^ 2 =
      (1 - |cellStiffOverlap c|) * (y ⬝ᵥ y) := by
    simp [dotProduct, Finset.mul_sum, sq]
  rw [hyy] at hsumA hsumB
  calc 2 * (1 - |cellStiffOverlap c|) * (y ⬝ᵥ y)
      = (1 - |cellStiffOverlap c|) * (y ⬝ᵥ y) + (1 - |cellStiffOverlap c|) * (y ⬝ᵥ y) := by ring
    _ = ∑ k : Fin (2 * L),
          ((if hk : k.1 < 2 * L - 1 then (1 - |cellStiffOverlap c|) * y ⟨k.1, hk⟩ ^ 2 else 0) +
          (if hk : 0 < k.1 then (1 - |cellStiffOverlap c|) * y ⟨k.1 - 1, by omega⟩ ^ 2
            else 0)) := by
        rw [Finset.sum_add_distrib, ← hsumA, ← hsumB]
    _ ≤ ∑ k : Fin (2 * L),
          (fun α ↦ interiorBondStiffOpLoc c L y (k, α)) ⬝ᵥ
            (fun α ↦ interiorBondStiffOpLoc c L y (k, α)) := Finset.sum_le_sum fun k _ ↦ hsite_ge k
    _ = interiorBondStiffOpLoc c L y ⬝ᵥ interiorBondStiffOpLoc c L y :=
        (dotProduct_site_split _ _).symm

private lemma quadForm_ge_of_dipole_coercive_loc (c : AlternatingChainParams) (hm : 0 < c.m)
    (hj : 0 < c.j) (hγ : c.γ ≠ 0) (hstiff_nn : 0 ≤ cellStiffEig c) (hsoft_nn : 0 ≤ cellSoftEig c)
    {L : ℕ} (hL : 1 ≤ L) (y : Fin (2 * L - 1) → ℝ) (z : Fin (2 * L) × Fin 2 → ℝ) {α : ℝ}
    (hα : 0 ≤ α) (hzz : z ⬝ᵥ z = (interiorBondStiffOpLoc c L y) ⬝ᵥ z)
    (hcoer : α * (y ⬝ᵥ y) ≤ z ⬝ᵥ z) :
    cellStiffEig c * α * (z ⬝ᵥ z) ≤ z ⬝ᵥ (truncatedChainMat c L *ᵥ z) := by
  have hzz_eq : z ⬝ᵥ z = ∑ b : Fin (2 * L - 1), y b * (interiorBondDipoleLoc c L b ⬝ᵥ z) := by
    rw [hzz, interiorBondStiffOpLoc]
    simp only [LinearMap.coe_mk, AddHom.coe_mk, sum_dotProduct, smul_dotProduct, smul_eq_mul]
  have hyy_sq : ∑ b : Fin (2 * L - 1), y b ^ 2 = y ⬝ᵥ y := by simp [dotProduct, sq]
  have hcs : (z ⬝ᵥ z) ^ 2 ≤ (y ⬝ᵥ y) * ∑ b : Fin (2 * L - 1),
      (interiorBondDipoleLoc c L b ⬝ᵥ z) ^ 2 := by
    rw [hzz_eq, ← hyy_sq]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ y
      (fun b ↦ interiorBondDipoleLoc c L b ⬝ᵥ z)
  have hdip_ge : α * (z ⬝ᵥ z) ≤ ∑ b : Fin (2 * L - 1), (interiorBondDipoleLoc c L b ⬝ᵥ z) ^ 2 := by
    by_cases hzz0 : z ⬝ᵥ z = 0
    · rw [hzz0, mul_zero]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    · have hzz_pos : 0 < z ⬝ᵥ z :=
        lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _) (Ne.symm hzz0)
      have hsum_nn : 0 ≤ ∑ b : Fin (2 * L - 1), (interiorBondDipoleLoc c L b ⬝ᵥ z) ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hmul : α * (z ⬝ᵥ z) ^ 2 ≤
          (z ⬝ᵥ z) * ∑ b : Fin (2 * L - 1), (interiorBondDipoleLoc c L b ⬝ᵥ z) ^ 2 := by
        calc α * (z ⬝ᵥ z) ^ 2 ≤ α * ((y ⬝ᵥ y) * ∑ b, (interiorBondDipoleLoc c L b ⬝ᵥ z) ^ 2) :=
              mul_le_mul_of_nonneg_left hcs hα
          _ = (α * (y ⬝ᵥ y)) * ∑ b, (interiorBondDipoleLoc c L b ⬝ᵥ z) ^ 2 := by ring
          _ ≤ (z ⬝ᵥ z) * ∑ b, (interiorBondDipoleLoc c L b ⬝ᵥ z) ^ 2 :=
              mul_le_mul_of_nonneg_right hcoer hsum_nn
      nlinarith
  have hquad_ge : cellStiffEig c * ∑ b : Fin (2 * L - 1), (interiorBondDipoleLoc c L b ⬝ᵥ z) ^ 2 ≤
      z ⬝ᵥ (truncatedChainMat c L *ᵥ z) := by
    rw [truncatedChainMat_quadForm c hL]
    have hwall : ∀ v : Fin 2 → ℝ, 0 ≤ v ⬝ᵥ (cellDynMat c (-1) *ᵥ v) := fun v ↦ by
      rw [cellDynMat_quadForm_spectral c hm hj hγ (sgn := -1) (by norm_num)]; positivity
    have h0 := hwall (fun α ↦ z (⟨0, by omega⟩, α))
    have h1 := hwall (fun α ↦ z (⟨2 * L - 1, by omega⟩, α))
    have hsum : cellStiffEig c * ∑ b : Fin (2 * L - 1), (interiorBondDipoleLoc c L b ⬝ᵥ z) ^ 2 ≤
        ∑ b : Fin (2 * L - 1),
          (fun α ↦ z (⟨b.1, by omega⟩, α) - z (⟨b.1 + 1, by omega⟩, α)) ⬝ᵥ
            (cellDynMat c (bondSgn b.1) *ᵥ
              fun α ↦ z (⟨b.1, by omega⟩, α) - z (⟨b.1 + 1, by omega⟩, α)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun b _ ↦ ?_
      rw [cellDynMat_quadForm_spectral c hm hj hγ (bondSgn_sq b.1),
        interiorBondDipoleLoc_dotProduct hL b z]
      have hsoft_term : 0 ≤ cellSoftEig c * (cellSoftVec c (bondSgn b.1) ⬝ᵥ
          fun α ↦ z (⟨b.1, by omega⟩, α) - z (⟨b.1 + 1, by omega⟩, α)) ^ 2 := by positivity
      linarith
    linarith
  calc cellStiffEig c * α * (z ⬝ᵥ z) = cellStiffEig c * (α * (z ⬝ᵥ z)) := by ring
    _ ≤ cellStiffEig c * ∑ b : Fin (2 * L - 1), (interiorBondDipoleLoc c L b ⬝ᵥ z) ^ 2 :=
        mul_le_mul_of_nonneg_left hdip_ge hstiff_nn
    _ ≤ z ⬝ᵥ (truncatedChainMat c L *ᵥ z) := hquad_ge

private lemma upperBulkPerp_coercive (c : AlternatingChainParams) (hm : 0 < c.m) (hj : 0 < c.j)
    (hγ : c.γ ≠ 0) {L : ℕ} (hL : 2 ≤ L) (y : Fin (2 * L - 1) → ℝ) :
    let yP := fullToPerp c L (interiorBondStiffOpLoc c L y)
    (2 * (1 - |cellStiffOverlap c|) - cellStiffOverlap c ^ 2) * (y ⬝ᵥ y) ≤ yP ⬝ᵥ yP := by
  intro yP
  have hL1 : 1 ≤ L := by omega
  let x := interiorBondStiffOpLoc c L y
  let xE : EuclideanSpace ℝ (Fin (2 * L) × Fin 2) := WithLp.toLp 2 x
  have hinnerL : ⟪leftBoundaryVec c L, xE⟫_ℝ = cellStiffOverlap c * y ⟨0, by omega⟩ := by
    rw [leftBoundaryVec_inner c hL1]
    have hs := interiorBondStiffOpLoc_site c hL1 y ⟨0, by omega⟩
    change (fun α ↦ x (⟨0, by omega⟩, α)) ⬝ᵥ cellStiffVec c (-1) = _
    rw [hs]; dsimp only
    rw [dite_eq_left (by omega), dite_eq_right (by omega), bondSgn_zero, sub_zero,
      smul_dotProduct, smul_eq_mul, cellStiffVec_overlap c hm hj hγ, mul_comm]
  have hinnerR : ⟪rightBoundaryVec c L, xE⟫_ℝ = -cellStiffOverlap c * y ⟨2 * L - 2, by omega⟩ := by
    rw [rightBoundaryVec_inner c hL1]
    have hs := interiorBondStiffOpLoc_site c hL1 y ⟨2 * L - 1, by omega⟩
    change (fun α ↦ x (⟨2 * L - 1, by omega⟩, α)) ⬝ᵥ cellStiffVec c (-1) = _
    rw [hs]; dsimp only
    rw [dite_eq_right (by omega), dite_eq_left (by omega), zero_sub, neg_dotProduct,
      smul_dotProduct, smul_eq_mul]
    have hb : (⟨(⟨2 * L - 1, by omega⟩ : Fin (2 * L)).1 - 1, by omega⟩ : Fin (2 * L - 1)) =
        ⟨2 * L - 2, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hb, show ((⟨2 * L - 1, by omega⟩ : Fin (2 * L)).1 - 1) = 2 * L - 2 from rfl,
      bondSgn_two_mul_sub_two L hL1, cellStiffVec_overlap c hm hj hγ]
    ring
  have hxperp_norm : ‖perpBoundaryLin c L (perpBoundaryCoord c L xE)‖ ^ 2 =
      ‖xE‖ ^ 2 - ⟪leftBoundaryVec c L, xE⟫_ℝ ^ 2 - ⟪rightBoundaryVec c L, xE⟫_ℝ ^ 2 := by
    rw [boundaryOrthProj_eq c hm hj hγ hL1]
    have hor := orthonormal_iff_ite.mp (boundaryVecs_orthonormal c hm hj hγ hL1)
    have h00 : ⟪leftBoundaryVec c L, leftBoundaryVec c L⟫_ℝ = 1 := by simpa using hor 0 0
    have h01 : ⟪leftBoundaryVec c L, rightBoundaryVec c L⟫_ℝ = 0 := by simpa using hor 0 1
    have h10 : ⟪rightBoundaryVec c L, leftBoundaryVec c L⟫_ℝ = 0 := by simpa using hor 1 0
    have h11 : ⟪rightBoundaryVec c L, rightBoundaryVec c L⟫_ℝ = 1 := by simpa using hor 1 1
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq xE]
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, real_inner_comm xE (leftBoundaryVec c L),
      real_inner_comm xE (rightBoundaryVec c L), h00, h01, h10, h11]
    ring
  have hyP_norm : yP ⬝ᵥ yP = ‖perpBoundaryLin c L (perpBoundaryCoord c L xE)‖ ^ 2 := by
    have hiso := congrArg (· ^ 2)
      ((perpBoundaryIso c hm hj hγ hL1).norm_map (perpBoundaryCoord c L xE))
    dsimp [yP, fullToPerp]
    change (perpBoundaryCoord c L xE).ofLp ⬝ᵥ (perpBoundaryCoord c L xE).ofLp = _
    rw [← norm_sq_eucl (perpBoundaryCoord c L xE)]
    exact hiso.symm
  have hsub_le : y ⟨0, by omega⟩ ^ 2 + y ⟨2 * L - 2, by omega⟩ ^ 2 ≤ y ⬝ᵥ y := by
    let i0 : Fin (2 * L - 1) := ⟨0, by omega⟩
    let i1 : Fin (2 * L - 1) := ⟨2 * L - 2, by omega⟩
    have hle : ∑ b ∈ ({i0, i1} : Finset (Fin (2 * L - 1))), y b ^ 2 ≤
        ∑ b : Fin (2 * L - 1), y b ^ 2 := Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
    rw [Finset.sum_pair (Fin.ne_of_val_ne (by dsimp [i0, i1]; omega))] at hle
    simpa [dotProduct, sq] using hle
  have hcoer := interiorBondStiffOpLoc_norm_sq_ge c hm hj hγ hL1 y
  have hxE_norm : ‖xE‖ ^ 2 = x ⬝ᵥ x := norm_sq_eucl xE
  rw [hyP_norm, hxperp_norm, hxE_norm, hinnerL, hinnerR]
  have hsq_sum : (cellStiffOverlap c * y ⟨0, by omega⟩) ^ 2 +
      (-cellStiffOverlap c * y ⟨2 * L - 2, by omega⟩) ^ 2 ≤
      cellStiffOverlap c ^ 2 * (y ⬝ᵥ y) := by
    calc _ = cellStiffOverlap c ^ 2 * (y ⟨0, by omega⟩ ^ 2 + y ⟨2 * L - 2, by omega⟩ ^ 2) := by ring
      _ ≤ cellStiffOverlap c ^ 2 * (y ⬝ᵥ y) := mul_le_mul_of_nonneg_left hsub_le (sq_nonneg _)
  nlinarith

/-- Spectral gap of the `(4 L - 2) × (4 L - 2)` compressed matrix `perpChainMat paperChain L`
(`2 ≤ L`): every ascending eigenvalue avoids `(19000, 1509000)`, i.e. lies in
`(-∞, 19000] ∪ [1509000, ∞)`. -/
theorem perpChainMat_eigenvaluesInc_avoid_gap_paperChain {L : ℕ} (hL : 2 ≤ L) :
    let hP := perpChainMat_isHermitian paperChain L
    ∀ i : Fin (Fintype.card (Fin 2 ⊕ (Fin (2 * L - 2) × Fin 2))),
      hP.eigenvaluesInc i ≤ 19000 ∨ 1509000 ≤ hP.eigenvaluesInc i := by
  have hm := paperChain_m_pos; have hj := paperChain_j_pos; have hγ := paperChain_gamma_ne_zero
  have hsp := paperChain_cell_spectral_bounds
  have hL1 : 1 ≤ L := by omega
  have hker_dim : 2 * L - 1 ≤
      Module.finrank ℝ (LinearMap.ker (interiorStiffBondProjOp paperChain L)) := by
    have hrn := LinearMap.finrank_range_add_finrank_ker (interiorStiffBondProjOp paperChain L)
    have hdom : Module.finrank ℝ (Fin 2 ⊕ (Fin (2 * L - 2) × Fin 2) → ℝ) = 4 * L - 2 := by
      rw [Module.finrank_pi, Fintype.card_sum, Fintype.card_fin, Fintype.card_prod,
        Fintype.card_fin, Fintype.card_fin]
      omega
    have hcod : Module.finrank ℝ (Fin (2 * L - 1) → ℝ) = 2 * L - 1 := by
      rw [Module.finrank_pi, Fintype.card_fin]
    have hrng : Module.finrank ℝ (LinearMap.range (interiorStiffBondProjOp paperChain L)) ≤
        2 * L - 1 := (Submodule.finrank_le _).trans_eq hcod
    omega
  let vLo := Classical.choose (exists_linearIndependent_of_le_finrank hker_dim)
  let W_lo : Submodule ℝ (Fin 2 ⊕ (Fin (2 * L - 2) × Fin 2) → ℝ) :=
    Submodule.span ℝ (Set.range ((LinearMap.ker (interiorStiffBondProjOp paperChain L)).subtype ∘
      vLo))
  let opHi : (Fin (2 * L - 1) → ℝ) →ₗ[ℝ] (Fin 2 ⊕ (Fin (2 * L - 2) × Fin 2) → ℝ) :=
    (fullToPerp paperChain L).comp (interiorBondStiffOpLoc paperChain L)
  let W_hi : Submodule ℝ (Fin 2 ⊕ (Fin (2 * L - 2) × Fin 2) → ℝ) := LinearMap.range opHi
  have hW_lo_le : W_lo ≤ LinearMap.ker (interiorStiffBondProjOp paperChain L) := by
    rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact (vLo i).2
  have hlo_dim : Module.finrank ℝ W_lo = 2 * L - 1 := by
    have hv := Classical.choose_spec (exists_linearIndependent_of_le_finrank hker_dim)
    have hv' := hv.map' (LinearMap.ker (interiorStiffBondProjOp paperChain L)).subtype
      (Submodule.ker_subtype _)
    rw [finrank_span_eq_card hv', Fintype.card_fin]
  have hhi_coer : ∀ y : Fin (2 * L - 1) → ℝ, (18119 / 10000 : ℝ) * (y ⬝ᵥ y) ≤ opHi y ⬝ᵥ opHi y := by
    intro y
    have hdd : cellStiffOverlap paperChain ^ 2 < (9 / 100 : ℝ) ^ 2 := by
      nlinarith [sq_abs (cellStiffOverlap paperChain), abs_nonneg (cellStiffOverlap paperChain),
        hsp.2.2.2.2]
    have hcoef : (18119 / 10000 : ℝ) ≤
        2 * (1 - |cellStiffOverlap paperChain|) - cellStiffOverlap paperChain ^ 2 := by
      nlinarith [hsp.2.2.2.2, hdd]
    have hyy : 0 ≤ y ⬝ᵥ y := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
    exact (mul_le_mul_of_nonneg_right hcoef hyy).trans
      (upperBulkPerp_coercive paperChain hm hj hγ hL y)
  have hhi_dim : Module.finrank ℝ W_hi = 2 * L - 1 := by
    have hinj : Function.Injective opHi := by
      rw [injective_iff_map_eq_zero]; intro y hy
      have hge := hhi_coer y; rw [hy, dotProduct_zero] at hge
      have hyy : y ⬝ᵥ y = 0 := le_antisymm (by nlinarith)
        (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
      ext b; exact mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
        fun _ _ ↦ mul_self_nonneg _).mp hyy b (Finset.mem_univ b))
    rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_pi, Fintype.card_fin]
  have hlo_bound : ∀ y ∈ W_lo, y ⬝ᵥ (perpChainMat paperChain L *ᵥ y) ≤ 19000 * (y ⬝ᵥ y) := by
    intro y hy
    let x := perpToFull paperChain L y
    have hx_mem : WithLp.toLp 2 x ∈ (boundarySubspace paperChain L)ᗮ := by
      change perpBoundaryLin paperChain L (WithLp.toLp 2 y) ∈ (boundarySubspace paperChain L)ᗮ
      rw [← perpBoundaryLin_range paperChain hm hj hγ hL1]
      exact ⟨WithLp.toLp 2 y, rfl⟩
    have hx_end := (mem_orthogonal_boundarySubspace_iff paperChain hL1 (WithLp.toLp 2 x)).mp hx_mem
    have hx0 : cellStiffVec paperChain (-1) ⬝ᵥ (fun α ↦ x (⟨0, by omega⟩, α)) = 0 := by
      rw [dotProduct_comm]; exact hx_end.1
    have hx1 : cellStiffVec paperChain (-1) ⬝ᵥ (fun α ↦ x (⟨2 * L - 1, by omega⟩, α)) = 0 := by
      rw [dotProduct_comm]; exact hx_end.2
    have hxb : ∀ b : Fin (2 * L - 1), cellStiffVec paperChain (bondSgn b.1) ⬝ᵥ
        (fun α ↦ x (⟨b.1, by omega⟩, α) - x (⟨b.1 + 1, by omega⟩, α)) = 0 := fun b ↦ by
      have hker := congrFun (LinearMap.mem_ker.mp (hW_lo_le hy)) b
      have hpos : 0 < L := hL1
      rw [dotProduct_comm]
      simpa [interiorStiffBondProjOp, x, hpos] using hker
    have hnorm : y ⬝ᵥ y = x ⬝ᵥ x := by
      have hiso := congrArg (· ^ 2) ((perpBoundaryIso paperChain hm hj hγ hL1).norm_map
        (WithLp.toLp 2 y))
      rw [norm_sq_eucl, norm_sq_eucl] at hiso; exact hiso.symm
    have hq := quadForm_le_of_stiff_zero paperChain hm hj hγ hsp.1.le hL1 hx0 hx1 hxb
    have hxx : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
    have hcoef : 2 * (1 + |cellStiffOverlap paperChain|) * cellSoftEig paperChain ≤ 19000 := by
      nlinarith only [hsp.1, hsp.2.1, hsp.2.2.2.2]
    rw [perpChainMat_quadForm, show (perpBoundaryLin paperChain L (WithLp.toLp 2 y)).ofLp = x from
      rfl, hnorm]
    exact hq.trans (mul_le_mul_of_nonneg_right hcoef hxx)
  have hhi_bound : ∀ y ∈ W_hi, 1509000 * (y ⬝ᵥ y) ≤ y ⬝ᵥ (perpChainMat paperChain L *ᵥ y) := by
    rintro _ ⟨y, rfl⟩
    set yP := opHi y
    let x := interiorBondStiffOpLoc paperChain L y
    let xP := perpToFull paperChain L yP
    have hxP_mem : WithLp.toLp 2 xP ∈ (boundarySubspace paperChain L)ᗮ := by
      change perpBoundaryLin paperChain L (WithLp.toLp 2 yP) ∈ (boundarySubspace paperChain L)ᗮ
      rw [← perpBoundaryLin_range paperChain hm hj hγ hL1]; exact ⟨WithLp.toLp 2 yP, rfl⟩
    have hyP_norm : yP ⬝ᵥ yP = xP ⬝ᵥ xP := by
      have hiso := congrArg (· ^ 2) ((perpBoundaryIso paperChain hm hj hγ hL1).norm_map
        (WithLp.toLp 2 yP))
      rw [norm_sq_eucl, norm_sq_eucl] at hiso; exact hiso.symm
    have hxP_dot_x : xP ⬝ᵥ xP = xP ⬝ᵥ x := by
      have hproj := boundaryOrthProj_eq paperChain hm hj hγ hL1 (WithLp.toLp 2 x)
      have hdiff : WithLp.toLp 2 x - WithLp.toLp 2 xP =
          ⟪leftBoundaryVec paperChain L, WithLp.toLp 2 x⟫_ℝ • leftBoundaryVec paperChain L +
            ⟪rightBoundaryVec paperChain L, WithLp.toLp 2 x⟫_ℝ • rightBoundaryVec paperChain L := by
        change WithLp.toLp 2 x - perpBoundaryLin paperChain L (perpBoundaryCoord paperChain L _) = _
        rw [hproj]; abel
      have hsub_mem : WithLp.toLp 2 x - WithLp.toLp 2 xP ∈ boundarySubspace paperChain L := by
        rw [hdiff]
        exact Submodule.add_mem _
          (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
          (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))
      have horth : ⟪WithLp.toLp 2 x - WithLp.toLp 2 xP, WithLp.toLp 2 xP⟫_ℝ = 0 :=
        (Submodule.mem_orthogonal _ _).mp hxP_mem _ hsub_mem
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] at horth
      change (x - xP) ⬝ᵥ xP = 0 at horth
      rw [sub_dotProduct, dotProduct_comm x xP] at horth; linarith
    have hq := quadForm_ge_of_dipole_coercive_loc paperChain hm hj hγ (by linarith [hsp.2.2.1])
      hsp.1.le hL1 y xP (by norm_num) (by rw [hxP_dot_x, dotProduct_comm]) (hyP_norm ▸ hhi_coer y)
    rw [perpChainMat_quadForm, show (perpBoundaryLin paperChain L (WithLp.toLp 2 yP)).ofLp =
      xP from rfl, hyP_norm]
    have hcoef : (1509000 : ℝ) ≤ cellStiffEig paperChain * (18119 / 10000) := by
      nlinarith only [hsp.2.2.1]
    have hxP_nn : 0 ≤ xP ⬝ᵥ xP := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
    exact (mul_le_mul_of_nonneg_right hcoef hxP_nn).trans hq
  have hcard : (2 * L - 1) + (2 * L - 1) + 0 =
      Fintype.card (Fin 2 ⊕ (Fin (2 * L - 2) × Fin 2)) := by
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; omega
  obtain ⟨h1, h2, -, -⟩ :=
    (perpChainMat_isHermitian paperChain L).eigenvaluesInc_in_gap_of_two_subspaces
    W_lo W_hi (by omega) (by omega) hlo_dim hhi_dim hcard hlo_bound hhi_bound
  dsimp only; intro i
  by_cases hi : i.1 < 2 * L - 1
  · exact Or.inl (h1 i hi)
  · exact Or.inr (h2 i (by omega))

private lemma boundaryVec_residual_norm_sq {L : ℕ} (hL : 2 ≤ L) :
    let c := paperChain
    let K := (truncatedChainMat c L).toEuclideanLin
    ∀ (c0 c1 : ℝ),
      ‖K (c0 • leftBoundaryVec c L + c1 • rightBoundaryVec c L) -
          cellStiffEig c • (c0 • leftBoundaryVec c L + c1 • rightBoundaryVec c L)‖ ^ 2 ≤
        107000 ^ 2 * (c0 ^ 2 + c1 ^ 2) := by
  intro c K c0 c1
  have hm := paperChain_m_pos; have hj := paperChain_j_pos; have hγ := paperChain_gamma_ne_zero
  have hL1 : 1 ≤ L := by omega
  set d := cellDynMat c 1 *ᵥ cellStiffVec c (-1)
  have hDe_m : cellDynMat c (-1) *ᵥ cellStiffVec c (-1) = cellStiffEig c • cellStiffVec c (-1) :=
    cellDynMat_mulVec_stiff c hm hj hγ (sgn := -1) (by norm_num)
  let rL : EuclideanSpace ℝ (Fin (2 * L) × Fin 2) :=
    K (leftBoundaryVec c L) - cellStiffEig c • leftBoundaryVec c L
  let rR : EuclideanSpace ℝ (Fin (2 * L) × Fin 2) :=
    K (rightBoundaryVec c L) - cellStiffEig c • rightBoundaryVec c L
  have hrL_site : ∀ k : Fin (2 * L),
      (fun α ↦ rL.ofLp (k, α)) = if k.1 = 0 then d else if k.1 = 1 then -d else 0 := fun k ↦ by
    have h0 : (fun α ↦ (leftBoundaryVec c L).ofLp (⟨0, by omega⟩, α)) = cellStiffVec c (-1) := by
      ext α; simp [leftBoundaryVec]
    have h1 : (fun α ↦ (leftBoundaryVec c L).ofLp (⟨1, by omega⟩, α)) = 0 := by
      ext α; simp [leftBoundaryVec]
    have hsub : (fun α ↦ rL.ofLp (k, α)) =
        (fun α ↦ (truncatedChainMat c L *ᵥ (leftBoundaryVec c L).ofLp) (k, α)) -
        cellStiffEig c • (fun α ↦ (leftBoundaryVec c L).ofLp (k, α)) := by
      ext α; simp [rL, K, Matrix.toLpLin_apply]
    by_cases hk0 : k.1 = 0
    · have hk_eq : k = ⟨0, by omega⟩ := Fin.ext hk0
      rw [hsub, hk_eq, truncatedChainMat_mulVec_site_zero c hL1]
      have hd0 : (fun α ↦ (leftBoundaryVec c L).ofLp (⟨0, by omega⟩, α) -
          (leftBoundaryVec c L).ofLp (⟨1, by omega⟩, α)) = cellStiffVec c (-1) := by
        ext α; rw [congrFun h0 α, congrFun h1 α]; simp
      rw [h0, hd0, hDe_m]; ext α; simp [d]
    · by_cases hk1 : k.1 = 1
      · have hk_eq : k = ⟨1, by omega⟩ := Fin.ext hk1
        rw [hsub, hk_eq, truncatedChainMat_mulVec_site_interior c hL1 _ (k :=
          1) (by omega) (by omega)]
        have hd1 : (fun α ↦ (leftBoundaryVec c L).ofLp (⟨1, by omega⟩, α) -
            (leftBoundaryVec c L).ofLp (⟨1 + 1, by omega⟩, α)) = 0 := by
          ext α; simp [leftBoundaryVec]
        have hd2 : (fun α ↦ (leftBoundaryVec c L).ofLp (⟨1 - 1, by omega⟩, α) -
            (leftBoundaryVec c L).ofLp (⟨1, by omega⟩, α)) = cellStiffVec c (-1) := by
          ext α; simp [leftBoundaryVec]
        rw [hd1, hd2, h1, bondSgn_zero, Matrix.mulVec_zero]
        ext α; simp [d]
      · have hk := truncatedChainMat_mulVec_site c hL1 (leftBoundaryVec c L).ofLp k
        have hk_pos : 0 < k.1 := by omega
        have hzero : ∀ j : Fin (2 * L), j.1 ≠ 0 →
            (fun α ↦ (leftBoundaryVec c L).ofLp (j, α)) = 0 :=
          fun j hj ↦ by ext α; simp [leftBoundaryVec, hj]
        have hdiff : ∀ j₁ j₂ : Fin (2 * L), j₁.1 ≠ 0 → j₂.1 ≠ 0 →
            (fun α ↦ (leftBoundaryVec c L).ofLp (j₁, α) -
              (leftBoundaryVec c L).ofLp (j₂, α)) = 0 :=
          fun j₁ j₂ h1 h2 ↦ by ext α; simp [leftBoundaryVec, h1, h2]
        rw [hsub, hk, dite_eq_right hk0, dite_eq_left hk_pos, hzero k hk0,
          hdiff ⟨k.1 - 1, by omega⟩ k (by dsimp; omega) hk0, Matrix.mulVec_zero, smul_zero,
          sub_zero, zero_add]
        simp only [hk0, hk1, ↓reduceIte]
        split_ifs with hlt hlast
        · rw [hdiff ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩ hk0 (by dsimp; omega),
            hzero ⟨2 * L - 1, by omega⟩ (by dsimp; omega), Matrix.mulVec_zero, Matrix.mulVec_zero,
            sub_zero, add_zero]
        · rw [hdiff ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩ hk0 (by dsimp; omega),
            Matrix.mulVec_zero, sub_zero, add_zero]
        · rw [hzero ⟨2 * L - 1, by omega⟩ (by dsimp; omega), Matrix.mulVec_zero, zero_sub,
            neg_zero, add_zero]
        · simp
  have hrR_symm : ∀ p : Fin (2 * L) × Fin 2, rR.ofLp p = rL.ofLp (parityEquiv L p) := fun p ↦ by
    have hvec : (rightBoundaryVec c L).ofLp =
        fun q ↦ (leftBoundaryVec c L).ofLp (parityEquiv L q) := by
      ext q
      simp only [rightBoundaryVec, leftBoundaryVec, parityEquiv_apply, Fin.val_rev]
      have hiff : 2 * L - (q.1.1 + 1) = 0 ↔ q.1.1 = 2 * L - 1 := by omega
      simp [hiff]
    have hmul : (truncatedChainMat c L *ᵥ (rightBoundaryVec c L).ofLp) p =
        (truncatedChainMat c L *ᵥ (leftBoundaryVec c L).ofLp) (parityEquiv L p) := by
      simp only [Matrix.mulVec, dotProduct, hvec]
      exact Fintype.sum_equiv (parityEquiv L)
        (fun q ↦ truncatedChainMat c L p q * (leftBoundaryVec c L).ofLp (parityEquiv L q))
        (fun q ↦ truncatedChainMat c L (parityEquiv L p) q * (leftBoundaryVec c L).ofLp q)
        fun q ↦ by rw [← truncatedChainMat_parity_symm c L p q]
    simp only [rR, rL, K, PiLp.sub_apply, PiLp.smul_apply, Matrix.toLpLin_apply, smul_eq_mul, hmul]
    rw [hvec]
  have hrL_norm : ‖rL‖ ^ 2 = 2 * (d ⬝ᵥ d) := by
    rw [norm_sq_eucl, dotProduct_site_split]
    let s : Finset (Fin (2 * L)) := {⟨0, by omega⟩, ⟨1, by omega⟩}
    have hsub : ∑ k ∈ s, (fun α ↦ rL.ofLp (k, α)) ⬝ᵥ (fun α ↦ rL.ofLp (k, α)) =
        ∑ k : Fin (2 * L), (fun α ↦ rL.ofLp (k, α)) ⬝ᵥ (fun α ↦ rL.ofLp (k, α)) :=
      Finset.sum_subset (Finset.subset_univ s) fun k _ hk ↦ by
        simp only [s, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, not_or] at hk
        rw [hrL_site k]; simp [show k.1 ≠ 0 from hk.1, show k.1 ≠ 1 from hk.2]
    rw [← hsub, Finset.sum_pair (Fin.ne_of_val_ne (by dsimp; omega)),
      hrL_site ⟨0, by omega⟩, hrL_site ⟨1, by omega⟩]
    simp; ring
  have hrR_norm : ‖rR‖ ^ 2 = 2 * (d ⬝ᵥ d) := by
    calc ‖rR‖ ^ 2 = ∑ p, rR.ofLp p * rR.ofLp p := by rw [norm_sq_eucl]; rfl
      _ = ∑ p, rL.ofLp (parityEquiv L p) * rL.ofLp (parityEquiv L p) :=
          Finset.sum_congr rfl fun p _ ↦ by rw [hrR_symm]
      _ = ∑ p, rL.ofLp p * rL.ofLp p :=
          Fintype.sum_equiv (parityEquiv L) _ _ fun _ ↦ rfl
      _ = ‖rL‖ ^ 2 := by rw [norm_sq_eucl]; rfl
      _ = 2 * (d ⬝ᵥ d) := hrL_norm
  have hinner_rLR : ⟪rL, rR⟫_ℝ = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_site_split]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hrR_zero : k.rev.1 ≠ 0 → k.rev.1 ≠ 1 → (fun α ↦ rR.ofLp (k, α)) = 0 := fun h0 h1 ↦ by
      ext α; rw [hrR_symm (k, α)]
      have h := congrFun (hrL_site k.rev) α
      rw [ite_eq_right h0, ite_eq_right h1] at h
      exact h
    by_cases hk0 : k.1 = 0
    · rw [hrR_zero (by simp [Fin.val_rev]; omega) (by simp [Fin.val_rev]; omega), zero_dotProduct]
    · by_cases hk1 : k.1 = 1
      · rw [hrR_zero (by simp [Fin.val_rev]; omega) (by simp [Fin.val_rev]; omega), zero_dotProduct]
      · have : (fun α ↦ rL.ofLp (k, α)) = 0 := by rw [hrL_site k]; simp [hk0, hk1]
        rw [this, dotProduct_zero]
  have hd_le : 2 * (d ⬝ᵥ d) ≤ 107000 ^ 2 := by
    have hsp := paperChain_cell_spectral_bounds
    have hsq : d ⬝ᵥ d = cellStiffEig c ^ 2 * cellStiffOverlap c ^ 2 +
        cellSoftEig c ^ 2 * (1 - cellStiffOverlap c ^ 2) := by
      dsimp [d]
      rw [cellDynMat_mulVec_sq c hm hj hγ (sgn := 1) (by norm_num),
        cellStiffVec_overlap c hm hj hγ, cellSoftVec_stiffOverlap_sq c hm hj hγ]
    have hst : cellStiffEig c ^ 2 ≤ 834000 ^ 2 := by nlinarith [hsp.2.2.1, hsp.2.2.2.1]
    have hso : cellSoftEig c ^ 2 ≤ 8600 ^ 2 := by nlinarith [hsp.1, hsp.2.1]
    have hdd : cellStiffOverlap c ^ 2 ≤ (9 / 100 : ℝ) ^ 2 := by
      nlinarith [sq_abs (cellStiffOverlap c), abs_nonneg (cellStiffOverlap c), hsp.2.2.2.2]
    have h1d : 1 - cellStiffOverlap c ^ 2 ≤ 1 := by nlinarith [sq_nonneg (cellStiffOverlap c)]
    nlinarith [sq_nonneg (cellStiffOverlap c)]
  have hlin : K (c0 • leftBoundaryVec c L + c1 • rightBoundaryVec c L) -
      cellStiffEig c • (c0 • leftBoundaryVec c L + c1 • rightBoundaryVec c L) =
      c0 • rL + c1 • rR := by
    simp only [rL, rR, map_add, map_smul, smul_add, smul_sub, smul_comm (cellStiffEig c)]
    abel
  have hinner_rRL : ⟪rR, rL⟫_ℝ = 0 := by rw [real_inner_comm, hinner_rLR]
  rw [hlin, ← real_inner_self_eq_norm_sq]
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, hinner_rLR, hinner_rRL, real_inner_self_eq_norm_sq, hrL_norm, hrR_norm]
  have heq : c0 * (c0 * (2 * (d ⬝ᵥ d)) + c1 * 0) + c1 * (c0 * 0 + c1 * (2 * (d ⬝ᵥ d))) =
      2 * (d ⬝ᵥ d) * (c0 ^ 2 + c1 ^ 2) := by ring
  rw [heq]
  exact mul_le_mul_of_nonneg_right hd_le (by positivity)

/-- **Spatial boundary localization (Fig. 2(d))**: for `2 ≤ L`, any eigenmode `z` of
`(truncatedChainMat paperChain L).toEuclideanLin` with eigenvalue `μ ∈ [760000, 925000]` splits
orthogonally as `z = u + w` (`u ∈ boundarySubspace paperChain L`,
`w ∈ (boundarySubspace paperChain L)ᗮ`) satisfying `584000 * ‖w‖ ≤ 107000 * ‖z‖`,
`‖w‖ ≤ (1 / 4) * ‖z‖`, and when `z ≠ 0`, strictly more than `(15 / 16) * ‖z‖²` of the squared
modal energy resides on the boundary separators `{0, 2 L - 1}`. -/
theorem boundary_mode_localization_paperChain {L : ℕ} (hL : 2 ≤ L)
    {z : EuclideanSpace ℝ (Fin (2 * L) × Fin 2)} {μ : ℝ}
    (hz : (truncatedChainMat paperChain L).toEuclideanLin z = μ • z)
    (hμ : μ ∈ Set.Icc (760000 : ℝ) 925000) :
    let c := paperChain
    let c0 := ⟪leftBoundaryVec c L, z⟫_ℝ
    let c1 := ⟪rightBoundaryVec c L, z⟫_ℝ
    let u := c0 • leftBoundaryVec c L + c1 • rightBoundaryVec c L
    let w := z - u
    u ∈ boundarySubspace c L ∧ w ∈ (boundarySubspace c L)ᗮ ∧ z = u + w ∧
      584000 * ‖w‖ ≤ 107000 * ‖z‖ ∧
      ‖w‖ ≤ (1 / 4 : ℝ) * ‖z‖ ∧
      (z ≠ 0 → (15 / 16 : ℝ) * ‖z‖ ^ 2 <
        ∑ p : Fin (2 * L) × Fin 2, if p.1.1 = 0 ∨ p.1.1 = 2 * L - 1 then z.ofLp p ^ 2 else 0) := by
  intro c c0 c1 u w
  have hm := paperChain_m_pos; have hj := paperChain_j_pos; have hγ := paperChain_gamma_ne_zero
  have hL1 : 1 ≤ L := by omega
  have hu_mem : u ∈ boundarySubspace c L :=
    Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))
  have hw_eq : w = perpBoundaryLin c L (perpBoundaryCoord c L z) := by
    have hp := boundaryOrthProj_eq c hm hj hγ hL1 z
    dsimp [w, u, c0, c1]; rw [hp]; abel
  have hw_mem : w ∈ (boundarySubspace c L)ᗮ := by
    rw [hw_eq, ← perpBoundaryLin_range c hm hj hγ hL1]; exact ⟨_, rfl⟩
  have hzw : z = u + w := by dsimp [w]; abel
  have hu_norm_sq : ‖u‖ ^ 2 = c0 ^ 2 + c1 ^ 2 := by
    have hor := orthonormal_iff_ite.mp (boundaryVecs_orthonormal c hm hj hγ hL1)
    have h00 : ⟪leftBoundaryVec c L, leftBoundaryVec c L⟫_ℝ = 1 := by simpa using hor 0 0
    have h01 : ⟪leftBoundaryVec c L, rightBoundaryVec c L⟫_ℝ = 0 := by simpa using hor 0 1
    have h10 : ⟪rightBoundaryVec c L, leftBoundaryVec c L⟫_ℝ = 0 := by simpa using hor 1 0
    have h11 : ⟪rightBoundaryVec c L, rightBoundaryVec c L⟫_ℝ = 1 := by simpa using hor 1 1
    rw [← real_inner_self_eq_norm_sq]
    simp only [u, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, h00, h01, h10, h11]
    ring
  have hz_pyth : ‖z‖ ^ 2 = ‖u‖ ^ 2 + ‖w‖ ^ 2 := by
    have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero u w
      ((Submodule.mem_orthogonal _ _).mp hw_mem u hu_mem)
    rw [← hzw] at h; nlinarith
  have hu_le_z : ‖u‖ ≤ ‖z‖ :=
    (sq_le_sq₀ (norm_nonneg u) (norm_nonneg z)).mp (by rw [hz_pyth]; nlinarith [sq_nonneg ‖w‖])
  let wtilde := perpBoundaryCoord c L z
  have hw_norm_eq : ‖wtilde‖ = ‖w‖ := by
    rw [← show perpBoundaryIso c hm hj hγ hL1 wtilde = w from hw_eq.symm,
      (perpBoundaryIso c hm hj hγ hL1).norm_map]
  have hgap_perp : 584000 * ‖w‖ ≤
      ‖(boundarySubspace c L)ᗮ.orthogonalProjectionOnto
        ((truncatedChainMat c L).toEuclideanLin w - μ • w)‖ := by
    have hP := perpChainMat_isHermitian c L
    have heig_gap : ∀ j, 584000 ^ 2 ≤ (hP.eigenvalues j - μ) ^ 2 := fun j ↦ by
      let e : Fin (Fintype.card (Fin 2 ⊕ (Fin (2 * L - 2) × Fin 2))) ≃
          (Fin 2 ⊕ (Fin (2 * L - 2) × Fin 2)) :=
        Fin.revPerm.trans (Fintype.equivOfCardEq (Fintype.card_fin _))
      have heig : hP.eigenvalues j = hP.eigenvaluesInc (e.symm j) := by
        rw [Matrix.IsHermitian.eigenvaluesInc_def, Matrix.IsHermitian.eigenvalues]; simp [e]
      rw [heig]
      rcases perpChainMat_eigenvaluesInc_avoid_gap_paperChain hL (e.symm j) with hle | hge
      · nlinarith [hμ.1]
      · nlinarith [hμ.2]
    have hres_sq : 584000 ^ 2 * ‖wtilde‖ ^ 2 ≤
        ‖(perpChainMat c L).toEuclideanLin wtilde - μ • wtilde‖ ^ 2 := by
      have hrepr : ∀ j, (hP.eigenvectorBasis.repr
          ((perpChainMat c L).toEuclideanLin wtilde - μ • wtilde)).ofLp j =
          (hP.eigenvalues j - μ) * (hP.eigenvectorBasis.repr wtilde).ofLp j := fun j ↦ by
        have hT : (perpChainMat c L)ᵀ = perpChainMat c L := by
          simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hP.eq
        have h1 : ⟪(perpChainMat c L).toEuclideanLin (hP.eigenvectorBasis j), wtilde⟫_ℝ =
            ⟪hP.eigenvectorBasis j, (perpChainMat c L).toEuclideanLin wtilde⟫_ℝ := by
          simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.toLpLin_apply]
          rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, hT, dotProduct_comm]
        have h2 : (perpChainMat c L).toEuclideanLin (hP.eigenvectorBasis j) =
            hP.eigenvalues j • hP.eigenvectorBasis j := by
          ext p; simpa [Matrix.toLpLin_apply] using congrFun (hP.mulVec_eigenvectorBasis j) p
        rw [h2, inner_smul_left, RCLike.conj_to_real] at h1
        rw [hP.eigenvectorBasis.repr_apply_apply, inner_sub_right, inner_smul_right,
          hP.eigenvectorBasis.repr_apply_apply, ← h1]
        ring
      have hsum_sq : ∀ x : EuclideanSpace ℝ (Fin 2 ⊕ (Fin (2 * L - 2) × Fin 2)),
          ∑ j, ‖(hP.eigenvectorBasis.repr x).ofLp j‖ ^ 2 = ‖x‖ ^ 2 := fun x ↦ by
        simpa only [hP.eigenvectorBasis.repr_apply_apply] using
          hP.eigenvectorBasis.sum_sq_norm_inner_right x
      rw [← hsum_sq wtilde, ← hsum_sq, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [hrepr j, norm_mul, Real.norm_eq_abs, mul_pow, sq_abs, Real.norm_eq_abs, sq_abs]
      exact mul_le_mul_of_nonneg_right (heig_gap j) (sq_nonneg _)
    have hnorm_eq : ‖(perpChainMat c L).toEuclideanLin wtilde - μ • wtilde‖ =
        ‖(boundarySubspace c L)ᗮ.orthogonalProjectionOnto
          ((truncatedChainMat c L).toEuclideanLin w - μ • w)‖ := by
      have hiso2 := (perpBoundaryIso c hm hj hγ hL1).norm_map
        ((perpChainMat c L).toEuclideanLin wtilde - μ • wtilde)
      have hmap : ((perpBoundaryIso c hm hj hγ hL1)
          ((perpChainMat c L).toEuclideanLin wtilde - μ • wtilde) :
          EuclideanSpace ℝ (Fin (2 * L) × Fin 2)) =
          ((boundarySubspace c L)ᗮ.orthogonalProjectionOnto
            ((truncatedChainMat c L).toEuclideanLin w - μ • w) :
            EuclideanSpace ℝ (Fin (2 * L) × Fin 2)) := by
        have hw_proj : ((boundarySubspace c L)ᗮ.orthogonalProjectionOnto w :
            EuclideanSpace ℝ (Fin (2 * L) × Fin 2)) = w := by
          rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨w, hw_mem⟩]
        change perpBoundaryLin c L ((perpChainMat c L).toEuclideanLin wtilde - μ • wtilde) = _
        rw [map_sub, map_smul, perpBoundaryLin_toEuclideanLin_eq c hm hj hγ hL1 wtilde,
          show perpBoundaryLin c L wtilde = w from hw_eq.symm]
        nth_rw 2 [← hw_proj]
        simp only [map_sub, map_smul, Submodule.coe_sub, Submodule.coe_smul_of_tower]
      rw [← hiso2, hmap]
      rfl
    rw [← hnorm_eq, ← hw_norm_eq]
    exact le_of_sq_le_sq (by rw [mul_pow]; exact hres_sq) (norm_nonneg _)
  have hproj_eq : (boundarySubspace c L)ᗮ.orthogonalProjectionOnto
        ((truncatedChainMat c L).toEuclideanLin w - μ • w) =
      -(boundarySubspace c L)ᗮ.orthogonalProjectionOnto
        ((truncatedChainMat c L).toEuclideanLin u - cellStiffEig c • u) := by
    have h1 : (truncatedChainMat c L).toEuclideanLin w - μ • w =
        (μ - cellStiffEig c) • u -
          ((truncatedChainMat c L).toEuclideanLin u - cellStiffEig c • u) := by
      have hsub : (truncatedChainMat c L).toEuclideanLin w - μ • w =
          μ • u - (truncatedChainMat c L).toEuclideanLin u := by
        dsimp [w]; rw [map_sub, smul_sub, hz]; abel
      rw [hsub, sub_smul]; abel
    have hzero_u : (boundarySubspace c L)ᗮ.orthogonalProjectionOnto
        ((μ - cellStiffEig c) • u) = 0 :=
      Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr
        (Submodule.le_orthogonal_orthogonal _ (Submodule.smul_mem _ _ hu_mem))
    rw [h1, map_sub, hzero_u, zero_sub]
  have hle_u : ‖(boundarySubspace c L)ᗮ.orthogonalProjectionOnto
        ((truncatedChainMat c L).toEuclideanLin u - cellStiffEig c • u)‖ ≤
      107000 * ‖z‖ := by
    have hnorm1 := ((boundarySubspace c L)ᗮ.orthogonalProjectionOnto.le_opNorm
      ((truncatedChainMat c L).toEuclideanLin u - cellStiffEig c • u)).trans
      (mul_le_mul_of_nonneg_right (Submodule.orthogonalProjectionOnto_norm_le _) (norm_nonneg _))
    have hu_res' : ‖(truncatedChainMat c L).toEuclideanLin u - cellStiffEig c • u‖ ≤
        107000 * ‖u‖ :=
      le_of_sq_le_sq (by rw [mul_pow, hu_norm_sq]; exact boundaryVec_residual_norm_sq hL c0 c1)
        (mul_nonneg (by norm_num) (norm_nonneg u))
    linarith [mul_le_mul_of_nonneg_left hu_le_z (by norm_num : (0 : ℝ) ≤ 107000)]
  have h584 : 584000 * ‖w‖ ≤ 107000 * ‖z‖ := by
    calc 584000 * ‖w‖ ≤ ‖(boundarySubspace c L)ᗮ.orthogonalProjectionOnto
            ((truncatedChainMat c L).toEuclideanLin w - μ • w)‖ := hgap_perp
      _ = ‖(boundarySubspace c L)ᗮ.orthogonalProjectionOnto
            ((truncatedChainMat c L).toEuclideanLin u - cellStiffEig c • u)‖ := by
          rw [hproj_eq, norm_neg]
      _ ≤ 107000 * ‖z‖ := hle_u
  have hz_nn : 0 ≤ ‖z‖ := norm_nonneg z
  have hw_le : ‖w‖ ≤ (1 / 4 : ℝ) * ‖z‖ := by linarith
  refine ⟨hu_mem, hw_mem, hzw, h584, hw_le, fun hz0 ↦ ?_⟩
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hw_lt : ‖w‖ < (1 / 4 : ℝ) * ‖z‖ := by linarith
  have hw_sq_lt : ‖w‖ ^ 2 < (1 / 16 : ℝ) * ‖z‖ ^ 2 := by
    have h1 := pow_lt_pow_left₀ hw_lt (norm_nonneg w) (by norm_num : 2 ≠ 0)
    linarith
  have h_off : ∑ p : Fin (2 * L) × Fin 2,
        (if ¬(p.1.1 = 0 ∨ p.1.1 = 2 * L - 1) then z.ofLp p ^ 2 else 0) ≤ ‖w‖ ^ 2 := by
    have hterm : ∀ p : Fin (2 * L) × Fin 2,
        (if ¬(p.1.1 = 0 ∨ p.1.1 = 2 * L - 1) then z.ofLp p ^ 2 else 0) ≤ w.ofLp p ^ 2 := fun p ↦ by
      by_cases hp : p.1.1 = 0 ∨ p.1.1 = 2 * L - 1
      · simp [hp, sq_nonneg]
      · have hnot0 : p.1.1 ≠ 0 := fun h ↦ hp (Or.inl h)
        have hnot1 : p.1.1 ≠ 2 * L - 1 := fun h ↦ hp (Or.inr h)
        have hu0 : u.ofLp p = 0 := by simp [u, leftBoundaryVec, rightBoundaryVec, hnot0, hnot1]
        have hwp : w.ofLp p = z.ofLp p := by simp [w, hu0]
        simp [hp, hwp]
    calc _ ≤ ∑ p : Fin (2 * L) × Fin 2, w.ofLp p ^ 2 := Finset.sum_le_sum fun p _ ↦ hterm p
      _ = ‖w‖ ^ 2 := by rw [norm_sq_eucl]; simp [dotProduct, sq]
  have hsplit : ‖z‖ ^ 2 =
      (∑ p : Fin (2 * L) × Fin 2, if p.1.1 = 0 ∨ p.1.1 = 2 * L - 1 then z.ofLp p ^ 2 else 0) +
      (∑ p : Fin (2 * L) × Fin 2,
        if ¬(p.1.1 = 0 ∨ p.1.1 = 2 * L - 1) then z.ofLp p ^ 2 else 0) := by
    rw [← Finset.sum_add_distrib, norm_sq_eucl]
    simp only [dotProduct, sq]; exact Finset.sum_congr rfl fun p _ ↦ by split_ifs <;> ring
  linarith [hsplit, h_off, hw_sq_lt]

/-- Existence of two nonzero orthogonal boundary-localized eigenmodes of
`(truncatedChainMat paperChain L).toEuclideanLin` (`2 ≤ L`, Fig. 2(d)) with eigenvalues
`μ_even, μ_odd ∈ [760000, 925000]`: each mode splits orthogonally as `z = u + w` with
`u ∈ boundarySubspace paperChain L`, `w ∈ (boundarySubspace paperChain L)ᗮ`,
`584000 * ‖w‖ ≤ 107000 * ‖z‖`, `‖w‖ ≤ (1 / 4) * ‖z‖`, and strictly more than `(15 / 16) * ‖z‖²`
of its squared modal energy supported on the boundary separators `{0, 2 L - 1}`. -/
theorem exists_orthogonal_localized_boundary_modes_paperChain {L : ℕ} (hL : 2 ≤ L) :
    ∃ (z_even z_odd : EuclideanSpace ℝ (Fin (2 * L) × Fin 2)) (μ_even μ_odd : ℝ),
      z_even ≠ 0 ∧ z_odd ≠ 0 ∧ ⟪z_even, z_odd⟫_ℝ = 0 ∧
      μ_even ∈ Set.Icc (760000 : ℝ) 925000 ∧ μ_odd ∈ Set.Icc (760000 : ℝ) 925000 ∧
      (truncatedChainMat paperChain L).toEuclideanLin z_even = μ_even • z_even ∧
      (truncatedChainMat paperChain L).toEuclideanLin z_odd = μ_odd • z_odd ∧
      (∃ u_even ∈ boundarySubspace paperChain L,
        ∃ w_even ∈ (boundarySubspace paperChain L)ᗮ,
          z_even = u_even + w_even ∧
          584000 * ‖w_even‖ ≤ 107000 * ‖z_even‖ ∧
          ‖w_even‖ ≤ (1 / 4 : ℝ) * ‖z_even‖) ∧
      (15 / 16 : ℝ) * ‖z_even‖ ^ 2 <
        ∑ p : Fin (2 * L) × Fin 2,
          (if p.1.1 = 0 ∨ p.1.1 = 2 * L - 1 then z_even.ofLp p ^ 2 else 0) ∧
      (∃ u_odd ∈ boundarySubspace paperChain L,
        ∃ w_odd ∈ (boundarySubspace paperChain L)ᗮ,
          z_odd = u_odd + w_odd ∧
          584000 * ‖w_odd‖ ≤ 107000 * ‖z_odd‖ ∧
          ‖w_odd‖ ≤ (1 / 4 : ℝ) * ‖z_odd‖) ∧
      (15 / 16 : ℝ) * ‖z_odd‖ ^ 2 <
        ∑ p : Fin (2 * L) × Fin 2,
          (if p.1.1 = 0 ∨ p.1.1 = 2 * L - 1 then z_odd.ofLp p ^ 2 else 0) := by
  obtain ⟨v_even, v_odd, μ_even, μ_odd, hv_even0, hv_odd0, horth, hμ_even, hμ_odd,
    hK_even, hK_odd⟩ := exists_orthogonal_boundary_modes_paperChain hL
  let z_even : EuclideanSpace ℝ (Fin (2 * L) × Fin 2) := WithLp.toLp 2 v_even
  let z_odd : EuclideanSpace ℝ (Fin (2 * L) × Fin 2) := WithLp.toLp 2 v_odd
  have hz_even0 : z_even ≠ 0 := fun h ↦ hv_even0 (congrArg WithLp.ofLp h)
  have hz_odd0 : z_odd ≠ 0 := fun h ↦ hv_odd0 (congrArg WithLp.ofLp h)
  have hz_orth : ⟪z_even, z_odd⟫_ℝ = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    exact horth
  have hlin_even : (truncatedChainMat paperChain L).toEuclideanLin z_even = μ_even • z_even := by
    ext p; simpa [z_even, Matrix.toLpLin_apply] using congrFun hK_even p
  have hlin_odd : (truncatedChainMat paperChain L).toEuclideanLin z_odd = μ_odd • z_odd := by
    ext p; simpa [z_odd, Matrix.toLpLin_apply] using congrFun hK_odd p
  have hloc_even := boundary_mode_localization_paperChain hL hlin_even hμ_even
  have hloc_odd := boundary_mode_localization_paperChain hL hlin_odd hμ_odd
  exact ⟨z_even, z_odd, μ_even, μ_odd, hz_even0, hz_odd0, hz_orth, hμ_even, hμ_odd,
    hlin_even, hlin_odd,
    ⟨_, hloc_even.1, _, hloc_even.2.1, hloc_even.2.2.1, hloc_even.2.2.2.1,
      hloc_even.2.2.2.2.1⟩,
    hloc_even.2.2.2.2.2 hz_even0,
    ⟨_, hloc_odd.1, _, hloc_odd.2.1, hloc_odd.2.2.1, hloc_odd.2.2.2.1,
      hloc_odd.2.2.2.2.1⟩,
    hloc_odd.2.2.2.2.2 hz_odd0⟩

end SpatialLocalization

end Papers.arxiv_2303_04323

end
