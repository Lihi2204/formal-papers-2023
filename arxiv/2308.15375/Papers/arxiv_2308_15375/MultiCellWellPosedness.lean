/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph M. Coale, Dmitriy Y. Anistratov, "A
   Reduced-Order Model for Nonlinear Radiative Transfer Problems Based on Moment Equations and
   POD-Petrov-Galerkin Projection of the Normalized Boltzmann Transport Equation",
   arXiv:2308.15375, https://arxiv.org/abs/2308.15375, DOI:
   https://doi.org/10.1016/j.jcp.2024.113044. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_15375.ROMCoupling

/-!
# Multi-Cell Conforming and Rectangular SCB/NBTE Invertibility and PG Well-Posedness

This module formalizes in Lean with standard Lean axioms the multi-cell conforming and $N_x \times
N_y$
rectangular simple corner balance (SCB) / normalized Boltzmann transport equation (NBTE)
invertibility and Petrov–Galerkin well-posedness results of Coale and Anistratov
(`arXiv:2308.15375v1`, Sections 5–6):

1. **Coercive Quadratic Form & Unnormalized SCB Invertibility**: quadratic-form identity
   `dotProduct_scbTimeMatrix_add_scbTransportMatrix` over conforming inter-cell interfaces
   (`CornerCellMesh.HasConformingInterfaces`) decomposing into positive corner mass, upwind
   inter-cell jump dissipation, and boundary outflow dissipation, yielding unconditional
   invertibility `isUnit_scbTimeMatrix_add_scbTransportMatrix`.
2. **Similarity Factorization & Multi-Cell / Rectangular NBTE Invertibility**: diagonal conjugation
   `nbteTransportMatrix_eq_conj_scbTransportMatrix` and
   `scbTimeMatrix_add_nbteTransportMatrix_eq_conj` by cellwise zeroth moments $\varphi_{g,i}^n$,
   unconditional conforming NBTE invertibility `isUnit_scbTimeMatrix_add_nbteTransportMatrix`, and
   specialization `isUnit_scbTimeMatrix_add_nbteTransportMatrix_rect` to arbitrary
   $N_x \times N_y$ rectangular meshes.
3. **Petrov–Galerkin NBTE Well-Posedness**: symmetric positive definiteness of the reduced
   $k \times k$ Petrov–Galerkin operator and unique global $\mathbf{W}$-norm residual minimization
   on general conforming polygonal meshes (`existsUnique_projectedNBTE_conforming`), on arbitrary
   $N_x \times N_y$ rectangular meshes (`existsUnique_projectedNBTE_rect`), and end-to-end from
   snapshot matrices via canonical thin SVD (`existsUnique_projectedNBTE_rect_fromSnapshots`).

## Main declarations

- Coercive quadratic form & SCB/NBTE invertibility:
  `Papers.arxiv_2308_15375.dotProduct_scbTimeMatrix_add_scbTransportMatrix`,
  `Papers.arxiv_2308_15375.isUnit_scbTimeMatrix_add_scbTransportMatrix`,
  `Papers.arxiv_2308_15375.nbteTransportMatrix_eq_conj_scbTransportMatrix`,
  `Papers.arxiv_2308_15375.scbTimeMatrix_add_nbteTransportMatrix_eq_conj`,
  `Papers.arxiv_2308_15375.isUnit_scbTimeMatrix_add_nbteTransportMatrix`,
  `Papers.arxiv_2308_15375.isUnit_scbTimeMatrix_add_nbteTransportMatrix_rect`.
- Petrov–Galerkin NBTE well-posedness:
  `Papers.arxiv_2308_15375.existsUnique_projectedNBTE_conforming`,
  `Papers.arxiv_2308_15375.existsUnique_projectedNBTE_rect`,
  `Papers.arxiv_2308_15375.existsUnique_projectedNBTE_rect_fromSnapshots`.

## Source correspondence

- `jmc-dya-nbte-podpg-Arxiv.tex` (`arXiv:2308.15375v1`):
  - Section 5 (lines 670–843): discrete unnormalized SCB and normalized
    NBTE systems on multi-cell conforming and $N_x \times N_y$
    rectangular spatial meshes.
  - Section 6 (lines 987–1084): Petrov–Galerkin projection of the
    discrete NBTE and $\mathbf{W}$-norm residual minimization well-posedness
    over truncated POD bases.

## Source notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2308_15375

open scoped InnerProductSpace Matrix

section MultiCellInvertibility

variable {G M X C : ℕ}

private lemma scb_conform_minus_split (mesh : CornerCellMesh X C)
    (hconf : mesh.HasConformingInterfaces) (f : Fin X → Fin C → ℝ) :
    ∑ i : Fin X, ∑ α : Fin C, f i α =
      (∑ i : Fin X, ∑ α : Fin C, match mesh.neighborMinus i α with
        | some _ => 0 | none => f i α) +
      (∑ i : Fin X, ∑ α : Fin C, match mesh.neighborPlus i α with
        | some (i', α') => f i' α' | none => 0) := by
  have hpoint : ∀ i α, f i α =
      (match mesh.neighborMinus i α with | some _ => 0 | none => f i α) +
      (match mesh.neighborMinus i α with | some _ => f i α | none => 0) := by
    intro i α; cases mesh.neighborMinus i α <;> ring
  have hsum_split : (∑ i : Fin X, ∑ α : Fin C, f i α) =
      ∑ i : Fin X, ∑ α : Fin C,
        ((match mesh.neighborMinus i α with | some _ => 0 | none => f i α) +
         (match mesh.neighborMinus i α with | some _ => f i α | none => 0)) :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun α _ ↦ hpoint i α
  rw [hsum_split]
  simp_rw [Finset.sum_add_distrib]
  congr 1
  have hprod1 : (∑ i : Fin X, ∑ α : Fin C,
      match mesh.neighborMinus i α with | some _ => f i α | none => 0) =
      ∑ p : Fin X × Fin C, ∑ q : Fin X × Fin C,
        if mesh.neighborMinus p.1 p.2 = some q then f p.1 p.2 else 0 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun α _ ↦ ?_
    cases hnm : mesh.neighborMinus i α with
    | none => simp only [reduceCtorEq, ↓reduceIte, Finset.sum_const_zero]
    | some q₀ =>
        simp only [Option.some.injEq, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hprod2 : (∑ q : Fin X × Fin C, ∑ p : Fin X × Fin C,
      if mesh.neighborPlus q.1 q.2 = some p then f p.1 p.2 else 0) =
      ∑ i : Fin X, ∑ α : Fin C,
        match mesh.neighborPlus i α with | some (i', α') => f i' α' | none => 0 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun α _ ↦ ?_
    cases hnp : mesh.neighborPlus i α with
    | none => simp only [reduceCtorEq, ↓reduceIte, Finset.sum_const_zero]
    | some p₀ =>
        simp only [Option.some.injEq, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [hprod1, Finset.sum_comm, ← hprod2]
  refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
  by_cases h : mesh.neighborMinus p.1 p.2 = some q
  · have h' : mesh.neighborPlus q.1 q.2 = some p := (hconf.neighborPlus_symm q.1 q.2 p.1 p.2).mpr h
    simp only [h, ↓reduceIte, h']
  · have h' : ¬ mesh.neighborPlus q.1 q.2 = some p := fun hp ↦
      h ((hconf.neighborPlus_symm q.1 q.2 p.1 p.2).mp hp)
    simp only [h, ↓reduceIte, h']

private lemma scb_half_edges_quadForm (mesh : CornerCellMesh X C) (hw : mesh.IsWellFormed)
    (Ω₂ : Fin M → EuclideanSpace ℝ (Fin 2)) (u : (Fin G × Fin M × Fin X × Fin C) → ℝ)
    (g : Fin G) (m : Fin M) (i : Fin X) :
    ∑ α : Fin C, u (g, m, i, α) *
        (⟪Ω₂ m, mesh.edgeVecHalfPlus i α⟫_ℝ * scbInternalHalfPlus mesh u g m i α +
          ⟪Ω₂ m, mesh.edgeVecHalfMinus i α⟫_ℝ * scbInternalHalfMinus mesh u g m i α) =
      ∑ α : Fin C, -(1 / 2 : ℝ) *
        (⟪Ω₂ m, mesh.edgeVecPlus i α⟫_ℝ + ⟪Ω₂ m, mesh.edgeVecMinus i α⟫_ℝ) *
        u (g, m, i, α) ^ 2 := by
  have hcross :
      ∑ α : Fin C,
          (⟪Ω₂ m, mesh.edgeVecHalfPlus i α⟫_ℝ * u (g, m, i, α) * u (g, m, i, mesh.nextCorner α) +
            ⟪Ω₂ m, mesh.edgeVecHalfMinus i α⟫_ℝ * u (g, m, i, α) *
              u (g, m, i, mesh.prevCorner α)) = 0 := by
    rw [Finset.sum_add_distrib]
    have hshift :
        ∑ α : Fin C, ⟪Ω₂ m, mesh.edgeVecHalfMinus i α⟫_ℝ * u (g, m, i, α) *
            u (g, m, i, mesh.prevCorner α) =
          ∑ α : Fin C, ⟪Ω₂ m, mesh.edgeVecHalfMinus i (mesh.nextCorner α)⟫_ℝ *
            u (g, m, i, mesh.nextCorner α) *
            u (g, m, i, mesh.prevCorner (mesh.nextCorner α)) :=
      (Equiv.sum_comp mesh.nextCorner
        (fun β ↦ ⟪Ω₂ m, mesh.edgeVecHalfMinus i β⟫_ℝ * u (g, m, i, β) *
          u (g, m, i, mesh.prevCorner β))).symm
    rw [hshift]
    simp only [hw.edgeVecHalfMinus_nextCorner, inner_neg_right, hw.prevCorner_eq_symm,
      Equiv.symm_apply_apply, neg_mul, Finset.sum_neg_distrib]
    have hcomm :
        ∑ α : Fin C, ⟪Ω₂ m, mesh.edgeVecHalfPlus i α⟫_ℝ * u (g, m, i, α) *
            u (g, m, i, mesh.nextCorner α) =
          ∑ α : Fin C, ⟪Ω₂ m, mesh.edgeVecHalfPlus i α⟫_ℝ * u (g, m, i, mesh.nextCorner α) *
            u (g, m, i, α) := by refine Finset.sum_congr rfl fun α _ ↦ ?_; ring
    rw [hcomm]; ring
  have hexp : ∀ α : Fin C,
      u (g, m, i, α) *
          (⟪Ω₂ m, mesh.edgeVecHalfPlus i α⟫_ℝ * scbInternalHalfPlus mesh u g m i α +
            ⟪Ω₂ m, mesh.edgeVecHalfMinus i α⟫_ℝ * scbInternalHalfMinus mesh u g m i α) =
        (1 / 2 : ℝ) *
            (⟪Ω₂ m, mesh.edgeVecHalfPlus i α⟫_ℝ + ⟪Ω₂ m, mesh.edgeVecHalfMinus i α⟫_ℝ) *
            u (g, m, i, α) ^ 2 +
          (1 / 2 : ℝ) *
            (⟪Ω₂ m, mesh.edgeVecHalfPlus i α⟫_ℝ * u (g, m, i, α) *
                u (g, m, i, mesh.nextCorner α) +
              ⟪Ω₂ m, mesh.edgeVecHalfMinus i α⟫_ℝ * u (g, m, i, α) *
                u (g, m, i, mesh.prevCorner α)) := by
    intro α; simp only [scbInternalHalfPlus_def, scbInternalHalfMinus_def]; ring
  have hedge : ∀ α : Fin C,
      ⟪Ω₂ m, mesh.edgeVecHalfPlus i α⟫_ℝ + ⟪Ω₂ m, mesh.edgeVecHalfMinus i α⟫_ℝ =
        -(⟪Ω₂ m, mesh.edgeVecPlus i α⟫_ℝ + ⟪Ω₂ m, mesh.edgeVecMinus i α⟫_ℝ) := by
    intro α
    have hin : ⟪Ω₂ m, mesh.edgeVecPlus i α + mesh.edgeVecMinus i α +
        mesh.edgeVecHalfPlus i α + mesh.edgeVecHalfMinus i α⟫_ℝ = 0 := by
      rw [hw.edgeVec_sum_zero i α, inner_zero_right]
    simp only [inner_add_right] at hin; linarith
  simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, hcross, mul_zero, add_zero, hedge]
  refine Finset.sum_congr rfl fun α _ ↦ ?_; ring

private lemma scb_boundary_plus_abs (mesh : CornerCellMesh X C) (hw : mesh.IsWellFormed)
    (v : EuclideanSpace ℝ (Fin 2)) (i : Fin X) (α : Fin C) :
    (if 0 ≤ ⟪v, mesh.normalPlus i α⟫_ℝ then ⟪v, mesh.edgeVecPlus i α⟫_ℝ else 0) -
        (1 / 2 : ℝ) * ⟪v, mesh.edgeVecPlus i α⟫_ℝ =
      (1 / 2 : ℝ) * |⟪v, mesh.edgeVecPlus i α⟫_ℝ| := by
  have hin_eq : ⟪v, mesh.edgeVecPlus i α⟫_ℝ = mesh.lenPlus i α * ⟪v, mesh.normalPlus i α⟫_ℝ := by
    rw [CornerCellMesh.edgeVecPlus_def, inner_smul_right]
  have hlen := hw.lenPlus_pos i α
  by_cases hsign : 0 ≤ ⟪v, mesh.normalPlus i α⟫_ℝ
  · have hp : 0 ≤ ⟪v, mesh.edgeVecPlus i α⟫_ℝ := by rw [hin_eq]; exact mul_nonneg hlen.le hsign
    simp only [hsign, ↓reduceIte, abs_of_nonneg hp]; ring
  · have hn : ⟪v, mesh.edgeVecPlus i α⟫_ℝ < 0 := by
      rw [hin_eq]; exact mul_neg_of_pos_of_neg hlen (lt_of_not_ge hsign)
    simp only [hsign, ↓reduceIte, abs_of_neg hn]; ring

private lemma scb_boundary_minus_abs (mesh : CornerCellMesh X C) (hw : mesh.IsWellFormed)
    (v : EuclideanSpace ℝ (Fin 2)) (i : Fin X) (α : Fin C) :
    (if 0 ≤ ⟪v, mesh.normalMinus i α⟫_ℝ then ⟪v, mesh.edgeVecMinus i α⟫_ℝ else 0) -
        (1 / 2 : ℝ) * ⟪v, mesh.edgeVecMinus i α⟫_ℝ =
      (1 / 2 : ℝ) * |⟪v, mesh.edgeVecMinus i α⟫_ℝ| := by
  have hin_eq : ⟪v, mesh.edgeVecMinus i α⟫_ℝ = mesh.lenMinus i α * ⟪v, mesh.normalMinus i α⟫_ℝ := by
    rw [CornerCellMesh.edgeVecMinus_def, inner_smul_right]
  have hlen := hw.lenMinus_pos i α
  by_cases hsign : 0 ≤ ⟪v, mesh.normalMinus i α⟫_ℝ
  · have hp : 0 ≤ ⟪v, mesh.edgeVecMinus i α⟫_ℝ := by rw [hin_eq]; exact mul_nonneg hlen.le hsign
    simp only [hsign, ↓reduceIte, abs_of_nonneg hp]; ring
  · have hn : ⟪v, mesh.edgeVecMinus i α⟫_ℝ < 0 := by
      rw [hin_eq]; exact mul_neg_of_pos_of_neg hlen (lt_of_not_ge hsign)
    simp only [hsign, ↓reduceIte, abs_of_neg hn]; ring

private lemma scb_interface_upwind_jump (mesh : CornerCellMesh X C) (hw : mesh.IsWellFormed)
    (hconf : mesh.HasConformingInterfaces) (v : EuclideanSpace ℝ (Fin 2))
    {i i' : Fin X} {α α' : Fin C} (hnp : mesh.neighborPlus i α = some (i', α')) (a b : ℝ) :
    (a * (if 0 ≤ ⟪v, mesh.normalPlus i α⟫_ℝ then ⟪v, mesh.edgeVecPlus i α⟫_ℝ * a
          else ⟪v, mesh.edgeVecPlus i α⟫_ℝ * b) -
        (1 / 2 : ℝ) * ⟪v, mesh.edgeVecPlus i α⟫_ℝ * a ^ 2) +
      (b * (if 0 ≤ ⟪v, mesh.normalMinus i' α'⟫_ℝ then ⟪v, mesh.edgeVecMinus i' α'⟫_ℝ * b
            else ⟪v, mesh.edgeVecMinus i' α'⟫_ℝ * a) -
        (1 / 2 : ℝ) * ⟪v, mesh.edgeVecMinus i' α'⟫_ℝ * b ^ 2) =
      (1 / 2 : ℝ) * |⟪v, mesh.edgeVecPlus i α⟫_ℝ| * (a - b) ^ 2 := by
  have hedge : ⟪v, mesh.edgeVecMinus i' α'⟫_ℝ = -⟪v, mesh.edgeVecPlus i α⟫_ℝ :=
    hconf.inner_edgeVecMinus_eq_neg v hnp
  have hp_eq : ⟪v, mesh.edgeVecPlus i α⟫_ℝ = mesh.lenPlus i α * ⟪v, mesh.normalPlus i α⟫_ℝ := by
    rw [CornerCellMesh.edgeVecPlus_def, inner_smul_right]
  have hm_eq : ⟪v, mesh.edgeVecMinus i' α'⟫_ℝ =
      mesh.lenMinus i' α' * ⟪v, mesh.normalMinus i' α'⟫_ℝ := by
    rw [CornerCellMesh.edgeVecMinus_def, inner_smul_right]
  set f := ⟪v, mesh.edgeVecPlus i α⟫_ℝ
  have hp_iff : 0 ≤ ⟪v, mesh.normalPlus i α⟫_ℝ ↔ 0 ≤ f := by
    rw [← mul_nonneg_iff_of_pos_left (hw.lenPlus_pos i α), ← hp_eq]
  have hm_iff : 0 ≤ ⟪v, mesh.normalMinus i' α'⟫_ℝ ↔ 0 ≤ -f := by
    rw [← mul_nonneg_iff_of_pos_left (hw.lenMinus_pos i' α'), ← hm_eq, hedge]
  rcases lt_trichotomy f 0 with hf | hf | hf
  · have hnp_sign : ¬ 0 ≤ ⟪v, mesh.normalPlus i α⟫_ℝ := fun h ↦ not_le.mpr hf (hp_iff.mp h)
    have hnm_sign : 0 ≤ ⟪v, mesh.normalMinus i' α'⟫_ℝ := hm_iff.mpr (by linarith)
    simp only [hnp_sign, hnm_sign, ↓reduceIte, hedge, abs_of_neg hf]; ring
  · have hnp_sign : 0 ≤ ⟪v, mesh.normalPlus i α⟫_ℝ := hp_iff.mpr (by linarith)
    have hnm_sign : 0 ≤ ⟪v, mesh.normalMinus i' α'⟫_ℝ := hm_iff.mpr (by linarith)
    simp only [hnp_sign, hnm_sign, ↓reduceIte, hedge, hf, abs_zero]; ring
  · have hnp_sign : 0 ≤ ⟪v, mesh.normalPlus i α⟫_ℝ := hp_iff.mpr hf.le
    have hnm_sign : ¬ 0 ≤ ⟪v, mesh.normalMinus i' α'⟫_ℝ := fun h ↦
      not_le.mpr (show -f < 0 by linarith) (hm_iff.mp h)
    simp only [hnp_sign, hnm_sign, ↓reduceIte, hedge, abs_of_pos hf]; ring

/-- **Multi-Cell Conforming Coercive Quadratic Form Identity**: on any well-formed polygonal mesh
with conforming inter-cell interfaces (`mesh.HasConformingInterfaces`), the quadratic form of
`scbTimeMatrix mesh c dt + scbTransportMatrix mesh Ω₂ κ` decomposes into positive corner mass,
inter-cell upwind jump dissipation, and boundary outflow dissipation. -/
theorem dotProduct_scbTimeMatrix_add_scbTransportMatrix
    (mesh : CornerCellMesh X C) (hw : mesh.IsWellFormed) (hconf : mesh.HasConformingInterfaces)
    (c dt : ℝ) (Ω₂ : Fin M → EuclideanSpace ℝ (Fin 2)) (κ : Fin G → Fin X → ℝ)
    (u : (Fin G × Fin M × Fin X × Fin C) → ℝ) :
    dotProduct u ((scbTimeMatrix mesh c dt + scbTransportMatrix mesh Ω₂ κ) *ᵥ u) =
      (∑ g : Fin G, ∑ m : Fin M, ∑ i : Fin X, ∑ α : Fin C,
        (mesh.area i α / (c * dt) + κ g i * mesh.area i α) * u (g, m, i, α) ^ 2) +
      (∑ g : Fin G, ∑ m : Fin M, ∑ i : Fin X, ∑ α : Fin C,
        ((match mesh.neighborPlus i α with
          | some (i', α') =>
              (1 / 2 : ℝ) * |⟪Ω₂ m, mesh.edgeVecPlus i α⟫_ℝ| *
                (u (g, m, i, α) - u (g, m, i', α')) ^ 2
          | none =>
              (1 / 2 : ℝ) * |⟪Ω₂ m, mesh.edgeVecPlus i α⟫_ℝ| * u (g, m, i, α) ^ 2) +
         (match mesh.neighborMinus i α with
          | some _ => 0
          | none =>
              (1 / 2 : ℝ) * |⟪Ω₂ m, mesh.edgeVecMinus i α⟫_ℝ| * u (g, m, i, α) ^ 2))) := by
  rw [Matrix.add_mulVec, dotProduct_add]
  simp only [dotProduct, Fintype.sum_prod_type]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hsum_i :
      (∑ i : Fin X, ∑ α : Fin C, u (g, m, i, α) * (scbTimeMatrix mesh c dt *ᵥ u) (g, m, i, α)) +
        (∑ i : Fin X, ∑ α : Fin C,
          u (g, m, i, α) * (scbTransportMatrix mesh Ω₂ κ *ᵥ u) (g, m, i, α)) =
      ∑ i : Fin X,
        ((∑ α : Fin C, u (g, m, i, α) * (scbTimeMatrix mesh c dt *ᵥ u) (g, m, i, α)) +
         (∑ α : Fin C, u (g, m, i, α) * (scbTransportMatrix mesh Ω₂ κ *ᵥ u) (g, m, i, α))) :=
    Finset.sum_add_distrib.symm
  rw [hsum_i]
  let termPlus : Fin X → Fin C → ℝ := fun i α ↦
    u (g, m, i, α) *
        (if 0 ≤ ⟪Ω₂ m, mesh.normalPlus i α⟫_ℝ then ⟪Ω₂ m, mesh.edgeVecPlus i α⟫_ℝ * u (g, m, i, α)
         else match mesh.neighborPlus i α with
           | some (i', α') => ⟪Ω₂ m, mesh.edgeVecPlus i α⟫_ℝ * u (g, m, i', α') | none => 0) -
      (1 / 2 : ℝ) * ⟪Ω₂ m, mesh.edgeVecPlus i α⟫_ℝ * u (g, m, i, α) ^ 2
  let termMinus : Fin X → Fin C → ℝ := fun i α ↦
    u (g, m, i, α) *
        (if 0 ≤ ⟪Ω₂ m, mesh.normalMinus i α⟫_ℝ then
            ⟪Ω₂ m, mesh.edgeVecMinus i α⟫_ℝ * u (g, m, i, α)
         else match mesh.neighborMinus i α with
           | some (i'', α'') => ⟪Ω₂ m, mesh.edgeVecMinus i α⟫_ℝ * u (g, m, i'', α'')
           | none => 0) -
      (1 / 2 : ℝ) * ⟪Ω₂ m, mesh.edgeVecMinus i α⟫_ℝ * u (g, m, i, α) ^ 2
  have hcell : ∀ i : Fin X,
      (∑ α : Fin C, u (g, m, i, α) * (scbTimeMatrix mesh c dt *ᵥ u) (g, m, i, α)) +
        (∑ α : Fin C, u (g, m, i, α) * (scbTransportMatrix mesh Ω₂ κ *ᵥ u) (g, m, i, α)) =
      (∑ α : Fin C, (mesh.area i α / (c * dt) + κ g i * mesh.area i α) * u (g, m, i, α) ^ 2) +
        (∑ α : Fin C, (termPlus i α + termMinus i α)) := by
    intro i
    rw [← Finset.sum_add_distrib]
    have hsplit : ∀ α : Fin C,
        u (g, m, i, α) * (scbTimeMatrix mesh c dt *ᵥ u) (g, m, i, α) +
          u (g, m, i, α) * (scbTransportMatrix mesh Ω₂ κ *ᵥ u) (g, m, i, α) =
        ((mesh.area i α / (c * dt) + κ g i * mesh.area i α) * u (g, m, i, α) ^ 2 +
          termPlus i α + termMinus i α +
          (1 / 2 : ℝ) * (⟪Ω₂ m, mesh.edgeVecPlus i α⟫_ℝ + ⟪Ω₂ m, mesh.edgeVecMinus i α⟫_ℝ) *
            u (g, m, i, α) ^ 2) +
        u (g, m, i, α) *
          (⟪Ω₂ m, mesh.edgeVecHalfPlus i α⟫_ℝ * scbInternalHalfPlus mesh u g m i α +
            ⟪Ω₂ m, mesh.edgeVecHalfMinus i α⟫_ℝ * scbInternalHalfMinus mesh u g m i α) := by
      intro α; simp only [scbTimeMatrix_mulVec, scbTransportMatrix_mulVec, termPlus, termMinus]
      split_ifs <;> cases mesh.neighborPlus i α <;> cases mesh.neighborMinus i α <;> ring
    simp_rw [hsplit, Finset.sum_add_distrib, scb_half_edges_quadForm mesh hw Ω₂ u g m i,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ ↦ ?_; ring
  simp_rw [hcell, Finset.sum_add_distrib]
  congr 1
  rw [scb_conform_minus_split mesh hconf termMinus, ← add_assoc, add_right_comm,
    ← Finset.sum_add_distrib]
  have hplus_pair : ∀ i : Fin X,
      (∑ α : Fin C, termPlus i α) +
        (∑ α : Fin C, match mesh.neighborPlus i α with
          | some (i', α') => termMinus i' α' | none => 0) =
      ∑ α : Fin C, match mesh.neighborPlus i α with
        | some (i', α') =>
            (1 / 2 : ℝ) * |⟪Ω₂ m, mesh.edgeVecPlus i α⟫_ℝ| *
              (u (g, m, i, α) - u (g, m, i', α')) ^ 2
        | none =>
            (1 / 2 : ℝ) * |⟪Ω₂ m, mesh.edgeVecPlus i α⟫_ℝ| * u (g, m, i, α) ^ 2 := by
    intro i; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    cases hnp : mesh.neighborPlus i α with
    | none =>
        dsimp only [termPlus]
        rw [hnp, add_zero, ← scb_boundary_plus_abs mesh hw (Ω₂ m) i α]
        split_ifs <;> ring
    | some p' =>
        rcases p' with ⟨i', α'⟩
        have hnm : mesh.neighborMinus i' α' = some (i, α) :=
          (hconf.neighborPlus_symm i α i' α').mp hnp
        dsimp only [termPlus, termMinus]
        rw [hnp, hnm]
        exact scb_interface_upwind_jump mesh hw hconf (Ω₂ m) hnp (u (g, m, i, α)) (u (g, m, i', α'))
  have hminus_bnd : ∀ i : Fin X,
      (∑ α : Fin C, match mesh.neighborMinus i α with | some _ => 0 | none => termMinus i α) =
      ∑ α : Fin C, match mesh.neighborMinus i α with
        | some _ => 0
        | none => (1 / 2 : ℝ) * |⟪Ω₂ m, mesh.edgeVecMinus i α⟫_ℝ| * u (g, m, i, α) ^ 2 := by
    intro i; refine Finset.sum_congr rfl fun α _ ↦ ?_
    cases hnm : mesh.neighborMinus i α with
    | some _ => rfl
    | none =>
        dsimp only [termMinus]
        rw [hnm, ← scb_boundary_minus_abs mesh hw (Ω₂ m) i α]
        split_ifs <;> ring
  simp_rw [hplus_pair, hminus_bnd]; rfl

/-- **Unconditional Multi-Cell Conforming Unnormalized SCB Invertibility**: for any well-formed
conforming polygonal mesh (`hw_mesh : mesh.IsWellFormed`, `hconf : mesh.HasConformingInterfaces`)
with `0 < c`, `0 < dt`, and `0 ≤ κ g i`, `scbTimeMatrix mesh c dt + scbTransportMatrix mesh Ω₂ κ`
is unconditionally invertible. -/
theorem isUnit_scbTimeMatrix_add_scbTransportMatrix
    (mesh : CornerCellMesh X C) (hw_mesh : mesh.IsWellFormed)
    (hconf : mesh.HasConformingInterfaces) {c dt : ℝ} (hc : 0 < c) (hdt : 0 < dt)
    (Ω₂ : Fin M → EuclideanSpace ℝ (Fin 2)) (κ : Fin G → Fin X → ℝ) (hκ : ∀ g i, 0 ≤ κ g i) :
    IsUnit (scbTimeMatrix (G := G) (M := M) mesh c dt + scbTransportMatrix mesh Ω₂ κ) := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro u v huv; let d := u - v
  have hd : (scbTimeMatrix (G := G) (M := M) mesh c dt +
      scbTransportMatrix mesh Ω₂ κ) *ᵥ d = 0 := by
    change (scbTimeMatrix mesh c dt + scbTransportMatrix mesh Ω₂ κ) *ᵥ (u - v) = 0
    rw [Matrix.mulVec_sub, huv, sub_self]
  suffices hzero_d : d = 0 from sub_eq_zero.mp hzero_d
  have hquad := dotProduct_scbTimeMatrix_add_scbTransportMatrix mesh hw_mesh hconf c dt Ω₂ κ d
  rw [hd, dotProduct_zero] at hquad
  let wcoef : Fin G → Fin M → Fin X → Fin C → ℝ := fun g m i α ↦
    mesh.area i α / (c * dt) + κ g i * mesh.area i α
  have hw_pos : ∀ g m i α, 0 < wcoef g m i α := by
    intro g m i α
    have harea := hw_mesh.area_pos i α; have hcdt := mul_pos hc hdt
    have hk := mul_nonneg (hκ g i) harea.le; dsimp only [wcoef]; positivity
  have hmass_nn : 0 ≤ ∑ g : Fin G, ∑ m : Fin M, ∑ i : Fin X, ∑ α : Fin C,
      wcoef g m i α * d (g, m, i, α) ^ 2 :=
    Finset.sum_nonneg fun g _ ↦ Finset.sum_nonneg fun m _ ↦ Finset.sum_nonneg fun i _ ↦
      Finset.sum_nonneg fun α _ ↦ mul_nonneg (hw_pos g m i α).le (sq_nonneg _)
  have hdiss_nn : 0 ≤ ∑ g : Fin G, ∑ m : Fin M, ∑ i : Fin X, ∑ α : Fin C,
      ((match mesh.neighborPlus i α with
        | some (i', α') =>
            (1 / 2 : ℝ) * |⟪Ω₂ m, mesh.edgeVecPlus i α⟫_ℝ| *
              (d (g, m, i, α) - d (g, m, i', α')) ^ 2
        | none =>
            (1 / 2 : ℝ) * |⟪Ω₂ m, mesh.edgeVecPlus i α⟫_ℝ| * d (g, m, i, α) ^ 2) +
       (match mesh.neighborMinus i α with
        | some _ => 0
        | none =>
            (1 / 2 : ℝ) * |⟪Ω₂ m, mesh.edgeVecMinus i α⟫_ℝ| * d (g, m, i, α) ^ 2)) := by
    refine Finset.sum_nonneg fun g _ ↦ Finset.sum_nonneg fun m _ ↦
      Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun α _ ↦ add_nonneg ?_ ?_
    · cases mesh.neighborPlus i α <;> positivity
    · cases mesh.neighborMinus i α <;> positivity
  have hmass_le : ∑ g : Fin G, ∑ m : Fin M, ∑ i : Fin X, ∑ α : Fin C,
      wcoef g m i α * d (g, m, i, α) ^ 2 ≤ 0 := by
    calc ∑ g : Fin G, ∑ m : Fin M, ∑ i : Fin X, ∑ α : Fin C,
        wcoef g m i α * d (g, m, i, α) ^ 2
      _ ≤ (∑ g : Fin G, ∑ m : Fin M, ∑ i : Fin X, ∑ α : Fin C,
          wcoef g m i α * d (g, m, i, α) ^ 2) + _ := le_add_of_nonneg_right hdiss_nn
      _ = 0 := hquad.symm
  have hmass_zero : ∑ g : Fin G, ∑ m : Fin M, ∑ i : Fin X, ∑ α : Fin C,
      wcoef g m i α * d (g, m, i, α) ^ 2 = 0 := le_antisymm hmass_le hmass_nn
  ext ⟨g, m, i, α⟩
  have hg := (Finset.sum_eq_zero_iff_of_nonneg (fun g' _ ↦ Finset.sum_nonneg fun m' _ ↦
    Finset.sum_nonneg fun i' _ ↦ Finset.sum_nonneg fun α' _ ↦
      mul_nonneg (hw_pos g' m' i' α').le (sq_nonneg _))).mp hmass_zero g (Finset.mem_univ g)
  have hm := (Finset.sum_eq_zero_iff_of_nonneg (fun m' _ ↦ Finset.sum_nonneg fun i' _ ↦
    Finset.sum_nonneg fun α' _ ↦
      mul_nonneg (hw_pos g m' i' α').le (sq_nonneg _))).mp hg m (Finset.mem_univ m)
  have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun i' _ ↦ Finset.sum_nonneg fun α' _ ↦
    mul_nonneg (hw_pos g m i' α').le (sq_nonneg _))).mp hm i (Finset.mem_univ i)
  have hα := (Finset.sum_eq_zero_iff_of_nonneg (fun α' _ ↦
    mul_nonneg (hw_pos g m i α').le (sq_nonneg _))).mp hi α (Finset.mem_univ α)
  rcases mul_eq_zero.mp hα with hcoef | hdsq
  · exact False.elim ((hw_pos g m i α).ne' hcoef)
  · exact sq_eq_zero_iff.mp hdsq

/-- **Similarity Factorization of NBTE Transport**: when `∀ g i, φ_cell g i ≠ 0`,
`nbteTransportMatrix` is diagonally conjugate to `scbTransportMatrix`. -/
theorem nbteTransportMatrix_eq_conj_scbTransportMatrix (mesh : CornerCellMesh X C)
    (Ω₂ : Fin M → EuclideanSpace ℝ (Fin 2)) (κ φ_cell : Fin G → Fin X → ℝ)
    (hφ : ∀ g i, φ_cell g i ≠ 0) :
    nbteTransportMatrix mesh Ω₂ κ φ_cell =
      Matrix.diagonal (fun p : Fin G × Fin M × Fin X × Fin C ↦ (φ_cell p.1 p.2.2.1)⁻¹) *
        scbTransportMatrix mesh Ω₂ κ *
        Matrix.diagonal (fun p : Fin G × Fin M × Fin X × Fin C ↦ φ_cell p.1 p.2.2.1) := by
  apply Matrix.mulVec_injective
  ext v ⟨g, m, i, α⟩
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  simp only [Matrix.mulVec_diagonal, nbteTransportMatrix_mulVec, scbTransportMatrix_mulVec,
    scbInternalHalfPlus_def, scbInternalHalfMinus_def]
  have hc : φ_cell g i ≠ 0 := hφ g i
  by_cases hp : 0 ≤ ⟪Ω₂ m, mesh.normalPlus i α⟫_ℝ <;>
    by_cases hm : 0 ≤ ⟪Ω₂ m, mesh.normalMinus i α⟫_ℝ
  · simp only [hp, hm, ↓reduceIte]; field_simp [hc]
  · simp only [hp, hm, ↓reduceIte]
    cases mesh.neighborMinus i α <;> field_simp [hc]; ring
  · simp only [hp, hm, ↓reduceIte]
    cases mesh.neighborPlus i α <;> field_simp [hc]; ring
  · simp only [hp, hm, ↓reduceIte]
    cases mesh.neighborPlus i α <;> cases mesh.neighborMinus i α <;> field_simp [hc]
    all_goals ring

/-- Diagonal similarity factorization of `scbTimeMatrix mesh c dt + nbteTransportMatrix mesh Ω₂ κ
φ_cell` when `∀ g i, φ_cell g i ≠ 0`. -/
theorem scbTimeMatrix_add_nbteTransportMatrix_eq_conj (mesh : CornerCellMesh X C) (c dt : ℝ)
    (Ω₂ : Fin M → EuclideanSpace ℝ (Fin 2)) (κ φ_cell : Fin G → Fin X → ℝ)
    (hφ : ∀ g i, φ_cell g i ≠ 0) :
    scbTimeMatrix (G := G) (M := M) mesh c dt + nbteTransportMatrix mesh Ω₂ κ φ_cell =
      Matrix.diagonal (fun p : Fin G × Fin M × Fin X × Fin C ↦ (φ_cell p.1 p.2.2.1)⁻¹) *
        (scbTimeMatrix (G := G) (M := M) mesh c dt + scbTransportMatrix mesh Ω₂ κ) *
        Matrix.diagonal (fun p : Fin G × Fin M × Fin X × Fin C ↦ φ_cell p.1 p.2.2.1) := by
  rw [nbteTransportMatrix_eq_conj_scbTransportMatrix mesh Ω₂ κ φ_cell hφ,
    Matrix.mul_add, Matrix.add_mul]
  congr 1
  apply Matrix.mulVec_injective
  ext v ⟨g, m, i, α⟩
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  simp only [Matrix.mulVec_diagonal, scbTimeMatrix_mulVec]
  have hc : φ_cell g i ≠ 0 := hφ g i
  field_simp [hc]

/-- **Unconditional Multi-Cell Conforming NBTE Invertibility**: on any well-formed conforming
polygonal mesh (`hw_mesh : mesh.IsWellFormed`, `hconf : mesh.HasConformingInterfaces`) with
`0 < c`, `0 < dt`, `0 ≤ κ g i`, and `φ_cell g i ≠ 0`,
`scbTimeMatrix mesh c dt + nbteTransportMatrix mesh Ω₂ κ φ_cell` is unconditionally invertible. -/
theorem isUnit_scbTimeMatrix_add_nbteTransportMatrix
    (mesh : CornerCellMesh X C) (hw_mesh : mesh.IsWellFormed)
    (hconf : mesh.HasConformingInterfaces) {c dt : ℝ} (hc : 0 < c) (hdt : 0 < dt)
    (Ω₂ : Fin M → EuclideanSpace ℝ (Fin 2)) (κ : Fin G → Fin X → ℝ) (hκ : ∀ g i, 0 ≤ κ g i)
    (φ_cell : Fin G → Fin X → ℝ) (hφ : ∀ g i, φ_cell g i ≠ 0) :
    IsUnit (scbTimeMatrix (G := G) (M := M) mesh c dt + nbteTransportMatrix mesh Ω₂ κ φ_cell) := by
  rw [scbTimeMatrix_add_nbteTransportMatrix_eq_conj mesh c dt Ω₂ κ φ_cell hφ]
  refine IsUnit.mul (IsUnit.mul ?_ ?_) ?_
  · exact Matrix.isUnit_diagonal.mpr
      (Pi.isUnit_iff.mpr fun p ↦ isUnit_iff_ne_zero.mpr (inv_ne_zero (hφ p.1 p.2.2.1)))
  · exact isUnit_scbTimeMatrix_add_scbTransportMatrix mesh hw_mesh hconf hc hdt Ω₂ κ hκ
  · exact Matrix.isUnit_diagonal.mpr
      (Pi.isUnit_iff.mpr fun p ↦ isUnit_iff_ne_zero.mpr (hφ p.1 p.2.2.1))

/-- **Unconditional $N_x \times N_y$ Rectangular NBTE Invertibility**: for any rectangular SCB
mesh `rectCornerCellMesh Nx Ny dx dy` with `0 < dx`, `0 < dy`, `0 < c`, `0 < dt`, `0 ≤ κ g i`, and
`φ_cell g i ≠ 0`, `scbTimeMatrix + nbteTransportMatrix` is unconditionally invertible. -/
theorem isUnit_scbTimeMatrix_add_nbteTransportMatrix_rect (Nx Ny : ℕ) {dx dy c dt : ℝ}
    (hdx : 0 < dx) (hdy : 0 < dy) (hc : 0 < c) (hdt : 0 < dt)
    (Ω₂ : Fin M → EuclideanSpace ℝ (Fin 2)) (κ : Fin G → Fin (Nx * Ny) → ℝ)
    (hκ : ∀ g i, 0 ≤ κ g i) (φ_cell : Fin G → Fin (Nx * Ny) → ℝ) (hφ : ∀ g i, φ_cell g i ≠ 0) :
    IsUnit (scbTimeMatrix (G := G) (M := M) (rectCornerCellMesh Nx Ny dx dy) c dt +
      nbteTransportMatrix (rectCornerCellMesh Nx Ny dx dy) Ω₂ κ φ_cell) :=
  isUnit_scbTimeMatrix_add_nbteTransportMatrix (rectCornerCellMesh Nx Ny dx dy)
    (isWellFormed_rectCornerCellMesh Nx Ny hdx hdy)
    (hasConformingInterfaces_rectCornerCellMesh Nx Ny dx dy) hc hdt Ω₂ κ hκ φ_cell hφ

/-- **Multi-Cell Conforming Petrov–Galerkin NBTE Well-Posedness**: on any well-formed conforming
polygonal SCB mesh, the reduced $k \times k$ Petrov–Galerkin operator is SPD and admits a unique
global $\mathbf{W}$-norm residual minimizer `Λ`. -/
theorem existsUnique_projectedNBTE_conforming {G M X C N r k : ℕ}
    (mesh : CornerCellMesh X C) (hw_mesh : mesh.IsWellFormed)
    (hconf : mesh.HasConformingInterfaces)
    {w : Fin M → ℝ} (hw : ∀ m, 0 < w m) {c dt : ℝ} (hc : 0 < c) (hdt : 0 < dt)
    (Ω₂ : Fin M → EuclideanSpace ℝ (Fin 2)) (κ : Fin G → Fin X → ℝ) (hκ : ∀ g i, 0 ≤ κ g i)
    (B_bar φ_cell_prev φ_cell_curr : Fin G → Fin X → ℝ) (hφ : ∀ g i, φ_cell_curr g i ≠ 0)
    (I_inPlus I_inMinus : Fin G → Fin M → Fin X → Fin C → ℝ)
    (Ibar_prev : (Fin G × Fin M × Fin X × Fin C) → ℝ)
    {Ahat : Matrix (Fin (G * M * X * C)) (Fin N) ℝ}
    {D : Matrix.CompactSVD (G * M * X * C) N r} (hD : D.IsCompactSVD Ahat) (hk : k ≤ r) :
    (let W := scbWeightMatrix G w mesh.area;
      let T_h := scbTimeMatrix (G := G) (M := M) mesh c dt
      let Tbar_h := nbteTimePrevMatrix (G := G) (M := M) mesh c dt φ_cell_prev φ_cell_curr
      let Lbar_h := nbteTransportMatrix mesh Ω₂ κ φ_cell_curr
      let Qbar_h := nbteSourceVec mesh Ω₂ κ B_bar φ_cell_curr I_inPlus I_inMinus
      let U_k := scbPodBasisMatrix G w mesh.area (D.U.submatrix id (Fin.castLE hk))
      let Ψ := pgTestMatrix T_h Lbar_h U_k
      W.PosDef ∧ Matrix.IsQOrthonormal W U_k ∧ (pgReducedMatrix W Ψ T_h Lbar_h U_k).PosDef ∧
        IsUnit (pgReducedMatrix W Ψ T_h Lbar_h U_k) ∧
        ∃! Λ : Fin k → ℝ, SatisfiesProjectedNBTE W Ψ T_h Tbar_h Lbar_h Qbar_h Ibar_prev U_k Λ ∧
          ∀ ζ : Fin k → ℝ,
            Matrix.qNormSq W (nbteResidual T_h Tbar_h Lbar_h Qbar_h Ibar_prev (U_k *ᵥ Λ)) ≤
              Matrix.qNormSq W (nbteResidual T_h Tbar_h Lbar_h Qbar_h Ibar_prev (U_k *ᵥ ζ))) := by
  intro W T_h Tbar_h Lbar_h Qbar_h U_k Ψ
  have hW : W.PosDef := posDef_scbWeightMatrix G hw hw_mesh.area_pos
  have hU : Matrix.IsQOrthonormal W U_k :=
    isQOrthonormal_scbPodBasisMatrix_trunc hw hw_mesh.area_pos hD hk
  have hTL : IsUnit (T_h + Lbar_h) :=
    isUnit_scbTimeMatrix_add_nbteTransportMatrix mesh hw_mesh hconf hc hdt Ω₂ κ hκ
      φ_cell_curr hφ
  have hGpd := posDef_pgReducedMatrix_of_isUnit_of_isQOrthonormal hW hTL hU
  obtain ⟨Λ₀, hΛ₀, huniq⟩ := existsUnique_satisfiesProjectedNBTE Tbar_h Qbar_h Ibar_prev hW hTL hU
  exact ⟨hW, hU, hGpd, hGpd.isUnit, Λ₀, ⟨hΛ₀, (satisfiesProjectedNBTE_iff_forall_qNormSq_le hW
    T_h Tbar_h Lbar_h Qbar_h Ibar_prev U_k Λ₀).mp hΛ₀⟩, fun Λ hΛ ↦ huniq Λ hΛ.1⟩

/-- **Rectangular $N_x \times N_y$ 2D SCB Petrov–Galerkin NBTE Well-Posedness**: on
`rectCornerCellMesh Nx Ny dx dy` for arbitrary `Nx Ny : ℕ`, the reduced $k \times k$
Petrov–Galerkin operator is SPD and admits a unique global $\mathbf{W}$-norm residual minimizer
`Λ`. -/
theorem existsUnique_projectedNBTE_rect {G M Nx Ny N r k : ℕ}
    {dx dy c dt : ℝ} (hdx : 0 < dx) (hdy : 0 < dy) (hc : 0 < c) (hdt : 0 < dt)
    {w : Fin M → ℝ} (hw : ∀ m, 0 < w m)
    (Ω₂ : Fin M → EuclideanSpace ℝ (Fin 2)) (κ : Fin G → Fin (Nx * Ny) → ℝ)
    (hκ : ∀ g i, 0 ≤ κ g i) (B_bar φ_cell_prev φ_cell_curr : Fin G → Fin (Nx * Ny) → ℝ)
    (hφ : ∀ g i, φ_cell_curr g i ≠ 0)
    (I_inPlus I_inMinus : Fin G → Fin M → Fin (Nx * Ny) → Fin 4 → ℝ)
    (Ibar_prev : (Fin G × Fin M × Fin (Nx * Ny) × Fin 4) → ℝ)
    {Ahat : Matrix (Fin (G * M * (Nx * Ny) * 4)) (Fin N) ℝ}
    {D : Matrix.CompactSVD (G * M * (Nx * Ny) * 4) N r} (hD : D.IsCompactSVD Ahat) (hk : k ≤ r) :
    (let mesh : CornerCellMesh (Nx * Ny) 4 := rectCornerCellMesh Nx Ny dx dy;
      let W := scbWeightMatrix G w mesh.area
      let T_h := scbTimeMatrix (G := G) (M := M) mesh c dt
      let Tbar_h := nbteTimePrevMatrix (G := G) (M := M) mesh c dt φ_cell_prev φ_cell_curr
      let Lbar_h := nbteTransportMatrix mesh Ω₂ κ φ_cell_curr
      let Qbar_h := nbteSourceVec mesh Ω₂ κ B_bar φ_cell_curr I_inPlus I_inMinus
      let U_k := scbPodBasisMatrix G w mesh.area (D.U.submatrix id (Fin.castLE hk))
      let Ψ := pgTestMatrix T_h Lbar_h U_k
      W.PosDef ∧ Matrix.IsQOrthonormal W U_k ∧ (pgReducedMatrix W Ψ T_h Lbar_h U_k).PosDef ∧
        IsUnit (pgReducedMatrix W Ψ T_h Lbar_h U_k) ∧
        ∃! Λ : Fin k → ℝ, SatisfiesProjectedNBTE W Ψ T_h Tbar_h Lbar_h Qbar_h Ibar_prev U_k Λ ∧
          ∀ ζ : Fin k → ℝ,
            Matrix.qNormSq W (nbteResidual T_h Tbar_h Lbar_h Qbar_h Ibar_prev (U_k *ᵥ Λ)) ≤
              Matrix.qNormSq W (nbteResidual T_h Tbar_h Lbar_h Qbar_h Ibar_prev (U_k *ᵥ ζ))) :=
  existsUnique_projectedNBTE_conforming (rectCornerCellMesh Nx Ny dx dy)
    (isWellFormed_rectCornerCellMesh Nx Ny hdx hdy)
    (hasConformingInterfaces_rectCornerCellMesh Nx Ny dx dy)
    hw hc hdt Ω₂ κ hκ B_bar φ_cell_prev φ_cell_curr hφ I_inPlus I_inMinus Ibar_prev hD hk

/-- **End-to-End Snapshot-to-ROM Well-Posedness on Arbitrary $N_x \times N_y$ Rectangular
Meshes**: constructs the weighted POD basis via `Matrix.canonicalThinSVD`, proves Volkwein
snapshot $\mathbf{W}$-norm optimality, and proves unique existence and $\mathbf{W}$-norm residual
optimality of the projected NBTE coordinates `Λ`. -/
theorem existsUnique_projectedNBTE_rect_fromSnapshots {G M Nx Ny N k : ℕ}
    {dx dy c dt : ℝ} (hdx : 0 < dx) (hdy : 0 < dy) (hc : 0 < c) (hdt : 0 < dt)
    {w : Fin M → ℝ} (hw : ∀ m, 0 < w m)
    (Ω₂ : Fin M → EuclideanSpace ℝ (Fin 2)) (κ : Fin G → Fin (Nx * Ny) → ℝ)
    (hκ : ∀ g i, 0 ≤ κ g i) (B_bar φ_cell_prev φ_cell_curr : Fin G → Fin (Nx * Ny) → ℝ)
    (hφ : ∀ g i, φ_cell_curr g i ≠ 0)
    (I_inPlus I_inMinus : Fin G → Fin M → Fin (Nx * Ny) → Fin 4 → ℝ)
    (Ibar_prev : (Fin G × Fin M × Fin (Nx * Ny) × Fin 4) → ℝ)
    (dt_snap : Fin N → ℝ) (hdt_snap : ∀ n, 0 < dt_snap n)
    (A : Matrix (Fin (G * M * (Nx * Ny) * 4)) (Fin N) ℝ)
    (hk : k ≤ min (G * M * (Nx * Ny) * 4) N) :
    (let mesh : CornerCellMesh (Nx * Ny) 4 := rectCornerCellMesh Nx Ny dx dy;
      let W := scbWeightMatrix G w mesh.area
      let W_flat := scbWeightMatrixFlat G w mesh.area
      let Ahat := weightedSnapshotMatrix (scbWeightDiagFlat G w mesh.area) dt_snap A
      let D := Matrix.canonicalThinSVD Ahat
      let T_h := scbTimeMatrix (G := G) (M := M) mesh c dt
      let Tbar_h := nbteTimePrevMatrix (G := G) (M := M) mesh c dt φ_cell_prev φ_cell_curr
      let Lbar_h := nbteTransportMatrix mesh Ω₂ κ φ_cell_curr
      let Qbar_h := nbteSourceVec mesh Ω₂ κ B_bar φ_cell_curr I_inPlus I_inMinus
      let Uk_flat := podBasisMatrix (scbWeightDiagFlat G w mesh.area)
        (D.U.submatrix id (Fin.castLE hk))
      let U_k := scbPodBasisMatrix G w mesh.area (D.U.submatrix id (Fin.castLE hk))
      let Ψ := pgTestMatrix T_h Lbar_h U_k
      D.IsOrderedThinSVD Ahat ∧ W.PosDef ∧ Matrix.IsQOrthonormal W U_k ∧
        ((∑ n : Fin N, dt_snap n * Matrix.qNormSq W_flat
            ((fun p ↦ A p n) - Matrix.qOrthProj W_flat Uk_flat *ᵥ (fun p ↦ A p n))) =
          (∑ l : Fin (min (G * M * (Nx * Ny) * 4) N) with k ≤ l.1, D.s l ^ 2) ∧
          ∀ (B_cand : Matrix (Fin (G * M * (Nx * Ny) * 4)) (Fin k) ℝ) (Λ_cand : Fin N → Fin k → ℝ),
            (∑ l : Fin (min (G * M * (Nx * Ny) * 4) N) with k ≤ l.1, D.s l ^ 2) ≤
              ∑ n : Fin N, dt_snap n * Matrix.qNormSq W_flat
                ((fun p ↦ A p n) - B_cand *ᵥ Λ_cand n)) ∧
        (pgReducedMatrix W Ψ T_h Lbar_h U_k).PosDef ∧
        ∃! Λ : Fin k → ℝ, SatisfiesProjectedNBTE W Ψ T_h Tbar_h Lbar_h Qbar_h Ibar_prev U_k Λ ∧
          ∀ ζ : Fin k → ℝ,
            Matrix.qNormSq W (nbteResidual T_h Tbar_h Lbar_h Qbar_h Ibar_prev (U_k *ᵥ Λ)) ≤
              Matrix.qNormSq W (nbteResidual T_h Tbar_h Lbar_h Qbar_h Ibar_prev (U_k *ᵥ ζ))) := by
  intro mesh W W_flat Ahat D T_h Tbar_h Lbar_h Qbar_h Uk_flat U_k Ψ
  have hw_mesh := isWellFormed_rectCornerCellMesh Nx Ny hdx hdy
  have hdx_flat : ∀ p, 0 < scbWeightDiagFlat G w mesh.area p := fun p ↦ by
    rw [scbWeightDiagFlat_apply, scbWeightDiag_apply]; exact mul_pos (hw _) (hw_mesh.area_pos _ _)
  have hthin : D.IsOrderedThinSVD Ahat := Matrix.isOrderedThinSVD_canonicalThinSVD Ahat
  have hopt := podSnapshotOptimality hdx_flat hdt_snap A hthin hk
  rw [← scbWeightMatrixFlat_def] at hopt
  obtain ⟨hW, hU, hGpd, _, hex⟩ := existsUnique_projectedNBTE_rect
    hdx hdy hc hdt hw Ω₂ κ hκ B_bar φ_cell_prev φ_cell_curr hφ I_inPlus I_inMinus Ibar_prev
    ((Matrix.CompactSVD.isOrderedThinSVD_iff D Ahat).mp hthin).1 hk
  exact ⟨hthin, hW, hU, hopt, hGpd, hex⟩

end MultiCellInvertibility

end Papers.arxiv_2308_15375

