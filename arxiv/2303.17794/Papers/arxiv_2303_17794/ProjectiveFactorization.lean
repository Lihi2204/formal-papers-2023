module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florent Balacheff, Gil Solanes, Kroum
   Tzanev, "Projective transformations of convex bodies and volume product", arXiv:2303.17794,
   https://arxiv.org/abs/2303.17794. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_17794.AffineChart
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace

import Mathlib.Analysis.Convex.Topology
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Projective Transformations and Volume Product Factorization

This module formalizes Propositions `\label{prop:def}` and `\label{prop:proj}` in Section 3
(`\label{sec:proj}`) of Balacheff–Solanes–Tzanev (`arXiv:2303.17794`), establishing that small
projective transformations preserve the class of origin-interior convex bodies and that the Mahler
volume product on projective images factors through the shifted-polar functional
$K \mapsto P\bigl(x + (\xi + K^\circ)^\circ\bigr)$:

1. **Domain preservation (`\label{prop:def}`)**: explicit open identity neighborhood
   `projBodyNeighbourhood` in `PGL(Fin (n + 1), ℝ)` whose elements map every
   $K \in \mathcal{V}(r_1, r_2)$ into `Projectivization.affineOpen 0`, producing an
   origin-interior convex body (`exists_nhds_proj_preserves_convexBody`).
2. **Volume product factorization (`\label{prop:proj}`)**: smooth three-factor block
   reparameterization `projBlockEuclid` on
   `GL (Fin n) ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)`, global $C^\infty$
   diffeomorphism onto `Matrix.ProjGenLinGroup.topLeftNeZeroOpen n ℝ`
   (`projBlockEuclidDiffeomorph`), the exact affine action identity
   `projectiveImage_projBlockParam_eq_linear_vadd_polar`, and the volume product factorization
   `volumeProduct_projectiveImage_projBlockParam` and
   `exists_diffeomorph_volumeProduct_factorization`.

## Main declarations

- **Domain preservation (`\label{prop:def}`)**: `Papers.«arxiv-2303.17794».projBodyNeighbourhood`,
  `Papers.«arxiv-2303.17794».projBodyNeighbourhood_def`,
  `Papers.«arxiv-2303.17794».isOpen_projBodyNeighbourhood`,
  `Papers.«arxiv-2303.17794».one_mem_projBodyNeighbourhood`,
  `Papers.«arxiv-2303.17794».projectiveImage_isOriginConvexBody_of_mem_projBodyNeighbourhood`,
  `Papers.«arxiv-2303.17794».exists_nhds_proj_preserves_convexBody`.
- **Volume product factorization (`\label{prop:proj}`)**:
  `Papers.«arxiv-2303.17794».projBlockEuclid`, `Papers.«arxiv-2303.17794».projBlockEuclid_def`,
  `Papers.«arxiv-2303.17794».projBlockEuclidDiffeomorph`,
  `Papers.«arxiv-2303.17794».projectiveImage_projBlockParam_eq_linear_vadd_polar`,
  `Papers.«arxiv-2303.17794».volumeProduct_projectiveImage_projBlockParam`,
  `Papers.«arxiv-2303.17794».exists_diffeomorph_volumeProduct_factorization`.

## Source correspondence

Source paper: `arXiv:2303.17794`, Section 3 (`\label{sec:proj}`).

- `\label{prop:def}`: `projBodyNeighbourhood`, `isOpen_projBodyNeighbourhood`,
  `one_mem_projBodyNeighbourhood`,
  `projectiveImage_isOriginConvexBody_of_mem_projBodyNeighbourhood`,
  `exists_nhds_proj_preserves_convexBody`.
- `\label{prop:proj}`: `projBlockEuclid`, `projBlockEuclidDiffeomorph`,
  `projectiveImage_projBlockParam_eq_linear_vadd_polar`,
  `volumeProduct_projectiveImage_projBlockParam`,
  `exists_diffeomorph_volumeProduct_factorization`.
-/

@[expose] public section

open Set MeasureTheory
open scoped ContDiff LinearAlgebra.Projectivization Manifold Matrix MatrixGroups Pointwise
open scoped Matrix.ProjGenLinGroup RealInnerProductSpace Topology

namespace Papers.arxiv_2303_17794

open Convex

/-! ### 3. Neighborhood of `1 ∈ PGL(Fin (n + 1), ℝ)` preserving origin-interior convex bodies -/

section DomainPreservation

/-- The explicit open neighborhood $\mathcal{U}(r_1, r_2) \subseteq \mathrm{PGL}_{n+1}(\mathbb{R})$
of the identity consisting of elements `mk (blockMat 1 M x ξ)` (with
$M - x \xi^T \in \mathrm{GL}_n(\mathbb{R})$) such that $\|\xi\| < r_2^{-1}$ and
$\|M^{-1} x\| < r_1$ (with $M \in \mathrm{GL}_n(\mathbb{R})$). -/
noncomputable def projBodyNeighbourhood (n : ℕ) (r₁ r₂ : ℝ) : Set PGL(Fin (n + 1), ℝ) :=
  {π | ∃ (M : GL (Fin n) ℝ) (x ξ : Fin n → ℝ)
      (hdet : (Matrix.ProjGenLinGroup.blockMat (1 : ℝ) M.1 x ξ).det ≠ 0),
    π = Matrix.ProjGenLinGroup.mk (Matrix.GeneralLinearGroup.mkOfDetNeZero
      (Matrix.ProjGenLinGroup.blockMat (1 : ℝ) M.1 x ξ) hdet) ∧
      ‖WithLp.toLp 2 ξ‖ < r₂⁻¹ ∧ ‖WithLp.toLp 2 (M⁻¹.1 *ᵥ x)‖ < r₁}

/-- Definitional unfolding of `Papers.«arxiv-2303.17794».projBodyNeighbourhood`. -/
theorem projBodyNeighbourhood_def (n : ℕ) (r₁ r₂ : ℝ) :
    projBodyNeighbourhood n r₁ r₂ =
      {π | ∃ (M : GL (Fin n) ℝ) (x ξ : Fin n → ℝ)
          (hdet : (Matrix.ProjGenLinGroup.blockMat (1 : ℝ) M.1 x ξ).det ≠ 0),
        π = Matrix.ProjGenLinGroup.mk (Matrix.GeneralLinearGroup.mkOfDetNeZero
          (Matrix.ProjGenLinGroup.blockMat (1 : ℝ) M.1 x ξ) hdet) ∧
          ‖WithLp.toLp 2 ξ‖ < r₂⁻¹ ∧ ‖WithLp.toLp 2 (M⁻¹.1 *ᵥ x)‖ < r₁} := rfl

section OpenTopology

open scoped Matrix.Norms.Operator
attribute [local instance] NormedAddCommGroup.toSeminormedAddCommGroup
attribute [local instance] Matrix.linftyOpTopologicalSpace

private lemma mem_projBodyNeighbourhood_iff_invBlock {n : ℕ} {r₁ r₂ : ℝ}
    {π : PGL(Fin (n + 1), ℝ)} :
    π ∈ projBodyNeighbourhood n r₁ r₂ ↔
      ∃ q : Matrix.ProjGenLinGroup.topLeftNeZeroOpen n ℝ,
        q.1 = π ∧
        let p := (Matrix.ProjGenLinGroup.projBlockParamDiffeomorph n ℝ ω).symm q
        let M : Matrix (Fin n) (Fin n) ℝ := p.1.1 * (1 + Matrix.vecMulVec p.2.1 p.2.2)
        ∃ hM : M.det ≠ 0,
          ‖WithLp.toLp 2 p.2.2‖ < r₂⁻¹ ∧
          ‖WithLp.toLp 2 ((Matrix.GeneralLinearGroup.mkOfDetNeZero M hM)⁻¹.1 *ᵥ
            (p.1.1 *ᵥ p.2.1))‖ < r₁ := by
  constructor
  · rintro ⟨M, x, ξ, hdet, rfl, hξ, hMx⟩
    let g := Matrix.GeneralLinearGroup.mkOfDetNeZero
      (Matrix.ProjGenLinGroup.blockMat (1 : ℝ) M.1 x ξ) hdet
    have hg0 : Matrix.ProjGenLinGroup.mk g ∈ Matrix.ProjGenLinGroup.topLeftNeZeroSet n ℝ := by
      rw [Matrix.ProjGenLinGroup.mk_mem_topLeftNeZeroSet_iff]
      simp [g]
    let q : Matrix.ProjGenLinGroup.topLeftNeZeroOpen n ℝ := ⟨Matrix.ProjGenLinGroup.mk g, hg0⟩
    refine ⟨q, rfl, ?_⟩
    set p := (Matrix.ProjGenLinGroup.projBlockParamDiffeomorph n ℝ ω).symm q
    have hp : Matrix.ProjGenLinGroup.projBlockParam n ℝ p = q.1 := by
      have h := (Matrix.ProjGenLinGroup.projBlockParamDiffeomorph n ℝ ω).apply_symm_apply q
      rw [← Matrix.ProjGenLinGroup.coe_projBlockParamDiffeomorph ω p]
      exact congrArg Subtype.val h
    have hp_eq : p.1.1 * (1 + Matrix.vecMulVec p.2.1 p.2.2) = M.1 ∧
        p.1.1 *ᵥ p.2.1 = x ∧ p.2.2 = ξ := by
      have hproj := congrArg (fun z ↦ Projectivization.affineChart 0
        (Matrix.ProjGenLinGroup.toProjectivization z)) hp
      rw [Matrix.ProjGenLinGroup.toProjectivization_projBlockParam,
        (Projectivization.affineChart 0).right_inv (by simp)] at hproj
      have hqproj : Projectivization.affineChart 0
          (Matrix.ProjGenLinGroup.toProjectivization q.1) =
          Matrix.ProjGenLinGroup.blockRestEquiv n ℝ (M.1, x, ξ) := by
        change Projectivization.affineChart 0 (Matrix.ProjGenLinGroup.toProjectivization
          (Matrix.ProjGenLinGroup.mk g)) = _
        rw [Matrix.ProjGenLinGroup.toProjectivization_mk]
        have hg_eq : g.1 = Matrix.ProjGenLinGroup.blockMat 1 M.1 x ξ := rfl
        have hmk : Projectivization.mk ℝ (Matrix.ProjGenLinGroup.matFlattenEquiv n ℝ g.1)
            (Matrix.ProjGenLinGroup.matFlattenEquiv_gl_ne_zero g) =
            (Projectivization.affineChart (K := ℝ) 0).symm
              (Matrix.ProjGenLinGroup.blockRestEquiv n ℝ (M.1, x, ξ)) := by
          rw [Projectivization.affineChart_symm_apply]
          refine (Projectivization.mk_eq_mk_iff ℝ _ _ _ _).mpr ⟨1, ?_⟩
          rw [one_smul, hg_eq, Matrix.ProjGenLinGroup.matFlattenEquiv_blockMat, Fin.insertNth_zero']
        rw [hmk, (Projectivization.affineChart 0).right_inv (by simp)]
      rw [hqproj] at hproj
      have htri := (Matrix.ProjGenLinGroup.blockRestEquiv n ℝ).injective hproj
      exact ⟨congrArg Prod.fst htri, congrArg (Prod.fst ∘ Prod.snd) htri,
        congrArg (Prod.snd ∘ Prod.snd) htri⟩
    have hMdet : (p.1.1 * (1 + Matrix.vecMulVec p.2.1 p.2.2)).det ≠ 0 := by
      rw [hp_eq.1]; exact M.det_ne_zero
    refine ⟨hMdet, by rwa [hp_eq.2.2], ?_⟩
    have hMeq : Matrix.GeneralLinearGroup.mkOfDetNeZero
        (p.1.1 * (1 + Matrix.vecMulVec p.2.1 p.2.2)) hMdet = M := by
      apply Units.ext; exact hp_eq.1
    rw [hMeq, hp_eq.2.1]
    exact hMx
  · rintro ⟨q, rfl, hMdet, hξ, hMx⟩
    set p := (Matrix.ProjGenLinGroup.projBlockParamDiffeomorph n ℝ ω).symm q
    let M : GL (Fin n) ℝ :=
      Matrix.GeneralLinearGroup.mkOfDetNeZero (p.1.1 * (1 + Matrix.vecMulVec p.2.1 p.2.2)) hMdet
    have hdet : (Matrix.ProjGenLinGroup.blockMat (1 : ℝ) M.1 (p.1.1 *ᵥ p.2.1) p.2.2).det ≠ 0 := by
      rw [Matrix.ProjGenLinGroup.det_blockMat_one]
      have hsub : M.1 - Matrix.vecMulVec (p.1.1 *ᵥ p.2.1) p.2.2 = p.1.1 := by
        simp only [M, Matrix.GeneralLinearGroup.val_mkOfDetNeZero, Matrix.mul_add, Matrix.mul_one,
          Matrix.ProjGenLinGroup.mul_vecMulVec, add_sub_cancel_right]
      rw [hsub]
      exact p.1.det_ne_zero
    refine ⟨M, p.1.1 *ᵥ p.2.1, p.2.2, hdet, ?_, hξ, hMx⟩
    have hp : Matrix.ProjGenLinGroup.projBlockParam n ℝ p = q.1 := by
      have h := (Matrix.ProjGenLinGroup.projBlockParamDiffeomorph n ℝ ω).apply_symm_apply q
      rw [← Matrix.ProjGenLinGroup.coe_projBlockParamDiffeomorph ω p]
      exact congrArg Subtype.val h
    rw [← hp, Matrix.ProjGenLinGroup.projBlockParam_def]
    congr 1
    apply Units.ext
    rw [Matrix.ProjGenLinGroup.val_blockDiagGL_mul_lowerUnipotentGL_mul_upperUnipotentGL]
    rfl

private lemma continuousOn_finsetSum_real {X ι : Type*} [TopologicalSpace X] {S : Set X}
    (s : Finset ι) (f : ι → X → ℝ) (hf : ∀ i ∈ s, ContinuousOn (f i) S) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (continuousOn_const : ContinuousOn (fun _ : X ↦ (0 : ℝ)) S)
  | insert i s hi ih =>
    have hrew : (fun x ↦ ∑ j ∈ insert i s, f j x) =
        fun x ↦ f i x + ∑ j ∈ s, f j x := funext fun x ↦ Finset.sum_insert hi
    rw [hrew]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- `projBodyNeighbourhood n r₁ r₂` is an open subset of `PGL(Fin (n + 1), ℝ)`. -/
theorem isOpen_projBodyNeighbourhood (n : ℕ) (r₁ r₂ : ℝ) :
    IsOpen (projBodyNeighbourhood n r₁ r₂) := by
  let φ := Matrix.ProjGenLinGroup.projBlockParamDiffeomorph n ℝ ω
  let chart : Matrix.ProjGenLinGroup.topLeftNeZeroOpen n ℝ →
      Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ) × (Fin n → ℝ) := fun q ↦
    let p := φ.symm q
    (p.1.1 * (1 + Matrix.vecMulVec p.2.1 p.2.2), p.1.1 *ᵥ p.2.1, p.2.2)
  have hchart_cont : Continuous chart := by
    have hp_cont : Continuous (fun q ↦ φ.symm q) := φ.symm.continuous
    have hN : Continuous (fun q ↦ (φ.symm q).1.1) :=
      Units.continuous_val.comp (continuous_fst.comp hp_cont)
    have hy : Continuous (fun q ↦ (φ.symm q).2.1) :=
      continuous_fst.comp (continuous_snd.comp hp_cont)
    have hη : Continuous (fun q ↦ (φ.symm q).2.2) :=
      continuous_snd.comp (continuous_snd.comp hp_cont)
    have hvec : Continuous (fun q ↦ Matrix.vecMulVec (φ.symm q).2.1 (φ.symm q).2.2) :=
      continuous_matrix fun i j ↦
        ((continuous_apply i).comp hy).mul ((continuous_apply j).comp hη)
    have hM : Continuous (fun q ↦ (φ.symm q).1.1 *
        (1 + Matrix.vecMulVec (φ.symm q).2.1 (φ.symm q).2.2)) :=
      hN.mul (continuous_const.add hvec)
    have hx : Continuous (fun q ↦ (φ.symm q).1.1 *ᵥ (φ.symm q).2.1) :=
      continuous_pi fun i ↦ continuous_finsetSum Finset.univ fun j _ ↦
        ((continuous_apply j).comp ((continuous_apply i).comp hN)).mul
          ((continuous_apply j).comp hy)
    exact hM.prodMk (hx.prodMk hη)
  let openM : Set (Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ) × (Fin n → ℝ)) :=
    {t | t.1.det ≠ 0 ∧ ‖WithLp.toLp 2 t.2.2‖ < r₂⁻¹ ∧
      ‖WithLp.toLp 2 (t.1⁻¹ *ᵥ t.2.1)‖ < r₁}
  have hopenM : IsOpen openM := by
    have h1 : IsOpen {t : Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ) × (Fin n → ℝ) | t.1.det ≠ 0} :=
      isOpen_compl_singleton.preimage (continuous_fst.matrix_det)
    have h2 : IsOpen {t : Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ) × (Fin n → ℝ) |
        ‖WithLp.toLp 2 t.2.2‖ < r₂⁻¹} :=
      isOpen_lt ((PiLp.continuous_toLp 2 _).comp (continuous_snd.comp continuous_snd)).norm
        continuous_const
    have hinv_cont : ContinuousOn (fun A : Matrix (Fin n) (Fin n) ℝ ↦ A⁻¹) {A | A.det ≠ 0} := by
      intro A hA
      have h_eq : (fun B : Matrix (Fin n) (Fin n) ℝ ↦ B⁻¹) =ᶠ[𝓝 A]
          fun B ↦ (B.det)⁻¹ • B.adjugate := by
        filter_upwards [(isOpen_compl_singleton.preimage continuous_id.matrix_det).mem_nhds hA]
          with B hB
        rw [Matrix.inv_def, Ring.inverse_eq_inv]
      have hcont_rhs : ContinuousAt (fun B : Matrix (Fin n) (Fin n) ℝ ↦ (B.det)⁻¹ • B.adjugate) A :=
        ((continuousAt_inv₀ hA).comp continuous_id.matrix_det.continuousAt).smul
          continuous_id.matrix_adjugate.continuousAt
      exact (hcont_rhs.congr h_eq.symm).continuousWithinAt
    have hprod_cont : ContinuousOn
        (fun t : Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ) × (Fin n → ℝ) ↦
          ‖WithLp.toLp 2 (t.1⁻¹ *ᵥ t.2.1)‖)
        {t | t.1.det ≠ 0} := by
      refine ContinuousOn.norm ((PiLp.continuous_toLp 2 _).comp_continuousOn ?_)
      rw [continuousOn_pi]
      intro i
      refine continuousOn_finsetSum_real Finset.univ
          (fun (j : Fin n) (t : Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ) × (Fin n → ℝ)) ↦
            t.1⁻¹ i j * t.2.1 j)
          fun j _ ↦ ?_
      have hinv_entry : ContinuousOn
          (fun t : Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ) × (Fin n → ℝ) ↦ t.1⁻¹ i j)
          {t | t.1.det ≠ 0} :=
        ((continuous_apply j).comp (continuous_apply i)).comp_continuousOn
          (hinv_cont.comp continuous_fst.continuousOn fun _ ht ↦ ht)
      exact hinv_entry.mul
        ((continuous_apply j).comp (continuous_fst.comp continuous_snd)).continuousOn
    have h3 : IsOpen ({t : Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ) × (Fin n → ℝ) | t.1.det ≠ 0} ∩
        {t | ‖WithLp.toLp 2 (t.1⁻¹ *ᵥ t.2.1)‖ < r₁}) :=
      hprod_cont.isOpen_inter_preimage h1 isOpen_Iio
    have hopenM_eq : openM =
        ({t : Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ) × (Fin n → ℝ) | t.1.det ≠ 0} ∩
          {t | ‖WithLp.toLp 2 (t.1⁻¹ *ᵥ t.2.1)‖ < r₁}) ∩
        {t | ‖WithLp.toLp 2 t.2.2‖ < r₂⁻¹} := by
      ext t
      simp only [openM, mem_inter_iff, mem_ofPred_eq]
      tauto
    rw [hopenM_eq]
    exact h3.inter h2
  have hpre : projBodyNeighbourhood n r₁ r₂ = Subtype.val '' (chart ⁻¹' openM) := by
    ext π
    rw [mem_projBodyNeighbourhood_iff_invBlock]
    constructor
    · rintro ⟨q, rfl, hMdet, hξ, hMx⟩
      refine ⟨q, ⟨hMdet, hξ, ?_⟩, rfl⟩
      simpa [chart, Matrix.GeneralLinearGroup.coe_inv] using hMx
    · rintro ⟨q, ⟨hdet, hξ, hMx⟩, rfl⟩
      refine ⟨q, rfl, hdet, hξ, ?_⟩
      simpa [chart, Matrix.GeneralLinearGroup.coe_inv] using hMx
  rw [hpre]
  exact Matrix.ProjGenLinGroup.isOpen_topLeftNeZeroSet.isOpenEmbedding_subtypeVal.isOpenMap
    _ (hopenM.preimage hchart_cont)

end OpenTopology

/-- The identity transformation `1 : PGL(Fin (n + 1), ℝ)` belongs to
`projBodyNeighbourhood n r₁ r₂` whenever `0 < r₁` and `0 < r₂`. -/
theorem one_mem_projBodyNeighbourhood (n : ℕ) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    (1 : PGL(Fin (n + 1), ℝ)) ∈ projBodyNeighbourhood n r₁ r₂ := by
  rw [projBodyNeighbourhood_def]
  have hdet : (Matrix.ProjGenLinGroup.blockMat (1 : ℝ) (1 : GL (Fin n) ℝ).1 0 0).det ≠ 0 := by
    simp
  refine ⟨1, 0, 0, hdet, ?_, by simpa using inv_pos.mpr hr₂, by simpa using hr₁⟩
  rw [← Matrix.ProjGenLinGroup.mk_one]
  congr 1
  apply Units.ext
  simp

private lemma one_add_inner_pos_of_mem_ball_lt_inv {n : ℕ} {r₂ : ℝ} (hr₂ : 0 < r₂)
    {ξ y : EuclideanSpace ℝ (Fin n)} (hξ : ‖ξ‖ < r₂⁻¹) (hy : y ∈ Metric.ball (0 : _) r₂) :
    0 < 1 + ⟪ξ, y⟫ := by
  have hy_norm : ‖y‖ < r₂ := mem_ball_zero_iff.mp hy
  have hcs : |⟪ξ, y⟫| ≤ ‖ξ‖ * ‖y‖ := abs_real_inner_le_norm ξ y
  have hmul : ‖ξ‖ * ‖y‖ < 1 := by
    calc ‖ξ‖ * ‖y‖ ≤ r₂⁻¹ * ‖y‖ := mul_le_mul_of_nonneg_right hξ.le (norm_nonneg y)
      _ < r₂⁻¹ * r₂ := mul_lt_mul_of_pos_left hy_norm (inv_pos.mpr hr₂)
      _ = 1 := inv_mul_cancel₀ hr₂.ne'
  have hle : -(‖ξ‖ * ‖y‖) ≤ ⟪ξ, y⟫ := (abs_le.mp hcs).1
  linarith

private lemma mk_blockMat_smul_affineEmbed {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (x ξ : Fin n → ℝ) (hdet : (Matrix.ProjGenLinGroup.blockMat (1 : ℝ) M x ξ).det ≠ 0)
    (y : EuclideanSpace ℝ (Fin n)) (hy : 1 + ⟪WithLp.toLp 2 ξ, y⟫ ≠ 0) :
    let g := Matrix.GeneralLinearGroup.mkOfDetNeZero
      (Matrix.ProjGenLinGroup.blockMat (1 : ℝ) M x ξ) hdet
    Matrix.ProjGenLinGroup.mk g • affineEmbed n y =
      affineEmbed n (WithLp.toLp 2 ((1 + ⟪WithLp.toLp 2 ξ, y⟫)⁻¹ • (x + M *ᵥ y.ofLp))) := by
  intro g
  have hg : g.1 = Matrix.ProjGenLinGroup.blockMat 1 M x ξ := rfl
  have hsmul := Matrix.ProjGenLinGroup.mk_smul_affineChart_zero_symm hg y.ofLp
  rw [← affineEmbed_def] at hsmul
  have hdot : dotProduct ξ y.ofLp = ⟪WithLp.toLp 2 ξ, y⟫ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct_comm]
  have hcons : Fin.cons (α := fun _ ↦ ℝ) (1 + dotProduct ξ y.ofLp) (x + M *ᵥ y.ofLp) =
      (1 + ⟪WithLp.toLp 2 ξ, y⟫) • Fin.insertNth 0 1
        ((1 + ⟪WithLp.toLp 2 ξ, y⟫)⁻¹ • (x + M *ᵥ y.ofLp)) := by
    ext i
    refine Fin.cases ?_ (fun i' ↦ ?_) i
    · simp [hdot]
    · simp only [Fin.cons_succ, Pi.smul_apply, Fin.insertNth_zero', smul_eq_mul, Pi.add_apply]
      field_simp [hy]
  rw [hsmul, affineEmbed_def, WithLp.ofLp_toLp, Projectivization.affineChart_symm_apply,
    Projectivization.mk_eq_mk_iff]
  refine ⟨Units.mk0 (1 + ⟪WithLp.toLp 2 ξ, y⟫) hy, ?_⟩
  rw [Units.smul_def, Units.val_mk0, hcons]

private noncomputable def linearEquiv_of_gl {n : ℕ} (M : GL (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
  (M.1.toEuclideanCLE M.det_ne_zero).toLinearEquiv

private lemma linearEquiv_of_gl_apply {n : ℕ} (M : GL (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    linearEquiv_of_gl M x = M.1.toEuclideanLin x :=
  Matrix.toEuclideanCLE_apply M.1 M.det_ne_zero x

private lemma polarShiftMap_comp_affine_factorization {n : ℕ}
    (M : GL (Fin n) ℝ) (x ξ : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin n))
    (hy : 1 + ⟪ξ, y⟫ ≠ 0) :
    (1 + ⟪ξ, y⟫)⁻¹ • (x + M.1.toEuclideanLin y) =
      x + (M.1.toEuclideanLin - Matrix.toEuclideanLin (Matrix.vecMulVec x.ofLp ξ.ofLp))
        (polarShiftMap ξ y) := by
  have houter : Matrix.toEuclideanLin (Matrix.vecMulVec x.ofLp ξ.ofLp) y = ⟪ξ, y⟫ • x := by
    ext i
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
      Matrix.vecMulVec_mulVec, PiLp.smul_apply, smul_eq_mul,
      EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct_comm, mul_comm]
  rw [polarShiftMap_def, LinearMap.sub_apply, map_smul, map_smul, houter, smul_smul]
  have hcomb : ((1 + ⟪ξ, y⟫)⁻¹ * ⟪ξ, y⟫) • x = (1 - (1 + ⟪ξ, y⟫)⁻¹) • x := by
    congr 1; field_simp [hy]; ring
  rw [hcomb, sub_smul, one_smul, smul_add]
  abel

/-- **Domain Preservation for `prop:def`**: every element `π ∈ projBodyNeighbourhood n r₁ r₂`
maps every convex body $K \in \mathcal{V}(r_1, r_2)$ into the $0$-th affine open cell
`Projectivization.affineOpen 0`, and its affine image `projectiveImage π (K : Set _)` is a
compact convex set containing `0` in its interior. -/
theorem projectiveImage_isOriginConvexBody_of_mem_projBodyNeighbourhood {n : ℕ} {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    {K : ConvexBody (EuclideanSpace ℝ (Fin n))} (hK : K ∈ ballBracketBodies n r₁ r₂)
    {π : PGL(Fin (n + 1), ℝ)} (hπ : π ∈ projBodyNeighbourhood n r₁ r₂) :
    ((fun p ↦ π • p) '' (affineEmbed n '' (K : Set _)) ⊆
        Projectivization.affineOpen (K := ℝ) (0 : Fin (n + 1))) ∧
      IsCompact (projectiveImage π (K : Set _)) ∧
      Convex ℝ (projectiveImage π (K : Set _)) ∧
      (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (projectiveImage π (K : Set _)) := by
  obtain ⟨M, x, ξ, hdet, rfl, hξ, hMx⟩ := (projBodyNeighbourhood_def n r₁ r₂ ▸ hπ)
  let xE : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 x
  let ξE : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 ξ
  let g := Matrix.GeneralLinearGroup.mkOfDetNeZero
    (Matrix.ProjGenLinGroup.blockMat (1 : ℝ) M.1 x ξ) hdet
  have hpos : ∀ y ∈ (K : Set _), 0 < 1 + ⟪ξE, y⟫ := fun y hy ↦
    one_add_inner_pos_of_mem_ball_lt_inv hr₂ hξ (hK.2 hy)
  have hne : ∀ y ∈ (K : Set _), 1 + ⟪ξE, y⟫ ≠ 0 := fun y hy ↦ (hpos y hy).ne'
  have himg_open : (fun p ↦ Matrix.ProjGenLinGroup.mk g • p) ''
      (affineEmbed n '' (K : Set _)) ⊆
      Projectivization.affineOpen (K := ℝ) (0 : Fin (n + 1)) := by
    rintro _ ⟨_, ⟨y, hyK, rfl⟩, rfl⟩
    change Matrix.ProjGenLinGroup.mk g • affineEmbed n y ∈ _
    rw [mk_blockMat_smul_affineEmbed M.1 x ξ hdet y (hne y hyK)]
    exact affineEmbed_mem_affineOpen n _
  have himg_eq : projectiveImage (Matrix.ProjGenLinGroup.mk g) (K : Set _) =
      (fun y ↦ xE + (M.1.toEuclideanLin -
        Matrix.toEuclideanLin (Matrix.vecMulVec xE.ofLp ξE.ofLp)) (polarShiftMap ξE y)) ''
        (K : Set _) := by
    ext w
    simp only [projectiveImage_def, mem_image, exists_exists_and_eq_and]
    constructor
    · rintro ⟨y, hyK, hw⟩
      refine ⟨y, hyK, ?_⟩
      rw [mk_blockMat_smul_affineEmbed M.1 x ξ hdet y (hne y hyK),
        affineChartInv_affineEmbed] at hw
      rw [← hw, ← polarShiftMap_comp_affine_factorization M xE ξE y (hne y hyK)]
      rfl
    · rintro ⟨y, hyK, rfl⟩
      refine ⟨y, hyK, ?_⟩
      rw [mk_blockMat_smul_affineEmbed M.1 x ξ hdet y (hne y hyK),
        affineChartInv_affineEmbed, ← polarShiftMap_comp_affine_factorization M xE ξE y (hne y hyK)]
      rfl
  have hN_det : (M.1 - Matrix.vecMulVec x ξ).det ≠ 0 := by
    rw [← Matrix.ProjGenLinGroup.det_blockMat_one]
    exact hdet
  let N : GL (Fin n) ℝ :=
    Matrix.GeneralLinearGroup.mkOfDetNeZero (M.1 - Matrix.vecMulVec x ξ) hN_det
  have hN_lin : (M.1.toEuclideanLin - Matrix.toEuclideanLin (Matrix.vecMulVec xE.ofLp ξE.ofLp)) =
      (linearEquiv_of_gl N).toLinearMap := by
    ext v i
    simp [linearEquiv_of_gl_apply, N, xE, ξE, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  have h0K : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set _) :=
    zero_mem_interior_of_mem_ballBracketBodies hr₁ hK
  have hnegξ_int : -ξE ∈ interior (InnerProductSpace.oneSidedPolar (K : Set _)) := by
    have hball_polar : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r₂⁻¹ ⊆
        InnerProductSpace.oneSidedPolar (K : Set _) := by
      rw [← InnerProductSpace.oneSidedPolar_closedBall hr₂]
      exact InnerProductSpace.oneSidedPolar_antitone (hK.2.trans Metric.ball_subset_closedBall)
    refine interior_mono hball_polar ?_
    rw [interior_closedBall (0 : EuclideanSpace ℝ (Fin n)) (inv_pos.mpr hr₂).ne',
      mem_ball_zero_iff, norm_neg]
    exact hξ
  have hpolar_img : polarShiftMap ξE '' (K : Set _) =
      InnerProductSpace.oneSidedPolar (ξE +ᵥ InnerProductSpace.oneSidedPolar (K : Set _)) :=
    polarShiftMap_image_coe h0K hnegξ_int
  let Bξ : ConvexBody (EuclideanSpace ℝ (Fin n)) := ξE +ᵥ K.polarBody h0K
  have hpol_pos : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (Bξ : Set _) := by
    change (0 : EuclideanSpace ℝ (Fin n)) ∈
      interior ((ξE +ᵥ K.polarBody h0K : ConvexBody _) : Set _)
    rw [ConvexBody.coe_vadd, ConvexBody.coe_polarBody]
    exact (zero_mem_interior_vadd_iff _ _).mpr hnegξ_int
  have hdual_cpt : IsCompact (polarShiftMap ξE '' (K : Set _)) := by
    rw [hpolar_img, ← ConvexBody.coe_polarBody K h0K, ← ConvexBody.coe_vadd]
    exact Bξ.isCompact_oneSidedPolar hpol_pos
  have hdual_conv : Convex ℝ (polarShiftMap ξE '' (K : Set _)) := by
    rw [hpolar_img]
    exact InnerProductSpace.convex_oneSidedPolar _
  have hlin_cont : Continuous (linearEquiv_of_gl N) :=
    (linearEquiv_of_gl N).toLinearMap.continuous_of_finiteDimensional
  have himg_rewrite : projectiveImage (Matrix.ProjGenLinGroup.mk g) (K : Set _) =
      xE +ᵥ ((linearEquiv_of_gl N) '' (polarShiftMap ξE '' (K : Set _))) := by
    rw [himg_eq, hN_lin]
    ext w
    simp [mem_vadd_set, mem_image]
  have hcpt : IsCompact (projectiveImage (Matrix.ProjGenLinGroup.mk g) (K : Set _)) := by
    rw [himg_rewrite]
    exact (hdual_cpt.image hlin_cont).vadd xE
  have hconv : Convex ℝ (projectiveImage (Matrix.ProjGenLinGroup.mk g) (K : Set _)) := by
    rw [himg_rewrite]
    exact (hdual_conv.linear_image (linearEquiv_of_gl N).toLinearMap).translate xE
  have hint0 : (0 : EuclideanSpace ℝ (Fin n)) ∈
      interior (projectiveImage (Matrix.ProjGenLinGroup.mk g) (K : Set _)) := by
    let z₀ : EuclideanSpace ℝ (Fin n) := -WithLp.toLp 2 (M⁻¹.1 *ᵥ x)
    have hz₀_int : z₀ ∈ interior (K : Set _) := by
      refine hK.1 ?_
      rw [mem_closedBall_zero_iff, norm_neg]
      exact hMx.le
    have hTz₀ : (1 + ⟪ξE, z₀⟫)⁻¹ • (xE + M.1.toEuclideanLin z₀) = 0 := by
      have hMz₀ : M.1.toEuclideanLin z₀ = -xE := by
        ext i
        change (M.1 *ᵥ (-(M⁻¹.1 *ᵥ x))) i = -x i
        rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec]
        simp
      rw [hMz₀, add_neg_cancel, smul_zero]
    have hTz₀' : WithLp.toLp 2 ((1 + ⟪WithLp.toLp 2 ξ, z₀⟫)⁻¹ • (x + M.1 *ᵥ z₀.ofLp)) = 0 := by
      simpa [xE, ξE, Matrix.toEuclideanLin, Matrix.toLpLin_apply] using hTz₀
    let f : EuclideanSpace ℝ (Fin n) → ℙ ℝ (Fin (n + 1) → ℝ) :=
      fun w ↦ (Matrix.ProjGenLinGroup.mk g)⁻¹ • affineEmbed n w
    have hf_cont : Continuous f := by
      let ginv : GL (Fin (n + 1)) ℝ := g⁻¹
      have hf_eq : f = fun w ↦ ginv • affineEmbed n w := funext fun w ↦ by
        have hmk_inv : (Matrix.ProjGenLinGroup.mk g)⁻¹ = Matrix.ProjGenLinGroup.mk g⁻¹ :=
          (Matrix.ProjGenLinGroup.mk.map_inv g).symm
        simp only [f, ginv, hmk_inv]
        rfl
      rw [hf_eq]
      have hins : Continuous (fun w : EuclideanSpace ℝ (Fin n) ↦
          Fin.insertNth (α := fun _ ↦ ℝ) 0 1 w.ofLp) :=
        continuous_pi fun i ↦ Fin.cases continuous_const
          (fun j ↦ (continuous_apply j).comp (PiLp.continuous_ofLp 2 _)) i
      have hact : Continuous (fun w : EuclideanSpace ℝ (Fin n) ↦
          ginv.1 *ᵥ Fin.insertNth (α := fun _ ↦ ℝ) 0 1 w.ofLp) :=
        continuous_pi fun i ↦ continuous_finsetSum Finset.univ fun j _ ↦
          continuous_const.mul ((continuous_apply j).comp hins)
      exact (Projectivization.continuous_mk hact fun w ↦ by
        have hne0 : Fin.insertNth (α := fun _ ↦ ℝ) 0 1 w.ofLp ≠ 0 :=
          Fin.insertNth_one_ne_zero 0 w.ofLp
        intro h0
        exact hne0 (by
          calc Fin.insertNth (α := fun _ ↦ ℝ) 0 1 w.ofLp
              = ginv⁻¹.1 *ᵥ (ginv.1 *ᵥ Fin.insertNth (α := fun _ ↦ ℝ) 0 1 w.ofLp) := by
                simp [Matrix.mulVec_mulVec]
            _ = 0 := by rw [h0, Matrix.mulVec_zero])).congr fun w ↦ by
        rw [affineEmbed_def, Projectivization.affineChart_symm_apply, Projectivization.smul_mk]
        rfl
    have hf0 : f 0 = affineEmbed n z₀ := by
      have h0_eq : affineEmbed n 0 = Matrix.ProjGenLinGroup.mk g • affineEmbed n z₀ := by
        change affineEmbed n 0 = Matrix.ProjGenLinGroup.mk
          (Matrix.GeneralLinearGroup.mkOfDetNeZero
            (Matrix.ProjGenLinGroup.blockMat (1 : ℝ) M.1 x ξ) hdet) •
            affineEmbed n z₀
        rw [mk_blockMat_smul_affineEmbed M.1 x ξ hdet z₀ (hne z₀ (interior_subset hz₀_int)),
          hTz₀']
      rw [show f 0 = (Matrix.ProjGenLinGroup.mk g)⁻¹ • affineEmbed n 0 from rfl, h0_eq,
        inv_smul_smul]
    have hU_open : IsOpen (affineEmbed n '' interior (K : Set _)) := by
      have himg_eq_pre : affineEmbed n '' interior (K : Set _) =
          Projectivization.affineOpen (K := ℝ) (0 : Fin (n + 1)) ∩
            (fun p ↦ affineChartInv n p) ⁻¹' interior (K : Set _) := by
        ext p
        constructor
        · rintro ⟨z, hz, rfl⟩
          refine ⟨affineEmbed_mem_affineOpen n z, ?_⟩
          simpa using hz
        · rintro ⟨hp, hz⟩
          exact ⟨affineChartInv n p, hz, affineEmbed_affineChartInv hp⟩
      rw [himg_eq_pre]
      exact (continuousOn_affineChartInv n).isOpen_inter_preimage
        (Projectivization.isOpen_affineOpen 0) isOpen_interior
    have hpre_nhds :
        f ⁻¹' (affineEmbed n '' interior (K : Set _)) ∈ 𝓝 (0 : EuclideanSpace ℝ (Fin n)) :=
      (hU_open.preimage hf_cont).mem_nhds (by rw [mem_preimage, hf0]; exact ⟨z₀, hz₀_int, rfl⟩)
    have hsub : f ⁻¹' (affineEmbed n '' interior (K : Set _)) ⊆
        projectiveImage (Matrix.ProjGenLinGroup.mk g) (K : Set _) := by
      rintro w ⟨z, hz, hzw⟩
      have hsm : affineEmbed n w = Matrix.ProjGenLinGroup.mk g • affineEmbed n z := by
        have h := congrArg (fun p ↦ Matrix.ProjGenLinGroup.mk g • p) hzw
        dsimp only [f] at h
        rw [smul_inv_smul] at h
        exact h.symm
      refine ⟨_, ⟨_, ⟨z, interior_subset hz, rfl⟩, rfl⟩, ?_⟩
      change affineChartInv n (Matrix.ProjGenLinGroup.mk g • affineEmbed n z) = w
      rw [← hsm, affineChartInv_affineEmbed]
    exact mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset hpre_nhds hsub)
  exact ⟨himg_open, hcpt, hconv, hint0⟩

/-- **Proposition `prop:def` (Domain Preservation for Projective Transformations)**:
For any $0 < r_1 < r_2$, there exists an open neighborhood $\mathcal{U}$ of the identity
$1 \in \mathrm{PGL}_{n+1}(\mathbb{R})$ such that for every $K \in \mathcal{V}(r_1, r_2)$ and
every $\pi \in \mathcal{U}$, we have $\pi(F(K)) \subseteq \mathbb{R}\mathbb{P}^n \setminus H_0$
and $F^{-1}(\pi(F(K)))$ is a convex body containing $0$ in its interior. -/
theorem exists_nhds_proj_preserves_convexBody (n : ℕ) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁)
    (hr : r₁ < r₂) :
    ∃ 𝒰 : Set PGL(Fin (n + 1), ℝ), IsOpen 𝒰 ∧ (1 : PGL(Fin (n + 1), ℝ)) ∈ 𝒰 ∧
      ∀ K ∈ ballBracketBodies n r₁ r₂, ∀ π ∈ 𝒰,
        ((fun p ↦ π • p) '' (affineEmbed n '' (K : Set _)) ⊆
          Projectivization.affineOpen (K := ℝ) (0 : Fin (n + 1))) ∧
        ∃ L : ConvexBody (EuclideanSpace ℝ (Fin n)),
          (L : Set _) = projectiveImage π (K : Set _) ∧
          (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (L : Set _) := by
  have hr₂ : 0 < r₂ := hr₁.trans hr
  refine ⟨projBodyNeighbourhood n r₁ r₂, isOpen_projBodyNeighbourhood n r₁ r₂,
    one_mem_projBodyNeighbourhood n hr₁ hr₂, fun K hK π hπ ↦ ?_⟩
  obtain ⟨hopen, hcpt, hconv, hint0⟩ :=
    projectiveImage_isOriginConvexBody_of_mem_projBodyNeighbourhood hr₁ hr₂ hK hπ
  refine ⟨hopen, ⟨⟨projectiveImage π (K : Set _), hconv, hcpt, ⟨0, interior_subset hint0⟩⟩,
    rfl, hint0⟩⟩

end DomainPreservation

/-! ### 4. Reparameterization and volume product factorization (`prop:proj`) -/

section Factorization

/-- The three-factor block parameterization
$\Psi : \mathrm{GL}_n(\mathbb{R}) \times \mathbb{R}^n \times \mathbb{R}^n \to
\mathrm{PGL}_{n+1}(\mathbb{R})$ using `EuclideanSpace ℝ (Fin n)` factors, sending
$(N, x, \xi) \mapsto \mathrm{projBlockParam}\,n\,\mathbb{R}\,(N, x.\mathrm{ofLp},
\xi.\mathrm{ofLp})$. -/
noncomputable def projBlockEuclid (n : ℕ)
    (p : GL (Fin n) ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    PGL(Fin (n + 1), ℝ) :=
  Matrix.ProjGenLinGroup.projBlockParam n ℝ (p.1, p.2.1.ofLp, p.2.2.ofLp)

/-- Definitional unfolding of `Papers.«arxiv-2303.17794».projBlockEuclid`. -/
theorem projBlockEuclid_def (n : ℕ)
    (p : GL (Fin n) ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    projBlockEuclid n p =
      Matrix.ProjGenLinGroup.projBlockParam n ℝ (p.1, p.2.1.ofLp, p.2.2.ofLp) := rfl

/-- Evaluating `projBlockEuclid n` at `(1, 0, 0)` gives the identity in `PGL(Fin (n + 1), ℝ)`. -/
@[simp]
theorem projBlockEuclid_one_zero_zero (n : ℕ) :
    projBlockEuclid n (1, 0, 0) = 1 := by
  simp [projBlockEuclid_def]

/-- Every value of `projBlockEuclid n` lies in the top-left affine cell
`Matrix.ProjGenLinGroup.topLeftNeZeroSet n ℝ`. -/
theorem projBlockEuclid_mem_topLeftNeZeroSet (n : ℕ)
    (p : GL (Fin n) ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    projBlockEuclid n p ∈ Matrix.ProjGenLinGroup.topLeftNeZeroSet n ℝ :=
  Matrix.ProjGenLinGroup.projBlockParam_mem_topLeftNeZeroSet (p.1, p.2.1.ofLp, p.2.2.ofLp)

section EuclidDiffeomorph

open scoped Matrix.Norms.Operator
attribute [local instance] NormedAddCommGroup.toSeminormedAddCommGroup
attribute [local instance] Matrix.linftyOpTopologicalSpace

/-- Global $C^r$ (including analytic $r = \omega$ and smooth $r = \infty$) diffeomorphism between
$\mathrm{GL}_n(\mathbb{R}) \times \mathbb{R}^n \times \mathbb{R}^n$ and the top-left affine open
submanifold `Matrix.ProjGenLinGroup.topLeftNeZeroOpen n ℝ` of $\mathrm{PGL}_{n+1}(\mathbb{R})$. -/
noncomputable def projBlockEuclidDiffeomorph (n : ℕ) (r : ℕ∞ω) :
    (GL (Fin n) ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
      ≃ₘ^r⟮𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ).prod
          (𝓘(ℝ, EuclideanSpace ℝ (Fin n)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n))),
        𝓘(ℝ, Fin (n * n + 2 * n) → ℝ)⟯
      Matrix.ProjGenLinGroup.topLeftNeZeroOpen n ℝ :=
  let eLp : EuclideanSpace ℝ (Fin n) ≃L[ℝ] (Fin n → ℝ) :=
    PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)
  let dLp : EuclideanSpace ℝ (Fin n) ≃ₘ^r⟮𝓘(ℝ, EuclideanSpace ℝ (Fin n)), 𝓘(ℝ, Fin n → ℝ)⟯
      (Fin n → ℝ) :=
    { toEquiv := eLp.toLinearEquiv.toEquiv
      contMDiff_toFun := eLp.contDiff.contMDiff
      contMDiff_invFun := eLp.symm.contDiff.contMDiff }
  let dPair : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
      ≃ₘ^r⟮𝓘(ℝ, EuclideanSpace ℝ (Fin n)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n)),
        𝓘(ℝ, Fin n → ℝ).prod 𝓘(ℝ, Fin n → ℝ)⟯
      ((Fin n → ℝ) × (Fin n → ℝ)) :=
    { toEquiv := dLp.toEquiv.prodCongr dLp.toEquiv
      contMDiff_toFun :=
        (dLp.contMDiff.comp contMDiff_fst).prodMk (dLp.contMDiff.comp contMDiff_snd)
      contMDiff_invFun :=
        (dLp.symm.contMDiff.comp contMDiff_fst).prodMk (dLp.symm.contMDiff.comp contMDiff_snd) }
  let dId : GL (Fin n) ℝ
      ≃ₘ^r⟮𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ), 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ)⟯
      GL (Fin n) ℝ :=
    Diffeomorph.refl 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) (GL (Fin n) ℝ) r
  let dProd : (GL (Fin n) ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
      ≃ₘ^r⟮𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ).prod
          (𝓘(ℝ, EuclideanSpace ℝ (Fin n)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n))),
        𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ).prod
          (𝓘(ℝ, Fin n → ℝ).prod 𝓘(ℝ, Fin n → ℝ))⟯
      (GL (Fin n) ℝ × (Fin n → ℝ) × (Fin n → ℝ)) :=
    { toEquiv := dId.toEquiv.prodCongr dPair.toEquiv
      contMDiff_toFun := (dId.contMDiff.comp contMDiff_fst).prodMk
        (dPair.contMDiff.comp contMDiff_snd)
      contMDiff_invFun := (dId.symm.contMDiff.comp contMDiff_fst).prodMk
        (dPair.symm.contMDiff.comp contMDiff_snd) }
  dProd.trans (Matrix.ProjGenLinGroup.projBlockParamDiffeomorph n ℝ r)

/-- The forward coercion of `projBlockEuclidDiffeomorph` into `PGL(Fin (n + 1), ℝ)` is
`projBlockEuclid`. -/
@[simp]
theorem coe_projBlockEuclidDiffeomorph (n : ℕ) (r : ℕ∞ω)
    (p : GL (Fin n) ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    (projBlockEuclidDiffeomorph n r p : PGL(Fin (n + 1), ℝ)) = projBlockEuclid n p := by
  dsimp [projBlockEuclidDiffeomorph]
  rw [Matrix.ProjGenLinGroup.coe_projBlockParamDiffeomorph]
  rfl

end EuclidDiffeomorph

private lemma projBlockParam_smul_affineEmbed_formula {n : ℕ} (N : GL (Fin n) ℝ)
    (x ξ z : EuclideanSpace ℝ (Fin n)) (hz : 1 + ⟪ξ, z⟫ ≠ 0) :
    Matrix.ProjGenLinGroup.projBlockParam n ℝ (N, x.ofLp, ξ.ofLp) • affineEmbed n z =
      affineEmbed n (N.1.toEuclideanLin (x + polarShiftMap ξ z)) := by
  have hg : (Matrix.ProjGenLinGroup.blockDiagGL N *
      Matrix.ProjGenLinGroup.lowerUnipotentGL x.ofLp *
      Matrix.ProjGenLinGroup.upperUnipotentGL ξ.ofLp).1 =
      Matrix.ProjGenLinGroup.blockMat 1 (N.1 * (1 + Matrix.vecMulVec x.ofLp ξ.ofLp))
        (N.1 *ᵥ x.ofLp) ξ.ofLp :=
    Matrix.ProjGenLinGroup.val_blockDiagGL_mul_lowerUnipotentGL_mul_upperUnipotentGL
      N x.ofLp ξ.ofLp
  have hsm := Matrix.ProjGenLinGroup.mk_smul_affineChart_zero_symm hg z.ofLp
  rw [← affineEmbed_def] at hsm
  have hdot : dotProduct ξ.ofLp z.ofLp = ⟪ξ, z⟫ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct_comm]
  have hvec : (N.1 *ᵥ x.ofLp + (N.1 * (1 + Matrix.vecMulVec x.ofLp ξ.ofLp)) *ᵥ z.ofLp) =
      (1 + ⟪ξ, z⟫) • (N.1.toEuclideanLin (x + polarShiftMap ξ z)).ofLp := by
    have hmul_z : (N.1 * (1 + Matrix.vecMulVec x.ofLp ξ.ofLp)) *ᵥ z.ofLp =
        (dotProduct ξ.ofLp z.ofLp) • (N.1 *ᵥ x.ofLp) + N.1 *ᵥ z.ofLp := by
      rw [Matrix.mul_add, Matrix.mul_one, Matrix.ProjGenLinGroup.mul_vecMulVec,
        Matrix.add_mulVec, Matrix.vecMulVec_mulVec]
      simp [op_smul_eq_smul, add_comm]
    have hlin : (N.1.toEuclideanLin (x + polarShiftMap ξ z)).ofLp =
        N.1 *ᵥ x.ofLp + (1 + ⟪ξ, z⟫)⁻¹ • (N.1 *ᵥ z.ofLp) := by
      rw [map_add, polarShiftMap_def, map_smul]
      rfl
    rw [hlin, smul_add]
    change N.1 *ᵥ x.ofLp + (N.1 * (1 + Matrix.vecMulVec x.ofLp ξ.ofLp)) *ᵥ z.ofLp =
      (1 + ⟪ξ, z⟫) • (N.1 *ᵥ x.ofLp) + (1 + ⟪ξ, z⟫) • ((1 + ⟪ξ, z⟫)⁻¹ • (N.1 *ᵥ z.ofLp))
    rw [smul_smul, mul_inv_cancel₀ hz, one_smul, hmul_z, hdot, add_smul, one_smul]
    abel
  have hcons : Fin.cons (α := fun _ ↦ ℝ) (1 + dotProduct ξ.ofLp z.ofLp)
      (N.1 *ᵥ x.ofLp + (N.1 * (1 + Matrix.vecMulVec x.ofLp ξ.ofLp)) *ᵥ z.ofLp) =
      (1 + ⟪ξ, z⟫) • Fin.insertNth 0 1 (N.1.toEuclideanLin (x + polarShiftMap ξ z)).ofLp := by
    ext i
    refine Fin.cases ?_ (fun i' ↦ ?_) i
    · simp [hdot]
    · simp only [Fin.cons_succ, Pi.smul_apply, Fin.insertNth_zero', smul_eq_mul]
      rw [hvec, Pi.smul_apply, smul_eq_mul]
  rw [Matrix.ProjGenLinGroup.projBlockParam_def, hsm, affineEmbed_def,
    Projectivization.affineChart_symm_apply, Projectivization.mk_eq_mk_iff]
  refine ⟨Units.mk0 (1 + ⟪ξ, z⟫) hz, ?_⟩
  rw [Units.smul_def, Units.val_mk0, hcons]

/-- Exact affine-polarity formula for the three-factor projective image:
for an origin-interior convex body $K$ and $(N, x, \xi)$ with $-\xi \in \mathrm{int}(K^\circ)$,
$F^{-1}\bigl(\Psi(N, x, \xi)(F(K))\bigr) = N\bigl(x + (\xi + K^\circ)^\circ\bigr)$. -/
theorem projectiveImage_projBlockParam_eq_linear_vadd_polar {n : ℕ}
    (K : ConvexBody (EuclideanSpace ℝ (Fin n)))
    (hK : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set _))
    (N : GL (Fin n) ℝ) (x ξ : EuclideanSpace ℝ (Fin n))
    (hξ : -ξ ∈ interior (InnerProductSpace.oneSidedPolar (K : Set _))) :
    projectiveImage (Matrix.ProjGenLinGroup.projBlockParam n ℝ (N, x.ofLp, ξ.ofLp)) (K : Set _) =
      (N.1.toEuclideanLin) '' (x +ᵥ InnerProductSpace.oneSidedPolar
        (ξ +ᵥ InnerProductSpace.oneSidedPolar (K : Set _))) := by
  have hKpol : (0 : EuclideanSpace ℝ (Fin n)) ∈
      interior ((K.polarBody hK : ConvexBody (EuclideanSpace ℝ (Fin n))) : Set _) :=
    K.zero_mem_interior_polarBody hK
  have hpos : ∀ z ∈ (K : Set _), 0 < 1 + ⟪ξ, z⟫ := by
    have h := (neg_mem_interior_iff_forall_one_add_inner_pos hKpol ξ).mp
      (by simpa [ConvexBody.coe_polarBody] using hξ)
    intro z hz
    refine h z ?_
    change z ∈ InnerProductSpace.oneSidedPolar (K.polarBody hK : Set _)
    rwa [K.oneSidedPolar_polarBody hK]
  have hne : ∀ z ∈ (K : Set _), 1 + ⟪ξ, z⟫ ≠ 0 := fun z hz ↦ (hpos z hz).ne'
  have hpol : polarShiftMap ξ '' (K : Set _) =
      InnerProductSpace.oneSidedPolar (ξ +ᵥ InnerProductSpace.oneSidedPolar (K : Set _)) :=
    polarShiftMap_image_coe hK hξ
  ext w
  simp only [projectiveImage_def, mem_image, exists_exists_and_eq_and]
  constructor
  · rintro ⟨z, hzK, hw⟩
    rw [projBlockParam_smul_affineEmbed_formula N x ξ z (hne z hzK),
      affineChartInv_affineEmbed] at hw
    refine ⟨x + polarShiftMap ξ z, ?_, hw⟩
    rw [← hpol]
    exact ⟨polarShiftMap ξ z, ⟨z, hzK, rfl⟩, rfl⟩
  · rintro ⟨u, hu, rfl⟩
    rw [mem_vadd_set_iff_neg_vadd_mem, ← hpol] at hu
    obtain ⟨z, hzK, hz_eq⟩ := hu
    refine ⟨z, hzK, ?_⟩
    rw [projBlockParam_smul_affineEmbed_formula N x ξ z (hne z hzK),
      affineChartInv_affineEmbed]
    congr 1
    rw [hz_eq]
    change x + (-x + u) = u
    abel

/-- Exact volume product factorization identity for the three-factor projective parameterization:
$P\bigl(F^{-1}(\Psi(N, x, \xi)(F(K)))\bigr) = P\bigl(x + (\xi + K^\circ)^\circ\bigr)$
whenever $0 \in \mathrm{int}(K)$ and $-\xi \in \mathrm{int}(K^\circ)$. -/
theorem volumeProduct_projectiveImage_projBlockParam {n : ℕ}
    (K : ConvexBody (EuclideanSpace ℝ (Fin n)))
    (hK : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set _))
    (N : GL (Fin n) ℝ) (x ξ : EuclideanSpace ℝ (Fin n))
    (hξ : -ξ ∈ interior (InnerProductSpace.oneSidedPolar (K : Set _))) :
    Convex.polarVolumeProduct
        (projectiveImage (Matrix.ProjGenLinGroup.projBlockParam n ℝ (N, x.ofLp, ξ.ofLp))
          (K : Set _)) =
      Convex.polarVolumeProduct
        (x +ᵥ InnerProductSpace.oneSidedPolar
          (ξ +ᵥ InnerProductSpace.oneSidedPolar (K : Set (EuclideanSpace ℝ (Fin n))))) := by
  rw [projectiveImage_projBlockParam_eq_linear_vadd_polar K hK N x ξ hξ]
  have himg_eq : (N.1.toEuclideanLin) '' (x +ᵥ InnerProductSpace.oneSidedPolar
        (ξ +ᵥ InnerProductSpace.oneSidedPolar (K : Set _))) =
      (linearEquiv_of_gl N) '' (x +ᵥ InnerProductSpace.oneSidedPolar
        (ξ +ᵥ InnerProductSpace.oneSidedPolar (K : Set _))) := by
    ext w
    simp [linearEquiv_of_gl_apply]
  rw [himg_eq]
  exact Convex.polarVolumeProduct_image_linearEquiv (linearEquiv_of_gl N) _

section FactorizationTheorem

open scoped Matrix.Norms.Operator
attribute [local instance] NormedAddCommGroup.toSeminormedAddCommGroup
attribute [local instance] Matrix.linftyOpTopologicalSpace

/-- **Proposition `prop:proj` (Volume Product Factorization Through Shifted Polar Functional)**:
For any $0 < r_1 < r_2$ and the identity neighborhood
$\mathcal{U} = \mathrm{projBodyNeighbourhood}\,n\,r_1\,r_2$ from `prop:def`, there exist an open
neighborhood $\mathcal{W}$ of $(I_n, 0, 0)$ in
$\mathrm{GL}_n(\mathbb{R}) \times \mathbb{R}^n \times \mathbb{R}^n$ (in fact
$\mathcal{W} = \mathrm{univ}$) and a map $\Psi$ (`projBlockEuclid n`) sending
$(I_n, 0, 0) \mapsto 1$ such that $\Psi$ restricts to a $C^\infty$ diffeomorphism from
$\mathcal{W}$ onto an open subset of $\mathrm{PGL}_{n+1}(\mathbb{R})$
(`Matrix.ProjGenLinGroup.topLeftNeZeroOpen n ℝ`) and for every $K \in \mathcal{V}(r_1, r_2)$ and
every $(M, x, \xi) \in \mathcal{W} \cap \Psi^{-1}(\mathcal{U})$,
$$P\bigl(F^{-1} \circ \Psi(M, x, \xi) \circ F(K)\bigr) = P\bigl(x + (\xi + K^\circ)^\circ\bigr).$$
-/
theorem exists_diffeomorph_volumeProduct_factorization (n : ℕ) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁)
    (hr : r₁ < r₂) :
    let 𝒰 := projBodyNeighbourhood n r₁ r₂
    ∃ (𝒲 : Set (GL (Fin n) ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))
      (Ψ : GL (Fin n) ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
        PGL(Fin (n + 1), ℝ)),
      IsOpen 𝒲 ∧
      ((1 : GL (Fin n) ℝ), (0 : EuclideanSpace ℝ (Fin n)), (0 : EuclideanSpace ℝ (Fin n))) ∈ 𝒲 ∧
      Ψ (1, 0, 0) = 1 ∧
      𝒲 = univ ∧
      ∃ (V : TopologicalSpace.Opens PGL(Fin (n + 1), ℝ))
        (φ : (GL (Fin n) ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
          ≃ₘ^∞⟮𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ).prod
              (𝓘(ℝ, EuclideanSpace ℝ (Fin n)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n))),
            𝓘(ℝ, Fin (n * n + 2 * n) → ℝ)⟯ V),
        (∀ p, (φ p : PGL(Fin (n + 1), ℝ)) = Ψ p) ∧
        ∀ K ∈ ballBracketBodies n r₁ r₂,
          ∀ p ∈ 𝒲 ∩ Ψ ⁻¹' 𝒰,
            Convex.polarVolumeProduct (projectiveImage (Ψ p) (K : Set _)) =
              Convex.polarVolumeProduct
                (p.2.1 +ᵥ InnerProductSpace.oneSidedPolar
                  (p.2.2 +ᵥ InnerProductSpace.oneSidedPolar
                    (K : Set (EuclideanSpace ℝ (Fin n))))) := by
  have hr₂ : 0 < r₂ := hr₁.trans hr
  refine ⟨univ, projBlockEuclid n, isOpen_univ, mem_univ _, projBlockEuclid_one_zero_zero n,
    rfl, Matrix.ProjGenLinGroup.topLeftNeZeroOpen n ℝ, projBlockEuclidDiffeomorph n ∞,
    fun p ↦ coe_projBlockEuclidDiffeomorph n ∞ p, fun K hK ⟨M, x, ξ⟩ ⟨_, hmem⟩ ↦ ?_⟩
  have hK0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set _) :=
    zero_mem_interior_of_mem_ballBracketBodies hr₁ hK
  have hmem' : projBlockEuclid n (M, x, ξ) ∈ projBodyNeighbourhood n r₁ r₂ := hmem
  rw [mem_projBodyNeighbourhood_iff_invBlock] at hmem'
  obtain ⟨q, hq, hMdet, hξ, _⟩ := hmem'
  have hq_eq : q = ⟨projBlockEuclid n (M, x, ξ), projBlockEuclid_mem_topLeftNeZeroSet n _⟩ :=
    Subtype.ext hq
  have hp_eq : (Matrix.ProjGenLinGroup.projBlockParamDiffeomorph n ℝ ω).symm q =
      (M, x.ofLp, ξ.ofLp) := by
    rw [hq_eq]
    have hq_param : (⟨projBlockEuclid n (M, x, ξ),
        projBlockEuclid_mem_topLeftNeZeroSet n (M, x, ξ)⟩ :
          Matrix.ProjGenLinGroup.topLeftNeZeroOpen n ℝ) =
        Matrix.ProjGenLinGroup.projBlockParamDiffeomorph n ℝ ω (M, x.ofLp, ξ.ofLp) := by
      apply Subtype.ext
      exact (Matrix.ProjGenLinGroup.coe_projBlockParamDiffeomorph ω (M, x.ofLp, ξ.ofLp)).symm
    rw [hq_param]
    exact (Matrix.ProjGenLinGroup.projBlockParamDiffeomorph n ℝ ω).left_inv _
  rw [hp_eq] at hξ
  have hξ_norm : ‖ξ‖ < r₂⁻¹ := by
    simpa [WithLp.toLp_ofLp] using hξ
  have hnegξ_int : -ξ ∈ interior (InnerProductSpace.oneSidedPolar (K : Set _)) := by
    have hball_polar : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r₂⁻¹ ⊆
        InnerProductSpace.oneSidedPolar (K : Set _) := by
      rw [← InnerProductSpace.oneSidedPolar_closedBall hr₂]
      exact InnerProductSpace.oneSidedPolar_antitone (hK.2.trans Metric.ball_subset_closedBall)
    refine interior_mono hball_polar ?_
    rw [interior_closedBall (0 : EuclideanSpace ℝ (Fin n)) (inv_pos.mpr hr₂).ne',
      mem_ball_zero_iff, norm_neg]
    exact hξ_norm
  exact volumeProduct_projectiveImage_projBlockParam K hK0 M x ξ hnegξ_int

end FactorizationTheorem

end Factorization


end Papers.arxiv_2303_17794
