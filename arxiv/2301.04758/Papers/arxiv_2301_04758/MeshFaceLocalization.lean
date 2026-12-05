module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Olivier, Terry S. Haut, "High-Order
   Mixed Finite Element Variable Eddington Factor Methods", arXiv:2301.04758,
   https://arxiv.org/abs/2301.04758. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_04758.RectMeshGreen

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.MeasureTheory.Function.LpSeminorm.AddMeasure

/-!
# Mesh Integration by Parts and Interior-Face Bump Localization

This module proves integrability of cellwise-`C¹` vector and tensor fields, their row-divergences,
and broken contractions on a 2D rectangular mesh (`CellwiseC1Vec.memLp_two`,
`CellwiseC1Tensor.memLp_top`, `CellwiseC1Tensor.memLp_two_tensorDiv`,
`memLp_two_brokenGradContract`), telescopes the elementwise tensor Green's identity into the
mesh-wide integration-by-parts identity (`mesh_tensor_ibp`), and establishes the smooth-bump
face-localization fundamental lemma (`hasZeroTensorJump_of_interiorFaceJumpIntegral_eq_zero`) from
Samuel Olivier and Terry S. Haut, *High-Order Mixed Finite Element Variable Eddington Factor
Methods* (`arXiv:2301.04758`, Section 5.1).

## Main declarations

* `Papers.arxiv_2301_04758.RectMesh.CellwiseC1Vec.memLp_two`
* `Papers.arxiv_2301_04758.RectMesh.CellwiseC1Tensor.memLp_top`
* `Papers.arxiv_2301_04758.RectMesh.CellwiseC1Tensor.memLp_two_tensorDiv`
* `Papers.arxiv_2301_04758.RectMesh.memLp_two_brokenGradContract`
* `Papers.arxiv_2301_04758.RectMesh.mesh_tensor_ibp`
* `Papers.arxiv_2301_04758.RectMesh.hasZeroTensorJump_of_interiorFaceJumpIntegral_eq_zero`

## Source correspondence

* `doc.tex` (`arXiv:2301.04758`), Section 5.1 (lines 549–590,
  Proposition 2 , Eq. line 573): $L^\infty$ and $L^2$ regularity of cellwise-$C^1$
  tensors and their divergences, telescoping cellwise tensor Green's identities into two-sided
  interior-face jump integrals (`mesh_tensor_ibp`), and localizing vanishing face-jump integrals
  with compactly supported smooth test functions.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2301_04758

namespace RectMesh

open MeasureTheory Set TopologicalSpace Filter Topology Metric
open scoped ContDiff Distributions Gradient InnerProductSpace Matrix

private lemma continuousOn_sum_fin2 {α : Type*} [TopologicalSpace α] {s : Set α}
    (f : Fin 2 → α → ℝ) (hf : ∀ i, ContinuousOn (f i) s) :
    ContinuousOn (fun x ↦ ∑ i : Fin 2, f i x) s := by
  simp_rw [Fin.sum_univ_two]; exact (hf 0).add (hf 1)

/-! ### Telescoping mesh boundary sum and global integration by parts -/

private theorem sum_diff_eq_sum_interior_jumps {n : ℕ} (hn : 0 < n)
    (L R : Fin n → ℝ) (hL0 : L ⟨0, hn⟩ = 0) (hRn : R ⟨n - 1, Nat.sub_lt hn one_pos⟩ = 0) :
    (∑ k : Fin n, (R k - L k)) =
      ∑ k : Fin (n - 1), (R ⟨k.val, by omega⟩ - L ⟨k.val + 1, by omega⟩) := by
  rcases n with _ | m
  · exact absurd hn (lt_irrefl 0)
  · simp only [Nat.add_sub_cancel] at hRn ⊢
    rw [Finset.sum_sub_distrib, Fin.sum_univ_castSucc, Fin.sum_univ_succ (f := L)]
    have h0 : (0 : Fin (m + 1)) = ⟨0, hn⟩ := rfl
    have hlast : Fin.last m = ⟨m, Nat.lt_succ_self m⟩ := rfl
    rw [h0, hL0, zero_add, hlast, hRn, add_zero, ← Finset.sum_sub_distrib]; rfl

private theorem testFunction_eq_zero_on_outer_boundary (ℳ : RectMesh) (u : 𝓓(ℳ.domain, ℝ)) :
    (∀ y, u (mkPlane (ℳ.xNode 0) y) = 0) ∧
    (∀ y, u (mkPlane (ℳ.xNode (Fin.last ℳ.nx)) y) = 0) ∧
    (∀ x, u (mkPlane x (ℳ.yNode 0)) = 0) ∧
    (∀ x, u (mkPlane x (ℳ.yNode (Fin.last ℳ.ny))) = 0) :=
  ⟨fun _ ↦ u.zero_on_compl fun h ↦ lt_irrefl _ h.1.1,
   fun _ ↦ u.zero_on_compl fun h ↦ lt_irrefl _ h.1.2,
   fun _ ↦ u.zero_on_compl fun h ↦ lt_irrefl _ h.2.1,
   fun _ ↦ u.zero_on_compl fun h ↦ lt_irrefl _ h.2.2⟩

private lemma memLp_openRect_of_continuousOn {F : Type*} [NormedAddCommGroup F] {p : ENNReal}
    {a₀ b₀ a₁ b₁ : ℝ} {f : Plane → F} (hc : ContinuousOn f (closedRect a₀ b₀ a₁ b₁)) :
    MemLp f p (volume.restrict (openRect a₀ b₀ a₁ b₁)) := by
  have hmeas : MeasurableSet (openRect a₀ b₀ a₁ b₁) := (isOpen_openRect _ _ _ _).measurableSet
  have hlt : volume (openRect a₀ b₀ a₁ b₁) < ⊤ :=
    (measure_mono (openRect_subset_closedRect a₀ b₀ a₁ b₁)).trans_lt
      (isCompact_closedRect a₀ b₀ a₁ b₁).measure_lt_top
  have : IsFiniteMeasure (volume.restrict (openRect a₀ b₀ a₁ b₁)) :=
    isFiniteMeasure_restrict.mpr hlt.ne
  obtain ⟨C, hC⟩ := (isCompact_closedRect a₀ b₀ a₁ b₁).exists_bound_of_continuousOn hc
  refine MemLp.of_bound
    (hc.aestronglyMeasurable_of_subset_isCompact (isCompact_closedRect a₀ b₀ a₁ b₁) hmeas
      (openRect_subset_closedRect a₀ b₀ a₁ b₁)) C ?_
  filter_upwards [ae_restrict_mem hmeas] with x hx
  exact hC x (openRect_subset_closedRect a₀ b₀ a₁ b₁ hx)

/-- A cellwise-`C¹` vector field is square-integrable on `ℳ.domain`. -/
theorem CellwiseC1Vec.memLp_two {ℳ : RectMesh} {v : Plane → Plane} (hv : CellwiseC1Vec ℳ v) :
    MemLp v 2 (volume.restrict (ℳ.domain : Set Plane)) := by
  have hcell : ∀ p : Fin ℳ.nx × Fin ℳ.ny, MemLp v 2 (volume.restrict (ℳ.openCell p.1 p.2)) := by
    intro ⟨i, j⟩
    refine (memLp_openRect_of_continuousOn
      ((hv.contDiffOn i j).continuousOn.mono (hv.closedCell_subset i j))).ae_eq ?_
    exact (ae_restrict_mem (isOpen_openRect _ _ _ _).measurableSet).mono fun x hx ↦
      hv.eqOn_openCell i j hx
  rw [← Measure.restrict_congr_set ℳ.iUnion_openCell_ae_eq_domain]
  exact MemLp.restrict_of_subset_iUnion Subset.rfl hcell

private lemma classicalTensorDiv_eq_cellVal_on_openCell {ℳ : RectMesh}
    {S : Plane → Matrix (Fin 2) (Fin 2) ℝ} (hS : CellwiseC1Tensor ℳ S)
    {i : Fin ℳ.nx} {j : Fin ℳ.ny} {x : Plane} (hx : x ∈ ℳ.openCell i j) :
    classicalTensorDiv (hS.cellVal i j) x = classicalTensorDiv S x := by
  ext a; simp only [classicalTensorDiv_apply]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have heq : (fun y ↦ hS.cellVal i j y a b) =ᶠ[𝓝 x] (fun y ↦ S y a b) :=
    Filter.eventuallyEq_of_mem ((isOpen_openRect _ _ _ _).mem_nhds hx) fun y hy ↦
      congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M a b) (hS.eqOn_openCell i j hy)
  rw [heq.fderiv_eq]

private lemma continuousOn_tensorDiv_cell {ℳ : RectMesh}
    {S : Plane → Matrix (Fin 2) (Fin 2) ℝ} (hS : CellwiseC1Tensor ℳ S)
    (i : Fin ℳ.nx) (j : Fin ℳ.ny) :
    ContinuousOn (classicalTensorDiv (hS.cellVal i j)) (ℳ.closedCell i j) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp_continuousOn
    (continuousOn_pi.mpr fun a ↦ continuousOn_sum_fin2 _ fun b ↦
      (((hS.contDiffOn i j a b).continuousOn_fderiv_of_isOpen (hS.isOpen_cellOpen i j)
        le_rfl).clm_apply continuousOn_const).mono (hS.closedCell_subset i j))

/-- Every entry of a cellwise-`C¹` tensor field belongs to `L^∞(Ω)`. -/
theorem CellwiseC1Tensor.memLp_top {ℳ : RectMesh}
    {S : Plane → Matrix (Fin 2) (Fin 2) ℝ} (hS : CellwiseC1Tensor ℳ S) (a b : Fin 2) :
    MemLp (fun x ↦ S x a b) ⊤ (volume.restrict (ℳ.domain : Set Plane)) := by
  have hcell : ∀ p : Fin ℳ.nx × Fin ℳ.ny,
      MemLp (fun x ↦ S x a b) ⊤ (volume.restrict (ℳ.openCell p.1 p.2)) := by
    intro ⟨i, j⟩
    refine (memLp_openRect_of_continuousOn
      ((hS.contDiffOn i j a b).continuousOn.mono (hS.closedCell_subset i j))).ae_eq ?_
    exact (ae_restrict_mem (isOpen_openRect _ _ _ _).measurableSet).mono fun x hx ↦
      congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M a b) (hS.eqOn_openCell i j hx)
  rw [← Measure.restrict_congr_set ℳ.iUnion_openCell_ae_eq_domain]
  exact MemLp.restrict_of_subset_iUnion Subset.rfl hcell

/-- The classical row-divergence of a cellwise-`C¹` tensor field is square-integrable on `Ω`. -/
theorem CellwiseC1Tensor.memLp_two_tensorDiv {ℳ : RectMesh}
    {S : Plane → Matrix (Fin 2) (Fin 2) ℝ} (hS : CellwiseC1Tensor ℳ S) :
    MemLp (classicalTensorDiv S) 2 (volume.restrict (ℳ.domain : Set Plane)) := by
  have hcell : ∀ p : Fin ℳ.nx × Fin ℳ.ny,
      MemLp (classicalTensorDiv S) 2 (volume.restrict (ℳ.openCell p.1 p.2)) := by
    intro ⟨i, j⟩
    refine (memLp_openRect_of_continuousOn (continuousOn_tensorDiv_cell hS i j)).ae_eq ?_
    exact (ae_restrict_mem (isOpen_openRect _ _ _ _).measurableSet).mono fun x hx ↦
      classicalTensorDiv_eq_cellVal_on_openCell hS hx
  rw [← Measure.restrict_congr_set ℳ.iUnion_openCell_ae_eq_domain]
  exact MemLp.restrict_of_subset_iUnion Subset.rfl hcell

private lemma continuousOn_frobInner_cell (ℳ : RectMesh)
    {S : Plane → Matrix (Fin 2) (Fin 2) ℝ} (hS : CellwiseC1Tensor ℳ S)
    {v : Plane → Plane} (hv : CellwiseC1Vec ℳ v) (i : Fin ℳ.nx) (j : Fin ℳ.ny) :
    ContinuousOn (fun x ↦ frobInner (vecJacobian (hv.cellVal i j) x) (hS.cellVal i j x))
      (ℳ.closedCell i j) := by
  have hv_fd := (hv.contDiffOn i j).continuousOn_fderiv_of_isOpen (hv.isOpen_cellOpen i j) le_rfl
  simp_rw [frobInner_def]
  exact continuousOn_sum_fin2 _ fun a ↦ continuousOn_sum_fin2 _ fun b ↦
    (((EuclideanSpace.proj a).continuous.comp_continuousOn
      (hv_fd.clm_apply continuousOn_const)).mono (hv.closedCell_subset i j)).mul
      ((hS.contDiffOn i j a b).continuousOn.mono (hS.closedCell_subset i j))

/-- The broken tensor-gradient contraction `∇_h v : S` is square-integrable on `ℳ.domain`. -/
theorem memLp_two_brokenGradContract {ℳ : RectMesh}
    {S : Plane → Matrix (Fin 2) (Fin 2) ℝ} (hS : CellwiseC1Tensor ℳ S)
    {v : Plane → Plane} (hv : CellwiseC1Vec ℳ v) :
    MemLp (ℳ.brokenGradContract S v) 2 (volume.restrict (ℳ.domain : Set Plane)) := by
  have hcell : ∀ p : Fin ℳ.nx × Fin ℳ.ny,
      MemLp (ℳ.brokenGradContract S v) 2 (volume.restrict (ℳ.openCell p.1 p.2)) := by
    intro ⟨i, j⟩
    refine (memLp_openRect_of_continuousOn
      (ℳ.continuousOn_frobInner_cell hS hv i j)).ae_eq ?_
    refine (ae_restrict_mem (isOpen_openRect _ _ _ _).measurableSet).mono fun x hx ↦ ?_
    have hfd_eq : fderiv ℝ (hv.cellVal i j) x = fderiv ℝ v x :=
      Filter.EventuallyEq.fderiv_eq (Filter.eventuallyEq_of_mem
        ((isOpen_openRect _ _ _ _).mem_nhds hx) (hv.eqOn_openCell i j))
    change frobInner (vecJacobian (hv.cellVal i j) x) (hS.cellVal i j x) =
      frobInner (vecJacobian v x) (S x)
    simp only [frobInner_def, vecJacobian_apply, hfd_eq, hS.eqOn_openCell i j hx]
  rw [← Measure.restrict_congr_set ℳ.iUnion_openCell_ae_eq_domain]
  exact MemLp.restrict_of_subset_iUnion Subset.rfl hcell

private lemma continuous_mkPlane_vert (x₀ : ℝ) : Continuous (fun y : ℝ ↦ mkPlane x₀ y) := by
  simp_rw [mkPlane_def]
  exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
    (continuous_pi fun k ↦ by fin_cases k <;> [exact continuous_const; exact continuous_id])

private lemma continuous_mkPlane_horiz (y₀ : ℝ) : Continuous (fun x : ℝ ↦ mkPlane x y₀) := by
  simp_rw [mkPlane_def]
  exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
    (continuous_pi fun k ↦ by fin_cases k <;> [exact continuous_id; exact continuous_const])

private lemma continuousOn_matMulVec_cell {ℳ : RectMesh}
    {S : Plane → Matrix (Fin 2) (Fin 2) ℝ} (hS : CellwiseC1Tensor ℳ S)
    (i : Fin ℳ.nx) (j : Fin ℳ.ny) (k : Fin 2) {s : Set ℝ} {γ : ℝ → Plane}
    (hγ : Continuous γ) (hmaps : MapsTo γ s (ℳ.closedCell i j)) :
    ContinuousOn (fun t ↦ matMulVec (hS.cellVal i j (γ t)) (unitVec k)) s :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp_continuousOn
    (continuousOn_pi.mpr fun p ↦ continuousOn_sum_fin2 _ fun q ↦
      (((hS.contDiffOn i j p q).continuousOn.mono (hS.closedCell_subset i j)).comp
        hγ.continuousOn hmaps).mul continuousOn_const)

private lemma intervalIntegrable_face_trace {ℳ : RectMesh}
    {S : Plane → Matrix (Fin 2) (Fin 2) ℝ} (hS : CellwiseC1Tensor ℳ S)
    {v : Plane → Plane} (hv : CellwiseC1Vec ℳ v) (u : 𝓓(ℳ.domain, ℝ))
    (i : Fin ℳ.nx) (j : Fin ℳ.ny) (k : Fin 2) {a b : ℝ} {γ : ℝ → Plane}
    (hγ : Continuous γ) (hmaps : MapsTo γ (uIcc a b) (ℳ.closedCell i j)) :
    IntervalIntegrable (fun t ↦ ⟪hv.cellVal i j (γ t),
      matMulVec (hS.cellVal i j (γ t)) (unitVec k)⟫_ℝ * u (γ t)) volume a b := by
  have hvc := ((hv.contDiffOn i j).continuousOn.mono (hv.closedCell_subset i j)).comp
    hγ.continuousOn hmaps
  have hSc := continuousOn_matMulVec_cell hS i j k hγ hmaps
  exact ((hvc.inner hSc).mul (u.continuous.comp hγ).continuousOn).intervalIntegrable

private theorem sum_vert_flux_eq_jump (ℳ : RectMesh)
    {S : Plane → Matrix (Fin 2) (Fin 2) ℝ} (hS : CellwiseC1Tensor ℳ S)
    {v : Plane → Plane} (hv : CellwiseC1Vec ℳ v) (u : 𝓓(ℳ.domain, ℝ)) :
    (∑ i : Fin ℳ.nx, ∑ j : Fin ℳ.ny,
      ((∫ y in ℳ.yNode j.castSucc..ℳ.yNode j.succ,
          ⟪hv.cellVal i j (mkPlane (ℳ.xNode i.succ) y),
            matMulVec (hS.cellVal i j (mkPlane (ℳ.xNode i.succ) y)) (unitVec 0)⟫_ℝ *
            u (mkPlane (ℳ.xNode i.succ) y)) -
        ∫ y in ℳ.yNode j.castSucc..ℳ.yNode j.succ,
          ⟪hv.cellVal i j (mkPlane (ℳ.xNode i.castSucc) y),
            matMulVec (hS.cellVal i j (mkPlane (ℳ.xNode i.castSucc) y)) (unitVec 0)⟫_ℝ *
            u (mkPlane (ℳ.xNode i.castSucc) y))) =
      ∑ i : Fin (ℳ.nx - 1), ∑ j : Fin ℳ.ny,
        ∫ y in ℳ.yNode j.castSucc..ℳ.yNode j.succ,
          ℳ.vertTensorJump hS hv i j y * u (mkPlane (ℳ.xNode ⟨i.val + 1, by omega⟩) y) := by
  obtain ⟨hbL, hbR, -, -⟩ := ℳ.testFunction_eq_zero_on_outer_boundary u
  rw [Finset.sum_comm]; conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [sum_diff_eq_sum_interior_jumps ℳ.hnx _ _
    (by have h0 : (⟨0, ℳ.hnx⟩ : Fin ℳ.nx).castSucc = 0 := rfl; simp [h0, hbL])
    (by
      have hlast : (⟨ℳ.nx - 1, Nat.sub_lt ℳ.hnx one_pos⟩ : Fin ℳ.nx).succ = Fin.last ℳ.nx := by
        ext; change (ℳ.nx - 1) + 1 = ℳ.nx; exact Nat.sub_add_cancel ℳ.hnx
      simp [hlast, hbR])]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let iL : Fin ℳ.nx := ⟨i.val, by omega⟩; let iR : Fin ℳ.nx := ⟨i.val + 1, by omega⟩
  have hnode : iR.castSucc = iL.succ := by ext; rfl
  have hnode' : iL.succ = ⟨i.val + 1, by omega⟩ := by ext; rfl
  have hintL := intervalIntegrable_face_trace hS hv u iL j 0
    (continuous_mkPlane_vert (ℳ.xNode iL.succ)) fun y hy ↦ by
      rw [uIcc_of_le (ℳ.yNode_castSucc_lt_succ j).le] at hy
      exact ⟨⟨(ℳ.xNode_castSucc_lt_succ iL).le, le_rfl⟩, hy⟩
  have hintR := intervalIntegrable_face_trace hS hv u iR j 0
    (continuous_mkPlane_vert (ℳ.xNode iL.succ)) fun y hy ↦ by
      rw [uIcc_of_le (ℳ.yNode_castSucc_lt_succ j).le] at hy
      exact ⟨⟨hnode ▸ le_rfl, hnode ▸ (ℳ.xNode_castSucc_lt_succ iR).le⟩, hy⟩
  change (∫ y in ℳ.yNode j.castSucc..ℳ.yNode j.succ,
      ⟪hv.cellVal iL j (mkPlane (ℳ.xNode iL.succ) y),
        matMulVec (hS.cellVal iL j (mkPlane (ℳ.xNode iL.succ) y)) (unitVec 0)⟫_ℝ *
        u (mkPlane (ℳ.xNode iL.succ) y)) -
    (∫ y in ℳ.yNode j.castSucc..ℳ.yNode j.succ,
      ⟪hv.cellVal iR j (mkPlane (ℳ.xNode iR.castSucc) y),
        matMulVec (hS.cellVal iR j (mkPlane (ℳ.xNode iR.castSucc) y)) (unitVec 0)⟫_ℝ *
        u (mkPlane (ℳ.xNode iR.castSucc) y)) = _
  simp_rw [hnode]; rw [← intervalIntegral.integral_sub hintL hintR]
  refine intervalIntegral.integral_congr fun y _ ↦ ?_
  simp only [vertTensorJump_def, hnode', sub_mul]; rfl

private theorem sum_horiz_flux_eq_jump (ℳ : RectMesh)
    {S : Plane → Matrix (Fin 2) (Fin 2) ℝ} (hS : CellwiseC1Tensor ℳ S)
    {v : Plane → Plane} (hv : CellwiseC1Vec ℳ v) (u : 𝓓(ℳ.domain, ℝ)) :
    (∑ i : Fin ℳ.nx, ∑ j : Fin ℳ.ny,
      ((∫ x in ℳ.xNode i.castSucc..ℳ.xNode i.succ,
          ⟪hv.cellVal i j (mkPlane x (ℳ.yNode j.succ)),
            matMulVec (hS.cellVal i j (mkPlane x (ℳ.yNode j.succ))) (unitVec 1)⟫_ℝ *
            u (mkPlane x (ℳ.yNode j.succ))) -
        ∫ x in ℳ.xNode i.castSucc..ℳ.xNode i.succ,
          ⟪hv.cellVal i j (mkPlane x (ℳ.yNode j.castSucc)),
            matMulVec (hS.cellVal i j (mkPlane x (ℳ.yNode j.castSucc))) (unitVec 1)⟫_ℝ *
            u (mkPlane x (ℳ.yNode j.castSucc)))) =
      ∑ i : Fin ℳ.nx, ∑ j : Fin (ℳ.ny - 1),
        ∫ x in ℳ.xNode i.castSucc..ℳ.xNode i.succ,
          ℳ.horizTensorJump hS hv i j x * u (mkPlane x (ℳ.yNode ⟨j.val + 1, by omega⟩)) := by
  obtain ⟨-, -, hbB, hbT⟩ := ℳ.testFunction_eq_zero_on_outer_boundary u
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [sum_diff_eq_sum_interior_jumps ℳ.hny _ _
    (by have h0 : (⟨0, ℳ.hny⟩ : Fin ℳ.ny).castSucc = 0 := rfl; simp [h0, hbB])
    (by
      have hlast : (⟨ℳ.ny - 1, Nat.sub_lt ℳ.hny one_pos⟩ : Fin ℳ.ny).succ = Fin.last ℳ.ny := by
        ext; change (ℳ.ny - 1) + 1 = ℳ.ny; exact Nat.sub_add_cancel ℳ.hny
      simp [hlast, hbT])]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  let jB : Fin ℳ.ny := ⟨j.val, by omega⟩; let jT : Fin ℳ.ny := ⟨j.val + 1, by omega⟩
  have hnode : jT.castSucc = jB.succ := by ext; rfl
  have hnode' : jB.succ = ⟨j.val + 1, by omega⟩ := by ext; rfl
  have hintB := intervalIntegrable_face_trace hS hv u i jB 1
    (continuous_mkPlane_horiz (ℳ.yNode jB.succ)) fun x hx ↦ by
      rw [uIcc_of_le (ℳ.xNode_castSucc_lt_succ i).le] at hx
      exact ⟨hx, ⟨(ℳ.yNode_castSucc_lt_succ jB).le, le_rfl⟩⟩
  have hintT := intervalIntegrable_face_trace hS hv u i jT 1
    (continuous_mkPlane_horiz (ℳ.yNode jB.succ)) fun x hx ↦ by
      rw [uIcc_of_le (ℳ.xNode_castSucc_lt_succ i).le] at hx
      exact ⟨hx, ⟨hnode ▸ le_rfl, hnode ▸ (ℳ.yNode_castSucc_lt_succ jT).le⟩⟩
  change (∫ x in ℳ.xNode i.castSucc..ℳ.xNode i.succ,
      ⟪hv.cellVal i jB (mkPlane x (ℳ.yNode jB.succ)),
        matMulVec (hS.cellVal i jB (mkPlane x (ℳ.yNode jB.succ))) (unitVec 1)⟫_ℝ *
        u (mkPlane x (ℳ.yNode jB.succ))) -
    (∫ x in ℳ.xNode i.castSucc..ℳ.xNode i.succ,
      ⟪hv.cellVal i jT (mkPlane x (ℳ.yNode jT.castSucc)),
        matMulVec (hS.cellVal i jT (mkPlane x (ℳ.yNode jT.castSucc))) (unitVec 1)⟫_ℝ *
        u (mkPlane x (ℳ.yNode jT.castSucc))) = _
  simp_rw [hnode]; rw [← intervalIntegral.integral_sub hintB hintT]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  simp only [horizTensorJump_def, hnode', sub_mul]; rfl

/-- Mesh-wide tensor integration-by-parts identity on a rectangular mesh `ℳ`. -/
theorem mesh_tensor_ibp (ℳ : RectMesh)
    {S : Plane → Matrix (Fin 2) (Fin 2) ℝ} (hS : CellwiseC1Tensor ℳ S)
    {v : Plane → Plane} (hv : CellwiseC1Vec ℳ v) (u : 𝓓(ℳ.domain, ℝ)) :
    (∫ x, (u : Plane → ℝ) x * ℳ.brokenGradContract S v x) +
      (∫ x, ⟪v x, (u : Plane → ℝ) x • classicalTensorDiv S x +
        matMulVec (S x) (∇ (u : Plane → ℝ) x)⟫_ℝ) =
      ℳ.interiorFaceJumpIntegral hS hv u := by
  have hu_c1 : ContDiff ℝ 1 (u : Plane → ℝ) := u.contDiff.of_le (by simp)
  have h1_set : (∫ x, (u : Plane → ℝ) x * ℳ.brokenGradContract S v x) =
      ∫ x in (ℳ.domain : Set Plane), (u : Plane → ℝ) x * ℳ.brokenGradContract S v x :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      simp [u.zero_on_compl hx]).symm
  have h2_set :
      (∫ x, ⟪v x, (u : Plane → ℝ) x • classicalTensorDiv S x +
        matMulVec (S x) (∇ (u : Plane → ℝ) x)⟫_ℝ) =
      ∫ x in (ℳ.domain : Set Plane),
        ⟪v x, (u : Plane → ℝ) x • classicalTensorDiv S x +
          matMulVec (S x) (∇ (u : Plane → ℝ) x)⟫_ℝ :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      have hgrad0 : ∇ (u : Plane → ℝ) x = 0 := by
        simp [gradient, fderiv_of_notMem_tsupport ℝ fun h ↦ hx (u.tsupport_subset h)]
      simp [u.zero_on_compl hx, hgrad0]).symm
  have hae1 : ∀ i j, (fun x ↦ (u : Plane → ℝ) x * ℳ.brokenGradContract S v x) =ᵐ[volume.restrict
      (ℳ.closedCell i j)]
      fun x ↦ frobInner (vecJacobian (hv.cellVal i j) x) (hS.cellVal i j x) *
        (u : Plane → ℝ) x := fun i j ↦ by
    rw [← Measure.restrict_congr_set (ℳ.openCell_ae_eq_closedCell i j)]
    refine (ae_restrict_mem (isOpen_openRect _ _ _ _).measurableSet).mono fun x hx ↦ ?_
    have hfd_eq : fderiv ℝ (hv.cellVal i j) x = fderiv ℝ v x :=
      Filter.EventuallyEq.fderiv_eq (Filter.eventuallyEq_of_mem
        ((isOpen_openRect _ _ _ _).mem_nhds hx) (hv.eqOn_openCell i j))
    change (u : Plane → ℝ) x * frobInner (vecJacobian v x) (S x) =
      frobInner (vecJacobian (hv.cellVal i j) x) (hS.cellVal i j x) * (u : Plane → ℝ) x
    simp only [frobInner_def, vecJacobian_apply, hfd_eq, hS.eqOn_openCell i j hx, mul_comm]
  have hae2 : ∀ i j, (fun x ↦ ⟪v x, (u : Plane → ℝ) x • classicalTensorDiv S x +
        matMulVec (S x) (∇ (u : Plane → ℝ) x)⟫_ℝ) =ᵐ[volume.restrict (ℳ.closedCell i j)]
      fun x ↦ ⟪hv.cellVal i j x, (u : Plane → ℝ) x • classicalTensorDiv (hS.cellVal i j) x +
        matMulVec (hS.cellVal i j x) (∇ (u : Plane → ℝ) x)⟫_ℝ := fun i j ↦ by
    rw [← Measure.restrict_congr_set (ℳ.openCell_ae_eq_closedCell i j)]
    refine (ae_restrict_mem (isOpen_openRect _ _ _ _).measurableSet).mono fun x hx ↦ ?_
    dsimp only
    rw [hv.eqOn_openCell i j hx, hS.eqOn_openCell i j hx,
      classicalTensorDiv_eq_cellVal_on_openCell hS hx]
  have hint1 : ∀ i j, IntegrableOn (fun x ↦ (u : Plane → ℝ) x * ℳ.brokenGradContract S v x)
      (ℳ.closedCell i j) := fun i j ↦
    (((ℳ.continuousOn_frobInner_cell hS hv i j).mul
      u.continuous.continuousOn).integrableOn_compact
      (isCompact_closedRect _ _ _ _)).congr (hae1 i j).symm
  have hint2 : ∀ i j, IntegrableOn (fun x ↦
      ⟪v x, (u : Plane → ℝ) x • classicalTensorDiv S x +
        matMulVec (S x) (∇ (u : Plane → ℝ) x)⟫_ℝ) (ℳ.closedCell i j) := fun i j ↦ by
    have hvc := (hv.contDiffOn i j).continuousOn.mono (hv.closedCell_subset i j)
    have hgradu_c := (InnerProductSpace.toDual ℝ Plane).symm.continuous.comp
      (hu_c1.continuous_fderiv one_ne_zero)
    have hSgradu_c : ContinuousOn (fun x ↦ matMulVec (hS.cellVal i j x) (∇ (u : Plane → ℝ) x))
        (ℳ.closedCell i j) :=
      (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp_continuousOn
        (continuousOn_pi.mpr fun a ↦ continuousOn_sum_fin2 _ fun b ↦
          ((hS.contDiffOn i j a b).continuousOn.mono (hS.closedCell_subset i j)).mul
            ((EuclideanSpace.proj b).continuous.comp hgradu_c).continuousOn)
    exact ((hvc.inner ((u.continuous.continuousOn.smul (continuousOn_tensorDiv_cell hS i j)).add
      hSgradu_c)).integrableOn_compact (isCompact_closedRect _ _ _ _)).congr (hae2 i j).symm
  rw [h1_set, h2_set, ℳ.setIntegral_domain_eq_sum_closedCell hint1,
    ℳ.setIntegral_domain_eq_sum_closedCell hint2]
  simp_rw [fun i j ↦ integral_congr_ae (hae1 i j), fun i j ↦ integral_congr_ae (hae2 i j),
    ← Finset.sum_add_distrib]
  have hcell_green : ∀ i j,
      (∫ x in ℳ.closedCell i j,
          frobInner (vecJacobian (hv.cellVal i j) x) (hS.cellVal i j x) * (u : Plane → ℝ) x) +
        (∫ x in ℳ.closedCell i j,
          ⟪hv.cellVal i j x, (u : Plane → ℝ) x • classicalTensorDiv (hS.cellVal i j) x +
            matMulVec (hS.cellVal i j x) (∇ (u : Plane → ℝ) x)⟫_ℝ) =
      ((∫ y in ℳ.yNode j.castSucc..ℳ.yNode j.succ,
          ⟪hv.cellVal i j (mkPlane (ℳ.xNode i.succ) y),
            matMulVec (hS.cellVal i j (mkPlane (ℳ.xNode i.succ) y)) (unitVec 0)⟫_ℝ *
            u (mkPlane (ℳ.xNode i.succ) y)) -
        ∫ y in ℳ.yNode j.castSucc..ℳ.yNode j.succ,
          ⟪hv.cellVal i j (mkPlane (ℳ.xNode i.castSucc) y),
            matMulVec (hS.cellVal i j (mkPlane (ℳ.xNode i.castSucc) y)) (unitVec 0)⟫_ℝ *
            u (mkPlane (ℳ.xNode i.castSucc) y)) +
      ((∫ x in ℳ.xNode i.castSucc..ℳ.xNode i.succ,
          ⟪hv.cellVal i j (mkPlane x (ℳ.yNode j.succ)),
            matMulVec (hS.cellVal i j (mkPlane x (ℳ.yNode j.succ))) (unitVec 1)⟫_ℝ *
            u (mkPlane x (ℳ.yNode j.succ))) -
        ∫ x in ℳ.xNode i.castSucc..ℳ.xNode i.succ,
          ⟪hv.cellVal i j (mkPlane x (ℳ.yNode j.castSucc)),
            matMulVec (hS.cellVal i j (mkPlane x (ℳ.yNode j.castSucc))) (unitVec 1)⟫_ℝ *
            u (mkPlane x (ℳ.yNode j.castSucc))) := fun i j ↦
    tensor_greens_identity_rect
      (ℳ.xNode_castSucc_lt_succ i).le (ℳ.yNode_castSucc_lt_succ j).le
      ((hv.isOpen_cellOpen i j).inter (hS.isOpen_cellOpen i j))
      (subset_inter (hv.closedCell_subset i j) (hS.closedCell_subset i j))
      ((hv.contDiffOn i j).mono inter_subset_left)
      (fun a b ↦ (hS.contDiffOn i j a b).mono inter_subset_right) hu_c1
  simp_rw [hcell_green, Finset.sum_add_distrib]
  rw [sum_vert_flux_eq_jump ℳ hS hv u, sum_horiz_flux_eq_jump ℳ hS hv u]; rfl

/-! ### Face-localization fundamental lemma via smooth bump functions -/

private def bumpTestFunction (ℳ : RectMesh) (c : Plane) {r : ℝ} (hr : 0 < r)
    (hsub : closedBall c r ⊆ (ℳ.domain : Set Plane)) : 𝓓(ℳ.domain, ℝ) :=
  let φ : ContDiffBump c :=
    { rIn := r / 2, rOut := r, rIn_pos := half_pos hr, rIn_lt_rOut := half_lt_self hr }
  ⟨φ, φ.contDiff, φ.hasCompactSupport, by rw [φ.tsupport_eq]; exact hsub⟩

private theorem intervalIntegral_pos_of_pos_at_interior {a b y₀ δ : ℝ} (hy₀ : y₀ ∈ Ioo a b)
    (hδ : 0 < δ) {h ψ : ℝ → ℝ} (hh : ContinuousOn h (Icc a b)) (hψ : Continuous ψ)
    (hψ_nn : ∀ y, 0 ≤ ψ y) (hψ_one : ∀ y, |y - y₀| ≤ δ → ψ y = 1)
    (hpos : 0 < h y₀) (hnn : ∀ y ∈ Icc a b, ψ y = 0 ∨ 0 ≤ h y) :
    0 < ∫ y in a..b, h y * ψ y := by
  have hab : a ≤ b := (hy₀.1.trans hy₀.2).le
  obtain ⟨η, hη_pos, hη⟩ := Metric.continuousAt_iff.mp
    (hh.continuousAt (Icc_mem_nhds hy₀.1 hy₀.2)) (h y₀ / 2) (half_pos hpos)
  let r := min (min (δ / 2) (η / 2)) (min ((y₀ - a) / 2) ((b - y₀) / 2))
  have hr_pos : 0 < r := by
    have h1 : 0 < y₀ - a := sub_pos.mpr hy₀.1; have h2 : 0 < b - y₀ := sub_pos.mpr hy₀.2
    positivity
  have hsub_Icc : Icc (y₀ - r) (y₀ + r) ⊆ Icc a b := by
    intro y hy
    have hra : r ≤ (y₀ - a) / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hrb : r ≤ (b - y₀) / 2 := (min_le_right _ _).trans (min_le_right _ _)
    exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hprod_lb : ∀ y ∈ Icc (y₀ - r) (y₀ + r), h y₀ / 2 ≤ h y * ψ y := fun y hy ↦ by
    have hrδ : r ≤ δ / 2 := (min_le_left _ _).trans (min_le_left _ _)
    have hrη : r ≤ η / 2 := (min_le_left _ _).trans (min_le_right _ _)
    have hdist : |y - y₀| ≤ r := abs_sub_le_iff.mpr ⟨by linarith [hy.2], by linarith [hy.1]⟩
    have hclose := hη (by rw [Real.dist_eq]; exact hdist.trans_lt (by linarith))
    rw [Real.dist_eq, abs_lt] at hclose
    rw [hψ_one y (hdist.trans (by linarith)), mul_one]; linarith [hclose.1]
  rw [intervalIntegral.integral_of_le hab, setIntegral_congr_set (Ioc_ae_eq_Icc (μ := volume))]
  have hint_full : IntegrableOn (fun y ↦ h y * ψ y) (Icc a b) :=
    (hh.mul hψ.continuousOn).integrableOn_Icc
  have hle1 := setIntegral_mono_on (integrableOn_const (by simp))
    (hint_full.mono_set hsub_Icc) measurableSet_Icc hprod_lb
  have hle2 := setIntegral_mono_set hint_full
    ((ae_restrict_mem measurableSet_Icc).mono fun y hy ↦ by
      rcases hnn y hy with hz | hp <;> [simp [hz]; exact mul_nonneg hp (hψ_nn y)])
    (Eventually.of_forall hsub_Icc)
  have hconst : (∫ _ in Icc (y₀ - r) (y₀ + r), h y₀ / 2) = (2 * r) * (h y₀ / 2) := by
    rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc,
      ENNReal.toReal_ofReal (by linarith)]; ring
  have hpos_const : 0 < (2 * r) * (h y₀ / 2) := by positivity
  linarith

private theorem contradiction_of_face_bump_integral_zero {a b y₀ r δ : ℝ} (hy₀ : y₀ ∈ Ioo a b)
    (hδ : 0 < δ) {h ψ : ℝ → ℝ} (hh : ContinuousOn h (Icc a b)) (hψ : Continuous ψ)
    (hψ_nn : ∀ y, 0 ≤ ψ y) (hψ_one : ∀ y, |y - y₀| ≤ δ → ψ y = 1)
    (hψ_supp : ∀ y, ψ y ≠ 0 → |y - y₀| < r)
    (hclose_on_r : ∀ y, |y - y₀| < r → |h y - h y₀| < |h y₀| / 2)
    (htotal : (∫ y in a..b, h y * ψ y) = 0) (hne : h y₀ ≠ 0) : False := by
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · have hint_pos := intervalIntegral_pos_of_pos_at_interior hy₀ hδ hh.neg hψ hψ_nn hψ_one
      (neg_pos.mpr hneg) fun y _ ↦ by
        by_cases hψ0 : ψ y = 0
        · exact Or.inl hψ0
        · right
          have hcl := hclose_on_r y (hψ_supp y hψ0)
          rw [abs_lt, abs_of_neg hneg] at hcl; simp only [Pi.neg_apply]; linarith [hcl.2]
    have hneg_eq : (∫ y in a..b, (-h) y * ψ y) = -(∫ y in a..b, h y * ψ y) := by
      simp [← intervalIntegral.integral_neg]
    linarith
  · have hint_pos := intervalIntegral_pos_of_pos_at_interior hy₀ hδ hh hψ hψ_nn hψ_one
      hpos fun y _ ↦ by
        by_cases hψ0 : ψ y = 0
        · exact Or.inl hψ0
        · right
          have hcl := hclose_on_r y (hψ_supp y hψ0)
          rw [abs_lt, abs_of_pos hpos] at hcl; linarith [hcl.1]
    linarith

private theorem continuousOn_vertTensorJump (ℳ : RectMesh)
    {S : Plane → Matrix (Fin 2) (Fin 2) ℝ} (hS : CellwiseC1Tensor ℳ S)
    {v : Plane → Plane} (hv : CellwiseC1Vec ℳ v)
    (i : Fin (ℳ.nx - 1)) (j : Fin ℳ.ny) :
    ContinuousOn (ℳ.vertTensorJump hS hv i j) (Icc (ℳ.yNode j.castSucc) (ℳ.yNode j.succ)) := by
  let iL : Fin ℳ.nx := ⟨i.val, by omega⟩; let iR : Fin ℳ.nx := ⟨i.val + 1, by omega⟩
  have hnode : iR.castSucc = iL.succ := by ext; rfl
  have hmap := continuous_mkPlane_vert (ℳ.xNode iL.succ)
  have hmapsL : MapsTo (fun y ↦ mkPlane (ℳ.xNode iL.succ) y)
      (Icc (ℳ.yNode j.castSucc) (ℳ.yNode j.succ)) (ℳ.closedCell iL j) := fun y hy ↦
    ⟨⟨(ℳ.xNode_castSucc_lt_succ iL).le, le_rfl⟩, hy⟩
  have hmapsR : MapsTo (fun y ↦ mkPlane (ℳ.xNode iL.succ) y)
      (Icc (ℳ.yNode j.castSucc) (ℳ.yNode j.succ)) (ℳ.closedCell iR j) := fun y hy ↦
    ⟨⟨hnode ▸ le_rfl, hnode ▸ (ℳ.xNode_castSucc_lt_succ iR).le⟩, hy⟩
  have hvL := ((hv.contDiffOn iL j).continuousOn.mono (hv.closedCell_subset iL j)).comp
    hmap.continuousOn hmapsL
  have hvR := ((hv.contDiffOn iR j).continuousOn.mono (hv.closedCell_subset iR j)).comp
    hmap.continuousOn hmapsR
  have hScL := continuousOn_matMulVec_cell hS iL j 0 hmap hmapsL
  have hScR := continuousOn_matMulVec_cell hS iR j 0 hmap hmapsR
  exact (hvL.inner hScL).sub (hvR.inner hScR)

private theorem continuousOn_horizTensorJump (ℳ : RectMesh)
    {S : Plane → Matrix (Fin 2) (Fin 2) ℝ} (hS : CellwiseC1Tensor ℳ S)
    {v : Plane → Plane} (hv : CellwiseC1Vec ℳ v)
    (i : Fin ℳ.nx) (j : Fin (ℳ.ny - 1)) :
    ContinuousOn (ℳ.horizTensorJump hS hv i j) (Icc (ℳ.xNode i.castSucc) (ℳ.xNode i.succ)) := by
  let jB : Fin ℳ.ny := ⟨j.val, by omega⟩; let jT : Fin ℳ.ny := ⟨j.val + 1, by omega⟩
  have hnode : jT.castSucc = jB.succ := by ext; rfl
  have hmap := continuous_mkPlane_horiz (ℳ.yNode jB.succ)
  have hmapsB : MapsTo (fun x ↦ mkPlane x (ℳ.yNode jB.succ))
      (Icc (ℳ.xNode i.castSucc) (ℳ.xNode i.succ)) (ℳ.closedCell i jB) := fun x hx ↦
    ⟨hx, ⟨(ℳ.yNode_castSucc_lt_succ jB).le, le_rfl⟩⟩
  have hmapsT : MapsTo (fun x ↦ mkPlane x (ℳ.yNode jB.succ))
      (Icc (ℳ.xNode i.castSucc) (ℳ.xNode i.succ)) (ℳ.closedCell i jT) := fun x hx ↦
    ⟨hx, ⟨hnode ▸ le_rfl, hnode ▸ (ℳ.yNode_castSucc_lt_succ jT).le⟩⟩
  have hvB := ((hv.contDiffOn i jB).continuousOn.mono (hv.closedCell_subset i jB)).comp
    hmap.continuousOn hmapsB
  have hvT := ((hv.contDiffOn i jT).continuousOn.mono (hv.closedCell_subset i jT)).comp
    hmap.continuousOn hmapsT
  have hScB := continuousOn_matMulVec_cell hS i jB 1 hmap hmapsB
  have hScT := continuousOn_matMulVec_cell hS i jT 1 hmap hmapsT
  exact (hvB.inner hScB).sub (hvT.inner hScT)

private lemma coord_le_of_dist_le {p c : Plane} {r : ℝ} (hp : dist p c ≤ r) :
    |p 0 - c 0| ≤ r ∧ |p 1 - c 1| ≤ r := by
  rw [dist_eq_norm] at hp
  have h0 : |p 0 - c 0| ≤ ‖p - c‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (p - c) 0
  have h1 : |p 1 - c 1| ≤ ‖p - c‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (p - c) 1
  exact ⟨h0.trans hp, h1.trans hp⟩

private theorem vertTensorJump_eq_zero_of_integral_zero (ℳ : RectMesh)
    {S : Plane → Matrix (Fin 2) (Fin 2) ℝ} (hS : CellwiseC1Tensor ℳ S)
    {v : Plane → Plane} (hv : CellwiseC1Vec ℳ v)
    (hzero : ∀ u : 𝓓(ℳ.domain, ℝ), ℳ.interiorFaceJumpIntegral hS hv u = 0)
    (i₀ : Fin (ℳ.nx - 1)) (j₀ : Fin ℳ.ny) {y₀ : ℝ}
    (hy₀ : y₀ ∈ Ioo (ℳ.yNode j₀.castSucc) (ℳ.yNode j₀.succ)) :
    ℳ.vertTensorJump hS hv i₀ j₀ y₀ = 0 := by
  by_contra hne
  let x₀ := ℳ.xNode ⟨i₀.val + 1, by omega⟩; let c := mkPlane x₀ y₀
  let h := ℳ.vertTensorJump hS hv i₀ j₀
  have hh_cont := ℳ.continuousOn_vertTensorJump hS hv i₀ j₀
  have hx_left : ℳ.xNode ⟨i₀.val, by omega⟩ < x₀ :=
    ℳ.hx_strict (Fin.lt_def.mpr (by dsimp; omega))
  have hx_right : x₀ < ℳ.xNode ⟨i₀.val + 2, by omega⟩ :=
    ℳ.hx_strict (Fin.lt_def.mpr (by dsimp; omega))
  obtain ⟨η, hη_pos, hη⟩ := Metric.continuousAt_iff.mp
    (hh_cont.continuousAt (Icc_mem_nhds hy₀.1 hy₀.2)) (|h y₀| / 2) (half_pos (abs_pos.mpr hne))
  let r := min (min ((x₀ - ℳ.xNode ⟨i₀.val, by omega⟩) / 2)
      ((ℳ.xNode ⟨i₀.val + 2, by omega⟩ - x₀) / 2))
    (min (min ((y₀ - ℳ.yNode j₀.castSucc) / 2) ((ℳ.yNode j₀.succ - y₀) / 2)) (η / 2))
  have hr_pos : 0 < r := by
    have := sub_pos.mpr hx_left; have := sub_pos.mpr hx_right
    have := sub_pos.mpr hy₀.1; have := sub_pos.mpr hy₀.2; positivity
  have hr_xl : r ≤ (x₀ - ℳ.xNode ⟨i₀.val, by omega⟩) / 2 :=
    (min_le_left _ _).trans (min_le_left _ _)
  have hr_xr : r ≤ (ℳ.xNode ⟨i₀.val + 2, by omega⟩ - x₀) / 2 :=
    (min_le_left _ _).trans (min_le_right _ _)
  have hr_yl : r ≤ (y₀ - ℳ.yNode j₀.castSucc) / 2 :=
    (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hr_yr : r ≤ (ℳ.yNode j₀.succ - y₀) / 2 :=
    (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hr_η : r ≤ η / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hball_sub : closedBall c r ⊆ (ℳ.domain : Set Plane) := by
    intro p hp; obtain ⟨h0, h1⟩ := coord_le_of_dist_le hp
    simp only [c, mkPlane_apply_zero, mkPlane_apply_one, abs_le] at h0 h1
    have := ℳ.hx_strict.monotone (Fin.zero_le ⟨i₀.val, by omega⟩)
    have := ℳ.hx_strict.monotone (Fin.le_last ⟨i₀.val + 2, by omega⟩)
    have := ℳ.hy_strict.monotone (Fin.zero_le j₀.castSucc)
    have := ℳ.hy_strict.monotone (Fin.le_last j₀.succ)
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  let u := ℳ.bumpTestFunction c hr_pos hball_sub
  have hu_out : ∀ p : Plane, r ≤ dist p c → u p = 0 := fun _ hp ↦
    ContDiffBump.zero_of_le_dist _ hp
  have hhoriz_zero : ∀ (i : Fin ℳ.nx) (j : Fin (ℳ.ny - 1)),
      ∫ x in ℳ.xNode i.castSucc..ℳ.xNode i.succ,
        ℳ.horizTensorJump hS hv i j x * u (mkPlane x (ℳ.yNode ⟨j.val + 1, by omega⟩)) = 0 := by
    intro i j
    have hfn : ∀ x, ℳ.horizTensorJump hS hv i j x *
        u (mkPlane x (ℳ.yNode ⟨j.val + 1, by omega⟩)) = 0 := fun x ↦ by
      have h1 : |ℳ.yNode ⟨j.val + 1, by omega⟩ - y₀| ≤
          dist (mkPlane x (ℳ.yNode ⟨j.val + 1, by omega⟩)) c := by
        rw [dist_eq_norm]; simpa [Real.norm_eq_abs, c] using
          PiLp.norm_apply_le (mkPlane x (ℳ.yNode ⟨j.val + 1, by omega⟩) - c) 1
      have hdist : r ≤ dist (mkPlane x (ℳ.yNode ⟨j.val + 1, by omega⟩)) c := by
        refine le_trans ?_ h1
        by_cases hle : j.val + 1 ≤ j₀.val
        · have := ℳ.hy_strict.monotone (show ⟨j.val + 1, by omega⟩ ≤ j₀.castSucc by
            simpa [Fin.le_iff_val_le_val] using hle)
          rw [abs_of_nonpos (by linarith)]; linarith
        · have := ℳ.hy_strict.monotone (show j₀.succ ≤ ⟨j.val + 1, by omega⟩ by
            simpa [Fin.le_iff_val_le_val] using show j₀.val + 1 ≤ j.val + 1 by omega)
          rw [abs_of_nonneg (by linarith)]; linarith
      simp [hu_out _ hdist]
    simp [hfn]
  have hvert_other : ∀ (i : Fin (ℳ.nx - 1)) (j : Fin ℳ.ny), (i, j) ≠ (i₀, j₀) →
      ∫ y in ℳ.yNode j.castSucc..ℳ.yNode j.succ,
        ℳ.vertTensorJump hS hv i j y * u (mkPlane (ℳ.xNode ⟨i.val + 1, by omega⟩) y) = 0 := by
    intro i j hij
    refine intervalIntegral.integral_zero_ae (Eventually.of_forall fun y hy ↦ ?_)
    rw [Set.uIoc_of_le (ℳ.yNode_castSucc_lt_succ j).le] at hy
    have hyIcc := Ioc_subset_Icc_self hy
    have hdist : r ≤ dist (mkPlane (ℳ.xNode ⟨i.val + 1, by omega⟩) y) c := by
      by_cases hi : i = i₀
      · subst hi; have hj : j ≠ j₀ := fun h ↦ hij (Prod.ext rfl h)
        have h1 : |y - y₀| ≤ dist (mkPlane (ℳ.xNode ⟨i.val + 1, by omega⟩) y) c := by
          rw [dist_eq_norm]; simpa [Real.norm_eq_abs, c] using
            PiLp.norm_apply_le (mkPlane (ℳ.xNode ⟨i.val + 1, by omega⟩) y - c) 1
        refine le_trans ?_ h1
        rcases lt_or_gt_of_ne hj with hlt | hgt
        · have := ℳ.hy_strict.monotone (show j.succ ≤ j₀.castSucc by
            simpa [Fin.le_iff_val_le_val] using Nat.succ_le_of_lt hlt)
          rw [abs_of_nonpos (by linarith [hyIcc.2])]; linarith [hyIcc.2]
        · have := ℳ.hy_strict.monotone (show j₀.succ ≤ j.castSucc by
            simpa [Fin.le_iff_val_le_val] using Nat.succ_le_of_lt hgt)
          rw [abs_of_nonneg (by linarith [hyIcc.1])]; linarith [hyIcc.1]
      · have h0 : |ℳ.xNode ⟨i.val + 1, by omega⟩ - x₀| ≤
            dist (mkPlane (ℳ.xNode ⟨i.val + 1, by omega⟩) y) c := by
          rw [dist_eq_norm]; simpa [Real.norm_eq_abs, c] using
            PiLp.norm_apply_le (mkPlane (ℳ.xNode ⟨i.val + 1, by omega⟩) y - c) 0
        refine le_trans ?_ h0
        rcases lt_or_gt_of_ne hi with hlt | hgt
        · have := ℳ.hx_strict.monotone (show (⟨i.val + 1, by omega⟩ : Fin (ℳ.nx + 1)) ≤
              ⟨i₀.val, by omega⟩ by
            simpa [Fin.le_iff_val_le_val] using Nat.succ_le_of_lt hlt)
          rw [abs_of_nonpos (by linarith)]; linarith
        · have := ℳ.hx_strict.monotone (show (⟨i₀.val + 2, by omega⟩ : Fin (ℳ.nx + 1)) ≤
              ⟨i.val + 1, by omega⟩ by
            change i₀.val + 2 ≤ i.val + 1; have : i₀.val < i.val := Fin.lt_def.mp hgt; omega)
          rw [abs_of_nonneg (by linarith)]; linarith
    simp [hu_out _ hdist]
  have htotal : (∫ y in ℳ.yNode j₀.castSucc..ℳ.yNode j₀.succ, h y * u (mkPlane x₀ y)) = 0 := by
    have hz := hzero u; rw [interiorFaceJumpIntegral_def] at hz
    rw [Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ hhoriz_zero i j,
      add_zero, ← Fintype.sum_prod_type',
      Finset.sum_eq_single (i₀, j₀) (fun p _ hp ↦ hvert_other p.1 p.2 hp) (by simp)] at hz
    exact hz
  exact contradiction_of_face_bump_integral_zero hy₀ (half_pos hr_pos) hh_cont
    (u.continuous.comp (continuous_mkPlane_vert x₀)) (fun _ ↦ ContDiffBump.nonneg _)
    (fun y hy ↦ ContDiffBump.one_of_mem_closedBall _ (by
      rw [mem_closedBall, dist_eq_norm, EuclideanSpace.norm_eq]
      simpa [c, Fin.sum_univ_two, Real.sqrt_sq_eq_abs] using hy))
    (fun y hy ↦ by
      by_contra hge; push Not at hge
      have hnorm : dist (mkPlane x₀ y) c = |y - y₀| := by
        rw [dist_eq_norm, EuclideanSpace.norm_eq]; simp [c, Fin.sum_univ_two, Real.sqrt_sq_eq_abs]
      exact hy (hu_out _ (hnorm ▸ hge)))
    (fun y hy ↦ by
      have hlt : dist y y₀ < η := by rw [Real.dist_eq]; exact lt_of_lt_of_le hy (by linarith)
      simpa [Real.dist_eq] using hη hlt)
    htotal hne

private theorem horizTensorJump_eq_zero_of_integral_zero (ℳ : RectMesh)
    {S : Plane → Matrix (Fin 2) (Fin 2) ℝ} (hS : CellwiseC1Tensor ℳ S)
    {v : Plane → Plane} (hv : CellwiseC1Vec ℳ v)
    (hzero : ∀ u : 𝓓(ℳ.domain, ℝ), ℳ.interiorFaceJumpIntegral hS hv u = 0)
    (i₀ : Fin ℳ.nx) (j₀ : Fin (ℳ.ny - 1)) {x₀ : ℝ}
    (hx₀ : x₀ ∈ Ioo (ℳ.xNode i₀.castSucc) (ℳ.xNode i₀.succ)) :
    ℳ.horizTensorJump hS hv i₀ j₀ x₀ = 0 := by
  by_contra hne
  let y₀ := ℳ.yNode ⟨j₀.val + 1, by omega⟩; let c := mkPlane x₀ y₀
  let h := ℳ.horizTensorJump hS hv i₀ j₀
  have hh_cont := ℳ.continuousOn_horizTensorJump hS hv i₀ j₀
  have hy_bot : ℳ.yNode ⟨j₀.val, by omega⟩ < y₀ :=
    ℳ.hy_strict (Fin.lt_def.mpr (by dsimp; omega))
  have hy_top : y₀ < ℳ.yNode ⟨j₀.val + 2, by omega⟩ :=
    ℳ.hy_strict (Fin.lt_def.mpr (by dsimp; omega))
  obtain ⟨η, hη_pos, hη⟩ := Metric.continuousAt_iff.mp
    (hh_cont.continuousAt (Icc_mem_nhds hx₀.1 hx₀.2)) (|h x₀| / 2) (half_pos (abs_pos.mpr hne))
  let r := min (min ((y₀ - ℳ.yNode ⟨j₀.val, by omega⟩) / 2)
      ((ℳ.yNode ⟨j₀.val + 2, by omega⟩ - y₀) / 2))
    (min (min ((x₀ - ℳ.xNode i₀.castSucc) / 2) ((ℳ.xNode i₀.succ - x₀) / 2)) (η / 2))
  have hr_pos : 0 < r := by
    have := sub_pos.mpr hy_bot; have := sub_pos.mpr hy_top
    have := sub_pos.mpr hx₀.1; have := sub_pos.mpr hx₀.2; positivity
  have hr_yb : r ≤ (y₀ - ℳ.yNode ⟨j₀.val, by omega⟩) / 2 :=
    (min_le_left _ _).trans (min_le_left _ _)
  have hr_yt : r ≤ (ℳ.yNode ⟨j₀.val + 2, by omega⟩ - y₀) / 2 :=
    (min_le_left _ _).trans (min_le_right _ _)
  have hr_xl : r ≤ (x₀ - ℳ.xNode i₀.castSucc) / 2 :=
    (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hr_xr : r ≤ (ℳ.xNode i₀.succ - x₀) / 2 :=
    (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hr_η : r ≤ η / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hball_sub : closedBall c r ⊆ (ℳ.domain : Set Plane) := by
    intro p hp; obtain ⟨h0, h1⟩ := coord_le_of_dist_le hp
    simp only [c, mkPlane_apply_zero, mkPlane_apply_one, abs_le] at h0 h1
    have := ℳ.hx_strict.monotone (Fin.zero_le i₀.castSucc)
    have := ℳ.hx_strict.monotone (Fin.le_last i₀.succ)
    have := ℳ.hy_strict.monotone (Fin.zero_le ⟨j₀.val, by omega⟩)
    have := ℳ.hy_strict.monotone (Fin.le_last ⟨j₀.val + 2, by omega⟩)
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  let u := ℳ.bumpTestFunction c hr_pos hball_sub
  have hu_out : ∀ p : Plane, r ≤ dist p c → u p = 0 := fun _ hp ↦
    ContDiffBump.zero_of_le_dist _ hp
  have hvert_zero : ∀ (i : Fin (ℳ.nx - 1)) (j : Fin ℳ.ny),
      ∫ y in ℳ.yNode j.castSucc..ℳ.yNode j.succ,
        ℳ.vertTensorJump hS hv i j y * u (mkPlane (ℳ.xNode ⟨i.val + 1, by omega⟩) y) = 0 := by
    intro i j
    have hfn : ∀ y, ℳ.vertTensorJump hS hv i j y *
        u (mkPlane (ℳ.xNode ⟨i.val + 1, by omega⟩) y) = 0 := fun y ↦ by
      have h0 : |ℳ.xNode ⟨i.val + 1, by omega⟩ - x₀| ≤
          dist (mkPlane (ℳ.xNode ⟨i.val + 1, by omega⟩) y) c := by
        rw [dist_eq_norm]; simpa [Real.norm_eq_abs, c] using
          PiLp.norm_apply_le (mkPlane (ℳ.xNode ⟨i.val + 1, by omega⟩) y - c) 0
      have hdist : r ≤ dist (mkPlane (ℳ.xNode ⟨i.val + 1, by omega⟩) y) c := by
        refine le_trans ?_ h0
        by_cases hle : i.val + 1 ≤ i₀.val
        · have := ℳ.hx_strict.monotone (show ⟨i.val + 1, by omega⟩ ≤ i₀.castSucc by
            simpa [Fin.le_iff_val_le_val] using hle)
          rw [abs_of_nonpos (by linarith)]; linarith
        · have := ℳ.hx_strict.monotone (show i₀.succ ≤ ⟨i.val + 1, by omega⟩ by
            simpa [Fin.le_iff_val_le_val] using show i₀.val + 1 ≤ i.val + 1 by omega)
          rw [abs_of_nonneg (by linarith)]; linarith
      simp [hu_out _ hdist]
    simp [hfn]
  have hhoriz_other : ∀ (i : Fin ℳ.nx) (j : Fin (ℳ.ny - 1)), (i, j) ≠ (i₀, j₀) →
      ∫ x in ℳ.xNode i.castSucc..ℳ.xNode i.succ,
        ℳ.horizTensorJump hS hv i j x * u (mkPlane x (ℳ.yNode ⟨j.val + 1, by omega⟩)) = 0 := by
    intro i j hij
    refine intervalIntegral.integral_zero_ae (Eventually.of_forall fun x hx ↦ ?_)
    rw [Set.uIoc_of_le (ℳ.xNode_castSucc_lt_succ i).le] at hx
    have hxIcc := Ioc_subset_Icc_self hx
    have hdist : r ≤ dist (mkPlane x (ℳ.yNode ⟨j.val + 1, by omega⟩)) c := by
      by_cases hj : j = j₀
      · subst hj; have hi : i ≠ i₀ := fun h ↦ hij (Prod.ext h rfl)
        have h0 : |x - x₀| ≤ dist (mkPlane x (ℳ.yNode ⟨j.val + 1, by omega⟩)) c := by
          rw [dist_eq_norm]; simpa [Real.norm_eq_abs, c] using
            PiLp.norm_apply_le (mkPlane x (ℳ.yNode ⟨j.val + 1, by omega⟩) - c) 0
        refine le_trans ?_ h0
        rcases lt_or_gt_of_ne hi with hlt | hgt
        · have := ℳ.hx_strict.monotone (show i.succ ≤ i₀.castSucc by
            simpa [Fin.le_iff_val_le_val] using Nat.succ_le_of_lt hlt)
          rw [abs_of_nonpos (by linarith [hxIcc.2])]; linarith [hxIcc.2]
        · have := ℳ.hx_strict.monotone (show i₀.succ ≤ i.castSucc by
            simpa [Fin.le_iff_val_le_val] using Nat.succ_le_of_lt hgt)
          rw [abs_of_nonneg (by linarith [hxIcc.1])]; linarith [hxIcc.1]
      · have h1 : |ℳ.yNode ⟨j.val + 1, by omega⟩ - y₀| ≤
            dist (mkPlane x (ℳ.yNode ⟨j.val + 1, by omega⟩)) c := by
          rw [dist_eq_norm]; simpa [Real.norm_eq_abs, c] using
            PiLp.norm_apply_le (mkPlane x (ℳ.yNode ⟨j.val + 1, by omega⟩) - c) 1
        refine le_trans ?_ h1
        rcases lt_or_gt_of_ne hj with hlt | hgt
        · have := ℳ.hy_strict.monotone (show (⟨j.val + 1, by omega⟩ : Fin (ℳ.ny + 1)) ≤
              ⟨j₀.val, by omega⟩ by
            simpa [Fin.le_iff_val_le_val] using Nat.succ_le_of_lt hlt)
          rw [abs_of_nonpos (by linarith)]; linarith
        · have := ℳ.hy_strict.monotone (show (⟨j₀.val + 2, by omega⟩ : Fin (ℳ.ny + 1)) ≤
              ⟨j.val + 1, by omega⟩ by
            change j₀.val + 2 ≤ j.val + 1; have : j₀.val < j.val := Fin.lt_def.mp hgt; omega)
          rw [abs_of_nonneg (by linarith)]; linarith
    simp [hu_out _ hdist]
  have htotal : (∫ x in ℳ.xNode i₀.castSucc..ℳ.xNode i₀.succ, h x * u (mkPlane x y₀)) = 0 := by
    have hz := hzero u; rw [interiorFaceJumpIntegral_def] at hz
    rw [Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ hvert_zero i j,
      zero_add, ← Fintype.sum_prod_type',
      Finset.sum_eq_single (i₀, j₀) (fun p _ hp ↦ hhoriz_other p.1 p.2 hp) (by simp)] at hz
    exact hz
  exact contradiction_of_face_bump_integral_zero hx₀ (half_pos hr_pos) hh_cont
    (u.continuous.comp (continuous_mkPlane_horiz y₀)) (fun _ ↦ ContDiffBump.nonneg _)
    (fun x hx ↦ ContDiffBump.one_of_mem_closedBall _ (by
      rw [mem_closedBall, dist_eq_norm, EuclideanSpace.norm_eq]
      simpa [c, Fin.sum_univ_two, Real.sqrt_sq_eq_abs] using hx))
    (fun x hx ↦ by
      by_contra hge; push Not at hge
      have hnorm : dist (mkPlane x y₀) c = |x - x₀| := by
        rw [dist_eq_norm, EuclideanSpace.norm_eq]; simp [c, Fin.sum_univ_two, Real.sqrt_sq_eq_abs]
      exact hx (hu_out _ (hnorm ▸ hge)))
    (fun x hx ↦ by
      have hlt : dist x x₀ < η := by rw [Real.dist_eq]; exact lt_of_lt_of_le hx (by linarith)
      simpa [Real.dist_eq] using hη hlt)
    htotal hne

/-- Fundamental lemma on interior faces: if `∫_{Γ₀} [[v · S n]] u ds = 0` for all
`u : 𝓓(ℳ.domain, ℝ)`, then `[[v · S n]] = 0` everywhere on every interior face. -/
theorem hasZeroTensorJump_of_interiorFaceJumpIntegral_eq_zero (ℳ : RectMesh)
    {S : Plane → Matrix (Fin 2) (Fin 2) ℝ} (hS : CellwiseC1Tensor ℳ S)
    {v : Plane → Plane} (hv : CellwiseC1Vec ℳ v)
    (hzero : ∀ u : 𝓓(ℳ.domain, ℝ), ℳ.interiorFaceJumpIntegral hS hv u = 0) :
    ℳ.HasZeroTensorJump hS hv :=
  ⟨fun i₀ j₀ _ hy₀ ↦ ℳ.vertTensorJump_eq_zero_of_integral_zero hS hv hzero i₀ j₀ hy₀,
   fun i₀ j₀ _ hx₀ ↦ ℳ.horizTensorJump_eq_zero_of_integral_zero hS hv hzero i₀ j₀ hx₀⟩

end RectMesh

end Papers.arxiv_2301_04758

end
