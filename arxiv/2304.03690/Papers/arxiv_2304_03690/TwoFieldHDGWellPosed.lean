module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jau-Uei Chen, Shinhoo Kang, Tan Bui-Thanh,
   John N. Shadid, "Unified $hp$-HDG Frameworks for Friedrichs' PDE systems", arXiv:2304.03690,
   https://arxiv.org/abs/2304.03690v1, DOI: https://doi.org/10.1016/j.camwa.2023.12.009. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_03690.TwoFieldHDGEnergy
public import Papers.arxiv_2304_03690.ModelSystemsData

import TauCeti.Geometry.Euclidean.Volume.Measure

/-!
# Local and Global Well-Posedness of the Two-Field $hp$-HDG Formulation

This module establishes local and global primal/adjoint well-posedness and counterexample witnesses
for the two-field $hp$-HDG discretization on split-sided polyhedral mortar meshes under standard
Lean axioms:

1. **One-cell rectangular mortar mesh**: `boxOneCellMesh`, with `boxOneCellMesh_cellDeg`,
   `boxOneCellMesh_bdryKind`, and `isConnectedToBdry_boxOneCellMesh`.
2. **Local cell bilinear form**: `twoFieldLocalBilin`, together with `twoFieldLocalBilin_def` and
   `twoFieldLocalBilin_apply`.
3. **Full coercivity local well-posedness**: `twoField_full_local_wellPosed`.
4. **Full coercivity global split-mortar counterexample and repairs**:
   `exists_ker_ne_bot_twoField_full_global`, `twoField_full_global_wellPosed_of_quadPos`, and
   `twoField_full_global_wellPosed`.
5. **Partial coercivity local well-posedness**: `twoField_partial_local_wellPosed`.
6. **Partial coercivity pure-Neumann counterexample and boundary-connected repair**:
   `exists_ker_ne_bot_twoField_partial_pureNeumann` and `twoField_partial_global_wellPosed`.

## Source correspondence

Corresponds to `arXiv:2304.03690v1`, Section 3.3.2 (`lem:Fds_two_full_hp_localCon`,
`theo:Fds_two_full_hp_globalCon`, `lem:Fds_two_partial_hp_localCon`, and
`theo:Fds_two_partial_hp_globalCon`).

## Formalization Notes

* In `theo:Fds_two_full_hp_globalCon`, the standing hypotheses `(A.1)–(A.6)`, `(M.1)`,
  `(1/2) C_n + T ≥ 0`, constant nonzero `B_k`, and `JointlyInjectiveCol` do not imply
  uniqueness of `uHat` on general meshes (`exists_ker_ne_bot_twoField_full_global`), because
  normal flux cancellation across opposite facets with `u = 0, σ = 0` leaves nontrivial trace
  modes even for `d = 2`, `p_K = 0` (and likewise for `p_K = 1` with `uHat(y) = y - 1/2` on
  `{x = 0, x = 1}`). Uniqueness holds under either strict skeleton positivity
  (`twoField_full_global_wellPosed_of_quadPos`) or trace-test injectivity
  (`twoField_full_global_wellPosed`).
* In `theo:Fds_two_partial_hp_globalCon`, the paper omits a Dirichlet or strictly positive Robin
  boundary condition connected to all mesh cells; on pure-Neumann meshes (`ρ = 0`), constant
  modes `(0, c, c)` lie in the kernel (`exists_ker_ne_bot_twoField_partial_pureNeumann`),
  while boundary reachability `IsConnectedToBdry` restores uniqueness
  (`twoField_partial_global_wellPosed`).
-/

public section
noncomputable section

open MeasureTheory Module Set TauCeti
open scoped MatrixOrder Matrix.Norms.Elementwise RealInnerProductSpace Topology
namespace Papers.arxiv_2304_03690

open Matrix

/-! ### 1. Reusable One-Cell 2D Rectangular Mortar Mesh -/

section BoxOneCellMesh

private lemma seg2d_nondeg' (k : Fin 2) (val lo hi s : ℝ) (h : lo < hi) (hs : s = 1 ∨ s = -1) :
    ∃ (p₀ : EuclideanSpace ℝ (Fin 2)) (r : ℝ), 0 < r ∧
      ∀ y ∈ (ℝ ∙ (s • EuclideanSpace.single k (1 : ℝ)))ᗮ, ‖y‖ < r → p₀ + y ∈
        {x : EuclideanSpace ℝ (Fin 2) | x k = val ∧ lo ≤ x (1 - k) ∧ x (1 - k) ≤ hi} := by
  refine ⟨WithLp.toLp 2 (fun i ↦ if i = k then val else (lo + hi) / 2), (hi - lo) / 2,
    by linarith, fun y hy hyn ↦ ?_⟩
  have hk1 : (1 - k) ≠ k := by fin_cases k <;> decide
  have hik := Submodule.mem_orthogonal_singleton_iff_inner_left.1 hy
  rw [real_inner_smul_right, EuclideanSpace.inner_single_right] at hik
  have hyk : y k = 0 := (mul_eq_zero.1 hik).elim
    (fun h0 ↦ by rcases hs with rfl | rfl <;> norm_num at h0) (by simpa using ·)
  have hbd := abs_lt.1 ((by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le y (1 - k) :
    |y (1 - k)| ≤ ‖y‖).trans_lt hyn)
  refine ⟨by simp [hyk], ?_, ?_⟩ <;> [change (if (1 - k) = k then val else (lo + hi) / 2) +
    y (1 - k) ≥ lo; change (if (1 - k) = k then val else (lo + hi) / 2) + y (1 - k) ≤ hi] <;>
    simp only [hk1, ↓reduceIte] <;> linarith

private lemma isClosed_seg2d' (k : Fin 2) (val lo hi : ℝ) :
    IsClosed {x : EuclideanSpace ℝ (Fin 2) | x k = val ∧ lo ≤ x (1 - k) ∧ x (1 - k) ≤ hi} :=
  (isClosed_eq (PiLp.continuous_apply 2 _ k) continuous_const).inter
    ((isClosed_le continuous_const (PiLp.continuous_apply 2 _ (1 - k))).inter
      (isClosed_le (PiLp.continuous_apply 2 _ (1 - k)) continuous_const))

/-- Reusable one-cell 2D rectangular `MortarMesh` on `[lo 0, hi 0] × [lo 1, hi 1]` with uniform
degree `deg` and per-side boundary kinds `kind`. -/
@[expose] def boxOneCellMesh (lo hi : Fin 2 → ℝ) (hab : ∀ i, lo i < hi i) (deg : ℕ)
    (kind : Fin 2 ⊕ Fin 2 → BdryKind) : MortarMesh 2 (Fin 1) Empty (Fin 2 ⊕ Fin 2) where
  cell _ := PolyhedralCell.box lo hi hab; cellDeg _ := deg
  cell_disjoint i j hij := absurd (Subsingleton.elim i j) hij
  intLeftCell := Empty.elim; intLeftFacet := isEmptyElim; intRightCell := Empty.elim
  intRightFacet := isEmptyElim; int_cells_ne := isEmptyElim; intGeom := Empty.elim
  intGeom_subset_left := isEmptyElim; intGeom_subset_right := isEmptyElim
  intNormal_opp := isEmptyElim; intGeom_measurable := isEmptyElim; intGeom_nondeg := isEmptyElim
  bdryCell _ := 0; bdryFacet e := Fin.cast rfl (PolyhedralCell.boxFacetIndex e); bdryKind := kind
  bdryGeom
    | Sum.inl 0 => {x | x 0 = hi 0 ∧ lo 1 ≤ x 1 ∧ x 1 ≤ hi 1}
    | Sum.inl 1 => {x | x 1 = hi 1 ∧ lo 0 ≤ x 0 ∧ x 0 ≤ hi 0}
    | Sum.inr 0 => {x | x 0 = lo 0 ∧ lo 1 ≤ x 1 ∧ x 1 ≤ hi 1}
    | Sum.inr 1 => {x | x 1 = lo 1 ∧ lo 0 ≤ x 0 ∧ x 0 ≤ hi 0}
  bdryGeom_subset e := by
    rw [PolyhedralCell.facet_box_two]; rcases e with k | k <;> fin_cases k <;> exact fun _ hx ↦ hx
  bdryGeom_measurable e := by
    rcases e with k | k <;> fin_cases k <;> exact (isClosed_seg2d' _ _ _ _).measurableSet
  bdryGeom_nondeg e := by
    rw [PolyhedralCell.normal_box_facetIndex]; rcases e with k | k <;> fin_cases k
    · simpa using seg2d_nondeg' 0 (hi 0) (lo 1) (hi 1) 1 (hab 1) (Or.inl rfl)
    · simpa using seg2d_nondeg' 1 (hi 1) (lo 0) (hi 0) 1 (hab 0) (Or.inl rfl)
    · simpa using seg2d_nondeg' 0 (lo 0) (lo 1) (hi 1) (-1) (hab 1) (Or.inr rfl)
    · simpa using seg2d_nondeg' 1 (lo 1) (lo 0) (hi 0) (-1) (hab 0) (Or.inr rfl)
  facet_ae_covered K f := by
    obtain rfl : K = 0 := Subsingleton.elim K 0
    obtain ⟨s, rfl, hfac⟩ := PolyhedralCell.exists_boxFacetIndex_facet_two hab f
    rw [Set.sdiff_eq_empty.2 fun x hx ↦ ?_, measure_empty]; rw [hfac] at hx
    refine Or.inr (Set.mem_iUnion₂.2 ⟨s, rfl, ?_⟩); rcases s with k | k <;> fin_cases k <;> exact hx
  intGeom_ae_disjoint_on _ _ := isEmptyElim
  bdryGeom_ae_disjoint_on K f e₁ e₂ hne h1 h2 := absurd (finSumFinEquiv.injective (Fin.ext
    (congrArg Fin.val (eq_of_heq (Sigma.ext_iff.1 (h1.trans h2.symm)).2)))) hne
  int_bdry_ae_disjoint_on _ _ := isEmptyElim

section
variable (lo hi : Fin 2 → ℝ) (hab : ∀ i, lo i < hi i) (deg : ℕ) (kind : Fin 2 ⊕ Fin 2 → BdryKind)
@[simp] theorem boxOneCellMesh_cell (K : Fin 1) :
    (boxOneCellMesh lo hi hab deg kind).cell K = PolyhedralCell.box lo hi hab := rfl
@[simp] theorem boxOneCellMesh_cellDeg (K : Fin 1) :
    (boxOneCellMesh lo hi hab deg kind).cellDeg K = deg := rfl
@[simp] theorem boxOneCellMesh_bdryCell (e : Fin 2 ⊕ Fin 2) :
    (boxOneCellMesh lo hi hab deg kind).bdryCell e = 0 := rfl
@[simp] theorem boxOneCellMesh_bdryFacet (e : Fin 2 ⊕ Fin 2) :
    (boxOneCellMesh lo hi hab deg kind).bdryFacet e =
      Fin.cast rfl (PolyhedralCell.boxFacetIndex e) := rfl
@[simp] theorem boxOneCellMesh_bdryKind (e : Fin 2 ⊕ Fin 2) :
    (boxOneCellMesh lo hi hab deg kind).bdryKind e = kind e := rfl
@[simp] theorem boxOneCellMesh_bdryGeom (e : Fin 2 ⊕ Fin 2) :
    (boxOneCellMesh lo hi hab deg kind).bdryGeom e = match e with
      | Sum.inl 0 => {x | x 0 = hi 0 ∧ lo 1 ≤ x 1 ∧ x 1 ≤ hi 1}
      | Sum.inl 1 => {x | x 1 = hi 1 ∧ lo 0 ≤ x 0 ∧ x 0 ≤ hi 0}
      | Sum.inr 0 => {x | x 0 = lo 0 ∧ lo 1 ≤ x 1 ∧ x 1 ≤ hi 1}
      | Sum.inr 1 => {x | x 1 = lo 1 ∧ lo 0 ≤ x 0 ∧ x 0 ≤ hi 0} := by
  rcases e with k | k <;> fin_cases k <;> rfl

/-- `boxOneCellMesh` is connected to any boundary mortar set `S` containing at least one side
`e₀`. -/
theorem isConnectedToBdry_boxOneCellMesh {S : Set (Fin 2 ⊕ Fin 2)} {e₀ : Fin 2 ⊕ Fin 2}
    (he₀ : e₀ ∈ S) : (boxOneCellMesh lo hi hab deg kind).IsConnectedToBdry S := fun K ↦ by
  fin_cases K; exact MortarMesh.ReachesBdry.bdry (M := boxOneCellMesh lo hi hab deg kind) e₀ he₀
end
end BoxOneCellMesh

/-! ### 2. Local Two-Field Bilinear Form and Common Helpers -/

section LocalBilinAndHelpers

variable {d mSigma mU : ℕ} {Cell IntMortar BdryMortar : Type*}

private lemma continuousOn_evalPolyVec' {deg m : ℕ} (K : PolyhedralCell d) (u : PolyVec d deg m) :
    ContinuousOn (evalPolyVec u) K.closedSet :=
  (contDiff_evalPolyVec (n := 0) u).continuous.continuousOn
private lemma continuousOn_partialDeriv_evalPolyVec' {deg m : ℕ} (K : PolyhedralCell d)
    (k : Fin d) (w : PolyVec d deg m) :
    ContinuousOn (partialDeriv k (evalPolyVec w)) K.closedSet := by
  simpa only [show partialDeriv k (evalPolyVec w) = evalPolyVec (pderivPolyVec k w) from funext
    (partialDeriv_evalPolyVec k w)] using continuousOn_evalPolyVec' K _
private lemma partialDeriv_evalPolyVec_add' {deg m : ℕ} (k : Fin d) (u v : PolyVec d deg m) :
    partialDeriv k (evalPolyVec (u + v)) = partialDeriv k (evalPolyVec u) +
      partialDeriv k (evalPolyVec v) := by
  ext x j; simp only [Pi.add_apply, partialDeriv_evalPolyVec]; simp [pderivPolyVec_def]
private lemma partialDeriv_evalPolyVec_smul' {deg m : ℕ} (k : Fin d) (c : ℝ)
    (u : PolyVec d deg m) : partialDeriv k (evalPolyVec (c • u)) =
      c • partialDeriv k (evalPolyVec u) := by
  ext x j; simp only [Pi.smul_apply, partialDeriv_evalPolyVec]; simp [pderivPolyVec_def]
private lemma continuousOn_matMul' {m n : ℕ} {s : Set (EuclideanSpace ℝ (Fin d))} {A :
    EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin n) ℝ} {u : EuclideanSpace ℝ (Fin d) →
    Fin n → ℝ} (hA : ContinuousOn A s) (hu : ContinuousOn u s) :
    ContinuousOn (fun x ↦ A x *ᵥ u x) s := continuousOn_pi.2 fun i ↦
  continuousOn_finsetSum Finset.univ fun j _ ↦
    (continuousOn_pi.1 ((continuousOn_pi.1 hA) i) j).mul (continuousOn_pi.1 hu j)
private lemma continuousOn_transpose_field' {m n : ℕ} {s : Set (EuclideanSpace ℝ (Fin d))}
    {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin n) ℝ} (hA : ContinuousOn A s) :
    ContinuousOn (fun x ↦ (A x)ᵀ) s := continuousOn_pi.2 fun i ↦ continuousOn_pi.2 fun j ↦
  continuousOn_pi.1 ((continuousOn_pi.1 hA) j) i
private lemma continuousOn_dot' {m : ℕ} {s : Set (EuclideanSpace ℝ (Fin d))} {f g :
    EuclideanSpace ℝ (Fin d) → Fin m → ℝ} (hf : ContinuousOn f s) (hg : ContinuousOn g s) :
    ContinuousOn (fun x ↦ f x ⬝ᵥ g x) s := continuousOn_finsetSum Finset.univ fun i _ ↦
  (continuousOn_pi.1 hf i).mul (continuousOn_pi.1 hg i)
private lemma integrableOn_open_dot' {m : ℕ} (K : PolyhedralCell d) {φ ψ : EuclideanSpace ℝ
    (Fin d) → Fin m → ℝ} (hφ : ContinuousOn φ K.closedSet) (hψ : ContinuousOn ψ K.closedSet) :
    IntegrableOn (fun x ↦ φ x ⬝ᵥ ψ x) K.openSet :=
  K.integrableOn_openSet_of_continuousOn (continuousOn_dot' hφ hψ)
private lemma integrable_mortar_dot' {m : ℕ} {M : MortarMesh d Cell IntMortar BdryMortar}
    (K : Cell) (f : Fin (M.cell K).numFacets) (e : IntMortar ⊕ BdryMortar)
    (hsub : M.mortarGeom e ⊆ (M.cell K).facet f) {φ ψ : EuclideanSpace ℝ (Fin d) → Fin m → ℝ}
    (hφ : ContinuousOn φ (M.cell K).closedSet) (hψ : ContinuousOn ψ (M.cell K).closedSet) :
    Integrable (fun x : M.mortarGeom e ↦ φ x.1 ⬝ᵥ ψ x.1) (μHE[d - 1].comap Subtype.val) :=
  (integrableOn_iff_comap_subtypeVal (M.mortarGeom_measurable e)).1
    (((M.cell K).integrableOn_facet_of_continuousOn (continuousOn_dot' hφ hψ) f).mono_set hsub)
private lemma integrable_mortar_trace_eval' {m : ℕ} {M : MortarMesh d Cell IntMortar BdryMortar}
    (K : Cell) (f : Fin (M.cell K).numFacets) (e : IntMortar ⊕ BdryMortar) (hsub : M.mortarGeom e ⊆
      (M.cell K).facet f) {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin mU) ℝ}
    (hA : ContinuousOn A (M.cell K).closedSet) (uHat : M.TraceSpace e mU)
    {ψ : EuclideanSpace ℝ (Fin d) → Fin m → ℝ} (hψ : ContinuousOn ψ (M.cell K).closedSet) :
    Integrable (fun x : M.mortarGeom e ↦ (A x.1 *ᵥ uHat.1 x) ⬝ᵥ ψ x.1)
      (μHE[d - 1].comap Subtype.val) := by
  obtain ⟨p, hp⟩ := (M.mem_traceSpace_iff).1 uHat.2; simp_rw [hp]
  exact integrable_mortar_dot' K f e hsub
    (continuousOn_matMul' hA (continuousOn_evalPolyVec' _ p)) hψ
private lemma continuousOn_facetFluxU_zero {M : MortarMesh d Cell IntMortar BdryMortar}
    {sys : TwoFieldFriedrichs d mSigma mU} {T : ∀ K : Cell, Fin (M.cell K).numFacets →
      EuclideanSpace ℝ (Fin d) → Matrix (Fin mU) (Fin mU) ℝ} (hB : IsCellwiseC1On M sys.Ω sys.B)
    (hC : IsCellwiseC1On M sys.Ω sys.C) (K : Cell) (hT : ∀ f, ContinuousOn (T K f) (M.cell
      K).closedSet) (f : Fin (M.cell K).numFacets) (σ : PolyVec d (M.cellDeg K) mSigma)
    (u : PolyVec d (M.cellDeg K) mU) :
    ContinuousOn (fun x ↦ twoFieldFacetFluxU M sys T K f σ u 0 x) (M.cell K).closedSet := by
  simp only [twoFieldHDGFluxU_def, twoFieldNormalB_def, twoFieldNormalC_def, sub_zero]
  have hu := continuousOn_evalPolyVec' (M.cell K) u
  exact ((continuousOn_matMul' (continuousOn_transpose_field' (hB.continuousOn_normalFlux K f))
    (continuousOn_evalPolyVec' _ σ)).add (continuousOn_matMul' (hC.continuousOn_normalFlux K f)
    hu)).add (continuousOn_matMul' (hT f) hu)
private lemma continuousOn_BC' {M : MortarMesh d Cell IntMortar BdryMortar}
    {sys : TwoFieldFriedrichs d mSigma mU} (hB : IsCellwiseC1On M sys.Ω sys.B)
    (hC : IsCellwiseC1On M sys.Ω sys.C) (K : Cell) (k : Fin d)
    (σ : PolyVec d (M.cellDeg K) mSigma) (u : PolyVec d (M.cellDeg K) mU) :
    ContinuousOn (fun x ↦ (sys.B k x)ᵀ *ᵥ evalPolyVec σ x + sys.C k x *ᵥ evalPolyVec u x)
      (M.cell K).closedSet := (continuousOn_matMul' (continuousOn_transpose_field'
  (hB.continuousOn_comp K k)) (continuousOn_evalPolyVec' _ σ)).add (continuousOn_matMul'
  (hC.continuousOn_comp K k) (continuousOn_evalPolyVec' _ u))
private lemma cellFacetSumMortars_add' [Fintype IntMortar] [Fintype BdryMortar]
    (M : MortarMesh d Cell IntMortar BdryMortar) (K : Cell) {aI bI cI : Fin (M.cell K).numFacets →
      IntMortar → ℝ} {aB bB cB : Fin (M.cell K).numFacets → BdryMortar → ℝ}
    (hI : ∀ f, ∀ e ∈ M.facetIntMortars K f, aI f e = bI f e + cI f e)
    (hB : ∀ f, ∀ e ∈ M.facetBdryMortars K f, aB f e = bB f e + cB f e) :
    cellFacetSumMortars M K aI aB =
      cellFacetSumMortars M K bI bB + cellFacetSumMortars M K cI cB := by
  simp only [cellFacetSumMortars_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun f _ ↦ ?_; rw [Finset.sum_congr rfl (hI f),
    Finset.sum_congr rfl (hB f), Finset.sum_add_distrib, Finset.sum_add_distrib]; ring
private lemma cellL2_add_left_int' {m : ℕ} (K : PolyhedralCell d) {f₁ f₂ g : EuclideanSpace ℝ
    (Fin d) → Fin m → ℝ} (h₁ : IntegrableOn (fun x ↦ f₁ x ⬝ᵥ g x) K.openSet) (h₂ : IntegrableOn
    (fun x ↦ f₂ x ⬝ᵥ g x) K.openSet) : cellL2Inner K (fun x ↦ f₁ x + f₂ x) g = cellL2Inner K f₁ g
      + cellL2Inner K f₂ g := by
  simp only [cellL2Inner_def, add_dotProduct]; exact integral_add h₁ h₂
private lemma mortarL2_add_left_congr' {m : ℕ} (M : MortarMesh d Cell IntMortar BdryMortar)
    (e : IntMortar ⊕ BdryMortar) {f f₁ f₂ g : M.mortarGeom e → Fin m → ℝ}
    (h₁ : Integrable (fun x ↦ f₁ x ⬝ᵥ g x) (μHE[d - 1].comap Subtype.val))
    (h₂ : Integrable (fun x ↦ f₂ x ⬝ᵥ g x) (μHE[d - 1].comap Subtype.val))
    (hf : ∀ x, f x = f₁ x + f₂ x) :
    M.mortarL2Inner e f g = M.mortarL2Inner e f₁ g + M.mortarL2Inner e f₂ g := by
  simp only [MortarMesh.mortarL2Inner_def, hf, add_dotProduct]; exact integral_add h₁ h₂
private lemma mortarL2_add_right' {m : ℕ} (M : MortarMesh d Cell IntMortar BdryMortar)
    (e : IntMortar ⊕ BdryMortar) {f g g₁ g₂ : M.mortarGeom e → Fin m → ℝ}
    (h₁ : Integrable (fun x ↦ f x ⬝ᵥ g₁ x) (μHE[d - 1].comap Subtype.val))
    (h₂ : Integrable (fun x ↦ f x ⬝ᵥ g₂ x) (μHE[d - 1].comap Subtype.val))
    (hg : ∀ x, g x = g₁ x + g₂ x) :
    M.mortarL2Inner e f g = M.mortarL2Inner e f g₁ + M.mortarL2Inner e f g₂ := by
  simp only [MortarMesh.mortarL2Inner_def, hg, dotProduct_add]; exact integral_add h₁ h₂
private lemma cellL2Inner_fun_zero_left' {m : ℕ} (K : PolyhedralCell d)
    (g : EuclideanSpace ℝ (Fin d) → Fin m → ℝ) : cellL2Inner K (fun _ ↦ 0) g = 0 :=
  cellL2Inner_zero_left K g
private lemma mortarL2Inner_fun_zero_left' {m : ℕ} (M : MortarMesh d Cell IntMortar BdryMortar)
    (e : IntMortar ⊕ BdryMortar) (v : M.mortarGeom e → Fin m → ℝ) :
    M.mortarL2Inner e (fun _ ↦ 0) v = 0 := M.mortarL2Inner_zero_left e v
private lemma twoFieldCellLocal1_zero_eq [Fintype IntMortar] [Fintype BdryMortar]
    (M : MortarMesh d Cell IntMortar BdryMortar) (sys : TwoFieldFriedrichs d mSigma mU) (K : Cell)
    (σ : PolyVec d (M.cellDeg K) mSigma) (u : PolyVec d (M.cellDeg K) mU)
    (wσ : PolyVec d (M.cellDeg K) mSigma) : twoFieldCellLocal1 M sys K σ u 0 wσ = -∑ k : Fin d,
      cellL2Inner (M.cell K) (fun x ↦ sys.B k x *ᵥ evalPolyVec u x) (partialDeriv k (evalPolyVec
      wσ)) + cellL2Inner (M.cell K) (fun x ↦ sys.Gss x *ᵥ evalPolyVec σ x + sys.Gsu x *ᵥ
      evalPolyVec u x) (evalPolyVec wσ) := by
  simp only [twoFieldCellLocal1_def, cellFacetSumMortars_def, MortarMesh.mortarL2Inner_def,
    Submodule.coe_zero, Pi.zero_apply, Matrix.mulVec_zero, zero_dotProduct, integral_zero,
    Finset.sum_const_zero, add_zero]
section GHelpers
variable {m₁ m₂ m deg : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} (K : PolyhedralCell d)
  (hK : K.openSet ⊆ Ω) {G₁ : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m₁) ℝ}
  (h1m : AEStronglyMeasurable G₁ (volume.restrict Ω))
  (h1b : ∃ C, ∀ᵐ x ∂volume.restrict Ω, ‖G₁ x‖ ≤ C)
  {G₂ : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m₂) ℝ}
  (h2m : AEStronglyMeasurable G₂ (volume.restrict Ω))
  (h2b : ∃ C, ∀ᵐ x ∂volume.restrict Ω, ‖G₂ x‖ ≤ C)
include hK h1m h1b h2m h2b
private lemma integrableOn_G_pair' (a : PolyVec d deg m₁) (b : PolyVec d deg m₂)
    (w : PolyVec d deg m) : IntegrableOn (fun x ↦
      (G₁ x *ᵥ evalPolyVec a x + G₂ x *ᵥ evalPolyVec b x) ⬝ᵥ evalPolyVec w x) K.openSet := by
  have h := (integrableOn_matMul_evalPolyVec K hK h1m h1b a w).add
    (integrableOn_matMul_evalPolyVec K hK h2m h2b b w)
  rwa [Pi.add_def, ← funext fun x ↦ add_dotProduct _ _ _] at h
private lemma cellL2_G_pair_add_left' (a₁ a₂ : PolyVec d deg m₁) (b₁ b₂ : PolyVec d deg m₂)
    (w : PolyVec d deg m) : cellL2Inner K (fun x ↦ G₁ x *ᵥ evalPolyVec (a₁ + a₂) x + G₂ x *ᵥ
      evalPolyVec (b₁ + b₂) x) (evalPolyVec w) = cellL2Inner K (fun x ↦ G₁ x *ᵥ evalPolyVec a₁ x
      + G₂ x *ᵥ evalPolyVec b₁ x) (evalPolyVec w) + cellL2Inner K (fun x ↦ G₁ x *ᵥ evalPolyVec a₂ x
      + G₂ x *ᵥ evalPolyVec b₂ x) (evalPolyVec w) := by
  rw [show (fun x ↦ G₁ x *ᵥ evalPolyVec (a₁ + a₂) x + G₂ x *ᵥ evalPolyVec (b₁ + b₂) x) = fun x ↦
    (G₁ x *ᵥ evalPolyVec a₁ x + G₂ x *ᵥ evalPolyVec b₁ x) + (G₁ x *ᵥ evalPolyVec a₂ x + G₂ x *ᵥ
    evalPolyVec b₂ x) from (funext fun _ ↦ by
      simp only [evalPolyVec_add, Pi.add_apply, Matrix.mulVec_add]; abel)]
  exact cellL2_add_left_int' K (integrableOn_G_pair' K hK h1m h1b h2m h2b a₁ b₁ w)
    (integrableOn_G_pair' K hK h1m h1b h2m h2b a₂ b₂ w)
private lemma cellL2_G_pair_add_right' (a : PolyVec d deg m₁) (b : PolyVec d deg m₂)
    (w₁ w₂ : PolyVec d deg m) : cellL2Inner K (fun x ↦ G₁ x *ᵥ evalPolyVec a x + G₂ x *ᵥ
      evalPolyVec b x) (evalPolyVec (w₁ + w₂)) = cellL2Inner K (fun x ↦ G₁ x *ᵥ evalPolyVec a x +
      G₂ x *ᵥ evalPolyVec b x) (evalPolyVec w₁) + cellL2Inner K (fun x ↦ G₁ x *ᵥ evalPolyVec a x +
      G₂ x *ᵥ evalPolyVec b x) (evalPolyVec w₂) := by
  simp only [cellL2Inner_def, evalPolyVec_add, Pi.add_apply, dotProduct_add]
  exact integral_add (integrableOn_G_pair' K hK h1m h1b h2m h2b a b w₁)
    (integrableOn_G_pair' K hK h1m h1b h2m h2b a b w₂)
end GHelpers
/-- Elementwise local two-field HDG bilinear form on cell `K` (`uHat = 0`). -/
def twoFieldLocalBilin [Fintype IntMortar] [Fintype BdryMortar]
    (M : MortarMesh d Cell IntMortar BdryMortar) (sys : TwoFieldFriedrichs d mSigma mU)
    (T : ∀ K : Cell, Fin (M.cell K).numFacets → EuclideanSpace ℝ (Fin d) →
      Matrix (Fin mU) (Fin mU) ℝ) (K : Cell) (hB : IsCellwiseC1On M sys.Ω sys.B)
    (hC : IsCellwiseC1On M sys.Ω sys.C) (hT : ∀ f, ContinuousOn (T K f) (M.cell K).closedSet) :
    LinearMap.BilinForm ℝ (PolyVec d (M.cellDeg K) mSigma × PolyVec d (M.cellDeg K) mU) where
  toFun z := {
    toFun w := twoFieldCellLocal1 M sys K z.1 z.2 0 w.1 + twoFieldCellLocal2 M sys T K z.1 z.2 0 w.2
    map_add' w₁ w₂ := by
      have h1R : twoFieldCellLocal1 M sys K z.1 z.2 0 (w₁.1 + w₂.1) =
          twoFieldCellLocal1 M sys K z.1 z.2 0 w₁.1 +
            twoFieldCellLocal1 M sys K z.1 z.2 0 w₂.1 := by
        simp only [twoFieldCellLocal1_zero_eq, partialDeriv_evalPolyVec_add']
        rw [Finset.sum_congr rfl fun k _ ↦ cellL2Inner_add_right _ (continuousOn_matMul'
            (hB.continuousOn_comp K k) (continuousOn_evalPolyVec' _ z.2))
            (continuousOn_partialDeriv_evalPolyVec' _ k w₁.1)
            (continuousOn_partialDeriv_evalPolyVec' _ k w₂.1), Finset.sum_add_distrib,
          cellL2_G_pair_add_right' _ (hB.cell_subset K) sys.Gss_meas sys.Gss_bdd sys.Gsu_meas
            sys.Gsu_bdd]; ring
      have h2R : twoFieldCellLocal2 M sys T K z.1 z.2 0 (w₁.2 + w₂.2) = twoFieldCellLocal2 M sys T
          K z.1 z.2 0 w₁.2 + twoFieldCellLocal2 M sys T K z.1 z.2 0 w₂.2 := by
        simp only [twoFieldCellLocal2_def, Submodule.coe_zero, Pi.zero_apply,
          partialDeriv_evalPolyVec_add']
        have hm f e (hs : M.mortarGeom e ⊆ (M.cell K).facet f) := mortarL2_add_right' M e
          (g := fun x ↦ evalPolyVec (w₁.2 + w₂.2) x.1) (integrable_mortar_dot' K f e hs
            (continuousOn_facetFluxU_zero hB hC K hT f z.1 z.2) (continuousOn_evalPolyVec' _ w₁.2))
          (integrable_mortar_dot' K f e hs (continuousOn_facetFluxU_zero hB hC K hT f z.1 z.2)
            (continuousOn_evalPolyVec' _ w₂.2)) fun _ ↦ by simp
        rw [Finset.sum_congr rfl fun k _ ↦ cellL2Inner_add_right _ (continuousOn_BC' hB hC K k
            z.1 z.2) (continuousOn_partialDeriv_evalPolyVec' _ k w₁.2)
            (continuousOn_partialDeriv_evalPolyVec' _ k w₂.2), Finset.sum_add_distrib,
          cellL2_G_pair_add_right' _ (hB.cell_subset K) sys.Gus_meas sys.Gus_bdd sys.Guu_meas
            sys.Guu_bdd, cellFacetSumMortars_add' M K (fun f e he ↦ hm f (Sum.inl e)
            (M.intGeom_subset_of_mem_facetIntMortars he)) (fun f e he ↦ hm f (Sum.inr e)
            (M.bdryGeom_subset_of_mem_facetBdryMortars he))]; ring
      rw [Prod.fst_add, Prod.snd_add, h1R, h2R]; ring
    map_smul' c w := by
      rcases w with ⟨wσ, wu⟩; rw [Prod.smul_mk]; dsimp only
      simp only [RingHom.id_apply, twoFieldCellLocal1_def, twoFieldCellLocal2_def,
        cellFacetSumMortars_def, MortarMesh.mortarL2Inner_def]
      simp_rw [partialDeriv_evalPolyVec_smul']
      simp only [evalPolyVec_smul, Pi.smul_apply, cellL2Inner_smul_right, dotProduct_smul,
        integral_const_mul, smul_eq_mul, mul_add, mul_neg, Finset.mul_sum] }
  map_add' z₁ z₂ := LinearMap.ext fun w ↦ by
    have h1L : twoFieldCellLocal1 M sys K (z₁.1 + z₂.1) (z₁.2 + z₂.2) 0 w.1 =
        twoFieldCellLocal1 M sys K z₁.1 z₁.2 0 w.1 +
          twoFieldCellLocal1 M sys K z₂.1 z₂.2 0 w.1 := by
      simp only [twoFieldCellLocal1_zero_eq, evalPolyVec_add, Pi.add_apply, Matrix.mulVec_add]
      have h2 := cellL2_G_pair_add_left' (M.cell K) (hB.cell_subset K) sys.Gss_meas sys.Gss_bdd
        sys.Gsu_meas sys.Gsu_bdd z₁.1 z₂.1 z₁.2 z₂.2 w.1
      simp only [evalPolyVec_add, Pi.add_apply, Matrix.mulVec_add] at h2
      rw [Finset.sum_congr rfl fun k _ ↦ cellL2_add_left_int' (M.cell K) (integrableOn_open_dot' _
          (continuousOn_matMul' (hB.continuousOn_comp K k) (continuousOn_evalPolyVec' _ z₁.2))
          (continuousOn_partialDeriv_evalPolyVec' _ k w.1)) (integrableOn_open_dot' _
          (continuousOn_matMul' (hB.continuousOn_comp K k) (continuousOn_evalPolyVec' _ z₂.2))
          (continuousOn_partialDeriv_evalPolyVec' _ k w.1)), Finset.sum_add_distrib, h2]; ring
    have h2L : twoFieldCellLocal2 M sys T K (z₁.1 + z₂.1) (z₁.2 + z₂.2) 0 w.2 = twoFieldCellLocal2
        M sys T K z₁.1 z₁.2 0 w.2 + twoFieldCellLocal2 M sys T K z₂.1 z₂.2 0 w.2 := by
      have hm f e (hs : M.mortarGeom e ⊆ (M.cell K).facet f) := mortarL2_add_left_congr' M e
        (f := fun x ↦ twoFieldFacetFluxU M sys T K f (z₁.1 + z₂.1) (z₁.2 + z₂.2) 0 x.1)
        (integrable_mortar_dot' K f e hs (continuousOn_facetFluxU_zero hB hC K hT f z₁.1 z₁.2)
          (continuousOn_evalPolyVec' _ w.2)) (integrable_mortar_dot' K f e hs
          (continuousOn_facetFluxU_zero hB hC K hT f z₂.1 z₂.2) (continuousOn_evalPolyVec' _ w.2))
        (fun x ↦ by
          simpa only [twoFieldFacetFluxU_def, evalPolyVec_add, Pi.add_apply, add_zero] using
            twoFieldHDGFluxU_add _ _ _ (evalPolyVec z₁.1 x.1) (evalPolyVec z₂.1 x.1)
              (evalPolyVec z₁.2 x.1) (evalPolyVec z₂.2 x.1) 0 0)
      simp only [twoFieldCellLocal2_def, Submodule.coe_zero, Pi.zero_apply]
      simp_rw [show ∀ k : Fin d, (fun x ↦ (sys.B k x)ᵀ *ᵥ evalPolyVec (z₁.1 + z₂.1) x +
          sys.C k x *ᵥ evalPolyVec (z₁.2 + z₂.2) x) = fun x ↦ ((sys.B k x)ᵀ *ᵥ evalPolyVec z₁.1 x
          + sys.C k x *ᵥ evalPolyVec z₁.2 x) + ((sys.B k x)ᵀ *ᵥ evalPolyVec z₂.1 x + sys.C k x *ᵥ
          evalPolyVec z₂.2 x) from fun _ ↦ funext fun _ ↦ by
        simp only [evalPolyVec_add, Pi.add_apply, Matrix.mulVec_add]; abel]
      rw [Finset.sum_congr rfl fun k _ ↦ cellL2_add_left_int' _ (integrableOn_open_dot' _
          (continuousOn_BC' hB hC K k z₁.1 z₁.2) (continuousOn_partialDeriv_evalPolyVec' _ k w.2))
          (integrableOn_open_dot' _ (continuousOn_BC' hB hC K k z₂.1 z₂.2)
            (continuousOn_partialDeriv_evalPolyVec' _ k w.2)), Finset.sum_add_distrib,
        cellL2_G_pair_add_left' _ (hB.cell_subset K) sys.Gus_meas sys.Gus_bdd sys.Guu_meas
          sys.Guu_bdd, cellFacetSumMortars_add' M K (fun f e he ↦ hm f (Sum.inl e)
          (M.intGeom_subset_of_mem_facetIntMortars he)) (fun f e he ↦ hm f (Sum.inr e)
          (M.bdryGeom_subset_of_mem_facetBdryMortars he))]; ring
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Prod.fst_add, Prod.snd_add]
    rw [h1L, h2L]; ring
  map_smul' c z := LinearMap.ext fun w ↦ by
    rcases z with ⟨σ, u⟩
    have hsm f x : twoFieldFacetFluxU M sys T K f (c • σ) (c • u) 0 x =
        c • twoFieldFacetFluxU M sys T K f σ u 0 x := by
      simpa only [twoFieldFacetFluxU_def, evalPolyVec_smul, Pi.smul_apply, smul_zero] using
        twoFieldHDGFluxU_smul _ _ _ c (evalPolyVec σ x) (evalPolyVec u x) 0
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
      Prod.smul_mk, twoFieldCellLocal1_zero_eq, twoFieldCellLocal2_def, cellL2Inner_def,
      cellFacetSumMortars_def, MortarMesh.mortarL2Inner_def, Submodule.coe_zero, Pi.zero_apply,
      hsm, evalPolyVec_smul, Pi.smul_apply, Matrix.mulVec_smul, ← smul_add, smul_dotProduct,
      smul_eq_mul, integral_const_mul, mul_add, mul_neg, Finset.mul_sum]
section
variable [Fintype IntMortar] [Fintype BdryMortar]
  (M : MortarMesh d Cell IntMortar BdryMortar) (sys : TwoFieldFriedrichs d mSigma mU)
  (T : ∀ K : Cell, Fin (M.cell K).numFacets → EuclideanSpace ℝ (Fin d) → Matrix (Fin mU) (Fin mU) ℝ)
  (K : Cell) (hB : IsCellwiseC1On M sys.Ω sys.B) (hC : IsCellwiseC1On M sys.Ω sys.C)
  (hT : ∀ f, ContinuousOn (T K f) (M.cell K).closedSet)
  (z w : PolyVec d (M.cellDeg K) mSigma × PolyVec d (M.cellDeg K) mU)
theorem twoFieldLocalBilin_def : twoFieldLocalBilin M sys T K hB hC hT z w =
    twoFieldCellLocal1 M sys K z.1 z.2 0 w.1 + twoFieldCellLocal2 M sys T K z.1 z.2 0 w.2 := by rfl
@[simp] theorem twoFieldLocalBilin_apply : twoFieldLocalBilin M sys T K hB hC hT z w =
    twoFieldCellLocal1 M sys K z.1 z.2 0 w.1 + twoFieldCellLocal2 M sys T K z.1 z.2 0 w.2 := by rfl
end

private lemma mortar_trace_dual {m : ℕ} [Fintype IntMortar] [Fintype BdryMortar]
    (M : MortarMesh d Cell IntMortar BdryMortar) (K : Cell)
    (F : Fin (M.cell K).numFacets → EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin mU) ℝ)
    (hF : ∀ f, ContinuousOn (F f) (M.cell K).closedSet) (uHat : TraceProductSpace M mU) :
    ∃ l : Module.Dual ℝ (PolyVec d (M.cellDeg K) m), ∀ w, l w = cellFacetSumMortars M K
      (fun f e ↦ M.mortarL2Inner (Sum.inl e) (fun x ↦ F f x.1 *ᵥ (uHat (Sum.inl e)).1 x)
        (fun x ↦ evalPolyVec w x.1)) (fun f e ↦ M.mortarL2Inner (Sum.inr e)
        (fun x ↦ F f x.1 *ᵥ (uHat (Sum.inr e)).1 x) (fun x ↦ evalPolyVec w x.1)) := by
  have hadd e f (hs : M.mortarGeom e ⊆ (M.cell K).facet f) (w₁ w₂ : PolyVec d (M.cellDeg K) m) :=
    mortarL2_add_right' M e (g := fun x ↦ evalPolyVec (w₁ + w₂) x.1) (integrable_mortar_trace_eval'
      K f e hs (hF f) (uHat e) (continuousOn_evalPolyVec' _ w₁)) (integrable_mortar_trace_eval' K f
      e hs (hF f) (uHat e) (continuousOn_evalPolyVec' _ w₂)) fun _ ↦ by simp [evalPolyVec_add]
  refine ⟨⟨⟨_, fun w₁ w₂ ↦ cellFacetSumMortars_add' M K
      (fun f e he ↦ hadd (Sum.inl e) f (M.intGeom_subset_of_mem_facetIntMortars he) w₁ w₂)
      (fun f e he ↦ hadd (Sum.inr e) f (M.bdryGeom_subset_of_mem_facetBdryMortars he) w₁ w₂)⟩,
    fun c w ↦ by simp only [RingHom.id_apply, cellFacetSumMortars_def, MortarMesh.mortarL2Inner_def,
      evalPolyVec_smul, Pi.smul_apply, dotProduct_smul, smul_eq_mul, integral_const_mul,
      ← Finset.mul_sum, ← mul_add]⟩, fun _ ↦ rfl⟩
private lemma local_wellPosed_of_ker_eq_zero [Fintype IntMortar] [Fintype BdryMortar]
    (M : MortarMesh d Cell IntMortar BdryMortar) (sys : TwoFieldFriedrichs d mSigma mU)
    (T : ∀ K : Cell, Fin (M.cell K).numFacets → EuclideanSpace ℝ (Fin d) →
      Matrix (Fin mU) (Fin mU) ℝ) (K : Cell) (hB : IsCellwiseC1On M sys.Ω sys.B)
    (hC : IsCellwiseC1On M sys.Ω sys.C) (hT : ∀ f, ContinuousOn (T K f) (M.cell K).closedSet)
    (hker : ∀ σK uK, (∀ w, twoFieldLocalBilin M sys T K hB hC hT (σK, uK) w = 0) →
      σK = 0 ∧ uK = 0) : let B := twoFieldLocalBilin M sys T K hB hC hT; B.Nondegenerate ∧
    (∀ uHat (rhsS : _ →ₗ[ℝ] ℝ) (rhsU : _ →ₗ[ℝ] ℝ), ∃! sol : PolyVec d _ _ × _,
      (∀ wσ, twoFieldCellLocal1 M sys K sol.1 sol.2 uHat wσ = rhsS wσ) ∧
      (∀ wu, twoFieldCellLocal2 M sys T K sol.1 sol.2 uHat wu = rhsU wu)) ∧
    (∀ rhs : _ →ₗ[ℝ] ℝ, ∃! ψ, ∀ δz, B δz ψ = rhs δz) := by
  classical
  have := finiteDimensional_polyVec d (M.cellDeg K) mSigma
  have := finiteDimensional_polyVec d (M.cellDeg K) mU
  have hker' : ∀ z, (∀ w, twoFieldLocalBilin M sys T K hB hC hT z w = 0) → z = 0 := by
    rintro ⟨σK, uK⟩ hz; obtain ⟨rfl, rfl⟩ := hker σK uK hz; rfl
  obtain ⟨hprimal, hadj⟩ := existsUnique_primal_and_adjoint_of_ker_eq_zero hker'
  refine ⟨bilinForm_nondegenerate_of_separatingLeft hker', fun uHat rhsS rhsU ↦ ?_, hadj⟩
  obtain ⟨l1, hl1⟩ := mortar_trace_dual M K (fun f x ↦ twoFieldNormalB sys ((M.cell K).normal f) x)
    (hB.continuousOn_normalFlux K) uHat
  obtain ⟨l2, hl2⟩ := mortar_trace_dual M K (T K) hT uHat
  have h1 σK uK wσ : twoFieldCellLocal1 M sys K σK uK uHat wσ =
      twoFieldCellLocal1 M sys K σK uK 0 wσ + l1 wσ := by
    rw [twoFieldCellLocal1_def, hl1 wσ, twoFieldCellLocal1_zero_eq]
  have h2 σK uK wu : twoFieldCellLocal2 M sys T K σK uK uHat wu =
      twoFieldCellLocal2 M sys T K σK uK 0 wu - l2 wu := by
    have hs f e (hs : M.mortarGeom e ⊆ (M.cell K).facet f) : M.mortarL2Inner e (fun x ↦
          twoFieldFacetFluxU M sys T K f σK uK ((uHat e).1 x) x.1) (fun x ↦ evalPolyVec wu x.1) =
        M.mortarL2Inner e (fun x ↦ twoFieldFacetFluxU M sys T K f σK uK 0 x.1) (fun x ↦
          evalPolyVec wu x.1) - M.mortarL2Inner e (fun x ↦ T K f x.1 *ᵥ (uHat e).1 x) (fun x ↦
          evalPolyVec wu x.1) := by
      have hw := continuousOn_evalPolyVec' (M.cell K) wu
      have h := integral_sub (integrable_mortar_dot' K f e hs
        (continuousOn_facetFluxU_zero hB hC K hT f σK uK) hw)
        (integrable_mortar_trace_eval' K f e hs (hT f) (uHat e) hw)
      simp only [← MortarMesh.mortarL2Inner_def, ← sub_dotProduct] at h
      simpa only [twoFieldFacetFluxU_def, twoFieldHDGFluxU_def, sub_zero, ← Matrix.mulVec_sub,
        add_sub_assoc] using h
    simp only [twoFieldCellLocal2_def, Submodule.coe_zero, Pi.zero_apply, hl2 wu,
      cellFacetSumMortars_def, Finset.sum_congr rfl fun f _ ↦ congrArg₂ (· + ·)
        (Finset.sum_congr rfl fun e he ↦ hs f (Sum.inl e)
          (M.intGeom_subset_of_mem_facetIntMortars he))
        (Finset.sum_congr rfl fun e he ↦ hs f (Sum.inr e)
          (M.bdryGeom_subset_of_mem_facetBdryMortars he)),
      Finset.sum_sub_distrib, Finset.sum_add_distrib]; ring
  let rhs : Module.Dual ℝ (PolyVec d (M.cellDeg K) mSigma × PolyVec d (M.cellDeg K) mU) :=
    ((rhsS - l1).comp (LinearMap.fst ℝ _ _)) + ((rhsU + l2).comp (LinearMap.snd ℝ _ _))
  obtain ⟨sol, hsol, huniq⟩ := hprimal rhs
  refine ⟨sol, ⟨fun wσ ↦ ?_, fun wu ↦ ?_⟩, fun z hz ↦ huniq z fun w ↦ ?_⟩
  · have h := hsol (wσ, 0); simp only [twoFieldLocalBilin_apply, twoFieldCellLocal2_zero_right,
      add_zero, rhs, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply,
      LinearMap.fst_apply, LinearMap.snd_apply, map_zero] at h; rw [h1, h]; ring
  · have h := hsol (0, wu); simp only [twoFieldLocalBilin_apply, twoFieldCellLocal1_zero_right,
      zero_add, rhs, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.fst_apply,
      LinearMap.snd_apply, map_zero] at h; rw [h2, h]; ring
  · have ha := hz.1 w.1; have hb := hz.2 w.2; simp only [twoFieldLocalBilin_apply, rhs,
      LinearMap.add_apply, LinearMap.comp_apply, LinearMap.fst_apply, LinearMap.snd_apply,
      LinearMap.sub_apply, h1, h2] at ha hb ⊢; linarith
section QuadLB
variable (M : MortarMesh d Cell IntMortar BdryMortar) (sys : TwoFieldFriedrichs d mSigma mU)
  (hsub : ∀ K : Cell, (M.cell K).openSet ⊆ sys.Ω)
  (hB_const : ∀ k : Fin d, ∃ B₀ : Matrix (Fin mSigma) (Fin mU) ℝ, ∀ x, sys.B k x = B₀)
include hsub hB_const
private lemma cellQuadForm_lowerBound' {cS cU : ℝ}
    (hcoerc : ∀ᵐ x ∂volume.restrict sys.Ω, ∀ z : Fin mSigma ⊕ Fin mU → ℝ, 2 * (cS *
      ((z ∘ Sum.inl) ⬝ᵥ (z ∘ Sum.inl)) + cU * ((z ∘ Sum.inr) ⬝ᵥ (z ∘ Sum.inr))) ≤
      z ⬝ᵥ ((sys.toOneField.G x + (sys.toOneField.G x)ᵀ + matDiv sys.toOneField.A x) *ᵥ z))
    (K : Cell) (σK : PolyVec d (M.cellDeg K) mSigma) (uK : PolyVec d (M.cellDeg K) mU) :
    cS * cellL2Inner (M.cell K) (evalPolyVec σK) (evalPolyVec σK) + cU * cellL2Inner (M.cell K)
      (evalPolyVec uK) (evalPolyVec uK) ≤ twoFieldCellQuadForm M sys K σK uK := by
  let ev x := Sum.elim (evalPolyVec σK x) (evalPolyVec uK x)
  have hint_q : IntegrableOn (fun x ↦ ((sys.toOneField.G x + (sys.toOneField.G x)ᵀ +
      matDiv sys.toOneField.A x) *ᵥ ev x) ⬝ᵥ ev x) (M.cell K).openSet := by
    refine IntegrableOn.congr_fun ((((integrableOn_G_pair' (M.cell K) (hsub K) sys.Gss_meas
        sys.Gss_bdd sys.Gsu_meas sys.Gsu_bdd σK uK σK).add (integrableOn_G_pair' (M.cell K)
        (hsub K) sys.Gus_meas sys.Gus_bdd sys.Guu_meas sys.Guu_bdd σK uK uK)).const_mul 2).add
        (integrableOn_matMul_evalPolyVec (M.cell K) (hsub K) (aestronglyMeasurable_matDiv sys.C _)
          sys.divC_bdd uK uK)) (fun x _ ↦ ?_) (M.cell K).isOpen_openSet.measurableSet
    have ht : ((sys.toOneField.G x)ᵀ *ᵥ ev x) ⬝ᵥ ev x = (sys.toOneField.G x *ᵥ ev x) ⬝ᵥ ev x := by
      rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        Matrix.transpose_transpose, dotProduct_comm]
    have hsum (a c : Fin mSigma → ℝ) (b d : Fin mU → ℝ) :
        Sum.elim a b ⬝ᵥ Sum.elim c d = a ⬝ᵥ c + b ⬝ᵥ d := by simp [dotProduct]
    have hApt : (matDiv sys.toOneField.A x *ᵥ ev x) ⬝ᵥ ev x =
        (matDiv sys.C x *ᵥ evalPolyVec uK x) ⬝ᵥ evalPolyVec uK x := by
      rw [sys.matDiv_toOneField_A, matDiv_const hB_const x, Matrix.transpose_zero,
        Matrix.fromBlocks_mulVec]; simp [ev, dotProduct]
    simp only [Pi.add_apply, Matrix.add_mulVec, add_dotProduct, ht, ev, sys.toOneField_G_mulVec,
      hsum, hApt]; ring
  have hint_s := (integrableOn_open_dot' (M.cell K) (continuousOn_evalPolyVec' _ σK)
    (continuousOn_evalPolyVec' _ σK)).const_mul cS
  have hint_u := (integrableOn_open_dot' (M.cell K) (continuousOn_evalPolyVec' _ uK)
    (continuousOn_evalPolyVec' _ uK)).const_mul cU
  have hmono := integral_mono_ae ((hint_s.add hint_u).const_mul 2) hint_q <| by
    filter_upwards [hcoerc.filter_mono (ae_mono (Measure.restrict_mono (hsub K) le_rfl))] with x hx
    simpa only [ev, Sum.elim_comp_inl, Sum.elim_comp_inr, dotProduct_comm _ (_ *ᵥ _),
      Pi.add_apply] using hx (ev x)
  have hadd := integral_add hint_s hint_u; simp only [integral_const_mul] at hadd
  simp only [Pi.add_apply, integral_const_mul] at hmono
  rw [twoFieldCellQuadForm_def, cellL2Inner_def, cellL2Inner_def]; linarith
private lemma cellQuadForm_full_lowerBound {μ₀ : ℝ} (hcoerc : ∀ᵐ x ∂volume.restrict sys.Ω,
      ∀ v : Fin mSigma ⊕ Fin mU → ℝ, 2 * μ₀ * (v ⬝ᵥ v) ≤ v ⬝ᵥ ((sys.toOneField.G x +
        (sys.toOneField.G x)ᵀ + matDiv sys.toOneField.A x) *ᵥ v))
    (K : Cell) (σK : PolyVec d (M.cellDeg K) mSigma) (uK : PolyVec d (M.cellDeg K) mU) :
    μ₀ * (cellL2Inner (M.cell K) (evalPolyVec σK) (evalPolyVec σK) + cellL2Inner (M.cell K)
      (evalPolyVec uK) (evalPolyVec uK)) ≤ twoFieldCellQuadForm M sys K σK uK := by
  have h := cellQuadForm_lowerBound' M sys hsub hB_const (cS := μ₀) (cU := μ₀) (hcoerc.mono fun x hx
    z ↦ by have hz := hx z; rw [show z ⬝ᵥ z = (z ∘ Sum.inl) ⬝ᵥ (z ∘ Sum.inl) + (z ∘ Sum.inr) ⬝ᵥ
      (z ∘ Sum.inr) by simp [dotProduct, Fintype.sum_sum_type]] at hz; linarith) K σK uK; linarith
private lemma cellQuadForm_partial_lowerBound {μ₀ : ℝ} (hcoerc : ∀ᵐ x ∂volume.restrict sys.Ω,
      ∀ z : Fin mSigma ⊕ Fin mU → ℝ, 2 * μ₀ * ((z ∘ Sum.inl) ⬝ᵥ (z ∘ Sum.inl)) ≤
        z ⬝ᵥ ((sys.toOneField.G x + (sys.toOneField.G x)ᵀ + matDiv sys.toOneField.A x) *ᵥ z))
    (K : Cell) (σK : PolyVec d (M.cellDeg K) mSigma) (uK : PolyVec d (M.cellDeg K) mU) :
    μ₀ * cellL2Inner (M.cell K) (evalPolyVec σK) (evalPolyVec σK) ≤
      twoFieldCellQuadForm M sys K σK uK := by
  have h := cellQuadForm_lowerBound' M sys hsub hB_const (cS := μ₀) (cU := 0)
    (hcoerc.mono fun x hx z ↦ by linarith [hx z]) K σK uK; linarith
end QuadLB
private abbrev stabOp' (M : MortarMesh d Cell IntMortar BdryMortar)
    (sys : TwoFieldFriedrichs d mSigma mU) (T : ∀ K : Cell, Fin (M.cell K).numFacets →
      EuclideanSpace ℝ (Fin d) → Matrix (Fin mU) (Fin mU) ℝ) (K : Cell)
    (f : Fin (M.cell K).numFacets) (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin mU) (Fin mU) ℝ :=
  (1 / 2 : ℝ) • twoFieldNormalC sys ((M.cell K).normal f) x + T K f x
private abbrev bdryStabOp' (M : MortarMesh d Cell IntMortar BdryMortar)
    (sys : TwoFieldFriedrichs d mSigma mU) (ρ : BdryMortar → EuclideanSpace ℝ (Fin d) → ℝ)
    (e : BdryMortar) (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin mU) (Fin mU) ℝ :=
  (1 / 2 : ℝ) • twoFieldNormalC sys ((M.cell (M.bdryCell e)).normal (M.bdryFacet e)) x +
    ρ e x • (1 : Matrix (Fin mU) (Fin mU) ℝ)
private abbrev mQuad' (M : MortarMesh d Cell IntMortar BdryMortar) (P : EuclideanSpace ℝ (Fin d) →
    Matrix (Fin mU) (Fin mU) ℝ) (e : IntMortar ⊕ BdryMortar) (v : M.mortarGeom e → Fin mU → ℝ) :
    ℝ := M.mortarL2Inner e (fun x ↦ P x.1 *ᵥ v x) v
private lemma mortarL2Inner_quad_nonneg (M : MortarMesh d Cell IntMortar BdryMortar)
    (e : IntMortar ⊕ BdryMortar) (P : EuclideanSpace ℝ (Fin d) → Matrix (Fin mU) (Fin mU) ℝ)
    (hP : ∀ x ∈ M.mortarGeom e, IsQuadNonneg (P x)) (v : M.mortarGeom e → Fin mU → ℝ) :
    0 ≤ mQuad' M P e v := by
  dsimp only [mQuad']; rw [MortarMesh.mortarL2Inner_def]
  exact integral_nonneg fun x ↦ by rw [dotProduct_comm]; exact hP x.1 x.2 (v x)
private lemma cellFacetSum_stabOp_nonneg' [Fintype IntMortar] [Fintype BdryMortar]
    (M : MortarMesh d Cell IntMortar BdryMortar) (sys : TwoFieldFriedrichs d mSigma mU)
    (T : ∀ K : Cell, Fin (M.cell K).numFacets → EuclideanSpace ℝ (Fin d) →
      Matrix (Fin mU) (Fin mU) ℝ) (K : Cell) (hT_nn : ∀ f, ∀ x ∈ (M.cell K).closedSet,
      IsQuadNonneg (stabOp' M sys T K f x)) (uK : PolyVec d (M.cellDeg K) mU) :
    0 ≤ cellFacetSumMortars M K
      (fun f e ↦ mQuad' M (stabOp' M sys T K f) (Sum.inl e) (fun x ↦ evalPolyVec uK x.1))
      (fun f e ↦ mQuad' M (stabOp' M sys T K f) (Sum.inr e) (fun x ↦ evalPolyVec uK x.1)) := by
  rw [cellFacetSumMortars_def]; exact Finset.sum_nonneg fun f _ ↦ add_nonneg
    (Finset.sum_nonneg fun e he ↦ mortarL2Inner_quad_nonneg M (Sum.inl e) _ (fun x hx ↦ hT_nn f x
      ((M.cell K).facet_subset_closedSet f (M.intGeom_subset_of_mem_facetIntMortars he hx))) _)
    (Finset.sum_nonneg fun e he ↦ mortarL2Inner_quad_nonneg M (Sum.inr e) _ (fun x hx ↦ hT_nn f x
      ((M.cell K).facet_subset_closedSet f (M.bdryGeom_subset_of_mem_facetBdryMortars he hx))) _)
private lemma cellFacetSum_stabOp_eq_zero' [Fintype IntMortar] [Fintype BdryMortar]
    (M : MortarMesh d Cell IntMortar BdryMortar) (sys : TwoFieldFriedrichs d mSigma mU)
    (T : ∀ K : Cell, Fin (M.cell K).numFacets → EuclideanSpace ℝ (Fin d) →
      Matrix (Fin mU) (Fin mU) ℝ) (K : Cell) (hT_nn : ∀ f, ∀ x ∈ (M.cell K).closedSet,
      IsQuadNonneg (stabOp' M sys T K f x)) (uK : PolyVec d (M.cellDeg K) mU)
    (h0 : cellFacetSumMortars M K (fun f e ↦ mQuad' M (stabOp' M sys T K f) (Sum.inl e)
      (fun x ↦ evalPolyVec uK x.1)) (fun f e ↦ mQuad' M (stabOp' M sys T K f) (Sum.inr e)
      (fun x ↦ evalPolyVec uK x.1)) = 0) :
    (∀ f, ∀ e ∈ M.facetIntMortars K f, mQuad' M (stabOp' M sys T K f) (Sum.inl e)
      (fun x ↦ evalPolyVec uK x.1) = 0) ∧ (∀ f, ∀ e ∈ M.facetBdryMortars K f,
      mQuad' M (stabOp' M sys T K f) (Sum.inr e) (fun x ↦ evalPolyVec uK x.1) = 0) := by
  have hI f e he := mortarL2Inner_quad_nonneg M (Sum.inl e) (stabOp' M sys T K f) (fun x hx ↦
    hT_nn f x ((M.cell K).facet_subset_closedSet f (M.intGeom_subset_of_mem_facetIntMortars he hx)))
    (fun x ↦ evalPolyVec uK x.1)
  have hB f e he := mortarL2Inner_quad_nonneg M (Sum.inr e) (stabOp' M sys T K f) (fun x hx ↦
    hT_nn f x ((M.cell K).facet_subset_closedSet f (M.bdryGeom_subset_of_mem_facetBdryMortars he
    hx))) (fun x ↦ evalPolyVec uK x.1)
  rw [cellFacetSumMortars_def] at h0
  have hf f := (add_eq_zero_iff_of_nonneg (Finset.sum_nonneg (hI f)) (Finset.sum_nonneg (hB f))).1
    ((Finset.sum_eq_zero_iff_of_nonneg fun f' _ ↦ add_nonneg (Finset.sum_nonneg (hI f'))
      (Finset.sum_nonneg (hB f'))).1 h0 f (Finset.mem_univ f))
  exact ⟨fun f e he ↦ (Finset.sum_eq_zero_iff_of_nonneg (hI f)).1 (hf f).1 e he,
    fun f e he ↦ (Finset.sum_eq_zero_iff_of_nonneg (hB f)).1 (hf f).2 e he⟩
private lemma twoField_local_energy_eq_cell' [Fintype IntMortar] [Fintype BdryMortar]
    {M : MortarMesh d Cell IntMortar BdryMortar} {sys : TwoFieldFriedrichs d mSigma mU}
    (T : ∀ K : Cell, Fin (M.cell K).numFacets → EuclideanSpace ℝ (Fin d) →
      Matrix (Fin mU) (Fin mU) ℝ) (hB : IsCellwiseC1On M sys.Ω sys.B)
    (hC : IsCellwiseC1On M sys.Ω sys.C) (K : Cell) (hT : ∀ f, ContinuousOn (T K f) (M.cell
      K).closedSet) (hB_const : ∀ k : Fin d, ∃ B₀ : Matrix (Fin mSigma) (Fin mU) ℝ,
      ∀ x, sys.B k x = B₀) (σK : PolyVec d (M.cellDeg K) mSigma) (uK : PolyVec d (M.cellDeg K) mU) :
    twoFieldCellLocal1 M sys K σK uK 0 σK + twoFieldCellLocal2 M sys T K σK uK 0 uK =
      twoFieldCellQuadForm M sys K σK uK + cellFacetSumMortars M K (fun f e ↦ mQuad' M
        (stabOp' M sys T K f) (Sum.inl e) (fun x ↦ evalPolyVec uK x.1)) (fun f e ↦ mQuad' M
        (stabOp' M sys T K f) (Sum.inr e) (fun x ↦ evalPolyVec uK x.1)) := by
  classical
  let T' (K' : Cell) (f : Fin (M.cell K').numFacets) (x : EuclideanSpace ℝ (Fin d)) :=
    if h : K' = K then T K (h ▸ f) x else 0
  have hT'_cont K' f : ContinuousOn (T' K' f) (M.cell K').closedSet := by
    by_cases h : K' = K
    · subst h; simpa [T'] using hT f
    · simpa [T', h] using continuousOn_const
  simpa only [twoFieldCellLocal2_def, twoFieldHDGFluxU_def, show ∀ f x, T' K f x = T K f x
    from fun f x ↦ by simp [T']] using twoField_local_energy_eq T' hB hC hT'_cont hB_const K σK uK
end LocalBilinAndHelpers

/-! ### 3. Full Coercivity Local Well-Posedness -/

section FullCoercivityLocal
variable {d mSigma mU : ℕ} {Cell IntMortar BdryMortar : Type*}

/-- **Local well-posedness with full coercivity** (`lem:Fds_two_full_hp_localCon`): under
`(A.1)–(A.6)`, `(1/2) C_n + T ≥ 0`, and constant `B_k`, the local two-field problem on cell `K`
is nondegenerate and admits unique primal and adjoint solutions. -/
theorem twoField_full_local_wellPosed [Fintype IntMortar] [Fintype BdryMortar]
    (M : MortarMesh d Cell IntMortar BdryMortar) (sys : TwoFieldFriedrichs d mSigma mU)
    (T : ∀ K : Cell, Fin (M.cell K).numFacets → EuclideanSpace ℝ (Fin d) →
      Matrix (Fin mU) (Fin mU) ℝ)
    (hB : IsCellwiseC1On M sys.Ω sys.B) (hC : IsCellwiseC1On M sys.Ω sys.C)
    (hcoerc : IsFullyCoercive sys.toOneField) (K : Cell)
    (hT_cont : ∀ f, ContinuousOn (T K f) (M.cell K).closedSet)
    (hT_nn : ∀ f, ∀ x ∈ (M.cell K).closedSet,
      IsQuadNonneg ((1 / 2 : ℝ) • twoFieldNormalC sys ((M.cell K).normal f) x + T K f x))
    (hB_const : ∀ k : Fin d, ∃ B₀ : Matrix (Fin mSigma) (Fin mU) ℝ, ∀ x, sys.B k x = B₀) :
    let B := twoFieldLocalBilin M sys T K hB hC hT_cont
    B.Nondegenerate ∧ (∀ uHat (rhsS : _ →ₗ[ℝ] ℝ) (rhsU : _ →ₗ[ℝ] ℝ),
      ∃! sol : PolyVec d _ _ × _, (∀ wσ, twoFieldCellLocal1 M sys K sol.1 sol.2 uHat wσ =
        rhsS wσ) ∧ (∀ wu, twoFieldCellLocal2 M sys T K sol.1 sol.2 uHat wu = rhsU wu)) ∧
      (∀ rhs : _ →ₗ[ℝ] ℝ, ∃! ψ, ∀ δz, B δz ψ = rhs δz) := by
  refine local_wellPosed_of_ker_eq_zero M sys T K hB hC hT_cont fun σK uK hz ↦ ?_
  have hzz := hz (σK, uK); simp only [twoFieldLocalBilin_apply] at hzz
  have hen := twoField_local_energy_eq_cell' T hB hC K hT_cont hB_const σK uK
  have hm_nn := cellFacetSum_stabOp_nonneg' M sys T K hT_nn uK
  obtain ⟨μ₀, hμ₀, hco⟩ := hcoerc; rw [TwoFieldFriedrichs.toOneField_Ω] at hco
  have hlow := cellQuadForm_full_lowerBound M sys hB.cell_subset hB_const hco K σK uK
  have hs_nn := cellL2Inner_self_nonneg (M.cell K) (evalPolyVec σK)
  have hu_nn := cellL2Inner_self_nonneg (M.cell K) (evalPolyVec uK)
  exact ⟨(cellL2Inner_self_eq_zero_iff (M.cell K) σK).1 (by nlinarith),
    (cellL2Inner_self_eq_zero_iff (M.cell K) uK).1 (by nlinarith)⟩
end FullCoercivityLocal

/-! ### 4. Full Coercivity Global Split-Mortar Counterexample and Repairs -/

section WellPosedHelpers
variable {d mSigma mU : ℕ} {Cell IntMortar BdryMortar : Type*}

private lemma unitSquare_hab' : ∀ i : Fin 2, (![0, 0] : Fin 2 → ℝ) i < (![1, 1] : Fin 2 → ℝ) i :=
  fun i ↦ by fin_cases i <;> norm_num
private lemma polyVec_eq_const_of_deg_zero {deg m : ℕ} (hdeg : deg = 0) (u : PolyVec d deg m) :
    u = constPolyVec d deg (evalPolyVec u 0) := by
  subst hdeg; refine cell_constant_of_pderiv_eq_zero u fun k ↦ ?_; ext j : 1; apply Subtype.ext
  ext mon; simp only [pderivPolyVec_def, MvPolynomial.coeff_pderiv]; by_contra hne
  have hle := MvPolynomial.le_totalDegree
    (MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hne))
  have h0 : (u j).1.totalDegree ≤ 0 := (MvPolynomial.mem_restrictTotalDegree _ _ _).1 (u j).2
  have hsum : (mon + Finsupp.single k 1).sum (fun _ e ↦ e) = mon.sum (fun _ e ↦ e) + 1 := by
    rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), Finsupp.sum_single_index rfl]
  omega
private lemma constPolyVec_zero' {deg m : ℕ} : constPolyVec d deg (0 : Fin m → ℝ) = 0 := by
  ext j : 1; apply Subtype.ext; simp [constPolyVec_def]
private lemma cellDeg_le_mortarDeg_of_mem_facetIntMortars [Fintype IntMortar]
    {M : MortarMesh d Cell IntMortar BdryMortar} {K : Cell} {f : Fin (M.cell K).numFacets}
    {e : IntMortar} (he : e ∈ M.facetIntMortars K f) : M.cellDeg K ≤ M.mortarDeg (Sum.inl e) := by
  rcases (M.mem_facetIntMortars_iff).1 he with hL | hR <;> [obtain ⟨rfl, _⟩ := Sigma.ext_iff.1 hL;
    obtain ⟨rfl, _⟩ := Sigma.ext_iff.1 hR] <;> [exact M.cellDeg_left_le_mortarDeg e;
    exact M.cellDeg_right_le_mortarDeg e]
private lemma cellDeg_le_mortarDeg_of_mem_facetBdryMortars [Fintype BdryMortar]
    {M : MortarMesh d Cell IntMortar BdryMortar} {K : Cell} {f : Fin (M.cell K).numFacets}
    {e : BdryMortar} (he : e ∈ M.facetBdryMortars K f) : M.cellDeg K ≤ M.mortarDeg (Sum.inr e) := by
  obtain ⟨rfl, _⟩ := Sigma.ext_iff.1 ((M.mem_facetBdryMortars_iff).1 he)
  exact M.cellDeg_bdry_le_mortarDeg e
private lemma mortar_normal_ne_zero' (M : MortarMesh d Cell IntMortar BdryMortar)
    (e : IntMortar ⊕ BdryMortar) : (fun k ↦ M.mortarNormal e k) ≠ 0 := fun h0 ↦ by
  have hu := (M.cell (M.mortarCell e)).unit_normal (M.mortarFacet e)
  have hz : (M.cell (M.mortarCell e)).normal (M.mortarFacet e) = 0 := by ext k; exact congrFun h0 k
  rw [hz, norm_zero] at hu; norm_num at hu
private lemma isCellwiseC1On_const' {m n : ℕ} (M : MortarMesh d Cell IntMortar BdryMortar)
    (A : Fin d → EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin n) ℝ)
    (hconst : ∀ k, ∃ A₀, ∀ x, A k x = A₀) : IsCellwiseC1On M Set.univ A :=
  (isCellwiseC1On_iff M Set.univ A).2 ⟨fun _ ↦ Set.subset_univ _, fun _ ↦ ⟨Set.univ, isOpen_univ,
    Set.subset_univ _, fun k _ _ ↦ by
      obtain ⟨A₀, h⟩ := hconst k; simp_rw [h]; exact contDiffOn_const⟩⟩
private lemma ce_isAdmissibleBdryOp' {M : MortarMesh 2 (Fin 1) Empty (Fin 2 ⊕ Fin 2)}
    {sys : TwoFieldFriedrichs 2 2 1} {ρ : Fin 2 ⊕ Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hB0 : ∀ k x, sys.B k x = canonicalBasisColVec 2 k) (hC0 : ∀ k x, sys.C k x = 0)
    (hρ0 : ∀ e x, ρ e x = 0) (e : Fin 2 ⊕ Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    let Bn := twoFieldNormalB sys (M.mortarNormal (Sum.inr e)) x
    let Cn := twoFieldNormalC sys (M.mortarNormal (Sum.inr e)) x
    let An := Matrix.fromBlocks 0 Bn Bnᵀ Cn
    if M.bdryKind e = .dirichlet then IsAdmissibleBdryOp An (twoFieldBdryOp 1 Bn (1 + Cn))
    else IsAdmissibleBdryOp An (twoFieldBdryOp (-1) Bn ((2 * ρ e x) • 1 + Cn)) := by
  have hCn : twoFieldNormalC sys (M.mortarNormal (Sum.inr e)) x = 0 := by
    rw [twoFieldNormalC_def, normalFluxOp_def]; simp [hC0]
  have hBn : twoFieldNormalB sys (M.mortarNormal (Sum.inr e)) x =
      ∑ k : Fin 2, M.mortarNormal (Sum.inr e) k • canonicalBasisColVec 2 k := by
    rw [twoFieldNormalB_def, normalFluxOp_def]; simp_rw [hB0]
  dsimp only; rw [hCn, hBn]; by_cases he : M.bdryKind e = .dirichlet <;>
    simp only [he, ↓reduceIte, hρ0, mul_zero, zero_smul, add_zero]
  · exact isAdmissibleBdryOp_twoFieldBdryOp_of_jointlyInjectiveCol (Or.inl rfl)
      (jointlyInjectiveCol_canonicalBasisColVec 2) (mortar_normal_ne_zero' M (Sum.inr e)) 0
      (IsQuadNonneg.of_posSemidef Matrix.PosSemidef.one)
  · exact isAdmissibleBdryOp_twoFieldBdryOp_of_jointlyInjectiveCol (Or.inr rfl)
      (jointlyInjectiveCol_canonicalBasisColVec 2) (mortar_normal_ne_zero' M (Sum.inr e)) 0
      (fun _ ↦ by simp)
private lemma global_wellPosed_of_ker_eq_zero [Fintype Cell] [Fintype IntMortar]
    [Fintype BdryMortar] (M : MortarMesh d Cell IntMortar BdryMortar)
    (sys : TwoFieldFriedrichs d mSigma mU) (T : ∀ K : Cell, Fin (M.cell K).numFacets →
      EuclideanSpace ℝ (Fin d) → Matrix (Fin mU) (Fin mU) ℝ)
    (ρ : BdryMortar → EuclideanSpace ℝ (Fin d) → ℝ) (hB : IsCellwiseC1On M sys.Ω sys.B)
    (hC : IsCellwiseC1On M sys.Ω sys.C) (hT : ∀ K f, ContinuousOn (T K f) (M.cell K).closedSet)
    (hρ : ∀ e, M.bdryKind e ≠ .dirichlet → ContinuousOn (ρ e) (M.cell (M.bdryCell e)).closedSet)
    (hker : ∀ σ u uHat, (∀ w, twoFieldPrimalBilinFun M sys T ρ (σ, u, uHat) w = 0) →
      σ = 0 ∧ u = 0 ∧ uHat = 0) : let B := twoFieldPrimalBilin M sys T ρ hB hC hT hρ;
    (∀ rhs : _ →ₗ[ℝ] ℝ, ∃! sol, ∀ test, B sol test = rhs test) ∧
      (∀ rhs : _ →ₗ[ℝ] ℝ, ∃! ψ, ∀ δz, B δz ψ = rhs δz) := by
  have := finiteDimensional_twoFieldPrimalSpace M mSigma mU
  refine existsUnique_primal_and_adjoint_of_ker_eq_zero fun ⟨σ, u, uHat⟩ hz ↦ ?_
  obtain ⟨rfl, rfl, rfl⟩ := hker σ u uHat fun w ↦ by simpa [twoFieldPrimalBilin_apply] using hz w
  rfl
private lemma dirichlet_trace_eq_zero_of_sol [Fintype Cell] [Fintype IntMortar]
    [Fintype BdryMortar] {M : MortarMesh d Cell IntMortar BdryMortar}
    {sys : TwoFieldFriedrichs d mSigma mU} {T : ∀ K : Cell, Fin (M.cell K).numFacets →
      EuclideanSpace ℝ (Fin d) → Matrix (Fin mU) (Fin mU) ℝ} {ρ : BdryMortar →
      EuclideanSpace ℝ (Fin d) → ℝ} {σ : VolumeSpace M mSigma} {u : VolumeSpace M mU}
    {uHat : TraceProductSpace M mU} (hsol : ∀ w, twoFieldPrimalBilinFun M sys T ρ (σ, u, uHat) w
      = 0) : ∀ e : BdryMortar, M.bdryKind e = .dirichlet → uHat (Sum.inr e) = 0 := fun e he ↦ by
  have heq := (twoFieldPrimalBilin_iff_equations M sys T ρ 0 0 0 0 σ u uHat).1 fun w ↦ by
    rw [hsol w, twoFieldPrimalRhsFun_zero]
  exact (M.mortarL2Inner_self_eq_zero_iff (Sum.inr e) (uHat (Sum.inr e))).1 <|
    (heq.2.2.2.2 e he (uHat (Sum.inr e))).trans (M.mortarL2Inner_zero_left (Sum.inr e) _)
private lemma global_energy_terms_eq_zero [Fintype Cell] [Fintype IntMortar] [Fintype BdryMortar]
    {M : MortarMesh d Cell IntMortar BdryMortar} {sys : TwoFieldFriedrichs d mSigma mU}
    {T : ∀ K : Cell, Fin (M.cell K).numFacets → EuclideanSpace ℝ (Fin d) →
      Matrix (Fin mU) (Fin mU) ℝ} {ρ : BdryMortar → EuclideanSpace ℝ (Fin d) → ℝ}
    {σ : VolumeSpace M mSigma} {u : VolumeSpace M mU} {uHat : TraceProductSpace M mU}
    (hT_nn : ∀ K f, ∀ x ∈ (M.cell K).closedSet, IsQuadNonneg (stabOp' M sys T K f x))
    (hM1 : ∀ e : BdryMortar, M.bdryKind e ≠ .dirichlet → ∀ x ∈ M.bdryGeom e,
      IsQuadNonneg (bdryStabOp' M sys ρ e x))
    (hquad_nn : ∀ K, 0 ≤ twoFieldCellQuadForm M sys K (σ K) (u K))
    (hen : twoFieldGlobalEnergyRHS M sys T ρ σ u uHat = 0) :
    (∀ K, twoFieldCellQuadForm M sys K (σ K) (u K) = 0) ∧
    (∀ e : IntMortar, mQuad' M (stabOp' M sys T (M.intLeftCell e) (M.intLeftFacet e)) (Sum.inl e)
        (fun x ↦ evalPolyVec (u (M.intLeftCell e)) x.1 - (uHat (Sum.inl e)).1 x) = 0 ∧
      mQuad' M (stabOp' M sys T (M.intRightCell e) (M.intRightFacet e)) (Sum.inl e)
        (fun x ↦ evalPolyVec (u (M.intRightCell e)) x.1 - (uHat (Sum.inl e)).1 x) = 0) ∧
    (∀ e : BdryMortar, M.bdryKind e = .dirichlet → mQuad' M (stabOp' M sys T (M.bdryCell e)
      (M.bdryFacet e)) (Sum.inr e) (fun x ↦ evalPolyVec (u (M.bdryCell e)) x.1) = 0) ∧
    (∀ e : BdryMortar, M.bdryKind e ≠ .dirichlet → mQuad' M (stabOp' M sys T (M.bdryCell e)
        (M.bdryFacet e)) (Sum.inr e) (fun x ↦ evalPolyVec (u (M.bdryCell e)) x.1 -
          (uHat (Sum.inr e)).1 x) = 0 ∧
      mQuad' M (bdryStabOp' M sys ρ e) (Sum.inr e) (uHat (Sum.inr e)).1 = 0) := by
  have hst K f e (hs : M.mortarGeom e ⊆ (M.cell K).facet f) v := mortarL2Inner_quad_nonneg M e _
    (fun x hx ↦ hT_nn K f x ((M.cell K).facet_subset_closedSet f (hs hx))) v
  let dL (e : IntMortar) (x : M.mortarGeom (Sum.inl e)) :=
    evalPolyVec (u (M.intLeftCell e)) x.1 - (uHat (Sum.inl e)).1 x
  let dR (e : IntMortar) (x : M.mortarGeom (Sum.inl e)) :=
    evalPolyVec (u (M.intRightCell e)) x.1 - (uHat (Sum.inl e)).1 x
  let bT (e : BdryMortar) := if M.bdryKind e = .dirichlet then mQuad' M (stabOp' M sys T
      (M.bdryCell e) (M.bdryFacet e)) (Sum.inr e) (fun x ↦ evalPolyVec (u (M.bdryCell e)) x.1)
    else mQuad' M (stabOp' M sys T (M.bdryCell e) (M.bdryFacet e)) (Sum.inr e) (fun x ↦
      evalPolyVec (u (M.bdryCell e)) x.1 - (uHat (Sum.inr e)).1 x) +
      mQuad' M (bdryStabOp' M sys ρ e) (Sum.inr e) (uHat (Sum.inr e)).1
  have hB_nn e : 0 ≤ bT e := by
    dsimp only [bT]; split_ifs with he <;>
      [exact hst _ _ (Sum.inr e) (M.bdryGeom_subset e) _;
       exact add_nonneg (hst _ _ (Sum.inr e) (M.bdryGeom_subset e) _)
         (mortarL2Inner_quad_nonneg M (Sum.inr e) _ (hM1 e he) _)]
  have hI_nn (e : IntMortar) := add_nonneg (hst _ _ (Sum.inl e) (M.intGeom_subset_left e) (dL e))
    (hst _ _ (Sum.inl e) (M.intGeom_subset_right e) (dR e))
  rw [twoFieldGlobalEnergyRHS_def] at hen
  obtain ⟨h1, hB0⟩ := (add_eq_zero_iff_of_nonneg (add_nonneg (Finset.sum_nonneg fun K _ ↦
    hquad_nn K) (Finset.sum_nonneg fun e _ ↦ hI_nn e)) (Finset.sum_nonneg fun e _ ↦ hB_nn e)).1 hen
  obtain ⟨hQ0, hI0⟩ := (add_eq_zero_iff_of_nonneg (Finset.sum_nonneg fun K _ ↦ hquad_nn K)
    (Finset.sum_nonneg fun e _ ↦ hI_nn e)).1 h1
  have hIs := (Finset.sum_eq_zero_iff_of_nonneg fun e _ ↦ hI_nn e).1 hI0
  have hBs := (Finset.sum_eq_zero_iff_of_nonneg fun e _ ↦ hB_nn e).1 hB0
  refine ⟨fun K ↦ (Finset.sum_eq_zero_iff_of_nonneg fun K _ ↦ hquad_nn K).1 hQ0 K (by simp),
    fun e ↦ (add_eq_zero_iff_of_nonneg (hst _ _ (Sum.inl e) (M.intGeom_subset_left e) (dL e))
      (hst _ _ (Sum.inl e) (M.intGeom_subset_right e) (dR e))).1 (hIs e (Finset.mem_univ e)),
    fun e he ↦ (by simpa only [bT, he, ↓reduceIte] using hBs e (Finset.mem_univ e)),
    fun e he ↦ (add_eq_zero_iff_of_nonneg (hst _ _ (Sum.inr e) (M.bdryGeom_subset e) _)
      (mortarL2Inner_quad_nonneg M (Sum.inr e) _ (hM1 e he) _)).1
      (by simpa only [bT, he, ↓reduceIte] using hBs e (Finset.mem_univ e))⟩
private lemma quad_zero_on_cellFacet_mortar (M : MortarMesh d Cell IntMortar BdryMortar)
    (sys : TwoFieldFriedrichs d mSigma mU) (T : ∀ K : Cell, Fin (M.cell K).numFacets →
      EuclideanSpace ℝ (Fin d) → Matrix (Fin mU) (Fin mU) ℝ) (hC : IsCellwiseC1On M sys.Ω sys.C)
    (K : Cell) (f : Fin (M.cell K).numFacets) (e : IntMortar ⊕ BdryMortar) (hsub : M.mortarGeom e
      ⊆ (M.cell K).facet f) (hT_cont : ContinuousOn (T K f) (M.cell K).closedSet)
    (hT_nn : ∀ x ∈ M.mortarGeom e, IsQuadNonneg (stabOp' M sys T K f x)) (hT_pos : ∀ x ∈
      M.mortarGeom e, ∀ v : Fin mU → ℝ, v ⬝ᵥ (stabOp' M sys T K f x *ᵥ v) = 0 → v = 0)
    (w : M.TraceSpace e mU) (hzero : mQuad' M (stabOp' M sys T K f) e w.1 = 0) : w = 0 :=
  eq_zero_on_mortar_of_continuous_quadPos M e (stabOp' M sys T K f) (M.cell K).isCompact_closedSet
    (hsub.trans ((M.cell K).facet_subset_closedSet f))
    (((hC.continuousOn_normalFlux K f).const_smul (1 / 2 : ℝ)).add hT_cont) hT_nn hT_pos w hzero
private lemma restrict_sub_eq_zero_of_quad_zero (M : MortarMesh d Cell IntMortar BdryMortar)
    (sys : TwoFieldFriedrichs d mSigma mU) (T : ∀ K : Cell, Fin (M.cell K).numFacets →
      EuclideanSpace ℝ (Fin d) → Matrix (Fin mU) (Fin mU) ℝ) (hC : IsCellwiseC1On M sys.Ω sys.C)
    (K : Cell) (f : Fin (M.cell K).numFacets) (e : IntMortar ⊕ BdryMortar) (hsub : M.mortarGeom e
      ⊆ (M.cell K).facet f) (hdeg : M.cellDeg K ≤ M.mortarDeg e) (hT_cont : ContinuousOn (T K f)
      (M.cell K).closedSet) (hT_nn : ∀ x ∈ (M.cell K).closedSet, IsQuadNonneg (stabOp' M sys T K f
      x)) (hT_pos : ∀ x ∈ (M.cell K).closedSet, ∀ v : Fin mU → ℝ, v ⬝ᵥ (stabOp' M sys T K f x *ᵥ
      v) = 0 → v = 0) (uK : PolyVec d (M.cellDeg K) mU) (wHat : M.TraceSpace e mU) (hzero :
      mQuad' M (stabOp' M sys T K f) e (fun x ↦ evalPolyVec uK x.1 - wHat.1 x) = 0) :
    ∀ x : M.mortarGeom e, evalPolyVec uK x.1 = wHat.1 x := fun x ↦ sub_eq_zero.1 <| congrArg
  (fun t : M.TraceSpace e mU ↦ t.1 x) (quad_zero_on_cellFacet_mortar M sys T hC K f e hsub hT_cont
    (fun y hy ↦ hT_nn y ((M.cell K).facet_subset_closedSet f (hsub hy))) (fun y hy ↦ hT_pos y
    ((M.cell K).facet_subset_closedSet f (hsub hy))) (M.restrictToMortarLM K e hdeg mU uK - wHat)
    hzero)
private lemma cell_facet_l2Inner_rect_eq_sum_mortars' [Fintype IntMortar] [Fintype BdryMortar]
    (M : MortarMesh d Cell IntMortar BdryMortar) (K : Cell) {m₁ m₂ : ℕ}
    {F : Fin (M.cell K).numFacets → EuclideanSpace ℝ (Fin d) → Matrix (Fin m₁) (Fin m₂) ℝ}
    (hF : ∀ f, ContinuousOn (F f) (M.cell K).closedSet) (u : PolyVec d (M.cellDeg K) m₂)
    (w : PolyVec d (M.cellDeg K) m₁) : ∑ f : Fin (M.cell K).numFacets,
      ∫ x in (M.cell K).facet f, (F f x *ᵥ evalPolyVec u x) ⬝ᵥ evalPolyVec w x ∂μHE[d - 1] =
      cellFacetSumMortars M K (fun f e ↦ M.mortarL2Inner (Sum.inl e)
        (fun x ↦ F f x.1 *ᵥ evalPolyVec u x.1) (fun x ↦ evalPolyVec w x.1)) (fun f e ↦
        M.mortarL2Inner (Sum.inr e) (fun x ↦ F f x.1 *ᵥ evalPolyVec u x.1)
          (fun x ↦ evalPolyVec w x.1)) := by
  rw [cell_facet_integral_eq_sum_mortars M K fun f ↦ (M.cell K).integrableOn_facet_of_continuousOn
    (continuousOn_dot' (continuousOn_matMul' (hF f) (continuousOn_evalPolyVec' _ u))
      (continuousOn_evalPolyVec' _ w)) f]; simp only [cellFacetSumMortars_def]
  exact Finset.sum_congr rfl fun f _ ↦ congrArg₂ (· + ·) (Finset.sum_congr rfl fun e _ ↦
    (M.mortarL2Inner_restrict (Sum.inl e) _ _).symm) (Finset.sum_congr rfl fun e _ ↦
    (M.mortarL2Inner_restrict (Sum.inr e) _ _).symm)
private lemma const_of_local1_zero_of_trace_eq [Fintype IntMortar] [Fintype BdryMortar]
    {M : MortarMesh d Cell IntMortar BdryMortar} {sys : TwoFieldFriedrichs d mSigma mU}
    (hB : IsCellwiseC1On M sys.Ω sys.B) (hA4b : HasConstantBAndZeroOffDiagG sys) (hB_inj :
      JointlyInjectiveCol (fun k ↦ sys.B k 0)) (K : Cell) (uK : PolyVec d (M.cellDeg K) mU)
    (uHat : TraceProductSpace M mU) (hloc1 : ∀ wσ : PolyVec d (M.cellDeg K) mSigma,
      twoFieldCellLocal1 M sys K 0 uK uHat wσ = 0) (hI : ∀ f, ∀ e ∈ M.facetIntMortars K f,
      ∀ x : M.mortarGeom (Sum.inl e), evalPolyVec uK x.1 = (uHat (Sum.inl e)).1 x)
    (hBdry : ∀ f, ∀ e ∈ M.facetBdryMortars K f, ∀ x : M.mortarGeom (Sum.inr e),
      evalPolyVec uK x.1 = (uHat (Sum.inr e)).1 x) :
    uK = constPolyVec d (M.cellDeg K) (evalPolyVec uK 0) := by
  obtain ⟨hGsu0, -, hB_const⟩ := hA4b
  have hBeq k x : sys.B k x = sys.B k 0 := by obtain ⟨B₀, h⟩ := hB_const k; rw [h x, h 0]
  let wσ : PolyVec d (M.cellDeg K) mSigma :=
    ∑ k : Fin d, matMulPolyVec (sys.B k 0) (pderivPolyVec k uK)
  have hw_eval x : evalPolyVec wσ x =
      ∑ k : Fin d, sys.B k 0 *ᵥ partialDeriv k (evalPolyVec uK) x := by
    have hev (f : Fin d → PolyVec d (M.cellDeg K) mSigma) : evalPolyVec (∑ k, f k) x =
        ∑ k, evalPolyVec (f k) x := by ext j; simp [evalPolyVec_apply, polyEval_def]
    simp [wσ, hev, partialDeriv_evalPolyVec]
  have hl := hloc1 wσ; rw [twoFieldCellLocal1_def] at hl
  have hG0 : cellL2Inner (M.cell K) (fun x ↦ sys.Gss x *ᵥ evalPolyVec (0 : PolyVec d (M.cellDeg K)
      mSigma) x + sys.Gsu x *ᵥ evalPolyVec uK x) (evalPolyVec wσ) = 0 := by
    simp [hGsu0, cellL2Inner_def]
  have hmort := cell_facet_l2Inner_rect_eq_sum_mortars' M K (hB.continuousOn_normalFlux K) uK wσ
  conv_lhs at hmort => simp only [normalFluxOp_def, hBeq]
  simp only [cellFacetSumMortars_def] at hmort hl
  rw [Finset.sum_congr rfl fun f _ ↦ congrArg₂ (· + ·)
    (Finset.sum_congr rfl fun e he ↦ congrArg (fun φ ↦ M.mortarL2Inner (Sum.inl e) φ _)
      (funext fun x ↦ congrArg (_ *ᵥ ·) (hI f e he x)))
    (Finset.sum_congr rfl fun e he ↦ congrArg (fun φ ↦ M.mortarL2Inner (Sum.inr e) φ _)
      (funext fun x ↦ congrArg (_ *ᵥ ·) (hBdry f e he x)))] at hmort
  have hcross := cell_ibp_const_cross (M.cell K) isOpen_univ (Set.subset_univ _) (fun k ↦ sys.B k 0)
    (contDiff_evalPolyVec (n := 1) wσ).contDiffOn (contDiff_evalPolyVec (n := 1) uK).contDiffOn
  have hsumB : ∑ k : Fin d, cellL2Inner (M.cell K) (fun x ↦ sys.B k x *ᵥ evalPolyVec uK x)
        (partialDeriv k (evalPolyVec wσ)) = ∑ k : Fin d, cellL2Inner (M.cell K)
        (fun x ↦ sys.B k 0 *ᵥ evalPolyVec uK x) (partialDeriv k (evalPolyVec wσ)) :=
    Finset.sum_congr rfl fun k _ ↦ by simp_rw [hBeq k]
  have hperp : ∑ k : Fin d, cellL2Inner (M.cell K) (fun x ↦ (sys.B k 0)ᵀ *ᵥ evalPolyVec wσ x)
      (partialDeriv k (evalPolyVec uK)) = 0 := by linarith
  have hw_L2 : cellL2Inner (M.cell K) (evalPolyVec wσ) (evalPolyVec wσ) = 0 := by
    have hpt k : cellL2Inner (M.cell K) (fun x ↦ (sys.B k 0)ᵀ *ᵥ evalPolyVec wσ x)
        (partialDeriv k (evalPolyVec uK)) = ∫ x in (M.cell K).openSet, evalPolyVec wσ x ⬝ᵥ
        (sys.B k 0 *ᵥ partialDeriv k (evalPolyVec uK) x) := setIntegral_congr_fun
      (M.cell K).isOpen_openSet.measurableSet fun x _ ↦ by
        rw [dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
    rw [Finset.sum_congr rfl fun k _ ↦ hpt k, ← integral_finsetSum _ fun k _ ↦
      integrableOn_open_dot' (M.cell K) (continuousOn_evalPolyVec' _ wσ) (continuousOn_matMul'
        continuousOn_const (continuousOn_partialDeriv_evalPolyVec' _ k uK))] at hperp
    rw [cellL2Inner_def, ← hperp]; exact setIntegral_congr_fun
      (M.cell K).isOpen_openSet.measurableSet fun x _ ↦ by rw [hw_eval x, dotProduct_sum]
  have hw0 : wσ = 0 := (cellL2Inner_self_eq_zero_iff (M.cell K) wσ).1 hw_L2
  refine cell_constant_of_pderiv_eq_zero uK fun k ↦
    (cellL2Inner_self_eq_zero_iff (M.cell K) (pderivPolyVec k uK)).1 ?_
  have hp0 x : evalPolyVec (pderivPolyVec k uK) x = 0 := by
    rw [← partialDeriv_evalPolyVec k uK x]
    exact hB_inj _ (by rw [← hw_eval x, hw0, evalPolyVec_zero, Pi.zero_apply]) k
  simp only [cellL2Inner_def, hp0, dotProduct_zero, integral_zero]
private lemma test_from_jointlyInjectiveCol {deg : ℕ}
    {B : Fin d → Matrix (Fin mSigma) (Fin mU) ℝ} (hB : JointlyInjectiveCol B)
    (w : Fin d → PolyVec d deg mU) :
    ∃ wσ : PolyVec d deg mSigma, ∀ k x, (B k)ᵀ *ᵥ evalPolyVec wσ x = evalPolyVec (w k) x := by
  let M : Matrix (Fin mSigma) (Fin d × Fin mU) ℝ := Matrix.of fun i p ↦ B p.1 i p.2
  have hMinj : Function.Injective M.mulVec := (injective_iff_map_eq_zero M.mulVecLin).mpr
    fun v hv ↦ by
      have hv' : ∑ k : Fin d, B k *ᵥ (fun j ↦ v (k, j)) = 0 := by
        ext i; simpa [M, Matrix.mulVec, dotProduct, Fintype.sum_prod_type] using congrFun hv i
      ext ⟨k, j⟩; exact congrFun (hB (fun k j ↦ v (k, j)) hv' k) j
  have hMtM : (Mᵀ * M).PosDef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.PosDef.conjTranspose_mul_self M hMinj
  let R : Matrix (Fin mSigma) (Fin d × Fin mU) ℝ := M * (Mᵀ * M)⁻¹
  have hMtR : Mᵀ * R = 1 := by
    simpa only [R, ← Matrix.mul_assoc] using
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hMtM.isUnit)
  let wσ : PolyVec d deg mSigma := fun i ↦ ∑ p : Fin d × Fin mU, R i p • (w p.1 p.2)
  refine ⟨wσ, fun k x ↦ ?_⟩
  have hw_ev : evalPolyVec wσ x = R *ᵥ (fun p : Fin d × Fin mU ↦ evalPolyVec (w p.1) x p.2) := by
    ext i; simp [wσ, evalPolyVec_apply, polyEval_def, MvPolynomial.smul_eq_C_mul,
      Matrix.mulVec, dotProduct]
  have hmul : (B k)ᵀ *ᵥ evalPolyVec wσ x = fun j ↦ (Mᵀ *ᵥ evalPolyVec wσ x) (k, j) := by
    ext j; simp [M, Matrix.mulVec, dotProduct]
  rw [hmul, hw_ev, Matrix.mulVec_mulVec, hMtR, Matrix.one_mulVec]
end WellPosedHelpers

section FullCoercivityGlobal
variable {d mSigma mU : ℕ} {Cell IntMortar BdryMortar : Type*}

/-- **Counterexample to global well-posedness with full coercivity and split-mortar cancelation**
(`theo:Fds_two_full_hp_globalCon`): even on the one-cell unit square (`p_K = 0`) with
`sys.toOneField` fully coercive, constant nonzero `B_k` satisfying `JointlyInjectiveCol`,
`(1/2) C_n + T ≥ 0`, `(M.1)`, and `IsAdmissibleBdryOp` on every boundary mortar, opposite-side
traces on `{x = 0}` and `{x = 1}` cancel when tested against `p_K = 0` (`z ≠ 0` in kernel; the
same mechanism gives a `p_K = 1` mode `uHat(y) = y - 1/2` on `{x = 0, x = 1}`). -/
theorem exists_ker_ne_bot_twoField_full_global :
    ∃ (M : MortarMesh 2 (Fin 1) Empty (Fin 2 ⊕ Fin 2)) (sys : TwoFieldFriedrichs 2 2 1)
      (T : ∀ K : Fin 1, Fin (M.cell K).numFacets → EuclideanSpace ℝ (Fin 2) →
        Matrix (Fin 1) (Fin 1) ℝ) (ρ : Fin 2 ⊕ Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ)
      (hB : IsCellwiseC1On M sys.Ω sys.B) (hC : IsCellwiseC1On M sys.Ω sys.C)
      (hT : ∀ K f, ContinuousOn (T K f) (M.cell K).closedSet) (hρ : ∀ e,
        M.bdryKind e ≠ .dirichlet → ContinuousOn (ρ e) (M.cell (M.bdryCell e)).closedSet),
      IsFullyCoercive sys.toOneField ∧
      (∀ k : Fin 2, ∃ B₀ : Matrix (Fin 2) (Fin 1) ℝ, (∀ x, sys.B k x = B₀) ∧ B₀ ≠ 0) ∧
      JointlyInjectiveCol (fun k ↦ sys.B k 0) ∧
      (∀ K f, ∀ x ∈ (M.cell K).closedSet,
        IsQuadNonneg ((1 / 2 : ℝ) • twoFieldNormalC sys ((M.cell K).normal f) x + T K f x)) ∧
      (∀ e : Fin 2 ⊕ Fin 2, M.bdryKind e ≠ .dirichlet → ∀ x ∈ M.bdryGeom e,
        IsQuadNonneg ((1 / 2 : ℝ) • twoFieldNormalC sys (M.mortarNormal (Sum.inr e)) x +
          ρ e x • (1 : Matrix (Fin 1) (Fin 1) ℝ))) ∧
      (∀ e : Fin 2 ⊕ Fin 2, ∀ x ∈ M.bdryGeom e,
        let Bn := twoFieldNormalB sys (M.mortarNormal (Sum.inr e)) x
        let Cn := twoFieldNormalC sys (M.mortarNormal (Sum.inr e)) x
        let An := Matrix.fromBlocks 0 Bn Bnᵀ Cn
        if M.bdryKind e = .dirichlet then IsAdmissibleBdryOp An (twoFieldBdryOp 1 Bn (1 + Cn))
        else IsAdmissibleBdryOp An (twoFieldBdryOp (-1) Bn ((2 * ρ e x) • 1 + Cn))) ∧
      ∃ z : twoFieldPrimalSpace M 2 1, z ≠ 0 ∧ ∀ w,
        twoFieldPrimalBilin M sys T ρ hB hC hT hρ z w = 0 := by
  let kind : Fin 2 ⊕ Fin 2 → BdryKind
    | Sum.inl 0 | Sum.inr 0 => .neumann | Sum.inl 1 | Sum.inr 1 => .dirichlet
  let M := boxOneCellMesh ![0, 0] ![1, 1] unitSquare_hab' 0 kind
  let sys : TwoFieldFriedrichs 2 2 1 := {
    Ω := Set.univ, Gss := fun _ ↦ 1, Gsu := 0, Gus := 0, Guu := fun _ ↦ 1, Ass := 0,
    B := fun k _ ↦ canonicalBasisColVec 2 k, C := 0, Gss_meas := aestronglyMeasurable_const,
    Gsu_meas := aestronglyMeasurable_const, Gus_meas := aestronglyMeasurable_const,
    Guu_meas := aestronglyMeasurable_const, B_meas := fun _ ↦ aestronglyMeasurable_const,
    C_meas := fun _ ↦ aestronglyMeasurable_const, C_bdd := fun _ ↦ ⟨0, ae_of_all _ fun _ ↦ by simp⟩,
    Gss_bdd := ⟨‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖, ae_of_all _ fun _ ↦ le_rfl⟩,
    Gsu_bdd := ⟨0, ae_of_all _ fun _ ↦ by simp⟩, Gus_bdd := ⟨0, ae_of_all _ fun _ ↦ by simp⟩,
    Guu_bdd := ⟨‖(1 : Matrix (Fin 1) (Fin 1) ℝ)‖, ae_of_all _ fun _ ↦ le_rfl⟩,
    B_bdd := fun k ↦ ⟨‖canonicalBasisColVec 2 k‖, ae_of_all _ fun _ ↦ le_rfl⟩,
    divB_bdd := ⟨0, ae_of_all _ fun _ ↦ by
      rw [matDiv_const (fun k ↦ ⟨canonicalBasisColVec 2 k, fun _ ↦ rfl⟩)]; simp⟩,
    divC_bdd := ⟨0, ae_of_all _ fun x ↦ by
      rw [matDiv_const (A := (0 : Fin 2 → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 1) (Fin 1) ℝ))
        (fun _ ↦ ⟨0, fun _ ↦ rfl⟩) x]; simp⟩,
    C_symm := fun _ ↦ ae_of_all _ fun _ ↦ Matrix.isHermitian_zero, Ass_eq_zero := rfl,
    Gss_coercive := ⟨1, one_pos, ae_of_all _ fun _ v ↦ by simp⟩ }
  let T : ∀ K : Fin 1, Fin (M.cell K).numFacets → EuclideanSpace ℝ (Fin 2) →
      Matrix (Fin 1) (Fin 1) ℝ := fun _ _ _ ↦ 0
  let ρ : Fin 2 ⊕ Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ _ ↦ 0
  have hB : IsCellwiseC1On M sys.Ω sys.B :=
    isCellwiseC1On_const' M sys.B fun k ↦ ⟨canonicalBasisColVec 2 k, fun _ ↦ rfl⟩
  have hC : IsCellwiseC1On M sys.Ω sys.C := isCellwiseC1On_const' M sys.C fun _ ↦ ⟨0, fun _ ↦ rfl⟩
  have hB0 : ∀ k x, sys.B k x = canonicalBasisColVec 2 k := fun _ _ ↦ rfl
  have hC0 : ∀ k x, sys.C k x = 0 := fun _ _ ↦ rfl
  have hCn0 n x : twoFieldNormalC sys n x = 0 := by
    rw [twoFieldNormalC_def, normalFluxOp_def]; simp [hC0]
  refine ⟨M, sys, T, ρ, hB, hC, (fun _ _ ↦ continuousOn_const), (fun _ _ ↦ continuousOn_const),
    ?_, fun k ↦ ⟨canonicalBasisColVec 2 k, hB0 k, fun h0 ↦ by
      simpa using congrFun (congrFun h0 k) 0⟩,
    jointlyInjectiveCol_canonicalBasisColVec 2, fun _ _ _ _ _ ↦ by simp [hCn0, T],
    fun _ _ _ _ _ ↦ by simp [hCn0, ρ], fun e x _ ↦
      ce_isAdmissibleBdryOp' hB0 hC0 (fun _ _ ↦ rfl) e x, ?_⟩
  · refine ⟨1, one_pos, ae_of_all _ fun x v ↦ ?_⟩
    have hdiv : matDiv sys.toOneField.A x = 0 := by
      rw [TwoFieldFriedrichs.matDiv_toOneField_A, matDiv_const (fun k ↦ ⟨_, hB0 k⟩) x,
        matDiv_const (fun k ↦ ⟨0, hC0 k⟩) x, Matrix.transpose_zero]; ext (i | i) (j | j) <;> simp
    have hG : sys.toOneField.G x = 1 := by
      rw [TwoFieldFriedrichs.toOneField_G_def]; ext (i | i) (j | j) <;>
        simp [Matrix.one_apply, show sys.Gss x = 1 from rfl, show sys.Gsu x = 0 from rfl,
          show sys.Gus x = 0 from rfl, show sys.Guu x = 1 from rfl]
    rw [hdiv, add_zero, hG, Matrix.transpose_one, ← two_smul ℝ (1 : Matrix (Fin 2 ⊕ Fin 1) _ ℝ),
      Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, mul_one]
  · let uHat : TraceProductSpace M 1 := fun
      | Sum.inl ei => Empty.elim ei
      | Sum.inr eb => if eb = Sum.inl 0 ∨ eb = Sum.inr 0 then constTraceSpace M ![1] _ else 0
    refine ⟨(0, 0, uHat), fun hz ↦ ?_, fun ⟨wσ, wu, wHat⟩ ↦ ?_⟩
    · obtain ⟨p₀, hp₀⟩ := M.mortarGeom_nonempty (Sum.inr (Sum.inl 0))
      have h1 := congrArg (fun x : twoFieldPrimalSpace M 2 1 ↦
        (x.2.2 (Sum.inr (Sum.inl 0))).1 ⟨p₀, hp₀⟩ 0) hz
      simp only [uHat, eq_self, true_or, ite_true, constTraceSpace_coe, Prod.snd_zero,
        Submodule.coe_zero, Pi.zero_apply] at h1; norm_num at h1
    · have harea_eq : ∫ _ in M.bdryGeom (Sum.inl 0), (1 : ℝ) ∂μHE[1] =
          ∫ _ in M.bdryGeom (Sum.inr 0), (1 : ℝ) ∂μHE[1] := by
        have hibp := (cell_ibp_scalar_single (M.cell 0) isOpen_univ (Set.subset_univ _)
          (contDiffOn_const (c := (1 : ℝ))) 0).symm
        simp only [show ∀ x, partialDeriv 0 (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ)) x = 0
          from fun _ ↦ by simp [partialDeriv_def], integral_zero] at hibp
        have hnf (s : Fin 2 ⊕ Fin 2) : (M.cell 0).normal (finSumFinEquiv s) =
            TauCeti.polyhedronBoxNormal s :=
          PolyhedralCell.normal_box_facetIndex ![0, 0] ![1, 1] unitSquare_hab' s
        have hff (s : Fin 2 ⊕ Fin 2) : (M.cell 0).facet (finSumFinEquiv s) = M.bdryGeom s := by
          have hb := PolyhedralCell.facet_box_two unitSquare_hab' s
          rw [boxOneCellMesh_bdryGeom]; rcases s with k | k <;> fin_cases k <;> exact hb
        change ∑ i : Fin (2 + 2), (M.cell 0).normal i 0 * ∫ _ in (M.cell 0).facet i, (1 : ℝ)
          ∂μHE[1] = 0 at hibp; rw [← Equiv.sum_comp (finSumFinEquiv (m := 2) (n := 2))] at hibp
        simp only [Fintype.sum_sum_type, Fin.sum_univ_two, hnf, hff,
          TauCeti.polyhedronBoxNormal_inl, TauCeti.polyhedronBoxNormal_inr] at hibp
        simp at hibp ⊢; linarith
      let cσ : Fin 2 → ℝ := evalPolyVec (wσ 0) 0
      have hwσ_const x : evalPolyVec (wσ 0) x = cσ := by rw [polyVec_eq_const_of_deg_zero
        (boxOneCellMesh_cellDeg _ _ _ _ _ 0) (wσ 0), evalPolyVec_constPolyVec]
      have hside (eb : Fin 2 ⊕ Fin 2) (he : eb = Sum.inl 0 ∨ eb = Sum.inr 0) (s : ℝ)
          (hs : (twoFieldNormalB sys ((M.cell (M.bdryCell eb)).normal (M.bdryFacet eb)) 0 *ᵥ
            ![1]) ⬝ᵥ cσ = s) : M.mortarL2Inner (Sum.inr eb) (fun x ↦ twoFieldNormalB sys
              ((M.cell (M.bdryCell eb)).normal (M.bdryFacet eb)) x.1 *ᵥ (uHat (Sum.inr eb)).1 x)
            (fun x ↦ evalPolyVec (wσ (M.bdryCell eb)) x.1) =
            s * ∫ _ in M.bdryGeom eb, (1 : ℝ) ∂μHE[1] := by
        have hpt (x : M.mortarGeom (Sum.inr eb)) : (twoFieldNormalB sys ((M.cell
              (M.bdryCell eb)).normal (M.bdryFacet eb)) x.1 *ᵥ (uHat (Sum.inr eb)).1 x) ⬝ᵥ
            evalPolyVec (wσ (M.bdryCell eb)) x.1 = s * 1 := by
          rw [show twoFieldNormalB sys ((M.cell (M.bdryCell eb)).normal (M.bdryFacet eb)) x.1 =
              twoFieldNormalB sys ((M.cell (M.bdryCell eb)).normal (M.bdryFacet eb)) 0 from by
              simp [normalFluxOp_def, hB0], show M.bdryCell eb = 0 from rfl, hwσ_const x.1,
            show (uHat (Sum.inr eb)).1 x = ![1] from by simp [uHat, he], mul_one]; exact hs
        rw [MortarMesh.mortarL2Inner_def, funext hpt, integral_subtype_comap
          (M.mortarGeom_measurable (Sum.inr eb)) (fun _ ↦ s * 1), MortarMesh.mortarGeom_inr,
          integral_const_mul]
      have hDir (e : Fin 2 ⊕ Fin 2) (he : M.bdryKind e = .dirichlet) : uHat (Sum.inr e) = 0 := by
        rcases e with k | k <;> fin_cases k <;> simp [M, kind] at he <;> simp [uHat] <;> rfl
      have hL1 : twoFieldCellLocal1 M sys 0 0 0 uHat (wσ 0) = 0 := by
        rw [twoFieldCellLocal1_def]
        have hsum := sum_cellFacetSumMortars_eq M (fun K f e ↦ M.mortarL2Inner (Sum.inl e)
          (fun x ↦ twoFieldNormalB sys ((M.cell K).normal f) x.1 *ᵥ (uHat (Sum.inl e)).1 x)
          (fun x ↦ evalPolyVec (wσ K) x.1)) (fun K f e ↦ M.mortarL2Inner (Sum.inr e) (fun x ↦
          twoFieldNormalB sys ((M.cell K).normal f) x.1 *ᵥ (uHat (Sum.inr e)).1 x)
          (fun x ↦ evalPolyVec (wσ K) x.1))
        rw [Fin.sum_univ_one, Fintype.sum_empty, zero_add] at hsum
        have hpt_n (eb : Fin 2 ⊕ Fin 2) : twoFieldNormalB sys ((M.cell (M.bdryCell eb)).normal
            (M.bdryFacet eb)) 0 = Matrix.replicateCol (Fin 1) (TauCeti.polyhedronBoxNormal eb) := by
          change twoFieldNormalB sys ((PolyhedralCell.box ![0, 0] ![1, 1] unitSquare_hab').normal
            (Fin.cast rfl (PolyhedralCell.boxFacetIndex eb))) 0 = _
          rw [PolyhedralCell.normal_box_facetIndex, twoFieldNormalB_def, normalFluxOp_def]
          simp_rw [hB0]; exact sum_smul_canonicalBasisColVec 2 _
        simp only [evalPolyVec_zero, Pi.zero_apply, Matrix.mulVec_zero, add_zero,
          cellL2Inner_fun_zero_left', Finset.sum_const_zero, neg_zero, zero_add, hsum,
          Fintype.sum_sum_type, Fin.sum_univ_two, hDir (Sum.inl 1) rfl, hDir (Sum.inr 1) rfl,
          Submodule.coe_zero, mortarL2Inner_fun_zero_left']
        rw [hside (Sum.inl 0) (Or.inl rfl) (cσ 0) (by rw [hpt_n]; simp
              [TauCeti.polyhedronBoxNormal_inl, EuclideanSpace.single, dotProduct, Matrix.mulVec,
                Matrix.replicateCol_apply]), hside (Sum.inr 0) (Or.inr rfl) (-cσ 0) (by
          rw [hpt_n]; simp [TauCeti.polyhedronBoxNormal_inr, EuclideanSpace.single, dotProduct,
            Matrix.mulVec, Matrix.replicateCol_apply]), harea_eq]; ring
      have hfl (f : Fin (M.cell 0).numFacets) uH x :
          twoFieldFacetFluxU M sys T 0 f 0 0 uH x = 0 := by simp [twoFieldHDGFluxU_def, hCn0, T]
      have hL2 : twoFieldCellLocal2 M sys T 0 0 0 uHat (wu 0) = 0 := by
        rw [twoFieldCellLocal2_def]; simp only [evalPolyVec_zero, Pi.zero_apply, Matrix.mulVec_zero,
          add_zero, cellL2Inner_fun_zero_left', Finset.sum_const_zero, neg_zero, hfl,
          cellFacetSumMortars_def, mortarL2Inner_fun_zero_left']
      have hNR (e : Fin 2 ⊕ Fin 2) :
          twoFieldNRBdryTerm M sys T ρ 0 0 uHat e (wHat (Sum.inr e)) = 0 := by
        rw [twoFieldNRBdryTerm_def]
        simp only [Pi.zero_apply, evalPolyVec_zero, twoFieldHDGFluxU_def, hCn0, T, ρ, zero_smul,
          add_zero, Matrix.zero_mulVec, Matrix.mulVec_zero, sub_self, mortarL2Inner_fun_zero_left']
      rw [twoFieldPrimalBilin_apply, twoFieldPrimalBilinFun_def]; simp only [Pi.zero_apply,
        Fin.sum_univ_one, hL1, hL2, Fintype.sum_empty, hNR, ite_self, Finset.sum_const_zero,
        sub_zero, add_zero, zero_add]
      refine Finset.sum_eq_zero fun e _ ↦ ?_; split_ifs with he <;> [simp [hDir e he]; rfl]

private lemma full_global_ker_sigma_u_zero [Fintype Cell] [Fintype IntMortar] [Fintype BdryMortar]
    {M : MortarMesh d Cell IntMortar BdryMortar} {sys : TwoFieldFriedrichs d mSigma mU}
    {T : ∀ K : Cell, Fin (M.cell K).numFacets → EuclideanSpace ℝ (Fin d) →
      Matrix (Fin mU) (Fin mU) ℝ} {ρ : BdryMortar → EuclideanSpace ℝ (Fin d) → ℝ}
    (hB : IsCellwiseC1On M sys.Ω sys.B) (hC : IsCellwiseC1On M sys.Ω sys.C)
    (hT : ∀ K f, ContinuousOn (T K f) (M.cell K).closedSet) (hρ : ∀ e, M.bdryKind e ≠ .dirichlet →
      ContinuousOn (ρ e) (M.cell (M.bdryCell e)).closedSet)
    (hcoerc : IsFullyCoercive sys.toOneField)
    (hB_const : ∀ k : Fin d, ∃ B₀ : Matrix (Fin mSigma) (Fin mU) ℝ, ∀ x, sys.B k x = B₀)
    (hT_nn : ∀ K f, ∀ x ∈ (M.cell K).closedSet, IsQuadNonneg (stabOp' M sys T K f x))
    (hM1 : ∀ e : BdryMortar, M.bdryKind e ≠ .dirichlet → ∀ x ∈ M.bdryGeom e,
      IsQuadNonneg (bdryStabOp' M sys ρ e x)) {σ : VolumeSpace M mSigma} {u : VolumeSpace M mU}
    {uHat : TraceProductSpace M mU}
    (hsol : ∀ w, twoFieldPrimalBilinFun M sys T ρ (σ, u, uHat) w = 0) :
    σ = 0 ∧ u = 0 ∧ twoFieldGlobalEnergyRHS M sys T ρ σ u uHat = 0 := by
  have hen := twoField_global_energy_eq T ρ hB hC hT hρ hB_const hsol
  obtain ⟨μ₀, hμ₀, hco⟩ := hcoerc; rw [TwoFieldFriedrichs.toOneField_Ω] at hco
  have hquad_nn K : 0 ≤ twoFieldCellQuadForm M sys K (σ K) (u K) := (mul_nonneg hμ₀.le (add_nonneg
    (cellL2Inner_self_nonneg _ _) (cellL2Inner_self_nonneg _ _))).trans
    (cellQuadForm_full_lowerBound M sys hB.cell_subset hB_const hco K (σ K) (u K))
  obtain ⟨hQ0, -, -, -⟩ := global_energy_terms_eq_zero hT_nn hM1 hquad_nn hen
  have hsu K : σ K = 0 ∧ u K = 0 := by
    have hlow := cellQuadForm_full_lowerBound M sys hB.cell_subset hB_const hco K (σ K) (u K)
    have hs_nn := cellL2Inner_self_nonneg (M.cell K) (evalPolyVec (σ K))
    have hu_nn := cellL2Inner_self_nonneg (M.cell K) (evalPolyVec (u K))
    rw [hQ0 K] at hlow; exact ⟨(cellL2Inner_self_eq_zero_iff (M.cell K) (σ K)).1 (by nlinarith),
      (cellL2Inner_self_eq_zero_iff (M.cell K) (u K)).1 (by nlinarith)⟩
  exact ⟨funext fun K ↦ (hsu K).1, funext fun K ↦ (hsu K).2, hen⟩

/-- **Repaired global well-posedness with full coercivity and strict skeleton positivity**:
adding strict positivity of `(1/2) C_n + T` on interior and non-Dirichlet boundary mortars
eliminates the split-mortar kernel mode (`exists_ker_ne_bot_twoField_full_global`) without needing
`JointlyInjectiveCol`, yielding unique primal and adjoint solutions. -/
theorem twoField_full_global_wellPosed_of_quadPos [Fintype Cell] [Fintype IntMortar]
    [Fintype BdryMortar] (M : MortarMesh d Cell IntMortar BdryMortar)
    (sys : TwoFieldFriedrichs d mSigma mU) (T : ∀ K : Cell, Fin (M.cell K).numFacets →
      EuclideanSpace ℝ (Fin d) → Matrix (Fin mU) (Fin mU) ℝ)
    (ρ : BdryMortar → EuclideanSpace ℝ (Fin d) → ℝ) (hB : IsCellwiseC1On M sys.Ω sys.B)
    (hC : IsCellwiseC1On M sys.Ω sys.C) (hT_cont : ∀ K f, ContinuousOn (T K f) (M.cell K).closedSet)
    (hρ_cont : ∀ e, M.bdryKind e ≠ .dirichlet →
      ContinuousOn (ρ e) (M.cell (M.bdryCell e)).closedSet)
    (hcoerc : IsFullyCoercive sys.toOneField)
    (hB_const : ∀ k : Fin d, ∃ B₀ : Matrix (Fin mSigma) (Fin mU) ℝ, ∀ x, sys.B k x = B₀)
    (hT_nn : ∀ K f, ∀ x ∈ (M.cell K).closedSet,
      IsQuadNonneg ((1 / 2 : ℝ) • twoFieldNormalC sys ((M.cell K).normal f) x + T K f x))
    (hM1 : ∀ e : BdryMortar, M.bdryKind e ≠ .dirichlet → ∀ x ∈ M.bdryGeom e,
      IsQuadNonneg ((1 / 2 : ℝ) • twoFieldNormalC sys
        ((M.cell (M.bdryCell e)).normal (M.bdryFacet e)) x +
        ρ e x • (1 : Matrix (Fin mU) (Fin mU) ℝ)))
    (hT_pos_int : ∀ e : IntMortar, ∀ x ∈ M.intGeom e, ∀ v : Fin mU → ℝ,
      v ⬝ᵥ (((1 / 2 : ℝ) • twoFieldNormalC sys
        ((M.cell (M.intLeftCell e)).normal (M.intLeftFacet e)) x +
        T (M.intLeftCell e) (M.intLeftFacet e) x) *ᵥ v) = 0 → v = 0)
    (hT_pos_bdry : ∀ e : BdryMortar, M.bdryKind e ≠ .dirichlet → ∀ x ∈ M.bdryGeom e,
      ∀ v : Fin mU → ℝ, v ⬝ᵥ (((1 / 2 : ℝ) • twoFieldNormalC sys
        ((M.cell (M.bdryCell e)).normal (M.bdryFacet e)) x +
        T (M.bdryCell e) (M.bdryFacet e) x) *ᵥ v) = 0 → v = 0) :
    let B := twoFieldPrimalBilin M sys T ρ hB hC hT_cont hρ_cont; (∀ rhs : Module.Dual ℝ
      (twoFieldPrimalSpace M mSigma mU), ∃! sol, ∀ test, B sol test = rhs test) ∧ (∀ rhs :
      Module.Dual ℝ (twoFieldPrimalSpace M mSigma mU), ∃! ψ, ∀ δz, B δz ψ = rhs δz) := by
  refine global_wellPosed_of_ker_eq_zero M sys T ρ hB hC hT_cont hρ_cont fun σ u uHat hsol ↦ ?_
  obtain ⟨rfl, rfl, hen⟩ :=
    full_global_ker_sigma_u_zero hB hC hT_cont hρ_cont hcoerc hB_const hT_nn hM1 hsol
  obtain ⟨-, hI0, -, hNR0⟩ := global_energy_terms_eq_zero hT_nn hM1 (fun _ ↦ by simp) hen
  refine ⟨rfl, rfl, funext fun e ↦ ?_⟩; rcases e with ei | eb
  · have hq := (hI0 ei).1; simp only [Pi.zero_apply, evalPolyVec_zero, zero_sub] at hq
    exact neg_eq_zero.1 <| quad_zero_on_cellFacet_mortar M sys T hC _ _ (Sum.inl ei)
      (M.intGeom_subset_left ei) (hT_cont _ _) (fun x hx ↦ hT_nn _ _ x
        ((M.cell _).facet_subset_closedSet _ (M.intGeom_subset_left ei hx)))
      (hT_pos_int ei) (-uHat (Sum.inl ei)) hq
  · by_cases he : M.bdryKind eb = .dirichlet
    · exact dirichlet_trace_eq_zero_of_sol hsol eb he
    · have hq := (hNR0 eb he).1; simp only [Pi.zero_apply, evalPolyVec_zero, zero_sub] at hq
      exact neg_eq_zero.1 <| quad_zero_on_cellFacet_mortar M sys T hC _ _ (Sum.inr eb)
        (M.bdryGeom_subset eb) (hT_cont _ _) (fun x hx ↦ hT_nn _ _ x
          ((M.cell _).facet_subset_closedSet _ (M.bdryGeom_subset eb hx)))
        (hT_pos_bdry eb he) (-uHat (Sum.inr eb)) hq

/-- **Repaired global well-posedness with full coercivity and trace-test injectivity**
(`theo:Fds_two_full_hp_globalCon`, repaired): under `(A.1)–(A.6)`, `(M.1)`, `(1/2) C_n + T ≥ 0`,
constant `B_k`, `JointlyInjectiveCol`, and geometric trace-test injectivity `hTraceInj` on `M`,
both the primal and adjoint global problems admit unique solutions. -/
theorem twoField_full_global_wellPosed [Fintype Cell] [Fintype IntMortar] [Fintype BdryMortar]
    (M : MortarMesh d Cell IntMortar BdryMortar) (sys : TwoFieldFriedrichs d mSigma mU)
    (T : ∀ K : Cell, Fin (M.cell K).numFacets → EuclideanSpace ℝ (Fin d) →
      Matrix (Fin mU) (Fin mU) ℝ) (ρ : BdryMortar → EuclideanSpace ℝ (Fin d) → ℝ)
    (hB : IsCellwiseC1On M sys.Ω sys.B) (hC : IsCellwiseC1On M sys.Ω sys.C)
    (hT_cont : ∀ K f, ContinuousOn (T K f) (M.cell K).closedSet) (hρ_cont : ∀ e,
      M.bdryKind e ≠ .dirichlet → ContinuousOn (ρ e) (M.cell (M.bdryCell e)).closedSet)
    (hcoerc : IsFullyCoercive sys.toOneField) (hB_const : ∀ k : Fin d, ∃ B₀ :
      Matrix (Fin mSigma) (Fin mU) ℝ, ∀ x, sys.B k x = B₀) (hT_nn : ∀ K f, ∀ x ∈
      (M.cell K).closedSet, IsQuadNonneg ((1 / 2 : ℝ) • twoFieldNormalC sys ((M.cell K).normal f) x
        + T K f x)) (hM1 : ∀ e : BdryMortar, M.bdryKind e ≠ .dirichlet → ∀ x ∈ M.bdryGeom e,
      IsQuadNonneg ((1 / 2 : ℝ) • twoFieldNormalC sys ((M.cell (M.bdryCell e)).normal
        (M.bdryFacet e)) x + ρ e x • (1 : Matrix (Fin mU) (Fin mU) ℝ)))
    (hB_inj : JointlyInjectiveCol (fun k ↦ sys.B k 0)) (hTraceInj : ∀ uHat : TraceProductSpace M mU,
      (∀ e : BdryMortar, M.bdryKind e = .dirichlet → uHat (Sum.inr e) = 0) →
      (∀ K : Cell, ∀ w : Fin d → PolyVec d (M.cellDeg K) mU,
        cellFacetSumMortars M K (fun f e ↦ ∑ k : Fin d, ((M.cell K).normal f k) *
            M.mortarL2Inner (Sum.inl e) (uHat (Sum.inl e)).1 (fun x ↦ evalPolyVec (w k) x.1))
          (fun f e ↦ ∑ k : Fin d, ((M.cell K).normal f k) *
            M.mortarL2Inner (Sum.inr e) (uHat (Sum.inr e)).1 (fun x ↦ evalPolyVec (w k) x.1)) =
          0) → uHat = 0) :
    let B := twoFieldPrimalBilin M sys T ρ hB hC hT_cont hρ_cont; (∀ rhs : Module.Dual ℝ
      (twoFieldPrimalSpace M mSigma mU), ∃! sol, ∀ test, B sol test = rhs test) ∧ (∀ rhs :
      Module.Dual ℝ (twoFieldPrimalSpace M mSigma mU), ∃! ψ, ∀ δz, B δz ψ = rhs δz) := by
  refine global_wellPosed_of_ker_eq_zero M sys T ρ hB hC hT_cont hρ_cont fun σ u uHat hsol ↦ ?_
  obtain ⟨rfl, rfl, -⟩ :=
    full_global_ker_sigma_u_zero hB hC hT_cont hρ_cont hcoerc hB_const hT_nn hM1 hsol
  refine ⟨rfl, rfl, hTraceInj uHat (dirichlet_trace_eq_zero_of_sol hsol) fun K w ↦ ?_⟩
  obtain ⟨wσ, hwσ⟩ := test_from_jointlyInjectiveCol hB_inj w
  have hl := ((twoFieldPrimalBilin_iff_equations M sys T ρ 0 0 0 0 0 0 uHat).1 fun t ↦ by
    rw [hsol t, twoFieldPrimalRhsFun_zero]).1 K wσ
  rw [twoFieldCellLocal1_def, cellL2Inner_zero_left] at hl; simp only [Pi.zero_apply,
    evalPolyVec_zero, Matrix.mulVec_zero, add_zero, cellL2Inner_fun_zero_left',
    Finset.sum_const_zero, neg_zero, zero_add] at hl
  have hBeq k x : sys.B k x = sys.B k 0 := by obtain ⟨B₀, h⟩ := hB_const k; rw [h x, h 0]
  have hm e f (hsub : M.mortarGeom e ⊆ (M.cell K).facet f) : M.mortarL2Inner e (fun x ↦
      twoFieldNormalB sys ((M.cell K).normal f) x.1 *ᵥ (uHat e).1 x) (fun x ↦ evalPolyVec wσ x.1) =
      ∑ k : Fin d, ((M.cell K).normal f k) * M.mortarL2Inner e (uHat e).1
        (fun x ↦ evalPolyVec (w k) x.1) := by
    have hpt (x : M.mortarGeom e) : (twoFieldNormalB sys ((M.cell K).normal f) x.1 *ᵥ
        (uHat e).1 x) ⬝ᵥ evalPolyVec wσ x.1 = ∑ k : Fin d, ((M.cell K).normal f k) *
        ((uHat e).1 x ⬝ᵥ evalPolyVec (w k) x.1) := by
      rw [twoFieldNormalB_def, normalFluxOp_def]; simp_rw [hBeq]
      rw [Matrix.sum_mulVec, sum_dotProduct]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Matrix.smul_mulVec, smul_dotProduct, smul_eq_mul, dotProduct_comm,
        Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hwσ k x.1, dotProduct_comm]
    simp only [MortarMesh.mortarL2Inner_def, hpt]
    rw [integral_finsetSum _ fun k _ ↦ ((integrable_mortar_trace_eval' K f e hsub
      (continuousOn_const : ContinuousOn (fun _ ↦ (1 : Matrix (Fin mU) (Fin mU) ℝ)) _) (uHat e)
      (continuousOn_evalPolyVec' _ (w k))).const_mul ((M.cell K).normal f k)).congr
      (ae_of_all _ fun x ↦ by simp [Matrix.one_mulVec, dotProduct_comm])]
    exact Finset.sum_congr rfl fun k _ ↦ integral_const_mul _ _
  rw [← hl]; simp only [cellFacetSumMortars_def]; exact Finset.sum_congr rfl fun f _ ↦
    congrArg₂ (· + ·) (Finset.sum_congr rfl fun e he ↦ (hm (Sum.inl e) f
      (M.intGeom_subset_of_mem_facetIntMortars he)).symm) (Finset.sum_congr rfl fun e he ↦
      (hm (Sum.inr e) f (M.bdryGeom_subset_of_mem_facetBdryMortars he)).symm)
end FullCoercivityGlobal

/-! ### 5. Partial Coercivity Local Well-Posedness -/

section PartialCoercivityLocal
variable {d mSigma mU : ℕ} {Cell IntMortar BdryMortar : Type*}

/-- **Local well-posedness with partial coercivity** (`lem:Fds_two_partial_hp_localCon`): under
`(A.1)–(A.3)`, `(A4.a)–(A4.b)`, `(A.5)–(A.6)`, `(1/2) C_n + T > 0` on `K`, `JointlyInjectiveCol`,
and at least one mortar on `K`, the local two-field problem is nondegenerate and admits unique
primal and adjoint solutions. -/
theorem twoField_partial_local_wellPosed [Fintype IntMortar] [Fintype BdryMortar]
    (M : MortarMesh d Cell IntMortar BdryMortar) (sys : TwoFieldFriedrichs d mSigma mU)
    (T : ∀ K : Cell, Fin (M.cell K).numFacets → EuclideanSpace ℝ (Fin d) →
      Matrix (Fin mU) (Fin mU) ℝ) (hB : IsCellwiseC1On M sys.Ω sys.B)
    (hC : IsCellwiseC1On M sys.Ω sys.C) (hpartial : IsPartiallyCoercive sys)
    (hA4b : HasConstantBAndZeroOffDiagG sys) (hB_inj : JointlyInjectiveCol (fun k ↦ sys.B k 0))
    (K : Cell) (hT_cont : ∀ f, ContinuousOn (T K f) (M.cell K).closedSet)
    (hT_nn : ∀ f, ∀ x ∈ (M.cell K).closedSet,
      IsQuadNonneg ((1 / 2 : ℝ) • twoFieldNormalC sys ((M.cell K).normal f) x + T K f x))
    (hT_pos : ∀ f, ∀ x ∈ (M.cell K).closedSet, ∀ v : Fin mU → ℝ, v ⬝ᵥ (((1 / 2 : ℝ) •
      twoFieldNormalC sys ((M.cell K).normal f) x + T K f x) *ᵥ v) = 0 → v = 0)
    (hMortar : ∃ f : Fin (M.cell K).numFacets,
      (M.facetIntMortars K f).Nonempty ∨ (M.facetBdryMortars K f).Nonempty) :
    let B := twoFieldLocalBilin M sys T K hB hC hT_cont; B.Nondegenerate ∧ (∀ uHat (rhsS :
      _ →ₗ[ℝ] ℝ) (rhsU : _ →ₗ[ℝ] ℝ), ∃! sol : PolyVec d _ _ × _, (∀ wσ, twoFieldCellLocal1 M sys K
      sol.1 sol.2 uHat wσ = rhsS wσ) ∧ (∀ wu, twoFieldCellLocal2 M sys T K sol.1 sol.2 uHat wu =
      rhsU wu)) ∧ (∀ rhs : _ →ₗ[ℝ] ℝ, ∃! ψ, ∀ δz, B δz ψ = rhs δz) := by
  refine local_wellPosed_of_ker_eq_zero M sys T K hB hC hT_cont fun σK uK hz ↦ ?_
  have hB_const := hA4b.2.2; have hzz := hz (σK, uK); simp only [twoFieldLocalBilin_apply] at hzz
  have hen := twoField_local_energy_eq_cell' T hB hC K hT_cont hB_const σK uK
  have hm_nn := cellFacetSum_stabOp_nonneg' M sys T K hT_nn uK; obtain ⟨μ₀, hμ₀, hco⟩ := hpartial
  have hlow := cellQuadForm_partial_lowerBound M sys hB.cell_subset hB_const hco K σK uK
  have hs_nn := cellL2Inner_self_nonneg (M.cell K) (evalPolyVec σK)
  have hσ0 : σK = 0 := (cellL2Inner_self_eq_zero_iff (M.cell K) σK).1 (by nlinarith)
  obtain ⟨hmI, hmB⟩ := cellFacetSum_stabOp_eq_zero' M sys T K hT_nn uK (by nlinarith)
  have hI f e (he : e ∈ M.facetIntMortars K f) (x : M.mortarGeom (Sum.inl e)) :=
    restrict_sub_eq_zero_of_quad_zero M sys T hC K f (Sum.inl e)
      (M.intGeom_subset_of_mem_facetIntMortars he) (cellDeg_le_mortarDeg_of_mem_facetIntMortars he)
      (hT_cont f) (hT_nn f) (hT_pos f) uK 0
      (by simpa only [Submodule.coe_zero, Pi.zero_apply, sub_zero] using hmI f e he) x
  have hBdry f e (he : e ∈ M.facetBdryMortars K f) (x : M.mortarGeom (Sum.inr e)) :=
    restrict_sub_eq_zero_of_quad_zero M sys T hC K f (Sum.inr e)
      (M.bdryGeom_subset_of_mem_facetBdryMortars he) (cellDeg_le_mortarDeg_of_mem_facetBdryMortars
      he) (hT_cont f) (hT_nn f) (hT_pos f) uK 0
      (by simpa only [Submodule.coe_zero, Pi.zero_apply, sub_zero] using hmB f e he) x
  have hu_const := const_of_local1_zero_of_trace_eq hB hA4b hB_inj K uK 0 (fun wσ ↦ by
    simpa only [twoFieldLocalBilin_apply, twoFieldCellLocal2_zero_right, add_zero, hσ0] using
      hz (wσ, 0)) hI hBdry
  have hc0 : evalPolyVec uK 0 = 0 := by
    obtain ⟨f, ⟨e, he⟩ | ⟨e, he⟩⟩ := hMortar
    · obtain ⟨p₀, hp₀⟩ := M.mortarGeom_nonempty (Sum.inl e); have hx := hI f e he ⟨p₀, hp₀⟩
      rw [hu_const, evalPolyVec_constPolyVec] at hx
      simpa only [Pi.zero_apply, Submodule.coe_zero] using hx
    · obtain ⟨p₀, hp₀⟩ := M.mortarGeom_nonempty (Sum.inr e); have hx := hBdry f e he ⟨p₀, hp₀⟩
      rw [hu_const, evalPolyVec_constPolyVec] at hx
      simpa only [Pi.zero_apply, Submodule.coe_zero] using hx
  exact ⟨hσ0, by rw [hu_const, hc0, constPolyVec_zero']⟩
end PartialCoercivityLocal

/-! ### 6. Partial Coercivity Pure-Neumann Counterexample and Boundary-Connected Repair -/

section PartialCoercivityGlobal
variable {d mSigma mU : ℕ} {Cell IntMortar BdryMortar : Type*}

/-- **Pure-Neumann counterexample under partial coercivity** (`theo:Fds_two_partial_hp_globalCon`):
on a one-cell pure-Neumann square (`ρ = 0`) for the elliptic mixed system (`(A.1)–(A.6)`,
`(A4.a)–(A4.b)`, `(M.1)–(M.2)`, `(1/2) C_n + T = 1 > 0`, and `JointlyInjectiveCol`), constant
modes `(0, 1, 1)` lie in `ker(twoFieldPrimalBilin)`. -/
theorem exists_ker_ne_bot_twoField_partial_pureNeumann :
    ∃ (M : MortarMesh 2 (Fin 1) Empty (Fin 2 ⊕ Fin 2)) (sys : TwoFieldFriedrichs 2 2 1)
      (T : ∀ K : Fin 1, Fin (M.cell K).numFacets → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 1)
        (Fin 1) ℝ) (ρ : Fin 2 ⊕ Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ)
      (hB : IsCellwiseC1On M sys.Ω sys.B) (hC : IsCellwiseC1On M sys.Ω sys.C)
      (hT : ∀ K f, ContinuousOn (T K f) (M.cell K).closedSet) (hρ : ∀ e,
        M.bdryKind e ≠ .dirichlet → ContinuousOn (ρ e) (M.cell (M.bdryCell e)).closedSet),
      IsPartiallyCoercive sys ∧ HasConstantBAndZeroOffDiagG sys ∧
      JointlyInjectiveCol (fun k ↦ sys.B k 0) ∧
      (∀ K f, ∀ x ∈ (M.cell K).closedSet,
        IsQuadNonneg ((1 / 2 : ℝ) • twoFieldNormalC sys ((M.cell K).normal f) x + T K f x) ∧
        ∀ v : Fin 1 → ℝ, v ⬝ᵥ (((1 / 2 : ℝ) • twoFieldNormalC sys ((M.cell K).normal f) x +
          T K f x) *ᵥ v) = 0 → v = 0) ∧
      (∀ e : Fin 2 ⊕ Fin 2, M.bdryKind e ≠ .dirichlet → ∀ x ∈ M.bdryGeom e, IsQuadNonneg
        ((1 / 2 : ℝ) • twoFieldNormalC sys (M.mortarNormal (Sum.inr e)) x +
          ρ e x • (1 : Matrix (Fin 1) (Fin 1) ℝ))) ∧
      (∀ e : Fin 2 ⊕ Fin 2, ∀ x ∈ M.bdryGeom e,
        let Bn := twoFieldNormalB sys (M.mortarNormal (Sum.inr e)) x
        let Cn := twoFieldNormalC sys (M.mortarNormal (Sum.inr e)) x
        let An :=
          Matrix.fromBlocks 0 Bn Bnᵀ Cn
        if M.bdryKind e = .dirichlet then IsAdmissibleBdryOp An (twoFieldBdryOp 1 Bn (1 + Cn))
        else IsAdmissibleBdryOp An (twoFieldBdryOp (-1) Bn ((2 * ρ e x) • 1 + Cn))) ∧
      ∃ z : twoFieldPrimalSpace M 2 1, z ≠ 0 ∧ ∀ w,
        twoFieldPrimalBilin M sys T ρ hB hC hT hρ z w = 0 := by
  let M := boxOneCellMesh ![0, 0] ![1, 1] unitSquare_hab' 0 (fun _ ↦ .neumann)
  let sys := ellipticTwoFieldSystem Set.univ (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ))
    aestronglyMeasurable_const (ae_of_all _ fun _ ↦ Matrix.isHermitian_one)
    ⟨1, one_pos, 1, one_pos, ae_of_all _ fun _ v ↦ ⟨by simp, by simp⟩⟩
  let T : ∀ K : Fin 1, Fin (M.cell K).numFacets → EuclideanSpace ℝ (Fin 2) →
      Matrix (Fin 1) (Fin 1) ℝ := fun _ _ _ ↦ 1
  let ρ : Fin 2 ⊕ Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ _ ↦ 0
  have hB : IsCellwiseC1On M sys.Ω sys.B :=
    isCellwiseC1On_const' M sys.B fun k ↦ ⟨canonicalBasisColVec 2 k, fun _ ↦ rfl⟩
  have hC : IsCellwiseC1On M sys.Ω sys.C := isCellwiseC1On_const' M sys.C fun _ ↦ ⟨0, fun _ ↦ rfl⟩
  have hB_sys : ∀ k x, sys.B k x = canonicalBasisColVec 2 k := fun _ _ ↦ rfl
  have hC_sys : ∀ k x, sys.C k x = 0 := fun _ _ ↦ rfl
  have hCn0 n x : twoFieldNormalC sys n x = 0 := by
    rw [twoFieldNormalC_def, normalFluxOp_def]; simp [hC_sys]
  have hG0 : sys.Gsu = 0 ∧ sys.Gus = 0 ∧ sys.Guu = 0 := ⟨rfl, rfl, rfl⟩
  refine ⟨M, sys, T, ρ, hB, hC, (fun _ _ ↦ continuousOn_const), (fun _ _ ↦ continuousOn_const),
    ellipticTwoFieldSystem_isPartiallyCoercive _ _ _ _ _,
    ellipticTwoFieldSystem_hasConstantBAndZeroOffDiagG _ _ _ _ _,
    jointlyInjectiveCol_canonicalBasisColVec 2, fun _ _ _ _ ↦ by
      rw [hCn0, smul_zero, zero_add]
      exact ⟨IsQuadNonneg.of_posSemidef Matrix.PosSemidef.one, fun v hv ↦ by
        simpa [T, dotProduct_self_eq_zero] using hv⟩,
    fun _ _ _ _ _ ↦ by simp [hCn0, ρ], fun e x _ ↦ ce_isAdmissibleBdryOp' hB_sys hC_sys (fun _ _ ↦
      rfl) e x, ?_⟩
  let u : VolumeSpace M 1 := fun K ↦ constPolyVec 2 (M.cellDeg K) ![1]
  let uHat : TraceProductSpace M 1 := constTraceSpace M ![1]
  have hu_ev : evalPolyVec (u 0) = fun _ ↦ ![1] := funext fun x ↦ evalPolyVec_constPolyVec _ _ _ x
  refine ⟨(0, u, uHat), fun hz ↦ ?_, fun ⟨wσ, wu, wHat⟩ ↦ ?_⟩
  · have h1 := congrFun (congrArg (fun x : twoFieldPrimalSpace M 2 1 ↦
      evalPolyVec (x.2.1 0) 0) hz) 0; rw [hu_ev] at h1; norm_num at h1
  · have hcross := cell_ibp_const_cross (M.cell 0) isOpen_univ (Set.subset_univ _)
      (fun k ↦ canonicalBasisColVec 2 k) (contDiff_evalPolyVec (n := 1) (wσ 0)).contDiffOn
      (contDiff_evalPolyVec (n := 1) (u 0)).contDiffOn
    have hpd0 (k : Fin 2) : partialDeriv k (evalPolyVec (u 0)) = 0 := by
      rw [hu_ev]; ext x j; simp [partialDeriv_def]
    simp only [hpd0, cellL2Inner_zero_right, Finset.sum_const_zero, add_zero] at hcross
    have hmort := cell_facet_l2Inner_rect_eq_sum_mortars' M 0 (hB.continuousOn_normalFlux 0)
      (u 0) (wσ 0); conv_lhs at hmort => simp only [normalFluxOp_def, hB_sys]
    conv_rhs at hmort => simp only [hB_sys, hu_ev]
    have hL1 : twoFieldCellLocal1 M sys 0 ((0 : VolumeSpace M 2) 0) (u 0) uHat (wσ 0) = 0 := by
      rw [twoFieldCellLocal1_def]
      simp only [uHat, constTraceSpace_coe, twoFieldNormalB_def, hB_sys, ← hmort, ← hcross,
        Pi.zero_apply, evalPolyVec_zero, Matrix.mulVec_zero, hG0.1, Matrix.zero_mulVec, zero_add,
        cellL2Inner_fun_zero_left']; ring
    have hfl (f : Fin (M.cell 0).numFacets) x : twoFieldFacetFluxU M sys T 0 f 0 (u 0) ![1] x =
        0 := by simp [twoFieldHDGFluxU_def, hu_ev, hCn0, T]
    have hL2 : twoFieldCellLocal2 M sys T 0 ((0 : VolumeSpace M 2) 0) (u 0) uHat (wu 0) = 0 := by
      rw [twoFieldCellLocal2_def]; simp only [Pi.zero_apply, evalPolyVec_zero, Matrix.mulVec_zero,
        hC_sys, hG0.2.1, hG0.2.2, Matrix.zero_mulVec, zero_add, cellL2Inner_fun_zero_left',
        Finset.sum_const_zero, neg_zero, cellFacetSumMortars_def, uHat, constTraceSpace_coe, hfl,
        mortarL2Inner_fun_zero_left']
    have hNR (e : Fin 2 ⊕ Fin 2) : twoFieldNRBdryTerm M sys T ρ 0 u uHat e (wHat (Sum.inr e)) =
        0 := by
      rw [twoFieldNRBdryTerm_def, show M.bdryCell e = 0 from rfl]
      simp only [Pi.zero_apply, uHat, constTraceSpace_coe, twoFieldHDGFluxU_def, hu_ev, hCn0, T, ρ,
        zero_smul, add_zero, Matrix.zero_mulVec, evalPolyVec_zero, Matrix.mulVec_zero, sub_self,
        mortarL2Inner_fun_zero_left']
    rw [twoFieldPrimalBilin_apply, twoFieldPrimalBilinFun_def]; simp only [Fin.sum_univ_one, hL1,
      hL2, Fintype.sum_empty, hNR, show ∀ e : Fin 2 ⊕ Fin 2, M.bdryKind e ≠ .dirichlet from
        fun _ ↦ by simp [M], ↓reduceIte, Finset.sum_const_zero, sub_zero, add_zero]

/-- **Repaired global well-posedness with partial coercivity and boundary reachability**
(`theo:Fds_two_partial_hp_globalCon`, repaired): under `(A.1)–(A.3)`, `(A4.a)–(A4.b)`,
`(A.5)–(A.6)`, `(M.1)`, `(1/2) C_n + T > 0`, `JointlyInjectiveCol`, and `IsConnectedToBdry` to
Dirichlet or strictly positive Robin boundary mortars, both the primal and adjoint global problems
admit unique solutions. -/
theorem twoField_partial_global_wellPosed [Fintype Cell] [Fintype IntMortar] [Fintype BdryMortar]
    (M : MortarMesh d Cell IntMortar BdryMortar) (sys : TwoFieldFriedrichs d mSigma mU)
    (T : ∀ K : Cell, Fin (M.cell K).numFacets → EuclideanSpace ℝ (Fin d) →
      Matrix (Fin mU) (Fin mU) ℝ) (ρ : BdryMortar → EuclideanSpace ℝ (Fin d) → ℝ)
    (hB : IsCellwiseC1On M sys.Ω sys.B) (hC : IsCellwiseC1On M sys.Ω sys.C)
    (hpartial : IsPartiallyCoercive sys) (hA4b : HasConstantBAndZeroOffDiagG sys)
    (hB_inj : JointlyInjectiveCol (fun k ↦ sys.B k 0))
    (hT_cont : ∀ K f, ContinuousOn (T K f) (M.cell K).closedSet)
    (hρ_cont : ∀ e, M.bdryKind e ≠ .dirichlet →
      ContinuousOn (ρ e) (M.cell (M.bdryCell e)).closedSet)
    (hT_nn : ∀ K f, ∀ x ∈ (M.cell K).closedSet,
      IsQuadNonneg ((1 / 2 : ℝ) • twoFieldNormalC sys ((M.cell K).normal f) x + T K f x))
    (hT_pos : ∀ K f, ∀ x ∈ (M.cell K).closedSet, ∀ v : Fin mU → ℝ, v ⬝ᵥ (((1 / 2 : ℝ) •
      twoFieldNormalC sys ((M.cell K).normal f) x + T K f x) *ᵥ v) = 0 → v = 0)
    (hM1 : ∀ e : BdryMortar, M.bdryKind e ≠ .dirichlet → ∀ x ∈ M.bdryGeom e, IsQuadNonneg
      ((1 / 2 : ℝ) • twoFieldNormalC sys (M.mortarNormal (Sum.inr e)) x +
        ρ e x • (1 : Matrix (Fin mU) (Fin mU) ℝ)))
    (hconn : M.IsConnectedToBdry {e : BdryMortar | M.bdryKind e = .dirichlet ∨ ∀ x ∈ M.bdryGeom e,
      ∀ v : Fin mU → ℝ, v ⬝ᵥ (((1 / 2 : ℝ) • twoFieldNormalC sys (M.mortarNormal (Sum.inr e)) x +
        ρ e x • (1 : Matrix (Fin mU) (Fin mU) ℝ)) *ᵥ v) = 0 → v = 0}) :
    let B := twoFieldPrimalBilin M sys T ρ hB hC hT_cont hρ_cont; (∀ rhs : Module.Dual ℝ
      (twoFieldPrimalSpace M mSigma mU), ∃! sol, ∀ test, B sol test = rhs test) ∧ (∀ rhs :
      Module.Dual ℝ (twoFieldPrimalSpace M mSigma mU), ∃! ψ, ∀ δz, B δz ψ = rhs δz) := by
  refine global_wellPosed_of_ker_eq_zero M sys T ρ hB hC hT_cont hρ_cont fun σ u uHat hsol ↦ ?_
  have hB_const := hA4b.2.2
  have hen := twoField_global_energy_eq T ρ hB hC hT_cont hρ_cont hB_const hsol
  obtain ⟨μ₀, hμ₀, hco⟩ := hpartial
  have hquad_nn K : 0 ≤ twoFieldCellQuadForm M sys K (σ K) (u K) := (mul_nonneg hμ₀.le
    (cellL2Inner_self_nonneg _ _)).trans
    (cellQuadForm_partial_lowerBound M sys hB.cell_subset hB_const hco K (σ K) (u K))
  obtain ⟨hQ0, hI0, hD0, hNR0⟩ := global_energy_terms_eq_zero hT_nn hM1 hquad_nn hen
  have hσ0 : σ = 0 := funext fun K ↦ (cellL2Inner_self_eq_zero_iff (M.cell K) (σ K)).1 <| by
    have hlow := cellQuadForm_partial_lowerBound M sys hB.cell_subset hB_const hco K (σ K) (u K)
    have hs_nn := cellL2Inner_self_nonneg (M.cell K) (evalPolyVec (σ K))
    rw [hQ0 K] at hlow; nlinarith
  have heq := (twoFieldPrimalBilin_iff_equations M sys T ρ 0 0 0 0 σ u uHat).1 fun w ↦ by
    rw [hsol w, twoFieldPrimalRhsFun_zero]
  have hIntL e (x : M.mortarGeom (Sum.inl e)) :=
    restrict_sub_eq_zero_of_quad_zero M sys T hC _ _ (Sum.inl e) (M.intGeom_subset_left e)
      (M.cellDeg_left_le_mortarDeg e) (hT_cont _ _) (hT_nn _ _) (hT_pos _ _) _ _ (hI0 e).1 x
  have hIntR e (x : M.mortarGeom (Sum.inl e)) :=
    restrict_sub_eq_zero_of_quad_zero M sys T hC _ _ (Sum.inl e) (M.intGeom_subset_right e)
      (M.cellDeg_right_le_mortarDeg e) (hT_cont _ _) (hT_nn _ _) (hT_pos _ _) _ _ (hI0 e).2 x
  have hBdryEq e (x : M.mortarGeom (Sum.inr e)) :
      evalPolyVec (u (M.bdryCell e)) x.1 = (uHat (Sum.inr e)).1 x := by
    by_cases he : M.bdryKind e = .dirichlet
    · have hu := restrict_sub_eq_zero_of_quad_zero M sys T hC _ _ (Sum.inr e) (M.bdryGeom_subset e)
        (M.cellDeg_bdry_le_mortarDeg e) (hT_cont _ _) (hT_nn _ _) (hT_pos _ _) _ 0
        (by simpa only [Submodule.coe_zero, Pi.zero_apply, sub_zero] using hD0 e he) x
      rw [hu, dirichlet_trace_eq_zero_of_sol hsol e he]
    · exact restrict_sub_eq_zero_of_quad_zero M sys T hC _ _ (Sum.inr e) (M.bdryGeom_subset e)
        (M.cellDeg_bdry_le_mortarDeg e) (hT_cont _ _) (hT_nn _ _) (hT_pos _ _) _ _ (hNR0 e he).1 x
  have hu_const K : u K = constPolyVec d (M.cellDeg K) (evalPolyVec (u K) 0) := by
    refine const_of_local1_zero_of_trace_eq hB hA4b hB_inj K (u K) uHat (fun wσ ↦ by
      simpa [hσ0] using heq.1 K wσ) (fun f e he x ↦ ?_) (fun f e he x ↦ ?_)
    · rcases (M.mem_facetIntMortars_iff).1 he with hL | hR
      · obtain ⟨rfl, _⟩ := Sigma.ext_iff.1 hL; exact hIntL e x
      · obtain ⟨rfl, _⟩ := Sigma.ext_iff.1 hR; exact hIntR e x
    · obtain ⟨rfl, _⟩ := Sigma.ext_iff.1 ((M.mem_facetBdryMortars_iff).1 he); exact hBdryEq e x
  have hu_S e (heS : M.bdryKind e = .dirichlet ∨ ∀ x ∈ M.bdryGeom e, ∀ v : Fin mU → ℝ,
      v ⬝ᵥ (((1 / 2 : ℝ) • twoFieldNormalC sys (M.mortarNormal (Sum.inr e)) x +
        ρ e x • (1 : Matrix (Fin mU) (Fin mU) ℝ)) *ᵥ v) = 0 → v = 0)
      (x : EuclideanSpace ℝ (Fin d)) (hx : x ∈ M.bdryGeom e) :
      evalPolyVec (u (M.bdryCell e)) x = 0 := by
    have heq_x := hBdryEq e ⟨x, hx⟩; by_cases hd : M.bdryKind e = .dirichlet
    · rw [heq_x, dirichlet_trace_eq_zero_of_sol hsol e hd]; rfl
    · have huH0 : uHat (Sum.inr e) = 0 := eq_zero_on_mortar_of_continuous_quadPos M (Sum.inr e) _
        (M.cell (M.bdryCell e)).isCompact_closedSet
        ((M.bdryGeom_subset e).trans ((M.cell _).facet_subset_closedSet _))
        (((hC.continuousOn_normalFlux (M.bdryCell e) (M.bdryFacet e)).const_smul (1 / 2 : ℝ)).add
          ((hρ_cont e hd).smul continuousOn_const))
        (hM1 e hd) (heS.resolve_left hd) (uHat (Sum.inr e)) (hNR0 e hd).2
      rw [heq_x, huH0]; rfl
  have hprop K x : evalPolyVec (u K) x = 0 := hconn.propagate_const_fun
    (fun K y ↦ evalPolyVec (u K) y) 0 (fun K x y ↦ by
      rw [hu_const K, evalPolyVec_constPolyVec, evalPolyVec_constPolyVec]) hu_S
    (fun e x hx ↦ (hIntL e ⟨x, hx⟩).trans (hIntR e ⟨x, hx⟩).symm) K x
  refine ⟨hσ0, funext fun K ↦ by rw [hu_const K, hprop K 0, constPolyVec_zero']; rfl,
    funext fun e ↦ Subtype.ext (funext fun x ↦ ?_)⟩
  rcases e with ei | eb <;>
    [rw [← hIntL ei x, hprop _ x.1]; rw [← hBdryEq eb x, hprop _ x.1]] <;> rfl

end PartialCoercivityGlobal
end Papers.arxiv_2304_03690
end
