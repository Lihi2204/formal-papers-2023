module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ju Tan, Ming Xu, "Cyclic Finser metrics on
   homogeneous spaces", arXiv:2304.01034, https://arxiv.org/abs/2304.01034. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Finsler.Cartan
public import PaperLib.Geometry.Lie.ReductiveConnection
public import PaperLib.Geometry.MetricLieGroup.Milnor
public import PaperLib.LinearAlgebra.SesquilinearForm.PosDef
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Normed.Module.FiniteDimension

import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Foundations of Homogeneous Finsler Geometry

Core bridge lemmas for `FinslerGeometry.IsMinkowskiNorm`, `FinslerGeometry.fundamentalTensor`,
and `FinslerGeometry.cartanTensor`, together with naturally reductive homogeneous Finsler spaces,
spray vector fields, connection operators, and homogeneous Riemann curvature, following Section 2
of Ju Tan and Ming Xu, "Cyclic Finser metrics on homogeneous spaces" (`arXiv:2304.01034`).

## Main definitions

* `Papers.arxiv_2304_01034.IsAdInvariantMinkowskiNorm`: infinitesimal
  $\mathrm{ad}(\mathfrak{h})$-invariance of a Finsler metric on a reductive homogeneous Lie
  algebra.
* `Papers.arxiv_2304_01034.IsNaturallyReductiveFinsler`: naturally reductive homogeneous
  Finsler condition with respect to a reductive decomposition
  $\mathfrak{g} = \mathfrak{h} \oplus \mathfrak{m}$.
* `Papers.arxiv_2304_01034.sprayVector`, `Papers.arxiv_2304_01034.connectionFunctional`,
  `Papers.arxiv_2304_01034.connectionOp`, `Papers.arxiv_2304_01034.riemannCurvature`: spray
  vector field $\eta$, connection functional and operator $N$, and homogeneous Riemann curvature
  $R_y$ on left-invariant Finsler Lie algebras.

## Main results

* `Papers.arxiv_2304_01034.fundamentalTensor_toBilinForm_isPosDef`,
  `Papers.arxiv_2304_01034.cartanTensor_apply_self_3`,
  `Papers.arxiv_2304_01034.isMinkowskiNorm_continuous`,
  `Papers.arxiv_2304_01034.exists_mem_sdiff_forall_fundamentalTensor_eq_zero`: positive
  definiteness, radial Cartan vanishing, continuity, and variational orthogonality on proper
  subspaces for `FinslerGeometry.IsMinkowskiNorm`.
* `Papers.arxiv_2304_01034.fundamentalTensor_sprayVector`,
  `Papers.arxiv_2304_01034.eq_sprayVector_iff`,
  `Papers.arxiv_2304_01034.two_mul_fundamentalTensor_connectionOp`,
  `Papers.arxiv_2304_01034.eq_connectionOp_iff`,
  `Papers.arxiv_2304_01034.riemannCurvature_apply`: defining identities and evaluation formulas
  for $\eta$, $N$, and $R_y$.

## Source correspondence

* Section 2 (`arXiv:2304.01034`, lines 160–208): fundamental tensor, Cartan tensor, naturally
  reductive homogeneous Finsler metric, spray vector field $\eta$, connection operator $N$, and
  homogeneous Riemann curvature formula.
-/

namespace Papers.arxiv_2304_01034

public section

open Filter Set Topology

/-! ### 1. Minkowski Norm Bridge and Variational Orthogonality -/

section MinkowskiProperties

private lemma sphere_one_nonempty_of_ne_zero {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {v : V} (hv : v ≠ 0) : (Metric.sphere (0 : V) 1).Nonempty := by
  refine ⟨‖v‖⁻¹ • v, ?_⟩
  rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hv)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]

/-- At any nonzero vector `y`, `(FinslerGeometry.fundamentalTensor F y).toBilinForm` is symmetric
and strictly positive definite (`LinearMap.IsPosDef`). -/
theorem fundamentalTensor_toBilinForm_isPosDef {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {F : V → ℝ} (hF : FinslerGeometry.IsMinkowskiNorm F) {y : V}
    (hy : y ≠ 0) :
    (FinslerGeometry.fundamentalTensor F y).toBilinForm.IsPosDef :=
  ⟨⟨fun u v ↦ hF.fundamentalTensor_symm hy u v⟩,
    fun _ hw ↦ hF.fundamentalTensor_pos hy hw⟩

/-- Radial contraction of `FinslerGeometry.cartanTensor` in its third slot vanishes at `y ≠ 0`:
$C_y(u, v, y) = 0$. -/
theorem cartanTensor_apply_self_3 {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F : V → ℝ} (hF : FinslerGeometry.IsMinkowskiNorm F) {y : V} (hy : y ≠ 0) (u v : V) :
    FinslerGeometry.cartanTensor F y u v y = 0 :=
  hF.cartanTensor_apply_self_3 hy u v

/-- On a finite-dimensional real normed space, a Minkowski norm is continuous everywhere. -/
theorem isMinkowskiNorm_continuous {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {F : V → ℝ} (hF : FinslerGeometry.IsMinkowskiNorm F) :
    Continuous F := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x = 0
  · subst hx
    by_cases hnt : Nontrivial V
    · obtain ⟨u₀, hu₀⟩ := exists_ne (0 : V)
      have hSne : (Metric.sphere (0 : V) 1).Nonempty := sphere_one_nonempty_of_ne_zero hu₀
      have hcontS : ContinuousOn F (Metric.sphere (0 : V) 1) :=
        hF.contDiffOn.continuousOn.mono fun z hz ↦ by
          rw [Metric.mem_sphere, dist_zero_right] at hz
          rintro rfl
          simp at hz
      obtain ⟨z₀, -, hz₀max⟩ := (isCompact_sphere (0 : V) 1).exists_isMaxOn hSne hcontS
      let M : ℝ := max (F z₀) 1
      have hM : 0 < M := lt_max_of_lt_right zero_lt_one
      rw [Metric.continuousAt_iff]
      intro ε hε
      refine ⟨ε / M, div_pos hε hM, fun z hz ↦ ?_⟩
      rw [dist_zero_right] at hz
      rw [Real.dist_eq, hF.map_zero, sub_zero]
      by_cases hz0 : z = 0
      · subst hz0
        simp [hF.map_zero, hε]
      · have hnz : 0 < ‖z‖ := norm_pos_iff.mpr hz0
        have hzS : ‖z‖⁻¹ • z ∈ Metric.sphere (0 : V) 1 := by
          rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
            abs_of_pos (inv_pos.mpr hnz), inv_mul_cancel₀ hnz.ne']
        have hFz : F z = ‖z‖ * F (‖z‖⁻¹ • z) := by
          conv_lhs => rw [← smul_inv_smul₀ hnz.ne' z]
          exact hF.smul_pos hnz (‖z‖⁻¹ • z)
        have hpos : 0 < F z := hF.pos_of_ne_zero hz0
        rw [abs_of_pos hpos, hFz]
        have hle : F (‖z‖⁻¹ • z) ≤ M := (hz₀max hzS).trans (le_max_left _ _)
        calc ‖z‖ * F (‖z‖⁻¹ • z) ≤ ‖z‖ * M := mul_le_mul_of_nonneg_left hle hnz.le
          _ < (ε / M) * M := mul_lt_mul_of_pos_right hz hM
          _ = ε := div_mul_cancel₀ ε hM.ne'
    · rw [not_nontrivial_iff_subsingleton] at hnt
      have hconst : F = fun _ ↦ 0 :=
        funext fun z ↦ by rw [Subsingleton.elim z 0, hF.map_zero]
      rw [hconst]
      exact continuous_const.continuousAt
  · exact hF.contDiffOn.continuousOn.continuousAt (isOpen_compl_singleton.mem_nhds hx)

/-- **Variational orthogonality on proper subspaces**: for any proper submodule $W \subsetneq V$
of a finite-dimensional real normed space and any Minkowski norm $F$, there exists
$y \in V \setminus W$ such that $g_y(w, y) = 0$ for all $w \in W$. -/
theorem exists_mem_sdiff_forall_fundamentalTensor_eq_zero {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] {F : V → ℝ}
    (hF : FinslerGeometry.IsMinkowskiNorm F) {W : Submodule ℝ V} (hW : W ≠ ⊤) :
    ∃ y : V, y ∉ W ∧ ∀ w ∈ W, FinslerGeometry.fundamentalTensor F y w y = 0 := by
  have hex : ∃ x₀ : V, x₀ ∉ W := by
    by_contra hall
    push Not at hall
    exact hW (eq_top_iff.mpr fun x _ ↦ hall x)
  obtain ⟨x₀, hx₀⟩ := hex
  have hx₀0 : x₀ ≠ 0 := fun h0 ↦ hx₀ (h0 ▸ W.zero_mem)
  have hSne : (Metric.sphere (0 : V) 1).Nonempty := sphere_one_nonempty_of_ne_zero hx₀0
  obtain ⟨u₀, hu₀S, hu₀min⟩ :=
    (isCompact_sphere (0 : V) 1).exists_isMinOn hSne
      (isMinkowskiNorm_continuous hF).continuousOn
  have hu₀0 : u₀ ≠ 0 := by
    rw [Metric.mem_sphere, dist_zero_right] at hu₀S
    rintro rfl
    simp at hu₀S
  let c₀ : ℝ := F u₀
  have hc₀ : 0 < c₀ := hF.pos_of_ne_zero hu₀0
  have hlower : ∀ z : V, c₀ * ‖z‖ ≤ F z := fun z ↦ by
    by_cases hz0 : z = 0
    · subst hz0
      simp [hF.map_zero]
    · have hnz : 0 < ‖z‖ := norm_pos_iff.mpr hz0
      have hzS : ‖z‖⁻¹ • z ∈ Metric.sphere (0 : V) 1 := by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hnz), inv_mul_cancel₀ hnz.ne']
      have hFz : F z = ‖z‖ * F (‖z‖⁻¹ • z) := by
        conv_lhs => rw [← smul_inv_smul₀ hnz.ne' z]
        exact hF.smul_pos hnz (‖z‖⁻¹ • z)
      rw [hFz, mul_comm]
      exact mul_le_mul_of_nonneg_left (hu₀min hzS) hnz.le
  let R : ℝ := F x₀ / c₀
  have hx₀R : x₀ ∈ Metric.closedBall (0 : V) R := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (le_div_iff₀' hc₀).mpr (hlower x₀)
  let A : Set V := {z : V | z - x₀ ∈ W}
  have hAx₀ : x₀ ∈ A := by simp [A]
  have hAclosed : IsClosed A :=
    W.isClosed_of_finiteDimensional.preimage (continuous_id.sub continuous_const)
  have hAne : (A ∩ Metric.closedBall 0 R).Nonempty := ⟨x₀, hAx₀, hx₀R⟩
  have hK : IsCompact (A ∩ Metric.closedBall 0 R) :=
    (isCompact_closedBall (0 : V) R).inter_left hAclosed
  obtain ⟨y, hyK, hymin⟩ :=
    hK.exists_isMinOn hAne (isMinkowskiNorm_continuous hF).continuousOn
  have hyA : y ∈ A := hyK.1
  have hy_not_W : y ∉ W := fun hyW ↦ by
    have hdiff : x₀ = y - (y - x₀) := by abel
    rw [hdiff] at hx₀
    exact hx₀ (W.sub_mem hyW hyA)
  have hy0 : y ≠ 0 := fun h0 ↦ hy_not_W (h0 ▸ W.zero_mem)
  have hy_global : ∀ z ∈ A, F y ≤ F z := fun z hzA ↦ by
    by_cases hzb : z ∈ Metric.closedBall (0 : V) R
    · exact hymin ⟨hzA, hzb⟩
    · rw [Metric.mem_closedBall, dist_zero_right, not_le] at hzb
      have hFy_le : F y ≤ F x₀ := hymin ⟨hAx₀, hx₀R⟩
      have hx₀_lt : F x₀ < c₀ * ‖z‖ := by
        have h1 := mul_lt_mul_of_pos_left hzb hc₀
        rwa [mul_div_cancel₀ _ hc₀.ne'] at h1
      exact hFy_le.trans (hx₀_lt.le.trans (hlower z))
  refine ⟨y, hy_not_W, fun w hw ↦ ?_⟩
  have hd_half : DifferentiableAt ℝ (FinslerGeometry.halfSq F) y :=
    (hF.contDiffAt_halfSq hy0).differentiableAt (by simp)
  have hline : HasDerivAt (fun t : ℝ ↦ y + t • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add y
  have hcomp : HasDerivAt (fun t : ℝ ↦ FinslerGeometry.halfSq F (y + t • w))
      (fderiv ℝ (FinslerGeometry.halfSq F) y w) 0 := by
    simpa only [Function.comp_def] using
      (by simpa only [zero_smul, add_zero] using hd_half.hasFDerivAt :
        HasFDerivAt _ _ (y + (0 : ℝ) • w)).comp_hasDerivAt 0 hline
  have hmin0 : IsLocalMin (fun t : ℝ ↦ FinslerGeometry.halfSq F (y + t • w)) 0 := by
    refine Filter.Eventually.of_forall fun t ↦ ?_
    have hytA : y + t • w ∈ A := by
      change (y + t • w) - x₀ ∈ W
      rw [show (y + t • w) - x₀ = (y - x₀) + t • w by abel]
      exact W.add_mem hyA (W.smul_mem t hw)
    have hFy_nonneg : 0 ≤ F y := hF.nonneg y
    have hFyt_nonneg : 0 ≤ F (y + t • w) := hF.nonneg (y + t • w)
    dsimp only
    rw [zero_smul, add_zero, FinslerGeometry.halfSq_apply, FinslerGeometry.halfSq_apply]
    nlinarith [hy_global (y + t • w) hytA, hFy_nonneg, hFyt_nonneg]
  have hderiv0 : fderiv ℝ (FinslerGeometry.halfSq F) y w = 0 :=
    hmin0.hasDerivAt_eq_zero hcomp
  rw [hF.fundamentalTensor_apply_self_right hy0 w, hderiv0]

end MinkowskiProperties

/-! ### 2. Naturally Reductive Homogeneous Finsler Spaces and Curvature Operators -/

section HomogeneousFinsler

variable {𝔤 : Type*} [PaperLib.NormedLieRing 𝔤] [PaperLib.NormedLieAlgebra ℝ 𝔤]

/-- Infinitesimal $\mathrm{ad}(\mathfrak{h})$-invariance of a Finsler metric on a reductive
homogeneous Lie algebra. -/
@[expose]
def IsAdInvariantMinkowskiNorm (𝔥 : LieSubalgebra ℝ 𝔤) (F : 𝔤 → ℝ) : Prop :=
  ∀ a ∈ 𝔥, ∀ y : 𝔤, y ≠ 0 → ∀ u v : 𝔤,
    FinslerGeometry.fundamentalTensor F y ⁅a, u⁆ v +
      FinslerGeometry.fundamentalTensor F y u ⁅a, v⁆ +
      2 * FinslerGeometry.cartanTensor F y u v ⁅a, y⁆ = 0

/-- A homogeneous Finsler space with reductive decomposition $\mathfrak{g} = \mathfrak{h} \oplus
\mathfrak{m}$ is *naturally reductive* if
$$g_y([x, u]_{\mathfrak{m}}, v) + g_y([x, v]_{\mathfrak{m}}, u) +
  2 C_y([x, y]_{\mathfrak{m}}, u, v) = 0$$
for all $y \in \mathfrak{m} \setminus \{0\}$ and $x, u, v \in \mathfrak{m}$. -/
@[expose]
def IsNaturallyReductiveFinsler {𝔥 : LieSubalgebra ℝ 𝔤} {𝔪 : Submodule ℝ 𝔤}
    (h : LieAlgebra.IsReductiveDecomposition 𝔥 𝔪) (F : 𝔤 → ℝ) : Prop :=
  ∀ y : 𝔤, y ∈ 𝔪 → y ≠ 0 → ∀ x ∈ 𝔪, ∀ u ∈ 𝔪, ∀ v ∈ 𝔪,
    FinslerGeometry.fundamentalTensor F y (h.projRight ⁅x, u⁆ : 𝔤) v +
      FinslerGeometry.fundamentalTensor F y (h.projRight ⁅x, v⁆ : 𝔤) u +
      2 * FinslerGeometry.cartanTensor F y (h.projRight ⁅x, y⁆ : 𝔤) u v = 0

/-- Characterization of `IsNaturallyReductiveFinsler`. -/
theorem isNaturallyReductiveFinsler_iff {𝔥 : LieSubalgebra ℝ 𝔤} {𝔪 : Submodule ℝ 𝔤}
    (h : LieAlgebra.IsReductiveDecomposition 𝔥 𝔪) (F : 𝔤 → ℝ) :
    IsNaturallyReductiveFinsler h F ↔
      ∀ y : 𝔤, y ∈ 𝔪 → y ≠ 0 → ∀ x ∈ 𝔪, ∀ u ∈ 𝔪, ∀ v ∈ 𝔪,
        FinslerGeometry.fundamentalTensor F y (h.projRight ⁅x, u⁆ : 𝔤) v +
          FinslerGeometry.fundamentalTensor F y (h.projRight ⁅x, v⁆ : 𝔤) u +
          2 * FinslerGeometry.cartanTensor F y (h.projRight ⁅x, y⁆ : 𝔤) u v = 0 :=
  Iff.rfl

section SprayAndCurvature

variable [FiniteDimensional ℝ 𝔤]

/-- The spray vector field $\eta(y) \in \mathfrak{m}$ ($y \in \mathfrak{m} \setminus \{0\}$)
of a homogeneous Finsler metric, defined via Riesz representation on $(\mathfrak{m}, g_y)$ by
$g_y(\eta(y), u) = g_y(y, [u, y]_{\mathfrak{m}})$ for all $u \in \mathfrak{m}$. -/
noncomputable def sprayVector {𝔥 : LieSubalgebra ℝ 𝔤} {𝔪 : Submodule ℝ 𝔤}
    (h : LieAlgebra.IsReductiveDecomposition 𝔥 𝔪) (F : 𝔤 → ℝ) (y : 𝔤) : 𝔪 := by
  classical
  let B := ((FinslerGeometry.fundamentalTensor F y).toBilinForm).restrict 𝔪
  exact if hnd : B.Nondegenerate then
    (B.toDual hnd).symm
      { toFun := fun u : 𝔪 ↦
          FinslerGeometry.fundamentalTensor F y y (h.projRight ⁅(u : 𝔤), y⁆ : 𝔤)
        map_add' := fun u₁ u₂ ↦ by simp only [Submodule.coe_add, add_lie, map_add]
        map_smul' := fun c u ↦ by
          simp only [SetLike.val_smul, smul_lie, map_smul, RingHom.id_apply] }
  else 0

/-- Defining inner product identity for the spray vector field:
$g_y(\eta(y), u) = g_y(y, [u, y]_{\mathfrak{m}})$ for all $u \in \mathfrak{m}$. -/
theorem fundamentalTensor_sprayVector {𝔥 : LieSubalgebra ℝ 𝔤} {𝔪 : Submodule ℝ 𝔤}
    (h : LieAlgebra.IsReductiveDecomposition 𝔥 𝔪) {F : 𝔤 → ℝ}
    (hF : FinslerGeometry.IsMinkowskiNorm F) {y : 𝔤} (hy0 : y ≠ 0) (u : 𝔪) :
    FinslerGeometry.fundamentalTensor F y (sprayVector h F y : 𝔤) (u : 𝔤) =
      FinslerGeometry.fundamentalTensor F y y (h.projRight ⁅(u : 𝔤), y⁆ : 𝔤) := by
  have hnd :
      (((FinslerGeometry.fundamentalTensor F y).toBilinForm).restrict 𝔪).Nondegenerate :=
    ((fundamentalTensor_toBilinForm_isPosDef hF hy0).domRestrict 𝔪).nondegenerate
  change (((FinslerGeometry.fundamentalTensor F y).toBilinForm).restrict 𝔪
    (sprayVector h F y)) u = _
  unfold sprayVector
  dsimp only
  rw [dite_eq_left hnd]
  exact (((FinslerGeometry.fundamentalTensor F y).toBilinForm).restrict 𝔪).apply_toDual_symm_apply
    _ u

/-- Uniqueness characterization of `sprayVector h F y`. -/
theorem eq_sprayVector_iff {𝔥 : LieSubalgebra ℝ 𝔤} {𝔪 : Submodule ℝ 𝔤}
    (h : LieAlgebra.IsReductiveDecomposition 𝔥 𝔪) {F : 𝔤 → ℝ}
    (hF : FinslerGeometry.IsMinkowskiNorm F) {y : 𝔤} (hy0 : y ≠ 0) (w : 𝔪) :
    w = sprayVector h F y ↔
      ∀ u : 𝔪, FinslerGeometry.fundamentalTensor F y (w : 𝔤) (u : 𝔤) =
        FinslerGeometry.fundamentalTensor F y y (h.projRight ⁅(u : 𝔤), y⁆ : 𝔤) := by
  have hnd :
      (((FinslerGeometry.fundamentalTensor F y).toBilinForm).restrict 𝔪).Nondegenerate :=
    ((fundamentalTensor_toBilinForm_isPosDef hF hy0).domRestrict 𝔪).nondegenerate
  refine ⟨fun hw u ↦ hw ▸ fundamentalTensor_sprayVector h hF hy0 u, fun hw ↦ ?_⟩
  rw [← sub_eq_zero]
  apply hnd.1
  intro u
  rw [map_sub, LinearMap.sub_apply]
  exact sub_eq_zero.mpr (by
    change FinslerGeometry.fundamentalTensor F y (w : 𝔤) (u : 𝔤) =
      FinslerGeometry.fundamentalTensor F y (sprayVector h F y : 𝔤) (u : 𝔤)
    rw [hw u, fundamentalTensor_sprayVector h hF hy0 u])

/-- Linear functional on $\mathfrak{m}$ defining the connection operator $N(y, v)$ via Riesz
representation. -/
noncomputable def connectionFunctional {𝔥 : LieSubalgebra ℝ 𝔤} {𝔪 : Submodule ℝ 𝔤}
    (h : LieAlgebra.IsReductiveDecomposition 𝔥 𝔪) (F : 𝔤 → ℝ) (y : 𝔤) (v : 𝔪) :
    Module.Dual ℝ 𝔪 where
  toFun u :=
    (1 / 2 : ℝ) *
      (FinslerGeometry.fundamentalTensor F y (h.projRight ⁅(u : 𝔤), (v : 𝔤)⁆ : 𝔤) y +
       FinslerGeometry.fundamentalTensor F y (h.projRight ⁅(u : 𝔤), y⁆ : 𝔤) (v : 𝔤) +
       FinslerGeometry.fundamentalTensor F y (h.projRight ⁅(v : 𝔤), y⁆ : 𝔤) (u : 𝔤) -
       2 * FinslerGeometry.cartanTensor F y (u : 𝔤) (v : 𝔤) (sprayVector h F y : 𝔤))
  map_add' u₁ u₂ := by
    simp only [Submodule.coe_add, add_lie, map_add, add_apply]
    ring
  map_smul' c u := by
    simp only [SetLike.val_smul, smul_lie, map_smul, smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

/-- Evaluation formula for `connectionFunctional h F y v`. -/
theorem connectionFunctional_apply {𝔥 : LieSubalgebra ℝ 𝔤} {𝔪 : Submodule ℝ 𝔤}
    (h : LieAlgebra.IsReductiveDecomposition 𝔥 𝔪) (F : 𝔤 → ℝ) (y : 𝔤) (v u : 𝔪) :
    connectionFunctional h F y v u =
      (1 / 2 : ℝ) *
        (FinslerGeometry.fundamentalTensor F y (h.projRight ⁅(u : 𝔤), (v : 𝔤)⁆ : 𝔤) y +
         FinslerGeometry.fundamentalTensor F y (h.projRight ⁅(u : 𝔤), y⁆ : 𝔤) (v : 𝔤) +
         FinslerGeometry.fundamentalTensor F y (h.projRight ⁅(v : 𝔤), y⁆ : 𝔤) (u : 𝔤) -
         2 * FinslerGeometry.cartanTensor F y (u : 𝔤) (v : 𝔤) (sprayVector h F y : 𝔤)) := by
  unfold connectionFunctional
  rfl

/-- The connection operator $N(y, \cdot) : \mathfrak{m} \to_{\mathbb{R}} \mathfrak{m}$
($y \in \mathfrak{m} \setminus \{0\}$) of a homogeneous Finsler space, defined via Riesz
representation on $(\mathfrak{m}, g_y)$ by
$$2 g_y(N(y, v), u) = g_y([u, v]_{\mathfrak{m}}, y) + g_y([u, y]_{\mathfrak{m}}, v) +
  g_y([v, y]_{\mathfrak{m}}, u) - 2 C_y(u, v, \eta(y)).$$ -/
noncomputable def connectionOp {𝔥 : LieSubalgebra ℝ 𝔤} {𝔪 : Submodule ℝ 𝔤}
    (h : LieAlgebra.IsReductiveDecomposition 𝔥 𝔪) (F : 𝔤 → ℝ) (y : 𝔤) : 𝔪 →ₗ[ℝ] 𝔪 := by
  classical
  let B := ((FinslerGeometry.fundamentalTensor F y).toBilinForm).restrict 𝔪
  exact if hnd : B.Nondegenerate then
    (B.toDual hnd).symm.toLinearMap.comp
      ({ toFun := connectionFunctional h F y
         map_add' := fun v₁ v₂ ↦ by
           ext u
           simp only [connectionFunctional, LinearMap.coe_mk, AddHom.coe_mk,
             LinearMap.add_apply, Submodule.coe_add, lie_add, add_lie, map_add, add_apply]
           ring
         map_smul' := fun c v ↦ by
           ext u
           simp only [connectionFunctional, LinearMap.coe_mk, AddHom.coe_mk,
             LinearMap.smul_apply, SetLike.val_smul, lie_smul, smul_lie, map_smul,
             smul_apply, smul_eq_mul, RingHom.id_apply]
           ring } : 𝔪 →ₗ[ℝ] Module.Dual ℝ 𝔪)
  else 0

/-- Defining inner product identity for the connection operator:
$2 g_y(N(y, v), u) = g_y([u, v]_{\mathfrak{m}}, y) + g_y([u, y]_{\mathfrak{m}}, v) +
g_y([v, y]_{\mathfrak{m}}, u) - 2 C_y(u, v, \eta(y))$. -/
theorem two_mul_fundamentalTensor_connectionOp {𝔥 : LieSubalgebra ℝ 𝔤} {𝔪 : Submodule ℝ 𝔤}
    (h : LieAlgebra.IsReductiveDecomposition 𝔥 𝔪) {F : 𝔤 → ℝ}
    (hF : FinslerGeometry.IsMinkowskiNorm F) {y : 𝔤} (hy0 : y ≠ 0) (v u : 𝔪) :
    2 * FinslerGeometry.fundamentalTensor F y (connectionOp h F y v : 𝔤) (u : 𝔤) =
      FinslerGeometry.fundamentalTensor F y (h.projRight ⁅(u : 𝔤), (v : 𝔤)⁆ : 𝔤) y +
      FinslerGeometry.fundamentalTensor F y (h.projRight ⁅(u : 𝔤), y⁆ : 𝔤) (v : 𝔤) +
      FinslerGeometry.fundamentalTensor F y (h.projRight ⁅(v : 𝔤), y⁆ : 𝔤) (u : 𝔤) -
      2 * FinslerGeometry.cartanTensor F y (u : 𝔤) (v : 𝔤) (sprayVector h F y : 𝔤) := by
  have hnd :
      (((FinslerGeometry.fundamentalTensor F y).toBilinForm).restrict 𝔪).Nondegenerate :=
    ((fundamentalTensor_toBilinForm_isPosDef hF hy0).domRestrict 𝔪).nondegenerate
  change 2 * (((FinslerGeometry.fundamentalTensor F y).toBilinForm).restrict 𝔪
    (connectionOp h F y v) u) = _
  unfold connectionOp
  dsimp only
  rw [dite_eq_left hnd, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearMap.BilinForm.apply_toDual_symm_apply]
  simp only [connectionFunctional, LinearMap.coe_mk, AddHom.coe_mk]
  ring

/-- Uniqueness characterization of `connectionOp h F y v`. -/
theorem eq_connectionOp_iff {𝔥 : LieSubalgebra ℝ 𝔤} {𝔪 : Submodule ℝ 𝔤}
    (h : LieAlgebra.IsReductiveDecomposition 𝔥 𝔪) {F : 𝔤 → ℝ}
    (hF : FinslerGeometry.IsMinkowskiNorm F) {y : 𝔤} (hy0 : y ≠ 0) (v w : 𝔪) :
    w = connectionOp h F y v ↔
      ∀ u : 𝔪, 2 * FinslerGeometry.fundamentalTensor F y (w : 𝔤) (u : 𝔤) =
        FinslerGeometry.fundamentalTensor F y (h.projRight ⁅(u : 𝔤), (v : 𝔤)⁆ : 𝔤) y +
        FinslerGeometry.fundamentalTensor F y (h.projRight ⁅(u : 𝔤), y⁆ : 𝔤) (v : 𝔤) +
        FinslerGeometry.fundamentalTensor F y (h.projRight ⁅(v : 𝔤), y⁆ : 𝔤) (u : 𝔤) -
        2 * FinslerGeometry.cartanTensor F y (u : 𝔤) (v : 𝔤) (sprayVector h F y : 𝔤) := by
  have hnd :
      (((FinslerGeometry.fundamentalTensor F y).toBilinForm).restrict 𝔪).Nondegenerate :=
    ((fundamentalTensor_toBilinForm_isPosDef hF hy0).domRestrict 𝔪).nondegenerate
  refine ⟨fun hw u ↦ hw ▸ two_mul_fundamentalTensor_connectionOp h hF hy0 v u, fun hw ↦ ?_⟩
  rw [← sub_eq_zero]
  apply hnd.1
  intro u
  have h1 := hw u
  have h2 := two_mul_fundamentalTensor_connectionOp h hF hy0 v u
  rw [map_sub, LinearMap.sub_apply]
  change FinslerGeometry.fundamentalTensor F y (w : 𝔤) (u : 𝔤) -
    FinslerGeometry.fundamentalTensor F y (connectionOp h F y v : 𝔤) (u : 𝔤) = 0
  linarith [h1, h2]

/-- The homogeneous Riemann curvature operator $R_y : \mathfrak{g} \to_{\mathbb{R}} \mathfrak{g}$
($y \in \mathfrak{g} \setminus \{0\}$) for a left-invariant Finsler metric on a Lie algebra
$\mathfrak{g}$, given by
$$R_y(u) = D_{\eta(y)} N(y, u) - N(y, N(y, u)) + N(y, [y, u]) - [y, N(y, u)].$$ -/
noncomputable def riemannCurvature (F : 𝔤 → ℝ) (y : 𝔤) : 𝔤 →ₗ[ℝ] 𝔤 where
  toFun u :=
    let h := LieAlgebra.isReductiveDecomposition_bot_top (R := ℝ) (L := 𝔤)
    let N := connectionOp h F y
    let uTop : (⊤ : Submodule ℝ 𝔤) := ⟨u, Submodule.mem_top⟩
    let η : 𝔤 := (sprayVector h F y : 𝔤)
    ((fderiv ℝ (fun z : 𝔤 ↦ (connectionOp h F z).toContinuousLinearMap) y η) uTop : 𝔤) -
      (N (N uTop) : 𝔤) + (N ⟨⁅y, u⁆, Submodule.mem_top⟩ : 𝔤) - ⁅y, (N uTop : 𝔤)⁆
  map_add' u₁ u₂ := by
    have hu : (⟨u₁ + u₂, Submodule.mem_top⟩ : (⊤ : Submodule ℝ 𝔤)) =
        ⟨u₁, Submodule.mem_top⟩ + ⟨u₂, Submodule.mem_top⟩ := rfl
    have hbr : (⟨⁅y, u₁ + u₂⁆, Submodule.mem_top⟩ : (⊤ : Submodule ℝ 𝔤)) =
        ⟨⁅y, u₁⁆, Submodule.mem_top⟩ + ⟨⁅y, u₂⁆, Submodule.mem_top⟩ := by
      ext
      simp [lie_add]
    dsimp only
    rw [hu, hbr, map_add, map_add, map_add, map_add]
    simp only [Submodule.coe_add]
    rw [lie_add]
    abel
  map_smul' c u := by
    have hu : (⟨c • u, Submodule.mem_top⟩ : (⊤ : Submodule ℝ 𝔤)) =
        c • ⟨u, Submodule.mem_top⟩ := rfl
    have hbr : (⟨⁅y, c • u⁆, Submodule.mem_top⟩ : (⊤ : Submodule ℝ 𝔤)) =
        c • ⟨⁅y, u⁆, Submodule.mem_top⟩ := by
      ext
      simp [lie_smul]
    dsimp only
    rw [hu, hbr, map_smul, map_smul, map_smul, map_smul]
    simp only [Submodule.coe_smul]
    rw [lie_smul, RingHom.id_apply]
    module

/-- Evaluation of `riemannCurvature F y` on `u : 𝔤`. -/
theorem riemannCurvature_apply (F : 𝔤 → ℝ) (y u : 𝔤) :
    riemannCurvature F y u =
      let h := LieAlgebra.isReductiveDecomposition_bot_top (R := ℝ) (L := 𝔤)
      let N := connectionOp h F y
      let uTop : (⊤ : Submodule ℝ 𝔤) := ⟨u, Submodule.mem_top⟩
      let η : 𝔤 := (sprayVector h F y : 𝔤)
      ((fderiv ℝ (fun z : 𝔤 ↦ (connectionOp h F z).toContinuousLinearMap) y η) uTop : 𝔤) -
        (N (N uTop) : 𝔤) + (N ⟨⁅y, u⁆, Submodule.mem_top⟩ : 𝔤) - ⁅y, (N uTop : 𝔤)⁆ := by
  unfold riemannCurvature
  rfl

end SprayAndCurvature

end HomogeneousFinsler

end

end Papers.arxiv_2304_01034
