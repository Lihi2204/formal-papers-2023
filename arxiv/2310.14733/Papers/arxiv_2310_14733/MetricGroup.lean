module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yvann Gaudillot--Estrada, Walter D van
   Suijlekom, "Convergence of Spectral Truncations for Compact Metric Groups", arXiv:2310.14733,
   https://arxiv.org/abs/2310.14733, DOI: https://doi.org/10.1093/imrn/rnaf197. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Topology.MetricSpace.IsometricSMul
public import TauCeti.RepresentationTheory.Compact.IsotypicBlock.Basic
public import TauCeti.RepresentationTheory.Compact.PeterWeyl
public import TauCeti.RepresentationTheory.Compact.RegularRepresentation
public import TauCeti.RepresentationTheory.Continuous.Representative
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.RepresentationTheory.Compact.Averaging

/-!
# Compact Metric Groups and Peter–Weyl Truncation Subspaces

This module develops the Hilbert-space and harmonic-analysis foundations for spectral truncations of
compact metric groups under standard Lean axioms, following Section 3 (and the operator/Rayleigh
identities used in Section 4) of Gaudillot–Estrada and van Suijlekom (`arXiv:2310.14733`).

## Main declarations

* `Papers.arxiv_2310_14733.IsBiInvariantMetric`: mixin class asserting left and right translation
  invariance of the metric on `G`, equivalent to `IsIsometricSMul G G ∧ IsIsometricSMul Gᵐᵒᵖ G` and
  inducing `IsTopologicalGroup G` (`isTopologicalGroup_of_isBiInvariantMetric`).
* `Papers.arxiv_2310_14733.CircleMetricGroup` and `Papers.arxiv_2310_14733.U2Group`: concrete
  abelian (`U(1)`) and infinite non-abelian (`U(2)`) compact bi-invariant metric groups
  (`u2Group_noncomm`).
* `Papers.arxiv_2310_14733.L2Group`, `Papers.arxiv_2310_14733.leftRegularOp`,
  `Papers.arxiv_2310_14733.rightRegularOp`: the Hilbert space `L²(G)` and regular unitaries.
* `Papers.arxiv_2310_14733.mulContinuousMap`: self-adjoint pointwise multiplication operator of
  `f : C(G, ℝ)` on `L²(G)`, with order reflection (`nonneg_iff_re_inner_mulContinuousMap_nonneg`),
  isometric norm (`norm_mulContinuousMap`), translation equivariance, and Haar averaging
  (`integral_comp_mulLeft_inv_eq_const`,
  `integral_re_inner_adjoint_leftRegularOp_mulContinuousMap`).
* `Papers.arxiv_2310_14733.peterWeylSubspace`, `Papers.arxiv_2310_14733.peterWeylProj`,
  `Papers.arxiv_2310_14733.peterWeylDenseSubspace`: finite-dimensional Peter–Weyl truncation
  subspaces `H_Λ`, orthogonal projections `P_Λ` commuting with `U_g` and `V_g`, density of `H_𝓕`
  (`dense_peterWeylDenseSubspace`), and Rayleigh norm identity
  (`norm_eq_sSup_abs_re_inner_mulContinuousMap`).
* `Papers.arxiv_2310_14733.exists_lipschitzWith_of_continuous_monoidHom`,
  `Papers.arxiv_2310_14733.exists_lipschitzWith_contRepresentation`,
  `Papers.arxiv_2310_14733.exists_lipschitzWith_of_mem_representativeSubmodule`: Lipschitz
  regularity of continuous finite-dimensional representations and the linear span of their
  coordinate elements (`TauCeti.representativeSubmodule`).

## Source correspondence

* Section 3, Definition 8 and topological group remark (`main.tex`, lines 183–192):
  `IsBiInvariantMetric`, `isBiInvariantMetric_iff_isIsometricSMul`,
  `isTopologicalGroup_of_isBiInvariantMetric`.
* Section 3, `L²(G)`, `U_g`, `V_g`, pointwise multiplication, and Equation `eq:G-action-A`
  (`main.tex`, lines 193–225): `L2Group`, `UnitaryDual`, `leftRegularOp`, `rightRegularOp`,
  `mulContinuousMap`, `nonneg_iff_re_inner_mulContinuousMap_nonneg`, `norm_mulContinuousMap`,
  `leftRegularOp_comp_mulContinuousMap_comp_adjoint`,
  `rightRegularOp_comp_mulContinuousMap_comp_adjoint`.
* Section 3.1, Peter–Weyl subspaces `H_Λ` and projections `P_Λ` (`main.tex`, lines 240–250):
  `peterWeylSubspace`, `finiteDimensional_peterWeylSubspace`, `peterWeylProj`,
  `leftRegularOp_comp_peterWeylProj`, `rightRegularOp_comp_peterWeylProj`.
* Section 3.1, Haar averaging in Proposition 9 (`lipnorm`, `main.tex`, lines 261–264), Remark 10
  (`rem:casimir`, `main.tex`, line 271), and Section 4, Rayleigh density identity in Proposition 15
  (`density`, `main.tex`, lines 340–341): `integral_comp_mulLeft_inv_eq_const`,
  `integral_re_inner_adjoint_leftRegularOp_mulContinuousMap`, `dense_peterWeylDenseSubspace`,
  `norm_eq_sSup_abs_re_inner_mulContinuousMap`, `exists_lipschitzWith_of_continuous_monoidHom`,
  `exists_lipschitzWith_contRepresentation`, `exists_lipschitzWith_of_mem_representativeSubmodule`.

## Formalization Notes

None.
-/

public section

open MeasureTheory Set Filter
open scoped InnerProductSpace NNReal Topology

namespace Papers.arxiv_2310_14733

/-! ### Bi-invariant metric groups -/

/-- A metric on a group `G` is bi-invariant if both left and right translations preserve distances
between all pairs of elements. -/
class IsBiInvariantMetric (G : Type*) [Group G] [MetricSpace G] : Prop where
  /-- Left multiplication by any group element preserves distances. -/
  dist_mul_left : ∀ g x y : G, dist (g * x) (g * y) = dist x y
  /-- Right multiplication by any group element preserves distances. -/
  dist_mul_right : ∀ g x y : G, dist (x * g) (y * g) = dist x y

section BiInvariantMetric

variable {G : Type*} [Group G] [MetricSpace G]

attribute [simp] IsBiInvariantMetric.dist_mul_left IsBiInvariantMetric.dist_mul_right

/-- Left multiplication on a bi-invariant metric group is an isometric group action. -/
theorem IsBiInvariantMetric.toIsIsometricSMulLeft [IsBiInvariantMetric G] :
    IsIsometricSMul G G :=
  ⟨fun g ↦ Isometry.of_dist_eq fun x y ↦ IsBiInvariantMetric.dist_mul_left g x y⟩

/-- Right multiplication on a bi-invariant metric group is an isometric action of `Gᵐᵒᵖ`. -/
theorem IsBiInvariantMetric.toIsIsometricSMulRight [IsBiInvariantMetric G] :
    IsIsometricSMul Gᵐᵒᵖ G :=
  ⟨fun g ↦ Isometry.of_dist_eq fun x y ↦ IsBiInvariantMetric.dist_mul_right g.unop x y⟩

/-- Bi-invariance of the metric on `G` is equivalent to isometric left and right translation
actions `IsIsometricSMul G G ∧ IsIsometricSMul Gᵐᵒᵖ G`. -/
theorem isBiInvariantMetric_iff_isIsometricSMul :
    IsBiInvariantMetric G ↔ IsIsometricSMul G G ∧ IsIsometricSMul Gᵐᵒᵖ G := by
  refine ⟨fun _ ↦ ⟨IsBiInvariantMetric.toIsIsometricSMulLeft,
    IsBiInvariantMetric.toIsIsometricSMulRight⟩, ?_⟩
  rintro ⟨hL, hR⟩
  exact ⟨fun g x y ↦ dist_mul_left g x y, fun g x y ↦ dist_mul_right x y g⟩

/-- Inversion is an isometry on any group equipped with a bi-invariant metric. -/
@[simp]
theorem dist_inv_inv [IsBiInvariantMetric G] (x y : G) : dist x⁻¹ y⁻¹ = dist x y := by
  calc
    dist x⁻¹ y⁻¹ = dist (x * x⁻¹) (x * y⁻¹) := (IsBiInvariantMetric.dist_mul_left x x⁻¹ y⁻¹).symm
    _ = dist 1 (x * y⁻¹) := by rw [mul_inv_cancel]
    _ = dist (1 * y) (x * y⁻¹ * y) := (IsBiInvariantMetric.dist_mul_right y 1 (x * y⁻¹)).symm
    _ = dist x y := by rw [one_mul, inv_mul_cancel_right, dist_comm]

/-- Distance from `x⁻¹` to `1` equals distance from `1` to `x`. -/
@[simp]
theorem dist_inv_one [IsBiInvariantMetric G] (x : G) : dist x⁻¹ 1 = dist 1 x := by
  simpa using (IsBiInvariantMetric.dist_mul_left x x⁻¹ 1).symm

/-- Distance from `1` to `x⁻¹` equals distance from `1` to `x`. -/
@[simp]
theorem dist_one_inv [IsBiInvariantMetric G] (x : G) : dist 1 x⁻¹ = dist 1 x := by
  rw [dist_comm, dist_inv_one]

variable (G) in
/-- Every group equipped with a bi-invariant metric is a topological group for its metric
topology. -/
theorem isTopologicalGroup_of_isBiInvariantMetric [IsBiInvariantMetric G] :
    IsTopologicalGroup G where
  continuous_mul := Metric.continuous_iff.2 fun p ε hε ↦
    ⟨ε / 2, half_pos hε, fun q hq ↦ by
      have hfst : dist q.1 p.1 ≤ dist q p := by rw [Prod.dist_eq]; exact le_max_left _ _
      have hsnd : dist q.2 p.2 ≤ dist q p := by rw [Prod.dist_eq]; exact le_max_right _ _
      calc
        dist (q.1 * q.2) (p.1 * p.2)
          ≤ dist (q.1 * q.2) (q.1 * p.2) + dist (q.1 * p.2) (p.1 * p.2) := dist_triangle _ _ _
        _ = dist q.2 p.2 + dist q.1 p.1 := by
              rw [IsBiInvariantMetric.dist_mul_left, IsBiInvariantMetric.dist_mul_right]
        _ ≤ dist q p + dist q p := add_le_add hsnd hfst
        _ < ε := by linarith [add_halves ε]⟩
  continuous_inv := (Isometry.of_dist_eq dist_inv_inv).continuous

/-- Low-priority instance equipping any bi-invariant metric group with its topological group
structure. -/
instance (priority := 100) IsBiInvariantMetric.instIsTopologicalGroup [IsBiInvariantMetric G] :
    IsTopologicalGroup G :=
  isTopologicalGroup_of_isBiInvariantMetric G

end BiInvariantMetric

/-! ### Concrete abelian and non-abelian compact metric group witnesses -/

/-- The multiplicative circle group `ℝ / Tℤ` of period `T`, carrying the quotient metric from
`AddCircle T`. When `[Fact (0 < T)]`, this is a compact abelian bi-invariant metric group. -/
abbrev CircleMetricGroup (T : ℝ) : Type := Multiplicative (AddCircle T)

/-- For every period `T : ℝ`, `Multiplicative (AddCircle T)` has a bi-invariant metric induced by
the translation-invariant norm on `AddCircle T`. -/
instance instIsBiInvariantMetricMultiplicativeAddCircle (T : ℝ) :
    IsBiInvariantMetric (Multiplicative (AddCircle T)) :=
  isBiInvariantMetric_iff_isIsometricSMul.mpr ⟨inferInstance, inferInstance⟩

/-- Standard two-dimensional complex Hilbert space `ℂ²` underlying the unitary group `U(2)`. -/
abbrev U2Space : Type := EuclideanSpace ℂ (Fin 2)

/-- The compact non-abelian unitary Lie group `U(2)`, realized as the unitary subgroup of bounded
linear operators on `EuclideanSpace ℂ (Fin 2)` with the operator-norm metric. -/
@[expose] def U2Group : Type := unitary (U2Space →L[ℂ] U2Space)

/-- Group structure on `U2Group` inherited from the unitary subgroup of `U2Space →L[ℂ] U2Space`. -/
noncomputable instance instGroupU2Group : Group U2Group :=
  inferInstanceAs (Group (unitary (U2Space →L[ℂ] U2Space)))

/-- Operator-norm metric space structure on `U2Group`. -/
noncomputable instance instMetricSpaceU2Group : MetricSpace U2Group :=
  inferInstanceAs (MetricSpace (unitary (U2Space →L[ℂ] U2Space)))

/-- Topological group structure on `U2Group` compatible with its operator-norm metric. -/
instance instIsTopologicalGroupU2Group : IsTopologicalGroup U2Group :=
  inferInstanceAs (IsTopologicalGroup (unitary (U2Space →L[ℂ] U2Space)))

/-- Compactness of `U2Group` as a closed, operator-norm bounded subset of the finite-dimensional
space `U2Space →L[ℂ] U2Space`. -/
instance instCompactSpaceU2Group : CompactSpace U2Group := by
  have hcomp : IsCompact (unitary (U2Space →L[ℂ] U2Space) : Set (U2Space →L[ℂ] U2Space)) := by
    refine IsCompact.of_isClosed_subset
      (isCompact_closedBall (0 : U2Space →L[ℂ] U2Space) 1) isClosed_unitary fun u hu ↦ ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    exact le_of_eq (CStarRing.norm_coe_unitary ⟨u, hu⟩)
  exact isCompact_iff_compactSpace.mp hcomp

/-- Borel measurable space on `U2Group` generated by its metric topology. -/
noncomputable instance instMeasurableSpaceU2Group : MeasurableSpace U2Group := borel U2Group

/-- Compatibility of the measurable space on `U2Group` with its Borel σ-algebra. -/
instance instBorelSpaceU2Group : BorelSpace U2Group := ⟨rfl⟩

/-- The operator-norm distance on `U2Group` is bi-invariant because left and right multiplication
by unitaries in a C*-algebra are norm-preserving. -/
instance instIsBiInvariantMetricU2Group : IsBiInvariantMetric U2Group := by
  have hdist (a b : U2Group) : dist a b = ‖a.1 - b.1‖ :=
    (Subtype.dist_eq (α := U2Space →L[ℂ] U2Space)
      (p := (· ∈ unitary (U2Space →L[ℂ] U2Space))) a b).trans (dist_eq_norm a.1 b.1)
  refine
    { dist_mul_left := fun g x y ↦ ?_
      dist_mul_right := fun g x y ↦ ?_ }
  · rw [hdist, hdist]
    change ‖g.1 * x.1 - g.1 * y.1‖ = ‖x.1 - y.1‖
    rw [← mul_sub]
    exact CStarRing.norm_coe_unitary_mul ⟨g.1, g.2⟩ (x.1 - y.1)
  · rw [hdist, hdist]
    change ‖x.1 * g.1 - y.1 * g.1‖ = ‖x.1 - y.1‖
    rw [← sub_mul]
    exact CStarRing.norm_mul_coe_unitary (x.1 - y.1) ⟨g.1, g.2⟩

/-- `U2Group` is non-abelian: coordinate permutation and relative phase reflection on `ℂ²` do not
commute. -/
theorem u2Group_noncomm : ∃ g h : U2Group, g * h ≠ h * g := by
  let swapLM : U2Space →ₗ[ℂ] U2Space :=
    { toFun v := WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then v 1 else v 0
      map_add' u v := by ext i; fin_cases i <;> simp
      map_smul' c v := by ext i; fin_cases i <;> simp }
  let signLM : U2Space →ₗ[ℂ] U2Space :=
    { toFun v := WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then v 0 else -v 1
      map_add' u v := by ext i; fin_cases i <;> simp [add_comm]
      map_smul' c v := by ext i; fin_cases i <;> simp }
  let swapCLM : U2Space →L[ℂ] U2Space := swapLM.toContinuousLinearMap
  let signCLM : U2Space →L[ℂ] U2Space := signLM.toContinuousLinearMap
  have hswap_sa : star swapCLM = swapCLM := by
    rw [ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.isSelfAdjoint_iff',
      ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro u v
    simp [swapCLM, PiLp.inner_apply, Fin.sum_univ_two, swapLM, add_comm]
  have hsign_sa : star signCLM = signCLM := by
    rw [ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.isSelfAdjoint_iff',
      ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro u v
    simp [signCLM, PiLp.inner_apply, Fin.sum_univ_two, signLM]
  have hswap_sq : swapCLM * swapCLM = 1 := by ext v i; fin_cases i <;> simp [swapCLM, swapLM]
  have hsign_sq : signCLM * signCLM = 1 := by ext v i; fin_cases i <;> simp [signCLM, signLM]
  let g : U2Group := ⟨swapCLM, Unitary.mem_iff.mpr ⟨by rw [hswap_sa, hswap_sq],
    by rw [hswap_sa, hswap_sq]⟩⟩
  let h : U2Group := ⟨signCLM, Unitary.mem_iff.mpr ⟨by rw [hsign_sa, hsign_sq],
    by rw [hsign_sa, hsign_sq]⟩⟩
  let e0 : U2Space := WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then 1 else 0
  refine ⟨g, h, fun hcomm ↦ ?_⟩
  have hval := congrArg (fun u : U2Group ↦ u.1 e0 1) hcomm
  have hL : (g * h).1 e0 1 = 1 := by change swapLM (signLM e0) 1 = 1; simp [swapLM, signLM, e0]
  have hR : (h * g).1 e0 1 = -1 := by change signLM (swapLM e0) 1 = -1; simp [swapLM, signLM, e0]
  rw [hL, hR] at hval
  norm_num at hval

/-- `U2Group` is infinite, containing the circle of scalar phase unitaries `e^{iθ} I`. -/
instance instInfiniteU2Group : Infinite U2Group := by
  let phase (t : ℝ) : ℂ := (Real.cos t : ℂ) + (Real.sin t : ℂ) * Complex.I
  have hphase_unit (t : ℝ) : star (phase t) * phase t = 1 := by
    have hconj : star (phase t) = (Real.cos t : ℂ) - (Real.sin t : ℂ) * Complex.I :=
      Complex.ext (by simp [phase]) (by simp [phase, sub_eq_add_neg])
    rw [hconj]
    calc
      ((Real.cos t : ℂ) - (Real.sin t : ℂ) * Complex.I) *
          ((Real.cos t : ℂ) + (Real.sin t : ℂ) * Complex.I)
        = (Real.cos t : ℂ) ^ 2 - (Real.sin t : ℂ) ^ 2 * Complex.I ^ 2 := by ring
      _ = ((Real.cos t ^ 2 + Real.sin t ^ 2 : ℝ) : ℂ) := by simp [Complex.I_sq, sub_neg_eq_add]
      _ = 1 := by rw [Real.cos_sq_add_sin_sq]; norm_cast
  let seq (n : ℕ) : U2Group :=
    ⟨phase (1 / ((n : ℝ) + 2)) • (1 : U2Space →L[ℂ] U2Space), Unitary.mem_iff.mpr
      ⟨by rw [star_smul, star_one, smul_mul_smul_comm, one_mul, hphase_unit, one_smul],
       by rw [star_smul, star_one, smul_mul_smul_comm, one_mul, mul_comm, hphase_unit, one_smul]⟩⟩
  let e0 : U2Space := WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then 1 else 0
  refine Infinite.of_injective seq fun m n hmn ↦ ?_
  have heval : phase (1 / ((m : ℝ) + 2)) = phase (1 / ((n : ℝ) + 2)) := by
    simpa [seq, e0, smul_apply, one_apply_eq_self] using
      congrArg (fun u : U2Group ↦ u.1 e0 0) hmn
  have hcos : Real.cos (1 / ((m : ℝ) + 2)) = Real.cos (1 / ((n : ℝ) + 2)) := by
    simpa only [phase, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero] using congrArg Complex.re heval
  have hmem (k : ℕ) : 1 / ((k : ℝ) + 2) ∈ Set.Icc (0 : ℝ) Real.pi := by
    refine ⟨by positivity, ?_⟩
    have hk1 : (1 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    exact (div_le_one (by positivity)).2 hk1 |>.trans (by linarith [Real.two_le_pi])
  have hinj := Real.strictAntiOn_cos.injOn (hmem m) (hmem n) hcos
  have hpos_m : ((m : ℝ) + 2) ≠ 0 := by positivity
  have hpos_n : ((n : ℝ) + 2) ≠ 0 := by positivity
  have hcast : (m : ℝ) + 2 = (n : ℝ) + 2 := by rwa [one_div, one_div, inv_inj] at hinj
  exact Nat.cast_injective (add_right_cancel hcast)

/-! ### `L²(G)`, regular unitary representations, and pointwise multiplication operators -/

/-- The unitary dual `Ĝ` of a topological group `G`: equivalence classes of finite-dimensional
irreducible continuous unitary complex representations of `G`. -/
abbrev UnitaryDual (G : Type*) [Group G] [TopologicalSpace G] : Type _ :=
  TauCeti.IrrepClass ℂ G

section RegularAndMultiplication

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

variable (G) in
/-- The complex Hilbert space `L²(G)` with respect to normalized Haar probability measure. -/
abbrev L2Group : Type _ := MeasureTheory.Lp ℂ 2 (TauCeti.haarProb G)

variable (G) in
/-- Left regular unitary operator `U_g : L²(G) →L[ℂ] L²(G)` sending `ψ` to `x ↦ ψ (g⁻¹ * x)`. -/
noncomputable def leftRegularOp (g : G) : L2Group G →L[ℂ] L2Group G :=
  TauCeti.leftRegularLp ℂ G g

variable (G) in
/-- Right regular unitary operator `V_g : L²(G) →L[ℂ] L²(G)` sending `ψ` to `x ↦ ψ (x * g)`. -/
noncomputable def rightRegularOp (g : G) : L2Group G →L[ℂ] L2Group G :=
  TauCeti.rightRegularLp ℂ G g

/-- Unfolding identity for `leftRegularOp`. -/
theorem leftRegularOp_def (g : G) : leftRegularOp G g = TauCeti.leftRegularLp ℂ G g := (rfl)

/-- Unfolding identity for `rightRegularOp`. -/
theorem rightRegularOp_def (g : G) : rightRegularOp G g = TauCeti.rightRegularLp ℂ G g := (rfl)

@[simp]
theorem leftRegularOp_one : leftRegularOp G (1 : G) = ContinuousLinearMap.id ℂ (L2Group G) :=
  map_one (TauCeti.leftRegularLp ℂ G)

/-- Multiplicativity `U_{gh} = U_g ∘ U_h` of the left regular operators. -/
theorem leftRegularOp_mul (g h : G) :
    leftRegularOp G (g * h) = leftRegularOp G g ∘L leftRegularOp G h :=
  map_mul (TauCeti.leftRegularLp ℂ G) g h

@[simp]
theorem rightRegularOp_one : rightRegularOp G (1 : G) = ContinuousLinearMap.id ℂ (L2Group G) :=
  map_one (TauCeti.rightRegularLp ℂ G)

/-- Multiplicativity `V_{gh} = V_g ∘ V_h` of the right regular operators. -/
theorem rightRegularOp_mul (g h : G) :
    rightRegularOp G (g * h) = rightRegularOp G g ∘L rightRegularOp G h :=
  map_mul (TauCeti.rightRegularLp ℂ G) g h

/-- Almost-everywhere pointwise formula `(U_g ψ)(x) = ψ(g⁻¹ * x)`. -/
theorem coeFn_leftRegularOp (g : G) (ψ : L2Group G) :
    leftRegularOp G g ψ =ᵐ[TauCeti.haarProb G] fun x ↦ ψ (g⁻¹ * x) :=
  TauCeti.coeFn_leftRegularLp g ψ

/-- Almost-everywhere pointwise formula `(V_g ψ)(x) = ψ(x * g)`. -/
theorem coeFn_rightRegularOp (g : G) (ψ : L2Group G) :
    rightRegularOp G g ψ =ᵐ[TauCeti.haarProb G] fun x ↦ ψ (x * g) :=
  TauCeti.coeFn_rightRegularLp g ψ

/-- The Hilbert-space adjoint of `U_g` is `U_{g⁻¹}`. -/
@[simp]
theorem adjoint_leftRegularOp (g : G) :
    ContinuousLinearMap.adjoint (leftRegularOp G g) = leftRegularOp G g⁻¹ :=
  (TauCeti.isUnitary_leftRegularLp ℂ G).adjoint_eq_inv g

/-- The Hilbert-space adjoint of `V_g` is `V_{g⁻¹}`. -/
@[simp]
theorem adjoint_rightRegularOp (g : G) :
    ContinuousLinearMap.adjoint (rightRegularOp G g) = rightRegularOp G g⁻¹ :=
  (TauCeti.isUnitary_rightRegularLp ℂ G).adjoint_eq_inv g

/-- `U_g U_g^* = id` on `L²(G)`. -/
theorem leftRegularOp_comp_adjoint (g : G) :
    leftRegularOp G g ∘L ContinuousLinearMap.adjoint (leftRegularOp G g) =
      ContinuousLinearMap.id ℂ (L2Group G) :=
  (TauCeti.isUnitary_leftRegularLp ℂ G).self_comp_adjoint g

/-- `U_g^* U_g = id` on `L²(G)`. -/
theorem adjoint_comp_leftRegularOp (g : G) :
    ContinuousLinearMap.adjoint (leftRegularOp G g) ∘L leftRegularOp G g =
      ContinuousLinearMap.id ℂ (L2Group G) :=
  (TauCeti.isUnitary_leftRegularLp ℂ G).adjoint_comp_self g

/-- `V_g V_g^* = id` on `L²(G)`. -/
theorem rightRegularOp_comp_adjoint (g : G) :
    rightRegularOp G g ∘L ContinuousLinearMap.adjoint (rightRegularOp G g) =
      ContinuousLinearMap.id ℂ (L2Group G) :=
  (TauCeti.isUnitary_rightRegularLp ℂ G).self_comp_adjoint g

/-- `V_g^* V_g = id` on `L²(G)`. -/
theorem adjoint_comp_rightRegularOp (g : G) :
    ContinuousLinearMap.adjoint (rightRegularOp G g) ∘L rightRegularOp G g =
      ContinuousLinearMap.id ℂ (L2Group G) :=
  (TauCeti.isUnitary_rightRegularLp ℂ G).adjoint_comp_self g

private theorem memLp_mulContinuousMap (f : C(G, ℝ)) (ψ : L2Group G) :
    MemLp (fun x : G ↦ (f x : ℂ) * ψ x) 2 (TauCeti.haarProb G) :=
  MemLp.of_le_mul (Lp.memLp ψ)
    ((Complex.continuous_ofReal.comp f.continuous).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable ψ))
    (Eventually.of_forall fun x ↦ by
      rw [norm_mul, Complex.norm_real]
      exact mul_le_mul_of_nonneg_right (f.norm_coe_le_norm x) (norm_nonneg (ψ x)))

private noncomputable def mulContinuousMapFun (f : C(G, ℝ)) (ψ : L2Group G) : L2Group G :=
  (memLp_mulContinuousMap f ψ).toLp (fun x ↦ (f x : ℂ) * ψ x)

/-- Bounded linear operator on `L²(G)` acting by pointwise multiplication by a real-valued
continuous function `f : C(G, ℝ)`. -/
noncomputable def mulContinuousMap (f : C(G, ℝ)) : L2Group G →L[ℂ] L2Group G :=
  LinearMap.mkContinuous
    { toFun := mulContinuousMapFun f
      map_add' φ ψ := by
        dsimp only [mulContinuousMapFun]
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [Lp.coeFn_add φ ψ] with x hx
        change (f x : ℂ) * (φ + ψ) x = (f x : ℂ) * φ x + (f x : ℂ) * ψ x
        rw [hx, Pi.add_apply, mul_add]
      map_smul' c ψ := by
        dsimp only [mulContinuousMapFun]
        simp only [RingHom.id_apply, ← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [Lp.coeFn_smul c ψ] with x hx
        change (f x : ℂ) * (c • ψ) x = c • ((f x : ℂ) * ψ x)
        rw [hx, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_left_comm] }
    ‖f‖
    (fun ψ ↦ Lp.norm_le_mul_norm_of_ae_le_mul <| by
      filter_upwards [(memLp_mulContinuousMap f ψ).coeFn_toLp] with x hx
      change ‖mulContinuousMapFun f ψ x‖ ≤ ‖f‖ * ‖ψ x‖
      rw [mulContinuousMapFun, hx, norm_mul, Complex.norm_real]
      exact mul_le_mul_of_nonneg_right (f.norm_coe_le_norm x) (norm_nonneg (ψ x)))

/-- Almost-everywhere representative of `mulContinuousMap f ψ`. -/
theorem coeFn_mulContinuousMap (f : C(G, ℝ)) (ψ : L2Group G) :
    mulContinuousMap f ψ =ᵐ[TauCeti.haarProb G] fun x ↦ (f x : ℂ) * ψ x :=
  (memLp_mulContinuousMap f ψ).coeFn_toLp

/-- On the `L²(G)` class of a continuous complex function `F`, `mulContinuousMap f` multiplies `F`
pointwise by `x ↦ (f x : ℂ)`. -/
@[simp]
theorem mulContinuousMap_toLp (f : C(G, ℝ)) (F : C(G, ℂ)) :
    mulContinuousMap f (ContinuousMap.toLp 2 (TauCeti.haarProb G) ℂ F) =
      ContinuousMap.toLp 2 (TauCeti.haarProb G) ℂ
        (⟨fun x ↦ (f x : ℂ), Complex.continuous_ofReal.comp f.continuous⟩ * F) := by
  refine Lp.ext <| (coeFn_mulContinuousMap f _).trans ?_
  let fc : C(G, ℂ) := ⟨fun x ↦ (f x : ℂ), Complex.continuous_ofReal.comp f.continuous⟩
  filter_upwards [F.coeFn_toLp (p := 2) (𝕜 := ℂ) (TauCeti.haarProb G),
    (fc * F).coeFn_toLp (p := 2) (𝕜 := ℂ) (TauCeti.haarProb G)] with x hF hprod
  rw [hF, hprod]; rfl

/-- Real-linear embedding of `C(G, ℝ)` into bounded complex-linear operators on `L²(G)` via
pointwise multiplication. -/
noncomputable def mulContinuousMapLinear : C(G, ℝ) →ₗ[ℝ] (L2Group G →L[ℂ] L2Group G) where
  toFun := mulContinuousMap
  map_add' f g := ContinuousLinearMap.ext fun ψ ↦ by
    rw [add_apply]
    refine Lp.ext (E := ℂ) ?_
    filter_upwards [coeFn_mulContinuousMap (f + g) ψ, Lp.coeFn_add (mulContinuousMap f ψ)
      (mulContinuousMap g ψ), coeFn_mulContinuousMap f ψ, coeFn_mulContinuousMap g ψ]
      with x hfg hadd hf hg
    rw [hfg, hadd, Pi.add_apply, hf, hg, ContinuousMap.add_apply, Complex.ofReal_add, add_mul]
  map_smul' r f := ContinuousLinearMap.ext fun ψ ↦ by
    rw [RingHom.id_apply, smul_apply]
    refine Lp.ext (E := ℂ) ?_
    filter_upwards [coeFn_mulContinuousMap (r • f) ψ,
      Lp.coeFn_smul (r : ℂ) (mulContinuousMap f ψ), coeFn_mulContinuousMap f ψ]
      with x hrf hsmul hf
    change mulContinuousMap (r • f) ψ x = ((r : ℂ) • mulContinuousMap f ψ) x
    rw [hrf, hsmul, Pi.smul_apply, hf, ContinuousMap.smul_apply, smul_eq_mul,
      Complex.ofReal_mul, smul_eq_mul, mul_assoc]

@[simp]
theorem mulContinuousMapLinear_apply (f : C(G, ℝ)) :
    mulContinuousMapLinear (G := G) f = mulContinuousMap f := (rfl)

@[simp]
theorem mulContinuousMap_zero : mulContinuousMap (0 : C(G, ℝ)) = 0 :=
  map_zero (mulContinuousMapLinear (G := G))

/-- Additivity `M_{f + g} = M_f + M_g` of pointwise multiplication operators. -/
theorem mulContinuousMap_add (f g : C(G, ℝ)) :
    mulContinuousMap (f + g) = mulContinuousMap f + mulContinuousMap g :=
  map_add (mulContinuousMapLinear (G := G)) f g

/-- Subtraction law `M_{f - g} = M_f - M_g` for pointwise multiplication operators. -/
theorem mulContinuousMap_sub (f g : C(G, ℝ)) :
    mulContinuousMap (f - g) = mulContinuousMap f - mulContinuousMap g :=
  map_sub (mulContinuousMapLinear (G := G)) f g

/-- Negation law `M_{-f} = -M_f` for pointwise multiplication operators. -/
theorem mulContinuousMap_neg (f : C(G, ℝ)) :
    mulContinuousMap (-f) = -mulContinuousMap f :=
  map_neg (mulContinuousMapLinear (G := G)) f

/-- Real scalar homogeneity `M_{r • f} = r • M_f` for pointwise multiplication operators. -/
theorem mulContinuousMap_smul (r : ℝ) (f : C(G, ℝ)) :
    mulContinuousMap (r • f) = r • mulContinuousMap f :=
  map_smul (mulContinuousMapLinear (G := G)) r f

/-- Pointwise multiplication by `1 : C(G, ℝ)` is the identity operator on `L²(G)`. -/
@[simp]
theorem mulContinuousMap_one :
    mulContinuousMap (1 : C(G, ℝ)) = ContinuousLinearMap.id ℂ (L2Group G) :=
  ContinuousLinearMap.ext fun ψ ↦ Lp.ext <|
    (coeFn_mulContinuousMap (1 : C(G, ℝ)) ψ).trans (Eventually.of_forall fun _ ↦ by simp)

/-- Pointwise multiplication by a constant real function `r` scales `L²(G)` by `r`. -/
theorem mulContinuousMap_const (r : ℝ) :
    mulContinuousMap (ContinuousMap.const G r) = r • ContinuousLinearMap.id ℂ (L2Group G) := by
  have hr : (ContinuousMap.const G r : C(G, ℝ)) = r • (1 : C(G, ℝ)) := by ext x; simp
  rw [hr, mulContinuousMap_smul, mulContinuousMap_one]

/-- Integral formula for the `L²(G)` inner product `⟪φ, mulContinuousMap f ψ⟫_ℂ`. -/
theorem inner_mulContinuousMap (f : C(G, ℝ)) (φ ψ : L2Group G) :
    ⟪φ, mulContinuousMap f ψ⟫_ℂ =
      ∫ x : G, starRingEnd ℂ (φ x) * ((f x : ℂ) * ψ x) ∂TauCeti.haarProb G := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_mulContinuousMap f ψ] with x hx
  rw [hx, RCLike.inner_apply, mul_comm]

private theorem integrable_norm_sq (ψ : L2Group G) :
    Integrable (fun x : G ↦ ‖ψ x‖ ^ 2) (TauCeti.haarProb G) :=
  (Complex.reCLM.integrable_comp (L2.integrable_inner ψ ψ)).congr
    (Eventually.of_forall fun x ↦ inner_self_eq_norm_sq (𝕜 := ℂ) (ψ x))

private theorem integral_norm_sq (ψ : L2Group G) :
    ∫ x : G, ‖ψ x‖ ^ 2 ∂TauCeti.haarProb G = ‖ψ‖ ^ 2 := by
  have hpoint : ∫ x : G, ‖ψ x‖ ^ 2 ∂TauCeti.haarProb G =
      ∫ x : G, Complex.reCLM ⟪ψ x, ψ x⟫_ℂ ∂TauCeti.haarProb G :=
    integral_congr_ae (Eventually.of_forall fun x ↦ (inner_self_eq_norm_sq (𝕜 := ℂ) (ψ x)).symm)
  rw [hpoint, Complex.reCLM.integral_comp_comm (L2.integrable_inner ψ ψ), ← L2.inner_def]
  exact inner_self_eq_norm_sq (𝕜 := ℂ) ψ

/-- The quadratic form `⟪ψ, mulContinuousMap f ψ⟫_ℂ` is real-valued and equals `∫ f x * ‖ψ x‖²`. -/
theorem inner_mulContinuousMap_self (f : C(G, ℝ)) (ψ : L2Group G) :
    ⟪ψ, mulContinuousMap f ψ⟫_ℂ =
      ((∫ x : G, f x * ‖ψ x‖ ^ 2 ∂TauCeti.haarProb G : ℝ) : ℂ) := by
  rw [inner_mulContinuousMap, ← integral_complex_ofReal]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  calc
    starRingEnd ℂ (ψ x) * ((f x : ℂ) * ψ x)
      = (f x : ℂ) * (starRingEnd ℂ (ψ x) * ψ x) := by ring
    _ = (f x : ℂ) * ((‖ψ x‖ ^ 2 : ℝ) : ℂ) := by
          rw [mul_comm (starRingEnd ℂ (ψ x)), Complex.mul_conj, Complex.normSq_eq_norm_sq]
    _ = ((f x * ‖ψ x‖ ^ 2 : ℝ) : ℂ) := by push_cast; rfl

/-- Real part of the expectation value `⟪ψ, mulContinuousMap f ψ⟫_ℂ`. -/
theorem re_inner_mulContinuousMap_self (f : C(G, ℝ)) (ψ : L2Group G) :
    (⟪ψ, mulContinuousMap f ψ⟫_ℂ).re = ∫ x : G, f x * ‖ψ x‖ ^ 2 ∂TauCeti.haarProb G := by
  rw [inner_mulContinuousMap_self, Complex.ofReal_re]

/-- Pointwise multiplication by `f : C(G, ℝ)` is self-adjoint on `L²(G)`. -/
theorem isSelfAdjoint_mulContinuousMap (f : C(G, ℝ)) :
    IsSelfAdjoint (mulContinuousMap f) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro φ ψ
  simp only [ContinuousLinearMap.coe_coe]
  rw [L2.inner_def, inner_mulContinuousMap]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_mulContinuousMap f φ] with x hx
  rw [hx, RCLike.inner_apply, map_mul, Complex.conj_ofReal]; ring

@[simp]
theorem adjoint_mulContinuousMap (f : C(G, ℝ)) :
    ContinuousLinearMap.adjoint (mulContinuousMap f) = mulContinuousMap f := by
  rw [← ContinuousLinearMap.star_eq_adjoint]; exact isSelfAdjoint_mulContinuousMap f

/-- Pointwise order on `C(G, ℝ)` agrees with operator positivity of `mulContinuousMap f` on
`L²(G)`. -/
theorem nonneg_iff_re_inner_mulContinuousMap_nonneg (f : C(G, ℝ)) :
    0 ≤ f ↔ ∀ ψ : L2Group G, 0 ≤ (⟪ψ, mulContinuousMap f ψ⟫_ℂ).re := by
  refine ⟨fun hf ψ ↦ ?_, fun hpos x₀ ↦ ?_⟩
  · rw [re_inner_mulContinuousMap_self]
    exact integral_nonneg fun x ↦ mul_nonneg (hf x) (sq_nonneg ‖ψ x‖)
  · by_contra hx₀
    push Not at hx₀
    have hx₀' : f x₀ < 0 := by simpa using hx₀
    set c : ℝ := f x₀ / 2
    have hc : c < 0 := div_neg_of_neg_of_pos hx₀' zero_lt_two
    let U : Set G := {x : G | f x < c}
    have hU_open : IsOpen U := isOpen_lt f.continuous continuous_const
    have hx₀U : x₀ ∈ U := by change f x₀ < f x₀ / 2; linarith
    have hμU_ne_top : (TauCeti.haarProb G) U ≠ ⊤ := measure_ne_top _ _
    have hμU_pos : 0 < (TauCeti.haarProb G).real U :=
      ENNReal.toReal_pos (hU_open.measure_ne_zero (TauCeti.haarProb G) ⟨x₀, hx₀U⟩) hμU_ne_top
    let ψ : L2Group G := indicatorConstLp 2 hU_open.measurableSet hμU_ne_top (1 : ℂ)
    have hψ_ae : ψ =ᵐ[TauCeti.haarProb G] U.indicator fun _ ↦ (1 : ℂ) :=
      indicatorConstLp_coeFn (p := 2) (s := U) (hs := hU_open.measurableSet)
        (hμs := hμU_ne_top) (c := (1 : ℂ))
    have hle_ae : (fun x : G ↦ f x * ‖ψ x‖ ^ 2) ≤ᵐ[TauCeti.haarProb G]
        fun x : G ↦ U.indicator (fun _ ↦ c) x := by
      filter_upwards [hψ_ae] with x hx
      rw [hx]
      by_cases hxU : x ∈ U
      · simp only [hxU, indicator_of_mem, norm_one, one_pow, mul_one]; exact le_of_lt hxU
      · simp [hxU]
    have hint_lhs : Integrable (fun x : G ↦ f x * ‖ψ x‖ ^ 2) (TauCeti.haarProb G) :=
      (integrable_norm_sq ψ).bdd_mul f.continuous.aestronglyMeasurable
        (Eventually.of_forall fun x ↦ f.norm_coe_le_norm x)
    have hint_rhs : Integrable (fun x : G ↦ U.indicator (fun _ ↦ c) x) (TauCeti.haarProb G) :=
      (integrable_const c).indicator hU_open.measurableSet
    have hint_le : (⟪ψ, mulContinuousMap f ψ⟫_ℂ).re ≤ c * (TauCeti.haarProb G).real U := by
      rw [re_inner_mulContinuousMap_self]
      refine (integral_mono_ae hint_lhs hint_rhs hle_ae).trans_eq ?_
      rw [integral_indicator_const c hU_open.measurableSet, smul_eq_mul, mul_comm]
    linarith [hpos ψ, mul_neg_of_neg_of_pos hc hμU_pos]

private theorem exists_unit_norm_sub_le_abs_re_inner_mulContinuousMap (f : C(G, ℝ)) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ ψ : L2Group G, ‖ψ‖ = 1 ∧ ‖f‖ - ε ≤ |(⟪ψ, mulContinuousMap f ψ⟫_ℂ).re| := by
  obtain ⟨x₀, -, hx₀_max⟩ :=
    isCompact_univ.exists_isMaxOn univ_nonempty f.continuous.norm.continuousOn
  have hx₀_norm : ‖f x₀‖ = ‖f‖ :=
    le_antisymm (f.norm_coe_le_norm x₀)
      ((ContinuousMap.norm_le _ (norm_nonneg (f x₀))).2 fun x ↦ hx₀_max (mem_univ x))
  obtain ⟨g, hg_at, hg_abs⟩ :
      ∃ g : C(G, ℝ), g x₀ = ‖f‖ ∧
        ∀ ψ : L2Group G, |(⟪ψ, mulContinuousMap g ψ⟫_ℂ).re| =
          |(⟪ψ, mulContinuousMap f ψ⟫_ℂ).re| := by
    rcases le_or_gt 0 (f x₀) with hsign | hsign
    · exact ⟨f, by rwa [Real.norm_eq_abs, abs_of_nonneg hsign] at hx₀_norm, fun _ ↦ rfl⟩
    · refine ⟨-f, ?_, fun ψ ↦ ?_⟩
      · rw [ContinuousMap.neg_apply, ← hx₀_norm, Real.norm_eq_abs, abs_of_neg hsign]
      · rw [mulContinuousMap_neg, neg_apply, inner_neg_right, Complex.neg_re, abs_neg]
  let U : Set G := {x : G | ‖f‖ - ε < g x}
  have hU_open : IsOpen U := isOpen_lt continuous_const g.continuous
  have hx₀U : x₀ ∈ U := by change ‖f‖ - ε < g x₀; linarith [hg_at]
  have hμU_ne_top : (TauCeti.haarProb G) U ≠ ⊤ := measure_ne_top _ _
  have hμU_pos : 0 < (TauCeti.haarProb G).real U :=
    ENNReal.toReal_pos (hU_open.measure_ne_zero (TauCeti.haarProb G) ⟨x₀, hx₀U⟩) hμU_ne_top
  let φ : L2Group G := indicatorConstLp 2 hU_open.measurableSet hμU_ne_top (1 : ℂ)
  have hφ_ae : φ =ᵐ[TauCeti.haarProb G] U.indicator fun _ ↦ (1 : ℂ) :=
    indicatorConstLp_coeFn (p := 2) (s := U) (hs := hU_open.measurableSet)
      (hμs := hμU_ne_top) (c := (1 : ℂ))
  have hφ_sq : ‖φ‖ ^ 2 = (TauCeti.haarProb G).real U := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ) φ,
      L2.inner_indicatorConstLp_one_indicatorConstLp_one hU_open.measurableSet
        hU_open.measurableSet hμU_ne_top hμU_ne_top,
      inter_self, RCLike.ofReal_re]
  have hφ_norm_pos : 0 < ‖φ‖ := norm_pos_iff.mpr fun h0 ↦ by
    rw [h0, norm_zero, sq, mul_zero] at hφ_sq; linarith
  let ψ : L2Group G := ((‖φ‖⁻¹ : ℝ) : ℂ) • φ
  have hψ_norm : ‖ψ‖ = 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hφ_norm_pos.le),
      inv_mul_cancel₀ hφ_norm_pos.ne']
  refine ⟨ψ, hψ_norm, ?_⟩
  rcases le_or_gt (‖f‖ - ε) 0 with htriv | _
  · exact htriv.trans (abs_nonneg _)
  · rw [← hg_abs ψ]
    have hge_ae : (fun x : G ↦ (‖f‖ - ε) * ‖ψ x‖ ^ 2) ≤ᵐ[TauCeti.haarProb G]
        fun x : G ↦ g x * ‖ψ x‖ ^ 2 := by
      filter_upwards [Lp.coeFn_smul ((‖φ‖⁻¹ : ℝ) : ℂ) φ, hφ_ae] with x hsmul hφx
      by_cases hxU : x ∈ U
      · exact mul_le_mul_of_nonneg_right (le_of_lt hxU) (sq_nonneg _)
      · have hzero : ψ x = 0 := by
          rw [hsmul, Pi.smul_apply, hφx, indicator_of_notMem hxU, smul_zero]
        rw [hzero, norm_zero, zero_pow two_ne_zero, mul_zero, mul_zero]
    have hint_lhs : Integrable (fun x : G ↦ (‖f‖ - ε) * ‖ψ x‖ ^ 2) (TauCeti.haarProb G) :=
      (integrable_norm_sq ψ).const_mul (‖f‖ - ε)
    have hint_rhs : Integrable (fun x : G ↦ g x * ‖ψ x‖ ^ 2) (TauCeti.haarProb G) :=
      (integrable_norm_sq ψ).bdd_mul g.continuous.aestronglyMeasurable
        (Eventually.of_forall fun x ↦ g.norm_coe_le_norm x)
    have hre_ge : ‖f‖ - ε ≤ (⟪ψ, mulContinuousMap g ψ⟫_ℂ).re := by
      rw [re_inner_mulContinuousMap_self]
      have hconst : ∫ x : G, (‖f‖ - ε) * ‖ψ x‖ ^ 2 ∂TauCeti.haarProb G = ‖f‖ - ε := by
        rw [integral_const_mul, integral_norm_sq ψ, hψ_norm, one_pow, mul_one]
      exact hconst ▸ integral_mono_ae hint_lhs hint_rhs hge_ae
    exact hre_ge.trans (le_abs_self _)

/-- The operator norm of `mulContinuousMap f` on `L²(G)` equals `‖f‖` on `C(G, ℝ)`. -/
@[simp]
theorem norm_mulContinuousMap (f : C(G, ℝ)) : ‖mulContinuousMap (G := G) f‖ = ‖f‖ := by
  refine le_antisymm (LinearMap.mkContinuous_norm_le _ (norm_nonneg f) _) ?_
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨ψ, hψ_norm, hψ_ge⟩ := exists_unit_norm_sub_le_abs_re_inner_mulContinuousMap f hε
  have hub : |(⟪ψ, mulContinuousMap f ψ⟫_ℂ).re| ≤ ‖mulContinuousMap f‖ :=
    (Complex.abs_re_le_norm _).trans <| (norm_inner_le_norm _ _).trans <|
      (mul_le_mul_of_nonneg_left ((mulContinuousMap f).le_opNorm ψ) (norm_nonneg ψ)).trans_eq
        (by rw [hψ_norm, one_mul, mul_one])
  linarith

/-- Left-regular conjugation `U_g M_f U_g^*` implements left translation `x ↦ f(g⁻¹ * x)`. -/
theorem leftRegularOp_comp_mulContinuousMap_comp_adjoint (g : G) (f : C(G, ℝ)) :
    leftRegularOp G g ∘L mulContinuousMap f ∘L ContinuousLinearMap.adjoint (leftRegularOp G g) =
      mulContinuousMap (f.comp (ContinuousMap.mulLeft g⁻¹)) := by
  have hdense : DenseRange (ContinuousMap.toLp 2 (TauCeti.haarProb G) ℂ :
      C(G, ℂ) →L[ℂ] L2Group G) :=
    ContinuousMap.toLp_denseRange (E := ℂ) (p := 2) (TauCeti.haarProb G) ℂ (by simp)
  have heq := hdense.equalizer
    (leftRegularOp G g ∘L mulContinuousMap f ∘L
      ContinuousLinearMap.adjoint (leftRegularOp G g)).continuous
    (mulContinuousMap (f.comp (ContinuousMap.mulLeft g⁻¹))).continuous ?_
  · exact ContinuousLinearMap.ext fun ψ ↦ congr_fun heq ψ
  · funext F
    change leftRegularOp G g (mulContinuousMap f
        ((ContinuousLinearMap.adjoint (leftRegularOp G g))
          (ContinuousMap.toLp 2 (TauCeti.haarProb G) ℂ F))) =
      mulContinuousMap (f.comp (ContinuousMap.mulLeft g⁻¹))
        (ContinuousMap.toLp 2 (TauCeti.haarProb G) ℂ F)
    rw [adjoint_leftRegularOp, leftRegularOp_def g⁻¹, TauCeti.leftRegularLp_toLp, inv_inv,
      mulContinuousMap_toLp, leftRegularOp_def g, TauCeti.leftRegularLp_toLp,
      mulContinuousMap_toLp]
    refine congrArg (ContinuousMap.toLp 2 (TauCeti.haarProb G) ℂ) ?_
    ext x; simp [ContinuousMap.mul_apply]

/-- Right-regular conjugation `V_g M_f V_g^*` implements right translation `x ↦ f(x * g)`. -/
theorem rightRegularOp_comp_mulContinuousMap_comp_adjoint (g : G) (f : C(G, ℝ)) :
    rightRegularOp G g ∘L mulContinuousMap f ∘L ContinuousLinearMap.adjoint (rightRegularOp G g) =
      mulContinuousMap (f.comp (ContinuousMap.mulRight g)) := by
  have hdense : DenseRange (ContinuousMap.toLp 2 (TauCeti.haarProb G) ℂ :
      C(G, ℂ) →L[ℂ] L2Group G) :=
    ContinuousMap.toLp_denseRange (E := ℂ) (p := 2) (TauCeti.haarProb G) ℂ (by simp)
  have heq := hdense.equalizer
    (rightRegularOp G g ∘L mulContinuousMap f ∘L
      ContinuousLinearMap.adjoint (rightRegularOp G g)).continuous
    (mulContinuousMap (f.comp (ContinuousMap.mulRight g))).continuous ?_
  · exact ContinuousLinearMap.ext fun ψ ↦ congr_fun heq ψ
  · funext F
    change rightRegularOp G g (mulContinuousMap f
        ((ContinuousLinearMap.adjoint (rightRegularOp G g))
          (ContinuousMap.toLp 2 (TauCeti.haarProb G) ℂ F))) =
      mulContinuousMap (f.comp (ContinuousMap.mulRight g))
        (ContinuousMap.toLp 2 (TauCeti.haarProb G) ℂ F)
    rw [adjoint_rightRegularOp, rightRegularOp_def g⁻¹, TauCeti.rightRegularLp_toLp,
      mulContinuousMap_toLp, rightRegularOp_def g, TauCeti.rightRegularLp_toLp,
      mulContinuousMap_toLp]
    refine congrArg (ContinuousMap.toLp 2 (TauCeti.haarProb G) ℂ) ?_
    ext x; simp [ContinuousMap.mul_apply, mul_assoc]

/-- Averaging left translates `x ↦ f.comp (ContinuousMap.mulLeft x⁻¹)` in `C(G, ℝ)` against
normalized Haar measure produces the constant function equal to `∫ f dμ`. -/
theorem integral_comp_mulLeft_inv_eq_const (f : C(G, ℝ)) :
    ∫ x : G, f.comp (ContinuousMap.mulLeft x⁻¹) ∂TauCeti.haarProb G =
      ContinuousMap.const G (∫ z : G, f z ∂TauCeti.haarProb G) := by
  let L : C(G, C(G, ℝ)) :=
    ContinuousMap.curry ⟨fun p : G × G ↦ f (p.1⁻¹ * p.2),
      f.continuous.comp (continuous_fst.inv.mul continuous_snd)⟩
  have hL_eq : (fun x : G ↦ f.comp (ContinuousMap.mulLeft x⁻¹)) = L := by ext x y; rfl
  rw [hL_eq]; ext y
  have heval :=
    (ContinuousMap.evalCLM ℝ y).integral_comp_comm (TauCeti.integrable_continuousMap G L)
  change (ContinuousMap.evalCLM ℝ y) (∫ x : G, L x ∂TauCeti.haarProb G) =
    ∫ z : G, f z ∂TauCeti.haarProb G
  rw [← heval]
  change ∫ x : G, f (x⁻¹ * y) ∂TauCeti.haarProb G = ∫ z : G, f z ∂TauCeti.haarProb G
  rw [integral_inv_eq_self (fun x : G ↦ f (x * y)) (TauCeti.haarProb G),
    integral_mul_right_eq_self f y]

/-- Haar averaging identity: averaging `(⟪U_x^* ψ, M_f U_x^* ψ⟫_ℂ).re` over `x ∈ G` against
normalized Haar measure produces `(∫ f dμ) * ‖ψ‖ ^ 2`. -/
theorem integral_re_inner_adjoint_leftRegularOp_mulContinuousMap (f : C(G, ℝ)) (ψ : L2Group G) :
    ∫ x : G, (⟪ContinuousLinearMap.adjoint (leftRegularOp G x) ψ,
        mulContinuousMap f (ContinuousLinearMap.adjoint (leftRegularOp G x) ψ)⟫_ℂ).re
        ∂TauCeti.haarProb G =
      (∫ z : G, f z ∂TauCeti.haarProb G) * ‖ψ‖ ^ 2 := by
  let L : C(G, C(G, ℝ)) :=
    ContinuousMap.curry ⟨fun p : G × G ↦ f (p.1⁻¹ * p.2),
      f.continuous.comp (continuous_fst.inv.mul continuous_snd)⟩
  let ell : C(G, ℝ) →L[ℝ] ℝ :=
    LinearMap.mkContinuous
      { toFun h := (⟪ψ, mulContinuousMap h ψ⟫_ℂ).re
        map_add' h₁ h₂ := by rw [mulContinuousMap_add, add_apply, inner_add_right, Complex.add_re]
        map_smul' r h := by
          have hr : r • (mulContinuousMap h ψ) = (r : ℂ) • (mulContinuousMap h ψ) := by
            simpa using (algebraMap_smul ℂ r (mulContinuousMap h ψ)).symm
          rw [RingHom.id_apply, mulContinuousMap_smul, smul_apply, hr, inner_smul_right,
            Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
            smul_eq_mul] }
      (‖ψ‖ ^ 2)
      (fun h ↦ by
        rw [Real.norm_eq_abs]
        exact (Complex.abs_re_le_norm _).trans <| (norm_inner_le_norm _ _).trans <|
          (mul_le_mul_of_nonneg_left ((mulContinuousMap h).le_opNorm ψ) (norm_nonneg ψ)).trans_eq
            (by rw [norm_mulContinuousMap]; ring))
  have hpoint (x : G) :
      (⟪ContinuousLinearMap.adjoint (leftRegularOp G x) ψ,
          mulContinuousMap f (ContinuousLinearMap.adjoint (leftRegularOp G x) ψ)⟫_ℂ).re =
        ell (L x) := by
    have hLx : L x = f.comp (ContinuousMap.mulLeft x⁻¹) := by ext y; rfl
    change _ = (⟪ψ, mulContinuousMap (L x) ψ⟫_ℂ).re
    rw [hLx, ← leftRegularOp_comp_mulContinuousMap_comp_adjoint,
      ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply]
  simp_rw [hpoint]
  rw [ell.integral_comp_comm (TauCeti.integrable_continuousMap G L)]
  have hL_eq : (fun x : G ↦ L x) = fun x : G ↦ f.comp (ContinuousMap.mulLeft x⁻¹) := by
    ext x y; rfl
  rw [hL_eq, integral_comp_mulLeft_inv_eq_const]
  change (⟪ψ, mulContinuousMap (ContinuousMap.const G (∫ z : G, f z ∂TauCeti.haarProb G)) ψ⟫_ℂ).re
    = (∫ z : G, f z ∂TauCeti.haarProb G) * ‖ψ‖ ^ 2
  rw [re_inner_mulContinuousMap_self]
  simp only [ContinuousMap.const_apply, integral_const_mul, integral_norm_sq]

end RegularAndMultiplication

/-! ### Peter–Weyl truncation subspaces `H_Λ` and orthogonal projections `P_Λ` -/

section PeterWeylTruncations

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

variable (G) in
/-- The finite-dimensional Peter–Weyl subspace `H_Λ ⊆ L²(G)` spanned by the matrix coefficients of
all irreducible classes `ν ∈ Λ`. -/
noncomputable def peterWeylSubspace (Λ : Finset (UnitaryDual G)) : Submodule ℂ (L2Group G) :=
  ⨆ ν ∈ Λ, TauCeti.peterWeylBlock (TauCeti.IrrepClass.model ν)

/-- Unfolding identity for `peterWeylSubspace`. -/
theorem peterWeylSubspace_def (Λ : Finset (UnitaryDual G)) :
    peterWeylSubspace G Λ = ⨆ ν ∈ Λ, TauCeti.peterWeylBlock (TauCeti.IrrepClass.model ν) := (rfl)

/-- The truncation subspace indexed by the empty subset of `Ĝ` is `{0}`. -/
@[simp]
theorem peterWeylSubspace_empty : peterWeylSubspace G ∅ = ⊥ := by
  rw [peterWeylSubspace_def]; simp

/-- Every Peter–Weyl truncation subspace `H_Λ` is finite-dimensional over `ℂ`. -/
instance finiteDimensional_peterWeylSubspace (Λ : Finset (UnitaryDual G)) :
    FiniteDimensional ℂ (peterWeylSubspace G Λ) := by
  classical
  induction Λ using Finset.induction_on with
  | empty => rw [peterWeylSubspace_empty]; infer_instance
  | @insert ν₀ s hν₀ ih =>
    rw [peterWeylSubspace_def, Finset.iSup_insert, ← peterWeylSubspace_def]
    exact Submodule.finiteDimensional_sup (TauCeti.peterWeylBlock (TauCeti.IrrepClass.model ν₀))
      (peterWeylSubspace G s)

/-- Every Peter–Weyl truncation subspace `H_Λ` is complete. -/
instance completeSpace_peterWeylSubspace (Λ : Finset (UnitaryDual G)) :
    CompleteSpace (peterWeylSubspace G Λ) :=
  FiniteDimensional.completeSpace ℂ (peterWeylSubspace G Λ)

/-- Every Peter–Weyl truncation subspace `H_Λ` admits an orthogonal projection on `L²(G)`. -/
instance hasOrthogonalProjection_peterWeylSubspace (Λ : Finset (UnitaryDual G)) :
    (peterWeylSubspace G Λ).HasOrthogonalProjection :=
  Submodule.HasOrthogonalProjection.ofCompleteSpace (peterWeylSubspace G Λ)

/-- Inclusion `Λ₁ ⊆ Λ₂` of finite subsets of `Ĝ` induces `H_{Λ₁} ≤ H_{Λ₂}`. -/
theorem peterWeylSubspace_mono {Λ₁ Λ₂ : Finset (UnitaryDual G)} (h : Λ₁ ⊆ Λ₂) :
    peterWeylSubspace G Λ₁ ≤ peterWeylSubspace G Λ₂ :=
  biSup_mono h

/-- Whenever `Λ` is nonempty, the Peter–Weyl truncation subspace `H_Λ` is nontrivial. -/
theorem nontrivial_peterWeylSubspace_of_nonempty {Λ : Finset (UnitaryDual G)}
    (hΛ : Λ.Nonempty) : Nontrivial (peterWeylSubspace G Λ) := by
  obtain ⟨ν, hν⟩ := hΛ
  have hle : TauCeti.peterWeylBlock (TauCeti.IrrepClass.model ν) ≤ peterWeylSubspace G Λ :=
    le_biSup (fun μ ↦ TauCeti.peterWeylBlock (TauCeti.IrrepClass.model μ)) hν
  have hdim_pos : 0 < Module.finrank ℂ (TauCeti.peterWeylBlock (TauCeti.IrrepClass.model ν)) := by
    rw [TauCeti.finrank_peterWeylBlock]; exact pow_pos (TauCeti.IrrepModel.dim_pos _) 2
  exact Module.finrank_pos_iff.mp (hdim_pos.trans_le (Submodule.finrank_mono hle))

/-- Whenever `Λ` is nonempty, `peterWeylSubspace G Λ ≠ ⊥`. -/
theorem peterWeylSubspace_ne_bot_of_nonempty {Λ : Finset (UnitaryDual G)}
    (hΛ : Λ.Nonempty) : peterWeylSubspace G Λ ≠ ⊥ := by
  have := nontrivial_peterWeylSubspace_of_nonempty (G := G) hΛ
  intro hbot; rw [hbot] at this
  exact not_subsingleton (⊥ : Submodule ℂ (L2Group G)) inferInstance

private theorem map_mem_peterWeylSubspace_of_block_invariant
    (T : L2Group G →L[ℂ] L2Group G)
    (hblock : ∀ ν : UnitaryDual G, ∀ x ∈ TauCeti.peterWeylBlock (TauCeti.IrrepClass.model ν),
      T x ∈ TauCeti.peterWeylBlock (TauCeti.IrrepClass.model ν))
    (Λ : Finset (UnitaryDual G)) {ψ : L2Group G} (hψ : ψ ∈ peterWeylSubspace G Λ) :
    T ψ ∈ peterWeylSubspace G Λ := by
  refine Submodule.iSup_induction (motive := fun x ↦ T x ∈ peterWeylSubspace G Λ) _ hψ
    (fun ν x hx ↦ ?_) (by rw [map_zero]; exact zero_mem _)
    fun x y hx hy ↦ by rw [map_add]; exact add_mem hx hy
  by_cases hν : ν ∈ Λ
  · rw [iSup_pos hν] at hx
    exact le_biSup (fun μ ↦ TauCeti.peterWeylBlock (TauCeti.IrrepClass.model μ)) hν (hblock ν x hx)
  · rw [iSup_neg hν, Submodule.mem_bot] at hx
    rw [hx, map_zero]; exact zero_mem _

/-- Every Peter–Weyl truncation subspace `H_Λ` is invariant under `U_g`. -/
theorem leftRegularOp_mem_peterWeylSubspace (Λ : Finset (UnitaryDual G)) (g : G)
    {ψ : L2Group G} (hψ : ψ ∈ peterWeylSubspace G Λ) :
    leftRegularOp G g ψ ∈ peterWeylSubspace G Λ :=
  map_mem_peterWeylSubspace_of_block_invariant (leftRegularOp G g)
    (fun ν _ hx ↦ TauCeti.leftRegularLp_mem_peterWeylBlock (TauCeti.IrrepClass.model ν) g hx) Λ hψ

/-- Every Peter–Weyl truncation subspace `H_Λ` is invariant under `V_g`. -/
theorem rightRegularOp_mem_peterWeylSubspace (Λ : Finset (UnitaryDual G)) (g : G)
    {ψ : L2Group G} (hψ : ψ ∈ peterWeylSubspace G Λ) :
    rightRegularOp G g ψ ∈ peterWeylSubspace G Λ :=
  map_mem_peterWeylSubspace_of_block_invariant (rightRegularOp G g)
    (fun ν _ hx ↦ TauCeti.rightRegularLp_mem_peterWeylBlock (TauCeti.IrrepClass.model ν) g hx) Λ hψ

variable (G) in
/-- The orthogonal projection `P_Λ : L²(G) →L[ℂ] L²(G)` onto the Peter–Weyl subspace `H_Λ`. -/
noncomputable def peterWeylProj (Λ : Finset (UnitaryDual G)) : L2Group G →L[ℂ] L2Group G :=
  (peterWeylSubspace G Λ).starProjection

/-- Unfolding identity for `peterWeylProj`. -/
theorem peterWeylProj_def (Λ : Finset (UnitaryDual G)) :
    peterWeylProj G Λ = (peterWeylSubspace G Λ).starProjection := (rfl)

@[simp]
theorem peterWeylProj_apply_mem (Λ : Finset (UnitaryDual G)) (ψ : L2Group G) :
    peterWeylProj G Λ ψ ∈ peterWeylSubspace G Λ :=
  (peterWeylSubspace G Λ).starProjection_apply_mem ψ

/-- `P_Λ ψ = ψ` if and only if `ψ ∈ H_Λ`. -/
theorem peterWeylProj_eq_self_iff (Λ : Finset (UnitaryDual G)) (ψ : L2Group G) :
    peterWeylProj G Λ ψ = ψ ↔ ψ ∈ peterWeylSubspace G Λ :=
  (peterWeylSubspace G Λ).starProjection_eq_self_iff

@[simp]
theorem range_peterWeylProj (Λ : Finset (UnitaryDual G)) :
    (peterWeylProj G Λ).range = peterWeylSubspace G Λ :=
  (peterWeylSubspace G Λ).range_starProjection

@[simp]
theorem peterWeylProj_empty : peterWeylProj G ∅ = 0 := by
  refine ContinuousLinearMap.ext fun ψ ↦ ?_
  rw [zero_apply, peterWeylProj_def, Submodule.starProjection_apply_eq_zero_iff,
    peterWeylSubspace_empty, Submodule.mem_orthogonal]
  intro u hu
  rw [Submodule.mem_bot] at hu
  rw [hu, inner_zero_left]

/-- The orthogonal projection `P_Λ` is self-adjoint on `L²(G)`. -/
theorem isSelfAdjoint_peterWeylProj (Λ : Finset (UnitaryDual G)) :
    IsSelfAdjoint (peterWeylProj G Λ) :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
    (peterWeylSubspace G Λ).starProjection_isSymmetric

@[simp]
theorem adjoint_peterWeylProj (Λ : Finset (UnitaryDual G)) :
    ContinuousLinearMap.adjoint (peterWeylProj G Λ) = peterWeylProj G Λ := by
  rw [← ContinuousLinearMap.star_eq_adjoint]; exact isSelfAdjoint_peterWeylProj Λ

/-- The orthogonal projection `P_Λ` is idempotent (`P_Λ ∘ P_Λ = P_Λ`). -/
@[simp]
theorem peterWeylProj_idem (Λ : Finset (UnitaryDual G)) :
    peterWeylProj G Λ ∘L peterWeylProj G Λ = peterWeylProj G Λ :=
  (peterWeylSubspace G Λ).isIdempotentElem_starProjection

/-- The operator norm of `P_Λ` is at most `1`. -/
theorem norm_peterWeylProj_le (Λ : Finset (UnitaryDual G)) : ‖peterWeylProj G Λ‖ ≤ 1 :=
  (peterWeylSubspace G Λ).starProjection_norm_le

/-- Whenever `Λ` is nonempty, `‖P_Λ‖ = 1`. -/
theorem norm_peterWeylProj_of_nonempty {Λ : Finset (UnitaryDual G)} (hΛ : Λ.Nonempty) :
    ‖peterWeylProj G Λ‖ = 1 :=
  (peterWeylSubspace G Λ).norm_starProjection (peterWeylSubspace_ne_bot_of_nonempty hΛ)

/-- For `Λ₁ ⊆ Λ₂`, `P_{Λ₁} ∘ P_{Λ₂} = P_{Λ₁}`. -/
theorem peterWeylProj_comp_of_subset {Λ₁ Λ₂ : Finset (UnitaryDual G)} (h : Λ₁ ⊆ Λ₂) :
    peterWeylProj G Λ₁ ∘L peterWeylProj G Λ₂ = peterWeylProj G Λ₁ :=
  Submodule.starProjection_comp_starProjection_of_le (peterWeylSubspace_mono h)

/-- For `Λ₁ ⊆ Λ₂`, `P_{Λ₂} ∘ P_{Λ₁} = P_{Λ₁}`. -/
theorem peterWeylProj_comp_of_superset {Λ₁ Λ₂ : Finset (UnitaryDual G)} (h : Λ₁ ⊆ Λ₂) :
    peterWeylProj G Λ₂ ∘L peterWeylProj G Λ₁ = peterWeylProj G Λ₁ :=
  ContinuousLinearMap.ext fun ψ ↦
    (peterWeylProj_eq_self_iff Λ₂ (peterWeylProj G Λ₁ ψ)).mpr
      (peterWeylSubspace_mono h (peterWeylProj_apply_mem Λ₁ ψ))

private theorem unitary_comp_starProjection_of_invariant
    {π : ContRepresentation ℂ G (L2Group G)} (hπ : ContRepresentation.IsUnitary π)
    {K : Submodule ℂ (L2Group G)} [K.HasOrthogonalProjection]
    (hinv : ∀ g : G, ∀ x ∈ K, π g x ∈ K) (g : G) :
    π g ∘L K.starProjection = K.starProjection ∘L π g :=
  ContinuousLinearMap.ext fun ψ ↦ Eq.symm <|
    Submodule.eq_starProjection_of_mem_of_inner_eq_zero
      (hinv g _ (K.starProjection_apply_mem ψ)) fun w hw ↦ by
        change ⟪π g ψ - π g (K.starProjection ψ), w⟫_ℂ = 0
        rw [← map_sub, hπ.inner_map_left]
        exact K.starProjection_inner_eq_zero ψ (π g⁻¹ w) (hinv g⁻¹ w hw)

/-- Left regular unitaries `U_g` commute with every Peter–Weyl projection `P_Λ`. -/
theorem leftRegularOp_comp_peterWeylProj (Λ : Finset (UnitaryDual G)) (g : G) :
    leftRegularOp G g ∘L peterWeylProj G Λ = peterWeylProj G Λ ∘L leftRegularOp G g :=
  unitary_comp_starProjection_of_invariant (TauCeti.isUnitary_leftRegularLp ℂ G)
    (fun h _ hx ↦ leftRegularOp_mem_peterWeylSubspace Λ h hx) g

/-- Right regular unitaries `V_g` commute with every Peter–Weyl projection `P_Λ`. -/
theorem rightRegularOp_comp_peterWeylProj (Λ : Finset (UnitaryDual G)) (g : G) :
    rightRegularOp G g ∘L peterWeylProj G Λ = peterWeylProj G Λ ∘L rightRegularOp G g :=
  unitary_comp_starProjection_of_invariant (TauCeti.isUnitary_rightRegularLp ℂ G)
    (fun h _ hx ↦ rightRegularOp_mem_peterWeylSubspace Λ h hx) g

variable (G) in
/-- The algebraic sum `H_𝓕 = ⨆_Λ H_Λ` of all finite Peter–Weyl truncation subspaces in `L²(G)`. -/
noncomputable def peterWeylDenseSubspace : Submodule ℂ (L2Group G) :=
  ⨆ Λ : Finset (UnitaryDual G), peterWeylSubspace G Λ

/-- Unfolding identity for `peterWeylDenseSubspace`. -/
theorem peterWeylDenseSubspace_def :
    peterWeylDenseSubspace G = ⨆ Λ : Finset (UnitaryDual G), peterWeylSubspace G Λ := (rfl)

/-- The union over finite `Λ ⊆ Ĝ` of `H_Λ` equals the supremum over all `ν ∈ Ĝ` of their blocks. -/
theorem peterWeylDenseSubspace_eq_iSup_peterWeylBlock :
    peterWeylDenseSubspace G =
      ⨆ ν : UnitaryDual G, TauCeti.peterWeylBlock (TauCeti.IrrepClass.model ν) := by
  classical
  refine le_antisymm
    (iSup_le fun Λ ↦ iSup₂_le fun ν _ ↦
      le_iSup (fun μ : UnitaryDual G ↦ TauCeti.peterWeylBlock (TauCeti.IrrepClass.model μ)) ν)
    (iSup_le fun ν ↦ le_trans
      (le_biSup (fun μ : UnitaryDual G ↦ TauCeti.peterWeylBlock (TauCeti.IrrepClass.model μ))
        (Finset.mem_singleton_self ν))
      (le_iSup (peterWeylSubspace G) {ν}))

/-- The topological closure of `peterWeylDenseSubspace G` in `L²(G)` is `⊤`. -/
theorem topologicalClosure_peterWeylDenseSubspace :
    (peterWeylDenseSubspace G).topologicalClosure = ⊤ := by
  rw [peterWeylDenseSubspace_eq_iSup_peterWeylBlock]
  exact TauCeti.topologicalClosure_iSup_peterWeylBlock (TauCeti.isIrrepSkeleton_model ℂ G)

/-- By the Peter–Weyl theorem, `peterWeylDenseSubspace G` is dense in `L²(G)`. -/
theorem dense_peterWeylDenseSubspace :
    Dense (peterWeylDenseSubspace G : Set (L2Group G)) := by
  rw [dense_iff_closure_eq, ← Submodule.topologicalClosure_coe,
    topologicalClosure_peterWeylDenseSubspace, Submodule.top_coe]

/-- Strong operator convergence `P_Λ ψ → ψ` along the directed net of finite subsets of `Ĝ`. -/
theorem tendsto_peterWeylProj_apply (ψ : L2Group G) :
    Tendsto (fun Λ : Finset (UnitaryDual G) ↦ peterWeylProj G Λ ψ) atTop (𝓝 ψ) :=
  Submodule.starProjection_tendsto_self (peterWeylSubspace G)
    (fun _ _ h ↦ peterWeylSubspace_mono h) ψ (topologicalClosure_peterWeylDenseSubspace (G := G)).ge

/-- Rayleigh density formula: for every `f : C(G, ℝ)`, `‖f‖` equals the supremum of
`|(⟪ψ, mulContinuousMap f ψ⟫_ℂ).re|` over unit vectors `ψ ∈ H_Λ` for finite `Λ ⊆ Ĝ`. -/
theorem norm_eq_sSup_abs_re_inner_mulContinuousMap (f : C(G, ℝ)) :
    ‖f‖ = sSup {r : ℝ | ∃ Λ : Finset (UnitaryDual G), ∃ ψ ∈ peterWeylSubspace G Λ,
      ‖ψ‖ = 1 ∧ r = |(⟪ψ, mulContinuousMap f ψ⟫_ℂ).re|} := by
  classical
  set S : Set ℝ := {r : ℝ | ∃ Λ : Finset (UnitaryDual G), ∃ ψ ∈ peterWeylSubspace G Λ,
    ‖ψ‖ = 1 ∧ r = |(⟪ψ, mulContinuousMap f ψ⟫_ℂ).re|}
  have h_approx : ∀ {ε : ℝ}, 0 < ε → ∃ r ∈ S, ‖f‖ - ε ≤ r := by
    intro ε hε
    obtain ⟨ψ₀, hψ₀_norm, hψ₀_ge⟩ :=
      exists_unit_norm_sub_le_abs_re_inner_mulContinuousMap f (half_pos hε)
    have htend := tendsto_peterWeylProj_apply ψ₀
    have hnorm_tend : Tendsto (fun Λ : Finset (UnitaryDual G) ↦ ‖peterWeylProj G Λ ψ₀‖)
        atTop (𝓝 1) := by simpa [hψ₀_norm] using htend.norm
    let u (Λ : Finset (UnitaryDual G)) : L2Group G :=
      (‖peterWeylProj G Λ ψ₀‖ : ℂ)⁻¹ • peterWeylProj G Λ ψ₀
    have hinv : Tendsto (fun Λ : Finset (UnitaryDual G) ↦ (‖peterWeylProj G Λ ψ₀‖ : ℂ)⁻¹)
        atTop (𝓝 (1 : ℂ)) := by
      simpa using ((Complex.continuous_ofReal.tendsto 1).comp hnorm_tend).inv₀ one_ne_zero
    have hu_tend : Tendsto u atTop (𝓝 ψ₀) := by simpa [one_smul] using hinv.smul htend
    have hray_cont : Continuous (fun v : L2Group G ↦ |(⟪v, mulContinuousMap f v⟫_ℂ).re|) :=
      continuous_abs.comp <| Complex.continuous_re.comp <|
        continuous_id.inner (mulContinuousMap f).continuous
    have hray_tend := hray_cont.continuousAt.tendsto.comp hu_tend
    have hev_pos : ∀ᶠ Λ : Finset (UnitaryDual G) in atTop, 0 < ‖peterWeylProj G Λ ψ₀‖ :=
      hnorm_tend.eventually (Ioi_mem_nhds zero_lt_one)
    have hev_close : ∀ᶠ Λ : Finset (UnitaryDual G) in atTop,
        |(⟪ψ₀, mulContinuousMap f ψ₀⟫_ℂ).re| - ε / 2 <
          |(⟪u Λ, mulContinuousMap f (u Λ)⟫_ℂ).re| :=
      hray_tend.eventually (Ioi_mem_nhds (sub_lt_self _ (half_pos hε)))
    obtain ⟨Λ, hposΛ, hcloseΛ⟩ := (hev_pos.and hev_close).exists
    have hu_mem : u Λ ∈ peterWeylSubspace G Λ :=
      Submodule.smul_mem _ _ (peterWeylProj_apply_mem Λ ψ₀)
    have hu_norm : ‖u Λ‖ = 1 := by
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hposΛ.le,
        inv_mul_cancel₀ hposΛ.ne']
    exact ⟨|(⟪u Λ, mulContinuousMap f (u Λ)⟫_ℂ).re|, ⟨Λ, u Λ, hu_mem, hu_norm, rfl⟩, by linarith⟩
  obtain ⟨r₀, hr₀S, -⟩ := h_approx zero_lt_one
  have hS_ub : ∀ r ∈ S, r ≤ ‖f‖ := by
    rintro r ⟨Λ, ψ, -, hψ_norm, rfl⟩
    exact (Complex.abs_re_le_norm _).trans <| (norm_inner_le_norm _ _).trans <|
      (mul_le_mul_of_nonneg_left ((mulContinuousMap f).le_opNorm ψ) (norm_nonneg ψ)).trans_eq
        (by rw [hψ_norm, norm_mulContinuousMap, one_mul, mul_one])
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (csSup_le ⟨r₀, hr₀S⟩ hS_ub)
  obtain ⟨r, hrS, hr_ge⟩ := h_approx hε
  linarith [le_csSup ⟨‖f‖, hS_ub⟩ hrS]

end PeterWeylTruncations

/-! ### Lipschitz regularity of finite-dimensional representations and coordinate elements -/

section RepresentationLipschitzRegularity

private theorem dist_pow_two_pow_one_le {G : Type*} [Group G] [MetricSpace G]
    [IsBiInvariantMetric G] (g : G) : ∀ k : ℕ, dist (g ^ (2 ^ k)) 1 ≤ (2 : ℝ) ^ k * dist g 1
  | 0 => by simp
  | k + 1 => by
    have hsq (h : G) : dist (h * h) 1 ≤ 2 * dist h 1 := by
      calc dist (h * h) 1 ≤ dist (h * h) (h * 1) + dist (h * 1) 1 := dist_triangle _ _ _
        _ = dist h 1 + dist h 1 := by rw [IsBiInvariantMetric.dist_mul_left, mul_one]
        _ = 2 * dist h 1 := (two_mul _).symm
    have hpow : g ^ (2 ^ (k + 1)) = g ^ (2 ^ k) * g ^ (2 ^ k) := by
      rw [pow_succ, pow_mul, sq]
    calc dist (g ^ (2 ^ (k + 1))) 1
        ≤ 2 * dist (g ^ (2 ^ k)) 1 := hpow ▸ hsq (g ^ (2 ^ k))
      _ ≤ 2 * ((2 : ℝ) ^ k * dist g 1) :=
          mul_le_mul_of_nonneg_left (dist_pow_two_pow_one_le g k) zero_le_two
      _ = (2 : ℝ) ^ (k + 1) * dist g 1 := by ring

private theorem norm_sq_sub_one_ge {𝕜 R : Type*} [RCLike 𝕜] [NormedRing R] [NormedSpace 𝕜 R]
    (v : R) : ‖v - 1‖ * (2 - ‖v - 1‖) ≤ ‖v ^ 2 - 1‖ := by
  have htwo : (2 : 𝕜) • (v - 1) = (v ^ 2 - 1) - (v - 1) ^ 2 := by
    rw [two_smul, sq, sq, sub_mul, mul_sub, mul_sub, mul_one, one_mul, mul_one]
    abel
  have hnorm2 : ‖(2 : 𝕜) • (v - 1)‖ = 2 * ‖v - 1‖ := by
    rw [norm_smul, RCLike.norm_ofNat]
  have hle : 2 * ‖v - 1‖ ≤ ‖v ^ 2 - 1‖ + ‖v - 1‖ ^ 2 := by
    calc 2 * ‖v - 1‖ = ‖(v ^ 2 - 1) - (v - 1) ^ 2‖ := by rw [← hnorm2, htwo]
      _ ≤ ‖v ^ 2 - 1‖ + ‖(v - 1) ^ 2‖ := norm_sub_le _ _
      _ ≤ ‖v ^ 2 - 1‖ + ‖v - 1‖ ^ 2 := by
          gcongr
          rw [sq, sq]
          exact norm_mul_le _ _
  nlinarith

private def seqPrefixSum (a : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => seqPrefixSum a k + a k

private theorem seqPrefixSum_nonneg {a : ℕ → ℝ} (ha : ∀ j, 0 ≤ a j) :
    ∀ k : ℕ, 0 ≤ seqPrefixSum a k
  | 0 => le_rfl
  | k + 1 => add_nonneg (seqPrefixSum_nonneg ha k) (ha k)

private theorem seqPrefixSum_succ_le_three_mul {a : ℕ → ℝ} (ha : ∀ j, 0 ≤ a j)
    (hstep : ∀ j, a j * (2 - a j) ≤ a (j + 1)) :
    ∀ k : ℕ, (∀ j ≤ k, a j < 1 / 4) → seqPrefixSum a (k + 1) ≤ 3 * a k
  | 0, _ => by
    change 0 + a 0 ≤ 3 * a 0
    linarith [ha 0]
  | k + 1, hk => by
    have hih := seqPrefixSum_succ_le_three_mul ha hstep k (fun j hj ↦ hk j (Nat.le_succ_of_le hj))
    have hak_lt : a k < 1 / 4 := hk k (Nat.le_succ k)
    have hak_nn : 0 ≤ a k := ha k
    have hgrow : 3 * a k ≤ 2 * a (k + 1) := by nlinarith [hstep k]
    change seqPrefixSum a (k + 1) + a (k + 1) ≤ 3 * a (k + 1)
    linarith

private theorem mul_two_pow_one_sub_half_seqPrefixSum_le {a : ℕ → ℝ} (ha : ∀ j, 0 ≤ a j)
    (hstep : ∀ j, a j * (2 - a j) ≤ a (j + 1)) :
    ∀ k : ℕ, (∀ j < k, a j < 1 / 4) →
      a 0 * (2 : ℝ) ^ k * (1 - seqPrefixSum a k / 2) ≤ a k
  | 0, _ => by simp [seqPrefixSum]
  | k + 1, hk => by
    have hih := mul_two_pow_one_sub_half_seqPrefixSum_le ha hstep k
      (fun j hj ↦ hk j (Nat.lt_succ_of_lt hj))
    have hak_lt : a k < 1 / 4 := hk k (Nat.lt_succ_self k)
    have hak_nn : 0 ≤ a k := ha k
    have hs_nn : 0 ≤ seqPrefixSum a k := seqPrefixSum_nonneg ha k
    have hc_nn : 0 ≤ a 0 * (2 : ℝ) ^ k := mul_nonneg (ha 0) (by positivity)
    have hprod_nn : 0 ≤ (a 0 * (2 : ℝ) ^ k) * (seqPrefixSum a k * a k) := by positivity
    have hmul : a 0 * (2 : ℝ) ^ k * (1 - seqPrefixSum a k / 2) * (2 - a k) ≤
        a k * (2 - a k) := mul_le_mul_of_nonneg_right hih (by linarith)
    have halg : a 0 * (2 : ℝ) ^ (k + 1) * (1 - seqPrefixSum a (k + 1) / 2) ≤
        a 0 * (2 : ℝ) ^ k * (1 - seqPrefixSum a k / 2) * (2 - a k) := by
      change a 0 * (2 : ℝ) ^ (k + 1) * (1 - (seqPrefixSum a k + a k) / 2) ≤
        a 0 * (2 : ℝ) ^ k * (1 - seqPrefixSum a k / 2) * (2 - a k)
      rw [pow_succ]
      linarith
    exact halg.trans (hmul.trans (hstep k))

/-- Every continuous monoid homomorphism from a compact bi-invariant metric group `G` into a
normed `𝕜`-algebra `R` (`[RCLike 𝕜]`) is Lipschitz with respect to `d` and the norm on `R`. -/
theorem exists_lipschitzWith_of_continuous_monoidHom {𝕜 G R : Type*} [RCLike 𝕜]
    [Group G] [MetricSpace G] [IsBiInvariantMetric G] [CompactSpace G]
    [NormedRing R] [NormedSpace 𝕜 R] (φ : G →* R) (hφ : Continuous φ) :
    ∃ K : ℝ≥0, LipschitzWith K φ := by
  obtain ⟨B, hB⟩ := (isCompact_range hφ.norm).bddAbove
  let C₀ : ℝ := max B 0 + ‖(1 : R)‖ + 1
  have hC₀_ge_one : 1 ≤ C₀ := by
    have : 0 ≤ max B 0 + ‖(1 : R)‖ := add_nonneg (le_max_right B 0) (norm_nonneg _)
    linarith
  have hC₀_pos : 0 < C₀ := zero_lt_one.trans_le hC₀_ge_one
  have hφ_bound (h : G) : ‖φ h‖ ≤ C₀ := by
    have hBh : ‖φ h‖ ≤ B := hB ⟨h, rfl⟩
    have h1 : 0 ≤ ‖(1 : R)‖ := norm_nonneg _
    linarith [le_max_left B 0]
  have hφ_sub_bound (h : G) : ‖φ h - 1‖ ≤ C₀ := by
    have hBh : ‖φ h‖ ≤ B := hB ⟨h, rfl⟩
    have htri : ‖φ h - 1‖ ≤ ‖φ h‖ + ‖(1 : R)‖ := norm_sub_le _ _
    linarith [le_max_left B 0]
  obtain ⟨r, hr_pos, hr⟩ :=
    Metric.continuousAt_iff.mp (hφ.continuousAt (x := (1 : G))) (1 / 4) (by norm_num)
  have hr' (h : G) (hh : dist h 1 < r) : ‖φ h - 1‖ < 1 / 4 := by
    simpa [map_one, dist_eq_norm] using hr hh
  have h_one (g : G) : ‖φ g - 1‖ ≤ (2 * C₀ / r) * dist g 1 := by
    by_cases ha0_eq : ‖φ g - 1‖ = 0
    · rw [ha0_eq]; positivity
    have ha0_pos : 0 < ‖φ g - 1‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm ha0_eq)
    by_cases hdist_ge : r ≤ dist g 1
    · have h1 : 1 ≤ dist g 1 / r := (one_le_div hr_pos).mpr hdist_ge
      calc ‖φ g - 1‖ ≤ C₀ := hφ_sub_bound g
        _ ≤ 2 * C₀ := by linarith
        _ ≤ 2 * C₀ * (dist g 1 / r) := le_mul_of_one_le_right (by positivity) h1
        _ = (2 * C₀ / r) * dist g 1 := by ring
    push Not at hdist_ge
    let a : ℕ → ℝ := fun k ↦ ‖φ (g ^ (2 ^ k)) - 1‖
    have ha0 : a 0 = ‖φ g - 1‖ := by simp [a]
    have ha0_pos' : 0 < a 0 := ha0.symm ▸ ha0_pos
    have ha_nn (k : ℕ) : 0 ≤ a k := norm_nonneg _
    have ha_step (k : ℕ) : a k * (2 - a k) ≤ a (k + 1) := by
      have hsq : φ (g ^ (2 ^ (k + 1))) = (φ (g ^ (2 ^ k))) ^ 2 := by
        rw [pow_succ, pow_mul, map_pow]
      dsimp [a]
      rw [hsq]
      exact norm_sq_sub_one_ge (𝕜 := 𝕜) (φ (g ^ (2 ^ k)))
    have hex : ∃ k : ℕ, 1 / 4 ≤ a k := by
      by_contra! hall
      have hlin : ∀ k : ℕ, (1 + (k : ℝ) / 2) * a 0 ≤ a k := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          have hk_lt : a k < 1 / 4 := hall k
          have hak_nn : 0 ≤ a k := ha_nn k
          have h32 : (3 / 2) * a k ≤ a (k + 1) := by nlinarith [ha_step k]
          have hcast : (1 + ((k + 1 : ℕ) : ℝ) / 2) * a 0 ≤
              (3 / 2) * ((1 + (k : ℝ) / 2) * a 0) := by
            push_cast
            have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
            nlinarith
          linarith
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / a 0)
      have hN_gt : 1 / 2 < (1 + (N : ℝ) / 2) * a 0 := by
        have h1 : 1 < (N : ℝ) * a 0 := (div_lt_iff₀ ha0_pos').mp hN
        linarith
      linarith [hlin N, hall N]
    classical
    let n : ℕ := Nat.find hex
    have ha0_lt : a 0 < 1 / 4 := ha0.symm ▸ hr' g hdist_ge
    have hn_ne : n ≠ 0 := by
      intro hn0
      have hge : 1 / 4 ≤ a n := Nat.find_spec hex
      rw [hn0] at hge
      linarith
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hn_ne
    have ham1_ge : 1 / 4 ≤ a (m + 1) := by
      have hspec : 1 / 4 ≤ a n := Nat.find_spec hex
      rwa [hm] at hspec
    have hj_lt (j : ℕ) (hj : j ≤ m) : a j < 1 / 4 := by
      have hj_lt_n : j < n := hm ▸ Nat.lt_succ_of_le hj
      exact not_le.mp (Nat.find_min hex hj_lt_n)
    have hsum_le : seqPrefixSum a (m + 1) ≤ 3 * a m :=
      seqPrefixSum_succ_le_three_mul ha_nn ha_step m hj_lt
    have ham_lt : a m < 1 / 4 := hj_lt m le_rfl
    have hhalf_le : 1 / 2 ≤ 1 - seqPrefixSum a (m + 1) / 2 := by linarith
    have hpow_le : a 0 * (2 : ℝ) ^ (m + 1) * (1 - seqPrefixSum a (m + 1) / 2) ≤ a (m + 1) :=
      mul_two_pow_one_sub_half_seqPrefixSum_le ha_nn ha_step (m + 1)
        (fun j hj ↦ hj_lt j (Nat.lt_succ_iff.mp hj))
    have ham1_ub : a (m + 1) ≤ C₀ := hφ_sub_bound (g ^ (2 ^ (m + 1)))
    have htwo_pow_a0 : (2 : ℝ) ^ (m + 1) * a 0 ≤ 2 * C₀ := by
      have h1 : a 0 * (2 : ℝ) ^ (m + 1) * (1 / 2) ≤
          a 0 * (2 : ℝ) ^ (m + 1) * (1 - seqPrefixSum a (m + 1) / 2) :=
        mul_le_mul_of_nonneg_left hhalf_le (by positivity)
      linarith
    have hr_le_dist : r ≤ dist (g ^ (2 ^ (m + 1))) 1 := by
      by_contra! hlt
      linarith [hr' _ hlt, ham1_ge]
    have hr_le_pow : r ≤ (2 : ℝ) ^ (m + 1) * dist g 1 :=
      hr_le_dist.trans (dist_pow_two_pow_one_le g (m + 1))
    have hra0 : r * a 0 ≤ 2 * C₀ * dist g 1 := by
      calc r * a 0 ≤ ((2 : ℝ) ^ (m + 1) * dist g 1) * a 0 :=
            mul_le_mul_of_nonneg_right hr_le_pow ha0_pos'.le
        _ = ((2 : ℝ) ^ (m + 1) * a 0) * dist g 1 := by ring
        _ ≤ (2 * C₀) * dist g 1 := mul_le_mul_of_nonneg_right htwo_pow_a0 dist_nonneg
    rw [← ha0, div_mul_eq_mul_div, le_div_iff₀' hr_pos]
    exact hra0
  refine ⟨Real.toNNReal (2 * C₀ ^ 2 / r), LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  rw [Real.coe_toNNReal _ (by positivity), dist_eq_norm]
  have hmul : φ x - φ y = φ y * (φ (y⁻¹ * x) - 1) := by
    rw [mul_sub, mul_one, ← map_mul, mul_inv_cancel_left]
  have hbi : dist (y⁻¹ * x) 1 = dist x y := by
    calc dist (y⁻¹ * x) 1 = dist (y * (y⁻¹ * x)) (y * 1) :=
          (IsBiInvariantMetric.dist_mul_left y _ _).symm
      _ = dist x y := by rw [mul_inv_cancel_left, mul_one]
  calc ‖φ x - φ y‖ = ‖φ y * (φ (y⁻¹ * x) - 1)‖ := by rw [hmul]
    _ ≤ ‖φ y‖ * ‖φ (y⁻¹ * x) - 1‖ := norm_mul_le _ _
    _ ≤ C₀ * ((2 * C₀ / r) * dist (y⁻¹ * x) 1) :=
        mul_le_mul (hφ_bound y) (h_one (y⁻¹ * x)) (norm_nonneg _) hC₀_pos.le
    _ = 2 * C₀ ^ 2 / r * dist x y := by rw [hbi]; ring

/-- Every norm-continuous representation `π : ContRepresentation 𝕜 G V` of a compact bi-invariant
metric group `G` on a normed space `V` is Lipschitz. -/
theorem exists_lipschitzWith_contRepresentation {𝕜 G V : Type*} [RCLike 𝕜]
    [Group G] [MetricSpace G] [IsBiInvariantMetric G] [CompactSpace G]
    [NormedAddCommGroup V] [NormedSpace 𝕜 V]
    (π : ContRepresentation 𝕜 G V) (hπ : Continuous π) :
    ∃ K : ℝ≥0, LipschitzWith K π :=
  exists_lipschitzWith_of_continuous_monoidHom (𝕜 := 𝕜) π.toMonoidHom hπ

/-- Every strongly continuous finite-dimensional representation of a compact bi-invariant metric
group `G` is Lipschitz in operator norm. -/
theorem exists_lipschitzWith_contRepresentation_of_forall_continuous {𝕜 G V : Type*} [RCLike 𝕜]
    [Group G] [MetricSpace G] [IsBiInvariantMetric G] [CompactSpace G]
    [NormedAddCommGroup V] [NormedSpace 𝕜 V] [FiniteDimensional 𝕜 V]
    (π : ContRepresentation 𝕜 G V) (hπ : ∀ v : V, Continuous fun g ↦ π g v) :
    ∃ K : ℝ≥0, LipschitzWith K π :=
  exists_lipschitzWith_contRepresentation π (continuous_clm_apply.mpr hπ)

/-- Every matrix coefficient `g ↦ ⟪π g v, w⟫_𝕜` of a continuous representation of a compact
bi-invariant metric group `G` is Lipschitz. -/
theorem exists_lipschitzWith_matrixCoeff {𝕜 G V : Type*} [RCLike 𝕜]
    [Group G] [MetricSpace G] [IsBiInvariantMetric G] [CompactSpace G]
    [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
    (π : ContRepresentation 𝕜 G V) (hπ : Continuous π) (v w : V) :
    ∃ K : ℝ≥0, LipschitzWith K (ContRepresentation.matrixCoeff π hπ v w) := by
  obtain ⟨K₀, hK₀⟩ := exists_lipschitzWith_contRepresentation π hπ
  refine ⟨K₀ * ‖v‖₊ * ‖w‖₊, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  push_cast
  rw [dist_eq_norm]
  calc ‖ContRepresentation.matrixCoeff π hπ v w x - ContRepresentation.matrixCoeff π hπ v w y‖
      = ‖⟪(π x - π y) v, w⟫_𝕜‖ := by
          simp only [ContRepresentation.matrixCoeff_apply, sub_apply, inner_sub_left]
    _ ≤ ‖(π x - π y) v‖ * ‖w‖ := norm_inner_le_norm _ _
    _ ≤ (‖π x - π y‖ * ‖v‖) * ‖w‖ :=
        mul_le_mul_of_nonneg_right ((π x - π y).le_opNorm v) (norm_nonneg w)
    _ ≤ ((K₀ : ℝ) * dist x y * ‖v‖) * ‖w‖ := by
        gcongr
        rw [← dist_eq_norm]
        exact hK₀.dist_le_mul x y
    _ = (K₀ : ℝ) * ‖v‖ * ‖w‖ * dist x y := by ring

/-- Every representative function (matrix coefficient of a finite-dimensional continuous
representation) on a compact bi-invariant metric group `G` is Lipschitz. -/
theorem exists_lipschitzWith_of_isRepresentative {𝕜 G : Type*} [RCLike 𝕜]
    [Group G] [MetricSpace G] [IsBiInvariantMetric G] [CompactSpace G]
    {f : C(G, 𝕜)} (hf : TauCeti.IsRepresentative f) :
    ∃ K : ℝ≥0, LipschitzWith K f := by
  obtain ⟨n, π, hπ, v, w, rfl⟩ := TauCeti.isRepresentative_iff.mp hf
  exact exists_lipschitzWith_matrixCoeff π hπ v w

/-- **Section 3.1, Remark 10 (`rem:casimir`) regularity**: every function in the linear span
`TauCeti.representativeSubmodule 𝕜 G` of the coordinate elements (matrix coefficients) of all
finite-dimensional continuous representations of a compact bi-invariant metric group `G` is
Lipschitz (`[RCLike 𝕜]`, covering both `𝕜 = ℝ` and `𝕜 = ℂ`). -/
theorem exists_lipschitzWith_of_mem_representativeSubmodule {𝕜 G : Type*} [RCLike 𝕜]
    [Group G] [MetricSpace G] [IsBiInvariantMetric G] [CompactSpace G]
    {f : C(G, 𝕜)} (hf : f ∈ TauCeti.representativeSubmodule 𝕜 G) :
    ∃ K : ℝ≥0, LipschitzWith K f := by
  rw [TauCeti.representativeSubmodule_eq_span] at hf
  refine Submodule.span_induction (p := fun (g : C(G, 𝕜)) _ ↦ ∃ K : ℝ≥0, LipschitzWith K g)
    (fun g hg ↦ exists_lipschitzWith_of_isRepresentative hg)
    ⟨0, LipschitzWith.of_dist_le_mul fun x y ↦ by simp⟩
    (fun (g₁ g₂ : C(G, 𝕜)) _ _ ⟨K₁, hK₁⟩ ⟨K₂, hK₂⟩ ↦
      ⟨K₁ + K₂, LipschitzWith.of_dist_le_mul fun x y ↦ by
        push_cast
        calc dist ((g₁ + g₂) x) ((g₁ + g₂) y)
            = ‖(g₁ x - g₁ y) + (g₂ x - g₂ y)‖ := by
                rw [dist_eq_norm, ContinuousMap.add_apply, ContinuousMap.add_apply]
                abel_nf
          _ ≤ ‖g₁ x - g₁ y‖ + ‖g₂ x - g₂ y‖ := norm_add_le _ _
          _ = dist (g₁ x) (g₁ y) + dist (g₂ x) (g₂ y) := by
                rw [← dist_eq_norm, ← dist_eq_norm]
          _ ≤ K₁ * dist x y + K₂ * dist x y :=
                add_le_add (hK₁.dist_le_mul x y) (hK₂.dist_le_mul x y)
          _ = (K₁ + K₂) * dist x y := (add_mul _ _ _).symm⟩)
    (fun (c : 𝕜) (g : C(G, 𝕜)) _ ⟨K, hK⟩ ↦
      ⟨‖c‖₊ * K, LipschitzWith.of_dist_le_mul fun x y ↦ by
        push_cast
        calc dist ((c • g) x) ((c • g) y)
            = ‖c • (g x - g y)‖ := by
                rw [dist_eq_norm, ContinuousMap.smul_apply, ContinuousMap.smul_apply, smul_sub]
          _ = ‖c‖ * dist (g x) (g y) := by rw [norm_smul, ← dist_eq_norm]
          _ ≤ ‖c‖ * (K * dist x y) :=
                mul_le_mul_of_nonneg_left (hK.dist_le_mul x y) (norm_nonneg c)
          _ = ‖c‖ * K * dist x y := (mul_assoc _ _ _).symm⟩) hf

end RepresentationLipschitzRegularity

end Papers.arxiv_2310_14733
