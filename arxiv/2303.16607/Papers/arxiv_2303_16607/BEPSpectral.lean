module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seonwoo Kim, Federico Sau, "Spectral gap of
   the symmetric inclusion process", arXiv:2303.16607, https://arxiv.org/abs/2303.16607, DOI:
   https://doi.org/10.1214/24-aap2085. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_16607.BEPOperator
public import Mathlib.MeasureTheory.Function.L2Space
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Eigenbasis
public import PaperLib.Analysis.UnboundedOperator.EssentialSelfAdjoint

import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Brownian Energy Process: $L^2$ Closure, Pure-Point Eigenbasis, and Eigenfunction Correspondence

Spectral theory of the Brownian energy process generator $\mathcal{L}$ on
$L^2(\Delta_V, \pi)$ where $\pi$ is the reversible Dirichlet distribution
`TauCeti.Probability.dirichletMeasure α`, together with eigenfunction lifting from
$\mathrm{RW}(G, \alpha)$ and transfer of $L^2(\Delta_V, \pi)$ eigenfunctions of $\mathcal{L}$ to
eigenfunctions of the symmetric inclusion process generator $L_k$, formalized under standard Lean
axioms.

## Main declarations

* `bepL2`, `memLp_eval_mvPolynomial`, `polyToL2`, `constOneL2`, `dense_range_polyToL2`:
  the Hilbert space $L^2(\Delta_V, \pi)$, polynomial evaluation map, unit constant vector, and
  Stone--Weierstrass density of polynomials.
* `bepNegPolyPMap`, `polyDegSubmodule`, `bepOrthPiece`, `BepEigenIndex`:
  symmetric nonnegative polynomial core operator $-\mathcal{L}$, finite-dimensional total-degree
  filtration, mutually orthogonal degree subspaces, and degree-graded eigenbasis index type.
* `exists_degree_hilbertBasis_bepNegPolyPMap`, `exists_hilbertBasis_bepNegPolyPMap`,
  `isEssentiallySelfAdjoint_bepNegPolyPMap`:
  orthonormal eigenbasis of polynomial eigenfunctions and essential self-adjointness on
  polynomials.
* `bepNegL2Op`, `bepL2Op`, `isSelfAdjoint_bepNegL2Op`, `isSelfAdjoint_bepL2Op`,
  `isNonnegative_bepNegL2Op`, `bepNegL2Op_eq_zero_iff`, `bepL2Op_eq_zero_iff`:
  self-adjoint $L^2(\Delta_V, \pi)$ closures $-\mathcal{L}$ and $\mathcal{L}$, nonnegativity,
  Parseval Dirichlet-form expansion, and simplicity of the zero eigenvalue on connected graphs.
* `bepLiftPsiPoly`, `bepLiftPsi`, `bepLiftPsiL2`, `bepLiftPsi_eq_bepLambda`,
  `bepGen_bepLiftPsi`, `bepNegL2Op_bepLiftPsiL2`, `bepL2Op_bepLiftPsiL2`,
  `bepLiftPsiL2_notMem_span_constOneL2`:
  first-order polynomial lifting $f_\psi$ of random-walk eigenfunctions to $\mathcal{L}$.
* `exists_sipGen_eigenfunction_of_bepL2Op_eigenfunction`,
  `exists_sipGen_eigenfunction_of_bepNegL2Op_eigenfunction`:
  transfer of arbitrary $L^2(\Delta_V, \pi)$ eigenfunctions of $\mathcal{L}$ with negative
  eigenvalue $-\lambda < 0$ to polynomial degree-$k$ eigenfunctions of $L_k$ via Parseval
  projection and simplex homogenization.
-/

public section

noncomputable section

open MeasureTheory Submodule
open scoped BigOperators ENNReal InnerProductSpace LinearPMap Topology

namespace Papers.arxiv_2303_16607

/-! ### 1. Polynomial embedding and Stone--Weierstrass density in $L^2(\Delta_V, \pi)$ -/

section PolynomialDensity

/-- The Hilbert space $L^2(\Delta_V, \pi)$ with respect to the reversible Dirichlet measure
`TauCeti.Probability.dirichletMeasure α` on `EuclideanSpace ℝ V`. -/
abbrev bepL2 {V : Type*} [Fintype V] (α : V → ℝ) : Type _ :=
  MeasureTheory.Lp ℝ 2 (TauCeti.Probability.dirichletMeasure α)

/-- Definitional expansion of `bepL2`. -/
theorem bepL2_def {V : Type*} [Fintype V] (α : V → ℝ) :
    bepL2 α = MeasureTheory.Lp ℝ 2 (TauCeti.Probability.dirichletMeasure α) := rfl

private theorem subsingleton_bepL2_of_invalid {V : Type*} [Fintype V] {α : V → ℝ}
    (h : ¬ (Nonempty V ∧ ∀ x : V, 0 < α x)) : Subsingleton (bepL2 α) := by
  refine ⟨fun u v ↦ MeasureTheory.Lp.ext ?_⟩
  rw [Filter.EventuallyEq, MeasureTheory.ae_iff]
  exact (congrArg (fun ν : Measure (EuclideanSpace ℝ V) ↦
    ν {a | ¬ (u : EuclideanSpace ℝ V → ℝ) a = (v : EuclideanSpace ℝ V → ℝ) a})
      (TauCeti.Probability.dirichletMeasure_eq_zero_of_invalid h)).trans (by simp)

private theorem continuous_eval_mvPolynomial_euclidean {V : Type*} (p : MvPolynomial V ℝ) :
    Continuous (fun ζ : EuclideanSpace ℝ V ↦ MvPolynomial.eval (ζ : V → ℝ) p) := by
  induction p using MvPolynomial.induction_on with
  | C r => simpa using continuous_const
  | add p q hp hq =>
    convert hp.add hq using 1
    ext ζ; simp
  | mul_X p i hp =>
    convert hp.mul (EuclideanSpace.proj (𝕜 := ℝ) i).continuous using 1
    ext ζ; simp

/-- Every multivariate polynomial evaluation belongs to $L^2$ under `dirichletMeasure α`. -/
theorem memLp_eval_mvPolynomial {V : Type*} [Fintype V] (α : V → ℝ) (p : MvPolynomial V ℝ) :
    MeasureTheory.MemLp
      (fun ζ : EuclideanSpace ℝ V ↦ MvPolynomial.eval (ζ : V → ℝ) p)
      2 (TauCeti.Probability.dirichletMeasure α) := by
  rw [MeasureTheory.memLp_two_iff_integrable_sq
    (continuous_eval_mvPolynomial_euclidean p).aestronglyMeasurable]
  convert integrable_eval_mvPolynomial_dirichletMeasure α (p ^ 2) using 1
  ext ζ; simp

/-- Linear map embedding `MvPolynomial V ℝ` into `bepL2 α` via evaluation on
`EuclideanSpace ℝ V`. -/
def polyToL2 {V : Type*} [Fintype V] (α : V → ℝ) :
    MvPolynomial V ℝ →ₗ[ℝ] bepL2 α where
  toFun p := (memLp_eval_mvPolynomial α p).toLp
    (fun ζ : EuclideanSpace ℝ V ↦ MvPolynomial.eval (ζ : V → ℝ) p)
  map_add' p q := by
    apply MeasureTheory.Lp.ext
    filter_upwards [(memLp_eval_mvPolynomial α (p + q)).coeFn_toLp,
      (memLp_eval_mvPolynomial α p).coeFn_toLp,
      (memLp_eval_mvPolynomial α q).coeFn_toLp,
      MeasureTheory.Lp.coeFn_add
        ((memLp_eval_mvPolynomial α p).toLp _)
        ((memLp_eval_mvPolynomial α q).toLp _)] with ζ hpq hp hq hadd
    rw [hpq, hadd, Pi.add_apply, hp, hq, map_add]
  map_smul' r p := by
    dsimp only [RingHom.id_apply]
    apply MeasureTheory.Lp.ext
    filter_upwards [(memLp_eval_mvPolynomial α (r • p)).coeFn_toLp,
      (memLp_eval_mvPolynomial α p).coeFn_toLp,
      MeasureTheory.Lp.coeFn_smul r ((memLp_eval_mvPolynomial α p).toLp _)] with ζ hrp hp hsmul
    rw [hrp, hsmul, Pi.smul_apply, hp, Algebra.smul_def, MvPolynomial.algebraMap_eq, map_mul,
      MvPolynomial.eval_C, smul_eq_mul]

/-- Definitional expansion of `polyToL2`. -/
theorem polyToL2_def {V : Type*} [Fintype V] (α : V → ℝ) :
    ⇑(polyToL2 α) = fun p ↦ (memLp_eval_mvPolynomial α p).toLp
      (fun ζ : EuclideanSpace ℝ V ↦ MvPolynomial.eval (ζ : V → ℝ) p) := by rfl

/-- Evaluation formula for `polyToL2`. -/
theorem polyToL2_apply {V : Type*} [Fintype V] (α : V → ℝ) (p : MvPolynomial V ℝ) :
    polyToL2 α p = (memLp_eval_mvPolynomial α p).toLp
      (fun ζ : EuclideanSpace ℝ V ↦ MvPolynomial.eval (ζ : V → ℝ) p) := by rfl

/-- Almost-everywhere evaluation representative of `polyToL2 α p`. -/
theorem coeFn_polyToL2 {V : Type*} [Fintype V] (α : V → ℝ) (p : MvPolynomial V ℝ) :
    (polyToL2 α p : EuclideanSpace ℝ V → ℝ) =ᵐ[TauCeti.Probability.dirichletMeasure α]
      fun ζ : EuclideanSpace ℝ V ↦ MvPolynomial.eval (ζ : V → ℝ) p :=
  (memLp_eval_mvPolynomial α p).coeFn_toLp

/-- Mapping a scalar constant polynomial `MvPolynomial.C r` under `polyToL2 α`. -/
theorem polyToL2_C {V : Type*} [Fintype V] (α : V → ℝ) (r : ℝ) :
    polyToL2 α (MvPolynomial.C r) = r • polyToL2 α 1 := by
  rw [← map_smul, Algebra.smul_def, MvPolynomial.algebraMap_eq, mul_one]

/-- Inner product of two polynomial classes in `bepL2 α` as a Dirichlet integral. -/
theorem inner_polyToL2 {V : Type*} [Fintype V] (α : V → ℝ) (p q : MvPolynomial V ℝ) :
    ⟪polyToL2 α p, polyToL2 α q⟫_ℝ =
      ∫ ζ : EuclideanSpace ℝ V,
        MvPolynomial.eval (ζ : V → ℝ) p * MvPolynomial.eval (ζ : V → ℝ) q
        ∂(TauCeti.Probability.dirichletMeasure α) := by
  rw [MeasureTheory.L2.inner_def]
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards [coeFn_polyToL2 α p, coeFn_polyToL2 α q] with ζ hp hq
  rw [hp, hq]
  simp [mul_comm]

/-- For positive site weights, `polyToL2 α p = 0` iff `p` vanishes everywhere on `simplexSet V`. -/
theorem polyToL2_eq_zero_iff_eq_zero_on_simplexSet {V : Type*} [Fintype V] {α : V → ℝ}
    (hα : ∀ x : V, 0 < α x) (p : MvPolynomial V ℝ) :
    polyToL2 α p = 0 ↔ ∀ ζ ∈ simplexSet V, MvPolynomial.eval (ζ : V → ℝ) p = 0 := by
  constructor
  · intro h0
    have hae : (fun ζ : EuclideanSpace ℝ V ↦ MvPolynomial.eval (ζ : V → ℝ) p) =ᵐ[
        TauCeti.Probability.dirichletMeasure α] 0 := by
      filter_upwards [(coeFn_polyToL2 α p).symm,
        h0 ▸ MeasureTheory.Lp.coeFn_zero ℝ 2 (TauCeti.Probability.dirichletMeasure α)] with ζ h1 h2
      exact h1.trans h2
    exact eval_eq_zero_on_simplexSet_of_ae_zero hα hae
  · intro hp
    apply MeasureTheory.Lp.ext
    filter_upwards [coeFn_polyToL2 α p,
      MeasureTheory.Lp.coeFn_zero ℝ 2 (TauCeti.Probability.dirichletMeasure α),
      ae_mem_simplexSet_dirichletMeasure α] with ζ h1 h2 hζ
    rw [h1, h2, Pi.zero_apply, hp ζ hζ]

/-- Two polynomials define the same class in `bepL2 α` iff they agree everywhere on
`simplexSet V`. -/
theorem polyToL2_eq_iff_eq_on_simplexSet {V : Type*} [Fintype V] {α : V → ℝ}
    (hα : ∀ x : V, 0 < α x) (p q : MvPolynomial V ℝ) :
    polyToL2 α p = polyToL2 α q ↔
      ∀ ζ ∈ simplexSet V, MvPolynomial.eval (ζ : V → ℝ) p = MvPolynomial.eval (ζ : V → ℝ) q := by
  rw [← sub_eq_zero, ← map_sub, polyToL2_eq_zero_iff_eq_zero_on_simplexSet hα]
  simp_rw [map_sub, sub_eq_zero]

/-- Constant-one vector $1 \in L^2(\Delta_V, \pi)$. -/
def constOneL2 {V : Type*} [Fintype V] (α : V → ℝ) : bepL2 α :=
  polyToL2 α 1

/-- Definitional expansion of `constOneL2`. -/
theorem constOneL2_def {V : Type*} [Fintype V] (α : V → ℝ) :
    constOneL2 α = polyToL2 α 1 := by rfl

/-- Evaluation of `constOneL2` as `polyToL2 α 1`. -/
theorem constOneL2_apply {V : Type*} [Fintype V] (α : V → ℝ) :
    constOneL2 α = polyToL2 α 1 := by rfl

/-- Almost-everywhere constant-one representative of `constOneL2 α`. -/
theorem coeFn_constOneL2 {V : Type*} [Fintype V] (α : V → ℝ) :
    (constOneL2 α : EuclideanSpace ℝ V → ℝ) =ᵐ[TauCeti.Probability.dirichletMeasure α]
      fun _ ↦ (1 : ℝ) := by
  rw [constOneL2_def]
  filter_upwards [coeFn_polyToL2 α 1] with ζ hζ
  simpa using hζ

/-- On a nonempty vertex set with positive site weights, `constOneL2 α` has unit $L^2$ norm. -/
theorem norm_constOneL2 {V : Type*} [Fintype V] [Nonempty V] {α : V → ℝ}
    (hα : ∀ x : V, 0 < α x) : ‖constOneL2 α‖ = 1 := by
  have : IsProbabilityMeasure (TauCeti.Probability.dirichletMeasure α) :=
    TauCeti.Probability.isProbabilityMeasure_dirichletMeasure hα
  have hsq : ‖constOneL2 α‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, constOneL2_def, inner_polyToL2]
    simp
  have hnn : 0 ≤ ‖constOneL2 α‖ := norm_nonneg _
  nlinarith

/-- On a nonempty vertex set with positive site weights, `constOneL2 α ≠ 0`. -/
theorem constOneL2_ne_zero {V : Type*} [Fintype V] [Nonempty V] {α : V → ℝ}
    (hα : ∀ x : V, 0 < α x) : constOneL2 α ≠ 0 := by
  intro h0
  have hn := norm_constOneL2 hα
  rw [h0, norm_zero] at hn
  norm_num at hn

/-- **Stone--Weierstrass density of polynomials in $L^2(\Delta_V, \pi)$.** The image of
`MvPolynomial V ℝ` under `polyToL2 α` is dense in `bepL2 α`. -/
theorem dense_range_polyToL2 {V : Type*} [Fintype V] (α : V → ℝ) :
    Dense (LinearMap.range (polyToL2 α) : Set (bepL2 α)) := by
  by_cases hvalid : Nonempty V ∧ ∀ x : V, 0 < α x
  · obtain ⟨hV, hα⟩ := hvalid
    let μ := TauCeti.Probability.dirichletMeasure α
    have : IsProbabilityMeasure μ := TauCeti.Probability.isProbabilityMeasure_dirichletMeasure hα
    rw [Metric.dense_iff]
    intro u ε hε
    have hdense_bcf := BoundedContinuousFunction.toLp_denseRange ℝ μ ℝ
      (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
    obtain ⟨_, ⟨g, rfl⟩, hg⟩ :=
      Metric.mem_closure_iff.mp (hdense_bcf u) (ε / 2) (half_pos hε)
    let Φ : MvPolynomial V ℝ →ₐ[ℝ] C(EuclideanSpace ℝ V, ℝ) :=
      { toFun := fun p ↦
          ⟨fun ζ ↦ MvPolynomial.eval (ζ : V → ℝ) p, continuous_eval_mvPolynomial_euclidean p⟩
        map_one' := by ext ζ; simp
        map_mul' := fun p q ↦ by ext ζ; simp
        map_zero' := by ext ζ; simp
        map_add' := fun p q ↦ by ext ζ; simp
        commutes' := fun r ↦ by ext ζ; simp [MvPolynomial.algebraMap_eq] }
    have hsep : Φ.range.SeparatesPoints := by
      intro ζ₁ ζ₂ hne
      have hne_fun : (ζ₁ : V → ℝ) ≠ (ζ₂ : V → ℝ) :=
        (EuclideanSpace.equiv V ℝ).injective.ne hne
      obtain ⟨x, hx⟩ := Function.ne_iff.mp hne_fun
      refine ⟨_, ⟨Φ (MvPolynomial.X x), ⟨MvPolynomial.X x, rfl⟩, rfl⟩, ?_⟩
      simpa [Φ] using hx
    obtain ⟨_, ⟨p, rfl⟩, hp⟩ :=
      ContinuousMap.exists_mem_subalgebra_near_continuous_of_isCompact_of_separatesPoints
        hsep g.toContinuousMap (isCompact_simplexSet V) (half_pos hε)
    let w : bepL2 α := polyToL2 α p - BoundedContinuousFunction.toLp 2 μ ℝ g
    have hae_bound : ∀ᵐ ζ ∂μ, ‖(w : EuclideanSpace ℝ V → ℝ) ζ‖ ≤ ε / 2 := by
      filter_upwards [ae_mem_simplexSet_dirichletMeasure α,
        MeasureTheory.Lp.coeFn_sub (polyToL2 α p) (BoundedContinuousFunction.toLp 2 μ ℝ g),
        coeFn_polyToL2 α p,
        BoundedContinuousFunction.coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℝ) g] with ζ hζ hsub hp0 hg0
      rw [hsub, Pi.sub_apply, hp0, hg0]
      exact (hp ζ hζ).le
    have heLp : eLpNorm (w : EuclideanSpace ℝ V → ℝ) 2 μ ≤ ENNReal.ofReal (ε / 2) := by
      calc eLpNorm (w : EuclideanSpace ℝ V → ℝ) 2 μ
          ≤ μ Set.univ ^ (2 : ℝ≥0∞).toReal⁻¹ * ENNReal.ofReal (ε / 2) :=
            MeasureTheory.eLpNorm_le_of_ae_bound (MeasureTheory.Lp.aestronglyMeasurable w) hae_bound
        _ = ENNReal.ofReal (ε / 2) := by simp
    have hw_norm : ‖w‖ ≤ ε / 2 := by
      rw [MeasureTheory.Lp.norm_def]
      calc (eLpNorm (w : EuclideanSpace ℝ V → ℝ) 2 μ).toReal
          ≤ (ENNReal.ofReal (ε / 2)).toReal :=
            ENNReal.toReal_mono ENNReal.ofReal_ne_top heLp
        _ = ε / 2 := ENNReal.toReal_ofReal (half_pos hε).le
    refine ⟨polyToL2 α p, ?_, ⟨p, rfl⟩⟩
    rw [Metric.mem_ball, dist_comm]
    calc dist u (polyToL2 α p)
        ≤ dist u (BoundedContinuousFunction.toLp 2 μ ℝ g) +
            dist (BoundedContinuousFunction.toLp 2 μ ℝ g) (polyToL2 α p) := dist_triangle _ _ _
      _ = dist u (BoundedContinuousFunction.toLp 2 μ ℝ g) + ‖w‖ := by
            rw [dist_comm (BoundedContinuousFunction.toLp 2 μ ℝ g), dist_eq_norm (polyToL2 α p)]
      _ < ε / 2 + ε / 2 := add_lt_add_of_lt_of_le hg hw_norm
      _ = ε := add_halves ε
  · have := subsingleton_bepL2_of_invalid hvalid
    intro u
    exact subset_closure ⟨0, Subsingleton.elim _ _⟩

end PolynomialDensity

/-! ### 2. Polynomial operator, degree subspaces, eigenbasis, and essential self-adjointness -/

section SpectralResolution

/-- Well-definedness of `bepPolyOp` on $L^2(\Delta_V, \pi)$ equivalence classes of polynomials. -/
theorem polyToL2_bepPolyOp_congr {V : Type*} [Fintype V] (c : V → V → ℝ) (α : V → ℝ)
    {p q : MvPolynomial V ℝ} (hpq : polyToL2 α p = polyToL2 α q) :
    polyToL2 α (bepPolyOp c α p) = polyToL2 α (bepPolyOp c α q) := by
  by_cases hvalid : Nonempty V ∧ ∀ x : V, 0 < α x
  · obtain ⟨hV, hα⟩ := hvalid
    rw [← sub_eq_zero, ← map_sub, ← map_sub, polyToL2_eq_zero_iff_eq_zero_on_simplexSet hα]
    have hae : (fun ζ : EuclideanSpace ℝ V ↦ MvPolynomial.eval (ζ : V → ℝ) (p - q)) =ᵐ[
        TauCeti.Probability.dirichletMeasure α] 0 := by
      have h0 : polyToL2 α (p - q) = 0 := by rw [map_sub, sub_eq_zero]; exact hpq
      filter_upwards [(coeFn_polyToL2 α (p - q)).symm,
        h0 ▸ MeasureTheory.Lp.coeFn_zero ℝ 2 (TauCeti.Probability.dirichletMeasure α)] with ζ h1 h2
      exact h1.trans h2
    exact bepPolyOp_eq_zero_on_simplexSet_of_ae_zero c hα hae
  · have := subsingleton_bepL2_of_invalid hvalid
    exact Subsingleton.elim _ _

/-- Underlying linear map on `LinearMap.range (polyToL2 α)` representing $-\mathcal{L}$ on
polynomials. -/
def bepNegPolyLinearMap {V : Type*} [Fintype V] (c : V → V → ℝ) (α : V → ℝ) :
    LinearMap.range (polyToL2 α) →ₗ[ℝ] bepL2 α where
  toFun u := polyToL2 α (-bepPolyOp c α (Classical.choose u.2))
  map_add' u v := by
    have hu := Classical.choose_spec u.2
    have hv := Classical.choose_spec v.2
    have huv : polyToL2 α (Classical.choose (u + v).2) =
        polyToL2 α (Classical.choose u.2 + Classical.choose v.2) := by
      rw [Classical.choose_spec (u + v).2, map_add, hu, hv]; rfl
    have hcong := polyToL2_bepPolyOp_congr c α huv
    rw [LinearMap.map_add, LinearMap.map_add] at hcong
    rw [LinearMap.map_neg, LinearMap.map_neg, LinearMap.map_neg, hcong, neg_add]
  map_smul' r u := by
    have hu := Classical.choose_spec u.2
    have hru : polyToL2 α (Classical.choose (r • u).2) =
        polyToL2 α (r • Classical.choose u.2) := by
      rw [Classical.choose_spec (r • u).2, map_smul, hu]; rfl
    have hcong := polyToL2_bepPolyOp_congr c α hru
    rw [LinearMap.map_smul, LinearMap.map_smul] at hcong
    simp only [RingHom.id_apply, LinearMap.map_neg, smul_neg]
    rw [hcong]

/-- Definitional expansion of `bepNegPolyLinearMap`. -/
theorem bepNegPolyLinearMap_def {V : Type*} [Fintype V] (c : V → V → ℝ) (α : V → ℝ)
    (u : LinearMap.range (polyToL2 α)) :
    bepNegPolyLinearMap c α u = polyToL2 α (-bepPolyOp c α (Classical.choose u.2)) := by rfl

/-- Symmetric unbounded operator $-\mathcal{L}$ defined on the dense polynomial domain
`LinearMap.range (polyToL2 α)` inside `bepL2 α`. -/
@[expose] def bepNegPolyPMap {V : Type*} [Fintype V] (c : V → V → ℝ) (α : V → ℝ) :
    bepL2 α →ₗ.[ℝ] bepL2 α where
  domain := LinearMap.range (polyToL2 α)
  toFun := bepNegPolyLinearMap c α

/-- Domain of `bepNegPolyPMap c α` is `LinearMap.range (polyToL2 α)`. -/
@[simp]
theorem bepNegPolyPMap_domain {V : Type*} [Fintype V] (c : V → V → ℝ) (α : V → ℝ) :
    (bepNegPolyPMap c α).domain = LinearMap.range (polyToL2 α) := by rfl

/-- Definitional characterization of `bepNegPolyPMap`. -/
theorem bepNegPolyPMap_def {V : Type*} [Fintype V] (c : V → V → ℝ) (α : V → ℝ) :
    bepNegPolyPMap c α = ⟨LinearMap.range (polyToL2 α), bepNegPolyLinearMap c α⟩ := by rfl

/-- Evaluation of `bepNegPolyPMap` on any polynomial representative `polyToL2 α p = u`. -/
theorem bepNegPolyPMap_apply_of_eq {V : Type*} [Fintype V] (c : V → V → ℝ) (α : V → ℝ)
    {u : (bepNegPolyPMap c α).domain} {p : MvPolynomial V ℝ} (hp : polyToL2 α p = (u : bepL2 α)) :
    bepNegPolyPMap c α u = polyToL2 α (-bepPolyOp c α p) := by
  change bepNegPolyLinearMap c α ⟨(u : bepL2 α), u.2⟩ = _
  rw [bepNegPolyLinearMap_def, map_neg, map_neg]
  exact congrArg Neg.neg
    (polyToL2_bepPolyOp_congr c α ((Classical.choose_spec u.2).trans hp.symm))

/-- Action of `bepNegPolyPMap` on `polyToL2 α p`. -/
@[simp]
theorem bepNegPolyPMap_apply_polyToL2 {V : Type*} [Fintype V] (c : V → V → ℝ) (α : V → ℝ)
    (p : MvPolynomial V ℝ) :
    bepNegPolyPMap c α ⟨polyToL2 α p, ⟨p, rfl⟩⟩ = polyToL2 α (-bepPolyOp c α p) :=
  bepNegPolyPMap_apply_of_eq c α rfl

/-- The domain of `bepNegPolyPMap c α` is dense in `bepL2 α`. -/
theorem dense_bepNegPolyPMap_domain {V : Type*} [Fintype V] (c : V → V → ℝ) (α : V → ℝ) :
    Dense ((bepNegPolyPMap c α).domain : Set (bepL2 α)) :=
  dense_range_polyToL2 α

/-- Formal self-adjointness (symmetry) of `bepNegPolyPMap c α` for positive site weights. -/
theorem bepNegPolyPMap_isFormalAdjoint {V : Type*} [Fintype V] (c : V → V → ℝ) {α : V → ℝ}
    (hα : ∀ x : V, 0 < α x) :
    (bepNegPolyPMap c α).IsFormalAdjoint (bepNegPolyPMap c α) := by
  intro u v
  obtain ⟨p, hp⟩ := u.2
  obtain ⟨q, hq⟩ := v.2
  rw [bepNegPolyPMap_apply_of_eq c α hp, bepNegPolyPMap_apply_of_eq c α hq, ← hp, ← hq,
    map_neg, map_neg, inner_neg_left, inner_neg_right, neg_inj, inner_polyToL2, inner_polyToL2]
  exact (integral_eval_mul_bepPolyOp_comm hα c p q).symm

/-- Nonnegativity of `bepNegPolyPMap c α` for nonnegative edge weights and positive site weights. -/
theorem bepNegPolyPMap_isNonnegative {V : Type*} [Fintype V] {c : V → V → ℝ} {α : V → ℝ}
    (hc : ∀ x y : V, 0 ≤ c x y) (hα : ∀ x : V, 0 < α x) :
    (bepNegPolyPMap c α).IsNonnegative := by
  rw [LinearPMap.isNonnegative_iff_real]
  intro u
  obtain ⟨p, hp⟩ := u.2
  rw [bepNegPolyPMap_apply_of_eq c α hp, ← hp, inner_polyToL2]
  simpa only [map_neg] using integral_eval_mul_neg_bepPolyOp_nonneg hc hα p

/-- Submodule of `bepL2 α` consisting of polynomial classes of total degree at most `k`. -/
def polyDegSubmodule {V : Type*} [Fintype V] (α : V → ℝ) (k : ℕ) :
    Submodule ℝ (bepL2 α) where
  carrier := {u : bepL2 α | ∃ p : MvPolynomial V ℝ, p.totalDegree ≤ k ∧ polyToL2 α p = u}
  zero_mem' := ⟨0, by simp, map_zero _⟩
  add_mem' := by
    rintro _ _ ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩
    exact ⟨p + q, (MvPolynomial.totalDegree_add p q).trans (max_le hp hq),
      map_add (polyToL2 α) p q⟩
  smul_mem' := by
    rintro r _ ⟨p, hp, rfl⟩
    exact ⟨r • p, (MvPolynomial.totalDegree_smul_le r p).trans hp,
      map_smul (polyToL2 α) r p⟩

/-- Definitional expansion of the carrier of `polyDegSubmodule`. -/
theorem polyDegSubmodule_def {V : Type*} [Fintype V] (α : V → ℝ) (k : ℕ) :
    (polyDegSubmodule α k : Set (bepL2 α)) =
      {u : bepL2 α | ∃ p : MvPolynomial V ℝ, p.totalDegree ≤ k ∧ polyToL2 α p = u} := by rfl

/-- Membership characterization for `polyDegSubmodule α k`. -/
@[simp]
theorem mem_polyDegSubmodule_iff {V : Type*} [Fintype V] (α : V → ℝ) (k : ℕ) {u : bepL2 α} :
    u ∈ polyDegSubmodule α k ↔
      ∃ p : MvPolynomial V ℝ, p.totalDegree ≤ k ∧ polyToL2 α p = u := by rfl

/-- Monotonicity of `polyDegSubmodule α` in the degree bound. -/
theorem polyDegSubmodule_mono {V : Type*} [Fintype V] (α : V → ℝ) {k m : ℕ} (hkm : k ≤ m) :
    polyDegSubmodule α k ≤ polyDegSubmodule α m := by
  rintro _ ⟨p, hp, rfl⟩
  exact ⟨p, hp.trans hkm, rfl⟩

/-- Every `polyDegSubmodule α k` lies inside `LinearMap.range (polyToL2 α)`. -/
theorem polyDegSubmodule_le_range {V : Type*} [Fintype V] (α : V → ℝ) (k : ℕ) :
    polyDegSubmodule α k ≤ LinearMap.range (polyToL2 α) := by
  rintro _ ⟨p, _, rfl⟩
  exact ⟨p, rfl⟩

/-- The supremum of `polyDegSubmodule α k` over all `k : ℕ` equals `LinearMap.range (polyToL2 α)`.
-/
theorem iSup_polyDegSubmodule {V : Type*} [Fintype V] (α : V → ℝ) :
    (⨆ k : ℕ, polyDegSubmodule α k) = LinearMap.range (polyToL2 α) := by
  refine le_antisymm (iSup_le (polyDegSubmodule_le_range α)) ?_
  rintro _ ⟨p, rfl⟩
  exact le_iSup (polyDegSubmodule α) p.totalDegree ⟨p, le_rfl, rfl⟩

/-- Degree-zero polynomial submodule equals the span of `constOneL2 α`. -/
theorem polyDegSubmodule_zero_eq_span {V : Type*} [Fintype V] (α : V → ℝ) :
    polyDegSubmodule α 0 = Submodule.span ℝ {constOneL2 α} := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨p, hp, rfl⟩
    have hp0 : p = MvPolynomial.C (p.coeff 0) :=
      MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.le_zero.mp hp)
    rw [hp0, polyToL2_C, ← constOneL2_def]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  · rw [Submodule.span_singleton_le_iff_mem]
    exact ⟨1, by simp, constOneL2_def α ▸ rfl⟩

/-- Every bounded-degree polynomial subspace `polyDegSubmodule α k` is finite-dimensional. -/
theorem finiteDimensional_polyDegSubmodule {V : Type*} [Fintype V] (α : V → ℝ) (k : ℕ) :
    FiniteDimensional ℝ (polyDegSubmodule α k) := by
  let finMonomial : (V → Fin (k + 1)) → bepL2 α := fun f ↦
    polyToL2 α (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (fun x ↦ (f x : ℕ))) 1)
  have hfin : FiniteDimensional ℝ (Submodule.span ℝ (Set.range finMonomial)) :=
    FiniteDimensional.span_of_finite ℝ (Set.finite_range finMonomial)
  refine Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℝ (Set.range finMonomial)) ?_
  rintro _ ⟨p, hp, rfl⟩
  rw [← p.support_sum_monomial_coeff, map_sum]
  refine Submodule.sum_mem _ fun d hd ↦ ?_
  have hd_le (x : V) : d x < k + 1 := by
    have h1 : d x ≤ d.sum (fun _ e ↦ e) := by
      by_cases hx : x ∈ d.support
      · exact Finset.single_le_sum (f := fun z ↦ d z) (fun _ _ ↦ Nat.zero_le _) hx
      · simp [Finsupp.notMem_support_iff.mp hx]
    exact Nat.lt_succ_of_le (h1.trans ((MvPolynomial.le_totalDegree hd).trans hp))
  let f : V → Fin (k + 1) := fun x ↦ ⟨d x, hd_le x⟩
  have hdf : Finsupp.equivFunOnFinite.symm (fun x ↦ (f x : ℕ)) = d := by ext x; rfl
  have hmon : polyToL2 α (MvPolynomial.monomial d (p.coeff d)) = (p.coeff d) • finMonomial f := by
    dsimp only [finMonomial]
    rw [hdf, ← map_smul, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [hmon]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨f, rfl⟩)

/-- Finite-dimensionality instance for `polyDegSubmodule α k`. -/
public instance instFiniteDimensionalPolyDegSubmodule {V : Type*} [Fintype V] (α : V → ℝ)
    (k : ℕ) : FiniteDimensional ℝ (polyDegSubmodule α k) :=
  finiteDimensional_polyDegSubmodule α k

/-- `bepNegPolyPMap c α` leaves each degree filtration subspace `polyDegSubmodule α k` invariant. -/
theorem bepNegPolyPMap_isInvariant_polyDegSubmodule {V : Type*} [Fintype V] (c : V → V → ℝ)
    (α : V → ℝ) (k : ℕ) :
    (bepNegPolyPMap c α).IsInvariant (polyDegSubmodule α k) := by
  rw [LinearPMap.isInvariant_iff]
  rintro u ⟨p, hp, hpu⟩
  rw [bepNegPolyPMap_apply_of_eq c α hpu]
  refine ⟨-bepPolyOp c α p, ?_, rfl⟩
  have hsupp : (-bepPolyOp c α p).support = (bepPolyOp c α p).support := by ext m; simp
  have hneg : (-bepPolyOp c α p).totalDegree = (bepPolyOp c α p).totalDegree := by
    simp only [MvPolynomial.totalDegree, hsupp]
  exact hneg.le.trans ((totalDegree_bepPolyOp_le c α p).trans hp)

/-- Orthogonal polynomial degree pieces in `bepL2 α`: degree `0` at `k = 0`, and
`polyDegSubmodule α (k + 1) ⊓ (polyDegSubmodule α k)ᗮ` at degree `k + 1`. -/
def bepOrthPiece {V : Type*} [Fintype V] (α : V → ℝ) : ℕ → Submodule ℝ (bepL2 α)
  | 0 => polyDegSubmodule α 0
  | k + 1 => polyDegSubmodule α (k + 1) ⊓ (polyDegSubmodule α k)ᗮ

/-- Definitional expansion of `bepOrthPiece`. -/
theorem bepOrthPiece_def {V : Type*} [Fintype V] (α : V → ℝ) :
    bepOrthPiece α = fun
      | 0 => polyDegSubmodule α 0
      | k + 1 => polyDegSubmodule α (k + 1) ⊓ (polyDegSubmodule α k)ᗮ := by
  ext (_ | k) u <;> rfl

/-- Evaluation of `bepOrthPiece` at `k = 0`. -/
@[simp]
theorem bepOrthPiece_zero {V : Type*} [Fintype V] (α : V → ℝ) :
    bepOrthPiece α 0 = polyDegSubmodule α 0 := by rfl

/-- Evaluation of `bepOrthPiece` at `k + 1`. -/
@[simp]
theorem bepOrthPiece_succ {V : Type*} [Fintype V] (α : V → ℝ) (k : ℕ) :
    bepOrthPiece α (k + 1) = polyDegSubmodule α (k + 1) ⊓ (polyDegSubmodule α k)ᗮ := by rfl

/-- Each `bepOrthPiece α k` is contained in `polyDegSubmodule α k`. -/
theorem bepOrthPiece_le_polyDegSubmodule {V : Type*} [Fintype V] (α : V → ℝ) (k : ℕ) :
    bepOrthPiece α k ≤ polyDegSubmodule α k := by
  cases k with
  | zero => exact le_rfl
  | succ k => exact inf_le_left

/-- For `1 ≤ k`, `bepOrthPiece α k` is orthogonal to `polyDegSubmodule α 0`. -/
theorem bepOrthPiece_le_orthogonal_zero {V : Type*} [Fintype V] (α : V → ℝ) {k : ℕ}
    (hk : 1 ≤ k) : bepOrthPiece α k ≤ (polyDegSubmodule α 0)ᗮ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_comm 1 m, bepOrthPiece_succ]
  exact inf_le_right.trans (Submodule.orthogonal_le (polyDegSubmodule_mono α (Nat.zero_le m)))

/-- Every `bepOrthPiece α k` is finite-dimensional. -/
public instance instFiniteDimensionalBepOrthPiece {V : Type*} [Fintype V] (α : V → ℝ) (k : ℕ) :
    FiniteDimensional ℝ (bepOrthPiece α k) :=
  Submodule.finiteDimensional_of_le (bepOrthPiece_le_polyDegSubmodule α k)

/-- Every `bepOrthPiece α k` lies inside the domain of `bepNegPolyPMap c α`. -/
theorem bepOrthPiece_le_domain {V : Type*} [Fintype V] (c : V → V → ℝ) (α : V → ℝ) (k : ℕ) :
    bepOrthPiece α k ≤ (bepNegPolyPMap c α).domain :=
  (bepOrthPiece_le_polyDegSubmodule α k).trans (polyDegSubmodule_le_range α k)

/-- The subspaces `bepOrthPiece α k` form a mutually orthogonal family in `bepL2 α`. -/
theorem orthogonalFamily_bepOrthPiece {V : Type*} [Fintype V] (α : V → ℝ) :
    OrthogonalFamily ℝ (fun k : ℕ ↦ bepOrthPiece α k) (fun k ↦ (bepOrthPiece α k).subtypeₗᵢ) := by
  have hlt : ∀ {i j : ℕ}, i < j → ∀ x ∈ bepOrthPiece α i, ∀ y ∈ bepOrthPiece α j,
      ⟪x, y⟫_ℝ = 0 := by
    intro i j hij x hx y hy
    obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
    have him : i ≤ m := by omega
    have hx_deg : x ∈ polyDegSubmodule α m :=
      polyDegSubmodule_mono α him (bepOrthPiece_le_polyDegSubmodule α i hx)
    have hy_orth : y ∈ (polyDegSubmodule α m)ᗮ := (bepOrthPiece_succ α m ▸ hy).2
    exact (Submodule.mem_orthogonal (polyDegSubmodule α m) y).mp hy_orth x hx_deg
  intro i j hij x y
  simp only [Submodule.coe_subtypeₗᵢ]
  rcases lt_trichotomy i j with h1 | rfl | h2
  · exact hlt h1 x.1 x.2 y.1 y.2
  · exact (hij rfl).elim
  · rw [real_inner_comm]
    exact hlt h2 y.1 y.2 x.1 x.2

/-- Under positive site weights, `bepNegPolyPMap c α` leaves each `bepOrthPiece α k` invariant. -/
theorem bepNegPolyPMap_isInvariant_bepOrthPiece {V : Type*} [Fintype V] (c : V → V → ℝ)
    {α : V → ℝ} (hα : ∀ x : V, 0 < α x) (k : ℕ) :
    (bepNegPolyPMap c α).IsInvariant (bepOrthPiece α k) := by
  cases k with
  | zero => exact bepNegPolyPMap_isInvariant_polyDegSubmodule c α 0
  | succ k =>
    rw [bepOrthPiece_succ, LinearPMap.isInvariant_iff]
    rintro u ⟨hu_deg, hu_orth⟩
    refine ⟨(bepNegPolyPMap_isInvariant_polyDegSubmodule c α (k + 1)).apply_mem u hu_deg,
      (Submodule.mem_orthogonal (polyDegSubmodule α k) (bepNegPolyPMap c α u)).mpr ?_⟩
    intro v hv
    let vDom : (bepNegPolyPMap c α).domain := ⟨v, polyDegSubmodule_le_range α k hv⟩
    have hsym := bepNegPolyPMap_isFormalAdjoint c hα vDom u
    have hv_img : bepNegPolyPMap c α vDom ∈ polyDegSubmodule α k :=
      (bepNegPolyPMap_isInvariant_polyDegSubmodule c α k).apply_mem vDom hv
    calc ⟪v, bepNegPolyPMap c α u⟫_ℝ
        = ⟪bepNegPolyPMap c α vDom, (u : bepL2 α)⟫_ℝ := hsym.symm
      _ = 0 := (Submodule.mem_orthogonal (polyDegSubmodule α k) (u : bepL2 α)).mp hu_orth _ hv_img

/-- The supremum of all orthogonal pieces `bepOrthPiece α k` equals `LinearMap.range (polyToL2 α)`.
-/
theorem iSup_bepOrthPiece_eq_range {V : Type*} [Fintype V] (α : V → ℝ) :
    (⨆ k : ℕ, bepOrthPiece α k) = LinearMap.range (polyToL2 α) := by
  refine le_antisymm
    (iSup_le fun k ↦ (bepOrthPiece_le_polyDegSubmodule α k).trans (polyDegSubmodule_le_range α k))
    ?_
  rw [← iSup_polyDegSubmodule α]
  refine iSup_le fun k ↦ ?_
  induction k with
  | zero => exact le_iSup (bepOrthPiece α) 0
  | succ k ih =>
    have hproj := Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection
      (polyDegSubmodule_mono α (Nat.le_succ k))
    rw [← hproj, inf_comm, ← bepOrthPiece_succ]
    exact sup_le ih (le_iSup (bepOrthPiece α) (k + 1))

/-- The orthogonal complement of `⨆ k, bepOrthPiece α k` in `bepL2 α` is trivial. -/
theorem orthogonal_iSup_bepOrthPiece_eq_bot {V : Type*} [Fintype V] (α : V → ℝ) :
    (⨆ k : ℕ, bepOrthPiece α k)ᗮ = ⊥ := by
  rw [iSup_bepOrthPiece_eq_range, Submodule.eq_bot_iff]
  intro x hx
  refine (dense_range_polyToL2 α).eq_of_inner_left ℝ fun u hu ↦ ?_
  rw [inner_zero_left, real_inner_comm]
  exact (Submodule.mem_orthogonal (LinearMap.range (polyToL2 α)) x).mp hx u hu

/-- Degree-graded index type `Σ k : ℕ, Fin (finrank ℝ (bepOrthPiece α k))` for the polynomial
orthonormal eigenbasis of `bepL2 α`. -/
abbrev BepEigenIndex {V : Type*} [Fintype V] (α : V → ℝ) : Type :=
  Σ k : ℕ, Fin (Module.finrank ℝ (bepOrthPiece α k))

/-- Definitional expansion of `BepEigenIndex`. -/
theorem BepEigenIndex_def {V : Type*} [Fintype V] (α : V → ℝ) :
    BepEigenIndex α = Σ k : ℕ, Fin (Module.finrank ℝ (bepOrthPiece α k)) := by rfl

private theorem exists_sigma_hilbertBasis_of_orthogonalFamily {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {A : E →ₗ.[ℝ] E} (hA : A.IsFormalAdjoint A) (W : ℕ → Submodule ℝ E)
    [∀ k, FiniteDimensional ℝ (W k)]
    (hW : OrthogonalFamily ℝ (fun k ↦ W k) fun k ↦ (W k).subtypeₗᵢ)
    (hdom : ∀ k, W k ≤ A.domain) (hinv : ∀ k, A.IsInvariant (W k))
    (hspan : (⨆ k, W k)ᗮ = ⊥) :
    ∃ (b : HilbertBasis (Σ k : ℕ, Fin (Module.finrank ℝ (W k))) ℝ E)
      (lam : (Σ k : ℕ, Fin (Module.finrank ℝ (W k))) → ℝ),
      ∀ p, b p ∈ W p.1 ∧ ∃ hp : b p ∈ A.domain, A ⟨b p, hp⟩ = lam p • b p := by
  let T (k : ℕ) : W k →ₗ[ℝ] W k :=
    (A.toFun ∘ₗ Submodule.inclusion (hdom k)).codRestrict (W k) fun x ↦ (hinv k).apply_mem _ x.2
  have hT_apply (k : ℕ) (x : W k) : (T k x : E) = A ⟨x, hdom k x.2⟩ := rfl
  have hT (k : ℕ) : (T k).IsSymmetric := fun x y ↦ by
    rw [Submodule.coe_inner, Submodule.coe_inner, hT_apply, hT_apply]
    exact hA ⟨x, hdom k x.2⟩ ⟨y, hdom k y.2⟩
  let bPiece (k : ℕ) : OrthonormalBasis (Fin (Module.finrank ℝ (W k))) ℝ (W k) :=
    (hT k).eigenvectorBasis rfl
  let v : (Σ k : ℕ, Fin (Module.finrank ℝ (W k))) → E :=
    fun p ↦ (W p.1).subtypeₗᵢ (bPiece p.1 p.2)
  have hv : Orthonormal ℝ v :=
    hW.orthonormal_sigma_orthonormal fun k ↦ (bPiece k).orthonormal
  have hsp : (Submodule.span ℝ (Set.range v))ᗮ = ⊥ := by
    refine eq_bot_iff.mpr ((Submodule.orthogonal_le (iSup_le fun k y hy ↦ ?_)).trans hspan.le)
    have hy' : ∑ j, (bPiece k).repr ⟨y, hy⟩ j • v ⟨k, j⟩ = y := by
      simpa [v] using congrArg Subtype.val ((bPiece k).sum_repr ⟨y, hy⟩)
    rw [← hy']
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨k, j⟩, rfl⟩)
  refine ⟨HilbertBasis.mkOfOrthogonalEqBot hv hsp, fun p ↦ (hT p.1).eigenvalues rfl p.2, ?_⟩
  rw [HilbertBasis.coe_mkOfOrthogonalEqBot]
  intro p
  refine ⟨(bPiece p.1 p.2).2, hdom p.1 (bPiece p.1 p.2).2, ?_⟩
  have h := congrArg Subtype.val ((hT p.1).apply_eigenvectorBasis rfl p.2)
  rw [hT_apply] at h
  simpa [v, bPiece] using h

/-- **Degree-graded polynomial Hilbert eigenbasis of $-\mathcal{L}$.** For positive site weights,
`bepL2 α` admits an orthonormal `HilbertBasis` indexed by `BepEigenIndex α` such that each basis
element `b p` belongs to `bepOrthPiece α p.1` and is an eigenvector of `bepNegPolyPMap c α` with
real eigenvalue `lam p`. -/
theorem exists_degree_hilbertBasis_bepNegPolyPMap {V : Type*} [Fintype V] (c : V → V → ℝ)
    {α : V → ℝ} (hα : ∀ x : V, 0 < α x) :
    ∃ (b : HilbertBasis (BepEigenIndex α) ℝ (bepL2 α)) (lam : BepEigenIndex α → ℝ),
      ∀ p : BepEigenIndex α,
        b p ∈ bepOrthPiece α p.1 ∧
          ∃ hp : b p ∈ (bepNegPolyPMap c α).domain,
            bepNegPolyPMap c α ⟨b p, hp⟩ = lam p • b p :=
  exists_sigma_hilbertBasis_of_orthogonalFamily (bepNegPolyPMap_isFormalAdjoint c hα)
    (bepOrthPiece α) (orthogonalFamily_bepOrthPiece α) (bepOrthPiece_le_domain c α)
    (bepNegPolyPMap_isInvariant_bepOrthPiece c hα) (orthogonal_iSup_bepOrthPiece_eq_bot α)

/-- Pure-point orthonormal eigenbasis of `bepNegPolyPMap c α` via
`LinearPMap.IsFormalAdjoint.exists_hilbertBasis_forall_apply_eq_smul_of_orthogonalFamily`. -/
theorem exists_hilbertBasis_bepNegPolyPMap {V : Type*} [Fintype V] (c : V → V → ℝ) {α : V → ℝ}
    (hα : ∀ x : V, 0 < α x) :
    ∃ (κ : Type) (b : HilbertBasis κ ℝ (bepL2 α)) (lam : κ → ℝ),
      ∀ p : κ, ∃ hp : b p ∈ (bepNegPolyPMap c α).domain,
        bepNegPolyPMap c α ⟨b p, hp⟩ = lam p • b p :=
  (bepNegPolyPMap_isFormalAdjoint c hα).exists_hilbertBasis_forall_apply_eq_smul_of_orthogonalFamily
    (bepOrthPiece α) (orthogonalFamily_bepOrthPiece α) (bepOrthPiece_le_domain c α)
    (bepNegPolyPMap_isInvariant_bepOrthPiece c hα) (orthogonal_iSup_bepOrthPiece_eq_bot α)

/-- **Essential self-adjointness of the BEP polynomial core.** For positive site weights,
`bepNegPolyPMap c α` is essentially self-adjoint on `bepL2 α`. -/
theorem isEssentiallySelfAdjoint_bepNegPolyPMap {V : Type*} [Fintype V] (c : V → V → ℝ)
    {α : V → ℝ} (hα : ∀ x : V, 0 < α x) :
    (bepNegPolyPMap c α).IsEssentiallySelfAdjoint := by
  have hdense : Dense ((bepNegPolyPMap c α).domain : Set (bepL2 α)) :=
    dense_bepNegPolyPMap_domain c α
  have hsym : (bepNegPolyPMap c α).IsFormalAdjoint (bepNegPolyPMap c α) :=
    bepNegPolyPMap_isFormalAdjoint c hα
  have hc : (bepNegPolyPMap c α).IsClosable := hsym.isClosable hdense
  rw [LinearPMap.isEssentiallySelfAdjoint_iff_closure_eq_adjoint hdense hsym]
  refine le_antisymm ?_ ?_
  · calc (bepNegPolyPMap c α).closure
        ≤ ((bepNegPolyPMap c α).closure)† :=
          hsym.closure.le_adjoint (LinearPMap.dense_closure_domain hdense)
      _ = (bepNegPolyPMap c α)† := hc.adjoint_closure hdense
  · obtain ⟨κ, b, lam, hev⟩ := exists_hilbertBasis_bepNegPolyPMap c hα
    choose hp hTp using hev
    have hmem_cl : ∀ u : (bepNegPolyPMap c α)†.domain,
        ((u : bepL2 α), (bepNegPolyPMap c α)† u) ∈ (bepNegPolyPMap c α).closure.graph := by
      intro u
      have hadj (p : κ) : ⟪(bepNegPolyPMap c α)† u, b p⟫_ℝ =
          ⟪(u : bepL2 α), bepNegPolyPMap c α ⟨b p, hp p⟩⟫_ℝ :=
        LinearPMap.adjoint_isFormalAdjoint hdense u ⟨b p, hp p⟩
      have hcoeff (p : κ) : b.repr ((bepNegPolyPMap c α)† u) p =
          b.repr (u : bepL2 α) p * lam p := by
        rw [b.repr_apply_apply, b.repr_apply_apply, real_inner_comm _ (b p), hadj p, hTp p,
          inner_smul_right, real_inner_comm _ (u : bepL2 α), mul_comm]
      let F : Finset κ → bepL2 α × bepL2 α := fun s ↦
        (∑ p ∈ s, b.repr (u : bepL2 α) p • b p,
          ∑ p ∈ s, b.repr ((bepNegPolyPMap c α)† u) p • b p)
      have hF_tendsto : Filter.Tendsto F Filter.atTop
          (𝓝 ((u : bepL2 α), (bepNegPolyPMap c α)† u)) :=
        (b.hasSum_repr (u : bepL2 α)).prodMk_nhds (b.hasSum_repr ((bepNegPolyPMap c α)† u))
      have hF_mem (s : Finset κ) :
          F s ∈ ((bepNegPolyPMap c α).graph : Set (bepL2 α × bepL2 α)) := by
        have hsum : ∑ p ∈ s, b.repr (u : bepL2 α) p •
            ((b p, bepNegPolyPMap c α ⟨b p, hp p⟩) : bepL2 α × bepL2 α) ∈
            (bepNegPolyPMap c α).graph :=
          Submodule.sum_mem _ fun p _ ↦
            Submodule.smul_mem _ _ ((bepNegPolyPMap c α).mem_graph ⟨b p, hp p⟩)
        have hF_eq : F s = ∑ p ∈ s, b.repr (u : bepL2 α) p •
            ((b p, bepNegPolyPMap c α ⟨b p, hp p⟩) : bepL2 α × bepL2 α) := by
          refine Prod.ext (by simp [F, Prod.fst_sum]) ?_
          simp only [Prod.snd_sum, Prod.smul_snd, F]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [hTp p, smul_smul, hcoeff p]
        rw [SetLike.mem_coe, hF_eq]
        exact hsum
      have hcl : ((u : bepL2 α), (bepNegPolyPMap c α)† u) ∈
          _root_.closure ((bepNegPolyPMap c α).graph : Set (bepL2 α × bepL2 α)) :=
        mem_closure_of_tendsto hF_tendsto (Filter.Eventually.of_forall hF_mem)
      rwa [← Submodule.topologicalClosure_coe, hc.graph_closure_eq_closure_graph] at hcl
    refine ⟨fun u hu ↦ ?_, fun x y hxy ↦ ?_⟩
    · obtain ⟨z, hz, _⟩ := (bepNegPolyPMap c α).closure.mem_graph_iff.mp (hmem_cl ⟨u, hu⟩)
      dsimp only at hz
      rw [← hz]
      exact z.2
    · obtain ⟨z, hz1, hz2⟩ := (bepNegPolyPMap c α).closure.mem_graph_iff.mp (hmem_cl x)
      dsimp only at hz1 hz2
      have hyz : y = z := Subtype.ext (hxy.symm.trans hz1.symm)
      exact hz2.symm.trans (congrArg (bepNegPolyPMap c α).closure hyz.symm)

/-- Self-adjoint nonnegative $L^2(\Delta_V, \pi)$ operator $-\mathcal{L}$, defined as the operator
closure of `bepNegPolyPMap c α`. -/
@[expose] def bepNegL2Op {V : Type*} [Fintype V] (c : V → V → ℝ) (α : V → ℝ) :
    bepL2 α →ₗ.[ℝ] bepL2 α :=
  (bepNegPolyPMap c α).closure

/-- Definitional expansion of `bepNegL2Op`. -/
theorem bepNegL2Op_def {V : Type*} [Fintype V] (c : V → V → ℝ) (α : V → ℝ) :
    bepNegL2Op c α = (bepNegPolyPMap c α).closure := by rfl

/-- Evaluation formula for `bepNegL2Op`. -/
theorem bepNegL2Op_apply {V : Type*} [Fintype V] (c : V → V → ℝ) (α : V → ℝ)
    (u : (bepNegL2Op c α).domain) :
    bepNegL2Op c α u = (bepNegPolyPMap c α).closure u := by rfl

/-- Self-adjoint $L^2(\Delta_V, \pi)$ BEP generator $\mathcal{L} = -(-\mathcal{L})$. -/
@[expose] def bepL2Op {V : Type*} [Fintype V] (c : V → V → ℝ) (α : V → ℝ) :
    bepL2 α →ₗ.[ℝ] bepL2 α :=
  -bepNegL2Op c α

/-- Definitional expansion of `bepL2Op`. -/
theorem bepL2Op_def {V : Type*} [Fintype V] (c : V → V → ℝ) (α : V → ℝ) :
    bepL2Op c α = -bepNegL2Op c α := by rfl

/-- Domain of `bepL2Op c α` coincides with `(bepNegL2Op c α).domain`. -/
@[simp]
theorem bepL2Op_domain {V : Type*} [Fintype V] (c : V → V → ℝ) (α : V → ℝ) :
    (bepL2Op c α).domain = (bepNegL2Op c α).domain := by rfl

/-- Evaluation of `bepL2Op` as the negation of `bepNegL2Op`. -/
theorem bepL2Op_apply {V : Type*} [Fintype V] (c : V → V → ℝ) (α : V → ℝ)
    (u : (bepL2Op c α).domain) :
    bepL2Op c α u = -bepNegL2Op c α u := by rfl

/-- `bepNegPolyPMap c α` is a restriction of `bepNegL2Op c α`. -/
theorem bepNegPolyPMap_le_bepNegL2Op {V : Type*} [Fintype V] (c : V → V → ℝ) (α : V → ℝ) :
    bepNegPolyPMap c α ≤ bepNegL2Op c α :=
  (bepNegPolyPMap c α).le_closure

/-- Every polynomial class `polyToL2 α p` belongs to `(bepNegL2Op c α).domain`. -/
theorem polyToL2_mem_bepNegL2Op_domain {V : Type*} [Fintype V] (c : V → V → ℝ) (α : V → ℝ)
    (p : MvPolynomial V ℝ) :
    polyToL2 α p ∈ (bepNegL2Op c α).domain :=
  (bepNegPolyPMap_le_bepNegL2Op c α).1 ⟨p, rfl⟩

/-- Every polynomial class `polyToL2 α p` belongs to `(bepL2Op c α).domain`. -/
theorem polyToL2_mem_bepL2Op_domain {V : Type*} [Fintype V] (c : V → V → ℝ) (α : V → ℝ)
    (p : MvPolynomial V ℝ) :
    polyToL2 α p ∈ (bepL2Op c α).domain :=
  polyToL2_mem_bepNegL2Op_domain c α p

/-- Action of `bepNegL2Op c α` on `polyToL2 α p`. -/
@[simp]
theorem bepNegL2Op_apply_polyToL2 {V : Type*} [Fintype V] (c : V → V → ℝ) (α : V → ℝ)
    (p : MvPolynomial V ℝ) :
    bepNegL2Op c α ⟨polyToL2 α p, polyToL2_mem_bepNegL2Op_domain c α p⟩ =
      polyToL2 α (-bepPolyOp c α p) := by
  rw [← (bepNegPolyPMap_le_bepNegL2Op c α).2 (x := ⟨polyToL2 α p, ⟨p, rfl⟩⟩) rfl,
    bepNegPolyPMap_apply_polyToL2]

/-- Action of `bepL2Op c α` on `polyToL2 α p`. -/
@[simp]
theorem bepL2Op_apply_polyToL2 {V : Type*} [Fintype V] (c : V → V → ℝ) (α : V → ℝ)
    (p : MvPolynomial V ℝ) :
    bepL2Op c α ⟨polyToL2 α p, polyToL2_mem_bepL2Op_domain c α p⟩ =
      polyToL2 α (bepPolyOp c α p) := by
  change -bepNegL2Op c α ⟨polyToL2 α p, polyToL2_mem_bepNegL2Op_domain c α p⟩ = _
  rw [bepNegL2Op_apply_polyToL2, map_neg, neg_neg]

/-- `bepNegL2Op c α` is self-adjoint on `bepL2 α` for positive site weights. -/
theorem isSelfAdjoint_bepNegL2Op {V : Type*} [Fintype V] (c : V → V → ℝ) {α : V → ℝ}
    (hα : ∀ x : V, 0 < α x) :
    IsSelfAdjoint (bepNegL2Op c α) :=
  (isEssentiallySelfAdjoint_bepNegPolyPMap c hα).isSelfAdjoint_closure

/-- `bepL2Op c α` is self-adjoint on `bepL2 α` for positive site weights. -/
theorem isSelfAdjoint_bepL2Op {V : Type*} [Fintype V] (c : V → V → ℝ) {α : V → ℝ}
    (hα : ∀ x : V, 0 < α x) :
    IsSelfAdjoint (bepL2Op c α) := by
  have hsa := LinearPMap.isSelfAdjoint_def.mp (isSelfAdjoint_bepNegL2Op c hα)
  have hneg_smul : -bepNegL2Op c α = (-1 : ℝ) • bepNegL2Op c α := by
    refine LinearPMap.ext rfl fun x _ _ ↦ ?_
    simp [LinearPMap.neg_apply, LinearPMap.smul_apply]
  rw [bepL2Op_def, LinearPMap.isSelfAdjoint_def, hneg_smul,
    LinearPMap.adjoint_smul _ (by norm_num : (-1 : ℝ) ≠ 0), RCLike.conj_to_real, hsa]

/-- `bepNegL2Op c α` is a nonnegative operator on `bepL2 α` when edge weights are nonnegative and
site weights are positive. -/
theorem isNonnegative_bepNegL2Op {V : Type*} [Fintype V] {c : V → V → ℝ} {α : V → ℝ}
    (hc : ∀ x y : V, 0 ≤ c x y) (hα : ∀ x : V, 0 < α x) :
    (bepNegL2Op c α).IsNonnegative :=
  (bepNegPolyPMap_isNonnegative hc hα).closure

/-- Degree-graded Hilbert eigenbasis of the self-adjoint $L^2$ closure `bepNegL2Op c α`, together
with degree-zero vanishing, global nonnegativity, strict positivity on degrees `k ≥ 1` under
graph connectivity, and Parseval Dirichlet-form expansion. -/
theorem exists_degree_hilbertBasis_bepNegL2Op {V : Type*} [Fintype V] (c : V → V → ℝ) {α : V → ℝ}
    (hα : ∀ x : V, 0 < α x) :
    ∃ (b : HilbertBasis (BepEigenIndex α) ℝ (bepL2 α)) (lam : BepEigenIndex α → ℝ),
      (∀ p : BepEigenIndex α, b p ∈ bepOrthPiece α p.1) ∧
      (∀ p : BepEigenIndex α,
        ∃ hp : b p ∈ (bepNegL2Op c α).domain, bepNegL2Op c α ⟨b p, hp⟩ = lam p • b p) ∧
      (∀ p : BepEigenIndex α, p.1 = 0 → lam p = 0) ∧
      ((∀ x y : V, 0 ≤ c x y) → ∀ p : BepEigenIndex α, 0 ≤ lam p) ∧
      ((supportGraph c).Connected → (∀ x y : V, 0 ≤ c x y) →
        ∀ p : BepEigenIndex α, 1 ≤ p.1 → 0 < lam p) ∧
      (∀ (u : (bepNegL2Op c α).domain) (p : BepEigenIndex α),
        ⟪b p, bepNegL2Op c α u⟫_ℝ = lam p * ⟪b p, (u : bepL2 α)⟫_ℝ) ∧
      (∀ u : (bepNegL2Op c α).domain,
        HasSum (fun p : BepEigenIndex α ↦ lam p * (b.repr (u : bepL2 α) p) ^ 2)
          ⟪(u : bepL2 α), bepNegL2Op c α u⟫_ℝ) := by
  obtain ⟨b, lam, hb⟩ := exists_degree_hilbertBasis_bepNegPolyPMap c hα
  have hnorm (p : BepEigenIndex α) : ‖b p‖ = 1 := b.orthonormal.1 p
  have hinner_self (p : BepEigenIndex α) : ⟪b p, b p⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, hnorm p, one_pow]
  have hcl_ev (p : BepEigenIndex α) :
      ∃ hp : b p ∈ (bepNegL2Op c α).domain, bepNegL2Op c α ⟨b p, hp⟩ = lam p • b p := by
    obtain ⟨_, ⟨hp, hTp⟩⟩ := hb p
    refine ⟨(bepNegPolyPMap_le_bepNegL2Op c α).1 hp, ?_⟩
    rw [← (bepNegPolyPMap_le_bepNegL2Op c α).2 (x := ⟨b p, hp⟩) rfl, hTp]
  choose hp_cl hOp_cl using hcl_ev
  have hinner_op (u : (bepNegL2Op c α).domain) (p : BepEigenIndex α) :
      ⟪b p, bepNegL2Op c α u⟫_ℝ = lam p * ⟪b p, (u : bepL2 α)⟫_ℝ := by
    have hsym := (isSelfAdjoint_bepNegL2Op c hα).isFormalAdjoint ⟨b p, hp_cl p⟩ u
    rw [← hsym, hOp_cl p, inner_smul_left, RCLike.conj_to_real]
  refine ⟨b, lam, fun p ↦ (hb p).1, fun p ↦ ⟨hp_cl p, hOp_cl p⟩, ?_, ?_, ?_, hinner_op, ?_⟩
  · intro p hp0
    have hmem0 : b p ∈ polyDegSubmodule α 0 := by
      have hm := (hb p).1
      rwa [hp0, bepOrthPiece_zero] at hm
    rw [polyDegSubmodule_zero_eq_span, Submodule.mem_span_singleton] at hmem0
    obtain ⟨r, hr⟩ := hmem0
    have hpoly : polyToL2 α (MvPolynomial.C r) = b p := by
      rw [polyToL2_C, ← constOneL2_def, hr]
    obtain ⟨_, ⟨hp_dom, hTp⟩⟩ := hb p
    have hzero : bepNegPolyPMap c α ⟨b p, hp_dom⟩ = 0 := by
      rw [bepNegPolyPMap_apply_of_eq c α hpoly, bepPolyOp_C, neg_zero, map_zero]
    have hlam0 : lam p • b p = 0 := hTp.symm.trans hzero
    exact (smul_eq_zero.mp hlam0).resolve_right (norm_ne_zero_iff.mp (by rw [hnorm p]; norm_num))
  · intro hc p
    have hnn := (isNonnegative_bepNegL2Op hc hα).inner_nonneg_real ⟨b p, hp_cl p⟩
    rwa [hOp_cl p, inner_smul_right, hinner_self p, mul_one] at hnn
  · intro hG hc p hp1
    have : Nonempty V := hG.nonempty
    have hmem_deg : b p ∈ polyDegSubmodule α p.1 :=
      bepOrthPiece_le_polyDegSubmodule α p.1 (hb p).1
    obtain ⟨P, _, hP⟩ := hmem_deg
    obtain ⟨_, ⟨hp_dom, hTp⟩⟩ := hb p
    have hform : ⟪b p, bepNegPolyPMap c α ⟨b p, hp_dom⟩⟫_ℝ = lam p := by
      rw [hTp, inner_smul_right, hinner_self p, mul_one]
    have hint_eq : ∫ ζ : EuclideanSpace ℝ V,
          MvPolynomial.eval (ζ : V → ℝ) P * (-MvPolynomial.eval (ζ : V → ℝ) (bepPolyOp c α P))
          ∂(TauCeti.Probability.dirichletMeasure α) = lam p := by
      rw [← hform, bepNegPolyPMap_apply_of_eq c α hP, ← hP, inner_polyToL2]
      simp only [map_neg]
    have hge : 0 ≤ lam p := hint_eq ▸ integral_eval_mul_neg_bepPolyOp_nonneg hc hα P
    refine lt_of_le_of_ne hge fun h0 ↦ ?_
    have hconst := (integral_eval_mul_neg_bepPolyOp_eq_zero_iff hG hc hα P).mp
      (hint_eq.trans h0.symm)
    obtain ⟨a, ha⟩ := hconst
    have hP_const : polyToL2 α P = polyToL2 α (MvPolynomial.C a) :=
      (polyToL2_eq_iff_eq_on_simplexSet hα P (MvPolynomial.C a)).mpr fun ζ hζ ↦ by
        simpa using ha ζ hζ
    have hb_mem0 : b p ∈ polyDegSubmodule α 0 := by
      rw [← hP, hP_const]
      exact ⟨MvPolynomial.C a, by simp, rfl⟩
    have hb_orth0 : b p ∈ (polyDegSubmodule α 0)ᗮ :=
      bepOrthPiece_le_orthogonal_zero α hp1 (hb p).1
    have hzero_inner : ⟪b p, b p⟫_ℝ = 0 :=
      (Submodule.mem_orthogonal (polyDegSubmodule α 0) (b p)).mp hb_orth0 (b p) hb_mem0
    linarith [hinner_self p]
  · intro u
    have hhas := (innerSL ℝ (bepNegL2Op c α u)).hasSum (b.hasSum_repr (u : bepL2 α))
    have hlim : (innerSL ℝ (bepNegL2Op c α u)) (u : bepL2 α) =
        ⟪(u : bepL2 α), bepNegL2Op c α u⟫_ℝ :=
      real_inner_comm (u : bepL2 α) (bepNegL2Op c α u)
    have hterm : (fun p : BepEigenIndex α ↦
        (innerSL ℝ (bepNegL2Op c α u)) (b.repr (u : bepL2 α) p • b p)) =
        fun p ↦ lam p * (b.repr (u : bepL2 α) p) ^ 2 := by
      ext p
      change ⟪bepNegL2Op c α u, b.repr (u : bepL2 α) p • b p⟫_ℝ = _
      rw [inner_smul_right, real_inner_comm (b p) (bepNegL2Op c α u), hinner_op u p,
        b.repr_apply_apply]
      ring
    rwa [hlim, hterm] at hhas

/-- **Simplicity of the zero eigenvalue of $-\mathcal{L}$ on $L^2(\Delta_V, \pi)$.** On a
connected graph with nonnegative edge weights and positive site weights, `bepNegL2Op c α u = 0`
if and only if `u` is an $L^2$ constant multiple of `constOneL2 α`. -/
theorem bepNegL2Op_eq_zero_iff {V : Type*} [Fintype V] {c : V → V → ℝ} {α : V → ℝ}
    (hG : (supportGraph c).Connected) (hc : ∀ x y : V, 0 ≤ c x y) (hα : ∀ x : V, 0 < α x)
    (u : (bepNegL2Op c α).domain) :
    bepNegL2Op c α u = 0 ↔ (u : bepL2 α) ∈ Submodule.span ℝ {constOneL2 α} := by
  constructor
  · intro hu0
    obtain ⟨b, lam, hb_piece, _, _, _, hlam_pos, hinner_op, _⟩ :=
      exists_degree_hilbertBasis_bepNegL2Op c hα
    have hcoeff0 : ∀ p : BepEigenIndex α, 1 ≤ p.1 → b.repr (u : bepL2 α) p = 0 := by
      intro p hp1
      have hprod : lam p * ⟪b p, (u : bepL2 α)⟫_ℝ = 0 := by
        rw [← hinner_op u p, hu0, inner_zero_right]
      rw [b.repr_apply_apply]
      exact (mul_eq_zero.mp hprod).resolve_left (hlam_pos hG hc p hp1).ne'
    rw [← polyDegSubmodule_zero_eq_span]
    have hclosed : _root_.IsClosed (polyDegSubmodule α 0 : Set (bepL2 α)) :=
      Submodule.isClosed_of_finiteDimensional (polyDegSubmodule α 0)
    refine hclosed.mem_of_tendsto (b.hasSum_repr (u : bepL2 α)) (Filter.Eventually.of_forall ?_)
    intro s
    refine Submodule.sum_mem _ fun p _ ↦ ?_
    by_cases hp0 : p.1 = 0
    · have hbp : b p ∈ polyDegSubmodule α 0 := by
        have hm := hb_piece p
        rwa [hp0, bepOrthPiece_zero] at hm
      exact Submodule.smul_mem _ _ hbp
    · rw [hcoeff0 p (Nat.pos_of_ne_zero hp0), zero_smul]
      exact Submodule.zero_mem _
  · intro hu
    rw [Submodule.mem_span_singleton] at hu
    obtain ⟨r, hr⟩ := hu
    have hu_poly : (u : bepL2 α) = polyToL2 α (MvPolynomial.C r) := by
      rw [polyToL2_C, ← constOneL2_def, hr.symm]
    have hu_eq : u = ⟨polyToL2 α (MvPolynomial.C r),
        polyToL2_mem_bepNegL2Op_domain c α (MvPolynomial.C r)⟩ := Subtype.ext hu_poly
    rw [hu_eq, bepNegL2Op_apply_polyToL2, bepPolyOp_C, neg_zero, map_zero]

/-- Simplicity of the zero eigenvalue of $\mathcal{L}$ (`bepL2Op c α`) on $L^2(\Delta_V, \pi)$. -/
theorem bepL2Op_eq_zero_iff {V : Type*} [Fintype V] {c : V → V → ℝ} {α : V → ℝ}
    (hG : (supportGraph c).Connected) (hc : ∀ x y : V, 0 ≤ c x y) (hα : ∀ x : V, 0 < α x)
    (u : (bepL2Op c α).domain) :
    bepL2Op c α u = 0 ↔ (u : bepL2 α) ∈ Submodule.span ℝ {constOneL2 α} := by
  change -bepNegL2Op c α ⟨(u : bepL2 α), u.2⟩ = 0 ↔ _
  rw [neg_eq_zero]
  exact bepNegL2Op_eq_zero_iff hG hc hα ⟨(u : bepL2 α), u.2⟩

end SpectralResolution

/-! ### 3. Eigenfunction lifting from $\mathrm{RW}(G, \alpha)$ and transfer to $\mathrm{SIP}_k$ -/

section EigenfunctionTransfer

/-- First-order multivariate polynomial $\sum_{x \in V} \psi(x) X_x$ lifting a vertex function
$\psi : V \to \mathbb{R}$. -/
def bepLiftPsiPoly {V : Type*} [Fintype V] (ψ : V → ℝ) : MvPolynomial V ℝ :=
  ∑ x : V, MvPolynomial.C (ψ x) * MvPolynomial.X x

/-- Definitional expansion of `bepLiftPsiPoly`. -/
theorem bepLiftPsiPoly_def {V : Type*} [Fintype V] (ψ : V → ℝ) :
    bepLiftPsiPoly ψ = ∑ x : V, MvPolynomial.C (ψ x) * MvPolynomial.X x := by rfl

/-- Explicit sum formula for `bepLiftPsiPoly ψ`. -/
theorem bepLiftPsiPoly_apply {V : Type*} [Fintype V] (ψ : V → ℝ) :
    bepLiftPsiPoly ψ = ∑ x : V, MvPolynomial.C (ψ x) * MvPolynomial.X x := by rfl

/-- `bepLiftPsiPoly ψ` has total degree at most `1`. -/
theorem totalDegree_bepLiftPsiPoly_le {V : Type*} [Fintype V] (ψ : V → ℝ) :
    (bepLiftPsiPoly ψ).totalDegree ≤ 1 :=
  MvPolynomial.totalDegree_finsetSum_le fun x _ ↦
    (MvPolynomial.totalDegree_mul _ _).trans (by simp)

/-- Linear polynomial function $f_\psi(\zeta) = \sum_{x \in V} \psi(x) \zeta_x$ on
`EuclideanSpace ℝ V`. -/
def bepLiftPsi {V : Type*} [Fintype V] (ψ : V → ℝ) (ζ : EuclideanSpace ℝ V) : ℝ :=
  ∑ x : V, ψ x * ζ x

/-- Definitional expansion of `bepLiftPsi`. -/
theorem bepLiftPsi_def {V : Type*} [Fintype V] (ψ : V → ℝ) :
    bepLiftPsi ψ = fun ζ : EuclideanSpace ℝ V ↦ ∑ x : V, ψ x * ζ x := by rfl

/-- Pointwise evaluation formula for `bepLiftPsi`. -/
@[simp]
theorem bepLiftPsi_apply {V : Type*} [Fintype V] (ψ : V → ℝ) (ζ : EuclideanSpace ℝ V) :
    bepLiftPsi ψ ζ = ∑ x : V, ψ x * ζ x := by rfl

/-- `bepLiftPsi ψ` agrees pointwise with evaluating `bepLiftPsiPoly ψ`. -/
theorem bepLiftPsi_eq_eval_bepLiftPsiPoly {V : Type*} [Fintype V] (ψ : V → ℝ)
    (ζ : EuclideanSpace ℝ V) :
    bepLiftPsi ψ ζ = MvPolynomial.eval (ζ : V → ℝ) (bepLiftPsiPoly ψ) := by
  simp [bepLiftPsiPoly_def]

/-- $L^2(\Delta_V, \pi)$ class of the lifted first-order polynomial $f_\psi$. -/
def bepLiftPsiL2 {V : Type*} [Fintype V] (α : V → ℝ) (ψ : V → ℝ) : bepL2 α :=
  polyToL2 α (∑ x : V, MvPolynomial.C (ψ x) * MvPolynomial.X x)

/-- Definitional expansion of `bepLiftPsiL2`. -/
theorem bepLiftPsiL2_def {V : Type*} [Fintype V] (α : V → ℝ) (ψ : V → ℝ) :
    bepLiftPsiL2 α ψ = polyToL2 α (∑ x : V, MvPolynomial.C (ψ x) * MvPolynomial.X x) := by rfl

/-- Representation of `bepLiftPsiL2 α ψ` as `polyToL2 α (bepLiftPsiPoly ψ)`. -/
theorem bepLiftPsiL2_apply {V : Type*} [Fintype V] (α : V → ℝ) (ψ : V → ℝ) :
    bepLiftPsiL2 α ψ = polyToL2 α (bepLiftPsiPoly ψ) := by rfl

/-- Almost-everywhere representative of `bepLiftPsiL2 α ψ` equals `bepLiftPsi ψ`. -/
theorem coeFn_bepLiftPsiL2 {V : Type*} [Fintype V] (α : V → ℝ) (ψ : V → ℝ) :
    (bepLiftPsiL2 α ψ : EuclideanSpace ℝ V → ℝ) =ᵐ[TauCeti.Probability.dirichletMeasure α]
      bepLiftPsi ψ := by
  filter_upwards [coeFn_polyToL2 α (bepLiftPsiPoly ψ)] with ζ hζ
  rw [bepLiftPsiL2_apply, hζ, ← bepLiftPsi_eq_eval_bepLiftPsiPoly]

/-- `bepLiftPsiL2 α ψ` lies in the domain of `bepNegL2Op c α`. -/
theorem bepLiftPsiL2_mem_bepNegL2Op_domain {V : Type*} [Fintype V] (c : V → V → ℝ) (α : V → ℝ)
    (ψ : V → ℝ) :
    bepLiftPsiL2 α ψ ∈ (bepNegL2Op c α).domain :=
  polyToL2_mem_bepNegL2Op_domain c α (bepLiftPsiPoly ψ)

/-- `bepLiftPsiL2 α ψ` lies in the domain of `bepL2Op c α`. -/
theorem bepLiftPsiL2_mem_bepL2Op_domain {V : Type*} [Fintype V] (c : V → V → ℝ) (α : V → ℝ)
    (ψ : V → ℝ) :
    bepLiftPsiL2 α ψ ∈ (bepL2Op c α).domain :=
  polyToL2_mem_bepL2Op_domain c α (bepLiftPsiPoly ψ)

/-- Polynomial representation of `bepLiftPsiPoly ψ` via the degree-`1` Poisson operator
`bepLambdaPoly V 1`. -/
theorem bepLiftPsiPoly_eq_bepLambdaPoly {V : Type*} [Fintype V] [DecidableEq V] (ψ : V → ℝ) :
    bepLiftPsiPoly ψ = bepLambdaPoly V 1 (fun ξ : Xi V 1 ↦ ψ (equivXiOne ξ)) := by
  symm
  rw [bepLambdaPoly_apply, bepLiftPsiPoly_def]
  refine Fintype.sum_equiv equivXiOne _ _ fun η ↦ ?_
  congr 1
  conv_lhs => rw [← singleSite_equivXiOne η]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (equivXiOne η)), singleSite_self,
    Nat.factorial_one, Nat.cast_one, inv_one, map_one, one_mul, pow_one,
    Finset.prod_eq_one fun y hy ↦ by
      rw [singleSite_of_ne (Finset.ne_of_mem_erase hy)]; simp, mul_one]

/-- Analytic representation of `bepLiftPsi ψ` via the degree-`1` Poisson operator
`bepLambda V 1`. -/
theorem bepLiftPsi_eq_bepLambda {V : Type*} [Fintype V] [DecidableEq V] (ψ : V → ℝ) :
    bepLiftPsi ψ = bepLambda V 1 (fun ξ : Xi V 1 ↦ ψ (equivXiOne ξ)) := by
  ext ζ
  rw [bepLiftPsi_eq_eval_bepLiftPsiPoly, bepLiftPsiPoly_eq_bepLambdaPoly,
    ← bepLambda_eq_eval_bepLambdaPoly]

/-- Intertwining of `bepPolyOp` with the random-walk generator `rwGen` on lifted first-order
polynomials. -/
theorem bepPolyOp_bepLiftPsiPoly {V : Type*} [Fintype V] {c : V → V → ℝ}
    (hc_symm : ∀ x y : V, c x y = c y x) (α : V → ℝ) (ψ : V → ℝ) :
    bepPolyOp c α (bepLiftPsiPoly ψ) = bepLiftPsiPoly (rwGen c α ψ) := by
  classical
  let g : Xi V 1 → ℝ := fun ξ ↦ ψ (equivXiOne ξ)
  have hsg : sipGen c α 1 g = fun ξ : Xi V 1 ↦ rwGen c α ψ (equivXiOne ξ) := by
    ext ξ
    conv_lhs => rw [← singleSite_equivXiOne ξ]
    rw [sipGen_one_eq_rwGen]
    congr 1
    ext y
    simp [g]
  rw [bepLiftPsiPoly_eq_bepLambdaPoly ψ, bepPolyOp_bepLambdaPoly hc_symm α 1 g, hsg,
    ← bepLiftPsiPoly_eq_bepLambdaPoly]

/-- Pointwise intertwining of `bepGen` with `rwGen` on `bepLiftPsi ψ`. -/
theorem bepGen_bepLiftPsi_eq {V : Type*} [Fintype V] {c : V → V → ℝ}
    (hc_symm : ∀ x y : V, c x y = c y x) (α : V → ℝ) (ψ : V → ℝ) (ζ : EuclideanSpace ℝ V) :
    bepGen c α (bepLiftPsi ψ) ζ = bepLiftPsi (rwGen c α ψ) ζ := by
  rw [show bepLiftPsi ψ = fun η : EuclideanSpace ℝ V ↦
      MvPolynomial.eval (η : V → ℝ) (bepLiftPsiPoly ψ) from
    funext (bepLiftPsi_eq_eval_bepLiftPsiPoly ψ),
    bepGen_mvPolynomial_eval, bepPolyOp_bepLiftPsiPoly hc_symm α ψ,
    ← bepLiftPsi_eq_eval_bepLiftPsiPoly]

/-- **Eigenfunction lifting from $\mathrm{RW}(G, \alpha)$ to $\mathcal{L}$ (analytic form).** If
`rwGen c α ψ = (-lam) • ψ`, then `bepLiftPsi ψ` is an eigenfunction of `bepGen c α` with the same
eigenvalue `-lam`. -/
theorem bepGen_bepLiftPsi {V : Type*} [Fintype V] {c : V → V → ℝ}
    (hc_symm : ∀ x y : V, c x y = c y x) (α : V → ℝ) {ψ : V → ℝ} {lam : ℝ}
    (hψ : rwGen c α ψ = (-lam) • ψ) (ζ : EuclideanSpace ℝ V) :
    bepGen c α (bepLiftPsi ψ) ζ = -lam * bepLiftPsi ψ ζ := by
  rw [bepGen_bepLiftPsi_eq hc_symm α ψ ζ, hψ]
  simp only [bepLiftPsi_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

/-- Action of `bepNegL2Op c α` on `bepLiftPsiL2 α ψ` equals `bepLiftPsiL2 α (-rwGen c α ψ)`. -/
theorem bepNegL2Op_bepLiftPsiL2_eq {V : Type*} [Fintype V] {c : V → V → ℝ}
    (hc_symm : ∀ x y : V, c x y = c y x) (α : V → ℝ) (ψ : V → ℝ) :
    bepNegL2Op c α ⟨bepLiftPsiL2 α ψ, bepLiftPsiL2_mem_bepNegL2Op_domain c α ψ⟩ =
      bepLiftPsiL2 α (-rwGen c α ψ) := by
  have hneg : bepLiftPsiPoly (-rwGen c α ψ) = -bepLiftPsiPoly (rwGen c α ψ) := by
    simp [bepLiftPsiPoly_def, Finset.sum_neg_distrib]
  have hsub : (⟨bepLiftPsiL2 α ψ, bepLiftPsiL2_mem_bepNegL2Op_domain c α ψ⟩ :
      (bepNegL2Op c α).domain) =
      ⟨polyToL2 α (bepLiftPsiPoly ψ), polyToL2_mem_bepNegL2Op_domain c α (bepLiftPsiPoly ψ)⟩ :=
    Subtype.ext (bepLiftPsiL2_apply α ψ)
  rw [hsub, bepNegL2Op_apply_polyToL2, bepPolyOp_bepLiftPsiPoly hc_symm α ψ, ← hneg,
    ← bepLiftPsiL2_apply]

/-- **Eigenfunction lifting from $\mathrm{RW}(G, \alpha)$ to $-\mathcal{L}$ in $L^2$.** If
`rwGen c α ψ = (-lam) • ψ`, then `bepLiftPsiL2 α ψ` is an eigenfunction of `bepNegL2Op c α` with
eigenvalue `lam`. -/
theorem bepNegL2Op_bepLiftPsiL2 {V : Type*} [Fintype V] {c : V → V → ℝ}
    (hc_symm : ∀ x y : V, c x y = c y x) (α : V → ℝ) {ψ : V → ℝ} {lam : ℝ}
    (hψ : rwGen c α ψ = (-lam) • ψ) :
    bepNegL2Op c α ⟨bepLiftPsiL2 α ψ, bepLiftPsiL2_mem_bepNegL2Op_domain c α ψ⟩ =
      lam • bepLiftPsiL2 α ψ := by
  have hsmul : bepLiftPsiPoly (lam • ψ) = lam • bepLiftPsiPoly ψ := by
    simp only [bepLiftPsiPoly_def, Pi.smul_apply, smul_eq_mul, map_mul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, mul_assoc]
  rw [bepNegL2Op_bepLiftPsiL2_eq hc_symm α ψ, hψ, neg_smul, neg_neg, bepLiftPsiL2_apply,
    bepLiftPsiL2_apply, hsmul, map_smul]

/-- **Eigenfunction lifting from $\mathrm{RW}(G, \alpha)$ to $\mathcal{L}$ in $L^2$.** If
`rwGen c α ψ = (-lam) • ψ`, then `bepLiftPsiL2 α ψ` is an eigenfunction of `bepL2Op c α` with
eigenvalue `-lam`. -/
theorem bepL2Op_bepLiftPsiL2 {V : Type*} [Fintype V] {c : V → V → ℝ}
    (hc_symm : ∀ x y : V, c x y = c y x) (α : V → ℝ) {ψ : V → ℝ} {lam : ℝ}
    (hψ : rwGen c α ψ = (-lam) • ψ) :
    bepL2Op c α ⟨bepLiftPsiL2 α ψ, bepLiftPsiL2_mem_bepL2Op_domain c α ψ⟩ =
      (-lam) • bepLiftPsiL2 α ψ := by
  change -bepNegL2Op c α ⟨bepLiftPsiL2 α ψ, bepLiftPsiL2_mem_bepNegL2Op_domain c α ψ⟩ = _
  rw [bepNegL2Op_bepLiftPsiL2 hc_symm α hψ, neg_smul]

/-- For positive site weights, any nonconstant vertex function `ψ` lifts to a nonconstant element
`bepLiftPsiL2 α ψ ∉ Submodule.span ℝ {constOneL2 α}` in $L^2(\Delta_V, \pi)$. -/
theorem bepLiftPsiL2_notMem_span_constOneL2 {V : Type*} [Fintype V] {α : V → ℝ}
    (hα : ∀ x : V, 0 < α x) {ψ : V → ℝ} (hψ : ∃ x y : V, ψ x ≠ ψ y) :
    bepLiftPsiL2 α ψ ∉ Submodule.span ℝ {constOneL2 α} := by
  classical
  obtain ⟨x, y, hxy_psi⟩ := hψ
  intro hmem
  rw [Submodule.mem_span_singleton] at hmem
  obtain ⟨r, hr⟩ := hmem
  have heq : polyToL2 α (bepLiftPsiPoly ψ) = polyToL2 α (MvPolynomial.C r) := by
    rw [← bepLiftPsiL2_apply, ← hr, polyToL2_C, constOneL2_def]
  have hon_simplex := (polyToL2_eq_iff_eq_on_simplexSet hα (bepLiftPsiPoly ψ)
    (MvPolynomial.C r)).mp heq
  let vertexPoint (z : V) : EuclideanSpace ℝ V := EuclideanSpace.single z 1
  have hmem_simplex (z : V) : vertexPoint z ∈ simplexSet V := by
    rw [mem_simplexSet_iff]
    refine ⟨fun w ↦ ?_, ?_⟩
    · simp only [vertexPoint, PiLp.single_apply]
      split_ifs <;> norm_num
    · simp [vertexPoint, PiLp.single_apply]
  have heval_vertex (z : V) : MvPolynomial.eval (vertexPoint z : V → ℝ) (bepLiftPsiPoly ψ) =
      ψ z := by
    rw [← bepLiftPsi_eq_eval_bepLiftPsiPoly, bepLiftPsi_apply]
    simp [vertexPoint, PiLp.single_apply]
  have hx_eq : ψ x = r := by simpa [heval_vertex x] using hon_simplex _ (hmem_simplex x)
  have hy_eq : ψ y = r := by simpa [heval_vertex y] using hon_simplex _ (hmem_simplex y)
  exact hxy_psi (hx_eq.trans hy_eq.symm)

/-- For positive site weights, any nonconstant vertex function `ψ` has `bepLiftPsiL2 α ψ ≠ 0`. -/
theorem bepLiftPsiL2_ne_zero {V : Type*} [Fintype V] {α : V → ℝ}
    (hα : ∀ x : V, 0 < α x) {ψ : V → ℝ} (hψ : ∃ x y : V, ψ x ≠ ψ y) :
    bepLiftPsiL2 α ψ ≠ 0 := fun h0 ↦
  bepLiftPsiL2_notMem_span_constOneL2 hα hψ (h0 ▸ Submodule.zero_mem _)

/-- **Eigenfunction transfer from $-\mathcal{L}$ on $L^2(\Delta_V, \pi)$ to $\mathrm{SIP}_k$.**
If `u` is a nonzero eigenvector of `bepNegL2Op c α` with strictly positive eigenvalue `0 < lam`
(under symmetric edge weights and positive site weights), then there exist a particle number
`k ≥ 1` and a nonconstant function `g : Xi V k → ℝ` (`g ≠ 0`) satisfying
`sipGen c α k g = (-lam) • g`. -/
theorem exists_sipGen_eigenfunction_of_bepNegL2Op_eigenfunction {V : Type*} [Fintype V]
    [DecidableEq V] {c : V → V → ℝ} {α : V → ℝ} (hc_symm : ∀ x y : V, c x y = c y x)
    (hα : ∀ x : V, 0 < α x) {lam : ℝ} (hlam : 0 < lam) {u : (bepNegL2Op c α).domain}
    (hu_ne : (u : bepL2 α) ≠ 0) (hu_ev : bepNegL2Op c α u = lam • (u : bepL2 α)) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ g : Xi V k → ℝ,
      g ≠ 0 ∧ (∃ η₁ η₂ : Xi V k, g η₁ ≠ g η₂) ∧ sipGen c α k g = (-lam) • g := by
  have : Nonempty V := by
    by_contra hne
    have := subsingleton_bepL2_of_invalid (α := α) fun h ↦ hne h.1
    exact hu_ne (Subsingleton.elim _ _)
  obtain ⟨b, lam_b, hb_piece, hev_cl, hlam0, _, _, hinner_op, _⟩ :=
    exists_degree_hilbertBasis_bepNegL2Op c hα
  have hrepr_ne : b.repr (u : bepL2 α) ≠ 0 := b.repr.map_ne_zero_iff.mpr hu_ne
  obtain ⟨p, hp_ne⟩ : ∃ p : BepEigenIndex α, b.repr (u : bepL2 α) p ≠ 0 := by
    by_contra! hall
    exact hrepr_ne (by ext q; exact hall q)
  rw [b.repr_apply_apply] at hp_ne
  have hlam_eq : lam_b p = lam := by
    have h1 := hinner_op u p
    rw [hu_ev, inner_smul_right] at h1
    exact mul_right_cancel₀ hp_ne h1.symm
  have hk1 : 1 ≤ p.1 := by
    by_contra hk0
    have hp0 : p.1 = 0 := by omega
    linarith [hlam0 p hp0, hlam_eq]
  let k := p.1
  have hbp_norm : ‖b p‖ = 1 := b.orthonormal.1 p
  have hbp_ne : b p ≠ 0 := norm_ne_zero_iff.mp (by rw [hbp_norm]; norm_num)
  obtain ⟨P, hP_deg, hP_eq⟩ := bepOrthPiece_le_polyDegSubmodule α k (hb_piece p)
  have hP_ev : polyToL2 α (-bepPolyOp c α P) = polyToL2 α (lam • P) := by
    obtain ⟨hp_cl, hOp_cl⟩ := hev_cl p
    have hsub : (⟨polyToL2 α P, polyToL2_mem_bepNegL2Op_domain c α P⟩ :
        (bepNegL2Op c α).domain) = ⟨b p, hp_cl⟩ := Subtype.ext hP_eq
    rw [← bepNegL2Op_apply_polyToL2 c α P, map_smul, hsub, hOp_cl, hlam_eq, hP_eq]
  have hP_simplex : ∀ ζ ∈ simplexSet V,
      MvPolynomial.eval (ζ : V → ℝ) (-bepPolyOp c α P) =
        MvPolynomial.eval (ζ : V → ℝ) (lam • P) :=
    (polyToL2_eq_iff_eq_on_simplexSet hα (-bepPolyOp c α P) (lam • P)).mp hP_ev
  obtain ⟨g, hg_eval⟩ := exists_bepLambda_eq_eval_on_simplex_of_totalDegree_le hP_deg
  have hQ_ae : (fun ζ : EuclideanSpace ℝ V ↦
      MvPolynomial.eval (ζ : V → ℝ) (P - bepLambdaPoly V k g)) =ᵐ[
        TauCeti.Probability.dirichletMeasure α] 0 := by
    filter_upwards [ae_mem_simplexSet_dirichletMeasure α] with ζ hζ
    rw [Pi.zero_apply, map_sub, ← bepLambda_eq_eval_bepLambdaPoly,
      hg_eval ζ ((mem_simplexSet_iff ζ).mp hζ).2, sub_self]
  have hQ_op := bepPolyOp_eq_zero_on_simplexSet_of_ae_zero c hα hQ_ae
  have hLambda_eq : ∀ ζ ∈ simplexSet V,
      bepLambda V k (sipGen c α k g) ζ = bepLambda V k ((-lam) • g) ζ := by
    intro ζ hζ
    have hsum1 : ∑ x : V, ζ x = 1 := ((mem_simplexSet_iff ζ).mp hζ).2
    have hop_eq : MvPolynomial.eval (ζ : V → ℝ) (bepPolyOp c α P) =
        MvPolynomial.eval (ζ : V → ℝ) (bepPolyOp c α (bepLambdaPoly V k g)) := by
      have h0 := hQ_op ζ hζ
      rwa [map_sub, map_sub, sub_eq_zero] at h0
    have hlamP : MvPolynomial.eval (ζ : V → ℝ) (bepPolyOp c α P) =
        -lam * MvPolynomial.eval (ζ : V → ℝ) P := by
      have hs := hP_simplex ζ hζ
      rw [map_neg, Algebra.smul_def, MvPolynomial.algebraMap_eq, map_mul, MvPolynomial.eval_C] at hs
      linarith
    rw [bepLambda_eq_eval_bepLambdaPoly, ← bepPolyOp_bepLambdaPoly hc_symm α k g,
      ← hop_eq, hlamP, hg_eval ζ hsum1, LinearMap.map_smul, Pi.smul_apply, smul_eq_mul]
  have hsg_ev : sipGen c α k g = (-lam) • g := bepLambda_injOn_simplexSet hLambda_eq
  have hg_ne : g ≠ 0 := by
    intro hg0
    have hP0 : polyToL2 α P = 0 :=
      (polyToL2_eq_zero_iff_eq_zero_on_simplexSet hα P).mpr fun ζ hζ ↦ by
        rw [hg_eval ζ ((mem_simplexSet_iff ζ).mp hζ).2, hg0, LinearMap.map_zero, Pi.zero_apply]
    exact hbp_ne (hP_eq.symm.trans hP0)
  have hg_nonconst : ∃ η₁ η₂ : Xi V k, g η₁ ≠ g η₂ := by
    by_contra! hconst
    obtain ⟨η₀⟩ : Nonempty (Xi V k) := inferInstance
    have hg_eq : g = fun _ ↦ g η₀ := funext fun η ↦ hconst η η₀
    have hsg0 : sipGen c α k g = 0 := by
      ext η
      rw [hg_eq, sipGen_apply]
      simp
    rw [hsg0] at hsg_ev
    have hsmul0 : (-lam) • g = 0 := hsg_ev.symm
    exact hg_ne ((smul_eq_zero.mp hsmul0).resolve_left (neg_ne_zero.mpr hlam.ne'))
  exact ⟨k, hk1, g, hg_ne, hg_nonconst, hsg_ev⟩

/-- **Eigenfunction transfer from $\mathcal{L}$ on $L^2(\Delta_V, \pi)$ to $\mathrm{SIP}_k$.**
If `u` is a nonconstant eigenfunction of `bepL2Op c α` (`u ∉ span {constOneL2 α}`) associated to a
strictly negative eigenvalue `-lam < 0` (`0 < lam`), then there exist `k ≥ 1` and a nonconstant
eigenfunction `g : Xi V k → ℝ` (`g ≠ 0`) of `sipGen c α k` associated to the same eigenvalue
`-lam`. -/
theorem exists_sipGen_eigenfunction_of_bepL2Op_eigenfunction {V : Type*} [Fintype V]
    [DecidableEq V] {c : V → V → ℝ} {α : V → ℝ} (hc_symm : ∀ x y : V, c x y = c y x)
    (hα : ∀ x : V, 0 < α x) {lam : ℝ} (hlam : 0 < lam) {u : (bepL2Op c α).domain}
    (hu_nonconst : (u : bepL2 α) ∉ Submodule.span ℝ {constOneL2 α})
    (hu_ev : bepL2Op c α u = (-lam) • (u : bepL2 α)) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ g : Xi V k → ℝ,
      g ≠ 0 ∧ (∃ η₁ η₂ : Xi V k, g η₁ ≠ g η₂) ∧ sipGen c α k g = (-lam) • g := by
  have hu_ne : (u : bepL2 α) ≠ 0 := fun h0 ↦ hu_nonconst (h0 ▸ Submodule.zero_mem _)
  have hu_neg_ev : bepNegL2Op c α u = lam • (u : bepL2 α) := by
    rw [bepL2Op_apply, neg_smul, neg_inj] at hu_ev
    exact hu_ev
  exact exists_sipGen_eigenfunction_of_bepNegL2Op_eigenfunction hc_symm hα hlam hu_ne hu_neg_ev

end EigenfunctionTransfer

end Papers.arxiv_2303_16607

end
