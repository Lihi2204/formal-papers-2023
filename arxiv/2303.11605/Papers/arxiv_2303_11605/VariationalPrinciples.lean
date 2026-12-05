module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shouvik Datta Choudhury, "2-Radical Laplace
   Operators", arXiv:2303.11605, https://arxiv.org/abs/2303.11605. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Papers.arxiv_2303_11605.DirichletWitness
public import Papers.arxiv_2303_11605.WeylAndEvolution
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Measure

/-!
# Variational Principles, Rayleigh Quotient Audit, Min-Max Theory, and Fundamental Tone

Section 10 of `arXiv:2303.11605v1` (`main.tex:647–826`, `860–875`, `924–944`) introduces:

1. **Weak Gradients & Dirichlet Energy $D[f, h]$ (`main.tex:661–676`)**: defines weak vector
   gradients by integration by parts against smooth vector fields (`main.tex:663`), sets
   $D[f, h] := \int_M \langle \nabla f, \nabla h\rangle\,dV$ (`main.tex:669`), and claims
   $(\mathfrak{D}\varphi, f) = -D[\varphi, f]$ (`main.tex:674`).
2. **Rayleigh, Max-Min, and Domain Monotonicity Theorems (`main.tex:685–826`)**:
   - **Theorem 3 (`main.tex:685–703`)**: asserts $\sqrt{|\lambda_1|} \le D[f, f] / \|f\|^2$ with
     equality on eigenfunctions.
   - **Theorem 4 (`main.tex:726–736`)**: Courant–Fischer max-min / orthogonality variational bound
     via dimension intersection of finite-dimensional subspaces.
   - **Theorem 5 (`main.tex:752–761`)** & **Theorem 6 (`main.tex:797–810`)**: Dirichlet and
     vanishing-Neumann domain monotonicity for $\sqrt{|\lambda|}_k$, together with
     **Definition 10.3 (`main.tex:860–874`, `924–944`)** defining the fundamental tone
     $\lambda^*(\Omega) := \inf_{f \in C_c^1(\Omega) \setminus \{0\}} D[f, f] / \|f\|^2$, its
     domain anti-monotonicity, union bound, and continuity under monotone open exhaustions
     $\Omega_k \uparrow \Omega$.

This module establishes both the negative audit results and the sharp mathematical counterparts:

* **Weak Gradient & Dirichlet Energy**: `hasWeakGradient_mgradient` proves that every $C^1$
  function on $(M, g)$ has `mgradient I f` as its weak gradient (`main.tex:661–666`), and
  `l2Inner_laplaceBeltrami_eq_neg_dirichletBilinear` proves
  $(\Delta_g \varphi, f) = -D[\varphi, f]$, while `not_claimedRadicalDirichletPairing_euclidean`
  refutes $(\mathfrak{D}\varphi, f) = -D[\varphi, f]$ (`main.tex:674`).
* **Audit of Theorem 3 & Genuine Nonlinear Radical Quotient**: `rayleighQuotient` is
  $0$-homogeneous (`rayleighQuotient_smul`), whereas 2-radical eigenvalues scale with homogeneity
  $-1/2$, refuting `ClaimedRadicalRayleighEquality` (`not_claimedRadicalRayleighEquality`). The
  genuine nonlinear quotient $R_{\mathfrak{D}, \Omega}(f) =
  \sqrt{\int_\Omega (\mathfrak{D}f)^2 / \int_\Omega f^2}$ has exact $(-1/2)$-homogeneity
  (`radicalQuotientOn_smul`) and satisfies $R_{\mathfrak{D}, \Omega}(\varphi) = \mu$ on every
  $L^2$ 2-radical eigenpair (`radicalQuotientOn_eq_eigenvalue`), witnessed by
  `interiorRadicalWitness 1` on $(0, 1)$.
* **Genuine Finite-Mode Rayleigh–Ritz & Courant–Fischer Min-Max / Max-Min**: proved via
  `Submodule.finrank_sup_add_finrank_inf_eq` (`finiteMode_rayleigh_bounds`,
  `finiteMode_minMax_lower_witness`, `finiteMode_maxMin_upper_witness`).
* **Fundamental Tone $\lambda^*(\Omega)$**: nonnegativity, domain anti-monotonicity
  (`fundamentalTone_anti_of_subset`), union bound (`fundamentalTone_union_le_min`), monotone open
  exhaustion continuity (`tendsto_fundamentalTone_iUnion_of_monotone`), and smooth bump
  non-vacuity witness on nonempty open Euclidean domains.

## Main declarations

* `Papers.arxiv_2303_11605.HasWeakGradient`, `Papers.arxiv_2303_11605.hasWeakGradient_mgradient`
* `Papers.arxiv_2303_11605.dirichletBilinear`, `Papers.arxiv_2303_11605.dirichletEnergy`,
  `Papers.arxiv_2303_11605.rayleighQuotient`
* `Papers.arxiv_2303_11605.ClaimedRadicalDirichletPairing`,
  `Papers.arxiv_2303_11605.not_claimedRadicalDirichletPairing_euclidean`
* `Papers.arxiv_2303_11605.ClaimedRadicalRayleighEquality`,
  `Papers.arxiv_2303_11605.not_claimedRadicalRayleighEquality`
* `Papers.arxiv_2303_11605.radicalQuotientOn`,
  `Papers.arxiv_2303_11605.radicalQuotientOn_smul`,
  `Papers.arxiv_2303_11605.radicalQuotientOn_eq_eigenvalue`
* `Papers.arxiv_2303_11605.finiteMode_rayleigh_bounds`,
  `Papers.arxiv_2303_11605.finiteMode_minMax_lower_witness`,
  `Papers.arxiv_2303_11605.finiteMode_maxMin_upper_witness`
* `Papers.arxiv_2303_11605.fundamentalTone`,
  `Papers.arxiv_2303_11605.fundamentalTone_anti_of_subset`,
  `Papers.arxiv_2303_11605.fundamentalTone_union_le_min`,
  `Papers.arxiv_2303_11605.tendsto_fundamentalTone_iUnion_of_monotone`
-/

public section

noncomputable section

namespace Papers.arxiv_2303_11605

open Bundle FiberBundle Filter InnerProductSpace MeasureTheory Metric Module Set TauCeti
open TauCeti.Manifold
open scoped ContDiff Laplacian Manifold Topology

local instance instModelSpaceContinuousRiemannianBundleVar
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] :
    IsContinuousRiemannianBundle F (fun x : F ↦ TangentSpace 𝓘(ℝ, F) x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, F)) (n := 1)

/-! ### 1. Weak Gradient, Dirichlet Energy, and Pairing Audit (`main.tex:661–676`) -/

section WeakGradientAndDirichlet

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- **Weak Riemannian gradient** (`main.tex:661–666`): a vector field
$Z : (x : M) \to T_x M$ is a weak gradient of $f : M \to \mathbb{R}$ if for every compactly
supported $C^1$ vector field $X$ on $M$,
$\int_M f(x)\,\mathrm{div}\,X(x)\,dV = -\int_M \langle Z(x), X(x)\rangle\,dV$. -/
def HasWeakGradient [IsManifold I 2 M] [SigmaCompactSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    [MeasurableSpace M] [BorelSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (f : M → ℝ) (Z : (x : M) → TangentSpace I x) : Prop :=
  ∀ X : (x : M) → TangentSpace I x,
    ContMDiff I I.tangent 1 (T% X) → HasCompactSupport (β := E) X →
      ∫ x, f x * TauCeti.Manifold.divergence I X x ∂TauCeti.riemannianVolume I M =
        -∫ x, inner ℝ (Z x) (X x) ∂TauCeti.riemannianVolume I M

/-- Unfolding characterization of `HasWeakGradient`. -/
theorem hasWeakGradient_iff [IsManifold I 2 M] [SigmaCompactSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    [MeasurableSpace M] [BorelSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {f : M → ℝ} {Z : (x : M) → TangentSpace I x} :
    HasWeakGradient I f Z ↔
      ∀ X : (x : M) → TangentSpace I x,
        ContMDiff I I.tangent 1 (T% X) → HasCompactSupport (β := E) X →
          ∫ x, f x * TauCeti.Manifold.divergence I X x ∂TauCeti.riemannianVolume I M =
            -∫ x, inner ℝ (Z x) (X x) ∂TauCeti.riemannianVolume I M := by rfl

/-- **Classical weak-gradient compatibility (`main.tex:661–666`)**: for every $C^1$ function $f$ on
a smooth boundaryless Riemannian manifold $(M, g)$, the classical gradient `mgradient I f` is a
weak gradient of $f$. -/
theorem hasWeakGradient_mgradient [I.Boundaryless] [IsManifold I 2 M] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    [MeasurableSpace M] [BorelSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 1 f) :
    HasWeakGradient I f (TauCeti.Manifold.mgradient I f) := by
  rw [hasWeakGradient_iff]
  intro X hX hXc
  simpa only [TauCeti.Manifold.inner_mgradient] using
    TauCeti.Manifold.integral_mul_divergence_of_hasCompactSupport_right hf hX hXc

/-- **Dirichlet bilinear form** $D[f, h] := \int_M \langle \nabla f, \nabla h\rangle\,dV$
(`main.tex:669`). -/
def dirichletBilinear [IsManifold I 1 M] [SigmaCompactSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [MeasurableSpace M] [BorelSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (f h : M → ℝ) : ℝ :=
  ∫ x, inner ℝ (TauCeti.Manifold.mgradient I f x) (TauCeti.Manifold.mgradient I h x)
    ∂TauCeti.riemannianVolume I M

/-- Unfolding identity for `dirichletBilinear`. -/
theorem dirichletBilinear_def [IsManifold I 1 M] [SigmaCompactSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [MeasurableSpace M] [BorelSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (f h : M → ℝ) :
    dirichletBilinear I f h =
      ∫ x, inner ℝ (TauCeti.Manifold.mgradient I f x) (TauCeti.Manifold.mgradient I h x)
        ∂TauCeti.riemannianVolume I M := by rfl

/-- Symmetry $D[f, h] = D[h, f]$ of `dirichletBilinear`. -/
theorem dirichletBilinear_comm [IsManifold I 1 M] [SigmaCompactSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [MeasurableSpace M] [BorelSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (f h : M → ℝ) :
    dirichletBilinear I f h = dirichletBilinear I h f := by
  rw [dirichletBilinear_def, dirichletBilinear_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  exact real_inner_comm _ _

/-- **Dirichlet energy** $D[f, f] = \int_M \|\nabla f\|^2\,dV$ (`main.tex:669`). -/
def dirichletEnergy [IsManifold I 1 M] [SigmaCompactSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [MeasurableSpace M] [BorelSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (f : M → ℝ) : ℝ :=
  dirichletBilinear I f f

/-- Norm-squared integral representation of `dirichletEnergy`. -/
theorem dirichletEnergy_eq_integral_norm_sq [IsManifold I 1 M] [SigmaCompactSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [MeasurableSpace M] [BorelSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (f : M → ℝ) :
    dirichletEnergy I f =
      ∫ x, ‖TauCeti.Manifold.mgradient I f x‖ ^ 2 ∂TauCeti.riemannianVolume I M := by
  rw [dirichletEnergy, dirichletBilinear_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  exact real_inner_self_eq_norm_sq _

/-- Nonnegativity $D[f, f] \ge 0$ of `dirichletEnergy`. -/
theorem dirichletEnergy_nonneg [IsManifold I 1 M] [SigmaCompactSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [MeasurableSpace M] [BorelSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (f : M → ℝ) :
    0 ≤ dirichletEnergy I f := by
  rw [dirichletEnergy_eq_integral_norm_sq]
  exact integral_nonneg fun _ ↦ sq_nonneg _

/-- Quadratic scaling $D[c f, c f] = c^2 D[f, f]$ of `dirichletEnergy`. -/
theorem dirichletEnergy_smul [IsManifold I 1 M] [SigmaCompactSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [MeasurableSpace M] [BorelSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (c : ℝ) (f : M → ℝ) :
    dirichletEnergy I (c • f) = c ^ 2 * dirichletEnergy I f := by
  rw [dirichletEnergy_eq_integral_norm_sq, dirichletEnergy_eq_integral_norm_sq,
    ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  have hsmul : TauCeti.Manifold.mgradient I (c • f) x = c • TauCeti.Manifold.mgradient I f x := by
    rw [TauCeti.Manifold.mgradient_def, TauCeti.Manifold.mgradient_def,
      TauCeti.mvfderiv_const_smul_field, map_smul]
  rw [hsmul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]

/-- **Genuine classical Dirichlet pairing** (`main.tex:674` repaired for $\Delta_g$): for compactly
supported $f \in C^1(M)$ and $\varphi \in C^2(M)$ on a boundaryless Riemannian manifold $(M, g)$,
$(\Delta_g \varphi, f)_{L^2} = -D[\varphi, f]$. -/
theorem l2Inner_laplaceBeltrami_eq_neg_dirichletBilinear [I.Boundaryless]
    [IsManifold I 1 M] [IsManifold I 2 M] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    [MeasurableSpace M] [BorelSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {φ f : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) 2 φ) (hf : ContMDiff I 𝓘(ℝ) 1 f)
    (hfc : HasCompactSupport f) :
    l2Inner (TauCeti.riemannianVolume I M) (TauCeti.Manifold.laplaceBeltrami I φ) f =
      -dirichletBilinear I φ f := by
  rw [l2Inner_def, dirichletBilinear_comm, dirichletBilinear_def]
  have hg := TauCeti.Manifold.integral_mul_laplaceBeltrami hf hfc hφ
  have hcomm : (fun x ↦ TauCeti.Manifold.laplaceBeltrami I φ x * f x) =
      fun x ↦ f x * TauCeti.Manifold.laplaceBeltrami I φ x := by
    ext x; ring
  rw [hcomm, hg]

/-- Literal claimed 2-radical Dirichlet pairing $(\mathfrak{D}\varphi, f) = -D[\varphi, f]$
(`main.tex:674`) for compactly supported smooth functions on $(M, g)$. -/
def ClaimedRadicalDirichletPairing [IsManifold I 1 M] [IsManifold I 2 M] [SigmaCompactSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    [MeasurableSpace M] [BorelSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] : Prop :=
  ∀ φ f : M → ℝ, ContMDiff I 𝓘(ℝ) 2 φ → ContMDiff I 𝓘(ℝ) 1 f → HasCompactSupport f →
    l2Inner (TauCeti.riemannianVolume I M) (radicalLaplaceBeltrami I φ) f =
      -dirichletBilinear I φ f

end WeakGradientAndDirichlet

/-- **Unconditional disproof of `ClaimedRadicalDirichletPairing` (`main.tex:674`) on
$\mathbb{R}^{n+1}$**: for a nonnegative smooth bump function $\varphi = f = b \ge 0$, the left-hand
side $(\mathfrak{D}b, b) \ge 0$ while $-D[b, b] = -\int \|\nabla b\|^2 < 0$. -/
theorem not_claimedRadicalDirichletPairing_euclidean (n : ℕ) :
    ¬ ClaimedRadicalDirichletPairing 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
        (M := EuclideanSpace ℝ (Fin (n + 1))) := by
  intro hpair
  let F := EuclideanSpace ℝ (Fin (n + 1))
  let I := (𝓘(ℝ, F) : ModelWithCorners ℝ F F)
  let μ := TauCeti.riemannianVolume I F
  have _ : μ.IsOpenPosMeasure := isOpenPosMeasure_riemannianVolume (M := F) I
  let b : ContDiffBump (0 : F) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let f : F → ℝ := b
  have hf_cd2 : ContDiff ℝ 2 f := b.contDiff (n := (2 : ℕ))
  have hf_md2 : ContMDiff I 𝓘(ℝ) 2 f := contMDiff_iff_contDiff.mpr hf_cd2
  have hf_md1 : ContMDiff I 𝓘(ℝ) 1 f := hf_md2.of_le (by norm_num)
  have hfc : HasCompactSupport f := b.hasCompactSupport
  have hspec := hpair f f hf_md2 hf_md1 hfc
  have hlhs_nonneg : 0 ≤ l2Inner μ (radicalLaplaceBeltrami I f) f := by
    rw [l2Inner_def]
    exact integral_nonneg fun x ↦ mul_nonneg (radicalLaplaceBeltrami_nonneg I f x) b.nonneg
  have hrhs_nonneg : 0 ≤ dirichletEnergy I f := dirichletEnergy_nonneg I f
  change l2Inner μ (radicalLaplaceBeltrami I f) f = -dirichletEnergy I f at hspec
  have henergy0 : dirichletEnergy I f = 0 := by linarith
  rw [dirichletEnergy_eq_integral_norm_sq] at henergy0
  have hcont_gn : Continuous (fun x : F ↦ ‖TauCeti.Manifold.mgradient I f x‖ ^ 2) :=
    TauCeti.Manifold.continuous_norm_sq_mgradient hf_md1
  have hint_gn : Integrable (fun x : F ↦ ‖TauCeti.Manifold.mgradient I f x‖ ^ 2) μ := by
    have hcs_gn : HasCompactSupport (fun x : F ↦ ‖TauCeti.Manifold.mgradient I f x‖ ^ 2) := by
      have heq_in : (fun x : F ↦ ‖TauCeti.Manifold.mgradient I f x‖ ^ 2) =
          fun x : F ↦ inner ℝ (TauCeti.Manifold.mgradient I f x)
            (TauCeti.Manifold.mgradient I f x) := by
        ext x; exact (real_inner_self_eq_norm_sq _).symm
      rw [heq_in]
      exact hfc.inner_mgradient _
    exact hcont_gn.integrable_of_hasCompactSupport hcs_gn
  have hgn_zero := eq_zero_of_integral_eq_zero_of_nonneg hcont_gn (fun _ ↦ sq_nonneg _)
    hint_gn henergy0
  let e₀ : F := EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)
  let γ : ℝ → F := fun t ↦ t • e₀
  have hderiv_γ (t : ℝ) : HasDerivAt (f ∘ γ) 0 t := by
    have hdγ : HasDerivAt γ e₀ t := by simpa using (hasDerivAt_id t).smul_const e₀
    have hdf : DifferentiableAt ℝ f (γ t) := hf_cd2.differentiable (by norm_num) (γ t)
    have hcomp := hdf.hasFDerivAt.comp_hasDerivAt t hdγ
    have hval : fderiv ℝ f (γ t) e₀ = 0 := by
      have hm : TauCeti.Manifold.mgradient I f (γ t) = 0 :=
        norm_eq_zero.mp (sq_eq_zero_iff.mp (hgn_zero (γ t)))
      have hm0 : mvfderiv I f (γ t) = 0 :=
        (TauCeti.Manifold.mgradient_eq_zero_iff (I := I) (f := f) (x := γ t)).mp hm
      let v : TangentSpace I (γ t) := (NormedSpace.fromTangentSpace (𝕜 := ℝ) (γ t)).symm e₀
      have hv : mvfderiv I f (γ t) v = 0 := by rw [hm0]; rfl
      rw [mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply] at hv
      simpa [v] using hv
    rwa [hval] at hcomp
  have hconst : (f ∘ γ) 3 = (f ∘ γ) 0 := by
    have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 3)
      (fun t _ ↦ hderiv_γ t) intervalIntegrable_const
    rw [intervalIntegral.integral_zero] at hsub
    linarith
  have hf0 : (f ∘ γ) 0 = 1 := by
    simp only [Function.comp_apply, γ, zero_smul]
    exact b.one_of_mem_closedBall (mem_closedBall_self zero_le_one)
  have hf3 : (f ∘ γ) 3 = 0 := by
    simp only [Function.comp_apply, γ]
    apply b.zero_of_le_dist
    rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]
    have he0 : ‖e₀‖ = 1 := by
      rw [EuclideanSpace.norm_eq, Finset.sum_eq_single (0 : Fin (n + 1))]
      · simp [e₀]
      · intro i _ hi0; simp [e₀, hi0]
      · intro h0; exact absurd (Finset.mem_univ _) h0
    rw [he0, mul_one]
    exact (by norm_num : (2 : ℝ) ≤ 3)
  linarith

/-! ### 2. Rayleigh Quotient Audit (`main.tex:685–703`) and Genuine Nonlinear Radical Quotient -/

section RayleighQuotient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] [SigmaCompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [MeasurableSpace M] [BorelSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- Classical **Rayleigh quotient** $R(f) = D[f, f] / \|f\|_{L^2}^2$ (`main.tex:687`). -/
def rayleighQuotient (f : M → ℝ) : ℝ :=
  dirichletEnergy I f / l2EnergySq (TauCeti.riemannianVolume I M) f

/-- Unfolding identity for `rayleighQuotient`. -/
theorem rayleighQuotient_def (f : M → ℝ) :
    rayleighQuotient I f =
      dirichletEnergy I f / l2EnergySq (TauCeti.riemannianVolume I M) f := by rfl

/-- Nonnegativity of `rayleighQuotient`. -/
theorem rayleighQuotient_nonneg (f : M → ℝ) :
    0 ≤ rayleighQuotient I f :=
  div_nonneg (dirichletEnergy_nonneg I f) (l2EnergySq_nonneg _ f)

/-- **Exact $0$-homogeneity of `rayleighQuotient`**: for every $c \ne 0$,
$R(c \cdot f) = R(f)$, in direct conflict with the $(-1/2)$-homogeneity of 2-radical eigenvalues! -/
theorem rayleighQuotient_smul {c : ℝ} (hc : c ≠ 0) (f : M → ℝ) :
    rayleighQuotient I (c • f) = rayleighQuotient I f := by
  rw [rayleighQuotient_def, rayleighQuotient_def, dirichletEnergy_smul]
  have hl2 : l2EnergySq (TauCeti.riemannianVolume I M) (c • f) =
      c ^ 2 * l2EnergySq (TauCeti.riemannianVolume I M) f := by
    rw [l2EnergySq_def, l2EnergySq_def, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  rw [hl2, mul_div_mul_left _ _ (pow_ne_zero 2 hc)]

/-- Restricted-domain classical Rayleigh quotient
$R_\Omega(f) = \int_\Omega \|\nabla f\|^2\,dV / \int_\Omega f^2\,dV$ (`main.tex:687`). -/
def rayleighQuotientOn (Ω : Set M) (f : M → ℝ) : ℝ :=
  (∫ x, ‖TauCeti.Manifold.mgradient I f x‖ ^ 2 ∂(TauCeti.riemannianVolume I M).restrict Ω) /
    l2EnergySq ((TauCeti.riemannianVolume I M).restrict Ω) f

/-- $0$-homogeneity of `rayleighQuotientOn`. -/
theorem rayleighQuotientOn_smul {Ω : Set M} {c : ℝ} (hc : c ≠ 0) (f : M → ℝ) :
    rayleighQuotientOn I Ω (c • f) = rayleighQuotientOn I Ω f := by
  unfold rayleighQuotientOn
  have hnum : (∫ x, ‖TauCeti.Manifold.mgradient I (c • f) x‖ ^ 2
      ∂(TauCeti.riemannianVolume I M).restrict Ω) =
      c ^ 2 * ∫ x, ‖TauCeti.Manifold.mgradient I f x‖ ^ 2
        ∂(TauCeti.riemannianVolume I M).restrict Ω := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    have hsmul : TauCeti.Manifold.mgradient I (c • f) x = c • TauCeti.Manifold.mgradient I f x := by
      rw [TauCeti.Manifold.mgradient_def, TauCeti.Manifold.mgradient_def,
        TauCeti.mvfderiv_const_smul_field, map_smul]
    rw [hsmul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hden : l2EnergySq ((TauCeti.riemannianVolume I M).restrict Ω) (c • f) =
      c ^ 2 * l2EnergySq ((TauCeti.riemannianVolume I M).restrict Ω) f := by
    rw [l2EnergySq_def, l2EnergySq_def, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  rw [hnum, hden, mul_div_mul_left _ _ (pow_ne_zero 2 hc)]

end RayleighQuotient

section RadicalQuotient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] [IsManifold I 2 M] [SigmaCompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  [MeasurableSpace M] [BorelSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- Literal **Theorem 3** Rayleigh equality claim (`main.tex:685–689`): on every 2-radical
eigenpair $(\mu, \varphi)$, the linear Rayleigh quotient $R_\Omega(\varphi)$ equals $\mu$. -/
def ClaimedRadicalRayleighEquality (Ω : Set M) (𝒜 : Set (M → ℝ)) : Prop :=
  ∀ (μ : ℝ) (φ : M → ℝ), IsRadicalEigenpairOn I Ω 𝒜 μ φ → rayleighQuotientOn I Ω φ = μ

/-- **Scaling refutation of Theorem 3 (`main.tex:685–689`)**: on *any* $(\Omega, \mathcal{A})$
where $\mathcal{A}$ is a positive cone admitting at least one positive 2-radical eigenpair
$(\mu_0, \varphi_0)$, `ClaimedRadicalRayleighEquality` is false because rescaling by $c = 4$ gives a
second eigenpair $(\mu_0 / 2, 4\varphi_0)$ with identical Rayleigh quotient! -/
theorem not_claimedRadicalRayleighEquality_of_exists_pos {Ω : Set M} {𝒜 : Set (M → ℝ)}
    (hcone : IsPositiveCone 𝒜) {μ₀ : ℝ} (hμ₀ : 0 < μ₀) {φ₀ : M → ℝ}
    (hpair : IsRadicalEigenpairOn I Ω 𝒜 μ₀ φ₀) :
    ¬ ClaimedRadicalRayleighEquality I Ω 𝒜 := by
  intro hray
  have h1 : rayleighQuotientOn I Ω φ₀ = μ₀ := hray μ₀ φ₀ hpair
  have hpair4 := isRadicalEigenpairOn_smul I hcone (by norm_num : (0 : ℝ) < 4) hpair
  have h2 : rayleighQuotientOn I Ω ((4 : ℝ) • φ₀) = μ₀ / Real.sqrt 4 :=
    hray (μ₀ / Real.sqrt 4) ((4 : ℝ) • φ₀) hpair4
  rw [rayleighQuotientOn_smul I (by norm_num : (4 : ℝ) ≠ 0) φ₀, h1] at h2
  have hs4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  rw [hs4] at h2
  linarith

/-- **Genuine nonlinear 2-radical quotient** on $\Omega \subseteq M$ (sharp replacement for
Theorem 3):
$$
  R_{\mathfrak{D}, \Omega}(f) :=
    \sqrt{\frac{\int_\Omega (\mathfrak{D}f)^2\,dV}{\int_\Omega f^2\,dV}}
    = \sqrt{\frac{\int_\Omega |\Delta_g f|\,dV}{\int_\Omega f^2\,dV}}.
$$ -/
def radicalQuotientOn (Ω : Set M) (f : M → ℝ) : ℝ :=
  Real.sqrt (l2EnergySq ((TauCeti.riemannianVolume I M).restrict Ω) (radicalLaplaceBeltrami I f) /
    l2EnergySq ((TauCeti.riemannianVolume I M).restrict Ω) f)

/-- Unfolding identity for `radicalQuotientOn`. -/
theorem radicalQuotientOn_def (Ω : Set M) (f : M → ℝ) :
    radicalQuotientOn I Ω f =
      Real.sqrt
        (l2EnergySq ((TauCeti.riemannianVolume I M).restrict Ω) (radicalLaplaceBeltrami I f) /
          l2EnergySq ((TauCeti.riemannianVolume I M).restrict Ω) f) := by rfl

/-- Nonnegativity of `radicalQuotientOn`. -/
theorem radicalQuotientOn_nonneg (Ω : Set M) (f : M → ℝ) :
    0 ≤ radicalQuotientOn I Ω f :=
  Real.sqrt_nonneg _

/-- **Exact $(-1/2)$-homogeneity of `radicalQuotientOn`**: for every $c \ne 0$ and $f \in C^2(M)$,
$R_{\mathfrak{D}, \Omega}(c \cdot f) = R_{\mathfrak{D}, \Omega}(f) / \sqrt{|c|}$, matching the exact
scaling law of 2-radical eigenvalues! -/
theorem radicalQuotientOn_smul (Ω : Set M) {c : ℝ} (hc : c ≠ 0) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) 2 f) :
    radicalQuotientOn I Ω (c • f) = radicalQuotientOn I Ω f / Real.sqrt |c| := by
  rw [radicalQuotientOn_def, radicalQuotientOn_def]
  let ν := (TauCeti.riemannianVolume I M).restrict Ω
  have hnum : l2EnergySq ν (radicalLaplaceBeltrami I (c • f)) =
      |c| * l2EnergySq ν (radicalLaplaceBeltrami I f) := by
    rw [l2EnergySq_def, l2EnergySq_def, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [radicalLaplaceBeltrami_smul I c hf x, mul_pow, Real.sq_sqrt (abs_nonneg c)]
  have hden : l2EnergySq ν (c • f) = |c| ^ 2 * l2EnergySq ν f := by
    rw [l2EnergySq_def, l2EnergySq_def, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only [Pi.smul_apply, smul_eq_mul, sq_abs]
    ring
  have habs_pos : 0 < |c| := abs_pos.mpr hc
  have hdiv : |c| * l2EnergySq ν (radicalLaplaceBeltrami I f) / (|c| ^ 2 * l2EnergySq ν f) =
      (l2EnergySq ν (radicalLaplaceBeltrami I f) / l2EnergySq ν f) / |c| := by
    field_simp [ne_of_gt habs_pos]
  rw [hnum, hden, hdiv, Real.sqrt_div (div_nonneg (l2EnergySq_nonneg _ _) (l2EnergySq_nonneg _ _))]

/-- **Exact eigenvalue identity for `radicalQuotientOn`** (genuine nonlinear replacement for
Theorem 3): if $(\mu, \varphi)$ satisfies $\mu \ge 0$ and $\mathfrak{D}\varphi + \mu\varphi = 0$ on
a measurable set $\Omega \subseteq M$ with $0 < \int_\Omega \varphi^2\,dV$, then
$R_{\mathfrak{D}, \Omega}(\varphi) = \mu$. -/
theorem radicalQuotientOn_eq_eigenvalue {Ω : Set M} (hΩ : MeasurableSet Ω) {μ : ℝ} (hμ : 0 ≤ μ)
    {φ : M → ℝ} (heq : ∀ x ∈ Ω, radicalLaplaceBeltrami I φ x + μ * φ x = 0)
    (hl2_pos : 0 < l2EnergySq ((TauCeti.riemannianVolume I M).restrict Ω) φ) :
    radicalQuotientOn I Ω φ = μ := by
  rw [radicalQuotientOn_def]
  let ν := (TauCeti.riemannianVolume I M).restrict Ω
  have hnum : l2EnergySq ν (radicalLaplaceBeltrami I φ) = μ ^ 2 * l2EnergySq ν φ := by
    rw [l2EnergySq_def, l2EnergySq_def, ← integral_const_mul]
    refine setIntegral_congr_fun hΩ fun x hx ↦ ?_
    have hr : radicalLaplaceBeltrami I φ x = -(μ * φ x) := by linarith [heq x hx]
    change radicalLaplaceBeltrami I φ x ^ 2 = μ ^ 2 * φ x ^ 2
    rw [hr]
    ring
  rw [hnum, mul_div_cancel_right₀ (μ ^ 2) (ne_of_gt hl2_pos), Real.sqrt_sq hμ]

end RadicalQuotient

/-- **Unconditional disproof of `ClaimedRadicalRayleighEquality` (`main.tex:685–703`)** on
$(0, 1) \subseteq \mathbb{R}$ under the genuine 1D Dirichlet boundary-condition cone
`dirichletCone1D 0 1` ($\varphi(0) = \varphi(1) = 0$) via `dirichletRadicalWitness 0 1`. -/
theorem not_claimedRadicalRayleighEquality :
    ¬ ClaimedRadicalRayleighEquality 𝓘(ℝ, ℝ) (Set.Ioo (0 : ℝ) 1) (dirichletCone1D 0 1) :=
  not_claimedRadicalRayleighEquality_of_exists_pos 𝓘(ℝ, ℝ) (isPositiveCone_dirichletCone1D 0 1)
    (mul_pos two_pos dirichletHalfPeriod_pos)
    isRadicalEigenpairOn_dirichletRadicalWitness_unit

/-- Concrete non-vacuity witness for `radicalQuotientOn_eq_eigenvalue` on
$(0, 1) \subseteq \mathbb{R}$ using `interiorRadicalWitness 1`. -/
theorem exists_radicalQuotientOn_eigenvalue_witness :
    ∃ (μ : ℝ) (φ : ℝ → ℝ),
      0 < μ ∧ ContDiff ℝ ∞ φ ∧
      IsRadicalEigenpairOn 𝓘(ℝ, ℝ) (Set.Ioo (0 : ℝ) 1) Set.univ μ φ ∧
      0 < l2EnergySq ((TauCeti.riemannianVolume 𝓘(ℝ, ℝ) ℝ).restrict (Set.Ioo 0 1)) φ ∧
      radicalQuotientOn 𝓘(ℝ, ℝ) (Set.Ioo 0 1) φ = μ := by
  let φ := interiorRadicalWitness 1
  let μ := Real.sqrt (6 / 1)
  let ν := (TauCeti.riemannianVolume 𝓘(ℝ, ℝ) ℝ).restrict (Set.Ioo (0 : ℝ) 1)
  have hpair := isRadicalEigenpairOn_interiorRadicalWitness zero_lt_one
  have hcd : ContDiff ℝ ∞ φ := contDiff_interiorRadicalWitness 1
  have hcs : HasCompactSupport φ := hasCompactSupport_interiorRadicalWitness 1
  have hl2_pos : 0 < l2EnergySq ν φ := by
    have _ : (TauCeti.riemannianVolume 𝓘(ℝ, ℝ) ℝ).IsOpenPosMeasure :=
      isOpenPosMeasure_riemannianVolume 𝓘(ℝ, ℝ)
    rw [l2EnergySq_def]
    have hsq_cont : Continuous (fun x : ℝ ↦ φ x ^ 2) := hcd.continuous.pow 2
    have hsq_cs : HasCompactSupport (fun x : ℝ ↦ φ x ^ 2) := by
      have hm : (fun x : ℝ ↦ φ x ^ 2) = φ * φ := by ext x; exact sq (φ x)
      rw [hm]
      exact hcs.mul_right
    have hint : IntegrableOn (fun x : ℝ ↦ φ x ^ 2) (Set.Ioo 0 1)
        (TauCeti.riemannianVolume 𝓘(ℝ, ℝ) ℝ) :=
      (hsq_cont.integrable_of_hasCompactSupport hsq_cs).integrableOn
    rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _) hint]
    have hopen : IsOpen (Function.support (fun x : ℝ ↦ φ x ^ 2) ∩ Set.Ioo 0 1) :=
      hsq_cont.isOpen_support.inter isOpen_Ioo
    have hne : (Function.support (fun x : ℝ ↦ φ x ^ 2) ∩ Set.Ioo 0 1).Nonempty := by
      refine ⟨1 / 2, ?_, by norm_num⟩
      rw [Function.mem_support]
      apply pow_ne_zero 2
      dsimp [φ]
      rw [interiorRadicalWitness_eq_on_Icc 1 ⟨by norm_num, by norm_num⟩]
      norm_num
    exact pos_iff_ne_zero.mpr (hopen.measure_ne_zero _ hne)
  refine ⟨μ, φ, by positivity, hcd, hpair, hl2_pos, ?_⟩
  exact radicalQuotientOn_eq_eigenvalue 𝓘(ℝ, ℝ) measurableSet_Ioo (Real.sqrt_nonneg _)
    ((isRadicalEigenpairOn_iff 𝓘(ℝ, ℝ)).mp hpair).2.2.2.2 hl2_pos

/-! ### 3. Finite-Mode Rayleigh–Ritz & Courant–Fischer Min-Max (`main.tex:696–750`) -/

/-- Spectral quadratic form $Q_\sigma(a) = \sum_j \sigma(j) a_j^2$ on `Fin n → ℝ`
(`main.tex:699, 718, 738`). -/
def spectralQuadForm {n : ℕ} (σ : Fin n → ℝ) (a : Fin n → ℝ) : ℝ :=
  ∑ j : Fin n, σ j * a j ^ 2

/-- Euclidean coordinate norm-squared $\sum_j a_j^2$ on `Fin n → ℝ`. -/
def coordNormSq {n : ℕ} (a : Fin n → ℝ) : ℝ :=
  ∑ j : Fin n, a j ^ 2

/-- **Genuine finite-mode Rayleigh–Ritz bounds (`main.tex:696–703`)**: if $\sigma : \mathrm{Fin}\;
(n + 1) \to \mathbb{R}$ is monotone and $\sum_j a_j^2 > 0$, then
$\sigma(0) \le Q_\sigma(a) / \sum_j a_j^2 \le \sigma(n)$. -/
theorem finiteMode_rayleigh_bounds {n : ℕ} {σ : Fin (n + 1) → ℝ} (hσ : Monotone σ)
    {a : Fin (n + 1) → ℝ} (ha : 0 < coordNormSq a) :
    σ 0 ≤ spectralQuadForm σ a / coordNormSq a ∧
      spectralQuadForm σ a / coordNormSq a ≤ σ (Fin.last n) := by
  have hlow : σ 0 * coordNormSq a ≤ spectralQuadForm σ a := by
    unfold coordNormSq spectralQuadForm
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    exact mul_le_mul_of_nonneg_right (hσ (Fin.zero_le j)) (sq_nonneg _)
  have hhigh : spectralQuadForm σ a ≤ σ (Fin.last n) * coordNormSq a := by
    unfold coordNormSq spectralQuadForm
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    exact mul_le_mul_of_nonneg_right (hσ (Fin.le_last j)) (sq_nonneg _)
  exact ⟨(le_div_iff₀ ha).mpr hlow, (div_le_iff₀ ha).mpr hhigh⟩

/-- Lower $(k + 1)$-dimensional coordinate subspace $\{f \mid \forall j > k,\; f_j = 0\} \le
(\mathrm{Fin}\;n \to \mathbb{R})$. -/
def lowerCoordSubmodule (n : ℕ) (k : Fin n) : Submodule ℝ (Fin n → ℝ) where
  carrier := {f : Fin n → ℝ | ∀ j : Fin n, k.val < j.val → f j = 0}
  add_mem' hf hg j hj := by simp [hf j hj, hg j hj]
  zero_mem' _ _ := rfl
  smul_mem' c f hf j hj := by simp [hf j hj]

/-- Upper $(n - k)$-dimensional coordinate subspace $\{f \mid \forall j < k,\; f_j = 0\} \le
(\mathrm{Fin}\;n \to \mathbb{R})$. -/
def upperCoordSubmodule (n : ℕ) (k : Fin n) : Submodule ℝ (Fin n → ℝ) where
  carrier := {f : Fin n → ℝ | ∀ j : Fin n, j.val < k.val → f j = 0}
  add_mem' hf hg j hj := by simp [hf j hj, hg j hj]
  zero_mem' _ _ := rfl
  smul_mem' c f hf j hj := by simp [hf j hj]

/-- Exact dimension $\dim_{\mathbb{R}} (\mathrm{lowerCoordSubmodule}\;n\;k) = k + 1$. -/
theorem finrank_lowerCoordSubmodule (n : ℕ) (k : Fin n) :
    Module.finrank ℝ (lowerCoordSubmodule n k) = k.val + 1 := by
  let e : (Fin (k.val + 1) → ℝ) ≃ₗ[ℝ] lowerCoordSubmodule n k :=
    { toFun := fun g ↦ ⟨fun j ↦ if h : j.val < k.val + 1 then g ⟨j.val, h⟩ else 0,
        fun j hj ↦ by simp [show ¬(j.val < k.val + 1) by omega]⟩
      map_add' := fun g₁ g₂ ↦ by
        ext j; dsimp; split_ifs <;> simp
      map_smul' := fun c g ↦ by
        ext j; dsimp; split_ifs <;> simp
      invFun := fun f i ↦ f.1 ⟨i.val, by omega⟩
      left_inv := fun g ↦ by
        ext i; dsimp
        split_ifs with h
        · rfl
        · omega
      right_inv := fun f ↦ by
        ext j; dsimp
        split_ifs with h
        · rfl
        · exact (f.2 j (by omega)).symm }
  rw [← e.finrank_eq, Module.finrank_fin_fun]

/-- Exact dimension $\dim_{\mathbb{R}} (\mathrm{upperCoordSubmodule}\;n\;k) = n - k$. -/
theorem finrank_upperCoordSubmodule (n : ℕ) (k : Fin n) :
    Module.finrank ℝ (upperCoordSubmodule n k) = n - k.val := by
  let e : (Fin (n - k.val) → ℝ) ≃ₗ[ℝ] upperCoordSubmodule n k :=
    { toFun := fun g ↦ ⟨fun j ↦ if h : k.val ≤ j.val then g ⟨j.val - k.val, by omega⟩ else 0,
        fun j hj ↦ by simp [show ¬(k.val ≤ j.val) by omega]⟩
      map_add' := fun g₁ g₂ ↦ by
        ext j; dsimp; split_ifs <;> simp
      map_smul' := fun c g ↦ by
        ext j; dsimp; split_ifs <;> simp
      invFun := fun f i ↦ f.1 ⟨k.val + i.val, by omega⟩
      left_inv := fun g ↦ by
        ext i; dsimp
        split_ifs with h
        · exact congrArg g (Fin.ext (by dsimp; omega))
        · omega
      right_inv := fun f ↦ by
        ext j; dsimp
        split_ifs with h
        · exact congrArg f.1 (Fin.ext (by dsimp; omega))
        · exact (f.2 j (by omega)).symm }
  rw [← e.finrank_eq, Module.finrank_fin_fun]

/-- If `a : Fin n → ℝ` is nonzero, then `0 < coordNormSq a`. -/
theorem coordNormSq_pos_of_ne_zero {n : ℕ} {a : Fin n → ℝ} (ha : a ≠ 0) :
    0 < coordNormSq a := by
  have hex : ∃ j : Fin n, a j ≠ 0 := by
    by_contra hall
    push Not at hall
    exact ha (funext hall)
  rcases hex with ⟨j₀, hj₀⟩
  unfold coordNormSq
  exact Finset.sum_pos' (fun j _ ↦ sq_nonneg (a j)) ⟨j₀, Finset.mem_univ j₀, sq_pos_of_ne_zero hj₀⟩

/-- **Courant–Fischer Min-Max Subspace Intersection Theorem (`main.tex:726–750` repaired)**: for
every monotone spectrum $\sigma : \mathrm{Fin}\;n \to \mathbb{R}$, index $k : \mathrm{Fin}\;n$, and
subspace $W \le (\mathrm{Fin}\;n \to \mathbb{R})$ of dimension $\ge k + 1$, there exists a nonzero
vector $a \in W$ with $\sigma(k) \le Q_\sigma(a) / \|a\|^2$; and for
$W = \mathrm{lowerCoordSubmodule}\;n\;k$ ($\dim W = k + 1$), every nonzero $a \in W$ satisfies
$Q_\sigma(a) / \|a\|^2 \le \sigma(k)$. -/
theorem finiteMode_minMax_lower_witness {n : ℕ} {σ : Fin n → ℝ} (hσ : Monotone σ) (k : Fin n) :
    (∀ W : Submodule ℝ (Fin n → ℝ), k.val + 1 ≤ Module.finrank ℝ W →
      ∃ a ∈ W, 0 < coordNormSq a ∧ σ k ≤ spectralQuadForm σ a / coordNormSq a) ∧
    (Module.finrank ℝ (lowerCoordSubmodule n k) = k.val + 1 ∧
      ∀ a ∈ lowerCoordSubmodule n k, 0 < coordNormSq a →
        spectralQuadForm σ a / coordNormSq a ≤ σ k) := by
  refine ⟨?_, finrank_lowerCoordSubmodule n k, ?_⟩
  · intro W hW
    let U := upperCoordSubmodule n k
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq W U
    have hsup_le : Module.finrank ℝ ↑(W ⊔ U) ≤ n := by
      simpa [Module.finrank_fin_fun] using Submodule.finrank_le (W ⊔ U)
    have hU_dim : Module.finrank ℝ U = n - k.val := finrank_upperCoordSubmodule n k
    have hinf_pos : 0 < Module.finrank ℝ ↑(W ⊓ U) := by
      have hk_lt : k.val < n := k.isLt
      omega
    have hinf_ne_bot : W ⊓ U ≠ ⊥ := by
      intro hbot
      rw [hbot, finrank_bot] at hinf_pos
      exact Nat.lt_irrefl 0 hinf_pos
    rcases (Submodule.ne_bot_iff (W ⊓ U)).mp hinf_ne_bot with ⟨a, ⟨haW, haU⟩, ha_ne⟩
    have ha_pos : 0 < coordNormSq a := coordNormSq_pos_of_ne_zero ha_ne
    refine ⟨a, haW, ha_pos, (le_div_iff₀ ha_pos).mpr ?_⟩
    unfold coordNormSq spectralQuadForm
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    by_cases hjk : j.val < k.val
    · have haj0 : a j = 0 := haU j hjk
      simp [haj0]
    · have hkj : k ≤ j := Fin.le_def.mpr (Nat.le_of_not_lt hjk)
      exact mul_le_mul_of_nonneg_right (hσ hkj) (sq_nonneg _)
  · intro a haL ha_pos
    rw [div_le_iff₀ ha_pos]
    unfold coordNormSq spectralQuadForm
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    by_cases hkj : k.val < j.val
    · have haj0 : a j = 0 := haL j hkj
      simp [haj0]
    · have hjk : j ≤ k := Fin.le_def.mpr (Nat.le_of_not_lt hkj)
      exact mul_le_mul_of_nonneg_right (hσ hjk) (sq_nonneg _)

/-- **Courant–Fischer Max-Min Subspace Intersection Theorem (`main.tex:710–724` repaired)**: for
every monotone spectrum $\sigma : \mathrm{Fin}\;n \to \mathbb{R}$, index $k : \mathrm{Fin}\;n$, and
subspace $V \le (\mathrm{Fin}\;n \to \mathbb{R})$ of dimension $\ge n - k$ (such as the orthogonal
complement of any $k$-dimensional constraint space), there exists a nonzero vector $a \in V$ with
$Q_\sigma(a) / \|a\|^2 \le \sigma(k)$; and on $V = \mathrm{upperCoordSubmodule}\;n\;k$
($\dim V = n - k$), every nonzero $a \in V$ satisfies $\sigma(k) \le Q_\sigma(a) / \|a\|^2$. -/
theorem finiteMode_maxMin_upper_witness {n : ℕ} {σ : Fin n → ℝ} (hσ : Monotone σ) (k : Fin n) :
    (∀ V : Submodule ℝ (Fin n → ℝ), n - k.val ≤ Module.finrank ℝ V →
      ∃ a ∈ V, 0 < coordNormSq a ∧ spectralQuadForm σ a / coordNormSq a ≤ σ k) ∧
    (Module.finrank ℝ (upperCoordSubmodule n k) = n - k.val ∧
      ∀ a ∈ upperCoordSubmodule n k, 0 < coordNormSq a →
        σ k ≤ spectralQuadForm σ a / coordNormSq a) := by
  refine ⟨?_, finrank_upperCoordSubmodule n k, ?_⟩
  · intro V hV
    let L := lowerCoordSubmodule n k
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq V L
    have hsup_le : Module.finrank ℝ ↑(V ⊔ L) ≤ n := by
      simpa [Module.finrank_fin_fun] using Submodule.finrank_le (V ⊔ L)
    have hL_dim : Module.finrank ℝ L = k.val + 1 := finrank_lowerCoordSubmodule n k
    have hinf_pos : 0 < Module.finrank ℝ ↑(V ⊓ L) := by
      have hk_lt : k.val < n := k.isLt
      omega
    have hinf_ne_bot : V ⊓ L ≠ ⊥ := by
      intro hbot
      rw [hbot, finrank_bot] at hinf_pos
      exact Nat.lt_irrefl 0 hinf_pos
    rcases (Submodule.ne_bot_iff (V ⊓ L)).mp hinf_ne_bot with ⟨a, ⟨haV, haL⟩, ha_ne⟩
    have ha_pos : 0 < coordNormSq a := coordNormSq_pos_of_ne_zero ha_ne
    refine ⟨a, haV, ha_pos, (div_le_iff₀ ha_pos).mpr ?_⟩
    unfold coordNormSq spectralQuadForm
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    by_cases hkj : k.val < j.val
    · have haj0 : a j = 0 := haL j hkj
      simp [haj0]
    · have hjk : j ≤ k := Fin.le_def.mpr (Nat.le_of_not_lt hkj)
      exact mul_le_mul_of_nonneg_right (hσ hjk) (sq_nonneg _)
  · intro a haU ha_pos
    rw [le_div_iff₀ ha_pos]
    unfold coordNormSq spectralQuadForm
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    by_cases hjk : j.val < k.val
    · have haj0 : a j = 0 := haU j hjk
      simp [haj0]
    · have hkj : k ≤ j := Fin.le_def.mpr (Nat.le_of_not_lt hjk)
      exact mul_le_mul_of_nonneg_right (hσ hkj) (sq_nonneg _)

/-! ### 4. Definition 7: Fundamental Tone and Exhaustion (`main.tex:860–944`) -/

section FundamentalTone

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] [SigmaCompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [MeasurableSpace M] [BorelSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- Admissible compactly supported $C^1$ test functions in $\Omega \subseteq M$ with strictly
positive $L^2$ energy (`main.tex:860–866`). -/
def AdmissibleTestFn (Ω : Set M) (f : M → ℝ) : Prop :=
  ContMDiff I 𝓘(ℝ) 1 f ∧ HasCompactSupport f ∧ tsupport f ⊆ Ω ∧
    0 < l2EnergySq (TauCeti.riemannianVolume I M) f

/-- Unfolding characterization of `AdmissibleTestFn`. -/
theorem admissibleTestFn_iff {Ω : Set M} {f : M → ℝ} :
    AdmissibleTestFn I Ω f ↔
      ContMDiff I 𝓘(ℝ) 1 f ∧ HasCompactSupport f ∧ tsupport f ⊆ Ω ∧
        0 < l2EnergySq (TauCeti.riemannianVolume I M) f := by rfl

/-- Monotonicity of `AdmissibleTestFn` with respect to domain inclusion
$\Omega_1 \subseteq \Omega_2$. -/
theorem admissibleTestFn_mono {Ω₁ Ω₂ : Set M} (hsub : Ω₁ ⊆ Ω₂) {f : M → ℝ}
    (hf : AdmissibleTestFn I Ω₁ f) : AdmissibleTestFn I Ω₂ f := by
  rcases (admissibleTestFn_iff I).mp hf with ⟨h1, h2, h3, h4⟩
  exact (admissibleTestFn_iff I).mpr ⟨h1, h2, h3.trans hsub, h4⟩

/-- **Definition 7 (`main.tex:860–866`)**: the **Dirichlet fundamental tone**
$\lambda^*(\Omega) := \inf \{ D[f, f] / \|f\|_{L^2}^2 \mid f \in C_c^1(\Omega),\,
\|f\|_{L^2} > 0 \}$ of a subset $\Omega \subseteq M$. -/
def fundamentalTone (Ω : Set M) : ℝ :=
  sInf (rayleighQuotient I '' {f : M → ℝ | AdmissibleTestFn I Ω f})

/-- Unfolding identity for `fundamentalTone`. -/
theorem fundamentalTone_def (Ω : Set M) :
    fundamentalTone I Ω =
      sInf (rayleighQuotient I '' {f : M → ℝ | AdmissibleTestFn I Ω f}) := by rfl

/-- Boundedness below by `0` of the admissible Rayleigh-quotient image set. -/
theorem bddBelow_admissibleRayleighSet (Ω : Set M) :
    BddBelow (rayleighQuotient I '' {f : M → ℝ | AdmissibleTestFn I Ω f}) :=
  ⟨0, fun _ ⟨g, _, hg⟩ ↦ hg ▸ rayleighQuotient_nonneg I g⟩

/-- Nonnegativity $\lambda^*(\Omega) \ge 0$ of `fundamentalTone` for every $\Omega \subseteq M$. -/
theorem fundamentalTone_nonneg (Ω : Set M) :
    0 ≤ fundamentalTone I Ω := by
  rw [fundamentalTone_def]
  exact Real.sInf_nonneg fun _ ⟨g, _, hg⟩ ↦ hg ▸ rayleighQuotient_nonneg I g

/-- Variational upper bound $\lambda^*(\Omega) \le R(f)$ for every admissible test function $f$ on
$\Omega$. -/
theorem fundamentalTone_le_rayleighQuotient {Ω : Set M} {f : M → ℝ}
    (hf : AdmissibleTestFn I Ω f) :
    fundamentalTone I Ω ≤ rayleighQuotient I f := by
  rw [fundamentalTone_def]
  exact csInf_le (bddBelow_admissibleRayleighSet I Ω) ⟨f, hf, rfl⟩

/-- **Domain anti-monotonicity (`main.tex:752–770, 868`)**: if $\Omega_1 \subseteq \Omega_2$ and
$\Omega_1$ admits an admissible test function, then
$\lambda^*(\Omega_2) \le \lambda^*(\Omega_1)$. -/
theorem fundamentalTone_anti_of_subset {Ω₁ Ω₂ : Set M} (hsub : Ω₁ ⊆ Ω₂)
    (hne : ∃ f : M → ℝ, AdmissibleTestFn I Ω₁ f) :
    fundamentalTone I Ω₂ ≤ fundamentalTone I Ω₁ := by
  rw [fundamentalTone_def, fundamentalTone_def]
  rcases hne with ⟨f₀, hf₀⟩
  refine csInf_le_csInf (bddBelow_admissibleRayleighSet I Ω₂) ⟨rayleighQuotient I f₀, f₀, hf₀, rfl⟩
    ?_
  rintro _ ⟨g, hg, rfl⟩
  exact ⟨g, admissibleTestFn_mono I hsub hg, rfl⟩

/-- **Union bound for the fundamental tone (`main.tex:867–874`)**: if $\Omega_1$ and $\Omega_2$
each admit an admissible test function, then
$\lambda^*(\Omega_1 \cup \Omega_2) \le \min(\lambda^*(\Omega_1), \lambda^*(\Omega_2))$. -/
theorem fundamentalTone_union_le_min {Ω₁ Ω₂ : Set M}
    (hne₁ : ∃ f : M → ℝ, AdmissibleTestFn I Ω₁ f)
    (hne₂ : ∃ f : M → ℝ, AdmissibleTestFn I Ω₂ f) :
    fundamentalTone I (Ω₁ ∪ Ω₂) ≤ min (fundamentalTone I Ω₁) (fundamentalTone I Ω₂) :=
  le_min (fundamentalTone_anti_of_subset I Set.subset_union_left hne₁)
    (fundamentalTone_anti_of_subset I Set.subset_union_right hne₂)

/-- **Continuity of the fundamental tone under monotone open exhaustion (`main.tex:924–944`)**:
for any monotone sequence of open subsets $\Omega_0 \subseteq \Omega_1 \subseteq \cdots$ in $M$
such that $\Omega_0$ admits an admissible test function,
$\lim_{k \to \infty} \lambda^*(\Omega_k) = \lambda^*\!\left(\bigcup_{k=0}^\infty \Omega_k\right)$.
-/
theorem tendsto_fundamentalTone_iUnion_of_monotone {Ω : ℕ → Set M}
    (hopen : ∀ k : ℕ, IsOpen (Ω k)) (hmono : Monotone Ω)
    (hne₀ : ∃ f : M → ℝ, AdmissibleTestFn I (Ω 0) f) :
    Tendsto (fun k : ℕ ↦ fundamentalTone I (Ω k)) atTop (𝓝 (fundamentalTone I (⋃ k : ℕ, Ω k))) :=
  by
    let Ω_inf : Set M := ⋃ k : ℕ, Ω k
    have hne_k (k : ℕ) : ∃ f : M → ℝ, AdmissibleTestFn I (Ω k) f := by
      rcases hne₀ with ⟨f₀, hf₀⟩
      exact ⟨f₀, admissibleTestFn_mono I (hmono (Nat.zero_le k)) hf₀⟩
    have hne_inf : ∃ f : M → ℝ, AdmissibleTestFn I Ω_inf f := by
      rcases hne₀ with ⟨f₀, hf₀⟩
      exact ⟨f₀, admissibleTestFn_mono I (Set.subset_iUnion Ω 0) hf₀⟩
    have hlow (k : ℕ) : fundamentalTone I Ω_inf ≤ fundamentalTone I (Ω k) :=
      fundamentalTone_anti_of_subset I (Set.subset_iUnion Ω k) (hne_k k)
    rw [Metric.tendsto_nhds]
    intro ε hε
    let S_inf := rayleighQuotient I '' {f : M → ℝ | AdmissibleTestFn I Ω_inf f}
    have hS_ne : S_inf.Nonempty := by
      rcases hne_inf with ⟨f₀, hf₀⟩
      exact ⟨rayleighQuotient I f₀, f₀, hf₀, rfl⟩
    have hex_lt : ∃ y ∈ S_inf, y < fundamentalTone I Ω_inf + ε := by
      by_contra hnot
      push Not at hnot
      have hle : fundamentalTone I Ω_inf + ε ≤ fundamentalTone I Ω_inf := by
        rw [fundamentalTone_def]
        exact le_csInf hS_ne hnot
      linarith
    rcases hex_lt with ⟨_, ⟨f, hf_inf, rfl⟩, hf_lt⟩
    rcases (admissibleTestFn_iff I).mp hf_inf with ⟨hf_c1, hf_cs, hf_supp, hf_l2⟩
    obtain ⟨N, hKN⟩ := hf_cs.elim_directed_cover Ω hopen hf_supp hmono.directed_le
    have hf_N : AdmissibleTestFn I (Ω N) f :=
      (admissibleTestFn_iff I).mpr ⟨hf_c1, hf_cs, hKN, hf_l2⟩
    have hle_N : fundamentalTone I (Ω N) ≤ rayleighQuotient I f :=
      fundamentalTone_le_rayleighQuotient I hf_N
    rw [Filter.eventually_atTop]
    refine ⟨N, fun k hk ↦ ?_⟩
    have hle_k : fundamentalTone I (Ω k) ≤ fundamentalTone I (Ω N) :=
      fundamentalTone_anti_of_subset I (hmono hk) (hne_k N)
    have hge_k : fundamentalTone I Ω_inf ≤ fundamentalTone I (Ω k) := hlow k
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩

end FundamentalTone

/-- Concrete smooth bump non-vacuity witness proving that every nonempty open subset
$\Omega \subseteq \mathbb{R}^{n+1}$ admits an `AdmissibleTestFn` (so all hypotheses of
`fundamentalTone_anti_of_subset`, `fundamentalTone_union_le_min`, and
`tendsto_fundamentalTone_iUnion_of_monotone` are non-vacuous!). -/
theorem exists_admissibleTestFn_of_isOpen_nonempty_euclidean (n : ℕ)
    {Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hΩ_open : IsOpen Ω) (hΩ_ne : Ω.Nonempty) :
    ∃ f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ,
      AdmissibleTestFn 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) Ω f := by
  let F := EuclideanSpace ℝ (Fin (n + 1))
  let I := (𝓘(ℝ, F) : ModelWithCorners ℝ F F)
  let μ := TauCeti.riemannianVolume I F
  have _ : μ.IsOpenPosMeasure := isOpenPosMeasure_riemannianVolume (M := F) I
  rcases hΩ_ne with ⟨x₀, hx₀⟩
  rcases Metric.isOpen_iff.mp hΩ_open x₀ hx₀ with ⟨r, hr_pos, hball_sub⟩
  let b : ContDiffBump x₀ := ⟨r / 4, r / 2, by linarith, by linarith⟩
  let f : F → ℝ := b
  have hf_cd1 : ContDiff ℝ 1 f := b.contDiff (n := (1 : ℕ))
  have hf_md1 : ContMDiff I 𝓘(ℝ) 1 f := contMDiff_iff_contDiff.mpr hf_cd1
  have hfc : HasCompactSupport f := b.hasCompactSupport
  have htsupp_sub : tsupport f ⊆ Ω := by
    refine Subset.trans (closure_minimal ?_ (isClosed_closedBall (x := x₀) (ε := r / 2))) ?_
    · intro y hy
      rw [Function.mem_support] at hy
      by_contra hnot
      rw [mem_closedBall, not_le] at hnot
      exact hy (b.zero_of_le_dist (le_of_lt hnot))
    · intro y hy
      apply hball_sub
      rw [mem_ball]
      rw [mem_closedBall] at hy
      linarith
  have hl2_pos : 0 < l2EnergySq μ f := by
    rw [l2EnergySq_def]
    have hsq_cont : Continuous (fun y : F ↦ f y ^ 2) := hf_cd1.continuous.pow 2
    have hsq_cs : HasCompactSupport (fun y : F ↦ f y ^ 2) := by
      have hm : (fun y : F ↦ f y ^ 2) = f * f := by ext y; exact sq (f y)
      rw [hm]
      exact hfc.mul_right
    have hint : Integrable (fun y : F ↦ f y ^ 2) μ :=
      hsq_cont.integrable_of_hasCompactSupport hsq_cs
    rw [MeasureTheory.integral_pos_iff_support_of_nonneg_ae
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _) hint]
    have hopen_supp : IsOpen (Function.support (fun y : F ↦ f y ^ 2)) := hsq_cont.isOpen_support
    have hne_supp : (Function.support (fun y : F ↦ f y ^ 2)).Nonempty := by
      refine ⟨x₀, ?_⟩
      rw [Function.mem_support]
      apply pow_ne_zero 2
      have hone : f x₀ = 1 := b.one_of_mem_closedBall (mem_closedBall_self b.rIn_pos.le)
      rw [hone]
      exact one_ne_zero
    exact pos_iff_ne_zero.mpr (hopen_supp.measure_ne_zero μ hne_supp)
  exact ⟨f, (admissibleTestFn_iff I).mpr ⟨hf_md1, hfc, htsupp_sub, hl2_pos⟩⟩

end Papers.arxiv_2303_11605
