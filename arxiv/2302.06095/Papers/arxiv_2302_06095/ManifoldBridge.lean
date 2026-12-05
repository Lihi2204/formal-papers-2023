module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. N. Storchak, "On the geometric
   representation of the path integral reduction Jacobian in the path integral for interacting
   systems: The case of dependent coordinates in the description of reduced motion on the orbit
   space", arXiv:2302.06095 (v1), https://arxiv.org/abs/2302.06095. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import TauCeti.Geometry.Manifold.Riemannian.Prod.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Frame
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import TauCeti.Analysis.InnerProductSpace.Trace.Basic
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Pullback
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Prod
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.SecondCovariantDerivative
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Basic
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Intrinsic Riemannian Manifold Bridge

This module connects Storchak's nonholonomic moving-frame Ricci and scalar curvature formulas
and the Section 4 product-manifold scalar curvature identity from `arXiv:2302.06095v1` directly to
intrinsic Riemannian geometry (`CovariantDerivative.leviCivitaConnection`,
`CovariantDerivative.ricciTensor`, `CovariantDerivative.scalarCurvature`,
`Bundle.ContMDiffRiemannianMetric`, and `IsLocalFrameOn`), proved under standard Lean axioms:

- **Nonholonomic moving-frame Ricci and scalar curvature**: defines `nonholonomicRicci` matching
  Section 3.2 (line 1036) and `nonholonomicScalarCurvature` matching Section 3.3 (line 1208),
  and proves `nonholonomicRicci = -cov.ricciTensor` and
  `nonholonomicScalarCurvature = -cov.scalarCurvature` for any $C^2$ (or smoother) local frame.
  The minus sign reflects Storchak's contraction $\check R_{\mathscr A \mathscr C} =
  \check R_{\mathscr A \mathscr M \mathscr C}{}^{\mathscr M}$ of
  $\Omega(X, Y) = [\nabla_X, \nabla_Y] - \nabla_{[X, Y]}$, opposite to the first-slot trace
  convention $\mathrm{Ric}(u, v) = \mathrm{tr}(w \mapsto R(w, u)v)$.
- **Section 4 product-manifold scalar curvature identity**: proves that for any smooth
  finite-dimensional Riemannian manifold $\mathcal{P}$ and flat Euclidean factor $\mathcal{V}$
  (either an arbitrary finite-dimensional real inner product space or $\mathbb{R}^{n_V}$ equipped
  with a constant positive-definite symmetric metric matrix $G_V$), the scalar curvature of the
  product manifold $\tilde{\mathcal{P}} = \mathcal{P} \times \mathcal{V}$ satisfies
  $R_{\mathcal{P} \times \mathcal{V}}(p, v) = R_{\mathcal{P}}(p)$ (and hence
  $\check R_{\tilde{\mathcal{P}}} = \check R_{\mathcal{P}}$).

## Main declarations

- `nonholonomicRicci`, `nonholonomicRicci_def`,
  `nonholonomicRicci_eq_sum_coeff_curvatureOperator`, `nonholonomicRicci_eq_neg_ricciTensor`:
  moving-frame Ricci curvature and intrinsic bridge.
- `frameGramMatrix`, `frameGramMatrix_apply`, `nonholonomicScalarCurvature`,
  `nonholonomicScalarCurvature_def`, `nonholonomicScalarCurvature_eq_neg_scalarCurvature`:
  moving-frame Gram matrix, scalar curvature, and intrinsic bridge.
- `scalarCurvature_prod_vectorSpace`, `checkScalarCurvature_prod_vectorSpace`:
  product-manifold scalar curvature with an arbitrary real inner product space factor.
- `constMatrixMetric`, `constMatrixMetric_inner`, `constMatrixMetric_inner_eq_sum`,
  `scalarCurvature_constMatrixMetric_eq_zero`, `scalarCurvature_prod_constPosDefMatrix`,
  `checkScalarCurvature_prod_constPosDefMatrix`: constant positive-definite metric on
  `Fin nV → ℝ`, its flatness, and the product-manifold scalar curvature identity.

## Source correspondence

- `main.tex` (`arXiv:2302.06095v1`):
  Section 3.2 (lines 1032–1036), Section 3.3 (line 1208), Section 4 (line 1478).

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2302_06095

open Bundle CovariantDerivative FiberBundle Manifold Matrix TauCeti VectorField
open scoped ContDiff Manifold MatrixOrder TauCeti Topology

/-! ### Part 1: Nonholonomic moving-frame Ricci and scalar curvature -/

section NonholonomicCurvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

section LowRegularityHelpers

variable {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]

omit [IsManifold I ∞ M] in
/-- Multiplying a `C^m` function on an open set `v` by a `C^m` cutoff whose `tsupport` lies in
`v` yields a globally `C^m` function. -/
private theorem contMDiff_mul_of_tsupport {m : ℕ∞ω} {v : Set M} (hv : IsOpen v)
    {ρ g : M → ℝ} (hρ : ContMDiff I 𝓘(ℝ) m ρ) (hsupp : tsupport ρ ⊆ v)
    (hg : ContMDiffOn I 𝓘(ℝ) m g v) :
    ContMDiff I 𝓘(ℝ) m (fun y ↦ ρ y * g y) := by
  intro y
  by_cases hy : y ∈ v
  · exact (hρ y).mul (hg.contMDiffAt (hv.mem_nhds hy))
  · have hy' : y ∈ (tsupport ρ)ᶜ := fun h ↦ hy (hsupp h)
    have hzero : (fun z ↦ ρ z * g z) =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) := by
      filter_upwards [(isClosed_tsupport ρ).isOpen_compl.mem_nhds hy'] with z hz
      have hρz : ρ z = 0 := by
        by_contra hne
        exact hz (subset_tsupport ρ (Function.mem_support.mpr hne))
      simp [hρz]
    exact (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq hzero

/-- Finite sum of `C^k` tangent vector fields is `C^k`. -/
private theorem contMDiff_sum_tangent {k : ℕ∞ω} {ι : Type*} (s : Finset ι)
    {X : ι → Π x : M, TangentSpace I x} (hX : ∀ i ∈ s, CMDiff k (T% (X i))) :
    CMDiff k (T% (∑ i ∈ s, X i)) := by
  have h := ContMDiff.sum_section (I := I) (F := E) (V := TangentSpace I) (n := k) hX
  have hfun : (fun x ↦ (⟨x, ∑ i ∈ s, X i x⟩ : TotalSpace E (TangentSpace I))) =
      T% (∑ i ∈ s, X i) := by
    funext x
    simp [Finset.sum_apply]
  simpa only [hfun] using h

/-- Every `C^∞` covariant derivative on the tangent bundle is also a `C^1` covariant derivative,
mapping `C^2` sections to `C^1` hom-bundle sections. -/
private theorem contMDiffCovariantDerivative_one_of_infty
    [FiniteDimensional ℝ E] [T2Space M]
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov ∞] :
    ContMDiffCovariantDerivative cov 1 := by
  refine (CovariantDerivative.contMDiffCovariantDerivativeOn_univ_iff).mp ⟨fun {σ} hσ ↦ ?_⟩
  rw [contMDiffOn_univ]
  intro x
  let e := trivializationAt E (TangentSpace I) x
  let b := Module.finBasis ℝ E
  have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  have hopen : IsOpen e.baseSet := e.open_baseSet
  have hσ2 : CMDiff[e.baseSet] 2 (T% σ) := by
    simpa [one_add_one_eq_two] using hσ.mono (Set.subset_univ e.baseSet)
  have hframe_cov : ContMDiffCovariantDerivativeOn E 1
      (TauCeti.Manifold.frameCovariantDerivative I b e) e.baseSet :=
    TauCeti.Manifold.contMDiffCovariantDerivativeOn_frameCovariantDerivative (I := I) (b := b)
      (e := e) (m := ∞) (k := ∞) (n := 1) (by simp) (by simp)
  have h1 : ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] E)) 1
      (fun y ↦ (⟨y, TauCeti.Manifold.frameCovariantDerivative I b e σ y⟩ :
        TotalSpace (E →L[ℝ] E) (fun y ↦ TangentSpace I y →L[ℝ] TangentSpace I y))) e.baseSet :=
    hframe_cov.contMDiff (by simpa [one_add_one_eq_two] using hσ2)
  have hcov_inf : ContMDiffCovariantDerivativeOn E ∞ cov.toFun e.baseSet :=
    cov.contMDiffCovariantDerivativeOn_of_isOpen hopen
  have hterm (i : Fin (Module.finrank ℝ E)) :
      ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] E)) 1
        (fun y ↦ (⟨y, e.localFrameCoeff I b i y (σ y) • cov (e.localFrame b i) y⟩ :
          TotalSpace (E →L[ℝ] E)
            (fun y ↦ TangentSpace I y →L[ℝ] TangentSpace I y))) e.baseSet := by
    have hc : ContMDiffOn I 𝓘(ℝ) 1 (fun y ↦ e.localFrameCoeff I b i y (σ y)) e.baseSet :=
      (contMDiffOn_baseSet_localFrameCoeff b hσ2 i).of_le one_le_two
    have hf : CMDiff[e.baseSet] (∞ + 1) (T% (e.localFrame b i)) := by
      simpa using e.contMDiffOn_localFrame_baseSet (I := I) (n := ∞) b i
    have hcov_f : ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] E)) 1
        (fun y ↦ (⟨y, cov (e.localFrame b i) y⟩ :
          TotalSpace (E →L[ℝ] E) (fun y ↦ TangentSpace I y →L[ℝ] TangentSpace I y))) e.baseSet :=
      (hcov_inf.contMDiff hf).of_le (by simp)
    exact hc.smul_section hcov_f
  have hsum : ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] E)) 1
      (fun y ↦ (⟨y, TauCeti.Manifold.frameCovariantDerivative I b e σ y +
        ∑ i, e.localFrameCoeff I b i y (σ y) • cov (e.localFrame b i) y⟩ :
        TotalSpace (E →L[ℝ] E) (fun y ↦ TangentSpace I y →L[ℝ] TangentSpace I y))) e.baseSet :=
    h1.add_section (ContMDiffOn.sum_section fun i _ ↦ hterm i)
  have heq : ∀ᶠ y in 𝓝 x,
      (⟨y, cov σ y⟩ : TotalSpace (E →L[ℝ] E) (fun y ↦ TangentSpace I y →L[ℝ] TangentSpace I y)) =
        ⟨y, TauCeti.Manifold.frameCovariantDerivative I b e σ y +
          ∑ i, e.localFrameCoeff I b i y (σ y) • cov (e.localFrame b i) y⟩ := by
    filter_upwards [hopen.mem_nhds hx] with y hy
    congr 1
    exact TauCeti.Manifold.covariantDerivative_eq_frameCovariantDerivative_add_sum
      (I := I) (b := b) (e := e) cov.isCovariantDerivativeOn hy
      (((hσ2 y hy).contMDiffAt (hopen.mem_nhds hy)).mdifferentiableAt (by norm_num))
  exact (hsum.contMDiffAt (hopen.mem_nhds hx)).congr_of_eventuallyEq heq

/-- Additivity of `curvatureOperator` in its first vector-field argument for `C^1, C^1, C^2`
inputs. -/
private theorem curvatureOperator_add_first_of_one [FiniteDimensional ℝ E]
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov 1]
    {X X' Y σ : Π x : M, TangentSpace I x}
    (hX : CMDiff 1 (T% X)) (hX' : CMDiff 1 (T% X')) (hσ : CMDiff 2 (T% σ)) (x : M) :
    cov.curvatureOperator (X + X') Y σ x =
      cov.curvatureOperator X Y σ x + cov.curvatureOperator X' Y σ x := by
  have hσ' : CMDiff (1 + 1) (T% σ) := by simpa [one_add_one_eq_two] using hσ
  have hXσd : MDiff (T% (fun y ↦ cov σ y (X y))) :=
    (cov.contMDiff_apply hX hσ').mdifferentiable one_ne_zero
  have hX'σd : MDiff (T% (fun y ↦ cov σ y (X' y))) :=
    (cov.contMDiff_apply hX' hσ').mdifferentiable one_ne_zero
  have hXd : MDiff (T% X) := hX.mdifferentiable one_ne_zero
  have hX'd : MDiff (T% X') := hX'.mdifferentiable one_ne_zero
  have einner : (fun y ↦ cov σ y ((X + X') y)) =
      (fun y ↦ cov σ y (X y)) + fun y ↦ cov σ y (X' y) :=
    funext fun y ↦ map_add (cov σ y) (X y) (X' y)
  rw [curvatureOperator_apply, curvatureOperator_apply, curvatureOperator_apply, einner,
    cov.isCovariantDerivativeOnUniv.add (hXσd x) (hX'σd x),
    mlieBracket_add_left (hXd x) (hX'd x)]
  simp only [Pi.add_apply, map_add, add_apply]
  abel

/-- Function-linearity of `curvatureOperator` in its first vector-field argument for
`C^1, C^1, C^2` inputs. -/
private theorem curvatureOperator_smul_first_of_one [FiniteDimensional ℝ E]
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov 1]
    {f : M → ℝ} {X Y σ : Π x : M, TangentSpace I x}
    (hf : ContMDiff I 𝓘(ℝ) 1 f) (hX : CMDiff 1 (T% X)) (hσ : CMDiff 2 (T% σ)) (x : M) :
    cov.curvatureOperator (f • X) Y σ x = f x • cov.curvatureOperator X Y σ x := by
  have hσ' : CMDiff (1 + 1) (T% σ) := by simpa [one_add_one_eq_two] using hσ
  have hXσd : MDiff (T% (fun y ↦ cov σ y (X y))) :=
    (cov.contMDiff_apply hX hσ').mdifferentiable one_ne_zero
  have hfd : MDiff f := hf.mdifferentiable one_ne_zero
  have hXd : MDiff (T% X) := hX.mdifferentiable one_ne_zero
  have eX : (f • X) x = f x • X x := rfl
  have einner : (fun y ↦ cov σ y ((f • X) y)) = f • fun y ↦ cov σ y (X y) :=
    funext fun y ↦ map_smul (cov σ y) (f y) (X y)
  rw [curvatureOperator_apply, curvatureOperator_apply, einner,
    cov.isCovariantDerivativeOnUniv.leibniz (hXσd x) (hfd x),
    mlieBracket_smul_left (hfd x) (hXd x)]
  simp only [eX, map_smul, map_add, add_apply, ContinuousLinearMap.smulRight_apply]
  let A := f x • cov (fun y ↦ cov σ y (Y y)) x (X x)
  let B := f x • cov (fun y ↦ cov σ y (X y)) x (Y x)
  let C := d% f x (Y x) • cov σ x (X x)
  let D := f x • cov σ x (mlieBracket I X Y x)
  rw [smul_sub, smul_sub, neg_smul]
  change A - (B + C) - (-C + D) = A - B - D
  abel

/-- Additivity of `curvatureOperator` in its second vector-field argument for `C^1, C^1, C^2`
inputs. -/
private theorem curvatureOperator_add_second_of_one [FiniteDimensional ℝ E]
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov 1]
    {X Y Y' σ : Π x : M, TangentSpace I x}
    (hY : CMDiff 1 (T% Y)) (hY' : CMDiff 1 (T% Y')) (hσ : CMDiff 2 (T% σ)) (x : M) :
    cov.curvatureOperator X (Y + Y') σ x =
      cov.curvatureOperator X Y σ x + cov.curvatureOperator X Y' σ x := by
  have h1 := congrFun (curvatureOperator_antisymm cov X (Y + Y') σ) x
  have h2 := congrFun (curvatureOperator_antisymm cov Y X σ) x
  have h3 := congrFun (curvatureOperator_antisymm cov Y' X σ) x
  simp only [Pi.neg_apply] at h1 h2 h3
  rw [h1, curvatureOperator_add_first_of_one cov hY hY' hσ x, h2, h3]
  module

/-- Function-linearity of `curvatureOperator` in its second vector-field argument for
`C^1, C^1, C^2` inputs. -/
private theorem curvatureOperator_smul_second_of_one [FiniteDimensional ℝ E]
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov 1]
    {f : M → ℝ} {X Y σ : Π x : M, TangentSpace I x}
    (hf : ContMDiff I 𝓘(ℝ) 1 f) (hY : CMDiff 1 (T% Y)) (hσ : CMDiff 2 (T% σ)) (x : M) :
    cov.curvatureOperator X (f • Y) σ x = f x • cov.curvatureOperator X Y σ x := by
  have h1 := congrFun (curvatureOperator_antisymm cov X (f • Y) σ) x
  have h2 := congrFun (curvatureOperator_antisymm cov Y X σ) x
  simp only [Pi.neg_apply] at h1 h2
  rw [h1, curvatureOperator_smul_first_of_one cov hf hY hσ x, h2]
  simp

/-- Additivity of `curvatureOperator` in its section argument for `C^1, C^1, C^2` inputs. -/
private theorem curvatureOperator_add_section_of_two
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov 1]
    {X Y σ τ : Π x : M, TangentSpace I x}
    (hX : CMDiff 1 (T% X)) (hY : CMDiff 1 (T% Y))
    (hσ : CMDiff 2 (T% σ)) (hτ : CMDiff 2 (T% τ)) (x : M) :
    cov.curvatureOperator X Y (σ + τ) x =
      cov.curvatureOperator X Y σ x + cov.curvatureOperator X Y τ x := by
  have hσ' : CMDiff (1 + 1) (T% σ) := by simpa [one_add_one_eq_two] using hσ
  have hτ' : CMDiff (1 + 1) (T% τ) := by simpa [one_add_one_eq_two] using hτ
  have hσd : MDiff (T% σ) := hσ.mdifferentiable (by norm_num)
  have hτd : MDiff (T% τ) := hτ.mdifferentiable (by norm_num)
  have hYσd : MDiff (T% (fun y ↦ cov σ y (Y y))) :=
    (cov.contMDiff_apply hY hσ').mdifferentiable one_ne_zero
  have hYτd : MDiff (T% (fun y ↦ cov τ y (Y y))) :=
    (cov.contMDiff_apply hY hτ').mdifferentiable one_ne_zero
  have hXσd : MDiff (T% (fun y ↦ cov σ y (X y))) :=
    (cov.contMDiff_apply hX hσ').mdifferentiable one_ne_zero
  have hXτd : MDiff (T% (fun y ↦ cov τ y (X y))) :=
    (cov.contMDiff_apply hX hτ').mdifferentiable one_ne_zero
  have hinnerY : (fun y ↦ cov (σ + τ) y (Y y)) =
      (fun y ↦ cov σ y (Y y)) + fun y ↦ cov τ y (Y y) :=
    funext fun y ↦ by rw [cov.isCovariantDerivativeOnUniv.add (hσd y) (hτd y)]; rfl
  have hinnerX : (fun y ↦ cov (σ + τ) y (X y)) =
      (fun y ↦ cov σ y (X y)) + fun y ↦ cov τ y (X y) :=
    funext fun y ↦ by rw [cov.isCovariantDerivativeOnUniv.add (hσd y) (hτd y)]; rfl
  rw [curvatureOperator_apply, curvatureOperator_apply, curvatureOperator_apply, hinnerY, hinnerX,
    cov.isCovariantDerivativeOnUniv.add (hYσd x) (hYτd x),
    cov.isCovariantDerivativeOnUniv.add (hXσd x) (hXτd x),
    cov.isCovariantDerivativeOnUniv.add (hσd x) (hτd x)]
  simp only [add_apply]
  abel

/-- Function-linearity of `curvatureOperator` in its section argument for `C^2` scalar and
section and `C^1` vector fields. -/
private theorem curvatureOperator_smul_section_of_two [FiniteDimensional ℝ E]
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov 1]
    {f : M → ℝ} {X Y σ : Π x : M, TangentSpace I x}
    (hf : ContMDiff I 𝓘(ℝ) 2 f) (hX : CMDiff 1 (T% X))
    (hY : CMDiff 1 (T% Y)) (hσ : CMDiff 2 (T% σ)) (x : M) :
    cov.curvatureOperator X Y (f • σ) x = f x • cov.curvatureOperator X Y σ x := by
  have hf' : ContMDiff I 𝓘(ℝ) (1 + 1) f := by simpa [one_add_one_eq_two] using hf
  have hσ' : CMDiff (1 + 1) (T% σ) := by simpa [one_add_one_eq_two] using hσ
  have hfd : MDiff f := hf.mdifferentiable (by norm_num)
  have hXd : MDiff (T% X) := hX.mdifferentiable one_ne_zero
  have hYd : MDiff (T% Y) := hY.mdifferentiable one_ne_zero
  have hσd : MDiff (T% σ) := hσ.mdifferentiable (by norm_num)
  let _ : IsManifold I (minSmoothness ℝ 2) M :=
    IsManifold.of_le (m := minSmoothness ℝ 2) (n := ∞) (by simp)
  have hcomm := mvfderiv_mlieBracket (f := f) (V := X) (W := Y) (x := x)
    (hf.contMDiffAt) (by simp) (hXd x) (hYd x)
  rw [curvatureOperator_apply, curvatureOperator_apply,
    covariantDerivative_covariantDerivative_smul_section (k := 1) le_rfl cov (X := X)
      hf' hY hσ' x,
    covariantDerivative_covariantDerivative_smul_section (k := 1) le_rfl cov (X := Y)
      hf' hX hσ' x,
    cov.isCovariantDerivativeOnUniv.leibniz (hσd x) (hfd x)]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply]
  rw [hcomm]
  simp only [sub_smul, smul_sub]
  let A := f x • cov (fun y ↦ cov σ y (Y y)) x (X x)
  let B := f x • cov (fun y ↦ cov σ y (X y)) x (Y x)
  let D := f x • cov σ x (mlieBracket I X Y x)
  let P := d% f x (X x) • cov σ x (Y x)
  let Q := d% f x (Y x) • cov σ x (X x)
  let S := d% (fun y ↦ d% f y (Y y)) x (X x) • σ x
  let T := d% (fun y ↦ d% f y (X y)) x (Y x) • σ x
  change A + P + (Q + S) - (B + Q + (P + T)) - (D + (S - T)) = A - B - D
  abel

private theorem curvatureOperator_sum_first_of_one [FiniteDimensional ℝ E]
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov 1]
    {ι : Type*} (s : Finset ι) {X : ι → Π x : M, TangentSpace I x}
    {Y σ : Π x : M, TangentSpace I x}
    (hX : ∀ i ∈ s, CMDiff 1 (T% (X i))) (hσ : CMDiff 2 (T% σ)) (x : M) :
    cov.curvatureOperator (∑ i ∈ s, X i) Y σ x =
      ∑ i ∈ s, cov.curvatureOperator (X i) Y σ x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      curvatureOperator_add_first_of_one cov (hX a (Finset.mem_insert_self a t))
        (contMDiff_sum_tangent t fun i hi ↦ hX i (Finset.mem_insert_of_mem hi)) hσ x,
      ih (fun i hi ↦ hX i (Finset.mem_insert_of_mem hi))]

private theorem curvatureOperator_sum_second_of_one [FiniteDimensional ℝ E]
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov 1]
    {ι : Type*} (s : Finset ι) {X : Π x : M, TangentSpace I x}
    {Y : ι → Π x : M, TangentSpace I x} {σ : Π x : M, TangentSpace I x}
    (hY : ∀ i ∈ s, CMDiff 1 (T% (Y i))) (hσ : CMDiff 2 (T% σ)) (x : M) :
    cov.curvatureOperator X (∑ i ∈ s, Y i) σ x =
      ∑ i ∈ s, cov.curvatureOperator X (Y i) σ x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      curvatureOperator_add_second_of_one cov (hY a (Finset.mem_insert_self a t))
        (contMDiff_sum_tangent t fun i hi ↦ hY i (Finset.mem_insert_of_mem hi)) hσ x,
      ih (fun i hi ↦ hY i (Finset.mem_insert_of_mem hi))]

private theorem curvatureOperator_sum_section_of_two
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov 1]
    {ι : Type*} (s : Finset ι) {X Y : Π x : M, TangentSpace I x}
    {σ : ι → Π x : M, TangentSpace I x}
    (hX : CMDiff 1 (T% X)) (hY : CMDiff 1 (T% Y))
    (hσ : ∀ i ∈ s, CMDiff 2 (T% (σ i))) (x : M) :
    cov.curvatureOperator X Y (∑ i ∈ s, σ i) x =
      ∑ i ∈ s, cov.curvatureOperator X Y (σ i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      curvatureOperator_add_section_of_two cov hX hY (hσ a (Finset.mem_insert_self a t))
        (contMDiff_sum_tangent t fun i hi ↦ hσ i (Finset.mem_insert_of_mem hi)) x,
      ih (fun i hi ↦ hσ i (Finset.mem_insert_of_mem hi))]

/-- On an open neighborhood of `x`, the pointwise curvature tensor of a smooth connection agrees
with its curvature operator even on `C^1` direction fields and a `C^2` section. -/
private theorem curvatureTensor_apply_of_contMDiffOn_two
    [FiniteDimensional ℝ E] [T2Space M]
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov ∞]
    {u : Set M} (hu : IsOpen u) {x : M} (hx : x ∈ u)
    {X Y σ : Π y : M, TangentSpace I y}
    (hX : CMDiff[u] 1 (T% X)) (hY : CMDiff[u] 1 (T% Y)) (hσ : CMDiff[u] 2 (T% σ)) :
    cov.curvatureTensor x (X x) (Y x) (σ x) = cov.curvatureOperator X Y σ x := by
  let _ : ContMDiffCovariantDerivative cov 1 := contMDiffCovariantDerivative_one_of_infty cov
  let e := trivializationAt E (TangentSpace I) x
  let b := Module.finBasis ℝ E
  have hxe : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  let v := u ∩ e.baseSet
  have hv : IsOpen v := hu.inter e.open_baseSet
  have hxv : x ∈ v := ⟨hx, hxe⟩
  obtain ⟨ρ, hρ_tsupp, -⟩ :=
    (SmoothBumpFunction.nhds_basis_support (I := I)
      (hv.mem_nhds hxv)).mem_iff.mp (hv.mem_nhds hxv)
  let f : Fin (Module.finrank ℝ E) → Π y : M, TangentSpace I y :=
    fun i ↦ (ρ : M → ℝ) • e.localFrame b i
  have hf (i : Fin (Module.finrank ℝ E)) : CMDiff ∞ (T% (f i)) :=
    ρ.contMDiff.contMDiffOn.smul_section_of_tsupport hv hρ_tsupp
      ((e.contMDiffOn_localFrame_baseSet (I := I) (n := ∞) b i).mono Set.inter_subset_right)
  let cX : Fin (Module.finrank ℝ E) → M → ℝ :=
    fun i y ↦ (ρ : M → ℝ) y * e.localFrameCoeff I b i y (X y)
  let cY : Fin (Module.finrank ℝ E) → M → ℝ :=
    fun i y ↦ (ρ : M → ℝ) y * e.localFrameCoeff I b i y (Y y)
  let cσ : Fin (Module.finrank ℝ E) → M → ℝ :=
    fun i y ↦ (ρ : M → ℝ) y * e.localFrameCoeff I b i y (σ y)
  have hcX (i) : ContMDiff I 𝓘(ℝ) 1 (cX i) :=
    contMDiff_mul_of_tsupport hv (ρ.contMDiff.of_le (by simp)) hρ_tsupp
      (contMDiffOn_localFrameCoeff b hv Set.inter_subset_right (hX.mono Set.inter_subset_left) i)
  have hcY (i) : ContMDiff I 𝓘(ℝ) 1 (cY i) :=
    contMDiff_mul_of_tsupport hv (ρ.contMDiff.of_le (by simp)) hρ_tsupp
      (contMDiffOn_localFrameCoeff b hv Set.inter_subset_right (hY.mono Set.inter_subset_left) i)
  have hcσ (i) : ContMDiff I 𝓘(ℝ) 2 (cσ i) :=
    contMDiff_mul_of_tsupport hv (ρ.contMDiff.of_le (by simp)) hρ_tsupp
      (contMDiffOn_localFrameCoeff b hv Set.inter_subset_right (hσ.mono Set.inter_subset_left) i)
  let X' : Π y : M, TangentSpace I y := ∑ i, cX i • f i
  let Y' : Π y : M, TangentSpace I y := ∑ j, cY j • f j
  let σ' : Π y : M, TangentSpace I y := ∑ k, cσ k • f k
  have hX' : CMDiff 1 (T% X') :=
    contMDiff_sum_tangent _ fun i _ ↦ (hcX i).smul_section ((hf i).of_le (by simp))
  have hY' : CMDiff 1 (T% Y') :=
    contMDiff_sum_tangent _ fun j _ ↦ (hcY j).smul_section ((hf j).of_le (by simp))
  have hσ' : CMDiff 2 (T% σ') :=
    contMDiff_sum_tangent _ fun k _ ↦ (hcσ k).smul_section ((hf k).of_le (by simp))
  have heq_on (W : Π y : M, TangentSpace I y) :
      W =ᶠ[𝓝 x] (∑ i, (fun y ↦ (ρ : M → ℝ) y * e.localFrameCoeff I b i y (W y)) • f i :
        Π y : M, TangentSpace I y) := by
    filter_upwards [hv.mem_nhds hxv, ρ.eventuallyEq_one] with y hy hρy
    have hsum : (∑ i, (fun z ↦ (ρ : M → ℝ) z * e.localFrameCoeff I b i z (W z)) • f i :
        Π z : M, TangentSpace I z) y =
        ∑ i, e.localFrameCoeff I b i y (W y) • e.localFrame b i y := by
      simp [Finset.sum_apply, f, hρy]
    rw [hsum]
    exact e.eq_sum_localFrameCoeff_smul (I := I) (b := b) hy.2
  have hXX' : X =ᶠ[𝓝 x] X' := heq_on X
  have hYY' : Y =ᶠ[𝓝 x] Y' := heq_on Y
  have hσσ' : ∀ᶠ y in 𝓝 x, σ y = σ' y := heq_on σ
  have hσ'2 : CMDiff (1 + 1) (T% σ') := by simpa [one_add_one_eq_two] using hσ'
  have hcongr : cov.curvatureOperator X Y σ x = cov.curvatureOperator X' Y' σ' x :=
    curvatureOperator_congr_of_eventuallyEq_of_mdifferentiableAt
      (Filter.Eventually.of_forall (hσ'.mdifferentiable (by norm_num)))
      ((cov.contMDiff_apply hY' hσ'2).mdifferentiable one_ne_zero x)
      ((cov.contMDiff_apply hX' hσ'2).mdifferentiable one_ne_zero x) hXX' hYY' hσσ'
  rw [hcongr, hXX'.self_of_nhds, hYY'.self_of_nhds, hσσ'.self_of_nhds]
  have hX'x : X' x = ∑ i, cX i x • f i x := by simp [X']
  have hY'x : Y' x = ∑ j, cY j x • f j x := by simp [Y']
  have hσ'x : σ' x = ∑ k, cσ k x • f k x := by simp [σ']
  rw [hX'x, hY'x, hσ'x]
  dsimp only [X', Y', σ']
  rw [curvatureOperator_sum_first_of_one cov _
      (fun i _ ↦ (hcX i).smul_section ((hf i).of_le (by simp))) hσ' x,
    map_sum (cov.curvatureTensor x) (fun i ↦ cX i x • f i x) Finset.univ,
    LinearMap.sum_apply, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [curvatureOperator_smul_first_of_one cov (hcX i) ((hf i).of_le (by simp)) hσ' x,
    map_smul (cov.curvatureTensor x) (cX i x) (f i x), LinearMap.smul_apply, LinearMap.smul_apply]
  congr 1
  rw [curvatureOperator_sum_second_of_one cov _
      (fun j _ ↦ (hcY j).smul_section ((hf j).of_le (by simp))) hσ' x,
    map_sum (cov.curvatureTensor x (f i x)) (fun j ↦ cY j x • f j x) Finset.univ,
    LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [curvatureOperator_smul_second_of_one cov (hcY j) ((hf j).of_le (by simp)) hσ' x,
    map_smul (cov.curvatureTensor x (f i x)) (cY j x) (f j x), LinearMap.smul_apply]
  congr 1
  rw [curvatureOperator_sum_section_of_two cov _ ((hf i).of_le (by simp)) ((hf j).of_le (by simp))
      (fun k _ ↦ (hcσ k).smul_section ((hf k).of_le (by simp))) x,
    map_sum (cov.curvatureTensor x (f i x) (f j x)) (fun k ↦ cσ k x • f k x) Finset.univ]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [curvatureOperator_smul_section_of_two cov (hcσ k) ((hf i).of_le (by simp))
      ((hf j).of_le (by simp)) ((hf k).of_le (by simp)) x,
    map_smul (cov.curvatureTensor x (f i x) (f j x)) (cσ k x) (f k x),
    cov.curvatureTensor_apply x (hf i) (hf j) (hf k)]

end LowRegularityHelpers

/-- Nonholonomic moving-frame Ricci curvature components $\check R_{i k}(x)$:
$$\check R_{i k} = \sum_j \Bigl( s_i(\Gamma^j_{j k}) - s_j(\Gamma^j_{i k})
  + \sum_m (\Gamma^m_{j k} \Gamma^j_{i m} - \Gamma^m_{i k} \Gamma^j_{j m})
  - \sum_m c^m_{i j} \Gamma^j_{m k} \Bigr),$$
where $\Gamma^l_{a b} = \mathrm{coeff}_l(\nabla_{s_a} s_b)$ and
$c^m_{a b} = \mathrm{coeff}_m([s_a, s_b])$. -/
def nonholonomicRicci (I : ModelWithCorners ℝ E H) [IsManifold I 1 M]
    {n : ℕ∞ω} {ι : Type*} [Fintype ι]
    (s : ι → Π x : M, TangentSpace I x) {u : Set M}
    (hs : IsLocalFrameOn I E n s u)
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (i k : ι) (x : M) : ℝ :=
  let Γ : ι → ι → ι → M → ℝ := fun a b l y ↦ hs.coeff l y (cov (s b) y (s a y))
  let c : ι → ι → ι → M → ℝ :=
    fun a b m y ↦ hs.coeff m y (VectorField.mlieBracket I (s a) (s b) y)
  ∑ j, (mvfderiv I (Γ j k j) x (s i x) - mvfderiv I (Γ i k j) x (s j x) +
    ∑ m, (Γ j k m x * Γ i m j x - Γ i k m x * Γ j m j x) -
    ∑ m, c i j m x * Γ m k j x)

/-- Unfolding lemma for `nonholonomicRicci`. -/
theorem nonholonomicRicci_def (I : ModelWithCorners ℝ E H) [IsManifold I 1 M]
    {n : ℕ∞ω} {ι : Type*} [Fintype ι]
    (s : ι → Π x : M, TangentSpace I x) {u : Set M}
    (hs : IsLocalFrameOn I E n s u)
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (i k : ι) (x : M) :
    nonholonomicRicci I s hs cov i k x =
      let Γ : ι → ι → ι → M → ℝ := fun a b l y ↦ hs.coeff l y (cov (s b) y (s a y))
      let c : ι → ι → ι → M → ℝ :=
        fun a b m y ↦ hs.coeff m y (VectorField.mlieBracket I (s a) (s b) y)
      ∑ j, (mvfderiv I (Γ j k j) x (s i x) - mvfderiv I (Γ i k j) x (s j x) +
        ∑ m, (Γ j k m x * Γ i m j x - Γ i k m x * Γ j m j x) -
        ∑ m, c i j m x * Γ m k j x) := by
  rfl

/-- On any $C^3$ manifold, for a $C^2$ (or smoother) local frame `s` on an open set `u` and a
$C^1$ covariant derivative `cov` on `u`, `nonholonomicRicci` equals the second-slot trace of
the curvature operator $\sum_j \mathrm{coeff}_j(\Omega(s_i, s_j) s_k)$. -/
theorem nonholonomicRicci_eq_sum_coeff_curvatureOperator
    (I : ModelWithCorners ℝ E H) [IsManifold I 3 M]
    {n : ℕ∞ω} {ι : Type*} [Fintype ι]
    {s : ι → Π x : M, TangentSpace I x} {u : Set M}
    (hs : IsLocalFrameOn I E n s u) (hn : 2 ≤ n) (hu : IsOpen u)
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivativeOn E 1 cov.toFun u]
    {x : M} (hx : x ∈ u) (i k : ι) :
    nonholonomicRicci I s hs cov i k x =
      ∑ j, hs.coeff j x (cov.curvatureOperator (s i) (s j) (s k) x) := by
  let _ : IsManifold I 1 M := IsManifold.of_le (n := 3) (by norm_num)
  let hs2 : IsLocalFrameOn I E 2 s u :=
    { linearIndependent := hs.linearIndependent
      generating := hs.generating
      contMDiffOn := fun a ↦ (hs.contMDiffOn a).of_le hn }
  have hcoeff : ∀ (l : ι) (y : M) (v : TangentSpace I y), hs.coeff l y v = hs2.coeff l y v := by
    intro l y v
    by_cases hy : y ∈ u
    · have hbasis : hs.toBasisAt hy = hs2.toBasisAt hy := by
        ext a
        rw [hs.toBasisAt_coe hy a, hs2.toBasisAt_coe hy a]
      rw [hs.coeff_apply_of_mem hy (fun _ ↦ v) l, hs2.coeff_apply_of_mem hy (fun _ ↦ v) l, hbasis]
    · rw [hs.coeff_apply_of_notMem hy l, hs2.coeff_apply_of_notMem hy l]
  rw [nonholonomicRicci_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hcoeff j x, hs2.coeff_curvatureOperator_frame hu cov hx i j k j]
  simp only [hcoeff]

/-- Intrinsic Ricci bridge: for any $C^2$ (or smoother) local frame `s` on an open set `u` and
any smooth connection `cov` on a smooth finite-dimensional Hausdorff manifold `M`, Storchak's
moving-frame Ricci curvature `nonholonomicRicci` equals `-cov.ricciTensor x (s i x) (s k x)`. -/
theorem nonholonomicRicci_eq_neg_ricciTensor
    (I : ModelWithCorners ℝ E H) [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M]
    {n : ℕ∞ω} {ι : Type*} [Fintype ι]
    {s : ι → Π x : M, TangentSpace I x} {u : Set M}
    (hs : IsLocalFrameOn I E n s u) (hn : 2 ≤ n) (hu : IsOpen u)
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov ∞]
    {x : M} (hx : x ∈ u) (i k : ι) :
    nonholonomicRicci I s hs cov i k x = -cov.ricciTensor x (s i x) (s k x) := by
  let _ : IsManifold I 3 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : ContMDiffCovariantDerivative cov 1 := contMDiffCovariantDerivative_one_of_infty cov
  let _ : ContMDiffCovariantDerivativeOn E 1 cov.toFun u :=
    cov.contMDiffCovariantDerivativeOn_of_isOpen hu
  rw [nonholonomicRicci_eq_sum_coeff_curvatureOperator I hs hn hu cov hx i k,
    cov.ricciTensor_eq_sum x (hs.toBasisAt hx) (s i x) (s k x), ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hs.toBasisAt_coe hx j, cov.curvatureTensor_antisymm x (s j x) (s i x),
    LinearMap.neg_apply, map_neg, Finsupp.neg_apply, neg_neg,
    ← hs.coeff_apply_of_mem hx (fun y ↦ cov.curvatureTensor y (s i y) (s j y) (s k y)) j,
    curvatureTensor_apply_of_contMDiffOn_two cov hu hx
      ((hs.contMDiffOn i).of_le (one_le_two.trans hn))
      ((hs.contMDiffOn j).of_le (one_le_two.trans hn))
      ((hs.contMDiffOn k).of_le hn)]

/-- The Gram matrix $G_{i j}(x) = \langle s_i(x), s_j(x) \rangle$ of a local tangent frame `s`
at a point `x` of a Riemannian manifold. -/
def frameGramMatrix {I : ModelWithCorners ℝ E H}
    [RiemannianBundle (TangentSpace I : M → Type _)]
    {ι : Type*} (s : ι → Π x : M, TangentSpace I x) (x : M) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ inner ℝ (s i x) (s j x)

/-- Entrywise evaluation of `frameGramMatrix`. -/
@[simp]
theorem frameGramMatrix_apply {I : ModelWithCorners ℝ E H}
    [RiemannianBundle (TangentSpace I : M → Type _)]
    {ι : Type*} (s : ι → Π x : M, TangentSpace I x) (x : M) (i j : ι) :
    frameGramMatrix s x i j = inner ℝ (s i x) (s j x) := by
  rfl

/-- Nonholonomic moving-frame scalar curvature
$\check R(x) = \sum_{i, k} G^{i k}(x) \check R_{i k}(x)$. -/
def nonholonomicScalarCurvature (I : ModelWithCorners ℝ E H) [IsManifold I 1 M]
    [RiemannianBundle (TangentSpace I : M → Type _)]
    {n : ℕ∞ω} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι → Π x : M, TangentSpace I x) {u : Set M}
    (hs : IsLocalFrameOn I E n s u)
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) (x : M) : ℝ :=
  ∑ i, ∑ k, (frameGramMatrix s x)⁻¹ i k * nonholonomicRicci I s hs cov i k x

/-- Unfolding lemma for `nonholonomicScalarCurvature`. -/
theorem nonholonomicScalarCurvature_def (I : ModelWithCorners ℝ E H) [IsManifold I 1 M]
    [RiemannianBundle (TangentSpace I : M → Type _)]
    {n : ℕ∞ω} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι → Π x : M, TangentSpace I x) {u : Set M}
    (hs : IsLocalFrameOn I E n s u)
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) (x : M) :
    nonholonomicScalarCurvature I s hs cov x =
      ∑ i, ∑ k, (frameGramMatrix s x)⁻¹ i k * nonholonomicRicci I s hs cov i k x := by
  rfl

/-- Intrinsic scalar curvature bridge: on a smooth finite-dimensional Riemannian manifold `M` with
any $C^2$ (or smoother) local frame `s` on an open set `u`, Storchak's moving-frame scalar
curvature `nonholonomicScalarCurvature` equals `-cov.scalarCurvature x`. -/
theorem nonholonomicScalarCurvature_eq_neg_scalarCurvature
    (I : ModelWithCorners ℝ E H) [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M]
    [RiemannianBundle (TangentSpace I : M → Type _)]
    {n : ℕ∞ω} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {s : ι → Π x : M, TangentSpace I x} {u : Set M}
    (hs : IsLocalFrameOn I E n s u) (hn : 2 ≤ n) (hu : IsOpen u)
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov ∞]
    {x : M} (hx : x ∈ u) :
    nonholonomicScalarCurvature I s hs cov x = -cov.scalarCurvature x := by
  have hgram : Matrix.gram ℝ (hs.toBasisAt hx) = frameGramMatrix s x := by
    ext i j
    rw [Matrix.gram_apply, frameGramMatrix_apply, hs.toBasisAt_coe hx i, hs.toBasisAt_coe hx j]
  rw [nonholonomicScalarCurvature_def, cov.scalarCurvature_apply,
    TauCeti.bilinFormTrace_eq_sum_inv_gram (cov.ricciTensor x) (hs.toBasisAt hx), hgram,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [nonholonomicRicci_eq_neg_ricciTensor I hs hn hu cov hx i k,
    hs.toBasisAt_coe hx i, hs.toBasisAt_coe hx k, mul_neg]

end NonholonomicCurvature

/-! ### Part 2: Section 4 product-manifold scalar curvature -/

section ProductScalarCurvature

/-- For any smooth finite-dimensional Riemannian manifold `P` and finite-dimensional real inner
product space `V`, the product manifold `P × V` has the same scalar curvature as `P` because
the flat factor `V` has vanishing scalar curvature. -/
theorem scalarCurvature_prod_vectorSpace
    {E_P : Type*} [NormedAddCommGroup E_P] [NormedSpace ℝ E_P] [FiniteDimensional ℝ E_P]
    {H_P : Type*} [TopologicalSpace H_P] {I_P : ModelWithCorners ℝ E_P H_P}
    {P : Type*} [TopologicalSpace P] [T2Space P] [ChartedSpace H_P P] [IsManifold I_P ∞ P]
    [RiemannianBundle (TangentSpace I_P : P → Type _)]
    [IsContMDiffRiemannianBundle I_P ∞ E_P (TangentSpace I_P : P → Type _)]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (p : P) (v : V) :
    (CovariantDerivative.leviCivitaConnection (I_P.prod 𝓘(ℝ, V)) (P × V)).scalarCurvature (p, v) =
      (CovariantDerivative.leviCivitaConnection I_P P).scalarCurvature p := by
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, V) ∞ V (fun x : V ↦ TangentSpace 𝓘(ℝ, V) x) :=
    (IsContMDiffRiemannianBundle.vectorSpace (E := V)).of_le le_top
  rw [TauCeti.Manifold.scalarCurvature_leviCivitaConnection_prod
      (I := I_P) (J := 𝓘(ℝ, V)) (p, v),
    TauCeti.Manifold.scalarCurvature_leviCivitaConnection_model_space v, add_zero]

/-- Storchak-sign corollary of `scalarCurvature_prod_vectorSpace`:
$\check R_{\mathcal P \times \mathcal V}(p, v) = \check R_{\mathcal P}(p)$. -/
theorem checkScalarCurvature_prod_vectorSpace
    {E_P : Type*} [NormedAddCommGroup E_P] [NormedSpace ℝ E_P] [FiniteDimensional ℝ E_P]
    {H_P : Type*} [TopologicalSpace H_P] {I_P : ModelWithCorners ℝ E_P H_P}
    {P : Type*} [TopologicalSpace P] [T2Space P] [ChartedSpace H_P P] [IsManifold I_P ∞ P]
    [RiemannianBundle (TangentSpace I_P : P → Type _)]
    [IsContMDiffRiemannianBundle I_P ∞ E_P (TangentSpace I_P : P → Type _)]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (p : P) (v : V) :
    -(CovariantDerivative.leviCivitaConnection (I_P.prod 𝓘(ℝ, V)) (P × V)).scalarCurvature
        (p, v) =
      -(CovariantDerivative.leviCivitaConnection I_P P).scalarCurvature p := by
  rw [scalarCurvature_prod_vectorSpace]

/-- Continuous linear equivalence `(Fin nV → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin nV)` given by the
symmetric positive-definite square root `CFC.sqrt G_V`. -/
private def constMatrixSqrtCLE {nV : ℕ} (G_V : Matrix (Fin nV) (Fin nV) ℝ) (hGV : G_V.PosDef) :
    (Fin nV → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin nV) :=
  let A : Matrix (Fin nV) (Fin nV) ℝ := CFC.sqrt G_V
  have hsq : A * A = G_V := CFC.sqrt_mul_sqrt_self G_V hGV.posSemidef.nonneg
  have hdet : A.det ≠ 0 := fun h ↦ by
    have hpos := hGV.det_pos
    rw [← hsq, Matrix.det_mul, h, mul_zero] at hpos
    exact lt_irrefl 0 hpos
  have hdet_u : IsUnit A.det := isUnit_iff_ne_zero.2 hdet
  have hlin : (Fin nV → ℝ) ≃ₗ[ℝ] (Fin nV → ℝ) :=
    LinearEquiv.ofLinearMap A.mulVecLin A⁻¹.mulVecLin
      (LinearMap.ext fun v ↦ by
        simp [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hdet_u])
      (LinearMap.ext fun v ↦ by
        simp [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hdet_u])
  (hlin.trans (EuclideanSpace.equiv (Fin nV) ℝ).symm.toLinearEquiv).toContinuousLinearEquiv

private theorem mfderiv_constMatrixSqrtCLE {nV : ℕ} (G_V : Matrix (Fin nV) (Fin nV) ℝ)
    (hGV : G_V.PosDef) (x : Fin nV → ℝ) :
    mfderiv 𝓘(ℝ, Fin nV → ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin nV))
      (constMatrixSqrtCLE G_V hGV).toContinuousLinearMap x =
      (constMatrixSqrtCLE G_V hGV).toContinuousLinearMap :=
  ((constMatrixSqrtCLE G_V hGV).toContinuousLinearMap.hasFDerivAt (x := x)).hasMFDerivAt.mfderiv

private theorem isInvertible_mfderiv_constMatrixSqrtCLE {nV : ℕ}
    (G_V : Matrix (Fin nV) (Fin nV) ℝ) (hGV : G_V.PosDef) (x : Fin nV → ℝ) :
    (mfderiv 𝓘(ℝ, Fin nV → ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin nV))
      (constMatrixSqrtCLE G_V hGV).toContinuousLinearMap x).IsInvertible := by
  rw [mfderiv_constMatrixSqrtCLE G_V hGV x]
  exact ⟨constMatrixSqrtCLE G_V hGV, rfl⟩

/-- The canonical flat smooth Riemannian metric on `Fin nV → ℝ` determined by a constant
positive-definite symmetric matrix `G_V`, constructed as the pullback of the Euclidean metric
along `CFC.sqrt G_V`. -/
def constMatrixMetric {nV : ℕ} (G_V : Matrix (Fin nV) (Fin nV) ℝ) (hGV : G_V.PosDef) :
    ContMDiffRiemannianMetric 𝓘(ℝ, Fin nV → ℝ) ∞ (Fin nV → ℝ)
      (fun x : Fin nV → ℝ ↦ TangentSpace 𝓘(ℝ, Fin nV → ℝ) x) :=
  ((riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin nV))).ofLE le_top).pullback
    (constMatrixSqrtCLE G_V hGV).toContinuousLinearMap
    (constMatrixSqrtCLE G_V hGV).toContinuousLinearMap.contDiff.contMDiff
    (fun x ↦ (isInvertible_mfderiv_constMatrixSqrtCLE G_V hGV x).injective)

/-- At every point `x`, the inner product of `constMatrixMetric G_V hGV` is the constant
bilinear form `dotProduct v (G_V.mulVec w)`. -/
@[simp]
theorem constMatrixMetric_inner {nV : ℕ} (G_V : Matrix (Fin nV) (Fin nV) ℝ) (hGV : G_V.PosDef)
    (x : Fin nV → ℝ) (v w : TangentSpace 𝓘(ℝ, Fin nV → ℝ) x) :
    (constMatrixMetric G_V hGV).inner x v w = dotProduct v (G_V.mulVec w) := by
  have hsq : CFC.sqrt G_V * CFC.sqrt G_V = G_V :=
    CFC.sqrt_mul_sqrt_self G_V hGV.posSemidef.nonneg
  have htr : (CFC.sqrt G_V)ᵀ = CFC.sqrt G_V := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
      (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg G_V)).isHermitian.eq]
  rw [constMatrixMetric, ContMDiffRiemannianMetric.pullback_inner,
    mfderiv_constMatrixSqrtCLE G_V hGV x, ContMDiffRiemannianMetric.ofLE_inner]
  let v' : Fin nV → ℝ := v
  let w' : Fin nV → ℝ := w
  change inner ℝ (constMatrixSqrtCLE G_V hGV v') (constMatrixSqrtCLE G_V hGV w') =
    dotProduct v' (G_V.mulVec w')
  have happly (u : Fin nV → ℝ) :
      constMatrixSqrtCLE G_V hGV u = WithLp.toLp 2 ((CFC.sqrt G_V).mulVec u) := rfl
  rw [happly v', happly w', EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    WithLp.ofLp_toLp, WithLp.ofLp_toLp, dotProduct_comm,
    ← Matrix.vecMul_transpose (CFC.sqrt G_V) v', ← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec, htr, hsq]

/-- Coordinate sum formula for the inner product of `constMatrixMetric G_V hGV`:
`g_V(v, w) = ∑ i, ∑ j, G_V i j * v i * w j`. -/
theorem constMatrixMetric_inner_eq_sum {nV : ℕ} (G_V : Matrix (Fin nV) (Fin nV) ℝ)
    (hGV : G_V.PosDef) (x : Fin nV → ℝ) (v w : TangentSpace 𝓘(ℝ, Fin nV → ℝ) x) :
    (constMatrixMetric G_V hGV).inner x v w = ∑ i, ∑ j, G_V i j * v i * w j := by
  rw [constMatrixMetric_inner]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Every constant positive-definite symmetric metric on `Fin nV → ℝ` is flat: its scalar
curvature vanishes identically. -/
@[simp]
theorem scalarCurvature_constMatrixMetric_eq_zero {nV : ℕ}
    (G_V : Matrix (Fin nV) (Fin nV) ℝ) (hGV : G_V.PosDef) (x : Fin nV → ℝ) :
    (constMatrixMetric G_V hGV).scalarCurvature x = 0 := by
  rw [constMatrixMetric, ContMDiffRiemannianMetric.scalarCurvature_pullback_of_isInvertible
    _ _ (isInvertible_mfderiv_constMatrixSqrtCLE G_V hGV) x]
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin nV)) ∞
      (EuclideanSpace ℝ (Fin nV))
      (fun y : EuclideanSpace ℝ (Fin nV) ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin nV)) y) :=
    (IsContMDiffRiemannianBundle.vectorSpace (E := EuclideanSpace ℝ (Fin nV))).of_le le_top
  rw [ContMDiffRiemannianMetric.scalarCurvature_eq_scalarCurvature_leviCivitaConnection
    ((riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin nV))).ofLE le_top)
    (by rw [ContMDiffRiemannianMetric.toRiemannianMetric_ofLE]; rfl)]
  exact TauCeti.Manifold.scalarCurvature_leviCivitaConnection_model_space _

/-- Product-manifold scalar curvature with a constant metric matrix: for any smooth Riemannian
metric `g_P` on a smooth finite-dimensional manifold `P` and any constant positive-definite
matrix `G_V` on `Fin nV → ℝ`, the product metric on `P × (Fin nV → ℝ)` has scalar curvature
`g_P.scalarCurvature p`. -/
theorem scalarCurvature_prod_constPosDefMatrix
    {E_P : Type*} [NormedAddCommGroup E_P] [NormedSpace ℝ E_P] [FiniteDimensional ℝ E_P]
    {H_P : Type*} [TopologicalSpace H_P] {I_P : ModelWithCorners ℝ E_P H_P}
    {P : Type*} [TopologicalSpace P] [T2Space P] [ChartedSpace H_P P] [IsManifold I_P ∞ P]
    (g_P : ContMDiffRiemannianMetric I_P ∞ E_P (fun x : P ↦ TangentSpace I_P x))
    {nV : ℕ} (G_V : Matrix (Fin nV) (Fin nV) ℝ) (hGV : G_V.PosDef)
    (p : P) (v : Fin nV → ℝ) :
    (g_P.prodTangentSpace (constMatrixMetric G_V hGV)).scalarCurvature (p, v) =
      g_P.scalarCurvature p := by
  rw [ContMDiffRiemannianMetric.scalarCurvature_prodTangentSpace,
    scalarCurvature_constMatrixMetric_eq_zero, add_zero]

/-- Storchak-sign corollary of `scalarCurvature_prod_constPosDefMatrix`:
$\check R_{\mathcal P \times \mathcal V}(p, v) = \check R_{\mathcal P}(p)$. -/
theorem checkScalarCurvature_prod_constPosDefMatrix
    {E_P : Type*} [NormedAddCommGroup E_P] [NormedSpace ℝ E_P] [FiniteDimensional ℝ E_P]
    {H_P : Type*} [TopologicalSpace H_P] {I_P : ModelWithCorners ℝ E_P H_P}
    {P : Type*} [TopologicalSpace P] [T2Space P] [ChartedSpace H_P P] [IsManifold I_P ∞ P]
    (g_P : ContMDiffRiemannianMetric I_P ∞ E_P (fun x : P ↦ TangentSpace I_P x))
    {nV : ℕ} (G_V : Matrix (Fin nV) (Fin nV) ℝ) (hGV : G_V.PosDef)
    (p : P) (v : Fin nV → ℝ) :
    -(g_P.prodTangentSpace (constMatrixMetric G_V hGV)).scalarCurvature (p, v) =
      -g_P.scalarCurvature p := by
  rw [scalarCurvature_prod_constPosDefMatrix]

end ProductScalarCurvature

end Papers.arxiv_2302_06095
