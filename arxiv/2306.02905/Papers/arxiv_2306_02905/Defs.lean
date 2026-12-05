module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Bode, Eder L. Sanchez Quiceno,
   "Inner and Partial non-degeneracy of mixed functions", arXiv:2306.02905,
   https://arxiv.org/abs/2306.02905, DOI: https://doi.org/10.2996/kmj48301. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2306.02905/README.md.
-/

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.OperatorNorm
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Complex.Euclidean.Space
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Function

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Data.Set.Finite.Range
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Complex

/-!
# Mixed Polynomials, Wirtinger Calculus, and Singular Sets on $\mathbb{C}^2$

This module formalizes the foundational carriers and differential-algebraic preliminaries for mixed
polynomials $f : \mathbb{C}^2 \to \mathbb{C}$ in two complex variables $(u, v)$ and their complex
conjugates $(\bar{u}, \bar{v})$, proved under standard Lean axioms.

Mixed polynomials are represented canonically on `MvPolynomial (Fin 4) ℂ`, where indices `0, 1, 2,
3` correspond to $u, \bar{u}, v, \bar{v}$, and evaluated on `EuclideanSpace ℂ (Fin 2)`. We prove
injectivity of evaluation (`evalMixed_injective`), real-analyticity and smoothness of mixed
polynomial maps, the real Fréchet derivative formula in terms of formal Wirtinger partial
derivatives, semialgebraicity in real coordinates, the algebraic singular-set equations
$s_{1,f} = s_{2,f} = s_{3,f} = 0$ and their equivalence with non-surjectivity of the real Fréchet
derivative (`mem_singularSet_iff_not_surjective_fderiv`), semiholomorphicity simplifications, and
isolated versus weakly isolated mixed singularity predicates.

## Main declarations

- `Papers.«arxiv-2306.02905».C2`, `Papers.«arxiv-2306.02905».mkC2`,
  `Papers.«arxiv-2306.02905».torusC2`: ambient Hermitian space $\mathbb{C}^2$ and open algebraic
  torus $(\mathbb{C}^*)^2$.
- `Papers.«arxiv-2306.02905».MixedPolynomial`, `Papers.«arxiv-2306.02905».varU`,
  `Papers.«arxiv-2306.02905».varUbar`, `Papers.«arxiv-2306.02905».varV`,
  `Papers.«arxiv-2306.02905».varVbar`, `Papers.«arxiv-2306.02905».evalMixed`,
  `Papers.«arxiv-2306.02905».evalMixed_injective`, `Papers.«arxiv-2306.02905».zeroSet`: mixed
  polynomial ring, evaluation on $\mathbb{C}^2$, faithfulness of evaluation, and mixed hypersurface
  $V_f = f^{-1}(0)$.
- `Papers.«arxiv-2306.02905».analyticOnNhd_evalMixed`,
  `Papers.«arxiv-2306.02905».contDiff_evalMixed`, `Papers.«arxiv-2306.02905».realPartMvPoly`,
  `Papers.«arxiv-2306.02905».imagPartMvPoly`,
  `Papers.«arxiv-2306.02905».isSemialgebraicMap_evalMixed_fin1`: real-analyticity, smoothness, and
  semialgebraicity of mixed polynomial maps.
- `Papers.«arxiv-2306.02905».conjMixed`, `Papers.«arxiv-2306.02905».pderivU`,
  `Papers.«arxiv-2306.02905».pderivUbar`, `Papers.«arxiv-2306.02905».pderivV`,
  `Papers.«arxiv-2306.02905».pderivVbar`, `Papers.«arxiv-2306.02905».hasFDerivAt_evalMixed`,
  `Papers.«arxiv-2306.02905».fderiv_evalMixed_apply`: formal conjugation, Wirtinger partial
  derivatives, and exact real Fréchet derivative formula.
- `Papers.«arxiv-2306.02905».s1`, `Papers.«arxiv-2306.02905».s2`, `Papers.«arxiv-2306.02905».s3`,
  `Papers.«arxiv-2306.02905».singularSet`,
  `Papers.«arxiv-2306.02905».mem_singularSet_iff_not_surjective_fderiv`: singular locus $\Sigma_f$
  and equivalence with real Jacobian rank strictly less than $2$.
- `Papers.«arxiv-2306.02905».IsVarSemiholomorphic`,
  `Papers.«arxiv-2306.02905».IsUSemiholomorphic`, `Papers.«arxiv-2306.02905».IsSemiholomorphic`,
  `Papers.«arxiv-2306.02905».mem_singularSet_of_isUSemiholomorphic`: semiholomorphic mixed
  polynomials and simplified singular-set equations.
- `Papers.«arxiv-2306.02905».HasIsolatedSingularity`,
  `Papers.«arxiv-2306.02905».HasWeaklyIsolatedSingularity`,
  `Papers.«arxiv-2306.02905».IsPuncturedIsolatedSingularity`,
  `Papers.«arxiv-2306.02905».IsPuncturedWeaklyIsolatedSingularity`,
  `Papers.«arxiv-2306.02905».restrictUZero`, `Papers.«arxiv-2306.02905».restrictVZero`: isolated
  and weakly isolated singularity predicates and coordinate-axis restrictions.

## Source correspondence

Corresponds to `NecessaryCond_withoutsemi.tex`
(`arXiv:2306.02905v1`), Section 1 (lines 183–186) and Section 2, `\label{sec:prem}`
(lines 510–559), as well as line 678 and line 1534:
- `\label{criticalpoint}`: `s1`, `s2`, `s3`, `singularSet`, and
  `mem_singularSet_iff_not_surjective_fderiv`.
- `\label{criticalpointsem}`: `IsVarSemiholomorphic`, `IsUSemiholomorphic`, `IsSemiholomorphic`,
  `mem_singularSet_of_isUSemiholomorphic`, `mem_singularSet_of_isUbarSemiholomorphic`,
  `mem_singularSet_of_isVSemiholomorphic`, and `mem_singularSet_of_isVbarSemiholomorphic`.
-/

public section

open scoped Topology ComplexConjugate

namespace Papers.arxiv_2306_02905

/-! ### Ambient space $\mathbb{C}^2$ and coordinate helpers -/

/-- The ambient complex Euclidean plane $\mathbb{C}^2$ equipped with the Hermitian $L^2$ norm. -/
abbrev C2 : Type := EuclideanSpace ℂ (Fin 2)

/-- Explicit pair constructor `(u, v) ↦ (u, v) ∈ ℂ²` on `C2`. -/
noncomputable def mkC2 (u v : ℂ) : C2 := WithLp.toLp 2 ![u, v]

theorem mkC2_def (u v : ℂ) : mkC2 u v = WithLp.toLp 2 ![u, v] := by rfl
@[simp, grind =] theorem mkC2_zero (u v : ℂ) : mkC2 u v 0 = u := by rfl
@[simp, grind =] theorem mkC2_one (u v : ℂ) : mkC2 u v 1 = v := by rfl

/-- Coordinatewise extensionality for points of `C2`. -/
theorem ext_C2 {z w : C2} (h0 : z 0 = w 0) (h1 : z 1 = w 1) : z = w := by
  ext i; fin_cases i
  · exact h0
  · exact h1

@[simp, grind =] theorem mkC2_eta (z : C2) : mkC2 (z 0) (z 1) = z := ext_C2 (by simp) (by simp)
@[simp, grind =] theorem mkC2_zero_zero : mkC2 0 0 = 0 := ext_C2 (by simp) (by simp)
@[simp] theorem mkC2_add (u₁ v₁ u₂ v₂ : ℂ) :
    mkC2 u₁ v₁ + mkC2 u₂ v₂ = mkC2 (u₁ + u₂) (v₁ + v₂) := ext_C2 (by simp) (by simp)
@[simp] theorem mkC2_sub (u₁ v₁ u₂ v₂ : ℂ) :
    mkC2 u₁ v₁ - mkC2 u₂ v₂ = mkC2 (u₁ - u₂) (v₁ - v₂) := ext_C2 (by simp) (by simp)
@[simp] theorem mkC2_neg (u v : ℂ) : -mkC2 u v = mkC2 (-u) (-v) := ext_C2 (by simp) (by simp)
@[simp] theorem mkC2_smul_real (r : ℝ) (u v : ℂ) : r • mkC2 u v = mkC2 (r • u) (r • v) :=
  ext_C2 (by simp) (by simp)
@[simp] theorem mkC2_smul_complex (c : ℂ) (u v : ℂ) : c • mkC2 u v = mkC2 (c * u) (c * v) :=
  ext_C2 (by simp) (by simp)

@[simp, grind =] theorem mkC2_eq_mkC2_iff {u₁ v₁ u₂ v₂ : ℂ} :
    mkC2 u₁ v₁ = mkC2 u₂ v₂ ↔ u₁ = u₂ ∧ v₁ = v₂ :=
  ⟨fun h ↦ ⟨by simpa using congrArg (· 0) h, by simpa using congrArg (· 1) h⟩,
    fun ⟨hu, hv⟩ ↦ hu ▸ hv ▸ rfl⟩

@[simp, grind =] theorem mkC2_eq_zero_iff {u v : ℂ} : mkC2 u v = 0 ↔ u = 0 ∧ v = 0 := by
  rw [← mkC2_zero_zero, mkC2_eq_mkC2_iff]

/-- Squared Euclidean norm on `C2` as the sum of squared moduli of the two coordinates. -/
theorem norm_C2_sq (z : C2) : ‖z‖ ^ 2 = ‖z 0‖ ^ 2 + ‖z 1‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]

@[simp] theorem norm_mkC2_sq (u v : ℂ) : ‖mkC2 u v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
  rw [norm_C2_sq, mkC2_zero, mkC2_one]

/-- The open complex algebraic torus $(\mathbb{C}^*)^2 = \{(u, v) \in \mathbb{C}^2 : u \neq 0
\wedge v \neq 0\}$. -/
def torusC2 : Set C2 := {z | z 0 ≠ 0 ∧ z 1 ≠ 0}

theorem torusC2_def : torusC2 = {z | z 0 ≠ 0 ∧ z 1 ≠ 0} := by rfl
@[simp, grind =] theorem mem_torusC2_iff {z : C2} : z ∈ torusC2 ↔ z 0 ≠ 0 ∧ z 1 ≠ 0 := by rfl
@[grind =] theorem mkC2_mem_torusC2_iff {u v : ℂ} : mkC2 u v ∈ torusC2 ↔ u ≠ 0 ∧ v ≠ 0 := by
  simp [mem_torusC2_iff]

/-- The algebraic torus $(\mathbb{C}^*)^2$ is open in $\mathbb{C}^2$. -/
theorem isOpen_torusC2 : IsOpen torusC2 := by
  have h0 : Continuous fun z : C2 ↦ z 0 := (EuclideanSpace.proj (0 : Fin 2) : C2 →L[ℂ] ℂ).continuous
  have h1 : Continuous fun z : C2 ↦ z 1 := (EuclideanSpace.proj (1 : Fin 2) : C2 →L[ℂ] ℂ).continuous
  exact (isOpen_ne.preimage h0).inter (isOpen_ne.preimage h1)

/-! ### Mixed polynomials, evaluation on $\mathbb{C}^2$, and faithfulness -/

/-- Canonical carrier for mixed polynomials $f(u, \bar{u}, v, \bar{v})$ in two complex variables
and their conjugates, represented as `MvPolynomial (Fin 4) ℂ` with indices `0, 1, 2, 3` standing
for $u, \bar{u}, v, \bar{v}$. -/
abbrev MixedPolynomial : Type := MvPolynomial (Fin 4) ℂ

/-- The formal variable $u$ (`X 0`) in `MixedPolynomial`. -/
noncomputable def varU : MixedPolynomial := MvPolynomial.X 0
/-- The formal conjugate variable $\bar{u}$ (`X 1`) in `MixedPolynomial`. -/
noncomputable def varUbar : MixedPolynomial := MvPolynomial.X 1
/-- The formal variable $v$ (`X 2`) in `MixedPolynomial`. -/
noncomputable def varV : MixedPolynomial := MvPolynomial.X 2
/-- The formal conjugate variable $\bar{v}$ (`X 3`) in `MixedPolynomial`. -/
noncomputable def varVbar : MixedPolynomial := MvPolynomial.X 3

theorem varU_def : varU = MvPolynomial.X 0 := by rfl
theorem varUbar_def : varUbar = MvPolynomial.X 1 := by rfl
theorem varV_def : varV = MvPolynomial.X 2 := by rfl
theorem varVbar_def : varVbar = MvPolynomial.X 3 := by rfl

/-- Variable assignment sending $z = (u, v) \in \mathbb{C}^2$ to $(u, \bar{u}, v, \bar{v})$. -/
noncomputable def evalAssign (z : C2) : Fin 4 → ℂ := ![z 0, conj (z 0), z 1, conj (z 1)]

theorem evalAssign_def (z : C2) : evalAssign z = ![z 0, conj (z 0), z 1, conj (z 1)] := by rfl
@[simp, grind =] theorem evalAssign_zero (z : C2) : evalAssign z 0 = z 0 := by rfl
@[simp, grind =] theorem evalAssign_one (z : C2) : evalAssign z 1 = conj (z 0) := by rfl
@[simp, grind =] theorem evalAssign_two (z : C2) : evalAssign z 2 = z 1 := by rfl
@[simp, grind =] theorem evalAssign_three (z : C2) : evalAssign z 3 = conj (z 1) := by rfl
@[simp] theorem evalAssign_origin : evalAssign 0 = 0 := by ext i; fin_cases i <;> simp

/-- Evaluation of a mixed polynomial $f(u, \bar{u}, v, \bar{v})$ at $z = (u, v) \in \mathbb{C}^2$.
-/
noncomputable def evalMixed (f : MixedPolynomial) (z : C2) : ℂ :=
  MvPolynomial.eval (evalAssign z) f

theorem evalMixed_def (f : MixedPolynomial) (z : C2) :
    evalMixed f z = MvPolynomial.eval (evalAssign z) f := by rfl

/-- Coordinatewise evaluation of a mixed polynomial at $(u, v) \in \mathbb{C} \times \mathbb{C}$. -/
noncomputable def evalMixedUV (f : MixedPolynomial) (u v : ℂ) : ℂ := evalMixed f (mkC2 u v)

theorem evalMixedUV_def (f : MixedPolynomial) (u v : ℂ) :
    evalMixedUV f u v = evalMixed f (mkC2 u v) := by rfl
@[simp, grind =] theorem evalMixedUV_apply (f : MixedPolynomial) (u v : ℂ) :
    evalMixedUV f u v = evalMixed f (mkC2 u v) := by rfl

@[simp, grind =] theorem evalMixed_zero (z : C2) : evalMixed 0 z = 0 := by simp [evalMixed_def]
@[simp, grind =] theorem evalMixed_one (z : C2) : evalMixed 1 z = 1 := by simp [evalMixed_def]
@[simp, grind =] theorem evalMixed_C (c : ℂ) (z : C2) : evalMixed (MvPolynomial.C c) z = c := by
  simp [evalMixed_def]
@[simp, grind =] theorem evalMixed_X (i : Fin 4) (z : C2) :
    evalMixed (MvPolynomial.X i) z = evalAssign z i := by simp [evalMixed_def]
@[simp, grind =] theorem evalMixed_varU (z : C2) : evalMixed varU z = z 0 := by simp [varU_def]
@[simp, grind =] theorem evalMixed_varUbar (z : C2) : evalMixed varUbar z = conj (z 0) := by
  simp [varUbar_def]
@[simp, grind =] theorem evalMixed_varV (z : C2) : evalMixed varV z = z 1 := by simp [varV_def]
@[simp, grind =] theorem evalMixed_varVbar (z : C2) : evalMixed varVbar z = conj (z 1) := by
  simp [varVbar_def]
@[simp, grind =] theorem evalMixed_add (f g : MixedPolynomial) (z : C2) :
    evalMixed (f + g) z = evalMixed f z + evalMixed g z := by simp [evalMixed_def]
@[simp, grind =] theorem evalMixed_sub (f g : MixedPolynomial) (z : C2) :
    evalMixed (f - g) z = evalMixed f z - evalMixed g z := by simp [evalMixed_def]
@[simp, grind =] theorem evalMixed_neg (f : MixedPolynomial) (z : C2) :
    evalMixed (-f) z = -evalMixed f z := by simp [evalMixed_def]
@[simp, grind =] theorem evalMixed_mul (f g : MixedPolynomial) (z : C2) :
    evalMixed (f * g) z = evalMixed f z * evalMixed g z := by simp [evalMixed_def]
@[simp, grind =] theorem evalMixed_pow (f : MixedPolynomial) (n : ℕ) (z : C2) :
    evalMixed (f ^ n) z = evalMixed f z ^ n := by simp [evalMixed_def]
@[simp, grind =] theorem evalMixed_smul (c : ℂ) (f : MixedPolynomial) (z : C2) :
    evalMixed (c • f) z = c * evalMixed f z := by simp [evalMixed_def, Algebra.smul_def]
@[simp, grind =] theorem evalMixed_sum {ι : Type*} (s : Finset ι) (g : ι → MixedPolynomial)
    (z : C2) : evalMixed (∑ i ∈ s, g i) z = ∑ i ∈ s, evalMixed (g i) z := by simp [evalMixed_def]
@[simp, grind =] theorem evalMixed_prod {ι : Type*} (s : Finset ι) (g : ι → MixedPolynomial)
    (z : C2) : evalMixed (∏ i ∈ s, g i) z = ∏ i ∈ s, evalMixed (g i) z := by simp [evalMixed_def]

/-- Evaluation of a mixed monomial $c u^{\nu_1} \bar{u}^{\mu_1} v^{\nu_2} \bar{v}^{\mu_2}$. -/
theorem evalMixed_monomial (d : Fin 4 →₀ ℕ) (c : ℂ) (z : C2) :
    evalMixed (MvPolynomial.monomial d c) z =
      c * z 0 ^ d 0 * conj (z 0) ^ d 1 * z 1 ^ d 2 * conj (z 1) ^ d 3 := by
  rw [evalMixed_def, MvPolynomial.eval_monomial, Finsupp.prod_of_support_subset _
    (Finset.subset_univ d.support) _ (fun _ _ ↦ pow_zero _), Fin.prod_univ_four]
  simp only [evalAssign_zero, evalAssign_one, evalAssign_two, evalAssign_three]
  ring

/-- Value of a mixed polynomial at the origin $0 \in \mathbb{C}^2$ is its constant term. -/
theorem evalMixed_origin (f : MixedPolynomial) : evalMixed f 0 = f.coeff 0 := by
  rw [evalMixed_def, evalAssign_origin, ← MvPolynomial.constantCoeff_eq]
  induction f using MvPolynomial.induction_on <;> simp_all

/-- A mixed polynomial vanishes at the origin if and only if its constant term is zero. -/
@[simp, grind =]
theorem evalMixed_zero_eq_zero_iff {f : MixedPolynomial} : evalMixed f 0 = 0 ↔ f.coeff 0 = 0 := by
  rw [evalMixed_origin]

private noncomputable def toRealVarsAlgHom : MixedPolynomial →ₐ[ℂ] MixedPolynomial :=
  MvPolynomial.aeval
    ![MvPolynomial.X 0 + MvPolynomial.C Complex.I * MvPolynomial.X 1,
      MvPolynomial.X 0 - MvPolynomial.C Complex.I * MvPolynomial.X 1,
      MvPolynomial.X 2 + MvPolynomial.C Complex.I * MvPolynomial.X 3,
      MvPolynomial.X 2 - MvPolynomial.C Complex.I * MvPolynomial.X 3]

private noncomputable def fromRealVarsAlgHom : MixedPolynomial →ₐ[ℂ] MixedPolynomial :=
  MvPolynomial.aeval
    ![MvPolynomial.C (1 / 2 : ℂ) * (MvPolynomial.X 0 + MvPolynomial.X 1),
      MvPolynomial.C (-(Complex.I / 2)) * (MvPolynomial.X 0 - MvPolynomial.X 1),
      MvPolynomial.C (1 / 2 : ℂ) * (MvPolynomial.X 2 + MvPolynomial.X 3),
      MvPolynomial.C (-(Complex.I / 2)) * (MvPolynomial.X 2 - MvPolynomial.X 3)]

private theorem fromRealVars_toRealVars (f : MixedPolynomial) :
    fromRealVarsAlgHom (toRealVarsAlgHom f) = f := by
  have hcomp : fromRealVarsAlgHom.comp toRealVarsAlgHom = AlgHom.id ℂ MixedPolynomial := by
    apply MvPolynomial.algHom_ext
    intro i
    have hI : (Complex.I : ℂ) ^ 2 = -1 := Complex.I_sq
    fin_cases i
    · apply MvPolynomial.funext; intro x
      simp [toRealVarsAlgHom, fromRealVarsAlgHom]
      linear_combination (-(1 / 2 : ℂ) * x 0 + (1 / 2 : ℂ) * x 1) * hI
    · apply MvPolynomial.funext; intro x
      simp [toRealVarsAlgHom, fromRealVarsAlgHom]
      linear_combination ((1 / 2 : ℂ) * x 0 - (1 / 2 : ℂ) * x 1) * hI
    · apply MvPolynomial.funext; intro x
      simp [toRealVarsAlgHom, fromRealVarsAlgHom]
      linear_combination (-(1 / 2 : ℂ) * x 2 + (1 / 2 : ℂ) * x 3) * hI
    · apply MvPolynomial.funext; intro x
      simp [toRealVarsAlgHom, fromRealVarsAlgHom]
      linear_combination ((1 / 2 : ℂ) * x 2 - (1 / 2 : ℂ) * x 3) * hI
  exact AlgHom.congr_fun hcomp f

/-- Evaluation of mixed polynomials as functions $\mathbb{C}^2 \to \mathbb{C}$ is injective: two
mixed polynomials induce the same map on $\mathbb{C}^2$ if and only if their formal coefficients in
$\mathbb{C}[u, \bar{u}, v, \bar{v}]$ coincide. -/
theorem evalMixed_injective : Function.Injective evalMixed := by
  intro f g hfg
  have hsub : ∀ z : C2, evalMixed (f - g) z = 0 := fun z ↦ by
    rw [evalMixed_sub, congrFun hfg z, sub_self]
  suffices hzero : toRealVarsAlgHom (f - g) = 0 by
    have h1 := congrArg fromRealVarsAlgHom hzero
    rw [fromRealVars_toRealVars, map_zero] at h1
    exact sub_eq_zero.mp h1
  have hinf : ∀ _ : Fin 4, (Set.range (Complex.ofReal : ℝ → ℂ)).Infinite :=
    fun _ ↦ Set.infinite_range_of_injective Complex.ofReal_injective
  refine MvPolynomial.funext_set (fun _ ↦ Set.range (Complex.ofReal : ℝ → ℂ)) hinf ?_
  intro y hy
  rw [map_zero]
  choose r hr using fun i : Fin 4 ↦ hy i (Set.mem_univ i)
  have hy_eq : y = fun i ↦ (r i : ℂ) := funext fun i ↦ (hr i).symm
  rw [hy_eq]
  let z : C2 := mkC2 ((r 0 : ℂ) + Complex.I * (r 1 : ℂ)) ((r 2 : ℂ) + Complex.I * (r 3 : ℂ))
  let L : Fin 4 → MixedPolynomial :=
    ![MvPolynomial.X 0 + MvPolynomial.C Complex.I * MvPolynomial.X 1,
      MvPolynomial.X 0 - MvPolynomial.C Complex.I * MvPolynomial.X 1,
      MvPolynomial.X 2 + MvPolynomial.C Complex.I * MvPolynomial.X 3,
      MvPolynomial.X 2 - MvPolynomial.C Complex.I * MvPolynomial.X 3]
  have hassign : (fun j : Fin 4 ↦ MvPolynomial.eval (fun i ↦ (r i : ℂ)) (L j)) = evalAssign z := by
    ext j; fin_cases j <;> simp [L, z, sub_eq_add_neg, mul_comm Complex.I]
  have heval : MvPolynomial.eval (fun i ↦ (r i : ℂ)) (toRealVarsAlgHom (f - g)) =
      evalMixed (f - g) z := by
    rw [toRealVarsAlgHom, MvPolynomial.aeval_eq_bind₁, evalMixed_def, ← hassign]
    change MvPolynomial.eval (fun i ↦ (r i : ℂ)) (MvPolynomial.bind₁ L (f - g)) = _
    simp only [← MvPolynomial.coe_aeval_eq_eval]
    exact MvPolynomial.aeval_bind₁ _ L (f - g)
  rw [heval, hsub z]

/-- Two mixed polynomials agree iff they take the same value at every point of $\mathbb{C}^2$. -/
theorem evalMixed_eq_iff {f g : MixedPolynomial} :
    f = g ↔ ∀ z : C2, evalMixed f z = evalMixed g z :=
  ⟨fun h _ ↦ h ▸ rfl, fun h ↦ evalMixed_injective (funext h)⟩

/-- The mixed hypersurface $V_f = \{z \in \mathbb{C}^2 : f(z) = 0\}$ cut out by $f$. -/
def zeroSet (f : MixedPolynomial) : Set C2 := {z | evalMixed f z = 0}

theorem zeroSet_def (f : MixedPolynomial) : zeroSet f = {z | evalMixed f z = 0} := by rfl
@[simp, grind =] theorem mem_zeroSet_iff {f : MixedPolynomial} {z : C2} :
    z ∈ zeroSet f ↔ evalMixed f z = 0 := by rfl

/-! ### Real-analyticity, smoothness, and semialgebraicity of `evalMixed` -/

/-- Continuous $\mathbb{R}$-linear coordinate evaluation maps $(u, \bar{u}, v, \bar{v})$ on
`C2`. -/
noncomputable def evalAssignCLM : Fin 4 → C2 →L[ℝ] ℂ
  | 0 => (EuclideanSpace.proj (0 : Fin 2) : C2 →L[ℂ] ℂ).restrictScalars ℝ
  | 1 => Complex.conjCLE.toContinuousLinearMap.comp
      ((EuclideanSpace.proj (0 : Fin 2) : C2 →L[ℂ] ℂ).restrictScalars ℝ)
  | 2 => (EuclideanSpace.proj (1 : Fin 2) : C2 →L[ℂ] ℂ).restrictScalars ℝ
  | 3 => Complex.conjCLE.toContinuousLinearMap.comp
      ((EuclideanSpace.proj (1 : Fin 2) : C2 →L[ℂ] ℂ).restrictScalars ℝ)

@[simp, grind =] theorem evalAssignCLM_apply (i : Fin 4) (z : C2) :
    evalAssignCLM i z = evalAssign z i := by fin_cases i <;> rfl

/-- Every mixed polynomial defines a real-analytic map $\mathbb{C}^2 \to \mathbb{C}$ on all of
$\mathbb{C}^2$. -/
theorem analyticOnNhd_evalMixed (f : MixedPolynomial) : AnalyticOnNhd ℝ (evalMixed f) Set.univ := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    have heq : evalMixed (MvPolynomial.C c) = fun _ : C2 ↦ c := funext (evalMixed_C c)
    rw [heq]; exact analyticOnNhd_const
  | add p q hp hq =>
    have heq : evalMixed (p + q) = evalMixed p + evalMixed q := funext (evalMixed_add p q)
    rw [heq]; exact hp.add hq
  | mul_X p i hp =>
    have heq : evalMixed (p * MvPolynomial.X i) = fun z : C2 ↦ evalMixed p z * evalAssignCLM i z :=
      funext fun z ↦ by simp
    rw [heq]; exact hp.mul ((evalAssignCLM i).analyticOnNhd Set.univ)

/-- Pointwise real-analyticity of `evalMixed f` at any $z \in \mathbb{C}^2$. -/
theorem analyticAt_evalMixed (f : MixedPolynomial) (z : C2) : AnalyticAt ℝ (evalMixed f) z :=
  analyticOnNhd_evalMixed f z (Set.mem_univ z)

/-- Every mixed polynomial map $\mathbb{C}^2 \to \mathbb{C}$ is smooth of arbitrary order over
$\mathbb{R}$. -/
theorem contDiff_evalMixed {n : WithTop ℕ∞} (f : MixedPolynomial) : ContDiff ℝ n (evalMixed f) :=
  contDiff_iff_contDiffAt.mpr fun z ↦ (analyticAt_evalMixed f z).contDiffAt

/-- Continuity of mixed polynomial evaluation on $\mathbb{C}^2$. -/
theorem continuous_evalMixed (f : MixedPolynomial) : Continuous (evalMixed f) :=
  (contDiff_evalMixed (n := 0) f).continuous

/-- The mixed hypersurface $V_f = f^{-1}(0)$ is closed in $\mathbb{C}^2$. -/
theorem isClosed_zeroSet (f : MixedPolynomial) : IsClosed (zeroSet f) :=
  isClosed_singleton.preimage (continuous_evalMixed f)

/-- Canonical continuous $\mathbb{R}$-linear equivalence identifying `C2` with real coordinates
`Fin 2 ⊕ Fin 2 → ℝ`, where `Sum.inl j` and `Sum.inr j` are the real and imaginary parts of the
$j$-th complex coordinate. -/
noncomputable def c2RealCoordEquiv : C2 ≃L[ℝ] (Fin 2 ⊕ Fin 2 → ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun z ↦ TauCeti.complexToRealPi (Fin 2) z.ofLp
      invFun := fun a ↦ WithLp.toLp 2 ((TauCeti.complexToRealPi (Fin 2)).symm a)
      left_inv := fun z ↦ by simp
      right_inv := fun a ↦ by simp
      map_add' := fun z w ↦ by simp [map_add]
      map_smul' := fun r z ↦ by simp [map_smul] }

@[simp, grind =] theorem c2RealCoordEquiv_apply (z : C2) (k : Fin 2 ⊕ Fin 2) :
    c2RealCoordEquiv z k = Sum.elim (fun i ↦ (z i).re) (fun i ↦ (z i).im) k := by
  change TauCeti.complexToRealPi (Fin 2) z.ofLp k = _
  rw [TauCeti.complexToRealPi_apply]

@[simp, grind =] theorem c2RealCoordEquiv_symm_apply (a : Fin 2 ⊕ Fin 2 → ℝ) (j : Fin 2) :
    c2RealCoordEquiv.symm a j =
      (a (Sum.inl j) : ℂ) + (a (Sum.inr j) : ℂ) * Complex.I := by
  change (TauCeti.complexToRealPi (Fin 2)).symm a j = _
  rw [TauCeti.complexToRealPi_symm_apply]

private noncomputable def mixedToComplexCoordPoly (f : MixedPolynomial) :
    MvPolynomial (Fin 2 ⊕ Fin 2) ℂ :=
  MvPolynomial.bind₁
    ![MvPolynomial.X (Sum.inl 0) + MvPolynomial.X (Sum.inr 0) * MvPolynomial.C Complex.I,
      MvPolynomial.X (Sum.inl 0) - MvPolynomial.X (Sum.inr 0) * MvPolynomial.C Complex.I,
      MvPolynomial.X (Sum.inl 1) + MvPolynomial.X (Sum.inr 1) * MvPolynomial.C Complex.I,
      MvPolynomial.X (Sum.inl 1) - MvPolynomial.X (Sum.inr 1) * MvPolynomial.C Complex.I] f

/-- Real polynomial in the four real coordinates of $z \in \mathbb{C}^2$ computing
$\mathrm{Re}(f(z))$. -/
noncomputable def realPartMvPoly (f : MixedPolynomial) : MvPolynomial (Fin 2 ⊕ Fin 2) ℝ :=
  ∑ d ∈ (mixedToComplexCoordPoly f).support,
    MvPolynomial.monomial d ((mixedToComplexCoordPoly f).coeff d).re

/-- Real polynomial in the four real coordinates of $z \in \mathbb{C}^2$ computing
$\mathrm{Im}(f(z))$. -/
noncomputable def imagPartMvPoly (f : MixedPolynomial) : MvPolynomial (Fin 2 ⊕ Fin 2) ℝ :=
  ∑ d ∈ (mixedToComplexCoordPoly f).support,
    MvPolynomial.monomial d ((mixedToComplexCoordPoly f).coeff d).im

private theorem eval_mixedToComplexCoordPoly (f : MixedPolynomial) (z : C2) :
    MvPolynomial.eval (fun k ↦ (c2RealCoordEquiv z k : ℂ)) (mixedToComplexCoordPoly f) =
      evalMixed f z := by
  let L : Fin 4 → MvPolynomial (Fin 2 ⊕ Fin 2) ℂ :=
    ![MvPolynomial.X (Sum.inl 0) + MvPolynomial.X (Sum.inr 0) * MvPolynomial.C Complex.I,
      MvPolynomial.X (Sum.inl 0) - MvPolynomial.X (Sum.inr 0) * MvPolynomial.C Complex.I,
      MvPolynomial.X (Sum.inl 1) + MvPolynomial.X (Sum.inr 1) * MvPolynomial.C Complex.I,
      MvPolynomial.X (Sum.inl 1) - MvPolynomial.X (Sum.inr 1) * MvPolynomial.C Complex.I]
  have hassign : (fun i : Fin 4 ↦ MvPolynomial.eval (fun k ↦ (c2RealCoordEquiv z k : ℂ)) (L i)) =
      evalAssign z := by
    ext i
    fin_cases i <;> (apply Complex.ext <;> simp [L])
  rw [evalMixed_def, ← hassign]
  change MvPolynomial.eval (fun k ↦ (c2RealCoordEquiv z k : ℂ)) (MvPolynomial.bind₁ L f) = _
  simp only [← MvPolynomial.coe_aeval_eq_eval]
  exact MvPolynomial.aeval_bind₁ _ L f

/-- Evaluation of `realPartMvPoly f` on the real coordinates of $z \in \mathbb{C}^2$ equals
$\mathrm{Re}(f(z))$. -/
@[simp, grind =]
theorem eval_realPartMvPoly (f : MixedPolynomial) (z : C2) :
    MvPolynomial.eval (c2RealCoordEquiv z) (realPartMvPoly f) = (evalMixed f z).re := by
  rw [← eval_mixedToComplexCoordPoly f z, realPartMvPoly]
  set r := mixedToComplexCoordPoly f
  set a := c2RealCoordEquiv z
  have hmon (d : (Fin 2 ⊕ Fin 2) →₀ ℕ) :
      ∏ s ∈ d.support, (a s : ℂ) ^ d s = ((∏ s ∈ d.support, a s ^ d s : ℝ) : ℂ) := by
    push_cast; rfl
  rw [MvPolynomial.eval_eq (X := fun k ↦ (a k : ℂ)) r, Complex.re_sum, map_sum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [MvPolynomial.eval_monomial, Finsupp.prod, hmon, Complex.re_mul_ofReal]

/-- Evaluation of `imagPartMvPoly f` on the real coordinates of $z \in \mathbb{C}^2$ equals
$\mathrm{Im}(f(z))$. -/
@[simp, grind =]
theorem eval_imagPartMvPoly (f : MixedPolynomial) (z : C2) :
    MvPolynomial.eval (c2RealCoordEquiv z) (imagPartMvPoly f) = (evalMixed f z).im := by
  rw [← eval_mixedToComplexCoordPoly f z, imagPartMvPoly]
  set r := mixedToComplexCoordPoly f
  set a := c2RealCoordEquiv z
  have hmon (d : (Fin 2 ⊕ Fin 2) →₀ ℕ) :
      ∏ s ∈ d.support, (a s : ℂ) ^ d s = ((∏ s ∈ d.support, a s ^ d s : ℝ) : ℂ) := by
    push_cast; rfl
  rw [MvPolynomial.eval_eq (X := fun k ↦ (a k : ℂ)) r, Complex.im_sum, map_sum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [MvPolynomial.eval_monomial, Finsupp.prod, hmon, Complex.im_mul_ofReal]

/-- The zero locus $V_f$ of any mixed polynomial is semialgebraic in real coordinates. -/
theorem isSemialgebraic_zeroSet (f : MixedPolynomial) :
    TauCeti.IsSemialgebraic (c2RealCoordEquiv '' zeroSet f) := by
  have heq : c2RealCoordEquiv '' zeroSet f =
      {a | MvPolynomial.eval a (realPartMvPoly f) = 0} ∩
        {a | MvPolynomial.eval a (imagPartMvPoly f) = 0} := by
    ext a
    constructor
    · rintro ⟨z, hz, rfl⟩
      simp [mem_zeroSet_iff.mp hz]
    · rintro ⟨hre, him⟩
      refine ⟨c2RealCoordEquiv.symm a, ?_, c2RealCoordEquiv.apply_symm_apply a⟩
      rw [mem_zeroSet_iff, Complex.ext_iff]
      simp only [Set.mem_ofPred_eq] at hre him
      rw [← eval_realPartMvPoly, ← eval_imagPartMvPoly, c2RealCoordEquiv.apply_symm_apply]
      exact ⟨hre, him⟩
  rw [heq]
  exact (TauCeti.isSemialgebraic_eval_eq_zero _).inter (TauCeti.isSemialgebraic_eval_eq_zero _)

/-- Every mixed polynomial map is semialgebraic in the real coordinates of `TauCeti.complexToRealPi`
with target indexed by `Fin 1`. -/
theorem isSemialgebraicMap_evalMixed_fin1 (f : MixedPolynomial) :
    TauCeti.IsSemialgebraicMap (fun a : Fin 2 ⊕ Fin 2 → ℝ ↦
      TauCeti.complexToRealPi (Fin 1) (fun _ ↦ evalMixed f (c2RealCoordEquiv.symm a))) := by
  let idx : Fin 4 → (Fin 2 ⊕ Fin 1) ⊕ (Fin 2 ⊕ Fin 1) :=
    ![Sum.inl (Sum.inl 0), Sum.inr (Sum.inl 0), Sum.inl (Sum.inl 1), Sum.inr (Sum.inl 1)]
  let R : Unit → MvPolynomial ((Fin 2 ⊕ Fin 1) ⊕ (Fin 2 ⊕ Fin 1)) ℂ :=
    fun _ ↦ MvPolynomial.rename idx f - MvPolynomial.X (Sum.inl (Sum.inr 0))
  have h := TauCeti.isSemialgebraicOn_complexToRealPi_of_forall_eq_iff
    (σ := Fin 2) (τ := Fin 1) (ι := Unit)
    (g := fun z _ ↦ evalMixed f (WithLp.toLp 2 z)) (s := Set.univ)
    (by simp [TauCeti.isSemialgebraic_univ]) R (by
      intro z _ w
      simp only [Unique.forall_iff, R, map_sub, MvPolynomial.eval_X, Sum.elim_inl, Sum.elim_inr,
        sub_eq_zero]
      rw [MvPolynomial.eval_rename]
      have hcomp : (Sum.elim (Sum.elim z w) fun t ↦ star (Sum.elim z w t)) ∘ idx =
          evalAssign (WithLp.toLp 2 z) := by ext i; fin_cases i <;> rfl
      rw [hcomp, ← evalMixed_def]
      exact ⟨fun h ↦ congrFun h 0, fun h ↦ funext fun j ↦ Subsingleton.elim 0 j ▸ h⟩)
  rw [Set.preimage_univ, TauCeti.isSemialgebraicOn_univ] at h
  exact h

/-! ### Formal conjugation, Wirtinger partial derivatives, and Fréchet derivative -/

/-- Involution on `Fin 4` swapping each variable index with its formal conjugate:
$0 \leftrightarrow 1$ ($u \leftrightarrow \bar{u}$) and $2 \leftrightarrow 3$
($v \leftrightarrow \bar{v}$). -/
def conjVar : Fin 4 → Fin 4 := ![1, 0, 3, 2]

theorem conjVar_def : conjVar = ![1, 0, 3, 2] := by rfl
@[simp, grind =] theorem conjVar_zero : conjVar 0 = 1 := by rfl
@[simp, grind =] theorem conjVar_one : conjVar 1 = 0 := by rfl
@[simp, grind =] theorem conjVar_two : conjVar 2 = 3 := by rfl
@[simp, grind =] theorem conjVar_three : conjVar 3 = 2 := by rfl
@[simp, grind =] theorem conjVar_conjVar (i : Fin 4) : conjVar (conjVar i) = i := by
  fin_cases i <;> rfl
theorem conjVar_involutive : Function.Involutive conjVar := conjVar_conjVar

/-- Formal complex conjugation $\bar{f}$ of a mixed polynomial, conjugating every coefficient and
swapping $u \leftrightarrow \bar{u}$ and $v \leftrightarrow \bar{v}$. -/
noncomputable def conjMixed (f : MixedPolynomial) : MixedPolynomial :=
  MvPolynomial.eval₂Hom (MvPolynomial.C.comp (starRingEnd ℂ)) ![varUbar, varU, varVbar, varV] f

theorem conjMixed_def (f : MixedPolynomial) :
    conjMixed f = MvPolynomial.eval₂Hom (MvPolynomial.C.comp (starRingEnd ℂ))
      ![varUbar, varU, varVbar, varV] f := by rfl

@[simp, grind =] theorem conjMixed_zero : conjMixed 0 = 0 := by simp [conjMixed_def]
@[simp, grind =] theorem conjMixed_one : conjMixed 1 = 1 := by simp [conjMixed_def]
@[simp, grind =] theorem conjMixed_C (c : ℂ) :
    conjMixed (MvPolynomial.C c) = MvPolynomial.C (conj c) := by simp [conjMixed_def]

@[simp, grind =] theorem conjMixed_X (i : Fin 4) :
    conjMixed (MvPolynomial.X i) = MvPolynomial.X (conjVar i) := by
  fin_cases i
  · simp [conjMixed_def, varUbar_def]
  · simp [conjMixed_def, varU_def]
  · simp [conjMixed_def, varVbar_def]
  · simp [conjMixed_def, varV_def]

@[simp, grind =] theorem conjMixed_varU : conjMixed varU = varUbar := by
  simp [varU_def, varUbar_def]
@[simp, grind =] theorem conjMixed_varUbar : conjMixed varUbar = varU := by
  simp [varU_def, varUbar_def]
@[simp, grind =] theorem conjMixed_varV : conjMixed varV = varVbar := by
  simp [varV_def, varVbar_def]
@[simp, grind =] theorem conjMixed_varVbar : conjMixed varVbar = varV := by
  simp [varV_def, varVbar_def]

@[simp, grind =] theorem conjMixed_add (f g : MixedPolynomial) :
    conjMixed (f + g) = conjMixed f + conjMixed g := by simp [conjMixed_def]
@[simp, grind =] theorem conjMixed_neg (f : MixedPolynomial) : conjMixed (-f) = -conjMixed f := by
  rw [conjMixed_def, map_neg, ← conjMixed_def]
@[simp, grind =] theorem conjMixed_sub (f g : MixedPolynomial) :
    conjMixed (f - g) = conjMixed f - conjMixed g := by
  rw [sub_eq_add_neg, conjMixed_add, conjMixed_neg, ← sub_eq_add_neg]
@[simp, grind =] theorem conjMixed_mul (f g : MixedPolynomial) :
    conjMixed (f * g) = conjMixed f * conjMixed g := by simp [conjMixed_def]
@[simp, grind =] theorem conjMixed_pow (f : MixedPolynomial) (n : ℕ) :
    conjMixed (f ^ n) = conjMixed f ^ n := by simp [conjMixed_def]
@[simp, grind =] theorem conjMixed_sum {ι : Type*} (s : Finset ι) (g : ι → MixedPolynomial) :
    conjMixed (∑ i ∈ s, g i) = ∑ i ∈ s, conjMixed (g i) := by simp [conjMixed_def]

/-- Evaluating the formal conjugate $\bar{f}$ at $z \in \mathbb{C}^2$ computes $\overline{f(z)}$. -/
@[simp, grind =]
theorem evalMixed_conjMixed (f : MixedPolynomial) (z : C2) :
    evalMixed (conjMixed f) z = conj (evalMixed f z) := by
  induction f using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => fin_cases i <;> simp [hp]

/-- Formal conjugation of mixed polynomials is an involution. -/
@[simp, grind =]
theorem conjMixed_conjMixed (f : MixedPolynomial) : conjMixed (conjMixed f) = f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem conjMixed_involutive : Function.Involutive conjMixed := conjMixed_conjMixed

@[simp, grind =] theorem conjMixed_eq_zero_iff {f : MixedPolynomial} : conjMixed f = 0 ↔ f = 0 :=
  ⟨fun h ↦ by simpa using congrArg conjMixed h, fun h ↦ by simp [h]⟩

/-- Formal Wirtinger partial derivative $f_u = \partial f / \partial u$. -/
noncomputable def pderivU (f : MixedPolynomial) : MixedPolynomial := MvPolynomial.pderiv 0 f
/-- Formal Wirtinger partial derivative $f_{\bar{u}} = \partial f / \partial \bar{u}$. -/
noncomputable def pderivUbar (f : MixedPolynomial) : MixedPolynomial := MvPolynomial.pderiv 1 f
/-- Formal Wirtinger partial derivative $f_v = \partial f / \partial v$. -/
noncomputable def pderivV (f : MixedPolynomial) : MixedPolynomial := MvPolynomial.pderiv 2 f
/-- Formal Wirtinger partial derivative $f_{\bar{v}} = \partial f / \partial \bar{v}$. -/
noncomputable def pderivVbar (f : MixedPolynomial) : MixedPolynomial := MvPolynomial.pderiv 3 f

theorem pderivU_def (f : MixedPolynomial) : pderivU f = MvPolynomial.pderiv 0 f := by rfl
theorem pderivUbar_def (f : MixedPolynomial) : pderivUbar f = MvPolynomial.pderiv 1 f := by rfl
theorem pderivV_def (f : MixedPolynomial) : pderivV f = MvPolynomial.pderiv 2 f := by rfl
theorem pderivVbar_def (f : MixedPolynomial) : pderivVbar f = MvPolynomial.pderiv 3 f := by rfl

@[simp, grind =] theorem pderivU_zero : pderivU 0 = 0 := map_zero _
@[simp, grind =] theorem pderivUbar_zero : pderivUbar 0 = 0 := map_zero _
@[simp, grind =] theorem pderivV_zero : pderivV 0 = 0 := map_zero _
@[simp, grind =] theorem pderivVbar_zero : pderivVbar 0 = 0 := map_zero _
@[simp, grind =] theorem pderivU_one : pderivU 1 = 0 := MvPolynomial.pderiv_one
@[simp, grind =] theorem pderivUbar_one : pderivUbar 1 = 0 := MvPolynomial.pderiv_one
@[simp, grind =] theorem pderivV_one : pderivV 1 = 0 := MvPolynomial.pderiv_one
@[simp, grind =] theorem pderivVbar_one : pderivVbar 1 = 0 := MvPolynomial.pderiv_one
@[simp, grind =] theorem pderivU_C (c : ℂ) : pderivU (MvPolynomial.C c) = 0 := MvPolynomial.pderiv_C
@[simp, grind =] theorem pderivUbar_C (c : ℂ) : pderivUbar (MvPolynomial.C c) = 0 :=
  MvPolynomial.pderiv_C
@[simp, grind =] theorem pderivV_C (c : ℂ) : pderivV (MvPolynomial.C c) = 0 := MvPolynomial.pderiv_C
@[simp, grind =] theorem pderivVbar_C (c : ℂ) : pderivVbar (MvPolynomial.C c) = 0 :=
  MvPolynomial.pderiv_C

@[simp, grind =] theorem pderivU_varU : pderivU varU = 1 := MvPolynomial.pderiv_X_self 0
@[simp, grind =] theorem pderivU_varUbar : pderivU varUbar = 0 := by simp [pderivU_def, varUbar_def]
@[simp, grind =] theorem pderivU_varV : pderivU varV = 0 := by simp [pderivU_def, varV_def]
@[simp, grind =] theorem pderivU_varVbar : pderivU varVbar = 0 := by simp [pderivU_def, varVbar_def]
@[simp, grind =] theorem pderivUbar_varU : pderivUbar varU = 0 := by simp [pderivUbar_def, varU_def]
@[simp, grind =] theorem pderivUbar_varUbar : pderivUbar varUbar = 1 := MvPolynomial.pderiv_X_self 1
@[simp, grind =] theorem pderivUbar_varV : pderivUbar varV = 0 := by simp [pderivUbar_def, varV_def]
@[simp, grind =] theorem pderivUbar_varVbar : pderivUbar varVbar = 0 := by
  simp [pderivUbar_def, varVbar_def]
@[simp, grind =] theorem pderivV_varU : pderivV varU = 0 := by simp [pderivV_def, varU_def]
@[simp, grind =] theorem pderivV_varUbar : pderivV varUbar = 0 := by simp [pderivV_def, varUbar_def]
@[simp, grind =] theorem pderivV_varV : pderivV varV = 1 := MvPolynomial.pderiv_X_self 2
@[simp, grind =] theorem pderivV_varVbar : pderivV varVbar = 0 := by simp [pderivV_def, varVbar_def]
@[simp, grind =] theorem pderivVbar_varU : pderivVbar varU = 0 := by simp [pderivVbar_def, varU_def]
@[simp, grind =] theorem pderivVbar_varUbar : pderivVbar varUbar = 0 := by
  simp [pderivVbar_def, varUbar_def]
@[simp, grind =] theorem pderivVbar_varV : pderivVbar varV = 0 := by simp [pderivVbar_def, varV_def]
@[simp, grind =] theorem pderivVbar_varVbar : pderivVbar varVbar = 1 := MvPolynomial.pderiv_X_self 3

@[simp, grind =] theorem pderivU_add (f g : MixedPolynomial) :
    pderivU (f + g) = pderivU f + pderivU g := map_add _ f g
@[simp, grind =] theorem pderivUbar_add (f g : MixedPolynomial) :
    pderivUbar (f + g) = pderivUbar f + pderivUbar g := map_add _ f g
@[simp, grind =] theorem pderivV_add (f g : MixedPolynomial) :
    pderivV (f + g) = pderivV f + pderivV g := map_add _ f g
@[simp, grind =] theorem pderivVbar_add (f g : MixedPolynomial) :
    pderivVbar (f + g) = pderivVbar f + pderivVbar g := map_add _ f g
@[simp, grind =] theorem pderivU_sub (f g : MixedPolynomial) :
    pderivU (f - g) = pderivU f - pderivU g := map_sub _ f g
@[simp, grind =] theorem pderivUbar_sub (f g : MixedPolynomial) :
    pderivUbar (f - g) = pderivUbar f - pderivUbar g := map_sub _ f g
@[simp, grind =] theorem pderivV_sub (f g : MixedPolynomial) :
    pderivV (f - g) = pderivV f - pderivV g := map_sub _ f g
@[simp, grind =] theorem pderivVbar_sub (f g : MixedPolynomial) :
    pderivVbar (f - g) = pderivVbar f - pderivVbar g := map_sub _ f g
@[simp, grind =] theorem pderivU_neg (f : MixedPolynomial) : pderivU (-f) = -pderivU f :=
  map_neg _ f
@[simp, grind =] theorem pderivUbar_neg (f : MixedPolynomial) :
    pderivUbar (-f) = -pderivUbar f := map_neg _ f
@[simp, grind =] theorem pderivV_neg (f : MixedPolynomial) : pderivV (-f) = -pderivV f :=
  map_neg _ f
@[simp, grind =] theorem pderivVbar_neg (f : MixedPolynomial) :
    pderivVbar (-f) = -pderivVbar f := map_neg _ f
@[simp, grind =] theorem pderivU_mul (f g : MixedPolynomial) :
    pderivU (f * g) = pderivU f * g + f * pderivU g := MvPolynomial.pderiv_mul
@[simp, grind =] theorem pderivUbar_mul (f g : MixedPolynomial) :
    pderivUbar (f * g) = pderivUbar f * g + f * pderivUbar g := MvPolynomial.pderiv_mul
@[simp, grind =] theorem pderivV_mul (f g : MixedPolynomial) :
    pderivV (f * g) = pderivV f * g + f * pderivV g := MvPolynomial.pderiv_mul
@[simp, grind =] theorem pderivVbar_mul (f g : MixedPolynomial) :
    pderivVbar (f * g) = pderivVbar f * g + f * pderivVbar g := MvPolynomial.pderiv_mul

/-- Commutation of formal partial differentiation with `conjMixed` along `conjVar`. -/
theorem pderiv_conjMixed (i : Fin 4) (f : MixedPolynomial) :
    MvPolynomial.pderiv i (conjMixed f) = conjMixed (MvPolynomial.pderiv (conjVar i) f) := by
  induction f using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p j hp =>
    simp only [conjMixed_mul, conjMixed_X, MvPolynomial.pderiv_mul, hp, conjMixed_add]
    congr 2; fin_cases i <;> fin_cases j <;> simp

@[simp, grind =] theorem pderivU_conjMixed (f : MixedPolynomial) :
    pderivU (conjMixed f) = conjMixed (pderivUbar f) := pderiv_conjMixed 0 f
@[simp, grind =] theorem pderivUbar_conjMixed (f : MixedPolynomial) :
    pderivUbar (conjMixed f) = conjMixed (pderivU f) := pderiv_conjMixed 1 f
@[simp, grind =] theorem pderivV_conjMixed (f : MixedPolynomial) :
    pderivV (conjMixed f) = conjMixed (pderivVbar f) := pderiv_conjMixed 2 f
@[simp, grind =] theorem pderivVbar_conjMixed (f : MixedPolynomial) :
    pderivVbar (conjMixed f) = conjMixed (pderivV f) := pderiv_conjMixed 3 f

theorem conjMixed_pderivU (f : MixedPolynomial) :
    conjMixed (pderivU f) = pderivUbar (conjMixed f) := (pderivUbar_conjMixed f).symm
theorem conjMixed_pderivUbar (f : MixedPolynomial) :
    conjMixed (pderivUbar f) = pderivU (conjMixed f) := (pderivU_conjMixed f).symm
theorem conjMixed_pderivV (f : MixedPolynomial) :
    conjMixed (pderivV f) = pderivVbar (conjMixed f) := (pderivVbar_conjMixed f).symm
theorem conjMixed_pderivVbar (f : MixedPolynomial) :
    conjMixed (pderivVbar f) = pderivV (conjMixed f) := (pderivV_conjMixed f).symm

/-- Explicit continuous $\mathbb{R}$-linear operator giving the real Fréchet derivative of
`evalMixed f` at $z \in \mathbb{C}^2$. -/
noncomputable def evalMixedFDeriv (f : MixedPolynomial) (z : C2) : C2 →L[ℝ] ℂ :=
  let L0 : C2 →L[ℝ] ℂ :=
    (ContinuousLinearMap.mul ℝ ℂ (evalMixed (pderivU f) z)).comp (evalAssignCLM 0)
  let L1 : C2 →L[ℝ] ℂ :=
    (ContinuousLinearMap.mul ℝ ℂ (evalMixed (pderivUbar f) z)).comp (evalAssignCLM 1)
  let L2 : C2 →L[ℝ] ℂ :=
    (ContinuousLinearMap.mul ℝ ℂ (evalMixed (pderivV f) z)).comp (evalAssignCLM 2)
  let L3 : C2 →L[ℝ] ℂ :=
    (ContinuousLinearMap.mul ℝ ℂ (evalMixed (pderivVbar f) z)).comp (evalAssignCLM 3)
  (L0 + L1) + (L2 + L3)

@[simp, grind =] theorem evalMixedFDeriv_apply (f : MixedPolynomial) (z h : C2) :
    evalMixedFDeriv f z h =
      evalMixed (pderivU f) z * h 0 + evalMixed (pderivUbar f) z * conj (h 0) +
        evalMixed (pderivV f) z * h 1 + evalMixed (pderivVbar f) z * conj (h 1) := by
  simp only [evalMixedFDeriv, FunLike.coe_add, Pi.add_apply, ContinuousLinearMap.coe_comp,
    Function.comp_apply, ContinuousLinearMap.mul_apply', evalAssignCLM_apply, evalAssign_zero,
    evalAssign_one, evalAssign_two, evalAssign_three]
  ring

/-- Exact real Fréchet derivative of `evalMixed f` at any $z \in \mathbb{C}^2$ in terms of the
four formal Wirtinger partial derivatives. -/
theorem hasFDerivAt_evalMixed (f : MixedPolynomial) (z : C2) :
    HasFDerivAt (evalMixed f) (evalMixedFDeriv f z) z := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    have h0 : evalMixedFDeriv (MvPolynomial.C c) z = 0 := by ext h; simp
    have heq : evalMixed (MvPolynomial.C c) = fun _ : C2 ↦ c := funext (evalMixed_C c)
    rw [h0, heq]; exact hasFDerivAt_const (𝕜 := ℝ) c z
  | add p q hp hq =>
    have heq : evalMixed (p + q) = evalMixed p + evalMixed q := funext (evalMixed_add p q)
    rw [heq]; refine (hp.add hq).congr_fderiv ?_
    ext h
    simp only [add_apply, evalMixedFDeriv_apply, pderivU_add, pderivUbar_add, pderivV_add,
      pderivVbar_add, evalMixed_add]
    ring
  | mul_X p i hp =>
    have hi : HasFDerivAt (fun w : C2 ↦ evalAssign w i) (evalAssignCLM i) z := by
      have heq' : (fun w : C2 ↦ evalAssign w i) = evalAssignCLM i :=
        funext fun w ↦ (evalAssignCLM_apply i w).symm
      rw [heq']; exact (evalAssignCLM i).hasFDerivAt
    have heq : evalMixed (p * MvPolynomial.X i) = fun w : C2 ↦ evalMixed p w * evalAssign w i :=
      funext fun w ↦ by simp
    rw [heq]; refine (hp.mul hi).congr_fderiv ?_
    ext h; fin_cases i <;>
    · simp [add_apply, smul_apply, pderivU_def, pderivUbar_def, pderivV_def, pderivVbar_def]
      ring

/-- Real differentiability of `evalMixed f` on $\mathbb{C}^2$. -/
theorem differentiable_evalMixed (f : MixedPolynomial) : Differentiable ℝ (evalMixed f) :=
  fun z ↦ (hasFDerivAt_evalMixed f z).differentiableAt

/-- Explicit operator identity `fderiv ℝ (evalMixed f) z = evalMixedFDeriv f z`. -/
theorem fderiv_evalMixed (f : MixedPolynomial) (z : C2) :
    fderiv ℝ (evalMixed f) z = evalMixedFDeriv f z := (hasFDerivAt_evalMixed f z).fderiv

/-- Directional evaluation of the real Fréchet derivative of `evalMixed f` via the Wirtinger
expansion $df_z(h) = f_u(z) h_0 + f_{\bar{u}}(z) \overline{h_0} + f_v(z) h_1 +
f_{\bar{v}}(z) \overline{h_1}$. -/
@[simp, grind =] theorem fderiv_evalMixed_apply (f : MixedPolynomial) (z h : C2) :
    fderiv ℝ (evalMixed f) z h =
      evalMixed (pderivU f) z * h 0 + evalMixed (pderivUbar f) z * conj (h 0) +
        evalMixed (pderivV f) z * h 1 + evalMixed (pderivVbar f) z * conj (h 1) := by
  rw [fderiv_evalMixed, evalMixedFDeriv_apply]

/-! ### Singular set equations $s_{1,f}, s_{2,f}, s_{3,f}$ and Jacobian rank equivalence -/

/-- First singular-set mixed polynomial $s_{1,f} = f_u \overline{f_{\bar{v}}} -
\overline{f_{\bar{u}}} f_v$. -/
noncomputable def s1 (f : MixedPolynomial) : MixedPolynomial :=
  pderivU f * conjMixed (pderivVbar f) - conjMixed (pderivUbar f) * pderivV f

/-- Second singular-set mixed polynomial $s_{2,f} = |f_u|^2 - |f_{\bar{u}}|^2 =
f_u \overline{f_u} - f_{\bar{u}} \overline{f_{\bar{u}}}$. -/
noncomputable def s2 (f : MixedPolynomial) : MixedPolynomial :=
  pderivU f * conjMixed (pderivU f) - pderivUbar f * conjMixed (pderivUbar f)

/-- Third singular-set mixed polynomial $s_{3,f} = |f_v|^2 - |f_{\bar{v}}|^2 =
f_v \overline{f_v} - f_{\bar{v}} \overline{f_{\bar{v}}}$. -/
noncomputable def s3 (f : MixedPolynomial) : MixedPolynomial :=
  pderivV f * conjMixed (pderivV f) - pderivVbar f * conjMixed (pderivVbar f)

theorem s1_def (f : MixedPolynomial) :
    s1 f = pderivU f * conjMixed (pderivVbar f) - conjMixed (pderivUbar f) * pderivV f := by rfl
theorem s2_def (f : MixedPolynomial) :
    s2 f = pderivU f * conjMixed (pderivU f) - pderivUbar f * conjMixed (pderivUbar f) := by rfl
theorem s3_def (f : MixedPolynomial) :
    s3 f = pderivV f * conjMixed (pderivV f) - pderivVbar f * conjMixed (pderivVbar f) := by rfl

@[simp, grind =] theorem evalMixed_s1 (f : MixedPolynomial) (z : C2) :
    evalMixed (s1 f) z =
      evalMixed (pderivU f) z * conj (evalMixed (pderivVbar f) z) -
        conj (evalMixed (pderivUbar f) z) * evalMixed (pderivV f) z := by simp [s1_def]

@[simp, grind =] theorem evalMixed_s2 (f : MixedPolynomial) (z : C2) :
    evalMixed (s2 f) z =
      ((‖evalMixed (pderivU f) z‖ ^ 2 - ‖evalMixed (pderivUbar f) z‖ ^ 2 : ℝ) : ℂ) := by
  simp [s2_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

@[simp, grind =] theorem evalMixed_s3 (f : MixedPolynomial) (z : C2) :
    evalMixed (s3 f) z =
      ((‖evalMixed (pderivV f) z‖ ^ 2 - ‖evalMixed (pderivVbar f) z‖ ^ 2 : ℝ) : ℂ) := by
  simp [s3_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- The singular set $\Sigma_f = \{z \in \mathbb{C}^2 : s_{1,f}(z) = s_{2,f}(z) = s_{3,f}(z) = 0\}$
of a mixed polynomial $f$. -/
def singularSet (f : MixedPolynomial) : Set C2 :=
  {z | evalMixed (s1 f) z = 0 ∧ evalMixed (s2 f) z = 0 ∧ evalMixed (s3 f) z = 0}

theorem singularSet_def (f : MixedPolynomial) :
    singularSet f =
      {z | evalMixed (s1 f) z = 0 ∧ evalMixed (s2 f) z = 0 ∧ evalMixed (s3 f) z = 0} := by rfl

@[simp, grind =] theorem mem_singularSet_iff {f : MixedPolynomial} {z : C2} :
    z ∈ singularSet f ↔
      evalMixed (s1 f) z = 0 ∧ evalMixed (s2 f) z = 0 ∧ evalMixed (s3 f) z = 0 := by rfl

/-- Characterization of $z \in \Sigma_f$ directly in terms of $s_{1,f}(z) = 0$ and equality of
squared Wirtinger derivative norms. -/
theorem mem_singularSet_iff_norm_sq {f : MixedPolynomial} {z : C2} :
    z ∈ singularSet f ↔
      evalMixed (pderivU f) z * conj (evalMixed (pderivVbar f) z) -
          conj (evalMixed (pderivUbar f) z) * evalMixed (pderivV f) z = 0 ∧
        ‖evalMixed (pderivU f) z‖ ^ 2 = ‖evalMixed (pderivUbar f) z‖ ^ 2 ∧
        ‖evalMixed (pderivV f) z‖ ^ 2 = ‖evalMixed (pderivVbar f) z‖ ^ 2 := by
  rw [mem_singularSet_iff, evalMixed_s1, evalMixed_s2, evalMixed_s3]
  simp only [Complex.ofReal_eq_zero, sub_eq_zero]

/-- The singular set $\Sigma_f$ is closed in $\mathbb{C}^2$. -/
theorem isClosed_singularSet (f : MixedPolynomial) : IsClosed (singularSet f) := by
  have heq : singularSet f = zeroSet (s1 f) ∩ (zeroSet (s2 f) ∩ zeroSet (s3 f)) := by
    ext z; simp [singularSet_def, zeroSet_def]
  rw [heq]
  exact (isClosed_zeroSet _).inter ((isClosed_zeroSet _).inter (isClosed_zeroSet _))

/-- The singular set $\Sigma_f$ is semialgebraic in real coordinates. -/
theorem isSemialgebraic_singularSet (f : MixedPolynomial) :
    TauCeti.IsSemialgebraic (c2RealCoordEquiv '' singularSet f) := by
  have heq : c2RealCoordEquiv '' singularSet f =
      c2RealCoordEquiv '' zeroSet (s1 f) ∩
        (c2RealCoordEquiv '' zeroSet (s2 f) ∩ c2RealCoordEquiv '' zeroSet (s3 f)) := by
    ext a; simp only [Set.mem_image, mem_singularSet_iff]
    constructor
    · rintro ⟨z, ⟨h1, h2, h3⟩, rfl⟩
      exact ⟨⟨z, h1, rfl⟩, ⟨z, h2, rfl⟩, ⟨z, h3, rfl⟩⟩
    · rintro ⟨⟨z₁, h1, hz₁⟩, ⟨z₂, h2, hz₂⟩, ⟨z₃, h3, hz₃⟩⟩
      have h12 : z₂ = z₁ := c2RealCoordEquiv.injective (hz₂.trans hz₁.symm)
      have h13 : z₃ = z₁ := c2RealCoordEquiv.injective (hz₃.trans hz₁.symm)
      rw [h12] at h2; rw [h13] at h3
      exact ⟨z₁, ⟨h1, h2, h3⟩, hz₁⟩
  rw [heq]
  exact (isSemialgebraic_zeroSet _).inter
    ((isSemialgebraic_zeroSet _).inter (isSemialgebraic_zeroSet _))

/-- The open complex torus $(\mathbb{C}^*)^2$ is semialgebraic in real coordinates. -/
theorem isSemialgebraic_torusC2 : TauCeti.IsSemialgebraic (c2RealCoordEquiv '' torusC2) := by
  have heq : c2RealCoordEquiv '' torusC2 =
      (c2RealCoordEquiv '' zeroSet varU)ᶜ ∩ (c2RealCoordEquiv '' zeroSet varV)ᶜ := by
    ext a; constructor
    · rintro ⟨z, ⟨hu, hv⟩, rfl⟩
      exact ⟨fun ⟨w, hw, hwz⟩ ↦ hu (c2RealCoordEquiv.injective hwz ▸ by simpa using hw),
        fun ⟨w, hw, hwz⟩ ↦ hv (c2RealCoordEquiv.injective hwz ▸ by simpa using hw)⟩
    · rintro ⟨hu, hv⟩
      refine ⟨c2RealCoordEquiv.symm a, ⟨?_, ?_⟩, c2RealCoordEquiv.apply_symm_apply a⟩
      · intro h0
        exact hu ⟨c2RealCoordEquiv.symm a, by simpa using h0, c2RealCoordEquiv.apply_symm_apply a⟩
      · intro h1
        exact hv ⟨c2RealCoordEquiv.symm a, by simpa using h1, c2RealCoordEquiv.apply_symm_apply a⟩
  rw [heq]
  exact (TauCeti.isSemialgebraic_compl_iff.mpr (isSemialgebraic_zeroSet varU)).inter
    (TauCeti.isSemialgebraic_compl_iff.mpr (isSemialgebraic_zeroSet varV))

private theorem cramer_two_complex (v w y : ℂ) :
    ((w * conj y).im : ℝ) • v + ((conj v * y).im : ℝ) • w = ((conj v * w).im : ℝ) • y := by
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring

private theorem not_surjective_real_to_complex_iff (L : C2 →L[ℝ] ℂ) :
    ¬ Function.Surjective L ↔ ∃ α : ℂ, α ≠ 0 ∧ ∀ h : C2, (conj α * L h).re = 0 := by
  constructor
  · intro hns
    by_cases hzero : ∀ h : C2, L h = 0
    · exact ⟨1, one_ne_zero, fun h ↦ by simp [hzero h]⟩
    · push Not at hzero
      obtain ⟨h₁, hh₁⟩ := hzero
      have him : ∀ h₂ : C2, (conj (L h₁) * L h₂).im = 0 := by
        intro h₂; by_contra hΔ; apply hns; intro y
        set Δ := (conj (L h₁) * L h₂).im
        refine ⟨((L h₂ * conj y).im / Δ) • h₁ + ((conj (L h₁) * y).im / Δ) • h₂, ?_⟩
        rw [map_add, map_smul, map_smul, div_eq_inv_mul, div_eq_inv_mul, mul_smul, mul_smul,
          ← smul_add, cramer_two_complex (L h₁) (L h₂) y, smul_smul, inv_mul_cancel₀ hΔ, one_smul]
      refine ⟨Complex.I * L h₁, mul_ne_zero Complex.I_ne_zero hh₁, fun h ↦ ?_⟩
      have hre : (conj (Complex.I * L h₁) * L h).re = (conj (L h₁) * L h).im := by
        simp [Complex.mul_re, Complex.mul_im]; ring
      rw [hre, him h]
  · rintro ⟨α, hα, horth⟩ hsurj
    obtain ⟨h, hh⟩ := hsurj α
    have h0 := horth h
    rw [hh, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_zero] at h0
    exact hα h0

private theorem exists_nonzero_wirtinger_kernel_of_pair {a b : ℂ} (ha : a ≠ 0)
    (hab : a * conj a = b * conj b) :
    ∃ α : ℂ, α ≠ 0 ∧ α * conj a + conj α * b = 0 := by
  by_cases hba : b = conj a
  · exact ⟨Complex.I, Complex.I_ne_zero, by rw [hba]; simp⟩
  · refine ⟨a * (conj a - b), mul_ne_zero ha (sub_ne_zero.mpr (Ne.symm hba)), ?_⟩
    simp only [map_mul, map_sub, RingHomCompTriple.comp_apply, RingHom.id_apply]
    linear_combination conj a * hab

/-- Equivalence of the algebraic singular set $\Sigma_f = \{s_{1,f} = s_{2,f} = s_{3,f} = 0\}$ with
non-surjectivity of the real Fréchet derivative $Df_z : \mathbb{C}^2 \to_{\mathbb{R}} \mathbb{C}$
(i.e. real Jacobian rank strictly less than $2$). -/
theorem mem_singularSet_iff_not_surjective_fderiv {f : MixedPolynomial} {z : C2} :
    z ∈ singularSet f ↔ ¬ Function.Surjective (fderiv ℝ (evalMixed f) z) := by
  rw [mem_singularSet_iff_norm_sq, not_surjective_real_to_complex_iff]
  set a := evalMixed (pderivU f) z
  set b := evalMixed (pderivUbar f) z
  set c := evalMixed (pderivV f) z
  set d := evalMixed (pderivVbar f) z
  have hpart_re (α p q w : ℂ) :
      (conj α * (p * w + q * conj w)).re = ((conj α * p + α * conj q) * w).re := by
    have h1 : conj α * (p * w) = conj α * p * w := by ring
    have h2 : (conj α * (q * conj w)).re = (α * conj q * w).re := by
      rw [← Complex.conj_re (conj α * (q * conj w))]; simp [mul_assoc]
    rw [mul_add, Complex.add_re, h1, h2, ← Complex.add_re, ← add_mul]
  have horth_iff (α : ℂ) :
      (∀ h : C2, (conj α * fderiv ℝ (evalMixed f) z h).re = 0) ↔
        α * conj a + conj α * b = 0 ∧ α * conj c + conj α * d = 0 := by
    constructor
    · intro horth
      constructor
      · set w₁ := α * conj a + conj α * b
        have hw₁ := horth (mkC2 w₁ 0)
        simp only [fderiv_evalMixed_apply, mkC2_zero, mkC2_one, mul_zero, map_zero, add_zero]
          at hw₁
        have hconj : conj w₁ = conj α * a + α * conj b := by simp [w₁]
        rw [hpart_re, ← hconj, mul_comm, Complex.mul_conj, Complex.ofReal_re,
          Complex.normSq_eq_zero] at hw₁
        exact hw₁
      · set w₂ := α * conj c + conj α * d
        have hw₂ := horth (mkC2 0 w₂)
        simp only [fderiv_evalMixed_apply, mkC2_zero, mkC2_one, mul_zero, map_zero, zero_add]
          at hw₂
        have hconj : conj w₂ = conj α * c + α * conj d := by simp [w₂]
        rw [hpart_re, ← hconj, mul_comm, Complex.mul_conj, Complex.ofReal_re,
          Complex.normSq_eq_zero] at hw₂
        exact hw₂
    · rintro ⟨hab, hcd⟩ h
      rw [fderiv_evalMixed_apply]
      have hab' : conj α * a + α * conj b = 0 := by simpa using congrArg (starRingEnd ℂ) hab
      have hcd' : conj α * c + α * conj d = 0 := by simpa using congrArg (starRingEnd ℂ) hcd
      have hsplit : conj α * (a * h 0 + b * conj (h 0) + c * h 1 + d * conj (h 1)) =
          conj α * (a * h 0 + b * conj (h 0)) + conj α * (c * h 1 + d * conj (h 1)) := by ring
      rw [hsplit, Complex.add_re, hpart_re, hab', zero_mul, Complex.zero_re, hpart_re, hcd',
        zero_mul, Complex.zero_re, add_zero]
  simp_rw [horth_iff]
  constructor
  · rintro ⟨hs1, hs2, hs3⟩
    have hab : a * conj a = b * conj b := by
      simp [Complex.mul_conj, Complex.normSq_eq_norm_sq, hs2]
    have hcd : c * conj c = d * conj d := by
      simp [Complex.mul_conj, Complex.normSq_eq_norm_sq, hs3]
    by_cases ha : a = 0
    · have hb : b = 0 := by
        rw [ha, norm_zero, zero_pow two_ne_zero, eq_comm, sq_eq_zero_iff, norm_eq_zero] at hs2
        exact hs2
      by_cases hc : c = 0
      · have hd : d = 0 := by
          rw [hc, norm_zero, zero_pow two_ne_zero, eq_comm, sq_eq_zero_iff, norm_eq_zero] at hs3
          exact hs3
        exact ⟨1, one_ne_zero, by simp [ha, hb], by simp [hc, hd]⟩
      · obtain ⟨α, hα, hαcd⟩ := exists_nonzero_wirtinger_kernel_of_pair hc hcd
        exact ⟨α, hα, by simp [ha, hb], hαcd⟩
    · obtain ⟨α, hα, hαab⟩ := exists_nonzero_wirtinger_kernel_of_pair ha hab
      refine ⟨α, hα, hαab, ?_⟩
      have hb : b ≠ 0 := fun hb0 ↦ ha <| by
        rw [hb0, norm_zero, zero_pow two_ne_zero, sq_eq_zero_iff, norm_eq_zero] at hs2; exact hs2
      have hs1' : conj a * d - b * conj c = 0 := by simpa using congrArg (starRingEnd ℂ) hs1
      have hmul : b * (α * conj c + conj α * d) = 0 := by
        linear_combination d * hαab - α * hs1'
      exact (mul_eq_zero.mp hmul).resolve_left hb
  · rintro ⟨α, hα, hαab, hαcd⟩
    have hα_sq : ‖α‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hα)
    have hαab' : conj α * a + α * conj b = 0 := by simpa using congrArg (starRingEnd ℂ) hαab
    have hαcd' : conj α * c + α * conj d = 0 := by simpa using congrArg (starRingEnd ℂ) hαcd
    refine ⟨?_, ?_, ?_⟩
    · have hα_prod : α * conj α ≠ 0 := mul_ne_zero hα ((map_ne_zero (starRingEnd ℂ)).mpr hα)
      have hmul : (α * conj α) * (a * conj d - conj b * c) = 0 := by
        linear_combination (α * conj d) * hαab' - (α * conj b) * hαcd'
      exact (mul_eq_zero.mp hmul).resolve_left hα_prod
    · have hn := congrArg (fun w : ℂ ↦ ‖w‖ ^ 2) (eq_neg_of_add_eq_zero_left hαab)
      simp only [norm_mul, norm_neg, RCLike.norm_conj, mul_pow] at hn
      exact mul_left_cancel₀ hα_sq hn
    · have hn := congrArg (fun w : ℂ ↦ ‖w‖ ^ 2) (eq_neg_of_add_eq_zero_left hαcd)
      simp only [norm_mul, norm_neg, RCLike.norm_conj, mul_pow] at hn
      exact mul_left_cancel₀ hα_sq hn

/-! ### Semiholomorphicity and simplified singular-set characterizations -/

/-- Over $\mathbb{C}$, the formal partial derivative $\partial_i f$ vanishes if and only if $f$
does not depend on the variable $X_i$. -/
theorem pderiv_eq_zero_iff_notMem_vars (i : Fin 4) (f : MixedPolynomial) :
    MvPolynomial.pderiv i f = 0 ↔ i ∉ f.vars := by
  refine ⟨fun hp hi ↦ ?_, MvPolynomial.pderiv_eq_zero_of_notMem_vars⟩
  rw [MvPolynomial.mem_vars_iff_mem_support] at hi
  obtain ⟨d, hd_supp, hdi⟩ := hi
  rw [MvPolynomial.mem_support_iff] at hd_supp
  rw [Finsupp.mem_support_iff] at hdi
  set m := d - Finsupp.single i 1
  have hdm : d = m + Finsupp.single i 1 := (Finsupp.sub_add_single_one_cancel hdi).symm
  have hcoeff : (MvPolynomial.pderiv i f).coeff m = 0 := by simp [hp]
  rw [MvPolynomial.coeff_pderiv, ← hdm] at hcoeff
  have hm_ne : ((m i : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (m i)
  exact hd_supp ((mul_eq_zero.mp hcoeff).resolve_right hm_ne)

/-- A mixed polynomial $f$ is $x_i$-semiholomorphic (`i : Fin 4`) if it does not depend on the
conjugate variable $\overline{x_i}$ (`conjVar i`). -/
def IsVarSemiholomorphic (i : Fin 4) (f : MixedPolynomial) : Prop :=
  MvPolynomial.pderiv (conjVar i) f = 0

theorem isVarSemiholomorphic_def (i : Fin 4) (f : MixedPolynomial) :
    IsVarSemiholomorphic i f ↔ MvPolynomial.pderiv (conjVar i) f = 0 := by rfl

theorem isVarSemiholomorphic_iff_notMem_vars (i : Fin 4) (f : MixedPolynomial) :
    IsVarSemiholomorphic i f ↔ conjVar i ∉ f.vars :=
  (isVarSemiholomorphic_def i f).trans (pderiv_eq_zero_iff_notMem_vars (conjVar i) f)

/-- A mixed polynomial $f$ is $u$-semiholomorphic if $f_{\bar{u}} = 0$ (no dependence on
$\bar{u}$). -/
def IsUSemiholomorphic (f : MixedPolynomial) : Prop := pderivUbar f = 0

/-- Following the convention in mixed singularity theory, `IsSemiholomorphic` abbreviates
$u$-semiholomorphicity (`IsUSemiholomorphic`). -/
abbrev IsSemiholomorphic (f : MixedPolynomial) : Prop := IsUSemiholomorphic f

/-- A mixed polynomial $f$ is $\bar{u}$-semiholomorphic if $f_u = 0$ (no dependence on $u$). -/
def IsUbarSemiholomorphic (f : MixedPolynomial) : Prop := pderivU f = 0
/-- A mixed polynomial $f$ is $v$-semiholomorphic if $f_{\bar{v}} = 0$ (no dependence on
$\bar{v}$). -/
def IsVSemiholomorphic (f : MixedPolynomial) : Prop := pderivVbar f = 0
/-- A mixed polynomial $f$ is $\bar{v}$-semiholomorphic if $f_v = 0$ (no dependence on $v$). -/
def IsVbarSemiholomorphic (f : MixedPolynomial) : Prop := pderivV f = 0

theorem isUSemiholomorphic_def (f : MixedPolynomial) :
    IsUSemiholomorphic f ↔ pderivUbar f = 0 := by rfl
theorem isUbarSemiholomorphic_def (f : MixedPolynomial) :
    IsUbarSemiholomorphic f ↔ pderivU f = 0 := by rfl
theorem isVSemiholomorphic_def (f : MixedPolynomial) :
    IsVSemiholomorphic f ↔ pderivVbar f = 0 := by rfl
theorem isVbarSemiholomorphic_def (f : MixedPolynomial) :
    IsVbarSemiholomorphic f ↔ pderivV f = 0 := by rfl

@[simp, grind =] theorem isVarSemiholomorphic_zero (f : MixedPolynomial) :
    IsVarSemiholomorphic 0 f ↔ IsUSemiholomorphic f := by rfl
@[simp, grind =] theorem isVarSemiholomorphic_one (f : MixedPolynomial) :
    IsVarSemiholomorphic 1 f ↔ IsUbarSemiholomorphic f := by rfl
@[simp, grind =] theorem isVarSemiholomorphic_two (f : MixedPolynomial) :
    IsVarSemiholomorphic 2 f ↔ IsVSemiholomorphic f := by rfl
@[simp, grind =] theorem isVarSemiholomorphic_three (f : MixedPolynomial) :
    IsVarSemiholomorphic 3 f ↔ IsVbarSemiholomorphic f := by rfl

theorem isUSemiholomorphic_iff_notMem_vars (f : MixedPolynomial) :
    IsUSemiholomorphic f ↔ (1 : Fin 4) ∉ f.vars := by
  rw [isUSemiholomorphic_def, pderivUbar_def, pderiv_eq_zero_iff_notMem_vars]
theorem isUbarSemiholomorphic_iff_notMem_vars (f : MixedPolynomial) :
    IsUbarSemiholomorphic f ↔ (0 : Fin 4) ∉ f.vars := by
  rw [isUbarSemiholomorphic_def, pderivU_def, pderiv_eq_zero_iff_notMem_vars]
theorem isVSemiholomorphic_iff_notMem_vars (f : MixedPolynomial) :
    IsVSemiholomorphic f ↔ (3 : Fin 4) ∉ f.vars := by
  rw [isVSemiholomorphic_def, pderivVbar_def, pderiv_eq_zero_iff_notMem_vars]
theorem isVbarSemiholomorphic_iff_notMem_vars (f : MixedPolynomial) :
    IsVbarSemiholomorphic f ↔ (2 : Fin 4) ∉ f.vars := by
  rw [isVbarSemiholomorphic_def, pderivV_def, pderiv_eq_zero_iff_notMem_vars]

/-- Simplified singular-set equations for a $u$-semiholomorphic mixed polynomial:
$z \in \Sigma_f \iff f_u(z) = 0 \wedge s_{3,f}(z) = 0$. -/
theorem mem_singularSet_of_isUSemiholomorphic {f : MixedPolynomial} (hf : IsUSemiholomorphic f)
    (z : C2) :
    z ∈ singularSet f ↔ evalMixed (pderivU f) z = 0 ∧ evalMixed (s3 f) z = 0 := by
  have hubar : evalMixed (pderivUbar f) z = 0 := by rw [(isUSemiholomorphic_def f).mp hf]; simp
  rw [mem_singularSet_iff, evalMixed_s1, evalMixed_s2, hubar]
  simp only [map_zero, zero_mul, sub_zero, norm_zero, zero_pow two_ne_zero, Complex.ofReal_eq_zero,
    sq_eq_zero_iff, norm_eq_zero]
  exact ⟨fun ⟨_, hu, hs3⟩ ↦ ⟨hu, hs3⟩, fun ⟨hu, hs3⟩ ↦ ⟨by simp [hu], hu, hs3⟩⟩

/-- Simplified singular-set equations for a $\bar{u}$-semiholomorphic mixed polynomial:
$z \in \Sigma_f \iff f_{\bar{u}}(z) = 0 \wedge s_{3,f}(z) = 0$. -/
theorem mem_singularSet_of_isUbarSemiholomorphic {f : MixedPolynomial}
    (hf : IsUbarSemiholomorphic f) (z : C2) :
    z ∈ singularSet f ↔ evalMixed (pderivUbar f) z = 0 ∧ evalMixed (s3 f) z = 0 := by
  have hu : evalMixed (pderivU f) z = 0 := by rw [(isUbarSemiholomorphic_def f).mp hf]; simp
  rw [mem_singularSet_iff, evalMixed_s1, evalMixed_s2, hu]
  simp only [zero_mul, zero_sub, neg_eq_zero, norm_zero, zero_pow two_ne_zero,
    Complex.ofReal_eq_zero, sq_eq_zero_iff, norm_eq_zero]
  exact ⟨fun ⟨_, hubar, hs3⟩ ↦ ⟨hubar, hs3⟩, fun ⟨hubar, hs3⟩ ↦ ⟨by simp [hubar], hubar, hs3⟩⟩

/-- Simplified singular-set equations for a $v$-semiholomorphic mixed polynomial:
$z \in \Sigma_f \iff f_v(z) = 0 \wedge s_{2,f}(z) = 0$. -/
theorem mem_singularSet_of_isVSemiholomorphic {f : MixedPolynomial} (hf : IsVSemiholomorphic f)
    (z : C2) :
    z ∈ singularSet f ↔ evalMixed (pderivV f) z = 0 ∧ evalMixed (s2 f) z = 0 := by
  have hvbar : evalMixed (pderivVbar f) z = 0 := by rw [(isVSemiholomorphic_def f).mp hf]; simp
  rw [mem_singularSet_iff, evalMixed_s1, evalMixed_s3, hvbar]
  simp only [map_zero, mul_zero, zero_sub, neg_eq_zero, norm_zero, zero_pow two_ne_zero, sub_zero,
    Complex.ofReal_eq_zero, sq_eq_zero_iff, norm_eq_zero]
  exact ⟨fun ⟨_, hs2, hv⟩ ↦ ⟨hv, hs2⟩, fun ⟨hv, hs2⟩ ↦ ⟨by simp [hv], hs2, hv⟩⟩

/-- Simplified singular-set equations for a $\bar{v}$-semiholomorphic mixed polynomial:
$z \in \Sigma_f \iff f_{\bar{v}}(z) = 0 \wedge s_{2,f}(z) = 0$. -/
theorem mem_singularSet_of_isVbarSemiholomorphic {f : MixedPolynomial}
    (hf : IsVbarSemiholomorphic f) (z : C2) :
    z ∈ singularSet f ↔ evalMixed (pderivVbar f) z = 0 ∧ evalMixed (s2 f) z = 0 := by
  have hv : evalMixed (pderivV f) z = 0 := by rw [(isVbarSemiholomorphic_def f).mp hf]; simp
  rw [mem_singularSet_iff, evalMixed_s1, evalMixed_s3, hv]
  simp only [mul_zero, sub_zero, norm_zero, zero_pow two_ne_zero, zero_sub, neg_eq_zero,
    Complex.ofReal_eq_zero, sq_eq_zero_iff, norm_eq_zero]
  exact ⟨fun ⟨_, hs2, hvbar⟩ ↦ ⟨hvbar, hs2⟩, fun ⟨hvbar, hs2⟩ ↦ ⟨by simp [hvbar], hs2, hvbar⟩⟩

/-! ### Isolated and weakly isolated singularities and coordinate-axis restrictions -/

/-- Punctured-neighborhood isolatedness of $\Sigma_f$ at the origin: there exists a neighborhood
$U$ of $0 \in \mathbb{C}^2$ with $U \cap \Sigma_f \subseteq \{0\}$. -/
def IsPuncturedIsolatedSingularity (f : MixedPolynomial) : Prop :=
  ∃ U ∈ 𝓝 (0 : C2), U ∩ singularSet f ⊆ {0}

/-- The origin $0 \in \mathbb{C}^2$ is an isolated singularity of $f$: $0 \in \Sigma_f$ and there
exists a neighborhood $U$ of $0$ with $U \cap \Sigma_f = \{0\}$. -/
def HasIsolatedSingularity (f : MixedPolynomial) : Prop :=
  (0 : C2) ∈ singularSet f ∧ ∃ U ∈ 𝓝 (0 : C2), U ∩ singularSet f = {0}

/-- Punctured-neighborhood weak isolatedness at the origin: there exists a neighborhood $U$ of
$0 \in \mathbb{C}^2$ with $U \cap V_f \cap \Sigma_f \subseteq \{0\}$. -/
def IsPuncturedWeaklyIsolatedSingularity (f : MixedPolynomial) : Prop :=
  ∃ U ∈ 𝓝 (0 : C2), U ∩ zeroSet f ∩ singularSet f ⊆ {0}

/-- The origin $0 \in \mathbb{C}^2$ is a weakly isolated singularity of $f$: $0 \in \Sigma_f$ and
there exists a neighborhood $U$ of $0$ with $U \cap V_f \cap \Sigma_f = \{0\}$. -/
def HasWeaklyIsolatedSingularity (f : MixedPolynomial) : Prop :=
  (0 : C2) ∈ singularSet f ∧ ∃ U ∈ 𝓝 (0 : C2), U ∩ zeroSet f ∩ singularSet f = {0}

theorem isPuncturedIsolatedSingularity_def (f : MixedPolynomial) :
    IsPuncturedIsolatedSingularity f ↔ ∃ U ∈ 𝓝 (0 : C2), U ∩ singularSet f ⊆ {0} := by rfl
theorem hasIsolatedSingularity_def (f : MixedPolynomial) :
    HasIsolatedSingularity f ↔
      (0 : C2) ∈ singularSet f ∧ ∃ U ∈ 𝓝 (0 : C2), U ∩ singularSet f = {0} := by rfl
theorem isPuncturedWeaklyIsolatedSingularity_def (f : MixedPolynomial) :
    IsPuncturedWeaklyIsolatedSingularity f ↔
      ∃ U ∈ 𝓝 (0 : C2), U ∩ zeroSet f ∩ singularSet f ⊆ {0} := by rfl
theorem hasWeaklyIsolatedSingularity_def (f : MixedPolynomial) :
    HasWeaklyIsolatedSingularity f ↔
      (0 : C2) ∈ singularSet f ∧ ∃ U ∈ 𝓝 (0 : C2), U ∩ zeroSet f ∩ singularSet f = {0} := by rfl

/-- Punctured isolatedness implies punctured weak isolatedness. -/
theorem IsPuncturedIsolatedSingularity.isPuncturedWeaklyIsolatedSingularity
    {f : MixedPolynomial} (h : IsPuncturedIsolatedSingularity f) :
    IsPuncturedWeaklyIsolatedSingularity f := by
  obtain ⟨U, hU, hsub⟩ := (isPuncturedIsolatedSingularity_def f).mp h
  exact (isPuncturedWeaklyIsolatedSingularity_def f).mpr
    ⟨U, hU, fun z ⟨⟨hzU, _⟩, hzS⟩ ↦ hsub ⟨hzU, hzS⟩⟩

/-- Every isolated singularity is punctured-isolated. -/
theorem HasIsolatedSingularity.isPuncturedIsolatedSingularity
    {f : MixedPolynomial} (h : HasIsolatedSingularity f) :
    IsPuncturedIsolatedSingularity f := by
  obtain ⟨_, U, hU, heq⟩ := (hasIsolatedSingularity_def f).mp h
  exact (isPuncturedIsolatedSingularity_def f).mpr ⟨U, hU, heq.subset⟩

/-- Every weakly isolated singularity is punctured-weakly-isolated. -/
theorem HasWeaklyIsolatedSingularity.isPuncturedWeaklyIsolatedSingularity
    {f : MixedPolynomial} (h : HasWeaklyIsolatedSingularity f) :
    IsPuncturedWeaklyIsolatedSingularity f := by
  obtain ⟨_, U, hU, heq⟩ := (hasWeaklyIsolatedSingularity_def f).mp h
  exact (isPuncturedWeaklyIsolatedSingularity_def f).mpr ⟨U, hU, heq.subset⟩

/-- Every weakly isolated singularity at the origin satisfies $f(0) = 0$. -/
theorem HasWeaklyIsolatedSingularity.evalMixed_zero
    {f : MixedPolynomial} (h : HasWeaklyIsolatedSingularity f) :
    evalMixed f 0 = 0 := by
  obtain ⟨_, U, _, heq⟩ := (hasWeaklyIsolatedSingularity_def f).mp h
  have hmem : (0 : C2) ∈ U ∩ zeroSet f ∩ singularSet f := heq.symm ▸ Set.mem_singleton 0
  exact mem_zeroSet_iff.mp hmem.1.2

/-- When $0 \in \Sigma_f$, `HasIsolatedSingularity f` is equivalent to
`IsPuncturedIsolatedSingularity f`. -/
theorem hasIsolatedSingularity_iff_of_mem_singularSet
    {f : MixedPolynomial} (h0 : (0 : C2) ∈ singularSet f) :
    HasIsolatedSingularity f ↔ IsPuncturedIsolatedSingularity f := by
  refine ⟨HasIsolatedSingularity.isPuncturedIsolatedSingularity, fun h ↦ ?_⟩
  obtain ⟨U, hU, hsub⟩ := (isPuncturedIsolatedSingularity_def f).mp h
  exact (hasIsolatedSingularity_def f).mpr
    ⟨h0, U, hU, Set.Subset.antisymm hsub (Set.singleton_subset_iff.mpr ⟨mem_of_mem_nhds hU, h0⟩)⟩

/-- When $0 \in \Sigma_f$ and $f(0) = 0$, `HasWeaklyIsolatedSingularity f` is equivalent to
`IsPuncturedWeaklyIsolatedSingularity f`. -/
theorem hasWeaklyIsolatedSingularity_iff_of_mem_singularSet
    {f : MixedPolynomial} (hf0 : evalMixed f 0 = 0) (h0 : (0 : C2) ∈ singularSet f) :
    HasWeaklyIsolatedSingularity f ↔ IsPuncturedWeaklyIsolatedSingularity f := by
  refine ⟨HasWeaklyIsolatedSingularity.isPuncturedWeaklyIsolatedSingularity, fun h ↦ ?_⟩
  obtain ⟨U, hU, hsub⟩ := (isPuncturedWeaklyIsolatedSingularity_def f).mp h
  refine (hasWeaklyIsolatedSingularity_def f).mpr ⟨h0, U, hU, Set.Subset.antisymm hsub ?_⟩
  exact Set.singleton_subset_iff.mpr ⟨⟨mem_of_mem_nhds hU, mem_zeroSet_iff.mpr hf0⟩, h0⟩

/-- An isolated singularity at the origin with $f(0) = 0$ is also a weakly isolated singularity. -/
theorem HasIsolatedSingularity.hasWeaklyIsolatedSingularity
    {f : MixedPolynomial} (h : HasIsolatedSingularity f) (hf0 : evalMixed f 0 = 0) :
    HasWeaklyIsolatedSingularity f := by
  have h0 : (0 : C2) ∈ singularSet f := ((hasIsolatedSingularity_def f).mp h).1
  exact (hasWeaklyIsolatedSingularity_iff_of_mem_singularSet hf0 h0).mpr
    h.isPuncturedIsolatedSingularity.isPuncturedWeaklyIsolatedSingularity

/-- Metric-ball characterization of `IsPuncturedIsolatedSingularity`. -/
theorem isPuncturedIsolatedSingularity_iff_ball {f : MixedPolynomial} :
    IsPuncturedIsolatedSingularity f ↔
      ∃ ε > 0, ∀ z : C2, ‖z‖ < ε → z ≠ 0 → z ∉ singularSet f := by
  rw [isPuncturedIsolatedSingularity_def]
  simp_rw [Metric.mem_nhds_iff]
  constructor
  · rintro ⟨U, ⟨ε, hε, hball⟩, hsub⟩
    exact ⟨ε, hε, fun z hz hne hzS ↦
      hne (Set.mem_singleton_iff.mp (hsub ⟨hball (by simpa using hz), hzS⟩))⟩
  · rintro ⟨ε, hε, hdisj⟩
    refine ⟨Metric.ball 0 ε, ⟨ε, hε, subset_rfl⟩, fun z ⟨hzB, hzS⟩ ↦ ?_⟩
    rw [Set.mem_singleton_iff]; by_contra hne
    exact hdisj z (by simpa using hzB) hne hzS

/-- Metric-ball characterization of `IsPuncturedWeaklyIsolatedSingularity`. -/
theorem isPuncturedWeaklyIsolatedSingularity_iff_ball {f : MixedPolynomial} :
    IsPuncturedWeaklyIsolatedSingularity f ↔
      ∃ ε > 0, ∀ z : C2, ‖z‖ < ε → z ≠ 0 → evalMixed f z = 0 → z ∉ singularSet f := by
  rw [isPuncturedWeaklyIsolatedSingularity_def]
  simp_rw [Metric.mem_nhds_iff]
  constructor
  · rintro ⟨U, ⟨ε, hε, hball⟩, hsub⟩
    refine ⟨ε, hε, fun z hz hne hfz hzS ↦ hne ?_⟩
    exact Set.mem_singleton_iff.mp
      (hsub ⟨⟨hball (by simpa using hz), mem_zeroSet_iff.mpr hfz⟩, hzS⟩)
  · rintro ⟨ε, hε, hdisj⟩
    refine ⟨Metric.ball 0 ε, ⟨ε, hε, subset_rfl⟩, fun z ⟨⟨hzB, hfz⟩, hzS⟩ ↦ ?_⟩
    rw [Set.mem_singleton_iff]; by_contra hne
    exact hdisj z (by simpa using hzB) hne (mem_zeroSet_iff.mp hfz) hzS

/-- Restriction $f(0, v)$ of a mixed polynomial $f$ to the complex coordinate axis $\{u = 0\}$. -/
noncomputable def restrictUZero (f : MixedPolynomial) : MixedPolynomial :=
  MvPolynomial.eval₂Hom MvPolynomial.C ![0, 0, varV, varVbar] f

/-- Restriction $f(u, 0)$ of a mixed polynomial $f$ to the complex coordinate axis $\{v = 0\}$. -/
noncomputable def restrictVZero (f : MixedPolynomial) : MixedPolynomial :=
  MvPolynomial.eval₂Hom MvPolynomial.C ![varU, varUbar, 0, 0] f

theorem restrictUZero_def (f : MixedPolynomial) :
    restrictUZero f = MvPolynomial.eval₂Hom MvPolynomial.C ![0, 0, varV, varVbar] f := by rfl
theorem restrictVZero_def (f : MixedPolynomial) :
    restrictVZero f = MvPolynomial.eval₂Hom MvPolynomial.C ![varU, varUbar, 0, 0] f := by rfl

@[simp, grind =] theorem restrictUZero_zero : restrictUZero 0 = 0 := by simp [restrictUZero_def]
@[simp, grind =] theorem restrictUZero_one : restrictUZero 1 = 1 := by simp [restrictUZero_def]
@[simp, grind =] theorem restrictUZero_C (c : ℂ) :
    restrictUZero (MvPolynomial.C c) = MvPolynomial.C c := by simp [restrictUZero_def]
@[simp, grind =] theorem restrictUZero_varU : restrictUZero varU = 0 := by
  simp [restrictUZero_def, varU_def]
@[simp, grind =] theorem restrictUZero_varUbar : restrictUZero varUbar = 0 := by
  simp [restrictUZero_def, varUbar_def]
@[simp, grind =] theorem restrictUZero_varV : restrictUZero varV = varV := by
  simp [restrictUZero_def, varV_def]
@[simp, grind =] theorem restrictUZero_varVbar : restrictUZero varVbar = varVbar := by
  simp [restrictUZero_def, varVbar_def]
@[simp, grind =] theorem restrictUZero_add (f g : MixedPolynomial) :
    restrictUZero (f + g) = restrictUZero f + restrictUZero g := by simp [restrictUZero_def]
@[simp, grind =] theorem restrictUZero_neg (f : MixedPolynomial) :
    restrictUZero (-f) = -restrictUZero f := by rw [restrictUZero_def, map_neg, ← restrictUZero_def]
@[simp, grind =] theorem restrictUZero_sub (f g : MixedPolynomial) :
    restrictUZero (f - g) = restrictUZero f - restrictUZero g := by
  rw [sub_eq_add_neg, restrictUZero_add, restrictUZero_neg, ← sub_eq_add_neg]
@[simp, grind =] theorem restrictUZero_mul (f g : MixedPolynomial) :
    restrictUZero (f * g) = restrictUZero f * restrictUZero g := by simp [restrictUZero_def]

@[simp, grind =] theorem restrictVZero_zero : restrictVZero 0 = 0 := by simp [restrictVZero_def]
@[simp, grind =] theorem restrictVZero_one : restrictVZero 1 = 1 := by simp [restrictVZero_def]
@[simp, grind =] theorem restrictVZero_C (c : ℂ) :
    restrictVZero (MvPolynomial.C c) = MvPolynomial.C c := by simp [restrictVZero_def]
@[simp, grind =] theorem restrictVZero_varU : restrictVZero varU = varU := by
  simp [restrictVZero_def, varU_def]
@[simp, grind =] theorem restrictVZero_varUbar : restrictVZero varUbar = varUbar := by
  simp [restrictVZero_def, varUbar_def]
@[simp, grind =] theorem restrictVZero_varV : restrictVZero varV = 0 := by
  simp [restrictVZero_def, varV_def]
@[simp, grind =] theorem restrictVZero_varVbar : restrictVZero varVbar = 0 := by
  simp [restrictVZero_def, varVbar_def]
@[simp, grind =] theorem restrictVZero_add (f g : MixedPolynomial) :
    restrictVZero (f + g) = restrictVZero f + restrictVZero g := by simp [restrictVZero_def]
@[simp, grind =] theorem restrictVZero_neg (f : MixedPolynomial) :
    restrictVZero (-f) = -restrictVZero f := by rw [restrictVZero_def, map_neg, ← restrictVZero_def]
@[simp, grind =] theorem restrictVZero_sub (f g : MixedPolynomial) :
    restrictVZero (f - g) = restrictVZero f - restrictVZero g := by
  rw [sub_eq_add_neg, restrictVZero_add, restrictVZero_neg, ← sub_eq_add_neg]
@[simp, grind =] theorem restrictVZero_mul (f g : MixedPolynomial) :
    restrictVZero (f * g) = restrictVZero f * restrictVZero g := by simp [restrictVZero_def]

private theorem restrictUZero_X (i : Fin 4) :
    restrictUZero (MvPolynomial.X i) = ![0, 0, varV, varVbar] i := by
  fin_cases i <;> simp [restrictUZero_def]

private theorem restrictVZero_X (i : Fin 4) :
    restrictVZero (MvPolynomial.X i) = ![varU, varUbar, 0, 0] i := by
  fin_cases i <;> simp [restrictVZero_def]

/-- Evaluating `restrictUZero f` at $z = (u, v)$ computes $f(0, v)$. -/
@[simp, grind =] theorem evalMixed_restrictUZero (f : MixedPolynomial) (z : C2) :
    evalMixed (restrictUZero f) z = evalMixed f (mkC2 0 (z 1)) := by
  induction f using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => rw [restrictUZero_mul, restrictUZero_X]; fin_cases i <;> simp [hp]

/-- Evaluating `restrictVZero f` at $z = (u, v)$ computes $f(u, 0)$. -/
@[simp, grind =] theorem evalMixed_restrictVZero (f : MixedPolynomial) (z : C2) :
    evalMixed (restrictVZero f) z = evalMixed f (mkC2 (z 0) 0) := by
  induction f using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => rw [restrictVZero_mul, restrictVZero_X]; fin_cases i <;> simp [hp]

@[simp, grind =] theorem pderivU_restrictUZero (f : MixedPolynomial) :
    pderivU (restrictUZero f) = 0 := by
  induction f using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => rw [restrictUZero_mul, restrictUZero_X]; fin_cases i <;> simp [hp]

@[simp, grind =] theorem pderivUbar_restrictUZero (f : MixedPolynomial) :
    pderivUbar (restrictUZero f) = 0 := by
  induction f using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => rw [restrictUZero_mul, restrictUZero_X]; fin_cases i <;> simp [hp]

@[simp, grind =] theorem pderivV_restrictUZero (f : MixedPolynomial) :
    pderivV (restrictUZero f) = restrictUZero (pderivV f) := by
  induction f using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    rw [restrictUZero_mul, pderivV_mul, pderivV_mul, restrictUZero_add, restrictUZero_mul,
      restrictUZero_mul, hp, restrictUZero_X]
    fin_cases i
    · simp [← varU_def]
    · simp [← varUbar_def]
    · simp [← varV_def]
    · simp [← varVbar_def]

@[simp, grind =] theorem pderivVbar_restrictUZero (f : MixedPolynomial) :
    pderivVbar (restrictUZero f) = restrictUZero (pderivVbar f) := by
  induction f using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    rw [restrictUZero_mul, pderivVbar_mul, pderivVbar_mul, restrictUZero_add, restrictUZero_mul,
      restrictUZero_mul, hp, restrictUZero_X]
    fin_cases i
    · simp [← varU_def]
    · simp [← varUbar_def]
    · simp [← varV_def]
    · simp [← varVbar_def]

@[simp, grind =] theorem pderivV_restrictVZero (f : MixedPolynomial) :
    pderivV (restrictVZero f) = 0 := by
  induction f using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => rw [restrictVZero_mul, restrictVZero_X]; fin_cases i <;> simp [hp]

@[simp, grind =] theorem pderivVbar_restrictVZero (f : MixedPolynomial) :
    pderivVbar (restrictVZero f) = 0 := by
  induction f using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => rw [restrictVZero_mul, restrictVZero_X]; fin_cases i <;> simp [hp]

@[simp, grind =] theorem pderivU_restrictVZero (f : MixedPolynomial) :
    pderivU (restrictVZero f) = restrictVZero (pderivU f) := by
  induction f using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    rw [restrictVZero_mul, pderivU_mul, pderivU_mul, restrictVZero_add, restrictVZero_mul,
      restrictVZero_mul, hp, restrictVZero_X]
    fin_cases i
    · simp [← varU_def]
    · simp [← varUbar_def]
    · simp [← varV_def]
    · simp [← varVbar_def]

@[simp, grind =] theorem pderivUbar_restrictVZero (f : MixedPolynomial) :
    pderivUbar (restrictVZero f) = restrictVZero (pderivUbar f) := by
  induction f using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    rw [restrictVZero_mul, pderivUbar_mul, pderivUbar_mul, restrictVZero_add, restrictVZero_mul,
      restrictVZero_mul, hp, restrictVZero_X]
    fin_cases i
    · simp [← varU_def]
    · simp [← varUbar_def]
    · simp [← varV_def]
    · simp [← varVbar_def]

/-! ### Non-vacuity and benchmark examples -/

/-- The holomorphic Morse polynomial $f(u, v) = u^2 + v^2$ is $u$-semiholomorphic, vanishes at the
origin, and has an isolated singularity at $0 \in \mathbb{C}^2$. -/
theorem hasIsolatedSingularity_varU_sq_add_varV_sq :
    IsUSemiholomorphic (varU ^ 2 + varV ^ 2) ∧
      evalMixed (varU ^ 2 + varV ^ 2) 0 = 0 ∧
      HasIsolatedSingularity (varU ^ 2 + varV ^ 2) := by
  have hsemi : IsUSemiholomorphic (varU ^ 2 + varV ^ 2) := by
    rw [isUSemiholomorphic_def]; simp [sq]
  have hsing : singularSet (varU ^ 2 + varV ^ 2) = {0} := by
    ext z
    rw [mem_singularSet_of_isUSemiholomorphic hsemi]
    have hpU : pderivU (varU ^ 2 + varV ^ 2) = varU + varU := by simp [sq]
    have hpV : pderivV (varU ^ 2 + varV ^ 2) = varV + varV := by simp [sq]
    have hpVb : pderivVbar (varU ^ 2 + varV ^ 2) = 0 := by simp [sq]
    rw [hpU, evalMixed_s3, hpV, hpVb]
    simp only [evalMixed_add, evalMixed_varU, evalMixed_varV, evalMixed_zero, norm_zero,
      zero_pow two_ne_zero, sub_zero, Complex.ofReal_eq_zero, sq_eq_zero_iff, norm_eq_zero,
      add_self_eq_zero, Set.mem_singleton_iff]
    exact ⟨fun ⟨h0, h1⟩ ↦ ext_C2 h0 h1, fun hz ↦ by simp [hz]⟩
  refine ⟨hsemi, by simp, ?_⟩
  rw [hasIsolatedSingularity_def, hsing]
  exact ⟨Set.mem_singleton 0, Set.univ, Filter.univ_mem, Set.univ_inter {0}⟩

/-- The real-valued mixed polynomial $f(u, v) = u \bar{u}$ has singular set
$\Sigma_f = \mathbb{C}^2$ and therefore fails to have an isolated singularity at the origin, while
$g(u, v) = u$ has empty singular set (`IsPuncturedIsolatedSingularity` holds without
`HasIsolatedSingularity`). -/
theorem not_hasIsolatedSingularity_varU_mul_varUbar_and_varU :
    singularSet (varU * varUbar) = Set.univ ∧
      ¬ HasIsolatedSingularity (varU * varUbar) ∧
      IsPuncturedIsolatedSingularity varU ∧
      ¬ HasIsolatedSingularity varU := by
  have hsing_uu : singularSet (varU * varUbar) = Set.univ := by ext z; simp
  have hnot_uu : ¬ HasIsolatedSingularity (varU * varUbar) := by
    intro h
    obtain ⟨_, U, hU, heq⟩ := (hasIsolatedSingularity_def _).mp h
    rw [hsing_uu, Set.inter_univ] at heq
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
    have hw_mem : mkC2 ((ε / 2 : ℝ) : ℂ) 0 ∈ U := by
      apply hball
      rw [Metric.mem_ball, dist_zero_right, ← sq_lt_sq₀ (norm_nonneg _) hε.le, norm_mkC2_sq]
      simp only [Complex.norm_real, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ ε / 2),
        norm_zero, zero_pow two_ne_zero, add_zero]
      nlinarith
    have hw_zero : mkC2 ((ε / 2 : ℝ) : ℂ) 0 = 0 := Set.mem_singleton_iff.mp (heq ▸ hw_mem)
    have hcontra : ((ε / 2 : ℝ) : ℂ) = 0 := (mkC2_eq_zero_iff.mp hw_zero).1
    norm_cast at hcontra; linarith
  have hsing_u : singularSet varU = ∅ := by ext z; simp
  refine ⟨hsing_uu, hnot_uu, ?_, ?_⟩
  · rw [isPuncturedIsolatedSingularity_def, hsing_u]
    exact ⟨Set.univ, Filter.univ_mem, by simp⟩
  · intro h
    have h0 := ((hasIsolatedSingularity_def _).mp h).1
    rw [hsing_u] at h0; exact h0

end Papers.arxiv_2306_02905
