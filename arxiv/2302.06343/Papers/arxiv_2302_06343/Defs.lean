module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Jelbart, Christian Kuehn, "A Formal
   Geometric Blow-up Method for Pattern Forming Systems", arXiv:2302.06343 (v1),
   https://arxiv.org/abs/2302.06343. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Data.Finset.MultiIndex
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import TauCeti.Analysis.Calculus.CoordinateDeriv

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Pattern-Forming PDEs, Linearized Spectra, and Dynamic Bifurcation Classification

Formalization of Sections 2 and 3 (general framework) of Samuel Jelbart and Christian Kuehn,
*A Formal Geometric Blow-up Method for Pattern Forming Systems* (`arXiv:2302.06343v1`), under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2302_06343.multiIndexCoordList`, `multiIndexDeriv`, `planeWaveScalar`,
  `planeWave`: multi-index partial derivatives on `TauCeti.CoordinateSpace n` and plane waves.
- `Papers.arxiv_2302_06343.LinearDiffOp` (`apply`, `applyComplex`, `symbol`,
  `applyComplex_planeWave`): diagonal order-`m` linear differential operators and Fourier symbols.
- `Papers.arxiv_2302_06343.PatternPDE`, `staticSubsystem`, `IsStaticPDESolution`,
  `IsDynamicPDESolution`, `IsExtendedPDESolution`: fast-slow PDE systems and solution equivalences.
- `Papers.arxiv_2302_06343.unboundedProj`, `waveVector`, `isotropicWaveNumber`,
  `HasLinearizedEigenvalueProblem`, `IsIsotropicOrderedSpectrum`, `HasSpectralBifurcationAtZero`,
  `HasConservedSpectralBifurcationAtZero`, `BifurcationType`, `IsBifurcationKind`,
  `IsStaticBifurcationType`, `IsDynamicBifurcationType`,
  `eq_zero_of_isStaticBifurcationType_of_two_le`,
  `eq_zero_of_isDynamicBifurcationType_of_two_le`,
  `IsConservedStaticLongWaveBifurcation`: linearized spectra and Cross--Hohenberg classification
  (for `IsConservedDynamicLongWaveBifurcation`, see `Papers.arxiv_2302_06343.NavierStokes`).

## Source correspondence

- `\eqref{eq:general_pde}`--`\eqref{eq:N_cond}` (`arXiv_version.tex` L192--230):
  `LinearDiffOp`, `PatternPDE`, `IsStaticPDESolution`.
- `\label{ass:steady_state}`, `\eqref{eq:eigenvalue_problem}` (L237--263):
  `PatternPDE.eigenMatrix`, `HasLinearizedEigenvalueProblem`, `charpoly_isRoot_of_mulVec_eq_smul`.
- `\label{ass:symmetry}`, `\eqref{eq:xi}`, `\label{rem:symmetry}` (L270--285, L339--342):
  `isotropicWaveNumber`, `IsIsotropicOrderedSpectrum`, `isotropicWaveNumber_nonneg_of_ne_one`.
- `\label{ass:bifurcation}` (L296--305) and Assumption 3' (L878--885):
  `HasSpectralBifurcationAtZero`, `HasConservedSpectralBifurcationAtZero`.
- `\label{def:bifurcations_static}` (L322--331), `\label{def:static_subsystem}` (L408--416),
  `\label{def:bifurcations_dynamic}` (L420--423), `\eqref{eq:dynamic_general_extended}` (L954--959):
  `BifurcationType`, `IsBifurcationKind`, `staticSubsystem`, `IsStaticBifurcationType`,
  `IsDynamicBifurcationType`, `IsDynamicPDESolution`, `IsExtendedPDESolution`.

## Formalization Notes

- In `\label{ass:bifurcation}` item (ii) (`arXiv_version.tex` L302), the condition is printed as
  `Re λ₁(±ξ_c, 0) = 0` and `Re λ₁(ξ, 0) < 0` for all `ξ ≠ ξ_c`. Whenever `ξ_c ≠ 0` (Turing and
  Turing--Hopf bifurcations), taking `ξ = -ξ_c` contradicts `Re λ₁(-ξ_c, 0) = 0`
  (`not_literal_assumption3_ii_of_ne_zero`). Repaired in `HasSpectralBifurcationAtZero` (and
  `HasConservedSpectralBifurcationAtZero`) by requiring `|ξ| ≠ |ξ_c|`.
-/

@[expose] public section

namespace Papers.arxiv_2302_06343

open Filter Finset Metric Set Topology
open scoped ContDiff

/-! ### Multi-Index Partial Derivatives and Plane Waves -/

section MultiIndexDeriv

variable {n : ℕ} {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]

/-- Canonical coordinate word repeating each coordinate `i : Fin n` exactly `α i` times. -/
def multiIndexCoordList (α : MultiIndex n) : List (Fin n) :=
  (List.ofFn fun i : Fin n ↦ List.replicate (α i) i).flatten

@[simp, grind =] theorem length_multiIndexCoordList (α : MultiIndex n) :
    (multiIndexCoordList α).length = α.degree := by
  rw [multiIndexCoordList, List.length_flatten, List.map_ofFn, List.sum_ofFn, MultiIndex.degree_def]
  exact Finset.sum_congr rfl fun i _ ↦ by simp

@[simp, grind =] theorem count_multiIndexCoordList (α : MultiIndex n) (j : Fin n) :
    (multiIndexCoordList α).count j = α j := by
  rw [multiIndexCoordList, List.count_flatten, List.map_ofFn, List.sum_ofFn, Finset.sum_eq_single j]
  · simp
  · intro i _ hij; simp [List.count_replicate, hij]
  · intro hj; exact absurd (Finset.mem_univ j) hj

@[simp, grind =] theorem multiIndexCoordList_zero :
    multiIndexCoordList (0 : MultiIndex n) = [] := by
  rw [← List.length_eq_zero_iff, length_multiIndexCoordList, MultiIndex.degree_zero]

@[simp, grind =] theorem multiIndexCoordList_single_one (j : Fin n) :
    multiIndexCoordList (Pi.single j 1 : MultiIndex n) = [j] := by
  refine List.Perm.eq_singleton (List.perm_iff_count.mpr fun k ↦ ?_)
  rw [count_multiIndexCoordList, List.count_singleton]
  by_cases hkj : k = j <;> simp [hkj, Ne.symm]

/-- Adding multi-indices permutes the concatenation of their coordinate words. -/
theorem multiIndexCoordList_add_perm (α β : MultiIndex n) :
    (multiIndexCoordList (α + β)).Perm (multiIndexCoordList α ++ multiIndexCoordList β) :=
  List.perm_iff_count.mpr fun k ↦ by simp [count_multiIndexCoordList, List.count_append]

/-- Finite set of all multi-indices `α : MultiIndex n` with `α.degree ≤ m`. -/
def multiIndexDegreeLeFinset (n m : ℕ) : Finset (MultiIndex n) :=
  (MultiIndex.iicFinset fun _ : Fin n ↦ m).filter fun α ↦ α.degree ≤ m

@[simp, grind =] theorem mem_multiIndexDegreeLeFinset {m : ℕ} {α : MultiIndex n} :
    α ∈ multiIndexDegreeLeFinset n m ↔ α.degree ≤ m := by
  simp only [multiIndexDegreeLeFinset, Finset.mem_filter, MultiIndex.mem_iicFinset_iff,
    MultiIndex.le_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun i ↦ (MultiIndex.apply_le_degree α i).trans h, h⟩⟩

/-- Iterated partial derivative `D^α f` on `TauCeti.CoordinateSpace n`. -/
noncomputable def multiIndexDeriv (α : MultiIndex n) (f : TauCeti.CoordinateSpace n → A) :
    TauCeti.CoordinateSpace n → A :=
  TauCeti.coordinateDeriv (multiIndexCoordList α) f

theorem multiIndexDeriv_def (α : MultiIndex n) (f : TauCeti.CoordinateSpace n → A) :
    multiIndexDeriv α f = TauCeti.coordinateDeriv (multiIndexCoordList α) f := rfl

@[simp, grind =] theorem multiIndexDeriv_zero (f : TauCeti.CoordinateSpace n → A) :
    multiIndexDeriv (0 : MultiIndex n) f = f := by
  rw [multiIndexDeriv, multiIndexCoordList_zero, TauCeti.coordinateDeriv_nil]

/-- First-order multi-index derivative along `Pi.single j 1`. -/
theorem multiIndexDeriv_single (j : Fin n) (f : TauCeti.CoordinateSpace n → A) :
    multiIndexDeriv (Pi.single j 1) f = TauCeti.coordinateDeriv [j] f := by
  rw [multiIndexDeriv, multiIndexCoordList_single_one]

/-- First-order multi-index derivative as a Fréchet directional derivative. -/
theorem multiIndexDeriv_single_apply (j : Fin n) (f : TauCeti.CoordinateSpace n → A)
    (x : TauCeti.CoordinateSpace n) :
    multiIndexDeriv (Pi.single j 1) f x = fderiv ℝ f x (EuclideanSpace.single j 1) := by
  rw [multiIndexDeriv_single, TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil]

@[simp] theorem multiIndexDeriv_zero_fun (α : MultiIndex n) :
    multiIndexDeriv α (0 : TauCeti.CoordinateSpace n → A) = 0 := by
  rw [multiIndexDeriv, TauCeti.coordinateDeriv_zero]

@[simp] theorem multiIndexDeriv_neg_fun (α : MultiIndex n) (f : TauCeti.CoordinateSpace n → A) :
    multiIndexDeriv α (-f) = -multiIndexDeriv α f := by
  rw [multiIndexDeriv, TauCeti.coordinateDeriv_neg]; rfl

@[simp] theorem multiIndexDeriv_smul_fun {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 A]
    [SMulCommClass ℝ 𝕜 A] (α : MultiIndex n) (c : 𝕜) (f : TauCeti.CoordinateSpace n → A) :
    multiIndexDeriv α (c • f) = c • multiIndexDeriv α f := by
  rw [multiIndexDeriv, TauCeti.coordinateDeriv_const_smul]; rfl

/-- Multi-index derivatives are additive for `C^{|α|}` functions. -/
theorem multiIndexDeriv_add_fun (α : MultiIndex n) {f g : TauCeti.CoordinateSpace n → A}
    (hf : ContDiff ℝ α.degree f) (hg : ContDiff ℝ α.degree g) :
    multiIndexDeriv α (f + g) = multiIndexDeriv α f + multiIndexDeriv α g := by
  rw [multiIndexDeriv]
  exact TauCeti.coordinateDeriv_add _ (by simpa [length_multiIndexCoordList] using hf)
    (by simpa [length_multiIndexCoordList] using hg)

/-- Multi-index derivatives commute with subtraction for `C^{|α|}` functions. -/
theorem multiIndexDeriv_sub_fun (α : MultiIndex n) {f g : TauCeti.CoordinateSpace n → A}
    (hf : ContDiff ℝ α.degree f) (hg : ContDiff ℝ α.degree g) :
    multiIndexDeriv α (f - g) = multiIndexDeriv α f - multiIndexDeriv α g := by
  rw [sub_eq_add_neg, multiIndexDeriv_add_fun α hf (by simpa [Pi.neg_def] using hg.neg),
    multiIndexDeriv_neg_fun, ← sub_eq_add_neg]

/-- Multi-index derivatives commute with finite sums for `C^{|α|}` functions. -/
theorem multiIndexDeriv_sum_fun {ι : Type*} {s : Finset ι} (α : MultiIndex n)
    {f : ι → TauCeti.CoordinateSpace n → A} (hf : ∀ i ∈ s, ContDiff ℝ α.degree (f i)) :
    multiIndexDeriv α (∑ i ∈ s, f i) = ∑ i ∈ s, multiIndexDeriv α (f i) := by
  rw [multiIndexDeriv]
  exact TauCeti.coordinateDeriv_sum _ fun i hi ↦ by simpa [length_multiIndexCoordList] using hf i hi

/-- Multi-index derivatives depend only on the germ of the function. -/
theorem multiIndexDeriv_congr_of_eventuallyEq (α : MultiIndex n)
    {f g : TauCeti.CoordinateSpace n → A} {x : TauCeti.CoordinateSpace n} (h : f =ᶠ[𝓝 x] g) :
    multiIndexDeriv α f x = multiIndexDeriv α g x :=
  (h.coordinateDeriv (multiIndexCoordList α)).eq_of_nhds

/-- Differentiating a `C^N` map by `α` yields a `C^M` map when `M + |α| ≤ N`. -/
theorem contDiff_multiIndexDeriv {N M : WithTop ℕ∞} (α : MultiIndex n)
    {f : TauCeti.CoordinateSpace n → A} (hf : ContDiff ℝ N f)
    (hMN : M + (α.degree : WithTop ℕ∞) ≤ N) :
    ContDiff ℝ M (multiIndexDeriv α f) := by
  rw [multiIndexDeriv]
  exact hf.coordinateDeriv_of_le _ (by simpa [length_multiIndexCoordList] using hMN)

/-- Commutativity and composition of multi-index derivatives on `C^{|α + β|}` functions. -/
theorem multiIndexDeriv_add (α β : MultiIndex n) {f : TauCeti.CoordinateSpace n → A}
    (hf : ContDiff ℝ (α + β).degree f) :
    multiIndexDeriv (α + β) f = multiIndexDeriv α (multiIndexDeriv β f) := by
  rw [multiIndexDeriv, TauCeti.coordinateDeriv_eq_iteratedFDerivAlong]
  have hperm := (multiIndexCoordList_add_perm α β).map
    (fun j : Fin n ↦ (EuclideanSpace.single j 1 : TauCeti.CoordinateSpace n))
  rw [hperm.iteratedFDerivAlong_eq hf (by simp [length_multiIndexCoordList]),
    ← TauCeti.coordinateDeriv_eq_iteratedFDerivAlong, TauCeti.coordinateDeriv_append]
  rfl

/-- Incrementing `α` by `Pi.single j 1` applies `∂_{x_j}` to `multiIndexDeriv α f`. -/
theorem multiIndexDeriv_add_single (α : MultiIndex n) (j : Fin n)
    {f : TauCeti.CoordinateSpace n → A} (hf : ContDiff ℝ (α.degree + 1 : ℕ) f) :
    multiIndexDeriv (α + Pi.single j 1) f =
      multiIndexDeriv (Pi.single j 1) (multiIndexDeriv α f) := by
  have hdeg : (Pi.single j 1 + α : MultiIndex n).degree = α.degree + 1 := by
    rw [MultiIndex.degree_add, MultiIndex.degree_single, add_comm]
  rw [add_comm α (Pi.single j 1)]
  exact multiIndexDeriv_add (Pi.single j 1) α (hdeg ▸ hf)

/-- Multi-index derivatives commute with postcomposition by a continuous `ℝ`-linear map. -/
theorem multiIndexDeriv_comp_left {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    (T : A →L[ℝ] B) (α : MultiIndex n) {f : TauCeti.CoordinateSpace n → A}
    (hf : ContDiff ℝ α.degree f) (x : TauCeti.CoordinateSpace n) :
    multiIndexDeriv α (T ∘ f) x = T (multiIndexDeriv α f x) := by
  rw [multiIndexDeriv]
  exact T.coordinateDeriv_comp_left _ (by simpa [length_multiIndexCoordList] using hf) x

/-- Complex plane-wave exponential `x ↦ exp (i ∑ k, ξ_k x_k)`. -/
noncomputable def planeWaveScalar (ξ x : TauCeti.CoordinateSpace n) : ℂ :=
  Complex.exp (Complex.I * ∑ k : Fin n, (ξ k : ℂ) * (x k : ℂ))

theorem planeWaveScalar_def (ξ x : TauCeti.CoordinateSpace n) :
    planeWaveScalar ξ x = Complex.exp (Complex.I * ∑ k : Fin n, (ξ k : ℂ) * (x k : ℂ)) := rfl

/-- Plane-wave vector function `x ↦ exp (i ∑ k, ξ_k x_k) • v` for `v : Fin N → ℂ`. -/
noncomputable def planeWave {N : ℕ} (ξ : TauCeti.CoordinateSpace n) (v : Fin N → ℂ)
    (x : TauCeti.CoordinateSpace n) : Fin N → ℂ :=
  Complex.exp (Complex.I * ∑ k : Fin n, (ξ k : ℂ) * (x k : ℂ)) • v

theorem planeWave_eq_smul {N : ℕ} (ξ : TauCeti.CoordinateSpace n) (v : Fin N → ℂ)
    (x : TauCeti.CoordinateSpace n) :
    planeWave ξ v x = planeWaveScalar ξ x • v := rfl

@[simp, grind =] theorem planeWave_apply {N : ℕ} (ξ : TauCeti.CoordinateSpace n) (v : Fin N → ℂ)
    (x : TauCeti.CoordinateSpace n) (j : Fin N) :
    planeWave ξ v x j = Complex.exp (Complex.I * ∑ k : Fin n, (ξ k : ℂ) * (x k : ℂ)) * v j := rfl

private noncomputable def planeWavePhaseCLM (ξ : TauCeti.CoordinateSpace n) :
    TauCeti.CoordinateSpace n →L[ℝ] ℂ :=
  Complex.I • ((1 : ℂ →L[ℂ] ℂ).restrictScalars ℝ).comp
    (∑ k : Fin n, (ξ k : ℂ) • (Complex.ofRealCLM.comp (EuclideanSpace.proj k)))

private lemma planeWavePhaseCLM_apply (ξ x : TauCeti.CoordinateSpace n) :
    planeWavePhaseCLM ξ x = Complex.I * ∑ k : Fin n, (ξ k : ℂ) * (x k : ℂ) := by
  simp [planeWavePhaseCLM, smul_eq_mul]

private lemma planeWavePhaseCLM_single (ξ : TauCeti.CoordinateSpace n) (j : Fin n) :
    planeWavePhaseCLM ξ (EuclideanSpace.single j 1) = Complex.I * (ξ j : ℂ) := by
  rw [planeWavePhaseCLM_apply]; congr 1; rw [Finset.sum_eq_single j]
  · simp [EuclideanSpace.single]
  · intro k _ hkj; simp [EuclideanSpace.single, hkj]
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- Smoothness of `planeWaveScalar ξ` at all orders. -/
theorem contDiff_planeWaveScalar (ξ : TauCeti.CoordinateSpace n) (M : WithTop ℕ∞) :
    ContDiff ℝ M (planeWaveScalar ξ) := by
  rw [show planeWaveScalar ξ = Complex.exp ∘ planeWavePhaseCLM ξ from by
    funext x; simp [planeWaveScalar, planeWavePhaseCLM_apply]]
  exact ((Complex.contDiff_exp (𝕜 := ℂ) (n := M)).restrict_scalars ℝ).comp
    (planeWavePhaseCLM ξ).contDiff

private lemma coordinateDeriv_planeWaveScalar (ξ : TauCeti.CoordinateSpace n) :
    ∀ (l : List (Fin n)) (x : TauCeti.CoordinateSpace n),
      TauCeti.coordinateDeriv l (planeWaveScalar ξ) x =
        (l.map fun j ↦ Complex.I * (ξ j : ℂ)).prod * planeWaveScalar ξ x
  | [], x => by simp [TauCeti.coordinateDeriv_nil]
  | j :: js, x => by
    have ih : TauCeti.coordinateDeriv js (planeWaveScalar ξ) =
        (js.map fun k ↦ Complex.I * (ξ k : ℂ)).prod • planeWaveScalar ξ :=
      funext (coordinateDeriv_planeWaveScalar ξ js)
    have hd : HasFDerivAt (planeWaveScalar ξ) (((ContinuousLinearMap.toSpanSingleton ℂ
        (planeWaveScalar ξ x)).restrictScalars ℝ).comp (planeWavePhaseCLM ξ)) x := by
      rw [show planeWaveScalar ξ = Complex.exp ∘ planeWavePhaseCLM ξ from by
        funext y; simp [planeWaveScalar, planeWavePhaseCLM_apply]]
      simpa [planeWaveScalar, planeWavePhaseCLM_apply] using
        (((Complex.hasDerivAt_exp _).hasFDerivAt).restrictScalars ℝ).comp x
          (planeWavePhaseCLM ξ).hasFDerivAt
    rw [TauCeti.coordinateDeriv_cons, ih, fderiv_const_smul
      (((contDiff_planeWaveScalar ξ 1).differentiable one_ne_zero) x), smul_apply, smul_eq_mul,
      List.map_cons, List.prod_cons, hd.fderiv]
    simp [ContinuousLinearMap.coe_restrictScalars', planeWavePhaseCLM_single]
    ring

/-- Exact multi-index differentiation of a scalar plane wave `x ↦ exp (i ∑ k, ξ_k x_k)`. -/
theorem multiIndexDeriv_planeWaveScalar (α : MultiIndex n) (ξ x : TauCeti.CoordinateSpace n) :
    multiIndexDeriv α (fun y ↦ Complex.exp (Complex.I * ∑ k : Fin n, (ξ k : ℂ) * (y k : ℂ))) x =
      (∏ k : Fin n, (Complex.I * (ξ k : ℂ)) ^ α k) *
        Complex.exp (Complex.I * ∑ k : Fin n, (ξ k : ℂ) * (x k : ℂ)) := by
  change TauCeti.coordinateDeriv (multiIndexCoordList α) (planeWaveScalar ξ) x = _
  rw [coordinateDeriv_planeWaveScalar, multiIndexCoordList, List.map_flatten, List.prod_flatten,
    List.map_map, List.map_ofFn, List.prod_ofFn]
  congr 1
  exact Finset.prod_congr rfl fun k _ ↦ by simp [Function.comp_def, ← mul_pow]

/-- Exact multi-index differentiation of a vector-valued plane wave `planeWave ξ v`. -/
theorem multiIndexDeriv_planeWave {N : ℕ} (α : MultiIndex n) (ξ : TauCeti.CoordinateSpace n)
    (v : Fin N → ℂ) (x : TauCeti.CoordinateSpace n) :
    multiIndexDeriv α (planeWave ξ v) x =
      (∏ k : Fin n, (Complex.I * (ξ k : ℂ)) ^ α k) • planeWave ξ v x := by
  let T : ℂ →L[ℝ] (Fin N → ℂ) := (ContinuousLinearMap.id ℝ ℂ).smulRight v
  have hs : multiIndexDeriv α (planeWaveScalar ξ) x =
      (∏ k : Fin n, (Complex.I * (ξ k : ℂ)) ^ α k) * planeWaveScalar ξ x :=
    multiIndexDeriv_planeWaveScalar α ξ x
  rw [show planeWave ξ v = T ∘ planeWaveScalar ξ from rfl,
    multiIndexDeriv_comp_left T α (contDiff_planeWaveScalar ξ α.degree) x]
  change (multiIndexDeriv α (planeWaveScalar ξ) x) • v =
    (∏ k : Fin n, (Complex.I * (ξ k : ℂ)) ^ α k) • (planeWaveScalar ξ x • v)
  rw [hs, smul_smul]

end MultiIndexDeriv

/-! ### Diagonal Differential Operators, Fast-Slow Pattern PDEs, and Solutions -/

section DifferentialOperators

/-- Diagonal linear differential operator `L = diag(L₁, ..., L_N)` of order at most `m`. -/
@[ext] structure LinearDiffOp (n m N : ℕ) where
  /-- Coefficient functions `a_j^(α)(x)` indexed by component `j` and multi-index `α`. -/
  coeffs : Fin N → MultiIndex n → TauCeti.CoordinateSpace n → ℝ
  /-- Vanishing of coefficients for multi-indices of degree strictly exceeding `m`. -/
  order_le : ∀ j α, m < α.degree → coeffs j α = 0
  /-- Smoothness of every coefficient function. -/
  coeffs_smooth : ∀ j α, ContDiff ℝ ∞ (coeffs j α)

namespace LinearDiffOp

variable {n m N : ℕ}

private lemma contDiff_coord {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : TauCeti.CoordinateSpace n → Fin N → F} (hu : ContDiff ℝ m u)
    {α : MultiIndex n} (hα : α ∈ multiIndexDegreeLeFinset n m) (j : Fin N) :
    ContDiff ℝ α.degree (fun y ↦ u y j) :=
  (contDiff_pi.mp hu j).of_le (by exact_mod_cast mem_multiIndexDegreeLeFinset.mp hα)

/-- Real evaluation `(L u)(x)` of a diagonal differential operator `L`. -/
noncomputable def apply (L : LinearDiffOp n m N)
    (u : TauCeti.CoordinateSpace n → Fin N → ℝ) (x : TauCeti.CoordinateSpace n) : Fin N → ℝ :=
  fun j ↦ ∑ α ∈ multiIndexDegreeLeFinset n m,
    L.coeffs j α x * multiIndexDeriv α (fun y ↦ u y j) x

theorem apply_def (L : LinearDiffOp n m N) (u : TauCeti.CoordinateSpace n → Fin N → ℝ)
    (x : TauCeti.CoordinateSpace n) (j : Fin N) :
    L.apply u x j = ∑ α ∈ multiIndexDegreeLeFinset n m,
      L.coeffs j α x * multiIndexDeriv α (fun y ↦ u y j) x := rfl

@[simp] theorem apply_smul (L : LinearDiffOp n m N) (c : ℝ)
    (u : TauCeti.CoordinateSpace n → Fin N → ℝ) (x : TauCeti.CoordinateSpace n) :
    L.apply (c • u) x = c • L.apply u x := by
  ext j; simp only [apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [show (fun y ↦ c * u y j) = c • fun y ↦ u y j from rfl, multiIndexDeriv_smul_fun]
  simp [smul_eq_mul]; ring

@[simp] theorem apply_zero (L : LinearDiffOp n m N) (x : TauCeti.CoordinateSpace n) :
    L.apply 0 x = 0 := by
  simpa using L.apply_smul 0 0 x

/-- Additivity of `LinearDiffOp.apply` on `C^m` functions. -/
theorem apply_add (L : LinearDiffOp n m N) {u v : TauCeti.CoordinateSpace n → Fin N → ℝ}
    (hu : ContDiff ℝ m u) (hv : ContDiff ℝ m v) (x : TauCeti.CoordinateSpace n) :
    L.apply (u + v) x = L.apply u x + L.apply v x := by
  ext j; simp only [apply, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  rw [show (fun y ↦ u y j + v y j) = (fun y ↦ u y j) + fun y ↦ v y j from rfl,
    multiIndexDeriv_add_fun α (contDiff_coord hu hα j) (contDiff_coord hv hα j), Pi.add_apply,
    mul_add]

/-- Complex evaluation `(L u)(x)` of `L` on `ℂ^N`-valued maps. -/
noncomputable def applyComplex (L : LinearDiffOp n m N)
    (u : TauCeti.CoordinateSpace n → Fin N → ℂ) (x : TauCeti.CoordinateSpace n) : Fin N → ℂ :=
  fun j ↦ ∑ α ∈ multiIndexDegreeLeFinset n m, (L.coeffs j α x : ℂ) * multiIndexDeriv α (u · j) x

theorem applyComplex_def (L : LinearDiffOp n m N) (u : TauCeti.CoordinateSpace n → Fin N → ℂ)
    (x : TauCeti.CoordinateSpace n) (j : Fin N) :
    L.applyComplex u x j = ∑ α ∈ multiIndexDegreeLeFinset n m,
      (L.coeffs j α x : ℂ) * multiIndexDeriv α (u · j) x := rfl

@[simp] theorem applyComplex_smul (L : LinearDiffOp n m N) (c : ℂ)
    (u : TauCeti.CoordinateSpace n → Fin N → ℂ) (x : TauCeti.CoordinateSpace n) :
    L.applyComplex (c • u) x = c • L.applyComplex u x := by
  ext j; simp only [applyComplex, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [show (fun y ↦ c * u y j) = c • fun y ↦ u y j from rfl, multiIndexDeriv_smul_fun]
  simp [smul_eq_mul]; ring

/-- Additivity of `LinearDiffOp.applyComplex` on `C^m` functions. -/
theorem applyComplex_add (L : LinearDiffOp n m N) {u v : TauCeti.CoordinateSpace n → Fin N → ℂ}
    (hu : ContDiff ℝ m u) (hv : ContDiff ℝ m v) (x : TauCeti.CoordinateSpace n) :
    L.applyComplex (u + v) x = L.applyComplex u x + L.applyComplex v x := by
  ext j; simp only [applyComplex, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  rw [show (fun y ↦ u y j + v y j) = (fun y ↦ u y j) + fun y ↦ v y j from rfl,
    multiIndexDeriv_add_fun α (contDiff_coord hu hα j) (contDiff_coord hv hα j), Pi.add_apply,
    mul_add]

/-- Compatibility of `applyComplex` with real functions embedded into `ℂ^N`. -/
theorem applyComplex_ofReal (L : LinearDiffOp n m N) {u : TauCeti.CoordinateSpace n → Fin N → ℝ}
    (hu : ContDiff ℝ m u) (x : TauCeti.CoordinateSpace n) (j : Fin N) :
    L.applyComplex (fun y k ↦ (u y k : ℂ)) x j = (L.apply u x j : ℂ) := by
  simp only [applyComplex, apply, Complex.ofReal_sum, Complex.ofReal_mul]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  rw [show (fun y ↦ (u y j : ℂ)) = Complex.ofRealCLM ∘ fun y ↦ u y j from rfl,
    multiIndexDeriv_comp_left Complex.ofRealCLM α (contDiff_coord hu hα j) x]
  rfl

/-- Diagonal Fourier symbol matrix `L̂(x, ξ)` of `L` at position `x` and wave vector `ξ`. -/
noncomputable def symbol (L : LinearDiffOp n m N) (x ξ : TauCeti.CoordinateSpace n) :
    Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal fun j ↦ ∑ α ∈ multiIndexDegreeLeFinset n m,
    (L.coeffs j α x : ℂ) * ∏ k : Fin n, (Complex.I * (ξ k : ℂ)) ^ α k

theorem symbol_def (L : LinearDiffOp n m N) (x ξ : TauCeti.CoordinateSpace n) :
    L.symbol x ξ = Matrix.diagonal fun j ↦ ∑ α ∈ multiIndexDegreeLeFinset n m,
      (L.coeffs j α x : ℂ) * ∏ k : Fin n, (Complex.I * (ξ k : ℂ)) ^ α k := rfl

/-- Plane waves transform `L.applyComplex` into multiplication by `L.symbol x ξ`. -/
theorem applyComplex_planeWave (L : LinearDiffOp n m N) (x ξ : TauCeti.CoordinateSpace n)
    (v : Fin N → ℂ) :
    L.applyComplex (planeWave ξ v) x = (L.symbol x ξ).mulVec (planeWave ξ v x) := by
  ext j; rw [applyComplex, symbol, Matrix.mulVec_diagonal, Finset.sum_mul]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  have hs : multiIndexDeriv α (planeWaveScalar ξ) x =
      (∏ k : Fin n, (Complex.I * (ξ k : ℂ)) ^ α k) * planeWaveScalar ξ x :=
    multiIndexDeriv_planeWaveScalar α ξ x
  rw [show (fun y ↦ planeWave ξ v y j) = (v j) • planeWaveScalar ξ from by
    funext y; simp [planeWaveScalar_def, smul_eq_mul, mul_comm], multiIndexDeriv_smul_fun,
    Pi.smul_apply, smul_eq_mul]
  change (L.coeffs j α x : ℂ) * (v j * multiIndexDeriv α (planeWaveScalar ξ) x) = _
  rw [hs, planeWave_apply, ← planeWaveScalar_def]; ring

end LinearDiffOp

end DifferentialOperators

section PatternPDEs

/-- General pattern-forming fast-slow PDE `∂_t u = (M + L) u + N(u, μ, ε)` on `ℝ^n`. -/
structure PatternPDE (n m N : ℕ) where
  /-- Number `p` of unbounded spatial coordinates. -/
  unboundedDim : ℕ
  /-- At least one spatial direction is unbounded. -/
  unboundedDim_pos : 1 ≤ unboundedDim
  /-- The unbounded dimension does not exceed `n`. -/
  unboundedDim_le : unboundedDim ≤ n
  /-- Constant `N × N` real coefficient matrix `M`. -/
  constMat : Matrix (Fin N) (Fin N) ℝ
  /-- Order-`m` diagonal linear differential operator `L`. -/
  diffOp : LinearDiffOp n m N
  /-- Nonlinear operator `N(u, μ, ε)`. -/
  nonlin : (TauCeti.CoordinateSpace n → Fin N → ℝ) → ℝ → ℝ → TauCeti.CoordinateSpace n → Fin N → ℝ
  /-- Zero steady-state condition `N(0, μ, 0) = 0`. -/
  nonlin_zero : ∀ μ, nonlin 0 μ 0 = 0

/-- Right-hand side `(M + L) u + N(u, μ, ε)` evaluated at `x`. -/
noncomputable def PatternPDE.rhs {n m N : ℕ} (S : PatternPDE n m N)
    (u : TauCeti.CoordinateSpace n → Fin N → ℝ) (μ ε : ℝ) (x : TauCeti.CoordinateSpace n) :
    Fin N → ℝ :=
  S.constMat.mulVec (u x) + S.diffOp.apply u x + S.nonlin u μ ε x

theorem PatternPDE.rhs_def {n m N : ℕ} (S : PatternPDE n m N)
    (u : TauCeti.CoordinateSpace n → Fin N → ℝ) (μ ε : ℝ) (x : TauCeti.CoordinateSpace n) :
    S.rhs u μ ε x = S.constMat.mulVec (u x) + S.diffOp.apply u x + S.nonlin u μ ε x := rfl

@[simp] theorem PatternPDE.rhs_zero {n m N : ℕ} (S : PatternPDE n m N) (μ : ℝ)
    (x : TauCeti.CoordinateSpace n) :
    S.rhs 0 μ 0 x = 0 := by
  simp [PatternPDE.rhs, S.nonlin_zero μ]

/-- Static subsystem obtained by freezing `ε = 0` in `PatternPDE`. -/
def staticSubsystem {n m N : ℕ} (S : PatternPDE n m N) : PatternPDE n m N where
  unboundedDim := S.unboundedDim
  unboundedDim_pos := S.unboundedDim_pos
  unboundedDim_le := S.unboundedDim_le
  constMat := S.constMat
  diffOp := S.diffOp
  nonlin u μ _ := S.nonlin u μ 0
  nonlin_zero := S.nonlin_zero

@[simp] theorem staticSubsystem_unboundedDim {n m N : ℕ} (S : PatternPDE n m N) :
    (staticSubsystem S).unboundedDim = S.unboundedDim := rfl

@[simp] theorem staticSubsystem_constMat {n m N : ℕ} (S : PatternPDE n m N) :
    (staticSubsystem S).constMat = S.constMat := rfl

@[simp] theorem staticSubsystem_diffOp {n m N : ℕ} (S : PatternPDE n m N) :
    (staticSubsystem S).diffOp = S.diffOp := rfl

@[simp] theorem staticSubsystem_nonlin {n m N : ℕ} (S : PatternPDE n m N)
    (u : TauCeti.CoordinateSpace n → Fin N → ℝ) (μ ε : ℝ) :
    (staticSubsystem S).nonlin u μ ε = S.nonlin u μ 0 := rfl

/-- Classical solution predicate for the static PDE `∂_t u = (M + L) u + N(u, μ, 0)`. -/
def IsStaticPDESolution {n m N : ℕ} (S : PatternPDE n m N) (μ : ℝ) (J : Set ℝ)
    (Ω : Set (TauCeti.CoordinateSpace n)) (u : TauCeti.CoordinateSpace n → ℝ → Fin N → ℝ) : Prop :=
  (∀ t ∈ J, ContDiff ℝ m (fun y ↦ u y t)) ∧
    ∀ x ∈ Ω, ∀ t ∈ J, HasDerivAt (fun s ↦ u x s) (S.rhs (fun y ↦ u y t) μ 0 x) t

@[simp, grind =] theorem isStaticPDESolution_iff {n m N : ℕ} (S : PatternPDE n m N) (μ : ℝ)
    (J : Set ℝ) (Ω : Set (TauCeti.CoordinateSpace n))
    (u : TauCeti.CoordinateSpace n → ℝ → Fin N → ℝ) :
    IsStaticPDESolution S μ J Ω u ↔
      (∀ t ∈ J, ContDiff ℝ m (fun y ↦ u y t)) ∧
        ∀ x ∈ Ω, ∀ t ∈ J, HasDerivAt (fun s ↦ u x s) (S.rhs (fun y ↦ u y t) μ 0 x) t := Iff.rfl

/-- Classical solution predicate for `∂_t u = (M + L) u + N(u, μ, ε)` with parameter drift
`dμ/dt = ε`. -/
def IsDynamicPDESolution {n m N : ℕ} (S : PatternPDE n m N) (ε : ℝ) (J : Set ℝ)
    (Ω : Set (TauCeti.CoordinateSpace n)) (u : TauCeti.CoordinateSpace n → ℝ → Fin N → ℝ)
    (μ : ℝ → ℝ) : Prop :=
  (∀ t ∈ J, ContDiff ℝ m (fun y ↦ u y t)) ∧
    (∀ x ∈ Ω, ∀ t ∈ J, HasDerivAt (fun s ↦ u x s) (S.rhs (fun y ↦ u y t) (μ t) ε x) t) ∧
    ∀ t ∈ J, HasDerivAt μ ε t

@[simp, grind =] theorem isDynamicPDESolution_iff {n m N : ℕ} (S : PatternPDE n m N) (ε : ℝ)
    (J : Set ℝ) (Ω : Set (TauCeti.CoordinateSpace n))
    (u : TauCeti.CoordinateSpace n → ℝ → Fin N → ℝ) (μ : ℝ → ℝ) :
    IsDynamicPDESolution S ε J Ω u μ ↔
      (∀ t ∈ J, ContDiff ℝ m (fun y ↦ u y t)) ∧
        (∀ x ∈ Ω, ∀ t ∈ J, HasDerivAt (fun s ↦ u x s) (S.rhs (fun y ↦ u y t) (μ t) ε x) t) ∧
        ∀ t ∈ J, HasDerivAt μ ε t := Iff.rfl

/-- Classical solution predicate for the extended fast-slow PDE with `dμ/dt = ε` and `dε/dt = 0`. -/
def IsExtendedPDESolution {n m N : ℕ} (S : PatternPDE n m N) (J : Set ℝ)
    (Ω : Set (TauCeti.CoordinateSpace n)) (u : TauCeti.CoordinateSpace n → ℝ → Fin N → ℝ)
    (μ ε : ℝ → ℝ) : Prop :=
  (∀ t ∈ J, ContDiff ℝ m (fun y ↦ u y t)) ∧
    (∀ x ∈ Ω, ∀ t ∈ J, HasDerivAt (fun s ↦ u x s) (S.rhs (fun y ↦ u y t) (μ t) (ε t) x) t) ∧
    ∀ t ∈ J, HasDerivAt μ (ε t) t ∧ HasDerivAt ε 0 t

@[simp, grind =] theorem isExtendedPDESolution_iff {n m N : ℕ} (S : PatternPDE n m N) (J : Set ℝ)
    (Ω : Set (TauCeti.CoordinateSpace n)) (u : TauCeti.CoordinateSpace n → ℝ → Fin N → ℝ)
    (μ ε : ℝ → ℝ) :
    IsExtendedPDESolution S J Ω u μ ε ↔
      (∀ t ∈ J, ContDiff ℝ m (fun y ↦ u y t)) ∧
        (∀ x ∈ Ω, ∀ t ∈ J, HasDerivAt (fun s ↦ u x s) (S.rhs (fun y ↦ u y t) (μ t) (ε t) x) t) ∧
        ∀ t ∈ J, HasDerivAt μ (ε t) t ∧ HasDerivAt ε 0 t := Iff.rfl

/-- A differentiable real function with zero derivative on a convex set `J` is constant on `J`. -/
theorem eq_const_of_hasDerivAt_zero {f : ℝ → ℝ} {J : Set ℝ} (hJ : Convex ℝ J)
    (hf : ∀ t ∈ J, HasDerivAt f 0 t) {t₀ t : ℝ} (ht₀ : t₀ ∈ J) (ht : t ∈ J) : f t = f t₀ := by
  rcases eq_or_ne t t₀ with rfl | hne
  · rfl
  · wlog hlt : t₀ < t generalizing t₀ t
    · exact (this ht ht₀ hne.symm (lt_of_le_of_ne (le_of_not_gt hlt) hne)).symm
    have hsub : Icc t₀ t ⊆ J :=
      fun s hs ↦ hJ.segment_subset ht₀ ht ((segment_eq_Icc hlt.le).symm ▸ hs)
    exact (convex_Icc t₀ t).is_const_of_fderivWithin_eq_zero
      (fun s hs ↦ (hf s (hsub hs)).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ ((hf s (hsub hs)).hasFDerivAt.hasFDerivWithinAt.fderivWithin
        (uniqueDiffOn_Icc hlt s hs)).trans (by simp))
      (right_mem_Icc.mpr hlt.le) (left_mem_Icc.mpr hlt.le)

/-- The zero profile `u ≡ 0` is a static steady-state solution for every `μ`, `J`, and `Ω`. -/
theorem isStaticPDESolution_zero {n m N : ℕ} (S : PatternPDE n m N) (μ : ℝ) (J : Set ℝ)
    (Ω : Set (TauCeti.CoordinateSpace n)) :
    IsStaticPDESolution S μ J Ω 0 :=
  ⟨fun _ _ ↦ contDiff_const, fun _ _ t _ ↦ by
    simpa [show (fun _ : TauCeti.CoordinateSpace n ↦ (0 : Fin N → ℝ)) = 0 from rfl] using
      hasDerivAt_const t (0 : Fin N → ℝ)⟩

/-- Any dynamic solution with parameter `ε₀` yields an extended solution with constant `ε₀`. -/
theorem isExtendedPDESolution_of_isDynamicPDESolution {n m N : ℕ} (S : PatternPDE n m N) (ε₀ : ℝ)
    (J : Set ℝ) (Ω : Set (TauCeti.CoordinateSpace n))
    (u : TauCeti.CoordinateSpace n → ℝ → Fin N → ℝ) (μ : ℝ → ℝ)
    (h : IsDynamicPDESolution S ε₀ J Ω u μ) :
    IsExtendedPDESolution S J Ω u μ (fun _ ↦ ε₀) :=
  ⟨h.1, h.2.1, fun t ht ↦ ⟨h.2.2 t ht, hasDerivAt_const t ε₀⟩⟩

/-- On a convex time domain `J` containing `t₀`, an extended solution reduces to a dynamic one. -/
theorem isDynamicPDESolution_of_isExtendedPDESolution {n m N : ℕ} (S : PatternPDE n m N)
    {J : Set ℝ} (hJ : Convex ℝ J) {t₀ : ℝ} (ht₀ : t₀ ∈ J) {Ω : Set (TauCeti.CoordinateSpace n)}
    {u : TauCeti.CoordinateSpace n → ℝ → Fin N → ℝ} {μ ε : ℝ → ℝ}
    (h : IsExtendedPDESolution S J Ω u μ ε) :
    IsDynamicPDESolution S (ε t₀) J Ω u μ := by
  have hε : ∀ t ∈ J, ε t = ε t₀ :=
    fun t ht ↦ eq_const_of_hasDerivAt_zero hJ (fun s hs ↦ (h.2.2 s hs).2) ht₀ ht
  exact ⟨h.1, fun x hx t ht ↦ by simpa [hε t ht] using h.2.1 x hx t ht,
    fun t ht ↦ by simpa [hε t ht] using (h.2.2 t ht).1⟩

/-- On a convex time domain `J`, a dynamic solution at `ε = 0` yields a static solution. -/
theorem isStaticPDESolution_of_isDynamicPDESolution_zero {n m N : ℕ} (S : PatternPDE n m N)
    {J : Set ℝ} (hJ : Convex ℝ J) {t₀ : ℝ} (ht₀ : t₀ ∈ J) {Ω : Set (TauCeti.CoordinateSpace n)}
    {u : TauCeti.CoordinateSpace n → ℝ → Fin N → ℝ} {μ : ℝ → ℝ}
    (h : IsDynamicPDESolution S 0 J Ω u μ) :
    IsStaticPDESolution S (μ t₀) J Ω u := by
  have hμ : ∀ t ∈ J, μ t = μ t₀ := fun t ht ↦ eq_const_of_hasDerivAt_zero hJ h.2.2 ht₀ ht
  exact ⟨h.1, fun x hx t ht ↦ by simpa [hμ t ht] using h.2.1 x hx t ht⟩

end PatternPDEs

/-! ### Linearized Spectra and Cross--Hohenberg Bifurcation Classification -/

section SpectraAndBifurcation

/-- Projection onto the first `p` (unbounded) spatial coordinates. -/
noncomputable def unboundedProj {n : ℕ} (p : ℕ) (hp : p ≤ n) :
    TauCeti.CoordinateSpace n →L[ℝ] TauCeti.CoordinateSpace p :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin p ↦ ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i : Fin p ↦ EuclideanSpace.proj (Fin.castLE hp i))

@[simp, grind =] theorem unboundedProj_apply {n : ℕ} (p : ℕ) (hp : p ≤ n)
    (x : TauCeti.CoordinateSpace n) (i : Fin p) :
    unboundedProj p hp x i = x (Fin.castLE hp i) := rfl

/-- Assembles a full wave vector `(ξ_ub, ξ_b) ∈ ℝ^p × ℤ^{n-p}` inside `ℝ^n`. -/
noncomputable def waveVector {n : ℕ} (p : ℕ) (hp : p ≤ n) (ξ_ub : TauCeti.CoordinateSpace p)
    (ξ_b : Fin (n - p) → ℤ) : TauCeti.CoordinateSpace n :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).symm fun i : Fin n ↦
    if h : i.1 < p then ξ_ub ⟨i.1, h⟩ else (ξ_b ⟨i.1 - p, by omega⟩ : ℝ)

@[simp, grind =] theorem unboundedProj_waveVector {n : ℕ} (p : ℕ) (hp : p ≤ n)
    (ξ_ub : TauCeti.CoordinateSpace p) (ξ_b : Fin (n - p) → ℤ) :
    unboundedProj p hp (waveVector p hp ξ_ub ξ_b) = ξ_ub := by
  ext i; simp [waveVector, i.2]

theorem waveVector_apply {n : ℕ} (p : ℕ) (hp : p ≤ n) (ξ_ub : TauCeti.CoordinateSpace p)
    (ξ_b : Fin (n - p) → ℤ) (i : Fin n) :
    waveVector p hp ξ_ub ξ_b i =
      if h : i.1 < p then ξ_ub ⟨i.1, h⟩ else (ξ_b ⟨i.1 - p, by omega⟩ : ℝ) := rfl

/-- Scalar wave number `ξ` reduced from `ξ_ub ∈ ℝ^p`: signed coordinate if `p = 1`, Euclidean norm
if `p ≠ 1`. -/
noncomputable def isotropicWaveNumber (p : ℕ) (ξ_ub : TauCeti.CoordinateSpace p) : ℝ :=
  if h : p = 1 then ξ_ub ⟨0, by omega⟩ else ‖ξ_ub‖

theorem isotropicWaveNumber_def (p : ℕ) (ξ_ub : TauCeti.CoordinateSpace p) :
    isotropicWaveNumber p ξ_ub = if h : p = 1 then ξ_ub ⟨0, by omega⟩ else ‖ξ_ub‖ := rfl

@[simp] theorem isotropicWaveNumber_one (ξ_ub : TauCeti.CoordinateSpace 1) :
    isotropicWaveNumber 1 ξ_ub = ξ_ub 0 := rfl

theorem isotropicWaveNumber_of_ne_one {p : ℕ} (hp : p ≠ 1) (ξ_ub : TauCeti.CoordinateSpace p) :
    isotropicWaveNumber p ξ_ub = ‖ξ_ub‖ :=
  dite_eq_right_of_eq_false (eq_false hp)

/-- For `p ≠ 1`, the reduced isotropic wave number `‖ξ_ub‖` is always nonnegative, so strictly
negative critical modes `-|ξ_c| < 0` cannot occur as values of `isotropicWaveNumber p`. -/
theorem isotropicWaveNumber_nonneg_of_ne_one {p : ℕ} (hp : p ≠ 1)
    (ξ_ub : TauCeti.CoordinateSpace p) :
    0 ≤ isotropicWaveNumber p ξ_ub := by
  rw [isotropicWaveNumber_of_ne_one hp]
  exact norm_nonneg ξ_ub

/-- Linearized `N × N` matrix `M + L̂(x, ξ) + N'(0, μ)` obtained at wave vector `ξ`. -/
noncomputable def PatternPDE.eigenMatrix {n m N : ℕ} (S : PatternPDE n m N)
    (linNonlin : ℝ → TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace n →
      Matrix (Fin N) (Fin N) ℂ)
    (μ : ℝ) (x ξ : TauCeti.CoordinateSpace n) : Matrix (Fin N) (Fin N) ℂ :=
  S.constMat.map Complex.ofReal + S.diffOp.symbol x ξ + linNonlin μ x ξ

theorem PatternPDE.eigenMatrix_def {n m N : ℕ} (S : PatternPDE n m N)
    (linNonlin : ℝ → TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace n →
      Matrix (Fin N) (Fin N) ℂ)
    (μ : ℝ) (x ξ : TauCeti.CoordinateSpace n) :
    S.eigenMatrix linNonlin μ x ξ =
      S.constMat.map Complex.ofReal + S.diffOp.symbol x ξ + linNonlin μ x ξ := rfl

/-- Well-definedness and spectral completeness of the linearized plane-wave eigenvalue problem
around `u* ≡ 0` for `μ ∈ I` with `0 ∈ interior I`: every branch `lam j` has a nonzero eigenvector
and every characteristic root of `S.eigenMatrix` appears among the branches `lam j`. -/
def HasLinearizedEigenvalueProblem {n m N : ℕ} (S : PatternPDE n m N) (I : Set ℝ)
    (lam : ℕ → TauCeti.CoordinateSpace S.unboundedDim → (Fin (n - S.unboundedDim) → ℤ) → ℝ → ℂ) :
    Prop :=
  0 ∈ interior I ∧
    ∃ (dN : ℝ → (TauCeti.CoordinateSpace n → Fin N → ℝ) → TauCeti.CoordinateSpace n → Fin N → ℝ)
      (linNonlin : ℝ → TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace n →
        Matrix (Fin N) (Fin N) ℂ)
      (eigVec : ℕ → TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace S.unboundedDim →
        (Fin (n - S.unboundedDim) → ℤ) → ℝ → Fin N → ℂ),
      (∀ μ ∈ I, ∀ v x, HasDerivAt (fun s : ℝ ↦ S.nonlin (s • v) μ 0 x) (dN μ v x) 0) ∧
      (∀ μ ∈ I, ∀ x ξ v,
        (fun j ↦ (dN μ (fun y k ↦ (planeWave ξ v y k).re) x j : ℂ) +
          Complex.I * (dN μ (fun y k ↦ (planeWave ξ v y k).im) x j : ℂ)) =
            (linNonlin μ x ξ).mulVec (planeWave ξ v x)) ∧
      (∀ μ ∈ I, ∀ j x ξ_ub ξ_b,
        let ξ := waveVector S.unboundedDim S.unboundedDim_le ξ_ub ξ_b
        eigVec j x ξ_ub ξ_b μ ≠ 0 ∧
          (S.eigenMatrix linNonlin μ x ξ).mulVec (eigVec j x ξ_ub ξ_b μ) =
            lam j ξ_ub ξ_b μ • eigVec j x ξ_ub ξ_b μ) ∧
      ∀ μ ∈ I, ∀ x ξ_ub ξ_b z,
        let ξ := waveVector S.unboundedDim S.unboundedDim_le ξ_ub ξ_b
        (S.eigenMatrix linNonlin μ x ξ).charpoly.IsRoot z → ∃ j, z = lam j ξ_ub ξ_b μ

theorem hasLinearizedEigenvalueProblem_iff {n m N : ℕ} (S : PatternPDE n m N) (I : Set ℝ)
    (lam : ℕ → TauCeti.CoordinateSpace S.unboundedDim → (Fin (n - S.unboundedDim) → ℤ) → ℝ → ℂ) :
    HasLinearizedEigenvalueProblem S I lam ↔
      0 ∈ interior I ∧
        ∃ (dN : ℝ → (TauCeti.CoordinateSpace n → Fin N → ℝ) →
              TauCeti.CoordinateSpace n → Fin N → ℝ)
          (linNonlin : ℝ → TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace n →
            Matrix (Fin N) (Fin N) ℂ)
          (eigVec : ℕ → TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace S.unboundedDim →
            (Fin (n - S.unboundedDim) → ℤ) → ℝ → Fin N → ℂ),
          (∀ μ ∈ I, ∀ v x, HasDerivAt (fun s : ℝ ↦ S.nonlin (s • v) μ 0 x) (dN μ v x) 0) ∧
          (∀ μ ∈ I, ∀ x ξ v,
            (fun j ↦ (dN μ (fun y k ↦ (planeWave ξ v y k).re) x j : ℂ) +
              Complex.I * (dN μ (fun y k ↦ (planeWave ξ v y k).im) x j : ℂ)) =
                (linNonlin μ x ξ).mulVec (planeWave ξ v x)) ∧
          (∀ μ ∈ I, ∀ j x ξ_ub ξ_b,
            let ξ := waveVector S.unboundedDim S.unboundedDim_le ξ_ub ξ_b
            eigVec j x ξ_ub ξ_b μ ≠ 0 ∧
              (S.eigenMatrix linNonlin μ x ξ).mulVec (eigVec j x ξ_ub ξ_b μ) =
                lam j ξ_ub ξ_b μ • eigVec j x ξ_ub ξ_b μ) ∧
          ∀ μ ∈ I, ∀ x ξ_ub ξ_b z,
            let ξ := waveVector S.unboundedDim S.unboundedDim_le ξ_ub ξ_b
            (S.eigenMatrix linNonlin μ x ξ).charpoly.IsRoot z →
              ∃ j, z = lam j ξ_ub ξ_b μ := Iff.rfl

/-- Every eigenvalue solving `A v = μ v` with `v ≠ 0` is a root of `A.charpoly`. -/
theorem charpoly_isRoot_of_mulVec_eq_smul {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ)
    {v : Fin N → ℂ} {μ : ℂ} (hv : v ≠ 0) (hmul : A.mulVec v = μ • v) : A.charpoly.IsRoot μ := by
  rw [Polynomial.IsRoot, Matrix.eval_charpoly]
  by_contra hdet
  exact hv (Matrix.eq_zero_of_mulVec_eq_zero hdet (by
    ext i; simp [Matrix.sub_mulVec, Matrix.scalar_apply, hmul]))

/-- Isotropic ordered spectrum condition `Re λ_j(ξ, μ) ≥ Re λ_{j+1}(ξ, μ)` with even real part. -/
def IsIsotropicOrderedSpectrum {n m N : ℕ} (S : PatternPDE n m N) (I : Set ℝ)
    (lam : ℕ → TauCeti.CoordinateSpace S.unboundedDim → (Fin (n - S.unboundedDim) → ℤ) → ℝ → ℂ)
    (lamIso : ℕ → ℝ → ℝ → ℂ) : Prop :=
  (∀ μ ∈ I, ∀ j ξ_ub ξ_b,
    (lam j ξ_ub ξ_b μ).re = (lamIso j (isotropicWaveNumber S.unboundedDim ξ_ub) μ).re) ∧
  (∀ μ ∈ I, ∀ j ξ, (lamIso (j + 1) ξ μ).re ≤ (lamIso j ξ μ).re) ∧
  (∀ μ ∈ I, ∀ ξ, (lamIso 0 (-ξ) μ).re = (lamIso 0 ξ μ).re) ∧
  (∀ μ ∈ I, ∀ ξ_b, lam 0 0 ξ_b μ = lamIso 0 0 μ) ∧
  (S.unboundedDim = 1 → ∀ μ ∈ I, ∀ ξ_ub ξ_b,
    lam 0 ξ_ub ξ_b μ = lamIso 0 (isotropicWaveNumber S.unboundedDim ξ_ub) μ)

theorem isIsotropicOrderedSpectrum_iff {n m N : ℕ} (S : PatternPDE n m N) (I : Set ℝ)
    (lam : ℕ → TauCeti.CoordinateSpace S.unboundedDim → (Fin (n - S.unboundedDim) → ℤ) → ℝ → ℂ)
    (lamIso : ℕ → ℝ → ℝ → ℂ) :
    IsIsotropicOrderedSpectrum S I lam lamIso ↔
      (∀ μ ∈ I, ∀ j ξ_ub ξ_b,
        (lam j ξ_ub ξ_b μ).re = (lamIso j (isotropicWaveNumber S.unboundedDim ξ_ub) μ).re) ∧
      (∀ μ ∈ I, ∀ j ξ, (lamIso (j + 1) ξ μ).re ≤ (lamIso j ξ μ).re) ∧
      (∀ μ ∈ I, ∀ ξ, (lamIso 0 (-ξ) μ).re = (lamIso 0 ξ μ).re) ∧
      (∀ μ ∈ I, ∀ ξ_b, lam 0 0 ξ_b μ = lamIso 0 0 μ) ∧
      (S.unboundedDim = 1 → ∀ μ ∈ I, ∀ ξ_ub ξ_b,
        lam 0 ξ_ub ξ_b μ = lamIso 0 (isotropicWaveNumber S.unboundedDim ξ_ub) μ) := Iff.rfl

/-- Under `IsIsotropicOrderedSpectrum`, the leading branch `j = 0` dominates every spectral branch
`lam j` in real part. -/
theorem lam_re_le_lamIso_zero {n m N : ℕ} {S : PatternPDE n m N} {I : Set ℝ}
    {lam : ℕ → TauCeti.CoordinateSpace S.unboundedDim → (Fin (n - S.unboundedDim) → ℤ) → ℝ → ℂ}
    {lamIso : ℕ → ℝ → ℝ → ℂ} (hord : IsIsotropicOrderedSpectrum S I lam lamIso)
    {μ : ℝ} (hμ : μ ∈ I) (j : ℕ) (ξ_ub : TauCeti.CoordinateSpace S.unboundedDim)
    (ξ_b : Fin (n - S.unboundedDim) → ℤ) :
    (lam j ξ_ub ξ_b μ).re ≤ (lamIso 0 (isotropicWaveNumber S.unboundedDim ξ_ub) μ).re := by
  rw [hord.1 μ hμ j ξ_ub ξ_b]
  induction j with
  | zero => exact le_rfl
  | succ k ih => exact (hord.2.1 μ hμ k _).trans ih

/-- Every characteristic root `z` of `S.eigenMatrix` covered by spectral completeness has real part
bounded above by the leading isotropic branch `Re (lamIso 0)`. -/
theorem charpoly_isRoot_re_le_lamIso_zero {n m N : ℕ} {S : PatternPDE n m N} {I : Set ℝ}
    {linNonlin : ℝ → TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace n →
      Matrix (Fin N) (Fin N) ℂ}
    {lam : ℕ → TauCeti.CoordinateSpace S.unboundedDim → (Fin (n - S.unboundedDim) → ℤ) → ℝ → ℂ}
    {lamIso : ℕ → ℝ → ℝ → ℂ}
    (hcomplete : ∀ μ ∈ I, ∀ x ξ_ub ξ_b z,
      let ξ := waveVector S.unboundedDim S.unboundedDim_le ξ_ub ξ_b
      (S.eigenMatrix linNonlin μ x ξ).charpoly.IsRoot z → ∃ j, z = lam j ξ_ub ξ_b μ)
    (hord : IsIsotropicOrderedSpectrum S I lam lamIso) {μ : ℝ} (hμ : μ ∈ I)
    (x : TauCeti.CoordinateSpace n) (ξ_ub : TauCeti.CoordinateSpace S.unboundedDim)
    (ξ_b : Fin (n - S.unboundedDim) → ℤ) {z : ℂ}
    (hz : (S.eigenMatrix linNonlin μ x
      (waveVector S.unboundedDim S.unboundedDim_le ξ_ub ξ_b)).charpoly.IsRoot z) :
    z.re ≤ (lamIso 0 (isotropicWaveNumber S.unboundedDim ξ_ub) μ).re := by
  obtain ⟨j, rfl⟩ := hcomplete μ hμ x ξ_ub ξ_b z hz
  exact lam_re_le_lamIso_zero hord hμ j ξ_ub ξ_b

/-- Spectral instability crossing at `μ = 0` with critical wave numbers `±ξc` (`|ξ| ≠ |ξc|` at
criticality) and continuous unstable band `(ξ_-(√μ), ξ_+(√μ))` for `0 < μ < μ₀`. -/
def HasSpectralBifurcationAtZero (lam1 : ℝ → ℝ → ℂ) (ξc : ℝ) (I : Set ℝ) : Prop :=
  0 ∈ interior I ∧
    (∀ μ ∈ I, μ < 0 → ∀ ξ : ℝ, (lam1 ξ μ).re < 0) ∧
    ((lam1 ξc 0).re = 0 ∧ (lam1 (-ξc) 0).re = 0 ∧ ∀ ξ : ℝ, |ξ| ≠ |ξc| → (lam1 ξ 0).re < 0) ∧
    ∃ μ₀ > 0, Set.Ioo (-μ₀) μ₀ ⊆ I ∧
      ∃ ξMinus ξPlus : ℝ → ℝ, ContinuousOn ξMinus (Set.Ici 0) ∧
        ContinuousOn ξPlus (Set.Ici 0) ∧ ξMinus 0 = ξPlus 0 ∧
        ∀ μ, 0 < μ → μ < μ₀ →
          let δ := Real.sqrt μ
          ξMinus δ ≤ ξPlus δ ∧
            (∀ ξ : ℝ, ξMinus δ < |ξ| → |ξ| < ξPlus δ → 0 < (lam1 ξ μ).re) ∧
            (lam1 (ξMinus δ) μ).re = 0 ∧ (lam1 (ξPlus δ) μ).re = 0 ∧
            (∀ ξ : ℝ, ¬ (ξMinus δ ≤ |ξ| ∧ |ξ| ≤ ξPlus δ) → (lam1 ξ μ).re < 0)

theorem hasSpectralBifurcationAtZero_iff (lam1 : ℝ → ℝ → ℂ) (ξc : ℝ) (I : Set ℝ) :
    HasSpectralBifurcationAtZero lam1 ξc I ↔
      0 ∈ interior I ∧
        (∀ μ ∈ I, μ < 0 → ∀ ξ : ℝ, (lam1 ξ μ).re < 0) ∧
        ((lam1 ξc 0).re = 0 ∧ (lam1 (-ξc) 0).re = 0 ∧ ∀ ξ : ℝ, |ξ| ≠ |ξc| → (lam1 ξ 0).re < 0) ∧
        ∃ μ₀ > 0, Set.Ioo (-μ₀) μ₀ ⊆ I ∧
          ∃ ξMinus ξPlus : ℝ → ℝ, ContinuousOn ξMinus (Set.Ici 0) ∧
            ContinuousOn ξPlus (Set.Ici 0) ∧ ξMinus 0 = ξPlus 0 ∧
            ∀ μ, 0 < μ → μ < μ₀ →
              let δ := Real.sqrt μ
              ξMinus δ ≤ ξPlus δ ∧
                (∀ ξ : ℝ, ξMinus δ < |ξ| → |ξ| < ξPlus δ → 0 < (lam1 ξ μ).re) ∧
                (lam1 (ξMinus δ) μ).re = 0 ∧ (lam1 (ξPlus δ) μ).re = 0 ∧
                (∀ ξ : ℝ, ¬ (ξMinus δ ≤ |ξ| ∧ |ξ| ≤ ξPlus δ) → (lam1 ξ μ).re < 0) := Iff.rfl

/-- Discrepancy witness for the literal `ξ ≠ ξc` wording at `μ = 0`: whenever `ξc ≠ 0`, requiring
`Re λ₁(-ξc, 0) = 0` and `∀ ξ ≠ ξc, Re λ₁(ξ, 0) < 0` simultaneously is contradictory. -/
theorem not_literal_assumption3_ii_of_ne_zero (lam1 : ℝ → ℝ → ℂ) {ξc : ℝ} (hξ : ξc ≠ 0) :
    ¬ ((lam1 ξc 0).re = 0 ∧ (lam1 (-ξc) 0).re = 0 ∧ ∀ ξ : ℝ, ξ ≠ ξc → (lam1 ξ 0).re < 0) := by
  rintro ⟨_, hneg, hall⟩
  have hne : -ξc ≠ ξc := fun h ↦ hξ (by linarith)
  linarith [hall (-ξc) hne]

/-- Conserved spectral bifurcation crossing at `μ = 0` where `(lam1 0 μ).re = 0` for all `μ ∈ I`
due to a conservation law. -/
def HasConservedSpectralBifurcationAtZero (lam1 : ℝ → ℝ → ℂ) (ξc : ℝ) (I : Set ℝ) : Prop :=
  0 ∈ interior I ∧
    (∀ μ ∈ I, (lam1 0 μ).re = 0) ∧
    (∀ μ ∈ I, μ < 0 → ∀ ξ : ℝ, ξ ≠ 0 → (lam1 ξ μ).re < 0) ∧
    ((lam1 ξc 0).re = 0 ∧ (lam1 (-ξc) 0).re = 0 ∧ ∀ ξ : ℝ, |ξ| ≠ |ξc| → (lam1 ξ 0).re < 0) ∧
    ∃ μ₀ > 0, Set.Ioo (-μ₀) μ₀ ⊆ I ∧
      ∃ ξMinus ξPlus : ℝ → ℝ, ContinuousOn ξMinus (Set.Ici 0) ∧
        ContinuousOn ξPlus (Set.Ici 0) ∧ ξMinus 0 = ξPlus 0 ∧
        ∀ μ, 0 < μ → μ < μ₀ →
          let δ := Real.sqrt μ
          ξMinus δ ≤ ξPlus δ ∧
            (∀ ξ : ℝ, (ξMinus δ < |ξ| ∧ |ξ| < 0) ∨ (0 < |ξ| ∧ |ξ| < ξPlus δ) →
              0 < (lam1 ξ μ).re) ∧
            (lam1 (ξMinus δ) μ).re = 0 ∧ (lam1 (ξPlus δ) μ).re = 0 ∧
            (∀ ξ : ℝ, ¬ (ξMinus δ ≤ |ξ| ∧ |ξ| ≤ ξPlus δ) → (lam1 ξ μ).re < 0)

theorem hasConservedSpectralBifurcationAtZero_iff (lam1 : ℝ → ℝ → ℂ) (ξc : ℝ) (I : Set ℝ) :
    HasConservedSpectralBifurcationAtZero lam1 ξc I ↔
      0 ∈ interior I ∧
        (∀ μ ∈ I, (lam1 0 μ).re = 0) ∧
        (∀ μ ∈ I, μ < 0 → ∀ ξ : ℝ, ξ ≠ 0 → (lam1 ξ μ).re < 0) ∧
        ((lam1 ξc 0).re = 0 ∧ (lam1 (-ξc) 0).re = 0 ∧ ∀ ξ : ℝ, |ξ| ≠ |ξc| → (lam1 ξ 0).re < 0) ∧
        ∃ μ₀ > 0, Set.Ioo (-μ₀) μ₀ ⊆ I ∧
          ∃ ξMinus ξPlus : ℝ → ℝ, ContinuousOn ξMinus (Set.Ici 0) ∧
            ContinuousOn ξPlus (Set.Ici 0) ∧ ξMinus 0 = ξPlus 0 ∧
            ∀ μ, 0 < μ → μ < μ₀ →
              let δ := Real.sqrt μ
              ξMinus δ ≤ ξPlus δ ∧
                (∀ ξ : ℝ, (ξMinus δ < |ξ| ∧ |ξ| < 0) ∨ (0 < |ξ| ∧ |ξ| < ξPlus δ) →
                  0 < (lam1 ξ μ).re) ∧
                (lam1 (ξMinus δ) μ).re = 0 ∧ (lam1 (ξPlus δ) μ).re = 0 ∧
                (∀ ξ : ℝ, ¬ (ξMinus δ ≤ |ξ| ∧ |ξ| ≤ ξPlus δ) → (lam1 ξ μ).re < 0) := Iff.rfl

/-- A conserved spectral crossing `(lam1 0 μ).re = 0` is incompatible with the non-conserved
strict decay condition `(lam1 0 μ).re < 0` for `μ < 0`. -/
theorem not_hasSpectralBifurcationAtZero_of_conserved {lam1 : ℝ → ℝ → ℂ} {ξc : ℝ} {I : Set ℝ}
    (hc : HasConservedSpectralBifurcationAtZero lam1 ξc I) :
    ¬ HasSpectralBifurcationAtZero lam1 ξc I := by
  intro hb
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hc.1)
  have hmem : -(r / 2) ∈ I := hsub (by simp [Real.ball_eq_Ioo]; constructor <;> linarith)
  linarith [hb.2.1 _ hmem (by linarith) 0, hc.2.1 _ hmem]

/-- Cross--Hohenberg linear classification of pattern-forming bifurcations. -/
inductive BifurcationType : Type
  /-- Turing bifurcation (`ξc ≠ 0` and `ωc = 0`). -/
  | turing
  /-- Hopf bifurcation (`ξc = 0` and `ωc ≠ 0`). -/
  | hopf
  /-- Turing--Hopf bifurcation (`ξc ≠ 0` and `ωc ≠ 0`). -/
  | turingHopf
  /-- Stationary long-wave bifurcation (`ξc = 0` and `ωc = 0`). -/
  | longWave
  deriving DecidableEq, Repr

/-- Linear classification condition in terms of critical wave number `ξc` and frequency `ωc`. -/
def IsBifurcationKind (kind : BifurcationType) (ξc ωc : ℝ) : Prop :=
  match kind with
  | .turing => ξc ≠ 0 ∧ ωc = 0
  | .hopf => ξc = 0 ∧ ωc ≠ 0
  | .turingHopf => ξc ≠ 0 ∧ ωc ≠ 0
  | .longWave => ξc = 0 ∧ ωc = 0

@[simp] theorem isBifurcationKind_turing (ξc ωc : ℝ) :
    IsBifurcationKind .turing ξc ωc ↔ ξc ≠ 0 ∧ ωc = 0 := Iff.rfl

@[simp] theorem isBifurcationKind_hopf (ξc ωc : ℝ) :
    IsBifurcationKind .hopf ξc ωc ↔ ξc = 0 ∧ ωc ≠ 0 := Iff.rfl

@[simp] theorem isBifurcationKind_turingHopf (ξc ωc : ℝ) :
    IsBifurcationKind .turingHopf ξc ωc ↔ ξc ≠ 0 ∧ ωc ≠ 0 := Iff.rfl

@[simp] theorem isBifurcationKind_longWave (ξc ωc : ℝ) :
    IsBifurcationKind .longWave ξc ωc ↔ ξc = 0 ∧ ωc = 0 := Iff.rfl

/-- Every pair `(ξc, ωc)` belongs to a unique `BifurcationType`. -/
theorem existsUnique_isBifurcationKind (ξc ωc : ℝ) :
    ∃! kind : BifurcationType, IsBifurcationKind kind ξc ωc := by
  by_cases hξ : ξc = 0 <;> by_cases hω : ωc = 0 <;> first
    | exact ⟨.longWave, ⟨hξ, hω⟩, fun k _ ↦ by cases k <;> simp_all [IsBifurcationKind]⟩
    | exact ⟨.hopf, ⟨hξ, hω⟩, fun k _ ↦ by cases k <;> simp_all [IsBifurcationKind]⟩
    | exact ⟨.turing, ⟨hξ, hω⟩, fun k _ ↦ by cases k <;> simp_all [IsBifurcationKind]⟩
    | exact ⟨.turingHopf, ⟨hξ, hω⟩, fun k _ ↦ by cases k <;> simp_all [IsBifurcationKind]⟩

/-- Static bifurcation of type `kind` with critical wave numbers `±ξc` in the range of
`isotropicWaveNumber S.unboundedDim` at `μ = 0`. -/
def IsStaticBifurcationType {n m N : ℕ} (S : PatternPDE n m N) (kind : BifurcationType)
    (ξc : ℝ) (I : Set ℝ) : Prop :=
  ξc ∈ Set.range (isotropicWaveNumber S.unboundedDim) ∧
    -ξc ∈ Set.range (isotropicWaveNumber S.unboundedDim) ∧
    ∃ (lam : ℕ → TauCeti.CoordinateSpace S.unboundedDim → (Fin (n - S.unboundedDim) → ℤ) → ℝ → ℂ)
        (lamIso : ℕ → ℝ → ℝ → ℂ),
      HasLinearizedEigenvalueProblem S I lam ∧
        IsIsotropicOrderedSpectrum S I lam lamIso ∧
        HasSpectralBifurcationAtZero (lamIso 0) ξc I ∧
        IsBifurcationKind kind ξc (lamIso 0 ξc 0).im

theorem isStaticBifurcationType_iff {n m N : ℕ} (S : PatternPDE n m N) (kind : BifurcationType)
    (ξc : ℝ) (I : Set ℝ) :
    IsStaticBifurcationType S kind ξc I ↔
      ξc ∈ Set.range (isotropicWaveNumber S.unboundedDim) ∧
        -ξc ∈ Set.range (isotropicWaveNumber S.unboundedDim) ∧
        ∃ (lam : ℕ → TauCeti.CoordinateSpace S.unboundedDim → (Fin (n - S.unboundedDim) → ℤ) →
            ℝ → ℂ) (lamIso : ℕ → ℝ → ℝ → ℂ),
          HasLinearizedEigenvalueProblem S I lam ∧
            IsIsotropicOrderedSpectrum S I lam lamIso ∧
            HasSpectralBifurcationAtZero (lamIso 0) ξc I ∧
            IsBifurcationKind kind ξc (lamIso 0 ξc 0).im := Iff.rfl

/-- Dynamic bifurcation of type `kind` with critical wave numbers `±ξc` at `μ = 0`, defined via the
associated `ε = 0` static subsystem. -/
def IsDynamicBifurcationType {n m N : ℕ} (S : PatternPDE n m N) (kind : BifurcationType)
    (ξc : ℝ) (I : Set ℝ) : Prop :=
  IsStaticBifurcationType (staticSubsystem S) kind ξc I

@[simp, grind =] theorem isDynamicBifurcationType_iff {n m N : ℕ} (S : PatternPDE n m N)
    (kind : BifurcationType) (ξc : ℝ) (I : Set ℝ) :
    IsDynamicBifurcationType S kind ξc I ↔
      IsStaticBifurcationType (staticSubsystem S) kind ξc I := Iff.rfl

/-- Isotropic wave-number symmetry restricts spatial domains with `2 ≤ S.unboundedDim` to `ξc = 0`,
ruling out static Turing and Turing--Hopf bifurcations. -/
theorem eq_zero_of_isStaticBifurcationType_of_two_le {n m N : ℕ} {S : PatternPDE n m N}
    {kind : BifurcationType} {ξc : ℝ} {I : Set ℝ} (hp : 2 ≤ S.unboundedDim)
    (hbif : IsStaticBifurcationType S kind ξc I) :
    ξc = 0 ∧ kind ≠ .turing ∧ kind ≠ .turingHopf := by
  have hp1 : S.unboundedDim ≠ 1 := by omega
  rcases hbif with ⟨⟨v₁, hv₁⟩, ⟨v₂, hv₂⟩, _, _, _, _, _, hkind⟩
  have h1 : 0 ≤ ξc := hv₁ ▸ isotropicWaveNumber_nonneg_of_ne_one hp1 v₁
  have h2 : 0 ≤ -ξc := hv₂ ▸ isotropicWaveNumber_nonneg_of_ne_one hp1 v₂
  have hξ0 : ξc = 0 := by linarith
  exact ⟨hξ0, fun hk ↦ (hk ▸ hkind).1 hξ0, fun hk ↦ (hk ▸ hkind).1 hξ0⟩

/-- Isotropic wave-number symmetry restricts spatial domains with `2 ≤ S.unboundedDim` to `ξc = 0`,
ruling out dynamic Turing and Turing--Hopf bifurcations. -/
theorem eq_zero_of_isDynamicBifurcationType_of_two_le {n m N : ℕ} {S : PatternPDE n m N}
    {kind : BifurcationType} {ξc : ℝ} {I : Set ℝ} (hp : 2 ≤ S.unboundedDim)
    (hbif : IsDynamicBifurcationType S kind ξc I) :
    ξc = 0 ∧ kind ≠ .turing ∧ kind ≠ .turingHopf :=
  eq_zero_of_isStaticBifurcationType_of_two_le hp hbif

/-- Conserved static long-wave bifurcation at `μ = 0`, `ξc = 0`, `ωc = 0` for leading eigenvalue
curve `lam1`. -/
def IsConservedStaticLongWaveBifurcation (lam1 : ℝ → ℝ → ℂ) (I : Set ℝ) : Prop :=
  HasConservedSpectralBifurcationAtZero lam1 0 I ∧ IsBifurcationKind .longWave 0 (lam1 0 0).im

@[simp, grind =] theorem isConservedStaticLongWaveBifurcation_iff (lam1 : ℝ → ℝ → ℂ) (I : Set ℝ) :
    IsConservedStaticLongWaveBifurcation lam1 I ↔
      HasConservedSpectralBifurcationAtZero lam1 0 I ∧
        IsBifurcationKind .longWave 0 (lam1 0 0).im := Iff.rfl

end SpectraAndBifurcation

end Papers.arxiv_2302_06343
