module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anar Assanova, Carsten Trunk, Roza
   Uteshova, "On the solvability of boundary value problems for linear differential-algebraic
   equations with constant coefficients", arXiv:2307.03092, https://arxiv.org/abs/2307.03092.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.RingTheory.Nilpotent.Defs

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Linear Constant-Coefficient Differential-Algebraic BVPs: Setup and Parameterization

Foundational definitions, parameterization equivalence, block matrix coordinates, and
Weierstrass canonical form existence for two-point boundary value problems of linear
differential-algebraic equations with constant coefficients:
$$E \dot{x}(t) = A x(t) + f(t), \quad t \in (0, T), \qquad B x(0) + C x(T) = d.$$

## Main declarations

* `Papers.arxiv_2307_03092.IsRegularPencil`: regularity of a real matrix pencil `(E, A)`
  (`det (λ E - A) ≠ 0` for some `λ ∈ ℂ`), with real invertibility equivalence
  `Papers.arxiv_2307_03092.isRegularPencil_iff_exists_isUnit_real`.
* `Papers.arxiv_2307_03092.IsDAEBVPSol`: `C^1([0, T], ℝ^n)` solutions of the constant-coefficient
  linear differential-algebraic boundary value problem.
* `Papers.arxiv_2307_03092.IsParamDAEBVPSol`: solutions `(μ, u)` of the parameterized
  initial-boundary value problem (`E u'(t) = A (u(t) + μ) + f(t)`, `E u(0) = 0`,
  `B (μ + u(0)) + C (μ + u(T)) = d`).
* `Papers.arxiv_2307_03092.isParamDAEBVPSol_of_isDAEBVPSol`,
  `Papers.arxiv_2307_03092.isDAEBVPSol_of_isParamDAEBVPSol`,
  `Papers.arxiv_2307_03092.isDAEBVPSol_iff_exists_isParamDAEBVPSol`: equivalence between the
  original DAE boundary value problem and the parameterized problem.
* `Papers.arxiv_2307_03092.blockEquiv`, `Papers.arxiv_2307_03092.blockMatrix`,
  `Papers.arxiv_2307_03092.splitVec`, `Papers.arxiv_2307_03092.joinVec`: continuous linear
  block-coordinate decompositions for `Fin n₁ ⊕ Fin n₂ ≃ Fin n`.
* `Papers.arxiv_2307_03092.nilpotencyIndex`,
  `Papers.arxiv_2307_03092.isRegularPencil_of_weierstrass`,
  `Papers.arxiv_2307_03092.exists_weierstrass_of_isRegularPencil`: nilpotency index and existence
  of Weierstrass canonical form transformations for every regular matrix pair `(E, A)`.

## Source correspondence

* Section 1 & Section 2 (equations (1.1), (1.2), (2.1)–(2.3), Lemma 2.1 on parameterization
  equivalence, and Weierstrass canonical form (2.4)) of Anar Assanova, Carsten Trunk, and Roza
  Uteshova, *On the solvability of boundary value problems for linear differential-algebraic
  equations with constant coefficients* (`arXiv:2307.03092`).
-/

public section

namespace Papers.arxiv_2307_03092

open Filter Matrix Set Topology

/-! ### Regular Matrix Pencils -/

section Pencil

variable {n : ℕ}

/-- A real square matrix pair `(E, A)` is **regular** if there exists `λ ∈ ℂ` such that
`det (λ E - A) ≠ 0`. -/
@[expose]
def IsRegularPencil (E A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ lam : ℂ, (lam • E.map Complex.ofReal - A.map Complex.ofReal).det ≠ 0

/-- Definitional unfolding of `IsRegularPencil`. -/
theorem isRegularPencil_def (E A : Matrix (Fin n) (Fin n) ℝ) :
    IsRegularPencil E A =
      (∃ lam : ℂ, (lam • E.map Complex.ofReal - A.map Complex.ofReal).det ≠ 0) :=
  rfl

/-- Characterization of `IsRegularPencil`. -/
@[simp]
theorem isRegularPencil_iff {E A : Matrix (Fin n) (Fin n) ℝ} :
    IsRegularPencil E A ↔
      ∃ lam : ℂ, (lam • E.map Complex.ofReal - A.map Complex.ofReal).det ≠ 0 :=
  Iff.rfl

private noncomputable def pencilCharPoly (E A : Matrix (Fin n) (Fin n) ℝ) : Polynomial ℝ :=
  ((Polynomial.X : Polynomial ℝ) • E.map Polynomial.C - A.map Polynomial.C).det

private lemma eval₂_pencilCharPoly {R : Type*} [CommRing R] (φ : ℝ →+* R) (x : R)
    (E A : Matrix (Fin n) (Fin n) ℝ) :
    (pencilCharPoly E A).eval₂ φ x = (x • E.map φ - A.map φ).det := by
  rw [pencilCharPoly, ← Polynomial.coe_eval₂RingHom, RingHom.map_det]
  congr 1
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, map_sub, map_mul]
  simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X, Polynomial.eval₂_C]

/-- A real matrix pair `(E, A)` is regular if and only if `λ E - A` is invertible over `ℝ` for
some `λ ∈ ℝ`. -/
theorem isRegularPencil_iff_exists_isUnit_real {E A : Matrix (Fin n) (Fin n) ℝ} :
    IsRegularPencil E A ↔ ∃ lam : ℝ, IsUnit (lam • E - A) := by
  constructor
  · rintro ⟨lam, hlam⟩
    have hpoly : pencilCharPoly E A ≠ 0 := by
      intro h0
      have hev := eval₂_pencilCharPoly Complex.ofRealHom lam E A
      rw [h0, Polynomial.eval₂_zero] at hev
      exact hlam hev.symm
    obtain ⟨r, hr⟩ := Infinite.exists_notMem_finset (pencilCharPoly E A).roots.toFinset
    have hr_eval : (pencilCharPoly E A).eval r ≠ 0 := by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hpoly, Polynomial.IsRoot.def] at hr
      exact hr
    refine ⟨r, (Matrix.isUnit_iff_isUnit_det _).2 (Ne.isUnit ?_)⟩
    have hev := eval₂_pencilCharPoly (RingHom.id ℝ) r E A
    change (pencilCharPoly E A).eval r ≠ 0 at hr_eval
    have hev' : (pencilCharPoly E A).eval r = (r • E - A).det := by
      simpa using hev
    rwa [← hev']
  · rintro ⟨lam, hlam⟩
    refine ⟨lam, ?_⟩
    have hdet : (lam • E - A).det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).1 hlam).ne_zero
    have hevC : (pencilCharPoly E A).eval₂ Complex.ofRealHom (lam : ℂ) =
        ((lam : ℂ) • E.map Complex.ofReal - A.map Complex.ofReal).det :=
      eval₂_pencilCharPoly Complex.ofRealHom (lam : ℂ) E A
    have hevR := eval₂_pencilCharPoly (RingHom.id ℝ) lam E A
    have hR : (pencilCharPoly E A).eval lam ≠ 0 := by
      have hev' : (pencilCharPoly E A).eval lam = (lam • E - A).det := by
        simpa using hevR
      rwa [hev']
    have hmap : (pencilCharPoly E A).eval₂ Complex.ofRealHom (lam : ℂ) =
        Complex.ofReal ((pencilCharPoly E A).eval lam) := by
      change (pencilCharPoly E A).eval₂ Complex.ofRealHom (Complex.ofRealHom lam) =
        Complex.ofRealHom ((pencilCharPoly E A).eval₂ (RingHom.id ℝ) lam)
      rw [Polynomial.hom_eval₂]
      rfl
    rw [← hevC, hmap]
    exact Complex.ofReal_ne_zero.2 hR

end Pencil

/-! ### Linear Differential-Algebraic BVPs and Parameterization -/

section ProblemDefs

variable {n : ℕ}

/-- A function `x : ℝ → Fin n → ℝ` is a `C^1` solution on `[0, T]` of the linear
differential-algebraic boundary value problem `E x'(t) = A x(t) + f(t)` (`t ∈ (0, T)`),
`B x(0) + C x(T) = d`. -/
@[expose]
def IsDAEBVPSol (E A B C : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ) (T : ℝ)
    (f x : ℝ → Fin n → ℝ) : Prop :=
  ContDiffOn ℝ 1 x (Set.Icc 0 T) ∧
    (∀ t ∈ Set.Ioo 0 T, E *ᵥ deriv x t = A *ᵥ x t + f t) ∧
    B *ᵥ x 0 + C *ᵥ x T = d

/-- Definitional unfolding of `IsDAEBVPSol`. -/
theorem isDAEBVPSol_def (E A B C : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ) (T : ℝ)
    (f x : ℝ → Fin n → ℝ) :
    IsDAEBVPSol E A B C d T f x =
      (ContDiffOn ℝ 1 x (Set.Icc 0 T) ∧
        (∀ t ∈ Set.Ioo 0 T, E *ᵥ deriv x t = A *ᵥ x t + f t) ∧
        B *ᵥ x 0 + C *ᵥ x T = d) :=
  rfl

/-- Characterization of `IsDAEBVPSol`. -/
theorem isDAEBVPSol_iff {E A B C : Matrix (Fin n) (Fin n) ℝ} {d : Fin n → ℝ} {T : ℝ}
    {f x : ℝ → Fin n → ℝ} :
    IsDAEBVPSol E A B C d T f x ↔
      ContDiffOn ℝ 1 x (Set.Icc 0 T) ∧
        (∀ t ∈ Set.Ioo 0 T, E *ᵥ deriv x t = A *ᵥ x t + f t) ∧
        B *ᵥ x 0 + C *ᵥ x T = d :=
  Iff.rfl

/-- A `C^1([0, T], ℝ^n)` solution `x` of `IsDAEBVPSol` satisfies `E *ᵥ derivWithin x [0, T] t =
A *ᵥ x t + f t` on the closed interval `[0, T]` whenever `f` is continuous on `[0, T]` and
`0 < T`. -/
theorem IsDAEBVPSol.mulVec_derivWithin_eq {E A B C : Matrix (Fin n) (Fin n) ℝ} {d : Fin n → ℝ}
    {T : ℝ} (hT : 0 < T) {f x : ℝ → Fin n → ℝ} (hf : ContinuousOn f (Set.Icc 0 T))
    (hx : IsDAEBVPSol E A B C d T f x) :
    ∀ t ∈ Set.Icc 0 T, E *ᵥ derivWithin x (Set.Icc 0 T) t = A *ᵥ x t + f t := by
  have hud : UniqueDiffOn ℝ (Set.Icc 0 T) := uniqueDiffOn_Icc hT
  have hdx : ContinuousOn (derivWithin x (Set.Icc 0 T)) (Set.Icc 0 T) :=
    ContDiffOn.continuousOn_derivWithin hx.1 hud le_rfl
  have hlhs : ContinuousOn (fun t ↦ E *ᵥ derivWithin x (Set.Icc 0 T) t) (Set.Icc 0 T) :=
    (LinearMap.toContinuousLinearMap E.mulVecLin).continuous.comp_continuousOn hdx
  have hrhs : ContinuousOn (fun t ↦ A *ᵥ x t + f t) (Set.Icc 0 T) :=
    ((LinearMap.toContinuousLinearMap A.mulVecLin).continuous.comp_continuousOn
      hx.1.continuousOn).add hf
  have heq : Set.EqOn (fun t ↦ E *ᵥ derivWithin x (Set.Icc 0 T) t)
      (fun t ↦ A *ᵥ x t + f t) (Set.Ioo 0 T) := by
    intro t ht
    have hdw : derivWithin x (Set.Icc 0 T) t = deriv x t :=
      derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)
    dsimp only
    rw [hdw]
    exact hx.2.1 t ht
  exact heq.of_subset_closure hlhs hrhs Ioo_subset_Icc_self (by rw [closure_Ioo hT.ne])

/-- A pair `(μ, u) ∈ ℝ^n × C^1([0, T], ℝ^n)` is a solution of the parameterized
initial-boundary value problem if `E u'(t) = A (u(t) + μ) + f(t)` on `(0, T)`, `E u(0) = 0`, and
`B (μ + u(0)) + C (μ + u(T)) = d`. -/
@[expose]
def IsParamDAEBVPSol (E A B C : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ) (T : ℝ)
    (f : ℝ → Fin n → ℝ) (mu : Fin n → ℝ) (u : ℝ → Fin n → ℝ) : Prop :=
  ContDiffOn ℝ 1 u (Set.Icc 0 T) ∧
    (∀ t ∈ Set.Ioo 0 T, E *ᵥ deriv u t = A *ᵥ (u t + mu) + f t) ∧
    E *ᵥ u 0 = 0 ∧
    B *ᵥ (mu + u 0) + C *ᵥ (mu + u T) = d

/-- Definitional unfolding of `IsParamDAEBVPSol`. -/
theorem isParamDAEBVPSol_def (E A B C : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ) (T : ℝ)
    (f : ℝ → Fin n → ℝ) (mu : Fin n → ℝ) (u : ℝ → Fin n → ℝ) :
    IsParamDAEBVPSol E A B C d T f mu u =
      (ContDiffOn ℝ 1 u (Set.Icc 0 T) ∧
        (∀ t ∈ Set.Ioo 0 T, E *ᵥ deriv u t = A *ᵥ (u t + mu) + f t) ∧
        E *ᵥ u 0 = 0 ∧
        B *ᵥ (mu + u 0) + C *ᵥ (mu + u T) = d) :=
  rfl

/-- Characterization of `IsParamDAEBVPSol`. -/
theorem isParamDAEBVPSol_iff {E A B C : Matrix (Fin n) (Fin n) ℝ} {d : Fin n → ℝ} {T : ℝ}
    {f : ℝ → Fin n → ℝ} {mu : Fin n → ℝ} {u : ℝ → Fin n → ℝ} :
    IsParamDAEBVPSol E A B C d T f mu u ↔
      ContDiffOn ℝ 1 u (Set.Icc 0 T) ∧
        (∀ t ∈ Set.Ioo 0 T, E *ᵥ deriv u t = A *ᵥ (u t + mu) + f t) ∧
        E *ᵥ u 0 = 0 ∧
        B *ᵥ (mu + u 0) + C *ᵥ (mu + u T) = d :=
  Iff.rfl

/-- Forward direction of the parameterization equivalence: if `x` solves the DAE BVP and
`E μ = E x(0)`, then `(μ, t ↦ x(t) - μ)` solves the parameterized problem. -/
theorem isParamDAEBVPSol_of_isDAEBVPSol {E A B C : Matrix (Fin n) (Fin n) ℝ} {d : Fin n → ℝ}
    {T : ℝ} {f x : ℝ → Fin n → ℝ} {mu : Fin n → ℝ} (hx : IsDAEBVPSol E A B C d T f x)
    (hmu : E *ᵥ mu = E *ᵥ x 0) :
    IsParamDAEBVPSol E A B C d T f mu (fun t ↦ x t - mu) := by
  refine ⟨hx.1.sub contDiffOn_const, ?_, ?_, ?_⟩
  · intro t ht
    have hdx : DifferentiableAt ℝ x t :=
      (ContDiffOn.differentiableOn hx.1 (by decide)).differentiableAt (Icc_mem_nhds ht.1 ht.2)
    have hsub : deriv (fun s ↦ x s - mu) t = deriv x t :=
      (hdx.hasDerivAt.sub_const mu).deriv
    rw [hsub, sub_add_cancel]
    exact hx.2.1 t ht
  · rw [Matrix.mulVec_sub, hmu, sub_self]
  · simp only [add_sub_cancel]
    exact hx.2.2

/-- Converse direction of the parameterization equivalence: if `(μ, u)` solves the parameterized
problem, then `t ↦ μ + u(t)` solves the original DAE BVP. -/
theorem isDAEBVPSol_of_isParamDAEBVPSol {E A B C : Matrix (Fin n) (Fin n) ℝ} {d : Fin n → ℝ}
    {T : ℝ} {f : ℝ → Fin n → ℝ} {mu : Fin n → ℝ} {u : ℝ → Fin n → ℝ}
    (hu : IsParamDAEBVPSol E A B C d T f mu u) :
    IsDAEBVPSol E A B C d T f (fun t ↦ mu + u t) := by
  refine ⟨contDiffOn_const.add hu.1, ?_, hu.2.2.2⟩
  intro t ht
  have hdu : DifferentiableAt ℝ u t :=
    (ContDiffOn.differentiableOn hu.1 (by decide)).differentiableAt (Icc_mem_nhds ht.1 ht.2)
  have hadd : deriv (fun s ↦ mu + u s) t = deriv u t :=
    (hdu.hasDerivAt.const_add mu).deriv
  dsimp only
  rw [hadd, add_comm mu (u t)]
  exact hu.2.1 t ht

/-- Fiber characterization of the parameterization equivalence: `(μ, u)` solves the parameterized
problem if and only if `t ↦ μ + u(t)` solves the original DAE BVP and `E u(0) = 0`. -/
theorem isParamDAEBVPSol_iff_isDAEBVPSol_and_ker {E A B C : Matrix (Fin n) (Fin n) ℝ}
    {d : Fin n → ℝ} {T : ℝ} {f : ℝ → Fin n → ℝ} {mu : Fin n → ℝ} {u : ℝ → Fin n → ℝ} :
    IsParamDAEBVPSol E A B C d T f mu u ↔
      IsDAEBVPSol E A B C d T f (fun t ↦ mu + u t) ∧ E *ᵥ u 0 = 0 := by
  refine ⟨fun hu ↦ ⟨isDAEBVPSol_of_isParamDAEBVPSol hu, hu.2.2.1⟩, fun ⟨hx, hu0⟩ ↦ ?_⟩
  have hmu : E *ᵥ mu = E *ᵥ (mu + u 0) := by
    rw [Matrix.mulVec_add, hu0, add_zero]
  simpa [add_sub_cancel_left] using isParamDAEBVPSol_of_isDAEBVPSol hx hmu

/-- Equivalence between solvability of the original DAE BVP and the parameterized BVP. -/
theorem isDAEBVPSol_iff_exists_isParamDAEBVPSol {E A B C : Matrix (Fin n) (Fin n) ℝ}
    {d : Fin n → ℝ} {T : ℝ} {f x : ℝ → Fin n → ℝ} :
    IsDAEBVPSol E A B C d T f x ↔
      ∃ mu u, IsParamDAEBVPSol E A B C d T f mu u ∧ ∀ t, x t = mu + u t := by
  refine ⟨fun hx ↦ ⟨x 0, fun t ↦ x t - x 0, isParamDAEBVPSol_of_isDAEBVPSol hx rfl,
    fun t ↦ (add_sub_cancel (x 0) (x t)).symm⟩, ?_⟩
  rintro ⟨mu, u, hu, hxu⟩
  have hx : x = fun t ↦ mu + u t := funext hxu
  rw [hx]
  exact isDAEBVPSol_of_isParamDAEBVPSol hu

end ProblemDefs

/-! ### Block Coordinate Decompositions and Weierstrass Canonical Form -/

section BlockCoords

/-- Canonical index equivalence `Fin n₁ ⊕ Fin n₂ ≃ Fin n` associated with `hn : n₁ + n₂ = n`. -/
@[expose]
def blockEquiv {n₁ n₂ n : ℕ} (hn : n₁ + n₂ = n) : Fin n₁ ⊕ Fin n₂ ≃ Fin n :=
  finSumFinEquiv.trans (Fin.castOrderIso hn).toEquiv

/-- Definitional unfolding of `blockEquiv`. -/
theorem blockEquiv_def {n₁ n₂ n : ℕ} (hn : n₁ + n₂ = n) :
    blockEquiv hn = finSumFinEquiv.trans (Fin.castOrderIso hn).toEquiv :=
  rfl

/-- Assembles a `2 × 2` block matrix in `Matrix (Fin n) (Fin n) ℝ` from blocks indexed by
`Fin n₁` and `Fin n₂` with `hn : n₁ + n₂ = n`. -/
@[expose]
def blockMatrix {n₁ n₂ n : ℕ} (hn : n₁ + n₂ = n)
    (M₁₁ : Matrix (Fin n₁) (Fin n₁) ℝ) (M₁₂ : Matrix (Fin n₁) (Fin n₂) ℝ)
    (M₂₁ : Matrix (Fin n₂) (Fin n₁) ℝ) (M₂₂ : Matrix (Fin n₂) (Fin n₂) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (Matrix.fromBlocks M₁₁ M₁₂ M₂₁ M₂₂).reindex (blockEquiv hn) (blockEquiv hn)

/-- Definitional unfolding of `blockMatrix`. -/
theorem blockMatrix_def {n₁ n₂ n : ℕ} (hn : n₁ + n₂ = n)
    (M₁₁ : Matrix (Fin n₁) (Fin n₁) ℝ) (M₁₂ : Matrix (Fin n₁) (Fin n₂) ℝ)
    (M₂₁ : Matrix (Fin n₂) (Fin n₁) ℝ) (M₂₂ : Matrix (Fin n₂) (Fin n₂) ℝ) :
    blockMatrix hn M₁₁ M₁₂ M₂₁ M₂₂ =
      (Matrix.fromBlocks M₁₁ M₁₂ M₂₁ M₂₂).reindex (blockEquiv hn) (blockEquiv hn) :=
  rfl

@[simp]
theorem blockMatrix_one {n₁ n₂ n : ℕ} (hn : n₁ + n₂ = n) :
    blockMatrix hn (1 : Matrix (Fin n₁) (Fin n₁) ℝ) 0 0 (1 : Matrix (Fin n₂) (Fin n₂) ℝ) = 1 := by
  rw [blockMatrix_def]
  ext i j
  rw [Matrix.reindex_apply, Matrix.submatrix_apply]
  rcases h1 : (blockEquiv hn).symm i with i₁ | i₂ <;>
    rcases h2 : (blockEquiv hn).symm j with j₁ | j₂ <;>
    simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.one_apply]
  · have hij : i = j ↔ i₁ = j₁ := by
      rw [← (blockEquiv hn).symm.apply_eq_iff_eq, h1, h2, Sum.inl.injEq]
    simp [hij]
  · have hij : i ≠ j := by
      intro h
      rw [h, h2] at h1
      cases h1
    simp [hij]
  · have hij : i ≠ j := by
      intro h
      rw [h, h2] at h1
      cases h1
    simp [hij]
  · have hij : i = j ↔ i₂ = j₂ := by
      rw [← (blockEquiv hn).symm.apply_eq_iff_eq, h1, h2, Sum.inr.injEq]
    simp [hij]

@[simp]
theorem blockMatrix_zero {n₁ n₂ n : ℕ} (hn : n₁ + n₂ = n) :
    blockMatrix hn (0 : Matrix (Fin n₁) (Fin n₁) ℝ) 0 0 (0 : Matrix (Fin n₂) (Fin n₂) ℝ) = 0 := by
  ext i j
  rcases (blockEquiv hn).symm i with i₁ | i₂ <;> rcases (blockEquiv hn).symm j with j₁ | j₂ <;>
    simp [blockMatrix_def]

@[simp]
theorem blockMatrix_mul {n₁ n₂ n : ℕ} (hn : n₁ + n₂ = n)
    (A₁₁ : Matrix (Fin n₁) (Fin n₁) ℝ) (A₁₂ : Matrix (Fin n₁) (Fin n₂) ℝ)
    (A₂₁ : Matrix (Fin n₂) (Fin n₁) ℝ) (A₂₂ : Matrix (Fin n₂) (Fin n₂) ℝ)
    (B₁₁ : Matrix (Fin n₁) (Fin n₁) ℝ) (B₁₂ : Matrix (Fin n₁) (Fin n₂) ℝ)
    (B₂₁ : Matrix (Fin n₂) (Fin n₁) ℝ) (B₂₂ : Matrix (Fin n₂) (Fin n₂) ℝ) :
    blockMatrix hn A₁₁ A₁₂ A₂₁ A₂₂ * blockMatrix hn B₁₁ B₁₂ B₂₁ B₂₂ =
      blockMatrix hn (A₁₁ * B₁₁ + A₁₂ * B₂₁) (A₁₁ * B₁₂ + A₁₂ * B₂₂)
        (A₂₁ * B₁₁ + A₂₂ * B₂₁) (A₂₁ * B₁₂ + A₂₂ * B₂₂) := by
  rw [blockMatrix_def, blockMatrix_def, blockMatrix_def, ← Matrix.fromBlocks_multiply]
  ext i j
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply]
  exact Equiv.sum_comp (blockEquiv hn).symm
    (fun s ↦ Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂ ((blockEquiv hn).symm i) s *
      Matrix.fromBlocks B₁₁ B₁₂ B₂₁ B₂₂ s ((blockEquiv hn).symm j))

@[simp]
theorem blockMatrix_add {n₁ n₂ n : ℕ} (hn : n₁ + n₂ = n)
    (A₁₁ : Matrix (Fin n₁) (Fin n₁) ℝ) (A₁₂ : Matrix (Fin n₁) (Fin n₂) ℝ)
    (A₂₁ : Matrix (Fin n₂) (Fin n₁) ℝ) (A₂₂ : Matrix (Fin n₂) (Fin n₂) ℝ)
    (B₁₁ : Matrix (Fin n₁) (Fin n₁) ℝ) (B₁₂ : Matrix (Fin n₁) (Fin n₂) ℝ)
    (B₂₁ : Matrix (Fin n₂) (Fin n₁) ℝ) (B₂₂ : Matrix (Fin n₂) (Fin n₂) ℝ) :
    blockMatrix hn A₁₁ A₁₂ A₂₁ A₂₂ + blockMatrix hn B₁₁ B₁₂ B₂₁ B₂₂ =
      blockMatrix hn (A₁₁ + B₁₁) (A₁₂ + B₁₂) (A₂₁ + B₂₁) (A₂₂ + B₂₂) := by
  ext i j
  simp only [blockMatrix_def, Matrix.add_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  rcases (blockEquiv hn).symm i with i₁ | i₂ <;> rcases (blockEquiv hn).symm j with j₁ | j₂ <;>
    simp

@[simp]
theorem blockMatrix_sub {n₁ n₂ n : ℕ} (hn : n₁ + n₂ = n)
    (A₁₁ : Matrix (Fin n₁) (Fin n₁) ℝ) (A₁₂ : Matrix (Fin n₁) (Fin n₂) ℝ)
    (A₂₁ : Matrix (Fin n₂) (Fin n₁) ℝ) (A₂₂ : Matrix (Fin n₂) (Fin n₂) ℝ)
    (B₁₁ : Matrix (Fin n₁) (Fin n₁) ℝ) (B₁₂ : Matrix (Fin n₁) (Fin n₂) ℝ)
    (B₂₁ : Matrix (Fin n₂) (Fin n₁) ℝ) (B₂₂ : Matrix (Fin n₂) (Fin n₂) ℝ) :
    blockMatrix hn A₁₁ A₁₂ A₂₁ A₂₂ - blockMatrix hn B₁₁ B₁₂ B₂₁ B₂₂ =
      blockMatrix hn (A₁₁ - B₁₁) (A₁₂ - B₁₂) (A₂₁ - B₂₁) (A₂₂ - B₂₂) := by
  ext i j
  simp only [blockMatrix_def, Matrix.sub_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  rcases (blockEquiv hn).symm i with i₁ | i₂ <;> rcases (blockEquiv hn).symm j with j₁ | j₂ <;>
    simp

@[simp]
theorem blockMatrix_smul {n₁ n₂ n : ℕ} (hn : n₁ + n₂ = n) (c : ℝ)
    (A₁₁ : Matrix (Fin n₁) (Fin n₁) ℝ) (A₁₂ : Matrix (Fin n₁) (Fin n₂) ℝ)
    (A₂₁ : Matrix (Fin n₂) (Fin n₁) ℝ) (A₂₂ : Matrix (Fin n₂) (Fin n₂) ℝ) :
    c • blockMatrix hn A₁₁ A₁₂ A₂₁ A₂₂ =
      blockMatrix hn (c • A₁₁) (c • A₁₂) (c • A₂₁) (c • A₂₂) := by
  rw [blockMatrix_def, blockMatrix_def, ← Matrix.fromBlocks_smul]
  ext i j
  simp

/-- Continuous linear equivalence splitting `Fin n → ℝ` into `(Fin n₁ → ℝ) × (Fin n₂ → ℝ)` along
`hn : n₁ + n₂ = n`. -/
@[expose]
def splitVec {n₁ n₂ n : ℕ} (hn : n₁ + n₂ = n) :
    (Fin n → ℝ) ≃L[ℝ] ((Fin n₁ → ℝ) × (Fin n₂ → ℝ)) where
  toFun v :=
    (fun i ↦ v (blockEquiv hn (Sum.inl i)), fun j ↦ v (blockEquiv hn (Sum.inr j)))
  invFun p i := Sum.elim p.1 p.2 ((blockEquiv hn).symm i)
  left_inv v := by
    ext i
    rcases h : (blockEquiv hn).symm i with i₁ | i₂
    · have hi : i = blockEquiv hn (Sum.inl i₁) := (blockEquiv hn).symm_apply_eq.1 h
      rw [hi]
      simp
    · have hi : i = blockEquiv hn (Sum.inr i₂) := (blockEquiv hn).symm_apply_eq.1 h
      rw [hi]
      simp
  right_inv p := by
    rcases p with ⟨v₁, v₂⟩
    ext i <;> simp
  map_add' v w := by ext i <;> rfl
  map_smul' c v := by ext i <;> rfl
  continuous_toFun :=
    (continuous_pi fun _ ↦ continuous_apply _).prodMk
      (continuous_pi fun _ ↦ continuous_apply _)
  continuous_invFun := continuous_pi fun i ↦ by
    rcases (blockEquiv hn).symm i with i₁ | i₂
    · exact (continuous_apply i₁).comp continuous_fst
    · exact (continuous_apply i₂).comp continuous_snd

/-- Continuous linear equivalence joining `(Fin n₁ → ℝ) × (Fin n₂ → ℝ)` into `Fin n → ℝ` along
`hn : n₁ + n₂ = n`. -/
@[expose]
def joinVec {n₁ n₂ n : ℕ} (hn : n₁ + n₂ = n) :
    ((Fin n₁ → ℝ) × (Fin n₂ → ℝ)) ≃L[ℝ] (Fin n → ℝ) where
  toFun p i := Sum.elim p.1 p.2 ((blockEquiv hn).symm i)
  invFun v :=
    (fun i ↦ v (blockEquiv hn (Sum.inl i)), fun j ↦ v (blockEquiv hn (Sum.inr j)))
  left_inv p := by
    rcases p with ⟨v₁, v₂⟩
    ext i <;> simp
  right_inv v := by
    ext i
    rcases h : (blockEquiv hn).symm i with i₁ | i₂
    · have hi : i = blockEquiv hn (Sum.inl i₁) := (blockEquiv hn).symm_apply_eq.1 h
      rw [hi]
      simp
    · have hi : i = blockEquiv hn (Sum.inr i₂) := (blockEquiv hn).symm_apply_eq.1 h
      rw [hi]
      simp
  map_add' p q := by
    ext i
    rcases h : (blockEquiv hn).symm i with i₁ | i₂ <;> simp [h]
  map_smul' c p := by
    ext i
    rcases h : (blockEquiv hn).symm i with i₁ | i₂ <;> simp [h]
  continuous_toFun := continuous_pi fun i ↦ by
    rcases (blockEquiv hn).symm i with i₁ | i₂
    · exact (continuous_apply i₁).comp continuous_fst
    · exact (continuous_apply i₂).comp continuous_snd
  continuous_invFun :=
    (continuous_pi fun _ ↦ continuous_apply _).prodMk
      (continuous_pi fun _ ↦ continuous_apply _)

/-- Definitional unfolding of `splitVec`. -/
theorem splitVec_def {n₁ n₂ n : ℕ} (hn : n₁ + n₂ = n) (v : Fin n → ℝ) :
    splitVec hn v =
      (fun i ↦ v (blockEquiv hn (Sum.inl i)), fun j ↦ v (blockEquiv hn (Sum.inr j))) :=
  rfl

/-- Definitional unfolding of `joinVec`. -/
theorem joinVec_def {n₁ n₂ n : ℕ} (hn : n₁ + n₂ = n) (p : (Fin n₁ → ℝ) × (Fin n₂ → ℝ)) :
    joinVec hn p = fun i ↦ Sum.elim p.1 p.2 ((blockEquiv hn).symm i) :=
  rfl

@[simp]
theorem splitVec_joinVec {n₁ n₂ n : ℕ} (hn : n₁ + n₂ = n)
    (p : (Fin n₁ → ℝ) × (Fin n₂ → ℝ)) :
    splitVec hn (joinVec hn p) = p := by
  ext i <;> simp [splitVec_def, joinVec_def]

@[simp]
theorem joinVec_splitVec {n₁ n₂ n : ℕ} (hn : n₁ + n₂ = n) (v : Fin n → ℝ) :
    joinVec hn (splitVec hn v) = v := by
  ext i
  rw [joinVec_def, splitVec_def]
  rcases h : (blockEquiv hn).symm i with i₁ | i₂
  · have hi : i = blockEquiv hn (Sum.inl i₁) := (blockEquiv hn).symm_apply_eq.1 h
    rw [hi]
    simp
  · have hi : i = blockEquiv hn (Sum.inr i₂) := (blockEquiv hn).symm_apply_eq.1 h
    rw [hi]
    simp

@[simp]
theorem joinVec_apply_inl {n₁ n₂ n : ℕ} (hn : n₁ + n₂ = n)
    (p : (Fin n₁ → ℝ) × (Fin n₂ → ℝ)) (i : Fin n₁) :
    joinVec hn p (blockEquiv hn (Sum.inl i)) = p.1 i := by
  simp [joinVec_def]

@[simp]
theorem joinVec_apply_inr {n₁ n₂ n : ℕ} (hn : n₁ + n₂ = n)
    (p : (Fin n₁ → ℝ) × (Fin n₂ → ℝ)) (j : Fin n₂) :
    joinVec hn p (blockEquiv hn (Sum.inr j)) = p.2 j := by
  simp [joinVec_def]

@[simp]
theorem splitVec_blockMatrix_mulVec {n₁ n₂ n : ℕ} (hn : n₁ + n₂ = n)
    (M₁₁ : Matrix (Fin n₁) (Fin n₁) ℝ) (M₁₂ : Matrix (Fin n₁) (Fin n₂) ℝ)
    (M₂₁ : Matrix (Fin n₂) (Fin n₁) ℝ) (M₂₂ : Matrix (Fin n₂) (Fin n₂) ℝ)
    (v : Fin n → ℝ) :
    splitVec hn (blockMatrix hn M₁₁ M₁₂ M₂₁ M₂₂ *ᵥ v) =
      (M₁₁ *ᵥ (splitVec hn v).1 + M₁₂ *ᵥ (splitVec hn v).2,
       M₂₁ *ᵥ (splitVec hn v).1 + M₂₂ *ᵥ (splitVec hn v).2) := by
  have hmul : blockMatrix hn M₁₁ M₁₂ M₂₁ M₂₂ *ᵥ v =
      (Matrix.fromBlocks M₁₁ M₁₂ M₂₁ M₂₂ *ᵥ (v ∘ blockEquiv hn)) ∘
        (blockEquiv hn).symm := by
    ext i
    rw [blockMatrix_def, Matrix.reindex_apply, Matrix.submatrix_mulVec_equiv]
    simp [Matrix.mulVec]
  rw [hmul, Matrix.fromBlocks_mulVec]
  ext i <;> simp [splitVec_def, Function.comp_def]

@[simp]
theorem blockMatrix_mulVec_joinVec {n₁ n₂ n : ℕ} (hn : n₁ + n₂ = n)
    (M₁₁ : Matrix (Fin n₁) (Fin n₁) ℝ) (M₁₂ : Matrix (Fin n₁) (Fin n₂) ℝ)
    (M₂₁ : Matrix (Fin n₂) (Fin n₁) ℝ) (M₂₂ : Matrix (Fin n₂) (Fin n₂) ℝ)
    (v₁ : Fin n₁ → ℝ) (v₂ : Fin n₂ → ℝ) :
    blockMatrix hn M₁₁ M₁₂ M₂₁ M₂₂ *ᵥ joinVec hn (v₁, v₂) =
      joinVec hn (M₁₁ *ᵥ v₁ + M₁₂ *ᵥ v₂, M₂₁ *ᵥ v₁ + M₂₂ *ᵥ v₂) := by
  apply (splitVec hn).injective
  simp

end BlockCoords

/-! ### Nilpotency Index and Existence of Weierstrass Canonical Form -/

section Weierstrass

/-- The index of nilpotency of a nilpotent square matrix `N`: the least natural number `ν` such
that `N ^ ν = 0` (and `0` if `N` is not nilpotent). -/
@[expose]
noncomputable def nilpotencyIndex {m : ℕ} (N : Matrix (Fin m) (Fin m) ℝ) : ℕ := by
  classical
  exact if h : ∃ k : ℕ, N ^ k = 0 then Nat.find h else 0

/-- Definitional unfolding of `nilpotencyIndex`. -/
theorem nilpotencyIndex_def {m : ℕ} (N : Matrix (Fin m) (Fin m) ℝ) :
    nilpotencyIndex N =
      by classical exact if h : ∃ k : ℕ, N ^ k = 0 then Nat.find h else 0 :=
  rfl

/-- A nilpotent matrix `N` satisfies `N ^ nilpotencyIndex N = 0`. -/
theorem pow_nilpotencyIndex {m : ℕ} {N : Matrix (Fin m) (Fin m) ℝ} (hN : IsNilpotent N) :
    N ^ nilpotencyIndex N = 0 := by
  classical
  have hex : ∃ k : ℕ, N ^ k = 0 := hN
  rw [nilpotencyIndex_def, dite_eq_left hex]
  exact Nat.find_spec hex

/-- For any `k < nilpotencyIndex N`, `N ^ k ≠ 0`. -/
theorem pow_ne_zero_of_lt_nilpotencyIndex {m : ℕ} {N : Matrix (Fin m) (Fin m) ℝ}
    (hN : IsNilpotent N) {k : ℕ} (hk : k < nilpotencyIndex N) : N ^ k ≠ 0 := by
  classical
  have hex : ∃ j : ℕ, N ^ j = 0 := hN
  rw [nilpotencyIndex_def, dite_eq_left hex] at hk
  exact Nat.find_min hex hk

/-- When `m = 0`, the nilpotency index of `N : Matrix (Fin m) (Fin m) ℝ` is `0`. -/
@[simp]
theorem nilpotencyIndex_eq_zero_of_zero {m : ℕ} (hm : m = 0) (N : Matrix (Fin m) (Fin m) ℝ) :
    nilpotencyIndex N = 0 := by
  subst hm
  classical
  have hex : ∃ k : ℕ, N ^ k = 0 := ⟨0, Subsingleton.elim _ _⟩
  rw [nilpotencyIndex_def, dite_eq_left hex]
  exact (Nat.find_eq_zero hex).2 (Subsingleton.elim _ _)

/-- When `0 < m` and `N : Matrix (Fin m) (Fin m) ℝ` is nilpotent, `0 < nilpotencyIndex N`. -/
theorem nilpotencyIndex_pos_of_pos {m : ℕ} (hm : 0 < m) {N : Matrix (Fin m) (Fin m) ℝ}
    (hN : IsNilpotent N) : 0 < nilpotencyIndex N := by
  by_contra h0
  rw [Nat.not_lt, Nat.le_zero] at h0
  have hpow := pow_nilpotencyIndex hN
  rw [h0, pow_zero] at hpow
  have h01 : (1 : Matrix (Fin m) (Fin m) ℝ) ⟨0, hm⟩ ⟨0, hm⟩ =
      (0 : Matrix (Fin m) (Fin m) ℝ) ⟨0, hm⟩ ⟨0, hm⟩ := congrFun (congrFun hpow _) _
  simp at h01

/-- Any matrix pair `(E, A)` admitting invertible matrices `P, Q` that transform it to Weierstrass
canonical form `(diag(I_{n₁}, N), diag(J, I_{n₂}))` with `N` nilpotent is a regular pencil. -/
theorem isRegularPencil_of_weierstrass {n n₁ n₂ : ℕ} (hn : n₁ + n₂ = n)
    {E A P Q : Matrix (Fin n) (Fin n) ℝ} {J : Matrix (Fin n₁) (Fin n₁) ℝ}
    {N : Matrix (Fin n₂) (Fin n₂) ℝ} (hP : IsUnit P) (hQ : IsUnit Q) (hN : IsNilpotent N)
    (hPEQ : P * E * Q = blockMatrix hn 1 0 0 N)
    (hPAQ : P * A * Q = blockMatrix hn J 0 0 1) :
    IsRegularPencil E A := by
  rw [isRegularPencil_iff_exists_isUnit_real]
  obtain ⟨lam, hlam⟩ := Infinite.exists_notMem_finset J.charpoly.roots.toFinset
  have hlam' : J.charpoly.eval lam ≠ 0 := by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (Matrix.charpoly_monic J).ne_zero,
      Polynomial.IsRoot.def] at hlam
    exact hlam
  refine ⟨lam, ?_⟩
  have h1 : IsUnit (lam • (1 : Matrix (Fin n₁) (Fin n₁) ℝ) - J) := by
    rw [Matrix.isUnit_iff_isUnit_det]
    refine Ne.isUnit ?_
    have hev : J.charpoly.eval lam = (lam • (1 : Matrix (Fin n₁) (Fin n₁) ℝ) - J).det := by
      rw [Matrix.charpoly, ← Polynomial.coe_evalRingHom, RingHom.map_det]
      congr 1
      ext i j
      rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.one_apply, Matrix.charmatrix_apply, Matrix.diagonal_apply]
      split_ifs <;> simp
    rwa [← hev]
  have h2 : IsUnit (lam • N - (1 : Matrix (Fin n₂) (Fin n₂) ℝ)) := by
    have hnil : IsNilpotent (lam • N) := hN.smul lam
    simpa [neg_sub] using hnil.isUnit_one_sub.neg
  have hblk : IsUnit (blockMatrix hn (lam • 1 - J) 0 0 (lam • N - 1)) := by
    obtain ⟨u₁, hu₁⟩ := h1
    obtain ⟨u₂, hu₂⟩ := h2
    refine ⟨⟨blockMatrix hn u₁.1 0 0 u₂.1, blockMatrix hn u₁.2 0 0 u₂.2, ?_, ?_⟩, ?_⟩
    · simp
    · simp
    · simp [hu₁, hu₂]
  have heq : P * (lam • E - A) * Q =
      blockMatrix hn (lam • 1 - J) 0 0 (lam • N - 1) := by
    calc
      P * (lam • E - A) * Q = lam • (P * E * Q) - P * A * Q := by
        simp [mul_sub, sub_mul]
      _ = blockMatrix hn (lam • 1 - J) 0 0 (lam • N - 1) := by
        rw [hPEQ, hPAQ]
        simp
  rw [← heq] at hblk
  obtain ⟨uP, rfl⟩ := hP
  obtain ⟨uQ, rfl⟩ := hQ
  obtain ⟨uB, huB⟩ := hblk
  exact ⟨uP⁻¹ * uB * uQ⁻¹, by simp only [Units.val_mul, huB, mul_assoc]; simp⟩

private lemma restrict_end_isUnit_of_ker_eq_bot {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {φ : Module.End ℝ V} {W : Submodule ℝ V}
    (hW : ∀ x ∈ W, φ x ∈ W) (hker : LinearMap.ker (φ.restrict hW) = ⊥) :
    IsUnit (φ.restrict hW) :=
  (LinearMap.isUnit_iff_ker_eq_bot (f := φ.restrict hW)).2 hker

/-- Every regular real square matrix pair `(E, A)` admits invertible matrices `P, Q` transforming
`(E, A)` into Weierstrass block canonical form `P E Q = diag(I_{n₁}, N)` and
`P A Q = diag(J, I_{n₂})` with `N` nilpotent. -/
theorem exists_weierstrass_of_isRegularPencil {n : ℕ} {E A : Matrix (Fin n) (Fin n) ℝ}
    (hreg : IsRegularPencil E A) :
    ∃ (n₁ n₂ : ℕ) (hn : n₁ + n₂ = n) (P Q : Matrix (Fin n) (Fin n) ℝ)
      (J : Matrix (Fin n₁) (Fin n₁) ℝ) (N : Matrix (Fin n₂) (Fin n₂) ℝ),
      IsUnit P ∧ IsUnit Q ∧ IsNilpotent N ∧
        P * E * Q = blockMatrix hn 1 0 0 N ∧
        P * A * Q = blockMatrix hn J 0 0 1 := by
  obtain ⟨lam, hlam⟩ := isRegularPencil_iff_exists_isUnit_real.1 hreg
  let R : Matrix (Fin n) (Fin n) ℝ := (lam • E - A)⁻¹
  have hR_unit : IsUnit R := Matrix.isUnit_nonsing_inv_iff.2 hlam
  have hRE_sub_RA : lam • (R * E) - R * A = 1 := by
    have hmul : R * (lam • E - A) = 1 :=
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 hlam)
    simpa [mul_sub, Matrix.mul_smul] using hmul
  let M : Matrix (Fin n) (Fin n) ℝ := R * E
  have hRA : R * A = lam • M - 1 := by
    have h1 : lam • M - R * A = 1 := hRE_sub_RA
    rw [← h1]
    abel
  let φ : Module.End ℝ (Fin n → ℝ) := M.mulVecLin
  let V₂ : Submodule ℝ (Fin n → ℝ) := ⨆ k : ℕ, LinearMap.ker (φ ^ k)
  let V₁ : Submodule ℝ (Fin n → ℝ) := ⨅ k : ℕ, LinearMap.range (φ ^ k)
  have hCompl : IsCompl V₁ V₂ := (LinearMap.isCompl_iSup_ker_pow_iInf_range_pow φ).symm
  have hφ₁ : ∀ x ∈ V₁, φ x ∈ V₁ := by
    intro x hx
    rw [Submodule.mem_iInf] at hx ⊢
    intro k
    cases k with
    | zero => simp
    | succ k =>
      obtain ⟨y, hy⟩ := hx k
      refine ⟨y, ?_⟩
      rw [pow_succ', mul_apply_eq_comp, hy]
  have hφ₂ : ∀ x ∈ V₂, φ x ∈ V₂ := by
    intro x hx
    have hx' : x ∈ φ.maxGenEigenspace 0 := by
      simpa [V₂, ← Module.End.iSup_genEigenspace_eq, Module.End.genEigenspace_nat] using hx
    obtain ⟨k, hk⟩ := (Module.End.mem_maxGenEigenspace _ _ _).1 hx'
    have hfk : (φ ^ k) (φ x) = 0 := by
      rw [← mul_apply_eq_comp, ← pow_succ, pow_succ', mul_apply_eq_comp]
      simpa using congrArg φ hk
    exact Submodule.mem_iSup_of_mem k (LinearMap.mem_ker.2 hfk)
  let φ₁ : Module.End ℝ V₁ := φ.restrict hφ₁
  let φ₂ : Module.End ℝ V₂ := φ.restrict hφ₂
  have hker₁ : LinearMap.ker φ₁ = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rw [LinearMap.mem_ker, Subtype.ext_iff, LinearMap.restrict_apply, ZeroMemClass.coe_zero] at hx
    have hx1 : (x : Fin n → ℝ) ∈ V₁ := x.2
    have hx2 : (x : Fin n → ℝ) ∈ V₂ :=
      Submodule.mem_iSup_of_mem 1 (LinearMap.mem_ker.2 (by simpa using hx))
    have hxbot : (x : Fin n → ℝ) ∈ V₁ ⊓ V₂ := ⟨hx1, hx2⟩
    rw [hCompl.inf_eq_bot, Submodule.mem_bot] at hxbot
    exact Subtype.ext hxbot
  have hu₁_unit : IsUnit φ₁ := restrict_end_isUnit_of_ker_eq_bot hφ₁ hker₁
  obtain ⟨u₁, hu₁⟩ := hu₁_unit
  have hφ₂_nilp : IsNilpotent φ₂ := by
    obtain ⟨k, hk⟩ := Filter.eventually_atTop.mp φ.eventually_iSup_ker_pow_eq
    refine ⟨k, LinearMap.ext fun x ↦ Subtype.ext ?_⟩
    have hxk : (x : Fin n → ℝ) ∈ LinearMap.ker (φ ^ k) := by
      have hiSup : V₂ = LinearMap.ker (φ ^ k) := hk k le_rfl
      rw [← hiSup]
      exact x.2
    have hpow : ((φ₂ ^ k) x : Fin n → ℝ) = (φ ^ k) (x : Fin n → ℝ) := by
      clear hk hxk
      induction k with
      | zero => rfl
      | succ m ih =>
        rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp]
        exact congrArg φ ih
    rw [hpow, LinearMap.mem_ker.1 hxk]
    rfl
  have hu₂_unit : IsUnit (lam • φ₂ - 1) := by
    simpa [neg_sub] using (hφ₂_nilp.smul lam).isUnit_one_sub.neg
  obtain ⟨u₂, hu₂⟩ := hu₂_unit
  let n₁ : ℕ := Module.finrank ℝ V₁
  let n₂ : ℕ := Module.finrank ℝ V₂
  have hn : n₁ + n₂ = n := by
    have hsum := Submodule.finrank_add_eq_of_isCompl hCompl
    simpa [n₁, n₂, Module.finrank_fin_fun] using hsum
  let b₁ : Module.Basis (Fin n₁) ℝ V₁ := Module.finBasis ℝ V₁
  let b₂ : Module.Basis (Fin n₂) ℝ V₂ := Module.finBasis ℝ V₂
  let eProd := V₁.prodEquivOfIsCompl V₂ hCompl
  let bSum : Module.Basis (Fin n₁ ⊕ Fin n₂) ℝ (Fin n → ℝ) := (b₁.prod b₂).map eProd
  let b : Module.Basis (Fin n) ℝ (Fin n → ℝ) := bSum.reindex (blockEquiv hn)
  let std : Module.Basis (Fin n) ℝ (Fin n → ℝ) := Pi.basisFun ℝ (Fin n)
  let Q_lin : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) := std.equiv b (Equiv.refl (Fin n))
  let Q : Matrix (Fin n) (Fin n) ℝ := LinearMap.toMatrix std std Q_lin.toLinearMap
  have hQ_unit : IsUnit Q := by
    refine ⟨⟨Q, LinearMap.toMatrix std std Q_lin.symm.toLinearMap, ?_, ?_⟩, rfl⟩
    · rw [← LinearMap.toMatrix_mul]
      have hcomp : Q_lin.toLinearMap * Q_lin.symm.toLinearMap = 1 := by
        apply LinearMap.ext; intro x; simp
      rw [hcomp, LinearMap.toMatrix_one]
    · rw [← LinearMap.toMatrix_mul]
      have hcomp : Q_lin.symm.toLinearMap * Q_lin.toLinearMap = 1 := by
        apply LinearMap.ext; intro x; simp
      rw [hcomp, LinearMap.toMatrix_one]
  let conjProd : Module.End ℝ (V₁ × V₂) → Module.End ℝ (Fin n → ℝ) :=
    fun T ↦ eProd.toLinearMap ∘ₗ T ∘ₗ eProd.symm.toLinearMap
  let L_end : Module.End ℝ (V₁ × V₂) := u₁⁻¹.val.prodMap u₂⁻¹.val
  let L_lin : Module.End ℝ (Fin n → ℝ) := conjProd L_end
  let L_inv_lin : Module.End ℝ (Fin n → ℝ) := conjProd (u₁.val.prodMap u₂.val)
  have hL_inv1 : L_lin * L_inv_lin = 1 := by
    apply LinearMap.ext
    intro x
    obtain ⟨⟨x₁, x₂⟩, rfl⟩ := eProd.surjective x
    have h1 : u₁⁻¹.val (u₁.val x₁) = x₁ := by
      have h := congrArg (fun f : Module.End ℝ V₁ ↦ f x₁) u₁.inv_val
      rw [← mul_apply_eq_comp]
      exact h
    have h2 : u₂⁻¹.val (u₂.val x₂) = x₂ := by
      have h := congrArg (fun f : Module.End ℝ V₂ ↦ f x₂) u₂.inv_val
      rw [← mul_apply_eq_comp]
      exact h
    simp [L_lin, L_inv_lin, L_end, conjProd, h1, h2]
  have hL_inv2 : L_inv_lin * L_lin = 1 := by
    apply LinearMap.ext
    intro x
    obtain ⟨⟨x₁, x₂⟩, rfl⟩ := eProd.surjective x
    have h1 : u₁.val (u₁⁻¹.val x₁) = x₁ := by
      have h := congrArg (fun f : Module.End ℝ V₁ ↦ f x₁) u₁.val_inv
      rw [← mul_apply_eq_comp]
      exact h
    have h2 : u₂.val (u₂⁻¹.val x₂) = x₂ := by
      have h := congrArg (fun f : Module.End ℝ V₂ ↦ f x₂) u₂.val_inv
      rw [← mul_apply_eq_comp]
      exact h
    simp [L_lin, L_inv_lin, L_end, conjProd, h1, h2]
  let L_std : Matrix (Fin n) (Fin n) ℝ :=
    LinearMap.toMatrix std std (Q_lin.symm.toLinearMap * L_lin)
  have hL_unit : IsUnit L_std := by
    refine ⟨⟨L_std, LinearMap.toMatrix std std (L_inv_lin * Q_lin.toLinearMap), ?_, ?_⟩, rfl⟩
    · rw [← LinearMap.toMatrix_mul]
      have hcomp : (Q_lin.symm.toLinearMap * L_lin) * (L_inv_lin * Q_lin.toLinearMap) = 1 := by
        calc
          (Q_lin.symm.toLinearMap * L_lin) * (L_inv_lin * Q_lin.toLinearMap) =
              Q_lin.symm.toLinearMap * ((L_lin * L_inv_lin) * Q_lin.toLinearMap) := by
            simp only [Module.End.mul_eq_comp, LinearMap.comp_assoc]
          _ = 1 := by
            rw [hL_inv1, one_mul]
            apply LinearMap.ext; intro x; simp
      rw [hcomp, LinearMap.toMatrix_one]
    · rw [← LinearMap.toMatrix_mul]
      have hcomp : (L_inv_lin * Q_lin.toLinearMap) * (Q_lin.symm.toLinearMap * L_lin) = 1 := by
        calc
          (L_inv_lin * Q_lin.toLinearMap) * (Q_lin.symm.toLinearMap * L_lin) =
              L_inv_lin * ((Q_lin.toLinearMap * Q_lin.symm.toLinearMap) * L_lin) := by
            simp only [Module.End.mul_eq_comp, LinearMap.comp_assoc]
          _ = 1 := by
            have hQQ : Q_lin.toLinearMap * Q_lin.symm.toLinearMap = 1 := by
              apply LinearMap.ext; intro x; simp
            rw [hQQ, one_mul, hL_inv2]
      rw [hcomp, LinearMap.toMatrix_one]
  let P : Matrix (Fin n) (Fin n) ℝ := L_std * R
  have hP_unit : IsUnit P := hL_unit.mul hR_unit
  let J_end : Module.End ℝ V₁ := lam • 1 - u₁⁻¹.val
  let N_end : Module.End ℝ V₂ := u₂⁻¹.val * φ₂
  let J : Matrix (Fin n₁) (Fin n₁) ℝ := LinearMap.toMatrix b₁ b₁ J_end
  let N : Matrix (Fin n₂) (Fin n₂) ℝ := LinearMap.toMatrix b₂ b₂ N_end
  have hN_comm : Commute u₂⁻¹.val φ₂ := by
    have hcomm_u₂ : Commute u₂.val φ₂ := by
      rw [hu₂]
      exact ((Commute.refl φ₂).smul_right lam |>.sub_right (Commute.one_right φ₂)).symm
    exact hcomm_u₂.units_inv_left
  have hN_nilp : IsNilpotent N := by
    have hN_end_nilp : IsNilpotent N_end := hN_comm.isNilpotent_mul_left hφ₂_nilp
    exact hN_end_nilp.map (LinearMap.toMatrixAlgEquiv b₂)
  have hM_std : M = LinearMap.toMatrix std std φ := by
    ext i j
    simp [φ, std]
  have hRA_std : R * A = LinearMap.toMatrix std std (lam • φ - 1) := by
    rw [hRA, hM_std]
    simp [map_sub, map_smul]
  have hPEQ_lin : L_lin * φ = conjProd ((1 : Module.End ℝ V₁).prodMap N_end) := by
    apply LinearMap.ext
    intro x
    obtain ⟨⟨x₁, x₂⟩, rfl⟩ := eProd.surjective x
    have hφ_eProd : φ (eProd (x₁, x₂)) = eProd (φ₁ x₁, φ₂ x₂) := by
      simp [eProd, φ₁, φ₂]
    have hu1_mul : u₁⁻¹.val (φ₁ x₁) = x₁ := by
      have h := congrArg (fun f : Module.End ℝ V₁ ↦ f x₁) u₁.inv_val
      change (u₁⁻¹.val * u₁.val) x₁ = x₁ at h
      rwa [mul_apply_eq_comp, hu₁] at h
    simp [L_lin, L_end, conjProd, hφ_eProd, hu1_mul, N_end]
  have hPAQ_lin : L_lin * (lam • φ - 1) = conjProd (J_end.prodMap (1 : Module.End ℝ V₂)) := by
    apply LinearMap.ext
    intro x
    obtain ⟨⟨x₁, x₂⟩, rfl⟩ := eProd.surjective x
    have hφ_eProd : (lam • φ - 1) (eProd (x₁, x₂)) =
        eProd ((lam • φ₁ - 1) x₁, (lam • φ₂ - 1) x₂) := by
      have hφ0 : φ (eProd (x₁, x₂)) = eProd (φ₁ x₁, φ₂ x₂) := by
        simp [eProd, φ₁, φ₂]
      change lam • φ (eProd (x₁, x₂)) - eProd (x₁, x₂) =
        eProd (lam • φ₁ x₁ - x₁, lam • φ₂ x₂ - x₂)
      rw [hφ0, ← map_smul, ← map_sub]
      rfl
    have hu1_mul : u₁⁻¹.val ((lam • φ₁ - 1) x₁) = J_end x₁ := by
      have h1 : u₁⁻¹.val (φ₁ x₁) = x₁ := by
        have h := congrArg (fun f : Module.End ℝ V₁ ↦ f x₁) u₁.inv_val
        change (u₁⁻¹.val * u₁.val) x₁ = x₁ at h
        rwa [mul_apply_eq_comp, hu₁] at h
      simp [J_end, map_sub, map_smul, h1]
    have hu2_mul : u₂⁻¹.val ((lam • φ₂ - 1) x₂) = x₂ := by
      have h := congrArg (fun f : Module.End ℝ V₂ ↦ f x₂) u₂.inv_val
      change (u₂⁻¹.val * u₂.val) x₂ = x₂ at h
      rwa [mul_apply_eq_comp, hu₂] at h
    rw [mul_apply_eq_comp, hφ_eProd]
    simp only [L_lin, L_end, conjProd, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply, LinearMap.prodMap_apply, hu1_mul, hu2_mul]
    rfl
  have hconj_block : ∀ (T₁ : Module.End ℝ V₁) (T₂ : Module.End ℝ V₂),
      LinearMap.toMatrix b b (conjProd (T₁.prodMap T₂)) =
        blockMatrix hn (LinearMap.toMatrix b₁ b₁ T₁) 0 0 (LinearMap.toMatrix b₂ b₂ T₂) := by
    intro T₁ T₂
    rw [blockMatrix_def]
    ext i j
    rw [Matrix.reindex_apply, Matrix.submatrix_apply]
    rcases hi : (blockEquiv hn).symm i with i₁ | i₂ <;>
      rcases hj : (blockEquiv hn).symm j with j₁ | j₂
    · have hj' : b j = eProd (b₁ j₁, 0) := by
        have h := congrArg (blockEquiv hn) hj
        rw [(blockEquiv hn).apply_symm_apply] at h
        simp [b, bSum, h]
      have hrepr : ∀ v : Fin n → ℝ,
          b.repr v i = b₁.repr (eProd.symm v).1 i₁ := by
        intro v
        have hv := congrArg (blockEquiv hn) hi
        rw [(blockEquiv hn).apply_symm_apply] at hv
        simp [b, bSum, hv]
      simp [Matrix.fromBlocks_apply₁₁, LinearMap.toMatrix_apply, conjProd, hj', hrepr]
    · have hj' : b j = eProd (0, b₂ j₂) := by
        have h := congrArg (blockEquiv hn) hj
        rw [(blockEquiv hn).apply_symm_apply] at h
        simp [b, bSum, h]
      have hrepr : ∀ v : Fin n → ℝ,
          b.repr v i = b₁.repr (eProd.symm v).1 i₁ := by
        intro v
        have hv := congrArg (blockEquiv hn) hi
        rw [(blockEquiv hn).apply_symm_apply] at hv
        simp [b, bSum, hv]
      simp [Matrix.fromBlocks_apply₁₂, LinearMap.toMatrix_apply, conjProd, hj', hrepr]
    · have hj' : b j = eProd (b₁ j₁, 0) := by
        have h := congrArg (blockEquiv hn) hj
        rw [(blockEquiv hn).apply_symm_apply] at h
        simp [b, bSum, h]
      have hrepr : ∀ v : Fin n → ℝ,
          b.repr v i = b₂.repr (eProd.symm v).2 i₂ := by
        intro v
        have hv := congrArg (blockEquiv hn) hi
        rw [(blockEquiv hn).apply_symm_apply] at hv
        simp [b, bSum, hv]
      simp [Matrix.fromBlocks_apply₂₁, LinearMap.toMatrix_apply, conjProd, hj', hrepr]
    · have hj' : b j = eProd (0, b₂ j₂) := by
        have h := congrArg (blockEquiv hn) hj
        rw [(blockEquiv hn).apply_symm_apply] at h
        simp [b, bSum, h]
      have hrepr : ∀ v : Fin n → ℝ,
          b.repr v i = b₂.repr (eProd.symm v).2 i₂ := by
        intro v
        have hv := congrArg (blockEquiv hn) hi
        rw [(blockEquiv hn).apply_symm_apply] at hv
        simp [b, bSum, hv]
      simp [Matrix.fromBlocks_apply₂₂, LinearMap.toMatrix_apply, conjProd, hj', hrepr]
  have htoMat_conj : ∀ Ψ : Module.End ℝ (Fin n → ℝ),
      LinearMap.toMatrix std std (Q_lin.symm.toLinearMap * Ψ * Q_lin.toLinearMap) =
        LinearMap.toMatrix b b Ψ := by
    intro Ψ
    ext i j
    rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply]
    have h1 : Q_lin (std j) = b j := by simp [Q_lin]
    have h2 : ∀ v : Fin n → ℝ, std.repr (Q_lin.symm v) i = b.repr v i := by
      intro v
      rw [← b.sum_repr v, map_sum, map_sum]
      simp [Q_lin]
    simp [mul_apply_eq_comp, h1, h2]
  refine ⟨n₁, n₂, hn, P, Q, J, N, hP_unit, hQ_unit, hN_nilp, ?_, ?_⟩
  · calc
      P * E * Q = L_std * (M * Q) := by simp [P, M, Matrix.mul_assoc]
      _ = LinearMap.toMatrix std std
          (Q_lin.symm.toLinearMap * (L_lin * φ) * Q_lin.toLinearMap) := by
        rw [hM_std]
        simp only [Q, L_std, ← LinearMap.toMatrix_mul, Module.End.mul_eq_comp, LinearMap.comp_assoc]
      _ = LinearMap.toMatrix b b (L_lin * φ) := htoMat_conj (L_lin * φ)
      _ = blockMatrix hn 1 0 0 N := by
        rw [hPEQ_lin, hconj_block, LinearMap.toMatrix_one]
  · calc
      P * A * Q = L_std * ((R * A) * Q) := by simp [P, Matrix.mul_assoc]
      _ = LinearMap.toMatrix std std
          (Q_lin.symm.toLinearMap * (L_lin * (lam • φ - 1)) * Q_lin.toLinearMap) := by
        rw [hRA_std]
        simp only [Q, L_std, ← LinearMap.toMatrix_mul, Module.End.mul_eq_comp, LinearMap.comp_assoc]
      _ = LinearMap.toMatrix b b (L_lin * (lam • φ - 1)) := htoMat_conj (L_lin * (lam • φ - 1))
      _ = blockMatrix hn J 0 0 1 := by
        rw [hPAQ_lin, hconj_block, LinearMap.toMatrix_one]

end Weierstrass

end Papers.arxiv_2307_03092
