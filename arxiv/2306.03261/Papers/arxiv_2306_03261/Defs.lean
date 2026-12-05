module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiyu Tan, "On Lagrange multipliers of
   constrained optimization in Hilbert spaces", arXiv:2306.03261,
   https://arxiv.org/abs/2306.03261. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual

/-!
# Core Definitions for Constrained Optimization and KKT Multipliers in Hilbert Spaces

Shared definitions, optimality predicates, tangent/linearizing/normal cones, quotient multiplier
spaces, and classical augmented Lagrangian method predicates for constrained optimization in real
Hilbert spaces.

## Main declarations

- `Papers.arxiv_2306_03261.IsStronglyConvexGrad`: strong monotonicity of the Fréchet gradient.
- `Papers.arxiv_2306_03261.IsModelGlobalMinimizer`: global minimizer of `min θ(u)` s.t. `Su ∈ K`.
- `Papers.arxiv_2306_03261.IsWeakAsymptoticKKT`: weak form asymptotic KKT (W-AKKT) system.
- `Papers.arxiv_2306_03261.IsEssentialLagrangeMultiplier`: essential Lagrange multiplier in
  `closure (range S)`.
- `Papers.arxiv_2306_03261.IsProperLagrangeMultiplier`: classical KKT proper Lagrange multiplier.
- `Papers.arxiv_2306_03261.seqTangentCone`, `weakSeqTangentCone`, `linearizingCone`,
  `closedLinearizingCone`: tangent and linearizing cones (with `Optimization.polarCone`).
- `Papers.arxiv_2306_03261.IsSurrogateModel`, `IsGuignardCondition`: linearized quadratic
  surrogate model and Guignard constraint qualification.
- `Papers.arxiv_2306_03261.IsALMIterateSeq`: classical augmented Lagrangian method iterate
  sequences.

## Source correspondence

- `KKT_Tan.tex` (`arXiv:2306.03261v2`): equations `eq:sm_g`, `eq:theta_sc`, `eq:w-akkt`,
  `def:elm` (`eq:elm`), `def:plm` (`eq:plm`), `eq:GO`, `eq:FS`, `eq:LC`, `eq:dual_cone`, `eq:sm`,
  `def:sm`, `eq:GCQ`, `eq:LM_iff1`, `eq:LM_iff2`, `eq:RCQ`, `eq:ALM` (and `quotientNormalCone`
  from commented-out Section 3.2 material).
-/

namespace Papers.arxiv_2306_03261

open Filter Topology InnerProductSpace Set

public section

noncomputable section

section SingleHilbertDefs

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]

/-- Strong monotonicity of the Fréchet gradient of `θ : U → ℝ` with modulus `c₀`, i.e.,
`c₀ ‖u - v‖² ≤ ⟪u - v, ∇θ(u) - ∇θ(v)⟫` for all `u, v : U`. -/
def IsStronglyConvexGrad (c₀ : ℝ) (θ : U → ℝ) : Prop :=
  ∀ u v : U, c₀ * ‖u - v‖ ^ 2 ≤ ⟪u - v, gradient θ u - gradient θ v⟫_ℝ

theorem isStronglyConvexGrad_def (c₀ : ℝ) (θ : U → ℝ) :
    IsStronglyConvexGrad c₀ θ =
      ∀ u v : U, c₀ * ‖u - v‖ ^ 2 ≤ ⟪u - v, gradient θ u - gradient θ v⟫_ℝ := by
  rfl

@[simp]
theorem isStronglyConvexGrad_iff {c₀ : ℝ} {θ : U → ℝ} :
    IsStronglyConvexGrad c₀ θ ↔
      ∀ u v : U, c₀ * ‖u - v‖ ^ 2 ≤ ⟪u - v, gradient θ u - gradient θ v⟫_ℝ := by
  rfl

/-- Quadratic linearized objective `f(uStar) + ⟪∇f(uStar), u - uStar⟫ + (c / 2) ‖u - uStar‖²`
of the surrogate problem. -/
def surrogateObjective (f : U → ℝ) (uStar : U) (c : ℝ) (u : U) : ℝ :=
  f uStar + ⟪gradient f uStar, u - uStar⟫_ℝ + (c / 2) * ‖u - uStar‖ ^ 2

theorem surrogateObjective_def (f : U → ℝ) (uStar : U) (c : ℝ) :
    surrogateObjective f uStar c =
      fun u ↦ f uStar + ⟪gradient f uStar, u - uStar⟫_ℝ + (c / 2) * ‖u - uStar‖ ^ 2 := by
  rfl

@[simp]
theorem surrogateObjective_apply (f : U → ℝ) (uStar : U) (c : ℝ) (u : U) :
    surrogateObjective f uStar c u =
      f uStar + ⟪gradient f uStar, u - uStar⟫_ℝ + (c / 2) * ‖u - uStar‖ ^ 2 := by
  rfl

end SingleHilbertDefs

section GradientMultiplierDefs

variable {U X : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- Global optimality of `uStar` for the model problem `min θ(u)` subject to `S u ∈ K`. -/
def IsModelGlobalMinimizer (θ : U → ℝ) (S : U →L[ℝ] X) (K : Set X) (uStar : U) : Prop :=
  S uStar ∈ K ∧ ∀ u : U, S u ∈ K → θ uStar ≤ θ u

omit [CompleteSpace U] in
theorem isModelGlobalMinimizer_def (θ : U → ℝ) (S : U →L[ℝ] X) (K : Set X) (uStar : U) :
    IsModelGlobalMinimizer θ S K uStar = (S uStar ∈ K ∧ ∀ u : U, S u ∈ K → θ uStar ≤ θ u) := by
  rfl

omit [CompleteSpace U] in
@[simp]
theorem isModelGlobalMinimizer_iff {θ : U → ℝ} {S : U →L[ℝ] X} {K : Set X} {uStar : U} :
    IsModelGlobalMinimizer θ S K uStar ↔ S uStar ∈ K ∧ ∀ u : U, S u ∈ K → θ uStar ≤ θ u := by
  rfl

/-- Weak form asymptotic Karush-Kuhn-Tucker (W-AKKT) system at `uStar` with multiplier sequence
`lam : ℕ → X`: `lim_{k → ∞} ⟪lam k, S v⟫ = -⟪∇θ(uStar), v⟫` for all `v : U`, and
`limsup_{k → ∞} ⟪lam k, ζ - S uStar⟫ ≤ 0` (in `EReal`, equivalent to `-limsup ≥ 0`) for all
`ζ ∈ K`. -/
def IsWeakAsymptoticKKT (θ : U → ℝ) (S : U →L[ℝ] X) (K : Set X) (uStar : U)
    (lam : ℕ → X) : Prop :=
  (∀ v : U, Tendsto (fun k ↦ ⟪lam k, S v⟫_ℝ) atTop (𝓝 (-⟪gradient θ uStar, v⟫_ℝ))) ∧
    (∀ ζ ∈ K, Filter.limsup (fun k ↦ ((⟪lam k, ζ - S uStar⟫_ℝ : ℝ) : EReal)) atTop ≤ 0)

theorem isWeakAsymptoticKKT_def (θ : U → ℝ) (S : U →L[ℝ] X) (K : Set X) (uStar : U)
    (lam : ℕ → X) :
    IsWeakAsymptoticKKT θ S K uStar lam =
      ((∀ v : U, Tendsto (fun k ↦ ⟪lam k, S v⟫_ℝ) atTop (𝓝 (-⟪gradient θ uStar, v⟫_ℝ))) ∧
        (∀ ζ ∈ K, Filter.limsup (fun k ↦ ((⟪lam k, ζ - S uStar⟫_ℝ : ℝ) : EReal)) atTop ≤ 0)) := by
  rfl

@[simp]
theorem isWeakAsymptoticKKT_iff {θ : U → ℝ} {S : U →L[ℝ] X} {K : Set X} {uStar : U}
    {lam : ℕ → X} :
    IsWeakAsymptoticKKT θ S K uStar lam ↔
      (∀ v : U, Tendsto (fun k ↦ ⟪lam k, S v⟫_ℝ) atTop (𝓝 (-⟪gradient θ uStar, v⟫_ℝ))) ∧
        (∀ ζ ∈ K, Filter.limsup (fun k ↦ ((⟪lam k, ζ - S uStar⟫_ℝ : ℝ) : EReal)) atTop ≤ 0) := by
  rfl

/-- Essential Lagrange multiplier `lamStar ∈ closure (range S)` of the model problem at `uStar`. -/
def IsEssentialLagrangeMultiplier (θ : U → ℝ) (S : U →L[ℝ] X) (K : Set X) (uStar : U)
    (lamStar : X) : Prop :=
  lamStar ∈ S.range.topologicalClosure ∧
    (∀ v : U, ⟪gradient θ uStar, v⟫_ℝ + ⟪lamStar, S v⟫_ℝ = 0) ∧
    (∀ ζ ∈ closure (K ∩ (S.range : Set X)), 0 ≤ -⟪lamStar, ζ - S uStar⟫_ℝ)

theorem isEssentialLagrangeMultiplier_def (θ : U → ℝ) (S : U →L[ℝ] X) (K : Set X) (uStar : U)
    (lamStar : X) :
    IsEssentialLagrangeMultiplier θ S K uStar lamStar =
      (lamStar ∈ S.range.topologicalClosure ∧
        (∀ v : U, ⟪gradient θ uStar, v⟫_ℝ + ⟪lamStar, S v⟫_ℝ = 0) ∧
        (∀ ζ ∈ closure (K ∩ (S.range : Set X)), 0 ≤ -⟪lamStar, ζ - S uStar⟫_ℝ)) := by
  rfl

@[simp]
theorem isEssentialLagrangeMultiplier_iff {θ : U → ℝ} {S : U →L[ℝ] X} {K : Set X} {uStar : U}
    {lamStar : X} :
    IsEssentialLagrangeMultiplier θ S K uStar lamStar ↔
      lamStar ∈ S.range.topologicalClosure ∧
        (∀ v : U, ⟪gradient θ uStar, v⟫_ℝ + ⟪lamStar, S v⟫_ℝ = 0) ∧
        (∀ ζ ∈ closure (K ∩ (S.range : Set X)), 0 ≤ -⟪lamStar, ζ - S uStar⟫_ℝ) := by
  rfl

/-- Proper Lagrange multiplier `lamBar : X` satisfying the classical KKT system of the model
problem at `uStar`. -/
def IsProperLagrangeMultiplier (θ : U → ℝ) (S : U →L[ℝ] X) (K : Set X) (uStar : U)
    (lamBar : X) : Prop :=
  (∀ v : U, ⟪gradient θ uStar, v⟫_ℝ + ⟪lamBar, S v⟫_ℝ = 0) ∧
    (∀ ζ ∈ K, 0 ≤ -⟪lamBar, ζ - S uStar⟫_ℝ)

theorem isProperLagrangeMultiplier_def (θ : U → ℝ) (S : U →L[ℝ] X) (K : Set X) (uStar : U)
    (lamBar : X) :
    IsProperLagrangeMultiplier θ S K uStar lamBar =
      ((∀ v : U, ⟪gradient θ uStar, v⟫_ℝ + ⟪lamBar, S v⟫_ℝ = 0) ∧
        (∀ ζ ∈ K, 0 ≤ -⟪lamBar, ζ - S uStar⟫_ℝ)) := by
  rfl

@[simp]
theorem isProperLagrangeMultiplier_iff {θ : U → ℝ} {S : U →L[ℝ] X} {K : Set X} {uStar : U}
    {lamBar : X} :
    IsProperLagrangeMultiplier θ S K uStar lamBar ↔
      (∀ v : U, ⟪gradient θ uStar, v⟫_ℝ + ⟪lamBar, S v⟫_ℝ = 0) ∧
        (∀ ζ ∈ K, 0 ≤ -⟪lamBar, ζ - S uStar⟫_ℝ) := by
  rfl

/-- Shifted constraint set `K - G(uStar) + G'(uStar) uStar` of the surrogate problem. -/
def surrogateSet (G : U → X) (K : Set X) (uStar : U) : Set X :=
  (fun ζ ↦ ζ - G uStar + fderiv ℝ G uStar uStar) '' K

omit [CompleteSpace U] in
theorem surrogateSet_def (G : U → X) (K : Set X) (uStar : U) :
    surrogateSet G K uStar = (fun ζ ↦ ζ - G uStar + fderiv ℝ G uStar uStar) '' K := by
  rfl

omit [CompleteSpace U] in
@[simp]
theorem mem_surrogateSet_iff {G : U → X} {K : Set X} {uStar : U} {ζ : X} :
    ζ ∈ surrogateSet G K uStar ↔ ∃ k ∈ K, k - G uStar + fderiv ℝ G uStar uStar = ζ := by
  simp [surrogateSet]

/-- Classical KKT system for the general nonlinear optimization problem `min f(u)` s.t.
`G(u) ∈ K` at `uStar` with multiplier `lamBar`. -/
def IsGeneralKKT (f : U → ℝ) (G : U → X) (K : Set X) (uStar : U) (lamBar : X) : Prop :=
  (∀ v : U, ⟪gradient f uStar, v⟫_ℝ + ⟪lamBar, fderiv ℝ G uStar v⟫_ℝ = 0) ∧
    (∀ ζ ∈ K, 0 ≤ -⟪lamBar, ζ - G uStar⟫_ℝ)

theorem isGeneralKKT_def (f : U → ℝ) (G : U → X) (K : Set X) (uStar : U) (lamBar : X) :
    IsGeneralKKT f G K uStar lamBar =
      ((∀ v : U, ⟪gradient f uStar, v⟫_ℝ + ⟪lamBar, fderiv ℝ G uStar v⟫_ℝ = 0) ∧
        (∀ ζ ∈ K, 0 ≤ -⟪lamBar, ζ - G uStar⟫_ℝ)) := by
  rfl

@[simp]
theorem isGeneralKKT_iff {f : U → ℝ} {G : U → X} {K : Set X} {uStar : U} {lamBar : X} :
    IsGeneralKKT f G K uStar lamBar ↔
      (∀ v : U, ⟪gradient f uStar, v⟫_ℝ + ⟪lamBar, fderiv ℝ G uStar v⟫_ℝ = 0) ∧
        (∀ ζ ∈ K, 0 ≤ -⟪lamBar, ζ - G uStar⟫_ℝ) := by
  rfl

/-- Predicate stating that the linearized quadratic problem with parameter `c` is a surrogate
model of `min f(u)` s.t. `G(u) ∈ K` at `uStar`, i.e., `uStar` is its global minimizer. -/
def IsSurrogateModel (f : U → ℝ) (G : U → X) (K : Set X) (uStar : U) (c : ℝ) : Prop :=
  IsModelGlobalMinimizer (surrogateObjective f uStar c) (fderiv ℝ G uStar)
    (surrogateSet G K uStar) uStar

theorem isSurrogateModel_def (f : U → ℝ) (G : U → X) (K : Set X) (uStar : U) (c : ℝ) :
    IsSurrogateModel f G K uStar c =
      IsModelGlobalMinimizer (surrogateObjective f uStar c) (fderiv ℝ G uStar)
        (surrogateSet G K uStar) uStar := by
  rfl

@[simp]
theorem isSurrogateModel_iff {f : U → ℝ} {G : U → X} {K : Set X} {uStar : U} {c : ℝ} :
    IsSurrogateModel f G K uStar c ↔
      IsModelGlobalMinimizer (surrogateObjective f uStar c) (fderiv ℝ G uStar)
        (surrogateSet G K uStar) uStar := by
  rfl

end GradientMultiplierDefs

section SingleInnerDefs

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- Normal cone `{λ ∈ X | ∀ ζ ∈ K, 0 ≤ -⟪λ, ζ - ζStar⟫}` to `K` at `ζStar` in the KKT sign
convention. -/
def normalConeAt (ζStar : X) (K : Set X) : Set X :=
  {lam : X | ∀ ζ ∈ K, 0 ≤ -⟪lam, ζ - ζStar⟫_ℝ}

theorem normalConeAt_def (ζStar : X) (K : Set X) :
    normalConeAt ζStar K = {lam : X | ∀ ζ ∈ K, 0 ≤ -⟪lam, ζ - ζStar⟫_ℝ} := by
  rfl

@[simp]
theorem mem_normalConeAt_iff {ζStar : X} {K : Set X} {lam : X} :
    lam ∈ normalConeAt ζStar K ↔ ∀ ζ ∈ K, 0 ≤ -⟪lam, ζ - ζStar⟫_ℝ := by
  rfl

/-- Kernel `{ζ ∈ X | ⟪f, ζ⟫ = 0}` of the Riesz linear functional associated with `f : X`. -/
def orthKer (f : X) : Submodule ℝ X :=
  LinearMap.ker (innerSL ℝ f).toLinearMap

theorem orthKer_def (f : X) :
    orthKer f = LinearMap.ker (innerSL ℝ f).toLinearMap := by
  rfl

@[simp]
theorem mem_orthKer_iff {f ζ : X} :
    ζ ∈ orthKer f ↔ ⟪f, ζ⟫_ℝ = 0 := by
  simp [orthKer]

/-- Closedness of `orthKer f` as a subset of `X`. -/
theorem isClosed_orthKer (f : X) : IsClosed (orthKer f : Set X) :=
  (innerSL ℝ f).isClosed_ker

/-- Subspace `X_Y = {f ∈ X | Y ⊆ Ker(f)}` of vectors orthogonal to `Y`. -/
def annihilatorSubspace (Y : Submodule ℝ X) : Submodule ℝ X where
  carrier := {f : X | ∀ ζ ∈ Y, ⟪f, ζ⟫_ℝ = 0}
  add_mem' {a b} ha hb ζ hζ := by
    change ⟪a + b, ζ⟫_ℝ = 0
    rw [inner_add_left, ha ζ hζ, hb ζ hζ, add_zero]
  zero_mem' ζ _ := by simp
  smul_mem' c a ha ζ hζ := by
    change ⟪c • a, ζ⟫_ℝ = 0
    rw [real_inner_smul_left, ha ζ hζ, mul_zero]

@[simp]
theorem mem_annihilatorSubspace_iff {Y : Submodule ℝ X} {f : X} :
    f ∈ annihilatorSubspace Y ↔ ∀ ζ ∈ Y, ⟪f, ζ⟫_ℝ = 0 := by
  rfl

/-- Equality of `annihilatorSubspace Y` with the orthogonal complement `Yᗮ`. -/
theorem annihilatorSubspace_eq_orthogonal (Y : Submodule ℝ X) :
    annihilatorSubspace Y = Yᗮ := by
  ext f
  simp [Submodule.mem_orthogonal, real_inner_comm]

/-- Quotient normal cone `N([ζStar], [K]) ⊆ StrongDual ℝ (X ⧸ Y)`. -/
def quotientNormalCone (Y : Submodule ℝ X) (ζStar : X) (K : Set X) :
    Set (StrongDual ℝ (X ⧸ Y)) :=
  {F : StrongDual ℝ (X ⧸ Y) | ∀ q ∈ Y.mkQ '' K, 0 ≤ -F (q - Y.mkQ ζStar)}

theorem quotientNormalCone_def (Y : Submodule ℝ X) (ζStar : X) (K : Set X) :
    quotientNormalCone Y ζStar K =
      {F : StrongDual ℝ (X ⧸ Y) | ∀ q ∈ Y.mkQ '' K, 0 ≤ -F (q - Y.mkQ ζStar)} := by
  rfl

@[simp]
theorem mem_quotientNormalCone_iff {Y : Submodule ℝ X} {ζStar : X} {K : Set X}
    {F : StrongDual ℝ (X ⧸ Y)} :
    F ∈ quotientNormalCone Y ζStar K ↔ ∀ q ∈ Y.mkQ '' K, 0 ≤ -F (q - Y.mkQ ζStar) := by
  rfl

/-- Conic hull `K_{K, ζStar} = {t • (ζ - ζStar) | t ≥ 0, ζ ∈ K}`. -/
def conicHullAt (K : Set X) (ζStar : X) : Set X :=
  {x : X | ∃ (t : ℝ) (ζ : X), 0 ≤ t ∧ ζ ∈ K ∧ x = t • (ζ - ζStar)}

theorem conicHullAt_def (K : Set X) (ζStar : X) :
    conicHullAt K ζStar = {x : X | ∃ (t : ℝ) (ζ : X), 0 ≤ t ∧ ζ ∈ K ∧ x = t • (ζ - ζStar)} := by
  rfl

@[simp]
theorem mem_conicHullAt_iff {K : Set X} {ζStar x : X} :
    x ∈ conicHullAt K ζStar ↔ ∃ (t : ℝ) (ζ : X), 0 ≤ t ∧ ζ ∈ K ∧ x = t • (ζ - ζStar) := by
  rfl

end SingleInnerDefs

section PrimalConesDefs

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

/-- Sequential tangent cone `T(M, uBar)` at `uBar`. -/
def seqTangentCone (M : Set U) (uBar : U) : Set U :=
  {v : U | ∃ (u : ℕ → U) (t : ℕ → ℝ),
    (∀ n, u n ∈ M) ∧ (∀ n, 0 < t n) ∧
    Tendsto u atTop (𝓝 uBar) ∧ Tendsto t atTop (𝓝 0) ∧
    Tendsto (fun n ↦ (t n)⁻¹ • (u n - uBar)) atTop (𝓝 v)}

theorem seqTangentCone_def (M : Set U) (uBar : U) :
    seqTangentCone M uBar =
      {v : U | ∃ (u : ℕ → U) (t : ℕ → ℝ),
        (∀ n, u n ∈ M) ∧ (∀ n, 0 < t n) ∧
        Tendsto u atTop (𝓝 uBar) ∧ Tendsto t atTop (𝓝 0) ∧
        Tendsto (fun n ↦ (t n)⁻¹ • (u n - uBar)) atTop (𝓝 v)} := by
  rfl

@[simp]
theorem mem_seqTangentCone_iff {M : Set U} {uBar v : U} :
    v ∈ seqTangentCone M uBar ↔
      ∃ (u : ℕ → U) (t : ℕ → ℝ),
        (∀ n, u n ∈ M) ∧ (∀ n, 0 < t n) ∧
        Tendsto u atTop (𝓝 uBar) ∧ Tendsto t atTop (𝓝 0) ∧
        Tendsto (fun n ↦ (t n)⁻¹ • (u n - uBar)) atTop (𝓝 v) := by
  rfl

/-- Weak sequential tangent cone `T_w(M, uBar)` at `uBar`. -/
def weakSeqTangentCone (M : Set U) (uBar : U) : Set U :=
  {v : U | ∃ (u : ℕ → U) (t : ℕ → ℝ),
    (∀ n, u n ∈ M) ∧ (∀ n, 0 < t n) ∧
    Tendsto u atTop (𝓝 uBar) ∧ Tendsto t atTop (𝓝 0) ∧
    ∀ w : U, Tendsto (fun n ↦ ⟪(t n)⁻¹ • (u n - uBar), w⟫_ℝ) atTop (𝓝 ⟪v, w⟫_ℝ)}

theorem weakSeqTangentCone_def (M : Set U) (uBar : U) :
    weakSeqTangentCone M uBar =
      {v : U | ∃ (u : ℕ → U) (t : ℕ → ℝ),
        (∀ n, u n ∈ M) ∧ (∀ n, 0 < t n) ∧
        Tendsto u atTop (𝓝 uBar) ∧ Tendsto t atTop (𝓝 0) ∧
        ∀ w : U, Tendsto (fun n ↦ ⟪(t n)⁻¹ • (u n - uBar), w⟫_ℝ) atTop (𝓝 ⟪v, w⟫_ℝ)} := by
  rfl

@[simp]
theorem mem_weakSeqTangentCone_iff {M : Set U} {uBar v : U} :
    v ∈ weakSeqTangentCone M uBar ↔
      ∃ (u : ℕ → U) (t : ℕ → ℝ),
        (∀ n, u n ∈ M) ∧ (∀ n, 0 < t n) ∧
        Tendsto u atTop (𝓝 uBar) ∧ Tendsto t atTop (𝓝 0) ∧
        ∀ w : U, Tendsto (fun n ↦ ⟪(t n)⁻¹ • (u n - uBar), w⟫_ℝ) atTop (𝓝 ⟪v, w⟫_ℝ) := by
  rfl

/-- Family `F(uStar)` of Fréchet differentiable objective functions on `U` having a local
constrained minimizer on `M` at `uStar`. -/
def localMinObjectives (M : Set U) (uStar : U) : Set (U → ℝ) :=
  {f : U → ℝ | Differentiable ℝ f ∧ IsLocalMinOn f M uStar}

theorem localMinObjectives_def (M : Set U) (uStar : U) :
    localMinObjectives M uStar = {f : U → ℝ | Differentiable ℝ f ∧ IsLocalMinOn f M uStar} := by
  rfl

@[simp]
theorem mem_localMinObjectives_iff {M : Set U} {uStar : U} {f : U → ℝ} :
    f ∈ localMinObjectives M uStar ↔ Differentiable ℝ f ∧ IsLocalMinOn f M uStar := by
  rfl

end PrimalConesDefs

section TwoInnerSpacesDefs

variable {U X : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- Feasible set `{u : U | S u ∈ K}` of the constrained model problem `min θ(u)` s.t. `S u ∈ K`. -/
def modelFeasibleSet (S : U →L[ℝ] X) (K : Set X) : Set U :=
  S ⁻¹' K

theorem modelFeasibleSet_def (S : U →L[ℝ] X) (K : Set X) :
    modelFeasibleSet S K = S ⁻¹' K := by
  rfl

@[simp]
theorem mem_modelFeasibleSet_iff {S : U →L[ℝ] X} {K : Set X} {u : U} :
    u ∈ modelFeasibleSet S K ↔ S u ∈ K := by
  rfl

/-- Compatibility condition `Ker(lamTilde) ∩ closure(R(S)) = Ker(lamStar) ∩ closure(R(S))`. -/
def IsCompatibleMultiplier (S : U →L[ℝ] X) (lamStar lamTilde : X) : Prop :=
  orthKer lamTilde ⊓ S.range.topologicalClosure = orthKer lamStar ⊓ S.range.topologicalClosure

theorem isCompatibleMultiplier_def (S : U →L[ℝ] X) (lamStar lamTilde : X) :
    IsCompatibleMultiplier S lamStar lamTilde =
      (orthKer lamTilde ⊓ S.range.topologicalClosure =
        orthKer lamStar ⊓ S.range.topologicalClosure) := by
  rfl

@[simp]
theorem isCompatibleMultiplier_iff {S : U →L[ℝ] X} {lamStar lamTilde : X} :
    IsCompatibleMultiplier S lamStar lamTilde ↔
      orthKer lamTilde ⊓ S.range.topologicalClosure =
        orthKer lamStar ⊓ S.range.topologicalClosure := by
  rfl

/-- Consistency condition `ζ₀ ∈ closure(R(S))`, `⟪lamTilde, ζ₀⟫ > 0`, and `⟪lamStar, ζ₀⟫ > 0`. -/
def IsConsistentMultiplier (S : U →L[ℝ] X) (lamStar lamTilde ζ₀ : X) : Prop :=
  ζ₀ ∈ S.range.topologicalClosure ∧ 0 < ⟪lamTilde, ζ₀⟫_ℝ ∧ 0 < ⟪lamStar, ζ₀⟫_ℝ

theorem isConsistentMultiplier_def (S : U →L[ℝ] X) (lamStar lamTilde ζ₀ : X) :
    IsConsistentMultiplier S lamStar lamTilde ζ₀ =
      (ζ₀ ∈ S.range.topologicalClosure ∧ 0 < ⟪lamTilde, ζ₀⟫_ℝ ∧ 0 < ⟪lamStar, ζ₀⟫_ℝ) := by
  rfl

@[simp]
theorem isConsistentMultiplier_iff {S : U →L[ℝ] X} {lamStar lamTilde ζ₀ : X} :
    IsConsistentMultiplier S lamStar lamTilde ζ₀ ↔
      ζ₀ ∈ S.range.topologicalClosure ∧ 0 < ⟪lamTilde, ζ₀⟫_ℝ ∧ 0 < ⟪lamStar, ζ₀⟫_ℝ := by
  rfl

/-- Closed subspace `Y = Ker(lamStar) ∩ closure(R(S))` used for the quotient space `X ⧸ Y`. -/
def elmSubspace (S : U →L[ℝ] X) (lamStar : X) : Submodule ℝ X :=
  orthKer lamStar ⊓ S.range.topologicalClosure

theorem elmSubspace_def (S : U →L[ℝ] X) (lamStar : X) :
    elmSubspace S lamStar = orthKer lamStar ⊓ S.range.topologicalClosure := by
  rfl

@[simp]
theorem mem_elmSubspace_iff {S : U →L[ℝ] X} {lamStar ζ : X} :
    ζ ∈ elmSubspace S lamStar ↔ ⟪lamStar, ζ⟫_ℝ = 0 ∧ ζ ∈ S.range.topologicalClosure := by
  simp [elmSubspace]

/-- Closedness of `elmSubspace S lamStar` in `X`. -/
theorem isClosed_elmSubspace (S : U →L[ℝ] X) (lamStar : X) :
    IsClosed (elmSubspace S lamStar : Set X) :=
  (isClosed_orthKer lamStar).inter S.range.isClosed_topologicalClosure

/-- Linearizing cone `L(K, uBar) = {t • v | t > 0, G(uBar) + G'(uBar) v ∈ K}`. -/
def linearizingCone (G : U → X) (K : Set X) (uBar : U) : Set U :=
  {w : U | ∃ (t : ℝ) (v : U), 0 < t ∧ G uBar + fderiv ℝ G uBar v ∈ K ∧ w = t • v}

theorem linearizingCone_def (G : U → X) (K : Set X) (uBar : U) :
    linearizingCone G K uBar =
      {w : U | ∃ (t : ℝ) (v : U), 0 < t ∧ G uBar + fderiv ℝ G uBar v ∈ K ∧ w = t • v} := by
  rfl

@[simp]
theorem mem_linearizingCone_iff {G : U → X} {K : Set X} {uBar w : U} :
    w ∈ linearizingCone G K uBar ↔
      ∃ (t : ℝ) (v : U), 0 < t ∧ G uBar + fderiv ℝ G uBar v ∈ K ∧ w = t • v := by
  rfl

/-- Closed-target linearizing cone `{v : U | G'(uBar) v ∈ closure(cone(K - G(uBar)))}` used in
classical Banach-space Guignard constraint qualifications. -/
def closedLinearizingCone (G : U → X) (K : Set X) (uBar : U) : Set U :=
  {v : U | fderiv ℝ G uBar v ∈
    closure {z : X | ∃ (t : ℝ) (ζ : X), 0 < t ∧ ζ ∈ K ∧ z = t • (ζ - G uBar)}}

theorem closedLinearizingCone_def (G : U → X) (K : Set X) (uBar : U) :
    closedLinearizingCone G K uBar =
      {v : U | fderiv ℝ G uBar v ∈
        closure {z : X | ∃ (t : ℝ) (ζ : X), 0 < t ∧ ζ ∈ K ∧ z = t • (ζ - G uBar)}} := by
  rfl

@[simp]
theorem mem_closedLinearizingCone_iff {G : U → X} {K : Set X} {uBar v : U} :
    v ∈ closedLinearizingCone G K uBar ↔
      fderiv ℝ G uBar v ∈
        closure {z : X | ∃ (t : ℝ) (ζ : X), 0 < t ∧ ζ ∈ K ∧ z = t • (ζ - G uBar)} := by
  rfl

/-- Guignard constraint qualification `T_w(M, uStar)° = L(K, uStar)°` as written in the paper. -/
def IsGuignardCondition (G : U → X) (K : Set X) (uStar : U) : Prop :=
  Optimization.polarCone (weakSeqTangentCone (G ⁻¹' K) uStar) =
    Optimization.polarCone (linearizingCone G K uStar)

theorem isGuignardCondition_def (G : U → X) (K : Set X) (uStar : U) :
    IsGuignardCondition G K uStar =
      (Optimization.polarCone (weakSeqTangentCone (G ⁻¹' K) uStar) =
        Optimization.polarCone (linearizingCone G K uStar)) := by
  rfl

@[simp]
theorem isGuignardCondition_iff {G : U → X} {K : Set X} {uStar : U} :
    IsGuignardCondition G K uStar ↔
      Optimization.polarCone (weakSeqTangentCone (G ⁻¹' K) uStar) =
        Optimization.polarCone (linearizingCone G K uStar) := by
  rfl

/-- Convex cone `C(S, ζStar, K) = {S v + t • (ζ - ζStar) | v : U, t ≥ 0, ζ ∈ K}`. -/
def robinsonCone (S : U →L[ℝ] X) (ζStar : X) (K : Set X) : Set X :=
  {x : X | ∃ (v : U) (t : ℝ) (ζ : X), 0 ≤ t ∧ ζ ∈ K ∧ x = S v + t • (ζ - ζStar)}

theorem robinsonCone_def (S : U →L[ℝ] X) (ζStar : X) (K : Set X) :
    robinsonCone S ζStar K =
      {x : X | ∃ (v : U) (t : ℝ) (ζ : X), 0 ≤ t ∧ ζ ∈ K ∧ x = S v + t • (ζ - ζStar)} := by
  rfl

@[simp]
theorem mem_robinsonCone_iff {S : U →L[ℝ] X} {ζStar : X} {K : Set X} {x : X} :
    x ∈ robinsonCone S ζStar K ↔
      ∃ (v : U) (t : ℝ) (ζ : X), 0 ≤ t ∧ ζ ∈ K ∧ x = S v + t • (ζ - ζStar) := by
  rfl

/-- Robinson's constraint qualification `range S - K_{K, ζStar} = X`. -/
def IsRobinsonCondition (S : U →L[ℝ] X) (ζStar : X) (K : Set X) : Prop :=
  {x : X | ∃ (v : U) (y : X), y ∈ conicHullAt K ζStar ∧ x = S v - y} = Set.univ

theorem isRobinsonCondition_def (S : U →L[ℝ] X) (ζStar : X) (K : Set X) :
    IsRobinsonCondition S ζStar K =
      ({x : X | ∃ (v : U) (y : X), y ∈ conicHullAt K ζStar ∧ x = S v - y} = Set.univ) := by
  rfl

@[simp]
theorem isRobinsonCondition_iff {S : U →L[ℝ] X} {ζStar : X} {K : Set X} :
    IsRobinsonCondition S ζStar K ↔
      ∀ x : X, ∃ (v : U) (t : ℝ) (ζ : X), 0 ≤ t ∧ ζ ∈ K ∧ x = S v - t • (ζ - ζStar) := by
  simp only [IsRobinsonCondition, Set.ext_iff, Set.mem_ofPred, Set.mem_univ, iff_true,
    mem_conicHullAt_iff]
  constructor
  · intro h x
    obtain ⟨v, y, ⟨t, ζ, ht, hζ, rfl⟩, rfl⟩ := h x
    exact ⟨v, t, ζ, ht, hζ, rfl⟩
  · intro h x
    obtain ⟨v, t, ζ, ht, hζ, rfl⟩ := h x
    exact ⟨v, t • (ζ - ζStar), ⟨t, ζ, ht, hζ, rfl⟩, rfl⟩

/-- Finite-valued part `θ(u) + ⟪lam, S u - ζ⟫ + (β / 2) ‖S u - ζ‖²` of the augmented Lagrangian
functional `L_β(u, ζ; lam)` for `ζ ∈ K`. -/
def almObjective (θ : U → ℝ) (S : U →L[ℝ] X) (β : ℝ) (lam : X) (u : U) (ζ : X) : ℝ :=
  θ u + ⟪lam, S u - ζ⟫_ℝ + (β / 2) * ‖S u - ζ‖ ^ 2

theorem almObjective_def (θ : U → ℝ) (S : U →L[ℝ] X) (β : ℝ) (lam : X) :
    almObjective θ S β lam = fun u ζ ↦ θ u + ⟪lam, S u - ζ⟫_ℝ + (β / 2) * ‖S u - ζ‖ ^ 2 := by
  rfl

@[simp]
theorem almObjective_apply (θ : U → ℝ) (S : U →L[ℝ] X) (β : ℝ) (lam : X) (u : U) (ζ : X) :
    almObjective θ S β lam u ζ = θ u + ⟪lam, S u - ζ⟫_ℝ + (β / 2) * ‖S u - ζ‖ ^ 2 := by
  rfl

/-- Global optimality of `(uNext, ζNext)` with `ζNext ∈ K` for the classical ALM subproblem
`min_{(u, ζ) ∈ U × K} L_β(u, ζ; lam)`. -/
def IsALMSubproblemMinimizer (θ : U → ℝ) (S : U →L[ℝ] X) (K : Set X) (β : ℝ) (lam : X)
    (uNext : U) (ζNext : X) : Prop :=
  ζNext ∈ K ∧ ∀ (u : U) (ζ : X), ζ ∈ K →
    almObjective θ S β lam uNext ζNext ≤ almObjective θ S β lam u ζ

theorem isALMSubproblemMinimizer_def (θ : U → ℝ) (S : U →L[ℝ] X) (K : Set X) (β : ℝ) (lam : X)
    (uNext : U) (ζNext : X) :
    IsALMSubproblemMinimizer θ S K β lam uNext ζNext =
      (ζNext ∈ K ∧ ∀ (u : U) (ζ : X), ζ ∈ K →
        almObjective θ S β lam uNext ζNext ≤ almObjective θ S β lam u ζ) := by
  rfl

@[simp]
theorem isALMSubproblemMinimizer_iff {θ : U → ℝ} {S : U →L[ℝ] X} {K : Set X} {β : ℝ} {lam : X}
    {uNext : U} {ζNext : X} :
    IsALMSubproblemMinimizer θ S K β lam uNext ζNext ↔
      ζNext ∈ K ∧ ∀ (u : U) (ζ : X), ζ ∈ K →
        almObjective θ S β lam uNext ζNext ≤ almObjective θ S β lam u ζ := by
  rfl

/-- Sequence `(uSeq, ζSeq, lamSeq)` generated by the classical augmented Lagrangian method: for
each step `k`, `(uSeq (k + 1), ζSeq (k + 1))` minimizes `L_β(·, ·; lamSeq k)` over `U × K` and
`lamSeq (k + 1) = lamSeq k + β • (S (uSeq (k + 1)) - ζSeq (k + 1))`. -/
def IsALMIterateSeq (θ : U → ℝ) (S : U →L[ℝ] X) (K : Set X) (β : ℝ)
    (uSeq : ℕ → U) (ζSeq : ℕ → X) (lamSeq : ℕ → X) : Prop :=
  ∀ k : ℕ,
    IsALMSubproblemMinimizer θ S K β (lamSeq k) (uSeq (k + 1)) (ζSeq (k + 1)) ∧
      lamSeq (k + 1) = lamSeq k + β • (S (uSeq (k + 1)) - ζSeq (k + 1))

theorem isALMIterateSeq_def (θ : U → ℝ) (S : U →L[ℝ] X) (K : Set X) (β : ℝ)
    (uSeq : ℕ → U) (ζSeq : ℕ → X) (lamSeq : ℕ → X) :
    IsALMIterateSeq θ S K β uSeq ζSeq lamSeq =
      ∀ k : ℕ,
        IsALMSubproblemMinimizer θ S K β (lamSeq k) (uSeq (k + 1)) (ζSeq (k + 1)) ∧
          lamSeq (k + 1) = lamSeq k + β • (S (uSeq (k + 1)) - ζSeq (k + 1)) := by
  rfl

@[simp]
theorem isALMIterateSeq_iff {θ : U → ℝ} {S : U →L[ℝ] X} {K : Set X} {β : ℝ}
    {uSeq : ℕ → U} {ζSeq : ℕ → X} {lamSeq : ℕ → X} :
    IsALMIterateSeq θ S K β uSeq ζSeq lamSeq ↔
      ∀ k : ℕ,
        IsALMSubproblemMinimizer θ S K β (lamSeq k) (uSeq (k + 1)) (ζSeq (k + 1)) ∧
          lamSeq (k + 1) = lamSeq k + β • (S (uSeq (k + 1)) - ζSeq (k + 1)) := by
  rfl

end TwoInnerSpacesDefs

end

end

end Papers.arxiv_2306_03261
