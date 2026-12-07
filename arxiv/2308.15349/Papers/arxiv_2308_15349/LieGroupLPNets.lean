module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher Eldred, François Gay-Balmaz,
   Sofiia Huraka, Vakhtang Putkaradze, "Lie-Poisson Neural Networks (LPNets): Data-Based
   Computing of Hamiltonian Systems with Symmetries", arXiv:2308.15349 (v1),
   https://arxiv.org/abs/2308.15349v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Papers.arxiv_2308_15349.LieGroupOperators
public import Papers.arxiv_2308_15349.RigidBody

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.LinearAlgebra.Matrix.DotProduct

/-!
# Lie-Group LPNets: Multi-Axis Composition, Casimir Projection, and Local Completeness

Formalization of the Lie-group LPNet construction, local Casimir-surface completeness, Casimir
gradient Gram projection, and learned neural-network rollout of Section 4 (`Main_Elsarticle.tex`
lines 686–744, Eqs. 24–27, and Remark 4.1) of Eldred, Gay-Balmaz, Huraka, and Putkaradze,
*Lie-Poisson Neural Networks (LPNets): Data-Based Computing of Hamiltonian Systems with Symmetries*
(`arXiv:2308.15349v1`), under standard Lean axioms.

## Main declarations

- `lpCoordTransform`, `bijective_lpCoordTransform`, `lpCoordTransform_step_tradeoff`,
  `isPoissonMap_lpCoordTransform`, `lpCoordTransform_conserves_casimir`,
  `lieDualCoordCLE_lpCoordTransform_eq_rightCoadjoint`.
- `lpComposedTransform`, `lpComposedTransform_single`, `lpComposedTransform_fin_three`,
  `lpComposedInverseTransform`, `bijective_lpComposedTransform`,
  `isPoissonMap_lpComposedTransform`, `lpComposedTransform_conserves_casimir`,
  `lpComposedGroupElem`, `lieDualCoordCLE_lpComposedTransform_eq_rightCoadjoint`,
  `lieDualCoordCLE_lpComposedTransform_mem_rightCoadjointOrbit`,
  `lpComposedTransform_of_isLieAbelian`, `so3_lpCoordTransform_noncomm`.
- `casimirGramMatrix`, `isUnit_det_casimirGramMatrix`, `lpCasimirProjCoeffs`, `lpCasimirProject`,
  `lpCasimirProject_dotProduct_grad_eq_zero`, `lpCasimirProjCoeffs_unique`,
  `lpCasimirProject_idem`, `lpCasimirProject_add_sum_smul_grad`,
  `lpDualOperatorMatrix_mulVec_lpCasimirProject`.
- `lpComposedLinearDeriv`, `hasStrictFDerivAt_lpComposedTransform_zero`,
  `exists_lpComposedTransform_eq_on_casimir_nhd`, `se3_exceptional_casimir_not_reachable`.
- `lpPointwiseLoss`, `lpPointwiseLoss_nonneg`, `lpPointwiseLoss_eq_zero_iff`, `lpNetStep`,
  `lpNetTrajectory`, `lpNetTrajectory_conserves_casimir`,
  `lieDualCoordCLE_lpNetTrajectory_mem_rightCoadjointOrbit`.

## Source correspondence

- `Main_Elsarticle.tex` (`arXiv:2308.15349v1`, lines 686–744):
  Section 4, Remark 4.1 (`Main_Elsarticle.tex:648`), Eqs. (24)–(27)
  (`Main_Elsarticle.tex:700-727`).

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2308_15349

open PaperLib PaperLib.Dynamics Dynamics Filter Function Manifold Matrix Module Set TauCeti
open scoped ContDiff Manifold Matrix Topology

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

/-! ### 1. Coordinate-Axis Building Blocks `𝕋_a(t, s)` -/

section CoordinateBlocks
variable {n : ℕ} {L : Type*} [LieRing L] [LieAlgebra ℝ L]

/-- Single-coordinate LPNet building block `𝕋_a(t, s) μ₀ = 𝕋(t, s e_a) μ₀` along basis axis `a`. -/
def lpCoordTransform (b : Module.Basis (Fin n) ℝ L) (a : Fin n) (t s : ℝ)
    (μ₀ : Fin n → ℝ) : Fin n → ℝ :=
  lpTransform b t (Pi.single a s) μ₀
theorem lpCoordTransform_def (b : Module.Basis (Fin n) ℝ L) (a : Fin n) (t s : ℝ) :
    lpCoordTransform b a t s = lpTransform b t (Pi.single a s) := by rfl
@[simp, grind =] theorem lpCoordTransform_apply (b : Module.Basis (Fin n) ℝ L) (a : Fin n)
    (t s : ℝ) (μ₀ : Fin n → ℝ) :
    lpCoordTransform b a t s μ₀ = lpTransform b t (Pi.single a s) μ₀ := by rfl

/-- Exponential-matrix representation `𝕋_a(t, s) μ₀ = exp((t * s) • 𝕄(e_a)) *ᵥ μ₀`. -/
theorem lpCoordTransform_eq_exp_mulVec (b : Module.Basis (Fin n) ℝ L) (a : Fin n) (t s : ℝ)
    (μ₀ : Fin n → ℝ) : lpCoordTransform b a t s μ₀ =
      NormedSpace.exp ((t * s) • lpGeneratorMatrix b (Pi.single a 1)) *ᵥ μ₀ := by
  have hsingle : (Pi.single a s : Fin n → ℝ) = s • Pi.single a 1 := by ext c; simp [Pi.single_apply]
  rw [lpCoordTransform_apply, hsingle, lpTransform_smul_alpha, lpTransform_apply]

/-- Identity at zero substep `𝕋_a(0, s) μ₀ = μ₀`. -/
theorem lpCoordTransform_zero_time (b : Module.Basis (Fin n) ℝ L) (a : Fin n) (s : ℝ)
    (μ₀ : Fin n → ℝ) : lpCoordTransform b a 0 s μ₀ = μ₀ := by simp [lpCoordTransform_apply]

/-- Identity at zero axis parameter `𝕋_a(t, 0) μ₀ = μ₀`. -/
theorem lpCoordTransform_zero_param (b : Module.Basis (Fin n) ℝ L) (a : Fin n) (t : ℝ)
    (μ₀ : Fin n → ℝ) : lpCoordTransform b a t 0 μ₀ = μ₀ := by simp [lpCoordTransform_apply]

/-- Time-additivity `𝕋_a(t₁, s) (𝕋_a(t₂, s) μ₀) = 𝕋_a(t₁ + t₂, s) μ₀`. -/
theorem lpCoordTransform_add_time (b : Module.Basis (Fin n) ℝ L) (a : Fin n) (t₁ t₂ s : ℝ)
    (μ₀ : Fin n → ℝ) : lpCoordTransform b a t₁ s (lpCoordTransform b a t₂ s μ₀) =
      lpCoordTransform b a (t₁ + t₂) s μ₀ :=
  lpTransform_add_time b t₁ t₂ (Pi.single a s) μ₀

/-- Exact time-reversal inverse `𝕋_a(-t, s) (𝕋_a(t, s) μ₀) = μ₀`. -/
theorem lpCoordTransform_neg_time_apply (b : Module.Basis (Fin n) ℝ L) (a : Fin n)
    (t s : ℝ) (μ₀ : Fin n → ℝ) :
    lpCoordTransform b a (-t) s (lpCoordTransform b a t s μ₀) = μ₀ :=
  lpTransform_neg_time_apply b t (Pi.single a s) μ₀

/-- Bijectivity of `lpCoordTransform b a t s` on `Fin n → ℝ`. -/
theorem bijective_lpCoordTransform (b : Module.Basis (Fin n) ℝ L) (a : Fin n) (t s : ℝ) :
    Bijective (lpCoordTransform b a t s) :=
  bijective_lpTransform b t (Pi.single a s)

/-- Substep-parameter scaling trade-off `𝕋_a(t, s) μ₀ = 𝕋_a(1, t * s) μ₀`. -/
theorem lpCoordTransform_step_tradeoff (b : Module.Basis (Fin n) ℝ L) (a : Fin n) (t s : ℝ)
    (μ₀ : Fin n → ℝ) : lpCoordTransform b a t s μ₀ = lpCoordTransform b a 1 (t * s) μ₀ := by
  rw [lpCoordTransform_eq_exp_mulVec, lpCoordTransform_eq_exp_mulVec, one_mul]

/-- Differentiability of `lpCoordTransform b a t s` on `Fin n → ℝ`. -/
theorem differentiable_lpCoordTransform (b : Module.Basis (Fin n) ℝ L) (a : Fin n) (t s : ℝ) :
    Differentiable ℝ (lpCoordTransform b a t s) := by
  let E := NormedSpace.exp ((t * s) • lpGeneratorMatrix b (Pi.single a 1))
  exact differentiable_pi.mpr fun i ↦ by
    simpa only [lpCoordTransform_eq_exp_mulVec, Matrix.mulVec, dotProduct] using
      Differentiable.fun_sum fun j _ ↦ (differentiable_apply j).const_mul (E i j)

/-- Each coordinate-axis building block `lpCoordTransform b a t s` is an exact coordinate Poisson
map for both `plusLiePoissonMatrix b` and `minusLiePoissonMatrix b`. -/
theorem isPoissonMap_lpCoordTransform (b : Module.Basis (Fin n) ℝ L) (a : Fin n) (t s : ℝ) :
    IsPoissonMap (plusLiePoissonMatrix b) (plusLiePoissonMatrix b) (lpCoordTransform b a t s) ∧
      IsPoissonMap (minusLiePoissonMatrix b) (minusLiePoissonMatrix b)
        (lpCoordTransform b a t s) :=
  isPoissonMap_lpTransform b t (Pi.single a s)

/-- Every differentiable Casimir invariant `C` of `plusLiePoissonMatrix b` is conserved identically
by `lpCoordTransform b a t s`. -/
theorem lpCoordTransform_conserves_casimir (b : Module.Basis (Fin n) ℝ L)
    {C : (Fin n → ℝ) → ℝ} (hC : IsCasimirInvariant (plusLiePoissonMatrix b) C)
    (hCd : Differentiable ℝ C) (a : Fin n) (t s : ℝ) (μ₀ : Fin n → ℝ) :
    C (lpCoordTransform b a t s μ₀) = C μ₀ :=
  lpTransform_conserves_casimir b hC hCd t (Pi.single a s) μ₀

/-- On any finite-dimensional real Lie group `G`, `lpCoordTransform b a t s μ₀` equals
`rightCoadjoint (mulInvariantExp ((-t * s) • b a))` under `lieDualCoordCLE b` and preserves
every coadjoint orbit `rightCoadjointOrbit` (both generic and exceptional). -/
theorem lieDualCoordCLE_lpCoordTransform_eq_rightCoadjoint
    {E H G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace G] [ChartedSpace H G]
    [Group G] [LieGroup I ∞ G] [T2Space G]
    (b : Module.Basis (Fin n) ℝ (GroupLieAlgebra I G)) (a : Fin n) (t s : ℝ) (μ₀ : Fin n → ℝ) :
    lieDualCoordCLE b (lpCoordTransform b a t s μ₀) =
      rightCoadjoint (mulInvariantExp (I := I) (G := G) ((-t * s) • b a))
        (lieDualCoordCLE b μ₀) ∧
      lieDualCoordCLE b (lpCoordTransform b a t s μ₀) ∈
        rightCoadjointOrbit (lieDualCoordCLE b μ₀) := by
  have h := lieDualCoordCLE_lpTransform_eq_rightCoadjoint (I := I) (G := G) b t (Pi.single a s) μ₀
  have hsum : ((-t) • ∑ c : Fin n, (Pi.single a s : Fin n → ℝ) c • b c) = (-t * s) • b a := by
    simp [Pi.single_apply, smul_smul]
  rwa [← lpCoordTransform_apply, hsum] at h

end CoordinateBlocks

/-! ### 2. Ordered Multi-Axis Composition `𝕋(ᾱ)` and Non-Commutativity -/

section MultiAxisComposition
variable {n : ℕ} {L : Type*} [LieRing L] [LieAlgebra ℝ L]

/-- Ordered multi-axis LPNet transformation `𝕋(ᾱ) μ₀ = (𝕋_{n-1} ∘ ⋯ ∘ 𝕋_0) μ₀` applying
`lpCoordTransform b a (h a) (α a)` sequentially for `a = 0, …, n - 1`. -/
def lpComposedTransform (b : Module.Basis (Fin n) ℝ L) (h α μ₀ : Fin n → ℝ) : Fin n → ℝ :=
  (List.finRange n).foldl (fun μ a ↦ lpCoordTransform b a (h a) (α a) μ) μ₀
theorem lpComposedTransform_def (b : Module.Basis (Fin n) ℝ L) (h α : Fin n → ℝ) :
    lpComposedTransform b h α =
      fun μ₀ ↦ (List.finRange n).foldl (fun μ a ↦ lpCoordTransform b a (h a) (α a) μ) μ₀ := by rfl
@[simp, grind =] theorem lpComposedTransform_apply (b : Module.Basis (Fin n) ℝ L)
    (h α μ₀ : Fin n → ℝ) : lpComposedTransform b h α μ₀ =
      (List.finRange n).foldl (fun μ a ↦ lpCoordTransform b a (h a) (α a) μ) μ₀ := by rfl

private lemma foldl_lpCoordTransform_of_forall_eq {b : Module.Basis (Fin n) ℝ L}
    {h α : Fin n → ℝ} {l : List (Fin n)}
    (hl : ∀ a ∈ l, ∀ μ, lpCoordTransform b a (h a) (α a) μ = μ) (μ₀ : Fin n → ℝ) :
    l.foldl (fun μ a ↦ lpCoordTransform b a (h a) (α a) μ) μ₀ = μ₀ := by
  induction l generalizing μ₀ with
  | nil => rfl
  | cons a tl ih =>
    rw [List.foldl_cons, hl a List.mem_cons_self μ₀]
    exact ih (fun c hc ↦ hl c (List.mem_cons_of_mem a hc)) μ₀

/-- Identity at zero parameter vector `𝕋(0) μ₀ = μ₀`. -/
theorem lpComposedTransform_zero_alpha (b : Module.Basis (Fin n) ℝ L)
    (h μ₀ : Fin n → ℝ) : lpComposedTransform b h 0 μ₀ = μ₀ :=
  foldl_lpCoordTransform_of_forall_eq (fun a _ μ ↦ lpCoordTransform_zero_param b a (h a) μ) μ₀

/-- Identity at zero substep vector `lpComposedTransform b 0 α μ₀ = μ₀`. -/
theorem lpComposedTransform_zero_steps (b : Module.Basis (Fin n) ℝ L)
    (α μ₀ : Fin n → ℝ) : lpComposedTransform b 0 α μ₀ = μ₀ :=
  foldl_lpCoordTransform_of_forall_eq (fun a _ μ ↦ lpCoordTransform_zero_time b a (α a) μ) μ₀

/-- Along a single coordinate parameter `α = Pi.single c s`, `lpComposedTransform` collapses
identically to the single coordinate block `lpCoordTransform b c (h c) s`. -/
theorem lpComposedTransform_single (b : Module.Basis (Fin n) ℝ L) (h : Fin n → ℝ)
    (c : Fin n) (s : ℝ) (μ₀ : Fin n → ℝ) :
    lpComposedTransform b h (Pi.single c s) μ₀ = lpCoordTransform b c (h c) s μ₀ := by
  let α : Fin n → ℝ := Pi.single c s
  have hα_same : α c = s := by simp [α]
  have hα_ne : ∀ {a : Fin n}, a ≠ c → α a = 0 := fun ha ↦ by simp [α, ha]
  suffices hlist : ∀ l : List (Fin n), l.Nodup → c ∈ l → ∀ ν : Fin n → ℝ,
      l.foldl (fun μ a ↦ lpCoordTransform b a (h a) (α a) μ) ν = lpCoordTransform b c (h c) s ν by
    rw [lpComposedTransform_apply]
    exact hlist (List.finRange n) (List.nodup_finRange n) (List.mem_finRange c) μ₀
  intro l hl hmem ν
  induction l generalizing ν with
  | nil => cases hmem
  | cons a tl ih =>
    rw [List.nodup_cons] at hl; rw [List.foldl_cons]
    by_cases hac : a = c
    · subst hac; rw [hα_same]
      refine foldl_lpCoordTransform_of_forall_eq (fun d hd μ ↦ ?_) _
      rw [hα_ne (fun heq ↦ hl.1 (heq ▸ hd)), lpCoordTransform_zero_param]
    · rw [hα_ne hac, lpCoordTransform_zero_param]
      exact ih hl.2 ((List.mem_cons.mp hmem).resolve_left (Ne.symm hac)) ν

/-- Explicit three-dimensional unfolding `𝕋(ᾱ) = 𝕋₂(h₂, α₂) ∘ 𝕋₁(h₁, α₁) ∘ 𝕋₀(h₀, α₀)`. -/
theorem lpComposedTransform_fin_three (b : Module.Basis (Fin 3) ℝ L) (h α μ₀ : Fin 3 → ℝ) :
    lpComposedTransform b h α μ₀ =
      lpCoordTransform b 2 (h 2) (α 2)
        (lpCoordTransform b 1 (h 1) (α 1) (lpCoordTransform b 0 (h 0) (α 0) μ₀)) := by
  rw [lpComposedTransform_apply, show List.finRange 3 = [0, 1, 2] by decide]; rfl

/-- Exact reverse-order inverse `(𝕋₀(-h₀, α₀) ∘ ⋯ ∘ 𝕋_{n-1}(-h_{n-1}, α_{n-1}))` of
`lpComposedTransform b h α`. -/
def lpComposedInverseTransform (b : Module.Basis (Fin n) ℝ L) (h α μ : Fin n → ℝ) : Fin n → ℝ :=
  (List.finRange n).reverse.foldl (fun ν a ↦ lpCoordTransform b a (-h a) (α a) ν) μ
theorem lpComposedInverseTransform_def (b : Module.Basis (Fin n) ℝ L) (h α : Fin n → ℝ) :
    lpComposedInverseTransform b h α = fun μ ↦
      (List.finRange n).reverse.foldl (fun ν a ↦ lpCoordTransform b a (-h a) (α a) ν) μ := by rfl
@[simp, grind =] theorem lpComposedInverseTransform_apply (b : Module.Basis (Fin n) ℝ L)
    (h α μ : Fin n → ℝ) : lpComposedInverseTransform b h α μ =
      (List.finRange n).reverse.foldl (fun ν a ↦ lpCoordTransform b a (-h a) (α a) ν) μ := by rfl

private lemma foldl_reverse_neg_steps (b : Module.Basis (Fin n) ℝ L) (h α : Fin n → ℝ)
    (l : List (Fin n)) (μ₀ : Fin n → ℝ) :
    l.reverse.foldl (fun ν a ↦ lpCoordTransform b a (-h a) (α a) ν)
      (l.foldl (fun μ a ↦ lpCoordTransform b a (h a) (α a) μ) μ₀) = μ₀ := by
  induction l generalizing μ₀ with
  | nil => rfl
  | cons a tl ih =>
    rw [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_cons, List.foldl_nil,
      ih (lpCoordTransform b a (h a) (α a) μ₀), lpCoordTransform_neg_time_apply]

/-- Bijectivity of the multi-axis LPNet transformation `lpComposedTransform b h α`. -/
theorem bijective_lpComposedTransform (b : Module.Basis (Fin n) ℝ L) (h α : Fin n → ℝ) :
    Bijective (lpComposedTransform b h α) := by
  refine Function.bijective_iff_has_inverse.mpr ⟨lpComposedInverseTransform b h α,
    foldl_reverse_neg_steps b h α (List.finRange n), fun μ ↦ ?_⟩
  simpa only [List.reverse_reverse, Pi.neg_apply, neg_neg, lpComposedTransform_apply,
    lpComposedInverseTransform_apply] using
      foldl_reverse_neg_steps b (-h) α (List.finRange n).reverse μ

private def lpComposedMatrix (b : Module.Basis (Fin n) ℝ L) (h α : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (List.finRange n).foldl
    (fun M a ↦ NormedSpace.exp ((h a * α a) • lpGeneratorMatrix b (Pi.single a 1)) * M) 1

private lemma lpComposedTransform_eq_lpComposedMatrix_mulVec (b : Module.Basis (Fin n) ℝ L)
    (h α μ₀ : Fin n → ℝ) : lpComposedTransform b h α μ₀ = lpComposedMatrix b h α *ᵥ μ₀ := by
  suffices hfold : ∀ (l : List (Fin n)) (M : Matrix (Fin n) (Fin n) ℝ),
      l.foldl (fun μ a ↦ lpCoordTransform b a (h a) (α a) μ) (M *ᵥ μ₀) =
        (l.foldl (fun P a ↦
          NormedSpace.exp ((h a * α a) • lpGeneratorMatrix b (Pi.single a 1)) * P) M) *ᵥ μ₀ by
    rw [lpComposedTransform_apply, lpComposedMatrix, ← hfold (List.finRange n) 1, Matrix.one_mulVec]
  intro l M; induction l generalizing M with
  | nil => rfl
  | cons a tl ih =>
    rw [List.foldl_cons, List.foldl_cons, lpCoordTransform_eq_exp_mulVec, Matrix.mulVec_mulVec]
    exact ih _

/-- Differentiability of `lpComposedTransform b h α` on `Fin n → ℝ`. -/
theorem differentiable_lpComposedTransform (b : Module.Basis (Fin n) ℝ L) (h α : Fin n → ℝ) :
    Differentiable ℝ (lpComposedTransform b h α) := by
  let M := lpComposedMatrix b h α
  exact differentiable_pi.mpr fun i ↦ by
    simpa only [lpComposedTransform_eq_lpComposedMatrix_mulVec, Matrix.mulVec, dotProduct] using
      Differentiable.fun_sum fun j _ ↦ (differentiable_apply j).const_mul (M i j)

/-- **Multi-Axis LPNets Poisson Theorem**: `lpComposedTransform b h α` is an exact coordinate
Poisson map for both `plusLiePoissonMatrix b` and `minusLiePoissonMatrix b`. -/
theorem isPoissonMap_lpComposedTransform (b : Module.Basis (Fin n) ℝ L) (h α : Fin n → ℝ) :
    IsPoissonMap (plusLiePoissonMatrix b) (plusLiePoissonMatrix b) (lpComposedTransform b h α) ∧
      IsPoissonMap (minusLiePoissonMatrix b) (minusLiePoissonMatrix b)
        (lpComposedTransform b h α) := by
  suffices hlist : ∀ l : List (Fin n),
      let F : (Fin n → ℝ) → (Fin n → ℝ) :=
        fun μ₀ ↦ l.foldl (fun μ a ↦ lpCoordTransform b a (h a) (α a) μ) μ₀
      Differentiable ℝ F ∧ IsPoissonMap (plusLiePoissonMatrix b) (plusLiePoissonMatrix b) F ∧
        IsPoissonMap (minusLiePoissonMatrix b) (minusLiePoissonMatrix b) F from
    ⟨(hlist (List.finRange n)).2.1, (hlist (List.finRange n)).2.2⟩
  intro l; induction l with
  | nil => exact ⟨differentiable_id, isPoissonMap_id _, isPoissonMap_id _⟩
  | cons a tl ih =>
    rcases ih with ⟨hd_tl, hp_tl, hm_tl⟩
    have hd_a := differentiable_lpCoordTransform b a (h a) (α a)
    have hp_a := isPoissonMap_lpCoordTransform b a (h a) (α a)
    exact ⟨hd_tl.comp hd_a, hp_tl.comp hp_a.1 hd_tl, hm_tl.comp hp_a.2 hd_tl⟩

/-- **Multi-Axis LPNets Casimir Conservation**: every differentiable Casimir invariant `C` of
`plusLiePoissonMatrix b` is conserved identically by `lpComposedTransform b h α`. -/
theorem lpComposedTransform_conserves_casimir (b : Module.Basis (Fin n) ℝ L)
    {C : (Fin n → ℝ) → ℝ} (hC : IsCasimirInvariant (plusLiePoissonMatrix b) C)
    (hCd : Differentiable ℝ C) (h α μ₀ : Fin n → ℝ) :
    C (lpComposedTransform b h α μ₀) = C μ₀ := by
  suffices hlist : ∀ (l : List (Fin n)) (ν : Fin n → ℝ),
      C (l.foldl (fun μ a ↦ lpCoordTransform b a (h a) (α a) μ) ν) = C ν from
    hlist (List.finRange n) μ₀
  intro l ν; induction l generalizing ν with
  | nil => rfl
  | cons a tl ih => rw [List.foldl_cons, ih, lpCoordTransform_conserves_casimir b hC hCd]

section GroupFormula
variable {E H G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace G] [ChartedSpace H G]
  [Group G] [LieGroup I ∞ G] [T2Space G]

/-- Ordered Lie-group element `∏_{a=0}^{n-1} exp(-(h_a α_a) • b_a) ∈ G` whose right-coadjoint
action represents `lpComposedTransform b h α`. -/
def lpComposedGroupElem (b : Module.Basis (Fin n) ℝ (GroupLieAlgebra I G))
    (h α : Fin n → ℝ) : G :=
  (List.finRange n).foldl
    (fun g a ↦ g * mulInvariantExp (I := I) (G := G) ((-(h a * α a)) • b a)) 1
theorem lpComposedGroupElem_def (b : Module.Basis (Fin n) ℝ (GroupLieAlgebra I G))
    (h α : Fin n → ℝ) : lpComposedGroupElem b h α =
      (List.finRange n).foldl
        (fun g a ↦ g * mulInvariantExp (I := I) (G := G) ((-(h a * α a)) • b a)) 1 := by rfl
@[simp, grind =] theorem lpComposedGroupElem_apply
    (b : Module.Basis (Fin n) ℝ (GroupLieAlgebra I G)) (h α : Fin n → ℝ) :
    lpComposedGroupElem b h α =
      (List.finRange n).foldl
        (fun g a ↦ g * mulInvariantExp (I := I) (G := G) ((-(h a * α a)) • b a)) 1 := by rfl

/-- **Intrinsic Multi-Axis Coadjoint Formula**: under `lieDualCoordCLE b`,
`lpComposedTransform b h α μ₀` equals `rightCoadjoint (lpComposedGroupElem b h α)` applied to
`lieDualCoordCLE b μ₀`. -/
theorem lieDualCoordCLE_lpComposedTransform_eq_rightCoadjoint
    (b : Module.Basis (Fin n) ℝ (GroupLieAlgebra I G)) (h α μ₀ : Fin n → ℝ) :
    lieDualCoordCLE b (lpComposedTransform b h α μ₀) =
      rightCoadjoint (lpComposedGroupElem b h α) (lieDualCoordCLE b μ₀) := by
  suffices hfold : ∀ (l : List (Fin n)) (g : G) (μ : Fin n → ℝ),
      lieDualCoordCLE b μ = rightCoadjoint g (lieDualCoordCLE b μ₀) →
      lieDualCoordCLE b (l.foldl (fun ν a ↦ lpCoordTransform b a (h a) (α a) ν) μ) =
        rightCoadjoint
          (l.foldl (fun k a ↦ k * mulInvariantExp (I := I) (G := G) ((-(h a * α a)) • b a)) g)
          (lieDualCoordCLE b μ₀) from
    hfold (List.finRange n) 1 μ₀ (rightCoadjoint_one _).symm
  intro l g μ hμ; induction l generalizing g μ with
  | nil => exact hμ
  | cons a tl ih =>
    rw [List.foldl_cons, List.foldl_cons]
    refine ih (g * mulInvariantExp (I := I) (G := G) ((-(h a * α a)) • b a))
      (lpCoordTransform b a (h a) (α a) μ) ?_
    rw [(lieDualCoordCLE_lpCoordTransform_eq_rightCoadjoint (I := I) (G := G) b a (h a) (α a) μ).1,
      hμ, ← rightCoadjoint_mul, neg_mul]

/-- **Multi-Axis Coadjoint-Orbit Preservation**: `lpComposedTransform b h α` preserves every
coadjoint orbit `rightCoadjointOrbit` (whether generic or exceptional). -/
theorem lieDualCoordCLE_lpComposedTransform_mem_rightCoadjointOrbit
    (b : Module.Basis (Fin n) ℝ (GroupLieAlgebra I G)) (h α μ₀ : Fin n → ℝ) :
    lieDualCoordCLE b (lpComposedTransform b h α μ₀) ∈
      rightCoadjointOrbit (lieDualCoordCLE b μ₀) := by
  rw [lieDualCoordCLE_lpComposedTransform_eq_rightCoadjoint]
  exact rightCoadjoint_mem_rightCoadjointOrbit _ _

end GroupFormula

/-- On any abelian Lie algebra, all coordinate-axis transforms and `lpComposedTransform` act as the
identity (and hence commute trivially). -/
theorem lpComposedTransform_of_isLieAbelian [IsLieAbelian L] (b : Module.Basis (Fin n) ℝ L)
    (h α μ₀ : Fin n → ℝ) :
    (∀ (a : Fin n) (t s : ℝ) (μ : Fin n → ℝ), lpCoordTransform b a t s μ = μ) ∧
      lpComposedTransform b h α μ₀ = μ₀ := by
  have hgen : ∀ β : Fin n → ℝ, lpGeneratorMatrix b β = 0 := fun β ↦ by
    ext a d; simp [lpGeneratorMatrix_apply, lieStructureConstants_apply, trivial_lie_zero]
  have hcoord : ∀ (a : Fin n) (t s : ℝ) (μ : Fin n → ℝ), lpCoordTransform b a t s μ = μ :=
    fun a t s μ ↦ by simp [lpCoordTransform_apply, lpTransform_apply, hgen]
  exact ⟨hcoord, foldl_lpCoordTransform_of_forall_eq (fun a _ μ ↦ hcoord a (h a) (α a) μ) μ₀⟩

private lemma lpGeneratorMatrix_so3StdBasis (α : Fin 3 → ℝ) :
    lpGeneratorMatrix so3StdBasis α = crossProductMatrix ℝ α := by
  ext i d
  simp_rw [lpGeneratorMatrix_apply, lieStructureConstants_so3StdBasis]
  fin_cases i <;> fin_cases d <;> simp [Fin.sum_univ_three, crossProductMatrix_apply]

/-- **Non-Commutativity of Coordinate-Axis LPNets on `𝔰𝔬(3)`**: along axes `0` and `1` with
`t = π / 2` and `s = 1` starting at `![0, 0, 1]`, `𝕋₁ ∘ 𝕋₀` yields `![0, -1, 0]` while
`𝕋₀ ∘ 𝕋₁` yields `![1, 0, 0]`, demonstrating that composition order must be fixed consistently. -/
theorem so3_lpCoordTransform_noncomm :
    lpCoordTransform so3StdBasis 1 (Real.pi / 2) 1
        (lpCoordTransform so3StdBasis 0 (Real.pi / 2) 1 ![0, 0, 1]) = ![0, -1, 0] ∧
      lpCoordTransform so3StdBasis 0 (Real.pi / 2) 1
        (lpCoordTransform so3StdBasis 1 (Real.pi / 2) 1 ![0, 0, 1]) = ![1, 0, 0] ∧
      lpCoordTransform so3StdBasis 1 (Real.pi / 2) 1
        (lpCoordTransform so3StdBasis 0 (Real.pi / 2) 1 ![0, 0, 1]) ≠
      lpCoordTransform so3StdBasis 0 (Real.pi / 2) 1
        (lpCoordTransform so3StdBasis 1 (Real.pi / 2) 1 ![0, 0, 1]) := by
  have hexp_fix : ∀ (u v : Fin 3 → ℝ) (θ : ℝ), u ⨯₃ v = 0 →
      NormedSpace.exp (θ • crossProductMatrix ℝ u) *ᵥ v = v := fun u v θ huv ↦ by
    have hc : ∀ t, HasDerivAt (fun _ : ℝ ↦ v) (u ⨯₃ v) t := fun t ↦
      huv ▸ hasDerivAt_const t v
    exact (eq_exp_mulVec_of_hasDerivAt_cross hc θ).symm
  have hexp0 : NormedSpace.exp ((Real.pi / 2) • crossProductMatrix ℝ ![1, 0, 0]) *ᵥ ![0, 0, 1] =
      ![0, -1, 0] := by
    let f : ℝ → Fin 3 → ℝ := fun t ↦ ![0, -Real.sin t, Real.cos t]
    have hf : ∀ t, HasDerivAt f (![1, 0, 0] ⨯₃ f t) t := fun t ↦ by
      rw [hasDerivAt_pi]; intro k; fin_cases k
      · simpa [f] using hasDerivAt_const t (0 : ℝ)
      · simpa [f] using (Real.hasDerivAt_sin t).fun_neg
      · simpa [f] using Real.hasDerivAt_cos t
    have heq := eq_exp_mulVec_of_hasDerivAt_cross hf (Real.pi / 2)
    rw [show f 0 = ![0, 0, 1] by ext k; fin_cases k <;> simp [f]] at heq
    rw [← heq]; ext k; fin_cases k <;> simp [f]
  have hexp1 : NormedSpace.exp ((Real.pi / 2) • crossProductMatrix ℝ ![0, 1, 0]) *ᵥ ![0, 0, 1] =
      ![1, 0, 0] := by
    let g : ℝ → Fin 3 → ℝ := fun t ↦ ![Real.sin t, 0, Real.cos t]
    have hg : ∀ t, HasDerivAt g (![0, 1, 0] ⨯₃ g t) t := fun t ↦ by
      rw [hasDerivAt_pi]; intro k; fin_cases k
      · simpa [g] using Real.hasDerivAt_sin t
      · simpa [g] using hasDerivAt_const t (0 : ℝ)
      · simpa [g] using Real.hasDerivAt_cos t
    have heq := eq_exp_mulVec_of_hasDerivAt_cross hg (Real.pi / 2)
    rw [show g 0 = ![0, 0, 1] by ext k; fin_cases k <;> simp [g]] at heq
    rw [← heq]; ext k; fin_cases k <;> simp [g]
  have hp0 : (Pi.single 0 (1 : ℝ) : Fin 3 → ℝ) = ![1, 0, 0] := by ext k; fin_cases k <;> rfl
  have hp1 : (Pi.single 1 (1 : ℝ) : Fin 3 → ℝ) = ![0, 1, 0] := by ext k; fin_cases k <;> rfl
  have h10 : lpCoordTransform so3StdBasis 1 (Real.pi / 2) 1
      (lpCoordTransform so3StdBasis 0 (Real.pi / 2) 1 ![0, 0, 1]) = ![0, -1, 0] := by
    rw [lpCoordTransform_eq_exp_mulVec, lpCoordTransform_eq_exp_mulVec, mul_one,
      lpGeneratorMatrix_so3StdBasis, lpGeneratorMatrix_so3StdBasis, hp0, hp1, hexp0,
      hexp_fix _ _ _ (by ext k; fin_cases k <;> simp)]
  have h01 : lpCoordTransform so3StdBasis 0 (Real.pi / 2) 1
      (lpCoordTransform so3StdBasis 1 (Real.pi / 2) 1 ![0, 0, 1]) = ![1, 0, 0] := by
    rw [lpCoordTransform_eq_exp_mulVec, lpCoordTransform_eq_exp_mulVec, mul_one,
      lpGeneratorMatrix_so3StdBasis, lpGeneratorMatrix_so3StdBasis, hp0, hp1, hexp1,
      hexp_fix _ _ _ (cross_self _)]
  refine ⟨h10, h01, ?_⟩
  rw [h10, h01]; intro h; have h0 := congrFun h 0; norm_num at h0

end MultiAxisComposition

/-! ### 3. Casimir Gradient Gram Projection -/

section CasimirGramProjection
variable {n d : ℕ} {L : Type*} [LieRing L] [LieAlgebra ℝ L]

/-- Gram matrix `G_{i j}(μ₀) = ∇C_i(μ₀) ⬝ᵥ ∇C_j(μ₀)` of `d` Casimir gradients at `μ₀`. -/
def casimirGramMatrix (C : Fin d → (Fin n → ℝ) → ℝ) (μ₀ : Fin n → ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ grad (C i) μ₀ ⬝ᵥ grad (C j) μ₀
theorem casimirGramMatrix_def (C : Fin d → (Fin n → ℝ) → ℝ) (μ₀ : Fin n → ℝ) :
    casimirGramMatrix C μ₀ = Matrix.of fun i j ↦ grad (C i) μ₀ ⬝ᵥ grad (C j) μ₀ := by rfl
@[simp, grind =] theorem casimirGramMatrix_apply (C : Fin d → (Fin n → ℝ) → ℝ)
    (μ₀ : Fin n → ℝ) (i j : Fin d) :
    casimirGramMatrix C μ₀ i j = grad (C i) μ₀ ⬝ᵥ grad (C j) μ₀ := by rfl

private lemma dotProduct_sum_smul_grad (C : Fin d → (Fin n → ℝ) → ℝ) (μ₀ : Fin n → ℝ)
    (p : Fin d → ℝ) (i : Fin d) :
    (∑ j : Fin d, p j • grad (C j) μ₀) ⬝ᵥ grad (C i) μ₀ =
      (casimirGramMatrix C μ₀ *ᵥ p) i := by
  simp only [dotProduct, Matrix.mulVec, casimirGramMatrix_apply, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring

/-- When the Casimir gradients `grad (C j) μ₀` are linearly independent, `casimirGramMatrix C μ₀`
is nonsingular (`IsUnit det`). -/
theorem isUnit_det_casimirGramMatrix {C : Fin d → (Fin n → ℝ) → ℝ} {μ₀ : Fin n → ℝ}
    (hli : LinearIndependent ℝ (fun j : Fin d ↦ grad (C j) μ₀)) :
    IsUnit (casimirGramMatrix C μ₀).det := by
  rw [isUnit_iff_ne_zero, ne_eq, ← Matrix.exists_mulVec_eq_zero_iff]
  rintro ⟨c, hc_ne, hc0⟩
  have hu_dot : (∑ j : Fin d, c j • grad (C j) μ₀) ⬝ᵥ (∑ i : Fin d, c i • grad (C i) μ₀) = 0 := by
    rw [dotProduct_sum]; simp_rw [dotProduct_smul, dotProduct_sum_smul_grad, hc0, Pi.zero_apply,
      smul_zero, Finset.sum_const_zero]
  exact hc_ne (funext (Fintype.linearIndependent_iff.mp hli c
    (dotProduct_self_eq_zero.mp hu_dot)))

/-- Normal-projection coefficients `p = G(μ₀)⁻¹ *ᵥ (⟨α, ∇C_i(μ₀)⟩)_i` removing Casimir-normal
components from a parameter vector `α`. -/
def lpCasimirProjCoeffs (C : Fin d → (Fin n → ℝ) → ℝ) (μ₀ α : Fin n → ℝ) : Fin d → ℝ :=
  (casimirGramMatrix C μ₀)⁻¹ *ᵥ fun i ↦ α ⬝ᵥ grad (C i) μ₀
theorem lpCasimirProjCoeffs_def (C : Fin d → (Fin n → ℝ) → ℝ) (μ₀ α : Fin n → ℝ) :
    lpCasimirProjCoeffs C μ₀ α =
      (casimirGramMatrix C μ₀)⁻¹ *ᵥ fun i ↦ α ⬝ᵥ grad (C i) μ₀ := by rfl
@[simp, grind =] theorem lpCasimirProjCoeffs_apply (C : Fin d → (Fin n → ℝ) → ℝ)
    (μ₀ α : Fin n → ℝ) (j : Fin d) : lpCasimirProjCoeffs C μ₀ α j =
      ((casimirGramMatrix C μ₀)⁻¹ *ᵥ fun i ↦ α ⬝ᵥ grad (C i) μ₀) j := by rfl

/-- Casimir-projected parameter vector `α - ∑ j, p_j ∇C_j(μ₀)` tangent to the Casimir level set at
`μ₀`. -/
def lpCasimirProject (C : Fin d → (Fin n → ℝ) → ℝ) (μ₀ α : Fin n → ℝ) : Fin n → ℝ :=
  α - ∑ j : Fin d, lpCasimirProjCoeffs C μ₀ α j • grad (C j) μ₀
theorem lpCasimirProject_def (C : Fin d → (Fin n → ℝ) → ℝ) (μ₀ α : Fin n → ℝ) :
    lpCasimirProject C μ₀ α =
      α - ∑ j : Fin d, lpCasimirProjCoeffs C μ₀ α j • grad (C j) μ₀ := by rfl
@[simp, grind =] theorem lpCasimirProject_apply (C : Fin d → (Fin n → ℝ) → ℝ)
    (μ₀ α : Fin n → ℝ) (a : Fin n) : lpCasimirProject C μ₀ α a =
      α a - (∑ j : Fin d, lpCasimirProjCoeffs C μ₀ α j • grad (C j) μ₀) a := by rfl

/-- **Casimir Gradient Orthogonality**: when `grad (C j) μ₀` are linearly independent,
`lpCasimirProject C μ₀ α` is orthogonal to every Casimir gradient `grad (C i) μ₀`. -/
theorem lpCasimirProject_dotProduct_grad_eq_zero {C : Fin d → (Fin n → ℝ) → ℝ} {μ₀ : Fin n → ℝ}
    (hli : LinearIndependent ℝ (fun j : Fin d ↦ grad (C j) μ₀)) (α : Fin n → ℝ) (i : Fin d) :
    lpCasimirProject C μ₀ α ⬝ᵥ grad (C i) μ₀ = 0 := by
  rw [lpCasimirProject_def, sub_dotProduct, dotProduct_sum_smul_grad, lpCasimirProjCoeffs_def,
    Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_det_casimirGramMatrix hli),
    Matrix.one_mulVec, sub_self]

/-- **Uniqueness of Casimir Projection Coefficients**: `lpCasimirProjCoeffs C μ₀ α` is the unique
coefficient tuple `p : Fin d → ℝ` making `α - ∑ j, p_j • grad (C j) μ₀` orthogonal to all
`grad (C i) μ₀`. -/
theorem lpCasimirProjCoeffs_unique {C : Fin d → (Fin n → ℝ) → ℝ} {μ₀ : Fin n → ℝ}
    (hli : LinearIndependent ℝ (fun j : Fin d ↦ grad (C j) μ₀)) (α : Fin n → ℝ) {p : Fin d → ℝ}
    (hp : ∀ i : Fin d, (α - ∑ j : Fin d, p j • grad (C j) μ₀) ⬝ᵥ grad (C i) μ₀ = 0) :
    p = lpCasimirProjCoeffs C μ₀ α := by
  have hGp : casimirGramMatrix C μ₀ *ᵥ p = fun i ↦ α ⬝ᵥ grad (C i) μ₀ := funext fun i ↦ by
    have hi := hp i; rw [sub_dotProduct, dotProduct_sum_smul_grad, sub_eq_zero] at hi; exact hi.symm
  rw [lpCasimirProjCoeffs_def, ← hGp, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ (isUnit_det_casimirGramMatrix hli), Matrix.one_mulVec]

/-- If `α` is already orthogonal to every `grad (C i) μ₀`, `lpCasimirProject C μ₀ α = α`. -/
theorem lpCasimirProject_eq_self_of_orth {C : Fin d → (Fin n → ℝ) → ℝ} {μ₀ α : Fin n → ℝ}
    (horth : ∀ i : Fin d, α ⬝ᵥ grad (C i) μ₀ = 0) : lpCasimirProject C μ₀ α = α := by
  have hp : lpCasimirProjCoeffs C μ₀ α = 0 := by
    rw [lpCasimirProjCoeffs_def, show (fun i ↦ α ⬝ᵥ grad (C i) μ₀) = 0 from funext horth,
      Matrix.mulVec_zero]
  rw [lpCasimirProject_def, hp]; simp

/-- Idempotence `P(P(α)) = P(α)` of `lpCasimirProject C μ₀`. -/
theorem lpCasimirProject_idem {C : Fin d → (Fin n → ℝ) → ℝ} {μ₀ : Fin n → ℝ}
    (hli : LinearIndependent ℝ (fun j : Fin d ↦ grad (C j) μ₀)) (α : Fin n → ℝ) :
    lpCasimirProject C μ₀ (lpCasimirProject C μ₀ α) = lpCasimirProject C μ₀ α :=
  lpCasimirProject_eq_self_of_orth (lpCasimirProject_dotProduct_grad_eq_zero hli α)

/-- Gauge invariance of `lpCasimirProject C μ₀` under adding arbitrary linear combinations of
Casimir gradients `∑ j, c_j • grad (C j) μ₀`. -/
theorem lpCasimirProject_add_sum_smul_grad {C : Fin d → (Fin n → ℝ) → ℝ} {μ₀ : Fin n → ℝ}
    (hli : LinearIndependent ℝ (fun j : Fin d ↦ grad (C j) μ₀))
    (α : Fin n → ℝ) (c : Fin d → ℝ) :
    lpCasimirProject C μ₀ (α + ∑ j : Fin d, c j • grad (C j) μ₀) = lpCasimirProject C μ₀ α := by
  let p := lpCasimirProjCoeffs C μ₀ α + c
  have hsub : (α + ∑ j : Fin d, c j • grad (C j) μ₀) - ∑ j : Fin d, p j • grad (C j) μ₀ =
      lpCasimirProject C μ₀ α := by
    rw [lpCasimirProject_def]; ext a
    simp only [p, Pi.add_apply, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      add_mul, Finset.sum_add_distrib]; ring
  have hp : ∀ i : Fin d,
      ((α + ∑ j : Fin d, c j • grad (C j) μ₀) - ∑ j : Fin d, p j • grad (C j) μ₀) ⬝ᵥ
        grad (C i) μ₀ = 0 := fun i ↦ hsub ▸ lpCasimirProject_dotProduct_grad_eq_zero hli α i
  rw [lpCasimirProject_def, (lpCasimirProjCoeffs_unique hli _ hp).symm, hsub]

/-- **Infinitesimal Lie–Poisson Invariance of Casimir Projection**: projecting out Casimir
gradients leaves the infinitesimal generator `ℕ(μ₀) *ᵥ α` unchanged. -/
theorem lpDualOperatorMatrix_mulVec_lpCasimirProject (b : Module.Basis (Fin n) ℝ L)
    {C : Fin d → (Fin n → ℝ) → ℝ} (hC : ∀ j, IsCasimirInvariant (plusLiePoissonMatrix b) (C j))
    (μ₀ α : Fin n → ℝ) :
    lpDualOperatorMatrix b μ₀ *ᵥ lpCasimirProject C μ₀ α = lpDualOperatorMatrix b μ₀ *ᵥ α := by
  rw [lpCasimirProject_def, Matrix.mulVec_sub]
  have hsum : Matrix.toLin' (lpDualOperatorMatrix b μ₀)
      (∑ j : Fin d, lpCasimirProjCoeffs C μ₀ α j • grad (C j) μ₀) = 0 := by
    rw [map_sum]; refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [map_smul, Matrix.toLin'_apply,
      (isCasimirInvariant_plusLiePoissonMatrix_iff_ker b (C j)).mp (hC j) μ₀, smul_zero]
  change _ - Matrix.toLin' (lpDualOperatorMatrix b μ₀) _ = _; rw [hsum, sub_zero]

end CasimirGramProjection

/-! ### 4. Local Casimir-Surface Completeness and Exceptional-Orbit Sharpness -/

section LocalCompleteness
variable {n : ℕ} {L : Type*} [LieRing L] [LieAlgebra ℝ L]

/-- Continuous linear map `v ↦ ℕ(μ₀) *ᵥ (fun a ↦ h a * v a)` giving the Fréchet derivative of
`α ↦ lpComposedTransform b h α μ₀` at `α = 0`. -/
def lpComposedLinearDeriv (b : Module.Basis (Fin n) ℝ L) (h μ₀ : Fin n → ℝ) :
    (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
  (Matrix.toLin' (lpDualOperatorMatrix b μ₀ * Matrix.diagonal h)).toContinuousLinearMap
theorem lpComposedLinearDeriv_def (b : Module.Basis (Fin n) ℝ L) (h μ₀ : Fin n → ℝ) :
    lpComposedLinearDeriv b h μ₀ =
      (Matrix.toLin' (lpDualOperatorMatrix b μ₀ * Matrix.diagonal h)).toContinuousLinearMap :=
  by rfl
@[simp, grind =] theorem lpComposedLinearDeriv_apply (b : Module.Basis (Fin n) ℝ L)
    (h μ₀ v : Fin n → ℝ) :
    lpComposedLinearDeriv b h μ₀ v = lpDualOperatorMatrix b μ₀ *ᵥ (fun a ↦ h a * v a) := by
  change (lpDualOperatorMatrix b μ₀ * Matrix.diagonal h) *ᵥ v = _
  rw [← Matrix.mulVec_mulVec]; congr 1; ext a; simp [Matrix.mulVec, Matrix.diagonal, dotProduct]

private lemma contDiff_lpComposedTransform (b : Module.Basis (Fin n) ℝ L)
    (h μ₀ : Fin n → ℝ) : ContDiff ℝ ∞ (fun α : Fin n → ℝ ↦ lpComposedTransform b h α μ₀) := by
  open scoped Matrix.Norms.Operator in
  suffices hmat : ∀ (l : List (Fin n)) (M : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ),
      (∀ i j, ContDiff ℝ ∞ (fun α ↦ M α i j)) →
      ∀ i j, ContDiff ℝ ∞ (fun α ↦ (l.foldl
        (fun P a ↦ NormedSpace.exp ((h a * α a) • lpGeneratorMatrix b (Pi.single a 1)) * P)
          (M α)) i j) by
    have hentry := hmat (List.finRange n) (fun _ ↦ 1) (fun _ _ ↦ contDiff_const)
    rw [contDiff_pi]; intro i
    simpa only [lpComposedTransform_eq_lpComposedMatrix_mulVec, lpComposedMatrix, Matrix.mulVec,
      dotProduct] using ContDiff.sum fun j _ ↦ (hentry i j).mul contDiff_const
  intro l M hM; induction l generalizing M with
  | nil => exact hM
  | cons a tl ih =>
    refine ih (fun α ↦
      NormedSpace.exp ((h a * α a) • lpGeneratorMatrix b (Pi.single a 1)) * M α) (fun i j ↦ ?_)
    let Ma : Matrix (Fin n) (Fin n) ℝ := lpGeneratorMatrix b (Pi.single a 1)
    have hexp : ContDiff ℝ ∞ (fun α : Fin n → ℝ ↦ NormedSpace.exp ((h a * α a) • Ma)) :=
      (NormedSpace.contDiff_exp ℝ).comp (((contDiff_const (c := h a)).mul
        (contDiff_apply ℝ (fun _ : Fin n ↦ ℝ) a)).smul (contDiff_const (c := Ma)))
    have hexp_ij : ∀ p q : Fin n,
        ContDiff ℝ ∞ (fun α : Fin n → ℝ ↦ NormedSpace.exp ((h a * α a) • Ma) p q) := fun p q ↦ by
      let proj : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ :=
        { toLinearMap := Matrix.entryLinearMap ℝ ℝ p q, cont := continuous_id.matrix_elem p q }
      exact proj.contDiff.comp hexp
    simpa only [Matrix.mul_apply] using ContDiff.sum fun k _ ↦ (hexp_ij i k).mul (hM k j)

/-- **Strict Fréchet Derivative of `lpComposedTransform` at `α = 0`**: `α ↦ 𝕋(α) μ₀` is strictly
differentiable at `0` with derivative `v ↦ ℕ(μ₀) *ᵥ (fun a ↦ h a * v a)`. -/
theorem hasStrictFDerivAt_lpComposedTransform_zero (b : Module.Basis (Fin n) ℝ L)
    (h μ₀ : Fin n → ℝ) :
    HasStrictFDerivAt (fun α : Fin n → ℝ ↦ lpComposedTransform b h α μ₀)
      (lpComposedLinearDeriv b h μ₀) 0 := by
  let Φ : (Fin n → ℝ) → (Fin n → ℝ) := fun α ↦ lpComposedTransform b h α μ₀
  have hstrict := ((contDiff_lpComposedTransform b h μ₀).of_le
    (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).hasStrictFDerivAt (x := 0) one_ne_zero
  suffices hfd : fderiv ℝ Φ 0 = lpComposedLinearDeriv b h μ₀ by rwa [← hfd]
  have hbasis : ∀ c : Fin n, fderiv ℝ Φ 0 (Pi.single c 1) =
      lpComposedLinearDeriv b h μ₀ (Pi.single c 1) := fun c ↦ by
    have hline : HasDerivAt (fun s : ℝ ↦ s • (Pi.single c 1 : Fin n → ℝ)) (Pi.single c 1) 0 := by
      simpa using (hasDerivAt_id' (0 : ℝ)).smul_const (Pi.single c 1 : Fin n → ℝ)
    have hΦ0 : HasFDerivAt Φ (fderiv ℝ Φ 0) ((0 : ℝ) • (Pi.single c 1 : Fin n → ℝ)) := by
      rw [zero_smul]; exact hstrict.differentiableAt.hasFDerivAt
    have h1 : HasDerivAt (fun s : ℝ ↦ Φ (Pi.single c s)) (fderiv ℝ Φ 0 (Pi.single c 1)) 0 := by
      have hfun : (Φ ∘ fun s : ℝ ↦ s • (Pi.single c 1 : Fin n → ℝ)) =
          fun s ↦ Φ (Pi.single c s) :=
        funext fun s ↦ congrArg Φ (by ext a; simp [Pi.single_apply])
      simpa only [hfun] using hΦ0.comp_hasDerivAt 0 hline
    have h2 : HasDerivAt (fun s : ℝ ↦ Φ (Pi.single c s))
        (lpComposedLinearDeriv b h μ₀ (Pi.single c 1)) 0 := by
      have hsingle_fn : (fun s : ℝ ↦ Φ (Pi.single c s)) =
          fun s ↦ lpTransform b (h c * s) (Pi.single c 1) μ₀ := funext fun s ↦ by
        dsimp only [Φ]; rw [lpComposedTransform_single, lpCoordTransform_eq_exp_mulVec,
          lpTransform_apply]
      rw [hsingle_fn]
      have hlp0 : HasDerivAt (fun s : ℝ ↦ lpTransform b s (Pi.single c 1) μ₀)
          (lpGeneratorMatrix b (Pi.single c 1) *ᵥ μ₀) (h c * (0 : ℝ)) := by
        rw [mul_zero]
        simpa only [lpTransform_zero_time] using hasDerivAt_lpTransform b (Pi.single c 1) μ₀ 0
      have hscale0 : HasDerivAt (fun s : ℝ ↦ h c * s) (h c * 1) 0 :=
        (hasDerivAt_id (0 : ℝ)).const_mul (h c)
      refine (hlp0.scomp (0 : ℝ) hscale0).congr_deriv ?_
      rw [mul_one, lpGeneratorMatrix_mulVec_eq_lpDualOperatorMatrix, lpComposedLinearDeriv_apply,
        ← Matrix.mulVec_smul]
      congr 1; ext a; simp only [Pi.smul_apply, Pi.single_apply]; split_ifs with hac <;> simp [hac]
    exact h1.unique h2
  ext v i
  have hv : v = ∑ c : Fin n, v c • Pi.single c 1 := by
    ext a; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  conv_rhs => rw [hv]
  simp_rw [map_sum, map_smul, hbasis]

/-- **Local Casimir-Surface Completeness of Lie-Group LPNets**: at any generic momentum `μ₀` where
the nullity `lpNullity b μ₀` equals the number `d` of `C^1` Casimirs with linearly independent
gradients at `μ₀`, and for any nonzero substeps `h a ≠ 0`, there exists a neighborhood `U ∈ 𝓝 μ₀`
such that every `μ₁ ∈ U` on the same Casimir level set `∀ j, C j μ₁ = C j μ₀` is reached exactly
as `lpComposedTransform b h α μ₀ = μ₁` by a Casimir-orthogonal parameter vector `α`. -/
theorem exists_lpComposedTransform_eq_on_casimir_nhd {d : ℕ} (b : Module.Basis (Fin n) ℝ L)
    {C : Fin d → (Fin n → ℝ) → ℝ}
    (hCas : ∀ j : Fin d, IsCasimirInvariant (plusLiePoissonMatrix b) (C j))
    (hDiff : ∀ j : Fin d, Differentiable ℝ (C j))
    {μ₀ : Fin n → ℝ} (hContDiff : ∀ j : Fin d, ContDiffAt ℝ 1 (C j) μ₀)
    (hLI : LinearIndependent ℝ (fun j : Fin d ↦ grad (C j) μ₀)) (hNull : lpNullity b μ₀ = d)
    {h : Fin n → ℝ} (hh : ∀ a : Fin n, h a ≠ 0) :
    ∃ U ∈ 𝓝 μ₀, ∀ μ₁ ∈ U, (∀ j : Fin d, C j μ₁ = C j μ₀) →
      ∃ α : Fin n → ℝ, (∀ j : Fin d, (fun a ↦ h a * α a) ⬝ᵥ grad (C j) μ₀ = 0) ∧
        lpComposedTransform b h α μ₀ = μ₁ := by
  let g : Fin d → Fin n → ℝ := fun j ↦ grad (C j) μ₀
  let N := lpDualOperatorMatrix b μ₀
  let K : Submodule ℝ (Fin n → ℝ) := LinearMap.ker (Matrix.toLin' N)
  have hg_mem_K : ∀ j : Fin d, g j ∈ K := fun j ↦ by
    rw [LinearMap.mem_ker, Matrix.toLin'_apply]
    exact (isCasimirInvariant_plusLiePoissonMatrix_iff_ker b (C j)).mp (hCas j) μ₀
  have hspan_eq_K : Submodule.span ℝ (Set.range g) = K :=
    Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr fun _ ⟨j, hj⟩ ↦ hj ▸ hg_mem_K j)
      (by rw [finrank_span_eq_card hLI, Fintype.card_fin, ← lpNullity_def, hNull])
  have hK_orth_zero : ∀ v ∈ K, (∀ j : Fin d, v ⬝ᵥ g j = 0) → v = 0 := fun v hv horth ↦ by
    rw [← hspan_eq_K, Submodule.mem_span_range_iff_exists_fun] at hv; obtain ⟨c, rfl⟩ := hv
    refine dotProduct_self_eq_zero.mp ?_
    rw [dotProduct_sum]
    exact Finset.sum_eq_zero fun j _ ↦ by rw [dotProduct_smul, horth j, smul_zero]
  have hN_orth : ∀ (u : Fin n → ℝ) (j : Fin d), (N *ᵥ u) ⬝ᵥ g j = 0 := fun u j ↦ by
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      lpDualOperatorMatrix_transpose, Matrix.neg_mulVec,
      (isCasimirInvariant_plusLiePoissonMatrix_iff_ker b (C j)).mp (hCas j) μ₀, neg_zero,
      zero_dotProduct]
  let P_lin : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := lpCasimirProject C μ₀
      map_add' := fun x y ↦ by
        have hc : lpCasimirProjCoeffs C μ₀ (x + y) =
            lpCasimirProjCoeffs C μ₀ x + lpCasimirProjCoeffs C μ₀ y := by
          rw [lpCasimirProjCoeffs_def, lpCasimirProjCoeffs_def, lpCasimirProjCoeffs_def,
            ← Matrix.mulVec_add]; congr 1; ext i; exact add_dotProduct x y (g i)
        rw [lpCasimirProject_def, lpCasimirProject_def, lpCasimirProject_def, hc]; ext a
        simp only [Pi.add_apply, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          add_mul, Finset.sum_add_distrib]; ring
      map_smul' := fun r x ↦ by
        have hc : lpCasimirProjCoeffs C μ₀ (r • x) = r • lpCasimirProjCoeffs C μ₀ x := by
          rw [lpCasimirProjCoeffs_def, lpCasimirProjCoeffs_def, ← Matrix.mulVec_smul]
          congr 1; ext i; exact smul_dotProduct r x (g i)
        rw [lpCasimirProject_def, lpCasimirProject_def, hc]; ext a
        simp only [RingHom.id_apply, Pi.smul_apply, Pi.sub_apply, Finset.sum_apply, smul_eq_mul]
        rw [mul_sub, Finset.mul_sum]; congr 1
        exact Finset.sum_congr rfl fun _ _ ↦ by ring }
  let P : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) := P_lin.toContinuousLinearMap
  have hP_apply : ∀ v, P v = lpCasimirProject C μ₀ v := fun _ ↦ rfl
  let Q_lin : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun v ↦ ∑ j : Fin d, (v ⬝ᵥ g j) • g j
      map_add' := fun x y ↦ by simp [add_dotProduct, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r x ↦ by simp [smul_dotProduct, mul_smul, Finset.smul_sum] }
  let Q : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) := Q_lin.toContinuousLinearMap
  have hPQ_disj : ∀ (w : Fin n → ℝ) (c : Fin d → ℝ),
      (∀ j : Fin d, w ⬝ᵥ g j = 0) → w + (∑ j : Fin d, c j • g j) = 0 →
        w = 0 ∧ ∀ j : Fin d, c j = 0 := fun w c hw hsum ↦ by
    have hmemK : ∑ j : Fin d, c j • g j ∈ K :=
      Submodule.sum_mem K fun j _ ↦ K.smul_mem (c j) (hg_mem_K j)
    have hw_eq : ∑ j : Fin d, c j • g j = -w := eq_neg_of_add_eq_zero_right hsum
    have h0 : ∑ j : Fin d, c j • g j = 0 := hK_orth_zero _ hmemK fun j ↦ by
      rw [hw_eq, neg_dotProduct, hw j, neg_zero]
    exact ⟨by rwa [h0, add_zero] at hsum, Fintype.linearIndependent_iff.mp hLI c h0⟩
  let Υ : (Fin n → ℝ) → (Fin n → ℝ) := fun μ ↦ P (μ - μ₀) + ∑ j : Fin d, (C j μ - C j μ₀) • g j
  let LΥ_lin : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) := P_lin + Q_lin
  have hLΥ_inj : Injective LΥ_lin := fun v₁ v₂ hv ↦ by
    obtain ⟨hP0, hQ0⟩ := hPQ_disj (lpCasimirProject C μ₀ (v₁ - v₂))
      (fun j ↦ (v₁ - v₂) ⬝ᵥ g j) (lpCasimirProject_dotProduct_grad_eq_zero hLI (v₁ - v₂))
      (by change LΥ_lin (v₁ - v₂) = 0; rw [map_sub, hv, sub_self])
    have hvK : v₁ - v₂ ∈ K := by
      have hsub0 : (v₁ - v₂) - ∑ j : Fin d, lpCasimirProjCoeffs C μ₀ (v₁ - v₂) j • g j = 0 := by
        rwa [lpCasimirProject_def] at hP0
      rw [sub_eq_zero.mp hsub0]
      exact Submodule.sum_mem K fun j _ ↦ K.smul_mem _ (hg_mem_K j)
    exact sub_eq_zero.mp (hK_orth_zero (v₁ - v₂) hvK hQ0)
  let LΥ_equiv : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ) :=
    (LinearEquiv.ofInjectiveEndo LΥ_lin hLΥ_inj).toContinuousLinearEquiv
  have hΥ_strict : HasStrictFDerivAt Υ (LΥ_equiv : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) μ₀ := by
    have h1 : HasStrictFDerivAt (fun μ ↦ P (μ - μ₀)) P μ₀ := by
      simpa using P.hasStrictFDerivAt.comp μ₀
        ((hasStrictFDerivAt_id μ₀).fun_sub (hasStrictFDerivAt_const μ₀ μ₀))
    have h2 : HasStrictFDerivAt (fun μ ↦ ∑ j : Fin d, (C j μ - C j μ₀) • g j) Q μ₀ := by
      refine (HasStrictFDerivAt.fun_sum (u := Finset.univ) fun j _ ↦
        (((hContDiff j).hasStrictFDerivAt (hDiff j μ₀).hasFDerivAt one_ne_zero).fun_sub
          (hasStrictFDerivAt_const (C j μ₀) μ₀)).smul_const (g j)).congr_fderiv ?_
      ext v a
      simp only [sum_apply, ContinuousLinearMap.smulRight_apply, sub_zero,
        fderiv_apply_eq_dotProduct_grad, dotProduct_comm _ v, Q, Q_lin, g,
        LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply]
    exact (h1.fun_add h2).congr_fderiv (by ext v a; rfl)
  let eΥ := hΥ_strict.toOpenPartialHomeomorph Υ
  have hU₀_nhds : eΥ.source ∈ 𝓝 μ₀ :=
    eΥ.open_source.mem_nhds hΥ_strict.mem_toOpenPartialHomeomorph_source
  let scaleInv : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
    (Matrix.toLin' (Matrix.diagonal fun a ↦ (h a)⁻¹)).toContinuousLinearMap
  have hscale_apply : ∀ (u : Fin n → ℝ) (a : Fin n), scaleInv u a = (h a)⁻¹ * u a := fun u a ↦ by
    change (Matrix.diagonal (fun c ↦ (h c)⁻¹) *ᵥ u) a = _
    simp [Matrix.mulVec, Matrix.diagonal, dotProduct]
  let Φ : (Fin n → ℝ) → (Fin n → ℝ) := fun u ↦ lpComposedTransform b h (scaleInv u) μ₀
  have hΦ0 : Φ 0 = μ₀ := by simp [Φ]
  have hΦ_strict : HasStrictFDerivAt Φ (Matrix.toLin' N).toContinuousLinearMap 0 := by
    have hstep0 : HasStrictFDerivAt (fun α : Fin n → ℝ ↦ lpComposedTransform b h α μ₀)
        (lpComposedLinearDeriv b h μ₀) (scaleInv 0) := by
      rw [map_zero]; exact hasStrictFDerivAt_lpComposedTransform_zero b h μ₀
    refine (hstep0.comp (0 : Fin n → ℝ) scaleInv.hasStrictFDerivAt).congr_fderiv ?_
    ext v a; simp only [ContinuousLinearMap.comp_apply, lpComposedLinearDeriv_apply, hscale_apply,
      LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply]
    congr 1; ext c; exact mul_inv_cancel_left₀ (hh c) (v c)
  let Ψ : (Fin n → ℝ) → (Fin n → ℝ) := fun u ↦ P (Φ u - μ₀) + Q u
  have hΨ0 : Ψ 0 = 0 := by simp [Ψ, hΦ0]
  let LΨ_lin : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) := Matrix.toLin' N + Q_lin
  have hLΨ_inj : Injective LΨ_lin := fun v₁ v₂ hv ↦ by
    obtain ⟨hN0, hQ0⟩ := hPQ_disj (N *ᵥ (v₁ - v₂)) (fun j ↦ (v₁ - v₂) ⬝ᵥ g j)
      (hN_orth (v₁ - v₂)) (by change LΨ_lin (v₁ - v₂) = 0; rw [map_sub, hv, sub_self])
    exact sub_eq_zero.mp (hK_orth_zero (v₁ - v₂)
      (by rwa [LinearMap.mem_ker, Matrix.toLin'_apply]) hQ0)
  let LΨ_equiv : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ) :=
    (LinearEquiv.ofInjectiveEndo LΨ_lin hLΨ_inj).toContinuousLinearEquiv
  have hΨ_strict : HasStrictFDerivAt Ψ (LΨ_equiv : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) 0 := by
    have hsub_strict : HasStrictFDerivAt (fun u ↦ Φ u - μ₀)
        (Matrix.toLin' N).toContinuousLinearMap 0 :=
      (hΦ_strict.fun_sub (hasStrictFDerivAt_const μ₀ (0 : Fin n → ℝ))).congr_fderiv (sub_zero _)
    refine ((P.hasStrictFDerivAt.comp (0 : Fin n → ℝ) hsub_strict).fun_add
      Q.hasStrictFDerivAt).congr_fderiv ?_
    ext v a; have hPN : P (N *ᵥ v) = N *ᵥ v := lpCasimirProject_eq_self_of_orth (hN_orth v)
    change (P (N *ᵥ v) + Q v) a = (N *ᵥ v + Q v) a; rw [hPN]
  let invΨ := hΨ_strict.localInverse Ψ LΨ_equiv 0
  have hinv_right : ∀ᶠ y in 𝓝 (0 : Fin n → ℝ), Ψ (invΨ y) = y := by
    simpa only [hΨ0] using hΨ_strict.eventually_right_inverse
  have hinv_tendsto : Tendsto invΨ (𝓝 (0 : Fin n → ℝ)) (𝓝 (0 : Fin n → ℝ)) := by
    simpa only [hΨ0] using hΨ_strict.localInverse_tendsto
  have hV_nhds : {y : Fin n → ℝ | Ψ (invΨ y) = y ∧ Φ (invΨ y) ∈ eΥ.source} ∈ 𝓝 0 :=
    hinv_right.and (hinv_tendsto.eventually
      (hΦ_strict.continuousAt.eventually (hΦ0.symm ▸ hU₀_nhds)))
  let projShift : (Fin n → ℝ) → (Fin n → ℝ) := fun μ ↦ P (μ - μ₀)
  have hproj_cont : ContinuousAt projShift μ₀ :=
    (P.continuous.comp (continuous_id.sub continuous_const)).continuousAt
  refine ⟨eΥ.source ∩ projShift ⁻¹' {y | Ψ (invΨ y) = y ∧ Φ (invΨ y) ∈ eΥ.source},
    Filter.inter_mem hU₀_nhds (hproj_cont.preimage_mem_nhds (by simpa [projShift] using hV_nhds)),
    fun μ₁ ⟨hμ₁_U₀, hΨ_eq, hΦu_U₀⟩ hCeq ↦ ?_⟩
  let u := invΨ (projShift μ₁)
  change Ψ u = P (μ₁ - μ₀) at hΨ_eq; change Φ u ∈ eΥ.source at hΦu_U₀
  have hdiff_PQ : (P (Φ u - μ₀) - P (μ₁ - μ₀)) + Q u = 0 := by
    calc (P (Φ u - μ₀) - P (μ₁ - μ₀)) + Q u = Ψ u - P (μ₁ - μ₀) := by dsimp [Ψ]; abel
      _ = 0 := sub_eq_zero.mpr hΨ_eq
  have horth_diff : ∀ j : Fin d, (P (Φ u - μ₀) - P (μ₁ - μ₀)) ⬝ᵥ g j = 0 := fun j ↦ by
    rw [sub_dotProduct, hP_apply, hP_apply, lpCasimirProject_dotProduct_grad_eq_zero hLI,
      lpCasimirProject_dotProduct_grad_eq_zero hLI, sub_zero]
  obtain ⟨hP_sub0, hu_orth⟩ := hPQ_disj (P (Φ u - μ₀) - P (μ₁ - μ₀))
    (fun j ↦ u ⬝ᵥ g j) horth_diff hdiff_PQ
  refine ⟨scaleInv u, fun j ↦ ?_, eΥ.injOn hΦu_U₀ hμ₁_U₀ ?_⟩
  · have hmul : (fun a ↦ h a * scaleInv u a) = u :=
      funext fun a ↦ (hscale_apply u a).symm ▸ mul_inv_cancel_left₀ (hh a) (u a)
    rw [hmul]; exact hu_orth j
  · change Υ (Φ u) = Υ μ₁
    have hCas_Φ : ∀ j : Fin d, C j (Φ u) = C j μ₀ := fun j ↦
      lpComposedTransform_conserves_casimir b (hCas j) (hDiff j) h (scaleInv u) μ₀
    simp only [Υ, sub_eq_zero.mp hP_sub0, hCas_Φ, hCeq, sub_self, zero_smul, Finset.sum_const_zero]

/-- **Exceptional-Orbit Non-Reachability on `SE(3)`**: at the exceptional momentum
`y₀ = se3State ![0, 0, 1] 0` (where `nullity = 4 > 2`), for every `ε > 0` the nearby state
`y_ε = se3State ![0, 0, 1 + ε] 0` agrees with `y₀` on *every* differentiable Casimir invariant of
`se3PoissonField`, yet no `g : SpecialEuclideanThree` maps `y₀` to `y_ε` under `se3CoadjointMap`. -/
theorem se3_exceptional_casimir_not_reachable {ε : ℝ} (hε : 0 < ε) :
    let y₀ := se3State ![0, 0, 1] 0
    let yε := se3State ![0, 0, 1 + ε] 0
    (∀ C : (Fin 6 → ℝ) → ℝ, IsCasimirInvariant se3PoissonField C → Differentiable ℝ C →
      C yε = C y₀) ∧
      ¬∃ g : SpecialEuclideanThree, se3CoadjointMap g y₀ = yε := by
  intro y₀ yε; refine ⟨fun C hCas hDiff ↦ ?_, ?_⟩
  · let δ : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1)⁻¹
    have hδ_ne : ∀ k : ℕ, δ k ≠ 0 := fun k ↦ by dsimp [δ]; positivity
    have hδ_tendsto : Tendsto δ atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hstate_tendsto : ∀ m : Fin 3 → ℝ,
        Tendsto (fun k : ℕ ↦ se3State m ![δ k, 0, 0]) atTop (𝓝 (se3State m 0)) := fun m ↦ by
      rw [tendsto_pi_nhds]; intro i
      by_cases hi : i.1 < 3
      · rw [show i = Fin.castAdd 3 ⟨i.1, hi⟩ from rfl]; simp only [se3State_castAdd]
        exact tendsto_const_nhds
      · obtain ⟨j, rfl⟩ : ∃ j : Fin 3, i = j.addNat 3 :=
          ⟨⟨i.1 - 3, by omega⟩, Fin.ext (by simp; omega)⟩
        simp only [se3State_addNat, Pi.zero_apply]
        fin_cases j
        · exact hδ_tendsto
        · exact tendsto_const_nhds
        · exact tendsto_const_nhds
    have hseq_eq : ∀ k : ℕ,
        C (se3State ![0, 0, 1 + ε] ![δ k, 0, 0]) = C (se3State ![0, 0, 1] ![δ k, 0, 0]) :=
      fun k ↦ by
        let b_k : Fin 3 → ℝ := ![0, ε / δ k, 0]
        let p_k : Fin 3 → ℝ := ![δ k, 0, 0]
        have h1 :=
          hCas.eq_of_hasDerivAt hDiff (se3ShearFlow_solves_linShearHam b_k ![0, 0, 1] p_k).2 1
        have hend : (![0, 0, 1] : Fin 3 → ℝ) - ((1 : ℝ) • b_k) ⨯₃ p_k = ![0, 0, 1 + ε] := by
          ext i; fin_cases i
          · simp [b_k, p_k]
          · simp [b_k, p_k]
          · simp [b_k, p_k, hδ_ne k]
        have hstart : (![0, 0, 1] : Fin 3 → ℝ) - ((0 : ℝ) • b_k) ⨯₃ p_k = ![0, 0, 1] := by
          ext i; fin_cases i <;> simp [b_k, p_k]
        rwa [hend, hstart] at h1
    have ht1 : Tendsto (fun k : ℕ ↦ C (se3State ![0, 0, 1 + ε] ![δ k, 0, 0])) atTop (𝓝 (C yε)) :=
      (hDiff.continuous.tendsto yε).comp (hstate_tendsto ![0, 0, 1 + ε])
    have ht0 : Tendsto (fun k : ℕ ↦ C (se3State ![0, 0, 1] ![δ k, 0, 0])) atTop (𝓝 (C y₀)) :=
      (hDiff.continuous.tendsto y₀).comp (hstate_tendsto ![0, 0, 1])
    rw [funext hseq_eq] at ht1; exact tendsto_nhds_unique ht1 ht0
  · rintro ⟨⟨Λ, tr⟩, hg⟩
    have hm : se3AngMom (se3CoadjointMap ⟨Λ, tr⟩ y₀) = Λ.1 *ᵥ ![0, 0, 1] := by
      simp [y₀, se3CoadjointMap_apply]
    have horth : (Λ.1 *ᵥ ![0, 0, 1]) ⬝ᵥ (Λ.1 *ᵥ ![0, 0, 1]) = 1 := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
        (Matrix.mem_orthogonalGroup_iff' _ _).mp Λ.2.1, Matrix.one_mulVec]
      simp [dotProduct, Fin.sum_univ_three]
    have hrhs : se3AngMom yε ⬝ᵥ se3AngMom yε = (1 + ε) ^ 2 := by
      simp [yε, dotProduct, Fin.sum_univ_three]; ring
    have heq : (1 : ℝ) = (1 + ε) ^ 2 := by
      calc (1 : ℝ) = (Λ.1 *ᵥ ![0, 0, 1]) ⬝ᵥ (Λ.1 *ᵥ ![0, 0, 1]) := horth.symm
        _ = se3AngMom yε ⬝ᵥ se3AngMom yε := by rw [← hm, hg]
        _ = (1 + ε) ^ 2 := hrhs
    nlinarith

end LocalCompleteness

/-! ### 5. Pointwise Loss and Learned Neural-Network Rollout -/

section LossAndRollout
variable {n : ℕ} {L : Type*} [LieRing L] [LieAlgebra ℝ L]

/-- Individual squared Euclidean loss `‖𝕋(α) μ₀ - μ_f‖²` for fitting `α` to a data pair
`(μ₀, μ_f)`. -/
def lpPointwiseLoss (b : Module.Basis (Fin n) ℝ L) (h μ₀ μf α : Fin n → ℝ) : ℝ :=
  (lpComposedTransform b h α μ₀ - μf) ⬝ᵥ (lpComposedTransform b h α μ₀ - μf)
theorem lpPointwiseLoss_def (b : Module.Basis (Fin n) ℝ L) (h μ₀ μf α : Fin n → ℝ) :
    lpPointwiseLoss b h μ₀ μf α =
      (lpComposedTransform b h α μ₀ - μf) ⬝ᵥ (lpComposedTransform b h α μ₀ - μf) := by rfl
@[simp, grind =] theorem lpPointwiseLoss_apply (b : Module.Basis (Fin n) ℝ L)
    (h μ₀ μf α : Fin n → ℝ) : lpPointwiseLoss b h μ₀ μf α =
      (lpComposedTransform b h α μ₀ - μf) ⬝ᵥ (lpComposedTransform b h α μ₀ - μf) := by rfl

/-- Nonnegativity `0 ≤ lpPointwiseLoss b h μ₀ μf α`. -/
theorem lpPointwiseLoss_nonneg (b : Module.Basis (Fin n) ℝ L) (h μ₀ μf α : Fin n → ℝ) :
    0 ≤ lpPointwiseLoss b h μ₀ μf α := Matrix.dotProduct_self_nonneg _

/-- Exact-fit characterization: `lpPointwiseLoss b h μ₀ μf α = 0` iff
`lpComposedTransform b h α μ₀ = μf`. -/
theorem lpPointwiseLoss_eq_zero_iff (b : Module.Basis (Fin n) ℝ L) (h μ₀ μf α : Fin n → ℝ) :
    lpPointwiseLoss b h μ₀ μf α = 0 ↔ lpComposedTransform b h α μ₀ = μf :=
  dotProduct_self_eq_zero.trans sub_eq_zero

/-- Single learned LPNet prediction step `μ ↦ 𝕋(NN(μ)) μ` for an arbitrary parameter predictor
`nn : (Fin n → ℝ) → (Fin n → ℝ)`. -/
def lpNetStep (b : Module.Basis (Fin n) ℝ L) (h : Fin n → ℝ)
    (nn : (Fin n → ℝ) → (Fin n → ℝ)) (μ : Fin n → ℝ) : Fin n → ℝ :=
  lpComposedTransform b h (nn μ) μ
theorem lpNetStep_def (b : Module.Basis (Fin n) ℝ L) (h : Fin n → ℝ)
    (nn : (Fin n → ℝ) → (Fin n → ℝ)) :
    lpNetStep b h nn = fun μ ↦ lpComposedTransform b h (nn μ) μ := by rfl
@[simp, grind =] theorem lpNetStep_apply (b : Module.Basis (Fin n) ℝ L) (h : Fin n → ℝ)
    (nn : (Fin n → ℝ) → (Fin n → ℝ)) (μ : Fin n → ℝ) :
    lpNetStep b h nn μ = lpComposedTransform b h (nn μ) μ := by rfl

/-- Iterated LPNet rollout `μ_k = (lpNetStep b h nn)^[k] μ₀`. -/
def lpNetTrajectory (b : Module.Basis (Fin n) ℝ L) (h : Fin n → ℝ)
    (nn : (Fin n → ℝ) → (Fin n → ℝ)) (μ₀ : Fin n → ℝ) (k : ℕ) : Fin n → ℝ :=
  (lpNetStep b h nn)^[k] μ₀
theorem lpNetTrajectory_def (b : Module.Basis (Fin n) ℝ L) (h : Fin n → ℝ)
    (nn : (Fin n → ℝ) → (Fin n → ℝ)) (μ₀ : Fin n → ℝ) :
    lpNetTrajectory b h nn μ₀ = fun k ↦ (lpNetStep b h nn)^[k] μ₀ := by rfl
@[simp, grind =] theorem lpNetTrajectory_apply (b : Module.Basis (Fin n) ℝ L) (h : Fin n → ℝ)
    (nn : (Fin n → ℝ) → (Fin n → ℝ)) (μ₀ : Fin n → ℝ) (k : ℕ) :
    lpNetTrajectory b h nn μ₀ k = (lpNetStep b h nn)^[k] μ₀ := by rfl

/-- Initial condition `μ_0 = μ₀` of `lpNetTrajectory`. -/
theorem lpNetTrajectory_zero (b : Module.Basis (Fin n) ℝ L) (h : Fin n → ℝ)
    (nn : (Fin n → ℝ) → (Fin n → ℝ)) (μ₀ : Fin n → ℝ) :
    lpNetTrajectory b h nn μ₀ 0 = μ₀ := by rfl

/-- One-step rollout recursion `μ_{k+1} = 𝕋(NN(μ_k)) μ_k`. -/
theorem lpNetTrajectory_succ (b : Module.Basis (Fin n) ℝ L) (h : Fin n → ℝ)
    (nn : (Fin n → ℝ) → (Fin n → ℝ)) (μ₀ : Fin n → ℝ) (k : ℕ) :
    lpNetTrajectory b h nn μ₀ (k + 1) =
      lpComposedTransform b h (nn (lpNetTrajectory b h nn μ₀ k))
        (lpNetTrajectory b h nn μ₀ k) := by
  rw [lpNetTrajectory_apply, Function.iterate_succ_apply', lpNetStep_apply, lpNetTrajectory_apply]

/-- **Unconditional Rollout Casimir Conservation**: for *every* neural network
`nn : (Fin n → ℝ) → (Fin n → ℝ)` (regardless of approximation error) and every step `k : ℕ`,
`lpNetTrajectory b h nn μ₀ k` conserves every differentiable Casimir `C` identically. -/
theorem lpNetTrajectory_conserves_casimir (b : Module.Basis (Fin n) ℝ L)
    {C : (Fin n → ℝ) → ℝ} (hC : IsCasimirInvariant (plusLiePoissonMatrix b) C)
    (hCd : Differentiable ℝ C) (h : Fin n → ℝ) (nn : (Fin n → ℝ) → (Fin n → ℝ))
    (μ₀ : Fin n → ℝ) (k : ℕ) :
    C (lpNetTrajectory b h nn μ₀ k) = C μ₀ := by
  induction k with
  | zero => rfl
  | succ k ih => rw [lpNetTrajectory_succ, lpComposedTransform_conserves_casimir b hC hCd, ih]

/-- **Unconditional Rollout Coadjoint-Orbit Preservation**: for *every* neural network
`nn : (Fin n → ℝ) → (Fin n → ℝ)` and every step `k : ℕ`, `lpNetTrajectory b h nn μ₀ k` remains
inside `rightCoadjointOrbit (lieDualCoordCLE b μ₀)`. -/
theorem lieDualCoordCLE_lpNetTrajectory_mem_rightCoadjointOrbit
    {E H G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace G] [ChartedSpace H G]
    [Group G] [LieGroup I ∞ G] [T2Space G]
    (b : Module.Basis (Fin n) ℝ (GroupLieAlgebra I G)) (h : Fin n → ℝ)
    (nn : (Fin n → ℝ) → (Fin n → ℝ)) (μ₀ : Fin n → ℝ) (k : ℕ) :
    lieDualCoordCLE b (lpNetTrajectory b h nn μ₀ k) ∈
      rightCoadjointOrbit (lieDualCoordCLE b μ₀) := by
  induction k with
  | zero => exact mem_rightCoadjointOrbit_self _
  | succ k ih =>
    obtain ⟨g, hg⟩ := (mem_rightCoadjointOrbit_iff _ _).mp ih
    rw [lpNetTrajectory_succ, lieDualCoordCLE_lpComposedTransform_eq_rightCoadjoint, ← hg,
      ← rightCoadjoint_mul]
    exact rightCoadjoint_mem_rightCoadjointOrbit _ _

end LossAndRollout

end Papers.arxiv_2308_15349
