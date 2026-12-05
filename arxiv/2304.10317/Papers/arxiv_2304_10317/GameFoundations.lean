module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sachin Kumar Danisetty, Santhosh Reddy
   Mylaram, Pawan Kumar, "Adaptive Consensus Optimization Method for GANs", arXiv:2304.10317
   (v1), https://arxiv.org/abs/2304.10317v1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.DiscreteStability.Ostrowski
public import Papers.arxiv_2304_10317.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.LinearAlgebra.Charpoly.ToMatrix

/-!
# Sections 1–2 & Table 1 Foundations: Smooth Zero-Sum Games, Fixed-Point Stability, and Updates

Formalizes Sections 1, 2, and Table 1 of S. K. Danisetty, S. R. Mylaram, and P. Kumar,
*Adaptive Consensus Optimization Method for GANs* (`arXiv:2304.10317v1`):

- **Section 2**: equivalence of min-max saddle
  points and zero-sum local Nash equilibria, symmetry of mixed Hessians, Lemma 2.1 characterizing
  quadratic negative semi-definiteness of `V'(x, y)`, and Corollary 2.2 giving second-order
  necessary and sufficient conditions for local Nash equilibria.
- **Section 2.1**: Ostrowski's local convergence
  and R-linear rate `O(r^k)` (`r ∈ (ρ(F'(p̄)), 1)`), exact spectral-radius rate `O(ρ^k)` under `C^2`
  diagonalizability, genuine counterexamples (`proposition_2_3_counterexample_jordan`,
  `proposition_2_3_counterexample_superlinear`) refuting the unperturbed `O(|λ_max|^k)` bound when
  `F'(p̄)` is defective or `λ_max = 0`, Lemma 2.4 (`eqn:boundh`), and Euler fixed-point convergence.
- **Table 1**: unconditional positive definiteness and invertibility of
  the CGD resolvent, uniqueness of implicit ACOM steps, and zero-sum antisymmetry of
  `acomGradUpdateY`.

## Main declarations

- `isTwoPlayerLocalNashEq_zeroSum_iff`, `isTwoPlayerLocalNashEq_minMax_iff`,
  `twoPlayerVectorField_zeroSum`, `hessianYX_eq_transpose_hessianXY`, `twoPlayerJacobian_zeroSum`.
- `lemma_2_1_zeroSumJacobian_isQuadNegSemidef_iff`, `zeroSumJacobian_isQuadNegDef_iff`,
  `corollary_2_2_necessity`, `corollary_2_2_strictSufficiency`, `corollary_2_2_sufficiency`.
- `proposition_2_3_fixedPoint_tendsto`, `proposition_2_3_fixedPoint_isBigO`,
  `proposition_2_3_fixedPoint_diagonalizable`, `proposition_2_3_counterexample_jordan`,
  `proposition_2_3_counterexample_superlinear`, `lemma_2_4_step_bound_iff`,
  `eulerStepMap_isFixedPt_iff`, `eulerStepMap_local_convergence`.
- `cgdResolvent_isQuadPosDef`, `cgdResolvent_isUnit`, `isAcomImplicitUpdate_iff`,
  `isAcomImplicitUpdate_unique`, `acomGradUpdateY_zeroSum`.

## Source correspondence

- `paper_arxiv.tex:5` (`\eqref{minmax}`): `isTwoPlayerLocalNashEq_minMax_iff`.
- `paper_arxiv.tex:28-45`: `cgdResolvent_isQuadPosDef`,
  `cgdResolvent_isUnit`, `isAcomImplicitUpdate_iff`, `isAcomImplicitUpdate_unique`.
- `paper_arxiv.tex:82-88`:
  `lemma_2_1_zeroSumJacobian_isQuadNegSemidef_iff`, `zeroSumJacobian_isQuadNegDef_iff`.
- `paper_arxiv.tex:89-94`: `corollary_2_2_necessity`,
  `corollary_2_2_strictSufficiency`, `corollary_2_2_sufficiency`.
- `paper_arxiv.tex:99-110`: `proposition_2_3_fixedPoint_tendsto`,
  `proposition_2_3_fixedPoint_isBigO`, `proposition_2_3_fixedPoint_diagonalizable`,
  `proposition_2_3_counterexample_jordan`, `proposition_2_3_counterexample_superlinear`.
- `paper_arxiv.tex:115-128`: `lemma_2_4_step_bound_iff`,
  `eulerStepMap_isFixedPt_iff`, `eulerStepMap_local_convergence`.

## Formalization Notes

In Proposition 2.3 (`\label{prop:fixedpoint}`, `paper_arxiv.tex:99-107`), the literal bound
`|F^{(k)}(p₀) - p̄| ∈ O(|λ_max|^k)` requires either an arbitrarily small slack `r > |λ_max|`
(`proposition_2_3_fixedPoint_isBigO`) or `C^2` diagonalizability with `|λ_max| > 0`
(`proposition_2_3_fixedPoint_diagonalizable`); `proposition_2_3_counterexample_jordan` and
`proposition_2_3_counterexample_superlinear` give smooth self-maps refuting unperturbed
`O(|λ_max|^k)` under all stated hypotheses. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2304_10317

open Matrix
open scoped Topology Gradient

/-! ### Section 2: Zero-Sum Specialization, Block Definiteness, and Second-Order Criteria -/

/-- Equivalence between `IsTwoPlayerLocalNashEq f (-f)` and `GameTheory.IsLocalNashEq f`. -/
theorem isTwoPlayerLocalNashEq_zeroSum_iff {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) :
    IsTwoPlayerLocalNashEq f (fun p ↦ -f p) x y ↔ GameTheory.IsLocalNashEq f x y := by
  simp only [isTwoPlayerLocalNashEq_iff, GameTheory.isLocalNashEq_iff]
  exact and_congr Iff.rfl ⟨fun h ↦ by simpa using h.neg, fun h ↦ by simpa using h.neg⟩

/-- Equivalence between `IsTwoPlayerLocalNashEq (-f) f` and a local min-max saddle point of `f`.
-/
theorem isTwoPlayerLocalNashEq_minMax_iff {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) :
    IsTwoPlayerLocalNashEq (fun p ↦ -f p) f x y ↔ IsMinMaxLocalSaddlePt f x y := by
  simp only [isTwoPlayerLocalNashEq_iff, isMinMaxLocalSaddlePt_iff]
  exact and_congr ⟨fun h ↦ by simpa using h.neg, fun h ↦ by simpa using h.neg⟩ Iff.rfl

/-- On a zero-sum game `g = -f`, `twoPlayerVectorField f (-f)` coincides with
`GameTheory.zeroSumVectorField f`. -/
theorem twoPlayerVectorField_zeroSum {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ) :
    twoPlayerVectorField f (fun p ↦ -f p) = GameTheory.zeroSumVectorField f := by
  ext1 p
  refine Prod.ext ?_ ?_
  · rw [twoPlayerVectorField_fst, GameTheory.zeroSumVectorField_fst]
  · rw [twoPlayerVectorField_snd, GameTheory.zeroSumVectorField_snd]
    have hfd : fderiv ℝ (fun y' ↦ -f (p.1, y')) p.2 = -fderiv ℝ (fun y' ↦ f (p.1, y')) p.2 :=
      fderiv_neg
    simp only [gradient, hfd, map_neg]

/-- When `f` is `C^2` at `(x, y)`, mixed partial derivatives commute:
`D_{yx}^2 f(x, y) = (D_{xy}^2 f(x, y))ᵀ`. -/
theorem hessianYX_eq_transpose_hessianXY {m n : ℕ}
    {f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin m)} {y : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 f (x, y)) :
    hessianYX f x y = (GameTheory.hessianXY f x y)ᵀ := by
  ext j i
  simp only [hessianYX_apply, GameTheory.hessianXY_apply, Matrix.transpose_apply]
  exact hf.isSymmSndFDerivAt (by norm_num) |>.eq
    (0, EuclideanSpace.single j (1 : ℝ)) (EuclideanSpace.single i (1 : ℝ), 0)

/-- For a `C^2` zero-sum game `g = -f`, `twoPlayerJacobian f (-f) x y` coincides with
`GameTheory.zeroSumJacobian f x y = [[D_{xx}^2 f, D_{xy}^2 f], [-D_{yx}^2 f, -D_{yy}^2 f]]`. -/
theorem twoPlayerJacobian_zeroSum {m n : ℕ}
    {f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin m)} {y : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 f (x, y)) :
    twoPlayerJacobian f (fun p ↦ -f p) x y = GameTheory.zeroSumJacobian f x y := by
  rw [twoPlayerJacobian_def, GameTheory.zeroSumJacobian_def, GameTheory.zeroSumGameBlockMatrix_def]
  have hdiff2 : DifferentiableAt ℝ (fderiv ℝ f) (x, y) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hneg2 : HasFDerivAt (fun p ↦ -fderiv ℝ f p) (-fderiv ℝ (fderiv ℝ f) (x, y)) (x, y) :=
    hdiff2.hasFDerivAt.neg
  have hfd2_neg : fderiv ℝ (fderiv ℝ fun p ↦ -f p) (x, y) =
      -fderiv ℝ (fderiv ℝ f) (x, y) := by
    have heq : (fderiv ℝ fun p ↦ -f p) = fun p ↦ -fderiv ℝ f p :=
      funext fun _ ↦ fderiv_neg
    rw [heq, hneg2.fderiv]
  congr 1
  · ext j i
    simp only [hessianYX_apply, Matrix.neg_apply, Matrix.transpose_apply,
      GameTheory.hessianXY_apply]
    rw [hfd2_neg, neg_apply, neg_apply, neg_inj]
    exact hf.isSymmSndFDerivAt (by norm_num) |>.eq
      (0, EuclideanSpace.single j (1 : ℝ)) (EuclideanSpace.single i (1 : ℝ), 0)
  · ext j l
    simp only [GameTheory.hessianYY_def, Optimization.hessianMatrix_apply, Matrix.neg_apply]
    have hslice : ContDiffAt ℝ 2 (fun y' ↦ f (x, y')) y :=
      hf.comp y (contDiffAt_const.prodMk contDiffAt_id)
    have hdiff : DifferentiableAt ℝ (fderiv ℝ fun y' ↦ f (x, y')) y :=
      (hslice.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have hneg_slice : HasFDerivAt (fun y' ↦ -fderiv ℝ (fun y' ↦ f (x, y')) y')
        (-fderiv ℝ (fderiv ℝ fun y' ↦ f (x, y')) y) y :=
      hdiff.hasFDerivAt.neg
    have heq : (fderiv ℝ fun y' ↦ -f (x, y')) = fun y' ↦ -fderiv ℝ (fun y' ↦ f (x, y')) y' :=
      funext fun _ ↦ fderiv_neg
    rw [heq, hneg_slice.fderiv]
    rfl

/-- For a zero-sum game `g = -f`, `V'(x, y)` is quadratic negative semi-definite if and only if
`D_{xx}^2 f(x, y)` is quadratic negative semi-definite and `D_{yy}^2 f(x, y)` is quadratic
positive semi-definite. -/
theorem lemma_2_1_zeroSumJacobian_isQuadNegSemidef_iff {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) :
    GameTheory.IsQuadNegSemidef (GameTheory.zeroSumJacobian f x y) ↔
      GameTheory.IsQuadNegSemidef (GameTheory.hessianXX f x y) ∧
        GameTheory.IsQuadPosSemidef (GameTheory.hessianYY f x y) :=
  GameTheory.isQuadNegSemidef_zeroSumJacobian_iff f x y

/-- Strict block characterization: `V'(x, y)` is quadratic negative definite if and only if
`D_{xx}^2 f(x, y)` is quadratic negative definite and `D_{yy}^2 f(x, y)` is quadratic positive
definite. -/
theorem zeroSumJacobian_isQuadNegDef_iff {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) :
    GameTheory.IsQuadNegDef (GameTheory.zeroSumJacobian f x y) ↔
      GameTheory.IsQuadNegDef (GameTheory.hessianXX f x y) ∧
        GameTheory.IsQuadPosDef (GameTheory.hessianYY f x y) :=
  GameTheory.isQuadNegDef_zeroSumJacobian_iff f x y

/-- Second-order necessary condition: for any local Nash equilibrium `(x, y)` of a `C^2` zero-sum
game `g = -f`, `V'(x, y)` is quadratic negative semi-definite. -/
theorem corollary_2_2_necessity {m n : ℕ}
    {f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin m)} {y : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 f (x, y))
    (hNash : IsTwoPlayerLocalNashEq f (fun p ↦ -f p) x y) :
    GameTheory.IsQuadNegSemidef (GameTheory.zeroSumJacobian f x y) :=
  (((isTwoPlayerLocalNashEq_zeroSum_iff f x y).mp hNash).isQuadNegSemidef_zeroSumJacobian hf).2

/-- Strict second-order sufficient condition: if `(x, y)` is a stationary point of `V(x, y)` and
`V'(x, y)` is quadratic negative definite, then `(x, y)` is a strict local Nash equilibrium. -/
theorem corollary_2_2_strictSufficiency {m n : ℕ}
    {f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin m)} {y : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 f (x, y))
    (hv0 : twoPlayerVectorField f (fun p ↦ -f p) (x, y) = 0)
    (hneg : GameTheory.IsQuadNegDef (GameTheory.zeroSumJacobian f x y)) :
    GameTheory.IsStrictLocalNashEq f x y := by
  have hv0' : GameTheory.zeroSumVectorField f (x, y) = 0 := by
    rwa [← twoPlayerVectorField_zeroSum]
  exact GameTheory.isStrictLocalNashEq_of_zeroSumVectorField_eq_zero_of_isQuadNegDef hf hv0' hneg

/-- Second-order sufficient condition: if `(x, y)` is a stationary point of `V(x, y)` and
`V'(x, y)` is quadratic negative definite, then `(x, y)` is a local Nash equilibrium of the
zero-sum game `g = -f`. -/
theorem corollary_2_2_sufficiency {m n : ℕ}
    {f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin m)} {y : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 f (x, y))
    (hv0 : twoPlayerVectorField f (fun p ↦ -f p) (x, y) = 0)
    (hneg : GameTheory.IsQuadNegDef (GameTheory.zeroSumJacobian f x y)) :
    IsTwoPlayerLocalNashEq f (fun p ↦ -f p) x y :=
  (isTwoPlayerLocalNashEq_zeroSum_iff f x y).mpr
    (corollary_2_2_strictSufficiency hf hv0 hneg).isLocalNashEq

/-! ### Section 2.1: Fixed-Point Iteration Theorems and Counterexamples -/

/-- Local fixed-point convergence: if `F : ℝ^n → ℝ^n` is `C^1` on an open set `Ω` around a fixed
point `p̄ ∈ Ω` (`F p̄ = p̄`) and all complexified eigenvalues of `F'(p̄)` have modulus `< 1`, then
there exists an invariant open neighborhood `U ⊆ Ω` of `p̄` (`Set.MapsTo F U U`) such that
`F^[k] p₀ → p̄` as `k → ∞` for all `p₀ ∈ U`. -/
theorem proposition_2_3_fixedPoint_tendsto {n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {pbar : EuclideanSpace ℝ (Fin n)} (hpΩ : pbar ∈ Ω)
    (hF : ContDiffOn ℝ 1 F Ω) (hfix : F pbar = pbar)
    (hspec : ∀ μ ∈ Dynamics.complexifiedSpectrum (fderiv ℝ F pbar).toLinearMap, ‖μ‖ < 1) :
    ∃ U ⊆ Ω, IsOpen U ∧ pbar ∈ U ∧ Set.MapsTo F U U ∧
      ∀ p₀ ∈ U, Filter.Tendsto (fun k ↦ F^[k] p₀) Filter.atTop (𝓝 pbar) := by
  have hC1 : ContDiffAt ℝ 1 F pbar := hF.contDiffAt (hΩ.mem_nhds hpΩ)
  have hatt : Dynamics.IsDiscreteAttractingPt F pbar :=
    ⟨hfix, hC1.differentiableAt one_ne_zero, hspec⟩
  rcases Dynamics.exists_isOpen_tendsto_iterate_of_isDiscreteAttractingPt hΩ hpΩ hatt with
    ⟨_, _, U, hU_sub, hU_open, hpU, hmaps, _, _, htend⟩
  exact ⟨U, hU_sub, hU_open, hpU, hmaps, htend⟩

/-- Ostrowski R-linear convergence rate: for every `r < 1` strictly exceeding all complexified
eigenvalue moduli of `F'(p̄)`, there exists an invariant open neighborhood `U ⊆ Ω` of `p̄`
(`Set.MapsTo F U U`) on which `F^[k] p₀ - p̄ = O(r^k)` as `k → ∞`. -/
theorem proposition_2_3_fixedPoint_isBigO {n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {pbar : EuclideanSpace ℝ (Fin n)} (hpΩ : pbar ∈ Ω)
    (hF : ContDiffOn ℝ 1 F Ω) (hfix : F pbar = pbar)
    {r : ℝ} (hr : r < 1)
    (hspec : ∀ μ ∈ Dynamics.complexifiedSpectrum (fderiv ℝ F pbar).toLinearMap, ‖μ‖ < r) :
    ∃ U ⊆ Ω, IsOpen U ∧ pbar ∈ U ∧ Set.MapsTo F U U ∧
      ∀ p₀ ∈ U, (fun k ↦ F^[k] p₀ - pbar) =O[Filter.atTop] (fun k ↦ r ^ k) := by
  have hdiff : HasFDerivAt F (fderiv ℝ F pbar) pbar :=
    (hF.contDiffAt (hΩ.mem_nhds hpΩ)).differentiableAt one_ne_zero |>.hasFDerivAt
  rcases Dynamics.exists_isOpen_isBigO_iterate_of_hasFDerivAt hΩ hpΩ hfix hdiff hspec hr with
    ⟨U, hU_sub, hU_open, hpU, hmaps, _, hO, _⟩
  exact ⟨U, hU_sub, hU_open, hpU, hmaps, hO⟩

/-- Exact spectral-radius convergence rate when diagonalizable: when `F` is `C^2` at `p̄` and its
coordinate Jacobian at `p̄` is diagonalizable over `ℂ` with eigenvalue moduli `≤ ρ` (`0 < ρ < 1`),
the exact rate `O(ρ^k)` holds on an invariant open neighborhood `U ⊆ Ω` of `p̄`
(`Set.MapsTo F U U`). -/
theorem proposition_2_3_fixedPoint_diagonalizable {n : ℕ}
    {F : (Fin n → ℝ) → (Fin n → ℝ)} {Ω : Set (Fin n → ℝ)} (hΩ : IsOpen Ω)
    {pbar : Fin n → ℝ} (hpΩ : pbar ∈ Ω)
    (hC2 : ContDiffAt ℝ 2 F pbar) (hfix : Function.IsFixedPt F pbar)
    {S : Matrix (Fin n) (Fin n) ℂ} (hS : IsUnit S) (d : Fin n → ℂ)
    (hdiag : S * (Dynamics.jacobianMatrix F pbar).map Complex.ofReal * S⁻¹ = Matrix.diagonal d)
    {ρ : ℝ} (hρ_pos : 0 < ρ) (hρ_lt : ρ < 1) (hd_bound : ∀ i : Fin n, ‖d i‖ ≤ ρ) :
    ∃ U ⊆ Ω, IsOpen U ∧ pbar ∈ U ∧ Set.MapsTo F U U ∧
      ∀ p₀ ∈ U, (fun k ↦ F^[k] p₀ - pbar) =O[Filter.atTop] (fun k ↦ ρ ^ k) := by
  rcases Dynamics.exists_isOpen_isBigO_iterate_of_contDiffAt_diagonalizable
      hΩ hpΩ hfix hC2 hS d hdiag hρ_pos hρ_lt hd_bound with
    ⟨U, hU_sub, hU_open, hpU, hmaps, _, hO⟩
  exact ⟨U, hU_sub, hU_open, hpU, hmaps, hO⟩

/-- Planar Jordan counterexample: on `Ω = Set.univ` in `EuclideanSpace ℝ (Fin 2)`, the smooth
linear map `F(x₁, x₂) = ((1/2) x₁ + x₂, (1/2) x₂)` satisfies `Set.MapsTo F Ω Ω`,
`ContDiffOn ℝ 1 F Ω`, `F 0 = 0`, and has unique complexified eigenvalue `λ_max = 1/2`
(`|λ_max| = 1/2 < 1`), yet there is no open neighborhood `U` of `0` on which every `p₀ ∈ U` obeys
`F^[k] p₀ - 0 = O((1/2)^k)`. -/
theorem proposition_2_3_counterexample_jordan :
    ∃ (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)),
      let Ω : Set (EuclideanSpace ℝ (Fin 2)) := Set.univ
      IsOpen Ω ∧ (0 : EuclideanSpace ℝ (Fin 2)) ∈ Ω ∧ Set.MapsTo F Ω Ω ∧
        ContDiffOn ℝ 1 F Ω ∧ F 0 = 0 ∧
        Dynamics.complexifiedSpectrum (fderiv ℝ F 0).toLinearMap = {(1 / 2 : ℂ)} ∧
        ¬ ∃ U ⊆ Ω, IsOpen U ∧ (0 : EuclideanSpace ℝ (Fin 2)) ∈ U ∧
          ∀ p₀ ∈ U, (fun k ↦ F^[k] p₀ - 0) =O[Filter.atTop] (fun k ↦ (1 / 2 : ℝ) ^ k) := by
  let e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] (Fin 2 → ℝ) := EuclideanSpace.equiv (Fin 2) ℝ
  let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun x ↦ e.symm (Dynamics.jordanHalfMap (e x))
  have hlin : ∃ L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2),
      F = L ∧ e.toLinearEquiv.conj L.toLinearMap = Matrix.toLin' Dynamics.jordanHalfMat := by
    let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      e.symm.toContinuousLinearMap.comp
        ((Matrix.toLin' Dynamics.jordanHalfMat).toContinuousLinearMap.comp
          e.toContinuousLinearMap)
    refine ⟨L, ?_, ?_⟩
    · ext x i
      simp [F, L, Dynamics.jordanHalfMap_def, e]
    · ext v i
      simp [L, LinearEquiv.conj_apply]
  rcases hlin with ⟨L, hFL, hconj⟩
  refine ⟨F, isOpen_univ, Set.mem_univ 0, fun _ _ ↦ Set.mem_univ _, ?_, ?_, ?_, ?_⟩
  · rw [hFL]; exact L.contDiff.contDiffOn
  · simp [hFL]
  · have hfd : fderiv ℝ F 0 = L := by rw [hFL]; exact L.hasFDerivAt.fderiv
    rw [hfd, ← Dynamics.complexifiedSpectrum_jordanHalfMat]
    ext z
    simp only [Dynamics.mem_complexifiedSpectrum_iff_aeval_charpoly]
    rw [← hconj, LinearEquiv.charpoly_conj]
  · rintro ⟨U, _, hU_open, h0U, hO⟩
    have hV : e.symm ⁻¹' U ∈ 𝓝 (0 : Fin 2 → ℝ) := by
      have hmem : U ∈ 𝓝 (0 : EuclideanSpace ℝ (Fin 2)) := hU_open.mem_nhds h0U
      simpa using e.symm.continuous.continuousAt.preimage_mem_nhds hmem
    rcases Dynamics.not_isBigO_half_pow_jordanHalfMap hV with ⟨x₀, hx₀U, hnot⟩
    have hit : ∀ k : ℕ, F^[k] (e.symm x₀) = e.symm (Dynamics.jordanHalfMap^[k] x₀) := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih => simp [Function.iterate_succ_apply', F, ih]
    have hbigO_eucl := hO (e.symm x₀) hx₀U
    have hbigO_pi :
        (fun k ↦ Dynamics.jordanHalfMap^[k] x₀ - 0) =O[Filter.atTop]
          (fun k ↦ (1 / 2 : ℝ) ^ k) := by
      have hcomp := (e.toContinuousLinearMap.isBigO_comp _ _).trans hbigO_eucl
      refine hcomp.congr' (Filter.Eventually.of_forall fun k ↦ ?_) Filter.EventuallyEq.rfl
      simp [hit k]
    exact hnot hbigO_pi

/-- Superlinear quadratic counterexample: on the open unit ball `Ω = Metric.ball 0 1` in
`EuclideanSpace ℝ (Fin 1)`, the smooth quadratic map `F(x) = x^2` satisfies `Set.MapsTo F Ω Ω`,
`ContDiffOn ℝ 1 F Ω`, `F 0 = 0`, and `F'(0) = 0` (`λ_max = 0`), yet there is no open neighborhood
`U` of `0` on which every `p₀ ∈ U` obeys `F^[k] p₀ - 0 = O(0^k)`. -/
theorem proposition_2_3_counterexample_superlinear :
    ∃ (Ω : Set (EuclideanSpace ℝ (Fin 1)))
      (F : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)),
      IsOpen Ω ∧ (0 : EuclideanSpace ℝ (Fin 1)) ∈ Ω ∧ Set.MapsTo F Ω Ω ∧
        ContDiffOn ℝ 1 F Ω ∧ F 0 = 0 ∧
        Dynamics.complexifiedSpectrum (fderiv ℝ F 0).toLinearMap = {(0 : ℂ)} ∧
        ¬ ∃ U ⊆ Ω, IsOpen U ∧ (0 : EuclideanSpace ℝ (Fin 1)) ∈ U ∧
          ∀ p₀ ∈ U, (fun k ↦ F^[k] p₀ - 0) =O[Filter.atTop] (fun k ↦ (0 : ℝ) ^ k) := by
  let Ω : Set (EuclideanSpace ℝ (Fin 1)) := Metric.ball 0 1
  let proj₀ : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  let F : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun x ↦ WithLp.toLp 2 (fun _ ↦ (proj₀ x) ^ 2)
  have hF_eq : F = fun x ↦ (proj₀ x) ^ 2 • e₀ := by
    ext x i; fin_cases i; simp [F, proj₀, e₀]
  have hnorm_single : ‖e₀‖ = 1 := by simp [e₀]
  refine ⟨Ω, F, Metric.isOpen_ball, Metric.mem_ball_self zero_lt_one, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [Metric.mem_ball, dist_zero_right] at hx ⊢
    have hx_abs : |proj₀ x| < 1 := by
      have hle : |proj₀ x| ≤ ‖x‖ := by
        simpa [Real.norm_eq_abs, proj₀] using PiLp.norm_apply_le x (0 : Fin 1)
      exact hle.trans_lt hx
    rw [hF_eq, norm_smul, hnorm_single, mul_one, Real.norm_eq_abs, abs_pow]
    exact pow_lt_one₀ (abs_nonneg _) hx_abs two_ne_zero
  · rw [hF_eq]
    exact ((proj₀.contDiff.pow 2).smul (contDiff_const (c := e₀))).contDiffOn
  · ext i; fin_cases i; simp [F, proj₀]
  · have hfd0 : fderiv ℝ F 0 = 0 := by
      have hd : HasFDerivAt F
          (0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)) 0 := by
        rw [hF_eq]
        have hsq : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 1) ↦ (proj₀ x) ^ 2)
            (0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) 0 := by
          have hm := (proj₀.hasFDerivAt (x := (0 : EuclideanSpace ℝ (Fin 1)))).mul
            (proj₀.hasFDerivAt (x := (0 : EuclideanSpace ℝ (Fin 1))))
          refine (hm.congr_fderiv (by simp [proj₀])).congr_of_eventuallyEq
            (Filter.Eventually.of_forall fun x ↦ ?_)
          dsimp only [Pi.mul_apply]
          ring
        simpa using hsq.smul_const e₀
      exact hd.fderiv
    rw [hfd0]
    ext z
    simp only [ContinuousLinearMap.toLinearMap_zero,
      Dynamics.mem_complexifiedSpectrum_iff_aeval_charpoly, LinearMap.charpoly_zero,
      Set.mem_singleton_iff]
    have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1 := by simp
    rw [hdim, pow_one, Polynomial.aeval_X]
  · rintro ⟨U, _, hU_open, h0U, hO⟩
    let emb : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ t • e₀
    have hemb_cont : Continuous emb := continuous_id.smul continuous_const
    have hV : emb ⁻¹' U ∈ 𝓝 (0 : ℝ) := by
      have h0 : emb 0 = 0 := zero_smul _ _
      exact hemb_cont.continuousAt.preimage_mem_nhds (by simpa [h0] using hU_open.mem_nhds h0U)
    rcases Dynamics.not_isBigO_zero_pow_quadSqMap hV with ⟨t₀, ht₀U, hnot⟩
    have hit : ∀ k : ℕ, proj₀ (F^[k] (emb t₀) - 0) = Dynamics.quadSqMap^[k] t₀ - 0 := by
      intro k
      simp only [sub_zero]
      induction k with
      | zero => simp [emb, proj₀, e₀]
      | succ k ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Dynamics.quadSqMap_def,
          ← ih]
        simp [F, proj₀]
    have hbigO_real := ((proj₀.isBigO_comp _ _).trans (hO (emb t₀) ht₀U)).congr'
      (Filter.Eventually.of_forall hit) Filter.EventuallyEq.rfl
    exact hnot hbigO_real

/-- Hurwitz-to-Schur step-size equivalence: let `A : Matrix (Fin n) (Fin n) ℝ` have all
complexified eigenvalues in `Re(μ) < 0` and let `h > 0`. Then all complexified eigenvalues of
`I + h A` lie in the open unit disk if and only if for every eigenvalue `μ` of `A`,
`h < (1 / |μ.re|) * (2 / (1 + (μ.im / μ.re) ^ 2))`. -/
theorem lemma_2_4_step_bound_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hneg : ∀ μ ∈ Dynamics.complexifiedSpectrum (Matrix.toLin' A), μ.re < 0)
    {h : ℝ} (hh : 0 < h) :
    Dynamics.IsDiscreteAttracting (Matrix.toLin' (1 + h • A)) ↔
      ∀ μ ∈ Dynamics.complexifiedSpectrum (Matrix.toLin' A),
        h < (1 / |μ.re|) * (2 / (1 + (μ.im / μ.re) ^ 2)) := by
  rw [Dynamics.isDiscreteAttracting_toLin'_one_add_smul_iff A hneg hh]
  refine ⟨fun hbd μ hμ ↦ ?_, fun hbd μ hμ ↦ ?_⟩
  · simpa only [one_div] using hbd μ hμ
  · simpa only [one_div] using hbd μ hμ

/-- When `h ≠ 0`, `p̄` is a fixed point of `eulerStepMap G h` iff `G p̄ = 0`. -/
theorem eulerStepMap_isFixedPt_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    (G : E → E) {h : ℝ} (hh : h ≠ 0) (pbar : E) :
    Function.IsFixedPt (eulerStepMap G h) pbar ↔ G pbar = 0 := by
  simp [Function.IsFixedPt, eulerStepMap_apply, add_eq_left, hh]

/-- Convergence of the Euler fixed-point iteration `p ↦ p + h • G p`: if `G` is `C^1` at `p̄ ∈ Ω`
(`Ω` open), `G(p̄) = 0`, `G'(p̄)` has all eigenvalues in `Re(μ) < 0`, and `h > 0` satisfies the
Hurwitz-to-Schur step-size bound for all eigenvalues of `G'(p̄)`, then `eulerStepMap G h` converges
locally R-linearly to `p̄`. -/
theorem eulerStepMap_local_convergence {n : ℕ}
    {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {pbar : EuclideanSpace ℝ (Fin n)} (hpΩ : pbar ∈ Ω)
    (hG : ContDiffAt ℝ 1 G pbar) (hG0 : G pbar = 0)
    (hneg : ∀ μ ∈ Dynamics.complexifiedSpectrum (fderiv ℝ G pbar).toLinearMap, μ.re < 0)
    {h : ℝ} (hh : 0 < h)
    (hbd : ∀ μ ∈ Dynamics.complexifiedSpectrum (fderiv ℝ G pbar).toLinearMap,
      h < (1 / |μ.re|) * (2 / (1 + (μ.im / μ.re) ^ 2))) :
    ∃ r ∈ Set.Ioo (0 : ℝ) 1, ∃ U ⊆ Ω, IsOpen U ∧ pbar ∈ U ∧
      (∀ p₀ ∈ U, (fun k ↦ (eulerStepMap G h)^[k] p₀ - pbar) =O[Filter.atTop] (fun k ↦ r ^ k)) ∧
      (∀ p₀ ∈ U, Filter.Tendsto (fun k ↦ (eulerStepMap G h)^[k] p₀) Filter.atTop (𝓝 pbar)) := by
  have hG_diff : HasFDerivAt G (fderiv ℝ G pbar) pbar :=
    (hG.differentiableAt one_ne_zero).hasFDerivAt
  have hbd' : ∀ μ ∈ Dynamics.complexifiedSpectrum (fderiv ℝ G pbar).toLinearMap,
      h < (|μ.re|)⁻¹ * (2 / (1 + (μ.im / μ.re) ^ 2)) := fun μ hμ ↦ by
    simpa [one_div] using hbd μ hμ
  rcases Dynamics.exists_isOpen_isBigO_iterate_add_smul_of_hasFDerivAt
      hΩ hpΩ hG0 hG_diff hneg hh hbd' with
    ⟨_, r, hr, U, hU_sub, hU_open, hpU, _, _, hO, htend⟩
  rw [← eulerStepMap_def G h] at hO htend
  exact ⟨r, hr, U, hU_sub, hU_open, hpU, hO, htend⟩

/-! ### Table 1 (`table:updates`) and Section 3 Taylor Gradient Update Properties -/

/-- The CGD resolvent matrix `I + η^2 B Bᵀ` is quadratic positive definite for every
`f, η, x, y`. -/
theorem cgdResolvent_isQuadPosDef {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ) (η : ℝ)
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) :
    GameTheory.IsQuadPosDef (cgdResolvent f η x y) := by
  rw [GameTheory.isQuadPosDef_iff]
  intro v hv
  let B := GameTheory.hessianXY f x y
  have hquad2 : v ⬝ᵥ ((B * Bᵀ) *ᵥ v) = ∑ j : Fin n, (Bᵀ *ᵥ v) j ^ 2 := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    simp only [dotProduct, ← sq]
  have hdot : v ⬝ᵥ (cgdResolvent f η x y *ᵥ v) =
      ∑ i, v i ^ 2 + η ^ 2 * ∑ j, (Bᵀ *ᵥ v) j ^ 2 := by
    rw [cgdResolvent_def]
    change v ⬝ᵥ (((1 : Matrix (Fin m) (Fin m) ℝ) + η ^ 2 • (B * Bᵀ)) *ᵥ v) = _
    rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, dotProduct_add,
      dotProduct_smul, smul_eq_mul, hquad2]
    simp only [dotProduct, ← sq]
  rw [hdot]
  have hv_ne : ∃ i, v i ≠ 0 := by
    by_contra h
    push Not at h
    exact hv (funext h)
  rcases hv_ne with ⟨i₀, hi₀⟩
  have hsum1 : 0 < ∑ i, v i ^ 2 :=
    Finset.sum_pos' (fun i _ ↦ sq_nonneg (v i)) ⟨i₀, Finset.mem_univ i₀, sq_pos_of_ne_zero hi₀⟩
  have hsum2 : 0 ≤ η ^ 2 * ∑ j, (Bᵀ *ᵥ v) j ^ 2 :=
    mul_nonneg (sq_nonneg η) (Finset.sum_nonneg fun j _ ↦ sq_nonneg _)
  linarith

/-- The CGD resolvent matrix `I + η^2 B Bᵀ` is invertible (`IsUnit`) for every `f, η, x, y`. -/
theorem cgdResolvent_isUnit {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ) (η : ℝ)
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) :
    IsUnit (cgdResolvent f η x y) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hdet
  rcases Matrix.exists_mulVec_eq_zero_iff.mpr hdet with ⟨v, hv_ne, hv0⟩
  have hpos := (cgdResolvent_isQuadPosDef f η x y).pos hv_ne
  rw [hv0, dotProduct_zero] at hpos
  exact lt_irrefl 0 hpos

/-- `Δx` satisfies `IsAcomImplicitUpdate` iff `(I + D_{xx}^2 f) Δx = -∇_x f`. -/
theorem isAcomImplicitUpdate_iff {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) (Δx : Fin m → ℝ) :
    IsAcomImplicitUpdate f x y Δx ↔
      (1 + GameTheory.hessianXX f x y) *ᵥ Δx = -gradXVec f x y := by
  rw [isAcomImplicitUpdate_def]
  simp only [Matrix.add_mulVec, Matrix.one_mulVec]
  constructor <;> intro h <;> ext i <;> have hi := congrFun h i <;> simp at hi ⊢ <;> linarith

/-- Uniqueness of the implicit ACOM step when `I + D_{xx}^2 f(x, y)` has trivial kernel. -/
theorem isAcomImplicitUpdate_unique {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n))
    (hinj : ∀ v : Fin m → ℝ, (1 + GameTheory.hessianXX f x y) *ᵥ v = 0 → v = 0)
    {Δx₁ Δx₂ : Fin m → ℝ}
    (h₁ : IsAcomImplicitUpdate f x y Δx₁) (h₂ : IsAcomImplicitUpdate f x y Δx₂) :
    Δx₁ = Δx₂ := by
  rw [isAcomImplicitUpdate_iff] at h₁ h₂
  have hsub : (1 + GameTheory.hessianXX f x y) *ᵥ (Δx₁ - Δx₂) = 0 := by
    rw [Matrix.mulVec_sub, h₁, h₂, sub_self]
  exact sub_eq_zero.mp (hinj _ hsub)

/-- For a `C^2` zero-sum game `g = -f`,
`acomGradUpdateY (-f) x y Δy = -acomGradUpdateY f x y Δy`. -/
theorem acomGradUpdateY_zeroSum {m n : ℕ}
    {f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin m)} {y : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 f (x, y)) (Δy : Fin n → ℝ) :
    acomGradUpdateY (fun p ↦ -f p) x y Δy = -acomGradUpdateY f x y Δy := by
  have hslice : ContDiffAt ℝ 2 (fun y' ↦ f (x, y')) y :=
    hf.comp y (contDiffAt_const.prodMk contDiffAt_id)
  have hdiff : DifferentiableAt ℝ (fderiv ℝ fun y' ↦ f (x, y')) y :=
    (hslice.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hneg_slice : HasFDerivAt (fun y' ↦ -fderiv ℝ (fun y' ↦ f (x, y')) y')
      (-fderiv ℝ (fderiv ℝ fun y' ↦ f (x, y')) y) y :=
    hdiff.hasFDerivAt.neg
  have hgrad : gradYVec (fun p ↦ -f p) x y = -gradYVec f x y := by
    ext j
    have hfd : fderiv ℝ (fun y' ↦ -f (x, y')) y = -fderiv ℝ (fun y' ↦ f (x, y')) y := fderiv_neg
    simp only [gradYVec_apply, gradient, hfd, map_neg, PiLp.neg_apply, Pi.neg_apply]
  have hhess : GameTheory.hessianYY (fun p ↦ -f p) x y = -GameTheory.hessianYY f x y := by
    ext j l
    simp only [GameTheory.hessianYY_def, Optimization.hessianMatrix_apply, Matrix.neg_apply]
    have heq : (fderiv ℝ fun y' ↦ -f (x, y')) = fun y' ↦ -fderiv ℝ (fun y' ↦ f (x, y')) y' :=
      funext fun _ ↦ fderiv_neg
    rw [heq, hneg_slice.fderiv]
    rfl
  rw [acomGradUpdateY_def, acomGradUpdateY_def, hgrad, hhess, Matrix.neg_mulVec]
  ring

end Papers.arxiv_2304_10317
