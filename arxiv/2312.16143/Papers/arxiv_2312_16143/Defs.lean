module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierfrancesco Beneventano, "On the
   Trajectories of SGD Without Replacement", arXiv:2312.16143 (v1),
   https://arxiv.org/abs/2312.16143. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import TauCeti.Analysis.Calculus.Morse.Linearization

import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Core Definitions for Trajectories of SGD Without Replacement

This module defines the deterministic analytic setting of Pierfrancesco Beneventano,
*"On the Trajectories of SGD Without Replacement"* (`arXiv:2312.16143v1`, Section 2.1):

- empirical averages `empAvg` (bridged to Mathlib's `Finset.expect`) and mini-batch empirical
  losses `batchLoss` over a finite dataset `D : Finset Z` on a real Hilbert space `E`,
- first-order gradients (`gradient`) and Fréchet Hessians (`hessianOperator`) with `C^2` symmetry,
- discrete SGD steps (`sgdStep`), `k`-step mini-batch trajectories (`sgdEpoch`), and `k`-step
  full-batch gradient descent (`gdEpoch`),
- weighted empirical covariance bilinear forms (`empCovWeighted`), weighted squared gradient norms
  (`empGradCovWeightedNormSq`), gradient-Hessian empirical covariances (`empGradHessCov`),
  and Hessian covariance operators (`hessCovOp`),
- the exact derivative identity `hasGradientAt_half_empGradCovWeightedNormSq`.

All declarations live strictly in `namespace Papers.arxiv_2312_16143`.
-/

@[expose] public section

noncomputable section

open Finset Function
open scoped BigOperators RealInnerProductSpace Topology

namespace Papers.arxiv_2312_16143

open TauCeti

/-! ### Empirical averages, mini-batch losses, and derivatives -/

section Empirical

variable {ι F : Type*} [AddCommGroup F] [Module ℝ F]

/-- Empirical average of `f` over a finite nonempty index set `s`. Returns `0` when `s = ∅`
via Lean's totalized inverse `0⁻¹ = 0`; main theorems require `s.Nonempty`. -/
def empAvg (s : Finset ι) (f : ι → F) : F :=
  (s.card : ℝ)⁻¹ • ∑ i ∈ s, f i

/-- Defining formula for `empAvg`. -/
theorem empAvg_def (s : Finset ι) (f : ι → F) :
    empAvg s f = (s.card : ℝ)⁻¹ • ∑ i ∈ s, f i := rfl

/-- On real-valued functions, `empAvg s f` equals Mathlib's uniform average `Finset.expect`. -/
theorem empAvg_eq_expect (s : Finset ι) (f : ι → ℝ) :
    empAvg s f = 𝔼 i ∈ s, f i := by
  rw [empAvg, smul_eq_mul, Finset.expect_eq_sum_div_card, div_eq_inv_mul]

@[simp]
theorem empAvg_empty (f : ι → F) : empAvg (∅ : Finset ι) f = 0 := by
  simp [empAvg]

/-- The empirical average of a constant over a nonempty finset equals that constant. -/
theorem empAvg_const (s : Finset ι) (hs : s.Nonempty) (c : F) :
    empAvg s (fun _ => c) = c := by
  have hc : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.card_ne_zero
  rw [empAvg, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    inv_mul_cancel₀ hc, one_smul]

/-- Additivity of empirical averages. -/
theorem empAvg_add (s : Finset ι) (f g : ι → F) :
    empAvg s (fun i => f i + g i) = empAvg s f + empAvg s g := by
  simp [empAvg, Finset.sum_add_distrib, smul_add]

/-- Empirical average distributes over subtraction. -/
theorem empAvg_sub (s : Finset ι) (f g : ι → F) :
    empAvg s (fun i => f i - g i) = empAvg s f - empAvg s g := by
  simp [empAvg, Finset.sum_sub_distrib, smul_sub]

/-- Scalar homogeneity of empirical averages. -/
theorem empAvg_smul (s : Finset ι) (a : ℝ) (f : ι → F) :
    empAvg s (fun i => a • f i) = a • empAvg s f := by
  rw [empAvg, empAvg, ← Finset.smul_sum, smul_comm]

/-- Centered values over a nonempty finset sum to zero. -/
theorem sum_sub_empAvg (s : Finset ι) (hs : s.Nonempty) (f : ι → F) :
    ∑ i ∈ s, (f i - empAvg s f) = 0 := by
  have hc : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.card_ne_zero
  rw [Finset.sum_sub_distrib, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, empAvg,
    smul_smul, mul_inv_cancel₀ hc, one_smul, sub_self]

/-- The empirical average of centered values over a nonempty finset is zero. -/
theorem empAvg_sub_empAvg (s : Finset ι) (hs : s.Nonempty) (f : ι → F) :
    empAvg s (fun i => f i - empAvg s f) = 0 := by
  rw [empAvg, sum_sub_empAvg s hs f, smul_zero]

/-- Linear maps commute with empirical averages. -/
theorem empAvg_linear_apply {G : Type*} [AddCommGroup G] [Module ℝ G]
    (T : F →ₗ[ℝ] G) (s : Finset ι) (f : ι → F) :
    T (empAvg s f) = empAvg s (fun i => T (f i)) := by
  simp [empAvg, map_smul, map_sum]

end Empirical

section LossCalculus

/-- Mini-batch empirical loss `L(θ, B) = |B|⁻¹ ∑_{z ∈ B} L(z, θ)`. -/
def batchLoss {Z E : Type*} (L : Z → E → ℝ) (B : Finset Z) (θ : E) : ℝ :=
  empAvg B (fun z => L z θ)

/-- Defining formula for `batchLoss`. -/
theorem batchLoss_def {Z E : Type*} (L : Z → E → ℝ) (B : Finset Z) (θ : E) :
    batchLoss L B θ = empAvg B (fun z => L z θ) := rfl

/-- Explicit sum representation of `batchLoss`. -/
theorem batchLoss_eq {Z E : Type*} (L : Z → E → ℝ) (B : Finset Z) (θ : E) :
    batchLoss L B θ = (B.card : ℝ)⁻¹ * ∑ z ∈ B, L z θ := rfl

variable {Z E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The Hessian of a `C^2` function on a real Hilbert space is symmetric with respect to the
inner product. -/
theorem hessian_isSymmetric {f : E → ℝ} {θ : E} (hf : ContDiffAt ℝ 2 f θ) :
    (hessianOperator f θ).toLinearMap.IsSymmetric := by
  intro v w
  dsimp only [ContinuousLinearMap.coe_coe]
  rw [inner_hessianOperator_left, real_inner_comm, inner_hessianOperator_left]
  exact hf.isSymmSndFDerivAt (by simp) v w

omit [CompleteSpace E] in
/-- A finite empirical batch loss inherits `ContDiffAt` smoothness from its constituent losses. -/
theorem contDiffAt_batchLoss {n : WithTop ℕ∞} (L : Z → E → ℝ) (B : Finset Z) (θ : E)
    (hL : ∀ z ∈ B, ContDiffAt ℝ n (L z) θ) :
    ContDiffAt ℝ n (batchLoss L B) θ := by
  classical
  have hsum : ContDiffAt ℝ n (fun x => ∑ z ∈ B, L z x) θ := by
    induction B using Finset.induction_on with
    | empty => simpa using contDiffAt_const
    | @insert a s ha ih =>
      have hsub : ContDiffAt ℝ n (fun x => ∑ z ∈ s, L z x) θ :=
        ih fun z hz => hL z (Finset.mem_insert_of_mem hz)
      have ha' : ContDiffAt ℝ n (L a) θ := hL a (Finset.mem_insert_self a s)
      simpa [Finset.sum_insert ha] using ha'.add hsub
  change ContDiffAt ℝ n (fun y => (B.card : ℝ)⁻¹ * ∑ z ∈ B, L z y) θ
  exact contDiffAt_const.mul hsum

omit [CompleteSpace E] in
/-- A finite empirical batch loss inherits `ContDiff` smoothness from its constituent losses. -/
theorem contDiff_batchLoss {n : WithTop ℕ∞} (L : Z → E → ℝ) (B : Finset Z)
    (hL : ∀ z ∈ B, ContDiff ℝ n (L z)) :
    ContDiff ℝ n (batchLoss L B) :=
  contDiff_iff_contDiffAt.mpr fun θ =>
    contDiffAt_batchLoss L B θ (fun z hz => (hL z hz).contDiffAt)

/-- Gradient of a finite-batch empirical loss equals the empirical average of per-example
gradients when every sample loss is differentiable at `θ`. -/
theorem gradient_batchLoss (L : Z → E → ℝ) (B : Finset Z) (θ : E)
    (hL : ∀ z ∈ B, DifferentiableAt ℝ (L z) θ) :
    gradient (batchLoss L B) θ = empAvg B (fun z => gradient (L z) θ) := by
  have hsum : HasFDerivAt (fun x => ∑ z ∈ B, L z x)
      (∑ z ∈ B, fderiv ℝ (L z) θ) θ :=
    HasFDerivAt.fun_sum (fun z hz => (hL z hz).hasFDerivAt)
  have hbatch : HasFDerivAt (batchLoss L B)
      ((B.card : ℝ)⁻¹ • ∑ z ∈ B, fderiv ℝ (L z) θ) θ := by
    change HasFDerivAt (fun x => (B.card : ℝ)⁻¹ * ∑ z ∈ B, L z x) _ θ
    simpa [smul_eq_mul] using hsum.const_mul (B.card : ℝ)⁻¹
  have hgrad : HasGradientAt (batchLoss L B) (empAvg B (fun z => gradient (L z) θ)) θ := by
    rw [hasGradientAt_iff_hasFDerivAt]
    convert hbatch using 1
    ext v
    simp [empAvg, map_smul, map_sum]
  exact hgrad.gradient

/-- Hessian of a finite-batch empirical loss equals the empirical average of per-example
Hessians when every sample loss is `C^2` at `θ`. -/
theorem hessian_batchLoss (L : Z → E → ℝ) (B : Finset Z) (θ : E)
    (hL : ∀ z ∈ B, ContDiffAt ℝ 2 (L z) θ) :
    hessianOperator (batchLoss L B) θ = empAvg B (fun z => hessianOperator (L z) θ) := by
  have hnhds : ∀ᶠ x in 𝓝 θ, ∀ z ∈ B, DifferentiableAt ℝ (L z) x := by
    rw [Filter.eventually_all_finset]
    intro z hz
    exact ((hL z hz).eventually (by simp)).mono fun x hx => hx.differentiableAt (by norm_num)
  have hgrad_eq : gradient (batchLoss L B) =ᶠ[𝓝 θ]
      fun x => empAvg B (fun z => gradient (L z) x) :=
    hnhds.mono fun x hx => gradient_batchLoss L B x hx
  have hsum : HasFDerivAt (fun x => ∑ z ∈ B, gradient (L z) x)
      (∑ z ∈ B, hessianOperator (L z) θ) θ :=
    HasFDerivAt.fun_sum (fun z hz => (hL z hz).hasFDerivAt_gradient)
  have havg : HasFDerivAt (fun x => empAvg B (fun z => gradient (L z) x))
      (empAvg B (fun z => hessianOperator (L z) θ)) θ := by
    change HasFDerivAt (fun x => (B.card : ℝ)⁻¹ • ∑ z ∈ B, gradient (L z) x) _ θ
    exact hsum.const_smul (B.card : ℝ)⁻¹
  rw [← fderiv_gradient, hgrad_eq.fderiv_eq, havg.fderiv]

/-- Gradient of the bilinear inner product `θ ↦ ⟪A (gradient f θ), gradient g θ⟫` for a fixed
symmetric continuous linear operator `A` and `C^2` functions `f, g`. -/
theorem hasGradientAt_inner_clm_gradient {f g : E → ℝ} {θ : E}
    (A : E →L[ℝ] E) (hA : A.toLinearMap.IsSymmetric)
    (hf : ContDiffAt ℝ 2 f θ) (hg : ContDiffAt ℝ 2 g θ) :
    HasGradientAt (fun x => ⟪A (gradient f x), gradient g x⟫)
      (hessianOperator f θ (A (gradient g θ)) + hessianOperator g θ (A (gradient f θ))) θ := by
  have hdf : HasFDerivAt (gradient f) (hessianOperator f θ) θ := hf.hasFDerivAt_gradient
  have hdg : HasFDerivAt (gradient g) (hessianOperator g θ) θ := hg.hasFDerivAt_gradient
  have hcompA : HasFDerivAt (fun x => A (gradient f x)) (A.comp (hessianOperator f θ)) θ :=
    A.hasFDerivAt.comp θ hdf
  have hinner : HasFDerivAt (fun x => ⟪A (gradient f x), gradient g x⟫)
      ((InnerProductSpace.toDual ℝ E) (hessianOperator f θ (A (gradient g θ)) +
        hessianOperator g θ (A (gradient f θ)))) θ := by
    have hraw := hcompA.inner ℝ hdg
    have hderiv :
        ((InnerProductSpace.toDual ℝ E) (hessianOperator f θ (A (gradient g θ)) +
          hessianOperator g θ (A (gradient f θ)))) =
        fderivInnerCLM ℝ (A (gradient f θ), gradient g θ) ∘SL
          (A.comp (hessianOperator f θ)).prod (hessianOperator g θ) := by
      ext v
      have hsf :
          ⟪hessianOperator f θ v, A (gradient g θ)⟫ =
            ⟪v, hessianOperator f θ (A (gradient g θ))⟫ := by
        simpa using hessian_isSymmetric hf v (A (gradient g θ))
      have hsg :
          ⟪hessianOperator g θ (A (gradient f θ)), v⟫ =
            ⟪A (gradient f θ), hessianOperator g θ v⟫ := by
        simpa using hessian_isSymmetric hg (A (gradient f θ)) v
      have hAsym :
          ⟪A (hessianOperator f θ v), gradient g θ⟫ =
            ⟪hessianOperator f θ v, A (gradient g θ)⟫ := by
        simpa using hA (hessianOperator f θ v) (gradient g θ)
      have hcomm :
          ⟪hessianOperator f θ (A (gradient g θ)), v⟫ =
            ⟪v, hessianOperator f θ (A (gradient g θ))⟫ :=
        real_inner_comm _ _
      simp only [add_apply, ContinuousLinearMap.comp_apply,
        InnerProductSpace.toDual_apply_apply, fderivInnerCLM_apply, ContinuousLinearMap.prod_apply,
        map_add]
      change ⟪hessianOperator f θ (A (gradient g θ)), v⟫ +
          ⟪hessianOperator g θ (A (gradient f θ)), v⟫ =
        ⟪A (gradient f θ), hessianOperator g θ v⟫ + ⟪A (hessianOperator f θ v), gradient g θ⟫
      linarith [hcomm, hsf, hsg, hAsym]
    rw [hderiv]
    exact hraw
  rw [hasGradientAt_iff_hasFDerivAt]
  exact hinner

/-- Gradient of the weighted quadratic norm `θ ↦ (1 / 2) * ⟪A (gradient f θ), gradient f θ⟫`
for a fixed symmetric continuous linear operator `A` and `C^2` function `f`. -/
theorem hasGradientAt_half_weighted_norm_sq_gradient {f : E → ℝ} {θ : E}
    (A : E →L[ℝ] E) (hA : A.toLinearMap.IsSymmetric) (hf : ContDiffAt ℝ 2 f θ) :
    HasGradientAt (fun x => (2 : ℝ)⁻¹ * ⟪A (gradient f x), gradient f x⟫)
      (hessianOperator f θ (A (gradient f θ))) θ := by
  have h := (hasGradientAt_inner_clm_gradient A hA hf hf).hasFDerivAt.const_mul (2 : ℝ)⁻¹
  rw [hasGradientAt_iff_hasFDerivAt]
  have hderiv : (InnerProductSpace.toDual ℝ E) (hessianOperator f θ (A (gradient f θ))) =
      (2 : ℝ)⁻¹ • (InnerProductSpace.toDual ℝ E)
        (hessianOperator f θ (A (gradient f θ)) + hessianOperator f θ (A (gradient f θ))) := by
    ext v
    simp only [InnerProductSpace.toDual_apply_apply, smul_apply, smul_eq_mul, add_apply, map_add]
    ring
  rw [hderiv]
  exact h

end LossCalculus

/-! ### SGD without replacement, GD, and empirical covariances -/

section Algorithms

variable {Z E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Weighted empirical gradient covariance bilinear form
`E_{z ∈ D}[⟪S (u z - empAvg D u), v z - empAvg D v⟫]`. -/
def empCovWeighted (D : Finset Z) (S : E →L[ℝ] E) (u v : Z → E) : ℝ :=
  empAvg D fun z => ⟪S (u z - empAvg D u), v z - empAvg D v⟫

/-- Defining formula for `empCovWeighted`. -/
theorem empCovWeighted_def (D : Finset Z) (S : E →L[ℝ] E) (u v : Z → E) :
    empCovWeighted D S u v = empAvg D fun z => ⟪S (u z - empAvg D u), v z - empAvg D v⟫ := rfl

variable [CompleteSpace E]

/-- One step of mini-batch SGD on batch `B` with learning rate `η`. -/
def sgdStep (L : Z → E → ℝ) (η : ℝ) (B : Finset Z) (θ : E) : E :=
  θ - η • gradient (batchLoss L B) θ

/-- Defining formula for `sgdStep`. -/
theorem sgdStep_def (L : Z → E → ℝ) (η : ℝ) (B : Finset Z) (θ : E) :
    sgdStep L η B θ = θ - η • gradient (batchLoss L B) θ := rfl

/-- `k` steps of mini-batch SGD along an ordered sequence of batches `B : Fin k → Finset Z`. -/
def sgdEpoch (L : Z → E → ℝ) (η : ℝ) {k : ℕ} (B : Fin k → Finset Z) (θ : E) : E :=
  Fin.foldl k (fun θ' i => sgdStep L η (B i) θ') θ

/-- Defining formula for `sgdEpoch`. -/
theorem sgdEpoch_def (L : Z → E → ℝ) (η : ℝ) {k : ℕ} (B : Fin k → Finset Z) (θ : E) :
    sgdEpoch L η B θ = Fin.foldl k (fun θ' i => sgdStep L η (B i) θ') θ := rfl

@[simp]
theorem sgdEpoch_zero (L : Z → E → ℝ) (η : ℝ) (B : Fin 0 → Finset Z) (θ : E) :
    sgdEpoch L η B θ = θ := rfl

/-- Appending one mini-batch step to an SGD trajectory applies `sgdStep` to the prefix state. -/
theorem sgdEpoch_snoc (L : Z → E → ℝ) (η : ℝ) {k : ℕ} (B : Fin k → Finset Z)
    (Bn : Finset Z) (θ : E) :
    sgdEpoch L η (Fin.snoc B Bn) θ = sgdStep L η Bn (sgdEpoch L η B θ) := by
  simp [sgdEpoch, Fin.foldl_succ_last, Fin.snoc_castSucc, Fin.snoc_last]

/-- `k` steps of full-batch gradient descent on dataset `D` with learning rate `η`. -/
def gdEpoch (L : Z → E → ℝ) (η : ℝ) (D : Finset Z) (k : ℕ) (θ : E) : E :=
  (sgdStep L η D)^[k] θ

/-- Defining formula for `gdEpoch`. -/
theorem gdEpoch_def (L : Z → E → ℝ) (η : ℝ) (D : Finset Z) (k : ℕ) (θ : E) :
    gdEpoch L η D k θ = (sgdStep L η D)^[k] θ := rfl

@[simp]
theorem gdEpoch_zero (L : Z → E → ℝ) (η : ℝ) (D : Finset Z) (θ : E) :
    gdEpoch L η D 0 θ = θ := rfl

/-- Advancing full-batch GD by one step applies `sgdStep` on the full dataset `D`. -/
theorem gdEpoch_succ (L : Z → E → ℝ) (η : ℝ) (D : Finset Z) (k : ℕ) (θ : E) :
    gdEpoch L η D (k + 1) θ = sgdStep L η D (gdEpoch L η D k θ) :=
  Function.iterate_succ_apply' (sgdStep L η D) k θ

/-- Full-batch GD over `k` steps equals `sgdEpoch` along the constant batch sequence `D`. -/
theorem gdEpoch_eq_sgdEpoch_const (L : Z → E → ℝ) (η : ℝ) (D : Finset Z) (k : ℕ) (θ : E) :
    gdEpoch L η D k θ = sgdEpoch L η (fun _ : Fin k => D) θ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [gdEpoch_succ, ih]
    have hfn : (fun _ : Fin (k + 1) => D) = Fin.snoc (fun _ : Fin k => D) D := by
      ext i
      refine Fin.lastCases ?_ ?_ i <;> simp
    rw [hfn, sgdEpoch_snoc]

/-- Weighted empirical variance trace `tr(S · Cov_{z ∈ D}(∇L(z))) = E_{z ∈ D}[‖∇L(z) - ∇L‖²_S]`
for a fixed linear weight `S`. -/
def empGradCovWeightedNormSq (D : Finset Z) (S : E →L[ℝ] E) (L : Z → E → ℝ) (θ : E) : ℝ :=
  empCovWeighted D S (fun z => gradient (L z) θ) (fun z => gradient (L z) θ)

/-- Defining formula for `empGradCovWeightedNormSq`. -/
theorem empGradCovWeightedNormSq_def (D : Finset Z) (S : E →L[ℝ] E) (L : Z → E → ℝ) (θ : E) :
    empGradCovWeightedNormSq D S L θ =
      empCovWeighted D S (fun z => gradient (L z) θ) (fun z => gradient (L z) θ) := rfl

/-- Gradient-Hessian empirical covariance vector
`E_{z ∈ D}[(∇² L(z, θ) - ∇² L(D, θ)) (S (∇ L(z, θ) - ∇ L(D, θ)))]`. -/
def empGradHessCov (D : Finset Z) (S : E →L[ℝ] E) (L : Z → E → ℝ) (θ : E) : E :=
  empAvg D fun z =>
    (hessianOperator (L z) θ - hessianOperator (batchLoss L D) θ)
      (S (gradient (L z) θ - gradient (batchLoss L D) θ))

/-- Defining formula for `empGradHessCov`. -/
theorem empGradHessCov_def (D : Finset Z) (S : E →L[ℝ] E) (L : Z → E → ℝ) (θ : E) :
    empGradHessCov D S L θ = empAvg D fun z =>
      (hessianOperator (L z) θ - hessianOperator (batchLoss L D) θ)
        (S (gradient (L z) θ - gradient (batchLoss L D) θ)) := rfl

/-- Empirical covariance operator of per-example Hessians:
`E_{z ∈ D}[∇²L(z)²] - ∇²L(D)²`. -/
def hessCovOp (D : Finset Z) (L : Z → E → ℝ) (θ : E) : E →L[ℝ] E :=
  empAvg D (fun z => (hessianOperator (L z) θ).comp (hessianOperator (L z) θ)) -
    (hessianOperator (batchLoss L D) θ).comp (hessianOperator (batchLoss L D) θ)

/-- Defining formula for `hessCovOp`. -/
theorem hessCovOp_def (D : Finset Z) (L : Z → E → ℝ) (θ : E) :
    hessCovOp D L θ =
      empAvg D (fun z => (hessianOperator (L z) θ).comp (hessianOperator (L z) θ)) -
        (hessianOperator (batchLoss L D) θ).comp (hessianOperator (batchLoss L D) θ) := rfl

/-- Exact coordinate-free derivative identity corresponding to
`Cov(∇²L(z), S ∇L(z)) = 1/2 ∇_θ E[‖∇L(z) - ∇L‖²_S]` (with `S` held fixed and symmetric). -/
theorem hasGradientAt_half_empGradCovWeightedNormSq
    (D : Finset Z) (S : E →L[ℝ] E) (hS : S.toLinearMap.IsSymmetric)
    (L : Z → E → ℝ) (θ : E) (hL : ∀ z ∈ D, ContDiffAt ℝ 2 (L z) θ) :
    HasGradientAt (fun x => (2 : ℝ)⁻¹ * empGradCovWeightedNormSq D S L x)
      (empGradHessCov D S L θ) θ := by
  have hfull : ContDiffAt ℝ 2 (batchLoss L D) θ := contDiffAt_batchLoss L D θ hL
  have hnhds : ∀ᶠ x in 𝓝 θ, ∀ z ∈ D, ContDiffAt ℝ 2 (L z) x := by
    rw [Filter.eventually_all_finset]
    intro z hz
    exact (hL z hz).eventually (by simp)
  have heq : (fun x => (2 : ℝ)⁻¹ * empGradCovWeightedNormSq D S L x) =ᶠ[𝓝 θ]
      fun x => empAvg D fun z =>
        (2 : ℝ)⁻¹ * ⟪S (gradient (fun y => L z y - batchLoss L D y) x),
          gradient (fun y => L z y - batchLoss L D y) x⟫ := by
    refine hnhds.mono fun x hx => ?_
    have hd : ∀ z ∈ D, DifferentiableAt ℝ (L z) x :=
      fun z hz => (hx z hz).differentiableAt (by norm_num)
    have hdb : DifferentiableAt ℝ (batchLoss L D) x :=
      (contDiffAt_batchLoss L D x hx).differentiableAt (by norm_num)
    have hgrad_sub : ∀ z ∈ D, gradient (fun y => L z y - batchLoss L D y) x =
        gradient (L z) x - gradient (batchLoss L D) x := by
      intro z hz
      have hhas : HasGradientAt (fun y => L z y - batchLoss L D y)
          (gradient (L z) x - gradient (batchLoss L D) x) x := by
        rw [hasGradientAt_iff_hasFDerivAt, map_sub]
        convert (hd z hz).hasFDerivAt.fun_sub hdb.hasFDerivAt using 1
        simp [toDual_gradient]
      exact hhas.gradient
    simp only [empGradCovWeightedNormSq, empCovWeighted, empAvg, smul_eq_mul]
    rw [← mul_assoc, Finset.mul_sum]
    conv_rhs => rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z hz => ?_
    rw [hgrad_sub z hz, gradient_batchLoss L D x hd]
    simp only [empAvg]
    ring
  have hterm : ∀ z ∈ D, HasGradientAt (fun x =>
      (2 : ℝ)⁻¹ * ⟪S (gradient (fun y => L z y - batchLoss L D y) x),
        gradient (fun y => L z y - batchLoss L D y) x⟫)
      ((hessianOperator (L z) θ - hessianOperator (batchLoss L D) θ)
        (S (gradient (L z) θ - gradient (batchLoss L D) θ))) θ := by
    intro z hz
    have hdiff : ContDiffAt ℝ 2 (fun y => L z y - batchLoss L D y) θ :=
      (hL z hz).sub hfull
    have hgr := hasGradientAt_half_weighted_norm_sq_gradient S hS hdiff
    have hdg_z : HasFDerivAt (gradient (L z)) (hessianOperator (L z) θ) θ :=
      (hL z hz).hasFDerivAt_gradient
    have hdg_b : HasFDerivAt (gradient (batchLoss L D)) (hessianOperator (batchLoss L D) θ) θ :=
      hfull.hasFDerivAt_gradient
    have hgrad_nhds : gradient (fun y => L z y - batchLoss L D y) =ᶠ[𝓝 θ]
        fun x => gradient (L z) x - gradient (batchLoss L D) x := by
      have hznhds : ∀ᶠ x in 𝓝 θ, DifferentiableAt ℝ (L z) x :=
        ((hL z hz).eventually (by simp)).mono fun x hx => hx.differentiableAt (by norm_num)
      have hbnhds : ∀ᶠ x in 𝓝 θ, DifferentiableAt ℝ (batchLoss L D) x :=
        (hfull.eventually (by simp)).mono fun x hx => hx.differentiableAt (by norm_num)
      filter_upwards [hznhds, hbnhds] with x hxz hxb
      have hhas : HasGradientAt (fun y => L z y - batchLoss L D y)
          (gradient (L z) x - gradient (batchLoss L D) x) x := by
        rw [hasGradientAt_iff_hasFDerivAt, map_sub]
        convert hxz.hasFDerivAt.fun_sub hxb.hasFDerivAt using 1
        simp [toDual_gradient]
      exact hhas.gradient
    have hhess_pt : hessianOperator (fun y => L z y - batchLoss L D y) θ =
        hessianOperator (L z) θ - hessianOperator (batchLoss L D) θ := by
      rw [← fderiv_gradient, hgrad_nhds.fderiv_eq]
      exact (hdg_z.fun_sub hdg_b).fderiv
    have hgrad_pt : gradient (fun y => L z y - batchLoss L D y) θ =
        gradient (L z) θ - gradient (batchLoss L D) θ :=
      Filter.EventuallyEq.eq_of_nhds hgrad_nhds
    rwa [hhess_pt, hgrad_pt] at hgr
  have hsum : HasGradientAt (fun x => ∑ z ∈ D,
      (2 : ℝ)⁻¹ * ⟪S (gradient (fun y => L z y - batchLoss L D y) x),
        gradient (fun y => L z y - batchLoss L D y) x⟫)
      (∑ z ∈ D, (hessianOperator (L z) θ - hessianOperator (batchLoss L D) θ)
        (S (gradient (L z) θ - gradient (batchLoss L D) θ))) θ := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have h1 := HasFDerivAt.fun_sum fun z hz => (hterm z hz).hasFDerivAt
    convert h1 using 1
    ext v
    simp [InnerProductSpace.toDual_apply_apply]
  have havg : HasGradientAt (fun x => empAvg D fun z =>
      (2 : ℝ)⁻¹ * ⟪S (gradient (fun y => L z y - batchLoss L D y) x),
        gradient (fun y => L z y - batchLoss L D y) x⟫)
      (empGradHessCov D S L θ) θ := by
    rw [hasGradientAt_iff_hasFDerivAt]
    change HasFDerivAt (fun x => (D.card : ℝ)⁻¹ * ∑ z ∈ D,
      (2 : ℝ)⁻¹ * ⟪S (gradient (fun y => L z y - batchLoss L D y) x),
        gradient (fun y => L z y - batchLoss L D y) x⟫) _ θ
    have h1 := hsum.hasFDerivAt.const_mul (D.card : ℝ)⁻¹
    convert h1 using 1
    ext v
    simp [empGradHessCov, empAvg, InnerProductSpace.toDual_apply_apply, smul_eq_mul]
  exact havg.congr_of_eventuallyEq heq

end Algorithms

end Papers.arxiv_2312_16143
