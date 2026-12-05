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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2312_16143.Defs
public import Papers.arxiv_2312_16143.Schedules
public import Papers.arxiv_2312_16143.ImplicitBiasOps

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Traveling Flat Regions and Multi-Epoch Trajectory Carriers (`prop:flat_areas`)

This module formalizes Proposition `prop:flat_areas` (§4.3) and the multi-epoch Hilbert-space
trajectory carriers (`geomLinearizedOrbit`, `wrEpochIter`, `linearizedBiasEpochIter`) of
Pierfrancesco Beneventano, *"On the Trajectories of SGD Without Replacement"*
(`arXiv:2312.16143v1`):

- **Multi-epoch trajectory recurrences**: `geomLinearizedOrbit`, `wrEpochIter` (iterated one-epoch
  without-replacement expectation), and `linearizedBiasEpochIter` (iterated linearized GD plus
  `biasMainSum` around `θ` on any real Hilbert space `E`),
- **Traveling flat regions (`prop:flat_areas`)**: `inner_biasMainSum_ker_repaired` and
  `prop_flat_areas_repaired` prove on any real Hilbert space `E` that along any unit direction
  `v ∈ ker(∇²L(D, θ))` annihilating `∇²L(D, θ)(∇²L(z, θ) v)`, `linearizedBiasEpochIter` displaces
  by `-(m : ℝ) * ((|D| - 1)⁻¹ η² C(k, 2) u)` (achieving unit travel in
  `2(|D| - 1) / (η² k (k - 1) |u|)` epochs),
- **Counterexamples**: `prop_flat_areas_counterexample` (`12 ≠ 8` epochs and opposite drift sign)
  and `prop_flat_areas_hcomm_counterexample` (2D `k = 3` quadratic showing necessity of
  `∇²L(D, θ)(∇²L(z, θ) v) = 0`).

All declarations live strictly in `namespace Papers.arxiv_2312_16143`.
-/

public section

noncomputable section

open Finset Function
open scoped BigOperators RealInnerProductSpace

namespace Papers.arxiv_2312_16143

open TauCeti (hessianOperator fderiv_gradient)

/-- Closed geometric form for `m`-epoch linearized recurrence `x_{m+1} = a x_m + δ` starting
from `x_0 = 0`, modeling epoch-by-epoch escape along an eigendirection (`a = (1 - η λ)^k`) or
geometric saddle dynamics (`tab:sad_2`). -/
def geomLinearizedOrbit (a δ : ℝ) : ℕ → ℝ
  | 0 => 0
  | m + 1 => a * geomLinearizedOrbit a δ m + δ

@[simp]
theorem geomLinearizedOrbit_zero (a δ : ℝ) : geomLinearizedOrbit a δ 0 = 0 := by rfl

/-- One-step recursion for `geomLinearizedOrbit`. -/
theorem geomLinearizedOrbit_succ (a δ : ℝ) (m : ℕ) :
    geomLinearizedOrbit a δ (m + 1) = a * geomLinearizedOrbit a δ m + δ := by rfl

/-- Unit-multiplier specialization `geomLinearizedOrbit 1 δ m = m * δ` (kernel `λ = 0`). -/
theorem geomLinearizedOrbit_one (δ : ℝ) : ∀ m : ℕ, geomLinearizedOrbit 1 δ m = (m : ℝ) * δ
  | 0 => by simp
  | m + 1 => by
    rw [geomLinearizedOrbit_succ, one_mul, geomLinearizedOrbit_one δ m]
    push_cast
    ring

/-- Exact closed form `(a - 1) * geomLinearizedOrbit a δ m = (a^m - 1) * δ` (`tab:sad_2` &
`prop:strict_saddles`). -/
theorem geomLinearizedOrbit_closed (a δ : ℝ) (m : ℕ) :
    (a - 1) * geomLinearizedOrbit a δ m = (a ^ m - 1) * δ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [geomLinearizedOrbit_succ, mul_add, mul_left_comm, ih, pow_succ']
    ring

/-! ### Traveling flat regions (`prop:flat_areas`) -/

section FlatAreas

variable {Z E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
private theorem pow_smul_eq_zero_of_apply_eq_zero {T : E →L[ℝ] E} (c : ℝ) {v : E}
    (hv : T v = 0) : ∀ m : ℕ, 1 ≤ m → ((c • T) ^ m) v = 0
  | 0, hm => by omega
  | 1, _ => by simp [hv]
  | m + 2, _ => by
    rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      pow_smul_eq_zero_of_apply_eq_zero c hv (m + 1) (by omega), map_zero]

omit [CompleteSpace E] in
private theorem clm_pow_isSymmetric_sad {T : E →L[ℝ] E} (hT : T.toLinearMap.IsSymmetric) :
    ∀ m : ℕ, (T ^ m).toLinearMap.IsSymmetric
  | 0 => fun x y => by simp
  | m + 1 => fun x y => by
    dsimp only [ContinuousLinearMap.coe_coe]
    conv_lhs => rw [pow_succ]
    conv_rhs => rw [pow_succ']
    change ⟪(T ^ m) (T x), y⟫ = ⟪x, T ((T ^ m) y)⟫
    have ih := clm_pow_isSymmetric_sad hT m (T x) y
    dsimp only [ContinuousLinearMap.coe_coe] at ih
    exact ih.trans (by simpa [ContinuousLinearMap.coe_coe] using hT x ((T ^ m) y))

/-- Repaired flat-direction drift (`prop:flat_areas`) on any real Hilbert space `E`: at a
stationary point `θ` (`∇L(D, θ) = 0`), for any `v ∈ ker(∇²L(D, θ))` satisfying
`∇²L(D, θ) (∇²L(z, θ) v) = 0` for all `z ∈ D` (in particular whenever `∇²L(D, θ) = 0` or `∇²L`
commutes with `∇²L(z)`), all `i ≥ 1` terms vanish and
`⟪biasMainSum L η D k θ, v⟫ = -((|D| - 1)⁻¹ * η² * C(k, 2)) * u`
with `u = empAvg D (fun z => ⟪v, ∇²L(z, θ) ∇L(z, θ)⟫)`. -/
theorem inner_biasMainSum_ker_repaired (L : Z → E → ℝ) (η : ℝ) (D : Finset Z) (k : ℕ) (θ v : E)
    (hL : ∀ z ∈ D, ContDiffAt ℝ 2 (L z) θ)
    (hstat : gradient (batchLoss L D) θ = 0)
    (hv_ker : hessianOperator (batchLoss L D) θ v = 0)
    (hcomm : ∀ z ∈ D, hessianOperator (batchLoss L D) θ (hessianOperator (L z) θ v) = 0) :
    let u := empAvg D fun z => ⟪v, hessianOperator (L z) θ (gradient (L z) θ)⟫
    ⟪biasMainSum L η D k θ, v⟫ = -((D.card : ℝ) - 1)⁻¹ * η ^ 2 * (Nat.choose k 2 : ℝ) * u := by
  intro u
  let Hbar := hessianOperator (batchLoss L D) θ
  have hHbar_sym : Hbar.toLinearMap.IsSymmetric :=
    hessian_isSymmetric (contDiffAt_batchLoss L D θ hL)
  have hneg_sym : (-η • Hbar).toLinearMap.IsSymmetric := fun x y => by
    change ⟪(-η) • Hbar x, y⟫ = ⟪x, (-η) • Hbar y⟫
    rw [real_inner_smul_left, real_inner_smul_right,
      show ⟪Hbar x, y⟫ = ⟪x, Hbar y⟫ from hHbar_sym x y]
  have hpow_sym : ∀ m : ℕ, ((-η • Hbar) ^ m).toLinearMap.IsSymmetric :=
    clm_pow_isSymmetric_sad hneg_sym
  have hi_zero : ∀ i ∈ Finset.range (k - 1), 1 ≤ i →
      ⟪((-η • Hbar) ^ i) (empGradHessCov D (hessWeightSum (-η • Hbar) k i) L θ), v⟫ = 0 :=
    fun i _ hi => by
      have hs := hpow_sym i
      rw [show ⟪((-η • Hbar) ^ i) (empGradHessCov D (hessWeightSum (-η • Hbar) k i) L θ), v⟫ =
          ⟪empGradHessCov D (hessWeightSum (-η • Hbar) k i) L θ, ((-η • Hbar) ^ i) v⟫ from
          hs _ _,
        pow_smul_eq_zero_of_apply_eq_zero (-η) hv_ker i hi, inner_zero_right]
  rcases Nat.lt_or_ge k 2 with hk2 | hk2
  · have hr : Finset.range (k - 1) = ∅ := by rw [show k - 1 = 0 by omega]; rfl
    have hc : Nat.choose k 2 = 0 := Nat.choose_eq_zero_of_lt hk2
    simp [biasMainSum_def, hr, hc]
  · have hpos : 0 < k - 1 := by omega
    rw [biasMainSum_def, real_inner_smul_left, real_inner_smul_left, sum_inner]
    have hsplit : ∑ i ∈ Finset.range (k - 1),
          ⟪((-η • Hbar) ^ i) (empGradHessCov D (hessWeightSum (-η • Hbar) k i) L θ), v⟫ =
        ⟪empGradHessCov D (hessWeightSum (-η • Hbar) k 0) L θ, v⟫ := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hpos)]
      have htail : ∑ i ∈ (Finset.range (k - 1)).erase 0,
            ⟪((-η • Hbar) ^ i) (empGradHessCov D (hessWeightSum (-η • Hbar) k i) L θ), v⟫ = 0 :=
        Finset.sum_eq_zero fun i hi =>
          hi_zero i (Finset.mem_erase.mp hi).2 (Nat.pos_of_ne_zero (Finset.mem_erase.mp hi).1)
      rw [htail, add_zero, pow_zero, one_apply_eq_self]
    have hi0 : ⟪empGradHessCov D (hessWeightSum (-η • Hbar) k 0) L θ, v⟫ =
        (Nat.choose k 2 : ℝ) * u := by
      rw [empGradHessCov_def, empAvg_def, real_inner_smul_left, sum_inner]
      have hterm : ∀ z ∈ D,
          ⟪(hessianOperator (L z) θ - Hbar)
              (hessWeightSum (-η • Hbar) k 0 (gradient (L z) θ - gradient (batchLoss L D) θ)),
            v⟫ =
          (Nat.choose k 2 : ℝ) * ⟪v, hessianOperator (L z) θ (gradient (L z) θ)⟫ := fun z hz => by
        have hHz_sym := hessian_isSymmetric (hL z hz)
        have hsub_sym : (hessianOperator (L z) θ - Hbar).toLinearMap.IsSymmetric := fun x y => by
          change ⟪hessianOperator (L z) θ x - Hbar x, y⟫ = ⟪x, hessianOperator (L z) θ y - Hbar y⟫
          rw [inner_sub_left, inner_sub_right,
            show ⟪hessianOperator (L z) θ x, y⟫ = ⟪x, hessianOperator (L z) θ y⟫ from hHz_sym x y,
            show ⟪Hbar x, y⟫ = ⟪x, Hbar y⟫ from hHbar_sym x y]
        have hv_diff : (hessianOperator (L z) θ - Hbar) v = hessianOperator (L z) θ v := by
          change hessianOperator (L z) θ v - Hbar v = hessianOperator (L z) θ v
          rw [show Hbar v = 0 from hv_ker, sub_zero]
        have hS0_sym := hessWeightSum_isSymmetric hHbar_sym η k 0
        rw [hstat, sub_zero,
          show ⟪(hessianOperator (L z) θ - Hbar)
              (hessWeightSum (-η • Hbar) k 0 (gradient (L z) θ)), v⟫ =
            ⟪hessWeightSum (-η • Hbar) k 0 (gradient (L z) θ),
              (hessianOperator (L z) θ - Hbar) v⟫ from hsub_sym _ _,
          hv_diff,
          show ⟪hessWeightSum (-η • Hbar) k 0 (gradient (L z) θ), hessianOperator (L z) θ v⟫ =
            ⟪gradient (L z) θ, hessWeightSum (-η • Hbar) k 0 (hessianOperator (L z) θ v)⟫ from
              hS0_sym _ _]
        have hS0v : hessWeightSum (-η • Hbar) k 0 (hessianOperator (L z) θ v) =
            (Nat.choose k 2 : ℝ) • hessianOperator (L z) θ v := by
          rw [hessWeightSum_def]
          have hI : Finset.Icc (0 + 2) k = insert 2 (Finset.Icc 3 k) := by
            ext h; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hI, FunLike.coe_sum, Finset.sum_apply, Finset.sum_insert (by simp)]
          have hrest : ∑ h ∈ Finset.Icc 3 k,
              ((Nat.choose k h : ℝ) • (-η • Hbar) ^ (h - 2)) (hessianOperator (L z) θ v) = 0 :=
            Finset.sum_eq_zero fun h hh => by
              have hh3 : 3 ≤ h := (Finset.mem_Icc.mp hh).1
              simp only [smul_apply]
              rw [pow_smul_eq_zero_of_apply_eq_zero (-η) (hcomm z hz) (h - 2) (by omega),
                smul_zero]
          simp only [Nat.sub_zero]
          rw [hrest, add_zero]
          simp
        rw [hS0v, real_inner_smul_right]
        congr 1
        rw [real_inner_comm, show ⟪hessianOperator (L z) θ v, gradient (L z) θ⟫ =
          ⟪v, hessianOperator (L z) θ (gradient (L z) θ)⟫ from hHz_sym v _]
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
      dsimp only [u]
      rw [empAvg_def, smul_eq_mul]
      ring
    rw [hsplit, hi0]
    ring

/-- Exact `m`-epoch expected without-replacement SGD trajectory on `E`, iterating the one-epoch
without-replacement expectation `x ↦ wrExpectation D k b (fun B => sgdEpoch L η B x)`. -/
def wrEpochIter [DecidableEq Z] (L : Z → E → ℝ) (η : ℝ) (D : Finset Z) (k b : ℕ) :
    ℕ → E → E
  | 0, θ => θ
  | m + 1, θ => wrExpectation D k b (fun B => sgdEpoch L η B (wrEpochIter L η D k b m θ))

@[simp]
theorem wrEpochIter_zero [DecidableEq Z] (L : Z → E → ℝ) (η : ℝ) (D : Finset Z) (k b : ℕ)
    (θ : E) : wrEpochIter L η D k b 0 θ = θ := by rfl

/-- One-epoch step recursion for `wrEpochIter`. -/
theorem wrEpochIter_succ [DecidableEq Z] (L : Z → E → ℝ) (η : ℝ) (D : Finset Z) (k b m : ℕ)
    (θ : E) :
    wrEpochIter L η D k b (m + 1) θ =
      wrExpectation D k b (fun B => sgdEpoch L η B (wrEpochIter L η D k b m θ)) := by rfl

/-- `m`-epoch linearized bias-drift trajectory around `θ` on a real Hilbert space `E`
(`appendix:stationary_point`, `tab:sad_1`–`tab:sad_2`), iterating one epoch of linearized GD
`(1 - η • hessianOperator (batchLoss L D) θ)^k` plus `biasMainSum L η D k θ`. -/
def linearizedBiasEpochIter (L : Z → E → ℝ) (η : ℝ) (D : Finset Z) (k : ℕ) (θ : E) : ℕ → E
  | 0 => θ
  | m + 1 =>
    θ + ((1 - η • hessianOperator (batchLoss L D) θ) ^ k)
          (linearizedBiasEpochIter L η D k θ m - θ) +
      biasMainSum L η D k θ

@[simp]
theorem linearizedBiasEpochIter_zero (L : Z → E → ℝ) (η : ℝ) (D : Finset Z) (k : ℕ) (θ : E) :
    linearizedBiasEpochIter L η D k θ 0 = θ := by rfl

/-- One-epoch step recursion for `linearizedBiasEpochIter`. -/
theorem linearizedBiasEpochIter_succ (L : Z → E → ℝ) (η : ℝ) (D : Finset Z) (k m : ℕ) (θ : E) :
    linearizedBiasEpochIter L η D k θ (m + 1) =
      θ + ((1 - η • hessianOperator (batchLoss L D) θ) ^ k)
            (linearizedBiasEpochIter L η D k θ m - θ) +
        biasMainSum L η D k θ := by rfl

omit [CompleteSpace E] in
private theorem pow_one_sub_smul_eigenvector {T : E →L[ℝ] E} (η : ℝ) {lam : ℝ} {v : E}
    (hv : T v = lam • v) : ∀ j : ℕ, ((1 - η • T) ^ j) v = (1 - η * lam) ^ j • v
  | 0 => by simp
  | j + 1 => by
    rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      pow_one_sub_smul_eigenvector η hv j, map_smul, sub_apply,
      one_apply_eq_self, smul_apply, hv, smul_smul,
      show v - (η * lam) • v = (1 - η * lam) • v by rw [sub_smul, one_smul], smul_smul,
      pow_succ', mul_comm]

/-- Along any eigenvector `v` (`hessianOperator (batchLoss L D) θ v = lam • v`) of a `C^2`
empirical loss on a real Hilbert space `E`, the `m`-epoch linearized bias-drift displacement
`⟪linearizedBiasEpochIter L η D k θ m - θ, v⟫` equals
`geomLinearizedOrbit ((1 - η * lam) ^ k) ⟪biasMainSum L η D k θ, v⟫ m`. -/
theorem inner_linearizedBiasEpochIter_eigenvector (L : Z → E → ℝ) (η : ℝ) (D : Finset Z)
    (k : ℕ) (θ v : E) {lam : ℝ} (hL : ∀ z ∈ D, ContDiffAt ℝ 2 (L z) θ)
    (heig : hessianOperator (batchLoss L D) θ v = lam • v) (m : ℕ) :
    ⟪linearizedBiasEpochIter L η D k θ m - θ, v⟫ =
      geomLinearizedOrbit ((1 - η * lam) ^ k) ⟪biasMainSum L η D k θ, v⟫ m := by
  let Hbar := hessianOperator (batchLoss L D) θ
  have hH_sym : Hbar.toLinearMap.IsSymmetric :=
    hessian_isSymmetric (contDiffAt_batchLoss L D θ hL)
  have hsub_sym : (1 - η • Hbar).toLinearMap.IsSymmetric := fun x y => by
    change ⟪x - η • Hbar x, y⟫ = ⟪x, y - η • Hbar y⟫
    rw [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      show ⟪Hbar x, y⟫ = ⟪x, Hbar y⟫ from hH_sym x y]
  have hpow_sym := clm_pow_isSymmetric_sad hsub_sym k
  have hpow_eig : ((1 - η • Hbar) ^ k) v = (1 - η * lam) ^ k • v :=
    pow_one_sub_smul_eigenvector η heig k
  induction m with
  | zero => simp
  | succ m ih =>
    rw [linearizedBiasEpochIter_succ,
      show θ + ((1 - η • Hbar) ^ k) (linearizedBiasEpochIter L η D k θ m - θ) +
          biasMainSum L η D k θ - θ =
        ((1 - η • Hbar) ^ k) (linearizedBiasEpochIter L η D k θ m - θ) +
          biasMainSum L η D k θ by abel,
      inner_add_left,
      show ⟪((1 - η • Hbar) ^ k) (linearizedBiasEpochIter L η D k θ m - θ), v⟫ =
        ⟪linearizedBiasEpochIter L η D k θ m - θ, ((1 - η • Hbar) ^ k) v⟫ from hpow_sym _ _,
      hpow_eig, real_inner_smul_right, ih, geomLinearizedOrbit_succ]

/-- When `hessianOperator (batchLoss L D) θ v = lam • v` and `biasMainSum L η D k θ = δ • v`,
the `m`-epoch linearized bias-drift iterate lies exactly on the ray `θ + ℝ ∙ v`. -/
theorem linearizedBiasEpochIter_eq_of_biasMainSum_smul (L : Z → E → ℝ) (η : ℝ) (D : Finset Z)
    (k : ℕ) (θ v : E) {lam δ : ℝ}
    (heig : hessianOperator (batchLoss L D) θ v = lam • v)
    (hbias : biasMainSum L η D k θ = δ • v) (m : ℕ) :
    linearizedBiasEpochIter L η D k θ m =
      θ + geomLinearizedOrbit ((1 - η * lam) ^ k) δ m • v := by
  have hpow_eig : ((1 - η • hessianOperator (batchLoss L D) θ) ^ k) v =
      (1 - η * lam) ^ k • v := pow_one_sub_smul_eigenvector η heig k
  induction m with
  | zero => simp
  | succ m ih =>
    rw [linearizedBiasEpochIter_succ, ih, add_sub_cancel_left, map_smul, hpow_eig, hbias,
      smul_smul, geomLinearizedOrbit_succ, add_smul, mul_comm, add_assoc]

/-- Repaired multi-epoch displacement along a flat direction (`prop:flat_areas`) on any real
Hilbert space `E`: at a stationary point `θ` (`∇L(D, θ) = 0`) with unit kernel vector
`v ∈ ker(∇²L(D, θ))` satisfying `hcomm` and `u ≠ 0`, `m` epochs of `linearizedBiasEpochIter`
displace along `v` by `-(m : ℝ) * ((|D| - 1)⁻¹ η² C(k, 2) u)`, achieving projection `≥ 1` along
the unit kernel travel direction `v_dir = -(u / |u|) • v` once
`m ≥ 2(|D| - 1) / (η² k (k - 1) |u|)`. -/
theorem prop_flat_areas_repaired (L : Z → E → ℝ) (D : Finset Z) (hD : 2 ≤ D.card)
    {k : ℕ} (hk : 2 ≤ k) {η : ℝ} (hη : η ≠ 0) (θ v : E) (hv : ‖v‖ = 1)
    (hL : ∀ z ∈ D, ContDiffAt ℝ 2 (L z) θ)
    (hstat : gradient (batchLoss L D) θ = 0)
    (hv_ker : hessianOperator (batchLoss L D) θ v = 0)
    (hcomm : ∀ z ∈ D, hessianOperator (batchLoss L D) θ (hessianOperator (L z) θ v) = 0)
    (hu : empAvg D (fun z => ⟪v, hessianOperator (L z) θ (gradient (L z) θ)⟫) ≠ 0) :
    let u := empAvg D fun z => ⟪v, hessianOperator (L z) θ (gradient (L z) θ)⟫
    let v_dir := -(u / |u|) • v
    ‖v_dir‖ = 1 ∧
      hessianOperator (batchLoss L D) θ v_dir = 0 ∧
      (∀ m : ℕ, ⟪linearizedBiasEpochIter L η D k θ m - θ, v⟫ =
        -(m : ℝ) * (((D.card : ℝ) - 1)⁻¹ * η ^ 2 * (Nat.choose k 2 : ℝ) * u)) ∧
      ∀ m : ℕ,
        2 * ((D.card : ℝ) - 1) / (η ^ 2 * (k : ℝ) * ((k : ℝ) - 1) * |u|) ≤ (m : ℝ) →
          1 ≤ ⟪linearizedBiasEpochIter L η D k θ m - θ, v_dir⟫ := by
  intro u v_dir
  have hu_abs_ne : |u| ≠ 0 := abs_ne_zero.mpr hu
  have hv_dir_norm : ‖v_dir‖ = 1 := by
    dsimp [v_dir]
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_div, abs_abs, div_self hu_abs_ne, hv, mul_one]
  have hv_dir_ker : hessianOperator (batchLoss L D) θ v_dir = 0 := by
    dsimp [v_dir]
    rw [map_smul, hv_ker, smul_zero]
  have hker := inner_biasMainSum_ker_repaired L η D k θ v hL hstat hv_ker hcomm
  dsimp only at hker
  have heig0 : hessianOperator (batchLoss L D) θ v = (0 : ℝ) • v := by simp [hv_ker]
  have hproj : ∀ m : ℕ, ⟪linearizedBiasEpochIter L η D k θ m - θ, v⟫ =
      -(m : ℝ) * (((D.card : ℝ) - 1)⁻¹ * η ^ 2 * (Nat.choose k 2 : ℝ) * u) := fun m => by
    have hm := inner_linearizedBiasEpochIter_eigenvector L η D k θ v hL heig0 m
    rw [mul_zero, sub_zero, one_pow, geomLinearizedOrbit_one, hker] at hm
    linarith
  refine ⟨hv_dir_norm, hv_dir_ker, hproj, fun m hm => ?_⟩
  have hch : (Nat.choose k 2 : ℝ) = (k : ℝ) * ((k : ℝ) - 1) / 2 := by
    have hnat := Nat.choose_two_right k
    have h2 : (2 * Nat.choose k 2 : ℕ) = k * (k - 1) := by
      rw [hnat]
      exact Nat.mul_div_cancel' (Nat.even_mul_pred_self k).two_dvd
    have hcast : (2 : ℝ) * (Nat.choose k 2 : ℝ) = (k : ℝ) * ((k : ℝ) - 1) := by
      have hk1 : 1 ≤ k := by omega
      have hcast' : (2 * Nat.choose k 2 : ℝ) = ((k * (k - 1) : ℕ) : ℝ) := by exact_mod_cast h2
      push_cast [hk1] at hcast'
      exact hcast'
    linarith
  have hn1 : (0 : ℝ) < (D.card : ℝ) - 1 := by
    have : (2 : ℝ) ≤ D.card := by exact_mod_cast hD
    linarith
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hu_pos : 0 < |u| := abs_pos.mpr hu
  have hden : 0 < η ^ 2 * (k : ℝ) * ((k : ℝ) - 1) * |u| :=
    mul_pos (mul_pos (mul_pos (sq_pos_iff.mpr hη) hk0) hk1) hu_pos
  have hmul : 2 * ((D.card : ℝ) - 1) ≤ (m : ℝ) * (η ^ 2 * (k : ℝ) * ((k : ℝ) - 1) * |u|) :=
    (div_le_iff₀ hden).mp hm
  have hu_div : u * (u / |u|) = |u| := by
    have hsq : u * u = |u| * |u| := by rw [← sq, ← sq, sq_abs]
    calc u * (u / |u|) = (u * u) / |u| := by ring
      _ = (|u| * |u|) / |u| := by rw [hsq]
      _ = |u| := mul_div_cancel_right₀ |u| hu_abs_ne
  dsimp only [v_dir]
  rw [real_inner_smul_right, hproj m]
  have heq :
      -(u / |u|) * (-(m : ℝ) * (((D.card : ℝ) - 1)⁻¹ * η ^ 2 * (Nat.choose k 2 : ℝ) * u)) =
        (m : ℝ) * (η ^ 2 * (k : ℝ) * ((k : ℝ) - 1) * |u|) / (2 * ((D.card : ℝ) - 1)) := by
    rw [hch]
    calc -(u / |u|) * (-(m : ℝ) *
            (((D.card : ℝ) - 1)⁻¹ * η ^ 2 * ((k : ℝ) * ((k : ℝ) - 1) / 2) * u))
        = (m : ℝ) * (((D.card : ℝ) - 1)⁻¹ * η ^ 2 * ((k : ℝ) * ((k : ℝ) - 1) / 2) *
            (u * (u / |u|))) := by ring
      _ = (m : ℝ) * (((D.card : ℝ) - 1)⁻¹ * η ^ 2 * ((k : ℝ) * ((k : ℝ) - 1) / 2) * |u|) := by
          rw [hu_div]
      _ = (m : ℝ) * (η ^ 2 * (k : ℝ) * ((k : ℝ) - 1) * |u|) / (2 * ((D.card : ℝ) - 1)) := by
          field_simp [hn1.ne']
  rw [heq, one_le_div (by positivity)]
  exact hmul

end FlatAreas

section FlatAreasCounterexamples

private abbrev sadE2 := EuclideanSpace ℝ (Fin 2)

private noncomputable def sadP0 : sadE2 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0

private noncomputable def sadP1 : sadE2 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1

private noncomputable def sadHop (t : ℝ) : sadE2 →L[ℝ] sadE2 :=
  sadP0.smulRight !₂[(0 : ℝ), t] + sadP1.smulRight !₂[t, (3 : ℝ)]

/-- 2D quadratic counterexample for `k = 3` justifying the invariance hypothesis
`∇²L(D, θ)(∇²L(z, θ) v) = 0` (`hcomm`) in `inner_biasMainSum_ker_repaired` (`prop:flat_areas`):
on `EuclideanSpace ℝ (Fin 2)` with `D = {0, 1, 2, 3}`, `k = 3`, `θ = 0`, `v = !₂[1, 0]`, and
`L(z, x) = (3/2) x₁² + s_z x₀ x₁ + s_z x₁`, `θ = 0` is stationary, `‖v‖ = 1`, `v ∈ ker(∇²L(D, 0))`,
and `u = 1 ≠ 0`, yet because `∇²L(D, 0)(∇²L(0, 0) v) = !₂[0, 3] ≠ 0`, `⟪biasMainSum L η D 3 0, v⟫`
equals `-η²(1 - η)` rather than `-(|D| - 1)⁻¹ η² C(3, 2) u = -η²` (differing at `η = 1/10`,
`c = 3/10 < 1`, and vanishing completely at `η = 1`). -/
theorem prop_flat_areas_hcomm_counterexample :
    let D : Finset ℕ := {0, 1, 2, 3}
    let s : ℕ → ℝ := fun z => if z < 2 then 1 else -1
    let L : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ := fun z x =>
      (3 / 2 : ℝ) * (x 1) ^ 2 + s z * x 0 * x 1 + s z * x 1
    let θ : EuclideanSpace ℝ (Fin 2) := 0
    let v : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
    let u := empAvg D fun z => ⟪v, hessianOperator (L z) θ (gradient (L z) θ)⟫
    ‖v‖ = 1 ∧
      gradient (batchLoss L D) θ = 0 ∧
      hessianOperator (batchLoss L D) θ v = 0 ∧
      hessianOperator (batchLoss L D) θ (hessianOperator (L 0) θ v) ≠ 0 ∧
      u = 1 ∧
      (∀ η : ℝ, ⟪biasMainSum L η D 3 θ, v⟫ = -η ^ 2 * (1 - η)) ∧
      ⟪biasMainSum L (1 / 10) D 3 θ, v⟫ ≠
        -((D.card : ℝ) - 1)⁻¹ * (1 / 10 : ℝ) ^ 2 * (Nat.choose 3 2 : ℝ) * u ∧
      ⟪biasMainSum L 1 D 3 θ, v⟫ = 0 := by
  intro D s L θ v u
  have hD_card : D.card = 4 := by decide
  have hs_sq : ∀ z, s z ^ 2 = 1 := fun z => by dsimp only [s]; split_ifs <;> norm_num
  have hs_sum : ∑ z ∈ D, s z = 0 := by
    dsimp only [D]; repeat rw [Finset.sum_insert (by decide)]
    rw [Finset.sum_singleton]; simp [s]
  have hL_calc : ∀ z : ℕ, ContDiff ℝ 2 (L z) ∧
      (∀ x : sadE2, gradient (L z) x = sadHop (s z) x + !₂[0, s z]) ∧
      (∀ x : sadE2, hessianOperator (L z) x = sadHop (s z)) := fun z => by
    have hp0c : ContDiff ℝ 2 sadP0 := sadP0.contDiff
    have hp1c : ContDiff ℝ 2 sadP1 := sadP1.contDiff
    have hc : ContDiff ℝ 2 (L z) := by
      change ContDiff ℝ 2 (fun x : sadE2 =>
        (3 / 2 : ℝ) * (sadP1 x) ^ 2 + s z * sadP0 x * sadP1 x + s z * sadP1 x)
      exact ((contDiff_const.mul (hp1c.pow 2)).add ((contDiff_const.mul hp0c).mul hp1c)).add
        (contDiff_const.mul hp1c)
    have hgr : ∀ x : sadE2, gradient (L z) x = sadHop (s z) x + !₂[0, s z] := fun x => by
      have hd0 := sadP0.hasFDerivAt (x := x)
      have hd1 := sadP1.hasFDerivAt (x := x)
      have h1sq :
          HasFDerivAt (fun y : sadE2 => (3 / 2 : ℝ) * (sadP1 y) ^ 2) ((3 * sadP1 x) • sadP1) x := by
        have h := (hd1.fun_mul hd1).const_mul (3 / 2 : ℝ)
        convert h using 1
        · ext y; ring
        · ext w; simp only [smul_apply, add_apply, smul_eq_mul]; ring
      have h01 := (hd0.const_mul (s z)).fun_mul hd1
      have hlin1 := hd1.const_mul (s z)
      have hf : HasFDerivAt (L z)
          ((s z * sadP1 x) • sadP0 + (3 * sadP1 x + s z * sadP0 x + s z) • sadP1) x := by
        change HasFDerivAt (fun y : sadE2 =>
          (3 / 2 : ℝ) * (sadP1 y) ^ 2 + s z * sadP0 y * sadP1 y + s z * sadP1 y) _ x
        convert (h1sq.fun_add h01).fun_add hlin1 using 1
        ext w
        simp only [add_apply, smul_apply, smul_eq_mul]
        ring
      have hgrad : HasGradientAt (L z) (sadHop (s z) x + !₂[0, s z]) x := by
        rw [hasGradientAt_iff_hasFDerivAt]
        convert hf using 1
        ext w
        simp only [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Fin.sum_univ_two,
          PiLp.add_apply, sadHop, add_apply, ContinuousLinearMap.smulRight_apply,
          smul_apply, sadP0, sadP1, PiLp.proj_apply, RCLike.inner_apply,
          conj_trivial, smul_eq_mul]
        norm_num [Fin.isValue]
        ring
      exact hgrad.gradient
    have hhs : ∀ x : sadE2, hessianOperator (L z) x = sadHop (s z) := fun x => by
      rw [← fderiv_gradient, show gradient (L z) = fun y => sadHop (s z) y + !₂[0, s z] from
        funext hgr, ((sadHop (s z)).hasFDerivAt (x := x) |>.add_const (!₂[0, s z] : sadE2)).fderiv]
    exact ⟨hc, hgr, hhs⟩
  have hv_norm : ‖v‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [v]
  have hg0_z : ∀ z, gradient (L z) θ = !₂[0, s z] := fun z => by
    rw [(hL_calc z).2.1 θ]
    have h0 : sadHop (s z) θ = 0 := by
      ext i; fin_cases i <;> simp [sadHop, θ, sadP0, sadP1]
    rw [h0, zero_add]
  have hstat : gradient (batchLoss L D) θ = 0 := by
    rw [gradient_batchLoss L D θ fun z _ => (hL_calc z).1.differentiable (by norm_num) θ]
    simp_rw [hg0_z]
    rw [empAvg_def, hD_card]
    ext i; fin_cases i <;> simp [hs_sum]
  have hHbar : hessianOperator (batchLoss L D) θ = sadHop 0 := by
    rw [hessian_batchLoss L D θ fun z _ => (hL_calc z).1.contDiffAt]
    simp_rw [(hL_calc _).2.2 θ]
    have hsplit : ∀ z, sadHop (s z) = sadHop 0 + s z • (sadP0.smulRight !₂[(0 : ℝ), 1] +
        sadP1.smulRight !₂[1, (0 : ℝ)]) := fun z => by
      ext w i; fin_cases i <;> simp [sadHop, sadP0, sadP1, PiLp.proj_apply] <;> ring
    simp_rw [hsplit]
    rw [empAvg_def, Finset.sum_add_distrib, Finset.sum_const, ← Finset.sum_smul, hs_sum,
      zero_smul, add_zero, hD_card, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
      inv_mul_cancel₀ (by norm_num), one_smul]
  have hv_ker : hessianOperator (batchLoss L D) θ v = 0 := by
    rw [hHbar]
    ext i; fin_cases i <;> simp [sadHop, v, sadP0, sadP1, PiLp.proj_apply]
  have hhcomm_ne : hessianOperator (batchLoss L D) θ (hessianOperator (L 0) θ v) ≠ 0 := by
    rw [hHbar, (hL_calc 0).2.2 θ]
    intro h
    have h1 := congrArg (fun w : sadE2 => w 1) h
    simp [sadHop, v, s, sadP0, sadP1, PiLp.proj_apply] at h1
  have hu_eq : u = 1 := by
    dsimp only [u]
    simp_rw [hg0_z, (hL_calc _).2.2 θ]
    have hhop_g : ∀ z, sadHop (s z) !₂[0, s z] = !₂[1, 3 * s z] := fun z => by
      ext i; fin_cases i
      · simp [sadHop, sadP0, sadP1, PiLp.proj_apply]; linarith [hs_sq z]
      · simp [sadHop, sadP0, sadP1, PiLp.proj_apply]; ring
    simp_rw [hhop_g]
    have hterm : ∀ z ∈ D, ⟪v, (!₂[1, 3 * s z] : sadE2)⟫ = 1 := fun _ _ => by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp [v]
    rw [empAvg_def, Finset.sum_congr rfl hterm, Finset.sum_const, hD_card, nsmul_eq_mul]
    norm_num
  have hbias_η : ∀ η : ℝ, ⟪biasMainSum L η D 3 θ, v⟫ = -η ^ 2 * (1 - η) := fun η => by
    rw [biasMainSum_def, hHbar, hD_card, show (3 : ℕ) - 1 = 2 by rfl, Finset.sum_range_succ,
      Finset.sum_range_one, pow_zero, pow_one, one_apply_eq_self]
    have hi1 : ⟪(-η • sadHop 0) (empGradHessCov D (hessWeightSum (-η • sadHop 0) 3 1) L θ), v⟫ =
        0 := by
      have hsym0 : (sadHop 0).toLinearMap.IsSymmetric := by
        rw [← hHbar]
        exact hessian_isSymmetric (contDiffAt_batchLoss L D θ fun z _ => (hL_calc z).1.contDiffAt)
      have hv0 : sadHop 0 v = 0 := by rwa [← hHbar]
      change ⟪(-η) • sadHop 0 (empGradHessCov D (hessWeightSum (-η • sadHop 0) 3 1) L θ), v⟫ = 0
      rw [real_inner_smul_left,
        show ⟪sadHop 0 (empGradHessCov D (hessWeightSum (-η • sadHop 0) 3 1) L θ), v⟫ =
          ⟪empGradHessCov D (hessWeightSum (-η • sadHop 0) 3 1) L θ, sadHop 0 v⟫ from hsym0 _ _,
        hv0, inner_zero_right, mul_zero]
    have hS0 : hessWeightSum (-η • sadHop 0) 3 0 = (3 : ℝ) • 1 + (-η • sadHop 0) := by
      rw [hessWeightSum_def, show Finset.Icc (0 + 2) 3 = {2, 3} from by decide,
        Finset.sum_pair (by decide)]
      simp [Nat.choose]
    have hcov0 : ⟪empGradHessCov D (hessWeightSum (-η • sadHop 0) 3 0) L θ, v⟫ = 3 * (1 - η) := by
      rw [hS0, empGradHessCov_def, hHbar, hstat]
      have hw : ∀ z,
          (((3 : ℝ) • (1 : sadE2 →L[ℝ] sadE2) + (-η • sadHop 0)) !₂[0, s z]) =
            !₂[0, 3 * (1 - η) * s z] := fun z => by
        ext i; fin_cases i <;> simp [sadHop, sadP0, sadP1, PiLp.proj_apply]; ring
      have hterm : ∀ z ∈ D,
          (hessianOperator (L z) θ - sadHop 0)
            (((3 : ℝ) • (1 : sadE2 →L[ℝ] sadE2) + (-η • sadHop 0)) (gradient (L z) θ - 0)) =
            !₂[3 * (1 - η), 0] := fun z _ => by
        rw [(hL_calc z).2.2 θ, hg0_z z, sub_zero, hw z]
        ext i; fin_cases i
        · simp only [Fin.zero_eta, Fin.isValue, sub_apply, sadHop, add_apply,
            ContinuousLinearMap.smulRight_apply, sadP0, sadP1, PiLp.proj_apply, PiLp.sub_apply,
            PiLp.add_apply, PiLp.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_fin_one, smul_eq_mul, mul_zero, zero_add, sub_zero]
          calc 3 * (1 - η) * s z * s z
              = 3 * (1 - η) * s z ^ 2 := by ring
            _ = 3 * (1 - η) := by rw [hs_sq z, mul_one]
        · simp [sadHop, sadP0, sadP1, PiLp.proj_apply]
      rw [empAvg_def, Finset.sum_congr rfl hterm, Finset.sum_const, hD_card,
        ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ (by norm_num), one_smul,
        PiLp.inner_apply, Fin.sum_univ_two]
      simp [v]
    rw [real_inner_smul_left, real_inner_smul_left, inner_add_left, hi1, add_zero, hcov0]
    ring
  refine ⟨hv_norm, hstat, hv_ker, hhcomm_ne, hu_eq, hbias_η, ?_, ?_⟩
  · rw [hbias_η, hD_card, hu_eq]
    norm_num [Nat.choose]
  · rw [hbias_η]
    norm_num

/-- Counterexample to `prop:flat_areas`: for a flat stationary quadratic with `D = {0, 1, 2, 3}`,
`k = 2, b = 2, η = 1/2, c = 1, u = -1 ≠ 0`, `12` epochs give unit displacement `+1` whereas the
paper's `2b / (η c² |u|)` gives `8 ≠ 12`; moreover, when `u = +1 > 0`, the drift moves in the
opposite direction `-1/12 < 0` along `+v`. -/
theorem prop_flat_areas_counterexample :
    let h : ℕ → ℝ := fun z => if z < 2 then 1 else -1
    let gPos : ℕ → ℝ := fun z => if z < 2 then 1 else -1
    let gNeg : ℕ → ℝ := fun z => if z < 2 then -1 else 1
    let LPos : ℕ → ℝ → ℝ := fun z θ => (1 / 2 : ℝ) * h z * θ ^ 2 + gPos z * θ
    let LNeg : ℕ → ℝ → ℝ := fun z θ => (1 / 2 : ℝ) * h z * θ ^ 2 + gNeg z * θ
    let D : Finset ℕ := {0, 1, 2, 3}
    let η : ℝ := 1 / 2
    let k : ℕ := 2
    let b : ℕ := 2
    let c : ℝ := η * k
    let uNeg := empAvg D fun z => ⟪(1 : ℝ), hessianOperator (LNeg z) 0 (gradient (LNeg z) 0)⟫
    let uPos := empAvg D fun z => ⟪(1 : ℝ), hessianOperator (LPos z) 0 (gradient (LPos z) 0)⟫
    (hessianOperator (batchLoss LNeg D) 0 1 = 0 ∧ uNeg = -1 ∧
        2 * ((D.card : ℝ) - 1) / (η ^ 2 * (k : ℝ) * ((k : ℝ) - 1) * |uNeg|) = 12 ∧
        2 * (b : ℝ) / (η * c ^ 2 * |uNeg|) = 8 ∧
        12 * biasMainSum LNeg η D k 0 = 1) ∧
      (hessianOperator (batchLoss LPos D) 0 1 = 0 ∧ uPos = 1 ∧
        biasMainSum LPos η D k 0 = -(1 / 12)) := by
  intro h gPos gNeg LPos LNeg D η k b c uNeg uPos
  have hD_card : D.card = 4 := by decide
  have hquad : ∀ (g : ℕ → ℝ) (z : ℕ) (θ : ℝ),
      ContDiffAt ℝ 2 (fun x => (1 / 2 : ℝ) * h z * x ^ 2 + g z * x) θ ∧
      gradient (fun x => (1 / 2 : ℝ) * h z * x ^ 2 + g z * x) θ = h z * θ + g z ∧
      hessianOperator (fun x => (1 / 2 : ℝ) * h z * x ^ 2 + g z * x) θ =
        h z • (1 : ℝ →L[ℝ] ℝ) := by
    intro g z θ
    have hc : ContDiff ℝ 2 (fun x => (1 / 2 : ℝ) * h z * x ^ 2 + g z * x) :=
      (contDiff_const.mul (contDiff_id.pow 2)).add (contDiff_const.mul contDiff_id)
    have hgf : ∀ y : ℝ, gradient (fun x => (1 / 2 : ℝ) * h z * x ^ 2 + g z * x) y =
        h z * y + g z := fun y => by
      have hd : HasDerivAt (fun x => (1 / 2 : ℝ) * h z * x ^ 2 + g z * x) (h z * y + g z) y := by
        have hsq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * y) y := by simpa using hasDerivAt_pow 2 y
        convert (hsq.const_mul ((1 / 2 : ℝ) * h z)).fun_add
          ((hasDerivAt_id y).const_mul (g z)) using 1
        · ext x; simp
        · ring
      rw [gradient_eq_deriv', hd.deriv]
    have hhs : hessianOperator (fun x => (1 / 2 : ℝ) * h z * x ^ 2 + g z * x) θ =
        h z • (1 : ℝ →L[ℝ] ℝ) := by
      have hd2 : HasDerivAt (fun y => h z * y + g z) (h z) θ := by
        convert ((hasDerivAt_id θ).const_mul (h z)).fun_add (hasDerivAt_const θ (g z)) using 1
        · ext x; simp
        · ring
      ext
      rw [← fderiv_gradient, show gradient (fun x => (1 / 2 : ℝ) * h z * x ^ 2 + g z * x) =
        fun y => h z * y + g z from funext hgf, hd2.hasFDerivAt.fderiv]
      simp [smul_eq_mul]
    exact ⟨hc.contDiffAt, hgf θ, hhs⟩
  have heh : ∑ z ∈ D, h z = 0 := by
    dsimp only [D]; repeat rw [Finset.sum_insert (by decide)]
    rw [Finset.sum_singleton]; simp [h]
  have hegNeg : ∑ z ∈ D, gNeg z = 0 := by
    dsimp only [D]; repeat rw [Finset.sum_insert (by decide)]
    rw [Finset.sum_singleton]; simp [gNeg]
  have hegPos : ∑ z ∈ D, gPos z = 0 := by
    dsimp only [D]; repeat rw [Finset.sum_insert (by decide)]
    rw [Finset.sum_singleton]; simp [gPos]
  have hHneg : hessianOperator (batchLoss LNeg D) 0 = 0 := by
    rw [hessian_batchLoss LNeg D 0 fun z _ => (hquad gNeg z 0).1]
    ext
    simp only [empAvg_def, hD_card, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul,
      zero_apply]
    dsimp only [LNeg]
    simp_rw [(hquad gNeg _ 0).2.2, smul_apply, one_apply_eq_self, smul_eq_mul, ← Finset.sum_mul,
      heh]
    simp
  have hHpos : hessianOperator (batchLoss LPos D) 0 = 0 := by
    rw [hessian_batchLoss LPos D 0 fun z _ => (hquad gPos z 0).1]
    ext
    simp only [empAvg_def, hD_card, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul,
      zero_apply]
    dsimp only [LPos]
    simp_rw [(hquad gPos _ 0).2.2, smul_apply, one_apply_eq_self, smul_eq_mul, ← Finset.sum_mul,
      heh]
    simp
  have hgNeg0 : gradient (batchLoss LNeg D) 0 = 0 := by
    rw [gradient_batchLoss LNeg D 0 fun z _ => (hquad gNeg z 0).1.differentiableAt (by norm_num)]
    simp only [empAvg_def, hD_card, smul_eq_mul]
    dsimp only [LNeg]
    simp_rw [(hquad gNeg _ 0).2.1, mul_zero, zero_add, hegNeg]
    ring
  have hgPos0 : gradient (batchLoss LPos D) 0 = 0 := by
    rw [gradient_batchLoss LPos D 0 fun z _ => (hquad gPos z 0).1.differentiableAt (by norm_num)]
    simp only [empAvg_def, hD_card, smul_eq_mul]
    dsimp only [LPos]
    simp_rw [(hquad gPos _ 0).2.1, mul_zero, zero_add, hegPos]
    ring
  have huNeg : uNeg = -1 := by
    dsimp only [uNeg, LNeg]
    simp_rw [(hquad gNeg _ 0).2.1, (hquad gNeg _ 0).2.2]
    simp only [empAvg_def, hD_card, mul_zero, zero_add, smul_apply, one_apply_eq_self, smul_eq_mul,
      RCLike.inner_apply, conj_trivial]
    dsimp only [D]; repeat rw [Finset.sum_insert (by decide)]
    rw [Finset.sum_singleton]; simp [h, gNeg]; norm_num
  have huPos : uPos = 1 := by
    dsimp only [uPos, LPos]
    simp_rw [(hquad gPos _ 0).2.1, (hquad gPos _ 0).2.2]
    simp only [empAvg_def, hD_card, mul_zero, zero_add, smul_apply, one_apply_eq_self, smul_eq_mul,
      RCLike.inner_apply, conj_trivial]
    dsimp only [D]; repeat rw [Finset.sum_insert (by decide)]
    rw [Finset.sum_singleton]; simp [h, gPos]; norm_num
  have hbNeg := inner_biasMainSum_ker_repaired LNeg η D k 0 (1 : ℝ)
    (fun z _ => (hquad gNeg z 0).1) hgNeg0 (by simp [hHneg]) (fun z _ => by simp [hHneg])
  have hbPos := inner_biasMainSum_ker_repaired LPos η D k 0 (1 : ℝ)
    (fun z _ => (hquad gPos z 0).1) hgPos0 (by simp [hHpos]) (fun z _ => by simp [hHpos])
  rw [show ⟪biasMainSum LNeg η D k 0, (1 : ℝ)⟫ = biasMainSum LNeg η D k 0 by simp,
    show (empAvg D fun z => ⟪(1 : ℝ), hessianOperator (LNeg z) 0 (gradient (LNeg z) 0)⟫) =
      uNeg from rfl,
    huNeg, hD_card] at hbNeg
  rw [show ⟪biasMainSum LPos η D k 0, (1 : ℝ)⟫ = biasMainSum LPos η D k 0 by simp,
    show (empAvg D fun z => ⟪(1 : ℝ), hessianOperator (LPos z) 0 (gradient (LPos z) 0)⟫) =
      uPos from rfl,
    huPos, hD_card] at hbPos
  refine ⟨⟨by simp [hHneg], huNeg, ?_, ?_, ?_⟩, ⟨by simp [hHpos], huPos, ?_⟩⟩
  · rw [huNeg, hD_card]; norm_num [η, k]
  · rw [huNeg]; norm_num [c, η, k, b]
  · rw [hbNeg]; norm_num [η, k]
  · rw [hbPos]; norm_num [η, k]

end FlatAreasCounterexamples

end Papers.arxiv_2312_16143
