module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yash Rastogi, "Extremal Growth of Multiple
   Toeplitz Operators and Applications to Numerical Stability of Approximation Schemes",
   arXiv:2309.01759, https://arxiv.org/abs/2309.01759v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.CStarAlgebra.Spectrum
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import TauCeti.Analysis.Fourier.Hardy.Basic
public import TauCeti.Analysis.Fourier.Hardy.DiskFunction
public import TauCeti.Analysis.Fourier.Hardy.Hankel.Basic
public import TauCeti.Analysis.Fourier.Hardy.Multiplier
public import TauCeti.Analysis.Fourier.Hardy.ReproducingKernel
public import TauCeti.Analysis.Fourier.Hardy.Toeplitz
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import TauCeti.Analysis.Fourier.Hardy.BrownHalmos
import TauCeti.MeasureTheory.Function.Lp.BoundedContinuous

/-!
# Background Definitions and Preliminaries

This module formalizes the background definitions, operator-theoretic preliminaries, Hardy-space
reproducing kernel identities, and concrete multiple-Toeplitz operator families from Section 2 of
Yash Rastogi, *Extremal Growth of Multiple Toeplitz Operators and Applications to Numerical
Stability of Approximation Schemes* (`arXiv:2309.01759v1`). All results are proved under standard
Lean axioms.

## Main declarations

* `powerBound`, `IsPowerBounded`, `kreissResolventBoundOn`, `kreissResolventBound`: the power
  bound `M(A) = sup_{n ≥ 0} ‖A^n‖` and the Kreiss-Ritt resolvent quantities `P_S(A)` and `P(A)`.
* `diagEuclideanOp`: diagonal operators on finite-dimensional complex Euclidean space, satisfying
  `P(D) = 1` when the spectrum lies in the closed unit disk.
* `one_le_kreissResolventBound`: general lower bound `1 ≤ P(A)` for operators with spectrum in the
  closed unit disk.
* `kreissResolventBound_le_powerBound_of_sphere_subset_spectrum`,
  `kreissResolventBound_le_powerBound_of_toeplitz_conj`: upper bound `P(A) ≤ M(A)`.
* `hardySpaceRKHS`: local `RKHS` instance on `TauCeti.HardySpace` over the open unit disk.
* `adjoint_toeplitz_reproducingKernel`: action of `T_q^*` on Szegő reproducing kernels for
  bounded analytic multipliers `q`.
* `lie_eq_zero_iff_commute`, `rankOneOp`: commutator equivalence and rank-one operator `u v^*`.
* `coordSymbol`, `conjCoordSymbol`, `realPartCoordSymbol`, `linearSymbol`, `invLinearSymbol`:
  concrete `L∞` symbols on the unit circle.
* `conjShiftOp`, `conjCosineOp`: the two conjugated Toeplitz operator families
  `T_{1+βz}^{-1} T_{\bar{z}} T_{1+βz}` and `T_{1+βz}^{-1} T_{(z+\bar{z})/2} T_{1+βz}`,
  together with their non-Toeplitz, non-normal, and non-contraction properties for `0 < |β| < 1`.

## Source correspondence

* Section 2.1: `powerBound`, `IsPowerBounded`, `kreissResolventBoundOn`, `kreissResolventBound`,
  `diagEuclideanOp`, `one_le_powerBound`, `one_le_kreissResolventBound`.
* Section 2.2–2.3: `hardySpaceRKHS`, `diskFunction_toeplitz_of_mem_hardyMultiplierAlgebra`,
  `adjoint_toeplitz_reproducingKernel`.
* Section 2.4: `coordSymbol`, `conjCoordSymbol`, `realPartCoordSymbol`, `linearSymbol`,
  `invLinearSymbol`, `conjShiftOp`, `conjCosineOp`,
  `kreissResolventBound_le_powerBound_of_toeplitz_conj`.
* Section 2.5: `lie_eq_zero_iff_commute`, `rankOneOp`.

## Formalization Notes

No source discrepancies arise in Section 2.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal InnerProductSpace ComplexConjugate

namespace Papers.arxiv_2309_01759

/-! ### Section 2.1: Power bounds and resolvent conditions -/

section PowerAndResolvent

variable {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℂ X]

/-- The power bound `M(A) = sup_{n ≥ 0} ‖A^n‖` of a bounded linear operator, valued in `ℝ≥0∞`. -/
def powerBound (A : X →L[ℂ] X) : ℝ≥0∞ := ⨆ n : ℕ, ‖A ^ n‖ₑ

/-- A bounded linear operator is power-bounded when its power bound is finite. -/
def IsPowerBounded (A : X →L[ℂ] X) : Prop := powerBound A < ⊤

/-- The resolvent bound `P_S(A) = sup_{|z| > 1} dist(z, S) ‖(z I - A)^{-1}‖` relative to a
reference set `S ⊆ ℂ`, valued in `ℝ≥0∞`. -/
def kreissResolventBoundOn (S : Set ℂ) (A : X →L[ℂ] X) : ℝ≥0∞ :=
  ⨆ (z : ℂ) (_ : 1 < ‖z‖), ENNReal.ofReal (Metric.infDist z S) * ‖resolvent A z‖ₑ

/-- The Kreiss-Ritt resolvent bound `P(A) = sup_{|z| > 1} dist(z, σ(A)) ‖(z I - A)^{-1}‖`. -/
def kreissResolventBound (A : X →L[ℂ] X) : ℝ≥0∞ := kreissResolventBoundOn (spectrum ℂ A) A

theorem powerBound_def (A : X →L[ℂ] X) : powerBound A = ⨆ n : ℕ, ‖A ^ n‖ₑ := rfl

theorem isPowerBounded_def (A : X →L[ℂ] X) : IsPowerBounded A ↔ powerBound A < ⊤ := Iff.rfl

@[simp]
theorem isPowerBounded_iff (A : X →L[ℂ] X) : IsPowerBounded A ↔ powerBound A < ⊤ := Iff.rfl

theorem kreissResolventBoundOn_def (S : Set ℂ) (A : X →L[ℂ] X) :
    kreissResolventBoundOn S A =
      ⨆ (z : ℂ) (_ : 1 < ‖z‖), ENNReal.ofReal (Metric.infDist z S) * ‖resolvent A z‖ₑ := rfl

theorem kreissResolventBound_def (A : X →L[ℂ] X) :
    kreissResolventBound A = kreissResolventBoundOn (spectrum ℂ A) A := rfl

theorem enorm_pow_le_powerBound (A : X →L[ℂ] X) (n : ℕ) : ‖A ^ n‖ₑ ≤ powerBound A :=
  le_iSup (fun k : ℕ ↦ ‖A ^ k‖ₑ) n

theorem powerBound_le_iff {A : X →L[ℂ] X} {c : ℝ≥0∞} :
    powerBound A ≤ c ↔ ∀ n : ℕ, ‖A ^ n‖ₑ ≤ c := iSup_le_iff

theorem powerBound_le_ofReal_iff {A : X →L[ℂ] X} {c : ℝ} (hc : 0 ≤ c) :
    powerBound A ≤ ENNReal.ofReal c ↔ ∀ n : ℕ, ‖A ^ n‖ ≤ c := by
  rw [powerBound_le_iff]
  simp_rw [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff hc]

theorem bddAbove_range_norm_pow {A : X →L[ℂ] X} (hA : IsPowerBounded A) :
    BddAbove (Set.range fun n : ℕ ↦ ‖A ^ n‖) := by
  refine ⟨(powerBound A).toReal, ?_⟩
  rintro _ ⟨n, rfl⟩
  dsimp only
  rw [← toReal_eNorm]
  exact ENNReal.toReal_mono hA.ne (enorm_pow_le_powerBound A n)

theorem norm_pow_le_toReal_powerBound {A : X →L[ℂ] X} (hA : IsPowerBounded A) (n : ℕ) :
    ‖A ^ n‖ ≤ (powerBound A).toReal := by
  rw [← toReal_eNorm]
  exact ENNReal.toReal_mono hA.ne (enorm_pow_le_powerBound A n)

theorem toReal_powerBound_eq_ciSup {A : X →L[ℂ] X} (hA : IsPowerBounded A) :
    (powerBound A).toReal = ⨆ n : ℕ, ‖A ^ n‖ := by
  refine le_antisymm ?_ (ciSup_le fun n ↦ norm_pow_le_toReal_powerBound hA n)
  have hsup_nn : 0 ≤ ⨆ n : ℕ, ‖A ^ n‖ :=
    (norm_nonneg (A ^ 0)).trans (le_ciSup (bddAbove_range_norm_pow hA) 0)
  have hle : powerBound A ≤ ENNReal.ofReal (⨆ n : ℕ, ‖A ^ n‖) := by
    refine powerBound_le_iff.mpr fun n ↦ ?_
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (le_ciSup (bddAbove_range_norm_pow hA) n)
  calc (powerBound A).toReal
      ≤ (ENNReal.ofReal (⨆ n : ℕ, ‖A ^ n‖)).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    _ = ⨆ n : ℕ, ‖A ^ n‖ := ENNReal.toReal_ofReal hsup_nn

theorem isPowerBounded_iff_bddAbove (A : X →L[ℂ] X) :
    IsPowerBounded A ↔ BddAbove (Set.range fun n : ℕ ↦ ‖A ^ n‖) := by
  constructor
  · exact bddAbove_range_norm_pow
  · rintro ⟨C, hC⟩
    have hC₀ : 0 ≤ C := (norm_nonneg (A ^ 0)).trans (hC ⟨0, rfl⟩)
    exact ((powerBound_le_ofReal_iff hC₀).mpr fun n ↦ hC ⟨n, rfl⟩).trans_lt ENNReal.ofReal_lt_top

theorem kreissResolventBoundOn_le_iff {S : Set ℂ} {A : X →L[ℂ] X} {c : ℝ≥0∞} :
    kreissResolventBoundOn S A ≤ c ↔
      ∀ z : ℂ, 1 < ‖z‖ → ENNReal.ofReal (Metric.infDist z S) * ‖resolvent A z‖ₑ ≤ c := by
  simp only [kreissResolventBoundOn, iSup_le_iff]

theorem le_kreissResolventBoundOn_of_one_lt_norm {S : Set ℂ} {A : X →L[ℂ] X}
    {z : ℂ} (hz : 1 < ‖z‖) :
    ENNReal.ofReal (Metric.infDist z S) * ‖resolvent A z‖ₑ ≤ kreissResolventBoundOn S A :=
  le_iSup₂ (f := fun (w : ℂ) (_ : 1 < ‖w‖) ↦
    ENNReal.ofReal (Metric.infDist w S) * ‖resolvent A w‖ₑ) z hz

theorem kreissResolventBound_le_iff {A : X →L[ℂ] X} {c : ℝ≥0∞} :
    kreissResolventBound A ≤ c ↔
      ∀ z : ℂ, 1 < ‖z‖ →
        ENNReal.ofReal (Metric.infDist z (spectrum ℂ A)) * ‖resolvent A z‖ₑ ≤ c :=
  kreissResolventBoundOn_le_iff

theorem le_kreissResolventBound_of_one_lt_norm {A : X →L[ℂ] X} {z : ℂ} (hz : 1 < ‖z‖) :
    ENNReal.ofReal (Metric.infDist z (spectrum ℂ A)) * ‖resolvent A z‖ₑ ≤
      kreissResolventBound A :=
  le_kreissResolventBoundOn_of_one_lt_norm hz

theorem infDist_mul_norm_resolvent_le_toReal {S : Set ℂ} {A : X →L[ℂ] X}
    (hP : kreissResolventBoundOn S A < ⊤) {z : ℂ} (hz : 1 < ‖z‖) :
    Metric.infDist z S * ‖resolvent A z‖ ≤ (kreissResolventBoundOn S A).toReal := by
  have hle :
      ENNReal.ofReal (Metric.infDist z S * ‖resolvent A z‖) ≤ kreissResolventBoundOn S A := by
    rw [ENNReal.ofReal_mul Metric.infDist_nonneg, ofReal_norm]
    exact le_kreissResolventBoundOn_of_one_lt_norm hz
  have htoReal := ENNReal.toReal_mono hP.ne hle
  rwa [ENNReal.toReal_ofReal (mul_nonneg Metric.infDist_nonneg (norm_nonneg _))] at htoReal

theorem norm_resolvent_le_of_kreissResolventBoundOn_lt_top {S : Set ℂ} {A : X →L[ℂ] X}
    (hP : kreissResolventBoundOn S A < ⊤) {z : ℂ} (hz : 1 < ‖z‖)
    (hd : 0 < Metric.infDist z S) :
    ‖resolvent A z‖ ≤ (kreissResolventBoundOn S A).toReal / Metric.infDist z S := by
  rw [le_div_iff₀ hd, mul_comm]
  exact infDist_mul_norm_resolvent_le_toReal hP hz

theorem sub_one_le_infDist_of_subset_closedBall {S : Set ℂ} (hne : S.Nonempty)
    (hS : S ⊆ Metric.closedBall 0 1) (z : ℂ) :
    ‖z‖ - 1 ≤ Metric.infDist z S := by
  refine (Metric.le_infDist hne).2 fun w hw ↦ ?_
  have hw1 : ‖w‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hS hw
  rw [dist_eq_norm]
  linarith [norm_sub_norm_le z w]

theorem conj_pow {R : Type*} [Ring R] (u : Rˣ) (B : R) (n : ℕ) :
    (↑u⁻¹ * B * ↑u) ^ n = ↑u⁻¹ * B ^ n * ↑u := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc (↑u⁻¹ * B * ↑u) ^ (n + 1)
        = (↑u⁻¹ * B * ↑u) ^ n * (↑u⁻¹ * B * ↑u) := pow_succ _ n
      _ = (↑u⁻¹ * B ^ n * ↑u) * (↑u⁻¹ * B * ↑u) := by rw [ih]
      _ = ↑u⁻¹ * B ^ n * (↑u * ↑u⁻¹) * B * ↑u := by simp only [mul_assoc]
      _ = ↑u⁻¹ * (B ^ n * B) * ↑u := by simp [mul_assoc]
      _ = ↑u⁻¹ * B ^ (n + 1) * ↑u := by rw [← pow_succ]

theorem isPowerBounded_conj_of_norm_le_one {R : Type*} [NormedRing R] (u : Rˣ) {B : R}
    (hB : ‖B‖ ≤ 1) :
    ∀ n : ℕ, ‖(↑u⁻¹ * B * ↑u) ^ n‖ ≤ ‖(↑u⁻¹ : R)‖ * ‖(u : R)‖ := by
  intro n
  rw [conj_pow]
  cases n with
  | zero => simpa only [pow_zero, mul_one] using norm_mul_le (↑u⁻¹ : R) (u : R)
  | succ n =>
    have hBn : ‖B ^ (n + 1)‖ ≤ 1 :=
      (norm_pow_le' B (Nat.succ_pos n)).trans (pow_le_one₀ (norm_nonneg B) hB)
    calc ‖↑u⁻¹ * B ^ (n + 1) * ↑u‖
        ≤ ‖(↑u⁻¹ : R)‖ * ‖B ^ (n + 1)‖ * ‖(u : R)‖ := by grw [norm_mul_le, norm_mul_le]
      _ ≤ ‖(↑u⁻¹ : R)‖ * 1 * ‖(u : R)‖ := by gcongr
      _ = ‖(↑u⁻¹ : R)‖ * ‖(u : R)‖ := by ring

/-- The diagonal bounded linear operator on `EuclideanSpace ℂ (Fin n)` with entries `d`. -/
def diagEuclideanOp {n : ℕ} (d : Fin n → ℂ) :
    EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 fun j ↦ d j * x j
      map_add' := fun x y ↦ by ext j; simp [mul_add]
      map_smul' := fun c x ↦ by ext j; simp [mul_left_comm] }

@[simp]
theorem diagEuclideanOp_apply {n : ℕ} (d : Fin n → ℂ)
    (x : EuclideanSpace ℂ (Fin n)) (j : Fin n) :
    diagEuclideanOp d x j = d j * x j := rfl

theorem norm_diagEuclideanOp_le {n : ℕ} (c : Fin n → ℂ) {M : ℝ} (hM : 0 ≤ M)
    (hc : ∀ j, ‖c j‖ ≤ M) :
    ‖diagEuclideanOp c‖ ≤ M := by
  refine ContinuousLinearMap.opNorm_le_bound _ hM fun x ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hM (norm_nonneg _))).mp ?_
  rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [diagEuclideanOp_apply, norm_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hc j) 2) (sq_nonneg _)

theorem norm_entry_le_norm_diagEuclideanOp {n : ℕ} (c : Fin n → ℂ) (j : Fin n) :
    ‖c j‖ ≤ ‖diagEuclideanOp c‖ := by
  let e : EuclideanSpace ℂ (Fin n) := EuclideanSpace.basisFun (Fin n) ℂ j
  have he_norm : ‖e‖ = 1 := (EuclideanSpace.basisFun (Fin n) ℂ).norm_eq_one j
  have hact : diagEuclideanOp c e = c j • e := by
    ext i
    change c i * e i = c j * e i
    simp only [e, EuclideanSpace.basisFun_apply, PiLp.single_apply]
    split_ifs with hij
    · subst hij; rfl
    · ring
  have hle := ContinuousLinearMap.le_opNorm (diagEuclideanOp c) e
  rw [hact, norm_smul, he_norm, mul_one] at hle
  simpa only [mul_one] using hle

theorem spectrum_diagEuclideanOp {n : ℕ} (d : Fin n → ℂ) :
    spectrum ℂ (diagEuclideanOp d) = Set.range d := by
  ext z
  constructor
  · intro hz
    by_contra hnot
    have hnz : ∀ j : Fin n, z - d j ≠ 0 := fun j h ↦ hnot ⟨j, (sub_eq_zero.mp h).symm⟩
    let invOp := diagEuclideanOp fun j ↦ (z - d j)⁻¹
    have hmul₁ : (algebraMap ℂ _ z - diagEuclideanOp d) * invOp = 1 := by
      ext x j
      change z * ((z - d j)⁻¹ * x j) - d j * ((z - d j)⁻¹ * x j) = x j
      calc z * ((z - d j)⁻¹ * x j) - d j * ((z - d j)⁻¹ * x j)
          = ((z - d j) * (z - d j)⁻¹) * x j := by ring
        _ = x j := by rw [mul_inv_cancel₀ (hnz j), one_mul]
    have hmul₂ : invOp * (algebraMap ℂ _ z - diagEuclideanOp d) = 1 := by
      ext x j
      change (z - d j)⁻¹ * (z * x j - d j * x j) = x j
      calc (z - d j)⁻¹ * (z * x j - d j * x j)
          = ((z - d j)⁻¹ * (z - d j)) * x j := by ring
        _ = x j := by rw [inv_mul_cancel₀ (hnz j), one_mul]
    exact (spectrum.notMem_iff.mpr ⟨⟨_, invOp, hmul₁, hmul₂⟩, rfl⟩) hz
  · rintro ⟨j, rfl⟩
    rw [spectrum.mem_iff]
    intro hu
    let e : EuclideanSpace ℂ (Fin n) := EuclideanSpace.basisFun (Fin n) ℂ j
    have he_ne : e ≠ 0 := (EuclideanSpace.basisFun (Fin n) ℂ).orthonormal.ne_zero j
    have hker : (algebraMap ℂ _ (d j) - diagEuclideanOp d) e = 0 := by
      ext i
      change d j * e i - d i * e i = 0
      simp only [e, EuclideanSpace.basisFun_apply, PiLp.single_apply]
      split_ifs with hij
      · subst hij; ring
      · ring
    have he0 : e = 0 := by
      let uInv : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n) := ↑hu.unit⁻¹
      calc e = (uInv * ↑hu.unit) e := by simp [uInv]
        _ = uInv ((algebraMap ℂ _ (d j) - diagEuclideanOp d) e) := by
            rw [hu.unit_spec, mul_apply_eq_comp]
        _ = 0 := by rw [hker, map_zero]
    exact he_ne he0

theorem resolvent_diagEuclideanOp {n : ℕ} (d : Fin n → ℂ) {z : ℂ} (hz : z ∉ Set.range d) :
    resolvent (diagEuclideanOp d) z = diagEuclideanOp fun j ↦ (z - d j)⁻¹ := by
  have hnz : ∀ j : Fin n, z - d j ≠ 0 := fun j h ↦ hz ⟨j, (sub_eq_zero.mp h).symm⟩
  let invOp := diagEuclideanOp fun j ↦ (z - d j)⁻¹
  have hmul₁ : (algebraMap ℂ _ z - diagEuclideanOp d) * invOp = 1 := by
    ext x j
    change z * ((z - d j)⁻¹ * x j) - d j * ((z - d j)⁻¹ * x j) = x j
    calc z * ((z - d j)⁻¹ * x j) - d j * ((z - d j)⁻¹ * x j)
        = ((z - d j) * (z - d j)⁻¹) * x j := by ring
      _ = x j := by rw [mul_inv_cancel₀ (hnz j), one_mul]
  have hmul₂ : invOp * (algebraMap ℂ _ z - diagEuclideanOp d) = 1 := by
    ext x j
    change (z - d j)⁻¹ * (z * x j - d j * x j) = x j
    calc (z - d j)⁻¹ * (z * x j - d j * x j)
        = ((z - d j)⁻¹ * (z - d j)) * x j := by ring
      _ = x j := by rw [inv_mul_cancel₀ (hnz j), one_mul]
  let u : (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n))ˣ :=
    ⟨algebraMap ℂ _ z - diagEuclideanOp d, invOp, hmul₁, hmul₂⟩
  change Ring.inverse (u : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) = invOp
  rw [Ring.inverse_unit]
  rfl

theorem norm_resolvent_diagEuclideanOp {n : ℕ} [NeZero n] (d : Fin n → ℂ)
    {z : ℂ} (hz : z ∉ Set.range d) :
    ‖resolvent (diagEuclideanOp d) z‖ =
      (Metric.infDist z (spectrum ℂ (diagEuclideanOp d)))⁻¹ := by
  rw [resolvent_diagEuclideanOp d hz, spectrum_diagEuclideanOp]
  obtain ⟨j₀, _, hj₀⟩ :=
    Finset.exists_min_image Finset.univ (fun j : Fin n ↦ ‖z - d j‖) Finset.univ_nonempty
  have hpos : ∀ j : Fin n, 0 < ‖z - d j‖ := fun j ↦
    norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hz ⟨j, h.symm⟩)
  have hle_op : ‖diagEuclideanOp fun j ↦ (z - d j)⁻¹‖ ≤ ‖z - d j₀‖⁻¹ := by
    refine norm_diagEuclideanOp_le _ (inv_nonneg.mpr (norm_nonneg _)) fun j ↦ ?_
    rw [norm_inv]
    exact (inv_le_inv₀ (hpos j) (hpos j₀)).mpr (hj₀ j (Finset.mem_univ j))
  have hge_op : ‖z - d j₀‖⁻¹ ≤ ‖diagEuclideanOp fun j ↦ (z - d j)⁻¹‖ := by
    simpa only [norm_inv] using
      norm_entry_le_norm_diagEuclideanOp (fun j ↦ (z - d j)⁻¹) j₀
  have hdist_eq : Metric.infDist z (Set.range d) = ‖z - d j₀‖ := by
    refine le_antisymm ?_ ?_
    · simpa only [dist_eq_norm] using Metric.infDist_le_dist_of_mem (s := Set.range d) ⟨j₀, rfl⟩
    · refine (Metric.le_infDist (s := Set.range d) ⟨d j₀, j₀, rfl⟩).mpr ?_
      rintro _ ⟨j, rfl⟩
      simpa only [dist_eq_norm] using hj₀ j (Finset.mem_univ j)
  rw [le_antisymm hle_op hge_op, hdist_eq]

theorem norm_resolvent_diagEuclideanOp_of_one_lt_norm {n : ℕ} [NeZero n] (d : Fin n → ℂ)
    (hd : ∀ j, ‖d j‖ ≤ 1) {z : ℂ} (hz : 1 < ‖z‖) :
    ‖resolvent (diagEuclideanOp d) z‖ =
      (Metric.infDist z (spectrum ℂ (diagEuclideanOp d)))⁻¹ := by
  refine norm_resolvent_diagEuclideanOp d ?_
  rintro ⟨j, rfl⟩
  exact absurd (hd j) (not_le_of_gt hz)

theorem kreissResolventBound_diagEuclideanOp {n : ℕ} [NeZero n] (d : Fin n → ℂ)
    (hd : ∀ j, ‖d j‖ ≤ 1) :
    kreissResolventBound (diagEuclideanOp d) = 1 := by
  refine le_antisymm ?_ ?_
  · refine kreissResolventBound_le_iff.mpr fun z hz ↦ ?_
    have hpos : 0 < Metric.infDist z (spectrum ℂ (diagEuclideanOp d)) := by
      rw [spectrum_diagEuclideanOp]
      refine (sub_pos.mpr hz).trans_le ?_
      refine sub_one_le_infDist_of_subset_closedBall (S := Set.range d) ⟨d 0, 0, rfl⟩ ?_ z
      rintro _ ⟨j, rfl⟩
      simpa [Metric.mem_closedBall, dist_zero_right] using hd j
    rw [← ofReal_norm, norm_resolvent_diagEuclideanOp_of_one_lt_norm d hd hz,
      ← ENNReal.ofReal_mul Metric.infDist_nonneg, mul_inv_cancel₀ hpos.ne', ENNReal.ofReal_one]
  · have h2 : (1 : ℝ) < ‖(2 : ℂ)‖ := by norm_num
    have hpos : 0 < Metric.infDist (2 : ℂ) (spectrum ℂ (diagEuclideanOp d)) := by
      rw [spectrum_diagEuclideanOp]
      refine (sub_pos.mpr h2).trans_le ?_
      refine sub_one_le_infDist_of_subset_closedBall (S := Set.range d) ⟨d 0, 0, rfl⟩ ?_ 2
      rintro _ ⟨j, rfl⟩
      simpa [Metric.mem_closedBall, dist_zero_right] using hd j
    have hle := le_kreissResolventBound_of_one_lt_norm (A := diagEuclideanOp d) h2
    rwa [← ofReal_norm, norm_resolvent_diagEuclideanOp_of_one_lt_norm d hd h2,
      ← ENNReal.ofReal_mul Metric.infDist_nonneg, mul_inv_cancel₀ hpos.ne',
      ENNReal.ofReal_one] at hle

end PowerAndResolvent

section BanachPowerAndResolvent

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

theorem one_le_powerBound [Nontrivial X] (A : X →L[ℂ] X) : 1 ≤ powerBound A := by
  have h0 := enorm_pow_le_powerBound A 0
  rw [pow_zero, ContinuousLinearMap.one_def, ← ofReal_norm, ContinuousLinearMap.norm_id,
    ENNReal.ofReal_one] at h0
  exact h0

theorem one_le_toReal_powerBound [Nontrivial X] {A : X →L[ℂ] X} (hA : IsPowerBounded A) :
    1 ≤ (powerBound A).toReal := by
  simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono hA.ne (one_le_powerBound A)

theorem norm_resolvent_le_of_kreissResolventBound_lt_top [CompleteSpace X] [Nontrivial X]
    {A : X →L[ℂ] X} (hP : kreissResolventBound A < ⊤)
    (hspec : spectrum ℂ A ⊆ Metric.closedBall 0 1) {z : ℂ} (hz : 1 < ‖z‖) :
    ‖resolvent A z‖ ≤ (kreissResolventBound A).toReal / Metric.infDist z (spectrum ℂ A) :=
  norm_resolvent_le_of_kreissResolventBoundOn_lt_top hP hz <|
    (sub_pos.mpr hz).trans_le
      (sub_one_le_infDist_of_subset_closedBall (spectrum.nonempty A) hspec z)

theorem one_le_kreissResolventBound [CompleteSpace X] [Nontrivial X]
    (A : X →L[ℂ] X) (hspec : spectrum ℂ A ⊆ Metric.closedBall 0 1) :
    1 ≤ kreissResolventBound A := by
  have hz_norm : (1 : ℝ) < ‖(2 : ℂ)‖ := by norm_num
  have hz_not_mem : (2 : ℂ) ∉ spectrum ℂ A := fun h ↦ by
    have hle : ‖(2 : ℂ)‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hspec h
    linarith
  have hz_res : (2 : ℂ) ∈ resolventSet ℂ A :=
    spectrum.mem_resolventSet_iff.mpr (spectrum.notMem_iff.mp hz_not_mem)
  have hz_unit : IsUnit (algebraMap ℂ (X →L[ℂ] X) (2 : ℂ) - A) := hz_res
  obtain ⟨μ, hμ_mem, hμ_dist⟩ :=
    (spectrum.isCompact A).exists_infDist_eq_dist (spectrum.nonempty A) (2 : ℂ)
  have hμ_norm : ‖μ‖ ≤ 1 := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hspec hμ_mem
  have hdist_pos : 0 < Metric.infDist (2 : ℂ) (spectrum ℂ A) := by
    rw [hμ_dist, dist_eq_norm]
    linarith [norm_sub_norm_le (2 : ℂ) μ]
  have hsub_mem : (2 : ℂ) - μ ∈ spectrum ℂ (hz_unit.unit : X →L[ℂ] X) := by
    rw [spectrum.mem_iff]
    have heq : algebraMap ℂ (X →L[ℂ] X) ((2 : ℂ) - μ) - (hz_unit.unit : X →L[ℂ] X) =
        -(algebraMap ℂ (X →L[ℂ] X) μ - A) := by
      rw [map_sub, hz_unit.unit_spec]
      abel
    rw [heq, IsUnit.neg_iff]
    exact spectrum.mem_iff.mp hμ_mem
  have hinv_mem : ((2 : ℂ) - μ)⁻¹ ∈ spectrum ℂ (resolvent A (2 : ℂ)) := by
    rw [spectrum.resolvent_eq hz_res]
    exact spectrum.inv₀_mem_inv_iff.mpr hsub_mem
  have hnorm_le : ‖((2 : ℂ) - μ)⁻¹‖ ≤ ‖resolvent A (2 : ℂ)‖ :=
    spectrum.norm_le_norm_of_mem hinv_mem
  have hreal_le : 1 ≤ Metric.infDist (2 : ℂ) (spectrum ℂ A) * ‖resolvent A (2 : ℂ)‖ := by
    rw [hμ_dist, dist_eq_norm]
    have hpos' : 0 < ‖(2 : ℂ) - μ‖ := by rwa [← dist_eq_norm, ← hμ_dist]
    calc 1 = ‖(2 : ℂ) - μ‖ * ‖((2 : ℂ) - μ)⁻¹‖ := by rw [norm_inv, mul_inv_cancel₀ hpos'.ne']
      _ ≤ ‖(2 : ℂ) - μ‖ * ‖resolvent A (2 : ℂ)‖ :=
          mul_le_mul_of_nonneg_left hnorm_le (norm_nonneg _)
  calc (1 : ℝ≥0∞) = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
    _ ≤ ENNReal.ofReal (Metric.infDist (2 : ℂ) (spectrum ℂ A) * ‖resolvent A (2 : ℂ)‖) :=
        ENNReal.ofReal_le_ofReal hreal_le
    _ = ENNReal.ofReal (Metric.infDist (2 : ℂ) (spectrum ℂ A)) * ‖resolvent A (2 : ℂ)‖ₑ := by
        rw [ENNReal.ofReal_mul Metric.infDist_nonneg, ofReal_norm]
    _ ≤ kreissResolventBound A := le_kreissResolventBound_of_one_lt_norm hz_norm

/-- Neumann series representation of the resolvent on `{z : 1 < ‖z‖}` for a power-bounded
operator on a complex Banach space. -/
theorem resolvent_eq_tsum_of_isPowerBounded [CompleteSpace X] {A : X →L[ℂ] X}
    (hA : IsPowerBounded A) {z : ℂ} (hz : 1 < ‖z‖) :
    resolvent A z = ∑' j : ℕ, z⁻¹ ^ (j + 1) • A ^ j := by
  have hz₀ : z ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hz)
  have hzinv : ‖z⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hz
  have hsum₀ : Summable fun j : ℕ ↦ z⁻¹ ^ j • A ^ j := by
    refine Summable.of_norm_bounded
      ((summable_geometric_of_lt_one (norm_nonneg _) hzinv).mul_left (powerBound A).toReal)
      fun j ↦ ?_
    rw [norm_smul, norm_pow, mul_comm]
    exact mul_le_mul_of_nonneg_right (norm_pow_le_toReal_powerBound hA j)
      (pow_nonneg (norm_nonneg _) j)
  have hsum : Summable fun j : ℕ ↦ z⁻¹ ^ (j + 1) • A ^ j := by
    refine Summable.of_norm_bounded
      ((summable_geometric_of_lt_one (norm_nonneg _) hzinv).mul_left
        ((powerBound A).toReal * ‖z⁻¹‖))
      fun j ↦ ?_
    rw [norm_smul, norm_pow, pow_succ']
    calc ‖z⁻¹‖ * ‖z⁻¹‖ ^ j * ‖A ^ j‖
        ≤ ‖z⁻¹‖ * ‖z⁻¹‖ ^ j * (powerBound A).toReal := by
          gcongr; exact norm_pow_le_toReal_powerBound hA j
      _ = (powerBound A).toReal * ‖z⁻¹‖ * ‖z⁻¹‖ ^ j := by ring
  set S : X →L[ℂ] X := ∑' j : ℕ, z⁻¹ ^ (j + 1) • A ^ j
  have hzS : z • S = ∑' j : ℕ, z⁻¹ ^ j • A ^ j := by
    rw [← (hsum.hasSum.const_smul z).tsum_eq]
    refine tsum_congr fun j ↦ ?_
    rw [smul_smul, pow_succ', ← mul_assoc, mul_inv_cancel₀ hz₀, one_mul]
  have hsplit : (∑' j : ℕ, z⁻¹ ^ j • A ^ j) = 1 + ∑' j : ℕ, z⁻¹ ^ (j + 1) • A ^ (j + 1) := by
    simpa only [pow_zero, one_smul] using hsum₀.tsum_eq_zero_add
  have hAS : A * S = ∑' j : ℕ, z⁻¹ ^ (j + 1) • A ^ (j + 1) := by
    rw [← (hsum.hasSum.mul_left A).tsum_eq]
    refine tsum_congr fun j ↦ ?_
    rw [mul_smul_comm, ← pow_succ']
  have hSA : S * A = ∑' j : ℕ, z⁻¹ ^ (j + 1) • A ^ (j + 1) := by
    rw [← (hsum.hasSum.mul_right A).tsum_eq]
    refine tsum_congr fun j ↦ ?_
    rw [smul_mul_assoc, ← pow_succ]
  have hmul₁ : (algebraMap ℂ (X →L[ℂ] X) z - A) * S = 1 := by
    rw [Algebra.algebraMap_eq_smul_one, sub_mul, smul_mul_assoc, one_mul, hzS, hsplit, hAS]
    abel
  have hmul₂ : S * (algebraMap ℂ (X →L[ℂ] X) z - A) = 1 := by
    rw [Algebra.algebraMap_eq_smul_one, mul_sub, mul_smul_comm, mul_one, hzS, hsplit, hSA]
    abel
  let u : (X →L[ℂ] X)ˣ := ⟨algebraMap ℂ (X →L[ℂ] X) z - A, S, hmul₁, hmul₂⟩
  change Ring.inverse (u : X →L[ℂ] X) = S
  rw [Ring.inverse_unit]
  rfl

theorem kreissResolventBound_le_powerBound_of_isPowerBounded_of_sphere_subset_spectrum
    [CompleteSpace X] {A : X →L[ℂ] X} (hfin : IsPowerBounded A)
    (hsp : Metric.sphere (0 : ℂ) 1 ⊆ spectrum ℂ A)
    (hcb : spectrum ℂ A ⊆ Metric.closedBall 0 1) :
    kreissResolventBound A ≤ powerBound A := by
  refine kreissResolventBound_le_iff.mpr fun z hz ↦ ?_
  have hz₀ : 0 < ‖z‖ := zero_lt_one.trans hz
  have hinf_eq : Metric.infDist z (spectrum ℂ A) = ‖z‖ - 1 := by
    refine le_antisymm ?_ (sub_one_le_infDist_of_subset_closedBall ⟨1, hsp (by simp)⟩ hcb z)
    let w : ℂ := ((‖z‖⁻¹ : ℝ) : ℂ) * z
    have hw_mem : w ∈ spectrum ℂ A := by
      apply hsp
      simp only [Metric.mem_sphere, dist_zero_right, w, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hz₀.le), inv_mul_cancel₀ hz₀.ne']
    calc Metric.infDist z (spectrum ℂ A) ≤ dist z w := Metric.infDist_le_dist_of_mem hw_mem
      _ = ‖((1 - ‖z‖⁻¹ : ℝ) : ℂ) * z‖ := by
        rw [dist_eq_norm]
        dsimp [w]
        congr 1
        push_cast
        ring
      _ = ‖z‖ - 1 := by
        have h1 : 0 ≤ 1 - ‖z‖⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ hz.le)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h1, sub_mul, one_mul,
          inv_mul_cancel₀ hz₀.ne']
  have hzinv : ‖z⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hz
  have hsum_bd : Summable fun j : ℕ ↦ (powerBound A).toReal * ‖z‖⁻¹ ^ (j + 1) := by
    simp_rw [pow_succ']
    simpa only [mul_assoc] using
      (summable_geometric_of_lt_one (inv_nonneg.mpr hz₀.le) (by simpa using hzinv)).mul_left
        ((powerBound A).toReal * ‖z‖⁻¹)
  have hsum_norm : Summable fun j : ℕ ↦ ‖z⁻¹ ^ (j + 1) • A ^ j‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun j ↦ ?_) hsum_bd
    rw [norm_smul, norm_pow, norm_inv, mul_comm]
    exact mul_le_mul_of_nonneg_right (norm_pow_le_toReal_powerBound hfin j)
      (pow_nonneg (inv_nonneg.mpr hz₀.le) _)
  have hres_norm : ‖resolvent A z‖ ≤ (powerBound A).toReal / (‖z‖ - 1) := by
    rw [resolvent_eq_tsum_of_isPowerBounded hfin hz]
    calc ‖∑' j : ℕ, z⁻¹ ^ (j + 1) • A ^ j‖
        ≤ ∑' j : ℕ, ‖z⁻¹ ^ (j + 1) • A ^ j‖ := norm_tsum_le_tsum_norm hsum_norm
      _ ≤ ∑' j : ℕ, (powerBound A).toReal * ‖z‖⁻¹ ^ (j + 1) := by
          refine hsum_norm.tsum_le_tsum (fun j ↦ ?_) hsum_bd
          rw [norm_smul, norm_pow, norm_inv, mul_comm]
          exact mul_le_mul_of_nonneg_right (norm_pow_le_toReal_powerBound hfin j)
            (pow_nonneg (inv_nonneg.mpr hz₀.le) _)
      _ = (powerBound A).toReal * ‖z‖⁻¹ * ∑' j : ℕ, ‖z‖⁻¹ ^ j := by
          simp_rw [pow_succ', ← mul_assoc]
          rw [tsum_mul_left]
      _ = (powerBound A).toReal * ‖z‖⁻¹ * (1 - ‖z‖⁻¹)⁻¹ := by
          rw [tsum_geometric_of_lt_one (inv_nonneg.mpr hz₀.le) (by simpa using hzinv)]
      _ = (powerBound A).toReal / (‖z‖ - 1) := by
          have hsub_ne : (‖z‖ - 1 : ℝ) ≠ 0 := (sub_pos.mpr hz).ne'
          have h1_ne : (1 - ‖z‖⁻¹ : ℝ) ≠ 0 := (sub_pos.mpr (inv_lt_one_of_one_lt₀ hz)).ne'
          field_simp
  have hmul_le : Metric.infDist z (spectrum ℂ A) * ‖resolvent A z‖ ≤ (powerBound A).toReal := by
    rw [hinf_eq]
    exact (mul_le_mul_of_nonneg_left hres_norm (sub_nonneg.mpr hz.le)).trans_eq
      (mul_div_cancel₀ _ (sub_pos.mpr hz).ne')
  rw [← ofReal_norm, ← ENNReal.ofReal_mul Metric.infDist_nonneg]
  exact (ENNReal.ofReal_le_ofReal hmul_le).trans ENNReal.ofReal_toReal_le

theorem kreissResolventBound_le_powerBound_of_sphere_subset_spectrum [CompleteSpace X]
    {A : X →L[ℂ] X} (hsp : Metric.sphere (0 : ℂ) 1 ⊆ spectrum ℂ A)
    (hcb : spectrum ℂ A ⊆ Metric.closedBall 0 1) :
    kreissResolventBound A ≤ powerBound A := by
  by_cases hfin : IsPowerBounded A
  · exact kreissResolventBound_le_powerBound_of_isPowerBounded_of_sphere_subset_spectrum
      hfin hsp hcb
  · have htop : powerBound A = ⊤ := by
      by_contra hne
      exact hfin (lt_top_iff_ne_top.mpr hne)
    rw [htop]
    exact le_top

theorem kreissResolventBound_le_powerBound_of_spectrum_eq_closedBall [CompleteSpace X]
    {A : X →L[ℂ] X} (hspec : spectrum ℂ A = Metric.closedBall 0 1) :
    kreissResolventBound A ≤ powerBound A :=
  kreissResolventBound_le_powerBound_of_sphere_subset_spectrum
    (hspec ▸ Metric.sphere_subset_closedBall) hspec.subset

theorem kreissResolventBound_le_powerBound_of_toeplitz_conj
    {f g : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (hf : ‖f‖ ≤ 1) (hu : IsUnit (TauCeti.toeplitz g))
    (hspec : spectrum ℂ ((↑hu.unit⁻¹ : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace) *
        TauCeti.toeplitz f * TauCeti.toeplitz g) = Metric.closedBall 0 1) :
    kreissResolventBound ((↑hu.unit⁻¹ : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace) *
        TauCeti.toeplitz f * TauCeti.toeplitz g) ≤
      powerBound ((↑hu.unit⁻¹ : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace) *
        TauCeti.toeplitz f * TauCeti.toeplitz g) := by
  let A : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace :=
    (↑hu.unit⁻¹ : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace) *
      TauCeti.toeplitz f * TauCeti.toeplitz g
  have hTf : ‖TauCeti.toeplitz f‖ ≤ 1 := by rwa [TauCeti.norm_toeplitz]
  have hA_pb : IsPowerBounded A := by
    rw [isPowerBounded_iff_bddAbove]
    refine ⟨‖(↑hu.unit⁻¹ : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace)‖ *
      ‖(hu.unit : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace)‖, ?_⟩
    rintro _ ⟨n, rfl⟩
    simpa only [A, IsUnit.unit_spec] using isPowerBounded_conj_of_norm_le_one hu.unit hTf n
  exact kreissResolventBound_le_powerBound_of_isPowerBounded_of_sphere_subset_spectrum
    hA_pb (hspec ▸ Metric.sphere_subset_closedBall) hspec.subset

end BanachPowerAndResolvent

/-! ### Sections 2.2, 2.3 & 2.5: Hardy space as an RKHS, multipliers, and rank-one operators -/

section HardyRKHSAndRankOne

/-- `TauCeti.HardySpace` is nontrivial, as witnessed by the zeroth Fourier mode `e₀`. -/
theorem nontrivial_hardySpace : Nontrivial TauCeti.HardySpace :=
  ⟨⟨TauCeti.hardyBasis 0, 0, TauCeti.hardyBasis.orthonormal.ne_zero 0⟩⟩

attribute [local instance] nontrivial_hardySpace

/-- Reproducing kernel Hilbert space structure on `TauCeti.HardySpace` over the open unit disk
`Metric.ball (0 : ℂ) 1`, via holomorphic disk evaluation. -/
@[instance_reducible]
def hardySpaceRKHS : RKHS ℂ TauCeti.HardySpace (Metric.ball (0 : ℂ) 1) ℂ where
  coeCLM := ContinuousLinearMap.pi fun w ↦ TauCeti.HardySpace.diskEvaluation w
  coeCLM_injective := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    rw [← TauCeti.HardySpace.eqOn_diskFunction_zero_iff]
    intro z hz
    have hfw := congrArg (fun g : Metric.ball (0 : ℂ) 1 → ℂ ↦ g ⟨z, hz⟩) hf
    simpa only [ContinuousLinearMap.pi_apply, TauCeti.HardySpace.diskEvaluation_apply,
      Pi.zero_apply] using hfw

attribute [local instance] hardySpaceRKHS

theorem hardySpaceRKHS_coe_apply (f : TauCeti.HardySpace) (w : Metric.ball (0 : ℂ) 1) :
    (f : Metric.ball (0 : ℂ) 1 → ℂ) w = f.diskFunction w := by
  change TauCeti.HardySpace.diskEvaluation w f = f.diskFunction w
  exact TauCeti.HardySpace.diskEvaluation_apply w f

theorem hardySpaceRKHS_eval (w : Metric.ball (0 : ℂ) 1) :
    RKHS.eval TauCeti.HardySpace w = TauCeti.HardySpace.diskEvaluation w := by
  ext f
  simp only [RKHS.eval_apply, hardySpaceRKHS_coe_apply, TauCeti.HardySpace.diskEvaluation_apply]

theorem hardySpaceRKHS_kerFun_one (w : Metric.ball (0 : ℂ) 1) :
    RKHS.kerFun TauCeti.HardySpace w 1 = TauCeti.HardySpace.reproducingKernel w := by
  refine (TauCeti.HardySpace.eq_reproducingKernel_iff w _).mpr fun f ↦ ?_
  rw [RKHS.kerFun_inner, hardySpaceRKHS_coe_apply]
  simp

/-- Disk evaluation of `T_{z^k} f` multiplies `f.diskFunction w` by `w ^ k`. -/
theorem diskFunction_toeplitz_fourierLp_natCast (k : ℕ) (f : TauCeti.HardySpace) (w : ℂ) :
    (TauCeti.toeplitz (fourierLp (T := 1) ∞ (k : ℤ)) f).diskFunction w =
      w ^ k * f.diskFunction w := by
  rw [TauCeti.HardySpace.diskFunction_def, TauCeti.HardySpace.diskFunction_def, ← tsum_mul_left]
  have hshift :
      (fun n : ℕ ↦
          fourierCoeff ((TauCeti.toeplitz (fourierLp (T := 1) ∞ (k : ℤ)) f :
            Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)))) n * w ^ n) =
        fun n : ℕ ↦
          fourierCoeff (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) ((n : ℤ) - k) * w ^ n := by
    ext n
    rw [TauCeti.coe_toeplitz_fourierLp_natCast_apply, TauCeti.fourierCoeff_fourierLp_smul]
  rw [hshift]
  refine tsum_eq_tsum_of_ne_zero_bij
    (i := fun m : Function.support (fun x : ℕ ↦
        w ^ k * (fourierCoeff (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) x * w ^ x)) ↦
      (m : ℕ) + k) ?_ ?_ ?_
  · intro m₁ m₂ hm
    exact Subtype.ext (Nat.add_right_cancel hm)
  · intro n hn
    have hnk : k ≤ n := by
      by_contra hlt
      apply hn
      have hneg : (n : ℤ) - k < 0 := by omega
      dsimp only
      rw [TauCeti.HardySpace.fourierCoeff_eq_zero f hneg, zero_mul]
    refine ⟨⟨n - k, fun hzero ↦ hn ?_⟩, Nat.sub_add_cancel hnk⟩
    have hcoe : (n : ℤ) - k = ↑(n - k) := by omega
    dsimp only at hzero ⊢
    rw [hcoe]
    calc fourierCoeff (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) ↑(n - k) * w ^ n
        = fourierCoeff (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) ↑(n - k) *
            w ^ ((n - k) + k) := by rw [Nat.sub_add_cancel hnk]
      _ = w ^ k * (fourierCoeff (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) ↑(n - k) *
            w ^ (n - k)) := by rw [pow_add]; ring
      _ = 0 := hzero
  · intro m
    simp only [Nat.cast_add, add_sub_cancel_right]
    ring

/-- For an analytic bounded multiplier `q ∈ H∞`, the disk function of `T_q h` at `w ∈ 𝔻` factors
as `(T_q e₀).diskFunction w * h.diskFunction w`. -/
theorem diskFunction_toeplitz_of_mem_hardyMultiplierAlgebra
    {q : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hq : q ∈ TauCeti.hardyMultiplierAlgebra)
    (h : TauCeti.HardySpace) (w : Metric.ball (0 : ℂ) 1) :
    (TauCeti.toeplitz q h).diskFunction w =
      (TauCeti.toeplitz q (TauCeti.hardyBasis 0)).diskFunction w * h.diskFunction w := by
  let L₁ : TauCeti.HardySpace →L[ℂ] ℂ :=
    (TauCeti.HardySpace.diskEvaluation w).comp (TauCeti.toeplitz q)
  let L₂ : TauCeti.HardySpace →L[ℂ] ℂ :=
    (TauCeti.toeplitz q (TauCeti.hardyBasis 0)).diskFunction w •
      TauCeti.HardySpace.diskEvaluation w
  have heq : L₁ = L₂ := by
    refine ContinuousLinearMap.ext_on (s := Set.range TauCeti.hardyBasis) (by
      rw [dense_iff_closure_eq, ← Submodule.topologicalClosure_coe,
        TauCeti.hardyBasis.dense_span]
      rfl) ?_
    rintro _ ⟨k, rfl⟩
    have hhk : TauCeti.hardyBasis k =
        TauCeti.toeplitz (fourierLp (T := 1) ∞ (k : ℤ)) (TauCeti.hardyBasis 0) := by
      rw [TauCeti.toeplitz_fourierLp_natCast_hardyBasis, add_zero]
    have hcomm :
        TauCeti.toeplitz q (TauCeti.hardyBasis k) =
          TauCeti.toeplitz (fourierLp (T := 1) ∞ (k : ℤ))
            (TauCeti.toeplitz q (TauCeti.hardyBasis 0)) := by
      rw [hhk]
      change (TauCeti.toeplitz q ∘L TauCeti.toeplitz (fourierLp (T := 1) ∞ (k : ℤ)))
          (TauCeti.hardyBasis 0) =
        (TauCeti.toeplitz (fourierLp (T := 1) ∞ (k : ℤ)) ∘L TauCeti.toeplitz q)
          (TauCeti.hardyBasis 0)
      rw [TauCeti.toeplitz_comp_of_analytic q _
        ((TauCeti.mem_hardyMultiplierAlgebra_iff _).mp
          ((TauCeti.fourierLp_mem_hardyMultiplierAlgebra_iff k).mpr (Int.natCast_nonneg k)))]
      rw [mul_comm, ← TauCeti.toeplitz_comp_of_analytic _ q
        ((TauCeti.mem_hardyMultiplierAlgebra_iff _).mp hq)]
    simp only [L₁, L₂, ContinuousLinearMap.comp_apply, smul_apply,
      TauCeti.HardySpace.diskEvaluation_apply, smul_eq_mul, hcomm,
      diskFunction_toeplitz_fourierLp_natCast, TauCeti.HardySpace.diskFunction_hardyBasis,
      mul_comm]
  simpa only [L₁, L₂, ContinuousLinearMap.comp_apply, smul_apply,
    TauCeti.HardySpace.diskEvaluation_apply, smul_eq_mul] using
      congrArg (fun L : TauCeti.HardySpace →L[ℂ] ℂ ↦ L h) heq

/-- Adjoint of an analytic Toeplitz operator on a Szegő reproducing kernel. -/
theorem adjoint_toeplitz_reproducingKernel
    {q : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hq : q ∈ TauCeti.hardyMultiplierAlgebra)
    (w : Metric.ball (0 : ℂ) 1) :
    (TauCeti.toeplitz q).adjoint (TauCeti.HardySpace.reproducingKernel w) =
      starRingEnd ℂ ((TauCeti.toeplitz q (TauCeti.hardyBasis 0)).diskFunction w) •
        TauCeti.HardySpace.reproducingKernel w := by
  refine ext_inner_right ℂ fun h ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, TauCeti.HardySpace.inner_reproducingKernel,
    diskFunction_toeplitz_of_mem_hardyMultiplierAlgebra hq h w, inner_smul_left,
    TauCeti.HardySpace.inner_reproducingKernel]
  simp

/-- The commutator `[X, Y] = X Y - Y X` vanishes if and only if `X` and `Y` commute. -/
theorem lie_eq_zero_iff_commute {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (X Y : H →L[ℂ] H) :
    ⁅X, Y⁆ = 0 ↔ Commute X Y := by
  rw [Ring.lie_def, sub_eq_zero, commute_iff_eq]

/-- The rank-one operator `u v^*` on a complex inner product space, given by `h ↦ ⟪v, h⟫_ℂ • u`. -/
def rankOneOp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (u v : H) :
    H →L[ℂ] H :=
  (innerSL ℂ v).smulRight u

theorem rankOneOp_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (u v : H) :
    rankOneOp u v = (innerSL ℂ v).smulRight u := rfl

theorem rankOneOp_eq_rankOne {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (u v : H) :
    rankOneOp u v = InnerProductSpace.rankOne ℂ u v := rfl

@[simp]
theorem rankOneOp_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (u v h : H) :
    rankOneOp u v h = ⟪v, h⟫_ℂ • u := rfl

@[simp]
theorem adjoint_rankOneOp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (u v : H) :
    (rankOneOp u v).adjoint = rankOneOp v u :=
  InnerProductSpace.adjoint_rankOne u v

@[simp]
theorem comp_rankOneOp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →L[ℂ] H) (u v : H) :
    T ∘L rankOneOp u v = rankOneOp (T u) v :=
  InnerProductSpace.comp_rankOne u v T

@[simp]
theorem rankOneOp_comp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (u v : H) (T : H →L[ℂ] H) :
    rankOneOp u v ∘L T = rankOneOp u (T.adjoint v) :=
  InnerProductSpace.rankOne_comp u v T

@[simp]
theorem norm_rankOneOp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (u v : H) :
    ‖rankOneOp u v‖ = ‖u‖ * ‖v‖ :=
  InnerProductSpace.norm_rankOne u v

@[simp]
theorem smul_rankOneOp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (c : ℂ) (u v : H) :
    rankOneOp (c • u) v = c • rankOneOp u v := by
  ext h
  rw [rankOneOp_apply, smul_apply, rankOneOp_apply, smul_comm]

@[simp]
theorem rankOneOp_smul {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (c : ℂ) (u v : H) :
    rankOneOp u (c • v) = starRingEnd ℂ c • rankOneOp u v := by
  ext h
  rw [rankOneOp_apply, smul_apply, rankOneOp_apply, inner_smul_left, smul_smul]

/-- Inner product against the image of the rank-one operator `rankOneOp u v`. -/
theorem inner_rankOneOp_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (w u v h : H) :
    ⟪w, rankOneOp u v h⟫_ℂ = ⟪v, h⟫_ℂ * ⟪w, u⟫_ℂ :=
  (InnerProductSpace.inner_right_rankOne_apply w u v h).trans (mul_comm _ _)

end HardyRKHSAndRankOne

/-! ### Section 2.4: Concrete Toeplitz symbols and multiple-Toeplitz operator families -/

section ConcreteSymbolsAndOperators

private theorem norm_continuousMap_toLp_top (f : C(UnitAddCircle, ℂ)) :
    ‖ContinuousMap.toLp (E := ℂ) ∞ (AddCircle.haarAddCircle (T := 1)) ℂ f‖ = ‖f‖ := by
  rw [ContinuousMap.toLp_def, BoundedContinuousFunction.toLp_top_eq_toLpTop,
    BoundedContinuousFunction.norm_toLpTop]
  rfl

private theorem continuousMap_toLp_top_one :
    ContinuousMap.toLp (E := ℂ) ∞ (AddCircle.haarAddCircle (T := 1)) ℂ 1 = 1 :=
  Lp.ext ((ContinuousMap.coeFn_toLp (E := ℂ) (p := ∞) (𝕜 := ℂ) AddCircle.haarAddCircle 1).trans
    Lp.coeFn_one.symm)

private theorem continuousMap_toLp_top_mul (f g : C(UnitAddCircle, ℂ)) :
    ContinuousMap.toLp (E := ℂ) ∞ (AddCircle.haarAddCircle (T := 1)) ℂ (f * g) =
      ContinuousMap.toLp (E := ℂ) ∞ (AddCircle.haarAddCircle (T := 1)) ℂ f *
        ContinuousMap.toLp (E := ℂ) ∞ (AddCircle.haarAddCircle (T := 1)) ℂ g := by
  apply Lp.ext
  filter_upwards
    [ContinuousMap.coeFn_toLp (E := ℂ) (p := ∞) (𝕜 := ℂ) AddCircle.haarAddCircle (f * g),
      Lp.coeFn_mul (ContinuousMap.toLp (E := ℂ) ∞ AddCircle.haarAddCircle ℂ f)
        (ContinuousMap.toLp (E := ℂ) ∞ AddCircle.haarAddCircle ℂ g),
      ContinuousMap.coeFn_toLp (E := ℂ) (p := ∞) (𝕜 := ℂ) AddCircle.haarAddCircle f,
      ContinuousMap.coeFn_toLp (E := ℂ) (p := ∞) (𝕜 := ℂ) AddCircle.haarAddCircle g]
    with t hfg hmul hf hg
  simp only [hfg, hmul, Pi.mul_apply, ContinuousMap.mul_apply, hf, hg]

private theorem exists_fourier_one_eq {z : ℂ} (hz : ‖z‖ = 1) :
    ∃ t : UnitAddCircle, fourier (T := 1) 1 t = z := by
  let u : Circle := ⟨z, mem_sphere_zero_iff_norm.mpr hz⟩
  obtain ⟨t, ht⟩ := (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).surjective u
  refine ⟨t, ?_⟩
  rw [fourier_one]
  simpa only [AddCircle.homeomorphCircle_apply] using congrArg (fun c : Circle ↦ (c : ℂ)) ht

/-- The coordinate symbol `z = exp(2πit)` in `L∞` of the unit circle. -/
def coordSymbol : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)) := fourierLp (T := 1) ∞ 1

/-- The conjugate coordinate symbol `z̄ = exp(-2πit)` in `L∞` of the unit circle. -/
def conjCoordSymbol : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)) := fourierLp (T := 1) ∞ (-1)

/-- The real-part symbol `(z + z̄) / 2` in `L∞` of the unit circle. -/
def realPartCoordSymbol : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)) :=
  (2 : ℂ)⁻¹ • (coordSymbol + conjCoordSymbol)

/-- The linear analytic symbol `1 + β z` in `L∞` of the unit circle. -/
def linearSymbol (β : ℂ) : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)) := 1 + β • coordSymbol

/-- The geometric series `∑_{n ≥ 0} (-β)^n z^n` in `L∞` of the unit circle, representing
`(1 + β z)⁻¹` for `‖β‖ < 1`. -/
def invLinearSymbol (β : ℂ) : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)) :=
  ∑' n : ℕ, (-β) ^ n • fourierLp (T := 1) ∞ (n : ℤ)

theorem coordSymbol_def : coordSymbol = fourierLp (T := 1) ∞ 1 := rfl

theorem conjCoordSymbol_def : conjCoordSymbol = fourierLp (T := 1) ∞ (-1) := rfl

theorem realPartCoordSymbol_def :
    realPartCoordSymbol = (2 : ℂ)⁻¹ • (coordSymbol + conjCoordSymbol) := rfl

theorem linearSymbol_def (β : ℂ) : linearSymbol β = 1 + β • coordSymbol := rfl

theorem invLinearSymbol_def (β : ℂ) :
    invLinearSymbol β = ∑' n : ℕ, (-β) ^ n • fourierLp (T := 1) ∞ (n : ℤ) := rfl

@[simp]
theorem norm_fourierLp_top (k : ℤ) : ‖fourierLp (T := 1) ∞ k‖ = 1 := by
  change ‖ContinuousMap.toLp (E := ℂ) ∞ (AddCircle.haarAddCircle (T := 1)) ℂ (fourier k)‖ = 1
  rw [norm_continuousMap_toLp_top, fourier_norm]

@[simp]
theorem norm_coordSymbol : ‖coordSymbol‖ = 1 := norm_fourierLp_top 1

@[simp]
theorem norm_conjCoordSymbol : ‖conjCoordSymbol‖ = 1 := norm_fourierLp_top (-1)

theorem coordSymbol_pow (n : ℕ) : coordSymbol ^ n = fourierLp (T := 1) ∞ (n : ℤ) := by
  induction n with
  | zero =>
    rw [pow_zero, Nat.cast_zero]
    apply Lp.ext
    filter_upwards [Lp.coeFn_one (E := ℂ) (μ := AddCircle.haarAddCircle (T := 1)),
      coeFn_fourierLp (T := 1) ∞ 0] with t h1 h0
    rw [h1, h0, Pi.one_apply, fourier_zero]
  | succ n ih =>
    rw [pow_succ, ih, coordSymbol_def]
    apply Lp.ext
    filter_upwards [Lp.coeFn_mul (fourierLp (T := 1) ∞ (n : ℤ)) (fourierLp (T := 1) ∞ 1),
      coeFn_fourierLp (T := 1) ∞ (n : ℤ), coeFn_fourierLp (T := 1) ∞ 1,
      coeFn_fourierLp (T := 1) ∞ ((n + 1 : ℕ) : ℤ)] with t hmul hn h1 hsucc
    rw [hmul, Pi.mul_apply, hn, h1, hsucc, Nat.cast_succ, fourier_add]

theorem coordSymbol_mem_hardyMultiplierAlgebra :
    coordSymbol ∈ TauCeti.hardyMultiplierAlgebra :=
  (TauCeti.fourierLp_mem_hardyMultiplierAlgebra_iff 1).mpr (by norm_num)

theorem linearSymbol_mem_hardyMultiplierAlgebra (β : ℂ) :
    linearSymbol β ∈ TauCeti.hardyMultiplierAlgebra :=
  add_mem TauCeti.hardyMultiplierAlgebra.one_mem
    (TauCeti.hardyMultiplierAlgebra.smul_mem coordSymbol_mem_hardyMultiplierAlgebra β)

@[simp]
theorem star_coordSymbol : star coordSymbol = conjCoordSymbol := TauCeti.star_fourierLp ∞ 1

@[simp]
theorem star_conjCoordSymbol : star conjCoordSymbol = coordSymbol := by
  rw [conjCoordSymbol_def, TauCeti.star_fourierLp ∞ (-1), neg_neg, coordSymbol_def]

@[simp]
theorem norm_realPartCoordSymbol : ‖realPartCoordSymbol‖ = 1 := by
  let g : C(UnitAddCircle, ℂ) := (2 : ℂ)⁻¹ • (fourier 1 + fourier (-1))
  have hg : realPartCoordSymbol =
      ContinuousMap.toLp (E := ℂ) ∞ (AddCircle.haarAddCircle (T := 1)) ℂ g := by
    simp only [realPartCoordSymbol, coordSymbol_def, conjCoordSymbol_def, g, map_smul, map_add]
  rw [hg, norm_continuousMap_toLp_top]
  refine le_antisymm ?_ ?_
  · rw [ContinuousMap.norm_le _ zero_le_one]
    intro t
    have h1 : g t = (((fourier (T := 1) 1 t).re : ℝ) : ℂ) := by
      simp only [g, ContinuousMap.smul_apply, ContinuousMap.add_apply, smul_eq_mul, fourier_neg,
        Complex.add_conj]
      push_cast
      ring
    rw [h1, Complex.norm_real, Real.norm_eq_abs]
    calc |(fourier (T := 1) 1 t).re| ≤ ‖fourier (T := 1) 1 t‖ := Complex.abs_re_le_norm _
      _ = 1 := by rw [fourier_apply, Circle.norm_coe]
  · have h0 : ‖g 0‖ = 1 := by
      simp only [g, ContinuousMap.smul_apply, ContinuousMap.add_apply, smul_eq_mul,
        fourier_eval_zero]
      norm_num
    calc (1 : ℝ) = ‖g 0‖ := h0.symm
      _ ≤ ‖g‖ := ContinuousMap.norm_coe_le_norm g 0

@[simp]
theorem norm_linearSymbol (β : ℂ) : ‖linearSymbol β‖ = 1 + ‖β‖ := by
  let g : C(UnitAddCircle, ℂ) := 1 + β • fourier 1
  have hg : linearSymbol β =
      ContinuousMap.toLp (E := ℂ) ∞ (AddCircle.haarAddCircle (T := 1)) ℂ g := by
    simp only [linearSymbol, coordSymbol_def, g, map_add, map_smul, continuousMap_toLp_top_one]
  rw [hg, norm_continuousMap_toLp_top]
  refine le_antisymm ?_ ?_
  · rw [ContinuousMap.norm_le _ (by positivity)]
    intro t
    have hft : ‖fourier (T := 1) 1 t‖ = 1 := by rw [fourier_apply, Circle.norm_coe]
    calc ‖g t‖ = ‖(1 : ℂ) + β * fourier (T := 1) 1 t‖ := rfl
      _ ≤ ‖(1 : ℂ)‖ + ‖β * fourier (T := 1) 1 t‖ := norm_add_le _ _
      _ = 1 + ‖β‖ := by rw [norm_one, norm_mul, hft, mul_one]
  · by_cases hβ : β = 0
    · subst hβ
      have h0 : ‖g 0‖ = 1 := by simp [g]
      calc (1 + ‖(0 : ℂ)‖ : ℝ) = ‖g 0‖ := by simpa using h0.symm
        _ ≤ ‖g‖ := ContinuousMap.norm_coe_le_norm g 0
    · let z : ℂ := starRingEnd ℂ β / (‖β‖ : ℂ)
      have hz : ‖z‖ = 1 := by
        rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (norm_nonneg β), div_self (norm_ne_zero_iff.mpr hβ)]
      obtain ⟨t, ht⟩ := exists_fourier_one_eq hz
      have hgt : ‖g t‖ = 1 + ‖β‖ := by
        have hmul : β * z = (‖β‖ : ℂ) := by
          dsimp [z]
          rw [mul_div_assoc', Complex.mul_conj', ← Complex.ofReal_pow, sq, Complex.ofReal_mul,
            mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hβ))]
        change ‖(1 : ℂ) + β * fourier (T := 1) 1 t‖ = 1 + ‖β‖
        rw [ht, hmul, ← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real,
          Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      calc (1 + ‖β‖ : ℝ) = ‖g t‖ := hgt.symm
        _ ≤ ‖g‖ := ContinuousMap.norm_coe_le_norm g t

/-- Operator norm of the Toeplitz operator with symbol `1 + β z`. -/
theorem norm_toeplitz_linearSymbol (β : ℂ) : ‖TauCeti.toeplitz (linearSymbol β)‖ = 1 + ‖β‖ := by
  rw [TauCeti.norm_toeplitz, norm_linearSymbol]

private theorem summable_invLinearSymbol {β : ℂ} (hβ : ‖β‖ < 1) :
    Summable fun n : ℕ ↦ (-β) ^ n • fourierLp (T := 1) ∞ (n : ℤ) := by
  refine Summable.of_norm_bounded (summable_geometric_of_lt_one (norm_nonneg _) hβ) fun n ↦ ?_
  rw [norm_smul, norm_pow, norm_neg, norm_fourierLp_top, mul_one]

theorem invLinearSymbol_mem_hardyMultiplierAlgebra {β : ℂ} (hβ : ‖β‖ < 1) :
    invLinearSymbol β ∈ TauCeti.hardyMultiplierAlgebra := by
  refine TauCeti.isClosed_hardyMultiplierAlgebra.mem_of_tendsto
    (summable_invLinearSymbol hβ).hasSum ?_
  filter_upwards with s
  exact TauCeti.hardyMultiplierAlgebra.sum_mem fun n _ ↦ TauCeti.hardyMultiplierAlgebra.smul_mem
    ((TauCeti.fourierLp_mem_hardyMultiplierAlgebra_iff (n : ℤ)).mpr (Int.natCast_nonneg n)) _

theorem linearSymbol_mul_invLinearSymbol {β : ℂ} (hβ : ‖β‖ < 1) :
    linearSymbol β * invLinearSymbol β = 1 := by
  have hsum := summable_invLinearSymbol hβ
  have hterm (n : ℕ) :
      (β • coordSymbol) * ((-β) ^ n • fourierLp (T := 1) ∞ (n : ℤ)) =
        -((-β) ^ (n + 1) • fourierLp (T := 1) ∞ ((n + 1 : ℕ) : ℤ)) := by
    have hsc : -((-β) ^ (n + 1)) = β * (-β) ^ n := by rw [pow_succ]; ring
    rw [smul_mul_smul_comm, ← coordSymbol_pow, ← coordSymbol_pow, ← pow_succ' coordSymbol n,
      ← neg_smul, hsc]
  have hmul_sum :
      (β • coordSymbol) * invLinearSymbol β =
        -∑' n : ℕ, (-β) ^ (n + 1) • fourierLp (T := 1) ∞ ((n + 1 : ℕ) : ℤ) := by
    rw [invLinearSymbol, (hsum.hasSum.mul_left (β • coordSymbol)).tsum_eq.symm]
    simp_rw [hterm, tsum_neg]
  have h0 : fourierLp (T := 1) ∞ 0 = 1 := by rw [← Nat.cast_zero, ← coordSymbol_pow 0, pow_zero]
  have hsplit :
      invLinearSymbol β =
        1 + ∑' n : ℕ, (-β) ^ (n + 1) • fourierLp (T := 1) ∞ ((n + 1 : ℕ) : ℤ) := by
    rw [invLinearSymbol]
    convert hsum.tsum_eq_zero_add using 2
    rw [pow_zero, one_smul, Nat.cast_zero, h0]
  rw [linearSymbol, add_mul, one_mul, hmul_sum, hsplit]
  abel

theorem invLinearSymbol_mul_linearSymbol {β : ℂ} (hβ : ‖β‖ < 1) :
    invLinearSymbol β * linearSymbol β = 1 :=
  (mul_comm _ _).trans (linearSymbol_mul_invLinearSymbol hβ)

private theorem toeplitz_one_eq_one :
    TauCeti.toeplitz (1 : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) = 1 := by
  simpa only [map_one, one_smul, ContinuousLinearMap.one_def] using
    TauCeti.toeplitz_algebraMap (1 : ℂ)

theorem toeplitz_linearSymbol_comp_invLinearSymbol {β : ℂ} (hβ : ‖β‖ < 1) :
    TauCeti.toeplitz (linearSymbol β) * TauCeti.toeplitz (invLinearSymbol β) = 1 := by
  rw [ContinuousLinearMap.mul_def,
    TauCeti.toeplitz_comp_of_analytic (linearSymbol β) (invLinearSymbol β)
      ((TauCeti.mem_hardyMultiplierAlgebra_iff _).mp
        (invLinearSymbol_mem_hardyMultiplierAlgebra hβ)),
    linearSymbol_mul_invLinearSymbol hβ, toeplitz_one_eq_one]

theorem toeplitz_invLinearSymbol_comp_linearSymbol {β : ℂ} (hβ : ‖β‖ < 1) :
    TauCeti.toeplitz (invLinearSymbol β) * TauCeti.toeplitz (linearSymbol β) = 1 := by
  rw [ContinuousLinearMap.mul_def,
    TauCeti.toeplitz_comp_of_analytic (invLinearSymbol β) (linearSymbol β)
      ((TauCeti.mem_hardyMultiplierAlgebra_iff _).mp
        (linearSymbol_mem_hardyMultiplierAlgebra β)),
    invLinearSymbol_mul_linearSymbol hβ, toeplitz_one_eq_one]

theorem isUnit_toeplitz_linearSymbol {β : ℂ} (hβ : ‖β‖ < 1) :
    IsUnit (TauCeti.toeplitz (linearSymbol β)) :=
  ⟨⟨TauCeti.toeplitz (linearSymbol β), TauCeti.toeplitz (invLinearSymbol β),
    toeplitz_linearSymbol_comp_invLinearSymbol hβ,
    toeplitz_invLinearSymbol_comp_linearSymbol hβ⟩, rfl⟩

@[simp]
theorem ring_inverse_toeplitz_linearSymbol {β : ℂ} (hβ : ‖β‖ < 1) :
    Ring.inverse (TauCeti.toeplitz (linearSymbol β)) = TauCeti.toeplitz (invLinearSymbol β) := by
  let u : (TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace)ˣ :=
    ⟨TauCeti.toeplitz (linearSymbol β), TauCeti.toeplitz (invLinearSymbol β),
      toeplitz_linearSymbol_comp_invLinearSymbol hβ,
      toeplitz_invLinearSymbol_comp_linearSymbol hβ⟩
  change Ring.inverse (u : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace) =
    TauCeti.toeplitz (invLinearSymbol β)
  rw [Ring.inverse_unit]
  rfl

theorem norm_invLinearSymbol {β : ℂ} (hβ : ‖β‖ < 1) : ‖invLinearSymbol β‖ = (1 - ‖β‖)⁻¹ := by
  refine le_antisymm ?_ ?_
  · have hnorm_sum : Summable fun n : ℕ ↦ ‖(-β) ^ n • fourierLp (T := 1) ∞ (n : ℤ)‖ := by
      simpa only [norm_smul, norm_pow, norm_neg, norm_fourierLp_top, mul_one] using
        summable_geometric_of_lt_one (norm_nonneg β) hβ
    calc ‖invLinearSymbol β‖
        ≤ ∑' n : ℕ, ‖(-β) ^ n • fourierLp (T := 1) ∞ (n : ℤ)‖ :=
          norm_tsum_le_tsum_norm hnorm_sum
      _ = ∑' n : ℕ, ‖β‖ ^ n := by
          refine tsum_congr fun n ↦ ?_
          rw [norm_smul, norm_pow, norm_neg, norm_fourierLp_top, mul_one]
      _ = (1 - ‖β‖)⁻¹ := tsum_geometric_of_lt_one (norm_nonneg _) hβ
  · have hnz : ∀ t : UnitAddCircle, 1 + β * fourier (T := 1) 1 t ≠ 0 := fun t ht ↦ by
      have h1 : ‖β * fourier (T := 1) 1 t‖ = ‖β‖ := by
        rw [norm_mul, fourier_apply, Circle.norm_coe, mul_one]
      have h2 := norm_sub_norm_le (1 : ℂ) (-(β * fourier (T := 1) 1 t))
      rw [sub_neg_eq_add, ht, norm_zero, norm_one, norm_neg, h1] at h2
      linarith
    let gInv : C(UnitAddCircle, ℂ) :=
      { toFun := fun t ↦ (1 + β * fourier (T := 1) 1 t)⁻¹
        continuous_toFun :=
          (continuous_const.add (continuous_const.mul (fourier (T := 1) 1).continuous)).inv₀ hnz }
    let gLin : C(UnitAddCircle, ℂ) := 1 + β • fourier (T := 1) 1
    have hprod_cont : gLin * gInv = 1 := by
      ext t
      simp only [ContinuousMap.mul_apply, ContinuousMap.one_apply, gLin, gInv,
        ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul]
      exact mul_inv_cancel₀ (hnz t)
    have hprod_Lp :
        linearSymbol β * ContinuousMap.toLp (E := ℂ) ∞ (AddCircle.haarAddCircle (T := 1)) ℂ gInv =
          1 := by
      have hlin : linearSymbol β =
          ContinuousMap.toLp (E := ℂ) ∞ (AddCircle.haarAddCircle (T := 1)) ℂ gLin := by
        simp only [linearSymbol, coordSymbol_def, gLin, map_add, map_smul,
          continuousMap_toLp_top_one]
      rw [hlin, ← continuousMap_toLp_top_mul, hprod_cont, continuousMap_toLp_top_one]
    have hinv_eq :
        invLinearSymbol β =
          ContinuousMap.toLp (E := ℂ) ∞ (AddCircle.haarAddCircle (T := 1)) ℂ gInv := by
      calc invLinearSymbol β = invLinearSymbol β * 1 := (mul_one _).symm
        _ = (invLinearSymbol β * linearSymbol β) *
              ContinuousMap.toLp (E := ℂ) ∞ (AddCircle.haarAddCircle (T := 1)) ℂ gInv := by
              rw [mul_assoc, hprod_Lp]
        _ = ContinuousMap.toLp (E := ℂ) ∞ (AddCircle.haarAddCircle (T := 1)) ℂ gInv := by
              rw [invLinearSymbol_mul_linearSymbol hβ, one_mul]
    rw [hinv_eq, norm_continuousMap_toLp_top]
    by_cases hβ₀ : β = 0
    · subst hβ₀
      have h0 : ‖gInv 0‖ = 1 := by simp [gInv]
      calc (1 - ‖(0 : ℂ)‖)⁻¹ = ‖gInv 0‖ := by simpa using h0.symm
        _ ≤ ‖gInv‖ := ContinuousMap.norm_coe_le_norm gInv 0
    · let z : ℂ := -(starRingEnd ℂ β) / (‖β‖ : ℂ)
      have hz : ‖z‖ = 1 := by
        rw [norm_div, norm_neg, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (norm_nonneg β), div_self (norm_ne_zero_iff.mpr hβ₀)]
      obtain ⟨t, ht⟩ := exists_fourier_one_eq hz
      have hgt : ‖gInv t‖ = (1 - ‖β‖)⁻¹ := by
        have hmul : β * z = -(‖β‖ : ℂ) := by
          dsimp [z]
          have hnz_r : (‖β‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hβ₀)
          rw [mul_div_assoc', mul_neg, Complex.mul_conj', ← Complex.ofReal_pow, sq,
            Complex.ofReal_mul]
          field_simp
        change ‖(1 + β * fourier (T := 1) 1 t)⁻¹‖ = (1 - ‖β‖)⁻¹
        rw [ht, hmul, ← Complex.ofReal_one, ← sub_eq_add_neg, ← Complex.ofReal_sub, norm_inv,
          Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
      calc (1 - ‖β‖)⁻¹ = ‖gInv t‖ := hgt.symm
        _ ≤ ‖gInv‖ := ContinuousMap.norm_coe_le_norm gInv t

theorem norm_toeplitz_invLinearSymbol {β : ℂ} (hβ : ‖β‖ < 1) :
    ‖TauCeti.toeplitz (invLinearSymbol β)‖ = (1 - ‖β‖)⁻¹ := by
  rw [TauCeti.norm_toeplitz, norm_invLinearSymbol hβ]

private theorem inner_hardyBasis_self (m : ℕ) :
    ⟪TauCeti.hardyBasis m, TauCeti.hardyBasis m⟫_ℂ = 1 := by
  simp

theorem toeplitz_invLinearSymbol_hardyBasis_zero {β : ℂ} (hβ : ‖β‖ < 1) :
    TauCeti.toeplitz (invLinearSymbol β) (TauCeti.hardyBasis 0) =
      TauCeti.HardySpace.reproducingKernel ⟨-starRingEnd ℂ β, by simpa using hβ⟩ := by
  have hsum := summable_invLinearSymbol hβ
  let T : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)) →L[ℂ] TauCeti.HardySpace :=
    (ContinuousLinearMap.apply ℂ TauCeti.HardySpace (TauCeti.hardyBasis 0)).comp TauCeti.toeplitz
  have hseries :
      TauCeti.toeplitz (invLinearSymbol β) (TauCeti.hardyBasis 0) =
        ∑' n : ℕ, (-β) ^ n • TauCeti.hardyBasis n := by
    change T (invLinearSymbol β) = _
    rw [invLinearSymbol, T.map_tsum hsum]
    refine tsum_congr fun n ↦ ?_
    simp [T, TauCeti.toeplitz_fourierLp_natCast_hardyBasis]
  have hsum_hs : Summable fun n : ℕ ↦ (-β) ^ n • TauCeti.hardyBasis n := by
    refine Summable.of_norm_bounded (summable_geometric_of_lt_one (norm_nonneg _) hβ) fun n ↦ ?_
    rw [norm_smul, norm_pow, norm_neg, TauCeti.hardyBasis.orthonormal.norm_eq_one, mul_one]
  refine TauCeti.hardyBasis.repr.injective (lp.ext (funext fun m ↦ ?_))
  rw [hseries]
  have hcoord :
      TauCeti.hardyBasis.repr (∑' n : ℕ, (-β) ^ n • TauCeti.hardyBasis n) m = (-β) ^ m := by
    rw [HilbertBasis.repr_apply_apply, ← innerSL_apply_apply ℂ,
      ContinuousLinearMap.map_tsum _ hsum_hs, tsum_eq_single m]
    · rw [innerSL_apply_apply, inner_smul_right, inner_hardyBasis_self m, mul_one]
    · intro n hnm
      rw [innerSL_apply_apply, inner_smul_right,
        (orthonormal_iff_ite.mp TauCeti.hardyBasis.orthonormal m n).trans
          (ite_eq_right (Ne.symm hnm)), mul_zero]
  rw [hcoord, TauCeti.HardySpace.hardyBasis_repr_reproducingKernel]
  simp

theorem diskFunction_toeplitz_invLinearSymbol_hardyBasis_zero {β : ℂ} (hβ : ‖β‖ < 1)
    {w : ℂ} (hw : ‖w‖ < 1) :
    (TauCeti.toeplitz (invLinearSymbol β) (TauCeti.hardyBasis 0)).diskFunction w =
      (1 + β * w)⁻¹ := by
  rw [toeplitz_invLinearSymbol_hardyBasis_zero hβ,
    TauCeti.HardySpace.diskFunction_reproducingKernel _ hw]
  simp only [map_neg, RingHomCompTriple.comp_apply, RingHom.id_apply, neg_mul, sub_neg_eq_add]

theorem conj_toeplitz_add_smul {a b : ℂ} (ha : a ≠ 0)
    (f : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    Ring.inverse (TauCeti.toeplitz (algebraMap ℂ _ a + b • coordSymbol)) *
        TauCeti.toeplitz f *
        TauCeti.toeplitz (algebraMap ℂ _ a + b • coordSymbol) =
      Ring.inverse (TauCeti.toeplitz (linearSymbol (b / a))) *
        TauCeti.toeplitz f *
        TauCeti.toeplitz (linearSymbol (b / a)) := by
  have hsym : algebraMap ℂ (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) a + b • coordSymbol =
      a • linearSymbol (b / a) := by
    rw [linearSymbol, smul_add, Algebra.algebraMap_eq_smul_one, smul_smul, mul_div_cancel₀ _ ha]
  have hTop : TauCeti.toeplitz (a • linearSymbol (b / a)) =
      a • TauCeti.toeplitz (linearSymbol (b / a)) :=
    map_smul TauCeti.toeplitz a (linearSymbol (b / a))
  have hinv_smul (T : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace) :
      Ring.inverse (a • T) = a⁻¹ • Ring.inverse T := by
    by_cases hT : IsUnit T
    · let uT := hT.unit
      let uaT : (TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace)ˣ :=
        { val := a • T
          inv := a⁻¹ • ↑uT⁻¹
          val_inv := by
            rw [smul_mul_smul_comm, mul_inv_cancel₀ ha, one_smul, ← hT.unit_spec, Units.mul_inv]
          inv_val := by
            rw [smul_mul_smul_comm, inv_mul_cancel₀ ha, one_smul, ← hT.unit_spec, Units.inv_mul] }
      have h1 : Ring.inverse (a • T) = ↑uaT⁻¹ := by
        change Ring.inverse (uaT : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace) = _
        exact Ring.inverse_unit uaT
      rw [h1, ← hT.unit_spec, Ring.inverse_unit]
      rfl
    · have hnaT : ¬ IsUnit (a • T) := fun haT ↦ hT <| by
        have hT' : T = a⁻¹ • (a • T) := by rw [smul_smul, inv_mul_cancel₀ ha, one_smul]
        rw [hT']
        exact haT.smul (Units.mk0 a⁻¹ (inv_ne_zero ha))
      rw [Ring.inverse_non_unit _ hT, Ring.inverse_non_unit _ hnaT, smul_zero]
  rw [hsym, hTop, hinv_smul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul,
    inv_mul_cancel₀ ha, one_smul]

theorem toeplitz_conj_eq_of_mem_hardyMultiplierAlgebra
    {f g : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (hf : f ∈ TauCeti.hardyMultiplierAlgebra) (hg : g ∈ TauCeti.hardyMultiplierAlgebra)
    (hu : IsUnit (TauCeti.toeplitz g)) :
    (↑hu.unit⁻¹ : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace) *
        TauCeti.toeplitz f * TauCeti.toeplitz g =
      TauCeti.toeplitz f := by
  have hcomm :
      TauCeti.toeplitz f * TauCeti.toeplitz g = TauCeti.toeplitz g * TauCeti.toeplitz f := by
    rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def,
      TauCeti.toeplitz_comp_of_analytic f g ((TauCeti.mem_hardyMultiplierAlgebra_iff _).mp hg),
      mul_comm f g,
      ← TauCeti.toeplitz_comp_of_analytic g f ((TauCeti.mem_hardyMultiplierAlgebra_iff _).mp hf)]
  calc (↑hu.unit⁻¹ : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace) *
        TauCeti.toeplitz f * TauCeti.toeplitz g
      = (↑hu.unit⁻¹ : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace) *
          (TauCeti.toeplitz g * TauCeti.toeplitz f) := by rw [mul_assoc, hcomm]
    _ = ((↑hu.unit⁻¹ : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace) * ↑hu.unit) *
          TauCeti.toeplitz f := by rw [← mul_assoc, hu.unit_spec]
    _ = TauCeti.toeplitz f := by rw [Units.inv_mul, one_mul]

/-- The conjugated backward shift family `T_{1+βz}^{-1} T_{\bar{z}} T_{1+βz}` on `HardySpace`. -/
def conjShiftOp (β : ℂ) : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace :=
  Ring.inverse (TauCeti.toeplitz (linearSymbol β)) *
    TauCeti.toeplitz conjCoordSymbol *
    TauCeti.toeplitz (linearSymbol β)

/-- The conjugated real-part family `T_{1+βz}^{-1} T_{(z+\bar{z})/2} T_{1+βz}` on `HardySpace`. -/
def conjCosineOp (β : ℂ) : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace :=
  Ring.inverse (TauCeti.toeplitz (linearSymbol β)) *
    TauCeti.toeplitz realPartCoordSymbol *
    TauCeti.toeplitz (linearSymbol β)

theorem conjShiftOp_def (β : ℂ) :
    conjShiftOp β = Ring.inverse (TauCeti.toeplitz (linearSymbol β)) *
      TauCeti.toeplitz conjCoordSymbol * TauCeti.toeplitz (linearSymbol β) := rfl

theorem conjCosineOp_def (β : ℂ) :
    conjCosineOp β = Ring.inverse (TauCeti.toeplitz (linearSymbol β)) *
      TauCeti.toeplitz realPartCoordSymbol * TauCeti.toeplitz (linearSymbol β) := rfl

theorem conjShiftOp_eq_of_norm_lt_one {β : ℂ} (hβ : ‖β‖ < 1) :
    conjShiftOp β = TauCeti.toeplitz (invLinearSymbol β) *
      TauCeti.toeplitz conjCoordSymbol * TauCeti.toeplitz (linearSymbol β) := by
  rw [conjShiftOp_def, ring_inverse_toeplitz_linearSymbol hβ]

theorem conjCosineOp_eq_of_norm_lt_one {β : ℂ} (hβ : ‖β‖ < 1) :
    conjCosineOp β = TauCeti.toeplitz (invLinearSymbol β) *
      TauCeti.toeplitz realPartCoordSymbol * TauCeti.toeplitz (linearSymbol β) := by
  rw [conjCosineOp_def, ring_inverse_toeplitz_linearSymbol hβ]

theorem conjShiftOp_pow {β : ℂ} (hβ : ‖β‖ < 1) (n : ℕ) :
    (conjShiftOp β) ^ n = TauCeti.toeplitz (invLinearSymbol β) *
      TauCeti.toeplitz conjCoordSymbol ^ n * TauCeti.toeplitz (linearSymbol β) := by
  let u : (TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace)ˣ :=
    ⟨TauCeti.toeplitz (linearSymbol β), TauCeti.toeplitz (invLinearSymbol β),
      toeplitz_linearSymbol_comp_invLinearSymbol hβ,
      toeplitz_invLinearSymbol_comp_linearSymbol hβ⟩
  rw [conjShiftOp_eq_of_norm_lt_one hβ]
  exact conj_pow u (TauCeti.toeplitz conjCoordSymbol) n

theorem conjCosineOp_pow {β : ℂ} (hβ : ‖β‖ < 1) (n : ℕ) :
    (conjCosineOp β) ^ n = TauCeti.toeplitz (invLinearSymbol β) *
      TauCeti.toeplitz realPartCoordSymbol ^ n * TauCeti.toeplitz (linearSymbol β) := by
  let u : (TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace)ˣ :=
    ⟨TauCeti.toeplitz (linearSymbol β), TauCeti.toeplitz (invLinearSymbol β),
      toeplitz_linearSymbol_comp_invLinearSymbol hβ,
      toeplitz_invLinearSymbol_comp_linearSymbol hβ⟩
  rw [conjCosineOp_eq_of_norm_lt_one hβ]
  exact conj_pow u (TauCeti.toeplitz realPartCoordSymbol) n

theorem toeplitz_conjCoordSymbol_pow (n : ℕ) :
    TauCeti.toeplitz conjCoordSymbol ^ n = TauCeti.toeplitz (fourierLp (T := 1) ∞ (-(n : ℤ))) := by
  rw [conjCoordSymbol_def, TauCeti.toeplitz_fourierLp_neg 1,
    ← ContinuousLinearMap.star_eq_adjoint, ← star_pow, ContinuousLinearMap.star_eq_adjoint,
    ← TauCeti.toeplitz_fourierLp_natCast n, ← TauCeti.toeplitz_fourierLp_neg (n : ℤ)]

theorem conjCosineOp_eq_half_add {β : ℂ} (hβ : ‖β‖ < 1) :
    conjCosineOp β = (2 : ℂ)⁻¹ • (TauCeti.toeplitz coordSymbol + conjShiftOp β) := by
  have hcomm :
      TauCeti.toeplitz (invLinearSymbol β) * TauCeti.toeplitz coordSymbol *
          TauCeti.toeplitz (linearSymbol β) =
        TauCeti.toeplitz coordSymbol := by
    have hmid :
        TauCeti.toeplitz coordSymbol * TauCeti.toeplitz (linearSymbol β) =
          TauCeti.toeplitz (linearSymbol β) * TauCeti.toeplitz coordSymbol := by
      rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def,
        TauCeti.toeplitz_comp_of_analytic coordSymbol (linearSymbol β)
          ((TauCeti.mem_hardyMultiplierAlgebra_iff _).mp
            (linearSymbol_mem_hardyMultiplierAlgebra β)),
        mul_comm coordSymbol (linearSymbol β),
        ← TauCeti.toeplitz_comp_of_analytic (linearSymbol β) coordSymbol
          ((TauCeti.mem_hardyMultiplierAlgebra_iff _).mp coordSymbol_mem_hardyMultiplierAlgebra)]
    rw [mul_assoc, hmid, ← mul_assoc, toeplitz_invLinearSymbol_comp_linearSymbol hβ, one_mul]
  rw [conjCosineOp_eq_of_norm_lt_one hβ, realPartCoordSymbol_def, map_smul, map_add,
    mul_smul_comm, smul_mul_assoc, mul_add, add_mul, hcomm, conjShiftOp_eq_of_norm_lt_one hβ]

private theorem toeplitz_conjCoordSymbol_hardyBasis_zero :
    TauCeti.toeplitz conjCoordSymbol (TauCeti.hardyBasis 0) = 0 := by
  refine TauCeti.hardyBasis.repr.injective (lp.ext (funext fun i ↦ ?_))
  rw [HilbertBasis.repr_apply_apply, conjCoordSymbol_def, TauCeti.toeplitz_fourierLp_neg 1,
    ContinuousLinearMap.adjoint_inner_right, TauCeti.toeplitz_fourierLp_one_hardyBasis,
    TauCeti.hardyBasis.orthonormal.inner_eq_zero (Nat.add_one_ne_zero i)]
  simp

private theorem toeplitz_conjCoordSymbol_hardyBasis_succ (j : ℕ) :
    TauCeti.toeplitz conjCoordSymbol (TauCeti.hardyBasis (j + 1)) = TauCeti.hardyBasis j := by
  refine TauCeti.hardyBasis.repr.injective (lp.ext (funext fun i ↦ ?_))
  rw [HilbertBasis.repr_apply_apply, conjCoordSymbol_def, TauCeti.toeplitz_fourierLp_neg 1,
    ContinuousLinearMap.adjoint_inner_right, TauCeti.toeplitz_fourierLp_one_hardyBasis,
    HilbertBasis.repr_apply_apply]
  simp_rw [orthonormal_iff_ite.mp TauCeti.hardyBasis.orthonormal]
  simp

private theorem toeplitz_linearSymbol_hardyBasis (β : ℂ) (j : ℕ) :
    TauCeti.toeplitz (linearSymbol β) (TauCeti.hardyBasis j) =
      TauCeti.hardyBasis j + β • TauCeti.hardyBasis (j + 1) := by
  rw [linearSymbol_def, map_add, map_smul, toeplitz_one_eq_one, coordSymbol_def]
  simp [TauCeti.toeplitz_fourierLp_one_hardyBasis]

theorem conjShiftOp_hardyBasis_zero {β : ℂ} (hβ : ‖β‖ < 1) :
    conjShiftOp β (TauCeti.hardyBasis 0) =
      β • TauCeti.toeplitz (invLinearSymbol β) (TauCeti.hardyBasis 0) := by
  rw [conjShiftOp_eq_of_norm_lt_one hβ, mul_apply_eq_comp, mul_apply_eq_comp,
    toeplitz_linearSymbol_hardyBasis, map_add, map_smul,
    toeplitz_conjCoordSymbol_hardyBasis_zero, toeplitz_conjCoordSymbol_hardyBasis_succ,
    zero_add, map_smul]

theorem conjShiftOp_hardyBasis_succ {β : ℂ} (hβ : ‖β‖ < 1) (j : ℕ) :
    conjShiftOp β (TauCeti.hardyBasis (j + 1)) = TauCeti.hardyBasis j := by
  rw [conjShiftOp_eq_of_norm_lt_one hβ, mul_apply_eq_comp, mul_apply_eq_comp,
    toeplitz_linearSymbol_hardyBasis, map_add, map_smul,
    toeplitz_conjCoordSymbol_hardyBasis_succ, toeplitz_conjCoordSymbol_hardyBasis_succ,
    ← toeplitz_linearSymbol_hardyBasis, ← mul_apply_eq_comp,
    toeplitz_invLinearSymbol_comp_linearSymbol hβ, one_apply_eq_self]

theorem inner_hardyBasis_conjShiftOp_hardyBasis_zero {β : ℂ} (hβ : ‖β‖ < 1) (i : ℕ) :
    ⟪TauCeti.hardyBasis i, conjShiftOp β (TauCeti.hardyBasis 0)⟫_ℂ = β * (-β) ^ i := by
  rw [conjShiftOp_hardyBasis_zero hβ, inner_smul_right,
    toeplitz_invLinearSymbol_hardyBasis_zero hβ, ← HilbertBasis.repr_apply_apply,
    TauCeti.HardySpace.hardyBasis_repr_reproducingKernel]
  simp

theorem not_exists_toeplitz_eq_conjShiftOp {β : ℂ} (hβ₀ : β ≠ 0) (hβ : ‖β‖ < 1) :
    ¬ ∃ a : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)), TauCeti.toeplitz a = conjShiftOp β := by
  rw [TauCeti.exists_toeplitz_eq_iff_inner_hardyBasis_succ]
  intro h
  have h01 := h 0 0
  rw [zero_add] at h01
  rw [conjShiftOp_hardyBasis_succ hβ 0,
    TauCeti.hardyBasis.orthonormal.inner_eq_zero (by decide),
    inner_hardyBasis_conjShiftOp_hardyBasis_zero hβ 0, pow_zero, mul_one] at h01
  exact hβ₀ h01.symm

theorem not_exists_toeplitz_eq_conjCosineOp {β : ℂ} (hβ₀ : β ≠ 0) (hβ : ‖β‖ < 1) :
    ¬ ∃ a : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)), TauCeti.toeplitz a = conjCosineOp β := by
  rintro ⟨a, ha⟩
  apply not_exists_toeplitz_eq_conjShiftOp hβ₀ hβ
  refine ⟨(2 : ℂ) • a - coordSymbol, ?_⟩
  rw [map_sub, map_smul, ha, conjCosineOp_eq_half_add hβ]
  ext x
  simp [smul_add, smul_smul]

private theorem two_orthonormal_norm_sq_ge {x u v : TauCeti.HardySpace}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫_ℂ = 0) :
    ‖⟪u, x⟫_ℂ‖ ^ 2 + ‖⟪v, x⟫_ℂ‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  let p := ⟪u, x⟫_ℂ • u + ⟪v, x⟫_ℂ • v
  let w := x - p
  have hpu : ⟪u, w⟫_ℂ = 0 := by
    simp only [w, p, inner_sub_right, inner_add_right, inner_smul_right,
      inner_self_eq_norm_sq_to_K, hu, huv, mul_zero, add_zero, mul_one,
      Complex.coe_algebraMap, Complex.ofReal_one, one_pow]
    ring
  have hpv : ⟪v, w⟫_ℂ = 0 := by
    have hvu : ⟪v, u⟫_ℂ = 0 := inner_eq_zero_symm.mpr huv
    simp only [w, p, inner_sub_right, inner_add_right, inner_smul_right,
      inner_self_eq_norm_sq_to_K, hv, hvu, mul_zero, zero_add, mul_one,
      Complex.coe_algebraMap, Complex.ofReal_one, one_pow]
    ring
  have hpw : ⟪p, w⟫_ℂ = 0 := by
    simp only [p, inner_add_left, inner_smul_left, hpu, hpv, mul_zero, add_zero]
  have hx_eq : x = p + w := (add_sub_cancel p x).symm
  have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero p w hpw
  rw [← hx_eq] at hpyth
  have hp_orth : ⟪⟪u, x⟫_ℂ • u, ⟪v, x⟫_ℂ • v⟫_ℂ = 0 := by
    simp [inner_smul_left, inner_smul_right, huv]
  have hp_norm := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hp_orth
  simp only [norm_smul, hu, hv, mul_one, ← sq] at hp_norm
  nlinarith [sq_nonneg ‖w‖]

theorem one_lt_norm_adjoint_conjShiftOp_hardyBasis_one {β : ℂ} (hβ₀ : β ≠ 0) (hβ : ‖β‖ < 1) :
    1 < ‖(conjShiftOp β).adjoint (TauCeti.hardyBasis 1)‖ := by
  have h0 :
      ⟪TauCeti.hardyBasis 0, (conjShiftOp β).adjoint (TauCeti.hardyBasis 1)⟫_ℂ =
        starRingEnd ℂ (β * (-β) ^ 1) := by
    rw [ContinuousLinearMap.adjoint_inner_right,
      ← inner_conj_symm ((conjShiftOp β) (TauCeti.hardyBasis 0)) (TauCeti.hardyBasis 1),
      inner_hardyBasis_conjShiftOp_hardyBasis_zero hβ 1]
  have h2 : ⟪TauCeti.hardyBasis 2, (conjShiftOp β).adjoint (TauCeti.hardyBasis 1)⟫_ℂ = 1 := by
    rw [ContinuousLinearMap.adjoint_inner_right, conjShiftOp_hardyBasis_succ hβ 1,
      inner_hardyBasis_self 1]
  have horth : ⟪TauCeti.hardyBasis 0, TauCeti.hardyBasis 2⟫_ℂ = 0 :=
    TauCeti.hardyBasis.orthonormal.inner_eq_zero (by decide)
  have hsq := two_orthonormal_norm_sq_ge
    (x := (conjShiftOp β).adjoint (TauCeti.hardyBasis 1))
    (TauCeti.hardyBasis.orthonormal.norm_eq_one 0)
    (TauCeti.hardyBasis.orthonormal.norm_eq_one 2) horth
  have hn0 :
      ‖⟪TauCeti.hardyBasis 0, (conjShiftOp β).adjoint (TauCeti.hardyBasis 1)⟫_ℂ‖ =
        ‖β‖ ^ 2 := by
    rw [h0, Complex.norm_conj, pow_one, norm_mul, norm_neg, ← sq]
  have hn2 :
      ‖⟪TauCeti.hardyBasis 2, (conjShiftOp β).adjoint (TauCeti.hardyBasis 1)⟫_ℂ‖ = 1 := by
    rw [h2, norm_one]
  rw [hn0, hn2] at hsq
  have hpos : 0 < ‖β‖ ^ 4 := by positivity
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (by linarith : (1 : ℝ) ^ 2 < _)

theorem not_isStarNormal_conjShiftOp {β : ℂ} (hβ₀ : β ≠ 0) (hβ : ‖β‖ < 1) :
    ¬ IsStarNormal (conjShiftOp β) := by
  intro hnorm
  have heq := (ContinuousLinearMap.isStarNormal_iff_norm_eq_adjoint.mp hnorm)
    (TauCeti.hardyBasis 1)
  have h1 : ‖conjShiftOp β (TauCeti.hardyBasis 1)‖ = 1 := by
    rw [conjShiftOp_hardyBasis_succ hβ 0, TauCeti.hardyBasis.orthonormal.norm_eq_one 0]
  have hlt := one_lt_norm_adjoint_conjShiftOp_hardyBasis_one hβ₀ hβ
  rw [← heq, h1] at hlt
  exact lt_irrefl 1 hlt

theorem one_lt_norm_conjShiftOp {β : ℂ} (hβ₀ : β ≠ 0) (hβ : ‖β‖ < 1) :
    1 < ‖conjShiftOp β‖ := by
  rw [← LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint (conjShiftOp β)]
  refine (one_lt_norm_adjoint_conjShiftOp_hardyBasis_one hβ₀ hβ).trans_le ?_
  calc ‖(conjShiftOp β).adjoint (TauCeti.hardyBasis 1)‖
      ≤ ‖(conjShiftOp β).adjoint‖ * ‖TauCeti.hardyBasis 1‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ = ‖(conjShiftOp β).adjoint‖ := by
        rw [TauCeti.hardyBasis.orthonormal.norm_eq_one 1, mul_one]

end ConcreteSymbolsAndOperators

end Papers.arxiv_2309_01759
