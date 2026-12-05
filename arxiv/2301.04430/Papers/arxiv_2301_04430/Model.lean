module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Parikshit Hegde, Gustavo de Veciana, Aryan
   Mokhtari, "Network Adaptive Federated Learning: Congestion and Lossy Compression",
   arXiv:2301.04430 (v1), https://arxiv.org/abs/2301.04430. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.StrongQuasiconvex
public import PaperLib.Probability.MarkovChain.MixingChernoff

import Mathlib.Analysis.Calculus.TangentCone.Pi
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Topology.Order.IntermediateValue

/-!
# Core Federated Model Setup and Standing Assumptions 1–5

Core mathematical carriers, compression domains, monotone client norms, coordinatewise inverse
maps, stopping-round calculus, and Standing Assumptions 1–5 of `arXiv:2301.04430v1` under standard
Lean axioms.

## Main declarations

- **Objective, domain, and wall-clock time**: `federatedLoss`, `avgNormVariance`, `CompInterval`,
  `CompVecSet`, `IsStationaryPolicy`, `wallClockTime`, `wallClockTimeFixed`.
- **Monotone norms and coordinatewise inverse**: `MonotoneNorm`, `euclideanClientNorm`,
  `rmsClientNorm`, `vecMap`, `scalarInv`, `vecInv`, `rMin`, `rMax`, `RVecSet`, `RPolicyBox`.
- **Assumptions 1–5 and wall-clock proxy**: `ErrorSuffStatAssump`, `HasConvergedByRound`,
  `minConvRound`, `policyWallClockTime`, `AsymptoticConvAssump`, `CommDelayAssump`,
  `StrictCommDelayAssump`, `MarkovNetworkAssump`, `tildeR`, `tildeD`, `wctProxy`, `tildeT`,
  `RadialUniqueStationaryAssump`, `StrictPseudoconvexStationaryAssump`.

## Source correspondence

- `sec:model_setup`, `eq:wall_clock_time` (`main.tex` L268–330): `federatedLoss`, `CompInterval`,
  `CompVecSet`, `IsStationaryPolicy`, `wallClockTime`, `wallClockTimeFixed`, `policyWallClockTime`.
- `ass:q_suff_stat` (`main.tex` L359–367): `MonotoneNorm`, `ErrorSuffStatAssump`,
  `HasConvergedByRound`, `minConvRound`.
- `ass:asymptotic_convergence` (`main.tex` L379–382): `AsymptoticConvAssump`,
  `AsymptoticConvAssump.exists_minConvRound_sandwich`.
- `ass:comm_delay` (`main.tex` L387–390): `CommDelayAssump`, `StrictCommDelayAssump`.
- `ass:markov` (`main.tex` L404–407): `MarkovNetworkAssump`, `MarkovNetworkAssump.networkChainLaw`.
- `eq:wct_proxy`, `eq:offline_opt0`, `ass:unique_stationary` (`main.tex` L476–492, L617–624):
  `tildeR`, `tildeD`, `wctProxy`, `tildeT`, `RadialUniqueStationaryAssump`,
  `StrictPseudoconvexStationaryAssump`.

## Formalization notes

Assumptions 3 and 5 are paired with their strengthened counterparts (`StrictCommDelayAssump` and
`StrictPseudoconvexStationaryAssump`) needed in Appendices II and V; see
`README.md#formalization-notes`.
-/

@[expose] public section
noncomputable section
namespace Papers.arxiv_2301_04430

open Finset Filter MeasureTheory Matrix ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology RealInnerProductSpace

/-! ### 1. Federated Objective, Compression Domain, Stationary Policies, and Wall-Clock Time -/

/-- Global federated empirical loss `(1 / m) * ∑ j, f_client j w` across `m` clients. -/
def federatedLoss {m : ℕ} {E : Type*} (f_client : Fin m → E → ℝ) (w : E) : ℝ :=
  (1 / (m : ℝ)) * ∑ j : Fin m, f_client j w
theorem federatedLoss_def {m : ℕ} {E : Type*} (f_client : Fin m → E → ℝ) :
    federatedLoss f_client = fun w ↦ (1 / (m : ℝ)) * ∑ j : Fin m, f_client j w := rfl
@[simp, grind =] theorem federatedLoss_apply {m : ℕ} {E : Type*} (f_client : Fin m → E → ℝ)
    (w : E) : federatedLoss f_client w = (1 / (m : ℝ)) * ∑ j : Fin m, f_client j w := rfl

/-- Average normalized compression variance `(1 / m) * ∑ j, q j` across `m` clients. -/
def avgNormVariance {m : ℕ} (q : Fin m → ℝ) : ℝ := (1 / (m : ℝ)) * ∑ j : Fin m, q j
theorem avgNormVariance_def {m : ℕ} :
    avgNormVariance (m := m) = fun q ↦ (1 / (m : ℝ)) * ∑ j : Fin m, q j := rfl
@[simp, grind =] theorem avgNormVariance_apply {m : ℕ} (q : Fin m → ℝ) :
    avgNormVariance q = (1 / (m : ℝ)) * ∑ j : Fin m, q j := rfl

/-- Single-client compression interval `[0, q_max]`. -/
def CompInterval (q_max : ℝ) : Set ℝ := Set.Icc 0 q_max
theorem compInterval_def (q_max : ℝ) : CompInterval q_max = Set.Icc 0 q_max := rfl
@[simp, grind =] theorem mem_compInterval_iff {q_max q : ℝ} :
    q ∈ CompInterval q_max ↔ 0 ≤ q ∧ q ≤ q_max := Iff.rfl
theorem convex_compInterval (q_max : ℝ) : Convex ℝ (CompInterval q_max) := convex_Icc 0 q_max
theorem isCompact_compInterval (q_max : ℝ) : IsCompact (CompInterval q_max) := isCompact_Icc
theorem compInterval_nonempty {q_max : ℝ} (hq : 0 ≤ q_max) : (CompInterval q_max).Nonempty :=
  nonempty_Icc.mpr hq

/-- Multi-client compression box `[0, q_max]^m`. -/
def CompVecSet (m : ℕ) (q_max : ℝ) : Set (Fin m → ℝ) := {q | ∀ j : Fin m, q j ∈ Set.Icc 0 q_max}
theorem compVecSet_def (m : ℕ) (q_max : ℝ) :
    CompVecSet m q_max = {q | ∀ j : Fin m, q j ∈ Set.Icc 0 q_max} := rfl
@[simp, grind =] theorem mem_compVecSet_iff {m : ℕ} {q_max : ℝ} {q : Fin m → ℝ} :
    q ∈ CompVecSet m q_max ↔ ∀ j : Fin m, 0 ≤ q j ∧ q j ≤ q_max := Iff.rfl
theorem compVecSet_eq_pi (m : ℕ) (q_max : ℝ) :
    CompVecSet m q_max = Set.pi Set.univ (fun _ : Fin m ↦ Set.Icc 0 q_max) :=
  Set.ext fun _ ↦ ⟨fun h j _ ↦ h j, fun h j ↦ h j trivial⟩
theorem convex_compVecSet (m : ℕ) (q_max : ℝ) : Convex ℝ (CompVecSet m q_max) :=
  compVecSet_eq_pi m q_max ▸ convex_pi fun _ _ ↦ convex_Icc 0 q_max
theorem isCompact_compVecSet (m : ℕ) (q_max : ℝ) : IsCompact (CompVecSet m q_max) :=
  compVecSet_eq_pi m q_max ▸ isCompact_univ_pi fun _ ↦ isCompact_Icc
theorem isClosed_compVecSet (m : ℕ) (q_max : ℝ) : IsClosed (CompVecSet m q_max) :=
  (isCompact_compVecSet m q_max).isClosed
theorem compVecSet_nonempty {m : ℕ} {q_max : ℝ} (hq : 0 ≤ q_max) :
    (CompVecSet m q_max).Nonempty :=
  ⟨0, fun _ ↦ ⟨le_rfl, hq⟩⟩
theorem zero_mem_compVecSet {m : ℕ} {q_max : ℝ} (hq : 0 ≤ q_max) :
    (0 : Fin m → ℝ) ∈ CompVecSet m q_max := fun _ ↦ ⟨le_rfl, hq⟩
theorem avgNormVariance_mem_compInterval {m : ℕ} {q_max : ℝ} {q : Fin m → ℝ}
    (hm : 0 < m) (hq : q ∈ CompVecSet m q_max) : avgNormVariance q ∈ CompInterval q_max :=
  ⟨mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦ (hq j).1),
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ (hq j).2)
      (by positivity)).trans_eq (by simp [(Nat.cast_pos.mpr hm : (0 : ℝ) < m).ne'])⟩

section PolicyAndWallClock
variable {C : Type*} {m : ℕ}

/-- State-dependent stationary compression policy `π : C → Fin m → ℝ` valued in `[0, q_max]^m`. -/
def IsStationaryPolicy (q_max : ℝ) (π : C → Fin m → ℝ) : Prop := ∀ c j, π c j ∈ Set.Icc 0 q_max
theorem isStationaryPolicy_def (q_max : ℝ) (π : C → Fin m → ℝ) :
    IsStationaryPolicy q_max π = ∀ c j, π c j ∈ Set.Icc 0 q_max := rfl
@[simp, grind =] theorem isStationaryPolicy_iff {q_max : ℝ} {π : C → Fin m → ℝ} :
    IsStationaryPolicy q_max π ↔ ∀ c j, 0 ≤ π c j ∧ π c j ≤ q_max := Iff.rfl
theorem isStationaryPolicy_iff_mem_compVecSet {q_max : ℝ} {π : C → Fin m → ℝ} :
    IsStationaryPolicy q_max π ↔ ∀ c, π c ∈ CompVecSet m q_max := Iff.rfl
theorem stationaryPolicySet_eq_pi (q_max : ℝ) :
    {π : C → Fin m → ℝ | IsStationaryPolicy q_max π} =
      Set.pi Set.univ (fun _ : C ↦ CompVecSet m q_max) :=
  Set.ext fun _ ↦ ⟨fun h c _ ↦ h c, fun h c ↦ h c trivial⟩
theorem convex_stationaryPolicySet (q_max : ℝ) :
    Convex ℝ {π : C → Fin m → ℝ | IsStationaryPolicy q_max π} :=
  stationaryPolicySet_eq_pi q_max ▸ convex_pi fun _ _ ↦ convex_compVecSet m q_max
theorem isCompact_stationaryPolicySet (q_max : ℝ) :
    IsCompact {π : C → Fin m → ℝ | IsStationaryPolicy q_max π} :=
  stationaryPolicySet_eq_pi q_max ▸ isCompact_univ_pi fun _ ↦ isCompact_compVecSet m q_max
theorem stationaryPolicySet_nonempty {q_max : ℝ} (hq : 0 ≤ q_max) :
    {π : C → Fin m → ℝ | IsStationaryPolicy q_max π}.Nonempty := ⟨0, fun _ _ ↦ ⟨le_rfl, hq⟩⟩

/-- Cumulative wall-clock duration over `r` communication rounds with variable local steps. -/
def wallClockTime (d_dur : ℕ → (Fin m → ℝ) → C → ℝ) (τ_seq : ℕ → ℕ)
    (q_seq : ℕ → Fin m → ℝ) (c_seq : ℕ → C) (r : ℕ) : ℝ :=
  ∑ k ∈ Finset.range r, d_dur (τ_seq k) (q_seq k) (c_seq k)
theorem wallClockTime_def (d_dur : ℕ → (Fin m → ℝ) → C → ℝ) (τ_seq : ℕ → ℕ)
    (q_seq : ℕ → Fin m → ℝ) (c_seq : ℕ → C) (r : ℕ) : wallClockTime d_dur τ_seq q_seq c_seq r =
      ∑ k ∈ Finset.range r, d_dur (τ_seq k) (q_seq k) (c_seq k) := rfl
@[simp, grind =] theorem wallClockTime_zero (d_dur : ℕ → (Fin m → ℝ) → C → ℝ) (τ_seq : ℕ → ℕ)
    (q_seq : ℕ → Fin m → ℝ) (c_seq : ℕ → C) : wallClockTime d_dur τ_seq q_seq c_seq 0 = 0 := by
  simp [wallClockTime_def]
@[simp, grind =] theorem wallClockTime_succ (d_dur : ℕ → (Fin m → ℝ) → C → ℝ) (τ_seq : ℕ → ℕ)
    (q_seq : ℕ → Fin m → ℝ) (c_seq : ℕ → C) (r : ℕ) :
    wallClockTime d_dur τ_seq q_seq c_seq (r + 1) =
      wallClockTime d_dur τ_seq q_seq c_seq r + d_dur (τ_seq r) (q_seq r) (c_seq r) :=
  Finset.sum_range_succ _ r

/-- Cumulative wall-clock duration over `r` rounds when per-round local computation `τ` is fixed. -/
def wallClockTimeFixed (d_dur : (Fin m → ℝ) → C → ℝ) (q_seq : ℕ → Fin m → ℝ)
    (c_seq : ℕ → C) (r : ℕ) : ℝ := ∑ k ∈ Finset.range r, d_dur (q_seq k) (c_seq k)
theorem wallClockTimeFixed_def (d_dur : (Fin m → ℝ) → C → ℝ) (q_seq : ℕ → Fin m → ℝ)
    (c_seq : ℕ → C) (r : ℕ) :
    wallClockTimeFixed d_dur q_seq c_seq r = ∑ k ∈ Finset.range r, d_dur (q_seq k) (c_seq k) := rfl
@[simp, grind =] theorem wallClockTimeFixed_zero (d_dur : (Fin m → ℝ) → C → ℝ)
    (q_seq : ℕ → Fin m → ℝ) (c_seq : ℕ → C) : wallClockTimeFixed d_dur q_seq c_seq 0 = 0 := by
  simp [wallClockTimeFixed_def]
@[simp, grind =] theorem wallClockTimeFixed_succ (d_dur : (Fin m → ℝ) → C → ℝ)
    (q_seq : ℕ → Fin m → ℝ) (c_seq : ℕ → C) (r : ℕ) :
    wallClockTimeFixed d_dur q_seq c_seq (r + 1) =
      wallClockTimeFixed d_dur q_seq c_seq r + d_dur (q_seq r) (c_seq r) :=
  Finset.sum_range_succ _ r
theorem wallClockTimeFixed_eq_wallClockTime (d_dur : (Fin m → ℝ) → C → ℝ) (τ_seq : ℕ → ℕ)
    (q_seq : ℕ → Fin m → ℝ) (c_seq : ℕ → C) (r : ℕ) :
    wallClockTimeFixed d_dur q_seq c_seq r = wallClockTime (fun _ ↦ d_dur) τ_seq q_seq c_seq r :=
  rfl
end PolicyAndWallClock

/-! ### 2. Monotone Client Norms, Coordinatewise Map `h_ε`, and Clamped Continuous Inverse -/

/-- A norm `N : (Fin m → ℝ) → ℝ` that is coordinatewise monotone on the nonnegative orthant. -/
structure MonotoneNorm (m : ℕ) (N : (Fin m → ℝ) → ℝ) : Prop where
  /-- Zero vector maps to zero. -/
  map_zero : N 0 = 0
  /-- Norm values are nonnegative. -/
  nonneg : ∀ x, 0 ≤ N x
  /-- Absolute homogeneity under scalar multiplication. -/
  smul : ∀ (c : ℝ) x, N (c • x) = |c| * N x
  /-- Subadditivity (triangle inequality). -/
  triangle : ∀ x y, N (x + y) ≤ N x + N y
  /-- Definiteness (`N x = 0 → x = 0`). -/
  eq_zero : ∀ x, N x = 0 → x = 0
  /-- Coordinatewise monotonicity on the nonnegative orthant. -/
  mono_nonneg : ∀ x y, (∀ j, 0 ≤ x j) → (∀ j, x j ≤ y j) → N x ≤ N y

namespace MonotoneNorm
variable {m : ℕ} {N : (Fin m → ℝ) → ℝ}

theorem pos_of_ne_zero (hN : MonotoneNorm m N) {x : Fin m → ℝ} (hx : x ≠ 0) : 0 < N x :=
  lt_of_le_of_ne (hN.nonneg x) fun h0 ↦ hx (hN.eq_zero x h0.symm)
theorem neg (hN : MonotoneNorm m N) (x : Fin m → ℝ) : N (-x) = N x := by simpa using hN.smul (-1) x
theorem abs_sub_le (hN : MonotoneNorm m N) (x y : Fin m → ℝ) : |N x - N y| ≤ N (x - y) := by
  refine abs_sub_le_iff.mpr ⟨?_, ?_⟩
  · have h := hN.triangle (x - y) y; rw [sub_add_cancel] at h; linarith
  · have h := hN.triangle (y - x) x
    rw [sub_add_cancel, show y - x = -(x - y) by abel, hN.neg] at h; linarith
theorem convexOn_univ (hN : MonotoneNorm m N) : ConvexOn ℝ Set.univ N :=
  ⟨convex_univ, fun _ _ _ _ a b ha hb _ ↦ (hN.triangle _ _).trans_eq
    (by rw [hN.smul, hN.smul, abs_of_nonneg ha, abs_of_nonneg hb, smul_eq_mul, smul_eq_mul])⟩
theorem sum_le (hN : MonotoneNorm m N) {ι : Type*} (s : Finset ι) (g : ι → Fin m → ℝ) :
    N (∑ i ∈ s, g i) ≤ ∑ i ∈ s, N (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hN.map_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]; linarith [hN.triangle (g a) (∑ i ∈ s, g i)]
theorem le_sum_single_mul_norm (hN : MonotoneNorm m N) (x : Fin m → ℝ) :
    N x ≤ (∑ j : Fin m, N (Pi.single j 1)) * ‖x‖ := by
  have hx : x = ∑ j : Fin m, x j • Pi.single j (1 : ℝ) := by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  calc N x ≤ ∑ j : Fin m, N (x j • Pi.single j (1 : ℝ)) := congrArg N hx ▸ hN.sum_le _ _
    _ = ∑ j : Fin m, |x j| * N (Pi.single j 1) := Finset.sum_congr rfl fun j _ ↦ hN.smul (x j) _
    _ ≤ ∑ j : Fin m, ‖x‖ * N (Pi.single j 1) := Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_right (Real.norm_eq_abs (x j) ▸ norm_le_pi_norm x j) (hN.nonneg _)
    _ = (∑ j : Fin m, N (Pi.single j 1)) * ‖x‖ := by rw [← Finset.mul_sum, mul_comm]
theorem lipschitzWith (hN : MonotoneNorm m N) :
    LipschitzWith (Real.toNNReal (∑ j : Fin m, N (Pi.single j 1))) N := by
  have hC : 0 ≤ ∑ j : Fin m, N (Pi.single j 1) := Finset.sum_nonneg fun _ _ ↦ hN.nonneg _
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ hC]
  exact (hN.abs_sub_le x y).trans (hN.le_sum_single_mul_norm (x - y))
theorem continuous (hN : MonotoneNorm m N) : Continuous N := hN.lipschitzWith.continuous
theorem ones_pos (hN : MonotoneNorm m N) (hm : 0 < m) : 0 < N (fun _ ↦ 1) :=
  hN.pos_of_ne_zero fun h0 ↦ by have h1 := congrFun h0 ⟨0, hm⟩; norm_num at h1
theorem const_eq (hN : MonotoneNorm m N) (c : ℝ) : N (fun _ ↦ c) = |c| * N (fun _ ↦ 1) := by
  rw [show (fun _ : Fin m ↦ c) = c • (fun _ : Fin m ↦ (1 : ℝ)) by ext; simp, hN.smul]
end MonotoneNorm

/-- Standard Euclidean `ℓ₂` client norm on `Fin m → ℝ`. -/
def euclideanClientNorm (m : ℕ) (x : Fin m → ℝ) : ℝ :=
  ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin m))‖
theorem euclideanClientNorm_def (m : ℕ) (x : Fin m → ℝ) :
    euclideanClientNorm m x = ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin m))‖ := rfl
@[simp, grind =] theorem euclideanClientNorm_zero (m : ℕ) : euclideanClientNorm m 0 = 0 := by
  simp [euclideanClientNorm_def]
theorem euclideanClientNorm_eq_sqrt_sum (m : ℕ) (x : Fin m → ℝ) :
    euclideanClientNorm m x = Real.sqrt (∑ j : Fin m, (x j) ^ 2) :=
  (PiLp.norm_eq_of_L2 _).trans <|
    congrArg Real.sqrt (Finset.sum_congr rfl fun _ _ ↦ by simp [Real.norm_eq_abs, sq_abs])
theorem monotoneNorm_euclideanClientNorm (m : ℕ) : MonotoneNorm m (euclideanClientNorm m) :=
  ⟨euclideanClientNorm_zero m, fun _ ↦ norm_nonneg _, fun c x ↦ by
      change ‖c • (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin m))‖ = _
      rw [norm_smul, Real.norm_eq_abs, euclideanClientNorm_def],
    fun x y ↦ norm_add_le (WithLp.toLp 2 x) (WithLp.toLp 2 y),
    fun _ hx ↦ (WithLp.toLp_eq_zero 2).mp (norm_eq_zero.mp hx),
    fun x y hx hxy ↦ by
      rw [euclideanClientNorm_eq_sqrt_sum, euclideanClientNorm_eq_sqrt_sum]
      exact Real.sqrt_le_sqrt (Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ (hx j) (hxy j) 2)⟩

/-- Root-mean-square client norm `√((1 / m) * ∑ j, (x j)^2)` on `Fin m → ℝ`. -/
def rmsClientNorm (m : ℕ) (x : Fin m → ℝ) : ℝ := Real.sqrt ((1 / (m : ℝ)) * ∑ j : Fin m, (x j) ^ 2)
theorem rmsClientNorm_def (m : ℕ) (x : Fin m → ℝ) :
    rmsClientNorm m x = Real.sqrt ((1 / (m : ℝ)) * ∑ j : Fin m, (x j) ^ 2) := rfl
@[simp, grind =] theorem rmsClientNorm_zero (m : ℕ) : rmsClientNorm m 0 = 0 := by
  simp [rmsClientNorm_def]
theorem rmsClientNorm_eq_div_sqrt (m : ℕ) (x : Fin m → ℝ) :
    rmsClientNorm m x = (1 / Real.sqrt (m : ℝ)) * euclideanClientNorm m x := by
  rw [rmsClientNorm_def, euclideanClientNorm_eq_sqrt_sum,
    Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 1 / (m : ℝ)), Real.sqrt_div zero_le_one, Real.sqrt_one]
theorem monotoneNorm_rmsClientNorm (m : ℕ) : MonotoneNorm m (rmsClientNorm m) :=
  ⟨rmsClientNorm_zero m, fun _ ↦ Real.sqrt_nonneg _,
    fun c x ↦ by rw [rmsClientNorm_eq_div_sqrt, rmsClientNorm_eq_div_sqrt,
      (monotoneNorm_euclideanClientNorm m).smul]; ring,
    fun x y ↦ by
      rw [rmsClientNorm_eq_div_sqrt, rmsClientNorm_eq_div_sqrt, rmsClientNorm_eq_div_sqrt,
        ← mul_add]
      exact mul_le_mul_of_nonneg_left ((monotoneNorm_euclideanClientNorm m).triangle x y)
        (by positivity),
    fun x hx ↦ by
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · ext j; exact j.elim0
      · rw [rmsClientNorm_eq_div_sqrt, mul_eq_zero] at hx
        exact (monotoneNorm_euclideanClientNorm m).eq_zero x
          (hx.resolve_left (one_div_ne_zero (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm)).ne')),
    fun x y hx hxy ↦ by
      rw [rmsClientNorm_eq_div_sqrt, rmsClientNorm_eq_div_sqrt]
      exact mul_le_mul_of_nonneg_left
        ((monotoneNorm_euclideanClientNorm m).mono_nonneg x y hx hxy) (by positivity)⟩
@[simp] theorem rmsClientNorm_const {m : ℕ} (hm : 0 < m) (c : ℝ) :
    rmsClientNorm m (fun _ ↦ c) = |c| := by
  rw [rmsClientNorm_def]; simp [(Nat.cast_pos.mpr hm : (0 : ℝ) < m).ne', Real.sqrt_sq_eq_abs]
theorem rmsClientNorm_sqrt_add_one {m : ℕ} (hm : 0 < m) {q : Fin m → ℝ}
    (hq : ∀ j, 0 ≤ q j + 1) :
    rmsClientNorm m (fun j ↦ Real.sqrt (q j + 1)) = Real.sqrt (avgNormVariance q + 1) := by
  have hm_ne : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr hm).ne'
  rw [rmsClientNorm_def, avgNormVariance_apply]
  congr 1
  have hsum : ∑ j : Fin m, Real.sqrt (q j + 1) ^ 2 = (∑ j : Fin m, q j) + (m : ℝ) := by
    calc ∑ j : Fin m, Real.sqrt (q j + 1) ^ 2
        = ∑ j : Fin m, (q j + 1) := Finset.sum_congr rfl fun j _ ↦ Real.sq_sqrt (hq j)
      _ = (∑ j : Fin m, q j) + (m : ℝ) := by simp [Finset.sum_add_distrib]
  rw [hsum, mul_add, one_div_mul_cancel hm_ne]

/-- Elementwise application of a scalar map `h : ℝ → ℝ` to a client vector `q : Fin m → ℝ`. -/
def vecMap {m : ℕ} (h : ℝ → ℝ) (q : Fin m → ℝ) : Fin m → ℝ := fun j ↦ h (q j)
theorem vecMap_def {m : ℕ} (h : ℝ → ℝ) (q : Fin m → ℝ) : vecMap h q = fun j ↦ h (q j) := rfl
@[simp, grind =] theorem vecMap_apply {m : ℕ} (h : ℝ → ℝ) (q : Fin m → ℝ) (j : Fin m) :
    vecMap h q j = h (q j) := rfl

/-- Clamped scalar inverse of `h` on `[h 0, h q_max]` taking values in `[0, q_max]`. -/
def scalarInv (q_max : ℝ) (h : ℝ → ℝ) (y : ℝ) : ℝ :=
  if y ≤ h 0 then 0 else if h q_max ≤ y then q_max else sInf {x ∈ Set.Icc 0 q_max | y ≤ h x}
theorem scalarInv_def (q_max : ℝ) (h : ℝ → ℝ) (y : ℝ) : scalarInv q_max h y =
    if y ≤ h 0 then 0 else if h q_max ≤ y then q_max else sInf {x ∈ Set.Icc 0 q_max | y ≤ h x} :=
  rfl

section ScalarInvProps
variable {q_max : ℝ} {h : ℝ → ℝ}

theorem scalarInv_of_le_left {y : ℝ} (hy : y ≤ h 0) : scalarInv q_max h y = 0 := by
  simp [scalarInv_def, hy]
theorem scalarInv_of_ge_right (hq : 0 ≤ q_max) (h_mono : StrictMonoOn h (Set.Icc 0 q_max))
    {y : ℝ} (hy : h q_max ≤ y) : scalarInv q_max h y = q_max := by
  by_cases hy0 : y ≤ h 0
  · rw [scalarInv_of_le_left hy0, h_mono.injOn ⟨hq, le_rfl⟩ ⟨le_rfl, hq⟩
      (le_antisymm (hy.trans hy0) (h_mono.monotoneOn ⟨le_rfl, hq⟩ ⟨hq, le_rfl⟩ hq))]
  · simp [scalarInv_def, hy0, hy]
theorem scalarInv_apply_self (hq : 0 ≤ q_max) (h_mono : StrictMonoOn h (Set.Icc 0 q_max))
    {x : ℝ} (hx : x ∈ Set.Icc 0 q_max) : scalarInv q_max h (h x) = x := by
  have h0_mem : (0 : ℝ) ∈ Set.Icc 0 q_max := ⟨le_rfl, hq⟩
  have hq_mem : q_max ∈ Set.Icc 0 q_max := ⟨hq, le_rfl⟩
  by_cases hx0 : h x ≤ h 0
  · rw [scalarInv_of_le_left hx0,
      h_mono.injOn hx h0_mem (le_antisymm hx0 (h_mono.monotoneOn h0_mem hx hx.1))]
  · by_cases hxq : h q_max ≤ h x
    · rw [scalarInv_of_ge_right hq h_mono hxq,
        h_mono.injOn hx hq_mem (le_antisymm (h_mono.monotoneOn hx hq_mem hx.2) hxq)]
    · simp only [scalarInv_def, hx0, hxq, ↓reduceIte]
      rw [show {z ∈ Set.Icc 0 q_max | h x ≤ h z} = Set.Icc x q_max from Set.ext fun z ↦
        ⟨fun ⟨hz, hxz⟩ ↦ ⟨(h_mono.le_iff_le hx hz).mp hxz, hz.2⟩,
         fun ⟨hxz, hzq⟩ ↦ ⟨⟨hx.1.trans hxz, hzq⟩, h_mono.monotoneOn hx ⟨hx.1.trans hxz, hzq⟩ hxz⟩⟩]
      exact csInf_Icc hx.2
theorem apply_scalarInv_self (hq : 0 ≤ q_max) (h_cont : ContinuousOn h (Set.Icc 0 q_max))
    (h_mono : StrictMonoOn h (Set.Icc 0 q_max)) {y : ℝ} (hy : y ∈ Set.Icc (h 0) (h q_max)) :
    h (scalarInv q_max h y) = y := by
  obtain ⟨x, hx, rfl⟩ := intermediate_value_Icc hq h_cont hy
  rw [scalarInv_apply_self hq h_mono hx]
theorem scalarInv_mem_Icc (hq : 0 ≤ q_max) (h_cont : ContinuousOn h (Set.Icc 0 q_max))
    (h_mono : StrictMonoOn h (Set.Icc 0 q_max)) (y : ℝ) :
    scalarInv q_max h y ∈ Set.Icc 0 q_max := by
  by_cases hy0 : y ≤ h 0
  · rw [scalarInv_of_le_left hy0]; exact ⟨le_rfl, hq⟩
  · by_cases hyq : h q_max ≤ y
    · rw [scalarInv_of_ge_right hq h_mono hyq]; exact ⟨hq, le_rfl⟩
    · push Not at hy0 hyq; obtain ⟨x, hx, rfl⟩ := intermediate_value_Icc hq h_cont ⟨hy0.le, hyq.le⟩
      rwa [scalarInv_apply_self hq h_mono hx]
theorem strictMonoOn_scalarInv (hq : 0 ≤ q_max) (h_cont : ContinuousOn h (Set.Icc 0 q_max))
    (h_mono : StrictMonoOn h (Set.Icc 0 q_max)) :
    StrictMonoOn (scalarInv q_max h) (Set.Icc (h 0) (h q_max)) := fun _ hy₁ _ hy₂ hlt ↦ by
  obtain ⟨x₁, hx₁, rfl⟩ := intermediate_value_Icc hq h_cont hy₁
  obtain ⟨x₂, hx₂, rfl⟩ := intermediate_value_Icc hq h_cont hy₂
  rw [scalarInv_apply_self hq h_mono hx₁, scalarInv_apply_self hq h_mono hx₂]
  by_contra! hge; exact not_le_of_gt hlt (h_mono.monotoneOn hx₂ hx₁ hge)
private lemma scalarInv_clamp_eq (hq : 0 ≤ q_max) (h_mono : StrictMonoOn h (Set.Icc 0 q_max))
    (y : ℝ) : scalarInv q_max h (max (h 0) (min (h q_max) y)) = scalarInv q_max h y := by
  have h0q : h 0 ≤ h q_max := h_mono.monotoneOn ⟨le_rfl, hq⟩ ⟨hq, le_rfl⟩ hq
  by_cases hy0 : y ≤ h 0
  · rw [min_eq_right (hy0.trans h0q), max_eq_left hy0, scalarInv_of_le_left le_rfl,
      scalarInv_of_le_left hy0]
  · push Not at hy0; by_cases hyq : h q_max ≤ y
    · rw [min_eq_left hyq, max_eq_right h0q, scalarInv_of_ge_right hq h_mono le_rfl,
        scalarInv_of_ge_right hq h_mono hyq]
    · push Not at hyq; rw [min_eq_right hyq.le, max_eq_right hy0.le]
theorem monotone_scalarInv (hq : 0 ≤ q_max) (h_cont : ContinuousOn h (Set.Icc 0 q_max))
    (h_mono : StrictMonoOn h (Set.Icc 0 q_max)) : Monotone (scalarInv q_max h) := fun y₁ y₂ hy ↦ by
  have h0q : h 0 ≤ h q_max := h_mono.monotoneOn ⟨le_rfl, hq⟩ ⟨hq, le_rfl⟩ hq
  rw [← scalarInv_clamp_eq hq h_mono y₁, ← scalarInv_clamp_eq hq h_mono y₂]
  exact (strictMonoOn_scalarInv hq h_cont h_mono).monotoneOn
    ⟨le_max_left _ _, max_le h0q (min_le_left _ _)⟩
    ⟨le_max_left _ _, max_le h0q (min_le_left _ _)⟩ (max_le_max_left _ (min_le_min_left _ hy))
theorem continuous_scalarInv (hq : 0 ≤ q_max) (h_cont : ContinuousOn h (Set.Icc 0 q_max))
    (h_mono : StrictMonoOn h (Set.Icc 0 q_max)) : Continuous (scalarInv q_max h) := by
  have h0q : h 0 ≤ h q_max := h_mono.monotoneOn ⟨le_rfl, hq⟩ ⟨hq, le_rfl⟩ hq
  let A := Set.Icc (0 : ℝ) q_max; let B := Set.Icc (h 0) (h q_max)
  have hmaps : MapsTo h A B := fun x hx ↦
    ⟨h_mono.monotoneOn ⟨le_rfl, hq⟩ hx hx.1, h_mono.monotoneOn hx ⟨hq, le_rfl⟩ hx.2⟩
  let e : A ≃ B := ⟨fun x ↦ ⟨h x.1, hmaps x.2⟩,
    fun y ↦ ⟨scalarInv q_max h y.1, scalarInv_mem_Icc hq h_cont h_mono y.1⟩,
    fun x ↦ Subtype.ext (scalarInv_apply_self hq h_mono x.2),
    fun y ↦ Subtype.ext (apply_scalarInv_self hq h_cont h_mono y.2)⟩
  have he_cont : Continuous e :=
    (h_cont.comp_continuous continuous_subtype_val Subtype.prop).subtype_mk fun x ↦ hmaps x.2
  have : CompactSpace A := isCompact_iff_compactSpace.mp isCompact_Icc
  let homeo : A ≃ₜ B := he_cont.homeoOfEquivCompactToT2
  have hclamp_cont : Continuous (fun y : ℝ ↦ (⟨max (h 0) (min (h q_max) y),
      ⟨le_max_left _ _, max_le h0q (min_le_left _ _)⟩⟩ : B)) :=
    (continuous_const.max (continuous_const.min continuous_id)).subtype_mk _
  exact (continuous_subtype_val.comp (homeo.symm.continuous.comp hclamp_cont)).congr
    (scalarInv_clamp_eq hq h_mono)
end ScalarInvProps

/-- Coordinatewise inverse map `vecInv q_max h r j = scalarInv q_max h (r j)`. -/
def vecInv {m : ℕ} (q_max : ℝ) (h : ℝ → ℝ) (r : Fin m → ℝ) : Fin m → ℝ :=
  fun j ↦ scalarInv q_max h (r j)
theorem vecInv_def {m : ℕ} (q_max : ℝ) (h : ℝ → ℝ) (r : Fin m → ℝ) :
    vecInv q_max h r = fun j ↦ scalarInv q_max h (r j) := rfl
@[simp, grind =] theorem vecInv_apply {m : ℕ} (q_max : ℝ) (h : ℝ → ℝ) (r : Fin m → ℝ)
    (j : Fin m) : vecInv q_max h r j = scalarInv q_max h (r j) := rfl

/-- Minimum single-round transformed norm `N (fun _ ↦ h 0)`. -/
def rMin {m : ℕ} (N : (Fin m → ℝ) → ℝ) (h : ℝ → ℝ) : ℝ := N (fun _ ↦ h 0)
theorem rMin_def {m : ℕ} (N : (Fin m → ℝ) → ℝ) (h : ℝ → ℝ) : rMin N h = N (fun _ ↦ h 0) := rfl

/-- Maximum single-round transformed norm `N (fun _ ↦ h q_max)`. -/
def rMax {m : ℕ} (N : (Fin m → ℝ) → ℝ) (h : ℝ → ℝ) (q_max : ℝ) : ℝ := N (fun _ ↦ h q_max)
theorem rMax_def {m : ℕ} (N : (Fin m → ℝ) → ℝ) (h : ℝ → ℝ) (q_max : ℝ) :
    rMax N h q_max = N (fun _ ↦ h q_max) := rfl

/-- Transformed client-vector domain `[h 0, h q_max]^m`. -/
def RVecSet (m : ℕ) (h : ℝ → ℝ) (q_max : ℝ) : Set (Fin m → ℝ) :=
  {r | ∀ j : Fin m, r j ∈ Set.Icc (h 0) (h q_max)}
theorem rVecSet_def (m : ℕ) (h : ℝ → ℝ) (q_max : ℝ) :
    RVecSet m h q_max = {r | ∀ j : Fin m, r j ∈ Set.Icc (h 0) (h q_max)} := rfl
@[simp, grind =] theorem mem_rVecSet_iff {m : ℕ} {h : ℝ → ℝ} {q_max : ℝ} {r : Fin m → ℝ} :
    r ∈ RVecSet m h q_max ↔ ∀ j : Fin m, h 0 ≤ r j ∧ r j ≤ h q_max := Iff.rfl
theorem rVecSet_eq_pi (m : ℕ) (h : ℝ → ℝ) (q_max : ℝ) :
    RVecSet m h q_max = Set.pi Set.univ (fun _ : Fin m ↦ Set.Icc (h 0) (h q_max)) :=
  Set.ext fun _ ↦ ⟨fun hr j _ ↦ hr j, fun hr j ↦ hr j trivial⟩
theorem convex_rVecSet (m : ℕ) (h : ℝ → ℝ) (q_max : ℝ) : Convex ℝ (RVecSet m h q_max) :=
  rVecSet_eq_pi m h q_max ▸ convex_pi fun _ _ ↦ convex_Icc _ _
theorem isCompact_rVecSet (m : ℕ) (h : ℝ → ℝ) (q_max : ℝ) : IsCompact (RVecSet m h q_max) :=
  rVecSet_eq_pi m h q_max ▸ isCompact_univ_pi fun _ ↦ isCompact_Icc

/-- Transformed stationary policy box `[h 0, h q_max]^{C × m}`. -/
def RPolicyBox (C : Type*) (m : ℕ) (h : ℝ → ℝ) (q_max : ℝ) : Set (C → Fin m → ℝ) :=
  {r | ∀ c j, r c j ∈ Set.Icc (h 0) (h q_max)}
theorem rPolicyBox_def (C : Type*) (m : ℕ) (h : ℝ → ℝ) (q_max : ℝ) :
    RPolicyBox C m h q_max = {r | ∀ c j, r c j ∈ Set.Icc (h 0) (h q_max)} := rfl
@[simp, grind =] theorem mem_rPolicyBox_iff {C : Type*} {m : ℕ} {h : ℝ → ℝ} {q_max : ℝ}
    {r : C → Fin m → ℝ} :
    r ∈ RPolicyBox C m h q_max ↔ ∀ c j, h 0 ≤ r c j ∧ r c j ≤ h q_max := Iff.rfl
theorem rPolicyBox_eq_pi (C : Type*) (m : ℕ) (h : ℝ → ℝ) (q_max : ℝ) :
    RPolicyBox C m h q_max =
      Set.pi Set.univ (fun _ : C ↦ Set.pi Set.univ (fun _ : Fin m ↦ Set.Icc (h 0) (h q_max))) :=
  Set.ext fun _ ↦ ⟨fun hr c _ j _ ↦ hr c j, fun hr c j ↦ hr c trivial j trivial⟩
theorem convex_rPolicyBox (C : Type*) (m : ℕ) (h : ℝ → ℝ) (q_max : ℝ) :
    Convex ℝ (RPolicyBox C m h q_max) :=
  rPolicyBox_eq_pi C m h q_max ▸ convex_pi fun _ _ ↦ convex_pi fun _ _ ↦ convex_Icc _ _
theorem isCompact_rPolicyBox (C : Type*) (m : ℕ) (h : ℝ → ℝ) (q_max : ℝ) :
    IsCompact (RPolicyBox C m h q_max) :=
  rPolicyBox_eq_pi C m h q_max ▸ isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
theorem uniqueDiffOn_rPolicyBox (C : Type*) (m : ℕ) {h : ℝ → ℝ} {q_max : ℝ}
    (hlt : h 0 < h q_max) : UniqueDiffOn ℝ (RPolicyBox C m h q_max) :=
  rPolicyBox_eq_pi C m h q_max ▸ UniqueDiffOn.pi fun _ _ ↦ UniqueDiffOn.pi fun _ _ ↦
    uniqueDiffOn_Icc hlt

/-! ### 3. Standing Assumptions (Assumptions 1–5) and Stopping-Round / Proxy Calculus -/

/-- Sufficient-statistic stopping assumption on `m`, `q_max`, monotone norm `N`, and map `h`. -/
structure ErrorSuffStatAssump (m : ℕ) (q_max : ℝ) (N : (Fin m → ℝ) → ℝ) (h : ℝ → ℝ) : Prop where
  /-- Strictly positive client count. -/
  hm : 0 < m
  /-- Strictly positive maximum compression parameter. -/
  hq_max : 0 < q_max
  /-- Coordinatewise monotone norm on `Fin m → ℝ`. -/
  hN : MonotoneNorm m N
  /-- Strict positivity of `h` at zero compression. -/
  h_pos : 0 < h 0
  /-- Continuity of `h` on `[0, q_max]`. -/
  h_cont : ContinuousOn h (Set.Icc 0 q_max)
  /-- Strict monotonicity of `h` on `[0, q_max]`. -/
  h_mono : StrictMonoOn h (Set.Icc 0 q_max)

/-- Stopping criterion at round `r ≥ 1`: `(∑_{k < r} N (vecMap h (q_seq k))) / r < r`. -/
def HasConvergedByRound {m : ℕ} (N : (Fin m → ℝ) → ℝ) (h : ℝ → ℝ)
    (q_seq : ℕ → Fin m → ℝ) (r : ℕ) : Prop :=
  1 ≤ r ∧ (∑ k ∈ Finset.range r, N (vecMap h (q_seq k))) / (r : ℝ) < (r : ℝ)
theorem hasConvergedByRound_def {m : ℕ} (N : (Fin m → ℝ) → ℝ) (h : ℝ → ℝ)
    (q_seq : ℕ → Fin m → ℝ) (r : ℕ) :
    HasConvergedByRound N h q_seq r =
      (1 ≤ r ∧ (∑ k ∈ Finset.range r, N (vecMap h (q_seq k))) / (r : ℝ) < (r : ℝ)) := rfl
@[simp, grind =] theorem hasConvergedByRound_iff {m : ℕ} {N : (Fin m → ℝ) → ℝ} {h : ℝ → ℝ}
    {q_seq : ℕ → Fin m → ℝ} {r : ℕ} :
    HasConvergedByRound N h q_seq r ↔
      1 ≤ r ∧ (∑ k ∈ Finset.range r, N (vecMap h (q_seq k))) / (r : ℝ) < (r : ℝ) := Iff.rfl

/-- Minimum round `sInf {r : ℕ | HasConvergedByRound N h q_seq r}` reaching target tolerance. -/
def minConvRound {m : ℕ} (N : (Fin m → ℝ) → ℝ) (h : ℝ → ℝ) (q_seq : ℕ → Fin m → ℝ) : ℕ :=
  sInf {r : ℕ | HasConvergedByRound N h q_seq r}
theorem minConvRound_def {m : ℕ} (N : (Fin m → ℝ) → ℝ) (h : ℝ → ℝ) (q_seq : ℕ → Fin m → ℝ) :
    minConvRound N h q_seq = sInf {r : ℕ | HasConvergedByRound N h q_seq r} := rfl
theorem le_avg_of_lt_minConvRound {m : ℕ} {N : (Fin m → ℝ) → ℝ} {h : ℝ → ℝ}
    {q_seq : ℕ → Fin m → ℝ} {r : ℕ} (hr1 : 1 ≤ r) (hr : r < minConvRound N h q_seq) :
    (r : ℝ) ≤ (∑ k ∈ Finset.range r, N (vecMap h (q_seq k))) / (r : ℝ) := by
  by_contra! hlt; exact not_le_of_gt hr (Nat.sInf_le ⟨hr1, hlt⟩)

namespace ErrorSuffStatAssump
variable {m : ℕ} {q_max : ℝ} {N : (Fin m → ℝ) → ℝ} {h : ℝ → ℝ}

theorem h_zero_lt_h_q_max (hass : ErrorSuffStatAssump m q_max N h) : h 0 < h q_max :=
  hass.h_mono ⟨le_rfl, hass.hq_max.le⟩ ⟨hass.hq_max.le, le_rfl⟩ hass.hq_max
theorem h_q_max_pos (hass : ErrorSuffStatAssump m q_max N h) : 0 < h q_max :=
  hass.h_pos.trans hass.h_zero_lt_h_q_max
theorem continuous_vecInv (hass : ErrorSuffStatAssump m q_max N h) :
    Continuous (vecInv (m := m) q_max h) :=
  continuous_pi fun j ↦
    (continuous_scalarInv hass.hq_max.le hass.h_cont hass.h_mono).comp (continuous_apply j)
theorem vecInv_mem_compVecSet (hass : ErrorSuffStatAssump m q_max N h) (r : Fin m → ℝ) :
    vecInv q_max h r ∈ CompVecSet m q_max :=
  fun j ↦ scalarInv_mem_Icc hass.hq_max.le hass.h_cont hass.h_mono (r j)
theorem vecInv_vecMap (hass : ErrorSuffStatAssump m q_max N h) {q : Fin m → ℝ}
    (hq : q ∈ CompVecSet m q_max) : vecInv q_max h (vecMap h q) = q := by
  ext j; exact scalarInv_apply_self hass.hq_max.le hass.h_mono (hq j)
theorem vecMap_vecInv (hass : ErrorSuffStatAssump m q_max N h) {r : Fin m → ℝ}
    (hr : r ∈ RVecSet m h q_max) : vecMap h (vecInv q_max h r) = r := by
  ext j; exact apply_scalarInv_self hass.hq_max.le hass.h_cont hass.h_mono (hr j)
theorem vecMap_mem_rVecSet (hass : ErrorSuffStatAssump m q_max N h) {q : Fin m → ℝ}
    (hq : q ∈ CompVecSet m q_max) : vecMap h q ∈ RVecSet m h q_max := fun j ↦
  ⟨hass.h_mono.monotoneOn ⟨le_rfl, hass.hq_max.le⟩ (hq j) (hq j).1,
   hass.h_mono.monotoneOn (hq j) ⟨hass.hq_max.le, le_rfl⟩ (hq j).2⟩
theorem rMin_pos (hass : ErrorSuffStatAssump m q_max N h) : 0 < rMin N h := by
  rw [rMin_def, hass.hN.const_eq (h 0), abs_of_pos hass.h_pos]
  exact mul_pos hass.h_pos (hass.hN.ones_pos hass.hm)
theorem rMin_lt_rMax (hass : ErrorSuffStatAssump m q_max N h) : rMin N h < rMax N h q_max := by
  rw [rMin_def, rMax_def, hass.hN.const_eq (h 0), hass.hN.const_eq (h q_max),
    abs_of_pos hass.h_pos, abs_of_pos hass.h_q_max_pos]
  exact mul_lt_mul_of_pos_right hass.h_zero_lt_h_q_max (hass.hN.ones_pos hass.hm)
theorem rMax_pos (hass : ErrorSuffStatAssump m q_max N h) : 0 < rMax N h q_max :=
  hass.rMin_pos.trans hass.rMin_lt_rMax
theorem norm_vecMap_mem_Icc (hass : ErrorSuffStatAssump m q_max N h) {q : Fin m → ℝ}
    (hq : q ∈ CompVecSet m q_max) : N (vecMap h q) ∈ Set.Icc (rMin N h) (rMax N h q_max) := by
  have hr := hass.vecMap_mem_rVecSet hq
  exact ⟨hass.hN.mono_nonneg _ _ (fun _ ↦ hass.h_pos.le) (fun j ↦ (hr j).1),
    hass.hN.mono_nonneg _ _ (fun j ↦ hass.h_pos.le.trans (hr j).1) (fun j ↦ (hr j).2)⟩
theorem hasConvergedByRound_floor_rMax_add_one (hass : ErrorSuffStatAssump m q_max N h)
    {q_seq : ℕ → Fin m → ℝ} (hq : ∀ k < ⌊rMax N h q_max⌋₊ + 1, q_seq k ∈ CompVecSet m q_max) :
    HasConvergedByRound N h q_seq (⌊rMax N h q_max⌋₊ + 1) := by
  set R₀ : ℕ := ⌊rMax N h q_max⌋₊ + 1
  have hR1 : 1 ≤ R₀ := Nat.succ_le_succ (Nat.zero_le _)
  have hR_pos : (0 : ℝ) < (R₀ : ℝ) := Nat.cast_pos.mpr hR1
  have hsum : ∑ k ∈ Finset.range R₀, N (vecMap h (q_seq k)) ≤ (R₀ : ℝ) * rMax N h q_max :=
    (Finset.sum_le_sum fun k hk ↦
      (hass.norm_vecMap_mem_Icc (hq k (Finset.mem_range.mp hk))).2).trans_eq (by simp)
  exact ⟨hR1, ((div_le_div_of_nonneg_right hsum hR_pos.le).trans_eq
    (mul_div_cancel_left₀ _ hR_pos.ne')).trans_lt (by exact_mod_cast Nat.lt_floor_add_one _)⟩
theorem hasConvergedByRound_minConvRound (hass : ErrorSuffStatAssump m q_max N h)
    {q_seq : ℕ → Fin m → ℝ} (hq : ∀ k, q_seq k ∈ CompVecSet m q_max) :
    HasConvergedByRound N h q_seq (minConvRound N h q_seq) :=
  Nat.sInf_mem (s := {r : ℕ | HasConvergedByRound N h q_seq r})
    ⟨⌊rMax N h q_max⌋₊ + 1, hass.hasConvergedByRound_floor_rMax_add_one fun k _ ↦ hq k⟩
theorem one_le_minConvRound (hass : ErrorSuffStatAssump m q_max N h)
    {q_seq : ℕ → Fin m → ℝ} (hq : ∀ k, q_seq k ∈ CompVecSet m q_max) :
    1 ≤ minConvRound N h q_seq := (hass.hasConvergedByRound_minConvRound hq).1
theorem rMin_lt_minConvRound (hass : ErrorSuffStatAssump m q_max N h)
    {q_seq : ℕ → Fin m → ℝ} (hq : ∀ k, q_seq k ∈ CompVecSet m q_max) :
    rMin N h < (minConvRound N h q_seq : ℝ) := by
  obtain ⟨hr1, hlt⟩ := hass.hasConvergedByRound_minConvRound hq
  set r := minConvRound N h q_seq
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr1
  have hlo : (r : ℝ) * rMin N h ≤ ∑ k ∈ Finset.range r, N (vecMap h (q_seq k)) := by
    rw [show (r : ℝ) * rMin N h = ∑ _k ∈ Finset.range r, rMin N h by simp]
    exact Finset.sum_le_sum fun k _ ↦ (hass.norm_vecMap_mem_Icc (hq k)).1
  exact ((mul_div_cancel_left₀ (rMin N h) hr_pos.ne').symm.trans_le
    (div_le_div_of_nonneg_right hlo hr_pos.le)).trans_lt hlt
theorem minConvRound_le_floor_rMax_add_one (hass : ErrorSuffStatAssump m q_max N h)
    {q_seq : ℕ → Fin m → ℝ} (hq : ∀ k, q_seq k ∈ CompVecSet m q_max) :
    minConvRound N h q_seq ≤ ⌊rMax N h q_max⌋₊ + 1 :=
  Nat.sInf_le (hass.hasConvergedByRound_floor_rMax_add_one fun k _ ↦ hq k)
theorem minConvRound_le_rMax_add_one (hass : ErrorSuffStatAssump m q_max N h)
    {q_seq : ℕ → Fin m → ℝ} (hq : ∀ k, q_seq k ∈ CompVecSet m q_max) :
    (minConvRound N h q_seq : ℝ) ≤ rMax N h q_max + 1 := by
  have h1 : (minConvRound N h q_seq : ℝ) ≤ ((⌊rMax N h q_max⌋₊ + 1 : ℕ) : ℝ) :=
    Nat.cast_le.mpr (hass.minConvRound_le_floor_rMax_add_one hq)
  push_cast at h1; linarith [Nat.floor_le hass.rMax_pos.le]
theorem minConvRound_congr_prefix (hass : ErrorSuffStatAssump m q_max N h)
    {q₁ q₂ : ℕ → Fin m → ℝ} (hq₁ : ∀ k, q₁ k ∈ CompVecSet m q_max)
    (heq : ∀ k ≤ ⌊rMax N h q_max⌋₊ + 1, q₁ k = q₂ k) :
    minConvRound N h q₁ = minConvRound N h q₂ := by
  set R₀ : ℕ := ⌊rMax N h q_max⌋₊ + 1
  have hiff : ∀ r ≤ R₀, HasConvergedByRound N h q₁ r ↔ HasConvergedByRound N h q₂ r := fun r hr ↦ by
    simp only [hasConvergedByRound_iff]; refine and_congr_right fun _ ↦ ?_
    rw [Finset.sum_congr rfl fun k hk ↦ by rw [heq k ((Finset.mem_range.mp hk).le.trans hr)]]
  have hR₁ := hass.hasConvergedByRound_floor_rMax_add_one fun k _ ↦ hq₁ k
  have hR₂ := (hiff R₀ le_rfl).mp hR₁
  have hm₁ := Nat.sInf_mem (s := {r | HasConvergedByRound N h q₁ r}) ⟨R₀, hR₁⟩
  have hm₂ := Nat.sInf_mem (s := {r | HasConvergedByRound N h q₂ r}) ⟨R₀, hR₂⟩
  exact le_antisymm (Nat.sInf_le ((hiff _ (Nat.sInf_le hR₂)).mpr hm₂))
    (Nat.sInf_le ((hiff _ (Nat.sInf_le hR₁)).mp hm₁))
end ErrorSuffStatAssump

/-- Wall-clock time `T_ε^π(ω)` under stationary policy `π` along network trajectory `ω`. -/
def policyWallClockTime {C : Type*} {m : ℕ} (N : (Fin m → ℝ) → ℝ) (h : ℝ → ℝ)
    (d_dur : (Fin m → ℝ) → C → ℝ) (π : C → Fin m → ℝ) (ω : ℕ → C) : ℝ :=
  wallClockTimeFixed d_dur (fun k ↦ π (ω k)) ω (minConvRound N h (fun k ↦ π (ω k)))
theorem policyWallClockTime_def {C : Type*} {m : ℕ} (N : (Fin m → ℝ) → ℝ) (h : ℝ → ℝ)
    (d_dur : (Fin m → ℝ) → C → ℝ) (π : C → Fin m → ℝ) (ω : ℕ → C) :
    policyWallClockTime N h d_dur π ω =
      wallClockTimeFixed d_dur (fun k ↦ π (ω k)) ω (minConvRound N h (fun k ↦ π (ω k))) := rfl
theorem policyWallClockTime_congr_prefix {C : Type*} {m : ℕ} {q_max : ℝ}
    {N : (Fin m → ℝ) → ℝ} {h : ℝ → ℝ} (hass : ErrorSuffStatAssump m q_max N h)
    (d_dur : (Fin m → ℝ) → C → ℝ) {π : C → Fin m → ℝ} (hπ : IsStationaryPolicy q_max π)
    {ω₁ ω₂ : ℕ → C} (heq : ∀ k ≤ ⌊rMax N h q_max⌋₊ + 1, ω₁ k = ω₂ k) :
    policyWallClockTime N h d_dur π ω₁ = policyWallClockTime N h d_dur π ω₂ := by
  have hr := hass.minConvRound_congr_prefix (fun k ↦ hπ (ω₁ k)) fun k hk ↦ congrArg π (heq k hk)
  have hle := hass.minConvRound_le_floor_rMax_add_one fun k ↦ hπ (ω₁ k)
  rw [policyWallClockTime_def, policyWallClockTime_def, ← hr, wallClockTimeFixed_def,
    wallClockTimeFixed_def]
  exact Finset.sum_congr rfl fun k hk ↦ by rw [heq k ((Finset.mem_range.mp hk).le.trans hle)]

/-- Polynomial asymptotic round-growth assumption `r_ε = Θ(1 / poly(ε))` on `(0, ε₀]`. -/
structure AsymptoticConvAssump (m : ℕ) (q_max : ℝ) (N : (Fin m → ℝ) → ℝ)
    (h_fam : ℝ → ℝ → ℝ) : Prop where
  /-- Polynomial lower and upper growth bounds on `rMin` and `rMax` for small `ε > 0`. -/
  exists_bounds : ∃ p₁ p₂ c₁ c₂ ε₀ : ℝ, 0 < p₁ ∧ 0 < p₂ ∧ 0 < c₁ ∧ 0 < c₂ ∧ 0 < ε₀ ∧
    ∀ ε ∈ Set.Ioc 0 ε₀, ErrorSuffStatAssump m q_max N (h_fam ε) ∧
      c₁ / ε ^ p₁ ≤ rMin N (h_fam ε) ∧ rMax N (h_fam ε) q_max ≤ c₂ / ε ^ p₂
@[simp, grind =] theorem asymptoticConvAssump_iff {m : ℕ} {q_max : ℝ} {N : (Fin m → ℝ) → ℝ}
    {h_fam : ℝ → ℝ → ℝ} :
    AsymptoticConvAssump m q_max N h_fam ↔
      ∃ p₁ p₂ c₁ c₂ ε₀ : ℝ, 0 < p₁ ∧ 0 < p₂ ∧ 0 < c₁ ∧ 0 < c₂ ∧ 0 < ε₀ ∧
        ∀ ε ∈ Set.Ioc 0 ε₀, ErrorSuffStatAssump m q_max N (h_fam ε) ∧
          c₁ / ε ^ p₁ ≤ rMin N (h_fam ε) ∧ rMax N (h_fam ε) q_max ≤ c₂ / ε ^ p₂ :=
  ⟨fun h ↦ h.exists_bounds, fun h ↦ ⟨h⟩⟩

/-- Uniform polynomial sandwich `c₁ / ε^{p₁} < r_ε ≤ c₂' / ε^{p₂}` on `minConvRound` for every
compression sequence in `[0, q_max]^m`. -/
theorem AsymptoticConvAssump.exists_minConvRound_sandwich {m : ℕ} {q_max : ℝ}
    {N : (Fin m → ℝ) → ℝ} {h_fam : ℝ → ℝ → ℝ} (hasymp : AsymptoticConvAssump m q_max N h_fam) :
    ∃ p₁ p₂ c₁ c₂' ε₁ : ℝ, 0 < p₁ ∧ 0 < p₂ ∧ 0 < c₁ ∧ 0 < c₂' ∧ 0 < ε₁ ∧
      ∀ ε ∈ Set.Ioc 0 ε₁, ErrorSuffStatAssump m q_max N (h_fam ε) ∧
        ∀ q_seq : ℕ → Fin m → ℝ, (∀ k, q_seq k ∈ CompVecSet m q_max) →
          c₁ / ε ^ p₁ < (minConvRound N (h_fam ε) q_seq : ℝ) ∧
            (minConvRound N (h_fam ε) q_seq : ℝ) ≤ c₂' / ε ^ p₂ := by
  obtain ⟨p₁, p₂, c₁, c₂, ε₀, hp₁, hp₂, hc₁, hc₂, hε₀, hb⟩ := hasymp.exists_bounds
  refine ⟨p₁, p₂, c₁, c₂ + 1, min ε₀ 1, hp₁, hp₂, hc₁, by positivity, lt_min hε₀ zero_lt_one,
    fun ε hε ↦ ?_⟩
  have hε_mem : ε ∈ Set.Ioc 0 ε₀ := ⟨hε.1, hε.2.trans (min_le_left _ _)⟩
  obtain ⟨hass, hlo, hhi⟩ := hb ε hε_mem
  refine ⟨hass, fun q_seq hq ↦ ⟨hlo.trans_lt (hass.rMin_lt_minConvRound hq), ?_⟩⟩
  have hε1 : ε ^ p₂ ≤ 1 := Real.rpow_le_one hε.1.le (hε.2.trans (min_le_right _ _)) hp₂.le
  have h1_le : 1 ≤ 1 / ε ^ p₂ := (one_le_div (Real.rpow_pos_of_pos hε.1 p₂)).mpr hε1
  exact (hass.minConvRound_le_rMax_add_one hq).trans
    ((add_le_add hhi h1_le).trans_eq (by rw [add_div]))

/-- Under `AsymptoticConvAssump`, `rMin N (h_fam ε)` exceeds any threshold `B` for small `ε > 0`. -/
theorem AsymptoticConvAssump.exists_rMin_gt {m : ℕ} {q_max : ℝ} {N : (Fin m → ℝ) → ℝ}
    {h_fam : ℝ → ℝ → ℝ} (hasymp : AsymptoticConvAssump m q_max N h_fam) (B : ℝ) :
    ∃ ε_th > 0, ∀ ε ∈ Set.Ioc 0 ε_th,
      ErrorSuffStatAssump m q_max N (h_fam ε) ∧ B < rMin N (h_fam ε) := by
  obtain ⟨p₁, _, c₁, _, ε₀, hp₁, _, hc₁, _, hε₀, hb⟩ := hasymp.exists_bounds
  set M := max B 1 + 1
  have hM_pos : 0 < M := by positivity
  set δ := (c₁ / M) ^ (1 / p₁)
  have hδ_pos : 0 < δ := Real.rpow_pos_of_pos (div_pos hc₁ hM_pos) _
  refine ⟨min ε₀ δ, lt_min hε₀ hδ_pos, fun ε hε ↦ ?_⟩
  obtain ⟨hass, hlo, _⟩ := hb ε ⟨hε.1, hε.2.trans (min_le_left _ _)⟩
  refine ⟨hass, ?_⟩
  have hε_le : ε ^ p₁ ≤ c₁ / M := by
    calc ε ^ p₁ ≤ δ ^ p₁ := Real.rpow_le_rpow hε.1.le (hε.2.trans (min_le_right _ _)) hp₁.le
      _ = c₁ / M := by
        rw [← Real.rpow_mul (div_nonneg hc₁.le hM_pos.le), one_div_mul_cancel hp₁.ne',
          Real.rpow_one]
  have hM_le : M ≤ c₁ / ε ^ p₁ := by
    rw [le_div_iff₀ (Real.rpow_pos_of_pos hε.1 p₁)]
    exact (mul_le_mul_of_nonneg_left hε_le hM_pos.le).trans_eq (mul_div_cancel₀ _ hM_pos.ne')
  have hB_lt : B < M := (le_max_left B 1).trans_lt (lt_add_one _)
  exact (hB_lt.trans_le hM_le).trans_le hlo

/-- Weak round-duration regularity: positive bounds, continuity, convexity, and antitone dependence
in transformed coordinates `r`. -/
structure CommDelayAssump {C : Type*} (m : ℕ) (q_max : ℝ) (h : ℝ → ℝ)
    (d_dur : (Fin m → ℝ) → C → ℝ) : Prop where
  /-- Uniform positive lower and upper bounds on round duration over `[0, q_max]^m × C`. -/
  bounded_pos : ∃ d_min d_max : ℝ, 0 < d_min ∧ d_min ≤ d_max ∧
    ∀ q ∈ CompVecSet m q_max, ∀ c, d_dur q c ∈ Set.Icc d_min d_max
  /-- Continuity of `q ↦ d_dur q c` on `[0, q_max]^m` for each network state `c`. -/
  cont : ∀ c, ContinuousOn (fun q ↦ d_dur q c) (CompVecSet m q_max)
  /-- Convexity of `r ↦ d_dur (vecInv q_max h r) c` on `RVecSet m h q_max`. -/
  convex : ∀ c, ConvexOn ℝ (RVecSet m h q_max) (fun r ↦ d_dur (vecInv q_max h r) c)
  /-- Coordinatewise antitone property of `r ↦ d_dur (vecInv q_max h r) c` on
  `RVecSet m h q_max`. -/
  anti : ∀ c, ∀ r₁ ∈ RVecSet m h q_max, ∀ r₂ ∈ RVecSet m h q_max,
    (∀ j, r₁ j ≤ r₂ j) → d_dur (vecInv q_max h r₂) c ≤ d_dur (vecInv q_max h r₁) c

theorem commDelayAssump_iff {C : Type*} {m : ℕ} {q_max : ℝ} {h : ℝ → ℝ}
    {d_dur : (Fin m → ℝ) → C → ℝ} :
    CommDelayAssump m q_max h d_dur ↔
      ∃ d_min d_max : ℝ, 0 < d_min ∧ d_min ≤ d_max ∧
        (∀ q ∈ CompVecSet m q_max, ∀ c, d_dur q c ∈ Set.Icc d_min d_max) ∧
        (∀ c, ContinuousOn (fun q ↦ d_dur q c) (CompVecSet m q_max)) ∧
        (∀ c, ConvexOn ℝ (RVecSet m h q_max) (fun r ↦ d_dur (vecInv q_max h r) c)) ∧
        (∀ c, ∀ r₁ ∈ RVecSet m h q_max, ∀ r₂ ∈ RVecSet m h q_max,
          (∀ j, r₁ j ≤ r₂ j) → d_dur (vecInv q_max h r₂) c ≤ d_dur (vecInv q_max h r₁) c) :=
  ⟨fun ⟨⟨d₁, d₂, h1, h2, hb⟩, hc, hcv, ha⟩ ↦ ⟨d₁, d₂, h1, h2, hb, hc, hcv, ha⟩,
   fun ⟨d₁, d₂, h1, h2, hb, hc, hcv, ha⟩ ↦ ⟨⟨d₁, d₂, h1, h2, hb⟩, hc, hcv, ha⟩⟩

/-- Round durations are strictly positive on `[0, q_max]^m`. -/
theorem CommDelayAssump.pos {C : Type*} {m : ℕ} {q_max : ℝ} {h : ℝ → ℝ}
    {d_dur : (Fin m → ℝ) → C → ℝ} (hd : CommDelayAssump m q_max h d_dur)
    {q : Fin m → ℝ} (hq : q ∈ CompVecSet m q_max) (c : C) : 0 < d_dur q c := by
  obtain ⟨d_min, _, hd_pos, _, hb⟩ := hd.bounded_pos; exact hd_pos.trans_le (hb q hq c).1

/-- Strengthened round-duration assumption with strict convexity and strict coordinatewise decrease
in transformed coordinates `r`. -/
structure StrictCommDelayAssump {C : Type*} (m : ℕ) (q_max : ℝ) (h : ℝ → ℝ)
    (d_dur : (Fin m → ℝ) → C → ℝ) : Prop where
  /-- Underlying weak round-duration regularity. -/
  commDelay : CommDelayAssump m q_max h d_dur
  /-- Strict convexity of `r ↦ d_dur (vecInv q_max h r) c` on `RVecSet m h q_max`. -/
  strictConvex : ∀ c, StrictConvexOn ℝ (RVecSet m h q_max) (fun r ↦ d_dur (vecInv q_max h r) c)
  /-- Strict decrease whenever `r₁ ≤ r₂` coordinatewise and `r₁ ≠ r₂`. -/
  strictAnti : ∀ c, ∀ r₁ ∈ RVecSet m h q_max, ∀ r₂ ∈ RVecSet m h q_max,
    (∀ j, r₁ j ≤ r₂ j) → r₁ ≠ r₂ → d_dur (vecInv q_max h r₂) c < d_dur (vecInv q_max h r₁) c

/-- Weak antitone regularity plus strict convexity automatically implies strict coordinatewise
decrease on `RVecSet m h q_max`. -/
theorem StrictCommDelayAssump.of_commDelay_strictConvex {C : Type*} {m : ℕ} {q_max : ℝ}
    {h : ℝ → ℝ} {d_dur : (Fin m → ℝ) → C → ℝ} (hd : CommDelayAssump m q_max h d_dur)
    (hstrict : ∀ c, StrictConvexOn ℝ (RVecSet m h q_max) (fun r ↦ d_dur (vecInv q_max h r) c)) :
    StrictCommDelayAssump m q_max h d_dur where
  commDelay := hd
  strictConvex := hstrict
  strictAnti c r₁ hr₁ r₂ hr₂ hle hne := by
    refine lt_of_le_of_ne (hd.anti c r₁ hr₁ r₂ hr₂ hle) fun heq ↦ ?_
    obtain ⟨hcvx, hscvx⟩ := hstrict c
    set z : Fin m → ℝ := (1 / 2 : ℝ) • r₁ + (1 / 2 : ℝ) • r₂
    have hz : z ∈ RVecSet m h q_max :=
      hcvx hr₁ hr₂ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have hmid : d_dur (vecInv q_max h z) c <
        (1 / 2 : ℝ) * d_dur (vecInv q_max h r₁) c + (1 / 2 : ℝ) * d_dur (vecInv q_max h r₂) c := by
      simpa [z, smul_eq_mul] using
        hscvx hr₁ hr₂ hne (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
          (by norm_num)
    have hz_ge : d_dur (vecInv q_max h r₂) c ≤ d_dur (vecInv q_max h z) c :=
      hd.anti c z hz r₂ hr₂ fun j ↦ by
        simp only [z, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith [hle j]
    linarith

/-- Constructor building `StrictCommDelayAssump` from positive bounds, continuity, strict
convexity, and strict coordinatewise decrease. -/
theorem StrictCommDelayAssump.mk' {C : Type*} {m : ℕ} {q_max : ℝ} {h : ℝ → ℝ}
    {d_dur : (Fin m → ℝ) → C → ℝ}
    (bounded_pos : ∃ d_min d_max : ℝ, 0 < d_min ∧ d_min ≤ d_max ∧
      ∀ q ∈ CompVecSet m q_max, ∀ c, d_dur q c ∈ Set.Icc d_min d_max)
    (cont : ∀ c, ContinuousOn (fun q ↦ d_dur q c) (CompVecSet m q_max))
    (strictConvex :
      ∀ c, StrictConvexOn ℝ (RVecSet m h q_max) (fun r ↦ d_dur (vecInv q_max h r) c))
    (strictAnti : ∀ c, ∀ r₁ ∈ RVecSet m h q_max, ∀ r₂ ∈ RVecSet m h q_max,
      (∀ j, r₁ j ≤ r₂ j) → r₁ ≠ r₂ → d_dur (vecInv q_max h r₂) c < d_dur (vecInv q_max h r₁) c) :
    StrictCommDelayAssump m q_max h d_dur :=
  ⟨⟨bounded_pos, cont, fun c ↦ (strictConvex c).convexOn, fun c r₁ hr₁ r₂ hr₂ hle ↦ by
      rcases eq_or_ne r₁ r₂ with rfl | hne; · exact le_rfl
      · exact (strictAnti c r₁ hr₁ r₂ hr₂ hle hne).le⟩, strictConvex, strictAnti⟩

/-- Finite-state irreducible, aperiodic, stationary Markov network-state assumption. -/
structure MarkovNetworkAssump (C : Type*) [Fintype C] [DecidableEq C]
    (M : Matrix C C ℝ) (μ : C → ℝ) : Prop where
  /-- State space `C` is nonempty. -/
  nonempty : Nonempty C
  /-- Transition matrix `M` is row-stochastic. -/
  stoch : ProbabilityTheory.IsStochasticMatrix M
  /-- Transition matrix `M` is irreducible. -/
  irred : M.IsIrreducible
  /-- Transition matrix `M` is aperiodic. -/
  aperiodic : M.IsAperiodic
  /-- Invariant vector `μ` is a probability distribution. -/
  prob : ProbabilityTheory.IsProbDist μ
  /-- Distribution `μ` is stationary for `M`. -/
  stat : ProbabilityTheory.IsStationaryMeasure M μ

namespace MarkovNetworkAssump
variable {C : Type*} [Fintype C] [DecidableEq C] {M : Matrix C C ℝ} {μ : C → ℝ}

/-- An irreducible aperiodic finite Markov matrix is primitive. -/
theorem isPrimitive (hM : MarkovNetworkAssump C M μ) : M.IsPrimitive :=
  (Matrix.isPrimitive_iff_isIrreducible_and_isAperiodic M).mpr ⟨hM.irred, hM.aperiodic⟩

/-- Every state has strictly positive stationary probability `0 < μ c`. -/
theorem mu_pos (hM : MarkovNetworkAssump C M μ) (c : C) : 0 < μ c := by
  have : Nonempty C := hM.nonempty
  exact hM.irred.transpose.pos_of_mulVec_eq_smul hM.prob.nonneg
    (fun h0 ↦ by have := hM.prob.sum_eq_one; simp [h0] at this)
    (by rw [Matrix.mulVec_transpose, one_smul]; exact hM.stat) c

/-- Stationary probabilities are nonnegative. -/
theorem mu_nonneg (hM : MarkovNetworkAssump C M μ) (c : C) : 0 ≤ μ c := hM.prob.nonneg c

/-- Stationary probabilities sum to `1`. -/
theorem sum_mu (hM : MarkovNetworkAssump C M μ) : ∑ c : C, μ c = 1 := hM.prob.sum_eq_one

/-- Canonical stationary Markov path measure on `ℕ → C` induced by `(μ, M)`. -/
def networkChainLaw [MeasurableSpace C] [MeasurableSingletonClass C]
    (hM : MarkovNetworkAssump C M μ) : Measure (ℕ → C) :=
  TauCeti.Probability.markovChainLaw (probVecMeasure μ hM.prob.nonneg hM.prob.sum_eq_one)
    (stochasticMatrixKernel M hM.stoch.nonneg hM.stoch.row_sum)
theorem networkChainLaw_def [MeasurableSpace C] [MeasurableSingletonClass C]
    (hM : MarkovNetworkAssump C M μ) :
    hM.networkChainLaw = TauCeti.Probability.markovChainLaw
      (probVecMeasure μ hM.prob.nonneg hM.prob.sum_eq_one)
      (stochasticMatrixKernel M hM.stoch.nonneg hM.stoch.row_sum) := rfl

/-- The stationary Markov path law `networkChainLaw` is a probability measure. -/
instance instIsProbabilityMeasureNetworkChainLaw [MeasurableSpace C]
    [MeasurableSingletonClass C] (hM : MarkovNetworkAssump C M μ) :
    IsProbabilityMeasure hM.networkChainLaw := by rw [networkChainLaw_def]; infer_instance
end MarkovNetworkAssump

section ProxyDefs
variable {C : Type*} [Fintype C] {m : ℕ}

/-- Stationary expected per-round norm `∑ c, μ c * N (vecMap h (π c))`. -/
def tildeR (N : (Fin m → ℝ) → ℝ) (h : ℝ → ℝ) (μ : C → ℝ) (π : C → Fin m → ℝ) : ℝ :=
  ∑ c : C, μ c * N (vecMap h (π c))
theorem tildeR_def (N : (Fin m → ℝ) → ℝ) (h : ℝ → ℝ) (μ : C → ℝ) (π : C → Fin m → ℝ) :
    tildeR N h μ π = ∑ c : C, μ c * N (vecMap h (π c)) := rfl
@[simp, grind =] theorem tildeR_apply (N : (Fin m → ℝ) → ℝ) (h : ℝ → ℝ) (μ : C → ℝ)
    (π : C → Fin m → ℝ) : tildeR N h μ π = ∑ c : C, μ c * N (vecMap h (π c)) := rfl

/-- Stationary expected round duration `∑ c, μ c * d_dur (π c) c`. -/
def tildeD (d_dur : (Fin m → ℝ) → C → ℝ) (μ : C → ℝ) (π : C → Fin m → ℝ) : ℝ :=
  ∑ c : C, μ c * d_dur (π c) c
theorem tildeD_def (d_dur : (Fin m → ℝ) → C → ℝ) (μ : C → ℝ) (π : C → Fin m → ℝ) :
    tildeD d_dur μ π = ∑ c : C, μ c * d_dur (π c) c := rfl
@[simp, grind =] theorem tildeD_apply (d_dur : (Fin m → ℝ) → C → ℝ) (μ : C → ℝ)
    (π : C → Fin m → ℝ) : tildeD d_dur μ π = ∑ c : C, μ c * d_dur (π c) c := rfl

/-- Asymptotic wall-clock time proxy `t̂_ε^π = tildeR N h μ π * tildeD d_dur μ π`. -/
def wctProxy (N : (Fin m → ℝ) → ℝ) (h : ℝ → ℝ) (d_dur : (Fin m → ℝ) → C → ℝ)
    (μ : C → ℝ) (π : C → Fin m → ℝ) : ℝ := tildeR N h μ π * tildeD d_dur μ π
theorem wctProxy_def (N : (Fin m → ℝ) → ℝ) (h : ℝ → ℝ) (d_dur : (Fin m → ℝ) → C → ℝ)
    (μ : C → ℝ) (π : C → Fin m → ℝ) : wctProxy N h d_dur μ π = tildeR N h μ π * tildeD d_dur μ π :=
  rfl
@[simp, grind =] theorem wctProxy_apply (N : (Fin m → ℝ) → ℝ) (h : ℝ → ℝ)
    (d_dur : (Fin m → ℝ) → C → ℝ) (μ : C → ℝ) (π : C → Fin m → ℝ) :
    wctProxy N h d_dur μ π = tildeR N h μ π * tildeD d_dur μ π := rfl

/-- Transformed wall-clock proxy `t̃_ε(r) = wctProxy N h d_dur μ (fun c ↦ vecInv q_max h (r c))`. -/
def tildeT (N : (Fin m → ℝ) → ℝ) (h : ℝ → ℝ) (q_max : ℝ) (d_dur : (Fin m → ℝ) → C → ℝ)
    (μ : C → ℝ) (r : C → Fin m → ℝ) : ℝ := wctProxy N h d_dur μ (fun c ↦ vecInv q_max h (r c))
theorem tildeT_def (N : (Fin m → ℝ) → ℝ) (h : ℝ → ℝ) (q_max : ℝ) (d_dur : (Fin m → ℝ) → C → ℝ)
    (μ : C → ℝ) (r : C → Fin m → ℝ) :
    tildeT N h q_max d_dur μ r = wctProxy N h d_dur μ (fun c ↦ vecInv q_max h (r c)) := rfl
theorem tildeR_vecInv_eq_on_rPolicyBox {q_max : ℝ} {N : (Fin m → ℝ) → ℝ} {h : ℝ → ℝ}
    (hass : ErrorSuffStatAssump m q_max N h) (μ : C → ℝ) {r : C → Fin m → ℝ}
    (hr : r ∈ RPolicyBox C m h q_max) :
    tildeR N h μ (fun c ↦ vecInv q_max h (r c)) = ∑ c : C, μ c * N (r c) :=
  Finset.sum_congr rfl fun c _ ↦ by rw [hass.vecMap_vecInv (hr c)]
theorem tildeT_eq_on_rPolicyBox {q_max : ℝ} {N : (Fin m → ℝ) → ℝ} {h : ℝ → ℝ}
    (hass : ErrorSuffStatAssump m q_max N h) (d_dur : (Fin m → ℝ) → C → ℝ) (μ : C → ℝ)
    {r : C → Fin m → ℝ} (hr : r ∈ RPolicyBox C m h q_max) :
    tildeT N h q_max d_dur μ r =
      (∑ c : C, μ c * N (r c)) * (∑ c : C, μ c * d_dur (vecInv q_max h (r c)) c) := by
  rw [tildeT_def, wctProxy_def, tildeR_vecInv_eq_on_rPolicyBox hass μ hr, tildeD_def]
end ProxyDefs

/-- Literal radial directional second-derivative condition `rᵀ ∇t̃(r) = 0 → rᵀ ∇²t̃(r) r > 0`
on `RPolicyBox C m h q_max`. -/
def RadialUniqueStationaryAssump (C : Type*) [Fintype C] (m : ℕ) (q_max : ℝ)
    (N : (Fin m → ℝ) → ℝ) (h : ℝ → ℝ) (d_dur : (Fin m → ℝ) → C → ℝ) (μ : C → ℝ) : Prop :=
  let S := RPolicyBox C m h q_max; let T := tildeT N h q_max d_dur μ
  ∀ r ∈ S, fderivWithin ℝ T S r r = 0 → 0 < fderivWithin ℝ (fderivWithin ℝ T S) S r r r
theorem radialUniqueStationaryAssump_def (C : Type*) [Fintype C] (m : ℕ) (q_max : ℝ)
    (N : (Fin m → ℝ) → ℝ) (h : ℝ → ℝ) (d_dur : (Fin m → ℝ) → C → ℝ) (μ : C → ℝ) :
    RadialUniqueStationaryAssump C m q_max N h d_dur μ =
      (∀ r ∈ RPolicyBox C m h q_max,
        fderivWithin ℝ (tildeT N h q_max d_dur μ) (RPolicyBox C m h q_max) r r = 0 →
          0 < fderivWithin ℝ (fderivWithin ℝ (tildeT N h q_max d_dur μ) (RPolicyBox C m h q_max))
            (RPolicyBox C m h q_max) r r r) := rfl

/-- Vacuous satisfaction of `RadialUniqueStationaryAssump` when the radial directional derivative is
nowhere zero on `RPolicyBox C m h q_max`. -/
theorem radialUniqueStationaryAssump_of_fderiv_ne_zero {C : Type*} [Fintype C] {m : ℕ}
    {q_max : ℝ} {N : (Fin m → ℝ) → ℝ} {h : ℝ → ℝ} {d_dur : (Fin m → ℝ) → C → ℝ} {μ : C → ℝ}
    (hlt : h 0 < h q_max) {F : (C → Fin m → ℝ) → ℝ}
    {g : (C → Fin m → ℝ) → (C → Fin m → ℝ) →L[ℝ] ℝ}
    (heq : Set.EqOn (tildeT N h q_max d_dur μ) F (RPolicyBox C m h q_max))
    (hF : ∀ r ∈ RPolicyBox C m h q_max, HasFDerivAt F (g r) r)
    (hne : ∀ r ∈ RPolicyBox C m h q_max, g r r ≠ 0) :
    RadialUniqueStationaryAssump C m q_max N h d_dur μ := fun r hr hzero ↦ by
  have hfw := ((hF r hr).hasFDerivWithinAt).congr heq (heq hr)
  rw [hfw.fderivWithin (uniqueDiffOn_rPolicyBox C m hlt r hr)] at hzero
  exact absurd hzero (hne r hr)

/-- Strengthened strict-pseudoconvexity assumption on `tildeT` over `RPolicyBox C m h q_max`:
strict quasiconvexity together with linear first-order directional decrease toward any point of
less-or-equal objective value. -/
structure StrictPseudoconvexStationaryAssump (C : Type*) [Fintype C] (m : ℕ) (q_max : ℝ)
    (N : (Fin m → ℝ) → ℝ) (h : ℝ → ℝ) (d_dur : (Fin m → ℝ) → C → ℝ) (μ : C → ℝ) : Prop where
  /-- Strict quasiconvexity of `tildeT` on `RPolicyBox C m h q_max`. -/
  strictQuasiconvex : StrictQuasiconvexOn ℝ (RPolicyBox C m h q_max) (tildeT N h q_max d_dur μ)
  /-- First-order directional decrease from `x` toward any `y ≠ x` with `tildeT y ≤ tildeT x`. -/
  firstOrderDecrease : ∀ x ∈ RPolicyBox C m h q_max, ∀ y ∈ RPolicyBox C m h q_max,
    x ≠ y → tildeT N h q_max d_dur μ y ≤ tildeT N h q_max d_dur μ x →
      ∃ c > 0, ∀ᶠ s in 𝓝[>] (0 : ℝ),
        tildeT N h q_max d_dur μ ((1 - s) • x + s • y) ≤ tildeT N h q_max d_dur μ x - c * s

/-- Any strictly convex transformed proxy `tildeT` on `RPolicyBox` satisfies
`StrictPseudoconvexStationaryAssump`. -/
theorem StrictPseudoconvexStationaryAssump.of_strictConvexOn {C : Type*} [Fintype C] {m : ℕ}
    {q_max : ℝ} {N : (Fin m → ℝ) → ℝ} {h : ℝ → ℝ} {d_dur : (Fin m → ℝ) → C → ℝ} {μ : C → ℝ}
    (hconv : StrictConvexOn ℝ (RPolicyBox C m h q_max) (tildeT N h q_max d_dur μ)) :
    StrictPseudoconvexStationaryAssump C m q_max N h d_dur μ where
  strictQuasiconvex := hconv.strictQuasiconvexOn
  firstOrderDecrease x hx y hy hxy hle := by
    have ⟨_, hcvx_on⟩ := hconv.convexOn
    obtain ⟨hcvx, hscvx⟩ := hconv
    set f := tildeT N h q_max d_dur μ; set z := (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y
    have hz_mem := hcvx hx hy (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)
    have hlt : f z < (1 / 2 : ℝ) * f x + (1 / 2 : ℝ) * f y := by
      simpa [z, smul_eq_mul] using
        hscvx hx hy hxy (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
          (by norm_num)
    refine ⟨2 * (f x - f z), by linarith, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with s hs
    have hstep := hcvx_on hx hz_mem (by linarith [hs.2] : 0 ≤ 1 - 2 * s)
      (by linarith [hs.1] : 0 ≤ 2 * s) (by ring)
    rw [show (1 - s) • x + s • y = (1 - 2 * s) • x + (2 * s) • z by ext c j; simp [z]; ring]
    simp only [smul_eq_mul] at hstep; linarith

end Papers.arxiv_2301_04430
