module

/- Source paper attribution (adapted work):
   Adapted from: Ahmed Sid-Ali, Ioannis Lambadaris, Yiqiang Q. Zhao, Gennady Shaikhet,
   and Shima Kheradmand, "Online Optimization for Randomized Network Resource Allocation
   with Long-Term Constraints", arXiv:2305.15558 (v2, MedComNet2024.tex),
   https://arxiv.org/abs/2305.15558. Copyright (c) 2023-2024 the authors, retained under
   Creative Commons Attribution 4.0 International (CC BY 4.0,
   https://creativecommons.org/licenses/by/4.0/, legal code:
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (CC BY 4.0 Section 5). Modifications: AI-generated Lean 4 formalization adapted from
   the source preprint; no endorsement by the original authors is implied.
-/

public import PaperLib.Optimization.FirstOrder.SemismoothSimplex
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Basic

import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Online Network Resource Reservation Model and Randomized Simplex Formulation

Mathematical model and randomized probability-simplex formulation for online multi-server resource
reservation with inter-server job transfers and long-term budget constraints.

In a network of `N` servers with integer resource capacities `m : Fin N → ℕ`, a reservation
profile `A : ReservationSpace m` assigns each server `n` a resource count in `{1, ..., m n}` at
reservation cost `C_R(A)`. Upon observing client job requests `B : ReservationSpace m`, the
administrator solves a finite offline combinatorial minimization problem over feasible inter-server
job transfers `δ : Fin N → Fin N → ℕ` to determine the optimal violation cost `C_V(A, B)`,
transfer cost `C_T(A, B)`, and combined incurred cost `C(A, B) = C_V(A, B) + C_T(A, B)`.

Embedding the finite reservation space into the Euclidean probability simplex
`Optimization.stdSimplex (ReservationSpace m)` linearizes the expected per-slot reservation,
transfer, violation, and combined incurred costs, bridges simplex vectors to discrete probability
mass functions (`PMF`) and Bochner integrals, and formalizes the deterministic and randomized
`K`-slot hindsight benchmarks, `K`-benchmark regrets, cumulative and lagged constraint violations,
and uniform cost-boundedness and Slater strict-feasibility assumptions.

## Main declarations

- Network reservation carrier: `Papers.arxiv_2305_15558.ServerReservation`,
  `Papers.arxiv_2305_15558.ReservationSpace`,
  `Papers.arxiv_2305_15558.card_serverReservation`,
  `Papers.arxiv_2305_15558.card_reservationSpace`,
  `Papers.arxiv_2305_15558.nonempty_reservationSpace`.
- Per-slot costs and offline job transfer optimization:
  `Papers.arxiv_2305_15558.reservationCost`, `Papers.arxiv_2305_15558.transferCap`,
  `Papers.arxiv_2305_15558.natCast_transferCap_of_ne`,
  `Papers.arxiv_2305_15558.IsFeasibleTransfer`,
  `Papers.arxiv_2305_15558.isFeasibleTransfer_iff_le_transferCap`,
  `Papers.arxiv_2305_15558.feasibleTransferFinset`,
  `Papers.arxiv_2305_15558.violationCostWith`,
  `Papers.arxiv_2305_15558.sum_transfer_eq_sum_erase`,
  `Papers.arxiv_2305_15558.transferCostWith`,
  `Papers.arxiv_2305_15558.offlineTransferObj`,
  `Papers.arxiv_2305_15558.optimalTransfer`,
  `Papers.arxiv_2305_15558.optimalTransfer_isFeasible`,
  `Papers.arxiv_2305_15558.optimalTransfer_spec`,
  `Papers.arxiv_2305_15558.optimalTransfer_eq_of_strict_min`,
  `Papers.arxiv_2305_15558.violationCost`, `Papers.arxiv_2305_15558.transferCost`,
  `Papers.arxiv_2305_15558.incurredCost`,
  `Papers.arxiv_2305_15558.incurredCost_eq_offlineTransferObj_optimalTransfer`,
  `Papers.arxiv_2305_15558.incurredCost_le_of_isFeasibleTransfer`,
  `Papers.arxiv_2305_15558.incurredCost_eq_inf'`.
- Simplex expectations, Dirac embeddings, and `PMF` Bochner integral bridge:
  `Papers.arxiv_2305_15558.expectedReservationCost`,
  `Papers.arxiv_2305_15558.expectedTransferCost`,
  `Papers.arxiv_2305_15558.expectedViolationCost`,
  `Papers.arxiv_2305_15558.expectedIncurredCost`,
  `Papers.arxiv_2305_15558.expectedIncurredCost_eq_add`,
  `Papers.arxiv_2305_15558.simplexDirac`,
  `Papers.arxiv_2305_15558.simplexDirac_mem_stdSimplex`,
  `Papers.arxiv_2305_15558.norm_sub_sq_le_two_of_mem_stdSimplex`,
  `Papers.arxiv_2305_15558.simplexToPMF`,
  `Papers.arxiv_2305_15558.toReal_simplexToPMF_apply`,
  `Papers.arxiv_2305_15558.integral_simplexToPMF`.
- Hindsight `K`-slot benchmarks, regrets, and cumulative violations:
  `Papers.arxiv_2305_15558.IsDeterministicKFeasible`,
  `Papers.arxiv_2305_15558.IsDeterministicKOptimal`,
  `Papers.arxiv_2305_15558.exists_isDeterministicKOptimal`,
  `Papers.arxiv_2305_15558.randomizedRegret`,
  `Papers.arxiv_2305_15558.IsRandomizedKFeasible`,
  `Papers.arxiv_2305_15558.isRandomizedKFeasible_simplexDirac`,
  `Papers.arxiv_2305_15558.IsRandomizedKOptimal`,
  `Papers.arxiv_2305_15558.exists_isRandomizedKOptimal`,
  `Papers.arxiv_2305_15558.sum_expectedReservationCost_le_of_isDeterministicKFeasible`,
  `Papers.arxiv_2305_15558.deterministicRegret`,
  `Papers.arxiv_2305_15558.cumulativeViolation`,
  `Papers.arxiv_2305_15558.laggedCumulativeViolation`.
- Bounded-cost and Slater feasibility conditions:
  `Papers.arxiv_2305_15558.IsCostBounded`,
  `Papers.arxiv_2305_15558.abs_expectedReservationCost_sub_le_norm`,
  `Papers.arxiv_2305_15558.IsUniformlyFeasibleSet`,
  `Papers.arxiv_2305_15558.IsSlaterDist`,
  `Papers.arxiv_2305_15558.isUniformlyFeasibleSet_singleton_of_isSlaterDist`,
  `Papers.arxiv_2305_15558.isRandomizedKFeasible_of_isSlaterDist`,
  `Papers.arxiv_2305_15558.exists_isRandomizedKOptimal_of_isSlaterDist`,
  `Papers.arxiv_2305_15558.exists_twoServer_slater_and_transfer_benefit`.

## Source correspondence

Anchored to `MedComNet2024.tex` (`arXiv:2305.15558v2`):
- Section II:
  `ServerReservation`, `ReservationSpace`, `card_reservationSpace`, `nonempty_reservationSpace`,
  `reservationCost`, `transferCap`, `IsFeasibleTransfer`, `feasibleTransferFinset`,
  `violationCostWith`, `transferCostWith`, `offlineTransferObj`, `optimalTransfer`,
  `violationCost`, `transferCost`, `incurredCost`, `incurredCost_eq_inf'`.
- Section III:
  `expectedReservationCost`, `expectedTransferCost`, `expectedViolationCost`,
  `expectedIncurredCost`, `simplexDirac`, `simplexToPMF`, `integral_simplexToPMF`,
  `IsDeterministicKFeasible`, `IsDeterministicKOptimal`, `exists_isDeterministicKOptimal`,
  `randomizedRegret`, `IsRandomizedKFeasible`, `IsRandomizedKOptimal`,
  `exists_isRandomizedKOptimal`, `deterministicRegret`, `cumulativeViolation`,
  `laggedCumulativeViolation`.
- Section III, Assumption 1: `IsCostBounded`,
  `abs_expectedReservationCost_sub_le_norm`, `IsUniformlyFeasibleSet`, `IsSlaterDist`,
  `isUniformlyFeasibleSet_singleton_of_isSlaterDist`,
  `isRandomizedKFeasible_of_isSlaterDist`, `exists_isRandomizedKOptimal_of_isSlaterDist`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_15558

open Optimization MeasureTheory
open scoped ENNReal RealInnerProductSpace

section ReservationCarrier

/-- Possible resource reservations `{1, ..., cap}` at a single server with capacity `cap`. -/
abbrev ServerReservation (cap : ℕ) : Type := Set.Icc 1 cap

/-- Network reservation space `∏ n, {1, ..., m n}` across `N` servers with capacities `m`. -/
abbrev ReservationSpace {N : ℕ} (m : Fin N → ℕ) : Type :=
  ∀ n : Fin N, ServerReservation (m n)

/-- Every server reservation `r : ServerReservation cap` satisfies `1 ≤ r`. -/
theorem one_le_serverReservation {cap : ℕ} (r : ServerReservation cap) : 1 ≤ (r : ℕ) :=
  r.2.1

/-- Every server reservation `r : ServerReservation cap` satisfies `r ≤ cap`. -/
theorem serverReservation_le {cap : ℕ} (r : ServerReservation cap) : (r : ℕ) ≤ cap :=
  r.2.2

/-- A single server with capacity `cap` has exactly `cap` allowable reservation levels. -/
theorem card_serverReservation (cap : ℕ) : Fintype.card (ServerReservation cap) = cap := by
  rw [Fintype.card_Icc, Nat.card_Icc, Nat.add_sub_cancel]

/-- The network reservation space `ReservationSpace m` has cardinality `∏ n, m n`. -/
theorem card_reservationSpace {N : ℕ} (m : Fin N → ℕ) :
    Fintype.card (ReservationSpace m) = ∏ n : Fin N, m n := by
  rw [Fintype.card_pi]
  exact Finset.prod_congr rfl fun n _ ↦ card_serverReservation (m n)

/-- If every server has capacity at least `1`, the network reservation space is nonempty. -/
theorem nonempty_reservationSpace {N : ℕ} {m : Fin N → ℕ} (hm : ∀ n, 1 ≤ m n) :
    Nonempty (ReservationSpace m) :=
  ⟨fun n ↦ ⟨1, le_rfl, hm n⟩⟩

end ReservationCarrier

section OfflineTransfer

/-- Per-slot network reservation cost `C_R(A) = ∑ n, f^R_n(A_n)`. -/
def reservationCost {N : ℕ} {m : Fin N → ℕ} (fR : Fin N → ℤ → ℝ)
    (A : ReservationSpace m) : ℝ :=
  ∑ n : Fin N, fR n (A n : ℕ)

theorem reservationCost_def {N : ℕ} {m : Fin N → ℕ} (fR : Fin N → ℤ → ℝ)
    (A : ReservationSpace m) :
    reservationCost fR A = ∑ n : Fin N, fR n (A n : ℕ) := by rfl

/-- Pairwise job-transfer capacity from server `n` to server `k`, equal to `0` on the diagonal
`n = k` and `min((B_n - A_n)^+, (A_k - B_k)^+)` for `n ≠ k`. -/
def transferCap {N : ℕ} {m : Fin N → ℕ} (A B : ReservationSpace m) (n k : Fin N) : ℕ :=
  if n = k then 0
  else min ((B n : ℤ) - (A n : ℤ)).toNat ((A k : ℤ) - (B k : ℤ)).toNat

theorem transferCap_def {N : ℕ} {m : Fin N → ℕ} (A B : ReservationSpace m) (n k : Fin N) :
    transferCap A B n k =
      if n = k then 0
      else min ((B n : ℤ) - (A n : ℤ)).toNat ((A k : ℤ) - (B k : ℤ)).toNat := by rfl

@[simp, grind =]
theorem transferCap_self {N : ℕ} {m : Fin N → ℕ} (A B : ReservationSpace m) (n : Fin N) :
    transferCap A B n n = 0 := by
  simp [transferCap_def]

/-- Off-diagonal pairwise transfer capacity `min((B_n - A_n)^+, (A_k - B_k)^+)`. -/
theorem transferCap_of_ne {N : ℕ} {m : Fin N → ℕ} (A B : ReservationSpace m) {n k : Fin N}
    (hnk : n ≠ k) :
    transferCap A B n k =
      min ((B n : ℤ) - (A n : ℤ)).toNat ((A k : ℤ) - (B k : ℤ)).toNat := by
  simp [transferCap_def, hnk]

/-- Integer cast of the off-diagonal pairwise transfer capacity in terms of positive parts
`max (B_n - A_n) 0` and `max (A_k - B_k) 0`. -/
theorem natCast_transferCap_of_ne {N : ℕ} {m : Fin N → ℕ} (A B : ReservationSpace m)
    {n k : Fin N} (hnk : n ≠ k) :
    (transferCap A B n k : ℤ) =
      min (max ((B n : ℤ) - (A n : ℤ)) 0) (max ((A k : ℤ) - (B k : ℤ)) 0) := by
  rw [transferCap_of_ne A B hnk, Nat.cast_min, Int.toNat_eq_max, Int.toNat_eq_max]

/-- Feasibility of a job-transfer matrix `δ : Fin N → Fin N → ℕ` for reservation `A` and job
requests `B`: zero self-transfers (`δ n n = 0`) and off-diagonal pairwise surplus/deficit bounds
`δ n k ≤ min((B_n - A_n)^+, (A_k - B_k)^+)`. -/
def IsFeasibleTransfer {N : ℕ} {m : Fin N → ℕ} (A B : ReservationSpace m)
    (δ : Fin N → Fin N → ℕ) : Prop :=
  (∀ n, δ n n = 0) ∧
    ∀ n k, n ≠ k →
      δ n k ≤ min ((B n : ℤ) - (A n : ℤ)).toNat ((A k : ℤ) - (B k : ℤ)).toNat

@[simp, grind =]
theorem isFeasibleTransfer_iff {N : ℕ} {m : Fin N → ℕ} {A B : ReservationSpace m}
    {δ : Fin N → Fin N → ℕ} :
    IsFeasibleTransfer A B δ ↔
      (∀ n, δ n n = 0) ∧
        ∀ n k, n ≠ k →
          δ n k ≤ min ((B n : ℤ) - (A n : ℤ)).toNat ((A k : ℤ) - (B k : ℤ)).toNat :=
  Iff.rfl

/-- Characterization of feasible job-transfer matrices as pointwise dominance by `transferCap`. -/
theorem isFeasibleTransfer_iff_le_transferCap {N : ℕ} {m : Fin N → ℕ}
    {A B : ReservationSpace m} {δ : Fin N → Fin N → ℕ} :
    IsFeasibleTransfer A B δ ↔ ∀ n k, δ n k ≤ transferCap A B n k := by
  constructor
  · rintro ⟨hdiag, hoff⟩ n k
    by_cases hnk : n = k
    · subst hnk; simp [hdiag n]
    · rw [transferCap_of_ne A B hnk]
      exact hoff n k hnk
  · intro hle
    refine ⟨fun n ↦ Nat.le_zero.1 ?_, fun n k hnk ↦ ?_⟩
    · simpa only [transferCap_self] using hle n n
    · simpa only [transferCap_of_ne A B hnk] using hle n k

/-- The zero transfer matrix (transferring no jobs between servers) is always feasible. -/
theorem isFeasibleTransfer_zero {N : ℕ} {m : Fin N → ℕ} (A B : ReservationSpace m) :
    IsFeasibleTransfer A B 0 :=
  isFeasibleTransfer_iff_le_transferCap.2 fun _ _ ↦ Nat.zero_le _

/-- Finite set of all feasible inter-server transfer matrices `δ` for `(A, B)`. -/
def feasibleTransferFinset {N : ℕ} {m : Fin N → ℕ} (A B : ReservationSpace m) :
    Finset (Fin N → Fin N → ℕ) :=
  Fintype.piFinset fun n ↦ Fintype.piFinset fun k ↦ Finset.Iic (transferCap A B n k)

theorem feasibleTransferFinset_def {N : ℕ} {m : Fin N → ℕ} (A B : ReservationSpace m) :
    feasibleTransferFinset A B =
      Fintype.piFinset fun n ↦ Fintype.piFinset fun k ↦ Finset.Iic (transferCap A B n k) := by
  rfl

@[simp, grind =]
theorem mem_feasibleTransferFinset_iff {N : ℕ} {m : Fin N → ℕ} {A B : ReservationSpace m}
    {δ : Fin N → Fin N → ℕ} :
    δ ∈ feasibleTransferFinset A B ↔ IsFeasibleTransfer A B δ := by
  rw [feasibleTransferFinset_def, isFeasibleTransfer_iff_le_transferCap]
  simp only [Fintype.mem_piFinset, Finset.mem_Iic]

/-- The zero transfer matrix belongs to `feasibleTransferFinset A B`. -/
theorem zero_mem_feasibleTransferFinset {N : ℕ} {m : Fin N → ℕ} (A B : ReservationSpace m) :
    (0 : Fin N → Fin N → ℕ) ∈ feasibleTransferFinset A B :=
  mem_feasibleTransferFinset_iff.2 (isFeasibleTransfer_zero A B)

/-- The finite set of feasible transfer matrices `feasibleTransferFinset A B` is nonempty. -/
theorem feasibleTransferFinset_nonempty {N : ℕ} {m : Fin N → ℕ} (A B : ReservationSpace m) :
    (feasibleTransferFinset A B).Nonempty :=
  ⟨0, zero_mem_feasibleTransferFinset A B⟩

/-- Violation cost `∑ n, f^V_n(B_n - A_n - ∑ k, δ_{n,k})` under a given transfer matrix `δ`. -/
def violationCostWith {N : ℕ} {m : Fin N → ℕ} (fV : Fin N → ℤ → ℝ)
    (A B : ReservationSpace m) (δ : Fin N → Fin N → ℕ) : ℝ :=
  ∑ n : Fin N, fV n ((B n : ℤ) - (A n : ℤ) - ∑ k : Fin N, (δ n k : ℤ))

theorem violationCostWith_def {N : ℕ} {m : Fin N → ℕ} (fV : Fin N → ℤ → ℝ)
    (A B : ReservationSpace m) (δ : Fin N → Fin N → ℕ) :
    violationCostWith fV A B δ =
      ∑ n : Fin N, fV n ((B n : ℤ) - (A n : ℤ) - ∑ k : Fin N, (δ n k : ℤ)) := by rfl

/-- When self-transfer `δ n n` is zero, summing outgoing transfers over `Fin N` coincides with
summing over `Finset.univ.erase n`. -/
theorem sum_transfer_eq_sum_erase {N : ℕ} {δ : Fin N → Fin N → ℕ} {n : Fin N}
    (hδ : δ n n = 0) :
    (∑ k : Fin N, (δ n k : ℤ)) = ∑ k ∈ Finset.univ.erase n, (δ n k : ℤ) := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ n), hδ, Nat.cast_zero, zero_add]

/-- Off-diagonal form of `violationCostWith` whenever all diagonal entries `δ n n` vanish. -/
theorem violationCostWith_eq_sum_erase {N : ℕ} {m : Fin N → ℕ} (fV : Fin N → ℤ → ℝ)
    (A B : ReservationSpace m) {δ : Fin N → Fin N → ℕ} (hδ : ∀ n, δ n n = 0) :
    violationCostWith fV A B δ =
      ∑ n : Fin N, fV n ((B n : ℤ) - (A n : ℤ) - ∑ k ∈ Finset.univ.erase n, (δ n k : ℤ)) := by
  rw [violationCostWith_def]
  exact Finset.sum_congr rfl fun n _ ↦ by rw [sum_transfer_eq_sum_erase (hδ n)]

/-- Inter-server job-transfer cost `∑ n, ∑ k ∈ univ.erase n, f^T_n(δ_{n,k})` under `δ`. -/
def transferCostWith {N : ℕ} (fT : Fin N → ℤ → ℝ) (δ : Fin N → Fin N → ℕ) : ℝ :=
  ∑ n : Fin N, ∑ k ∈ Finset.univ.erase n, fT n (δ n k : ℤ)

theorem transferCostWith_def {N : ℕ} (fT : Fin N → ℤ → ℝ) (δ : Fin N → Fin N → ℕ) :
    transferCostWith fT δ = ∑ n : Fin N, ∑ k ∈ Finset.univ.erase n, fT n (δ n k : ℤ) := by rfl

/-- Offline transfer optimization objective `transferCostWith fT δ + violationCostWith fV A B δ`. -/
def offlineTransferObj {N : ℕ} {m : Fin N → ℕ} (fV fT : Fin N → ℤ → ℝ)
    (A B : ReservationSpace m) (δ : Fin N → Fin N → ℕ) : ℝ :=
  transferCostWith fT δ + violationCostWith fV A B δ

theorem offlineTransferObj_def {N : ℕ} {m : Fin N → ℕ} (fV fT : Fin N → ℤ → ℝ)
    (A B : ReservationSpace m) (δ : Fin N → Fin N → ℕ) :
    offlineTransferObj fV fT A B δ = transferCostWith fT δ + violationCostWith fV A B δ := by rfl

/-- Server-sum expression of `offlineTransferObj` over off-diagonal transfers `k ≠ n` when
`∀ n, δ n n = 0`. -/
theorem offlineTransferObj_eq_sum_erase {N : ℕ} {m : Fin N → ℕ} (fV fT : Fin N → ℤ → ℝ)
    (A B : ReservationSpace m) {δ : Fin N → Fin N → ℕ} (hδ : ∀ n, δ n n = 0) :
    offlineTransferObj fV fT A B δ =
      ∑ n : Fin N,
        ((∑ k ∈ Finset.univ.erase n, fT n (δ n k : ℤ)) +
          fV n ((B n : ℤ) - (A n : ℤ) - ∑ k ∈ Finset.univ.erase n, (δ n k : ℤ))) := by
  rw [offlineTransferObj_def, transferCostWith_def, violationCostWith_eq_sum_erase fV A B hδ,
    Finset.sum_add_distrib]

/-- Optimal inter-server job transfer matrix minimizing `offlineTransferObj fV fT A B` over
`feasibleTransferFinset A B`. -/
noncomputable def optimalTransfer {N : ℕ} {m : Fin N → ℕ} (fV fT : Fin N → ℤ → ℝ)
    (A B : ReservationSpace m) : Fin N → Fin N → ℕ :=
  (Finset.exists_min_image (feasibleTransferFinset A B) (offlineTransferObj fV fT A B)
    (feasibleTransferFinset_nonempty A B)).choose

/-- Membership of `optimalTransfer fV fT A B` in `feasibleTransferFinset A B`. -/
theorem optimalTransfer_mem_feasibleTransferFinset {N : ℕ} {m : Fin N → ℕ}
    (fV fT : Fin N → ℤ → ℝ) (A B : ReservationSpace m) :
    optimalTransfer fV fT A B ∈ feasibleTransferFinset A B :=
  (Finset.exists_min_image (feasibleTransferFinset A B) (offlineTransferObj fV fT A B)
    (feasibleTransferFinset_nonempty A B)).choose_spec.1

/-- Feasibility of the selected optimal transfer matrix `optimalTransfer fV fT A B`. -/
theorem optimalTransfer_isFeasible {N : ℕ} {m : Fin N → ℕ} (fV fT : Fin N → ℤ → ℝ)
    (A B : ReservationSpace m) :
    IsFeasibleTransfer A B (optimalTransfer fV fT A B) :=
  mem_feasibleTransferFinset_iff.1 (optimalTransfer_mem_feasibleTransferFinset fV fT A B)

@[simp, grind =]
theorem optimalTransfer_self {N : ℕ} {m : Fin N → ℕ} (fV fT : Fin N → ℤ → ℝ)
    (A B : ReservationSpace m) (n : Fin N) :
    optimalTransfer fV fT A B n n = 0 :=
  (optimalTransfer_isFeasible fV fT A B).1 n

/-- Minimality of `optimalTransfer fV fT A B` against every feasible transfer matrix `δ`. -/
theorem optimalTransfer_spec {N : ℕ} {m : Fin N → ℕ} (fV fT : Fin N → ℤ → ℝ)
    (A B : ReservationSpace m) {δ : Fin N → Fin N → ℕ} (hδ : IsFeasibleTransfer A B δ) :
    offlineTransferObj fV fT A B (optimalTransfer fV fT A B) ≤ offlineTransferObj fV fT A B δ :=
  (Finset.exists_min_image (feasibleTransferFinset A B) (offlineTransferObj fV fT A B)
    (feasibleTransferFinset_nonempty A B)).choose_spec.2 δ (mem_feasibleTransferFinset_iff.2 hδ)

/-- If a feasible transfer matrix `δ` strictly minimizes `offlineTransferObj fV fT A B` among all
feasible transfers, then `optimalTransfer fV fT A B = δ`. -/
theorem optimalTransfer_eq_of_strict_min {N : ℕ} {m : Fin N → ℕ} (fV fT : Fin N → ℤ → ℝ)
    (A B : ReservationSpace m) {δ : Fin N → Fin N → ℕ} (hδ : IsFeasibleTransfer A B δ)
    (hmin : ∀ δ', IsFeasibleTransfer A B δ' → δ' ≠ δ →
      offlineTransferObj fV fT A B δ < offlineTransferObj fV fT A B δ') :
    optimalTransfer fV fT A B = δ := by
  by_contra hne
  exact (optimalTransfer_spec fV fT A B hδ).not_gt
    (hmin (optimalTransfer fV fT A B) (optimalTransfer_isFeasible fV fT A B) hne)

/-- Per-slot violation cost `C_V(A, B)` evaluated at `optimalTransfer fV fT A B`. -/
noncomputable def violationCost {N : ℕ} {m : Fin N → ℕ} (fV fT : Fin N → ℤ → ℝ)
    (A B : ReservationSpace m) : ℝ :=
  violationCostWith fV A B (optimalTransfer fV fT A B)

theorem violationCost_def {N : ℕ} {m : Fin N → ℕ} (fV fT : Fin N → ℤ → ℝ)
    (A B : ReservationSpace m) :
    violationCost fV fT A B = violationCostWith fV A B (optimalTransfer fV fT A B) := by rfl

/-- Per-slot job-transfer cost `C_T(A, B)` evaluated at `optimalTransfer fV fT A B`. -/
noncomputable def transferCost {N : ℕ} {m : Fin N → ℕ} (fV fT : Fin N → ℤ → ℝ)
    (A B : ReservationSpace m) : ℝ :=
  transferCostWith fT (optimalTransfer fV fT A B)

theorem transferCost_def {N : ℕ} {m : Fin N → ℕ} (fV fT : Fin N → ℤ → ℝ)
    (A B : ReservationSpace m) :
    transferCost fV fT A B = transferCostWith fT (optimalTransfer fV fT A B) := by rfl

/-- Combined violation and job-transfer cost `C(A, B) = C_V(A, B) + C_T(A, B)`. -/
noncomputable def incurredCost {N : ℕ} {m : Fin N → ℕ} (fV fT : Fin N → ℤ → ℝ)
    (A B : ReservationSpace m) : ℝ :=
  violationCost fV fT A B + transferCost fV fT A B

theorem incurredCost_def {N : ℕ} {m : Fin N → ℕ} (fV fT : Fin N → ℤ → ℝ)
    (A B : ReservationSpace m) :
    incurredCost fV fT A B = violationCost fV fT A B + transferCost fV fT A B := by rfl

/-- The combined incurred cost `C(A, B)` coincides with the offline transfer objective evaluated at
`optimalTransfer fV fT A B`. -/
theorem incurredCost_eq_offlineTransferObj_optimalTransfer {N : ℕ} {m : Fin N → ℕ}
    (fV fT : Fin N → ℤ → ℝ) (A B : ReservationSpace m) :
    incurredCost fV fT A B = offlineTransferObj fV fT A B (optimalTransfer fV fT A B) := by
  rw [incurredCost_def, violationCost_def, transferCost_def, offlineTransferObj_def, add_comm]

/-- Every feasible transfer matrix `δ` satisfies
`incurredCost fV fT A B ≤ offlineTransferObj fV fT A B δ`. -/
theorem incurredCost_le_of_isFeasibleTransfer {N : ℕ} {m : Fin N → ℕ}
    (fV fT : Fin N → ℤ → ℝ) (A B : ReservationSpace m) {δ : Fin N → Fin N → ℕ}
    (hδ : IsFeasibleTransfer A B δ) :
    incurredCost fV fT A B ≤ offlineTransferObj fV fT A B δ := by
  rw [incurredCost_eq_offlineTransferObj_optimalTransfer]
  exact optimalTransfer_spec fV fT A B hδ

/-- Exact variational characterization of `incurredCost fV fT A B` as the finite infimum over
`feasibleTransferFinset A B`. -/
theorem incurredCost_eq_inf' {N : ℕ} {m : Fin N → ℕ} (fV fT : Fin N → ℤ → ℝ)
    (A B : ReservationSpace m) :
    incurredCost fV fT A B =
      (feasibleTransferFinset A B).inf' (feasibleTransferFinset_nonempty A B)
        (offlineTransferObj fV fT A B) := by
  rw [incurredCost_eq_offlineTransferObj_optimalTransfer]
  refine le_antisymm ?_
    (Finset.inf'_le _ (optimalTransfer_mem_feasibleTransferFinset fV fT A B))
  exact Finset.le_inf' _ _ fun δ hδ ↦
    optimalTransfer_spec fV fT A B (mem_feasibleTransferFinset_iff.1 hδ)

/-- Nonnegativity of `reservationCost` when all server reservation cost functions are
nonnegative. -/
theorem reservationCost_nonneg {N : ℕ} {m : Fin N → ℕ} {fR : Fin N → ℤ → ℝ}
    (hfR : ∀ n x, 0 ≤ fR n x) (A : ReservationSpace m) :
    0 ≤ reservationCost fR A :=
  Finset.sum_nonneg fun n _ ↦ hfR n (A n : ℕ)

/-- Nonnegativity of `violationCost` when all server violation cost functions are nonnegative. -/
theorem violationCost_nonneg {N : ℕ} {m : Fin N → ℕ} {fV : Fin N → ℤ → ℝ}
    (hfV : ∀ n x, 0 ≤ fV n x) (fT : Fin N → ℤ → ℝ) (A B : ReservationSpace m) :
    0 ≤ violationCost fV fT A B := by
  rw [violationCost_def, violationCostWith_def]
  exact Finset.sum_nonneg fun n _ ↦ hfV n _

/-- Nonnegativity of `transferCost` when all server transfer cost functions are nonnegative. -/
theorem transferCost_nonneg {N : ℕ} {m : Fin N → ℕ} (fV : Fin N → ℤ → ℝ)
    {fT : Fin N → ℤ → ℝ} (hfT : ∀ n x, 0 ≤ fT n x) (A B : ReservationSpace m) :
    0 ≤ transferCost fV fT A B := by
  rw [transferCost_def, transferCostWith_def]
  exact Finset.sum_nonneg fun n _ ↦ Finset.sum_nonneg fun _ _ ↦ hfT n _

/-- Nonnegativity of `incurredCost` when violation and transfer cost functions are nonnegative. -/
theorem incurredCost_nonneg {N : ℕ} {m : Fin N → ℕ} {fV fT : Fin N → ℤ → ℝ}
    (hfV : ∀ n x, 0 ≤ fV n x) (hfT : ∀ n x, 0 ≤ fT n x) (A B : ReservationSpace m) :
    0 ≤ incurredCost fV fT A B :=
  add_nonneg (violationCost_nonneg hfV fT A B) (transferCost_nonneg fV hfT A B)

end OfflineTransfer

section SimplexExpectations

/-- Expected reservation cost `∑ a, P a * reservationCost fR a` under a simplex vector `P`. -/
def expectedReservationCost {N : ℕ} {m : Fin N → ℕ} (fR : Fin N → ℤ → ℝ)
    (P : EuclideanSpace ℝ (ReservationSpace m)) : ℝ :=
  ∑ a : ReservationSpace m, P a * reservationCost fR a

theorem expectedReservationCost_def {N : ℕ} {m : Fin N → ℕ} (fR : Fin N → ℤ → ℝ)
    (P : EuclideanSpace ℝ (ReservationSpace m)) :
    expectedReservationCost fR P = ∑ a : ReservationSpace m, P a * reservationCost fR a := by
  rfl

/-- Conditional expected transfer cost `∑ a, P a * transferCost fV fT a b` given job requests
`b`. -/
noncomputable def expectedTransferCost {N : ℕ} {m : Fin N → ℕ} (fV fT : Fin N → ℤ → ℝ)
    (P : EuclideanSpace ℝ (ReservationSpace m)) (b : ReservationSpace m) : ℝ :=
  ∑ a : ReservationSpace m, P a * transferCost fV fT a b

theorem expectedTransferCost_def {N : ℕ} {m : Fin N → ℕ} (fV fT : Fin N → ℤ → ℝ)
    (P : EuclideanSpace ℝ (ReservationSpace m)) (b : ReservationSpace m) :
    expectedTransferCost fV fT P b = ∑ a : ReservationSpace m, P a * transferCost fV fT a b := by
  rfl

/-- Conditional expected violation cost `∑ a, P a * violationCost fV fT a b` given job requests
`b`. -/
noncomputable def expectedViolationCost {N : ℕ} {m : Fin N → ℕ} (fV fT : Fin N → ℤ → ℝ)
    (P : EuclideanSpace ℝ (ReservationSpace m)) (b : ReservationSpace m) : ℝ :=
  ∑ a : ReservationSpace m, P a * violationCost fV fT a b

theorem expectedViolationCost_def {N : ℕ} {m : Fin N → ℕ} (fV fT : Fin N → ℤ → ℝ)
    (P : EuclideanSpace ℝ (ReservationSpace m)) (b : ReservationSpace m) :
    expectedViolationCost fV fT P b = ∑ a : ReservationSpace m, P a * violationCost fV fT a b := by
  rfl

/-- Conditional expected combined violation and transfer cost `∑ a, P a * incurredCost fV fT a b`
given job requests `b`. -/
noncomputable def expectedIncurredCost {N : ℕ} {m : Fin N → ℕ} (fV fT : Fin N → ℤ → ℝ)
    (P : EuclideanSpace ℝ (ReservationSpace m)) (b : ReservationSpace m) : ℝ :=
  ∑ a : ReservationSpace m, P a * incurredCost fV fT a b

theorem expectedIncurredCost_def {N : ℕ} {m : Fin N → ℕ} (fV fT : Fin N → ℤ → ℝ)
    (P : EuclideanSpace ℝ (ReservationSpace m)) (b : ReservationSpace m) :
    expectedIncurredCost fV fT P b = ∑ a : ReservationSpace m, P a * incurredCost fV fT a b := by
  rfl

/-- Decomposition of expected combined incurred cost into expected violation plus transfer costs. -/
theorem expectedIncurredCost_eq_add {N : ℕ} {m : Fin N → ℕ} (fV fT : Fin N → ℤ → ℝ)
    (P : EuclideanSpace ℝ (ReservationSpace m)) (b : ReservationSpace m) :
    expectedIncurredCost fV fT P b =
      expectedViolationCost fV fT P b + expectedTransferCost fV fT P b := by
  simp only [expectedIncurredCost_def, expectedViolationCost_def, expectedTransferCost_def,
    incurredCost_def, mul_add, Finset.sum_add_distrib]

@[simp, grind =]
theorem expectedReservationCost_zero {N : ℕ} {m : Fin N → ℕ} (fR : Fin N → ℤ → ℝ) :
    expectedReservationCost fR (0 : EuclideanSpace ℝ (ReservationSpace m)) = 0 := by
  simp [expectedReservationCost_def]

theorem expectedReservationCost_add {N : ℕ} {m : Fin N → ℕ} (fR : Fin N → ℤ → ℝ)
    (P Q : EuclideanSpace ℝ (ReservationSpace m)) :
    expectedReservationCost fR (P + Q) =
      expectedReservationCost fR P + expectedReservationCost fR Q := by
  simp only [expectedReservationCost_def, PiLp.add_apply, add_mul, Finset.sum_add_distrib]

/-- Linearity of `expectedReservationCost` under vector subtraction on `EuclideanSpace`. -/
theorem expectedReservationCost_sub {N : ℕ} {m : Fin N → ℕ} (fR : Fin N → ℤ → ℝ)
    (P Q : EuclideanSpace ℝ (ReservationSpace m)) :
    expectedReservationCost fR (P - Q) =
      expectedReservationCost fR P - expectedReservationCost fR Q := by
  simp only [expectedReservationCost_def, PiLp.sub_apply, sub_mul, Finset.sum_sub_distrib]

theorem expectedReservationCost_smul {N : ℕ} {m : Fin N → ℕ} (fR : Fin N → ℤ → ℝ)
    (c : ℝ) (P : EuclideanSpace ℝ (ReservationSpace m)) :
    expectedReservationCost fR (c • P) = c * expectedReservationCost fR P := by
  simp only [expectedReservationCost_def, PiLp.smul_apply, smul_eq_mul, mul_assoc,
    ← Finset.mul_sum]

@[simp, grind =]
theorem expectedIncurredCost_zero {N : ℕ} {m : Fin N → ℕ} (fV fT : Fin N → ℤ → ℝ)
    (b : ReservationSpace m) :
    expectedIncurredCost fV fT (0 : EuclideanSpace ℝ (ReservationSpace m)) b = 0 := by
  simp [expectedIncurredCost_def]

theorem expectedIncurredCost_add {N : ℕ} {m : Fin N → ℕ} (fV fT : Fin N → ℤ → ℝ)
    (P Q : EuclideanSpace ℝ (ReservationSpace m)) (b : ReservationSpace m) :
    expectedIncurredCost fV fT (P + Q) b =
      expectedIncurredCost fV fT P b + expectedIncurredCost fV fT Q b := by
  simp only [expectedIncurredCost_def, PiLp.add_apply, add_mul, Finset.sum_add_distrib]

theorem expectedIncurredCost_sub {N : ℕ} {m : Fin N → ℕ} (fV fT : Fin N → ℤ → ℝ)
    (P Q : EuclideanSpace ℝ (ReservationSpace m)) (b : ReservationSpace m) :
    expectedIncurredCost fV fT (P - Q) b =
      expectedIncurredCost fV fT P b - expectedIncurredCost fV fT Q b := by
  simp only [expectedIncurredCost_def, PiLp.sub_apply, sub_mul, Finset.sum_sub_distrib]

theorem expectedIncurredCost_smul {N : ℕ} {m : Fin N → ℕ} (fV fT : Fin N → ℤ → ℝ)
    (c : ℝ) (P : EuclideanSpace ℝ (ReservationSpace m)) (b : ReservationSpace m) :
    expectedIncurredCost fV fT (c • P) b = c * expectedIncurredCost fV fT P b := by
  simp only [expectedIncurredCost_def, PiLp.smul_apply, smul_eq_mul, mul_assoc,
    ← Finset.mul_sum]

/-- Inner-product representation of `expectedReservationCost` on `EuclideanSpace`. -/
theorem expectedReservationCost_eq_inner {N : ℕ} {m : Fin N → ℕ} (fR : Fin N → ℤ → ℝ)
    (P : EuclideanSpace ℝ (ReservationSpace m)) :
    expectedReservationCost fR P = ⟪P, WithLp.toLp 2 (reservationCost fR)⟫ := by
  simp only [expectedReservationCost_def, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  exact Finset.sum_congr rfl fun a _ ↦ mul_comm _ _

/-- Inner-product representation of `expectedIncurredCost` on `EuclideanSpace`. -/
theorem expectedIncurredCost_eq_inner {N : ℕ} {m : Fin N → ℕ} (fV fT : Fin N → ℤ → ℝ)
    (P : EuclideanSpace ℝ (ReservationSpace m)) (b : ReservationSpace m) :
    expectedIncurredCost fV fT P b =
      ⟪P, WithLp.toLp 2 (fun a ↦ incurredCost fV fT a b)⟫ := by
  simp only [expectedIncurredCost_def, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  exact Finset.sum_congr rfl fun a _ ↦ mul_comm _ _

/-- Continuity of `expectedReservationCost fR` on `EuclideanSpace ℝ (ReservationSpace m)`. -/
theorem continuous_expectedReservationCost {N : ℕ} {m : Fin N → ℕ} (fR : Fin N → ℤ → ℝ) :
    Continuous (expectedReservationCost (m := m) fR) := by
  unfold expectedReservationCost
  exact continuous_finsetSum _ fun a _ ↦
    (PiLp.continuous_apply 2 _ a).mul continuous_const

/-- Continuity of `P ↦ expectedIncurredCost fV fT P b` on
`EuclideanSpace ℝ (ReservationSpace m)`. -/
theorem continuous_expectedIncurredCost {N : ℕ} {m : Fin N → ℕ} (fV fT : Fin N → ℤ → ℝ)
    (b : ReservationSpace m) :
    Continuous (fun P ↦ expectedIncurredCost fV fT P b) := by
  unfold expectedIncurredCost
  exact continuous_finsetSum _ fun a _ ↦
    (PiLp.continuous_apply 2 _ a).mul continuous_const

/-- Dirac point-mass vector `δ_a ∈ EuclideanSpace ℝ R` concentrated at `a`. -/
noncomputable def simplexDirac {R : Type*} (a : R) : EuclideanSpace ℝ R :=
  WithLp.toLp 2 fun x ↦ by classical exact if x = a then (1 : ℝ) else 0

theorem simplexDirac_def {R : Type*} (a : R) :
    simplexDirac a = WithLp.toLp 2 fun x ↦ by classical exact if x = a then (1 : ℝ) else 0 := by
  rfl

@[simp, grind =]
theorem simplexDirac_apply {R : Type*} (a x : R) :
    simplexDirac a x = by classical exact if x = a then (1 : ℝ) else 0 := by rfl

/-- Every Dirac point-mass vector `simplexDirac a` belongs to `stdSimplex R`. -/
theorem simplexDirac_mem_stdSimplex {R : Type*} [Fintype R] (a : R) :
    simplexDirac a ∈ Optimization.stdSimplex R := by
  classical
  rw [mem_stdSimplex_iff]
  refine ⟨fun x ↦ ?_, ?_⟩
  · simp only [simplexDirac_apply]
    split_ifs <;> norm_num
  · simp [simplexDirac_apply]

@[simp, grind =]
theorem expectedReservationCost_simplexDirac {N : ℕ} {m : Fin N → ℕ} (fR : Fin N → ℤ → ℝ)
    (a : ReservationSpace m) :
    expectedReservationCost fR (simplexDirac a) = reservationCost fR a := by
  classical
  simp [expectedReservationCost_def, simplexDirac_apply]

@[simp, grind =]
theorem expectedTransferCost_simplexDirac {N : ℕ} {m : Fin N → ℕ} (fV fT : Fin N → ℤ → ℝ)
    (a b : ReservationSpace m) :
    expectedTransferCost fV fT (simplexDirac a) b = transferCost fV fT a b := by
  classical
  simp [expectedTransferCost_def, simplexDirac_apply]

@[simp, grind =]
theorem expectedViolationCost_simplexDirac {N : ℕ} {m : Fin N → ℕ} (fV fT : Fin N → ℤ → ℝ)
    (a b : ReservationSpace m) :
    expectedViolationCost fV fT (simplexDirac a) b = violationCost fV fT a b := by
  classical
  simp [expectedViolationCost_def, simplexDirac_apply]

@[simp, grind =]
theorem expectedIncurredCost_simplexDirac {N : ℕ} {m : Fin N → ℕ} (fV fT : Fin N → ℤ → ℝ)
    (a b : ReservationSpace m) :
    expectedIncurredCost fV fT (simplexDirac a) b = incurredCost fV fT a b := by
  classical
  simp [expectedIncurredCost_def, simplexDirac_apply]

/-- Every coordinate of a vector `P ∈ stdSimplex d` is bounded above by `1`. -/
theorem coord_le_one_of_mem_stdSimplex {d : Type*} [Fintype d] {P : EuclideanSpace ℝ d}
    (hP : P ∈ Optimization.stdSimplex d) (i : d) : P i ≤ 1 := by
  calc P i ≤ ∑ j, P j := Finset.single_le_sum (fun j _ ↦ hP.1 j) (Finset.mem_univ i)
    _ = 1 := hP.2

/-- Every vector `P ∈ stdSimplex d` has squared Euclidean norm at most `1`. -/
theorem norm_sq_le_one_of_mem_stdSimplex {d : Type*} [Fintype d] {P : EuclideanSpace ℝ d}
    (hP : P ∈ Optimization.stdSimplex d) : ‖P‖ ^ 2 ≤ 1 := by
  rw [EuclideanSpace.norm_sq_eq]
  calc ∑ i, ‖P i‖ ^ 2
      = ∑ i, P i ^ 2 := Finset.sum_congr rfl fun i _ ↦ Real.norm_eq_abs _ ▸ sq_abs (P i)
    _ ≤ ∑ i, P i := Finset.sum_le_sum fun i _ ↦ by
        nlinarith [hP.1 i, coord_le_one_of_mem_stdSimplex hP i]
    _ = 1 := hP.2

/-- Squared Euclidean diameter bound on the probability simplex: `‖P - Q‖ ^ 2 ≤ 2` for all
`P, Q ∈ stdSimplex d`. -/
theorem norm_sub_sq_le_two_of_mem_stdSimplex {d : Type*} [Fintype d]
    {P Q : EuclideanSpace ℝ d} (hP : P ∈ Optimization.stdSimplex d)
    (hQ : Q ∈ Optimization.stdSimplex d) :
    ‖P - Q‖ ^ 2 ≤ 2 := by
  have hinner : 0 ≤ ⟪P, Q⟫ := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hQ.1 i) (hP.1 i)
  rw [norm_sub_sq_real]
  linarith [norm_sq_le_one_of_mem_stdSimplex hP, norm_sq_le_one_of_mem_stdSimplex hQ]

/-- Canonical probability mass function (`PMF d`) induced by a simplex vector `P ∈ stdSimplex d`. -/
noncomputable def simplexToPMF {d : Type*} [Fintype d] (P : EuclideanSpace ℝ d)
    (hP : P ∈ Optimization.stdSimplex d) : PMF d :=
  ⟨fun a ↦ ENNReal.ofReal (P a), by
    have hsum : (∑ a : d, ENNReal.ofReal (P a)) = 1 := by
      rw [← ENNReal.ofReal_sum_of_nonneg fun a _ ↦ hP.1 a, hP.2, ENNReal.ofReal_one]
    exact hsum ▸ hasSum_fintype fun a : d ↦ ENNReal.ofReal (P a)⟩

theorem simplexToPMF_apply {d : Type*} [Fintype d] (P : EuclideanSpace ℝ d)
    (hP : P ∈ Optimization.stdSimplex d) (a : d) :
    simplexToPMF P hP a = ENNReal.ofReal (P a) := by rfl

@[simp, grind =]
theorem toReal_simplexToPMF_apply {d : Type*} [Fintype d] (P : EuclideanSpace ℝ d)
    (hP : P ∈ Optimization.stdSimplex d) (a : d) :
    (simplexToPMF P hP a : ℝ≥0∞).toReal = P a :=
  ENNReal.toReal_ofReal (hP.1 a)

/-- Bochner expectation under `(simplexToPMF P hP).toMeasure` equals the finite simplex-weighted
sum `∑ a, P a * g a`. -/
theorem integral_simplexToPMF {d : Type*} [Fintype d] [MeasurableSpace d]
    [MeasurableSingletonClass d] (P : EuclideanSpace ℝ d)
    (hP : P ∈ Optimization.stdSimplex d) (g : d → ℝ) :
    ∫ a, g a ∂(simplexToPMF P hP).toMeasure = ∑ a, P a * g a := by
  rw [PMF.integral_eq_sum]
  simp only [toReal_simplexToPMF_apply, smul_eq_mul]

/-- Bochner integral representation of `expectedReservationCost fR P` via `simplexToPMF`. -/
theorem integral_reservationCost_simplexToPMF {N : ℕ} {m : Fin N → ℕ}
    (fR : Fin N → ℤ → ℝ) (P : EuclideanSpace ℝ (ReservationSpace m))
    (hP : P ∈ Optimization.stdSimplex (ReservationSpace m)) :
    ∫ a, reservationCost fR a ∂(simplexToPMF P hP).toMeasure =
      expectedReservationCost fR P :=
  integral_simplexToPMF P hP (reservationCost fR)

/-- Bochner integral representation of `expectedIncurredCost fV fT P b` via `simplexToPMF`. -/
theorem integral_incurredCost_simplexToPMF {N : ℕ} {m : Fin N → ℕ}
    (fV fT : Fin N → ℤ → ℝ) (P : EuclideanSpace ℝ (ReservationSpace m))
    (hP : P ∈ Optimization.stdSimplex (ReservationSpace m)) (b : ReservationSpace m) :
    ∫ a, incurredCost fV fT a b ∂(simplexToPMF P hP).toMeasure =
      expectedIncurredCost fV fT P b :=
  integral_simplexToPMF P hP fun a ↦ incurredCost fV fT a b

end SimplexExpectations

section BenchmarksAndRegrets

/-- Feasibility of a static reservation `A` for the deterministic `K`-slot benchmark over horizon
`T`: `∑ k ∈ Icc t (t + K - 1), incurredCost fV fT A (b k) ≤ K * v` on every window start
`t ∈ Icc 1 (T - K + 1)`. -/
def IsDeterministicKFeasible {N : ℕ} {m : Fin N → ℕ} (fV fT : Fin N → ℤ → ℝ)
    (b : ℕ → ReservationSpace m) (v : ℝ) (K T : ℕ) (A : ReservationSpace m) : Prop :=
  ∀ t ∈ Finset.Icc 1 (T - K + 1),
    ∑ k ∈ Finset.Icc t (t + K - 1), incurredCost fV fT A (b k) ≤ (K : ℝ) * v

@[simp, grind =]
theorem isDeterministicKFeasible_iff {N : ℕ} {m : Fin N → ℕ} {fV fT : Fin N → ℤ → ℝ}
    {b : ℕ → ReservationSpace m} {v : ℝ} {K T : ℕ} {A : ReservationSpace m} :
    IsDeterministicKFeasible fV fT b v K T A ↔
      ∀ t ∈ Finset.Icc 1 (T - K + 1),
        ∑ k ∈ Finset.Icc t (t + K - 1), incurredCost fV fT A (b k) ≤ (K : ℝ) * v :=
  Iff.rfl

/-- Optimality of a static reservation `A_star` for the deterministic `K`-slot hindsight
problem. -/
def IsDeterministicKOptimal {N : ℕ} {m : Fin N → ℕ} (fR fV fT : Fin N → ℤ → ℝ)
    (b : ℕ → ReservationSpace m) (v : ℝ) (K T : ℕ) (A_star : ReservationSpace m) : Prop :=
  IsDeterministicKFeasible fV fT b v K T A_star ∧
    ∀ A, IsDeterministicKFeasible fV fT b v K T A →
      reservationCost fR A_star ≤ reservationCost fR A

@[simp, grind =]
theorem isDeterministicKOptimal_iff {N : ℕ} {m : Fin N → ℕ} {fR fV fT : Fin N → ℤ → ℝ}
    {b : ℕ → ReservationSpace m} {v : ℝ} {K T : ℕ} {A_star : ReservationSpace m} :
    IsDeterministicKOptimal fR fV fT b v K T A_star ↔
      IsDeterministicKFeasible fV fT b v K T A_star ∧
        ∀ A, IsDeterministicKFeasible fV fT b v K T A →
          reservationCost fR A_star ≤ reservationCost fR A :=
  Iff.rfl

/-- Whenever at least one deterministic `K`-feasible reservation exists, the finite space
`ReservationSpace m` admits an optimal deterministic `K`-benchmark `A_star`. -/
theorem exists_isDeterministicKOptimal {N : ℕ} {m : Fin N → ℕ} (fR : Fin N → ℤ → ℝ)
    {fV fT : Fin N → ℤ → ℝ} {b : ℕ → ReservationSpace m} {v : ℝ} {K T : ℕ}
    (hfeas : ∃ A, IsDeterministicKFeasible fV fT b v K T A) :
    ∃ A_star, IsDeterministicKOptimal fR fV fT b v K T A_star := by
  classical
  obtain ⟨A₀, hA₀⟩ := hfeas
  let S : Finset (ReservationSpace m) :=
    {A ∈ Finset.univ | IsDeterministicKFeasible fV fT b v K T A}
  have hne : S.Nonempty := ⟨A₀, Finset.mem_filter.2 ⟨Finset.mem_univ A₀, hA₀⟩⟩
  obtain ⟨A_star, hmem, hmin⟩ := Finset.exists_min_image S (reservationCost fR) hne
  exact ⟨A_star, (Finset.mem_filter.1 hmem).2,
    fun A hA ↦ hmin A (Finset.mem_filter.2 ⟨Finset.mem_univ A, hA⟩)⟩

/-- Realized `K`-benchmark regret
`∑ t ∈ Icc 1 T, (reservationCost fR (A_seq t) - reservationCost fR A_star)` of a reservation
sequence `A_seq` against a static benchmark `A_star`. -/
def randomizedRegret {N : ℕ} {m : Fin N → ℕ} (fR : Fin N → ℤ → ℝ)
    (A_seq : ℕ → ReservationSpace m) (A_star : ReservationSpace m) (T : ℕ) : ℝ :=
  ∑ t ∈ Finset.Icc 1 T, (reservationCost fR (A_seq t) - reservationCost fR A_star)

theorem randomizedRegret_def {N : ℕ} {m : Fin N → ℕ} (fR : Fin N → ℤ → ℝ)
    (A_seq : ℕ → ReservationSpace m) (A_star : ReservationSpace m) (T : ℕ) :
    randomizedRegret fR A_seq A_star T =
      ∑ t ∈ Finset.Icc 1 T, (reservationCost fR (A_seq t) - reservationCost fR A_star) := by rfl

/-- Feasibility of a stationary distribution `P ∈ stdSimplex (ReservationSpace m)` for the
randomized `K`-slot benchmark over horizon `T`. -/
def IsRandomizedKFeasible {N : ℕ} {m : Fin N → ℕ} (fV fT : Fin N → ℤ → ℝ)
    (b : ℕ → ReservationSpace m) (v : ℝ) (K T : ℕ)
    (P : EuclideanSpace ℝ (ReservationSpace m)) : Prop :=
  P ∈ Optimization.stdSimplex (ReservationSpace m) ∧
    ∀ t ∈ Finset.Icc 1 (T - K + 1),
      ∑ k ∈ Finset.Icc t (t + K - 1), expectedIncurredCost fV fT P (b k) ≤ (K : ℝ) * v

@[simp, grind =]
theorem isRandomizedKFeasible_iff {N : ℕ} {m : Fin N → ℕ} {fV fT : Fin N → ℤ → ℝ}
    {b : ℕ → ReservationSpace m} {v : ℝ} {K T : ℕ}
    {P : EuclideanSpace ℝ (ReservationSpace m)} :
    IsRandomizedKFeasible fV fT b v K T P ↔
      P ∈ Optimization.stdSimplex (ReservationSpace m) ∧
        ∀ t ∈ Finset.Icc 1 (T - K + 1),
          ∑ k ∈ Finset.Icc t (t + K - 1), expectedIncurredCost fV fT P (b k) ≤ (K : ℝ) * v :=
  Iff.rfl

/-- Embedding a deterministic `K`-feasible static reservation `A` as a Dirac distribution
`simplexDirac A` yields a randomized `K`-feasible distribution. -/
theorem isRandomizedKFeasible_simplexDirac {N : ℕ} {m : Fin N → ℕ} {fV fT : Fin N → ℤ → ℝ}
    {b : ℕ → ReservationSpace m} {v : ℝ} {K T : ℕ} {A : ReservationSpace m}
    (hA : IsDeterministicKFeasible fV fT b v K T A) :
    IsRandomizedKFeasible fV fT b v K T (simplexDirac A) := by
  refine ⟨simplexDirac_mem_stdSimplex A, fun t ht ↦ ?_⟩
  simpa only [expectedIncurredCost_simplexDirac] using hA t ht

/-- Optimality of a stationary distribution `P_star` for the randomized `K`-slot hindsight
problem over horizon `T`. -/
def IsRandomizedKOptimal {N : ℕ} {m : Fin N → ℕ} (fR fV fT : Fin N → ℤ → ℝ)
    (b : ℕ → ReservationSpace m) (v : ℝ) (K T : ℕ)
    (P_star : EuclideanSpace ℝ (ReservationSpace m)) : Prop :=
  IsRandomizedKFeasible fV fT b v K T P_star ∧
    ∀ P, IsRandomizedKFeasible fV fT b v K T P →
      ∑ _t ∈ Finset.Icc 1 T, expectedReservationCost fR P_star ≤
        ∑ _t ∈ Finset.Icc 1 T, expectedReservationCost fR P

@[simp, grind =]
theorem isRandomizedKOptimal_iff {N : ℕ} {m : Fin N → ℕ} {fR fV fT : Fin N → ℤ → ℝ}
    {b : ℕ → ReservationSpace m} {v : ℝ} {K T : ℕ}
    {P_star : EuclideanSpace ℝ (ReservationSpace m)} :
    IsRandomizedKOptimal fR fV fT b v K T P_star ↔
      IsRandomizedKFeasible fV fT b v K T P_star ∧
        ∀ P, IsRandomizedKFeasible fV fT b v K T P →
          ∑ _t ∈ Finset.Icc 1 T, expectedReservationCost fR P_star ≤
            ∑ _t ∈ Finset.Icc 1 T, expectedReservationCost fR P :=
  Iff.rfl

/-- Whenever the randomized `K`-slot feasible set is nonempty, compactness of `stdSimplex`
intersected with closed linear half-spaces guarantees the existence of an optimal benchmark
distribution `P_star`. -/
theorem exists_isRandomizedKOptimal {N : ℕ} {m : Fin N → ℕ} (fR : Fin N → ℤ → ℝ)
    {fV fT : Fin N → ℤ → ℝ} {b : ℕ → ReservationSpace m} {v : ℝ} {K T : ℕ}
    (hfeas : ∃ P, IsRandomizedKFeasible fV fT b v K T P) :
    ∃ P_star, IsRandomizedKOptimal fR fV fT b v K T P_star := by
  let S : Set (EuclideanSpace ℝ (ReservationSpace m)) :=
    {P | IsRandomizedKFeasible fV fT b v K T P}
  have hS_eq : S = Optimization.stdSimplex (ReservationSpace m) ∩
      ⋂ t ∈ Finset.Icc 1 (T - K + 1),
        {P | ∑ k ∈ Finset.Icc t (t + K - 1), expectedIncurredCost fV fT P (b k) ≤ (K : ℝ) * v} := by
    ext P
    simp [S, IsRandomizedKFeasible]
  have hclosed : IsClosed
      (⋂ t ∈ Finset.Icc 1 (T - K + 1),
        {P : EuclideanSpace ℝ (ReservationSpace m) |
          ∑ k ∈ Finset.Icc t (t + K - 1), expectedIncurredCost fV fT P (b k) ≤ (K : ℝ) * v}) :=
    isClosed_biInter fun t _ ↦ isClosed_le
      (continuous_finsetSum _ fun k _ ↦ continuous_expectedIncurredCost fV fT (b k))
      continuous_const
  have hcompact : IsCompact S := by
    rw [hS_eq]
    exact isCompact_stdSimplex.inter_right hclosed
  have hcont : ContinuousOn
      (fun P : EuclideanSpace ℝ (ReservationSpace m) ↦
        ∑ _t ∈ Finset.Icc 1 T, expectedReservationCost fR P) S :=
    (continuous_finsetSum _ fun _ _ ↦ continuous_expectedReservationCost fR).continuousOn
  obtain ⟨P_star, hP_star, hmin⟩ := hcompact.exists_isMinOn hfeas hcont
  exact ⟨P_star, hP_star, fun P hP ↦ hmin hP⟩

/-- An optimal randomized `K`-benchmark distribution `P_star` achieves cumulative expected
reservation cost no larger than the cumulative reservation cost of any deterministic `K`-feasible
reservation `A`. -/
theorem sum_expectedReservationCost_le_of_isDeterministicKFeasible {N : ℕ} {m : Fin N → ℕ}
    {fR fV fT : Fin N → ℤ → ℝ} {b : ℕ → ReservationSpace m} {v : ℝ} {K T : ℕ}
    {P_star : EuclideanSpace ℝ (ReservationSpace m)} {A : ReservationSpace m}
    (hP : IsRandomizedKOptimal fR fV fT b v K T P_star)
    (hA : IsDeterministicKFeasible fV fT b v K T A) :
    ∑ _t ∈ Finset.Icc 1 T, expectedReservationCost fR P_star ≤
      ∑ _t ∈ Finset.Icc 1 T, reservationCost fR A := by
  have hle := hP.2 (simplexDirac A) (isRandomizedKFeasible_simplexDirac hA)
  simpa only [expectedReservationCost_simplexDirac] using hle

/-- Deterministic `K`-benchmark regret
`∑ t ∈ Icc 1 T, (expectedReservationCost fR (P_seq t) - expectedReservationCost fR P_star)`. -/
def deterministicRegret {N : ℕ} {m : Fin N → ℕ} (fR : Fin N → ℤ → ℝ)
    (P_seq : ℕ → EuclideanSpace ℝ (ReservationSpace m))
    (P_star : EuclideanSpace ℝ (ReservationSpace m)) (T : ℕ) : ℝ :=
  ∑ t ∈ Finset.Icc 1 T,
    (expectedReservationCost fR (P_seq t) - expectedReservationCost fR P_star)

theorem deterministicRegret_def {N : ℕ} {m : Fin N → ℕ} (fR : Fin N → ℤ → ℝ)
    (P_seq : ℕ → EuclideanSpace ℝ (ReservationSpace m))
    (P_star : EuclideanSpace ℝ (ReservationSpace m)) (T : ℕ) :
    deterministicRegret fR P_seq P_star T =
      ∑ t ∈ Finset.Icc 1 T,
        (expectedReservationCost fR (P_seq t) - expectedReservationCost fR P_star) := by rfl

/-- Comparison of realized `randomizedRegret` against `deterministicRegret` plus the cumulative
martingale-difference fluctuation `∑ t ∈ Icc 1 T, (C_R(A_t) - 𝔼_{P_t}[C_R(A)])`. -/
theorem randomizedRegret_le_deterministicRegret_add_sum {N : ℕ} {m : Fin N → ℕ}
    {fR fV fT : Fin N → ℤ → ℝ} {b : ℕ → ReservationSpace m} {v : ℝ} {K T : ℕ}
    (A_seq : ℕ → ReservationSpace m)
    (P_seq : ℕ → EuclideanSpace ℝ (ReservationSpace m))
    {P_star : EuclideanSpace ℝ (ReservationSpace m)} {A_star : ReservationSpace m}
    (hP : IsRandomizedKOptimal fR fV fT b v K T P_star)
    (hA : IsDeterministicKFeasible fV fT b v K T A_star) :
    randomizedRegret fR A_seq A_star T ≤
      deterministicRegret fR P_seq P_star T +
        ∑ t ∈ Finset.Icc 1 T,
          (reservationCost fR (A_seq t) - expectedReservationCost fR (P_seq t)) := by
  have hbench := sum_expectedReservationCost_le_of_isDeterministicKFeasible hP hA
  rw [randomizedRegret_def, deterministicRegret_def, Finset.sum_sub_distrib,
    Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  linarith

/-- Expected cumulative constraint violation
`Υ_T = ∑ t ∈ Icc 1 T, (expectedIncurredCost fV fT (P_seq t) (b t) - v)`. -/
noncomputable def cumulativeViolation {N : ℕ} {m : Fin N → ℕ} (fV fT : Fin N → ℤ → ℝ)
    (P_seq : ℕ → EuclideanSpace ℝ (ReservationSpace m))
    (b : ℕ → ReservationSpace m) (v : ℝ) (T : ℕ) : ℝ :=
  ∑ t ∈ Finset.Icc 1 T, (expectedIncurredCost fV fT (P_seq t) (b t) - v)

theorem cumulativeViolation_def {N : ℕ} {m : Fin N → ℕ} (fV fT : Fin N → ℤ → ℝ)
    (P_seq : ℕ → EuclideanSpace ℝ (ReservationSpace m))
    (b : ℕ → ReservationSpace m) (v : ℝ) (T : ℕ) :
    cumulativeViolation fV fT P_seq b v T =
      ∑ t ∈ Finset.Icc 1 T, (expectedIncurredCost fV fT (P_seq t) (b t) - v) := by rfl

/-- Lagged expected cumulative constraint violation
`∑ t ∈ Icc 1 T, (expectedIncurredCost fV fT (P_seq t) (b (t - 1)) - v)`. -/
noncomputable def laggedCumulativeViolation {N : ℕ} {m : Fin N → ℕ} (fV fT : Fin N → ℤ → ℝ)
    (P_seq : ℕ → EuclideanSpace ℝ (ReservationSpace m))
    (b : ℕ → ReservationSpace m) (v : ℝ) (T : ℕ) : ℝ :=
  ∑ t ∈ Finset.Icc 1 T, (expectedIncurredCost fV fT (P_seq t) (b (t - 1)) - v)

theorem laggedCumulativeViolation_def {N : ℕ} {m : Fin N → ℕ} (fV fT : Fin N → ℤ → ℝ)
    (P_seq : ℕ → EuclideanSpace ℝ (ReservationSpace m))
    (b : ℕ → ReservationSpace m) (v : ℝ) (T : ℕ) :
    laggedCumulativeViolation fV fT P_seq b v T =
      ∑ t ∈ Finset.Icc 1 T, (expectedIncurredCost fV fT (P_seq t) (b (t - 1)) - v) := by rfl

end BenchmarksAndRegrets

section StandingAssumptions

/-- Uniform bound `Θ` on reservation, transfer, and violation costs across all reservation and
job-request profiles. -/
def IsCostBounded {N : ℕ} (m : Fin N → ℕ) (fR fV fT : Fin N → ℤ → ℝ) (Θ : ℝ) : Prop :=
  (∀ a : ReservationSpace m, |reservationCost fR a| ≤ Θ) ∧
    (∀ a b : ReservationSpace m, |transferCost fV fT a b| ≤ Θ) ∧
    (∀ a b : ReservationSpace m, |violationCost fV fT a b| ≤ Θ)

@[simp, grind =]
theorem isCostBounded_iff {N : ℕ} {m : Fin N → ℕ} {fR fV fT : Fin N → ℤ → ℝ} {Θ : ℝ} :
    IsCostBounded m fR fV fT Θ ↔
      (∀ a : ReservationSpace m, |reservationCost fR a| ≤ Θ) ∧
        (∀ a b : ReservationSpace m, |transferCost fV fT a b| ≤ Θ) ∧
        (∀ a b : ReservationSpace m, |violationCost fV fT a b| ≤ Θ) :=
  Iff.rfl

/-- Under `IsCostBounded m fR fV fT Θ` on a nonempty reservation space, `0 ≤ Θ`. -/
theorem nonneg_of_isCostBounded {N : ℕ} {m : Fin N → ℕ} [Nonempty (ReservationSpace m)]
    {fR fV fT : Fin N → ℤ → ℝ} {Θ : ℝ} (hB : IsCostBounded m fR fV fT Θ) :
    0 ≤ Θ := by
  obtain ⟨a₀⟩ := ‹Nonempty (ReservationSpace m)›
  exact (abs_nonneg _).trans (hB.1 a₀)

/-- Under `IsCostBounded m fR fV fT Θ`, the combined incurred cost satisfies
`|incurredCost fV fT a b| ≤ 2 * Θ`. -/
theorem abs_incurredCost_le_two_mul {N : ℕ} {m : Fin N → ℕ} {fR fV fT : Fin N → ℤ → ℝ}
    {Θ : ℝ} (hB : IsCostBounded m fR fV fT Θ) (a b : ReservationSpace m) :
    |incurredCost fV fT a b| ≤ 2 * Θ := by
  rw [incurredCost_def]
  calc |violationCost fV fT a b + transferCost fV fT a b|
      ≤ |violationCost fV fT a b| + |transferCost fV fT a b| := abs_add_le _ _
    _ ≤ Θ + Θ := add_le_add (hB.2.2 a b) (hB.2.1 a b)
    _ = 2 * Θ := by ring

private lemma abs_simplex_sum_le {d : Type*} [Fintype d] {P : EuclideanSpace ℝ d}
    {g : d → ℝ} {M : ℝ} (hP : P ∈ Optimization.stdSimplex d) (hg : ∀ a, |g a| ≤ M) :
    |∑ a, P a * g a| ≤ M := by
  calc |∑ a, P a * g a|
      ≤ ∑ a, |P a * g a| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ a, P a * |g a| := Finset.sum_congr rfl fun a _ ↦ by
        rw [abs_mul, abs_of_nonneg (hP.1 a)]
    _ ≤ ∑ a, P a * M := Finset.sum_le_sum fun a _ ↦
        mul_le_mul_of_nonneg_left (hg a) (hP.1 a)
    _ = (∑ a, P a) * M := (Finset.sum_mul _ _ _).symm
    _ = M := by rw [hP.2, one_mul]

/-- Simplex expectation bound `|expectedReservationCost fR P| ≤ Θ` under `IsCostBounded`. -/
theorem abs_expectedReservationCost_le {N : ℕ} {m : Fin N → ℕ} {fR fV fT : Fin N → ℤ → ℝ}
    {Θ : ℝ} {P : EuclideanSpace ℝ (ReservationSpace m)} (hB : IsCostBounded m fR fV fT Θ)
    (hP : P ∈ Optimization.stdSimplex (ReservationSpace m)) :
    |expectedReservationCost fR P| ≤ Θ :=
  abs_simplex_sum_le hP hB.1

/-- Simplex expectation bound `|expectedTransferCost fV fT P b| ≤ Θ` under `IsCostBounded`. -/
theorem abs_expectedTransferCost_le {N : ℕ} {m : Fin N → ℕ} {fR fV fT : Fin N → ℤ → ℝ}
    {Θ : ℝ} {P : EuclideanSpace ℝ (ReservationSpace m)} (hB : IsCostBounded m fR fV fT Θ)
    (hP : P ∈ Optimization.stdSimplex (ReservationSpace m)) (b : ReservationSpace m) :
    |expectedTransferCost fV fT P b| ≤ Θ :=
  abs_simplex_sum_le hP fun a ↦ hB.2.1 a b

/-- Simplex expectation bound `|expectedViolationCost fV fT P b| ≤ Θ` under `IsCostBounded`. -/
theorem abs_expectedViolationCost_le {N : ℕ} {m : Fin N → ℕ} {fR fV fT : Fin N → ℤ → ℝ}
    {Θ : ℝ} {P : EuclideanSpace ℝ (ReservationSpace m)} (hB : IsCostBounded m fR fV fT Θ)
    (hP : P ∈ Optimization.stdSimplex (ReservationSpace m)) (b : ReservationSpace m) :
    |expectedViolationCost fV fT P b| ≤ Θ :=
  abs_simplex_sum_le hP fun a ↦ hB.2.2 a b

/-- Simplex expectation bound `|expectedIncurredCost fV fT P b| ≤ 2 * Θ` under `IsCostBounded`. -/
theorem abs_expectedIncurredCost_le {N : ℕ} {m : Fin N → ℕ} {fR fV fT : Fin N → ℤ → ℝ}
    {Θ : ℝ} {P : EuclideanSpace ℝ (ReservationSpace m)} (hB : IsCostBounded m fR fV fT Θ)
    (hP : P ∈ Optimization.stdSimplex (ReservationSpace m)) (b : ReservationSpace m) :
    |expectedIncurredCost fV fT P b| ≤ 2 * Θ :=
  abs_simplex_sum_le hP fun a ↦ abs_incurredCost_le_two_mul hB a b

/-- When server reservation costs are nonnegative and `IsCostBounded m fR fV fT Θ` holds,
`0 ≤ expectedReservationCost fR P ≤ Θ` for every `P ∈ stdSimplex (ReservationSpace m)`. -/
theorem expectedReservationCost_mem_Icc {N : ℕ} {m : Fin N → ℕ} {fR fV fT : Fin N → ℤ → ℝ}
    {Θ : ℝ} {P : EuclideanSpace ℝ (ReservationSpace m)} (hfR : ∀ n x, 0 ≤ fR n x)
    (hB : IsCostBounded m fR fV fT Θ)
    (hP : P ∈ Optimization.stdSimplex (ReservationSpace m)) :
    expectedReservationCost fR P ∈ Set.Icc 0 Θ :=
  ⟨Finset.sum_nonneg fun a _ ↦ mul_nonneg (hP.1 a) (reservationCost_nonneg hfR a),
    (le_abs_self _).trans (abs_expectedReservationCost_le hB hP)⟩

/-- Difference bound `|expectedReservationCost fR P - expectedReservationCost fR Q| ≤ Θ` on
`stdSimplex` when `fR ≥ 0` and `IsCostBounded m fR fV fT Θ`. -/
theorem abs_expectedReservationCost_sub_le {N : ℕ} {m : Fin N → ℕ}
    {fR fV fT : Fin N → ℤ → ℝ} {Θ : ℝ} {P Q : EuclideanSpace ℝ (ReservationSpace m)}
    (hfR : ∀ n x, 0 ≤ fR n x) (hB : IsCostBounded m fR fV fT Θ)
    (hP : P ∈ Optimization.stdSimplex (ReservationSpace m))
    (hQ : Q ∈ Optimization.stdSimplex (ReservationSpace m)) :
    |expectedReservationCost fR P - expectedReservationCost fR Q| ≤ Θ := by
  have hP_mem := expectedReservationCost_mem_Icc hfR hB hP
  have hQ_mem := expectedReservationCost_mem_Icc hfR hB hQ
  exact abs_le.2 ⟨by linarith [hP_mem.1, hQ_mem.2], by linarith [hP_mem.2, hQ_mem.1]⟩

/-- Centered Euclidean Cauchy–Schwarz Lipschitz bound on `stdSimplex`: subtracting the midpoint
`Θ / 2` exploits `∑ a, (P a - Q a) = 0` to give constant `√|ReservationSpace m| * Θ / 2`. -/
theorem abs_expectedReservationCost_sub_le_norm {N : ℕ} {m : Fin N → ℕ}
    {fR fV fT : Fin N → ℤ → ℝ} {Θ : ℝ} {P Q : EuclideanSpace ℝ (ReservationSpace m)}
    (hfR : ∀ n x, 0 ≤ fR n x) (hB : IsCostBounded m fR fV fT Θ)
    (hP : P ∈ Optimization.stdSimplex (ReservationSpace m))
    (hQ : Q ∈ Optimization.stdSimplex (ReservationSpace m)) :
    |expectedReservationCost fR P - expectedReservationCost fR Q| ≤
      (Real.sqrt (Fintype.card (ReservationSpace m)) * Θ / 2) * ‖P - Q‖ := by
  have hne : (Finset.univ : Finset (ReservationSpace m)).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have h0 : ∑ a : ReservationSpace m, P a = 0 := by simp [hemp]
    linarith [hP.2]
  obtain ⟨a₀, _⟩ := hne
  have hΘ : 0 ≤ Θ := (abs_nonneg _).trans (hB.1 a₀)
  let u : EuclideanSpace ℝ (ReservationSpace m) :=
    WithLp.toLp 2 fun a ↦ reservationCost fR a - Θ / 2
  have hcenter : expectedReservationCost fR P - expectedReservationCost fR Q = ⟪P - Q, u⟫ := by
    rw [← expectedReservationCost_sub, expectedReservationCost_def]
    simp only [u, PiLp.inner_apply, PiLp.sub_apply, RCLike.inner_apply, conj_trivial]
    have hsum_zero : ∑ a : ReservationSpace m, (P a - Q a) * (Θ / 2) = 0 := by
      rw [← Finset.sum_mul, Finset.sum_sub_distrib, hP.2, hQ.2, sub_self, zero_mul]
    calc ∑ a, (P a - Q a) * reservationCost fR a
        = ∑ a, (reservationCost fR a - Θ / 2) * (P a - Q a) +
            ∑ a, (P a - Q a) * (Θ / 2) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun a _ ↦ by ring
      _ = ∑ a, (reservationCost fR a - Θ / 2) * (P a - Q a) := by rw [hsum_zero, add_zero]
  have hu_coord (a : ReservationSpace m) : |reservationCost fR a - Θ / 2| ≤ Θ / 2 := by
    have hnn : 0 ≤ reservationCost fR a := reservationCost_nonneg hfR a
    have hhi : reservationCost fR a ≤ Θ := (le_abs_self _).trans (hB.1 a)
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hu_norm : ‖u‖ ≤ Real.sqrt (Fintype.card (ReservationSpace m)) * Θ / 2 := by
    have hrhs_nn : 0 ≤ Real.sqrt (Fintype.card (ReservationSpace m)) * Θ / 2 := by positivity
    have hsq : ‖u‖ ^ 2 ≤ (Real.sqrt (Fintype.card (ReservationSpace m)) * Θ / 2) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      calc ∑ a : ReservationSpace m, ‖u a‖ ^ 2
          ≤ ∑ _a : ReservationSpace m, (Θ / 2) ^ 2 := Finset.sum_le_sum fun a _ ↦ by
            rw [Real.norm_eq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hu_coord a) 2
        _ = (Fintype.card (ReservationSpace m) : ℝ) * (Θ / 2) ^ 2 := by
          simp [Finset.sum_const, nsmul_eq_mul]
        _ = (Real.sqrt (Fintype.card (ReservationSpace m)) * Θ / 2) ^ 2 := by
          have hcard_sq :
              Real.sqrt (Fintype.card (ReservationSpace m)) ^ 2 =
                (Fintype.card (ReservationSpace m) : ℝ) :=
            Real.sq_sqrt (Nat.cast_nonneg _)
          calc (Fintype.card (ReservationSpace m) : ℝ) * (Θ / 2) ^ 2
              = Real.sqrt (Fintype.card (ReservationSpace m)) ^ 2 * (Θ / 2) ^ 2 := by
                rw [hcard_sq]
            _ = (Real.sqrt (Fintype.card (ReservationSpace m)) * Θ / 2) ^ 2 := by ring
    nlinarith [norm_nonneg u]
  rw [hcenter]
  calc |⟪P - Q, u⟫|
      ≤ ‖P - Q‖ * ‖u‖ := abs_real_inner_le_norm (P - Q) u
    _ ≤ ‖P - Q‖ * (Real.sqrt (Fintype.card (ReservationSpace m)) * Θ / 2) :=
      mul_le_mul_of_nonneg_left hu_norm (norm_nonneg _)
    _ = (Real.sqrt (Fintype.card (ReservationSpace m)) * Θ / 2) * ‖P - Q‖ := mul_comm _ _

/-- Uniform per-slot feasibility of a subset `E ⊆ stdSimplex (ReservationSpace m)` across all
job-request profiles `b`. -/
def IsUniformlyFeasibleSet {N : ℕ} {m : Fin N → ℕ} (fV fT : Fin N → ℤ → ℝ) (v : ℝ)
    (E : Set (EuclideanSpace ℝ (ReservationSpace m))) : Prop :=
  E ⊆ Optimization.stdSimplex (ReservationSpace m) ∧
    ∀ P ∈ E, ∀ b, expectedIncurredCost fV fT P b - v ≤ 0

@[simp, grind =]
theorem isUniformlyFeasibleSet_iff {N : ℕ} {m : Fin N → ℕ} {fV fT : Fin N → ℤ → ℝ} {v : ℝ}
    {E : Set (EuclideanSpace ℝ (ReservationSpace m))} :
    IsUniformlyFeasibleSet fV fT v E ↔
      E ⊆ Optimization.stdSimplex (ReservationSpace m) ∧
        ∀ P ∈ E, ∀ b, expectedIncurredCost fV fT P b - v ≤ 0 :=
  Iff.rfl

/-- Strict Slater feasibility of a probability distribution `P_slater` with slack `η`:
`P_slater ∈ stdSimplex (ReservationSpace m)` and `expectedIncurredCost fV fT P_slater b - v ≤ -η`
for all job-request profiles `b`. -/
def IsSlaterDist {N : ℕ} {m : Fin N → ℕ} (fV fT : Fin N → ℤ → ℝ) (v η : ℝ)
    (P_slater : EuclideanSpace ℝ (ReservationSpace m)) : Prop :=
  P_slater ∈ Optimization.stdSimplex (ReservationSpace m) ∧
    ∀ b, expectedIncurredCost fV fT P_slater b - v ≤ -η

@[simp, grind =]
theorem isSlaterDist_iff {N : ℕ} {m : Fin N → ℕ} {fV fT : Fin N → ℤ → ℝ} {v η : ℝ}
    {P_slater : EuclideanSpace ℝ (ReservationSpace m)} :
    IsSlaterDist fV fT v η P_slater ↔
      P_slater ∈ Optimization.stdSimplex (ReservationSpace m) ∧
        ∀ b, expectedIncurredCost fV fT P_slater b - v ≤ -η :=
  Iff.rfl

/-- For `0 ≤ η`, any Slater distribution `P_slater` generates a singleton uniformly feasible set
`{P_slater}`. -/
theorem isUniformlyFeasibleSet_singleton_of_isSlaterDist {N : ℕ} {m : Fin N → ℕ}
    {fV fT : Fin N → ℤ → ℝ} {v η : ℝ} {P_slater : EuclideanSpace ℝ (ReservationSpace m)}
    (hη : 0 ≤ η) (hS : IsSlaterDist fV fT v η P_slater) :
    IsUniformlyFeasibleSet fV fT v {P_slater} := by
  refine ⟨Set.singleton_subset_iff.2 hS.1, fun P hP b ↦ ?_⟩
  rw [Set.mem_singleton_iff.1 hP]
  linarith [hS.2 b]

/-- For `0 ≤ η`, any Slater distribution `P_slater` is feasible for the randomized `K`-slot
benchmark over every horizon `T` and arbitrary job-request sequence `b`. -/
theorem isRandomizedKFeasible_of_isSlaterDist {N : ℕ} {m : Fin N → ℕ}
    {fV fT : Fin N → ℤ → ℝ} {v η : ℝ} {P_slater : EuclideanSpace ℝ (ReservationSpace m)}
    (hη : 0 ≤ η) (hS : IsSlaterDist fV fT v η P_slater)
    (b : ℕ → ReservationSpace m) (K T : ℕ) :
    IsRandomizedKFeasible fV fT b v K T P_slater := by
  refine ⟨hS.1, fun t ht ↦ ?_⟩
  have ht1 : 1 ≤ t := (Finset.mem_Icc.1 ht).1
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · rw [Finset.Icc_eq_empty (by omega)]
    simp
  · have hcard : (Finset.Icc t (t + K - 1)).card = K := by
      rw [Nat.card_Icc]
      omega
    calc ∑ k ∈ Finset.Icc t (t + K - 1), expectedIncurredCost fV fT P_slater (b k)
        ≤ ∑ _k ∈ Finset.Icc t (t + K - 1), v :=
          Finset.sum_le_sum fun k _ ↦ by linarith [hS.2 (b k)]
      _ = (K : ℝ) * v := by simp [Finset.sum_const, hcard, nsmul_eq_mul]

/-- Existence of an optimal randomized `K`-benchmark distribution `P_star` whenever a Slater
distribution with `0 ≤ η` exists. -/
theorem exists_isRandomizedKOptimal_of_isSlaterDist {N : ℕ} {m : Fin N → ℕ}
    (fR : Fin N → ℤ → ℝ) {fV fT : Fin N → ℤ → ℝ} {v η : ℝ}
    {P_slater : EuclideanSpace ℝ (ReservationSpace m)}
    (hη : 0 ≤ η) (hS : IsSlaterDist fV fT v η P_slater)
    (b : ℕ → ReservationSpace m) (K T : ℕ) :
    ∃ P_star, IsRandomizedKOptimal fR fV fT b v K T P_star :=
  exists_isRandomizedKOptimal fR ⟨P_slater, isRandomizedKFeasible_of_isSlaterDist hη hS b K T⟩

end StandingAssumptions

section ConcreteNetworkWitness

/-- Non-vacuity and nontrivial-transfer check on a concrete two-server network (`N = 2`,
`m = ![2, 2]`): there exist nonnegative server cost functions `fR, fV, fT`, constants
`0 < Θ`, `0 < v`, `0 < η`, a uniformly feasible set `E`, a Slater distribution `P_slater ∈ E`
satisfying all three parts of Assumption 1 simultaneously, and unbalanced profiles `A, B` where
inter-server job transfer strictly lowers the incurred cost below the zero-transfer cost. -/
theorem exists_twoServer_slater_and_transfer_benefit :
    let m : Fin 2 → ℕ := ![2, 2]
    ∃ (fR fV fT : Fin 2 → ℤ → ℝ) (Θ v η : ℝ)
      (E : Set (EuclideanSpace ℝ (ReservationSpace m)))
      (P_slater : EuclideanSpace ℝ (ReservationSpace m))
      (A B : ReservationSpace m),
      (∀ n x, 0 ≤ fR n x) ∧ (∀ n x, 0 ≤ fV n x) ∧ (∀ n x, 0 ≤ fT n x) ∧
      0 < Θ ∧ 0 < v ∧ 0 < η ∧
      IsCostBounded m fR fV fT Θ ∧
      IsUniformlyFeasibleSet fV fT v E ∧
      P_slater ∈ E ∧
      IsSlaterDist fV fT v η P_slater ∧
      incurredCost fV fT A B < offlineTransferObj fV fT A B 0 := by
  intro m
  let fR : Fin 2 → ℤ → ℝ := fun _ x ↦ (x.toNat : ℝ)
  let fV : Fin 2 → ℤ → ℝ := fun _ x ↦ 2 * (x.toNat : ℝ)
  let fT : Fin 2 → ℤ → ℝ := fun _ x ↦ (x.toNat : ℝ)
  let fullRes : ReservationSpace m := fun n ↦ ⟨2, by fin_cases n <;> decide⟩
  let P_slater : EuclideanSpace ℝ (ReservationSpace m) := simplexDirac fullRes
  let A : ReservationSpace m := fun
    | 0 => ⟨1, by decide⟩
    | 1 => ⟨2, by decide⟩
  let B : ReservationSpace m := fun
    | 0 => ⟨2, by decide⟩
    | 1 => ⟨1, by decide⟩
  have hfR : ∀ n x, 0 ≤ fR n x := fun _ x ↦ Nat.cast_nonneg x.toNat
  have hfV : ∀ n x, 0 ≤ fV n x := fun _ x ↦ mul_nonneg (by norm_num) (Nat.cast_nonneg x.toNat)
  have hfT : ∀ n x, 0 ≤ fT n x := fun _ x ↦ Nat.cast_nonneg x.toNat
  have he0 : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
  have he1 : (Finset.univ.erase (1 : Fin 2)) = {0} := by decide
  have hS : IsSlaterDist fV fT 1 1 P_slater := by
    refine ⟨simplexDirac_mem_stdSimplex fullRes, fun b ↦ ?_⟩
    simp only [P_slater, expectedIncurredCost_simplexDirac]
    have hle0 := incurredCost_le_of_isFeasibleTransfer fV fT fullRes b
      (isFeasibleTransfer_zero fullRes b)
    have hobj0 : offlineTransferObj fV fT fullRes b 0 = 0 := by
      rw [offlineTransferObj_def, transferCostWith_def, violationCostWith_def,
        Fin.sum_univ_two, Fin.sum_univ_two, he0, he1]
      simp only [Pi.zero_apply, Nat.cast_zero, Finset.sum_const_zero,
        sub_zero, fullRes, fT, fV, Int.toNat_zero, add_zero, Nat.cast_ofNat]
      have hb0 : ((b 0 : ℕ) : ℤ) ≤ 2 := by exact_mod_cast (b 0).2.2
      have hb1 : ((b 1 : ℕ) : ℤ) ≤ 2 := by exact_mod_cast (b 1).2.2
      rw [Int.toNat_of_nonpos (by linarith : (b 0 : ℤ) - 2 ≤ 0),
        Int.toNat_of_nonpos (by linarith : (b 1 : ℤ) - 2 ≤ 0)]
      norm_num
    linarith
  refine ⟨fR, fV, fT, 8, 1, 1, {P_slater}, P_slater, A, B, hfR, hfV, hfT,
    by norm_num, by norm_num, by norm_num, ?_,
    isUniformlyFeasibleSet_singleton_of_isSlaterDist (by norm_num) hS, rfl, hS, ?_⟩
  · refine ⟨fun a ↦ ?_, fun a b ↦ ?_, fun a b ↦ ?_⟩
    · rw [abs_of_nonneg (reservationCost_nonneg hfR a), reservationCost_def, Fin.sum_univ_two]
      simp only [fR, Int.toNat_natCast]
      have h0 : ((a 0 : ℕ) : ℝ) ≤ 2 := Nat.cast_le.2 (a 0).2.2
      have h1 : ((a 1 : ℕ) : ℝ) ≤ 2 := Nat.cast_le.2 (a 1).2.2
      linarith
    · rw [abs_of_nonneg (transferCost_nonneg fV hfT a b), transferCost_def, transferCostWith_def,
        Fin.sum_univ_two, he0, he1, Finset.sum_singleton, Finset.sum_singleton]
      simp only [fT, Int.toNat_natCast]
      have hcap := optimalTransfer_isFeasible fV fT a b
      have h01 : (optimalTransfer fV fT a b 0 1 : ℝ) ≤ 2 := by
        refine Nat.cast_le.2 ((hcap.2 0 1 (by decide)).trans ((min_le_left _ _).trans ?_))
        exact Int.toNat_le.2 ((sub_le_self _ (Nat.cast_nonneg _)).trans (Nat.cast_le.2 (b 0).2.2))
      have h10 : (optimalTransfer fV fT a b 1 0 : ℝ) ≤ 2 := by
        refine Nat.cast_le.2 ((hcap.2 1 0 (by decide)).trans ((min_le_left _ _).trans ?_))
        exact Int.toNat_le.2 ((sub_le_self _ (Nat.cast_nonneg _)).trans (Nat.cast_le.2 (b 1).2.2))
      linarith
    · rw [abs_of_nonneg (violationCost_nonneg hfV fT a b), violationCost_def,
        violationCostWith_def, Fin.sum_univ_two]
      simp only [fV]
      have hv (n : Fin 2) :
          ((((b n : ℤ) - (a n : ℤ) -
            ∑ k : Fin 2, (optimalTransfer fV fT a b n k : ℤ)).toNat : ℕ) : ℝ) ≤ 2 := by
        refine Nat.cast_le.2 (Int.toNat_le.2 ?_)
        have hdn : 0 ≤ ∑ k : Fin 2, (optimalTransfer fV fT a b n k : ℤ) :=
          Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
        have hbn : ((b n : ℕ) : ℤ) ≤ (2 : ℕ) := by
          fin_cases n <;> exact Nat.cast_le.2 (b _).2.2
        exact (sub_le_self _ hdn).trans ((sub_le_self _ (Nat.cast_nonneg _)).trans hbn)
      linarith [hv 0, hv 1]
  · let δ₁ : Fin 2 → Fin 2 → ℕ := fun n k ↦ if n = 0 ∧ k = 1 then 1 else 0
    have hδ₁ : IsFeasibleTransfer A B δ₁ := by
      refine ⟨fun n ↦ by fin_cases n <;> simp [δ₁], fun n k hnk ↦ ?_⟩
      fin_cases n <;> fin_cases k
      · exact absurd rfl hnk
      · simp [δ₁, A, B]
      · simp [δ₁, A, B]
      · exact absurd rfl hnk
    have hle₁ := incurredCost_le_of_isFeasibleTransfer fV fT A B hδ₁
    have hval₁ : offlineTransferObj fV fT A B δ₁ = 1 := by
      rw [offlineTransferObj_def, transferCostWith_def, violationCostWith_def,
        Fin.sum_univ_two, Fin.sum_univ_two, he0, he1]
      simp [δ₁, A, B, fT, fV]
    have hval₀ : offlineTransferObj fV fT A B 0 = 2 := by
      rw [offlineTransferObj_def, transferCostWith_def, violationCostWith_def,
        Fin.sum_univ_two, Fin.sum_univ_two, he0, he1]
      simp [A, B, fT, fV]
    linarith

end ConcreteNetworkWitness

end Papers.arxiv_2305_15558
