module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yitong Wang, Chang Liu, Jun Zhao,
   "Transforms for Multiplicative and Fractional Programming with Broad Applications in Edge
   Computing and Communication Networks", arXiv:2312.06202 (v1),
   https://arxiv.org/abs/2312.06202v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2312_06202.UpdatedTransform

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# User Association with Resource Allocation in Two-Tier Heterogeneous Edge Networks

Formalizes Section IV-B and Appendix D of Yitong Wang, Chang Liu, and Jun Zhao
(`arXiv:2312.06202v1`) under standard Lean axioms.

## Main declarations & source correspondence (`main.tex`)
- Problem (`\label{user}`, `\label{userc1}`–`\label{userc8}`, lines 900–976):
  `HeterogeneousEdgeNetwork`, `AssociationAllocation`, `assocX`, `assocFl`, `assocFs`, `assocP`,
  `assocD`, `assocDPrime`, `uplinkSINR`, `uplinkRate`, `tierLocalTime`, `tierLocalEnergy`,
  `sbsProcessingTime`, `sbsEnergy`, `mbsProcessingTime`, `mbsEnergy`, `userUplinkRate`,
  `userTotalLatency`, `userTotalEnergy`, `IsFeasibleAssociation`.
- Binary equivalence (`\label{userc8_1}`, lines 978–982) & SCA linearization
  (`H(x | x^{(i)})`, lines 984–995): `binary_assoc_iff_icc_and_sum_nonpos`,
  `scaPenaltyTerm`, `scaLinearizedPenalty`, `neg_scaLinearizedPenalty_sub_eq_sum_sq`,
  `neg_scaPenaltyTerm_le_neg_scaLinearizedPenalty`, `scaLinearizedPenalty_self`,
  `fderiv_scaLinearizedPenalty_eq`, `convexOn_neg_scaLinearizedPenalty`.
- Decomposition `Q_n = O_n + S_n + U_n + V_n` (lines 997–1009) & wireless convexity (line 1386):
  `wirelessFactor`, `localCycleCost`, `sbsCycleCost`, `userWirelessCost`, `wiredMbsConst`,
  `assocTermO`, `assocTermS`, `assocTermU`, `assocTermV`, `assocCoupledObj`,
  `weightedLatencyEnergy_eq_assocCoupledObj`, `not_convexOn_wirelessFactor`,
  `convexOn_wirelessFactor_sq`.

See `Papers/arxiv_2312_06202/UserAssociationSurrogate.lean` for Theorem 5, Appendix D (erratum and
exact repaired surrogate), the SBS capacity surrogate, the convexified
subproblem, and Algorithms 5–6.

## Formalization Notes
None in this module (see `UserAssociationSurrogate.lean` for the Appendix D surrogate erratum).
-/

public section
namespace Papers.arxiv_2312_06202
open Set Filter
open scoped Topology BigOperators

section NetworkAndFormulation
/-- Two-tier heterogeneous edge network with `N` mobile users and two base stations (`Fin 2`). -/
@[ext] structure HeterogeneousEdgeNetwork (N : ℕ) where
  /-- Per-user input data size, CPU cycles per bit, max local frequency, and max uplink power. -/
  (d c fMax pMax : Fin N → ℝ)
  /-- Uplink channel power gain between user `n` and base station `m`. -/
  H : Fin N → Fin 2 → ℝ
  /-- Total uplink bandwidth of base station `m`. -/
  B : Fin 2 → ℝ
  /-- Noise power, backhaul rate/frequency/power, CPU power coefficients, SBS budget, weights. -/
  (sigmaSq r0 f0 Pbar kLocal kSbs kMbs fSbsMax w1 w2 : ℝ)
/-- Joint user-association and resource-allocation decision vector. -/
abbrev AssociationAllocation (N : ℕ) : Type :=
  (Fin N → Fin 2 → ℝ) × (Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ) ×
    (Fin N → Fin 2 → ℝ) × (Fin N → ℝ)
variable {N : ℕ}
/-- User-to-base-station association matrix component of an allocation. -/
abbrev assocX (q : AssociationAllocation N) : Fin N → Fin 2 → ℝ := q.1
/-- Local CPU frequency vector component of an allocation. -/
abbrev assocFl (q : AssociationAllocation N) : Fin N → ℝ := q.2.1
/-- Small Base Station CPU frequency vector component of an allocation. -/
abbrev assocFs (q : AssociationAllocation N) : Fin N → ℝ := q.2.2.1
/-- User uplink transmission power vector component of an allocation. -/
abbrev assocP (q : AssociationAllocation N) : Fin N → ℝ := q.2.2.2.1
/-- First-tier offloaded data matrix component of an allocation. -/
abbrev assocD (q : AssociationAllocation N) : Fin N → Fin 2 → ℝ := q.2.2.2.2.1
/-- Second-tier SBS-to-MBS forwarded data vector component of an allocation. -/
abbrev assocDPrime (q : AssociationAllocation N) : Fin N → ℝ := q.2.2.2.2.2
/-- Uplink signal-to-interference-plus-noise ratio `P * H / sSq`. -/
noncomputable def uplinkSINR (P H sSq : ℝ) : ℝ := P * H / sSq
theorem uplinkSINR_def : uplinkSINR = fun P H sSq ↦ P * H / sSq := by rfl
@[simp, grind =] theorem uplinkSINR_apply (P H sSq) : uplinkSINR P H sSq = P * H / sSq := by rfl
/-- Equal-bandwidth OFDMA uplink achievable rate `(B / ∑ j, x j m) * log (1 + SINR)`. -/
noncomputable def uplinkRate (B : ℝ) (x : Fin N → Fin 2 → ℝ) (m : Fin 2) (P H sSq : ℝ) : ℝ :=
  B / (∑ j, x j m) * Real.log (1 + uplinkSINR P H sSq)
theorem uplinkRate_def : uplinkRate (N := N) = fun B x m P H sSq ↦
    B / (∑ j, x j m) * Real.log (1 + uplinkSINR P H sSq) := by rfl
@[simp, grind =] theorem uplinkRate_apply (B : ℝ) (x : Fin N → Fin 2 → ℝ) (m P H sSq) :
    uplinkRate B x m P H sSq = B / (∑ j, x j m) * Real.log (1 + uplinkSINR P H sSq) := by rfl
/-- Local computation latency `(d - dn) * c / fl`. -/
noncomputable def tierLocalTime (d dn c fl : ℝ) : ℝ := (d - dn) * c / fl
theorem tierLocalTime_def : tierLocalTime = fun d dn c fl ↦ (d - dn) * c / fl := by rfl
@[simp, grind =] theorem tierLocalTime_apply (d dn c fl) :
    tierLocalTime d dn c fl = (d - dn) * c / fl := by rfl
/-- Local computation energy `k * (d - dn) * c * fl ^ 2`. -/
noncomputable def tierLocalEnergy (k d dn c fl : ℝ) : ℝ := k * (d - dn) * c * fl ^ 2
theorem tierLocalEnergy_def :
    tierLocalEnergy = fun k d dn c fl ↦ k * (d - dn) * c * fl ^ 2 := by rfl
@[simp, grind =] theorem tierLocalEnergy_apply (k d dn c fl) :
    tierLocalEnergy k d dn c fl = k * (d - dn) * c * fl ^ 2 := by rfl
/-- Processing latency for offloading through the Small Base Station. -/
noncomputable def sbsProcessingTime (d1 dP c R1 fs r0 f0 : ℝ) : ℝ :=
  d1 / R1 + (d1 - dP) * c / fs + dP / r0 + dP * c / f0
theorem sbsProcessingTime_def : sbsProcessingTime = fun d1 dP c R1 fs r0 f0 ↦
    d1 / R1 + (d1 - dP) * c / fs + dP / r0 + dP * c / f0 := by rfl
@[simp, grind =] theorem sbsProcessingTime_apply (d1 dP c R1 fs r0 f0) :
    sbsProcessingTime d1 dP c R1 fs r0 f0 =
      d1 / R1 + (d1 - dP) * c / fs + dP / r0 + dP * c / f0 := by rfl
/-- Energy consumption for offloading through the Small Base Station. -/
noncomputable def sbsEnergy (P d1 dP c R1 fs kS Pb r0 kM f0 : ℝ) : ℝ :=
  P * d1 / R1 + kS * (d1 - dP) * c * fs ^ 2 + Pb * dP / r0 + kM * dP * c * f0 ^ 2
theorem sbsEnergy_def : sbsEnergy = fun P d1 dP c R1 fs kS Pb r0 kM f0 ↦
    P * d1 / R1 + kS * (d1 - dP) * c * fs ^ 2 + Pb * dP / r0 + kM * dP * c * f0 ^ 2 := by rfl
@[simp, grind =] theorem sbsEnergy_apply (P d1 dP c R1 fs kS Pb r0 kM f0) :
    sbsEnergy P d1 dP c R1 fs kS Pb r0 kM f0 =
      P * d1 / R1 + kS * (d1 - dP) * c * fs ^ 2 + Pb * dP / r0 + kM * dP * c * f0 ^ 2 := by rfl
/-- Execution latency for direct offloading to the Macro Base Station. -/
noncomputable def mbsProcessingTime (d2 c R2 f0 : ℝ) : ℝ := d2 / R2 + d2 * c / f0
theorem mbsProcessingTime_def : mbsProcessingTime = fun d2 c R2 f0 ↦ d2 / R2 + d2 * c / f0 := by rfl
@[simp, grind =] theorem mbsProcessingTime_apply (d2 c R2 f0) :
    mbsProcessingTime d2 c R2 f0 = d2 / R2 + d2 * c / f0 := by rfl
/-- Energy consumption for direct offloading to the Macro Base Station. -/
noncomputable def mbsEnergy (P d2 c R2 kM f0 : ℝ) : ℝ := P * d2 / R2 + kM * d2 * c * f0 ^ 2
theorem mbsEnergy_def :
    mbsEnergy = fun P d2 c R2 kM f0 ↦ P * d2 / R2 + kM * d2 * c * f0 ^ 2 := by rfl
@[simp, grind =] theorem mbsEnergy_apply (P d2 c R2 kM f0) :
    mbsEnergy P d2 c R2 kM f0 = P * d2 / R2 + kM * d2 * c * f0 ^ 2 := by rfl
section PerNetworkFormulation
variable (net : HeterogeneousEdgeNetwork N)
/-- Network uplink rate specialization for user `n` on base station `m`. -/
noncomputable abbrev userUplinkRate (q : AssociationAllocation N) (n : Fin N) (m : Fin 2) : ℝ :=
  uplinkRate (net.B m) (assocX q) m (assocP q n) (net.H n m) net.sigmaSq
/-- Total task latency of user `n` across local, SBS, and MBS execution. -/
noncomputable def userTotalLatency (q : AssociationAllocation N) (n : Fin N) : ℝ :=
  (∑ m, assocX q n m * tierLocalTime (net.d n) (assocD q n m) (net.c n) (assocFl q n)) +
    assocX q n 0 * sbsProcessingTime (assocD q n 0) (assocDPrime q n) (net.c n)
      (userUplinkRate net q n 0) (assocFs q n) net.r0 net.f0 +
    assocX q n 1 * mbsProcessingTime (assocD q n 1) (net.c n) (userUplinkRate net q n 1) net.f0
theorem userTotalLatency_def : userTotalLatency net = fun q n ↦
    (∑ m, assocX q n m * tierLocalTime (net.d n) (assocD q n m) (net.c n) (assocFl q n)) +
      assocX q n 0 * sbsProcessingTime (assocD q n 0) (assocDPrime q n) (net.c n)
        (userUplinkRate net q n 0) (assocFs q n) net.r0 net.f0 +
      assocX q n 1 * mbsProcessingTime (assocD q n 1) (net.c n) (userUplinkRate net q n 1)
        net.f0 := by rfl
@[simp, grind =] theorem userTotalLatency_apply (q n) : userTotalLatency net q n =
    (∑ m, assocX q n m * tierLocalTime (net.d n) (assocD q n m) (net.c n) (assocFl q n)) +
      assocX q n 0 * sbsProcessingTime (assocD q n 0) (assocDPrime q n) (net.c n)
        (userUplinkRate net q n 0) (assocFs q n) net.r0 net.f0 +
      assocX q n 1 * mbsProcessingTime (assocD q n 1) (net.c n) (userUplinkRate net q n 1)
        net.f0 := by rfl
/-- Total task energy consumption of user `n` across local, SBS, and MBS execution. -/
noncomputable def userTotalEnergy (q : AssociationAllocation N) (n : Fin N) : ℝ :=
  (∑ m, assocX q n m * tierLocalEnergy net.kLocal (net.d n) (assocD q n m) (net.c n)
    (assocFl q n)) + assocX q n 0 * sbsEnergy (assocP q n) (assocD q n 0) (assocDPrime q n)
    (net.c n) (userUplinkRate net q n 0) (assocFs q n) net.kSbs net.Pbar net.r0 net.kMbs net.f0 +
    assocX q n 1 * mbsEnergy (assocP q n) (assocD q n 1) (net.c n) (userUplinkRate net q n 1)
      net.kMbs net.f0
theorem userTotalEnergy_def : userTotalEnergy net = fun q n ↦
    (∑ m, assocX q n m * tierLocalEnergy net.kLocal (net.d n) (assocD q n m) (net.c n)
      (assocFl q n)) + assocX q n 0 * sbsEnergy (assocP q n) (assocD q n 0) (assocDPrime q n)
      (net.c n) (userUplinkRate net q n 0) (assocFs q n) net.kSbs net.Pbar net.r0 net.kMbs
      net.f0 + assocX q n 1 * mbsEnergy (assocP q n) (assocD q n 1) (net.c n)
      (userUplinkRate net q n 1) net.kMbs net.f0 := by rfl
@[simp, grind =] theorem userTotalEnergy_apply (q n) : userTotalEnergy net q n =
    (∑ m, assocX q n m * tierLocalEnergy net.kLocal (net.d n) (assocD q n m) (net.c n)
      (assocFl q n)) + assocX q n 0 * sbsEnergy (assocP q n) (assocD q n 0) (assocDPrime q n)
      (net.c n) (userUplinkRate net q n 0) (assocFs q n) net.kSbs net.Pbar net.r0 net.kMbs
      net.f0 + assocX q n 1 * mbsEnergy (assocP q n) (assocD q n 1) (net.c n)
      (userUplinkRate net q n 1) net.kMbs net.f0 := by rfl
/-- Feasibility predicate for the mixed-integer two-tier user-association problem. -/
def IsFeasibleAssociation (q : AssociationAllocation N) : Prop :=
  (∀ n, ∑ m, assocX q n m = 1) ∧ (∀ n, assocFl q n ∈ Ioc 0 (net.fMax n)) ∧
  (∑ n, assocX q n 0 * assocFs q n ≤ net.fSbsMax) ∧ (∀ n, assocP q n ∈ Ioc 0 (net.pMax n)) ∧
  (∀ n, assocDPrime q n ∈ Icc 0 (assocD q n 0)) ∧ (∀ n m, assocD q n m ∈ Icc 0 (net.d n)) ∧
  (∀ n, 0 < assocFs q n) ∧ (∀ n m, assocX q n m ∈ ({0, 1} : Set ℝ)) ∧ (∀ m, 0 < ∑ j, assocX q j m)
@[simp, grind =] theorem isFeasibleAssociation_iff (q) : IsFeasibleAssociation net q ↔
    (∀ n, ∑ m, assocX q n m = 1) ∧ (∀ n, assocFl q n ∈ Ioc 0 (net.fMax n)) ∧
    (∑ n, assocX q n 0 * assocFs q n ≤ net.fSbsMax) ∧ (∀ n, assocP q n ∈ Ioc 0 (net.pMax n)) ∧
    (∀ n, assocDPrime q n ∈ Icc 0 (assocD q n 0)) ∧ (∀ n m, assocD q n m ∈ Icc 0 (net.d n)) ∧
    (∀ n, 0 < assocFs q n) ∧ (∀ n m, assocX q n m ∈ ({0, 1} : Set ℝ)) ∧
    (∀ m, 0 < ∑ j, assocX q j m) := by rfl
end PerNetworkFormulation
end NetworkAndFormulation

section BinaryEquivalenceAndSCA
variable {N : ℕ}
/-- Equivalence between binary decisions `x n m ∈ {0, 1}` and `x n m ∈ [0, 1]` with nonpositive
concave sum `∑ n, ∑ m, x n m * (1 - x n m) ≤ 0`. -/
theorem binary_assoc_iff_icc_and_sum_nonpos (x : Fin N → Fin 2 → ℝ) :
    (∀ n m, x n m ∈ ({0, 1} : Set ℝ)) ↔
      (∀ n m, x n m ∈ Icc (0 : ℝ) 1) ∧ ∑ n, ∑ m, x n m * (1 - x n m) ≤ 0 := by
  refine ⟨fun hbin ↦ ⟨fun n m ↦ ?_, le_of_eq (Finset.sum_eq_zero fun n _ ↦
    Finset.sum_eq_zero fun m _ ↦ ?_)⟩, fun ⟨hbox, hsum⟩ n m ↦ ?_⟩
  · rcases hbin n m with h0 | h1 <;> [rw [mem_singleton_iff.mp h0]; rw [mem_singleton_iff.mp h1]]
      <;> norm_num
  · rcases hbin n m with h0 | h1 <;> simp [mem_singleton_iff.mp ‹_›]
  · have hnn (i : Fin N) (j : Fin 2) := mul_nonneg (hbox i j).1 (sub_nonneg.mpr (hbox i j).2)
    have hrow (i : Fin N) (_ : i ∈ Finset.univ) : 0 ≤ ∑ j, x i j * (1 - x i j) :=
      Finset.sum_nonneg fun j _ ↦ hnn i j
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg hrow).mp
      (le_antisymm hsum (Finset.sum_nonneg hrow)) n (Finset.mem_univ n)
    exact (mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hnn n j).mp
      h0 m (Finset.mem_univ m))).imp id fun h ↦ (sub_eq_zero.mp h).symm
/-- Quadratic sum `∑ n, ∑ m, x n m * (x n m - 1)` negated in the concave binary penalty. -/
def scaPenaltyTerm (x : Fin N → Fin 2 → ℝ) : ℝ := ∑ n, ∑ m, x n m * (x n m - 1)
theorem scaPenaltyTerm_def :
    scaPenaltyTerm (N := N) = fun x ↦ ∑ n, ∑ m, x n m * (x n m - 1) := by rfl
@[simp, grind =] theorem scaPenaltyTerm_apply (x : Fin N → Fin 2 → ℝ) :
    scaPenaltyTerm x = ∑ n, ∑ m, x n m * (x n m - 1) := by rfl
/-- First-order Taylor approximation of `scaPenaltyTerm` around `xPrev`. -/
def scaLinearizedPenalty (x xPrev : Fin N → Fin 2 → ℝ) : ℝ :=
  ∑ n, ∑ m, (xPrev n m * (xPrev n m - 1) + (2 * xPrev n m - 1) * (x n m - xPrev n m))
theorem scaLinearizedPenalty_def : scaLinearizedPenalty (N := N) = fun x xPrev ↦
    ∑ n, ∑ m, (xPrev n m * (xPrev n m - 1) + (2 * xPrev n m - 1) * (x n m - xPrev n m)) := by rfl
@[simp, grind =] theorem scaLinearizedPenalty_apply (x xPrev : Fin N → Fin 2 → ℝ) :
    scaLinearizedPenalty x xPrev = ∑ n, ∑ m,
      (xPrev n m * (xPrev n m - 1) + (2 * xPrev n m - 1) * (x n m - xPrev n m)) := by rfl
/-- Exact quadratic gap identity between `-τ * scaLinearizedPenalty` and `-τ * scaPenaltyTerm`. -/
theorem neg_scaLinearizedPenalty_sub_eq_sum_sq (tau : ℝ) (x xPrev : Fin N → Fin 2 → ℝ) :
    (-tau * scaLinearizedPenalty x xPrev) - (-tau * scaPenaltyTerm x) =
      tau * ∑ n, ∑ m, (x n m - xPrev n m) ^ 2 := by
  have hdiff : scaPenaltyTerm x - scaLinearizedPenalty x xPrev =
      ∑ n, ∑ m, (x n m - xPrev n m) ^ 2 := by
    simp only [scaPenaltyTerm_apply, scaLinearizedPenalty_apply, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun m _ ↦ by ring
  linarith [congrArg (tau * ·) hdiff]
/-- Global majorization `-τ * scaPenaltyTerm x ≤ -τ * scaLinearizedPenalty x xPrev` for `τ ≥ 0`. -/
theorem neg_scaPenaltyTerm_le_neg_scaLinearizedPenalty {tau : ℝ} (htau : 0 ≤ tau)
    (x xPrev : Fin N → Fin 2 → ℝ) :
    -tau * scaPenaltyTerm x ≤ -tau * scaLinearizedPenalty x xPrev := by
  rw [← sub_nonneg, neg_scaLinearizedPenalty_sub_eq_sum_sq]
  exact mul_nonneg htau (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
/-- Exact agreement of `scaLinearizedPenalty` and `scaPenaltyTerm` at `x = xPrev`. -/
theorem scaLinearizedPenalty_self (xPrev : Fin N → Fin 2 → ℝ) :
    scaLinearizedPenalty xPrev xPrev = scaPenaltyTerm xPrev := by
  simp [scaLinearizedPenalty_apply, scaPenaltyTerm_apply]
/-- Fréchet derivative agreement of `x ↦ scaLinearizedPenalty x xPrev` and `scaPenaltyTerm`. -/
theorem fderiv_scaLinearizedPenalty_eq (xPrev : Fin N → Fin 2 → ℝ) :
    fderiv ℝ (fun x ↦ scaLinearizedPenalty x xPrev) xPrev = fderiv ℝ scaPenaltyTerm xPrev := by
  let p (n : Fin N) (m : Fin 2) : (Fin N → Fin 2 → ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) m).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ Fin 2 → ℝ) n)
  let L : (Fin N → Fin 2 → ℝ) →L[ℝ] ℝ := ∑ n, ∑ m, (2 * xPrev n m - 1) • p n m
  have h1 : HasFDerivAt (fun x ↦ scaLinearizedPenalty x xPrev) L xPrev := by
    rw [scaLinearizedPenalty_def]; exact HasFDerivAt.fun_sum fun n _ ↦ HasFDerivAt.fun_sum fun m _ ↦
      (((p n m).hasFDerivAt.sub_const (xPrev n m)).const_mul (2 * xPrev n m - 1)).const_add _
  have h2 : HasFDerivAt scaPenaltyTerm L xPrev := by
    rw [scaPenaltyTerm_def]; refine HasFDerivAt.fun_sum fun n _ ↦ HasFDerivAt.fun_sum fun m _ ↦ ?_
    refine ((p n m).hasFDerivAt.mul ((p n m).hasFDerivAt.sub_const 1)).congr_fderiv ?_
    rw [← add_smul]; congr 1; dsimp [p]; ring
  rw [h1.fderiv, h2.fderiv]
/-- Convexity of `-τ * scaLinearizedPenalty x xPrev` on any convex set `X`. -/
theorem convexOn_neg_scaLinearizedPenalty {X : Set (Fin N → Fin 2 → ℝ)}
    (hX : Convex ℝ X) (tau : ℝ) (xPrev : Fin N → Fin 2 → ℝ) :
    ConvexOn ℝ X (fun x ↦ -tau * scaLinearizedPenalty x xPrev) := by
  refine ⟨hX, fun x₁ _ x₂ _ a b _ _ hab ↦ le_of_eq ?_⟩
  have hsum : scaLinearizedPenalty (a • x₁ + b • x₂) xPrev =
      a * scaLinearizedPenalty x₁ xPrev + b * scaLinearizedPenalty x₂ xPrev := by
    simp only [scaLinearizedPenalty_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun m _ ↦ by
      change _ + _ * (a * x₁ n m + b * x₂ n m - _) = _
      linear_combination (xPrev n m * (xPrev n m - 1) - (2 * xPrev n m - 1) * xPrev n m) * hab.symm
  dsimp only; rw [hsum]; simp only [smul_eq_mul]; ring
end BinaryEquivalenceAndSCA

section WirelessAndDecomposition
/-- Per-bit inverse-rate wireless cost `(w1 + w2 * P) / (B * log (1 + P * H / sSq))`. -/
noncomputable def wirelessFactor (w1 w2 B H sSq P : ℝ) : ℝ :=
  (w1 + w2 * P) / (B * Real.log (1 + P * H / sSq))
theorem wirelessFactor_def : wirelessFactor = fun w1 w2 B H sSq P ↦
    (w1 + w2 * P) / (B * Real.log (1 + P * H / sSq)) := by rfl
@[simp, grind =] theorem wirelessFactor_apply (w1 w2 B H sSq P) :
    wirelessFactor w1 w2 B H sSq P = (w1 + w2 * P) / (B * Real.log (1 + P * H / sSq)) := by rfl

section Decomposition
variable {N : ℕ} (net : HeterogeneousEdgeNetwork N)
/-- Local per-cycle execution cost of user `n`. -/
noncomputable abbrev localCycleCost (q : AssociationAllocation N) (n : Fin N) : ℝ :=
  net.w1 / assocFl q n + net.w2 * net.kLocal * (assocFl q n) ^ 2
/-- Small Base Station per-cycle execution cost of user `n`. -/
noncomputable abbrev sbsCycleCost (q : AssociationAllocation N) (n : Fin N) : ℝ :=
  net.w1 / assocFs q n + net.w2 * net.kSbs * (assocFs q n) ^ 2
/-- Per-bit wireless transmission cost of user `n` on base station `m`. -/
noncomputable abbrev userWirelessCost (q : AssociationAllocation N) (n : Fin N) (m : Fin 2) : ℝ :=
  wirelessFactor net.w1 net.w2 (net.B m) (net.H n m) net.sigmaSq (assocP q n)
/-- Combined wired-backhaul and Macro Base Station execution cost coefficient for user `n`. -/
noncomputable def wiredMbsConst (n : Fin N) : ℝ :=
  (net.w1 + net.w2 * net.Pbar) / net.r0 + (net.w1 / net.f0 + net.w2 * net.kMbs * net.f0 ^ 2) *
    net.c n
theorem wiredMbsConst_def : wiredMbsConst net = fun n ↦ (net.w1 + net.w2 * net.Pbar) / net.r0 +
    (net.w1 / net.f0 + net.w2 * net.kMbs * net.f0 ^ 2) * net.c n := by rfl
@[simp, grind =] theorem wiredMbsConst_apply (n) : wiredMbsConst net n =
    (net.w1 + net.w2 * net.Pbar) / net.r0 +
      (net.w1 / net.f0 + net.w2 * net.kMbs * net.f0 ^ 2) * net.c n := by rfl
/-- Local execution component `O_n` of the weighted latency-energy cost for user `n`. -/
noncomputable def assocTermO (q : AssociationAllocation N) (n : Fin N) : ℝ :=
  ∑ m, assocX q n m * (net.d n - assocD q n m) * localCycleCost net q n * net.c n
theorem assocTermO_def : assocTermO net = fun q n ↦
    ∑ m, assocX q n m * (net.d n - assocD q n m) * localCycleCost net q n * net.c n := by rfl
@[simp, grind =] theorem assocTermO_apply (q n) : assocTermO net q n =
    ∑ m, assocX q n m * (net.d n - assocD q n m) * localCycleCost net q n * net.c n := by rfl
/-- Wireless uplink transmission component `S_n` of the weighted latency-energy cost. -/
noncomputable def assocTermS (q : AssociationAllocation N) (n : Fin N) : ℝ :=
  ∑ m, assocX q n m * (assocD q n m * (∑ j, assocX q j m) /
    (net.B m * Real.log (1 + assocP q n * net.H n m / net.sigmaSq))) *
    (net.w1 + net.w2 * assocP q n)
theorem assocTermS_def : assocTermS net = fun q n ↦ ∑ m, assocX q n m * (assocD q n m *
    (∑ j, assocX q j m) / (net.B m * Real.log (1 + assocP q n * net.H n m / net.sigmaSq))) *
    (net.w1 + net.w2 * assocP q n) := by rfl
@[simp, grind =] theorem assocTermS_apply (q n) : assocTermS net q n =
    ∑ m, assocX q n m * (assocD q n m * (∑ j, assocX q j m) /
      (net.B m * Real.log (1 + assocP q n * net.H n m / net.sigmaSq))) *
      (net.w1 + net.w2 * assocP q n) := by rfl
/-- Small Base Station computation component `U_n` of the weighted latency-energy cost. -/
noncomputable def assocTermU (q : AssociationAllocation N) (n : Fin N) : ℝ :=
  assocX q n 0 * (assocD q n 0 - assocDPrime q n) * sbsCycleCost net q n * net.c n
theorem assocTermU_def : assocTermU net = fun q n ↦
    assocX q n 0 * (assocD q n 0 - assocDPrime q n) * sbsCycleCost net q n * net.c n := by rfl
@[simp, grind =] theorem assocTermU_apply (q n) : assocTermU net q n =
    assocX q n 0 * (assocD q n 0 - assocDPrime q n) * sbsCycleCost net q n * net.c n := by rfl
/-- Wired-backhaul and Macro Base Station computation component `V_n` of the cost. -/
noncomputable def assocTermV (q : AssociationAllocation N) (n : Fin N) : ℝ :=
  assocX q n 0 * assocDPrime q n * wiredMbsConst net n +
    assocX q n 1 * assocD q n 1 * (wiredMbsConst net n - (net.w1 + net.w2 * net.Pbar) / net.r0)
theorem assocTermV_def : assocTermV net = fun q n ↦ assocX q n 0 * assocDPrime q n *
    wiredMbsConst net n + assocX q n 1 * assocD q n 1 *
    (wiredMbsConst net n - (net.w1 + net.w2 * net.Pbar) / net.r0) := by rfl
@[simp, grind =] theorem assocTermV_apply (q n) : assocTermV net q n =
    assocX q n 0 * assocDPrime q n * wiredMbsConst net n + assocX q n 1 * assocD q n 1 *
      (wiredMbsConst net n - (net.w1 + net.w2 * net.Pbar) / net.r0) := by rfl
/-- Total decomposed per-user cost `Q_n = O_n + S_n + U_n + V_n`. -/
noncomputable def assocCoupledObj (q : AssociationAllocation N) (n : Fin N) : ℝ :=
  assocTermO net q n + assocTermS net q n + assocTermU net q n + assocTermV net q n
theorem assocCoupledObj_def : assocCoupledObj net = fun q n ↦
    assocTermO net q n + assocTermS net q n + assocTermU net q n + assocTermV net q n := by rfl
@[simp, grind =] theorem assocCoupledObj_apply (q n) : assocCoupledObj net q n =
    assocTermO net q n + assocTermS net q n + assocTermU net q n + assocTermV net q n := by rfl
/-- Exact algebraic identity `w1 * T_n + w2 * E_n = Q_n` when all denominators are non-zero. -/
theorem weightedLatencyEnergy_eq_assocCoupledObj (q : AssociationAllocation N) (n : Fin N)
    (hfl : assocFl q n ≠ 0) (hfs : assocFs q n ≠ 0) (hr0 : net.r0 ≠ 0) (hf0 : net.f0 ≠ 0)
    (hB : ∀ m, net.B m ≠ 0) (hsum : ∀ m, ∑ j, assocX q j m ≠ 0)
    (hlog : ∀ m, Real.log (1 + assocP q n * net.H n m / net.sigmaSq) ≠ 0) :
    net.w1 * userTotalLatency net q n + net.w2 * userTotalEnergy net q n =
      assocCoupledObj net q n := by
  simp only [userTotalLatency_apply, userTotalEnergy_apply, assocCoupledObj_apply,
    assocTermO_apply, assocTermS_apply, assocTermU_apply, assocTermV_apply, wiredMbsConst_apply,
    localCycleCost, sbsCycleCost, Fin.sum_univ_two, tierLocalTime_apply, tierLocalEnergy_apply,
    sbsProcessingTime_apply, sbsEnergy_apply, mbsProcessingTime_apply, mbsEnergy_apply,
    userUplinkRate, uplinkRate_apply, uplinkSINR_apply]
  have := hB 0; have := hB 1; have := hsum 0; have := hsum 1; have := hlog 0; have := hlog 1
  field_simp; ring
end Decomposition

/-- The unsquared factor `P ↦ wirelessFactor 0 1 1 1 1 P = P / log (1 + P)` fails convexity on
`(0, ∞)` between `P = 1` and `P = 3`. -/
theorem not_convexOn_wirelessFactor : ¬ ConvexOn ℝ (Ioi (0 : ℝ)) (wirelessFactor 0 1 1 1 1) := by
  intro hconv
  have hmid := hconv.2 (show (1 : ℝ) ∈ Ioi 0 by norm_num) (show (3 : ℝ) ∈ Ioi 0 by norm_num)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [wirelessFactor_apply, smul_eq_mul, zero_add, one_mul, mul_one, div_one] at hmid
  rw [show (1 / 2 + 1 / 2 * (3 : ℝ)) = 2 by norm_num, show (1 + (1 : ℝ)) = 2 by norm_num,
    show (1 + (2 : ℝ)) = 3 by norm_num, show (1 + (3 : ℝ)) = (2 : ℝ) ^ 2 by norm_num,
    Real.log_pow, Nat.cast_ofNat] at hmid
  have h2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have h3 := Real.log_pos (by norm_num : (1 : ℝ) < 3)
  have hmul := mul_le_mul_of_nonneg_right hmid (by positivity : 0 ≤ 4 * Real.log 2 * Real.log 3)
  field_simp [h2.ne', h3.ne'] at hmul
  have hpow := Real.log_lt_log (by norm_num) (show (3 : ℝ) ^ 5 < (2 : ℝ) ^ 8 by norm_num)
  rw [Real.log_pow, Real.log_pow, Nat.cast_ofNat, Nat.cast_ofNat] at hpow; linarith
private lemma log_one_add_le_pade {u : ℝ} (hu : 0 ≤ u) :
    Real.log (1 + u) ≤ u * (6 + u) / (6 + 4 * u) := by
  let φ (t : ℝ) := t * (6 + t) / (6 + 4 * t) - Real.log (1 + t)
  have hderiv (t : ℝ) (ht : t ∈ Ici (0 : ℝ)) :
      HasDerivAt φ (4 * t ^ 3 / ((1 + t) * (6 + 4 * t) ^ 2)) t := by
    have h1 : 0 < 1 + t := by linarith [mem_Ici.mp ht]
    have h6 : 0 < 6 + 4 * t := by linarith [mem_Ici.mp ht]
    have ht_mul : HasDerivAt (fun x : ℝ ↦ x * (6 + x)) (1 * (6 + t) + t * 1) t :=
      (hasDerivAt_id' t).mul ((hasDerivAt_id' t).const_add 6)
    have hden : HasDerivAt (fun x : ℝ ↦ 6 + 4 * x) 4 t := by
      simpa using ((hasDerivAt_id' t).const_mul 4).const_add 6
    refine ((ht_mul.div hden h6.ne').sub
      (((hasDerivAt_id' t).const_add 1).log h1.ne')).congr_deriv ?_
    have h6sq : (6 + 4 * t) ^ 2 ≠ 0 := pow_ne_zero 2 h6.ne'
    have hden_ne : (1 + t) * (6 + 4 * t) ^ 2 ≠ 0 := mul_ne_zero h1.ne' h6sq
    rw [div_sub_div _ _ h6sq h1.ne', mul_comm ((6 + 4 * t) ^ 2) (1 + t)]
    congr 1; ring
  simpa [φ] using (monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    fun t ht ↦ by
      have ht0 : 0 ≤ t := interior_subset ht; rw [(hderiv t ht0).deriv]; positivity)
    (le_rfl : (0 : ℝ) ∈ Ici 0) hu hu
private lemma sq_inv_log_num_nonneg {u c d : ℝ} (hu : 0 < u) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    0 ≤ 2 * (3 + Real.log (1 + u)) * (c + d * u) ^ 2 -
      8 * d * (1 + u) * Real.log (1 + u) * (c + d * u) +
      2 * d ^ 2 * (1 + u) ^ 2 * (Real.log (1 + u)) ^ 2 := by
  set s := 1 + u; set L := Real.log s; have hs : 1 < s := by dsimp [s]; linarith
  have hL : 0 < L := Real.log_pos hs
  rcases le_or_gt 1 L with hL1 | hL1
  · have h3L : 0 < 3 + L := by linarith
    rw [show 2 * (3 + L) * (c + d * u) ^ 2 - 8 * d * s * L * (c + d * u) +
        2 * d ^ 2 * s ^ 2 * L ^ 2 =
      2 * (3 + L) * (c + d * u - 2 * d * s * L / (3 + L)) ^ 2 +
        2 * (L - 1) * d ^ 2 * s ^ 2 * L ^ 2 / (3 + L) by field_simp [h3L.ne']; ring]
    exact add_nonneg (by positivity) (div_nonneg (mul_nonneg (mul_nonneg
      (mul_nonneg (by linarith) (sq_nonneg d)) (sq_nonneg s)) (sq_nonneg L)) h3L.le)
  · rcases hd.eq_or_lt with rfl | hd_pos
    · simp only [zero_mul, mul_zero, sub_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero]
      positivity
    · set c' := c / d; have hc' : 0 ≤ c' := div_nonneg hc hd_pos.le
      rw [show c + d * u = d * (c' + u) by dsimp [c']; field_simp [hd_pos.ne'],
        show 2 * (3 + L) * (d * (c' + u)) ^ 2 - 8 * d * s * L * (d * (c' + u)) +
          2 * d ^ 2 * s ^ 2 * L ^ 2 = d ^ 2 * ((2 * s ^ 2 * L ^ 2 - 2 * u * (4 + 3 * u) * L +
            6 * u ^ 2) + 2 * c' * (3 + L) * c' + 4 * c' * ((3 + L) * u - 2 * s * L)) by
          dsimp [s]; ring]
      refine mul_nonneg (sq_nonneg d) (add_nonneg (add_nonneg ?_ (by positivity)) ?_)
      · rcases le_or_gt 4 (3 * u ^ 2) with hu4 | hu4
        · rw [show 2 * s ^ 2 * L ^ 2 - 2 * u * (4 + 3 * u) * L + 6 * u ^ 2 =
            2 * s ^ 2 * (L - u * (4 + 3 * u) / (2 * s ^ 2)) ^ 2 +
              u ^ 2 * (3 * u ^ 2 - 4) / (2 * s ^ 2) by
            field_simp [show (2 * s ^ 2 : ℝ) ≠ 0 by positivity]; ring]
          exact add_nonneg (by positivity) (div_nonneg (mul_nonneg (sq_nonneg u) (by linarith))
            (by positivity))
        · set L₀ := u * (6 + u) / (6 + 4 * u); have h64 : 0 < 6 + 4 * u := by positivity
          have hvertex : L₀ ≤ u * (4 + 3 * u) / (2 * s ^ 2) := by
            rw [le_div_iff₀ (by positivity), div_mul_eq_mul_div, div_le_iff₀ h64]
            have : u * (4 + 3 * u) * (6 + 4 * u) - u * (6 + u) * (2 * s ^ 2) =
                u * (3 * (4 - 3 * u ^ 2) + 5 * u ^ 2 + 2 * u * (4 - u ^ 2)) := by dsimp [s]; ring
            nlinarith
          have hpade : 0 ≤ 2 * s ^ 2 * L₀ ^ 2 - 2 * u * (4 + 3 * u) * L₀ + 6 * u ^ 2 := by
            rw [show 2 * s ^ 2 * L₀ ^ 2 - 2 * u * (4 + 3 * u) * L₀ + 6 * u ^ 2 =
              2 * u ^ 4 * (3 + 2 * u + u ^ 2) / (6 + 4 * u) ^ 2 by
              dsimp [L₀, s]; field_simp [h64.ne']; ring]; positivity
          have h1 : L ≤ L₀ := log_one_add_le_pade hu.le
          have h2 : L + L₀ ≤ u * (4 + 3 * u) / s ^ 2 := by
            have hadd := add_le_add (h1.trans hvertex) hvertex
            rw [show u * (4 + 3 * u) / (2 * s ^ 2) + u * (4 + 3 * u) / (2 * s ^ 2) =
              u * (4 + 3 * u) / s ^ 2 by field_simp [show s ≠ 0 by positivity]; ring] at hadd
            exact hadd
          have hmul : s ^ 2 * (L + L₀) ≤ u * (4 + 3 * u) :=
            (le_div_iff₀' (by positivity : 0 < s ^ 2)).mp h2
          have hdiff : (2 * s ^ 2 * L₀ ^ 2 - 2 * u * (4 + 3 * u) * L₀ + 6 * u ^ 2) -
              (2 * s ^ 2 * L ^ 2 - 2 * u * (4 + 3 * u) * L + 6 * u ^ 2) =
              2 * (L₀ - L) * (s ^ 2 * (L + L₀) - u * (4 + 3 * u)) := by ring
          nlinarith
      · refine mul_nonneg (by positivity) ?_
        have hexp4 := Real.sum_le_exp_of_nonneg hL.le 4
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
          Nat.cast_one, div_one, pow_zero, pow_one, zero_add] at hexp4
        rw [show Real.exp L = s from Real.exp_log (by linarith)] at hexp4
        rw [show u = s - 1 by dsimp [s]; ring]
        nlinarith [mul_le_mul_of_nonneg_left hexp4 (by linarith : 0 ≤ 3 - L), sq_nonneg L]
private lemma convexOn_aff_div_log_sq {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) :
    ConvexOn ℝ (Ioi (0 : ℝ)) (fun u ↦ ((c + d * u) / Real.log (1 + u)) ^ 2) := by
  let f (u : ℝ) := ((c + d * u) / Real.log (1 + u)) ^ 2
  let f₁ (u : ℝ) := 2 * (c + d * u) * (d * (1 + u) * Real.log (1 + u) - (c + d * u)) /
      ((1 + u) * (Real.log (1 + u)) ^ 3)
  let f₂ (u : ℝ) := (2 * (3 + Real.log (1 + u)) * (c + d * u) ^ 2 -
      8 * d * (1 + u) * Real.log (1 + u) * (c + d * u) +
      2 * d ^ 2 * (1 + u) ^ 2 * (Real.log (1 + u)) ^ 2) / ((1 + u) ^ 2 * (Real.log (1 + u)) ^ 4)
  have hboth (u : ℝ) (hu : 0 < u) : HasDerivAt f (f₁ u) u ∧ HasDerivAt f₁ (f₂ u) u := by
    have hs : 0 < 1 + u := by linarith
    have hL : 0 < Real.log (1 + u) := Real.log_pos (by linarith)
    have hq := ((hasDerivAt_id' u).const_mul d).const_add c
    have hs_d := (hasDerivAt_id' u).const_add 1; have hlog := hs_d.log hs.ne'
    exact ⟨((hq.fun_div hlog hL.ne').fun_pow 2).congr_deriv
      (by dsimp [f₁]; field_simp [hs.ne', hL.ne']),
      (((hq.const_mul 2).fun_mul (((hs_d.const_mul d).fun_mul hlog).fun_sub hq)).fun_div
        (hs_d.fun_mul (hlog.fun_pow 3)) (by positivity)).congr_deriv
        (by dsimp [f₂]; field_simp [hs.ne', hL.ne']; ring)⟩
  have hderiv_ev (u : ℝ) (hu : 0 < u) : HasDerivAt (deriv f) (f₂ u) u :=
    (hboth u hu).2.congr_of_eventuallyEq ((Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨Ioi 0, isOpen_Ioi.mem_nhds hu, fun x hx ↦ (hboth x hx).1.deriv.symm⟩).symm)
  refine convexOn_of_deriv2_nonneg' (convex_Ioi 0)
    (fun u hu ↦ (hboth u hu).1.differentiableAt.differentiableWithinAt)
    (fun u hu ↦ (hderiv_ev u hu).differentiableAt.differentiableWithinAt) fun u hu ↦ ?_
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
  rw [(hderiv_ev u hu).deriv]
  have hu' : 0 < u := mem_Ioi.mp hu; have hs' : 0 < 1 + u := by linarith
  have hL' : 0 < Real.log (1 + u) := Real.log_pos (by linarith)
  exact div_nonneg (sq_inv_log_num_nonneg hu' hc hd) (by positivity)
/-- Convexity of `P ↦ (wirelessFactor w1 w2 B_m H_nm sigmaSq P) ^ 2` on `(0, ∞)`. -/
theorem convexOn_wirelessFactor_sq {w1 w2 B_m H_nm sigmaSq : ℝ}
    (hw1 : 0 ≤ w1) (hw2 : 0 ≤ w2) (hB : 0 < B_m) (hH : 0 < H_nm) (hsigma : 0 < sigmaSq) :
    ConvexOn ℝ (Ioi (0 : ℝ)) (fun P ↦ (wirelessFactor w1 w2 B_m H_nm sigmaSq P) ^ 2) := by
  let r : ℝ := H_nm / sigmaSq
  have hr : 0 < r := div_pos hH hsigma
  have hbase := convexOn_aff_div_log_sq (c := w1) (d := w2 / r) hw1 (div_nonneg hw2 hr.le)
  refine ⟨convex_Ioi 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have h1 := hbase.2 (show r * x ∈ Ioi 0 from mul_pos hr (mem_Ioi.mp hx))
    (show r * y ∈ Ioi 0 from mul_pos hr (mem_Ioi.mp hy)) ha hb hab
  have hlin : r * (a • x + b • y) = a • (r * x) + b • (r * y) := by
    simp only [smul_eq_mul]; ring
  rw [← hlin] at h1
  have hid (z : ℝ) : (wirelessFactor w1 w2 B_m H_nm sigmaSq z) ^ 2 =
      B_m⁻¹ ^ 2 * ((w1 + (w2 / r) * (r * z)) / Real.log (1 + r * z)) ^ 2 := by
    rw [wirelessFactor_apply]; dsimp only [r]; field_simp [hB.ne', hH.ne', hsigma.ne']
  simp only [smul_eq_mul] at h1 ⊢
  rw [hid (a * x + b * y), hid x, hid y]
  linarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg B_m⁻¹)]
end WirelessAndDecomposition
end Papers.arxiv_2312_06202

