module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunjia Quan, "Enhancing Ethereum's Security
   with LUMEN, a Novel Zero-Knowledge Protocol Generating Transparent and Efficient zk-SNARKs",
   arXiv:2312.14159 (v1), https://arxiv.org/abs/2312.14159. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.Field.Finite.SubgroupLagrange
public import PaperLib.Computability.Complexity.Distributions
public import Mathlib.Algebra.Polynomial.Basic
public import Papers.arxiv_2312_14159.Defs
public import Papers.arxiv_2312_14159.PolynomialCommitment
public import Papers.arxiv_2312_14159.Protocol

/-!
# LUMEN Zero-Knowledge Analysis and Statistical Discrepancy Bounds

This module formalizes Section 6.3 (`\subsection{Zero-Knowledge}`, lines 628–688) of
`arXiv:2312.14159v1`:

1. **Simulator Transcript Components and Statistical Distance Bridge (lines 642–656)**:
   `simTranscriptAlpha`, `simTranscriptD`, `simTranscriptM`, `simTranscriptN`,
   `zkIntervalProbability`, `statisticalDistance`, its metric properties, and
   `statisticalDistance_eq_computability` bridging to `Computability.statisticalDistance`.
2. **Grounded Discrepancy Identities, Bounds, and Formula Repairs (lines 653–683)**:
   `zkCardZ`, `zkCardZ_repaired` ($\frac{2D + 3}{\zeta} - 2 = \frac{2D + 1 - 2(\zeta - 1)}{\zeta}$),
   `zk_discrepancy_identity_1`, `zk_discrepancy_bound_1`, grounded `zk_mod_discrepancy_le`,
   `zk_mod_discrepancy_lt_iff`, `zk_mod_discrepancy_strict_ineq_counterexample`,
   `zk_single_coord_discrepancy_lt`, grounded `zk_single_coord_discrepancy_le_target`,
   `zk_hybrid_statisticalDistance_lt_target`, `zk_pmf_hybrid_statisticalDistance_lt_target`,
   `zk_pair_joint_discrepancy_identity`, `zk_nfold_joint_discrepancy_combine`,
   `zk_nfold_numerator_sign_counterexample`, and grounded `zk_nfold_final_bound`.
3. **Refutation of Theorem 6.3 ("perfect zero-knowledge", line 631) and Non-Vacuity**:
   Protocol/PCS transcript zero-knowledge definition `IsPerfectZeroKnowledge`, parameterized
   modular sampling map `zkModularCoordMap`, derived distribution `zkRealCoordPMF` and
   3-point simulator distribution `zkSimCoordPMF` ($D = 11, \zeta = 5$, $|Z|_{\mathrm{rep}} = 3$),
   `theorem6_3_not_perfect_zero_knowledge` refuting both protocol-level perfect zero-knowledge
   for LUMEN's PCS and PIOP (on `ZMod 5` and `ZMod 7`) and exact 3-point uniform simulation of
   the Section 6.3 modular coordinate distribution ($\Delta = 8 / 23 > 0$), plus
   standing-hypothesis non-vacuity `zk_hybrid_assumptions_nonempty`.
-/

public section

namespace Papers.arxiv_2312_14159

open Finset Field.SubgroupLagrange
open scoped ENNReal

/-! ### Simulator Transcript Components and Statistical Distance Bridge -/

section SimulatorTranscript

variable {F : Type*} [Field F]

/-- Simulator transcript component
$t_\alpha = t_{1,\epsilon} \cdot \Delta_{\mathbb{L}}(\epsilon)
  + \sum_{h \in \mathbb{L}} x^\alpha \cdot \Delta_h^{\mathbb{H}}(\epsilon)$
(Section 6.3, line 642). -/
@[expose] noncomputable def simTranscriptAlpha (H L : Subgroup Fˣ) [Fintype H] [Fintype L]
    (t1Eps deltaLEps x : F) (α : ℕ) (ε : F) : F :=
  t1Eps * deltaLEps + ∑ h ∈ subgroupNodes L, x ^ α * (subgroupLagrangeBasis H h).eval ε

theorem simTranscriptAlpha_def (H L : Subgroup Fˣ) [Fintype H] [Fintype L] :
    simTranscriptAlpha H L = fun t1Eps deltaLEps x α ε ↦
      t1Eps * deltaLEps + ∑ h ∈ subgroupNodes L, x ^ α * (subgroupLagrangeBasis H h).eval ε := rfl

@[simp]
theorem simTranscriptAlpha_apply (H L : Subgroup Fˣ) [Fintype H] [Fintype L]
    (t1Eps deltaLEps x : F) (α : ℕ) (ε : F) :
    simTranscriptAlpha H L t1Eps deltaLEps x α ε =
      t1Eps * deltaLEps + ∑ h ∈ subgroupNodes L, x ^ α * (subgroupLagrangeBasis H h).eval ε := rfl

theorem simTranscriptAlpha_self_eq (H : Subgroup Fˣ) [Fintype H]
    (t1Eps deltaLEps x : F) (α : ℕ) (ε : F) :
    simTranscriptAlpha H H t1Eps deltaLEps x α ε = t1Eps * deltaLEps + x ^ α := by
  rw [simTranscriptAlpha_apply, ← Finset.mul_sum, sum_eval_subgroupLagrangeBasis, mul_one]

/-- Simulator transcript component $t_d = t_{2,\epsilon} \cdot Z_{\mathbb{L}}(\epsilon) + 1$
(Section 6.3, line 643). -/
@[expose] noncomputable def simTranscriptD (L : Subgroup Fˣ) [Fintype L] (t2Eps ε : F) : F :=
  t2Eps * (vanishingPoly L).eval ε + 1

theorem simTranscriptD_def (L : Subgroup Fˣ) [Fintype L] :
    simTranscriptD L = fun t2Eps ε ↦ t2Eps * (vanishingPoly L).eval ε + 1 := rfl

@[simp]
theorem simTranscriptD_apply (L : Subgroup Fˣ) [Fintype L] (t2Eps ε : F) :
    simTranscriptD L t2Eps ε = t2Eps * (vanishingPoly L).eval ε + 1 := rfl

theorem simTranscriptD_of_mem (L : Subgroup Fˣ) [Fintype L]
    (t2Eps : F) {h : Fˣ} (hh : h ∈ L) :
    simTranscriptD L t2Eps (h : F) = 1 := by
  rw [simTranscriptD_apply, eval_vanishingPoly_of_mem L hh, mul_zero, zero_add]

/-- Simulator transcript component
$t_m = (t_{a,\epsilon} + \epsilon \cdot t_{b,\epsilon}) \cdot \Lambda_{\mathbb{H}}(x, \epsilon)
  + t_{u,\epsilon} \cdot t_{v,\epsilon} \cdot P_4(w, \epsilon, \alpha)$
(Section 6.3, line 644). -/
@[expose] noncomputable def simTranscriptM (H : Subgroup Fˣ) [Fintype H]
    (taEps tbEps tuEps tvEps : F) (P₄ : F → F → F → F) (w x ε α : F) : F :=
  (taEps + ε * tbEps) * subgroupBivariateLagrange H x ε + tuEps * tvEps * P₄ w ε α

theorem simTranscriptM_def (H : Subgroup Fˣ) [Fintype H] :
    simTranscriptM H = fun taEps tbEps tuEps tvEps P₄ w x ε α ↦
      (taEps + ε * tbEps) * subgroupBivariateLagrange H x ε + tuEps * tvEps * P₄ w ε α := rfl

@[simp]
theorem simTranscriptM_apply (H : Subgroup Fˣ) [Fintype H]
    (taEps tbEps tuEps tvEps : F) (P₄ : F → F → F → F) (w x ε α : F) :
    simTranscriptM H taEps tbEps tuEps tvEps P₄ w x ε α =
      (taEps + ε * tbEps) * subgroupBivariateLagrange H x ε + tuEps * tvEps * P₄ w ε α := rfl

theorem simTranscriptM_coe_left (H : Subgroup Fˣ) [Fintype H]
    (taEps tbEps tuEps tvEps : F) (P₄ : F → F → F → F) (w : F) {h : Fˣ} (hh : h ∈ H)
    {ε : F} (hε : ε ≠ (h : F)) (α : F) :
    simTranscriptM H taEps tbEps tuEps tvEps P₄ w (h : F) ε α =
      (taEps + ε * tbEps) * (subgroupLagrangeBasis H h).eval ε + tuEps * tvEps * P₄ w ε α := by
  rw [simTranscriptM_apply, subgroupBivariateLagrange_coe_left H hh hε]

/-- Simulator transcript component
$t_n = \frac{t_{p,\epsilon} + t_{a,\epsilon} - \alpha \cdot t_{b,\epsilon}}
  {\Delta_{\mathbb{H}}(\epsilon)}$ (Section 6.3, line 645). -/
@[expose] def simTranscriptN (tpEps taEps tbEps deltaHEps α : F) : F :=
  (tpEps + taEps - α * tbEps) / deltaHEps

theorem simTranscriptN_def :
    simTranscriptN (F := F) = fun tpEps taEps tbEps deltaHEps α ↦
      (tpEps + taEps - α * tbEps) / deltaHEps := rfl

@[simp]
theorem simTranscriptN_apply (tpEps taEps tbEps deltaHEps α : F) :
    simTranscriptN tpEps taEps tbEps deltaHEps α =
      (tpEps + taEps - α * tbEps) / deltaHEps := rfl

theorem simTranscriptN_mul (tpEps taEps tbEps : F)
    {deltaHEps : F} (hdelta : deltaHEps ≠ 0) (α : F) :
    simTranscriptN tpEps taEps tbEps deltaHEps α * deltaHEps =
      tpEps + taEps - α * tbEps := by
  rw [simTranscriptN_apply, div_mul_cancel₀ _ hdelta]

end SimulatorTranscript

section StatisticalDistanceBridge

/-- Interval hit probability $\Pr[k_i = n] = \frac{d}{2\alpha + 1}$ (Section 6.3, line 650). -/
@[expose] noncomputable def zkIntervalProbability (d α : ℝ) : ℝ :=
  d / (2 * α + 1)

theorem zkIntervalProbability_def :
    zkIntervalProbability = fun d α : ℝ ↦ d / (2 * α + 1) := rfl

@[simp]
theorem zkIntervalProbability_apply (d α : ℝ) :
    zkIntervalProbability d α = d / (2 * α + 1) := rfl

theorem zkIntervalProbability_nonneg {d α : ℝ} (hd : 0 ≤ d) (hα : 0 ≤ α) :
    0 ≤ zkIntervalProbability d α := by
  rw [zkIntervalProbability_apply]
  positivity

/-- Finite-support statistical distance
$\Delta(P, Q) = \frac{1}{2} \sum_{t \in S} |P(t) - Q(t)|$ (Section 6.3, lines 651–656). -/
@[expose] noncomputable def statisticalDistance {α : Type*} (S : Finset α) (P Q : α → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ t ∈ S, |P t - Q t|

theorem statisticalDistance_def {α : Type*} (S : Finset α) :
    statisticalDistance S = fun P Q : α → ℝ ↦ (1 / 2 : ℝ) * ∑ t ∈ S, |P t - Q t| := rfl

@[simp]
theorem statisticalDistance_apply {α : Type*} (S : Finset α) (P Q : α → ℝ) :
    statisticalDistance S P Q = (1 / 2 : ℝ) * ∑ t ∈ S, |P t - Q t| := rfl

theorem statisticalDistance_self {α : Type*} (S : Finset α) (P : α → ℝ) :
    statisticalDistance S P P = 0 := by simp

theorem statisticalDistance_nonneg {α : Type*} (S : Finset α) (P Q : α → ℝ) :
    0 ≤ statisticalDistance S P Q :=
  mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)

theorem statisticalDistance_symm {α : Type*} (S : Finset α) (P Q : α → ℝ) :
    statisticalDistance S P Q = statisticalDistance S Q P := by
  rw [statisticalDistance_apply, statisticalDistance_apply]
  congr 1
  exact Finset.sum_congr rfl fun t _ ↦ abs_sub_comm (P t) (Q t)

/-- Triangle inequality for finite-support statistical distance (Section 6.3, line 665). -/
theorem statisticalDistance_triangle {α : Type*} (S : Finset α) (P Q R : α → ℝ) :
    statisticalDistance S P R ≤ statisticalDistance S P Q + statisticalDistance S Q R := by
  rw [statisticalDistance_apply, statisticalDistance_apply, statisticalDistance_apply,
    ← mul_add, ← Finset.sum_add_distrib]
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun t _ ↦ abs_sub_le (P t) (Q t) (R t)) (by norm_num)

/-- Exact bridge between `statisticalDistance` on `Finset.univ` and
`Computability.statisticalDistance` for `PMF` distributions on a finite type `α`. -/
theorem statisticalDistance_eq_computability {α : Type*} [Fintype α] (P Q : PMF α) :
    statisticalDistance Finset.univ (fun x ↦ (P x).toReal) (fun x ↦ (Q x).toReal) =
      Computability.statisticalDistance P Q := by
  rw [statisticalDistance_apply, Computability.statisticalDistance_def]

end StatisticalDistanceBridge

/-! ### Grounded Discrepancy Identities, Bounds, and Formula Repairs -/

section DiscrepancyBounds

/-- Printed cardinality expression $|Z| = \frac{2 D + 3}{\zeta} - 3$ (Section 6.3, line 653). -/
@[expose] noncomputable def zkCardZ (D ζ : ℝ) : ℝ :=
  (2 * D + 3) / ζ - 3

theorem zkCardZ_def : zkCardZ = fun D ζ : ℝ ↦ (2 * D + 3) / ζ - 3 := rfl

@[simp]
theorem zkCardZ_apply (D ζ : ℝ) : zkCardZ D ζ = (2 * D + 3) / ζ - 3 := rfl

theorem zkCardZ_eq_div (D : ℝ) {ζ : ℝ} (hζ : ζ ≠ 0) :
    zkCardZ D ζ = (2 * D + 3 - 3 * ζ) / ζ := by
  rw [zkCardZ_apply, div_sub' hζ]; ring

/-- Repaired cardinality expression $|Z|_{\mathrm{rep}} = \frac{2 D + 3}{\zeta} - 2
= \frac{2 D + 1 - 2(\zeta - 1)}{\zeta}$ so that
$|Z|_{\mathrm{rep}} \cdot \frac{\zeta}{2 D + 1} + \frac{2(\zeta - 1)}{2 D + 1} = 1$
(Section 6.3, line 653). -/
@[expose] noncomputable def zkCardZ_repaired (D ζ : ℝ) : ℝ :=
  (2 * D + 3) / ζ - 2

theorem zkCardZ_repaired_def :
    zkCardZ_repaired = fun D ζ : ℝ ↦ (2 * D + 3) / ζ - 2 := rfl

@[simp]
theorem zkCardZ_repaired_apply (D ζ : ℝ) :
    zkCardZ_repaired D ζ = (2 * D + 3) / ζ - 2 := rfl

theorem zkCardZ_repaired_eq_div (D : ℝ) {ζ : ℝ} (hζ : ζ ≠ 0) :
    zkCardZ_repaired D ζ = (2 * D + 1 - 2 * (ζ - 1)) / ζ := by
  rw [zkCardZ_repaired_apply, div_sub' hζ]; ring

theorem zkCardZ_repaired_total_prob {D ζ : ℝ} (hζ : ζ ≠ 0) (hD : 2 * D + 1 ≠ 0) :
    zkCardZ_repaired D ζ * zkIntervalProbability ζ D + 2 * (ζ - 1) / (2 * D + 1) = 1 := by
  rw [zkCardZ_repaired_eq_div D hζ, zkIntervalProbability_apply]
  field_simp [hζ, hD]; ring

/-- **Zero-Knowledge Discrepancy Identity 1** (Section 6.3, lines 655–656). -/
theorem zk_discrepancy_identity_1 {D ζ : ℝ}
    (hζ : ζ ≠ 0) (hD : 2 * D + 1 ≠ 0) (hZ : zkCardZ D ζ ≠ 0) :
    (1 / 2 : ℝ) * (zkCardZ D ζ * (1 / zkCardZ D ζ - ζ / (2 * D + 1)) +
        2 * (ζ - 1) / (2 * D + 1)) =
      (5 * ζ - 4) / (2 * (2 * D + 1)) := by
  have hmul : zkCardZ D ζ * (1 / zkCardZ D ζ) = 1 := mul_one_div_cancel hZ
  have hZζ : zkCardZ D ζ * ζ = 2 * D + 3 - 3 * ζ := by
    rw [zkCardZ_eq_div D hζ, div_mul_cancel₀ _ hζ]
  calc
    (1 / 2 : ℝ) * (zkCardZ D ζ * (1 / zkCardZ D ζ - ζ / (2 * D + 1)) +
        2 * (ζ - 1) / (2 * D + 1)) =
      (1 / 2 : ℝ) * (zkCardZ D ζ * (1 / zkCardZ D ζ) - (zkCardZ D ζ * ζ) / (2 * D + 1) +
        2 * (ζ - 1) / (2 * D + 1)) := by ring
    _ = (1 / 2 : ℝ) * (1 - (2 * D + 3 - 3 * ζ) / (2 * D + 1) +
        2 * (ζ - 1) / (2 * D + 1)) := by rw [hmul, hZζ]
    _ = (5 * ζ - 4) / (2 * (2 * D + 1)) := by field_simp [hD]; ring

/-- **Zero-Knowledge Discrepancy Bound 1** (Section 6.3, line 656). -/
theorem zk_discrepancy_bound_1 {D ζ : ℝ} (δ : ℕ) (hD : 0 < D) (hζ : ζ ≤ (2 : ℝ) ^ δ) :
    (5 * ζ - 4) / (2 * (2 * D + 1)) ≤ (2 : ℝ) ^ (δ + 1) / D := by
  have h2D : 0 < 2 * (2 * D + 1) := by linarith
  have hpow : (0 : ℝ) < (2 : ℝ) ^ δ := by positivity
  rw [div_le_div_iff₀ h2D hD, pow_succ]
  nlinarith

/-- Grounded modular discrepancy bound (Section 6.3, line 659) for finite types `Gi` and `G`
with $|G_i| \le |G|$, `DNat : ℕ`, and $\zeta = 2^\delta$. -/
theorem zk_mod_discrepancy_le {Gi G : Type*} [Fintype Gi] [Fintype G] (DNat δ : ℕ)
    (hDenom : 0 < 2 * (DNat : ℝ) + 3 - 3 * (2 : ℝ) ^ δ)
    (hG : Fintype.card Gi ≤ Fintype.card G) :
    (Fintype.card Gi : ℝ) / zkCardZ (DNat : ℝ) ((2 : ℝ) ^ δ) ≤
      (2 : ℝ) ^ δ * (Fintype.card G : ℝ) / (2 * (DNat : ℝ) + 3 - 3 * (2 : ℝ) ^ δ) := by
  have hpow : ((2 : ℝ) ^ δ) ≠ 0 := by positivity
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ δ := by positivity
  have hG_cast : (Fintype.card Gi : ℝ) ≤ (Fintype.card G : ℝ) := Nat.cast_le.mpr hG
  rw [zkCardZ_eq_div (DNat : ℝ) hpow, div_div_eq_mul_div, mul_comm (Fintype.card Gi : ℝ)]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hG_cast hpow_pos.le) hDenom.le

/-- Exact comparison for the strict inequality in Section 6.3, line 659: holds iff $\zeta < 1$. -/
theorem zk_mod_discrepancy_lt_iff {D ζ G : ℝ}
    (hζ : 0 < ζ) (hG : 0 < G) (hD1 : 0 < 2 * D + 3 - 3 * ζ) (hD2 : 0 < D + 1 - ζ) :
    (ζ * G) / (2 * D + 3 - 3 * ζ) < ((ζ / 2) * G) / (D + 1 - ζ) ↔ ζ < 1 := by
  rw [div_lt_div_iff₀ hD1 hD2]
  have hpos : 0 < ζ * G := mul_pos hζ hG
  exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩

/-- **Counterexample to Strict Inequality in Line 659 for $\delta \ge 1$** (Section 6.3, line 659):
for $\delta = 1$, $D = 10$, and $|G| = 1$, $2 / 17 \not< 1 / 9$. -/
theorem zk_mod_discrepancy_strict_ineq_counterexample :
    ¬ (((2 : ℝ) ^ (1 : ℕ) * 1) / (2 * 10 + 3 - 3 * (2 : ℝ) ^ (1 : ℕ)) <
      ((2 : ℝ) ^ ((1 : ℕ) - 1) * 1) / (10 + 1 - (2 : ℝ) ^ (1 : ℕ))) := by
  norm_num

/-- **Triangle-Inequality Single-Coordinate Discrepancy Bound (Step 1)** (Section 6.3, line 666).
-/
theorem zk_single_coord_discrepancy_lt {D G : ℝ} {δ : ℕ}
    (hδ : 1 ≤ δ) (hG : 0 ≤ G) (hDenom : 0 < D + 1 - (2 : ℝ) ^ δ) :
    (2 : ℝ) ^ (δ + 1) / D + ((2 : ℝ) ^ (δ - 1) * G) / (D + 1 - (2 : ℝ) ^ δ) + G / D <
      (((2 : ℝ) ^ (δ - 1) + 1) * G + (2 : ℝ) ^ (δ + 1)) / (D + 1 - (2 : ℝ) ^ δ) := by
  have h2δ : (2 : ℝ) ^ (1 : ℕ) ≤ (2 : ℝ) ^ δ := pow_le_pow_right₀ (by norm_num) hδ
  have hnum_pos : 0 < (2 : ℝ) ^ (δ + 1) + G := by
    have : (0 : ℝ) < (2 : ℝ) ^ (δ + 1) := by positivity
    linarith
  have hdiv := div_lt_div_of_pos_left hnum_pos hDenom (by linarith : D + 1 - (2 : ℝ) ^ δ < D)
  have hL :
      (2 : ℝ) ^ (δ + 1) / D + ((2 : ℝ) ^ (δ - 1) * G) / (D + 1 - (2 : ℝ) ^ δ) + G / D =
        ((2 : ℝ) ^ (δ + 1) + G) / D + ((2 : ℝ) ^ (δ - 1) * G) / (D + 1 - (2 : ℝ) ^ δ) := by ring
  have hR :
      (((2 : ℝ) ^ (δ - 1) + 1) * G + (2 : ℝ) ^ (δ + 1)) / (D + 1 - (2 : ℝ) ^ δ) =
        ((2 : ℝ) ^ (δ + 1) + G) / (D + 1 - (2 : ℝ) ^ δ) +
          ((2 : ℝ) ^ (δ - 1) * G) / (D + 1 - (2 : ℝ) ^ δ) := by ring
  linarith

/-- **Triangle-Inequality Single-Coordinate Discrepancy Bound (Step 2)** (Section 6.3,
lines 666–670), grounded on `(DNat nNat : ℕ)` and `[Fintype G]`. -/
theorem zk_single_coord_discrepancy_le_target {G : Type*} [Fintype G]
    (DNat nNat δ εa : ℕ) (hn : 0 < nNat)
    (hD : (nNat : ℝ) * (2 : ℝ) ^ (εa + 1) * ((2 : ℝ) ^ (δ - 1) + 1) * (Fintype.card G : ℝ) +
        (nNat : ℝ) * (2 : ℝ) ^ (εa + δ + 2) + (2 : ℝ) ^ δ - 1 ≤ (DNat : ℝ)) :
    0 < (DNat : ℝ) + 1 - (2 : ℝ) ^ δ ∧
      (((2 : ℝ) ^ (δ - 1) + 1) * (Fintype.card G : ℝ) + (2 : ℝ) ^ (δ + 1)) /
          ((DNat : ℝ) + 1 - (2 : ℝ) ^ δ) ≤
        1 / ((nNat : ℝ) * (2 : ℝ) ^ (εa + 1)) := by
  have hn_pos : (0 : ℝ) < (nNat : ℝ) := Nat.cast_pos.mpr hn
  have hG_nonneg : (0 : ℝ) ≤ (Fintype.card G : ℝ) := Nat.cast_nonneg _
  have hpow1 : (0 : ℝ) < (2 : ℝ) ^ (εa + 1) := by positivity
  have hpow2 : (0 : ℝ) < (2 : ℝ) ^ (δ - 1) := by positivity
  have hpow3 : (0 : ℝ) < (2 : ℝ) ^ (εa + δ + 2) := by positivity
  have hterm1 :
      0 ≤ (nNat : ℝ) * (2 : ℝ) ^ (εa + 1) * ((2 : ℝ) ^ (δ - 1) + 1) * (Fintype.card G : ℝ) := by
    positivity
  have hterm2 : 0 < (nNat : ℝ) * (2 : ℝ) ^ (εa + δ + 2) := mul_pos hn_pos hpow3
  have hDenom : 0 < (DNat : ℝ) + 1 - (2 : ℝ) ^ δ := by linarith
  refine ⟨hDenom, ?_⟩
  rw [div_le_div_iff₀ hDenom (mul_pos hn_pos hpow1), one_mul]
  have hexp : (2 : ℝ) ^ (εa + δ + 2) = (2 : ℝ) ^ (εa + 1) * (2 : ℝ) ^ (δ + 1) := by
    rw [← pow_add]; congr 1; omega
  have hmul :
      (((2 : ℝ) ^ (δ - 1) + 1) * (Fintype.card G : ℝ) + (2 : ℝ) ^ (δ + 1)) *
          ((nNat : ℝ) * (2 : ℝ) ^ (εa + 1)) =
        (nNat : ℝ) * (2 : ℝ) ^ (εa + 1) * ((2 : ℝ) ^ (δ - 1) + 1) * (Fintype.card G : ℝ) +
          (nNat : ℝ) * (2 : ℝ) ^ (εa + δ + 2) := by
    rw [hexp]; ring
  linarith

/-- **Theorem 6.3 Hybrid Statistical Distance Bound (Function Form)** (Section 6.3, lines 653–670),
grounded on `(DNat nNat : ℕ)` and `[Fintype G]`. -/
theorem zk_hybrid_statisticalDistance_lt_target {α G : Type*} [Fintype G] (S : Finset α)
    (P₀ P₁ P₂ P₃ : α → ℝ) (DNat nNat : ℕ) {ζ : ℝ} {δ : ℕ} (εa : ℕ)
    (hδ : 1 ≤ δ) (hn : 0 < nNat) (hζ : ζ ≤ (2 : ℝ) ^ δ)
    (hD : (nNat : ℝ) * (2 : ℝ) ^ (εa + 1) * ((2 : ℝ) ^ (δ - 1) + 1) * (Fintype.card G : ℝ) +
        (nNat : ℝ) * (2 : ℝ) ^ (εa + δ + 2) + (2 : ℝ) ^ δ - 1 ≤ (DNat : ℝ))
    (h01 : statisticalDistance S P₀ P₁ ≤ (5 * ζ - 4) / (2 * (2 * (DNat : ℝ) + 1)))
    (h12 : statisticalDistance S P₁ P₂ ≤
        ((2 : ℝ) ^ (δ - 1) * (Fintype.card G : ℝ)) / ((DNat : ℝ) + 1 - (2 : ℝ) ^ δ))
    (h23 : statisticalDistance S P₂ P₃ ≤ (Fintype.card G : ℝ) / (DNat : ℝ)) :
    statisticalDistance S P₀ P₃ < 1 / ((nNat : ℝ) * (2 : ℝ) ^ (εa + 1)) := by
  obtain ⟨hDenom, hTarget⟩ := zk_single_coord_discrepancy_le_target DNat nNat δ εa hn hD
  have h2δ : (2 : ℝ) ^ (1 : ℕ) ≤ (2 : ℝ) ^ δ := pow_le_pow_right₀ (by norm_num) hδ
  have h1 := h01.trans (zk_discrepancy_bound_1 δ (by linarith : (0 : ℝ) < DNat) hζ)
  have htri1 := statisticalDistance_triangle S P₀ P₁ P₃
  have htri2 := statisticalDistance_triangle S P₁ P₂ P₃
  have hsum := zk_single_coord_discrepancy_lt hδ (Nat.cast_nonneg (Fintype.card G)) hDenom
  linarith

/-- **Theorem 6.3 Hybrid Statistical Distance Bound (`PMF` Form)** (Section 6.3, lines 653–670)
using `Computability.statisticalDistance` and `Computability.statisticalDistance_triangle`. -/
theorem zk_pmf_hybrid_statisticalDistance_lt_target {α G : Type*} [Fintype α] [Fintype G]
    (P₀ P₁ P₂ P₃ : PMF α) (DNat nNat : ℕ) {ζ : ℝ} {δ : ℕ} (εa : ℕ)
    (hδ : 1 ≤ δ) (hn : 0 < nNat) (hζ : ζ ≤ (2 : ℝ) ^ δ)
    (hD : (nNat : ℝ) * (2 : ℝ) ^ (εa + 1) * ((2 : ℝ) ^ (δ - 1) + 1) * (Fintype.card G : ℝ) +
        (nNat : ℝ) * (2 : ℝ) ^ (εa + δ + 2) + (2 : ℝ) ^ δ - 1 ≤ (DNat : ℝ))
    (h01 : Computability.statisticalDistance P₀ P₁ ≤
        (5 * ζ - 4) / (2 * (2 * (DNat : ℝ) + 1)))
    (h12 : Computability.statisticalDistance P₁ P₂ ≤
        ((2 : ℝ) ^ (δ - 1) * (Fintype.card G : ℝ)) / ((DNat : ℝ) + 1 - (2 : ℝ) ^ δ))
    (h23 : Computability.statisticalDistance P₂ P₃ ≤ (Fintype.card G : ℝ) / (DNat : ℝ)) :
    Computability.statisticalDistance P₀ P₃ < 1 / ((nNat : ℝ) * (2 : ℝ) ^ (εa + 1)) := by
  obtain ⟨hDenom, hTarget⟩ := zk_single_coord_discrepancy_le_target DNat nNat δ εa hn hD
  have h2δ : (2 : ℝ) ^ (1 : ℕ) ≤ (2 : ℝ) ^ δ := pow_le_pow_right₀ (by norm_num) hδ
  have h1 := h01.trans (zk_discrepancy_bound_1 δ (by linarith : (0 : ℝ) < DNat) hζ)
  have htri1 := Computability.statisticalDistance_triangle P₀ P₁ P₃
  have htri2 := Computability.statisticalDistance_triangle P₁ P₂ P₃
  have hsum := zk_single_coord_discrepancy_lt hδ (Nat.cast_nonneg (Fintype.card G)) hDenom
  linarith

/-- **Single-Pair Joint Distribution Discrepancy Identity** (Section 6.3, lines 673–675). -/
theorem zk_pair_joint_discrepancy_identity {D ζ n : ℝ} (εa : ℕ) (hζ : ζ ≠ 0) :
    let eps1 := 1 / zkCardZ D ζ - ζ / (2 * D + 1)
    1 / (n * (2 : ℝ) ^ (εa + 1)) + ζ / (2 * D + 1) + eps1 * ζ =
      1 / (n * (2 : ℝ) ^ (εa + 1)) + ζ ^ 2 / (2 * D + 3 - 3 * ζ) +
        ζ * (1 - ζ) / (2 * D + 1) := by
  dsimp only; rw [zkCardZ_eq_div D hζ, one_div_div]; ring

/-- **$n$-Fold Joint Distribution Common-Denominator Combination** (Section 6.3, line 679). -/
theorem zk_nfold_joint_discrepancy_combine {D ζ n : ℝ} (εa : ℕ)
    (hDenom : 2 * D + 3 - 3 * ζ ≠ 0) (h2D : 2 * D + 1 ≠ 0) :
    1 / (2 : ℝ) ^ (εa + 1) + (n * ζ ^ 2) / (2 * D + 3 - 3 * ζ) +
        (n * ζ * (1 - ζ)) / (2 * D + 1) =
      1 / (2 : ℝ) ^ (εa + 1) +
        (n * ζ * (2 * D + 3 - 5 * ζ + 3 * ζ ^ 2)) /
          ((2 * D + 3 - 3 * ζ) * (2 * D + 1)) := by
  rw [add_assoc, div_add_div _ _ hDenom h2D]; congr 2; ring

/-- **Counterexample to the Sign $-3\zeta^2$ in Line 679** (Section 6.3, line 679): for
$D = 10$, $\zeta = 2$, $n = 1$, and $\epsilon_a = 0$, the true numerator has $+3\zeta^2$. -/
theorem zk_nfold_numerator_sign_counterexample :
    ((1 : ℝ) * 2 ^ 2) / (2 * 10 + 3 - 3 * 2) + (1 * 2 * (1 - 2)) / (2 * 10 + 1) ≠
      (1 * 2 * (2 * 10 + 3 - 5 * 2 - 3 * 2 ^ 2)) / ((2 * 10 + 3 - 3 * 2) * (2 * 10 + 1)) := by
  norm_num

/-- **Final $n$-Fold Discrepancy Upper Bound** (Section 6.3, lines 680–683), grounded on
`(DNat nNat : ℕ)`. -/
theorem zk_nfold_final_bound (DNat nNat δ εa : ℕ)
    (hn : 0 < nNat) (hD : (nNat : ℝ) * (2 : ℝ) ^ (εa + δ) - 1 / 2 < (DNat : ℝ)) :
    1 / (2 : ℝ) ^ (εa + 1) + ((nNat : ℝ) * (2 : ℝ) ^ δ) / (2 * (DNat : ℝ) + 1) <
      1 / (2 : ℝ) ^ εa := by
  have hn_pos : (0 : ℝ) < (nNat : ℝ) := Nat.cast_pos.mpr hn
  have hpow_ea : (0 : ℝ) < (2 : ℝ) ^ εa := by positivity
  have hpow_d : (0 : ℝ) < (2 : ℝ) ^ δ := by positivity
  have h2D_gt : (nNat : ℝ) * (2 : ℝ) ^ εa * (2 : ℝ) ^ δ * 2 < 2 * (DNat : ℝ) + 1 := by
    rw [pow_add] at hD; linarith
  have h2D_pos : 0 < 2 * (DNat : ℝ) + 1 := by
    have : 0 < (nNat : ℝ) * (2 : ℝ) ^ εa * (2 : ℝ) ^ δ * 2 := by positivity
    linarith
  have hfrac : ((nNat : ℝ) * (2 : ℝ) ^ δ) / (2 * (DNat : ℝ) + 1) < 1 / (2 : ℝ) ^ (εa + 1) := by
    rw [div_lt_div_iff₀ h2D_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (εa + 1)), pow_succ]
    linarith
  have Khalf : 1 / (2 : ℝ) ^ (εa + 1) + 1 / (2 : ℝ) ^ (εa + 1) = 1 / (2 : ℝ) ^ εa := by
    rw [pow_succ]; field_simp [hpow_ea.ne']; ring
  linarith

end DiscrepancyBounds

/-! ### Refutation of Theorem 6.3 ("Perfect Zero-Knowledge") and Non-Vacuity -/

section PerfectZeroKnowledgeRefutation

/-- **Perfect Zero-Knowledge for a Randomized Transcript Generator**: a transcript distribution
family `realView : Pub → Wit → PMF View` is *perfect zero-knowledge* on relation
`rel : Pub → Wit → Prop` if there exists a witness-independent simulator `sim : Pub → PMF View`
such that `realView pub wit = sim pub` (equivalently `statisticalDistance (realView pub wit)
(sim pub) = 0`) for every valid `(pub, wit)` pair (`main.tex:630-638`). -/
@[expose]
def IsPerfectZeroKnowledge {Pub Wit View : Type*} (rel : Pub → Wit → Prop)
    (realView : Pub → Wit → PMF View) : Prop :=
  ∃ sim : Pub → PMF View, ∀ pub wit, rel pub wit → realView pub wit = sim pub

theorem not_isPerfectZeroKnowledge_of_distinct_witnesses {Pub Wit View : Type*}
    {rel : Pub → Wit → Prop} {realView : Pub → Wit → PMF View}
    (pub : Pub) (w₀ w₁ : Wit) (hw₀ : rel pub w₀) (hw₁ : rel pub w₁)
    (hneq : realView pub w₀ ≠ realView pub w₁) :
    ¬ IsPerfectZeroKnowledge rel realView := by
  rintro ⟨sim, hsim⟩
  exact hneq ((hsim pub w₀ hw₀).trans (hsim pub w₁ hw₁).symm)

/-- Parameterized Section 6.3 modular quotient map (line 653): for half-width `D` (`2*D + 1`
points in `[-D, D]`), modulus `ζ`, and base point `ey`, maps index `r : Fin (2 * D + 1)`
(representing `q = r - D ∈ [-D, D]`) to `((ey + r - D) % ζ).natAbs`. -/
@[expose]
def zkModularCoordMap (D : ℕ) (ζ ey : ℤ) (r : Fin (2 * D + 1)) : ℕ :=
  ((ey + (r.val : ℤ) - (D : ℤ)) % ζ).natAbs

private def fin23ToFin5 : Fin 23 → Fin 5 :=
  fun r ↦ ⟨zkModularCoordMap 11 5 1 r % 5, Nat.mod_lt _ (by decide)⟩

private def fin3ToFin5 : Fin 3 → Fin 5 :=
  fun j ↦ ⟨j.val, Nat.lt_trans j.isLt (by decide)⟩

/-- Uniform `PMF` over `Fin (n + 1)`. -/
noncomputable def uniformFinPMF (n : ℕ) : PMF (Fin (n + 1)) :=
  PMF.ofFintype (fun _ : Fin (n + 1) ↦ ((n + 1 : ℕ) : ℝ≥0∞)⁻¹)
    (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))
        (ENNReal.natCast_ne_top (n + 1)))

@[simp]
theorem uniformFinPMF_apply (n : ℕ) (i : Fin (n + 1)) :
    uniformFinPMF n i = ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
  simp [uniformFinPMF]

private lemma fin5_lt3_cases :
    ((0 : Fin 5).val < 3 ∧ (1 : Fin 5).val < 3 ∧ (2 : Fin 5).val < 3) ∧
      (¬ ((3 : Fin 5).val < 3) ∧ ¬ ((4 : Fin 5).val < 3)) := by
  decide

private lemma fin23_fiber_counts :
    (Finset.univ.filter (fun r : Fin 23 ↦ fin23ToFin5 r = 0)).card = 5 ∧
      (Finset.univ.filter (fun r : Fin 23 ↦ fin23ToFin5 r = 1)).card = 5 ∧
      (Finset.univ.filter (fun r : Fin 23 ↦ fin23ToFin5 r = 2)).card = 5 ∧
      (Finset.univ.filter (fun r : Fin 23 ↦ fin23ToFin5 r = 3)).card = 4 ∧
      (Finset.univ.filter (fun r : Fin 23 ↦ fin23ToFin5 r = 4)).card = 4 := by
  decide

private lemma fin3_fiber_counts :
    (Finset.univ.filter (fun j : Fin 3 ↦ fin3ToFin5 j = 0)).card = 1 ∧
      (Finset.univ.filter (fun j : Fin 3 ↦ fin3ToFin5 j = 1)).card = 1 ∧
      (Finset.univ.filter (fun j : Fin 3 ↦ fin3ToFin5 j = 2)).card = 1 ∧
      (Finset.univ.filter (fun j : Fin 3 ↦ fin3ToFin5 j = 3)).card = 0 ∧
      (Finset.univ.filter (fun j : Fin 3 ↦ fin3ToFin5 j = 4)).card = 0 := by
  decide

/-- Real coordinate distribution `zkRealCoordPMF` for $D = 11$ and $\zeta = 5$
($|Z|_{\mathrm{rep}} = \frac{2 \cdot 11 + 3}{5} - 2 = 3$), obtained as the exact pushforward of
uniform sampling over `Fin (2 * 11 + 1)` under the Section 6.3 map `zkModularCoordMap 11 5 1`. -/
noncomputable def zkRealCoordPMF : PMF (Fin 5) :=
  (uniformFinPMF 22).map fin23ToFin5

@[simp]
theorem zkRealCoordPMF_apply (x : Fin 5) :
    zkRealCoordPMF x = if x.val < 3 then (5 : ℝ≥0∞) / 23 else (4 : ℝ≥0∞) / 23 := by
  rw [zkRealCoordPMF, uniformFinPMF, PMF.map_ofFintype, PMF.ofFintype_apply,
    Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  fin_cases x <;> simp [fin23_fiber_counts, div_eq_mul_inv]

/-- Simulated uniform coordinate distribution `zkSimCoordPMF` on the $|Z|_{\mathrm{rep}} = 3$
interior points for $D = 11$ and $\zeta = 5$, obtained as the pushforward of uniform sampling on
`Fin 3` (Section 6.3, line 653). -/
noncomputable def zkSimCoordPMF : PMF (Fin 5) :=
  (uniformFinPMF 2).map fin3ToFin5

@[simp]
theorem zkSimCoordPMF_apply (x : Fin 5) :
    zkSimCoordPMF x = if x.val < 3 then (1 : ℝ≥0∞) / 3 else 0 := by
  rw [zkSimCoordPMF, uniformFinPMF, PMF.map_ofFintype, PMF.ofFintype_apply,
    Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  fin_cases x <;> simp [fin3_fiber_counts]

theorem zkCardZ_repaired_eleven_five : zkCardZ_repaired 11 5 = 3 := by
  rw [zkCardZ_repaired_apply]; norm_num

theorem zk_printed_discrepancy_pos : 0 < (5 * (5 : ℝ) - 4) / (2 * (2 * 11 + 1)) := by
  norm_num

theorem zk_statisticalDistance_real_sim :
    Computability.statisticalDistance zkRealCoordPMF zkSimCoordPMF = 8 / 23 := by
  rw [Computability.statisticalDistance_def, Fin.sum_univ_five]
  simp only [zkRealCoordPMF_apply, zkSimCoordPMF_apply, fin5_lt3_cases.1.1,
    fin5_lt3_cases.1.2.1, fin5_lt3_cases.1.2.2, fin5_lt3_cases.2.1, fin5_lt3_cases.2.2,
    ↓reduceIte, ENNReal.toReal_div, ENNReal.toReal_ofNat, ENNReal.toReal_zero]
  norm_num

local instance instFactPrimeSevenZK : Fact (Nat.Prime 7) := ⟨by decide⟩
/-- Local canonical integer-representative norm `x ↦ (x.val : ℝ)` on `ZMod p` for finite-field
zero-knowledge counterexamples. -/
local instance instNormZModZK (p : ℕ) : Norm (ZMod p) := ⟨fun x ↦ (x.val : ℝ)⟩

/-- Randomized PCS transcript distribution `lumenPCSRandomizedView` over `ZMod 7` (`α = 2`),
sampling the blinding challenge `ε = (r + 1 : ZMod 7) ∈ (ZMod 7)ˣ` uniformly over `Fin 6` and
emitting `((lumenPCSRepaired (ZMod 7) 2).commit setup w.f openR,
  (lumenPCSRepaired (ZMod 7) 2).evalProver setup w.f openR 1 0)`. -/
@[expose]
noncomputable def lumenPCSRandomizedView
    (setup : LumenPCSSetup (ZMod 7) 2) (w : LumenPCSWitness (ZMod 7) setup.d) :
    PMF ((RatFunc (ZMod 7) × Polynomial (ZMod 7)) × (ℕ × ZMod 7 × ZMod 7 × ZMod 7)) :=
  (uniformFinPMF 5).map fun r : Fin 6 ↦
    let ε : ZMod 7 := ((r.val + 1 : ℕ) : ZMod 7)
    let openR : LumenOpening (ZMod 7) := ⟨w.p₁, w.hp₁_monic, ε, by
      have hlt : r.val + 1 < 7 := by omega
      intro h0
      have hval := congrArg ZMod.val h0
      rw [ZMod.val_natCast_of_lt hlt, ZMod.val_zero] at hval
      omega, w.gExp⟩
    ((lumenPCSRepaired (ZMod 7) 2).commit setup w.f openR,
      (lumenPCSRepaired (ZMod 7) 2).evalProver setup w.f openR 1 0)

theorem lumenPCSRandomizedView_def
    (setup : LumenPCSSetup (ZMod 7) 2) (w : LumenPCSWitness (ZMod 7) setup.d) :
    lumenPCSRandomizedView setup w = (uniformFinPMF 5).map fun r : Fin 6 ↦
      let ε : ZMod 7 := ((r.val + 1 : ℕ) : ZMod 7)
      let openR : LumenOpening (ZMod 7) := ⟨w.p₁, w.hp₁_monic, ε, by
        have hlt : r.val + 1 < 7 := by omega
        intro h0
        have hval := congrArg ZMod.val h0
        rw [ZMod.val_natCast_of_lt hlt, ZMod.val_zero] at hval
        omega, w.gExp⟩
      ((lumenPCSRepaired (ZMod 7) 2).commit setup w.f openR,
        (lumenPCSRepaired (ZMod 7) 2).evalProver setup w.f openR 1 0) :=
  rfl

/-- Randomized Section 5 PIOP transcript distribution `lumenPIOPRandomizedView` at challenge
`x₀ = 2` over `ZMod 7`, sampling the Round-1 masking scalar `a₁ ∈ ZMod 7` uniformly over `Fin 7`
while running `(lumenPIOPProtocol (ZMod 7) 2 2 2).prover` with witness/secrets `sec`. -/
@[expose]
noncomputable def lumenPIOPRandomizedView
    (inst : LumenPIOPPublicInstance (ZMod 7) 2 2 2) (sec : LumenPIOPProverSecrets (ZMod 7)) :
    PMF (LumenPIOPTranscript (ZMod 7)) :=
  (uniformFinPMF 6).map fun coin : Fin 7 ↦
    (lumenPIOPProtocol (ZMod 7) 2 2 2).prover inst { sec with a₁ := (coin.val : ZMod 7) } 2

theorem lumenPIOPRandomizedView_def
    (inst : LumenPIOPPublicInstance (ZMod 7) 2 2 2) (sec : LumenPIOPProverSecrets (ZMod 7)) :
    lumenPIOPRandomizedView inst sec = (uniformFinPMF 6).map fun coin : Fin 7 ↦
      (lumenPIOPProtocol (ZMod 7) 2 2 2).prover inst
        { sec with a₁ := (coin.val : ZMod 7) } 2 :=
  rfl

/-- **Refutation of Theorem 6.3 ("perfect zero-knowledge", Section 6.3, lines 630–688)**:
1. **Protocol-level randomized PCS transcript refutation**: over `ZMod 7` with non-degenerate
   setup `pp : LumenPCSSetup (ZMod 7) 2` (`g = 2 ≠ 0, 1`, `d = 3 > 1`, `p₂ = X + 1 ≠ 0`,
   `∑ g^i = 6 ≠ 0`), the concrete randomized PCS transcript generator
   `lumenPCSRandomizedView` (sampling uniform nonzero `ε = r + 1 ∈ (ZMod 7)ˣ` and invoking
   `lumenPCSRepaired.commit` and `evalProver`) fails `IsPerfectZeroKnowledge` on valid witnesses
   `w₀.f ≠ 0`, `w₁.f ≠ 0`, `w₀.f ≠ w₁.f` with `lumenCommitQ pp w₀ ≠ 0`, `lumenCommitQ pp w₁ ≠ 0`,
   and `lumenPCSRandomizedView pp w₀ ≠ lumenPCSRandomizedView pp w₁`.
2. **Randomized PIOP transcript refutation**: `lumenPIOPRandomizedView` (which randomizes the
   Round-1 prover coin `a₁ ∈ ZMod 7` uniformly while running
   `(lumenPIOPProtocol (ZMod 7) 2 2 2).prover`) fails `IsPerfectZeroKnowledge` on valid
   universal-relation witnesses (`(lumenPIOPProtocol (ZMod 7) 2 2 2).relation`) with distinct
   unmasked secrets (`sec₀.hatA ≠ sec₁.hatA`).
3. **Section 6.3 modular interval-quotient refutation (`D = 11, ζ = 5`)**: the pushforward
   `zkRealCoordPMF = (uniformFinPMF 22).map fin23ToFin5` of uniform sampling on `[-11, 11]` modulo
   `5` differs from EVERY 3-point uniform pushforward `(uniformFinPMF 2).map f` (`∀ f : Fin 3 →
   Fin 5`), and satisfies `Computability.statisticalDistance zkRealCoordPMF zkSimCoordPMF = 8 / 23 >
   0`. -/
theorem theorem6_3_not_perfect_zero_knowledge :
    (∃ (pp : LumenPCSSetup (ZMod 7) 2)
       (w₀ w₁ : LumenPCSWitness (ZMod 7) pp.d),
       pp.g ≠ 0 ∧ pp.g ≠ 1 ∧ 1 < pp.d ∧ pp.p₂ ≠ 0 ∧
         w₀.f ≠ 0 ∧ w₁.f ≠ 0 ∧ w₀.f ≠ w₁.f ∧
         lumenCommitQ pp w₀ ≠ 0 ∧ lumenCommitQ pp w₁ ≠ 0 ∧
         ¬ IsPerfectZeroKnowledge (fun (_ : Unit) (_ : LumenPCSWitness (ZMod 7) pp.d) ↦ True)
             (fun _ w ↦ lumenPCSRandomizedView pp w) ∧
         lumenPCSRandomizedView pp w₀ ≠ lumenPCSRandomizedView pp w₁) ∧
      ¬ IsPerfectZeroKnowledge (lumenPIOPProtocol (ZMod 7) 2 2 2).relation
          lumenPIOPRandomizedView ∧
      (∀ f : Fin 3 → Fin 5, zkRealCoordPMF ≠ (uniformFinPMF 2).map f) ∧
      zkRealCoordPMF ≠ zkSimCoordPMF ∧
      Computability.statisticalDistance zkRealCoordPMF zkSimCoordPMF = 8 / 23 ∧
      0 < Computability.statisticalDistance zkRealCoordPMF zkSimCoordPMF := by
  let pp : LumenPCSSetup (ZMod 7) 2 :=
    { g := 2, v := ![1, 2], d := 3, hd := by decide,
      p₂ := Polynomial.X + 1, hp₂ := by compute_degree! }
  let w₀ : LumenPCSWitness (ZMod 7) pp.d :=
    { f := 1, hf := by dsimp only [pp]; compute_degree!
      p₁ := Polynomial.X ^ 2 + Polynomial.X + 1
      hp₁_monic := by rw [add_assoc]; exact Polynomial.monic_X_pow_add (by compute_degree!)
      hp₁_deg := by dsimp only [pp]; compute_degree!, gExp := 1 }
  let w₁ : LumenPCSWitness (ZMod 7) pp.d :=
    { f := Polynomial.X + 1, hf := by dsimp only [pp]; compute_degree!
      p₁ := Polynomial.X ^ 2 + Polynomial.X + 1
      hp₁_monic := by rw [add_assoc]; exact Polynomial.monic_X_pow_add (by compute_degree!)
      hp₁_deg := by dsimp only [pp]; compute_degree!, gExp := 1 }
  have hsum7 : ∑ i : Fin 2, generatorPowers pp.g 2 i = (6 : ZMod 7) := by decide
  have hq0 : lumenCommitQ pp w₀ ≠ 0 := fun h0 ↦ by
    have he := congrArg (Polynomial.eval (0 : ZMod 7)) h0
    rw [lumenCommitQ_apply, eval_commitAuxPoly] at he
    dsimp [pp, w₀] at he
    simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, pow_one,
      Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
      Polynomial.eval_zero, add_zero, zero_add] at he
    exact (by decide : (((1 : ℤ) : ZMod 7) + ((2 : ℤ) : ZMod 7)) * 1 + 1 = 0 → False) he
  have hq1 : lumenCommitQ pp w₁ ≠ 0 := hq0
  have hwf0 : w₀.f ≠ 0 := one_ne_zero
  have hwf1 : w₁.f ≠ 0 := fun h0 ↦ by
    have he := congrArg (Polynomial.eval (0 : ZMod 7)) h0
    dsimp [w₁] at he
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_zero,
      zero_add] at he
    exact one_ne_zero he
  have hwfNe : w₀.f ≠ w₁.f := fun hEq ↦ by
    have he := congrArg (Polynomial.eval (1 : ZMod 7)) hEq
    dsimp [w₀, w₁] at he
    simp only [Polynomial.eval_one, Polynomial.eval_add, Polynomial.eval_X] at he
    exact (by decide : (1 : ZMod 7) = 1 + 1 → False) he
  have hDistView : lumenPCSRandomizedView pp w₀ ≠ lumenPCSRandomizedView pp w₁ := by
    intro hEq
    let pt := ((lumenPCSRepaired (ZMod 7) 2).commit pp w₀.f
        ⟨w₀.p₁, w₀.hp₁_monic, 1, one_ne_zero, w₀.gExp⟩,
      (lumenPCSRepaired (ZMod 7) 2).evalProver pp w₀.f
        ⟨w₀.p₁, w₀.hp₁_monic, 1, one_ne_zero, w₀.gExp⟩ 1 0)
    have h0Mem : pt ∈ (lumenPCSRandomizedView pp w₀).support := by
      rw [lumenPCSRandomizedView_def, PMF.mem_support_map_iff]
      refine ⟨0, ?_, rfl⟩
      simp [uniformFinPMF]
    have h1Mem : pt ∈ (lumenPCSRandomizedView pp w₁).support := by
      rw [← hEq]; exact h0Mem
    rw [lumenPCSRandomizedView_def, PMF.mem_support_map_iff] at h1Mem
    rcases h1Mem with ⟨r, _, hr⟩
    have hcEq := Prod.mk.inj (Prod.mk.inj hr |>.1) |>.1
    have hqVal : commitAuxPoly (fun i ↦ (pp.v i : ZMod 7)) w₀.p₁ pp.p₂ w₀.gExp =
        lumenCommitQ pp w₀ := rfl
    have hden0 : algebraMap (Polynomial (ZMod 7)) (RatFunc (ZMod 7))
        (Polynomial.C (1 : ZMod 7) * lumenCommitQ pp w₀) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial (ZMod 7)) (RatFunc (ZMod 7)))).mpr
        (mul_ne_zero (Polynomial.C_ne_zero.mpr one_ne_zero) hq0)
    let εr : ZMod 7 := ((r.val + 1 : ℕ) : ZMod 7)
    have hεr0 : εr ≠ 0 := by
      have hlt : r.val + 1 < 7 := by omega
      intro h0; have hv := congrArg ZMod.val h0
      rw [ZMod.val_natCast_of_lt hlt, ZMod.val_zero] at hv; omega
    have hdenR : algebraMap (Polynomial (ZMod 7)) (RatFunc (ZMod 7))
        (Polynomial.C εr * lumenCommitQ pp w₀) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial (ZMod 7)) (RatFunc (ZMod 7)))).mpr
        (mul_ne_zero (Polynomial.C_ne_zero.mpr hεr0) hq0)
    dsimp only [pt] at hcEq
    rw [hqVal] at hcEq
    set A₁ := algebraMap (Polynomial (ZMod 7)) (RatFunc (ZMod 7))
      (commitNumeratorPoly (generatorPowers pp.g 2) w₁.f w₁.p₁)
    set A₀ := algebraMap (Polynomial (ZMod 7)) (RatFunc (ZMod 7))
      (commitNumeratorPoly (generatorPowers pp.g 2) w₀.f w₀.p₁)
    set D₀ := algebraMap (Polynomial (ZMod 7)) (RatFunc (ZMod 7))
      (Polynomial.C (1 : ZMod 7) * lumenCommitQ pp w₀)
    set DR := algebraMap (Polynomial (ZMod 7)) (RatFunc (ZMod 7))
      (Polynomial.C εr * lumenCommitQ pp w₀)
    have hRat : A₁ * D₀ = A₀ * DR := by
      rw [← div_mul_cancel₀ A₁ hdenR, hcEq, div_mul_eq_mul_div, div_mul_cancel₀ _ hden0]
    have hCross :
        commitNumeratorPoly (generatorPowers pp.g 2) w₁.f w₁.p₁ *
            (Polynomial.C (1 : ZMod 7) * lumenCommitQ pp w₀) =
          commitNumeratorPoly (generatorPowers pp.g 2) w₀.f w₀.p₁ *
            (Polynomial.C εr * lumenCommitQ pp w₀) := by
      apply IsFractionRing.injective (Polynomial (ZMod 7)) (RatFunc (ZMod 7))
      rw [← map_mul, ← map_mul] at hRat
      exact hRat
    have hNumEq :
        commitNumeratorPoly (generatorPowers pp.g 2) w₁.f w₁.p₁ * Polynomial.C (1 : ZMod 7) =
          commitNumeratorPoly (generatorPowers pp.g 2) w₀.f w₀.p₁ * Polynomial.C εr := by
      refine mul_right_cancel₀ hq0 ?_
      calc commitNumeratorPoly (generatorPowers pp.g 2) w₁.f w₁.p₁ *
              Polynomial.C (1 : ZMod 7) * lumenCommitQ pp w₀
          = commitNumeratorPoly (generatorPowers pp.g 2) w₁.f w₁.p₁ *
              (Polynomial.C (1 : ZMod 7) * lumenCommitQ pp w₀) := by ring
        _ = commitNumeratorPoly (generatorPowers pp.g 2) w₀.f w₀.p₁ *
              (Polynomial.C εr * lumenCommitQ pp w₀) := hCross
        _ = commitNumeratorPoly (generatorPowers pp.g 2) w₀.f w₀.p₁ *
              Polynomial.C εr * lumenCommitQ pp w₀ := by ring
    rw [commitNumeratorPoly_def, commitNumeratorPoly_def] at hNumEq
    have hCoeff2 := congrArg (fun p : Polynomial (ZMod 7) ↦ p.coeff 2) hNumEq
    have hCoeff1 := congrArg (fun p : Polynomial (ZMod 7) ↦ p.coeff 1) hNumEq
    dsimp [pp, w₀, w₁] at hCoeff2 hCoeff1
    simp only [Polynomial.coeff_mul_C, Polynomial.coeff_add, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one, Fin.sum_univ_two,
      Fin.isValue, Fin.val_zero, zero_add, pow_one, Fin.val_one, Nat.reduceAdd] at hCoeff2 hCoeff1
    have hεr1 : εr = 1 := by
      simpa [eq_comm] using hCoeff2
    rw [hεr1] at hCoeff1
    have hNe : ((2 + 2 ^ 2) * 1 + (0 + 1 + 0) : ZMod 7) ≠ (2 + 2 ^ 2) * 0 + (0 + 1 + 0) := by
      decide
    apply hNe
    simpa using hCoeff1
  have hNoZK_PCS : ¬ IsPerfectZeroKnowledge
      (fun (_ : Unit) (_ : LumenPCSWitness (ZMod 7) pp.d) ↦ True)
      (fun _ w ↦ lumenPCSRandomizedView pp w) :=
    not_isPerfectZeroKnowledge_of_distinct_witnesses () w₀ w₁ trivial trivial hDistView
  have hNoZK_PIOP : ¬ IsPerfectZeroKnowledge (lumenPIOPProtocol (ZMod 7) 2 2 2).relation
      lumenPIOPRandomizedView := by
    rintro ⟨sim, hsim⟩
    let H : Subgroup (ZMod 7)ˣ :=
      { carrier := {1, -1}, mul_mem' := by rintro a b (rfl | rfl) (rfl | rfl) <;> simp
        one_mem' := by simp, inv_mem' := by rintro a (rfl | rfl) <;> simp }
    have hneNeg : (-1 : (ZMod 7)ˣ) ≠ 1 := by decide
    let e : H ≃ Bool :=
      { toFun := fun x ↦ decide (x.1 = 1)
        invFun := fun b ↦ if b then ⟨1, Or.inl rfl⟩ else ⟨-1, Or.inr rfl⟩
        left_inv := fun ⟨x, hx⟩ ↦ by rcases hx with rfl | rfl <;> simp [hneNeg]
        right_inv := fun b ↦ by cases b <;> simp [hneNeg] }
    let instFintypeH : Fintype H := Fintype.ofEquiv Bool e.symm
    let M₁ : Matrix (Fin 2) (Fin 2) (ZMod 7) := !![1, 4; 0, 1]
    let M₂ : Matrix (Fin 2) (Fin 2) (ZMod 7) := !![1, 2; 0, 1]
    let inst : LumenPIOPPublicInstance (ZMod 7) 2 2 2 :=
      { H := H, fintypeH := instFintypeH, MSub := H, fintypeMSub := instFintypeH
        M₁ := M₁, M₂ := M₂, k := 4,
        h := Polynomial.C 1, hPrime := Polynomial.C 1, hDoublePrime := Polynomial.C 3
        P₁ := fun z ↦ z + 1, P₂ := fun _ ↦ 1
        Q₁ := 0, Q₂ := 0, Q₃ := 0, Q₄ := 0, Cs := 0
        A := fun _ ↦ 0, B := fun _ ↦ 0, p₁ := fun _ ↦ 0, p₂ := fun _ ↦ 0, q := fun _ ↦ 0
        row := fun _ ↦ 1, col := fun _ ↦ 1, h₀ := 1, m₀ := 1, KSet := {(0 : ZMod 7), 1}
        σ := 1, τ := 1, ε := 2, y := 1 }
    have h01 : (0 : ZMod 7) ∉ ({(1 : ZMod 7)} : Finset (ZMod 7)) := by decide
    have hNorm : ∀ i j : Fin 2, ‖M₁ i j‖ ≤ (4 : ℝ) ∧ ‖M₂ i j‖ ≤ (4 : ℝ) := by
      intro i j
      fin_cases i <;> fin_cases j <;> exact
        ⟨by change ((_ : ZMod 7).val : ℝ) ≤ 4; exact_mod_cast (by decide : (_ : ZMod 7).val ≤ 4),
         by change ((_ : ZMod 7).val : ℝ) ≤ 4; exact_mod_cast (by decide : (_ : ZMod 7).val ≤ 4)⟩
    let sec₀ : LumenPIOPProverSecrets (ZMod 7) :=
      { r₃ := 0, a₁ := 0, a₂ := 0, a₃ := 0, a₄ := 0, a₅ := 0, a₆ := 0
        b₁ := fun _ ↦ 0, b₂ := fun _ ↦ 0, hatA := fun _ ↦ 0, hatB := fun _ ↦ 0
        P₁₃ := fun _ _ _ ↦ 0 }
    let sec₁ : LumenPIOPProverSecrets (ZMod 7) :=
      { r₃ := 0, a₁ := 0, a₂ := 0, a₃ := 0, a₄ := 0, a₅ := 0, a₆ := 0
        b₁ := fun _ ↦ 0, b₂ := fun _ ↦ 0, hatA := fun _ ↦ 1, hatB := fun _ ↦ 0
        P₁₃ := fun _ _ _ ↦ 0 }
    have hRel0 : (lumenPIOPProtocol (ZMod 7) 2 2 2).relation inst sec₀ := by
      rw [lumenPIOPProtocol_relation]
      refine ⟨(2 : Polynomial (ZMod 7)), 4, by decide, rfl, ?_, ?_, ?_,
        by simp [inst], by simp [inst], by simp [inst], hNorm⟩
      · intro x
        rw [lumenOfflineQEval_def]
        dsimp [inst]
        rw [Polynomial.eval_ofNat, Finset.prod_insert h01, Finset.prod_singleton]
        decide
      · rw [offlinePolyHDoublePrime_def]
        dsimp [inst]
        have hC : (Polynomial.C (3 : ZMod 7) : Polynomial (ZMod 7)) =
            Polynomial.C (1 - 2 * 1 + ((4 : ℕ) : ZMod 7) * 1) :=
          congrArg Polynomial.C (by decide)
        simpa only [map_add, map_sub, map_mul, map_one, Polynomial.C_ofNat, Nat.cast_ofNat] using hC
      · intro x₀
        rw [offlineUniversalMatrixRelation_def]
        dsimp [inst, M₁, M₂]
        rw [Finset.sum_insert h01, Finset.sum_singleton]
        simp only [Polynomial.eval_C, map_one, Polynomial.eval_one, one_smul]
        ext i j; fin_cases i <;> fin_cases j <;>
          simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply,
            Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one, smul_eq_mul,
            Polynomial.eval_ofNat] <;>
          decide
    have hRel1 : (lumenPIOPProtocol (ZMod 7) 2 2 2).relation inst sec₁ := hRel0
    have hViewEq : lumenPIOPRandomizedView inst sec₀ = lumenPIOPRandomizedView inst sec₁ :=
      (hsim inst sec₀ hRel0).trans (hsim inst sec₁ hRel1).symm
    let tr₀ := (lumenPIOPProtocol (ZMod 7) 2 2 2).prover inst { sec₀ with a₁ := 0 } 2
    have hMem0 : tr₀ ∈ (lumenPIOPRandomizedView inst sec₀).support := by
      rw [lumenPIOPRandomizedView_def, PMF.mem_support_map_iff]
      exact ⟨0, by simp [uniformFinPMF], rfl⟩
    have hMem1 : tr₀ ∈ (lumenPIOPRandomizedView inst sec₁).support := by
      rw [← hViewEq]; exact hMem0
    rw [lumenPIOPRandomizedView_def, PMF.mem_support_map_iff] at hMem1
    rcases hMem1 with ⟨coin, _, hcoin⟩
    have hHatA := congrArg LumenPIOPTranscript.hatAVal hcoin
    rw [lumenPIOPProtocol_prover] at hHatA
    change (1 : ZMod 7) = 0 at hHatA
    exact one_ne_zero hHatA
  have hUnivSim : ∀ f : Fin 3 → Fin 5, zkRealCoordPMF ≠ (uniformFinPMF 2).map f := by
    intro f hEq
    have hVal0 := congrArg (fun p : PMF (Fin 5) ↦ p 0) hEq
    have h0lt : (0 : Fin 5).val < 3 := by decide
    rw [zkRealCoordPMF_apply, ite_eq_left_iff.mpr (fun h ↦ absurd h0lt h), PMF.map_apply,
      tsum_fintype, Fin.sum_univ_three, uniformFinPMF_apply, uniformFinPMF_apply,
      uniformFinPMF_apply] at hVal0
    have hSum : ∀ k : ℕ, k ≤ 3 → (5 : ℝ≥0∞) / 23 ≠ (k : ℝ≥0∞) * (3 : ℝ≥0∞)⁻¹ := by
      intro k hkLe hEq
      have hr := congrArg ENNReal.toReal hEq
      rw [ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv,
        ENNReal.toReal_ofNat, ENNReal.toReal_ofNat] at hr
      rcases Nat.le_succ_iff.mp hkLe with h012 | rfl
      · rcases Nat.le_succ_iff.mp h012 with h01 | rfl
        · rcases Nat.le_succ_iff.mp h01 with h0 | rfl
          · obtain rfl := Nat.le_zero.mp h0; norm_num at hr
          · norm_num at hr
        · norm_num at hr
      · norm_num at hr
    have hNe0 : (5 : ℝ≥0∞) / 23 ≠ 0 := by simp
    have hNe1 : (5 : ℝ≥0∞) / 23 ≠ (3 : ℝ≥0∞)⁻¹ := by simpa using hSum 1 (by decide)
    have hNe2 : (5 : ℝ≥0∞) / 23 ≠ (3 : ℝ≥0∞)⁻¹ + (3 : ℝ≥0∞)⁻¹ := by
      have h := hSum 2 (by decide)
      rwa [Nat.cast_ofNat, two_mul] at h
    have hNe3 : (5 : ℝ≥0∞) / 23 ≠ (3 : ℝ≥0∞)⁻¹ + (3 : ℝ≥0∞)⁻¹ + (3 : ℝ≥0∞)⁻¹ := by
      have h := hSum 3 (by decide)
      rwa [show ((3 : ℕ) : ℝ≥0∞) = 1 + 1 + 1 by norm_num, add_mul, add_mul, one_mul] at h
    split_ifs at hVal0
    · exact hNe3 hVal0
    · rw [add_zero] at hVal0; exact hNe2 hVal0
    · rw [add_zero] at hVal0; exact hNe2 hVal0
    · rw [add_zero, add_zero] at hVal0; exact hNe1 hVal0
    · rw [zero_add] at hVal0; exact hNe2 hVal0
    · rw [zero_add, add_zero] at hVal0; exact hNe1 hVal0
    · rw [zero_add, zero_add] at hVal0; exact hNe1 hVal0
    · rw [zero_add, zero_add] at hVal0; exact hNe0 hVal0
  have hpos : 0 < Computability.statisticalDistance zkRealCoordPMF zkSimCoordPMF := by
    rw [zk_statisticalDistance_real_sim]; norm_num
  have hCoordNe : zkRealCoordPMF ≠ zkSimCoordPMF := hUnivSim fin3ToFin5
  exact ⟨⟨pp, w₀, w₁, by decide, by decide, by decide,
    by intro h0; have he := congrArg (Polynomial.eval (0 : ZMod 7)) h0
       dsimp [pp] at he
       simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_zero,
         zero_add] at he
       exact one_ne_zero he,
    hwf0, hwf1, hwfNe, hq0, hq1, hNoZK_PCS, hDistView⟩,
    hNoZK_PIOP, hUnivSim, hCoordNe, zk_statisticalDistance_real_sim, hpos⟩

private lemma statisticalDistance_bernoulliDivPMF_succ (k : ℕ) (hk : k + 1 ≤ 100) :
    Computability.statisticalDistance
      (Computability.bernoulliDivPMF 100 k)
      (Computability.bernoulliDivPMF 100 (k + 1)) = 1 / 100 := by
  rw [Computability.statisticalDistance_def, Fintype.sum_bool]
  have hk0 : k ≤ 100 := Nat.le_of_succ_le hk
  rw [Computability.bernoulliDivPMF_true_of_le (by norm_num) hk0,
    Computability.bernoulliDivPMF_false_of_le (by norm_num) hk0,
    Computability.bernoulliDivPMF_true_of_le (by norm_num) hk,
    Computability.bernoulliDivPMF_false_of_le (by norm_num) hk]
  have hle0 : ((k : ℝ≥0∞) / ((100 : ℕ) : ℝ≥0∞)) ≤ 1 := by
    rw [ENNReal.div_le_iff_le_mul (Or.inl (by norm_num)) (Or.inl (by norm_num)), one_mul]
    exact_mod_cast hk0
  have hle1 : (((k + 1 : ℕ) : ℝ≥0∞) / ((100 : ℕ) : ℝ≥0∞)) ≤ 1 := by
    rw [ENNReal.div_le_iff_le_mul (Or.inl (by norm_num)) (Or.inl (by norm_num)), one_mul]
    exact_mod_cast hk
  rw [ENNReal.toReal_sub_of_le hle0 ENNReal.one_ne_top,
    ENNReal.toReal_sub_of_le hle1 ENNReal.one_ne_top,
    ENNReal.toReal_div, ENNReal.toReal_div, ENNReal.toReal_one,
    ENNReal.toReal_natCast, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
    Nat.cast_add, Nat.cast_one, abs_of_neg (by linarith), abs_of_pos (by linarith)]
  ring

/-- Standing-hypothesis non-vacuity witness for Section 6.3 hybrid statistical distance bounds,
inhabiting all parameter, group-cardinality, and `PMF` discrepancy hypotheses simultaneously on
concrete nontrivial instances ($G = S_2$, $|G| = 2$, $D = 17$, $n = 1$, $\delta = 1$,
$\epsilon_a = 0$, $\zeta = 2$). -/
theorem zk_hybrid_assumptions_nonempty :
    ∃ (G : Type) (_ : Group G) (_ : Fintype G) (_ : Nontrivial G)
      (P₀ P₁ P₂ P₃ : PMF Bool) (DNat nNat δ εa : ℕ) (ζ : ℝ),
      1 ≤ δ ∧ 0 < nNat ∧ 0 < ζ ∧ ζ ≤ (2 : ℝ) ^ δ ∧
        (nNat : ℝ) * (2 : ℝ) ^ (εa + 1) * ((2 : ℝ) ^ (δ - 1) + 1) * (Fintype.card G : ℝ) +
            (nNat : ℝ) * (2 : ℝ) ^ (εa + δ + 2) + (2 : ℝ) ^ δ - 1 ≤ (DNat : ℝ) ∧
        (nNat : ℝ) * (2 : ℝ) ^ (εa + δ) - 1 / 2 < (DNat : ℝ) ∧
        0 < 2 * (DNat : ℝ) + 3 - 3 * (2 : ℝ) ^ δ ∧
        Computability.statisticalDistance P₀ P₁ ≤
          (5 * ζ - 4) / (2 * (2 * (DNat : ℝ) + 1)) ∧
        Computability.statisticalDistance P₁ P₂ ≤
          ((2 : ℝ) ^ (δ - 1) * (Fintype.card G : ℝ)) / ((DNat : ℝ) + 1 - (2 : ℝ) ^ δ) ∧
        Computability.statisticalDistance P₂ P₃ ≤ (Fintype.card G : ℝ) / (DNat : ℝ) ∧
        Computability.statisticalDistance P₀ P₃ < 1 / ((nNat : ℝ) * (2 : ℝ) ^ (εa + 1)) := by
  refine ⟨Equiv.Perm (Fin 2), inferInstance, inferInstance, inferInstance,
    Computability.bernoulliDivPMF 100 0, Computability.bernoulliDivPMF 100 1,
    Computability.bernoulliDivPMF 100 2, Computability.bernoulliDivPMF 100 3,
    17, 1, 1, 0, 2, ?_⟩
  have hcard : Fintype.card (Equiv.Perm (Fin 2)) = 2 := by decide
  have h01 : Computability.statisticalDistance
      (Computability.bernoulliDivPMF 100 0) (Computability.bernoulliDivPMF 100 1) ≤
      (5 * (2 : ℝ) - 4) / (2 * (2 * ((17 : ℕ) : ℝ) + 1)) := by
    rw [statisticalDistance_bernoulliDivPMF_succ 0 (by norm_num)]; norm_num
  have h12 : Computability.statisticalDistance
      (Computability.bernoulliDivPMF 100 1) (Computability.bernoulliDivPMF 100 2) ≤
      ((2 : ℝ) ^ (1 - 1) * (Fintype.card (Equiv.Perm (Fin 2)) : ℝ)) /
        (((17 : ℕ) : ℝ) + 1 - (2 : ℝ) ^ 1) := by
    rw [statisticalDistance_bernoulliDivPMF_succ 1 (by norm_num), hcard]; norm_num
  have h23 : Computability.statisticalDistance
      (Computability.bernoulliDivPMF 100 2) (Computability.bernoulliDivPMF 100 3) ≤
      (Fintype.card (Equiv.Perm (Fin 2)) : ℝ) / ((17 : ℕ) : ℝ) := by
    rw [statisticalDistance_bernoulliDivPMF_succ 2 (by norm_num), hcard]; norm_num
  have hD : ((1 : ℕ) : ℝ) * (2 : ℝ) ^ (0 + 1) * ((2 : ℝ) ^ (1 - 1) + 1) *
      (Fintype.card (Equiv.Perm (Fin 2)) : ℝ) +
      ((1 : ℕ) : ℝ) * (2 : ℝ) ^ (0 + 1 + 2) + (2 : ℝ) ^ 1 - 1 ≤ ((17 : ℕ) : ℝ) := by
    rw [hcard]; norm_num
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, hD, by norm_num, by norm_num,
    h01, h12, h23, ?_⟩
  exact zk_pmf_hybrid_statisticalDistance_lt_target _ _ _ _ 17 1 0
    (by norm_num) (by norm_num) (by norm_num) hD h01 h12 h23

end PerfectZeroKnowledgeRefutation

end Papers.arxiv_2312_14159
