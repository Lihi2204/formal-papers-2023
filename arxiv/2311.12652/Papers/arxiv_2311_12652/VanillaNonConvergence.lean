module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prashant Khanduri, Chengyin Li, Rafi Ibn
   Sultan, Yao Qiang, Joerg Kliewer, Dongxiao Zhu, "FedDRO: Federated Compositional Optimization
   for Distributionally Robust Learning", arXiv:2311.12652 (v1),
   https://arxiv.org/abs/2311.12652. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_12652.VanillaFedAvg
import Mathlib.Tactic.LinearCombination

/-!
# Non-Convergence of Vanilla FedAvg for Federated Compositional Optimization

This module proves the non-convergence of Vanilla FedAvg under both Cases I and II (Section 4.1,
Theorem 4.1 and Appendix E, Theorem E.1, Equations 11–12, and Figure 4) of arXiv:2311.12652v1
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2311_12652.caseI_localStep_node0_ge_half`, `caseI_localStep_node1_ge_half`,
  `caseI_barX_ge_half`, `caseI_preSync_barX_ge_half`, `caseI_sharedInit_barX_commRound_ge_half`:
  invariant preservation $\bar{x}^t_0 \ge 1/2$ for Case I of Vanilla FedAvg under arbitrary
  time-varying step sizes $0 \le \eta^t \le 1/8$ (and $0 \le \eta^t \le 1/16$ for the
  pre-synchronization variant) from local-embedding initialization, as well as under constant step
  sizes $0 \le \eta \le 1/8$ from shared initialization.
* `Papers.arxiv_2311_12652.caseIIEps1`, `caseIIEps2`, `caseII_two_step_barX_eq`,
  `caseII_two_step_node0_ge_half`, `caseII_two_step_node1_ge_half`,
  `caseII_barX_commRound_ge_half`: explicit two-step server-average update formula and invariant
  preservation $\bar{x}^{sI}_0 \ge 1/2$ at every communication round $sI$ ($I > 1$) for Case II of
  Vanilla FedAvg under any constant step size $0 \le \eta \le 1/8$.
* `Papers.arxiv_2311_12652.vanillaFedAvg_nonconvergence`: main existential non-convergence theorem
  packaging Assumptions 1–3 (`LipAssump`, `StochLipAssump`, `BoundedVarAssump`,
  `BoundedHeteroAssump`), unique stationarity at $x^* = 0$, Case I non-convergence for all
  time-varying $0 < \eta^t < 1/22$, and Case I & Case II non-convergence for all constant
  $0 < \eta < 1/22$ across all local periods $I > 1$ and communication rounds $s \in \mathbb{N}$.

## Source correspondence

* Section 4.1, Theorem 4.1 & Appendix E, Theorem E.1, Case I Claim (line 785):
  `caseI_localStep_node0_ge_half`, `caseI_localStep_node1_ge_half`, `caseI_barX_ge_half`,
  `caseI_preSync_barX_ge_half`, `caseI_sharedInit_barX_commRound_ge_half`
* Appendix E, Case II Claim (line 831), Eqs. (11)–(12) & Figure 4:
  `caseIIEps1`, `caseIIEps2`, `caseIIEps1_eq_two_mul_caseIIEps2`, `caseII_two_step_barX_eq`,
  `caseII_two_step_node0_ge_half`, `caseII_two_step_node1_ge_half`,
  `caseII_barX_commRound_ge_half`, `vanillaFedAvg_nonconvergence`

## Formalization Notes

* As proved in `caseII_converges_for_timeVarying_eta` (`VanillaFedAvg.lean`), Case II converges when
  the step-size sequence $0 < \eta^t < C_\eta$ is allowed to vary freely with $t$. Consistent with
  Appendix E's proof (line 759), `vanillaFedAvg_nonconvergence` establishes Case I non-convergence
  for all time-varying sequences $0 < \eta^t < 1/22$ from `vanillaFedAvgInitCaseI` and both Case I
  and Case II non-convergence for all constant step sizes $0 < \eta < 1/22$ from the shared
  initialization `vanillaFedAvgInit x₀ (globalInnerObj g x₀)`.
-/

@[expose] public section

open MeasureTheory
open scoped BigOperators Gradient InnerProductSpace

namespace Papers.arxiv_2311_12652

/-! ## Section 1: Non-Convergence Proof for Case I of Vanilla FedAvg -/

private lemma ext_fin1 {x y : EuclideanSpace ℝ (Fin 1)} (h : x 0 = y 0) : x = y := by
  ext i; rw [Fin.eq_zero i]; exact h

private lemma sq_add_four_pos (r : ℝ) : 0 < r ^ 2 + 4 := by positivity

private lemma sqrt_sq_add_four_pos (r : ℝ) : 0 < Real.sqrt (r ^ 2 + 4) :=
  Real.sqrt_pos.mpr (sq_add_four_pos r)

private lemma abs_div_sqrt_sq_add_four_le_one (r : ℝ) :
    |r / Real.sqrt (r ^ 2 + 4)| ≤ 1 := by
  rw [abs_div, abs_of_pos (sqrt_sq_add_four_pos r), div_le_iff₀ (sqrt_sq_add_four_pos r), one_mul,
    ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by linarith)

private lemma div_sqrt_sq_add_four_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    a / Real.sqrt (a ^ 2 + 4) ≤ b / Real.sqrt (b ^ 2 + 4) := by
  have hb : 0 ≤ b := ha.trans hab
  rw [div_le_div_iff₀ (sqrt_sq_add_four_pos a) (sqrt_sq_add_four_pos b)]
  have hsq : (a * Real.sqrt (b ^ 2 + 4)) ^ 2 ≤ (b * Real.sqrt (a ^ 2 + 4)) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (sq_add_four_pos b).le, Real.sq_sqrt (sq_add_four_pos a).le]
    linarith [pow_le_pow_left₀ ha hab 2]
  exact le_of_pow_le_pow_left₀ (by norm_num) (mul_nonneg hb (sqrt_sq_add_four_pos a).le) hsq

private lemma div_sqrt_sq_add_four_nonneg {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ r / Real.sqrt (r ^ 2 + 4) := div_nonneg hr (sqrt_sq_add_four_pos r).le

private lemma div_sqrt_sq_add_four_nonpos {r : ℝ} (hr : r ≤ 0) :
    r / Real.sqrt (r ^ 2 + 4) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hr (sqrt_sq_add_four_pos r).le

private lemma div_sqrt_sq_add_four_le_one (r : ℝ) :
    r / Real.sqrt (r ^ 2 + 4) ≤ 1 := (le_abs_self _).trans (abs_div_sqrt_sq_add_four_le_one r)

private lemma neg_one_le_div_sqrt_sq_add_four (r : ℝ) :
    -1 ≤ r / Real.sqrt (r ^ 2 + 4) := neg_le_of_abs_le (abs_div_sqrt_sq_add_four_le_one r)

/-- In Case I of Vanilla FedAvg on the two-client counterexample, client $0$'s local update map
$u \mapsto u - 4 \eta \frac{4u - 4}{\sqrt{(4u - 4)^2 + 4}}$ preserves the invariant $u \ge 1/2$
whenever $0 \le \eta \le 1/8$. -/
theorem caseI_localStep_node0_ge_half {u η : ℝ} (hu : 1 / 2 ≤ u) (hη0 : 0 ≤ η)
    (hη1 : η ≤ 1 / 8) :
    1 / 2 ≤ u - 4 * η * ((4 * u - 4) / Real.sqrt ((4 * u - 4) ^ 2 + 4)) := by
  by_cases h1 : u < 1
  · have hneg := div_sqrt_sq_add_four_nonpos (show 4 * u - 4 ≤ 0 by linarith)
    linarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 4 * η by linarith) hneg]
  · push Not at h1
    have hle1 := div_sqrt_sq_add_four_le_one (4 * u - 4)
    linarith [mul_le_mul_of_nonneg_left hle1 (show 0 ≤ 4 * η by linarith)]

/-- In Case I of Vanilla FedAvg on the two-client counterexample, client $1$'s local update map
$u \mapsto u + 2 \eta \frac{-2u + 4}{\sqrt{(-2u + 4)^2 + 4}}$ preserves the invariant $u \ge 1/2$
whenever $0 \le \eta \le 1/8$. -/
theorem caseI_localStep_node1_ge_half {u η : ℝ} (hu : 1 / 2 ≤ u) (hη0 : 0 ≤ η)
    (hη1 : η ≤ 1 / 8) :
    1 / 2 ≤ u + 2 * η * ((-2 * u + 4) / Real.sqrt ((-2 * u + 4) ^ 2 + 4)) := by
  by_cases h2 : u ≤ 2
  · have hpos := div_sqrt_sq_add_four_nonneg (show 0 ≤ -2 * u + 4 by linarith)
    linarith [mul_nonneg (show 0 ≤ 2 * η by linarith) hpos]
  · push Not at h2
    have hge := neg_one_le_div_sqrt_sq_add_four (-2 * u + 4)
    linarith [mul_le_mul_of_nonneg_left hge (show 0 ≤ 2 * η by linarith)]

private def CaseIInvariant (s : VanillaFedAvgIterates 2 1 1) : Prop :=
  1 / 2 ≤ (s.x 0) 0 ∧ 1 / 2 ≤ (s.x 1) 0 ∧ ∀ k : Fin 2, s.y k = counterexampleG k (s.x k)

private lemma caseIInvariant_barX_ge_half {s : VanillaFedAvgIterates 2 1 1}
    (hs : CaseIInvariant s) : 1 / 2 ≤ (s.barX) 0 := by
  rw [VanillaFedAvgIterates.barX_def, clientAverage_fin2_apply]; linarith [hs.1, hs.2.1]

private lemma caseIInvariant_step {I : ℕ} {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1 / 8)
    (t : ℕ) {s : VanillaFedAvgIterates 2 1 1} (hs : CaseIInvariant s) :
    CaseIInvariant (vanillaFedAvgStepCaseI counterexampleF counterexampleG I η t s) := by
  rcases hs with ⟨hx0, hx1, hy⟩
  let xNext : Fin 2 → EuclideanSpace ℝ (Fin 1) := fun k ↦
    s.x k - η • detLocalGrad counterexampleF (counterexampleG k) (s.x k) (s.y k)
  have hnext0 : 1 / 2 ≤ (xNext 0) 0 := by
    change 1 / 2 ≤
      (s.x 0) 0 - η * (detLocalGrad counterexampleF (counterexampleG 0) (s.x 0) (s.y 0)) 0
    rw [detLocalGrad_counterexample_node0, hy 0, counterexampleG_zero, ofReal1_apply]
    convert caseI_localStep_node0_ge_half hx0 hη0 hη1 using 1; ring
  have hnext1 : 1 / 2 ≤ (xNext 1) 0 := by
    change 1 / 2 ≤
      (s.x 1) 0 - η * (detLocalGrad counterexampleF (counterexampleG 1) (s.x 1) (s.y 1)) 0
    rw [detLocalGrad_counterexample_node1, hy 1, counterexampleG_one, ofReal1_apply]
    convert caseI_localStep_node1_ge_half hx1 hη0 hη1 using 1; ring
  by_cases hsync : (t + 1) % I = 0
  · rw [vanillaFedAvgStepCaseI_sync _ _ _ hsync]
    refine ⟨?_, ?_, fun _ ↦ rfl⟩ <;>
    · simp only [vanillaFedAvgInitCaseI_x, clientAverage_fin2_apply]
      change 1 / 2 ≤ ((xNext 0) 0 + (xNext 1) 0) / 2
      linarith
  · rw [vanillaFedAvgStepCaseI_not_sync _ _ _ hsync]
    exact ⟨hnext0, hnext1, fun _ ↦ rfl⟩

/-- Under Case I of Vanilla FedAvg initialized at $\bar{x}^0 = 1/2$ with local embeddings
$y_k^0 = g_k(\bar{x}^0)$, for any local period $I$ and any step-size sequence
$0 \le \eta^t \le 1/8$, every iterate $t \in \mathbb{N}$ satisfies $\bar{x}^t_0 \ge 1/2$. -/
theorem caseI_barX_ge_half (I : ℕ) (η : ℕ → ℝ)
    (hη0 : ∀ t, 0 ≤ η t) (hη1 : ∀ t, η t ≤ 1 / 8) (t : ℕ) :
    1 / 2 ≤
      ((vanillaFedAvgIterCaseI counterexampleF counterexampleG I η
        (vanillaFedAvgInitCaseI counterexampleG (ofReal1 (1 / 2))) t).barX) 0 := by
  suffices h : CaseIInvariant
      (vanillaFedAvgIterCaseI counterexampleF counterexampleG I η
        (vanillaFedAvgInitCaseI counterexampleG (ofReal1 (1 / 2))) t) from
    caseIInvariant_barX_ge_half h
  induction t with
  | zero =>
    rw [vanillaFedAvgIterCaseI_zero]
    exact ⟨by simp, by simp, fun _ ↦ rfl⟩
  | succ t ih =>
    rw [vanillaFedAvgIterCaseI_succ]
    exact caseIInvariant_step (hη0 t) (hη1 t) t ih

private def CaseIPreSyncInvariant (s : VanillaFedAvgIterates 2 1 1) : Prop :=
  ∃ z₀ z₁ : ℝ,
    1 / 2 ≤ z₀ ∧ 1 / 2 ≤ z₁ ∧
    s.y 0 = counterexampleG 0 (ofReal1 z₀) ∧
    s.y 1 = counterexampleG 1 (ofReal1 z₁) ∧
    ((s.x 0 = ofReal1 z₀ ∧ s.x 1 = ofReal1 z₁) ∨
      (s.x 0 = ofReal1 ((z₀ + z₁) / 2) ∧ s.x 1 = ofReal1 ((z₀ + z₁) / 2)))

private lemma caseIPreSyncInvariant_barX_ge_half {s : VanillaFedAvgIterates 2 1 1}
    (hs : CaseIPreSyncInvariant s) : 1 / 2 ≤ (s.barX) 0 := by
  rcases hs with ⟨z₀, z₁, hz₀, hz₁, _, _, hcases⟩
  rw [VanillaFedAvgIterates.barX_def, clientAverage_fin2_apply]
  rcases hcases with ⟨hx₀, hx₁⟩ | ⟨hx₀, hx₁⟩ <;> simp [hx₀, hx₁] <;> linarith

private lemma caseIPreSyncInvariant_step {I : ℕ} {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1 / 16)
    (t : ℕ) {s : VanillaFedAvgIterates 2 1 1} (hs : CaseIPreSyncInvariant s) :
    CaseIPreSyncInvariant
      (vanillaFedAvgStepCaseIPreSync counterexampleF counterexampleG I η t s) := by
  rcases hs with ⟨z₀, z₁, hz₀, hz₁, hy₀, hy₁, hcases⟩
  let xNext : Fin 2 → EuclideanSpace ℝ (Fin 1) := fun k ↦
    s.x k - η • detLocalGrad counterexampleF (counterexampleG k) (s.x k) (s.y k)
  have hx0_ge : 1 / 2 ≤ (s.x 0) 0 := by
    rcases hcases with ⟨hx₀, _⟩ | ⟨hx₀, _⟩ <;> simp [hx₀] <;> linarith
  have hx1_ge : 1 / 2 ≤ (s.x 1) 0 := by
    rcases hcases with ⟨_, hx₁⟩ | ⟨_, hx₁⟩ <;> simp [hx₁] <;> linarith
  have hx0_of_z0_gt : 1 < z₀ → 3 / 4 ≤ (s.x 0) 0 := fun _ ↦ by
    rcases hcases with ⟨hx₀, _⟩ | ⟨hx₀, _⟩ <;> simp [hx₀] <;> linarith
  have hx1_of_z1_gt : 2 < z₁ → 5 / 4 ≤ (s.x 1) 0 := fun _ ↦ by
    rcases hcases with ⟨_, hx₁⟩ | ⟨_, hx₁⟩ <;> simp [hx₁] <;> linarith
  have hnext0 : 1 / 2 ≤ (xNext 0) 0 := by
    change 1 / 2 ≤
      (s.x 0) 0 - η * (detLocalGrad counterexampleF (counterexampleG 0) (s.x 0) (s.y 0)) 0
    rw [detLocalGrad_counterexample_node0, hy₀, counterexampleG_zero]; simp only [ofReal1_apply]
    by_cases h1 : z₀ ≤ 1
    · have hneg : (4 * z₀ - 4) / Real.sqrt ((4 * z₀ - 4) ^ 2 + 4) ≤ 0 :=
        div_sqrt_sq_add_four_nonpos (by linarith)
      have hprod : η * (4 * ((4 * z₀ - 4) / Real.sqrt ((4 * z₀ - 4) ^ 2 + 4))) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hη0 (mul_nonpos_of_nonneg_of_nonpos (by norm_num) hneg)
      linarith
    · push Not at h1
      have hx0_34 := hx0_of_z0_gt h1
      have hle1 : (4 * z₀ - 4) / Real.sqrt ((4 * z₀ - 4) ^ 2 + 4) ≤ 1 :=
        div_sqrt_sq_add_four_le_one (4 * z₀ - 4)
      have hprod : η * (4 * ((4 * z₀ - 4) / Real.sqrt ((4 * z₀ - 4) ^ 2 + 4))) ≤ η * 4 :=
        mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by norm_num) hle1) hη0
      linarith
  have hnext1 : 1 / 2 ≤ (xNext 1) 0 := by
    change 1 / 2 ≤
      (s.x 1) 0 - η * (detLocalGrad counterexampleF (counterexampleG 1) (s.x 1) (s.y 1)) 0
    rw [detLocalGrad_counterexample_node1, hy₁, counterexampleG_one]; simp only [ofReal1_apply]
    by_cases h2 : z₁ ≤ 2
    · have hpos : 0 ≤ (-2 * z₁ + 4) / Real.sqrt ((-2 * z₁ + 4) ^ 2 + 4) :=
        div_sqrt_sq_add_four_nonneg (by linarith)
      have hprod : η * (-2 * ((-2 * z₁ + 4) / Real.sqrt ((-2 * z₁ + 4) ^ 2 + 4))) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hη0 (mul_nonpos_of_nonpos_of_nonneg (by norm_num) hpos)
      linarith
    · push Not at h2
      have hx1_54 := hx1_of_z1_gt h2
      have hge : -1 ≤ (-2 * z₁ + 4) / Real.sqrt ((-2 * z₁ + 4) ^ 2 + 4) :=
        neg_one_le_div_sqrt_sq_add_four (-2 * z₁ + 4)
      have h2le : -2 * ((-2 * z₁ + 4) / Real.sqrt ((-2 * z₁ + 4) ^ 2 + 4)) ≤ 2 := by
        nlinarith
      have hprod : η * (-2 * ((-2 * z₁ + 4) / Real.sqrt ((-2 * z₁ + 4) ^ 2 + 4))) ≤ η * 2 :=
        mul_le_mul_of_nonneg_left h2le hη0
      linarith
  by_cases hsync : (t + 1) % I = 0
  · rw [vanillaFedAvgStepCaseIPreSync_sync _ _ _ hsync]
    refine ⟨(xNext 0) 0, (xNext 1) 0, hnext0, hnext1,
      by dsimp only; rw [ofReal1_toReal1],
      by dsimp only; rw [ofReal1_toReal1], Or.inr ?_⟩
    have havg : clientAverage xNext = ofReal1 (((xNext 0) 0 + (xNext 1) 0) / 2) := by
      refine ext_fin1 ?_; rw [clientAverage_fin2_apply, ofReal1_apply]
    exact ⟨havg, havg⟩
  · rw [vanillaFedAvgStepCaseIPreSync_not_sync _ _ _ hsync]
    refine ⟨(xNext 0) 0, (xNext 1) 0, hnext0, hnext1,
      by dsimp only; rw [ofReal1_toReal1],
      by dsimp only; rw [ofReal1_toReal1], Or.inl ?_⟩
    exact ⟨(ofReal1_toReal1 (xNext 0)).symm, (ofReal1_toReal1 (xNext 1)).symm⟩

/-- Under the pre-synchronization variant of Case I of Vanilla FedAvg initialized at
$\bar{x}^0 = 1/2$ with $y_k^0 = g_k(\bar{x}^0)$, for any local period $I$ and any step-size
sequence $0 \le \eta^t \le 1/16$, every iterate $t \in \mathbb{N}$ satisfies
$\bar{x}^t_0 \ge 1/2$. -/
theorem caseI_preSync_barX_ge_half (I : ℕ) (η : ℕ → ℝ)
    (hη0 : ∀ t, 0 ≤ η t) (hη1 : ∀ t, η t ≤ 1 / 16) (t : ℕ) :
    1 / 2 ≤
      ((vanillaFedAvgIterCaseIPreSync counterexampleF counterexampleG I η
        (vanillaFedAvgInitCaseI counterexampleG (ofReal1 (1 / 2))) t).barX) 0 := by
  suffices h : CaseIPreSyncInvariant
      (vanillaFedAvgIterCaseIPreSync counterexampleF counterexampleG I η
        (vanillaFedAvgInitCaseI counterexampleG (ofReal1 (1 / 2))) t) from
    caseIPreSyncInvariant_barX_ge_half h
  induction t with
  | zero =>
    rw [vanillaFedAvgIterCaseIPreSync_zero]
    exact ⟨1 / 2, 1 / 2, le_rfl, le_rfl, rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩
  | succ t ih =>
    rw [vanillaFedAvgIterCaseIPreSync_succ]
    exact caseIPreSyncInvariant_step (hη0 t) (hη1 t) t ih

/-! ## Section 2: Non-Convergence Proof for Case II and Main Non-Convergence Theorem -/

/-- Auxiliary scalar step ratio $\epsilon_1(\eta, u) = \frac{4 \eta}{\sqrt{u^2 + 4}}$ in the
Case II two-step analysis. -/
noncomputable def caseIIEps1 (η u : ℝ) : ℝ := 4 * η / Real.sqrt (u ^ 2 + 4)

/-- Auxiliary scalar step ratio $\epsilon_2(\eta, u) = \frac{2 \eta}{\sqrt{u^2 + 4}}$ in the
Case II two-step analysis. -/
noncomputable def caseIIEps2 (η u : ℝ) : ℝ := 2 * η / Real.sqrt (u ^ 2 + 4)

/-- Unfolding lemma for `caseIIEps1`. -/
theorem caseIIEps1_def (η u : ℝ) : caseIIEps1 η u = 4 * η / Real.sqrt (u ^ 2 + 4) := rfl

/-- Unfolding lemma for `caseIIEps2`. -/
theorem caseIIEps2_def (η u : ℝ) : caseIIEps2 η u = 2 * η / Real.sqrt (u ^ 2 + 4) := rfl

/-- The step ratios satisfy $\epsilon_1(\eta, u) = 2 \epsilon_2(\eta, u)$. -/
theorem caseIIEps1_eq_two_mul_caseIIEps2 (η u : ℝ) :
    caseIIEps1 η u = 2 * caseIIEps2 η u := by unfold caseIIEps1 caseIIEps2; ring

/-- Explicit two-step update formula for $\bar{x}^{t+2}$ under Case II of Vanilla FedAvg starting
from a synchronized iterate $x_k^t = y_k^t = \bar{x}^t = u$ at any step $t$ with
$(t + 1) \bmod I \ne 0$:
$$\bar{x}^{t+2} = \left(1 - \frac{\epsilon_2^t}{2}\right) u
  + 2 \eta \frac{4 - 4 u (1 - \epsilon_1^t)}{\sqrt{(4 u (1 - \epsilon_1^t) - 4)^2 + 4}}
  + \eta \frac{4 - 2 u (1 + \epsilon_2^t)}{\sqrt{(-2 u (1 + \epsilon_2^t) + 4)^2 + 4}}.$$ -/
theorem caseII_two_step_barX_eq {I t : ℕ} (hnsync : (t + 1) % I ≠ 0) (η u : ℝ) :
    let s₀ := vanillaFedAvgInit (K := 2) (ofReal1 u) (ofReal1 u)
    let s₁ := vanillaFedAvgStepCaseII counterexampleF counterexampleG I η t s₀
    let s₂ := vanillaFedAvgStepCaseII counterexampleF counterexampleG I η (t + 1) s₁
    (s₂.barX) 0 =
      (1 - caseIIEps2 η u / 2) * u +
        2 * η * ((4 - 4 * u * (1 - caseIIEps1 η u)) /
          Real.sqrt ((4 * u * (1 - caseIIEps1 η u) - 4) ^ 2 + 4)) +
        η * ((4 - 2 * u * (1 + caseIIEps2 η u)) /
          Real.sqrt ((-2 * u * (1 + caseIIEps2 η u) + 4) ^ 2 + 4)) := by
  intro s₀ s₁ s₂
  have hs₁ : s₁ =
      ⟨fun k ↦ s₀.x k - η • detLocalGrad counterexampleF (counterexampleG k) (s₀.x k) (s₀.y k),
       fun k ↦ counterexampleG k
         (s₀.x k - η • detLocalGrad counterexampleF (counterexampleG k) (s₀.x k) (s₀.y k))⟩ := by
    dsimp [s₁]; exact vanillaFedAvgStepCaseII_not_sync _ _ _ hnsync s₀
  have hs₁_x0 : (s₁.x 0) 0 = u * (1 - caseIIEps1 η u) := by
    rw [hs₁]
    change
      (s₀.x 0) 0 - η * (detLocalGrad counterexampleF (counterexampleG 0) (s₀.x 0) (s₀.y 0)) 0 = _
    rw [detLocalGrad_counterexample_node0]
    simp only [s₀, vanillaFedAvgInit_x, vanillaFedAvgInit_y, ofReal1_apply, caseIIEps1]; ring
  have hs₁_x1 : (s₁.x 1) 0 = u * (1 + caseIIEps2 η u) := by
    rw [hs₁]
    change
      (s₀.x 1) 0 - η * (detLocalGrad counterexampleF (counterexampleG 1) (s₀.x 1) (s₀.y 1)) 0 = _
    rw [detLocalGrad_counterexample_node1]
    simp only [s₀, vanillaFedAvgInit_x, vanillaFedAvgInit_y, ofReal1_apply, caseIIEps2]; ring
  have hs₁_y0 : (s₁.y 0) 0 = 4 * u * (1 - caseIIEps1 η u) - 4 := by
    have hy0 : s₁.y 0 = counterexampleG 0 (s₁.x 0) := by rw [hs₁]
    rw [hy0, counterexampleG_zero, ofReal1_apply, hs₁_x0]; ring
  have hs₁_y1 : (s₁.y 1) 0 = -2 * u * (1 + caseIIEps2 η u) + 4 := by
    have hy1 : s₁.y 1 = counterexampleG 1 (s₁.x 1) := by rw [hs₁]
    rw [hy1, counterexampleG_one, ofReal1_apply, hs₁_x1]; ring
  dsimp [s₂]
  rw [barX_vanillaFedAvgStepCaseII Nat.zero_lt_two counterexampleF counterexampleG I η (t + 1) s₁,
    clientAverage_fin2_apply]
  change
    (((s₁.x 0) 0 - η * (detLocalGrad counterexampleF (counterexampleG 0) (s₁.x 0) (s₁.y 0)) 0) +
      ((s₁.x 1) 0 - η * (detLocalGrad counterexampleF (counterexampleG 1) (s₁.x 1) (s₁.y 1)) 0)) /
        2 = _
  rw [detLocalGrad_counterexample_node0, detLocalGrad_counterexample_node1,
    hs₁_x0, hs₁_x1, hs₁_y0, hs₁_y1]
  have heps : caseIIEps1 η u = 2 * caseIIEps2 η u := caseIIEps1_eq_two_mul_caseIIEps2 η u
  have hdiv1 :
      (4 * u * (1 - caseIIEps1 η u) - 4) /
        Real.sqrt ((4 * u * (1 - caseIIEps1 η u) - 4) ^ 2 + 4) =
      -((4 - 4 * u * (1 - caseIIEps1 η u)) /
        Real.sqrt ((4 * u * (1 - caseIIEps1 η u) - 4) ^ 2 + 4)) := by rw [← neg_div, neg_sub]
  have hdiv2 :
      (-2 * u * (1 + caseIIEps2 η u) + 4) /
        Real.sqrt ((-2 * u * (1 + caseIIEps2 η u) + 4) ^ 2 + 4) =
      (4 - 2 * u * (1 + caseIIEps2 η u)) /
        Real.sqrt ((-2 * u * (1 + caseIIEps2 η u) + 4) ^ 2 + 4) := by congr 1; ring
  rw [hdiv1, hdiv2]; linear_combination -(u / 2) * heps

/-- After two local steps of Case II starting from a synchronized iterate
$x_k^t = y_k^t = u \ge 1/2$ with $0 \le \eta \le 1/8$, client $0$'s parameter coordinate remains at
least $1/2$. -/
theorem caseII_two_step_node0_ge_half {u η : ℝ} (hu : 1 / 2 ≤ u) (hη0 : 0 ≤ η)
    (hη1 : η ≤ 1 / 8) :
    let x₀' := u - 4 * η * (u / Real.sqrt (u ^ 2 + 4))
    1 / 2 ≤ x₀' - 4 * η * ((4 * x₀' - 4) / Real.sqrt ((4 * x₀' - 4) ^ 2 + 4)) := by
  intro x₀'
  by_cases hx : 1 / 2 ≤ x₀'
  · exact caseI_localStep_node0_ge_half hx hη0 hη1
  · push Not at hx
    have hpsi_u_le1 : u / Real.sqrt (u ^ 2 + 4) ≤ 1 := div_sqrt_sq_add_four_le_one u
    have hstep_le : 4 * η * (u / Real.sqrt (u ^ 2 + 4)) ≤ 1 / 2 := by
      linarith [mul_le_mul_of_nonneg_left hpsi_u_le1 (show 0 ≤ 4 * η by linarith)]
    have hu_lt1 : u < 1 := by dsimp [x₀'] at hx; linarith
    have hmono := div_sqrt_sq_add_four_mono (by linarith) (show u ≤ 4 - 4 * x₀' by linarith)
    have hsymm :
        (4 * x₀' - 4) / Real.sqrt ((4 * x₀' - 4) ^ 2 + 4) =
          -((4 - 4 * x₀') / Real.sqrt ((4 - 4 * x₀') ^ 2 + 4)) := by
      rw [show (4 * x₀' - 4) ^ 2 = (4 - 4 * x₀') ^ 2 by ring, ← neg_div, neg_sub]
    rw [hsymm]
    have hmul := mul_le_mul_of_nonneg_left hmono (show 0 ≤ 4 * η by linarith)
    dsimp [x₀']; linarith

/-- After two local steps of Case II starting from a synchronized iterate
$x_k^t = y_k^t = u \ge 1/2$ with $0 \le \eta \le 1/8$, client $1$'s parameter coordinate remains at
least $1/2$. -/
theorem caseII_two_step_node1_ge_half {u η : ℝ} (hu : 1 / 2 ≤ u) (hη0 : 0 ≤ η)
    (hη1 : η ≤ 1 / 8) :
    let x₁' := u + 2 * η * (u / Real.sqrt (u ^ 2 + 4))
    1 / 2 ≤ x₁' + 2 * η * ((-2 * x₁' + 4) / Real.sqrt ((-2 * x₁' + 4) ^ 2 + 4)) := by
  intro x₁'
  have hx₁' : 1 / 2 ≤ x₁' := by
    dsimp [x₁']
    have hpos : 0 ≤ 2 * η * (u / Real.sqrt (u ^ 2 + 4)) :=
      mul_nonneg (by linarith) (div_sqrt_sq_add_four_nonneg (by linarith))
    linarith
  exact caseI_localStep_node1_ge_half hx₁' hη0 hη1

private def PreSyncGeHalf (η : ℝ) (s : VanillaFedAvgIterates 2 1 1) : Prop :=
  1 / 2 ≤ (s.x 0) 0 - η * (detLocalGrad counterexampleF (counterexampleG 0) (s.x 0) (s.y 0)) 0 ∧
  1 / 2 ≤ (s.x 1) 0 - η * (detLocalGrad counterexampleF (counterexampleG 1) (s.x 1) (s.y 1)) 0

private lemma preSyncGeHalf_of_caseIInvariant {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1 / 8)
    {s : VanillaFedAvgIterates 2 1 1} (hs : CaseIInvariant s) : PreSyncGeHalf η s := by
  rcases hs with ⟨hx0, hx1, hy⟩; refine ⟨?_, ?_⟩
  · rw [detLocalGrad_counterexample_node0, hy 0, counterexampleG_zero, ofReal1_apply]
    convert caseI_localStep_node0_ge_half hx0 hη0 hη1 using 1; ring
  · rw [detLocalGrad_counterexample_node1, hy 1, counterexampleG_one, ofReal1_apply]
    convert caseI_localStep_node1_ge_half hx1 hη0 hη1 using 1; ring

private lemma caseIInvariant_stepCaseI_of_preSyncGeHalf {I t : ℕ} {η : ℝ}
    {s : VanillaFedAvgIterates 2 1 1} (hs : PreSyncGeHalf η s) :
    CaseIInvariant (vanillaFedAvgStepCaseI counterexampleF counterexampleG I η t s) := by
  rcases hs with ⟨h0, h1⟩
  by_cases hsync : (t + 1) % I = 0
  · rw [vanillaFedAvgStepCaseI_sync _ _ _ hsync]
    refine ⟨?_, ?_, fun _ ↦ rfl⟩ <;>
    · simp only [vanillaFedAvgInitCaseI_x, clientAverage_fin2_apply]
      change 1 / 2 ≤
        (((s.x 0) 0 - η * (detLocalGrad counterexampleF (counterexampleG 0) (s.x 0) (s.y 0)) 0) +
          ((s.x 1) 0 - η * (detLocalGrad counterexampleF (counterexampleG 1) (s.x 1) (s.y 1)) 0)) /
            2
      linarith
  · rw [vanillaFedAvgStepCaseI_not_sync _ _ _ hsync]
    exact ⟨h0, h1, fun _ ↦ rfl⟩

private lemma caseIInvariant_stepCaseII_of_not_sync {I t : ℕ} (hnsync : (t + 1) % I ≠ 0)
    {η : ℝ} {s : VanillaFedAvgIterates 2 1 1} (hs : PreSyncGeHalf η s) :
    CaseIInvariant (vanillaFedAvgStepCaseII counterexampleF counterexampleG I η t s) := by
  rcases hs with ⟨h0, h1⟩
  rw [vanillaFedAvgStepCaseII_not_sync _ _ _ hnsync]; exact ⟨h0, h1, fun _ ↦ rfl⟩

private lemma exists_sync_stepCaseII_of_sync {I t : ℕ} (hsync : (t + 1) % I = 0)
    {η : ℝ} {s : VanillaFedAvgIterates 2 1 1} (hs : PreSyncGeHalf η s) :
    ∃ u' : ℝ, 1 / 2 ≤ u' ∧
      vanillaFedAvgStepCaseII counterexampleF counterexampleG I η t s =
        vanillaFedAvgInit (ofReal1 u') (ofReal1 u') := by
  rcases hs with ⟨h0, h1⟩
  let xNext : Fin 2 → EuclideanSpace ℝ (Fin 1) := fun k ↦
    s.x k - η • detLocalGrad counterexampleF (counterexampleG k) (s.x k) (s.y k)
  let u' : ℝ := (clientAverage xNext) 0
  have hu' : 1 / 2 ≤ u' := by
    dsimp [u', xNext]; rw [clientAverage_fin2_apply]
    change 1 / 2 ≤
      (((s.x 0) 0 - η * (detLocalGrad counterexampleF (counterexampleG 0) (s.x 0) (s.y 0)) 0) +
        ((s.x 1) 0 - η * (detLocalGrad counterexampleF (counterexampleG 1) (s.x 1) (s.y 1)) 0)) /
          2
    linarith
  refine ⟨u', hu', ?_⟩
  rw [vanillaFedAvgStepCaseII_sync _ _ _ hsync]
  dsimp only
  rw [globalInnerObj_counterexampleG]
  have hbar : clientAverage xNext = ofReal1 u' := (ofReal1_toReal1 (clientAverage xNext)).symm
  rw [hbar]

private lemma preSyncGeHalf_first_local_step {I t : ℕ} (hnsync : (t + 1) % I ≠ 0)
    {u η : ℝ} (hu : 1 / 2 ≤ u) (hη0 : 0 ≤ η) (hη1 : η ≤ 1 / 8) :
    PreSyncGeHalf η
      (vanillaFedAvgStepCaseII counterexampleF counterexampleG I η t
        (vanillaFedAvgInit (ofReal1 u) (ofReal1 u))) := by
  rw [vanillaFedAvgStepCaseII_not_sync _ _ _ hnsync]
  dsimp only [PreSyncGeHalf]
  simp only [vanillaFedAvgInit_x, vanillaFedAvgInit_y]
  refine ⟨?_, ?_⟩
  · rw [detLocalGrad_counterexample_node0, counterexampleG_zero, ofReal1_apply]
    let d0 := (detLocalGrad counterexampleF (counterexampleG 0) (ofReal1 u) (ofReal1 u)) 0
    change 1 / 2 ≤ (u - η * d0) -
      η * (4 * ((4 * (u - η * d0) - 4) / Real.sqrt ((4 * (u - η * d0) - 4) ^ 2 + 4)))
    dsimp only [d0]; rw [detLocalGrad_counterexample_node0, ofReal1_apply]
    convert caseII_two_step_node0_ge_half hu hη0 hη1 using 1; ring_nf
  · rw [detLocalGrad_counterexample_node1, counterexampleG_one, ofReal1_apply]
    let d1 := (detLocalGrad counterexampleF (counterexampleG 1) (ofReal1 u) (ofReal1 u)) 0
    change 1 / 2 ≤ (u - η * d1) -
      η * (-2 * ((-2 * (u - η * d1) + 4) / Real.sqrt ((-2 * (u - η * d1) + 4) ^ 2 + 4)))
    dsimp only [d1]; rw [detLocalGrad_counterexample_node1, ofReal1_apply]
    convert caseII_two_step_node1_ge_half hu hη0 hη1 using 1; ring_nf

private lemma mod_ne_zero_of_lt {I s j : ℕ} (hj0 : 0 < j) (hjI : j < I) :
    (s * I + j) % I ≠ 0 := by
  rw [Nat.add_comm (s * I) j, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hjI]; exact hj0.ne'

private lemma caseII_within_round_preSyncGeHalf {I : ℕ} {η : ℝ}
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1 / 8)
    (s₀ : VanillaFedAvgIterates 2 1 1) (s : ℕ) {u : ℝ} (hu : 1 / 2 ≤ u)
    (hstart : vanillaFedAvgIterCaseII counterexampleF counterexampleG I (fun _ ↦ η) s₀ (s * I) =
      vanillaFedAvgInit (ofReal1 u) (ofReal1 u)) :
    ∀ m : ℕ, m + 1 < I →
      PreSyncGeHalf η
        (vanillaFedAvgIterCaseII counterexampleF counterexampleG I (fun _ ↦ η) s₀
          (s * I + (m + 1))) := by
  intro m; induction m with
  | zero =>
    intro h1I
    have hnsync : (s * I + 1) % I ≠ 0 := mod_ne_zero_of_lt Nat.zero_lt_one h1I
    rw [vanillaFedAvgIterCaseII_succ, hstart]
    exact preSyncGeHalf_first_local_step hnsync hu hη0 hη1
  | succ m ih =>
    intro hmI
    have hnsync : ((s * I + (m + 1)) + 1) % I ≠ 0 := by
      rw [Nat.add_assoc]; exact mod_ne_zero_of_lt (Nat.succ_pos _) hmI
    rw [← Nat.add_assoc, vanillaFedAvgIterCaseII_succ]
    exact preSyncGeHalf_of_caseIInvariant hη0 hη1
      (caseIInvariant_stepCaseII_of_not_sync hnsync (ih (Nat.lt_of_succ_lt hmI)))

private lemma caseII_commRound_sync_eq {I : ℕ} (hI : 1 < I) {η : ℝ}
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1 / 8) (s : ℕ) :
    ∃ u : ℝ, 1 / 2 ≤ u ∧
      vanillaFedAvgIterCaseII counterexampleF counterexampleG I (fun _ ↦ η)
        (vanillaFedAvgInit (ofReal1 (1 / 2)) (ofReal1 (1 / 2))) (s * I) =
      vanillaFedAvgInit (ofReal1 u) (ofReal1 u) := by
  induction s with
  | zero => exact ⟨1 / 2, le_rfl, by simp⟩
  | succ s ih =>
    rcases ih with ⟨u, hu, hstart⟩
    have hpre := caseII_within_round_preSyncGeHalf hη0 hη1
      (vanillaFedAvgInit (ofReal1 (1 / 2)) (ofReal1 (1 / 2))) s hu hstart (I - 2) (by omega)
    rw [show s * I + (I - 2 + 1) = s * I + (I - 1) by omega] at hpre
    have hidx2 : (s + 1) * I = (s * I + (I - 1)) + 1 := by rw [Nat.succ_mul]; omega
    have hsync : ((s * I + (I - 1)) + 1) % I = 0 := by rw [← hidx2, Nat.mul_mod_left]
    rw [hidx2, vanillaFedAvgIterCaseII_succ]
    exact exists_sync_stepCaseII_of_sync hsync hpre

/-- Under Case II of Vanilla FedAvg initialized at $\bar{x}^0 = \bar{y}^0 = 1/2$, for any local
period $I > 1$ and any constant step size $0 \le \eta \le 1/8$ (in particular any
$0 < \eta < 1/22$), the server parameter $\bar{x}^{sI}$ at every communication round
$s \in \mathbb{N}$ satisfies $\bar{x}^{sI}_0 \ge 1/2$. -/
theorem caseII_barX_commRound_ge_half {I : ℕ} (hI : 1 < I) {η : ℝ}
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1 / 8) (s : ℕ) :
    1 / 2 ≤
      ((vanillaFedAvgIterCaseII counterexampleF counterexampleG I (fun _ ↦ η)
        (vanillaFedAvgInit (ofReal1 (1 / 2)) (ofReal1 (1 / 2))) (s * I)).barX) 0 := by
  rcases caseII_commRound_sync_eq hI hη0 hη1 s with ⟨u, hu, heq⟩
  rw [heq, barX_vanillaFedAvgInit Nat.zero_lt_two, ofReal1_apply]; exact hu

/-- Under Case I of Vanilla FedAvg with the shared initialization $\bar{x}^0 = \bar{y}^0 = 1/2$,
for any local period $I > 1$ and any constant step size $0 \le \eta \le 1/8$, the server parameter
$\bar{x}^{sI}$ at every communication round $s \in \mathbb{N}$ satisfies
$\bar{x}^{sI}_0 \ge 1/2$. -/
theorem caseI_sharedInit_barX_commRound_ge_half {I : ℕ} (hI : 1 < I) {η : ℝ}
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1 / 8) (s : ℕ) :
    1 / 2 ≤
      ((vanillaFedAvgIterCaseI counterexampleF counterexampleG I (fun _ ↦ η)
        (vanillaFedAvgInit (ofReal1 (1 / 2)) (ofReal1 (1 / 2))) (s * I)).barX) 0 := by
  let s₀ := vanillaFedAvgInit (K := 2) (ofReal1 (1 / 2)) (ofReal1 (1 / 2))
  rcases Nat.eq_zero_or_pos s with rfl | hs_pos
  · simp [barX_vanillaFedAvgInit Nat.zero_lt_two]
  · have hnsync0 : (0 + 1) % I ≠ 0 := by
      simpa using mod_ne_zero_of_lt (s := 0) Nat.zero_lt_one hI
    have hstep1_eq :
        vanillaFedAvgIterCaseI counterexampleF counterexampleG I (fun _ ↦ η) s₀ 1 =
          vanillaFedAvgStepCaseII counterexampleF counterexampleG I η 0 s₀ := by
      rw [vanillaFedAvgIterCaseI_succ, vanillaFedAvgIterCaseI_zero,
        vanillaFedAvgStepCaseI_not_sync _ _ _ hnsync0,
        vanillaFedAvgStepCaseII_not_sync _ _ _ hnsync0]
    have hpre1 : PreSyncGeHalf η
        (vanillaFedAvgIterCaseI counterexampleF counterexampleG I (fun _ ↦ η) s₀ 1) := by
      rw [hstep1_eq]; exact preSyncGeHalf_first_local_step hnsync0 le_rfl hη0 hη1
    have hgood2 : ∀ m : ℕ, CaseIInvariant
        (vanillaFedAvgIterCaseI counterexampleF counterexampleG I (fun _ ↦ η) s₀ (m + 2)) := by
      intro m; induction m with
      | zero =>
        rw [show (0 + 2 : ℕ) = 1 + 1 from rfl, vanillaFedAvgIterCaseI_succ]
        exact caseIInvariant_stepCaseI_of_preSyncGeHalf hpre1
      | succ m ih =>
        rw [show m + 1 + 2 = (m + 2) + 1 by omega, vanillaFedAvgIterCaseI_succ]
        exact caseIInvariant_step hη0 hη1 (m + 2) ih
    have hsI_ge2 : 2 ≤ s * I := by
      calc 2 = 1 * 2 := by ring
        _ ≤ s * I := Nat.mul_le_mul hs_pos hI
    rw [(Nat.sub_add_cancel hsI_ge2).symm]
    exact caseIInvariant_barX_ge_half (hgood2 (s * I - 2))

/-- Main non-convergence theorem for Vanilla FedAvg on federated compositional optimization:
there exist $K = 2$ local inner functions $g_k$, an outer function $f$ (with $h_k = 0$), an initial
point $x_0 \in \mathbb{R}^1$, and a step-size threshold $C_\eta = 1/22 > 0$ satisfying
`LipAssump`, `StochLipAssump`, `BoundedVarAssump`, and `BoundedHeteroAssump` such that the
composite objective $\Phi(x) = f(\frac{1}{K}\sum_k g_k(x))$ has a unique stationary point $x^* = 0$,
and for every local period $I > 1$:
(1) under Case I from local-embedding initialization $y_k^0 = g_k(x_0)$, for every time-varying
step-size sequence $0 < \eta^t < C_\eta$ and every iteration $t \in \mathbb{N}$, the server average
$\bar{x}^t$ satisfies $\|\bar{x}^t - x^*\| \ge 1/2$ and $\|\nabla \Phi(\bar{x}^t)\|^2 \ge 1/17$;
(2) under both Cases I and II from the shared initialization $(x_0, g(x_0))$, for every constant
step size $0 < \eta < C_\eta$ and every communication round $s \in \mathbb{N}$, the server averages
$\bar{x}^{sI}_{\mathrm{I}}$ and $\bar{x}^{sI}_{\mathrm{II}}$ satisfy
$\|\bar{x}^{sI} - x^*\| \ge 1/2$ and $\|\nabla \Phi(\bar{x}^{sI})\|^2 \ge 1/17 > 0$. -/
theorem vanillaFedAvg_nonconvergence :
    ∃ (f : EuclideanSpace ℝ (Fin 1) → ℝ)
      (g : Fin 2 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (x₀ : EuclideanSpace ℝ (Fin 1)) (C_η : ℝ),
      0 < C_η ∧
      LipAssump (fun _ _ ↦ 0) f g (1 / 2) 1 1 1 4 ∧
      StochLipAssump (fun _ : Fin 2 ↦ Measure.dirac ())
        (fun _ _ ↦ 0) f g (fun k x _ ↦ g k x) (1 / 2) 1 1 1 4 ∧
      BoundedVarAssump
        (fun _ : Fin 2 ↦ Measure.dirac ()) (fun _ : Fin 2 ↦ Measure.dirac ())
        (fun _ _ ↦ 0) g
        (fun _ x _ ↦ gradient (fun _ : EuclideanSpace ℝ (Fin 1) ↦ (0 : ℝ)) x)
        (fun k x _ ↦ g k x) (fun k x _ ↦ adjointJacobian (g k) x) 1 1 ∧
      BoundedHeteroAssump (fun _ _ ↦ 0) g 1 3 ∧
      (∀ x : EuclideanSpace ℝ (Fin 1),
        gradient (fedCompositeObj (fun _ _ ↦ 0) f g) x = 0 ↔ x = 0) ∧
      (∀ I : ℕ, 1 < I → ∀ η : ℕ → ℝ, (∀ t : ℕ, 0 < η t ∧ η t < C_η) → ∀ t : ℕ,
        let xBarI := (vanillaFedAvgIterCaseI f g I η (vanillaFedAvgInitCaseI g x₀) t).barX
        1 / 2 ≤ xBarI 0 ∧ 1 / 2 ≤ ‖xBarI - 0‖ ∧
        1 / 17 ≤ ‖gradient (fedCompositeObj (fun _ _ ↦ 0) f g) xBarI‖ ^ 2) ∧
      (∀ I : ℕ, 1 < I → ∀ η : ℝ, 0 < η → η < C_η → ∀ s : ℕ,
        let s₀ := vanillaFedAvgInit x₀ (globalInnerObj g x₀)
        let xBarI := (vanillaFedAvgIterCaseI f g I (fun _ ↦ η) s₀ (s * I)).barX
        let xBarII := (vanillaFedAvgIterCaseII f g I (fun _ ↦ η) s₀ (s * I)).barX
        1 / 2 ≤ xBarI 0 ∧ 1 / 2 ≤ ‖xBarI - 0‖ ∧
        1 / 17 ≤ ‖gradient (fedCompositeObj (fun _ _ ↦ 0) f g) xBarI‖ ^ 2 ∧
        1 / 2 ≤ xBarII 0 ∧ 1 / 2 ≤ ‖xBarII - 0‖ ∧
        1 / 17 ≤ ‖gradient (fedCompositeObj (fun _ _ ↦ 0) f g) xBarII‖ ^ 2) := by
  refine ⟨counterexampleF, counterexampleG, ofReal1 (1 / 2), 1 / 22, by norm_num,
    lipAssump_counterexample,
    stochLipAssump_counterexample,
    boundedVarAssump_counterexample zero_lt_one zero_lt_one,
    boundedHeteroAssump_counterexample,
    gradient_fedCompositeObj_counterexample_eq_zero, ?_, ?_⟩
  · intro I _ η hη t
    have hI_ge := caseI_barX_ge_half I η (fun r ↦ (hη r).1.le)
      (fun r ↦ by linarith [(hη r).2]) t
    have hGradI := norm_gradient_fedCompositeObj_counterexample_sq_ge hI_ge
    exact ⟨hI_ge, hGradI.1, hGradI.2⟩
  · intro I hI η hη0 hηC s
    have hη1 : η ≤ 1 / 8 := by linarith
    dsimp only
    rw [globalInnerObj_counterexampleG]
    have hI_ge := caseI_sharedInit_barX_commRound_ge_half hI hη0.le hη1 s
    have hII_ge := caseII_barX_commRound_ge_half hI hη0.le hη1 s
    have hGradI := norm_gradient_fedCompositeObj_counterexample_sq_ge hI_ge
    have hGradII := norm_gradient_fedCompositeObj_counterexample_sq_ge hII_ge
    exact ⟨hI_ge, hGradI.1, hGradI.2, hII_ge, hGradII.1, hGradII.2⟩

end Papers.arxiv_2311_12652
