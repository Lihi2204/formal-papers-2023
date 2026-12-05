module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Cardona-Vasquez, Thomas Klatzer, and
   Sonja Wogrin, "Enhancing Time Series Aggregation For Power System Optimization Models:
   Incorporating Network and Ramping Constraints", arXiv:2310.19369 (v1),
   https://arxiv.org/abs/2310.19369v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2310_19369.RampingDuality

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Marginal Cost Chains and Four-Hour Benchmark for Ramping Dispatch

Formalization of the marginal cost integer linear combination `(5)`, ramp-up/ramp-down KKT chain
identities, Table VI marginal cost decomposition, and the four-hour economic dispatch benchmark
(Tables II and III) from Sections III-C and IV-B of David Cardona-Vasquez, Thomas Klatzer, and
Sonja Wogrin, *Enhancing Time Series Aggregation For Power System Optimization Models:
Incorporating Network and Ramping Constraints* (`arXiv:2310.19369v1`), proved under standard Lean
axioms.

## Main declarations

- **Marginal cost `(5)` & ramping chains**:
  `Papers.arxiv_2310_19369.marginalCostCombo`,
  `Papers.arxiv_2310_19369.rmp_rampUpChain_duals`,
  `Papers.arxiv_2310_19369.rmp_rampUpChain_of_kkt`,
  `Papers.arxiv_2310_19369.rmp_rampDownChain_of_kkt`,
  `Papers.arxiv_2310_19369.rmp_nspRampUpChain_duals`,
  `Papers.arxiv_2310_19369.exists_rmpDualOptimal_neg_mc`,
  `Papers.arxiv_2310_19369.tableVI_marginalCost_rows`.
- **Four-hour benchmark (Tables II & III)**:
  `Papers.arxiv_2310_19369.fourHourNoRamp_optimal`,
  `Papers.arxiv_2310_19369.fourHourRmp_dualOptimal_family`,
  `Papers.arxiv_2310_19369.fourHourRmp_optimal`,
  `Papers.arxiv_2310_19369.fourHourRmp_dualOptimal_mc_eq`,
  `Papers.arxiv_2310_19369.fourHourRmp_paperMC_not_dualOptimal`,
  `Papers.arxiv_2310_19369.fourHourRmp_demand_perturb_period4`.

## Source correspondence

- `bare_jrnl.tex`, Section III-C (`\label{ssec:rampingalg}`, lines 790–846) and Section IV-B
  Table VI (`\label{tab_decomp}`,
  lines 934–950): `marginalCostCombo`, `rmp_rampUpChain_duals`, `rmp_rampUpChain_of_kkt`,
  `rmp_rampDownChain_of_kkt`, `rmp_nspRampUpChain_duals`, `exists_rmpDualOptimal_neg_mc`,
  `tableVI_marginalCost_rows`.
- `bare_jrnl.tex`, Section III-C Table II
  (`\label{tab_mc_example:no_ramp}`, lines 800–811) and Table III (`\label{tab_mc_example}`,
  lines 813–824): `fourHourNoRamp_optimal`, `fourHourRmp_dualOptimal_family`,
  `fourHourRmp_optimal`, `fourHourRmp_dualOptimal_mc_eq`, `fourHourRmp_paperMC_not_dualOptimal`,
  `fourHourRmp_demand_perturb_period4`.

## Formalization Notes

- **Erratum 3 (Table II `\label{tab_mc_example:no_ramp}` Period 3 ramp-up, line 808)**: Table II
  prints `100.0` despite listing thermal production `171.0` in Period 2 and `266.0` in Period 3
  (`266.0 - 171.0 = 95.0 ≠ 100.0`, verified in `fourHourNoRamp_optimal`).
- **Erratum 4 (Table III `\label{tab_mc_example}` marginal cost vector, lines 796, 818–823)**:
  Table III prints `MC = [24, 24, 45, 66]` alongside wind dispatch `[40.0, 5.0, 10.7, 20.0]`
  (`wMax 2 = 15.7`) and interior thermal production `[130.2, 171.0, 271.0, 371.0]`. Every
  dual-optimal solution of `(4)` satisfies `mc 2 = 3` and `∑ k, mc k = 96`, with
  `mc = ![24, 24 - 21 * θ, 3, 45 + 21 * θ]` (`0 ≤ θ ≤ 1`), so `![24, 24, 45, 66]`
  (`∑ k = 159 ≠ 96`) is not dual-optimal (`fourHourRmp_paperMC_not_dualOptimal`), while `66` is
  the Period-4 right-hand demand derivative (`fourHourRmp_demand_perturb_period4`).
-/

@[expose] public section

namespace Papers.arxiv_2310_19369

/-! ### 1. Marginal Cost Integer Linear Combinations `(5)` and Ramping Chains -/

section MarginalCostChains

/-- Integer linear combination `(5)`: `MC_k = a * VC_nsp + b * VC_t + c * VC_w`. -/
def marginalCostCombo (vcNsp vcT vcW : ℝ) (a b c : ℤ) : ℝ :=
  (a : ℝ) * vcNsp + (b : ℝ) * vcT + (c : ℝ) * vcW

lemma marginalCostCombo_def (vcNsp vcT vcW : ℝ) (a b c : ℤ) :
    marginalCostCombo vcNsp vcT vcW a b c = (a : ℝ) * vcNsp + (b : ℝ) * vcT + (c : ℝ) * vcW := rfl

@[simp, grind =] lemma marginalCostCombo_apply (vcNsp vcT vcW : ℝ) (a b c : ℤ) :
    marginalCostCombo vcNsp vcT vcW a b c = (a : ℝ) * vcNsp + (b : ℝ) * vcT + (c : ℝ) * vcW := rfl

private lemma sum_rmpDualDiff_range {N : ℕ} (mu : Fin N → ℝ) (i₀ m : ℕ) (hm : i₀ + m ≤ N) :
    ∑ s : Fin (m + 1),
      (rmpInDual mu ⟨i₀ + s.val, by omega⟩ - rmpOutDual mu ⟨i₀ + s.val, by omega⟩) =
      (if h0 : 0 < i₀ then mu ⟨i₀ - 1, by omega⟩ else 0) -
        (if hN : i₀ + m < N then mu ⟨i₀ + m, hN⟩ else 0) := by
  induction m with
  | zero =>
    rw [Fin.sum_univ_one]; simp only [Fin.val_zero, add_zero, rmpInDual_def, rmpOutDual_def]
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]; have ih' := ih (by omega)
    simp only [Fin.val_castSucc, Fin.val_last] at ih' ⊢; rw [ih']
    have hIn : rmpInDual mu ⟨i₀ + (m + 1), by omega⟩ = mu ⟨i₀ + m, by omega⟩ := by
      rw [rmpInDual_def]; simp
    have hOut : rmpOutDual mu ⟨i₀ + (m + 1), by omega⟩ =
        if hN : i₀ + (m + 1) < N then mu ⟨i₀ + (m + 1), hN⟩ else 0 := rmpOutDual_def mu _
    have hlt : i₀ + m < N := by omega
    simp [hIn, hOut, hlt]

private lemma thermal_stationarity_sum_range {N : ℕ} {Th : Type*}
    {vcT : Th → ℝ} {mc : Fin (N + 1) → ℝ} {muUp muDn : Th → Fin N → ℝ}
    {nuLoT nuHiT : Th → Fin (N + 1) → ℝ} (t₀ : Th) (i₀ m : ℕ) (hm : i₀ + m ≤ N)
    (hstat : ∀ k, mc k = vcT t₀ + (rmpInDual (muUp t₀) k - rmpOutDual (muUp t₀) k) -
      (rmpInDual (muDn t₀) k - rmpOutDual (muDn t₀) k) - nuLoT t₀ k + nuHiT t₀ k)
    (hNuT : ∀ s : Fin (m + 1), nuLoT t₀ ⟨i₀ + s.val, by omega⟩ = 0 ∧
      nuHiT t₀ ⟨i₀ + s.val, by omega⟩ = 0)
    (hUpBnd : (∀ h0 : 0 < i₀, muUp t₀ ⟨i₀ - 1, by omega⟩ = 0) ∧
      (∀ hN : i₀ + m < N, muUp t₀ ⟨i₀ + m, hN⟩ = 0))
    (hDnBnd : (∀ h0 : 0 < i₀, muDn t₀ ⟨i₀ - 1, by omega⟩ = 0) ∧
      (∀ hN : i₀ + m < N, muDn t₀ ⟨i₀ + m, hN⟩ = 0)) :
    ∑ s : Fin (m + 1), mc ⟨i₀ + s.val, by omega⟩ = ((m : ℝ) + 1) * vcT t₀ := by
  have hlt (s : Fin (m + 1)) : i₀ + s.val < N + 1 :=
    Nat.lt_succ_of_le (le_trans (Nat.add_le_add_left (Nat.le_of_lt_succ s.isLt) i₀) hm)
  have hterm (s : Fin (m + 1)) : mc ⟨i₀ + s.val, hlt s⟩ = vcT t₀ +
      (rmpInDual (muUp t₀) ⟨i₀ + s.val, hlt s⟩ - rmpOutDual (muUp t₀) ⟨i₀ + s.val, hlt s⟩) -
      (rmpInDual (muDn t₀) ⟨i₀ + s.val, hlt s⟩ - rmpOutDual (muDn t₀) ⟨i₀ + s.val, hlt s⟩) := by
    rw [hstat ⟨i₀ + s.val, hlt s⟩, (hNuT s).1, (hNuT s).2]; ring
  have hU := sum_rmpDualDiff_range (muUp t₀) i₀ m hm
  have hD := sum_rmpDualDiff_range (muDn t₀) i₀ m hm
  have hu0 : (if h0 : 0 < i₀ then muUp t₀ ⟨i₀ - 1, by omega⟩ else 0) = 0 :=
    if h0 : 0 < i₀ then by simp [h0, hUpBnd.1 h0] else by simp [h0]
  have huN : (if hN : i₀ + m < N then muUp t₀ ⟨i₀ + m, hN⟩ else 0) = 0 :=
    if hN : i₀ + m < N then by simp [hN, hUpBnd.2 hN] else by simp [hN]
  have hd0 : (if h0 : 0 < i₀ then muDn t₀ ⟨i₀ - 1, by omega⟩ else 0) = 0 :=
    if h0 : 0 < i₀ then by simp [h0, hDnBnd.1 h0] else by simp [h0]
  have hdN : (if hN : i₀ + m < N then muDn t₀ ⟨i₀ + m, hN⟩ else 0) = 0 :=
    if hN : i₀ + m < N then by simp [hN, hDnBnd.2 hN] else by simp [hN]
  calc ∑ s : Fin (m + 1), mc ⟨i₀ + s.val, by omega⟩
      = ∑ s : Fin (m + 1), (vcT t₀ + (rmpInDual (muUp t₀) ⟨i₀ + s.val, hlt s⟩ -
          rmpOutDual (muUp t₀) ⟨i₀ + s.val, hlt s⟩) -
          (rmpInDual (muDn t₀) ⟨i₀ + s.val, hlt s⟩ -
            rmpOutDual (muDn t₀) ⟨i₀ + s.val, hlt s⟩)) :=
        Finset.sum_congr rfl fun s _ ↦ hterm s
    _ = ((m + 1 : ℕ) : ℝ) * vcT t₀ := by
        simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hU, hD, hu0, huN, hd0, hdN]
        ring
    _ = ((m : ℝ) + 1) * vcT t₀ := by rw [Nat.cast_add, Nat.cast_one]

/-- Ramp-up chain marginal cost formula `(5)` from vanishing boundary and thermal duals:
`MC_{i₀+m} = (m + 1) * VC_t - m * VC_w`. -/
theorem rmp_rampUpChain_duals {N : ℕ} {W Th : Type*} {vcW : W → ℝ} {vcT : Th → ℝ} {vcNsp : ℝ}
    {mc : Fin (N + 1) → ℝ} {muUp muDn : Th → Fin N → ℝ}
    {nuLoW nuHiW : W → Fin (N + 1) → ℝ} {nuLoT nuHiT : Th → Fin (N + 1) → ℝ}
    (hd : IsRmpDualFeasible vcW vcT vcNsp mc muUp muDn nuLoW nuHiW nuLoT nuHiT)
    (t₀ : Th) (w₀ : W) (i₀ m : ℕ) (hm : i₀ + m ≤ N)
    (hNuT : ∀ s : Fin (m + 1), nuLoT t₀ ⟨i₀ + s.val, by omega⟩ = 0 ∧
      nuHiT t₀ ⟨i₀ + s.val, by omega⟩ = 0)
    (hNuW : ∀ s : Fin m, nuLoW w₀ ⟨i₀ + s.val, by omega⟩ = 0 ∧
      nuHiW w₀ ⟨i₀ + s.val, by omega⟩ = 0)
    (hUpBnd : (∀ h0 : 0 < i₀, muUp t₀ ⟨i₀ - 1, by omega⟩ = 0) ∧
      (∀ hN : i₀ + m < N, muUp t₀ ⟨i₀ + m, hN⟩ = 0))
    (hDnBnd : (∀ h0 : 0 < i₀, muDn t₀ ⟨i₀ - 1, by omega⟩ = 0) ∧
      (∀ hN : i₀ + m < N, muDn t₀ ⟨i₀ + m, hN⟩ = 0)) :
    mc ⟨i₀ + m, by omega⟩ = marginalCostCombo vcNsp (vcT t₀) (vcW w₀) 0 (m + 1) (-m) := by
  have hd' := hd; rw [isRmpDualFeasible_iff] at hd'
  have hsum := thermal_stationarity_sum_range t₀ i₀ m hm (hd'.2.2.1 t₀) hNuT hUpBnd hDnBnd
  rw [Fin.sum_univ_castSucc] at hsum
  have hwSum : ∑ s : Fin m, mc ⟨i₀ + s.castSucc.val, by omega⟩ = (m : ℝ) * vcW w₀ := by
    have hterm (s : Fin m) : mc ⟨i₀ + s.castSucc.val, by omega⟩ = vcW w₀ := by
      have h := hd'.2.1 w₀ ⟨i₀ + s.val, by omega⟩
      rw [(hNuW s).1, (hNuW s).2] at h; simpa using h.trans (by ring)
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hwSum] at hsum
  simp only [Fin.val_last, marginalCostCombo_apply, Int.cast_zero, zero_mul, zero_add, Int.cast_add,
    Int.cast_natCast, Int.cast_one, Int.cast_neg] at hsum ⊢; linarith

section ChainKKT
variable {N : ℕ} {W Th : Type*} [Fintype W] [Fintype Th] {vcW : W → ℝ} {vcT : Th → ℝ} {vcNsp : ℝ}
  {pMinW : W → ℝ} {pMaxW : W → Fin (N + 1) → ℝ} {pMinT : Th → ℝ} {pMaxT : Th → Fin (N + 1) → ℝ}
  {D : Fin (N + 1) → ℝ} {ru rd : Th → ℝ} {pW : W → Fin (N + 1) → ℝ} {pT : Th → Fin (N + 1) → ℝ}
  {nsp mc : Fin (N + 1) → ℝ} {muUp muDn : Th → Fin N → ℝ}
  {nuLoW nuHiW : W → Fin (N + 1) → ℝ} {nuLoT nuHiT : Th → Fin (N + 1) → ℝ}

private lemma kkt_chain_nu_and_bnd_zero
    (hp : IsRmpFullFeasible pMinW pMaxW pMinT pMaxT D ru rd pW pT nsp)
    (hd : IsRmpDualFeasible vcW vcT vcNsp mc muUp muDn nuLoW nuHiW nuLoT nuHiT)
    (heq : rmpFullObj vcW vcT vcNsp pW pT nsp =
      rmpDualObj pMinW pMaxW pMinT pMaxT D ru rd mc muUp muDn nuLoW nuHiW nuLoT nuHiT)
    (t₀ : Th) (i₀ m : ℕ) (hm : i₀ + m ≤ N)
    (hIntT : ∀ s : Fin (m + 1), pMinT t₀ < pT t₀ ⟨i₀ + s.val, by omega⟩ ∧
      pT t₀ ⟨i₀ + s.val, by omega⟩ < pMaxT t₀ ⟨i₀ + s.val, by omega⟩)
    (hUpSlk0 : ∀ h0 : 0 < i₀, pT t₀ (⟨i₀ - 1, by omega⟩ : Fin N).succ -
      pT t₀ (⟨i₀ - 1, by omega⟩ : Fin N).castSucc < ru t₀)
    (hUpSlkN : ∀ hN : i₀ + m < N, pT t₀ (⟨i₀ + m, hN⟩ : Fin N).succ -
      pT t₀ (⟨i₀ + m, hN⟩ : Fin N).castSucc < ru t₀)
    (hDnSlk0 : ∀ h0 : 0 < i₀, pT t₀ (⟨i₀ - 1, by omega⟩ : Fin N).castSucc -
      pT t₀ (⟨i₀ - 1, by omega⟩ : Fin N).succ < rd t₀)
    (hDnSlkN : ∀ hN : i₀ + m < N, pT t₀ (⟨i₀ + m, hN⟩ : Fin N).castSucc -
      pT t₀ (⟨i₀ + m, hN⟩ : Fin N).succ < rd t₀) :
    (∀ s : Fin (m + 1), nuLoT t₀ ⟨i₀ + s.val, by omega⟩ = 0 ∧
      nuHiT t₀ ⟨i₀ + s.val, by omega⟩ = 0) ∧
    ((∀ h0 : 0 < i₀, muUp t₀ ⟨i₀ - 1, by omega⟩ = 0) ∧
      (∀ hN : i₀ + m < N, muUp t₀ ⟨i₀ + m, hN⟩ = 0)) ∧
    ((∀ h0 : 0 < i₀, muDn t₀ ⟨i₀ - 1, by omega⟩ = 0) ∧
      (∀ hN : i₀ + m < N, muDn t₀ ⟨i₀ + m, hN⟩ = 0)) := by
  have hcs := (rmp_complementary_slackness_iff hp hd).mp heq
  refine ⟨fun s ↦ ⟨(mul_eq_zero.mp (hcs.2.2.2.1 t₀ ⟨i₀ + s.val, by omega⟩)).resolve_right
      (by linarith [(hIntT s).1]),
    (mul_eq_zero.mp (hcs.2.2.2.2.1 t₀ ⟨i₀ + s.val, by omega⟩)).resolve_right
      (by linarith [(hIntT s).2])⟩,
    ⟨fun h0 ↦ (mul_eq_zero.mp (hcs.2.2.2.2.2.1 t₀ ⟨i₀ - 1, by omega⟩)).resolve_right
      (by linarith [hUpSlk0 h0]),
    fun hN ↦ (mul_eq_zero.mp (hcs.2.2.2.2.2.1 t₀ ⟨i₀ + m, hN⟩)).resolve_right
      (by linarith [hUpSlkN hN])⟩,
    ⟨fun h0 ↦ (mul_eq_zero.mp (hcs.2.2.2.2.2.2 t₀ ⟨i₀ - 1, by omega⟩)).resolve_right
      (by linarith [hDnSlk0 h0]),
    fun hN ↦ (mul_eq_zero.mp (hcs.2.2.2.2.2.2 t₀ ⟨i₀ + m, hN⟩)).resolve_right
      (by linarith [hDnSlkN hN])⟩⟩

/-- Ramp-up chain marginal cost `(5)` derived from primal/dual optimality and interiority. -/
theorem rmp_rampUpChain_of_kkt
    (hp : IsRmpFullFeasible pMinW pMaxW pMinT pMaxT D ru rd pW pT nsp)
    (hd : IsRmpDualFeasible vcW vcT vcNsp mc muUp muDn nuLoW nuHiW nuLoT nuHiT)
    (heq : rmpFullObj vcW vcT vcNsp pW pT nsp =
      rmpDualObj pMinW pMaxW pMinT pMaxT D ru rd mc muUp muDn nuLoW nuHiW nuLoT nuHiT)
    (t₀ : Th) (w₀ : W) (i₀ m : ℕ) (hm : i₀ + m ≤ N)
    (hIntT : ∀ s : Fin (m + 1), pMinT t₀ < pT t₀ ⟨i₀ + s.val, by omega⟩ ∧
      pT t₀ ⟨i₀ + s.val, by omega⟩ < pMaxT t₀ ⟨i₀ + s.val, by omega⟩)
    (hIntW : ∀ s : Fin m, pMinW w₀ < pW w₀ ⟨i₀ + s.val, by omega⟩ ∧
      pW w₀ ⟨i₀ + s.val, by omega⟩ < pMaxW w₀ ⟨i₀ + s.val, by omega⟩)
    (hUpSlk0 : ∀ h0 : 0 < i₀, pT t₀ (⟨i₀ - 1, by omega⟩ : Fin N).succ -
      pT t₀ (⟨i₀ - 1, by omega⟩ : Fin N).castSucc < ru t₀)
    (hUpSlkN : ∀ hN : i₀ + m < N, pT t₀ (⟨i₀ + m, hN⟩ : Fin N).succ -
      pT t₀ (⟨i₀ + m, hN⟩ : Fin N).castSucc < ru t₀)
    (hDnSlk0 : ∀ h0 : 0 < i₀, pT t₀ (⟨i₀ - 1, by omega⟩ : Fin N).castSucc -
      pT t₀ (⟨i₀ - 1, by omega⟩ : Fin N).succ < rd t₀)
    (hDnSlkN : ∀ hN : i₀ + m < N, pT t₀ (⟨i₀ + m, hN⟩ : Fin N).castSucc -
      pT t₀ (⟨i₀ + m, hN⟩ : Fin N).succ < rd t₀) :
    mc ⟨i₀ + m, by omega⟩ = marginalCostCombo vcNsp (vcT t₀) (vcW w₀) 0 (m + 1) (-m) := by
  have hcs := (rmp_complementary_slackness_iff hp hd).mp heq
  have hkkt := kkt_chain_nu_and_bnd_zero hp hd heq t₀ i₀ m hm hIntT hUpSlk0 hUpSlkN hDnSlk0 hDnSlkN
  exact rmp_rampUpChain_duals hd t₀ w₀ i₀ m hm hkkt.1 (fun s ↦
    ⟨(mul_eq_zero.mp (hcs.2.1 w₀ ⟨i₀ + s.val, by omega⟩)).resolve_right (by linarith [(hIntW s).1]),
    (mul_eq_zero.mp (hcs.2.2.1 w₀ ⟨i₀ + s.val, by omega⟩)).resolve_right
      (by linarith [(hIntW s).2])⟩) hkkt.2.1 hkkt.2.2

/-- Ramp-down chain marginal cost `(5)` derived from primal/dual optimality and interiority. -/
theorem rmp_rampDownChain_of_kkt
    (hp : IsRmpFullFeasible pMinW pMaxW pMinT pMaxT D ru rd pW pT nsp)
    (hd : IsRmpDualFeasible vcW vcT vcNsp mc muUp muDn nuLoW nuHiW nuLoT nuHiT)
    (heq : rmpFullObj vcW vcT vcNsp pW pT nsp =
      rmpDualObj pMinW pMaxW pMinT pMaxT D ru rd mc muUp muDn nuLoW nuHiW nuLoT nuHiT)
    (t₀ : Th) (w₀ : W) (i₀ m : ℕ) (hm : i₀ + m ≤ N)
    (hIntT : ∀ s : Fin (m + 1), pMinT t₀ < pT t₀ ⟨i₀ + s.val, by omega⟩ ∧
      pT t₀ ⟨i₀ + s.val, by omega⟩ < pMaxT t₀ ⟨i₀ + s.val, by omega⟩)
    (hIntW : ∀ s : Fin m, pMinW w₀ < pW w₀ ⟨i₀ + s.val + 1, by omega⟩ ∧
      pW w₀ ⟨i₀ + s.val + 1, by omega⟩ < pMaxW w₀ ⟨i₀ + s.val + 1, by omega⟩)
    (hUpSlk0 : ∀ h0 : 0 < i₀, pT t₀ (⟨i₀ - 1, by omega⟩ : Fin N).succ -
      pT t₀ (⟨i₀ - 1, by omega⟩ : Fin N).castSucc < ru t₀)
    (hUpSlkN : ∀ hN : i₀ + m < N, pT t₀ (⟨i₀ + m, hN⟩ : Fin N).succ -
      pT t₀ (⟨i₀ + m, hN⟩ : Fin N).castSucc < ru t₀)
    (hDnSlk0 : ∀ h0 : 0 < i₀, pT t₀ (⟨i₀ - 1, by omega⟩ : Fin N).castSucc -
      pT t₀ (⟨i₀ - 1, by omega⟩ : Fin N).succ < rd t₀)
    (hDnSlkN : ∀ hN : i₀ + m < N, pT t₀ (⟨i₀ + m, hN⟩ : Fin N).castSucc -
      pT t₀ (⟨i₀ + m, hN⟩ : Fin N).succ < rd t₀) :
    mc ⟨i₀, by omega⟩ = marginalCostCombo vcNsp (vcT t₀) (vcW w₀) 0 (m + 1) (-m) := by
  have hd' := hd; rw [isRmpDualFeasible_iff] at hd'
  have hcs := (rmp_complementary_slackness_iff hp hd).mp heq
  have hkkt := kkt_chain_nu_and_bnd_zero hp hd heq t₀ i₀ m hm hIntT hUpSlk0 hUpSlkN hDnSlk0 hDnSlkN
  have hsum := thermal_stationarity_sum_range t₀ i₀ m hm (hd'.2.2.1 t₀) hkkt.1 hkkt.2.1 hkkt.2.2
  rw [Fin.sum_univ_succ] at hsum
  have hwSum : ∑ s : Fin m, mc ⟨i₀ + s.succ.val, by omega⟩ = (m : ℝ) * vcW w₀ := by
    have hterm (s : Fin m) : mc ⟨i₀ + s.succ.val, by omega⟩ = vcW w₀ := by
      have h := hd'.2.1 w₀ ⟨i₀ + s.val + 1, by omega⟩
      have hlo := (mul_eq_zero.mp (hcs.2.1 w₀ ⟨i₀ + s.val + 1, by omega⟩)).resolve_right
        (by linarith [(hIntW s).1])
      have hhi := (mul_eq_zero.mp (hcs.2.2.1 w₀ ⟨i₀ + s.val + 1, by omega⟩)).resolve_right
        (by linarith [(hIntW s).2])
      rw [hlo, hhi] at h; simpa [Fin.val_succ, add_assoc] using h
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hwSum] at hsum
  simp only [Fin.val_zero, add_zero, marginalCostCombo_apply, Int.cast_zero, zero_mul, zero_add,
    Int.cast_add, Int.cast_natCast, Int.cast_one, Int.cast_neg] at hsum ⊢; linarith

end ChainKKT

/-- NSP-linked ramp-up chain (Algorithm 1 `MC[t] < 0` preceding `MC[t'] = VC_nsp`):
`mc i₀ = -vcNsp + (m + 1) * vcT t₀ - (m - 1) * vcW w₀`. -/
theorem rmp_nspRampUpChain_duals {N : ℕ} {W Th : Type*} {vcW : W → ℝ} {vcT : Th → ℝ} {vcNsp : ℝ}
    {mc : Fin (N + 1) → ℝ} {muUp muDn : Th → Fin N → ℝ}
    {nuLoW nuHiW : W → Fin (N + 1) → ℝ} {nuLoT nuHiT : Th → Fin (N + 1) → ℝ}
    (hd : IsRmpDualFeasible vcW vcT vcNsp mc muUp muDn nuLoW nuHiW nuLoT nuHiT)
    (t₀ : Th) (w₀ : W) (i₀ m : ℕ) (hm1 : 1 ≤ m) (hm : i₀ + m ≤ N)
    (hNuT : ∀ s : Fin (m + 1), nuLoT t₀ ⟨i₀ + s.val, by omega⟩ = 0 ∧
      nuHiT t₀ ⟨i₀ + s.val, by omega⟩ = 0)
    (hNuW : ∀ s : Fin (m - 1), nuLoW w₀ ⟨i₀ + s.val + 1, by omega⟩ = 0 ∧
      nuHiW w₀ ⟨i₀ + s.val + 1, by omega⟩ = 0) (hNsp : mc ⟨i₀ + m, by omega⟩ = vcNsp)
    (hUpBnd : (∀ h0 : 0 < i₀, muUp t₀ ⟨i₀ - 1, by omega⟩ = 0) ∧
      (∀ hN : i₀ + m < N, muUp t₀ ⟨i₀ + m, hN⟩ = 0))
    (hDnBnd : (∀ h0 : 0 < i₀, muDn t₀ ⟨i₀ - 1, by omega⟩ = 0) ∧
      (∀ hN : i₀ + m < N, muDn t₀ ⟨i₀ + m, hN⟩ = 0)) :
    mc ⟨i₀, by omega⟩ =
      marginalCostCombo vcNsp (vcT t₀) (vcW w₀) (-1) (m + 1) (-((m : ℤ) - 1)) := by
  have hd' := hd; rw [isRmpDualFeasible_iff] at hd'
  cases m with
  | zero => omega
  | succ k =>
    have hsum := thermal_stationarity_sum_range t₀ i₀ (k + 1) hm (hd'.2.2.1 t₀) hNuT hUpBnd hDnBnd
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ] at hsum
    have hwSum : ∑ s : Fin k, mc ⟨i₀ + s.succ.castSucc.val, by omega⟩ = (k : ℝ) * vcW w₀ := by
      have hterm (s : Fin k) : mc ⟨i₀ + s.succ.castSucc.val, by omega⟩ = vcW w₀ := by
        have h := hd'.2.1 w₀ ⟨i₀ + s.val + 1, by omega⟩; rw [(hNuW s).1, (hNuW s).2] at h
        simpa [Fin.val_castSucc, Fin.val_succ, add_assoc] using h
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hNsp' : mc ⟨i₀ + (Fin.last (k + 1)).val, by simp only [Fin.val_last]; omega⟩ = vcNsp := by
      simpa [Fin.val_last] using hNsp
    rw [hwSum, hNsp'] at hsum
    simp only [Fin.val_castSucc, Fin.val_zero, add_zero, marginalCostCombo_apply, Int.cast_neg,
      Int.cast_one, Int.cast_add, Int.cast_natCast, Int.cast_sub, Nat.cast_add,
      Nat.cast_one] at hsum ⊢; linarith

/-- Concrete 2-period optimal dispatch witnessing a strictly negative marginal cost
(`mc 0 = -4952`) via an active ramp-up link into a non-supplied-power period. -/
theorem exists_rmpDualOptimal_neg_mc :
    ∃ (mc : Fin 2 → ℝ) (muUp muDn : Unit → Fin 1 → ℝ) (nuLoW nuHiW : Unit → Fin 2 → ℝ)
      (nuLoT nuHiT : Unit → Fin 2 → ℝ),
      IsRmpDualOptimal (fun _ ↦ (3 : ℝ)) (fun _ ↦ 24) 5000 (fun _ ↦ 0) (fun _ ↦ ![0, 0])
        (fun _ ↦ 0) (fun _ ↦ ![1000, 1000]) ![50, 200] (fun _ ↦ 100) (fun _ ↦ 100)
        mc muUp muDn nuLoW nuHiW nuLoT nuHiT ∧ mc 0 < 0 := by
  refine ⟨![-4952, 5000], fun _ ↦ ![4976], fun _ ↦ ![0], fun _ ↦ ![4955, 0],
    fun _ ↦ ![0, 4997], fun _ _ ↦ 0, fun _ _ ↦ 0,
    isRmpDualOptimal_of_complementary_slackness (pW := fun _ ↦ ![0, 0])
      (pT := fun _ ↦ ![50, 150]) (nsp := ![0, 50]) ?_ ?_ ?_, by norm_num⟩
  · rw [isRmpFullFeasible_iff]
    exact ⟨fun k ↦ by fin_cases k <;> norm_num, fun _ j ↦ by fin_cases j; norm_num,
      fun _ j ↦ by fin_cases j; norm_num, fun _ k ↦ by fin_cases k <;> norm_num,
      fun _ k ↦ by fin_cases k <;> norm_num, fun k ↦ by fin_cases k <;> norm_num⟩
  · rw [isRmpDualFeasible_iff]
    exact ⟨fun k ↦ by fin_cases k <;> norm_num, fun _ k ↦ by fin_cases k <;> norm_num,
      fun _ k ↦ by fin_cases k <;> norm_num [rmpInDual_def, rmpOutDual_def],
      fun _ j ↦ by fin_cases j; norm_num, fun _ j ↦ by fin_cases j; norm_num,
      fun _ k ↦ by fin_cases k <;> norm_num, fun _ k ↦ by fin_cases k <;> norm_num,
      fun _ k ↦ by fin_cases k <;> norm_num, fun _ k ↦ by fin_cases k <;> norm_num⟩
  · exact ⟨fun k ↦ by fin_cases k <;> norm_num, fun _ k ↦ by fin_cases k <;> norm_num,
      fun _ k ↦ by fin_cases k <;> norm_num, fun _ k ↦ by fin_cases k <;> norm_num,
      fun _ k ↦ by fin_cases k <;> norm_num, fun _ j ↦ by fin_cases j; norm_num,
      fun _ j ↦ by fin_cases j; norm_num⟩

/-- Every marginal cost row in Table VI equals
`marginalCostCombo 5000 24 3`. -/
theorem tableVI_marginalCost_rows :
    marginalCostCombo 5000 24 3 0 0 1 = 3 ∧ marginalCostCombo 5000 24 3 0 1 0 = 24 ∧
    marginalCostCombo 5000 24 3 0 2 (-1) = 45 ∧ marginalCostCombo 5000 24 3 0 3 (-2) = 66 ∧
    marginalCostCombo 5000 24 3 0 4 (-3) = 87 ∧ marginalCostCombo 5000 24 3 0 5 (-4) = 108 ∧
    marginalCostCombo 5000 24 3 0 6 (-5) = 129 ∧ marginalCostCombo 5000 24 3 1 0 0 = 5000 := by
  simp only [marginalCostCombo_apply]; norm_num

end MarginalCostChains

/-! ### 2. Four-Hour Economic Dispatch Benchmark (Tables II & III) -/

section FourHourBenchmark

/-- Wind variable cost (`VC_w = 3`) in the 4-hour benchmark (Tables II & III). -/
def fourHourVcW : Unit → ℝ := fun _ ↦ 3

lemma fourHourVcW_def : fourHourVcW = fun _ ↦ 3 := rfl

/-- Thermal variable cost (`VC_t = 24`) in the 4-hour benchmark (Tables II & III). -/
def fourHourVcT : Unit → ℝ := fun _ ↦ 24

lemma fourHourVcT_def : fourHourVcT = fun _ ↦ 24 := rfl

/-- Non-supplied power penalty (`VC_nsp = 5000`) in the 4-hour benchmark (Tables II & III). -/
def fourHourVcNsp : ℝ := 5000

lemma fourHourVcNsp_def : fourHourVcNsp = 5000 := rfl

/-- Hourly demand `[170.2, 176.0, 281.7, 391.0]` in the 4-hour benchmark (Tables II & III). -/
def fourHourDemand : Fin 4 → ℝ := ![170.2, 176.0, 281.7, 391.0]

lemma fourHourDemand_def : fourHourDemand = ![170.2, 176.0, 281.7, 391.0] := rfl

/-- Hourly wind capacity upper bounds `[40.0, 5.0, 15.7, 20.0]` in Tables II & III. -/
def fourHourWMax : Unit → Fin 4 → ℝ := fun _ ↦ ![40.0, 5.0, 15.7, 20.0]

lemma fourHourWMax_def : fourHourWMax = fun _ ↦ ![40.0, 5.0, 15.7, 20.0] := rfl

/-- Thermal capacity upper bound (`1000.0`) in Tables II & III. -/
def fourHourTMax : Unit → Fin 4 → ℝ := fun _ _ ↦ 1000.0

lemma fourHourTMax_def : fourHourTMax = fun _ _ ↦ 1000.0 := rfl

/-- Table II unconstrained-ramping thermal dispatch `[130.2, 171.0, 266.0, 371.0]`. -/
def fourHourNoRampPT : Unit → Fin 4 → ℝ := fun _ ↦ ![130.2, 171.0, 266.0, 371.0]

lemma fourHourNoRampPT_def : fourHourNoRampPT = fun _ ↦ ![130.2, 171.0, 266.0, 371.0] := rfl

/-- Table II unconstrained-ramping wind dispatch `[40.0, 5.0, 15.7, 20.0]`. -/
def fourHourNoRampPW : Unit → Fin 4 → ℝ := fun _ ↦ ![40.0, 5.0, 15.7, 20.0]

lemma fourHourNoRampPW_def : fourHourNoRampPW = fun _ ↦ ![40.0, 5.0, 15.7, 20.0] := rfl

/-- Table III ramping-constrained thermal dispatch `[130.2, 171.0, 271.0, 371.0]`. -/
def fourHourRmpPT : Unit → Fin 4 → ℝ := fun _ ↦ ![130.2, 171.0, 271.0, 371.0]

lemma fourHourRmpPT_def : fourHourRmpPT = fun _ ↦ ![130.2, 171.0, 271.0, 371.0] := rfl

/-- Table III ramping-constrained wind dispatch `[40.0, 5.0, 10.7, 20.0]`. -/
def fourHourRmpPW : Unit → Fin 4 → ℝ := fun _ ↦ ![40.0, 5.0, 10.7, 20.0]

lemma fourHourRmpPW_def : fourHourRmpPW = fun _ ↦ ![40.0, 5.0, 10.7, 20.0] := rfl

/-- Printed marginal cost vector `[24, 24, 45, 66]` in Table III. -/
def fourHourPaperMC : Fin 4 → ℝ := ![24, 24, 45, 66]

lemma fourHourPaperMC_def : fourHourPaperMC = ![24, 24, 45, 66] := rfl

/-- **Table II optimality & Erratum 3**: `fourHourNoRampPT, fourHourNoRampPW` is primal optimal when
ramping is unconstrained (`ru = rd = 1000`), and Period 3 thermal ramp-up is `95.0 ≠ 100.0`. -/
theorem fourHourNoRamp_optimal :
    IsRmpFullOptimal fourHourVcW fourHourVcT fourHourVcNsp (fun _ ↦ 0) fourHourWMax
      (fun _ ↦ 0) fourHourTMax fourHourDemand (fun _ ↦ 1000) (fun _ ↦ 1000)
      fourHourNoRampPW fourHourNoRampPT (fun _ ↦ 0) ∧
    fourHourNoRampPT () 2 - fourHourNoRampPT () 1 = 95.0 ∧
    fourHourNoRampPT () 2 - fourHourNoRampPT () 1 ≠ 100.0 ∧
    fourHourNoRampPT () 3 - fourHourNoRampPT () 2 = 105.0 := by
  refine ⟨isRmpFullOptimal_of_complementary_slackness (mc := ![24, 24, 24, 24])
    (muUp := fun _ _ ↦ 0) (muDn := fun _ _ ↦ 0) (nuLoW := fun _ _ ↦ 0) (nuHiW := fun _ _ ↦ 21)
    (nuLoT := fun _ _ ↦ 0) (nuHiT := fun _ _ ↦ 0) ?_ ?_ ?_,
    by norm_num [fourHourNoRampPT], by norm_num [fourHourNoRampPT], by norm_num [fourHourNoRampPT]⟩
  · rw [isRmpFullFeasible_iff]
    exact ⟨fun k ↦ by fin_cases k <;> norm_num [fourHourNoRampPW, fourHourNoRampPT, fourHourDemand],
      fun _ j ↦ by fin_cases j <;> norm_num [fourHourNoRampPT],
      fun _ j ↦ by fin_cases j <;> norm_num [fourHourNoRampPT],
      fun _ k ↦ by fin_cases k <;> norm_num [fourHourNoRampPW, fourHourWMax],
      fun _ k ↦ by fin_cases k <;> norm_num [fourHourNoRampPT, fourHourTMax], fun _ ↦ le_rfl⟩
  · rw [isRmpDualFeasible_iff]
    exact ⟨fun k ↦ by fin_cases k <;> norm_num [fourHourVcNsp],
      fun _ k ↦ by fin_cases k <;> norm_num [fourHourVcW],
      fun _ k ↦ by fin_cases k <;> norm_num [fourHourVcT, rmpInDual_def, rmpOutDual_def],
      fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl, fun _ _ ↦ by norm_num,
      fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl⟩
  · exact ⟨fun k ↦ by fin_cases k <;> norm_num, fun _ _ ↦ by norm_num,
      fun _ k ↦ by fin_cases k <;> norm_num [fourHourNoRampPW, fourHourWMax],
      fun _ _ ↦ by norm_num, fun _ _ ↦ by norm_num, fun _ _ ↦ by norm_num, fun _ _ ↦ by norm_num⟩

private lemma fourHourRmp_feasible :
    IsRmpFullFeasible (fun _ ↦ 0) fourHourWMax (fun _ ↦ 0) fourHourTMax fourHourDemand
      (fun _ ↦ 100) (fun _ ↦ 100) fourHourRmpPW fourHourRmpPT (fun _ ↦ 0) := by
  rw [isRmpFullFeasible_iff]
  exact ⟨fun k ↦ by fin_cases k <;> norm_num [fourHourRmpPW, fourHourRmpPT, fourHourDemand],
    fun _ j ↦ by fin_cases j <;> norm_num [fourHourRmpPT],
    fun _ j ↦ by fin_cases j <;> norm_num [fourHourRmpPT],
    fun _ k ↦ by fin_cases k <;> norm_num [fourHourRmpPW, fourHourWMax],
    fun _ k ↦ by fin_cases k <;> norm_num [fourHourRmpPT, fourHourTMax], fun _ ↦ le_rfl⟩

/-- **Table III dual-optimal family (`0 ≤ θ ≤ 1`)**: every `mc θ = ![24, 24 - 21*θ, 3, 45 + 21*θ]`
is dual optimal alongside the Table III primal dispatch `(fourHourRmpPW, fourHourRmpPT)`. -/
theorem fourHourRmp_dualOptimal_family {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    IsRmpFullOptimal fourHourVcW fourHourVcT fourHourVcNsp (fun _ ↦ 0) fourHourWMax
      (fun _ ↦ 0) fourHourTMax fourHourDemand (fun _ ↦ 100) (fun _ ↦ 100)
      fourHourRmpPW fourHourRmpPT (fun _ ↦ 0) ∧
    IsRmpDualOptimal fourHourVcW fourHourVcT fourHourVcNsp (fun _ ↦ 0) fourHourWMax
      (fun _ ↦ 0) fourHourTMax fourHourDemand (fun _ ↦ 100) (fun _ ↦ 100)
      ![24, 24 - 21 * θ, 3, 45 + 21 * θ] (fun _ ↦ ![0, 21 * θ, 21 * (1 + θ)]) (fun _ _ ↦ 0)
      (fun _ _ ↦ 0) (fun _ ↦ ![21, 21 * (1 - θ), 0, 42 + 21 * θ])
      (fun _ _ ↦ 0) (fun _ _ ↦ 0) := by
  have hd : IsRmpDualFeasible fourHourVcW fourHourVcT fourHourVcNsp
      ![24, 24 - 21 * θ, 3, 45 + 21 * θ] (fun _ ↦ ![0, 21 * θ, 21 * (1 + θ)]) (fun _ _ ↦ 0)
      (fun _ _ ↦ 0) (fun _ ↦ ![21, 21 * (1 - θ), 0, 42 + 21 * θ]) (fun _ _ ↦ 0) (fun _ _ ↦ 0) := by
    rw [isRmpDualFeasible_iff]
    exact ⟨fun k ↦ by fin_cases k <;> norm_num [fourHourVcNsp] <;> linarith,
      fun _ k ↦ by fin_cases k <;> norm_num [fourHourVcW] <;> ring,
      fun _ k ↦ by fin_cases k <;> norm_num [fourHourVcT, rmpInDual_def, rmpOutDual_def] <;> ring,
      fun _ j ↦ by fin_cases j <;> norm_num <;> linarith, fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl,
      fun _ k ↦ by fin_cases k <;> norm_num <;> linarith, fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl⟩
  have hcs : (∀ k, (fourHourVcNsp - ![24, 24 - 21 * θ, 3, 45 + 21 * θ] k) * 0 = 0) ∧
      (∀ w k, (0 : ℝ) * (fourHourRmpPW w k - 0) = 0) ∧
      (∀ w k, ![21, 21 * (1 - θ), 0, 42 + 21 * θ] k * (fourHourWMax w k - fourHourRmpPW w k) = 0) ∧
      (∀ t k, (0 : ℝ) * (fourHourRmpPT t k - 0) = 0) ∧
      (∀ t k, (0 : ℝ) * (fourHourTMax t k - fourHourRmpPT t k) = 0) ∧
      (∀ t (j : Fin 3), (![0, 21 * θ, 21 * (1 + θ)] : Fin 3 → ℝ) j *
        (100 - (fourHourRmpPT t j.succ - fourHourRmpPT t j.castSucc)) = 0) ∧
      (∀ t (j : Fin 3),
        (0 : ℝ) * (100 - (fourHourRmpPT t j.castSucc - fourHourRmpPT t j.succ)) = 0) :=
    ⟨fun _ ↦ mul_zero _, fun _ _ ↦ zero_mul _,
      fun _ k ↦ by fin_cases k <;> norm_num [fourHourWMax, fourHourRmpPW],
      fun _ _ ↦ zero_mul _, fun _ _ ↦ zero_mul _,
      fun _ j ↦ by fin_cases j <;> norm_num [fourHourRmpPT], fun _ _ ↦ zero_mul _⟩
  exact ⟨isRmpFullOptimal_of_complementary_slackness fourHourRmp_feasible hd hcs,
    isRmpDualOptimal_of_complementary_slackness fourHourRmp_feasible hd hcs⟩

/-- Table III primal optimality of `(fourHourRmpPW, fourHourRmpPT)` under `100 MW/h` ramping. -/
theorem fourHourRmp_optimal :
    IsRmpFullOptimal fourHourVcW fourHourVcT fourHourVcNsp (fun _ ↦ 0) fourHourWMax
      (fun _ ↦ 0) fourHourTMax fourHourDemand (fun _ ↦ 100) (fun _ ↦ 100)
      fourHourRmpPW fourHourRmpPT (fun _ ↦ 0) :=
  (fourHourRmp_dualOptimal_family (θ := 0) le_rfl zero_le_one).1

/-- Every dual-optimal solution of Table III's dispatch satisfies `mc 2 = 3` and `∑ k, mc k = 96`;
in particular the printed `fourHourPaperMC = ![24, 24, 45, 66]` (`∑ = 159`) is not dual-optimal. -/
theorem fourHourRmp_dualOptimal_mc_eq {mc : Fin 4 → ℝ} {muUp muDn : Unit → Fin 3 → ℝ}
    {nuLoW nuHiW nuLoT nuHiT : Unit → Fin 4 → ℝ}
    (hd : IsRmpDualOptimal fourHourVcW fourHourVcT fourHourVcNsp (fun _ ↦ 0) fourHourWMax
      (fun _ ↦ 0) fourHourTMax fourHourDemand (fun _ ↦ 100) (fun _ ↦ 100)
      mc muUp muDn nuLoW nuHiW nuLoT nuHiT) : mc 2 = 3 ∧ ∑ k, mc k = 96 := by
  have heq := rmp_duality_eq_of_optimal fourHourRmp_optimal hd
  have hd_pair := hd; rw [isRmpDualOptimal_iff] at hd_pair; have hdf := hd_pair.1
  have hcs := (rmp_complementary_slackness_iff fourHourRmp_feasible hdf).mp heq
  rw [isRmpDualFeasible_iff] at hdf
  have hNuT (s : Fin 4) : nuLoT () ⟨0 + s.val, by omega⟩ = 0 ∧
      nuHiT () ⟨0 + s.val, by omega⟩ = 0 := by
    have hbd : (0 : ℝ) < fourHourRmpPT () s ∧ fourHourRmpPT () s < fourHourTMax () s := by
      fin_cases s <;> norm_num [fourHourRmpPT, fourHourTMax]
    exact ⟨(mul_eq_zero.mp (hcs.2.2.2.1 () ⟨0 + s.val, by omega⟩)).resolve_right
        (by simpa using hbd.1.ne'),
      (mul_eq_zero.mp (hcs.2.2.2.2.1 () ⟨0 + s.val, by omega⟩)).resolve_right
        (by simpa using (sub_pos.mpr hbd.2).ne')⟩
  have hsum := thermal_stationarity_sum_range (N := 3) () 0 3 le_rfl (hdf.2.2.1 ()) hNuT
    ⟨fun h ↦ by omega, fun h ↦ by omega⟩ ⟨fun h ↦ by omega, fun h ↦ by omega⟩
  have hlo : (0 : ℝ) < fourHourRmpPW () 2 := by norm_num [fourHourRmpPW]
  have hhi : fourHourRmpPW () 2 < fourHourWMax () 2 := by norm_num [fourHourRmpPW, fourHourWMax]
  have hw2 : nuLoW () 2 = 0 ∧ nuHiW () 2 = 0 :=
    ⟨(mul_eq_zero.mp (hcs.2.1 () 2)).resolve_right (by linarith),
      (mul_eq_zero.mp (hcs.2.2.1 () 2)).resolve_right (by linarith)⟩
  have hmc2 := hdf.2.1 () 2; rw [hw2.1, hw2.2] at hmc2
  refine ⟨by simpa [fourHourVcW] using hmc2, ?_⟩
  norm_num [Fin.sum_univ_four, fourHourVcT] at hsum; exact hsum

/-- Table III's printed marginal cost vector `fourHourPaperMC = ![24, 24, 45, 66]` is not
dual-optimal (Erratum 4). -/
theorem fourHourRmp_paperMC_not_dualOptimal :
    ¬∃ muUp muDn nuLoW nuHiW nuLoT nuHiT,
      IsRmpDualOptimal fourHourVcW fourHourVcT fourHourVcNsp (fun _ ↦ 0) fourHourWMax
        (fun _ ↦ 0) fourHourTMax fourHourDemand (fun _ ↦ 100) (fun _ ↦ 100)
        fourHourPaperMC muUp muDn nuLoW nuHiW nuLoT nuHiT := by
  rintro ⟨muUp, muDn, nuLoW, nuHiW, nuLoT, nuHiT, hd⟩
  have hsum := (fourHourRmp_dualOptimal_mc_eq hd).2
  norm_num [fourHourPaperMC, Fin.sum_univ_four] at hsum

/-- Demand perturbation at Period 4 (`0 ≤ δ ≤ 5`) increases Table III optimal cost by `66 * δ`,
explaining `MC_4 = 66` as the Period-4 right-hand demand derivative. -/
theorem fourHourRmp_demand_perturb_period4 {δ : ℝ} (h0 : 0 ≤ δ) (h5 : δ ≤ 5) :
    let D' : Fin 4 → ℝ := ![170.2, 176.0, 281.7, 391.0 + δ]
    let pT' : Unit → Fin 4 → ℝ := fun _ ↦ ![130.2, 171.0 + δ, 271.0 + δ, 371.0 + δ]
    let pW' : Unit → Fin 4 → ℝ := fun _ ↦ ![40.0, 5.0 - δ, 10.7 - δ, 20.0]
    IsRmpFullOptimal fourHourVcW fourHourVcT fourHourVcNsp (fun _ ↦ 0) fourHourWMax
      (fun _ ↦ 0) fourHourTMax D' (fun _ ↦ 100) (fun _ ↦ 100) pW' pT' (fun _ ↦ 0) ∧
    rmpFullObj fourHourVcW fourHourVcT fourHourVcNsp pW' pT' (fun _ ↦ 0) -
      rmpFullObj fourHourVcW fourHourVcT fourHourVcNsp fourHourRmpPW fourHourRmpPT (fun _ ↦ 0) =
      66 * δ := by
  intro D' pT' pW'
  have hd_pair := (fourHourRmp_dualOptimal_family (θ := 1) zero_le_one le_rfl).2
  rw [isRmpDualOptimal_iff] at hd_pair; have hd := hd_pair.1
  have hp' : IsRmpFullFeasible (fun _ ↦ 0) fourHourWMax (fun _ ↦ 0) fourHourTMax D'
      (fun _ ↦ 100) (fun _ ↦ 100) pW' pT' (fun _ ↦ 0) := by
    rw [isRmpFullFeasible_iff]
    exact ⟨fun k ↦ by fin_cases k <;> first
        | (norm_num [pW', pT', D']; done) | (norm_num [pW', pT', D']; ring),
      fun _ j ↦ by fin_cases j <;> first | (norm_num [pT']; done) | (norm_num [pT']; linarith),
      fun _ j ↦ by fin_cases j <;> first | (norm_num [pT']; done) | (norm_num [pT']; linarith),
      fun _ k ↦ by fin_cases k <;> first
        | (norm_num [pW', fourHourWMax]; done)
        | (norm_num [pW', fourHourWMax]; exact ⟨by linarith, by linarith⟩),
      fun _ k ↦ by fin_cases k <;> first
        | (norm_num [pT', fourHourTMax]; done)
        | (norm_num [pT', fourHourTMax]; exact ⟨by linarith, by linarith⟩),
      fun _ ↦ le_rfl⟩
  have hcs' : (∀ k, (fourHourVcNsp - ![24, 24 - 21 * 1, 3, 45 + 21 * 1] k) * 0 = 0) ∧
      (∀ w k, (0 : ℝ) * (pW' w k - 0) = 0) ∧
      (∀ w k, ![21, 21 * (1 - 1), 0, 42 + 21 * 1] k * (fourHourWMax w k - pW' w k) = 0) ∧
      (∀ t k, (0 : ℝ) * (pT' t k - 0) = 0) ∧
      (∀ t k, (0 : ℝ) * (fourHourTMax t k - pT' t k) = 0) ∧
      (∀ t (j : Fin 3), (![0, 21 * 1, 21 * (1 + 1)] : Fin 3 → ℝ) j *
        (100 - (pT' t j.succ - pT' t j.castSucc)) = 0) ∧
      (∀ t (j : Fin 3), (0 : ℝ) * (100 - (pT' t j.castSucc - pT' t j.succ)) = 0) :=
    ⟨fun _ ↦ mul_zero _, fun _ _ ↦ zero_mul _,
      fun _ k ↦ by fin_cases k <;> norm_num [fourHourWMax, pW'],
      fun _ _ ↦ zero_mul _, fun _ _ ↦ zero_mul _,
      fun _ j ↦ by fin_cases j <;> norm_num [pT'], fun _ _ ↦ zero_mul _⟩
  refine ⟨isRmpFullOptimal_of_complementary_slackness hp' hd hcs', ?_⟩
  simp only [rmpFullObj_apply, fourHourVcW, fourHourVcT, pW', pT', fourHourRmpPW, fourHourRmpPT,
    Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, Fin.sum_univ_succ,
    Fin.default_eq_zero, Fin.isValue]; norm_num; ring

end FourHourBenchmark

end Papers.arxiv_2310_19369
