module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Elfiatoure, Mohammadali Mohammadi,
   Hien Quoc Ngo, Michail Matthaiou, "Cell-Free Massive MIMO for ISAC: Access Point Operation
   Mode Selection and Power Control", arXiv:2310.09032 (v1), https://arxiv.org/abs/2310.09032.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Papers.arxiv_2310_09032.SystemModel
import Mathlib.Tactic

/-!
# Sections III and IV: AP Mode Selection, Power Control Optimization, and Numerical Benchmarks

This module formalizes Sections III and IV of *Cell-Free Massive MIMO for ISAC: Access Point
Operation Mode Selection and Power Control* (`arXiv:2310.09032v1`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2310_09032.IsFeasibleP1`, `Papers.arxiv_2310_09032.minUserSINR`,
  `Papers.arxiv_2310_09032.minUserSE`: joint feasibility region and max-min SINR/SE objectives,
  monotonicity in $\kappa$ (`IsFeasibleP1.mono_kappa`), and order equivalence
  (`minUserSE_eq_logb_minUserSINR`, `minUserSE_le_iff_minUserSINR_le`).
- `Papers.arxiv_2310_09032.switchApToComm`, `Papers.arxiv_2310_09032.greedyCandidateScore`:
  greedy AP mode selection (**Algorithm 1**), strict decrease of $|\mathcal{A}_{\mathrm{Sen}}|$
  (`card_sApSet_switchApToComm`), and single-step improvement (`greedyStep_properties`).
- `Papers.arxiv_2310_09032.IsFeasibleP21`, `Papers.arxiv_2310_09032.varphi`,
  `Papers.arxiv_2310_09032.IsFeasibleP22`, `Papers.arxiv_2310_09032.IsFeasibleP22Verbatim`,
  `Papers.arxiv_2310_09032.isFeasibleP21_iff_exists_isFeasibleP22`,
  `Papers.arxiv_2310_09032.p22Verbatim_not_equiv_p21_counterexample`,
  `Papers.arxiv_2310_09032.socVecNorm`, `Papers.arxiv_2310_09032.bisectionStep`: C-AP power
  control **(P2-1)**–**(P2-3)** and bisection search (**Algorithm 2**).
- `Papers.arxiv_2310_09032.IsFeasibleP24`, `Papers.arxiv_2310_09032.phiAux`,
  `Papers.arxiv_2310_09032.IsFeasibleP25`, `Papers.arxiv_2310_09032.IsFeasibleP25Verbatim`,
  `Papers.arxiv_2310_09032.isFeasibleP24_iff_isFeasibleP25`,
  `Papers.arxiv_2310_09032.p25Verbatim_not_equiv_p24_counterexample`,
  `Papers.arxiv_2310_09032.convex_isFeasibleP25_set`: S-AP power control **(P2-4)**–**(P2-5)**
  and alternating optimization (**Algorithm 3**).
- `Papers.arxiv_2310_09032.threeSlopePathLossDb`, `Papers.arxiv_2310_09032.npcEtaCom`,
  `Papers.arxiv_2310_09032.npcEtaSen`, `Papers.arxiv_2310_09032.masr_npc_eq`,
  `Papers.arxiv_2310_09032.masr_npc_ge_iff_card_cApSet_le`,
  `Papers.arxiv_2310_09032.npc_minUserSINR_le_opc`,
  `Papers.arxiv_2310_09032.intended_domain_joint_nonvacuity`: Section III-C complexity, Section IV
  path-loss and NPC/OPC benchmarks (**Figures 2–3**), and intended-domain non-vacuity.

## Source correspondence

- Problem (P1), Equations (14a)–(14e) (`\label{P:MASR}`–`\label{eq:am:binary}`): `IsFeasibleP1`,
  `minUserSINR`, `minUserSE`, `minUserSE_eq_logb_minUserSINR`, `IsFeasibleP1.mono_kappa`.
- Algorithm 1: `switchApToComm`, `greedyCandidateScore`,
  `card_sApSet_switchApToComm`, `greedyStep_properties`.
- Problems (P2), (P2-1), (P2-2), (P2-3), Algorithm 2, Equations (15)–(19)
  (`\label{P:MASR:power:p2}`–`\label{eq:Feasibility}`): `IsFeasibleP21`, `varphi`, `IsFeasibleP22`,
  `IsFeasibleP22Verbatim`, `isFeasibleP21_iff_exists_isFeasibleP22`, `socVecNorm`,
  `socConstraint_iff_p22_sinr_constraint`, `bisectionStep`, `bisectionWidth_iter`.
- Problems (P2-4), (P2-5), Algorithm 3, Equations (20)–(21): `IsFeasibleP24`, `phiAux`,
  `IsFeasibleP25`, `IsFeasibleP25Verbatim`,
  `isFeasibleP24_iff_isFeasibleP25`, `convex_isFeasibleP25_set`, `ao_step_preserves_feasibility`,
  `ao_step_minUserSINR_mono`.
- Section III-C & Section IV: `socpVarCount`,
  `socpConstraintCount`, `lpVarCount`, `lpConstraintCount`, `threeSlopePathLossDb`, `npcEtaCom`,
  `npcEtaSen`, `masr_npc_eq`, `masr_npc_ge_iff_card_cApSet_le`, `fig2_max_cAps_kappa_10`,
  `fig2_max_cAps_kappa_15`, `fig3_max_cAps_comparison`, `npc_minUserSINR_le_opc`,
  `intended_domain_joint_nonvacuity`.

## Formalization Notes

1. **Omitted $\gamma_{mk'}$ in Equation (17d) of Problem (P2-2) (`arXiv:2310.09032v1`, p. 4)**:
   Constraint (17d) omits $\gamma_{mk'}$, writing $\sum_{k'} a_m
   \theta_{mk'}^2 \le \upsilon_m^2$ instead of $\sum_{k'} a_m \theta_{mk'}^2 \gamma_{mk'} \le
   \upsilon_m^2$ (`IsFeasibleP22` vs. `IsFeasibleP22Verbatim`,
   `p22Verbatim_not_equiv_p21_counterexample`).
2. **Unscaled $\phi_k$ in Equation (21b) of Problem (P2-5) (`arXiv:2310.09032v1`, p. 4)**:
   Because $\phi_k$ is already divided by $N^2$, placing it over $\big(N \sum_m a_m \theta_{mk}
   \gamma_{mk}\big)^2$ in (21b) requires $N^2 \phi_k$ (`IsFeasibleP25` vs. `IsFeasibleP25Verbatim`,
   `p25Verbatim_not_equiv_p24_counterexample`).
-/

public section

namespace Papers.arxiv_2310_09032

open scoped BigOperators

/-! ### Section III: Problem (P1) Max-Min Fairness Formulation -/

/-- Joint feasibility predicate for AP mode selection $\mathbf{a}$ and power control coefficients
$(\boldsymbol{\eta}^{\mathrm{Com}}, \boldsymbol{\eta}^{\mathrm{Sen}})$ under MASR threshold
$\kappa$. -/
def IsFeasibleP1 {M Kd : ℕ} (N : ℕ) (kappa : ℝ) (a : Fin M → ℝ)
    (etaCom gamma : Fin M → Fin Kd → ℝ) (etaSen : Fin M → ℝ) : Prop :=
  kappa ≤ masr a etaCom gamma etaSen ∧
    (∀ m : Fin M, a m * (∑ k : Fin Kd, etaCom m k * gamma m k) ≤ 1 / (N : ℝ)) ∧
    (∀ m : Fin M, etaSen m ≤ 1 - a m) ∧ IsBinaryMode a ∧
    (∀ m : Fin M, ∀ k : Fin Kd, 0 ≤ etaCom m k) ∧ (∀ m : Fin M, 0 ≤ etaSen m)
theorem isFeasibleP1_def {M Kd : ℕ} (N : ℕ) (kappa : ℝ) (a : Fin M → ℝ)
    (etaCom gamma : Fin M → Fin Kd → ℝ) (etaSen : Fin M → ℝ) :
    IsFeasibleP1 N kappa a etaCom gamma etaSen ↔
      kappa ≤ masr a etaCom gamma etaSen ∧
        (∀ m : Fin M, a m * (∑ k : Fin Kd, etaCom m k * gamma m k) ≤ 1 / (N : ℝ)) ∧
        (∀ m : Fin M, etaSen m ≤ 1 - a m) ∧ IsBinaryMode a ∧
        (∀ m : Fin M, ∀ k : Fin Kd, 0 ≤ etaCom m k) ∧ (∀ m : Fin M, 0 ≤ etaSen m) := Iff.rfl
/-- Any AP in communication mode ($a_m = 1$) has zero sensing power ($\eta_m = 0$). -/
theorem IsFeasibleP1.etaSen_eq_zero_of_cAp {M Kd : ℕ} {N : ℕ} {kappa : ℝ} {a : Fin M → ℝ}
    {etaCom gamma : Fin M → Fin Kd → ℝ} {etaSen : Fin M → ℝ}
    (h : IsFeasibleP1 N kappa a etaCom gamma etaSen) {m : Fin M} (hm : a m = 1) :
    etaSen m = 0 := by linarith [h.2.2.1 m, h.2.2.2.2.2 m]
/-- Relaxing the sensing threshold from $\kappa_2$ to $\kappa_1 \le \kappa_2$ preserves joint
feasibility. -/
theorem IsFeasibleP1.mono_kappa {M Kd : ℕ} {N : ℕ} {kappa₁ kappa₂ : ℝ} {a : Fin M → ℝ}
    {etaCom gamma : Fin M → Fin Kd → ℝ} {etaSen : Fin M → ℝ} (hKappa : kappa₁ ≤ kappa₂)
    (h : IsFeasibleP1 N kappa₂ a etaCom gamma etaSen) :
    IsFeasibleP1 N kappa₁ a etaCom gamma etaSen := ⟨le_trans hKappa h.1, h.2⟩
/-- Minimum effective downlink SINR $\min_{k \in \mathcal{K}_d} \mathrm{SINR}_k$. -/
noncomputable def minUserSINR {M Kd : ℕ} [NeZero Kd] (N : ℕ) (rho : ℝ) (a : Fin M → ℝ)
    (etaCom gamma beta : Fin M → Fin Kd → ℝ) (etaSen : Fin M → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty
    (fun k : Fin Kd ↦ downlinkSINR N rho a etaCom gamma beta etaSen k)
theorem minUserSINR_def {M Kd : ℕ} [NeZero Kd] (N : ℕ) (rho : ℝ) (a : Fin M → ℝ)
    (etaCom gamma beta : Fin M → Fin Kd → ℝ) (etaSen : Fin M → ℝ) :
    minUserSINR N rho a etaCom gamma beta etaSen = Finset.univ.inf' Finset.univ_nonempty
      (fun k : Fin Kd ↦ downlinkSINR N rho a etaCom gamma beta etaSen k) := by rfl
/-- Minimum achievable downlink spectral efficiency $\min_{k \in \mathcal{K}_d} \mathrm{SE}_k$. -/
noncomputable def minUserSE {M Kd : ℕ} [NeZero Kd] (N : ℕ) (tau tauT rho : ℝ)
    (a : Fin M → ℝ) (etaCom gamma beta : Fin M → Fin Kd → ℝ) (etaSen : Fin M → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty
    (fun k : Fin Kd ↦ downlinkSE N tau tauT rho a etaCom gamma beta etaSen k)
theorem minUserSE_def {M Kd : ℕ} [NeZero Kd] (N : ℕ) (tau tauT rho : ℝ)
    (a : Fin M → ℝ) (etaCom gamma beta : Fin M → Fin Kd → ℝ) (etaSen : Fin M → ℝ) :
    minUserSE N tau tauT rho a etaCom gamma beta etaSen = Finset.univ.inf' Finset.univ_nonempty
      (fun k : Fin Kd ↦ downlinkSE N tau tauT rho a etaCom gamma beta etaSen k) := by rfl
/-- Universal lower-bound characterization of `minUserSINR`. -/
@[simp] theorem le_minUserSINR_iff {M Kd : ℕ} [NeZero Kd] (N : ℕ) (rho : ℝ) (a : Fin M → ℝ)
    (etaCom gamma beta : Fin M → Fin Kd → ℝ) (etaSen : Fin M → ℝ) (t : ℝ) :
    t ≤ minUserSINR N rho a etaCom gamma beta etaSen ↔
      ∀ k : Fin Kd, t ≤ downlinkSINR N rho a etaCom gamma beta etaSen k := by simp [minUserSINR]
theorem minUserSINR_le {M Kd : ℕ} [NeZero Kd] (N : ℕ) (rho : ℝ) (a : Fin M → ℝ)
    (etaCom gamma beta : Fin M → Fin Kd → ℝ) (etaSen : Fin M → ℝ) (k : Fin Kd) :
    minUserSINR N rho a etaCom gamma beta etaSen ≤
      downlinkSINR N rho a etaCom gamma beta etaSen k := Finset.inf'_le _ (Finset.mem_univ k)
theorem exists_user_eq_minUserSINR {M Kd : ℕ} [NeZero Kd] (N : ℕ) (rho : ℝ) (a : Fin M → ℝ)
    (etaCom gamma beta : Fin M → Fin Kd → ℝ) (etaSen : Fin M → ℝ) :
    ∃ k : Fin Kd, downlinkSINR N rho a etaCom gamma beta etaSen k =
      minUserSINR N rho a etaCom gamma beta etaSen := by
  obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun k : Fin Kd ↦ downlinkSINR N rho a etaCom gamma beta etaSen k)
  exact ⟨k, hk.symm⟩
theorem minUserSINR_nonneg {M Kd : ℕ} [NeZero Kd] (N : ℕ) {rho : ℝ} {a : Fin M → ℝ}
    {etaCom gamma beta : Fin M → Fin Kd → ℝ} {etaSen : Fin M → ℝ} (hRho : 0 ≤ rho)
    (ha : IsBinaryMode a) (hEtaCom : ∀ m k, 0 ≤ etaCom m k) (hGamma : ∀ m k, 0 ≤ gamma m k)
    (hBeta : ∀ m k, 0 ≤ beta m k) (hEtaSen : ∀ m, 0 ≤ etaSen m) :
    0 ≤ minUserSINR N rho a etaCom gamma beta etaSen :=
  (le_minUserSINR_iff N rho a etaCom gamma beta etaSen 0).mpr
    (fun k ↦ downlinkSINR_nonneg N hRho ha hEtaCom hGamma hBeta hEtaSen k)
@[simp] theorem le_minUserSE_iff {M Kd : ℕ} [NeZero Kd] (N : ℕ) (tau tauT rho : ℝ)
    (a : Fin M → ℝ) (etaCom gamma beta : Fin M → Fin Kd → ℝ) (etaSen : Fin M → ℝ) (s : ℝ) :
    s ≤ minUserSE N tau tauT rho a etaCom gamma beta etaSen ↔
      ∀ k : Fin Kd, s ≤ downlinkSE N tau tauT rho a etaCom gamma beta etaSen k := by
  simp [minUserSE]
theorem minUserSE_le {M Kd : ℕ} [NeZero Kd] (N : ℕ) (tau tauT rho : ℝ)
    (a : Fin M → ℝ) (etaCom gamma beta : Fin M → Fin Kd → ℝ) (etaSen : Fin M → ℝ) (k : Fin Kd) :
    minUserSE N tau tauT rho a etaCom gamma beta etaSen ≤
      downlinkSE N tau tauT rho a etaCom gamma beta etaSen k := Finset.inf'_le _ (Finset.mem_univ k)
theorem minUserSE_nonneg {M Kd : ℕ} [NeZero Kd] (N : ℕ) {tau tauT rho : ℝ} {a : Fin M → ℝ}
    {etaCom gamma beta : Fin M → Fin Kd → ℝ} {etaSen : Fin M → ℝ} (hTau : 0 < tau)
    (hTauT : tauT ≤ tau) (hRho : 0 ≤ rho) (ha : IsBinaryMode a) (hEtaCom : ∀ m k, 0 ≤ etaCom m k)
    (hGamma : ∀ m k, 0 ≤ gamma m k) (hBeta : ∀ m k, 0 ≤ beta m k) (hEtaSen : ∀ m, 0 ≤ etaSen m) :
    0 ≤ minUserSE N tau tauT rho a etaCom gamma beta etaSen :=
  (le_minUserSE_iff N tau tauT rho a etaCom gamma beta etaSen 0).mpr
    (fun k ↦ downlinkSE_nonneg N hTau hTauT hRho ha hEtaCom hGamma hBeta hEtaSen k)
/-- The monotone spectral efficiency map $x \mapsto (1 - \tau_t/\tau)\log_2(1 + x)$ commutes with
taking the minimum over all users $k \in \mathcal{K}_d$. -/
theorem minUserSE_eq_logb_minUserSINR {M Kd : ℕ} [NeZero Kd] (N : ℕ) {tau tauT rho : ℝ}
    {a : Fin M → ℝ} {etaCom gamma beta : Fin M → Fin Kd → ℝ} {etaSen : Fin M → ℝ} (hTau : 0 < tau)
    (hTauT : tauT ≤ tau) (hRho : 0 ≤ rho) (ha : IsBinaryMode a) (hEtaCom : ∀ m k, 0 ≤ etaCom m k)
    (hGamma : ∀ m k, 0 ≤ gamma m k) (hBeta : ∀ m k, 0 ≤ beta m k) (hEtaSen : ∀ m, 0 ≤ etaSen m) :
    minUserSE N tau tauT rho a etaCom gamma beta etaSen =
      (1 - tauT / tau) * Real.logb 2 (1 + minUserSINR N rho a etaCom gamma beta etaSen) := by
  apply le_antisymm
  · obtain ⟨k₀, hk₀⟩ := exists_user_eq_minUserSINR N rho a etaCom gamma beta etaSen
    have hLe := minUserSE_le N tau tauT rho a etaCom gamma beta etaSen k₀
    rwa [downlinkSE_def, hk₀] at hLe
  · rw [le_minUserSE_iff]; intro k; rw [downlinkSE_def]
    have hPref : 0 ≤ 1 - tauT / tau := by rw [sub_nonneg, div_le_one hTau]; exact hTauT
    have hMinNonneg := minUserSINR_nonneg N hRho ha hEtaCom hGamma hBeta hEtaSen
    have hLe := minUserSINR_le N rho a etaCom gamma beta etaSen k
    refine mul_le_mul_of_nonneg_left ?_ hPref; unfold Real.logb
    exact div_le_div_of_nonneg_right
      (Real.log_le_log (by linarith) (by linarith)) (le_of_lt (Real.log_pos one_lt_two))
/-- Order equivalence between `minUserSE` and `minUserSINR` for $0 < \tau$ and $\tau_t < \tau$. -/
theorem minUserSE_le_iff_minUserSINR_le {M Kd : ℕ} [NeZero Kd] (N : ℕ) {tau tauT rho : ℝ}
    (hTau : 0 < tau) (hTauT : tauT < tau) {a₁ a₂ : Fin M → ℝ}
    {etaCom₁ etaCom₂ gamma beta : Fin M → Fin Kd → ℝ} {etaSen₁ etaSen₂ : Fin M → ℝ}
    (hRho : 0 ≤ rho) (ha₁ : IsBinaryMode a₁) (ha₂ : IsBinaryMode a₂)
    (hEtaCom₁ : ∀ m k, 0 ≤ etaCom₁ m k) (hEtaCom₂ : ∀ m k, 0 ≤ etaCom₂ m k)
    (hGamma : ∀ m k, 0 ≤ gamma m k) (hBeta : ∀ m k, 0 ≤ beta m k)
    (hEtaSen₁ : ∀ m, 0 ≤ etaSen₁ m) (hEtaSen₂ : ∀ m, 0 ≤ etaSen₂ m) :
    minUserSE N tau tauT rho a₁ etaCom₁ gamma beta etaSen₁ ≤
      minUserSE N tau tauT rho a₂ etaCom₂ gamma beta etaSen₂ ↔
    minUserSINR N rho a₁ etaCom₁ gamma beta etaSen₁ ≤
      minUserSINR N rho a₂ etaCom₂ gamma beta etaSen₂ := by
  rw [minUserSE_eq_logb_minUserSINR N hTau (le_of_lt hTauT) hRho ha₁ hEtaCom₁ hGamma hBeta hEtaSen₁,
    minUserSE_eq_logb_minUserSINR N hTau (le_of_lt hTauT) hRho ha₂ hEtaCom₂ hGamma hBeta hEtaSen₂]
  have hPref : 0 < 1 - tauT / tau := by rw [sub_pos, div_lt_one hTau]; exact hTauT
  rw [mul_le_mul_iff_right₀ hPref]; unfold Real.logb
  have hMin₁ := minUserSINR_nonneg N hRho ha₁ hEtaCom₁ hGamma hBeta hEtaSen₁
  have hMin₂ := minUserSINR_nonneg N hRho ha₂ hEtaCom₂ hGamma hBeta hEtaSen₂
  rw [div_le_div_iff_of_pos_right (Real.log_pos one_lt_two),
    Real.log_le_log_iff (by linarith) (by linarith), add_le_add_iff_left]

/-! ### Section III-A: Greedy AP Operation Mode Selection (Algorithm 1) -/

/-- At initialization ($a_m = 0$), $\mathcal{A}_{\mathrm{Com}} = \emptyset$ and
$\mathcal{A}_{\mathrm{Sen}} = \mathcal{M}$ with zero initial minimum SINR and SE. -/
@[simp] theorem cApSet_all_sensing (M : ℕ) : cApSet (fun _ : Fin M ↦ (0 : ℝ)) = ∅ := by
  ext m; simp [mem_cApSet_iff]
@[simp] theorem sApSet_all_sensing (M : ℕ) : sApSet (fun _ : Fin M ↦ (0 : ℝ)) = Finset.univ := by
  ext m; simp [mem_sApSet_iff]
@[simp] theorem minUserSINR_all_sensing {M Kd : ℕ} [NeZero Kd] (N : ℕ) (rho : ℝ)
    (etaCom gamma beta : Fin M → Fin Kd → ℝ) (etaSen : Fin M → ℝ) :
    minUserSINR N rho (fun _ ↦ 0) etaCom gamma beta etaSen = 0 := by simp [minUserSINR]
@[simp] theorem minUserSE_all_sensing {M Kd : ℕ} [NeZero Kd] (N : ℕ) (tau tauT rho : ℝ)
    (etaCom gamma beta : Fin M → Fin Kd → ℝ) (etaSen : Fin M → ℝ) :
    minUserSE N tau tauT rho (fun _ ↦ 0) etaCom gamma beta etaSen = 0 := by simp [minUserSE]
/-- Mode transition operator switching candidate AP $m^\star$ into communication mode. -/
noncomputable def switchApToComm {M : ℕ} (a : Fin M → ℝ) (mStar : Fin M) (m : Fin M) : ℝ := by
  classical exact if m = mStar then 1 else a m
theorem switchApToComm_def {M : ℕ} (a : Fin M → ℝ) (mStar m : Fin M) :
    switchApToComm a mStar m = if m = mStar then 1 else a m := by classical rfl
@[simp] theorem switchApToComm_self {M : ℕ} (a : Fin M → ℝ) (mStar : Fin M) :
    switchApToComm a mStar mStar = 1 := by classical simp [switchApToComm]
theorem switchApToComm_of_ne {M : ℕ} (a : Fin M → ℝ) {mStar m : Fin M} (h : m ≠ mStar) :
    switchApToComm a mStar m = a m := by classical simp [switchApToComm, h]
/-- Switching a single AP to communication mode preserves $a_m \in \{0, 1\}$. -/
theorem IsBinaryMode.switchApToComm {M : ℕ} {a : Fin M → ℝ} (ha : IsBinaryMode a)
    (mStar : Fin M) : IsBinaryMode (switchApToComm a mStar) := by
  rw [isBinaryMode_def]; intro m; by_cases h : m = mStar
  · right; simp [h]
  · rw [switchApToComm_of_ne a h]; exact (isBinaryMode_def a).mp ha m
/-- Switching AP $m^\star$ to communication mode inserts $m^\star$ into
$\mathcal{A}_{\mathrm{Com}}$. -/
theorem cApSet_switchApToComm {M : ℕ} (a : Fin M → ℝ) (mStar : Fin M) :
    cApSet (switchApToComm a mStar) = by classical exact insert mStar (cApSet a) := by
  classical ext m; simp only [mem_cApSet_iff, Finset.mem_insert, switchApToComm_def]
  by_cases h : m = mStar <;> simp [h]
/-- Switching AP $m^\star$ to communication mode removes $m^\star$ from
$\mathcal{A}_{\mathrm{Sen}}$. -/
theorem sApSet_switchApToComm {M : ℕ} (a : Fin M → ℝ) (mStar : Fin M) :
    sApSet (switchApToComm a mStar) = by classical exact (sApSet a).erase mStar := by
  classical ext m; simp only [mem_sApSet_iff, Finset.mem_erase, switchApToComm_def]
  by_cases h : m = mStar <;> simp [h]
/-- Switching $m^\star \in \mathcal{A}_{\mathrm{Sen}}$ to communication mode increases
$|\mathcal{A}_{\mathrm{Com}}|$ by $1$. -/
theorem card_cApSet_switchApToComm {M : ℕ} (a : Fin M → ℝ) {mStar : Fin M} (hm : mStar ∈ sApSet a) :
    (cApSet (switchApToComm a mStar)).card = (cApSet a).card + 1 := by
  classical rw [cApSet_switchApToComm]
  exact Finset.card_insert_of_notMem (Finset.disjoint_right.mp (disjoint_cApSet_sApSet a) hm)
/-- Switching $m^\star \in \mathcal{A}_{\mathrm{Sen}}$ to communication mode decreases
$|\mathcal{A}_{\mathrm{Sen}}|$ by $1$. -/
theorem card_sApSet_switchApToComm {M : ℕ} (a : Fin M → ℝ) {mStar : Fin M} (hm : mStar ∈ sApSet a) :
    (sApSet (switchApToComm a mStar)).card + 1 = (sApSet a).card := by
  classical rw [sApSet_switchApToComm]; exact Finset.card_erase_add_one hm
/-- Candidate score $\Pi_m$ for switching sensing AP $m$ into communication mode. -/
noncomputable def greedyCandidateScore {M Kd : ℕ} [NeZero Kd] (N : ℕ) (rho kappa : ℝ)
    (a : Fin M → ℝ) (etaCom gamma beta : Fin M → Fin Kd → ℝ) (etaSen : Fin M → ℝ) (m : Fin M) : ℝ :=
  by classical exact
    if kappa ≤ masr (switchApToComm a m) etaCom gamma etaSen then
      minUserSINR N rho (switchApToComm a m) etaCom gamma beta etaSen
    else 0
theorem greedyCandidateScore_def {M Kd : ℕ} [NeZero Kd] (N : ℕ) (rho kappa : ℝ)
    (a : Fin M → ℝ) (etaCom gamma beta : Fin M → Fin Kd → ℝ) (etaSen : Fin M → ℝ) (m : Fin M) :
    greedyCandidateScore N rho kappa a etaCom gamma beta etaSen m =
      if kappa ≤ masr (switchApToComm a m) etaCom gamma etaSen then
        minUserSINR N rho (switchApToComm a m) etaCom gamma beta etaSen
      else 0 := by classical rfl
theorem greedyCandidateScore_nonneg {M Kd : ℕ} [NeZero Kd] (N : ℕ) {rho kappa : ℝ}
    {a : Fin M → ℝ} {etaCom gamma beta : Fin M → Fin Kd → ℝ} {etaSen : Fin M → ℝ} (hRho : 0 ≤ rho)
    (ha : IsBinaryMode a) (hEtaCom : ∀ m k, 0 ≤ etaCom m k) (hGamma : ∀ m k, 0 ≤ gamma m k)
    (hBeta : ∀ m k, 0 ≤ beta m k) (hEtaSen : ∀ m, 0 ≤ etaSen m) (m : Fin M) :
    0 ≤ greedyCandidateScore N rho kappa a etaCom gamma beta etaSen m := by
  classical rw [greedyCandidateScore_def]; split_ifs
  · exact minUserSINR_nonneg N hRho (ha.switchApToComm m) hEtaCom hGamma hBeta hEtaSen
  · exact le_rfl
/-- Any candidate AP $m$ with positive greedy score $\Pi_m > 0$ satisfies $\mathrm{MASR} \ge
\kappa$. -/
theorem masr_ge_of_greedyCandidateScore_pos {M Kd : ℕ} [NeZero Kd] {N : ℕ} {rho kappa : ℝ}
    {a : Fin M → ℝ} {etaCom gamma beta : Fin M → Fin Kd → ℝ} {etaSen : Fin M → ℝ} {m : Fin M}
    (hPos : 0 < greedyCandidateScore N rho kappa a etaCom gamma beta etaSen m) :
    kappa ≤ masr (switchApToComm a m) etaCom gamma etaSen := by
  classical rw [greedyCandidateScore_def] at hPos; by_contra hNot; simp [hNot] at hPos
theorem greedyCandidateScore_eq_minUserSINR_of_pos {M Kd : ℕ} [NeZero Kd] {N : ℕ} {rho kappa : ℝ}
    {a : Fin M → ℝ} {etaCom gamma beta : Fin M → Fin Kd → ℝ} {etaSen : Fin M → ℝ} {m : Fin M}
    (hPos : 0 < greedyCandidateScore N rho kappa a etaCom gamma beta etaSen m) :
    greedyCandidateScore N rho kappa a etaCom gamma beta etaSen m =
      minUserSINR N rho (switchApToComm a m) etaCom gamma beta etaSen := by
  have hMasr := masr_ge_of_greedyCandidateScore_pos hPos
  classical simp [greedyCandidateScore_def, hMasr]
/-- Single-iteration invariant of the greedy AP mode selection algorithm when the score improvement
is at least $e_{\min} > 0$. -/
theorem greedyStep_properties {M Kd : ℕ} [NeZero Kd] (N : ℕ) {rho kappa eMin currentScore : ℝ}
    {a : Fin M → ℝ} (ha : IsBinaryMode a) (etaCom gamma beta : Fin M → Fin Kd → ℝ)
    (etaSen : Fin M → ℝ) {mStar : Fin M} (hmStar : mStar ∈ sApSet a)
    (heMin : 0 < eMin) (hCur : 0 ≤ currentScore)
    (hImp : eMin ≤ greedyCandidateScore N rho kappa a etaCom gamma beta etaSen mStar -
      currentScore) :
    IsBinaryMode (switchApToComm a mStar) ∧
      kappa ≤ masr (switchApToComm a mStar) etaCom gamma etaSen ∧
      (sApSet (switchApToComm a mStar)).card + 1 = (sApSet a).card ∧
      currentScore + eMin ≤
        minUserSINR N rho (switchApToComm a mStar) etaCom gamma beta etaSen := by
  have hScorePos : 0 < greedyCandidateScore N rho kappa a etaCom gamma beta etaSen mStar := by
    linarith
  refine ⟨ha.switchApToComm mStar, masr_ge_of_greedyCandidateScore_pos hScorePos,
    card_sApSet_switchApToComm a hmStar, ?_⟩
  rw [← greedyCandidateScore_eq_minUserSINR_of_pos hScorePos]; linarith

/-! ### Section III-B: C-AP Power Control Sub-problems (P2-1), (P2-2), SOCP (P2-3), Algorithm 2 -/

/-- Feasibility predicate for the communication-AP power control sub-problem at fixed mode vector
$\mathbf{a}$, sensing power $\boldsymbol{\eta}^{\mathrm{Sen}}$, and target SINR level $t$. -/
def IsFeasibleP21 {M Kd : ℕ} (N : ℕ) (rho kappa : ℝ) (a : Fin M → ℝ)
    (gamma beta : Fin M → Fin Kd → ℝ) (etaSen : Fin M → ℝ)
    (etaCom : Fin M → Fin Kd → ℝ) (t : ℝ) : Prop :=
  (∀ k : Fin Kd, t ≤ downlinkSINR N rho a etaCom gamma beta etaSen k) ∧
    kappa ≤ masr a etaCom gamma etaSen ∧
    (∀ m : Fin M, a m * (∑ k : Fin Kd, etaCom m k * gamma m k) ≤ 1 / (N : ℝ)) ∧
    (∀ m : Fin M, ∀ k : Fin Kd, 0 ≤ etaCom m k)
theorem isFeasibleP21_def {M Kd : ℕ} (N : ℕ) (rho kappa : ℝ) (a : Fin M → ℝ)
    (gamma beta : Fin M → Fin Kd → ℝ) (etaSen : Fin M → ℝ)
    (etaCom : Fin M → Fin Kd → ℝ) (t : ℝ) :
    IsFeasibleP21 N rho kappa a gamma beta etaSen etaCom t ↔
      (∀ k : Fin Kd, t ≤ downlinkSINR N rho a etaCom gamma beta etaSen k) ∧
        kappa ≤ masr a etaCom gamma etaSen ∧
        (∀ m : Fin M, a m * (∑ k : Fin Kd, etaCom m k * gamma m k) ≤ 1 / (N : ℝ)) ∧
        (∀ m : Fin M, ∀ k : Fin Kd, 0 ≤ etaCom m k) := Iff.rfl
/-- Auxiliary sensing-interference-plus-noise term $\varphi_k = \frac{1}{N^2} \sum_{m \in
\mathcal{M}} (1 - a_m) \eta_m \beta_{mk} + \frac{1}{\rho N^2}$. -/
noncomputable def varphi {M Kd : ℕ} (N : ℕ) (rho : ℝ) (a : Fin M → ℝ)
    (beta : Fin M → Fin Kd → ℝ) (etaSen : Fin M → ℝ) (k : Fin Kd) : ℝ :=
  (1 / (N : ℝ) ^ 2) * (∑ m : Fin M, (1 - a m) * etaSen m * beta m k) + 1 / (rho * (N : ℝ) ^ 2)
theorem varphi_def {M Kd : ℕ} (N : ℕ) (rho : ℝ) (a : Fin M → ℝ)
    (beta : Fin M → Fin Kd → ℝ) (etaSen : Fin M → ℝ) (k : Fin Kd) :
    varphi N rho a beta etaSen k =
      (1 / (N : ℝ) ^ 2) * (∑ m : Fin M, (1 - a m) * etaSen m * beta m k) +
        1 / (rho * (N : ℝ) ^ 2) := by rfl
/-- Strict positivity of $\varphi_k$ for $N > 0$, $\rho > 0$, and nonnegative parameters. -/
theorem varphi_pos {M Kd : ℕ} {N : ℕ} (hN : 0 < N) {rho : ℝ} (hRho : 0 < rho)
    {a : Fin M → ℝ} (ha : IsBinaryMode a) {beta : Fin M → Fin Kd → ℝ}
    (hBeta : ∀ m k, 0 ≤ beta m k) {etaSen : Fin M → ℝ} (hEtaSen : ∀ m, 0 ≤ etaSen m) (k : Fin Kd) :
    0 < varphi N rho a beta etaSen k := by
  unfold varphi; have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hFirst : 0 ≤ (1 / (N : ℝ) ^ 2) * (∑ m : Fin M, (1 - a m) * etaSen m * beta m k) :=
    mul_nonneg (one_div_nonneg.mpr (sq_nonneg (N : ℝ))) (Finset.sum_nonneg (fun m _ ↦
      mul_nonneg (mul_nonneg (ha.one_sub_nonneg m) (hEtaSen m)) (hBeta m k)))
  linarith [one_div_pos.mpr (mul_pos hRho (sq_pos_of_pos hNpos))]
/-- Rescaling `downlinkSINR` by $\rho N^2 > 0$ under $a_m \in \{0, 1\}$ yields the $\varphi_k$
ratio. -/
theorem downlinkSINR_eq_div_varphi {M Kd : ℕ} {N : ℕ} (hN : 0 < N) {rho : ℝ} (hRho : 0 < rho)
    {a : Fin M → ℝ} (ha : IsBinaryMode a) (etaCom gamma beta : Fin M → Fin Kd → ℝ)
    (etaSen : Fin M → ℝ) (k : Fin Kd) :
    downlinkSINR N rho a etaCom gamma beta etaSen k =
      (∑ m : Fin M, a m * Real.sqrt (etaCom m k) * gamma m k) ^ 2 /
        ((1 / (N : ℝ)) *
          (∑ m : Fin M, a m * beta m k * (∑ k' : Fin Kd, a m * etaCom m k' * gamma m k')) +
          varphi N rho a beta etaSen k) := by
  rw [downlinkSINR_def, varphi_def]
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  have hRhone : rho ≠ 0 := ne_of_gt hRho
  have hRhoN2 : rho * (N : ℝ) ^ 2 ≠ 0 := mul_ne_zero hRhone (pow_ne_zero 2 hNne)
  have hSumEq : (∑ m : Fin M, a m * beta m k * (∑ k' : Fin Kd, a m * etaCom m k' * gamma m k')) =
      ∑ m : Fin M, ∑ k' : Fin Kd, a m * etaCom m k' * gamma m k' * beta m k := by
    refine Finset.sum_congr rfl (fun m _ ↦ ?_); rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k' _ ↦ ?_)
    calc a m * beta m k * (a m * etaCom m k' * gamma m k')
        = (a m * a m) * etaCom m k' * gamma m k' * beta m k := by ring
      _ = a m * etaCom m k' * gamma m k' * beta m k := by rw [ha.mul_self_eq m]
  rw [hSumEq]
  have hDenomEq :
      rho * (N : ℝ) * (∑ m : Fin M, ∑ k' : Fin Kd, a m * etaCom m k' * gamma m k' * beta m k) +
        rho * (∑ m : Fin M, (1 - a m) * etaSen m * beta m k) + 1 =
      (rho * (N : ℝ) ^ 2) *
        ((1 / (N : ℝ)) * (∑ m : Fin M, ∑ k' : Fin Kd, a m * etaCom m k' * gamma m k' * beta m k) +
          ((1 / (N : ℝ) ^ 2) * (∑ m : Fin M, (1 - a m) * etaSen m * beta m k) +
            1 / (rho * (N : ℝ) ^ 2))) := by field_simp [hNne, hRhone]; ring
  rw [hDenomEq, mul_div_mul_left _ _ hRhoN2]
/-- Repaired ($\gamma_{mk'}$-weighted) slack-variable feasibility predicate for the communication
power control sub-problem with variables $\theta_{mk} = \eta_{mk}^{1/2}$, $\upsilon_m$, and $t$. -/
def IsFeasibleP22 {M Kd : ℕ} (N : ℕ) (rho kappa : ℝ) (a : Fin M → ℝ)
    (gamma beta : Fin M → Fin Kd → ℝ) (etaSen : Fin M → ℝ)
    (theta : Fin M → Fin Kd → ℝ) (upsilon : Fin M → ℝ) (t : ℝ) : Prop :=
  (∀ k : Fin Kd, t ≤ (∑ m : Fin M, a m * theta m k * gamma m k) ^ 2 /
    ((1 / (N : ℝ)) * (∑ m : Fin M, a m * beta m k * (upsilon m) ^ 2) +
      varphi N rho a beta etaSen k)) ∧
  kappa ≤ (∑ m : Fin M, (1 - a m) * etaSen m) / (∑ m : Fin M, a m * (upsilon m) ^ 2) ∧
  (∀ m : Fin M, ∑ k' : Fin Kd, a m * (theta m k') ^ 2 * gamma m k' ≤ (upsilon m) ^ 2) ∧
  (∀ m : Fin M, 0 ≤ a m * (upsilon m) ^ 2 ∧ a m * (upsilon m) ^ 2 ≤ 1 / (N : ℝ)) ∧
  (∀ m : Fin M, ∀ k : Fin Kd, 0 ≤ theta m k)
theorem isFeasibleP22_def {M Kd : ℕ} (N : ℕ) (rho kappa : ℝ) (a : Fin M → ℝ)
    (gamma beta : Fin M → Fin Kd → ℝ) (etaSen : Fin M → ℝ)
    (theta : Fin M → Fin Kd → ℝ) (upsilon : Fin M → ℝ) (t : ℝ) :
    IsFeasibleP22 N rho kappa a gamma beta etaSen theta upsilon t ↔
      (∀ k : Fin Kd, t ≤ (∑ m : Fin M, a m * theta m k * gamma m k) ^ 2 /
        ((1 / (N : ℝ)) * (∑ m : Fin M, a m * beta m k * (upsilon m) ^ 2) +
          varphi N rho a beta etaSen k)) ∧
      kappa ≤ (∑ m : Fin M, (1 - a m) * etaSen m) / (∑ m : Fin M, a m * (upsilon m) ^ 2) ∧
      (∀ m : Fin M, ∑ k' : Fin Kd, a m * (theta m k') ^ 2 * gamma m k' ≤ (upsilon m) ^ 2) ∧
      (∀ m : Fin M, 0 ≤ a m * (upsilon m) ^ 2 ∧ a m * (upsilon m) ^ 2 ≤ 1 / (N : ℝ)) ∧
      (∀ m : Fin M, ∀ k : Fin Kd, 0 ≤ theta m k) := Iff.rfl
/-- Verbatim printed slack-variable feasibility predicate omitting $\gamma_{mk'}$ from the
quadratic slack constraint $\sum_{k' \in \mathcal{K}_d} a_m \theta_{mk'}^2 \le \upsilon_m^2$. -/
def IsFeasibleP22Verbatim {M Kd : ℕ} (N : ℕ) (rho kappa : ℝ) (a : Fin M → ℝ)
    (gamma beta : Fin M → Fin Kd → ℝ) (etaSen : Fin M → ℝ)
    (theta : Fin M → Fin Kd → ℝ) (upsilon : Fin M → ℝ) (t : ℝ) : Prop :=
  (∀ k : Fin Kd, t ≤ (∑ m : Fin M, a m * theta m k * gamma m k) ^ 2 /
    ((1 / (N : ℝ)) * (∑ m : Fin M, a m * beta m k * (upsilon m) ^ 2) +
      varphi N rho a beta etaSen k)) ∧
  kappa ≤ (∑ m : Fin M, (1 - a m) * etaSen m) / (∑ m : Fin M, a m * (upsilon m) ^ 2) ∧
  (∀ m : Fin M, ∑ k' : Fin Kd, a m * (theta m k') ^ 2 ≤ (upsilon m) ^ 2) ∧
  (∀ m : Fin M, 0 ≤ a m * (upsilon m) ^ 2 ∧ a m * (upsilon m) ^ 2 ≤ 1 / (N : ℝ)) ∧
  (∀ m : Fin M, ∀ k : Fin Kd, 0 ≤ theta m k)
/-- Forward map from `IsFeasibleP21` to `IsFeasibleP22` via $\theta_{mk} = \sqrt{\eta_{mk}}$ and
$\upsilon_m = \sqrt{\sum_{k' \in \mathcal{K}_d} a_m \eta_{mk'} \gamma_{mk'}}$. -/
theorem IsFeasibleP21.to_isFeasibleP22 {M Kd : ℕ} {N : ℕ} (hN : 0 < N)
    {rho : ℝ} (hRho : 0 < rho) {kappa : ℝ} {a : Fin M → ℝ} (ha : IsBinaryMode a)
    {gamma beta : Fin M → Fin Kd → ℝ} (hGamma : ∀ m k, 0 ≤ gamma m k)
    {etaSen : Fin M → ℝ} {etaCom : Fin M → Fin Kd → ℝ} {t : ℝ}
    (hFeas : IsFeasibleP21 N rho kappa a gamma beta etaSen etaCom t) :
    IsFeasibleP22 N rho kappa a gamma beta etaSen (fun m k ↦ Real.sqrt (etaCom m k))
      (fun m ↦ Real.sqrt (∑ k' : Fin Kd, a m * etaCom m k' * gamma m k')) t := by
  rcases hFeas with ⟨hSinr, hMasr, hPow, hNonneg⟩
  have hUpsSq : ∀ m : Fin M,
      (Real.sqrt (∑ k' : Fin Kd, a m * etaCom m k' * gamma m k')) ^ 2 =
        ∑ k' : Fin Kd, a m * etaCom m k' * gamma m k' := fun m ↦
    Real.sq_sqrt (Finset.sum_nonneg (fun k' _ ↦
      mul_nonneg (mul_nonneg (ha.nonneg m) (hNonneg m k')) (hGamma m k')))
  have hAmUpsSq : ∀ m : Fin M,
      a m * (Real.sqrt (∑ k' : Fin Kd, a m * etaCom m k' * gamma m k')) ^ 2 =
        ∑ k' : Fin Kd, a m * etaCom m k' * gamma m k' := by
    intro m; rw [hUpsSq m, Finset.mul_sum]; refine Finset.sum_congr rfl (fun k' _ ↦ ?_)
    calc a m * (a m * etaCom m k' * gamma m k')
        = (a m * a m) * etaCom m k' * gamma m k' := by ring
      _ = a m * etaCom m k' * gamma m k' := by rw [ha.mul_self_eq m]
  refine ⟨?_, ?_, ?_, ?_, fun m k ↦ Real.sqrt_nonneg (etaCom m k)⟩
  · intro k; have hEq := downlinkSINR_eq_div_varphi hN hRho ha etaCom gamma beta etaSen k
    simp_rw [hUpsSq]; rw [← hEq]; exact hSinr k
  · simp_rw [hAmUpsSq]; rw [← masr_def]; exact hMasr
  · intro m; rw [hUpsSq m]; refine le_of_eq (Finset.sum_congr rfl (fun k' _ ↦ ?_))
    rw [Real.sq_sqrt (hNonneg m k')]
  · intro m; rw [hAmUpsSq m]
    refine ⟨Finset.sum_nonneg (fun k' _ ↦
      mul_nonneg (mul_nonneg (ha.nonneg m) (hNonneg m k')) (hGamma m k')), ?_⟩
    have hFactor : (∑ k' : Fin Kd, a m * etaCom m k' * gamma m k') =
        a m * (∑ k' : Fin Kd, etaCom m k' * gamma m k') := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ ↦ by ring)
    rw [hFactor]; exact hPow m
/-- Reverse map from `IsFeasibleP22` to `IsFeasibleP21` via $\eta_{mk} = \theta_{mk}^2$. -/
theorem IsFeasibleP22.to_isFeasibleP21 {M Kd : ℕ} {N : ℕ} (hN : 0 < N)
    {rho : ℝ} (hRho : 0 < rho) {kappa : ℝ} {a : Fin M → ℝ} (ha : IsBinaryMode a)
    {gamma beta : Fin M → Fin Kd → ℝ} (hGamma : ∀ m k, 0 ≤ gamma m k)
    (hBeta : ∀ m k, 0 ≤ beta m k) {etaSen : Fin M → ℝ} (hEtaSen : ∀ m, 0 ≤ etaSen m)
    {theta : Fin M → Fin Kd → ℝ} {upsilon : Fin M → ℝ} {t : ℝ}
    (hFeas : IsFeasibleP22 N rho kappa a gamma beta etaSen theta upsilon t)
    (hDenomPos : 0 < ∑ m : Fin M, ∑ k : Fin Kd, a m * (theta m k) ^ 2 * gamma m k) :
    IsFeasibleP21 N rho kappa a gamma beta etaSen (fun m k ↦ (theta m k) ^ 2) t := by
  rcases hFeas with ⟨hSinr, hMasr, hSlack, hUpsBound, hThetaNonneg⟩
  have hAmSlack : ∀ m : Fin M,
      ∑ k' : Fin Kd, a m * (theta m k') ^ 2 * gamma m k' ≤ a m * (upsilon m) ^ 2 := by
    intro m; have hMul := mul_le_mul_of_nonneg_left (hSlack m) (ha.nonneg m)
    have hLhs : a m * (∑ k' : Fin Kd, a m * (theta m k') ^ 2 * gamma m k') =
        ∑ k' : Fin Kd, a m * (theta m k') ^ 2 * gamma m k' := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun k' _ ↦ ?_)
      calc a m * (a m * (theta m k') ^ 2 * gamma m k')
          = (a m * a m) * (theta m k') ^ 2 * gamma m k' := by ring
        _ = a m * (theta m k') ^ 2 * gamma m k' := by rw [ha.mul_self_eq m]
    linarith
  refine ⟨?_, ?_, ?_, fun m k ↦ sq_nonneg (theta m k)⟩
  · intro k
    have hEq := downlinkSINR_eq_div_varphi hN hRho ha (fun m k ↦ (theta m k) ^ 2)
      gamma beta etaSen k
    have hSqrt : ∀ m : Fin M, Real.sqrt ((theta m k) ^ 2) = theta m k :=
      fun m ↦ Real.sqrt_sq (hThetaNonneg m k)
    simp_rw [hSqrt] at hEq; rw [hEq]
    have hVarphiPos := varphi_pos hN hRho ha hBeta hEtaSen k
    have hDenom1Pos : 0 < (1 / (N : ℝ)) *
        (∑ m : Fin M, a m * beta m k * (∑ k' : Fin Kd, a m * (theta m k') ^ 2 * gamma m k')) +
        varphi N rho a beta etaSen k := by
      have hTermNonneg : 0 ≤ (1 / (N : ℝ)) *
          (∑ m : Fin M, a m * beta m k * (∑ k' : Fin Kd, a m * (theta m k') ^ 2 * gamma m k')) :=
        mul_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg N))
          (Finset.sum_nonneg (fun m _ ↦ mul_nonneg (mul_nonneg (ha.nonneg m) (hBeta m k))
            (Finset.sum_nonneg (fun k' _ ↦
              mul_nonneg (mul_nonneg (ha.nonneg m) (sq_nonneg (theta m k'))) (hGamma m k')))))
      linarith
    have hSumBetaLe :
        (∑ m : Fin M, a m * beta m k * (∑ k' : Fin Kd, a m * (theta m k') ^ 2 * gamma m k')) ≤
          ∑ m : Fin M, a m * beta m k * (upsilon m) ^ 2 :=
      Finset.sum_le_sum (fun m _ ↦
        mul_le_mul_of_nonneg_left (hSlack m) (mul_nonneg (ha.nonneg m) (hBeta m k)))
    have hMulBetaLe := mul_le_mul_of_nonneg_left hSumBetaLe (one_div_nonneg.mpr (Nat.cast_nonneg N))
    exact le_trans (hSinr k) (div_le_div_of_nonneg_left (sq_nonneg _) hDenom1Pos (by linarith))
  · rw [masr_def]
    have hSumLe : (∑ m : Fin M, ∑ k : Fin Kd, a m * (theta m k) ^ 2 * gamma m k) ≤
        ∑ m : Fin M, a m * (upsilon m) ^ 2 := Finset.sum_le_sum (fun m _ ↦ hAmSlack m)
    have hNumNonneg : 0 ≤ ∑ m : Fin M, (1 - a m) * etaSen m :=
      Finset.sum_nonneg (fun m _ ↦ mul_nonneg (ha.one_sub_nonneg m) (hEtaSen m))
    exact le_trans hMasr (div_le_div_of_nonneg_left hNumNonneg hDenomPos hSumLe)
  · intro m
    have hFactor : a m * (∑ k : Fin Kd, (theta m k) ^ 2 * gamma m k) =
        ∑ k : Fin Kd, a m * (theta m k) ^ 2 * gamma m k := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ ↦ by ring)
    rw [hFactor]; exact le_trans (hAmSlack m) (hUpsBound m).2
/-- Equivalence between `IsFeasibleP21` and `IsFeasibleP22` at any positive target SINR $t > 0$. -/
theorem isFeasibleP21_iff_exists_isFeasibleP22 {M Kd : ℕ} [NeZero Kd] {N : ℕ} (hN : 0 < N)
    {rho : ℝ} (hRho : 0 < rho) {kappa : ℝ} {a : Fin M → ℝ} (ha : IsBinaryMode a)
    {gamma beta : Fin M → Fin Kd → ℝ} (hGamma : ∀ m k, 0 ≤ gamma m k)
    (hBeta : ∀ m k, 0 ≤ beta m k) {etaSen : Fin M → ℝ} (hEtaSen : ∀ m, 0 ≤ etaSen m)
    {t : ℝ} (ht : 0 < t) :
    (∃ etaCom, IsFeasibleP21 N rho kappa a gamma beta etaSen etaCom t) ↔
      (∃ theta upsilon, IsFeasibleP22 N rho kappa a gamma beta etaSen theta upsilon t) := by
  constructor
  · rintro ⟨etaCom, hFeas⟩; exact ⟨_, _, hFeas.to_isFeasibleP22 hN hRho ha hGamma⟩
  · rintro ⟨theta, upsilon, hFeas⟩
    have hDenomPos : 0 < ∑ m : Fin M, ∑ k : Fin Kd, a m * (theta m k) ^ 2 * gamma m k := by
      have k0 : Fin Kd := 0
      have hSinr0 := hFeas.1 k0; have hThetaNonneg := hFeas.2.2.2.2
      have hVarphiPos := varphi_pos hN hRho ha hBeta hEtaSen k0
      have hD0Pos : 0 < (1 / (N : ℝ)) * (∑ m : Fin M, a m * beta m k0 * (upsilon m) ^ 2) +
          varphi N rho a beta etaSen k0 := by
        have h1 : 0 ≤ (1 / (N : ℝ)) * (∑ m : Fin M, a m * beta m k0 * (upsilon m) ^ 2) :=
          mul_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg N))
            (Finset.sum_nonneg (fun m _ ↦
              mul_nonneg (mul_nonneg (ha.nonneg m) (hBeta m k0)) (sq_nonneg (upsilon m))))
        linarith
      have hNumSqPos : 0 < (∑ m : Fin M, a m * theta m k0 * gamma m k0) ^ 2 :=
        (div_pos_iff_of_pos_right hD0Pos).mp (lt_of_lt_of_le ht hSinr0)
      have hSumNe : (∑ m : Fin M, a m * theta m k0 * gamma m k0) ≠ 0 := by
        intro hZero; rw [hZero, zero_pow (by decide)] at hNumSqPos; exact lt_irrefl 0 hNumSqPos
      obtain ⟨m0, _, hm0Ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hSumNe
      have hm0Pos : 0 < a m0 * (theta m0 k0) ^ 2 * gamma m0 k0 := by
        have hAmPos : 0 < a m0 := lt_of_le_of_ne (ha.nonneg m0)
          (Ne.symm (fun h0 ↦ hm0Ne (by simp [h0])))
        have hThPos : 0 < theta m0 k0 := lt_of_le_of_ne (hThetaNonneg m0 k0)
          (Ne.symm (fun h0 ↦ hm0Ne (by simp [h0])))
        have hGaPos : 0 < gamma m0 k0 := lt_of_le_of_ne (hGamma m0 k0)
          (Ne.symm (fun h0 ↦ hm0Ne (by simp [h0])))
        exact mul_pos (mul_pos hAmPos (sq_pos_of_pos hThPos)) hGaPos
      have hSingleLe : a m0 * (theta m0 k0) ^ 2 * gamma m0 k0 ≤
          ∑ m : Fin M, ∑ k : Fin Kd, a m * (theta m k) ^ 2 * gamma m k := by
        refine le_trans (Finset.single_le_sum (fun k _ ↦
          mul_nonneg (mul_nonneg (ha.nonneg m0) (sq_nonneg (theta m0 k))) (hGamma m0 k))
          (Finset.mem_univ k0)) ?_
        exact Finset.single_le_sum (fun m _ ↦ Finset.sum_nonneg (fun k _ ↦
          mul_nonneg (mul_nonneg (ha.nonneg m) (sq_nonneg (theta m k))) (hGamma m k)))
          (Finset.mem_univ m0)
      exact lt_of_lt_of_le hm0Pos hSingleLe
    exact ⟨fun m k ↦ (theta m k) ^ 2,
      hFeas.to_isFeasibleP21 hN hRho ha hGamma hBeta hEtaSen hDenomPos⟩
/-- Counterexample showing that `IsFeasibleP22Verbatim` (omitting $\gamma_{mk'}$) rejects a valid
`IsFeasibleP21` and `IsFeasibleP22` allocation when $\gamma_{mk} = \mathrm{mmseVar}(1, 1, 1) =
1/2$. -/
theorem p22Verbatim_not_equiv_p21_counterexample :
    let a : Fin 2 → ℝ := ![1, 0]; let etaSen : Fin 2 → ℝ := ![0, 1]
    let gamma : Fin 2 → Fin 1 → ℝ := fun _ _ ↦ mmseVar 1 1 1
    let beta : Fin 2 → Fin 1 → ℝ := fun _ _ ↦ 1
    let etaCom : Fin 2 → Fin 1 → ℝ := fun m _ ↦ if m = 0 then (2 : ℝ) / 3 else 0
    IsFeasibleP1 3 3 a etaCom gamma etaSen ∧
      IsFeasibleP21 3 1 3 a gamma beta etaSen etaCom (1 / 2) ∧
      (∃ theta upsilon, IsFeasibleP22 3 1 3 a gamma beta etaSen theta upsilon (1 / 2)) ∧
      ¬ (∃ upsilon, IsFeasibleP22Verbatim 3 1 3 a gamma beta etaSen
          (fun m k ↦ Real.sqrt (etaCom m k)) upsilon (1 / 2)) := by
  intro a etaSen gamma beta etaCom
  have hGammaVal : mmseVar 1 1 1 = (1 : ℝ) / 2 := by rw [mmseVar_def]; norm_num
  have ha : IsBinaryMode a := by rw [isBinaryMode_def]; intro m; fin_cases m <;> simp [a]
  have hEtaNonneg : ∀ m k, 0 ≤ etaCom m k := by intro m k; fin_cases m <;> simp [etaCom]; norm_num
  have hGammaNonneg : ∀ m k, 0 ≤ gamma m k := fun m k ↦ by simp [gamma, hGammaVal]
  have hMasr : (3 : ℝ) ≤ masr a etaCom gamma etaSen := by
    rw [masr_def, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_one, Fin.sum_univ_one]
    simp [a, etaSen, etaCom, gamma, hGammaVal]; norm_num
  have hPow : ∀ m : Fin 2, a m * (∑ k : Fin 1, etaCom m k * gamma m k) ≤ 1 / (3 : ℝ) := by
    intro m; fin_cases m <;> simp [a, etaCom, gamma, hGammaVal]; norm_num
  have hSenLe : ∀ m : Fin 2, etaSen m ≤ 1 - a m := by intro m; fin_cases m <;> simp [a, etaSen]
  have hSenNonneg : ∀ m : Fin 2, 0 ≤ etaSen m := by intro m; fin_cases m <;> simp [etaSen]
  have hSinr : ∀ k : Fin 1, (1 : ℝ) / 2 ≤ downlinkSINR 3 1 a etaCom gamma beta etaSen k := by
    intro k; fin_cases k; change (1 : ℝ) / 2 ≤ downlinkSINR 3 1 a etaCom gamma beta etaSen 0
    rw [downlinkSINR_def, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two,
      Fin.sum_univ_one, Fin.sum_univ_one]
    simp only [a, etaCom, gamma, beta, etaSen, hGammaVal, Matrix.cons_val_zero,
      Matrix.cons_val_one, ↓reduceIte, one_ne_zero]
    have hSqrtSq :
        (1 * Real.sqrt (2 / 3) * (1 / 2) + 0 * Real.sqrt 0 * (1 / 2)) ^ 2 = (1 : ℝ) / 6 := by
      have h1 : 1 * Real.sqrt (2 / 3) * (1 / 2) + 0 * Real.sqrt 0 * (1 / 2) =
          Real.sqrt (2 / 3) / 2 := by ring
      rw [h1, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    rw [hSqrtSq]; norm_num
  have hP21 : IsFeasibleP21 3 1 3 a gamma beta etaSen etaCom (1 / 2) :=
    ⟨hSinr, hMasr, hPow, hEtaNonneg⟩
  refine ⟨⟨hMasr, hPow, hSenLe, ha, hEtaNonneg, hSenNonneg⟩, hP21,
    ⟨_, _, hP21.to_isFeasibleP22 (by decide) (by norm_num) ha hGammaNonneg⟩, ?_⟩
  rintro ⟨upsilon, _, _, hSlackVerb, hUpsBound, _⟩
  have h0Slack := hSlackVerb 0; rw [Fin.sum_univ_one] at h0Slack
  have h0Val : a 0 * (Real.sqrt (etaCom 0 0)) ^ 2 = (2 : ℝ) / 3 := by
    simp only [a, etaCom, Matrix.cons_val_zero, ↓reduceIte]; rw [Real.sq_sqrt (by norm_num)]; ring
  rw [h0Val] at h0Slack
  have h0Bound := (hUpsBound 0).2; simp only [a, Matrix.cons_val_zero, one_mul] at h0Bound
  linarith
/-- Euclidean norm $\|\mathbf{v}_k\| = \sqrt{\frac{1}{N} \sum_{m \in \mathcal{M}} a_m \beta_{mk}
\upsilon_m^2 + \varphi_k}$ of the second-order cone vector $\mathbf{v}_k$. -/
noncomputable def socVecNorm {M Kd : ℕ} (N : ℕ) (rho : ℝ) (a : Fin M → ℝ)
    (beta : Fin M → Fin Kd → ℝ) (etaSen : Fin M → ℝ) (upsilon : Fin M → ℝ) (k : Fin Kd) : ℝ :=
  Real.sqrt ((1 / (N : ℝ)) * (∑ m : Fin M, a m * beta m k * (upsilon m) ^ 2) +
    varphi N rho a beta etaSen k)
theorem socVecNorm_def {M Kd : ℕ} (N : ℕ) (rho : ℝ) (a : Fin M → ℝ)
    (beta : Fin M → Fin Kd → ℝ) (etaSen : Fin M → ℝ) (upsilon : Fin M → ℝ) (k : Fin Kd) :
    socVecNorm N rho a beta etaSen upsilon k =
      Real.sqrt ((1 / (N : ℝ)) * (∑ m : Fin M, a m * beta m k * (upsilon m) ^ 2) +
        varphi N rho a beta etaSen k) := by rfl
theorem socVecNorm_sq {M Kd : ℕ} {N : ℕ} (hN : 0 < N) {rho : ℝ} (hRho : 0 < rho)
    {a : Fin M → ℝ} (ha : IsBinaryMode a) {beta : Fin M → Fin Kd → ℝ}
    (hBeta : ∀ m k, 0 ≤ beta m k) {etaSen : Fin M → ℝ} (hEtaSen : ∀ m, 0 ≤ etaSen m)
    (upsilon : Fin M → ℝ) (k : Fin Kd) :
    (socVecNorm N rho a beta etaSen upsilon k) ^ 2 =
      (1 / (N : ℝ)) * (∑ m : Fin M, a m * beta m k * (upsilon m) ^ 2) +
        varphi N rho a beta etaSen k := by
  unfold socVecNorm; refine Real.sq_sqrt ?_
  have h1 : 0 ≤ (1 / (N : ℝ)) * (∑ m : Fin M, a m * beta m k * (upsilon m) ^ 2) :=
    mul_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg N))
      (Finset.sum_nonneg (fun m _ ↦
        mul_nonneg (mul_nonneg (ha.nonneg m) (hBeta m k)) (sq_nonneg (upsilon m))))
  linarith [varphi_pos hN hRho ha hBeta hEtaSen k]
/-- Equivalence between the second-order cone constraint $\|\mathbf{v}_k\| \le \frac{1}{\sqrt{t}}
\sum_{m \in \mathcal{M}} a_m \theta_{mk} \gamma_{mk}$ and the slack-variable SINR constraint for
$t > 0$. -/
theorem socConstraint_iff_p22_sinr_constraint {M Kd : ℕ} {N : ℕ} (hN : 0 < N)
    {rho : ℝ} (hRho : 0 < rho) {a : Fin M → ℝ} (ha : IsBinaryMode a)
    {gamma beta : Fin M → Fin Kd → ℝ} (hGamma : ∀ m k, 0 ≤ gamma m k)
    (hBeta : ∀ m k, 0 ≤ beta m k) {etaSen : Fin M → ℝ} (hEtaSen : ∀ m, 0 ≤ etaSen m)
    {theta : Fin M → Fin Kd → ℝ} (hTheta : ∀ m k, 0 ≤ theta m k)
    (upsilon : Fin M → ℝ) {t : ℝ} (ht : 0 < t) (k : Fin Kd) :
    socVecNorm N rho a beta etaSen upsilon k ≤
      (1 / Real.sqrt t) * (∑ m : Fin M, a m * theta m k * gamma m k) ↔
    t ≤ (∑ m : Fin M, a m * theta m k * gamma m k) ^ 2 /
      ((1 / (N : ℝ)) * (∑ m : Fin M, a m * beta m k * (upsilon m) ^ 2) +
        varphi N rho a beta etaSen k) := by
  have hDenomPos : 0 < (1 / (N : ℝ)) * (∑ m : Fin M, a m * beta m k * (upsilon m) ^ 2) +
      varphi N rho a beta etaSen k := by
    have h1 : 0 ≤ (1 / (N : ℝ)) * (∑ m : Fin M, a m * beta m k * (upsilon m) ^ 2) :=
      mul_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg N))
        (Finset.sum_nonneg (fun m _ ↦
          mul_nonneg (mul_nonneg (ha.nonneg m) (hBeta m k)) (sq_nonneg (upsilon m))))
    linarith [varphi_pos hN hRho ha hBeta hEtaSen k]
  have hLhsNonneg : 0 ≤ socVecNorm N rho a beta etaSen upsilon k := Real.sqrt_nonneg _
  have hSumNonneg : 0 ≤ ∑ m : Fin M, a m * theta m k * gamma m k :=
    Finset.sum_nonneg (fun m _ ↦
      mul_nonneg (mul_nonneg (ha.nonneg m) (hTheta m k)) (hGamma m k))
  have hRhsNonneg : 0 ≤ (1 / Real.sqrt t) * (∑ m : Fin M, a m * theta m k * gamma m k) :=
    mul_nonneg (one_div_nonneg.mpr (le_of_lt (Real.sqrt_pos.mpr ht))) hSumNonneg
  rw [← sq_le_sq₀ hLhsNonneg hRhsNonneg,
    socVecNorm_sq hN hRho ha hBeta hEtaSen upsilon k, mul_pow, div_pow, one_pow,
    Real.sq_sqrt (le_of_lt ht), one_div_mul_eq_div t, le_div_iff₀ ht, le_div_iff₀ hDenomPos,
    mul_comm]
/-- Single bisection update on $[t_{\min}, t_{\max}]$ for a feasibility predicate `P`. -/
noncomputable def bisectionStep (P : ℝ → Prop) (iv : ℝ × ℝ) : ℝ × ℝ := by
  classical
  exact if P ((iv.1 + iv.2) / 2) then ((iv.1 + iv.2) / 2, iv.2) else (iv.1, (iv.1 + iv.2) / 2)
theorem bisectionStep_width (P : ℝ → Prop) (iv : ℝ × ℝ) :
    (bisectionStep P iv).2 - (bisectionStep P iv).1 = (iv.2 - iv.1) / 2 := by
  classical unfold bisectionStep; split_ifs <;> ring
/-- After $n$ bisection steps from $[t_{\min}, t_{\max}]$, the interval width is
$(t_{\max} - t_{\min}) / 2^n$. -/
theorem bisectionWidth_iter (P : ℝ → Prop) (iv : ℝ × ℝ) (n : ℕ) :
    ((bisectionStep P)^[n] iv).2 - ((bisectionStep P)^[n] iv).1 =
      (iv.2 - iv.1) / (2 : ℝ) ^ n := by
  induction n generalizing iv with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih (bisectionStep P iv), bisectionStep_width,
      div_div, ← pow_succ']
/-- Bisection preserves the feasible lower bound and infeasible upper bound invariant. -/
theorem bisectionInvariant_iter (P : ℝ → Prop) (iv : ℝ × ℝ)
    (hLow : P iv.1) (hHigh : ¬ P iv.2) (n : ℕ) :
    P ((bisectionStep P)^[n] iv).1 ∧ ¬ P ((bisectionStep P)^[n] iv).2 := by
  induction n generalizing iv with
  | zero => exact ⟨hLow, hHigh⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply]; apply ih
    · classical unfold bisectionStep; split_ifs with hMid
      · exact hMid
      · exact hLow
    · classical unfold bisectionStep; split_ifs with hMid
      · exact hHigh
      · exact hMid
/-- Whenever $(t_{\max} - t_{\min}) / \epsilon < 2^n$ with $\epsilon > 0$, $n$ bisection steps
guarantee $t_{\max}^{(n)} - t_{\min}^{(n)} < \epsilon$. -/
theorem bisection_stopping_criterion (P : ℝ → Prop) (iv : ℝ × ℝ) {eps : ℝ}
    (hEps : 0 < eps) {n : ℕ} (hIter : (iv.2 - iv.1) / eps < (2 : ℝ) ^ n) :
    ((bisectionStep P)^[n] iv).2 - ((bisectionStep P)^[n] iv).1 < eps := by
  rw [bisectionWidth_iter, div_lt_iff₀ (pow_pos (by norm_num) n)]
  linarith [(div_lt_iff₀ hEps).mp hIter]

/-! ### Section III-B: S-AP Power Control Sub-problems (P2-4), (P2-5), and Algorithm 3 -/

/-- Feasibility predicate for the sensing-AP power control sub-problem at fixed mode vector
$\mathbf{a}$, fixed communication power $\boldsymbol{\eta}^{\mathrm{Com}}$, and target SINR
$\varrho$. -/
def IsFeasibleP24 {M Kd : ℕ} (N : ℕ) (rho kappa : ℝ) (a : Fin M → ℝ)
    (etaCom gamma beta : Fin M → Fin Kd → ℝ) (etaSen : Fin M → ℝ) (varrho : ℝ) : Prop :=
  (∀ k : Fin Kd, varrho ≤ downlinkSINR N rho a etaCom gamma beta etaSen k) ∧
    kappa ≤ masr a etaCom gamma etaSen ∧
    (∀ m : Fin M, etaSen m ≤ 1 - a m) ∧ (∀ m : Fin M, 0 ≤ etaSen m)
theorem isFeasibleP24_def {M Kd : ℕ} (N : ℕ) (rho kappa : ℝ) (a : Fin M → ℝ)
    (etaCom gamma beta : Fin M → Fin Kd → ℝ) (etaSen : Fin M → ℝ) (varrho : ℝ) :
    IsFeasibleP24 N rho kappa a etaCom gamma beta etaSen varrho ↔
      (∀ k : Fin Kd, varrho ≤ downlinkSINR N rho a etaCom gamma beta etaSen k) ∧
        kappa ≤ masr a etaCom gamma etaSen ∧
        (∀ m : Fin M, etaSen m ≤ 1 - a m) ∧ (∀ m : Fin M, 0 ≤ etaSen m) := Iff.rfl
/-- Auxiliary communication-interference-plus-noise term $\phi_k = \frac{1}{N} \sum_{m \in
\mathcal{M}} a_m \beta_{mk} \upsilon_m^2 + \frac{1}{\rho N^2}$. -/
noncomputable def phiAux {M Kd : ℕ} (N : ℕ) (rho : ℝ) (a : Fin M → ℝ)
    (beta : Fin M → Fin Kd → ℝ) (upsilon : Fin M → ℝ) (k : Fin Kd) : ℝ :=
  (1 / (N : ℝ)) * (∑ m : Fin M, a m * beta m k * (upsilon m) ^ 2) + 1 / (rho * (N : ℝ) ^ 2)
theorem phiAux_def {M Kd : ℕ} (N : ℕ) (rho : ℝ) (a : Fin M → ℝ)
    (beta : Fin M → Fin Kd → ℝ) (upsilon : Fin M → ℝ) (k : Fin Kd) :
    phiAux N rho a beta upsilon k =
      (1 / (N : ℝ)) * (∑ m : Fin M, a m * beta m k * (upsilon m) ^ 2) +
        1 / (rho * (N : ℝ) ^ 2) := by rfl
/-- Consistent ($N^2$-scaled) linear feasibility predicate for optimizing the sensing power
coefficients $\boldsymbol{\eta}^{\mathrm{Sen}}$ at target SINR $\varrho$. -/
def IsFeasibleP25 {M Kd : ℕ} (N : ℕ) (rho kappa : ℝ) (a : Fin M → ℝ)
    (gamma beta : Fin M → Fin Kd → ℝ) (theta : Fin M → Fin Kd → ℝ)
    (upsilon : Fin M → ℝ) (etaSen : Fin M → ℝ) (varrho : ℝ) : Prop :=
  (∀ k : Fin Kd, ((∑ m : Fin M, (1 - a m) * etaSen m * beta m k) +
    (N : ℝ) ^ 2 * phiAux N rho a beta upsilon k) /
    ((N : ℝ) * ∑ m : Fin M, a m * theta m k * gamma m k) ^ 2 ≤ 1 / varrho) ∧
  kappa * (∑ m : Fin M, a m * (upsilon m) ^ 2) ≤ ∑ m : Fin M, (1 - a m) * etaSen m ∧
  (∀ m : Fin M, etaSen m ≤ 1 - a m) ∧ (∀ m : Fin M, 0 ≤ etaSen m)
theorem isFeasibleP25_def {M Kd : ℕ} (N : ℕ) (rho kappa : ℝ) (a : Fin M → ℝ)
    (gamma beta : Fin M → Fin Kd → ℝ) (theta : Fin M → Fin Kd → ℝ)
    (upsilon : Fin M → ℝ) (etaSen : Fin M → ℝ) (varrho : ℝ) :
    IsFeasibleP25 N rho kappa a gamma beta theta upsilon etaSen varrho ↔
      (∀ k : Fin Kd, ((∑ m : Fin M, (1 - a m) * etaSen m * beta m k) +
        (N : ℝ) ^ 2 * phiAux N rho a beta upsilon k) /
        ((N : ℝ) * ∑ m : Fin M, a m * theta m k * gamma m k) ^ 2 ≤ 1 / varrho) ∧
      kappa * (∑ m : Fin M, a m * (upsilon m) ^ 2) ≤ ∑ m : Fin M, (1 - a m) * etaSen m ∧
      (∀ m : Fin M, etaSen m ≤ 1 - a m) ∧ (∀ m : Fin M, 0 ≤ etaSen m) := Iff.rfl
/-- Verbatim printed linear feasibility predicate for sensing power control without the $N^2$ factor
on $\phi_k$. -/
def IsFeasibleP25Verbatim {M Kd : ℕ} (N : ℕ) (rho kappa : ℝ) (a : Fin M → ℝ)
    (gamma beta : Fin M → Fin Kd → ℝ) (theta : Fin M → Fin Kd → ℝ)
    (upsilon : Fin M → ℝ) (etaSen : Fin M → ℝ) (varrho : ℝ) : Prop :=
  (∀ k : Fin Kd, ((∑ m : Fin M, (1 - a m) * etaSen m * beta m k) + phiAux N rho a beta upsilon k) /
    ((N : ℝ) * ∑ m : Fin M, a m * theta m k * gamma m k) ^ 2 ≤ 1 / varrho) ∧
  kappa * (∑ m : Fin M, a m * (upsilon m) ^ 2) ≤ ∑ m : Fin M, (1 - a m) * etaSen m ∧
  (∀ m : Fin M, etaSen m ≤ 1 - a m) ∧ (∀ m : Fin M, 0 ≤ etaSen m)
/-- For $N = 1$, `IsFeasibleP25Verbatim` and `IsFeasibleP25` coincide. -/
theorem isFeasibleP25Verbatim_iff_isFeasibleP25_of_N_eq_one {M Kd : ℕ} (rho kappa : ℝ)
    (a : Fin M → ℝ) (gamma beta : Fin M → Fin Kd → ℝ) (theta : Fin M → Fin Kd → ℝ)
    (upsilon : Fin M → ℝ) (etaSen : Fin M → ℝ) (varrho : ℝ) :
    IsFeasibleP25Verbatim 1 rho kappa a gamma beta theta upsilon etaSen varrho ↔
      IsFeasibleP25 1 rho kappa a gamma beta theta upsilon etaSen varrho := by
  simp [IsFeasibleP25Verbatim, IsFeasibleP25]
/-- Exact equivalence between `IsFeasibleP24` and `IsFeasibleP25` when $\theta_{mk} =
\sqrt{\eta_{mk}}$, $\upsilon_m^2 = \sum_{k'} a_m \eta_{mk'} \gamma_{mk'}$, and $\varrho > 0$. -/
theorem isFeasibleP24_iff_isFeasibleP25 {M Kd : ℕ} {N : ℕ} (hN : 0 < N)
    {rho : ℝ} (hRho : 0 < rho) {kappa : ℝ} {a : Fin M → ℝ} (ha : IsBinaryMode a)
    {etaCom gamma beta : Fin M → Fin Kd → ℝ} (hEtaCom : ∀ m k, 0 ≤ etaCom m k)
    (hGamma : ∀ m k, 0 ≤ gamma m k) (hBeta : ∀ m k, 0 ≤ beta m k)
    {theta : Fin M → Fin Kd → ℝ} (hTheta : ∀ m k, theta m k = Real.sqrt (etaCom m k))
    {upsilon : Fin M → ℝ}
    (hUps : ∀ m, (upsilon m) ^ 2 = ∑ k' : Fin Kd, a m * etaCom m k' * gamma m k')
    (hSigPos : ∀ k : Fin Kd, 0 < ∑ m : Fin M, a m * theta m k * gamma m k)
    (hCommDenomPos : 0 < ∑ m : Fin M, ∑ k : Fin Kd, a m * etaCom m k * gamma m k)
    {etaSen : Fin M → ℝ} {varrho : ℝ} (hVarrho : 0 < varrho) :
    IsFeasibleP24 N rho kappa a etaCom gamma beta etaSen varrho ↔
      IsFeasibleP25 N rho kappa a gamma beta theta upsilon etaSen varrho := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hNne : (N : ℝ) ≠ 0 := ne_of_gt hNpos; have hRhone : rho ≠ 0 := ne_of_gt hRho
  have hAmUps : (∑ m : Fin M, a m * (upsilon m) ^ 2) =
      ∑ m : Fin M, ∑ k : Fin Kd, a m * etaCom m k * gamma m k := by
    refine Finset.sum_congr rfl (fun m _ ↦ ?_); rw [hUps m, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k' _ ↦ ?_)
    calc a m * (a m * etaCom m k' * gamma m k')
        = (a m * a m) * etaCom m k' * gamma m k' := by ring
      _ = a m * etaCom m k' * gamma m k' := by rw [ha.mul_self_eq m]
  have hSinrIff : ∀ (hEtaSen : ∀ m, 0 ≤ etaSen m) (k : Fin Kd),
      varrho ≤ downlinkSINR N rho a etaCom gamma beta etaSen k ↔
        ((∑ m : Fin M, (1 - a m) * etaSen m * beta m k) +
          (N : ℝ) ^ 2 * phiAux N rho a beta upsilon k) /
          ((N : ℝ) * ∑ m : Fin M, a m * theta m k * gamma m k) ^ 2 ≤ 1 / varrho := by
    intro hEtaSen k; rw [downlinkSINR_def, phiAux_def]
    have hThetaSum : (∑ m : Fin M, a m * Real.sqrt (etaCom m k) * gamma m k) =
        ∑ m : Fin M, a m * theta m k * gamma m k :=
      Finset.sum_congr rfl (fun m _ ↦ by rw [hTheta m k])
    rw [hThetaSum]
    have hBetaUps : (∑ m : Fin M, a m * beta m k * (upsilon m) ^ 2) =
        ∑ m : Fin M, ∑ k' : Fin Kd, a m * etaCom m k' * gamma m k' * beta m k := by
      refine Finset.sum_congr rfl (fun m _ ↦ ?_); rw [hUps m, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun k' _ ↦ ?_)
      calc a m * beta m k * (a m * etaCom m k' * gamma m k')
          = (a m * a m) * etaCom m k' * gamma m k' * beta m k := by ring
        _ = a m * etaCom m k' * gamma m k' * beta m k := by rw [ha.mul_self_eq m]
    rw [hBetaUps]
    have hDenomPos := downlinkSINR_denom_pos N (le_of_lt hRho) ha hEtaCom hGamma hBeta hEtaSen k
    have hNSigSqPos : 0 < ((N : ℝ) * ∑ m : Fin M, a m * theta m k * gamma m k) ^ 2 :=
      sq_pos_of_pos (mul_pos hNpos (hSigPos k))
    rw [le_div_iff₀ hDenomPos, div_le_iff₀ hNSigSqPos, one_div_mul_eq_div varrho,
      le_div_iff₀ hVarrho]
    have hNumExpand :
        ((∑ m : Fin M, (1 - a m) * etaSen m * beta m k) + (N : ℝ) ^ 2 * ((1 / (N : ℝ)) *
          (∑ m : Fin M, ∑ k' : Fin Kd, a m * etaCom m k' * gamma m k' * beta m k) +
          1 / (rho * (N : ℝ) ^ 2))) * varrho =
        (varrho / rho) * (rho * (N : ℝ) *
          (∑ m : Fin M, ∑ k' : Fin Kd, a m * etaCom m k' * gamma m k' * beta m k) +
          rho * (∑ m : Fin M, (1 - a m) * etaSen m * beta m k) + 1) := by
      field_simp [hNne, hRhone]; ring
    rw [hNumExpand, div_mul_eq_mul_div, div_le_iff₀ hRho]
    have hRhsEq : ((N : ℝ) * ∑ m : Fin M, a m * theta m k * gamma m k) ^ 2 * rho =
        rho * (N : ℝ) ^ 2 * (∑ m : Fin M, a m * theta m k * gamma m k) ^ 2 := by ring
    rw [hRhsEq]
  constructor
  · rintro ⟨hSinr, hMasr, hSenLe, hSenNonneg⟩
    refine ⟨fun k ↦ (hSinrIff hSenNonneg k).mp (hSinr k), ?_, hSenLe, hSenNonneg⟩
    rw [hAmUps, ← masr_ge_iff a etaCom gamma etaSen kappa hCommDenomPos]; exact hMasr
  · rintro ⟨hLin, hMasrLin, hSenLe, hSenNonneg⟩
    refine ⟨fun k ↦ (hSinrIff hSenNonneg k).mpr (hLin k), ?_, hSenLe, hSenNonneg⟩
    rw [masr_ge_iff a etaCom gamma etaSen kappa hCommDenomPos, ← hAmUps]; exact hMasrLin
/-- Counterexample for `IsFeasibleP25Verbatim` when $N = 3 > 1$: at $\varrho = 1$,
`IsFeasibleP25Verbatim` holds ($\frac{1 + 2/9}{3/2} = \frac{22}{27} \le 1$) whereas the true SINR is
$\frac{1}{2} < 1$, so neither `IsFeasibleP24` nor `IsFeasibleP25` holds. -/
theorem p25Verbatim_not_equiv_p24_counterexample :
    let a : Fin 2 → ℝ := ![1, 0]; let etaSen : Fin 2 → ℝ := ![0, 1]
    let gamma : Fin 2 → Fin 1 → ℝ := fun _ _ ↦ mmseVar 1 1 1
    let beta : Fin 2 → Fin 1 → ℝ := fun _ _ ↦ 1
    let etaCom : Fin 2 → Fin 1 → ℝ := fun m _ ↦ if m = 0 then (2 : ℝ) / 3 else 0
    let theta : Fin 2 → Fin 1 → ℝ := fun m k ↦ Real.sqrt (etaCom m k)
    let upsilon : Fin 2 → ℝ := fun m ↦ if m = 0 then Real.sqrt (1 / 3) else 0
    IsFeasibleP25Verbatim 3 1 3 a gamma beta theta upsilon etaSen 1 ∧
      ¬ IsFeasibleP24 3 1 3 a etaCom gamma beta etaSen 1 ∧
      ¬ IsFeasibleP25 3 1 3 a gamma beta theta upsilon etaSen 1 := by
  intro a etaSen gamma beta etaCom theta upsilon
  have hGammaVal : mmseVar 1 1 1 = (1 : ℝ) / 2 := by rw [mmseVar_def]; norm_num
  have hDenomSq : (((3 : ℕ) : ℝ) * ∑ m : Fin 2, a m * theta m 0 * gamma m 0) ^ 2 = (3 : ℝ) / 2 := by
    rw [Fin.sum_univ_two]
    simp only [a, theta, etaCom, gamma, hGammaVal, Matrix.cons_val_zero, Matrix.cons_val_one,
      ↓reduceIte, one_ne_zero, Nat.cast_ofNat]
    have h1 : (3 : ℝ) * (1 * Real.sqrt (2 / 3) * (1 / 2) + 0 * Real.sqrt 0 * (1 / 2)) =
        (3 / 2) * Real.sqrt (2 / 3) := by ring
    rw [h1, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hPhiVal : phiAux 3 1 a beta upsilon 0 = (2 : ℝ) / 9 := by
    rw [phiAux_def, Fin.sum_univ_two]
    simp only [a, beta, upsilon, Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte, one_ne_zero]
    rw [Real.sq_sqrt (by norm_num)]; norm_num
  have hVerb : IsFeasibleP25Verbatim 3 1 3 a gamma beta theta upsilon etaSen 1 := by
    refine ⟨?_, ?_, fun m ↦ by fin_cases m <;> simp [a, etaSen],
      fun m ↦ by fin_cases m <;> simp [etaSen]⟩
    · intro k; fin_cases k
      change ((∑ m : Fin 2, (1 - a m) * etaSen m * beta m 0) + phiAux 3 1 a beta upsilon 0) /
        (((3 : ℕ) : ℝ) * ∑ m : Fin 2, a m * theta m 0 * gamma m 0) ^ 2 ≤ 1 / 1
      rw [hDenomSq, hPhiVal, Fin.sum_univ_two]; simp [a, etaSen, beta]; norm_num
    · rw [Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [a, upsilon, etaSen, Matrix.cons_val_zero, Matrix.cons_val_one,
        ↓reduceIte, one_ne_zero]
      rw [Real.sq_sqrt (by norm_num)]; norm_num
  have hNotP24 : ¬ IsFeasibleP24 3 1 3 a etaCom gamma beta etaSen 1 := by
    rintro ⟨hSinr, _⟩; have h0 := hSinr 0
    rw [downlinkSINR_def, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two,
      Fin.sum_univ_one, Fin.sum_univ_one] at h0
    simp only [a, etaCom, gamma, beta, etaSen, hGammaVal, Matrix.cons_val_zero,
      Matrix.cons_val_one, ↓reduceIte, one_ne_zero] at h0
    have hSqrtSq :
        (1 * Real.sqrt (2 / 3) * (1 / 2) + 0 * Real.sqrt 0 * (1 / 2)) ^ 2 = (1 : ℝ) / 6 := by
      have h1 : 1 * Real.sqrt (2 / 3) * (1 / 2) + 0 * Real.sqrt 0 * (1 / 2) =
          Real.sqrt (2 / 3) / 2 := by ring
      rw [h1, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    rw [hSqrtSq] at h0; norm_num at h0
  have hNotP25 : ¬ IsFeasibleP25 3 1 3 a gamma beta theta upsilon etaSen 1 := by
    rintro ⟨hLin, _⟩; have h0 := hLin 0
    rw [hDenomSq, hPhiVal, Fin.sum_univ_two] at h0
    simp only [a, etaSen, beta, Matrix.cons_val_zero, Matrix.cons_val_one] at h0; norm_num at h0
  exact ⟨hVerb, hNotP24, hNotP25⟩
/-- The set of sensing power vectors $\boldsymbol{\eta}^{\mathrm{Sen}} \in \mathbb{R}^M$ satisfying
`IsFeasibleP25` at fixed threshold $\varrho$ is convex. -/
theorem convex_isFeasibleP25_set {M Kd : ℕ} (N : ℕ) (rho kappa : ℝ) (a : Fin M → ℝ)
    (gamma beta : Fin M → Fin Kd → ℝ) (theta : Fin M → Fin Kd → ℝ)
    (upsilon : Fin M → ℝ) (varrho : ℝ) :
    Convex ℝ {etaSen : Fin M → ℝ |
      IsFeasibleP25 N rho kappa a gamma beta theta upsilon etaSen varrho} := by
  intro x hx y hy u v hu hv huv
  rcases hx with ⟨hLinX, hMasrX, hUpX, hNonnegX⟩; rcases hy with ⟨hLinY, hMasrY, hUpY, hNonnegY⟩
  have hCombSum : ∀ (f : Fin M → ℝ), (∑ m : Fin M, (1 - a m) * ((u • x + v • y) m) * f m) =
      u * (∑ m : Fin M, (1 - a m) * x m * f m) + v * (∑ m : Fin M, (1 - a m) * y m * f m) := by
    intro f; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun _ _ ↦ by ring)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k
    have hPhiSplit : (N : ℝ) ^ 2 * phiAux N rho a beta upsilon k =
        (u + v) * ((N : ℝ) ^ 2 * phiAux N rho a beta upsilon k) := by rw [huv, one_mul]
    have hLhsEq :
        ((∑ m : Fin M, (1 - a m) * ((u • x + v • y) m) * beta m k) +
          (N : ℝ) ^ 2 * phiAux N rho a beta upsilon k) /
          ((N : ℝ) * ∑ m : Fin M, a m * theta m k * gamma m k) ^ 2 =
        u * (((∑ m : Fin M, (1 - a m) * x m * beta m k) +
          (N : ℝ) ^ 2 * phiAux N rho a beta upsilon k) /
          ((N : ℝ) * ∑ m : Fin M, a m * theta m k * gamma m k) ^ 2) +
        v * (((∑ m : Fin M, (1 - a m) * y m * beta m k) +
          (N : ℝ) ^ 2 * phiAux N rho a beta upsilon k) /
          ((N : ℝ) * ∑ m : Fin M, a m * theta m k * gamma m k) ^ 2) := by
      rw [hCombSum (fun m ↦ beta m k)]; nth_rw 1 [hPhiSplit]; ring
    rw [hLhsEq]
    have hRhs : (u + v) * (1 / varrho) = 1 / varrho := by rw [huv, one_mul]
    linarith [mul_le_mul_of_nonneg_left (hLinX k) hu, mul_le_mul_of_nonneg_left (hLinY k) hv]
  · have hMasrComb := hCombSum (fun _ ↦ 1); simp only [mul_one] at hMasrComb; rw [hMasrComb]
    have hLhs : (u + v) * (kappa * (∑ m : Fin M, a m * (upsilon m) ^ 2)) =
        kappa * (∑ m : Fin M, a m * (upsilon m) ^ 2) := by rw [huv, one_mul]
    linarith [mul_le_mul_of_nonneg_left hMasrX hu, mul_le_mul_of_nonneg_left hMasrY hv]
  · intro m; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hRhs : (u + v) * (1 - a m) = 1 - a m := by rw [huv, one_mul]
    linarith [mul_le_mul_of_nonneg_left (hUpX m) hu, mul_le_mul_of_nonneg_left (hUpY m) hv]
  · intro m; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg hu (hNonnegX m)) (mul_nonneg hv (hNonnegY m))
/-- Each alternating optimization (AO) iteration preserves joint feasibility for `IsFeasibleP1`. -/
theorem ao_step_preserves_feasibility {M Kd : ℕ} {N : ℕ} {rho kappa : ℝ}
    {a : Fin M → ℝ} (ha : IsBinaryMode a) {gamma beta : Fin M → Fin Kd → ℝ}
    {etaComOld etaComNew : Fin M → Fin Kd → ℝ} {etaSenOld etaSenNew : Fin M → ℝ} {t varrho : ℝ}
    (_hInit : IsFeasibleP1 N kappa a etaComOld gamma etaSenOld)
    (hStep1 : IsFeasibleP21 N rho kappa a gamma beta etaSenOld etaComNew t)
    (hStep2 : IsFeasibleP24 N rho kappa a etaComNew gamma beta etaSenNew varrho) :
    IsFeasibleP1 N kappa a etaComNew gamma etaSenNew :=
  ⟨hStep2.2.1, hStep1.2.2.1, hStep2.2.2.1, ha, hStep1.2.2.2, hStep2.2.2.2⟩
/-- Monotone objective improvement of `minUserSINR` across each AO iteration. -/
theorem ao_step_minUserSINR_mono {M Kd : ℕ} [NeZero Kd] {N : ℕ} {rho kappa : ℝ}
    {a : Fin M → ℝ} {gamma beta : Fin M → Fin Kd → ℝ}
    {etaComOld etaComNew : Fin M → Fin Kd → ℝ} {etaSenOld etaSenNew : Fin M → ℝ} {t varrho : ℝ}
    (hStep1 : IsFeasibleP21 N rho kappa a gamma beta etaSenOld etaComNew t)
    (hStep1Improve : minUserSINR N rho a etaComOld gamma beta etaSenOld ≤ t)
    (hStep2 : IsFeasibleP24 N rho kappa a etaComNew gamma beta etaSenNew varrho)
    (hStep2Improve : t ≤ varrho) :
    minUserSINR N rho a etaComOld gamma beta etaSenOld ≤
      minUserSINR N rho a etaComNew gamma beta etaSenNew := by
  have h1 := (le_minUserSINR_iff N rho a etaComNew gamma beta etaSenOld t).mpr hStep1.1
  have h2 := (le_minUserSINR_iff N rho a etaComNew gamma beta etaSenNew varrho).mpr hStep2.1
  linarith

/-! ### Section III-C: Complexity Analysis Counts -/

/-- Number of scalar optimization variables $n_{v_1} = M K_d$ in the SOCP sub-problem. -/
def socpVarCount (M Kd : ℕ) : ℕ := M * Kd
/-- Number of second-order cone constraints $n_{c_1} = K_d$ in the SOCP sub-problem. -/
def socpConstraintCount (Kd : ℕ) : ℕ := Kd
/-- Number of scalar optimization variables $n_{v_2} = M$ in the sensing-AP LP sub-problem. -/
def lpVarCount (M : ℕ) : ℕ := M
/-- Number of linear inequality constraints $n_{c_2} = M + K_d + 1$ in the sensing-AP LP. -/
def lpConstraintCount (M Kd : ℕ) : ℕ := M + Kd + 1
theorem socpVarCount_pos {M Kd : ℕ} (hM : 0 < M) (hKd : 0 < Kd) : 0 < socpVarCount M Kd :=
  Nat.mul_pos hM hKd
theorem lpConstraintCount_pos (M Kd : ℕ) : 0 < lpConstraintCount M Kd := Nat.succ_pos (M + Kd)
/-- Per-step interior-point work factor $n_{v_1}^2 n_{c_1} = M^2 K_d^3$ for the SOCP. -/
theorem socp_per_step_work_eq (M Kd : ℕ) :
    (socpVarCount M Kd) ^ 2 * socpConstraintCount Kd = M ^ 2 * Kd ^ 3 := by
  unfold socpVarCount socpConstraintCount; ring

/-! ### Section IV: Three-Slope Path-Loss Model and NPC vs. OPC Benchmarks (Figures 2 & 3) -/

/-- Three-slope path-loss model $\mathrm{PL}_{mk}$ (in dB) with breakpoint distances $d_0 < d_1$. -/
noncomputable def threeSlopePathLossDb (L d0 d1 dMk : ℝ) : ℝ :=
  if d1 < dMk then -L - 35 * Real.logb 10 dMk
  else if d0 < dMk then -L - 15 * Real.logb 10 d1 - 20 * Real.logb 10 dMk
  else -L - 15 * Real.logb 10 d1 - 20 * Real.logb 10 d0
theorem threeSlopePathLossDb_def (L d0 d1 dMk : ℝ) :
    threeSlopePathLossDb L d0 d1 dMk =
      if d1 < dMk then -L - 35 * Real.logb 10 dMk
      else if d0 < dMk then -L - 15 * Real.logb 10 d1 - 20 * Real.logb 10 dMk
      else -L - 15 * Real.logb 10 d1 - 20 * Real.logb 10 d0 := by rfl
/-- Continuity of `threeSlopePathLossDb` at the inner breakpoint $d_{mk} = d_0$ ($d_0 \le d_1$). -/
theorem threeSlopePathLossDb_continuous_at_d0 (L d0 d1 : ℝ) (hd : d0 ≤ d1) :
    threeSlopePathLossDb L d0 d1 d0 = -L - 15 * Real.logb 10 d1 - 20 * Real.logb 10 d0 := by
  unfold threeSlopePathLossDb; have hNotGt : ¬ (d1 < d0) := not_lt.mpr hd; simp [hNotGt]
/-- Continuity of `threeSlopePathLossDb` at the outer breakpoint $d_{mk} = d_1$ ($d_0 < d_1$). -/
theorem threeSlopePathLossDb_continuous_at_d1 (L d0 d1 : ℝ) (hd : d0 < d1) :
    threeSlopePathLossDb L d0 d1 d1 = -L - 35 * Real.logb 10 d1 := by
  unfold threeSlopePathLossDb; simp only [lt_irrefl d1, ↓reduceIte, hd]; ring
/-- The three-slope path-loss model (in dB) is antitone in distance $d_{mk}$ for $0 < d_0 < d_1$. -/
theorem threeSlopePathLossDb_antitone (L : ℝ) {d0 d1 : ℝ} (hd0 : 0 < d0) (hd01 : d0 < d1)
    {x y : ℝ} (hxy : x ≤ y) :
    threeSlopePathLossDb L d0 d1 y ≤ threeSlopePathLossDb L d0 d1 x := by
  unfold threeSlopePathLossDb; have h10 : (1 : ℝ) < 10 := by norm_num
  have hLogMono : ∀ {a b : ℝ}, 0 < a → a ≤ b → Real.logb 10 a ≤ Real.logb 10 b := by
    intro a b ha hab; unfold Real.logb
    exact div_le_div_of_nonneg_right (Real.log_le_log ha hab) (le_of_lt (Real.log_pos h10))
  split_ifs with hy1 hx1 hx0 hy0 hx1' hx0' hy0'
  · linarith [hLogMono (lt_trans (lt_trans hd0 hd01) hx1) hxy]
  · linarith [hLogMono (lt_trans hd0 hd01) (le_of_lt hy1),
      hLogMono (lt_trans hd0 hx0) (le_of_not_gt hx1)]
  · linarith [hLogMono (lt_trans hd0 hd01) (le_of_lt hy1), hLogMono hd0 (le_of_lt hd01)]
  · exfalso; linarith
  · linarith [hLogMono (lt_trans hd0 hx0') hxy]
  · linarith [hLogMono hd0 (le_of_lt hy0)]
  · exfalso; linarith
  · exfalso; linarith
  · exact le_rfl
/-- Large-scale fading coefficient $\beta_{mk} = 10^{(\mathrm{PL}_{mk} + \sigma_{\mathrm{sh}}
z_{mk}) / 10}$. -/
noncomputable def largeScaleFading (L d0 d1 dMk sigmaSh zMk : ℝ) : ℝ :=
  (10 : ℝ) ^ ((threeSlopePathLossDb L d0 d1 dMk + sigmaSh * zMk) / 10)
theorem largeScaleFading_pos (L d0 d1 dMk sigmaSh zMk : ℝ) :
    0 < largeScaleFading L d0 d1 dMk sigmaSh zMk := Real.rpow_pos_of_pos (by norm_num) _
/-- No Power Control (NPC) benchmark communication power $\eta_{mk}^{\mathrm{NPC}} =
\big(N \sum_{k' \in \mathcal{K}_d} \gamma_{mk'}\big)^{-1}$. -/
noncomputable def npcEtaCom {M Kd : ℕ} (N : ℕ) (gamma : Fin M → Fin Kd → ℝ)
    (m : Fin M) (_k : Fin Kd) : ℝ := (1 : ℝ) / ((N : ℝ) * ∑ k' : Fin Kd, gamma m k')
theorem npcEtaCom_def {M Kd : ℕ} (N : ℕ) (gamma : Fin M → Fin Kd → ℝ) (m : Fin M) (k : Fin Kd) :
    npcEtaCom N gamma m k = (1 : ℝ) / ((N : ℝ) * ∑ k' : Fin Kd, gamma m k') := by rfl
/-- No Power Control (NPC) benchmark sensing power coefficient $\eta_m^{\mathrm{NPC}} = 1$. -/
def npcEtaSen {M : ℕ} (_m : Fin M) : ℝ := 1
theorem npcEtaSen_def {M : ℕ} (m : Fin M) : npcEtaSen m = 1 := by rfl
/-- Mode-masked NPC sensing power $\tilde{\eta}_m^{\mathrm{NPC}} = 1 - a_m$. -/
def npcFeasibleEtaSen {M : ℕ} (a : Fin M → ℝ) (m : Fin M) : ℝ := 1 - a m
theorem npcEtaCom_nonneg {M Kd : ℕ} (N : ℕ) {gamma : Fin M → Fin Kd → ℝ}
    (hGamma : ∀ m k, 0 ≤ gamma m k) (m : Fin M) (k : Fin Kd) : 0 ≤ npcEtaCom N gamma m k :=
  one_div_nonneg.mpr (mul_nonneg (Nat.cast_nonneg N) (Finset.sum_nonneg (fun k' _ ↦ hGamma m k')))
/-- Under NPC, every AP $m$ with $\sum_{k'} \gamma_{mk'} > 0$ satisfies $\sum_k
\eta_{mk}^{\mathrm{NPC}} \gamma_{mk} = 1/N$. -/
theorem npcEtaCom_sum_gamma_eq {M Kd : ℕ} {N : ℕ} (hN : 0 < N)
    {gamma : Fin M → Fin Kd → ℝ} {m : Fin M} (hGammaSum : 0 < ∑ k' : Fin Kd, gamma m k') :
    (∑ k : Fin Kd, npcEtaCom N gamma m k * gamma m k) = 1 / (N : ℝ) := by
  unfold npcEtaCom; rw [← Finset.mul_sum]
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  have hSumNe : (∑ k' : Fin Kd, gamma m k') ≠ 0 := ne_of_gt hGammaSum
  field_simp [hNne, hSumNe]
/-- Under $a_m \in \{0, 1\}$, `npcFeasibleEtaSen a` and `npcEtaSen` yield identical MASR and
downlink SINR. -/
theorem masr_npcFeasibleEtaSen_eq {M Kd : ℕ} {a : Fin M → ℝ} (ha : IsBinaryMode a)
    (etaCom gamma : Fin M → Fin Kd → ℝ) :
    masr a etaCom gamma (npcFeasibleEtaSen a) = masr a etaCom gamma npcEtaSen := by
  rw [masr_def, masr_def]; unfold npcFeasibleEtaSen npcEtaSen; congr 1
  refine Finset.sum_congr rfl (fun m _ ↦ ?_); rw [ha.one_sub_mul_self_eq m, mul_one]
theorem downlinkSINR_npcFeasibleEtaSen_eq {M Kd : ℕ} (N : ℕ) (rho : ℝ)
    {a : Fin M → ℝ} (ha : IsBinaryMode a) (etaCom gamma beta : Fin M → Fin Kd → ℝ) (k : Fin Kd) :
    downlinkSINR N rho a etaCom gamma beta (npcFeasibleEtaSen a) k =
      downlinkSINR N rho a etaCom gamma beta npcEtaSen k := by
  have hSum : (∑ m : Fin M, (1 - a m) * npcFeasibleEtaSen a m * beta m k) =
      ∑ m : Fin M, (1 - a m) * npcEtaSen m * beta m k := by
    unfold npcFeasibleEtaSen npcEtaSen; refine Finset.sum_congr rfl (fun m _ ↦ ?_)
    rw [ha.one_sub_mul_self_eq m, mul_one]
  rw [downlinkSINR_def, downlinkSINR_def, hSum]
/-- Closed-form NPC MASR: $\mathrm{MASR}^{\mathrm{NPC}}(\mathbf{a}) = \frac{N \cdot
|\mathcal{A}_{\mathrm{Sen}}|}{|\mathcal{A}_{\mathrm{Com}}|}$. -/
theorem masr_npc_eq {M Kd : ℕ} {N : ℕ} (hN : 0 < N) {a : Fin M → ℝ} (ha : IsBinaryMode a)
    {gamma : Fin M → Fin Kd → ℝ} (hGammaSum : ∀ m : Fin M, 0 < ∑ k' : Fin Kd, gamma m k') :
    masr a (npcEtaCom N gamma) gamma npcEtaSen =
      (N : ℝ) * ((sApSet a).card : ℝ) / ((cApSet a).card : ℝ) := by
  rw [masr_eq_sApSet_div_cApSet ha]
  have hNum : (∑ m ∈ sApSet a, npcEtaSen m) = ((sApSet a).card : ℝ) := by simp [npcEtaSen]
  have hDenom : (∑ m ∈ cApSet a, ∑ k : Fin Kd, npcEtaCom N gamma m k * gamma m k) =
      ((cApSet a).card : ℝ) * (1 / (N : ℝ)) := by
    simp_rw [npcEtaCom_sum_gamma_eq hN (hGammaSum _), Finset.sum_const, nsmul_eq_mul]
  rw [hNum, hDenom]; have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  field_simp [hNne]
/-- Exact NPC C-AP capacity bound: $\mathrm{MASR}^{\mathrm{NPC}}(\mathbf{a}) \ge \kappa \iff
(N + \kappa) |\mathcal{A}_{\mathrm{Com}}| \le N M$ whenever $|\mathcal{A}_{\mathrm{Com}}| > 0$. -/
theorem masr_npc_ge_iff_card_cApSet_le {M Kd : ℕ} {N : ℕ} (hN : 0 < N)
    {a : Fin M → ℝ} (ha : IsBinaryMode a)
    {gamma : Fin M → Fin Kd → ℝ} (hGammaSum : ∀ m : Fin M, 0 < ∑ k' : Fin Kd, gamma m k')
    (hCApPos : 0 < (cApSet a).card) (kappa : ℝ) :
    kappa ≤ masr a (npcEtaCom N gamma) gamma npcEtaSen ↔
      ((N : ℝ) + kappa) * ((cApSet a).card : ℝ) ≤ (N : ℝ) * (M : ℝ) := by
  rw [masr_npc_eq hN ha hGammaSum, le_div_iff₀ (Nat.cast_pos.mpr hCApPos)]
  have hSumCards : ((cApSet a).card : ℝ) + ((sApSet a).card : ℝ) = (M : ℝ) := by
    exact_mod_cast card_cApSet_add_card_sApSet ha
  have hSApEq : ((sApSet a).card : ℝ) = (M : ℝ) - ((cApSet a).card : ℝ) := by linarith
  rw [hSApEq]; constructor <;> intro h <;> linarith
/-- For $M = 80, N = 3, K_d = 5$ at $\kappa = 10$, NPC supports at most
$|\mathcal{A}_{\mathrm{Com}}| \le 18$ communication APs. -/
theorem fig2_max_cAps_kappa_10 {a : Fin 80 → ℝ} (ha : IsBinaryMode a)
    {gamma : Fin 80 → Fin 5 → ℝ} (hGammaSum : ∀ m : Fin 80, 0 < ∑ k' : Fin 5, gamma m k')
    (hCApPos : 0 < (cApSet a).card) :
    (10 : ℝ) ≤ masr a (npcEtaCom 3 gamma) gamma npcEtaSen ↔ (cApSet a).card ≤ 18 := by
  rw [masr_npc_ge_iff_card_cApSet_le (by decide) ha hGammaSum hCApPos 10]; norm_num
  constructor <;> intro h
  · have hNat : 13 * (cApSet a).card ≤ 240 := by exact_mod_cast h
    omega
  · have hNat : 13 * (cApSet a).card ≤ 240 := by omega
    exact_mod_cast hNat
/-- For $M = 80, N = 3, K_d = 5$ at $\kappa = 15$, NPC supports at most
$|\mathcal{A}_{\mathrm{Com}}| \le 13$ communication APs. -/
theorem fig2_max_cAps_kappa_15 {a : Fin 80 → ℝ} (ha : IsBinaryMode a)
    {gamma : Fin 80 → Fin 5 → ℝ} (hGammaSum : ∀ m : Fin 80, 0 < ∑ k' : Fin 5, gamma m k')
    (hCApPos : 0 < (cApSet a).card) :
    (15 : ℝ) ≤ masr a (npcEtaCom 3 gamma) gamma npcEtaSen ↔ (cApSet a).card ≤ 13 := by
  rw [masr_npc_ge_iff_card_cApSet_le (by decide) ha hGammaSum hCApPos 15]; norm_num
  constructor <;> intro h
  · have hNat : 18 * (cApSet a).card ≤ 240 := by exact_mod_cast h
    omega
  · have hNat : 18 * (cApSet a).card ≤ 240 := by omega
    exact_mod_cast hNat
/-- At fixed total antennas $N M = 240$ and $\kappa = 10$, maximum NPC communication antennas
$N |\mathcal{A}_{\mathrm{Com}}|$ increase from $54$ ($N = 3$) to $90$ ($N = 6$) and $120$
($N = 12$). -/
theorem fig3_max_cAps_comparison :
    (Nat.floor ((3 * 80 : ℝ) / (3 + 10)) = 18 ∧ 3 * 18 = 54) ∧
    (Nat.floor ((6 * 40 : ℝ) / (6 + 10)) = 15 ∧ 6 * 15 = 90) ∧
    (Nat.floor ((12 * 20 : ℝ) / (12 + 10)) = 10 ∧ 12 * 10 = 120) := by
  refine ⟨⟨?_, rfl⟩, ⟨?_, rfl⟩, ⟨?_, rfl⟩⟩ <;>
  · rw [Nat.floor_eq_iff (by norm_num)]; norm_num
/-- Whenever $\mathrm{MASR}^{\mathrm{NPC}}(\mathbf{a}) \ge \kappa$, the mode-masked NPC allocation
satisfies `IsFeasibleP1`. -/
theorem isFeasibleP1_npc {M Kd : ℕ} {N : ℕ} (hN : 0 < N) {kappa : ℝ}
    {a : Fin M → ℝ} (ha : IsBinaryMode a) {gamma : Fin M → Fin Kd → ℝ}
    (hGamma : ∀ m k, 0 ≤ gamma m k) (hGammaSum : ∀ m : Fin M, 0 < ∑ k' : Fin Kd, gamma m k')
    (hMasr : kappa ≤ masr a (npcEtaCom N gamma) gamma npcEtaSen) :
    IsFeasibleP1 N kappa a (npcEtaCom N gamma) gamma (npcFeasibleEtaSen a) := by
  refine ⟨?_, ?_, fun _ ↦ le_rfl, ha, npcEtaCom_nonneg N hGamma, fun m ↦ ha.one_sub_nonneg m⟩
  · rw [masr_npcFeasibleEtaSen_eq ha]; exact hMasr
  · intro m; rw [npcEtaCom_sum_gamma_eq hN (hGammaSum m)]
    have hInv : (0 : ℝ) ≤ 1 / (N : ℝ) := one_div_nonneg.mpr (Nat.cast_nonneg N)
    nlinarith [ha.le_one m]
/-- Optimal Power Control (OPC) dominates No Power Control (NPC) on `minUserSINR` whenever NPC is
feasible. -/
theorem npc_minUserSINR_le_opc {M Kd : ℕ} [NeZero Kd] {N : ℕ} (hN : 0 < N)
    {rho kappa : ℝ} {a : Fin M → ℝ} (ha : IsBinaryMode a)
    {gamma beta : Fin M → Fin Kd → ℝ} (hGamma : ∀ m k, 0 ≤ gamma m k)
    (hGammaSum : ∀ m : Fin M, 0 < ∑ k' : Fin Kd, gamma m k')
    (hMasr : kappa ≤ masr a (npcEtaCom N gamma) gamma npcEtaSen)
    {etaComOpt : Fin M → Fin Kd → ℝ} {etaSenOpt : Fin M → ℝ}
    (hOpt : ∀ etaCom etaSen, IsFeasibleP1 N kappa a etaCom gamma etaSen →
      minUserSINR N rho a etaCom gamma beta etaSen ≤
        minUserSINR N rho a etaComOpt gamma beta etaSenOpt) :
    minUserSINR N rho a (npcEtaCom N gamma) gamma beta npcEtaSen ≤
      minUserSINR N rho a etaComOpt gamma beta etaSenOpt := by
  have hFeas := isFeasibleP1_npc hN ha hGamma hGammaSum hMasr
  have hEq : minUserSINR N rho a (npcEtaCom N gamma) gamma beta (npcFeasibleEtaSen a) =
      minUserSINR N rho a (npcEtaCom N gamma) gamma beta npcEtaSen := by
    unfold minUserSINR; congr 1; ext k
    exact downlinkSINR_npcFeasibleEtaSen_eq N rho ha (npcEtaCom N gamma) gamma beta k
  rw [← hEq]; exact hOpt (npcEtaCom N gamma) (npcFeasibleEtaSen a) hFeas

/-! ### Concrete Intended-Domain Joint Non-Vacuity ($M = 80, N = 3, K_d = 5$) -/

/-- Mode assignment on $M = 80$ APs with $18$ C-APs ($m < 18$) and $62$ S-APs ($18 \le m < 80$). -/
def benchmarkMode80 (m : Fin 80) : ℝ := if m.val < 18 then 1 else 0
theorem isBinaryMode_benchmarkMode80 : IsBinaryMode benchmarkMode80 := by
  rw [isBinaryMode_def]; intro m; unfold benchmarkMode80; split_ifs
  · right; rfl
  · left; rfl
theorem card_cApSet_benchmarkMode80 : (cApSet benchmarkMode80).card = 18 := by
  classical
  have hEq : cApSet benchmarkMode80 = Finset.univ.filter (fun m : Fin 80 ↦ m.val < 18) := by
    ext m; simp [mem_cApSet_iff, benchmarkMode80]
  rw [hEq]; decide
theorem card_sApSet_benchmarkMode80 : (sApSet benchmarkMode80).card = 62 := by
  have hSum := card_cApSet_add_card_sApSet isBinaryMode_benchmarkMode80
  rw [card_cApSet_benchmarkMode80] at hSum; omega
/-- Concrete intended-domain joint non-vacuity on the $M = 80, N = 3, K_d = 5$ cell-free massive
MIMO ISAC network ($\tau = 200, \tau_t = 5, \rho = 10^{11}, \rho_t = 2.5 \times 10^{10},
\kappa = 10$): simultaneously satisfies `IsFeasibleP1`, `IsFeasibleP21`, `IsFeasibleP22`, the
second-order cone constraint, `IsFeasibleP24`, and `IsFeasibleP25` with $\mathrm{MASR} = 31/3 > 10$,
strictly positive `minUserSINR`, and strictly positive `minUserSE`. -/
theorem intended_domain_joint_nonvacuity :
    let M := 80; let Kd := 5; let N := 3; let tau : ℝ := 200; let tauT : ℝ := 5; let kappa : ℝ := 10
    let rho : ℝ := (10 : ℝ) ^ 11; let rhoT : ℝ := 2.5 * (10 : ℝ) ^ 10
    let beta : Fin M → Fin Kd → ℝ := fun _ _ ↦ 1
    let gamma : Fin M → Fin Kd → ℝ := fun m k ↦ mmseVar tauT rhoT (beta m k)
    let a : Fin M → ℝ := benchmarkMode80; let etaCom : Fin M → Fin Kd → ℝ := npcEtaCom N gamma
    let etaSen : Fin M → ℝ := npcFeasibleEtaSen a
    let theta : Fin M → Fin Kd → ℝ := fun m k ↦ Real.sqrt (etaCom m k)
    let upsilon : Fin M → ℝ := fun m ↦ Real.sqrt (∑ k' : Fin Kd, a m * etaCom m k' * gamma m k')
    let t : ℝ := minUserSINR N rho a etaCom gamma beta etaSen
    IsFeasibleP1 N kappa a etaCom gamma etaSen ∧ masr a etaCom gamma etaSen = (31 : ℝ) / 3 ∧
      0 < t ∧ 0 < minUserSE N tau tauT rho a etaCom gamma beta etaSen ∧
      IsFeasibleP21 N rho kappa a gamma beta etaSen etaCom t ∧
      IsFeasibleP22 N rho kappa a gamma beta etaSen theta upsilon t ∧
      (∀ k : Fin Kd, socVecNorm N rho a beta etaSen upsilon k ≤
        (1 / Real.sqrt t) * (∑ m : Fin M, a m * theta m k * gamma m k)) ∧
      IsFeasibleP24 N rho kappa a etaCom gamma beta etaSen t ∧
      IsFeasibleP25 N rho kappa a gamma beta theta upsilon etaSen t := by
  intro M Kd N tau tauT kappa rho rhoT beta gamma a etaCom etaSen theta upsilon t
  have ha : IsBinaryMode a := isBinaryMode_benchmarkMode80
  have hGammaPos : ∀ m k, 0 < gamma m k :=
    fun _ _ ↦ mmseVar_pos (by norm_num) (by norm_num) (by norm_num)
  have hGammaNonneg : ∀ m k, 0 ≤ gamma m k := fun m k ↦ le_of_lt (hGammaPos m k)
  have hBetaNonneg : ∀ m k, 0 ≤ beta m k := fun _ _ ↦ by norm_num
  have hGammaSumPos : ∀ m : Fin M, 0 < ∑ k' : Fin Kd, gamma m k' :=
    fun m ↦ Finset.sum_pos (fun k _ ↦ hGammaPos m k) Finset.univ_nonempty
  have hMasrVal : masr a etaCom gamma etaSen = (31 : ℝ) / 3 := by
    rw [masr_npcFeasibleEtaSen_eq ha, masr_npc_eq (by decide) ha hGammaSumPos,
      card_sApSet_benchmarkMode80, card_cApSet_benchmarkMode80]; norm_num
  have hMasrGe : kappa ≤ masr a etaCom gamma npcEtaSen := by
    rw [← masr_npcFeasibleEtaSen_eq ha, hMasrVal]; norm_num [kappa]
  have hP1 := isFeasibleP1_npc (by decide) ha hGammaNonneg hGammaSumPos hMasrGe
  have hEtaPos : ∀ m k, 0 < etaCom m k :=
    fun m _ ↦ one_div_pos.mpr (mul_pos (by norm_num) (hGammaSumPos m))
  have ha0 : a 0 = 1 := by simp [a, benchmarkMode80]
  have hSigPos : ∀ k : Fin Kd, 0 < ∑ m : Fin M, a m * theta m k * gamma m k := by
    intro k
    have hm0Pos : 0 < a 0 * theta 0 k * gamma 0 k := by
      rw [ha0, one_mul]; exact mul_pos (Real.sqrt_pos.mpr (hEtaPos 0 k)) (hGammaPos 0 k)
    exact lt_of_lt_of_le hm0Pos (Finset.single_le_sum (f := fun m ↦ a m * theta m k * gamma m k)
      (fun m _ ↦ mul_nonneg (mul_nonneg (ha.nonneg m) (Real.sqrt_nonneg _)) (hGammaNonneg m k))
      (Finset.mem_univ (0 : Fin M)))
  have hSinrPos : ∀ k : Fin Kd, 0 < downlinkSINR N rho a etaCom gamma beta etaSen k := by
    intro k; rw [downlinkSINR_def]
    refine div_pos (mul_pos (mul_pos (by norm_num) (by norm_num)) (sq_pos_of_pos (hSigPos k)))
      (downlinkSINR_denom_pos N (by norm_num) ha hP1.2.2.2.2.1 hGammaNonneg hBetaNonneg
        hP1.2.2.2.2.2 k)
  have htPos : 0 < t := by
    obtain ⟨k₀, hk₀⟩ := exists_user_eq_minUserSINR N rho a etaCom gamma beta etaSen
    change 0 < minUserSINR N rho a etaCom gamma beta etaSen; rw [← hk₀]; exact hSinrPos k₀
  have hSePos : 0 < minUserSE N tau tauT rho a etaCom gamma beta etaSen := by
    rw [minUserSE_eq_logb_minUserSINR N (by norm_num) (by norm_num) (by norm_num)
      ha hP1.2.2.2.2.1 hGammaNonneg hBetaNonneg hP1.2.2.2.2.2]
    exact mul_pos (by norm_num [tau, tauT]) (Real.logb_pos one_lt_two (by linarith))
  have hP21 : IsFeasibleP21 N rho kappa a gamma beta etaSen etaCom t :=
    ⟨fun k ↦ minUserSINR_le N rho a etaCom gamma beta etaSen k, hP1.1, hP1.2.1, hP1.2.2.2.2.1⟩
  have hP22 := hP21.to_isFeasibleP22 (by decide) (by norm_num) ha hGammaNonneg
  have hSoc : ∀ k : Fin Kd, socVecNorm N rho a beta etaSen upsilon k ≤
      (1 / Real.sqrt t) * (∑ m : Fin M, a m * theta m k * gamma m k) := fun k ↦
    (socConstraint_iff_p22_sinr_constraint (by decide) (by norm_num) ha hGammaNonneg
      hBetaNonneg hP1.2.2.2.2.2 (fun _ _ ↦ Real.sqrt_nonneg _) upsilon htPos k).mpr (hP22.1 k)
  have hP24 : IsFeasibleP24 N rho kappa a etaCom gamma beta etaSen t :=
    ⟨fun k ↦ minUserSINR_le N rho a etaCom gamma beta etaSen k, hP1.1, hP1.2.2.1, hP1.2.2.2.2.2⟩
  have hCommDenomPos : 0 < ∑ m : Fin M, ∑ k : Fin Kd, a m * etaCom m k * gamma m k := by
    have h00 : 0 < a 0 * etaCom 0 0 * gamma 0 0 := by
      rw [ha0, one_mul]; exact mul_pos (hEtaPos 0 0) (hGammaPos 0 0)
    have hLe1 : a 0 * etaCom 0 0 * gamma 0 0 ≤ ∑ k : Fin Kd, a 0 * etaCom 0 k * gamma 0 k :=
      Finset.single_le_sum (f := fun k : Fin Kd ↦ a 0 * etaCom 0 k * gamma 0 k)
        (fun k _ ↦ mul_nonneg (mul_nonneg (ha.nonneg 0) (hP1.2.2.2.2.1 0 k)) (hGammaNonneg 0 k))
        (Finset.mem_univ (0 : Fin Kd))
    have hLe2 : (∑ k : Fin Kd, a 0 * etaCom 0 k * gamma 0 k) ≤
        ∑ m : Fin M, ∑ k : Fin Kd, a m * etaCom m k * gamma m k :=
      Finset.single_le_sum (f := fun m : Fin M ↦ ∑ k : Fin Kd, a m * etaCom m k * gamma m k)
        (fun m _ ↦ Finset.sum_nonneg (fun k _ ↦
          mul_nonneg (mul_nonneg (ha.nonneg m) (hP1.2.2.2.2.1 m k)) (hGammaNonneg m k)))
        (Finset.mem_univ (0 : Fin M))
    exact lt_of_lt_of_le h00 (le_trans hLe1 hLe2)
  have hUpsSq : ∀ m : Fin M, (upsilon m) ^ 2 = ∑ k' : Fin Kd, a m * etaCom m k' * gamma m k' :=
    fun m ↦ Real.sq_sqrt (Finset.sum_nonneg (fun k' _ ↦
      mul_nonneg (mul_nonneg (ha.nonneg m) (hP1.2.2.2.2.1 m k')) (hGammaNonneg m k')))
  have hP25 := (isFeasibleP24_iff_isFeasibleP25 (by decide) (by norm_num) ha hP1.2.2.2.2.1
    hGammaNonneg hBetaNonneg (fun _ _ ↦ rfl) hUpsSq hSigPos hCommDenomPos htPos).mp hP24
  exact ⟨hP1, hMasrVal, htPos, hSePos, hP21, hP22, hSoc, hP24, hP25⟩

end Papers.arxiv_2310_09032
