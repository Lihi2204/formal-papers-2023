module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Casini, Rouven Frassek, Cristian
   Giardinà, "Duality for the multispecies stirring process with open boundaries",
   arXiv:2312.15532 (v1), https://arxiv.org/abs/2312.15532. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/
public import Papers.arxiv_2312_15532.DualStateSpace
public import Papers.arxiv_2312_15532.MatrixProductAnsatz
import Mathlib.Data.Finset.Sort

/-!
# Multi-Point Steady-State Correlations and Marginal Interpretation of $|\Psi'\rangle$

Formalizes Section 4.3 (Theorem 2), Sections 4.4.4–4.4.5, and Appendix A of Francesco Casini,
Rouven Frassek, and Cristian Giardinà, *Duality for the multispecies stirring process with open
boundaries* (`arXiv:2312.15532v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2312_15532.plantedChainConfig`,
  `Papers.arxiv_2312_15532.plantedChainDualConfig`,
  `Papers.arxiv_2312_15532.chainDualityFunc_plantedChainDualConfig`,
  `Papers.arxiv_2312_15532.chainSteadyCorrelation`,
  `Papers.arxiv_2312_15532.chainSteadyCorrelation_eq_stirringNESS`: planted $m$-particle
  configurations, indicator reduction of the chain duality function, and multi-point NESS
  correlation observables.
- `Papers.arxiv_2312_15532.corrFactorF`, `Papers.arxiv_2312_15532.corrFactorG`,
  `Papers.arxiv_2312_15532.closedFormAbsorbProb`,
  `Papers.arxiv_2312_15532.chainS1_transpose_apply_eq_duality`,
  `Papers.arxiv_2312_15532.chainSteadyCorrelation_eq_chainPsiPrime`,
  `Papers.arxiv_2312_15532.chainSteadyCorrelation_eq_sum_corrFactorFG`,
  `Papers.arxiv_2312_15532.thm_steady_state_correlations`,
  `Papers.arxiv_2312_15532.thm_steady_state_correlations_stirringNESS`: closed-form absorption
  probabilities $\mathcal{P}_{x_1, \dots, x_m}(t_1, \dots, t_m)$ and the closed-form $m$-point
  steady-state correlation polynomial in the reservoir densities (Theorem 2).
- `Papers.arxiv_2312_15532.chainMarginalCylinder`,
  `Papers.arxiv_2312_15532.chainPsiPrime_eq_expectation_indicator`,
  `Papers.arxiv_2312_15532.chainPsiPrime_eq_sum_chainMarginalCylinder`,
  `Papers.arxiv_2312_15532.chainPsiPrime_allHoles`: interpretation of $\Psi'(\boldsymbol{\tau})$
  as steady-state cylinder marginals and total-mass normalization $\Psi'(N, \dots, N) = 1$.
- `Papers.arxiv_2312_15532.chainS1Inv_apply_eq_prod`,
  `Papers.arxiv_2312_15532.chainPsi_eq_sum_strictMono_chainPsiPrime`,
  `Papers.arxiv_2312_15532.remark_equilibrium_chainPsi`: reconstruction of $|\Psi\rangle$ from
  planted correlation components of $|\Psi'\rangle$ and specialization to the reversible product
  measure when $\beta = \alpha$.

## Source correspondence

- Section 4.3: Theorem 2 (`\label{thm-correlations}`,
  `\eqref{exactCorrelations}`–`\eqref{powerCoeffSpecies}`).
- Section 4.4.4: `\eqref{corr-psi1}`, `\eqref{interpretation-PsiP}`,
  and `\eqref{eq:EE}`.
- Section 4.4.5: `\eqref{Tensor-S1}`, `\eqref{implicit-PSI-PSIp}`, and the
  equilibrium remark (`\eqref{reversibleMeasure}`).
- Appendix A: `\eqref{useful-InInterpretation}` and the
  marginal cylinder $\Omega'_\ell(\boldsymbol{\tau})$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2312_15532

open Finset BigOperators Matrix ProbabilityTheory

/-! ### 1. Planted multi-point configurations and NESS correlation observables -/

/-- Chain configuration placing particle species `a k` at site `x k` for $k \in \{1, \dots, m\}$
and holes $N$ at all other sites. -/
noncomputable def plantedChainConfig {L N m : ℕ} [NeZero N]
    (x : Fin m → Fin L) (a : Fin m → Fin (N - 1)) (z : Fin L) : Fin N :=
  if h : ∃ k : Fin m, x k = z then speciesIdx (a (Classical.choose h)) else holeIdx N

theorem plantedChainConfig_def {L N m : ℕ} [NeZero N] (x : Fin m → Fin L)
    (a : Fin m → Fin (N - 1)) : plantedChainConfig x a = fun z ↦
      if h : ∃ k : Fin m, x k = z then speciesIdx (a (Classical.choose h)) else holeIdx N := by rfl

@[simp]
theorem plantedChainConfig_apply_at {L N m : ℕ} [NeZero N]
    {x : Fin m → Fin L} (hx : Function.Injective x) (a : Fin m → Fin (N - 1)) (k : Fin m) :
    plantedChainConfig x a (x k) = speciesIdx (a k) := by
  change (if h : ∃ j : Fin m, x j = x k then speciesIdx (a (Classical.choose h)) else holeIdx N) = _
  split_ifs with h
  · exact congrArg (speciesIdx ∘ a) (hx (Classical.choose_spec h))
  · exact (h ⟨k, rfl⟩).elim

@[simp]
theorem plantedChainConfig_apply_of_forall_ne {L N m : ℕ} [NeZero N]
    (x : Fin m → Fin L) (a : Fin m → Fin (N - 1)) {z : Fin L} (hz : ∀ k : Fin m, x k ≠ z) :
    plantedChainConfig x a z = holeIdx N := by
  change (if h : ∃ k : Fin m, x k = z then speciesIdx (a (Classical.choose h)) else holeIdx N) = _
  split_ifs with h
  · exact (hz _ (Classical.choose_spec h)).elim
  · rfl

/-- Enlarged chain dual configuration
$\boldsymbol{\xi} = \sum_{k=1}^m \boldsymbol{\delta}_{a_k}^{x_k}$ with zero extra-site counts at
$0$ and $L + 1$ and bulk configuration `plantedChainConfig x a`. -/
noncomputable def plantedChainDualConfig {L N m : ℕ} [NeZero N]
    (x : Fin m → Fin L) (a : Fin m → Fin (N - 1)) : ChainDualConfig L N 1 :=
  ⟨0, chainConfigEquiv L N (plantedChainConfig x a), 0⟩

theorem plantedChainDualConfig_def {L N m : ℕ} [NeZero N] (x : Fin m → Fin L)
    (a : Fin m → Fin (N - 1)) :
    plantedChainDualConfig x a = ⟨0, chainConfigEquiv L N (plantedChainConfig x a), 0⟩ := by rfl

@[simp]
theorem plantedChainDualConfig_left {L N m : ℕ} [NeZero N] (x : Fin m → Fin L)
    (a : Fin m → Fin (N - 1)) : (plantedChainDualConfig x a).left = 0 := by rfl

@[simp]
theorem plantedChainDualConfig_bulk {L N m : ℕ} [NeZero N] (x : Fin m → Fin L)
    (a : Fin m → Fin (N - 1)) :
    (plantedChainDualConfig x a).bulk = chainConfigEquiv L N (plantedChainConfig x a) := by rfl

@[simp]
theorem plantedChainDualConfig_right {L N m : ℕ} [NeZero N] (x : Fin m → Fin L)
    (a : Fin m → Fin (N - 1)) : (plantedChainDualConfig x a).right = 0 := by rfl

private lemma singleSiteDualityFactor_singleSiteOccupEquiv_pair {N : ℕ} [NeZero N]
    (A B : Fin N) :
    singleSiteDualityFactor (singleSiteOccupEquiv N A) (singleSiteOccupEquiv N B) =
      if B = A ∨ B = holeIdx N then 1 else 0 := by
  rw [singleSiteDualityFactor_singleSiteOccupEquiv]
  rcases eq_speciesIdx_or_eq_holeIdx B with ⟨b, rfl⟩ | rfl
  · by_cases hEq : speciesIdx b = A
    · subst hEq; simp only [↓reduceIte, true_or]
      refine prod_eq_one fun c _ ↦ ?_
      by_cases hcb : c = b <;> simp [hcb, speciesIdx_injective.eq_iff]
    · rw [ite_eq_right_iff.mpr fun h ↦
        h.elim (fun h1 ↦ absurd h1 hEq) (fun h2 ↦ absurd h2 (speciesIdx_ne_holeIdx b))]
      exact prod_eq_zero (mem_univ b) (by simp [hEq])
  · simp [speciesIdx_ne_holeIdx]

/-- At single occupancy ($\nu = 1$), evaluating `chainDualityFunc` against `plantedChainDualConfig`
reduces to the multi-point indicator $\prod_{k=1}^m \mathbbm{1}_{\{\tau_{x_k} = a_k\}}$. -/
theorem chainDualityFunc_plantedChainDualConfig {L N m : ℕ} [NeZero N]
    (ρLeft ρRight : Fin (N - 1) → ℝ) {x : Fin m → Fin L} (hx : Function.Injective x)
    (a : Fin m → Fin (N - 1)) (τ : ChainConfig L N) :
    chainDualityFunc ρLeft ρRight (chainConfigEquiv L N τ) (plantedChainDualConfig x a) =
      ∏ k : Fin m, if τ (x k) = speciesIdx (a k) then (1 : ℝ) else 0 := by
  rw [chainDualityFunc_apply, plantedChainDualConfig_left, plantedChainDualConfig_bulk,
    plantedChainDualConfig_right]
  simp only [Pi.zero_apply, pow_zero, prod_const_one, one_mul, mul_one, chainConfigEquiv_apply,
    singleSiteDualityFactor_singleSiteOccupEquiv_pair]
  rw [← prod_filter_mul_prod_filter_not univ (fun z : Fin L ↦ z ∈ univ.image x)]
  have hcompl : (∏ z ∈ univ.filter (fun z : Fin L ↦ z ∉ univ.image x),
      if plantedChainConfig x a z = τ z ∨ plantedChainConfig x a z = holeIdx N
      then (1 : ℝ) else 0) = 1 := prod_eq_one fun z hz ↦ by
    have hne : ∀ k : Fin m, x k ≠ z := fun k hk ↦
      (mem_filter.mp hz).2 (mem_image.mpr ⟨k, mem_univ k, hk⟩)
    simp [plantedChainConfig_apply_of_forall_ne x a hne]
  have himg : univ.filter (fun z : Fin L ↦ z ∈ univ.image x) = univ.image x := by
    ext z; simp
  rw [hcompl, mul_one, himg, prod_image hx.injOn]
  refine prod_congr rfl fun k _ ↦ ?_
  simp [plantedChainConfig_apply_at hx, eq_comm]

/-- Steady-state $m$-point correlation $\mathbb{E}[\prod_{k=1}^m \mathbbm{1}_{\{Y_{x_k} = a_k\}}] =
\sum_{\boldsymbol{\tau} \in \Omega'} (\prod_{k=1}^m \mathbbm{1}_{\{\tau_{x_k} = a_k\}})
\Psi(\boldsymbol{\tau})$ evaluated against the MPA steady-state vector `chainPsi`. -/
noncomputable def chainSteadyCorrelation {L N m : ℕ} [NeZero N] (α β : Fin N → ℝ)
    (x : Fin m → Fin L) (a : Fin m → Fin (N - 1)) : ℝ :=
  ∑ τ : ChainConfig L N,
    (∏ k : Fin m, if τ (x k) = speciesIdx (a k) then (1 : ℝ) else 0) * chainPsi α β τ

theorem chainSteadyCorrelation_def {L N m : ℕ} [NeZero N] (α β : Fin N → ℝ) :
    chainSteadyCorrelation (L := L) (m := m) α β = fun x a ↦
      ∑ τ : ChainConfig L N,
        (∏ k : Fin m, if τ (x k) = speciesIdx (a k) then (1 : ℝ) else 0) * chainPsi α β τ := by rfl

@[simp, grind =]
theorem chainSteadyCorrelation_apply {L N m : ℕ} [NeZero N] (α β : Fin N → ℝ)
    (x : Fin m → Fin L) (a : Fin m → Fin (N - 1)) :
    chainSteadyCorrelation α β x a =
      ∑ τ : ChainConfig L N,
        (∏ k : Fin m, if τ (x k) = speciesIdx (a k) then (1 : ℝ) else 0) * chainPsi α β τ := by rfl

/-- Identification of `chainSteadyCorrelation` with the expectation of the $m$-point species
indicator under `stirringNESS` for $L \ge 2$ and normalized nonnegative reservoir rates. -/
theorem chainSteadyCorrelation_eq_stirringNESS {L N m : ℕ} [NeZero N] (hL : 2 ≤ L)
    {α β : Fin N → ℝ} (hα_nn : ∀ A : Fin N, 0 ≤ α A) (hβ_nn : ∀ A : Fin N, 0 ≤ β A)
    (hα1 : ∑ A : Fin N, α A = 1) (hβ1 : ∑ A : Fin N, β A = 1)
    (x : Fin m → Fin L) (a : Fin m → Fin (N - 1)) :
    chainSteadyCorrelation α β x a =
      ∑ n : StirringConfig (Fin L) N 1,
        (∏ k : Fin m, if n (x k) (speciesIdx (a k)) = 1 then (1 : ℝ) else 0) *
          stirringNESS (ν := 1) (chainGraph L) (chainConductance L)
            (chainBoundaryCoupling L) (chainReservoirRates α β) n := by
  rw [← (chainConfigEquiv L N).sum_comp, chainSteadyCorrelation_apply]
  refine sum_congr rfl fun τ _ ↦ ?_
  rw [← chainPsi_eq_stirringNESS hL hα_nn hβ_nn hα1 hβ1 τ]
  congr 1; refine prod_congr rfl fun k _ ↦ ?_
  simp [eq_comm]

/-! ### 2. Closed-form absorption probabilities and Theorem 2 ($m$-point correlations) -/

/-- Species-independent factorial ratio
$f(c_1, \dots, c_m) = \frac{(L + 1 - \sum_{k=1}^m c_k)!}{(L + 1)!}$. -/
noncomputable def corrFactorF (L : ℕ) {m : ℕ} (c : Fin m → Fin 2) : ℝ :=
  (((L + 1 - ∑ k : Fin m, (c k).1).factorial : ℝ) / ((L + 1).factorial : ℝ))

theorem corrFactorF_def (L m : ℕ) : corrFactorF (m := m) L = fun c ↦
    (((L + 1 - ∑ k : Fin m, (c k).1).factorial : ℝ) / ((L + 1).factorial : ℝ)) := by rfl

@[simp, grind =]
theorem corrFactorF_apply (L : ℕ) {m : ℕ} (c : Fin m → Fin 2) : corrFactorF L c =
    (((L + 1 - ∑ k : Fin m, (c k).1).factorial : ℝ) / ((L + 1).factorial : ℝ)) := by rfl

/-- Site-dependent factor $g_j(x_j, c_j, \dots, c_m) = (L + 2 - x_j - \sum_{k=j}^m c_k)^{c_j}$,
expressed on `0`-indexed `Fin L` sites where `0`-based `x j` represents `1`-based coordinate
`(x j).1 + 1`. -/
noncomputable def corrFactorG (L : ℕ) {m : ℕ} (x : Fin m → Fin L)
    (c : Fin m → Fin 2) (j : Fin m) : ℝ :=
  (((L + 2 - ((x j).1 + 1) - ∑ k ∈ univ.filter (j ≤ ·), (c k).1 : ℕ) : ℝ)) ^ (c j).1

theorem corrFactorG_def (L m : ℕ) : corrFactorG (m := m) L = fun x c j ↦
    (((L + 2 - ((x j).1 + 1) - ∑ k ∈ univ.filter (j ≤ ·), (c k).1 : ℕ) : ℝ)) ^ (c j).1 := by rfl

@[simp, grind =]
theorem corrFactorG_apply (L : ℕ) {m : ℕ} (x : Fin m → Fin L) (c : Fin m → Fin 2) (j : Fin m) :
    corrFactorG L x c j =
      (((L + 2 - ((x j).1 + 1) - ∑ k ∈ univ.filter (j ≤ ·), (c k).1 : ℕ) : ℝ)) ^ (c j).1 := by rfl

/-- Closed-form absorption probability coefficient
$\mathcal{P}_{x_1, \dots, x_m}(t_1, \dots, t_m) =
\sum_{c_1 = t_1}^1 \dots \sum_{c_m = t_m}^1 f(c_1, \dots, c_m)
\prod_{j=1}^m (-1)^{c_j - t_j} g_j(x_j, c_j, \dots, c_m)$. -/
noncomputable def closedFormAbsorbProb (L : ℕ) {m : ℕ} (x : Fin m → Fin L)
    (t : Fin m → Fin 2) : ℝ :=
  ∑ c ∈ univ.filter (fun c : Fin m → Fin 2 ↦ ∀ j : Fin m, (t j).1 ≤ (c j).1),
    corrFactorF L c * ∏ j : Fin m, (-1 : ℝ) ^ ((c j).1 - (t j).1) * corrFactorG L x c j

theorem closedFormAbsorbProb_def (L m : ℕ) : closedFormAbsorbProb (m := m) L = fun x t ↦
    ∑ c ∈ univ.filter (fun c : Fin m → Fin 2 ↦ ∀ j : Fin m, (t j).1 ≤ (c j).1),
      corrFactorF L c * ∏ j : Fin m, (-1 : ℝ) ^ ((c j).1 - (t j).1) * corrFactorG L x c j := by rfl

@[simp, grind =]
theorem closedFormAbsorbProb_apply (L : ℕ) {m : ℕ} (x : Fin m → Fin L) (t : Fin m → Fin 2) :
    closedFormAbsorbProb L x t =
      ∑ c ∈ univ.filter (fun c : Fin m → Fin 2 ↦ ∀ j : Fin m, (t j).1 ≤ (c j).1),
        corrFactorF L c * ∏ j : Fin m, (-1 : ℝ) ^ ((c j).1 - (t j).1) * corrFactorG L x c j := by
  rfl

/-- Transpose of the similarity transformation $S_1$ coincides entrywise with the bulk $\nu = 1$
duality kernel $\prod_{z=1}^L d_z(\tau_z, \sigma_z)$. -/
theorem chainS1_transpose_apply_eq_duality {L N : ℕ} [NeZero N] (τ σ : ChainConfig L N) :
    (chainS1 L N)ᵀ τ σ =
      ∏ z : Fin L, singleSiteDualityFactor
        (singleSiteOccupEquiv N (τ z)) (singleSiteOccupEquiv N (σ z)) := by
  rw [transpose_apply, chainS1_apply]
  exact prod_congr rfl fun z _ ↦
    (singleSiteDualityFactor_singleSiteOccupEquiv_pair (τ z) (σ z)).symm

/-- For any injective site tuple `x`, the $m$-point steady-state correlation equals the entry of
$|\Psi'\rangle$ at `plantedChainConfig x a`. -/
theorem chainSteadyCorrelation_eq_chainPsiPrime {L N m : ℕ} [NeZero N] (α β : Fin N → ℝ)
    {x : Fin m → Fin L} (hx : Function.Injective x) (a : Fin m → Fin (N - 1)) :
    chainSteadyCorrelation α β x a = chainPsiPrime α β (plantedChainConfig x a) := by
  rw [chainSteadyCorrelation_apply, ← chainS1_mulVec_chainPsi, mulVec, dotProduct]
  refine sum_congr rfl fun τ _ ↦ ?_
  rw [← chainDualityFunc_plantedChainDualConfig 0 0 hx a τ, chainDualityFunc_apply]
  simp only [plantedChainDualConfig_left, plantedChainDualConfig_bulk, plantedChainDualConfig_right,
    Pi.zero_apply, pow_zero, prod_const_one, one_mul, mul_one, chainConfigEquiv_apply,
    ← chainS1_transpose_apply_eq_duality, transpose_apply]

private lemma strictMono_add_le {L m : ℕ} {x : Fin m → Fin L} (hx : StrictMono x) (j : Fin m) :
    ∀ (d : ℕ) (hd : j.1 + d < m), (x j).1 + d ≤ (x ⟨j.1 + d, hd⟩).1
  | 0, _ => by simp
  | d + 1, hd => by
    have ih := strictMono_add_le hx j d (by omega)
    have hlt : (x ⟨j.1 + d, by omega⟩).1 < (x ⟨j.1 + (d + 1), hd⟩).1 :=
      hx (by simp [Fin.lt_def])
    omega

private lemma tail_sum_le_of_strictMono {L m : ℕ} {x : Fin m → Fin L} (hx : StrictMono x)
    (c : Fin m → Fin 2) (j : Fin m) :
    ∑ k ∈ univ.filter (j ≤ ·), (c k).1 ≤ L - (x j).1 := by
  have hle_card : ∑ k ∈ univ.filter (j ≤ ·), (c k).1 ≤ (univ.filter (j ≤ ·)).card := by
    simpa using sum_le_sum fun k (_ : k ∈ univ.filter (j ≤ ·)) ↦
      (by have := (c k).2; omega : (c k).1 ≤ 1)
  have hcard : (univ.filter (j ≤ ·)).card = m - j.1 := by
    rw [show univ.filter (j ≤ ·) = Ici j by ext k; simp, Fin.card_Ici]
  have hlast := strictMono_add_le hx j (m - 1 - j.1) (by omega)
  have hbound : (x ⟨j.1 + (m - 1 - j.1), by omega⟩).1 < L := Fin.is_lt _
  omega

/-- Evaluation of `chainSteadyCorrelation` as a sum over $c \in \{0, 1\}^m$ weighted by
`corrFactorF` and `corrFactorG`. -/
theorem chainSteadyCorrelation_eq_sum_corrFactorFG {L N m : ℕ} [NeZero N] (α β : Fin N → ℝ)
    {x : Fin m → Fin L} (hx : StrictMono x) (a : Fin m → Fin (N - 1)) :
    chainSteadyCorrelation α β x a =
      ∑ c : Fin m → Fin 2,
        corrFactorF L c * ∏ k : Fin m,
          (α (speciesIdx (a k)) - β (speciesIdx (a k))) ^ (c k).1 *
            β (speciesIdx (a k)) ^ (1 - (c k).1) * corrFactorG L x c k := by
  rw [chainSteadyCorrelation_eq_chainPsiPrime α β hx.injective a, chainPsiPrime_eq_abs1]
  let extC (c : Fin m → Fin 2) (z : Fin L) : Fin 2 :=
    if h : ∃ k : Fin m, x k = z then c (Classical.choose h) else 0
  have hextC_at : ∀ (c : Fin m → Fin 2) (k : Fin m), extC c (x k) = c k := fun c k ↦ by
    dsimp [extC]; split_ifs with h
    · exact congrArg c (hx.injective (Classical.choose_spec h))
    · exact (h ⟨k, rfl⟩).elim
  refine (sum_bij' (fun c _ ↦ extC c) (fun c' _ k ↦ c' (x k)) ?_ ?_ ?_ ?_ ?_).symm
  · intro c _; simp only [mem_filter, mem_univ, true_and]; intro z
    by_cases h : ∃ k : Fin m, x k = z
    · rcases h with ⟨k, rfl⟩
      rw [hextC_at, plantedChainConfig_apply_at hx.injective a k]
      have := (c k).2; simp [speciesIdx_ne_holeIdx]; omega
    · simp [extC, h]
  · intro _ _; exact mem_univ _
  · intro c _; funext k; exact hextC_at c k
  · intro c' hc'; simp only [mem_filter, mem_univ, true_and] at hc'; funext z
    by_cases h : ∃ k : Fin m, x k = z
    · rcases h with ⟨k, rfl⟩; exact hextC_at (fun j ↦ c' (x j)) k
    · have hne : ∀ k : Fin m, x k ≠ z := fun k hk ↦ h ⟨k, hk⟩
      have h0 := hc' z
      rw [plantedChainConfig_apply_of_forall_ne x a hne] at h0
      simp only [↓reduceIte, Nat.sub_self, nonpos_iff_eq_zero] at h0
      exact Fin.ext (by simp [extC, h, h0])
  · intro c _
    have hout : ∀ z : Fin L, z ∉ univ.image x → (extC c z).1 = 0 := fun z hz ↦ by
      have h : ¬ ∃ k : Fin m, x k = z := fun ⟨k, hk⟩ ↦ hz (mem_image.mpr ⟨k, mem_univ k, hk⟩)
      simp [extC, h]
    have hsum_c : ∑ z : Fin L, (extC c z).1 = ∑ k : Fin m, (c k).1 := by
      rw [← sum_subset (subset_univ (univ.image x)) fun z _ hz ↦ hout z hz,
        sum_image hx.injective.injOn]
      exact sum_congr rfl fun k _ ↦ congrArg Fin.val (hextC_at c k)
    rw [corrFactorF_apply, ← hsum_c]; congr 1
    rw [← prod_filter_mul_prod_filter_not univ (fun z : Fin L ↦ z ∈ univ.image x)]
    have hcompl : (∏ z ∈ univ.filter (fun z : Fin L ↦ z ∉ univ.image x),
        ((α (plantedChainConfig x a z) - β (plantedChainConfig x a z)) *
          ((1 + (L - z.1 : ℝ)) - ∑ j ∈ univ.filter (z ≤ ·), ((extC c j).1 : ℝ))) ^ (extC c z).1 *
          β (plantedChainConfig x a z) ^
            (1 - (extC c z).1 - if plantedChainConfig x a z = holeIdx N then 1 else 0)) = 1 :=
      prod_eq_one fun z hz ↦ by
        have hz' := (mem_filter.mp hz).2
        have hne : ∀ k : Fin m, x k ≠ z := fun k hk ↦ hz' (mem_image.mpr ⟨k, mem_univ k, hk⟩)
        rw [hout z hz', plantedChainConfig_apply_of_forall_ne x a hne]; simp
    rw [hcompl, mul_one, show univ.filter (fun z : Fin L ↦ z ∈ univ.image x) = univ.image x by
      ext z; simp, prod_image hx.injective.injOn]
    refine prod_congr rfl fun k _ ↦ ?_
    have htail : ∑ z ∈ univ.filter (x k ≤ ·), ((extC c z).1 : ℝ) =
        ∑ j ∈ univ.filter (k ≤ ·), ((c j).1 : ℝ) := by
      have hsub : (univ.filter (k ≤ ·)).image x ⊆ univ.filter (x k ≤ ·) := by
        intro z hz; rcases mem_image.mp hz with ⟨j, hj, rfl⟩
        exact mem_filter.mpr ⟨mem_univ _, hx.monotone (mem_filter.mp hj).2⟩
      rw [← sum_subset hsub fun z hz hz_not ↦ by
        by_cases himg : z ∈ univ.image x
        · rcases mem_image.mp himg with ⟨j, _, rfl⟩
          exact (hz_not (mem_image.mpr ⟨j,
            mem_filter.mpr ⟨mem_univ j, hx.le_iff_le.mp (mem_filter.mp hz).2⟩, rfl⟩)).elim
        · exact_mod_cast hout z himg,
        sum_image (hx.injective.injOn.mono (subset_univ _))]
      exact sum_congr rfl fun j _ ↦ by rw [hextC_at]
    have hG : corrFactorG L x c k =
        ((1 + (L - (x k).1 : ℝ)) - ∑ j ∈ univ.filter (k ≤ ·), ((c j).1 : ℝ)) ^ (c k).1 := by
      rw [corrFactorG_apply]; congr 1
      have hnat1 : L + 2 - ((x k).1 + 1) = 1 + (L - (x k).1) := by have := (x k).2; omega
      have hle2 : ∑ j ∈ univ.filter (k ≤ ·), (c j).1 ≤ 1 + (L - (x k).1) :=
        (tail_sum_le_of_strictMono hx c k).trans (Nat.le_add_left _ _)
      rw [hnat1, Nat.cast_sub hle2, Nat.cast_add, Nat.cast_one, Nat.cast_sub (x k).2.le,
        Nat.cast_sum]
    rw [hextC_at, plantedChainConfig_apply_at hx.injective a k, htail, hG, mul_pow]
    simp only [speciesIdx_ne_holeIdx, ↓reduceIte, Nat.sub_zero]; ring

private lemma sub_pow_mul_pow_fin2 (u v : ℝ) (ck : Fin 2) :
    (u - v) ^ ck.1 * v ^ (1 - ck.1) =
      ∑ tk : Fin 2, if tk.1 ≤ ck.1 then
        (u ^ tk.1 * v ^ (1 - tk.1)) * (-1 : ℝ) ^ (ck.1 - tk.1) else 0 := by
  fin_cases ck <;> simp [Fin.sum_univ_two]; ring

/-- **Closed-form $m$-point steady-state correlations**: for any strictly increasing site tuple
$x_1 < \dots < x_m$ and particle species $a_1, \dots, a_m \in \{1, \dots, N - 1\}$, the $m$-point
correlation decomposes into a degree-$m$ polynomial in the boundary densities weighted by
`closedFormAbsorbProb`. -/
theorem thm_steady_state_correlations {L N m : ℕ} [NeZero N] (α β : Fin N → ℝ)
    {x : Fin m → Fin L} (hx : StrictMono x) (a : Fin m → Fin (N - 1)) :
    chainSteadyCorrelation α β x a =
      ∑ t : Fin m → Fin 2,
        (∏ k : Fin m, α (speciesIdx (a k)) ^ (t k).1 * β (speciesIdx (a k)) ^ (1 - (t k).1)) *
          closedFormAbsorbProb L x t := by
  rw [chainSteadyCorrelation_eq_sum_corrFactorFG α β hx a]
  have hexp : ∀ c : Fin m → Fin 2,
      corrFactorF L c * ∏ k : Fin m,
        (α (speciesIdx (a k)) - β (speciesIdx (a k))) ^ (c k).1 *
          β (speciesIdx (a k)) ^ (1 - (c k).1) * corrFactorG L x c k =
      ∑ t : Fin m → Fin 2,
        if ∀ k : Fin m, (t k).1 ≤ (c k).1 then
          (∏ k : Fin m, α (speciesIdx (a k)) ^ (t k).1 * β (speciesIdx (a k)) ^ (1 - (t k).1)) *
            (corrFactorF L c * ∏ k : Fin m, (-1 : ℝ) ^ ((c k).1 - (t k).1) * corrFactorG L x c k)
        else 0 := fun c ↦ by
    simp_rw [sub_pow_mul_pow_fin2, sum_mul, ite_mul, zero_mul]
    rw [Fintype.prod_sum, mul_sum]
    refine sum_congr rfl fun t _ ↦ ?_
    by_cases ht : ∀ k : Fin m, (t k).1 ≤ (c k).1
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd ht h]
      have hp : (∏ k : Fin m, if (t k).1 ≤ (c k).1 then
          (α (speciesIdx (a k)) ^ (t k).1 * β (speciesIdx (a k)) ^ (1 - (t k).1)) *
            (-1 : ℝ) ^ ((c k).1 - (t k).1) * corrFactorG L x c k else 0) =
          (∏ k : Fin m, α (speciesIdx (a k)) ^ (t k).1 * β (speciesIdx (a k)) ^ (1 - (t k).1)) *
            ∏ k : Fin m, (-1 : ℝ) ^ ((c k).1 - (t k).1) * corrFactorG L x c k := by
        rw [← prod_mul_distrib]; refine prod_congr rfl fun k _ ↦ ?_
        rw [ite_eq_left_iff.mpr fun h ↦ absurd (ht k) h, mul_assoc]
      rw [hp]; ring
    · obtain ⟨k₀, hk₀⟩ : ∃ k₀, ¬ (t k₀).1 ≤ (c k₀).1 := by simpa using ht
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h ht,
        prod_eq_zero (mem_univ k₀) (by simp [hk₀]), mul_zero]
  simp_rw [hexp]; rw [sum_comm]
  refine sum_congr rfl fun t _ ↦ ?_
  rw [closedFormAbsorbProb_apply, mul_sum, sum_filter]

/-- Closed-form $m$-point correlation formula directly for `stirringNESS` on chains of length
$L \ge 2$ with nonnegative normalized reservoir rates. -/
theorem thm_steady_state_correlations_stirringNESS {L N m : ℕ} [NeZero N] (hL : 2 ≤ L)
    {α β : Fin N → ℝ} (hα_nn : ∀ A : Fin N, 0 ≤ α A) (hβ_nn : ∀ A : Fin N, 0 ≤ β A)
    (hα1 : ∑ A : Fin N, α A = 1) (hβ1 : ∑ A : Fin N, β A = 1)
    {x : Fin m → Fin L} (hx : StrictMono x) (a : Fin m → Fin (N - 1)) :
    ∑ n : StirringConfig (Fin L) N 1,
      (∏ k : Fin m, if n (x k) (speciesIdx (a k)) = 1 then (1 : ℝ) else 0) *
        stirringNESS (ν := 1) (chainGraph L) (chainConductance L)
          (chainBoundaryCoupling L) (chainReservoirRates α β) n =
      ∑ t : Fin m → Fin 2,
        (∏ k : Fin m, α (speciesIdx (a k)) ^ (t k).1 * β (speciesIdx (a k)) ^ (1 - (t k).1)) *
          closedFormAbsorbProb L x t := by
  rw [← chainSteadyCorrelation_eq_stirringNESS hL hα_nn hβ_nn hα1 hβ1 x a,
    thm_steady_state_correlations α β hx a]

/-! ### 3. Marginal cylinder interpretation of $|\Psi'\rangle$ -/

/-- Marginal cylinder $\Omega'_\ell(\boldsymbol{\tau}) = \{\boldsymbol{\sigma} \in \Omega' :
\forall z,\; \tau_z \neq N \Rightarrow \sigma_z = \tau_z\}$ fixing all particle positions and
species of $\boldsymbol{\tau}$. -/
def chainMarginalCylinder {L N : ℕ} [NeZero N] (τ : ChainConfig L N) :
    Finset (ChainConfig L N) :=
  univ.filter fun σ ↦ ∀ z : Fin L, τ z ≠ holeIdx N → σ z = τ z

theorem chainMarginalCylinder_def {L N : ℕ} [NeZero N] (τ : ChainConfig L N) :
    chainMarginalCylinder τ = univ.filter fun σ ↦ ∀ z : Fin L, τ z ≠ holeIdx N → σ z = τ z := by rfl

@[simp]
theorem mem_chainMarginalCylinder {L N : ℕ} [NeZero N] {τ σ : ChainConfig L N} :
    σ ∈ chainMarginalCylinder τ ↔ ∀ z : Fin L, τ z ≠ holeIdx N → σ z = τ z := by
  simp [chainMarginalCylinder_def]

@[simp]
theorem chainMarginalCylinder_allHoles {L N : ℕ} [NeZero N] :
    chainMarginalCylinder (fun _ : Fin L ↦ holeIdx N) = univ := by ext σ; simp

theorem chainMarginalCylinder_of_forall_ne_hole {L N : ℕ} [NeZero N] {τ : ChainConfig L N}
    (h : ∀ z : Fin L, τ z ≠ holeIdx N) : chainMarginalCylinder τ = {τ} := by
  ext σ; simp only [mem_chainMarginalCylinder, mem_singleton, funext_iff]
  exact ⟨fun hσ z ↦ hσ z (h z), fun hσ z _ ↦ hσ z⟩

/-- Indicator-expectation formula $\Psi'(\boldsymbol{\tau}) = \sum_{\boldsymbol{\sigma} \in \Omega'}
(\prod_{z=1}^L \mathbbm{1}_{\{\sigma_z = \tau_z\}}^{1 - \delta_{\tau_z, N}})
\Psi(\boldsymbol{\sigma})$ valid for every configuration $\boldsymbol{\tau} \in \Omega'$. -/
theorem chainPsiPrime_eq_expectation_indicator {L N : ℕ} [NeZero N] (α β : Fin N → ℝ)
    (τ : ChainConfig L N) : chainPsiPrime α β τ = ∑ σ : ChainConfig L N,
      (∏ z : Fin L, (if σ z = τ z then (1 : ℝ) else 0) ^
        (1 - if τ z = holeIdx N then 1 else 0)) * chainPsi α β σ := by
  rw [← chainS1_mulVec_chainPsi, mulVec, dotProduct]; refine sum_congr rfl fun σ _ ↦ ?_
  rw [chainS1_apply]; congr 1; refine prod_congr rfl fun z _ ↦ ?_
  by_cases hhole : τ z = holeIdx N <;> by_cases heq : σ z = τ z <;> simp [hhole, heq, Ne.symm]

/-- Marginal cylinder identity $\Psi'(\boldsymbol{\tau}) =
\sum_{\boldsymbol{\sigma} \in \Omega'_\ell(\boldsymbol{\tau})} \Psi(\boldsymbol{\sigma})$. -/
theorem chainPsiPrime_eq_sum_chainMarginalCylinder {L N : ℕ} [NeZero N] (α β : Fin N → ℝ)
    (τ : ChainConfig L N) :
    chainPsiPrime α β τ = ∑ σ ∈ chainMarginalCylinder τ, chainPsi α β σ := by
  rw [chainPsiPrime_eq_expectation_indicator, chainMarginalCylinder_def, sum_filter]
  refine sum_congr rfl fun σ _ ↦ ?_
  by_cases hcyl : ∀ z : Fin L, τ z ≠ holeIdx N → σ z = τ z
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hcyl h,
      show (∏ z : Fin L, (if σ z = τ z then (1 : ℝ) else 0) ^
        (1 - if τ z = holeIdx N then 1 else 0)) = 1 from prod_eq_one fun z _ ↦ by
        by_cases hhole : τ z = holeIdx N <;> simp [hhole, hcyl], one_mul]
  · obtain ⟨z₀, hz₀, hne⟩ : ∃ z₀, τ z₀ ≠ holeIdx N ∧ σ z₀ ≠ τ z₀ := by simpa using hcyl
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcyl,
      prod_eq_zero (mem_univ z₀) (by simp [hz₀, hne]), zero_mul]

/-- Total-mass normalization $\Psi'(N, \dots, N) = 1$ at the all-hole configuration. -/
theorem chainPsiPrime_allHoles {L N : ℕ} [NeZero N] (α β : Fin N → ℝ) :
    chainPsiPrime (L := L) α β (fun _ ↦ holeIdx N) = 1 := by
  rw [chainPsiPrime_eq_sum_chainMarginalCylinder, chainMarginalCylinder_allHoles,
    sum_chainPsi_eq_one]

/-! ### 4. Reconstruction of $|\Psi\rangle$ from $|\Psi'\rangle$ and equilibrium product measure -/

/-- Explicit tensor-product entry formula for the inverse transformation $S_1^{-1}$. -/
theorem chainS1Inv_apply_eq_prod {L N : ℕ} [NeZero N] (τ σ : ChainConfig L N) :
    chainS1Inv L N τ σ = ∏ z : Fin L, ((if τ z = σ z then (1 : ℝ) else 0) -
      (if τ z = holeIdx N then 1 else 0) *
        ∑ a : Fin (N - 1), if σ z = speciesIdx a then 1 else 0) :=
  chainS1Inv_apply L N τ σ

private noncomputable def unSpeciesIdx {N : ℕ} [NeZero N] {A : Fin N} (hA : A ≠ holeIdx N) :
    Fin (N - 1) := Classical.choose ((eq_speciesIdx_or_eq_holeIdx A).resolve_right hA)

private lemma speciesIdx_unSpeciesIdx {N : ℕ} [NeZero N] {A : Fin N} (hA : A ≠ holeIdx N) :
    speciesIdx (unSpeciesIdx hA) = A :=
  (Classical.choose_spec ((eq_speciesIdx_or_eq_holeIdx A).resolve_right hA)).symm

private lemma triple_ext {L N : ℕ} {m₁ m₂ : Fin (L + 1)} (hval : m₁.1 = m₂.1)
    {x₁ : Fin m₁.1 → Fin L} {hx₁ : StrictMono x₁} {b₁ : Fin m₁.1 → Fin (N - 1)}
    {x₂ : Fin m₂.1 → Fin L} {hx₂ : StrictMono x₂} {b₂ : Fin m₂.1 → Fin (N - 1)}
    (hx : ∀ k : Fin m₁.1, x₁ k = x₂ (Fin.cast hval k))
    (hb : ∀ k : Fin m₁.1, b₁ k = b₂ (Fin.cast hval k)) :
    (⟨m₁, ⟨x₁, hx₁⟩, b₁⟩ :
      Σ m : Fin (L + 1), Σ _ : {x : Fin m.1 → Fin L // StrictMono x}, (Fin m.1 → Fin (N - 1))) =
    ⟨m₂, ⟨x₂, hx₂⟩, b₂⟩ := by
  have hm : m₁ = m₂ := Fin.ext hval
  subst hm; congr 2
  · exact Subtype.ext (funext fun k ↦ by simpa using hx k)
  · exact funext fun k ↦ by simpa using hb k

/-- Reconstruction of $\Psi(\boldsymbol{\tau})$ as a sum over particle counts
$m \in \{0, \dots, L\}$, strictly increasing occupied site tuples $x_1 < \dots < x_m$, and species
assignments $b_1, \dots, b_m \in \{1, \dots, N - 1\}$ weighted by
`chainPsiPrime α β (plantedChainConfig x b)`. -/
theorem chainPsi_eq_sum_strictMono_chainPsiPrime {L N : ℕ} [NeZero N]
    (α β : Fin N → ℝ) (τ : ChainConfig L N) :
    chainPsi α β τ =
      ∑ m : Fin (L + 1),
        ∑ x ∈ univ.filter (fun x : Fin m.1 → Fin L ↦ StrictMono x),
          (∏ z ∈ univ.filter (fun z : Fin L ↦ z ∉ Set.range x),
            if τ z = holeIdx N then (1 : ℝ) else 0) *
            ∑ b : Fin m.1 → Fin (N - 1),
              (∏ k : Fin m.1,
                ((if τ (x k) = speciesIdx (b k) then (1 : ℝ) else 0) -
                  if τ (x k) = holeIdx N then (1 : ℝ) else 0)) *
                chainPsiPrime α β (plantedChainConfig x b) := by
  classical
  let Triple := Σ m : Fin (L + 1),
    Σ _ : {x : Fin m.1 → Fin L // StrictMono x}, (Fin m.1 → Fin (N - 1))
  let toCfg (p : Triple) : ChainConfig L N := plantedChainConfig p.2.1.1 p.2.2
  let occ (σ : ChainConfig L N) : Finset (Fin L) := univ.filter fun z ↦ σ z ≠ holeIdx N
  have hcard_lt : ∀ σ : ChainConfig L N, (occ σ).card < L + 1 := fun σ ↦ by
    have := card_le_univ (occ σ); rw [Fintype.card_fin] at this; omega
  let ofCfg (σ : ChainConfig L N) : Triple :=
    ⟨⟨(occ σ).card, hcard_lt σ⟩,
     ⟨fun k ↦ (occ σ).orderEmbOfFin rfl k, ((occ σ).orderEmbOfFin rfl).strictMono⟩,
     fun k ↦ unSpeciesIdx (mem_filter.mp ((occ σ).orderEmbOfFin_mem rfl k)).2⟩
  have hleft : Function.LeftInverse ofCfg toCfg := fun ⟨m, ⟨x, hx⟩, b⟩ ↦ by
    have hocc : occ (plantedChainConfig x b) = univ.image x := by
      ext z; simp only [occ, mem_filter, mem_univ, true_and, mem_image]
      constructor
      · intro hz; by_contra hnot
        exact hz (plantedChainConfig_apply_of_forall_ne x b fun k hk ↦ hnot ⟨k, hk⟩)
      · rintro ⟨k, _, rfl⟩
        rw [plantedChainConfig_apply_at hx.injective b k]; exact speciesIdx_ne_holeIdx (b k)
    have hcard : (occ (plantedChainConfig x b)).card = m.1 := by
      rw [hocc, card_image_of_injective _ hx.injective, card_fin]
    have hemb : ∀ k : Fin m.1, (occ (plantedChainConfig x b)).orderEmbOfFin hcard k = x k :=
      fun k ↦ (congrFun ((occ (plantedChainConfig x b)).orderEmbOfFin_unique hcard
        (fun j ↦ by rw [hocc]; exact mem_image_of_mem _ (mem_univ j)) hx) k).symm
    refine triple_ext hcard (fun k ↦ hemb (Fin.cast hcard k)) (fun k ↦ ?_)
    have hval : plantedChainConfig x b ((occ (plantedChainConfig x b)).orderEmbOfFin rfl k) =
        speciesIdx (b (Fin.cast hcard k)) := by
      change plantedChainConfig x b
        (((occ (plantedChainConfig x b)).orderEmbOfFin hcard) (Fin.cast hcard k)) = _
      rw [hemb (Fin.cast hcard k), plantedChainConfig_apply_at hx.injective b (Fin.cast hcard k)]
    exact speciesIdx_injective ((speciesIdx_unSpeciesIdx _).trans hval)
  have hright : Function.RightInverse ofCfg toCfg := fun σ ↦ by
    ext z; dsimp [ofCfg, toCfg]
    let emb := (occ σ).orderEmbOfFin rfl
    by_cases hz : z ∈ occ σ
    · have hmem : z ∈ Set.range emb := by
        rw [Finset.range_orderEmbOfFin]; exact hz
      rcases hmem with ⟨k, rfl⟩
      rw [plantedChainConfig_apply_at emb.injective _ k, speciesIdx_unSpeciesIdx]
    · have hne : ∀ k, emb k ≠ z := fun k hk ↦ hz (hk ▸ (occ σ).orderEmbOfFin_mem rfl k)
      have hhole : σ z = holeIdx N := by simpa [occ] using hz
      rw [hhole, plantedChainConfig_apply_of_forall_ne _ _ hne]
  let e : Triple ≃ ChainConfig L N := ⟨toCfg, ofCfg, hleft, hright⟩
  rw [chainPsi_eq_chainS1Inv_mulVec_chainPsiPrime, mulVec, dotProduct, ← e.sum_comp]
  simp only [Triple, Fintype.sum_sigma]
  refine sum_congr rfl fun m _ ↦ ?_
  let g (x : Fin m.1 → Fin L) : ℝ :=
    (∏ z ∈ univ.filter (fun z : Fin L ↦ z ∉ Set.range x),
      if τ z = holeIdx N then (1 : ℝ) else 0) *
      ∑ b : Fin m.1 → Fin (N - 1),
        (∏ k : Fin m.1, ((if τ (x k) = speciesIdx (b k) then (1 : ℝ) else 0) -
          if τ (x k) = holeIdx N then (1 : ℝ) else 0)) *
          chainPsiPrime α β (plantedChainConfig x b)
  have hsub : (∑ u : {x : Fin m.1 → Fin L // StrictMono x}, g u.1) =
      ∑ x ∈ univ.filter (fun x : Fin m.1 → Fin L ↦ StrictMono x), g x :=
    (Finset.sum_subtype _ (fun _ ↦ by simp) g).symm
  rw [← hsub]
  refine sum_congr rfl fun ⟨x, hx⟩ _ ↦ ?_
  dsimp only [g]; rw [mul_sum]; refine sum_congr rfl fun b _ ↦ ?_
  dsimp [e, toCfg]
  rw [← mul_assoc]; congr 1
  rw [chainS1Inv_apply,
    ← prod_filter_mul_prod_filter_not univ (fun z : Fin L ↦ z ∉ Set.range x)]
  congr 1
  · refine prod_congr rfl fun z hz ↦ ?_
    have hne : ∀ k : Fin m.1, x k ≠ z := fun k hk ↦ (mem_filter.mp hz).2 ⟨k, hk⟩
    rw [plantedChainConfig_apply_of_forall_ne x b hne]
    simp [holeIdx_ne_speciesIdx]
  · have hrange : univ.filter (fun z : Fin L ↦ ¬ z ∉ Set.range x) = univ.image x := by
      ext z; simp
    rw [hrange, prod_image hx.injective.injOn]
    refine prod_congr rfl fun k _ ↦ ?_
    rw [plantedChainConfig_apply_at hx.injective b k]
    have hsum1 : (∑ a : Fin (N - 1), if speciesIdx (b k) = speciesIdx a then (1 : ℝ) else 0) = 1 :=
      by simp [speciesIdx_injective.eq_iff]
    rw [hsum1, mul_one]

/-- When $\beta = \alpha$ and $\sum_A \alpha_A = 1$, `chainPsi α α τ` factors as the sitewise
product $\prod_{z=1}^L \alpha_{\tau_z}$. -/
theorem chainPsi_self_eq_prod {L N : ℕ} [NeZero N] {α : Fin N → ℝ}
    (hα : ∑ A : Fin N, α A = 1) (τ : ChainConfig L N) :
    chainPsi α α τ = ∏ z : Fin L, α (τ z) := by
  have hop : ∀ A : Fin N, mpaOp α α A = α A • mpaTildeX α α (holeIdx N) := fun A ↦ by
    rcases eq_speciesIdx_or_eq_holeIdx A with ⟨a, rfl⟩ | rfl
    · simp [mpaOp_species, mpaTildeX_species]
    · simp [mpaOp_hole, mpaTildeX_species]
  have hword : ∀ (m : ℕ) (σ : ChainConfig m N),
      (List.ofFn fun z : Fin m ↦ α (σ z) • mpaTildeX α α (holeIdx N)).prod =
        (∏ z : Fin m, α (σ z)) • mpaTildeX α α (holeIdx N) ^ m := by
    intro m; induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro σ; rw [List.ofFn_succ, List.prod_cons, Fin.prod_univ_succ, ih (fun z ↦ σ z.succ),
        Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, ← pow_succ']
  rw [chainPsi_eq_dehp hα hα τ, dehpWeight_apply, dehpWord_def, polyDehpRepresentation_X,
    polyDehpRepresentation_wBra, polyDehpRepresentation_vKet]
  simp_rw [hop]; rw [hword L τ, LinearMap.smul_apply, map_smul, smul_eq_mul,
    mpaWBra_hole_pow_mpaVKet,
    mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))]

/-- Multiplicity-grouped equilibrium formula $\Psi(\boldsymbol{\tau}) = \prod_{A=1}^N
\alpha_A^{\sum_{z=1}^L \delta_{\tau_z, A}}$ when $\beta = \alpha$ and $\sum_A \alpha_A = 1$. -/
theorem chainPsi_self_eq_prod_pow_card {L N : ℕ} [NeZero N] {α : Fin N → ℝ}
    (hα : ∑ A : Fin N, α A = 1) (τ : ChainConfig L N) :
    chainPsi α α τ = ∏ A : Fin N, α A ^ (univ.filter fun z : Fin L ↦ τ z = A).card := by
  rw [chainPsi_self_eq_prod hα τ,
    ← prod_fiberwise_of_maps_to (g := τ) (fun z _ ↦ mem_univ (τ z)) (fun z ↦ α (τ z))]
  refine prod_congr rfl fun A _ ↦ ?_
  have hconst : (∏ z ∈ univ.filter (fun z : Fin L ↦ τ z = A), α (τ z)) =
      ∏ _z ∈ univ.filter (fun z : Fin L ↦ τ z = A), α A :=
    prod_congr rfl fun z hz ↦ congrArg α (mem_filter.mp hz).2
  rw [hconst, prod_const]

/-- Agreement of the equilibrium MPA steady state `chainPsi α α` with the $\nu = 1$ reversible
product multinomial measure `reversibleMeasurePMF 1 α`. -/
theorem chainPsi_self_eq_reversibleMeasurePMF {L N : ℕ} [NeZero N] {α : Fin N → ℝ}
    (hα : ∑ A : Fin N, α A = 1) (τ : ChainConfig L N) :
    chainPsi α α τ = reversibleMeasurePMF (V := Fin L) 1 α (chainConfigEquiv L N τ) := by
  rw [chainPsi_self_eq_prod hα τ, reversibleMeasurePMF_def]
  refine prod_congr rfl fun z _ ↦ ?_
  rw [chainConfigEquiv_apply, siteMultinomialPMF_eq_factorial_div]
  have hfac : (∏ B : Fin N, ((singleSiteOccupEquiv N (τ z) B).factorial : ℝ)) = 1 :=
    prod_eq_one fun B _ ↦ by rw [singleSiteOccupEquiv_apply_count]; split_ifs <;> simp
  have hpow : (∏ B : Fin N, α B ^ singleSiteOccupEquiv N (τ z) B) = α (τ z) := by
    rw [← mul_prod_erase univ _ (mem_univ (τ z))]
    have hrest : (∏ B ∈ univ.erase (τ z), α B ^ singleSiteOccupEquiv N (τ z) B) = 1 :=
      prod_eq_one fun B hB ↦ by simp [singleSiteOccupEquiv_apply_count, ne_of_mem_erase hB]
    rw [hrest]; simp
  rw [hfac, hpow]; simp

/-- Combined equilibrium characterization for $\beta = \alpha$ and $\sum_A \alpha_A = 1$:
`chainPsi α α` equals the sitewise product $\prod_z \alpha_{\tau_z}$, the species-multiplicity
product $\prod_A \alpha_A^{\#\{z : \tau_z = A\}}$, and `reversibleMeasurePMF 1 α`. -/
theorem remark_equilibrium_chainPsi {L N : ℕ} [NeZero N] {α : Fin N → ℝ}
    (hα : ∑ A : Fin N, α A = 1) (τ : ChainConfig L N) :
    chainPsi α α τ = ∏ z : Fin L, α (τ z) ∧
      chainPsi α α τ = ∏ A : Fin N, α A ^ (univ.filter fun z : Fin L ↦ τ z = A).card ∧
      chainPsi α α τ = reversibleMeasurePMF (V := Fin L) 1 α (chainConfigEquiv L N τ) :=
  ⟨chainPsi_self_eq_prod hα τ, chainPsi_self_eq_prod_pow_card hα τ,
    chainPsi_self_eq_reversibleMeasurePMF hα τ⟩

end Papers.arxiv_2312_15532
