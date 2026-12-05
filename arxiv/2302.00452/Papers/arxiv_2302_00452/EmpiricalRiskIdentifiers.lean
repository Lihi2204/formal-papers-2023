/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rui Ding, "f-Betas and Portfolio
   Optimization with f-Divergence induced Risk Measures", arXiv:2302.00452 (v1),
   https://arxiv.org/abs/2302.00452. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_00452.PortfolioOptimization
public import PaperLib.Optimization.Convex.FenchelRockafellar
public import PaperLib.Optimization.Minimax.CompactDanskinSubdiff
public import Mathlib.Logic.Equiv.Basic

import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Convex.Subdifferential

/-!
# Empirical Risk Identifier Monotonicity and Deviation $f$-Betas

This module formalizes the empirical risk-identifier analysis and deviation-based $f$-Betas of
Section 5 (`main_revised.tex` L426--L449) of Rui Ding, *"f-Betas and Portfolio Optimization with
f-Divergence induced Risk Measures"* (`arXiv:2302.00452v1`). Section 7 drawdown theory and
Drawdown CAPM live in `Papers.arxiv_2302_00452.DrawdownCAPM`.

## Main declarations

* **Section 5 — Empirical risk-identifier monotonicity and bounds (`L428--L442`)**:
  - `Papers.arxiv_2302_00452.discreteFDiv_comp_equiv_uniformDist`,
    `Papers.arxiv_2302_00452.mem_fDivProbBall_comp_equiv_uniformDist`: permutation
    invariance of empirical $f$-divergence $D_\phi(q \,\|\, \bar{p})$ and the empirical
    ambiguity ball $\mathcal{Q}_{\phi,\delta}(\bar{p})$ around $\bar{p}_t = 1/T$.
  - `Papers.arxiv_2302_00452.sum_comp_swap_mul_eq`: exact two-period transposition identity
    $\sum_t q^\star_{\sigma_{ij}(t)} l_t = \sum_t q^\star_t l_t + (q^\star_j - q^\star_i)
    (l_i - l_j)$ from the proof of Lemma 2 (`L438`).
  - `Papers.arxiv_2302_00452.increasing_q_empirical_risk_identifier`: Lemma 2
    (`\label{increasing_q}`, eq. `\eqref{dual_opt_empirical}`), proving $l_j < l_i \implies
    q^\star_j \le q^\star_i$ for any empirical dual maximizer $q^\star$.
  - `Papers.arxiv_2302_00452.empirical_singlePathFDivRisk_sandwich`: empirical mean-to-maximum
    sandwich bound $\frac{1}{T}\sum_{t=1}^T l_t \le \rho_{\phi,\delta}(l) \le \max_t l_t$
    (`L441`).
* **Single-path KKT engine and Section 5 — Deviation-based $f$-Betas (`L443--L448`)**:
  - `Papers.arxiv_2302_00452.singlePathFDivRisk_kkt_subdiff`: general Uzawa--Slater and
    compact Danskin subdifferential KKT optimality theorem for convex period loss/drawdown
    functionals under `singlePathFDivRisk`.
  - `Papers.arxiv_2302_00452.empiricalMeanReturn`,
    `Papers.arxiv_2302_00452.empiricalPortfolioMeanReturn`,
    `Papers.arxiv_2302_00452.assetDeviation`, `Papers.arxiv_2302_00452.portfolioDeviation`:
    empirical returns and centered deviations $d_t^i = \mathbb{E}[r^i] - r_t^i$ and
    $d_t^M = \mathbb{E}[r^M] - r_t^M$, with linearity, cash-shift identity, zero empirical mean,
    and nonnegativity of deviation risk `singlePathFDivRisk_portfolioDeviation_nonneg`.
  - `Papers.arxiv_2302_00452.deviationFBeta`,
    `Papers.arxiv_2302_00452.deviationHellingerBeta` (`\eqref{hbeta_dev}`),
    `Papers.arxiv_2302_00452.sum_mul_deviationFBeta_eq_one`,
    `Papers.arxiv_2302_00452.deviation_capm_excess`, `Papers.arxiv_2302_00452.deviation_capm`:
    deviation-based $f$-Beta, Hellinger deviation Beta, unit portfolio-weighted sum, and the
    Rockafellar--Uryasev--Zabarankin (2006) deviation CAPM optimality theorem.
  - `Papers.arxiv_2302_00452.deviation_capm_two_asset_witness`: concrete 2-asset, 3-period
    total-variation witness ($\delta = 1/3 > 0$, $r_f = 1$, $\Delta = 2$) verifying every
    hypothesis and conclusion of `deviation_capm`.
-/

public section

open Filter MeasureTheory ProbabilityTheory InformationTheory Optimization Set Topology
open scoped ENNReal NNReal BigOperators Pointwise RealInnerProductSpace

namespace Papers.arxiv_2302_00452

/-! ### Section 5: Permutation Invariance and Empirical Risk-Identifier Monotonicity -/

/-- Empirical discrete $f$-divergence $D_\phi(q \,\|\, \bar{p})$ relative to the uniform
distribution $\bar{p}_t = 1/T$ on `Fin T` is invariant under coordinate permutations
$\sigma \in \mathrm{Perm}(\mathrm{Fin}\,T)$. -/
theorem discreteFDiv_comp_equiv_uniformDist {T : ℕ} (φ : ℝ → EReal)
    (q : Fin T → ℝ) (σ : Equiv.Perm (Fin T)) :
    discreteFDiv φ (q ∘ σ) (uniformDist (Fin T)) =
      discreteFDiv φ q (uniformDist (Fin T)) := by
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · rw [show q ∘ σ = q from funext fun t ↦ Fin.elim0 t]
  · have hpos : ∀ t : Fin T, 0 < uniformDist (Fin T) t := fun _ ↦ by
      rw [uniformDist_apply, Fintype.card_fin]; positivity
    rw [discreteFDiv_of_pos φ (q ∘ σ) hpos, discreteFDiv_of_pos φ q hpos]
    have hcongr :
        (∑ t : Fin T, (uniformDist (Fin T) t : EReal) *
          φ ((q ∘ σ) t / uniformDist (Fin T) t)) =
        ∑ t : Fin T, (uniformDist (Fin T) (σ t) : EReal) *
          φ (q (σ t) / uniformDist (Fin T) (σ t)) :=
      Finset.sum_congr rfl fun t _ ↦ by simp [uniformDist_apply]
    rw [hcongr]
    exact Equiv.sum_comp σ fun t ↦
      (uniformDist (Fin T) t : EReal) * φ (q t / uniformDist (Fin T) t)

/-- Membership in the empirical $f$-divergence probability ball
`fDivProbBall (uniformDist (Fin T)) φ δ` is invariant under coordinate permutations
$\sigma \in \mathrm{Perm}(\mathrm{Fin}\,T)$. -/
theorem mem_fDivProbBall_comp_equiv_uniformDist {T : ℕ} (φ : ℝ → EReal) (δ : ℝ)
    (q : Fin T → ℝ) (σ : Equiv.Perm (Fin T)) :
    q ∘ σ ∈ fDivProbBall (uniformDist (Fin T)) φ δ ↔
      q ∈ fDivProbBall (uniformDist (Fin T)) φ δ := by
  simp only [mem_fDivProbBall_iff, isProbDist_iff, discreteFDiv_comp_equiv_uniformDist]
  have hnn : (∀ t : Fin T, 0 ≤ (q ∘ σ) t) ↔ ∀ t : Fin T, 0 ≤ q t :=
    ⟨fun h t ↦ by simpa using h (σ.symm t), fun h t ↦ h (σ t)⟩
  have hsum : (∑ t : Fin T, (q ∘ σ) t) = ∑ t : Fin T, q t := Equiv.sum_comp σ q
  have hac :
      (∀ t : Fin T, uniformDist (Fin T) t = 0 → (q ∘ σ) t = 0) ↔
        ∀ t : Fin T, uniformDist (Fin T) t = 0 → q t = 0 :=
    ⟨fun h t ht ↦ by simpa using h (σ.symm t) (by simpa [uniformDist_apply] using ht),
      fun h t ht ↦ h (σ t) (by simpa [uniformDist_apply] using ht)⟩
  rw [hnn, hsum, hac]

/-- Two-period transposition identity: swapping coordinates $i \ne j$ in a weight vector $q$
shifts the inner product $\sum_{t=1}^T q_t l_t$ by $(q_j - q_i)(l_i - l_j)$. -/
theorem sum_comp_swap_mul_eq {T : ℕ} (q l : Fin T → ℝ) {i j : Fin T} (hij : i ≠ j) :
    (∑ t : Fin T, q (Equiv.swap i j t) * l t) =
      (∑ t : Fin T, q t * l t) + (q j - q i) * (l i - l j) := by
  have hdiff :
      (∑ t : Fin T, (q (Equiv.swap i j t) - q t) * l t) = (q j - q i) * (l i - l j) := by
    rw [← Finset.sum_subset (Finset.subset_univ ({i, j} : Finset (Fin T)))]
    · rw [Finset.sum_pair hij, Equiv.swap_apply_left, Equiv.swap_apply_right]; ring
    · intro t _ ht
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht
      rw [Equiv.swap_apply_of_ne_of_ne ht.1 ht.2, sub_self, zero_mul]
  have hlin : (∑ t : Fin T, (q (Equiv.swap i j t) - q t) * l t) =
      (∑ t : Fin T, q (Equiv.swap i j t) * l t) - ∑ t : Fin T, q t * l t := by
    simp only [sub_mul, Finset.sum_sub_distrib]
  linarith

/-- **Monotonicity of Empirical Risk Identifiers**: if $q^\star$ maximizes the perturbed
empirical expectation $\sum_{t=1}^T q_t l_t$ over
`fDivProbBall (uniformDist (Fin T)) φ δ`, then strictly larger loss observations receive
weakly larger risk identifiers ($l_j < l_i \implies q^\star_j \le q^\star_i$). -/
theorem increasing_q_empirical_risk_identifier {T : ℕ} {φ : ℝ → EReal} {δ : ℝ}
    {l qStar : Fin T → ℝ}
    (hqStar : qStar ∈ fDivProbBall (uniformDist (Fin T)) φ δ)
    (hmax : IsMaxOn (fun q : Fin T → ℝ ↦ ∑ t : Fin T, q t * l t)
      (fDivProbBall (uniformDist (Fin T)) φ δ) qStar)
    {i j : Fin T} (hl : l j < l i) :
    qStar j ≤ qStar i := by
  have hij : i ≠ j := fun h ↦ (h ▸ hl).false
  have hmem : qStar ∘ Equiv.swap i j ∈ fDivProbBall (uniformDist (Fin T)) φ δ :=
    (mem_fDivProbBall_comp_equiv_uniformDist φ δ qStar (Equiv.swap i j)).mpr hqStar
  have hle : (∑ t : Fin T, qStar (Equiv.swap i j t) * l t) ≤ ∑ t : Fin T, qStar t * l t :=
    hmax hmem
  rw [sum_comp_swap_mul_eq qStar l hij] at hle
  by_contra hlt; push Not at hlt; nlinarith

/-- Empirical mean-to-maximum sandwich bound for `singlePathFDivRisk`: for $T > 0$ (`[NeZero T]`),
any proper lower semicontinuous convex generator $\phi$ with $\phi|_{(-\infty,0)} = \top$ and
$\phi(1) = 0$, and any $\delta \ge 0$,
$\frac{1}{T}\sum_{t=1}^T l_t \le \rho_{\phi,\delta}(l) \le \max_{1 \le t \le T} l_t$. -/
theorem empirical_singlePathFDivRisk_sandwich {T : ℕ} [NeZero T]
    {φ : ℝ → EReal} (hconv : Convex ℝ {r : ℝ × ℝ | φ r.1 ≤ (r.2 : EReal)})
    (hlsc : LowerSemicontinuous φ) (hbot : ∀ z, φ z ≠ ⊥)
    (hneg : ∀ z < 0, φ z = ⊤) (h1 : φ 1 = 0) {δ : ℝ} (hδ : 0 ≤ δ) (l : Fin T → ℝ) :
    (∑ t : Fin T, l t) / (T : ℝ) ≤ singlePathFDivRisk φ δ l ∧
      singlePathFDivRisk φ δ l ≤ Finset.univ.sup' Finset.univ_nonempty l := by
  rw [singlePathFDivRisk_def]
  simpa [Fintype.card_fin] using
    sum_div_le_fDivRisk_uniform (Ω := Fin T) hconv hlsc hbot hneg h1 hδ l

/-- Positive homogeneity of `singlePathFDivRisk` for $c \ge 0$. -/
theorem singlePathFDivRisk_smul_of_nonneg {T : ℕ} [NeZero T]
    {φ : ℝ → EReal} (hconv : Convex ℝ {r : ℝ × ℝ | φ r.1 ≤ (r.2 : EReal)})
    (hlsc : LowerSemicontinuous φ) (hbot : ∀ z, φ z ≠ ⊥)
    (hneg : ∀ z < 0, φ z = ⊤) (h1 : φ 1 = 0) {δ : ℝ} (hδ : 0 ≤ δ)
    {c : ℝ} (hc : 0 ≤ c) (L : Fin T → ℝ) :
    singlePathFDivRisk φ δ (fun t ↦ c * L t) = c * singlePathFDivRisk φ δ L := by
  set hp := isProbDist_uniformDist (Fin T)
  obtain ⟨q₁, hq₁, hmax₁, _, heq₁⟩ :=
    exists_isMaxOn_fDivProbBall hp hconv hlsc hbot hneg h1 hδ (fun t ↦ c * L t)
  obtain ⟨q₂, hq₂, hmax₂, _, heq₂⟩ :=
    exists_isMaxOn_fDivProbBall hp hconv hlsc hbot hneg h1 hδ L
  rw [singlePathFDivRisk_def, singlePathFDivRisk_def, heq₁, heq₂]
  have hsc (q : Fin T → ℝ) : (∑ t : Fin T, q t * (c * L t)) = c * ∑ t : Fin T, q t * L t := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ ↦ by ring
  exact le_antisymm (by rw [hsc q₁]; exact mul_le_mul_of_nonneg_left (hmax₂ hq₁) hc)
    (by rw [← hsc q₂]; exact hmax₁ hq₂)

/-! ### General Single-Path KKT and Subdifferential Optimality Engine -/

private lemma subdifferential_linear_toLp {I : ℕ} (d : Fin I → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin I)) :
    TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin I)))
      (fun y : EuclideanSpace ℝ (Fin I) ↦ ((∑ i : Fin I, d i * y.ofLp i : ℝ) : EReal)) x₀ =
      {WithLp.toLp 2 d} := by
  set v : EuclideanSpace ℝ (Fin I) := WithLp.toLp 2 d
  ext ξ
  rw [TauCeti.mem_subdifferential_coe_iff, Set.mem_singleton_iff]
  refine ⟨fun h ↦ ?_, fun hξ y ↦ ?_⟩
  · have h1 := h (x₀ + (ξ - v))
    rw [add_sub_cancel_left, innerₗ_apply_apply, ← inner_toLp_eq_sum d x₀,
      ← inner_toLp_eq_sum d (x₀ + (ξ - v)), inner_add_right] at h1
    have hnorm : ‖ξ - v‖ ^ 2 ≤ 0 := by
      rw [← real_inner_self_eq_norm_sq, inner_sub_right]; linarith [real_inner_comm (ξ - v) v]
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm
      (by nlinarith [norm_nonneg (ξ - v)]) (norm_nonneg (ξ - v))))
  · subst hξ
    rw [innerₗ_apply_apply, ← inner_toLp_eq_sum d x₀, ← inner_toLp_eq_sum d y,
      inner_sub_left, real_inner_comm v y, real_inner_comm v x₀]
    linarith

/-- **Single-Path KKT & Subdifferential Optimality Theorem**: for any family of globally convex
period functionals `D · t : EuclideanSpace ℝ (Fin I) → ℝ`, if `xStar` minimizes
`singlePathFDivRisk φ δ (D x)` subject to `Δ ≤ ∑ i, μ i * x_i` (`Δ > 0`), then there exist
`lam ≥ 0`, an active maximizer `qStar ∈ fDivProbBall (uniformDist (Fin T)) φ δ`, and period
subgradients `ξ t ∈ ∂(D · t)(xStar)` satisfying complementary slackness and
`lam • WithLp.toLp 2 μ = ∑ t, qStar t • ξ t`. -/
theorem singlePathFDivRisk_kkt_subdiff {T I : ℕ} [NeZero T]
    {φ : ℝ → EReal} (hconv : Convex ℝ {r : ℝ × ℝ | φ r.1 ≤ (r.2 : EReal)})
    (hlsc : LowerSemicontinuous φ) (hbot : ∀ z, φ z ≠ ⊥)
    (hneg : ∀ z < 0, φ z = ⊤) (h1 : φ 1 = 0) {δ : ℝ} (hδ : 0 ≤ δ)
    {D : EuclideanSpace ℝ (Fin I) → Fin T → ℝ}
    (hD_conv : ∀ t : Fin T, ConvexOn ℝ Set.univ (fun x ↦ D x t))
    {μ : Fin I → ℝ} {Δ : ℝ} (hΔ : 0 < Δ) {xStar : EuclideanSpace ℝ (Fin I)}
    (hfeas : Δ ≤ ∑ i : Fin I, μ i * xStar.ofLp i)
    (hmin : IsMinOn (fun x ↦ singlePathFDivRisk φ δ (D x))
      {x : EuclideanSpace ℝ (Fin I) | Δ ≤ ∑ i : Fin I, μ i * x.ofLp i} xStar) :
    ∃ (lam : ℝ) (qStar : Fin T → ℝ) (ξ : Fin T → EuclideanSpace ℝ (Fin I)),
      0 ≤ lam ∧
      lam * (Δ - ∑ i : Fin I, μ i * xStar.ofLp i) = 0 ∧
      qStar ∈ fDivProbBall (uniformDist (Fin T)) φ δ ∧
      IsMaxOn (fun q : Fin T → ℝ ↦ ∑ t : Fin T, q t * D xStar t)
        (fDivProbBall (uniformDist (Fin T)) φ δ) qStar ∧
      singlePathFDivRisk φ δ (D xStar) = ∑ t : Fin T, qStar t * D xStar t ∧
      (∀ t : Fin T, ξ t ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin I)))
        (fun y ↦ (D y t : EReal)) xStar) ∧
      lam • WithLp.toLp 2 μ = ∑ t : Fin T, qStar t • ξ t := by
  set hp := isProbDist_uniformDist (Fin T)
  set P := fDivProbBall (uniformDist (Fin T)) φ δ
  set Φ : (Fin T → ℝ) → EuclideanSpace ℝ (Fin I) → ℝ := fun q y ↦ ∑ t : Fin T, q t * D y t
  have hP_ne : P.Nonempty := nonempty_fDivProbBall hp h1 hδ
  have hP_comp : IsCompact P := isCompact_fDivProbBall hp hlsc hbot δ
  have hP_conv : Convex ℝ P := convex_fDivProbBall hp hconv hbot δ
  have hP_nn : ∀ q ∈ P, ∀ t : Fin T, 0 ≤ q t :=
    fun q hq t ↦ (mem_fDivProbBall_iff.mp hq).1.nonneg t
  have hf₀_eq : (fun x ↦ singlePathFDivRisk φ δ (D x)) = supEnvelope P Φ := by
    ext x; rw [singlePathFDivRisk_eq_supEnvelope hconv hlsc hbot hneg h1 hδ (D x),
      supEnvelope_def, supEnvelope_def]
  have hf₀_conv : ConvexOn ℝ Set.univ (fun x ↦ singlePathFDivRisk φ δ (D x)) := by
    rw [hf₀_eq]
    refine convexOn_supEnvelope convex_univ hP_ne hP_comp
      (fun q hq ↦ convexOn_finset_sum_mul convex_univ Finset.univ
        (fun t _ ↦ hP_nn q hq t) (fun t _ ↦ hD_conv t))
      (fun x _ ↦ (by fun_prop :
        Continuous fun q : Fin T → ℝ ↦ ∑ t : Fin T, q t * D x t).continuousOn)
  set g : Unit → EuclideanSpace ℝ (Fin I) → ℝ := fun _ x ↦ Δ - ∑ i : Fin I, μ i * x.ofLp i
  have hg_conv : ∀ u : Unit, ConvexOn ℝ Set.univ (g u) := fun _ ↦
    ⟨convex_univ, fun x _ y _ a b _ _ hab ↦ le_of_eq (by
      simp only [g, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have hlin : (∑ i : Fin I, μ i * (a * x.ofLp i + b * y.ofLp i)) =
          a * (∑ i : Fin I, μ i * x.ofLp i) + b * (∑ i : Fin I, μ i * y.ofLp i) := by
        simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1 <;> exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hlin]; linear_combination Δ * hab.symm)⟩
  have hsl : TauCeti.HasSlaterCondition Set.univ g := by
    rw [TauCeti.hasSlaterCondition_iff]
    refine ⟨(2 : ℝ) • xStar, trivial, fun _ ↦ ?_⟩
    simp only [g, PiLp.smul_apply, smul_eq_mul]
    have h2 : (∑ i : Fin I, μ i * (2 * xStar.ofLp i)) = 2 * ∑ i : Fin I, μ i * xStar.ofLp i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    linarith
  have hfeas_set : TauCeti.ineqFeasibleSet Set.univ g =
      {x : EuclideanSpace ℝ (Fin I) | Δ ≤ ∑ i : Fin I, μ i * x.ofLp i} := by
    ext x; simp [TauCeti.mem_ineqFeasibleSet_iff, g]
  obtain ⟨lamBar, hsad⟩ := TauCeti.exists_isLagrangianSaddleOn_of_hasSlaterCondition
    convex_univ hf₀_conv hg_conv hsl (by rwa [hfeas_set]) (by rwa [hfeas_set])
  obtain ⟨_, hlam_nn, hcompl, hlag_min⟩ :=
    TauCeti.isLagrangianSaddleOn_iff_feasible_compl.mp hsad
  set lam := lamBar ()
  have hsub_mem : lam • WithLp.toLp 2 μ ∈
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin I)))
        (fun x ↦ (supEnvelope P Φ x : EReal)) xStar := by
    rw [← hf₀_eq, TauCeti.mem_subdifferential_coe_iff]
    intro y; have hle := hlag_min y trivial
    simp only [TauCeti.ineqLagrangian_def, Fintype.univ_punit, Finset.sum_singleton, g] at hle
    rw [innerₗ_apply_apply, real_inner_smul_right, inner_sub_left,
      real_inner_comm (WithLp.toLp 2 μ) y, real_inner_comm (WithLp.toLp 2 μ) xStar,
      inner_toLp_eq_sum, inner_toLp_eq_sum]
    linarith
  rw [subdifferential_innerₗ_supEnvelope_sum_mul_eq hP_ne hP_comp hP_nn hD_conv xStar] at hsub_mem
  set D_sub : Fin T → Set (EuclideanSpace ℝ (Fin I)) := fun t ↦
    TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin I)))
      (fun y ↦ (D y t : EReal)) xStar
  set S_sub : Set (EuclideanSpace ℝ (Fin I)) :=
    ⋃ q ∈ activeSupSet P Φ xStar, {u : EuclideanSpace ℝ (Fin I) |
      ∃ ξ : Fin T → EuclideanSpace ℝ (Fin I), (∀ t, ξ t ∈ D_sub t) ∧ u = ∑ t : Fin T, q t • ξ t}
  have hact_conv : Convex ℝ (activeSupSet P Φ xStar) := by
    intro q₁ hq₁ q₂ hq₂ a b ha hb hab
    rw [mem_activeSupSet_iff] at hq₁ hq₂ ⊢
    refine ⟨hP_conv hq₁.1 hq₂.1 ha hb hab, ?_⟩
    have hlin : Φ (a • q₁ + b • q₂) xStar = a * Φ q₁ xStar + b * Φ q₂ xStar := by
      simp only [Φ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
        Finset.mul_sum]
      congr 1 <;> exact Finset.sum_congr rfl fun t _ ↦ by ring
    rw [hlin, hq₁.2, hq₂.2, ← add_mul, hab, one_mul]
  have hS_conv : Convex ℝ S_sub := by
    intro u₁ hu₁ u₂ hu₂ a b ha hb hab
    simp only [S_sub, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop] at hu₁ hu₂ ⊢
    rcases hu₁ with ⟨q₁, hq₁, ξ₁, hξ₁, rfl⟩; rcases hu₂ with ⟨q₂, hq₂, ξ₂, hξ₂, rfl⟩
    classical
    let q : Fin T → ℝ := a • q₁ + b • q₂
    have hq_nn : ∀ t, 0 ≤ q t := fun t ↦ add_nonneg
      (mul_nonneg ha (hP_nn q₁ (mem_activeSupSet_iff.mp hq₁).1 t))
      (mul_nonneg hb (hP_nn q₂ (mem_activeSupSet_iff.mp hq₂).1 t))
    let ξ : Fin T → EuclideanSpace ℝ (Fin I) := fun t ↦
      if q t = 0 then ξ₁ t else ((a * q₁ t) / q t) • ξ₁ t + ((b * q₂ t) / q t) • ξ₂ t
    refine ⟨q, hact_conv hq₁ hq₂ ha hb hab, ξ, fun t ↦ ?_, ?_⟩
    · by_cases hqt : q t = 0
      · simp only [ξ, hqt, ↓reduceIte]; exact hξ₁ t
      · simp only [ξ, hqt, ↓reduceIte]
        have hqt_pos : 0 < q t := lt_of_le_of_ne (hq_nn t) (Ne.symm hqt)
        have h1' : 0 ≤ a * q₁ t := mul_nonneg ha (hP_nn q₁ (mem_activeSupSet_iff.mp hq₁).1 t)
        have h2' : 0 ≤ b * q₂ t := mul_nonneg hb (hP_nn q₂ (mem_activeSupSet_iff.mp hq₂).1 t)
        have hsum_coeff : a * q₁ t / q t + b * q₂ t / q t = 1 := by
          rw [← add_div, show a * q₁ t + b * q₂ t = q t from rfl, div_self hqt]
        exact (TauCeti.convex_subdifferential (innerₗ (EuclideanSpace ℝ (Fin I))) _ xStar)
          (hξ₁ t) (hξ₂ t) (div_nonneg h1' hqt_pos.le) (div_nonneg h2' hqt_pos.le) hsum_coeff
    · simp only [Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      by_cases hqt : q t = 0
      · have h1' : 0 ≤ a * q₁ t := mul_nonneg ha (hP_nn q₁ (mem_activeSupSet_iff.mp hq₁).1 t)
        have h2' : 0 ≤ b * q₂ t := mul_nonneg hb (hP_nn q₂ (mem_activeSupSet_iff.mp hq₂).1 t)
        have hqeq : a * q₁ t + b * q₂ t = 0 := hqt
        have ha0 : a * q₁ t = 0 := by linarith
        have hb0 : b * q₂ t = 0 := by linarith
        rw [hqt, zero_smul, smul_smul, smul_smul, ha0, hb0, zero_smul, zero_smul, add_zero]
      · simp only [ξ, hqt, ↓reduceIte, smul_add, smul_smul]
        rw [mul_div_cancel₀ _ hqt, mul_div_cancel₀ _ hqt]
  rw [hS_conv.convexHull_eq] at hsub_mem
  simp only [S_sub, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop] at hsub_mem
  obtain ⟨qStar, hqStar_act, ξ, hξ_mem, hsum_eq⟩ := hsub_mem
  have hcont_xStar : ContinuousOn (fun q : Fin T → ℝ ↦ Φ q xStar) P :=
    (by fun_prop : Continuous fun q : Fin T → ℝ ↦ ∑ t : Fin T, q t * D xStar t).continuousOn
  refine ⟨lam, qStar, ξ, hlam_nn (), hcompl (), (mem_activeSupSet_iff.mp hqStar_act).1,
    ((mem_activeSupSet_iff_isMaxOn hP_ne hP_comp hcont_xStar).mp hqStar_act).2, ?_, hξ_mem,
    hsum_eq⟩
  have heq := (mem_activeSupSet_iff.mp hqStar_act).2
  have h1' := congrFun hf₀_eq xStar
  dsimp only [Φ] at heq h1'; rw [h1', ← heq]

private lemma singlePath_capm_of_singleton_subdiff {T I : ℕ} [NeZero T]
    {φ : ℝ → EReal} (hconv : Convex ℝ {r : ℝ × ℝ | φ r.1 ≤ (r.2 : EReal)})
    (hlsc : LowerSemicontinuous φ) (hbot : ∀ z, φ z ≠ ⊥)
    (hneg : ∀ z < 0, φ z = ⊤) (h1 : φ 1 = 0) {δ : ℝ} (hδ : 0 ≤ δ)
    {D : EuclideanSpace ℝ (Fin I) → Fin T → ℝ}
    (hD_conv : ∀ t : Fin T, ConvexOn ℝ Set.univ (fun x ↦ D x t))
    {d : Fin T → Fin I → ℝ} {xStar : EuclideanSpace ℝ (Fin I)}
    (hD_sub : ∀ t : Fin T,
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin I)))
        (fun y ↦ (D y t : EReal)) xStar = {WithLp.toLp 2 (d t)})
    (hD_euler : ∀ t : Fin T, ∑ i : Fin I, d t i * xStar.ofLp i = D xStar t)
    {μ : Fin I → ℝ} {Δ : ℝ} (hΔ : 0 < Δ)
    (hfeas : Δ ≤ ∑ i : Fin I, μ i * xStar.ofLp i)
    (hmin : IsMinOn (fun x ↦ singlePathFDivRisk φ δ (D x))
      {x : EuclideanSpace ℝ (Fin I) | Δ ≤ ∑ i : Fin I, μ i * x.ofLp i} xStar)
    (hrisk_pos : 0 < singlePathFDivRisk φ δ (D xStar)) :
    ∃ qStar ∈ fDivProbBall (uniformDist (Fin T)) φ δ,
      IsMaxOn (fun q : Fin T → ℝ ↦ ∑ t : Fin T, q t * D xStar t)
        (fDivProbBall (uniformDist (Fin T)) φ δ) qStar ∧
      singlePathFDivRisk φ δ (D xStar) = ∑ t : Fin T, qStar t * D xStar t ∧
      (∑ j : Fin I, μ j * xStar.ofLp j = Δ) ∧
      ∀ i : Fin I,
        μ i = ((∑ t : Fin T, qStar t * d t i) / singlePathFDivRisk φ δ (D xStar)) *
          ∑ j : Fin I, μ j * xStar.ofLp j := by
  obtain ⟨lam, qStar, ξ, _, hcompl, hqStar_mem, hqStar_max, hqStar_att, hξ_mem, hsum_eq⟩ :=
    singlePathFDivRisk_kkt_subdiff hconv hlsc hbot hneg h1 hδ hD_conv hΔ hfeas hmin
  have hξ_eq (t : Fin T) : ξ t = WithLp.toLp 2 (d t) := by
    have ht := hξ_mem t; rw [hD_sub t, Set.mem_singleton_iff] at ht; exact ht
  have hcoord (i : Fin I) : ∑ t : Fin T, qStar t * d t i = lam * μ i := by
    have hi := congrArg (fun v : EuclideanSpace ℝ (Fin I) ↦ v.ofLp i) hsum_eq
    simpa only [PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul,
      WithLp.toLp_ofLp, hξ_eq] using hi.symm
  have hsum_euler :
      singlePathFDivRisk φ δ (D xStar) = lam * ∑ j : Fin I, μ j * xStar.ofLp j := by
    rw [hqStar_att]
    calc ∑ t : Fin T, qStar t * D xStar t
        = ∑ t : Fin T, qStar t * ∑ i : Fin I, d t i * xStar.ofLp i :=
          Finset.sum_congr rfl fun t _ ↦ by rw [hD_euler t]
      _ = ∑ i : Fin I, (∑ t : Fin T, qStar t * d t i) * xStar.ofLp i := by
          simp only [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun t _ ↦ by ring
      _ = ∑ i : Fin I, (lam * μ i) * xStar.ofLp i :=
          Finset.sum_congr rfl fun i _ ↦ by rw [hcoord i]
      _ = lam * ∑ j : Fin I, μ j * xStar.ofLp j := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hret_pos : 0 < ∑ j : Fin I, μ j * xStar.ofLp j := hΔ.trans_le hfeas
  have hlam_ne : lam ≠ 0 := fun h0 ↦ hrisk_pos.ne' (by rw [hsum_euler, h0, zero_mul])
  have htight : ∑ j : Fin I, μ j * xStar.ofLp j = Δ := by
    have hc := (mul_eq_zero.mp hcompl).resolve_left hlam_ne; linarith
  refine ⟨qStar, hqStar_mem, hqStar_max, hqStar_att, htight, fun i ↦ ?_⟩
  have hlam_eq : lam = singlePathFDivRisk φ δ (D xStar) / ∑ j : Fin I, μ j * xStar.ofLp j := by
    rw [hsum_euler, mul_div_cancel_right₀ _ hret_pos.ne']
  have hci := hcoord i; rw [hlam_eq] at hci
  field_simp [hrisk_pos.ne', hret_pos.ne'] at hci ⊢; linarith

/-! ### Section 5: Deviation-Based $f$-Betas, Hellinger Deviation Beta, and Deviation CAPM -/

/-- Single-path empirical mean return $\mathbb{E}[r^i] = \frac{1}{T}\sum_{t=1}^T r_t^i$ of
security $i$. -/
noncomputable def empiricalMeanReturn {T I : ℕ} (r : Fin T → Fin I → ℝ) (i : Fin I) : ℝ :=
  (T : ℝ)⁻¹ * ∑ t : Fin T, r t i

/-- Definitional equality for `empiricalMeanReturn`. -/
lemma empiricalMeanReturn_def {T I : ℕ} (r : Fin T → Fin I → ℝ) :
    empiricalMeanReturn r = fun i ↦ (T : ℝ)⁻¹ * ∑ t : Fin T, r t i := by rfl

/-- Coordinate evaluation of `empiricalMeanReturn`. -/
@[simp, grind =]
lemma empiricalMeanReturn_apply {T I : ℕ} (r : Fin T → Fin I → ℝ) (i : Fin I) :
    empiricalMeanReturn r i = (T : ℝ)⁻¹ * ∑ t : Fin T, r t i := by rfl

/-- Single-path empirical mean return $\mathbb{E}[r(x)] = \frac{1}{T}\sum_{t=1}^T \sum_{i=1}^I
r_t^i x_i$ of portfolio $x$. -/
noncomputable def empiricalPortfolioMeanReturn {T I : ℕ} (r : Fin T → Fin I → ℝ)
    (x : EuclideanSpace ℝ (Fin I)) : ℝ :=
  (T : ℝ)⁻¹ * ∑ t : Fin T, ∑ i : Fin I, r t i * x.ofLp i

/-- Definitional equality for `empiricalPortfolioMeanReturn`. -/
lemma empiricalPortfolioMeanReturn_def {T I : ℕ} (r : Fin T → Fin I → ℝ) :
    empiricalPortfolioMeanReturn r =
      fun x : EuclideanSpace ℝ (Fin I) ↦
        (T : ℝ)⁻¹ * ∑ t : Fin T, ∑ i : Fin I, r t i * x.ofLp i := by rfl

/-- Evaluation of `empiricalPortfolioMeanReturn`. -/
@[simp, grind =]
lemma empiricalPortfolioMeanReturn_apply {T I : ℕ} (r : Fin T → Fin I → ℝ)
    (x : EuclideanSpace ℝ (Fin I)) :
    empiricalPortfolioMeanReturn r x =
      (T : ℝ)⁻¹ * ∑ t : Fin T, ∑ i : Fin I, r t i * x.ofLp i := by rfl

/-- `empiricalPortfolioMeanReturn` equals the inner product $\sum_{i=1}^I \mathbb{E}[r^i] x_i$. -/
theorem empiricalPortfolioMeanReturn_eq_sum_mul {T I : ℕ} (r : Fin T → Fin I → ℝ)
    (x : EuclideanSpace ℝ (Fin I)) :
    empiricalPortfolioMeanReturn r x = ∑ i : Fin I, empiricalMeanReturn r i * x.ofLp i := by
  simp only [empiricalPortfolioMeanReturn_apply, empiricalMeanReturn_apply]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun t _ ↦ by ring

/-- Period-$t$ return deviation $d_t^i = \mathbb{E}[r^i] - r_t^i$ of security $i$ below its
empirical mean. -/
noncomputable def assetDeviation {T I : ℕ} (r : Fin T → Fin I → ℝ) (t : Fin T) (i : Fin I) : ℝ :=
  empiricalMeanReturn r i - r t i

/-- Definitional equality for `assetDeviation`. -/
lemma assetDeviation_def {T I : ℕ} (r : Fin T → Fin I → ℝ) :
    assetDeviation r = fun t i ↦ empiricalMeanReturn r i - r t i := by rfl

/-- Pointwise evaluation of `assetDeviation`. -/
@[simp, grind =]
lemma assetDeviation_apply {T I : ℕ} (r : Fin T → Fin I → ℝ) (t : Fin T) (i : Fin I) :
    assetDeviation r t i = empiricalMeanReturn r i - r t i := by rfl

/-- Period-$t$ return deviation $d_t(x) = \mathbb{E}[r(x)] - \sum_{i=1}^I r_t^i x_i$ of portfolio
$x$ below its empirical mean. -/
noncomputable def portfolioDeviation {T I : ℕ} (r : Fin T → Fin I → ℝ)
    (x : EuclideanSpace ℝ (Fin I)) (t : Fin T) : ℝ :=
  empiricalPortfolioMeanReturn r x - ∑ i : Fin I, r t i * x.ofLp i

/-- Definitional equality for `portfolioDeviation`. -/
lemma portfolioDeviation_def {T I : ℕ} (r : Fin T → Fin I → ℝ) :
    portfolioDeviation r = fun (x : EuclideanSpace ℝ (Fin I)) t ↦
      empiricalPortfolioMeanReturn r x - ∑ i : Fin I, r t i * x.ofLp i := by rfl

/-- Pointwise evaluation of `portfolioDeviation`. -/
@[simp, grind =]
lemma portfolioDeviation_apply {T I : ℕ} (r : Fin T → Fin I → ℝ)
    (x : EuclideanSpace ℝ (Fin I)) (t : Fin T) :
    portfolioDeviation r x t =
      empiricalPortfolioMeanReturn r x - ∑ i : Fin I, r t i * x.ofLp i := by rfl

/-- Portfolio deviation decomposes linearly into asset deviations:
$d_t(x) = \sum_{i=1}^I d_t^i x_i$. -/
theorem portfolioDeviation_eq_sum_assetDeviation {T I : ℕ} (r : Fin T → Fin I → ℝ)
    (x : EuclideanSpace ℝ (Fin I)) (t : Fin T) :
    portfolioDeviation r x t = ∑ i : Fin I, assetDeviation r t i * x.ofLp i := by
  rw [portfolioDeviation_apply, empiricalPortfolioMeanReturn_eq_sum_mul, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [assetDeviation_apply, sub_mul]

/-- Cash-shift identity relating portfolio deviation to portfolio loss plus empirical mean return:
$d_t(x) = (-\sum_i r_t^i x_i) + \mathbb{E}[r(x)]$. -/
theorem portfolioDeviation_eq_loss_add_mean {T I : ℕ} (r : Fin T → Fin I → ℝ)
    (x : EuclideanSpace ℝ (Fin I)) (t : Fin T) :
    portfolioDeviation r x t = (-∑ i : Fin I, r t i * x.ofLp i) +
      empiricalPortfolioMeanReturn r x := by
  rw [portfolioDeviation_apply]; ring

/-- Scalar homogeneity of `portfolioDeviation` in portfolio weights $x$. -/
theorem portfolioDeviation_smul {T I : ℕ} (r : Fin T → Fin I → ℝ) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin I)) (t : Fin T) :
    portfolioDeviation r (c • x) t = c * portfolioDeviation r x t := by
  simp only [portfolioDeviation_eq_sum_assetDeviation, PiLp.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Empirical deviations are centered: for $T > 0$ (`[NeZero T]`),
$\sum_{t=1}^T d_t(x) = 0$. -/
theorem sum_portfolioDeviation_eq_zero {T I : ℕ} [NeZero T] (r : Fin T → Fin I → ℝ)
    (x : EuclideanSpace ℝ (Fin I)) :
    ∑ t : Fin T, portfolioDeviation r x t = 0 := by
  have hT_ne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne T)
  simp only [portfolioDeviation_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, empiricalPortfolioMeanReturn_apply]
  field_simp [hT_ne]; ring

/-- **Nonnegativity of $f$-Divergence Induced Deviation Risk**: because `portfolioDeviation r x`
has empirical mean zero, `0 ≤ singlePathFDivRisk φ δ (portfolioDeviation r x)` holds for every
portfolio $x$ and every $\delta \ge 0$. -/
theorem singlePathFDivRisk_portfolioDeviation_nonneg {T I : ℕ} [NeZero T]
    {φ : ℝ → EReal} (hconv : Convex ℝ {r : ℝ × ℝ | φ r.1 ≤ (r.2 : EReal)})
    (hlsc : LowerSemicontinuous φ) (hbot : ∀ z, φ z ≠ ⊥)
    (hneg : ∀ z < 0, φ z = ⊤) (h1 : φ 1 = 0) {δ : ℝ} (hδ : 0 ≤ δ)
    (r : Fin T → Fin I → ℝ) (x : EuclideanSpace ℝ (Fin I)) :
    0 ≤ singlePathFDivRisk φ δ (portfolioDeviation r x) := by
  have hsand :=
    (empirical_singlePathFDivRisk_sandwich hconv hlsc hbot hneg h1 hδ (portfolioDeviation r x)).1
  rwa [sum_portfolioDeviation_eq_zero, zero_div] at hsand

/-- Single-path **deviation-based $f$-Beta**
$\beta_{\phi,\delta}^{i,\mathrm{dev}} = \frac{\sum_{t=1}^T q_t^\star d_t^i}
{\rho_{\phi,\delta}(d^M)}$. -/
noncomputable def deviationFBeta {T I : ℕ} [NeZero T] (φ : ℝ → EReal) (δ : ℝ)
    (r : Fin T → Fin I → ℝ) (xStar : EuclideanSpace ℝ (Fin I)) (qStar : Fin T → ℝ)
    (i : Fin I) : ℝ :=
  (∑ t : Fin T, qStar t * assetDeviation r t i) /
    singlePathFDivRisk φ δ (portfolioDeviation r xStar)

/-- Definitional equality for `deviationFBeta`. -/
lemma deviationFBeta_def {T I : ℕ} [NeZero T] (φ : ℝ → EReal) (δ : ℝ)
    (r : Fin T → Fin I → ℝ) (xStar : EuclideanSpace ℝ (Fin I)) (qStar : Fin T → ℝ) :
    deviationFBeta φ δ r xStar qStar = fun i ↦
      (∑ t : Fin T, qStar t * assetDeviation r t i) /
        singlePathFDivRisk φ δ (portfolioDeviation r xStar) := by rfl

/-- Coordinate evaluation of `deviationFBeta`. -/
@[simp, grind =]
lemma deviationFBeta_apply {T I : ℕ} [NeZero T] (φ : ℝ → EReal) (δ : ℝ)
    (r : Fin T → Fin I → ℝ) (xStar : EuclideanSpace ℝ (Fin I)) (qStar : Fin T → ℝ)
    (i : Fin I) :
    deviationFBeta φ δ r xStar qStar i =
      (∑ t : Fin T, qStar t * assetDeviation r t i) /
        singlePathFDivRisk φ δ (portfolioDeviation r xStar) := by rfl

/-- Single-path **deviation-based Hellinger-Beta** $\beta_{H^2,\delta}^{i,\mathrm{dev}} =
\frac{\sum_{t=1}^T q_t^\star d_t^i}{\rho_{H^2,\delta}(d^M)}$ induced by `hellingerHalfGen`. -/
noncomputable def deviationHellingerBeta {T I : ℕ} [NeZero T] (δ : ℝ)
    (r : Fin T → Fin I → ℝ) (xStar : EuclideanSpace ℝ (Fin I)) (qStar : Fin T → ℝ)
    (i : Fin I) : ℝ :=
  deviationFBeta hellingerHalfGen δ r xStar qStar i

/-- Definitional equality for `deviationHellingerBeta`. -/
lemma deviationHellingerBeta_def {T I : ℕ} [NeZero T] (δ : ℝ)
    (r : Fin T → Fin I → ℝ) (xStar : EuclideanSpace ℝ (Fin I)) (qStar : Fin T → ℝ) :
    deviationHellingerBeta δ r xStar qStar =
      deviationFBeta hellingerHalfGen δ r xStar qStar := by rfl

/-- Coordinate evaluation of `deviationHellingerBeta`. -/
@[simp, grind =]
lemma deviationHellingerBeta_apply {T I : ℕ} [NeZero T] (δ : ℝ)
    (r : Fin T → Fin I → ℝ) (xStar : EuclideanSpace ℝ (Fin I)) (qStar : Fin T → ℝ)
    (i : Fin I) :
    deviationHellingerBeta δ r xStar qStar i =
      deviationFBeta hellingerHalfGen δ r xStar qStar i := by rfl

/-- Portfolio-weighted sum of `deviationFBeta` equals `1` whenever `qStar` attains a nonzero
portfolio deviation risk $\rho_{\phi,\delta}(d(x^\star)) \ne 0$. -/
theorem sum_mul_deviationFBeta_eq_one {T I : ℕ} [NeZero T] (φ : ℝ → EReal) (δ : ℝ)
    (r : Fin T → Fin I → ℝ) (xStar : EuclideanSpace ℝ (Fin I)) (qStar : Fin T → ℝ)
    (hatt : singlePathFDivRisk φ δ (portfolioDeviation r xStar) =
      ∑ t : Fin T, qStar t * portfolioDeviation r xStar t)
    (hnz : singlePathFDivRisk φ δ (portfolioDeviation r xStar) ≠ 0) :
    ∑ i : Fin I, xStar.ofLp i * deviationFBeta φ δ r xStar qStar i = 1 := by
  simp only [deviationFBeta_apply, mul_div_assoc', ← Finset.sum_div]
  have hnum : (∑ i : Fin I, xStar.ofLp i * ∑ t : Fin T, qStar t * assetDeviation r t i) =
      singlePathFDivRisk φ δ (portfolioDeviation r xStar) := by
    rw [hatt]
    simp only [Finset.mul_sum, portfolioDeviation_eq_sum_assetDeviation]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hnum, div_self hnz]

/-- **Deviation CAPM Optimality Theorem (General Excess-Return Form)**: if $x^\star$ minimizes the
$f$-divergence deviation risk $\rho_{\phi,\delta}(d(x))$ subject to expected excess return
$\sum_{i=1}^I (\mathbb{E}[r^i] - r_f) x_i \ge \Delta$ over risk-free rate $r_f$ with $\Delta > 0$
and positive optimal deviation risk $\rho_{\phi,\delta}(d(x^\star)) > 0$, then there exists an
optimal risk identifier $q^\star \in \mathcal{Q}_{\phi,\delta}(\bar{p})$ attaining
$\rho_{\phi,\delta}(d(x^\star))$ such that the excess-return constraint is tight at $x^\star$ and
$\mathbb{E}[r^i] - r_f = \beta_{\phi,\delta}^{i,\mathrm{dev}} \sum_{j=1}^I
(\mathbb{E}[r^j] - r_f) x_j^\star$ for every security $i$. -/
theorem deviation_capm_excess {T I : ℕ} [NeZero T]
    {φ : ℝ → EReal} (hconv : Convex ℝ {r : ℝ × ℝ | φ r.1 ≤ (r.2 : EReal)})
    (hlsc : LowerSemicontinuous φ) (hbot : ∀ z, φ z ≠ ⊥)
    (hneg : ∀ z < 0, φ z = ⊤) (h1 : φ 1 = 0) {δ : ℝ} (hδ : 0 ≤ δ)
    (r : Fin T → Fin I → ℝ) (r_f : ℝ) {Δ : ℝ} (hΔ : 0 < Δ)
    {xStar : EuclideanSpace ℝ (Fin I)}
    (hfeas : Δ ≤ ∑ i : Fin I, (empiricalMeanReturn r i - r_f) * xStar.ofLp i)
    (hmin : IsMinOn (fun x ↦ singlePathFDivRisk φ δ (portfolioDeviation r x))
      {x : EuclideanSpace ℝ (Fin I) |
        Δ ≤ ∑ i : Fin I, (empiricalMeanReturn r i - r_f) * x.ofLp i} xStar)
    (hrisk_pos : 0 < singlePathFDivRisk φ δ (portfolioDeviation r xStar)) :
    ∃ qStar ∈ fDivProbBall (uniformDist (Fin T)) φ δ,
      IsMaxOn (fun q : Fin T → ℝ ↦ ∑ t : Fin T, q t * portfolioDeviation r xStar t)
        (fDivProbBall (uniformDist (Fin T)) φ δ) qStar ∧
      singlePathFDivRisk φ δ (portfolioDeviation r xStar) =
        ∑ t : Fin T, qStar t * portfolioDeviation r xStar t ∧
      (∑ j : Fin I, (empiricalMeanReturn r j - r_f) * xStar.ofLp j = Δ) ∧
      ∀ i : Fin I,
        empiricalMeanReturn r i - r_f =
          deviationFBeta φ δ r xStar qStar i *
            ∑ j : Fin I, (empiricalMeanReturn r j - r_f) * xStar.ofLp j := by
  have hD_conv : ∀ t : Fin T, ConvexOn ℝ Set.univ (fun x ↦ portfolioDeviation r x t) := fun t ↦ by
    refine ⟨convex_univ, fun x _ y _ a b _ _ _ ↦ le_of_eq ?_⟩
    simp only [portfolioDeviation_eq_sum_assetDeviation, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1 <;> exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hD_sub : ∀ t : Fin T,
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin I)))
        (fun y ↦ (portfolioDeviation r y t : EReal)) xStar =
      {WithLp.toLp 2 (assetDeviation r t)} := fun t ↦ by
    have heq : (fun y ↦ (portfolioDeviation r y t : EReal)) =
        fun y : EuclideanSpace ℝ (Fin I) ↦
          ((∑ i : Fin I, assetDeviation r t i * y.ofLp i : ℝ) : EReal) :=
      funext fun y ↦ by rw [portfolioDeviation_eq_sum_assetDeviation]
    rw [heq]; exact subdifferential_linear_toLp (assetDeviation r t) xStar
  have hD_euler : ∀ t : Fin T,
      ∑ i : Fin I, assetDeviation r t i * xStar.ofLp i = portfolioDeviation r xStar t :=
    fun t ↦ (portfolioDeviation_eq_sum_assetDeviation r xStar t).symm
  obtain ⟨qStar, hq, hmax, hatt, htight, hcapm⟩ :=
    singlePath_capm_of_singleton_subdiff hconv hlsc hbot hneg h1 hδ hD_conv hD_sub hD_euler
      hΔ hfeas hmin hrisk_pos
  exact ⟨qStar, hq, hmax, hatt, htight, fun i ↦ by rw [deviationFBeta_apply]; exact hcapm i⟩

/-- **Deviation CAPM Security Market Line**: for a fully invested market portfolio
($\sum_{j=1}^I x_j^\star = 1$) minimizing $f$-divergence deviation risk subject to expected excess
return $\sum_{i=1}^I (\mathbb{E}[r^i] - r_f) x_i \ge \Delta > 0$ with positive optimal deviation
risk, there exists an optimal $q^\star \in \mathcal{Q}_{\phi,\delta}(\bar{p})$ such that
$\mathbb{E}[r^i] - r_f = \beta_{\phi,\delta}^{i,\mathrm{dev}} (\mathbb{E}[r(x^\star)] - r_f)$ for
every security $i$. -/
theorem deviation_capm {T I : ℕ} [NeZero T]
    {φ : ℝ → EReal} (hconv : Convex ℝ {r : ℝ × ℝ | φ r.1 ≤ (r.2 : EReal)})
    (hlsc : LowerSemicontinuous φ) (hbot : ∀ z, φ z ≠ ⊥)
    (hneg : ∀ z < 0, φ z = ⊤) (h1 : φ 1 = 0) {δ : ℝ} (hδ : 0 ≤ δ)
    (r : Fin T → Fin I → ℝ) (r_f : ℝ) {Δ : ℝ} (hΔ : 0 < Δ)
    {xStar : EuclideanSpace ℝ (Fin I)} (hbudget : ∑ j : Fin I, xStar.ofLp j = 1)
    (hfeas : Δ ≤ ∑ i : Fin I, (empiricalMeanReturn r i - r_f) * xStar.ofLp i)
    (hmin : IsMinOn (fun x ↦ singlePathFDivRisk φ δ (portfolioDeviation r x))
      {x : EuclideanSpace ℝ (Fin I) |
        Δ ≤ ∑ i : Fin I, (empiricalMeanReturn r i - r_f) * x.ofLp i} xStar)
    (hrisk_pos : 0 < singlePathFDivRisk φ δ (portfolioDeviation r xStar)) :
    ∃ qStar ∈ fDivProbBall (uniformDist (Fin T)) φ δ,
      IsMaxOn (fun q : Fin T → ℝ ↦ ∑ t : Fin T, q t * portfolioDeviation r xStar t)
        (fDivProbBall (uniformDist (Fin T)) φ δ) qStar ∧
      singlePathFDivRisk φ δ (portfolioDeviation r xStar) =
        ∑ t : Fin T, qStar t * portfolioDeviation r xStar t ∧
      ∀ i : Fin I,
        empiricalMeanReturn r i - r_f =
          deviationFBeta φ δ r xStar qStar i * (empiricalPortfolioMeanReturn r xStar - r_f) := by
  obtain ⟨qStar, hq, hmax, hatt, _, hcapm⟩ :=
    deviation_capm_excess hconv hlsc hbot hneg h1 hδ r r_f hΔ hfeas hmin hrisk_pos
  have hexcess : (∑ j : Fin I, (empiricalMeanReturn r j - r_f) * xStar.ofLp j) =
      empiricalPortfolioMeanReturn r xStar - r_f := by
    simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hbudget, mul_one,
      empiricalPortfolioMeanReturn_eq_sum_mul]
  exact ⟨qStar, hq, hmax, hatt, fun i ↦ by rw [← hexcess]; exact hcapm i⟩

/-- **Deviation Hellinger-Beta CAPM Security Market Line**: specializing `deviation_capm` to
`hellingerHalfGen` (`\eqref{hbeta_dev}`, `main_revised.tex` L445) yields an optimal Hellinger-ball
perturbation `qStar` pricing every security via `deviationHellingerBeta` without auxiliary
regularity hypotheses. -/
theorem deviationHellingerBeta_capm {T I : ℕ} [NeZero T] {δ : ℝ} (hδ : 0 ≤ δ)
    (r : Fin T → Fin I → ℝ) (r_f : ℝ) {Δ : ℝ} (hΔ : 0 < Δ)
    {xStar : EuclideanSpace ℝ (Fin I)} (hbudget : ∑ j : Fin I, xStar.ofLp j = 1)
    (hfeas : Δ ≤ ∑ i : Fin I, (empiricalMeanReturn r i - r_f) * xStar.ofLp i)
    (hmin : IsMinOn (fun x ↦ singlePathFDivRisk hellingerHalfGen δ (portfolioDeviation r x))
      {x : EuclideanSpace ℝ (Fin I) |
        Δ ≤ ∑ i : Fin I, (empiricalMeanReturn r i - r_f) * x.ofLp i} xStar)
    (hrisk_pos :
      0 < singlePathFDivRisk hellingerHalfGen δ (portfolioDeviation r xStar)) :
    ∃ qStar ∈ fDivProbBall (uniformDist (Fin T)) hellingerHalfGen δ,
      IsMaxOn (fun q : Fin T → ℝ ↦ ∑ t : Fin T, q t * portfolioDeviation r xStar t)
        (fDivProbBall (uniformDist (Fin T)) hellingerHalfGen δ) qStar ∧
      singlePathFDivRisk hellingerHalfGen δ (portfolioDeviation r xStar) =
        ∑ t : Fin T, qStar t * portfolioDeviation r xStar t ∧
      ∀ i : Fin I,
        empiricalMeanReturn r i - r_f =
          deviationHellingerBeta δ r xStar qStar i *
            (empiricalPortfolioMeanReturn r xStar - r_f) := by
  obtain ⟨hconv, hlsc, hbot, hneg, h1⟩ := hellingerHalfGen_reg
  obtain ⟨qStar, hq, hmax, hatt, hcapm⟩ :=
    deviation_capm hconv hlsc hbot hneg h1 hδ r r_f hΔ hbudget hfeas hmin hrisk_pos
  exact ⟨qStar, hq, hmax, hatt, fun i ↦ by rw [deviationHellingerBeta_apply]; exact hcapm i⟩

/-! ### Non-Vacuity Witness for Deviation CAPM -/

/-- **Concrete Two-Asset Deviation-CAPM Witness**: on a 2-asset, 3-period market with
total-variation generator $\phi(z) = |z - 1|/2$ (`z ≥ 0`), radius $\delta = 1/3 > 0$,
non-collinear returns $r_0 = (0, 10)$, $r_1 = (6, 4)$, $r_2 = (0, -2)$ (distinct empirical means
$2 \ne 4$), risk-free rate $r_f = 1$, target excess return $\Delta = 2 > 0$, and portfolio
$x^\star = (1/2, 1/2)$, every hypothesis of `deviation_capm` holds simultaneously with positive
optimal deviation risk `2 > 0`, optimal perturbation $q^\star = (1/6, 1/6, 2/3)$, distinct
deviation betas $\beta^{0,\mathrm{dev}} = 1/2$ and $\beta^{1,\mathrm{dev}} = 3/2$, the
Security Market Line equation for both assets, and portfolio-weighted beta sum `1`. -/
theorem deviation_capm_two_asset_witness :
    let φ : ℝ → EReal := fun z ↦ if z < 0 then ⊤ else ((|z - 1| / 2 : ℝ) : EReal)
    let r : Fin 3 → Fin 2 → ℝ := fun t ↦
      if t = 0 then ![0, 10] else if t = 1 then ![6, 4] else ![0, -2]
    let xStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 1 / 2]
    let qStar : Fin 3 → ℝ := ![1 / 6, 1 / 6, 2 / 3]
    empiricalMeanReturn r 0 = 2 ∧
      empiricalMeanReturn r 1 = 4 ∧
      ∑ j : Fin 2, xStar.ofLp j = 1 ∧
      empiricalPortfolioMeanReturn r xStar = 3 ∧
      ∑ i : Fin 2, (empiricalMeanReturn r i - 1) * xStar.ofLp i = 2 ∧
      singlePathFDivRisk φ (1 / 3) (portfolioDeviation r xStar) = 2 ∧
      IsMinOn (fun x ↦ singlePathFDivRisk φ (1 / 3) (portfolioDeviation r x))
        {x : EuclideanSpace ℝ (Fin 2) |
          2 ≤ ∑ i : Fin 2, (empiricalMeanReturn r i - 1) * x.ofLp i} xStar ∧
      qStar ∈ fDivProbBall (uniformDist (Fin 3)) φ (1 / 3) ∧
      IsMaxOn (fun q : Fin 3 → ℝ ↦ ∑ t : Fin 3, q t * portfolioDeviation r xStar t)
        (fDivProbBall (uniformDist (Fin 3)) φ (1 / 3)) qStar ∧
      deviationFBeta φ (1 / 3) r xStar qStar 0 = 1 / 2 ∧
      deviationFBeta φ (1 / 3) r xStar qStar 1 = 3 / 2 ∧
      (∀ i : Fin 2, empiricalMeanReturn r i - 1 =
        deviationFBeta φ (1 / 3) r xStar qStar i * (empiricalPortfolioMeanReturn r xStar - 1)) ∧
      ∑ i : Fin 2, xStar.ofLp i * deviationFBeta φ (1 / 3) r xStar qStar i = 1 := by
  intro φ r xStar qStar
  have hφ_eq : φ = tvPhi := tvPhi_def.symm
  have hδ : (0 : ℝ) ≤ 1 / 3 := by norm_num
  have hq_mem : qStar ∈ fDivProbBall (uniformDist (Fin 3)) tvPhi (1 / 3) :=
    tvPhi_fin3_mem (fun t ↦ by fin_cases t <;> norm_num [qStar]) (by simp [qStar]; norm_num)
      (by simp [qStar]; norm_num)
  have hmean0 : empiricalMeanReturn r 0 = 2 := by
    simp only [empiricalMeanReturn_apply, Fin.sum_univ_three]; dsimp [r]; norm_num
  have hmean1 : empiricalMeanReturn r 1 = 4 := by
    simp only [empiricalMeanReturn_apply, Fin.sum_univ_three]; dsimp [r]; norm_num
  have hbudget : ∑ j : Fin 2, xStar.ofLp j = 1 := by
    simp only [Fin.sum_univ_two]; dsimp [xStar]; norm_num
  have hpmean : empiricalPortfolioMeanReturn r xStar = 3 := by
    rw [empiricalPortfolioMeanReturn_eq_sum_mul, Fin.sum_univ_two, hmean0, hmean1]
    dsimp [xStar]; norm_num
  have hexcess_x (x : EuclideanSpace ℝ (Fin 2)) :
      ∑ i : Fin 2, (empiricalMeanReturn r i - 1) * x.ofLp i = x.ofLp 0 + 3 * x.ofLp 1 := by
    rw [Fin.sum_univ_two, hmean0, hmean1]; ring
  have hexcess_star : ∑ i : Fin 2, (empiricalMeanReturn r i - 1) * xStar.ofLp i = 2 := by
    rw [hexcess_x]; dsimp [xStar]; norm_num
  have hd00 : assetDeviation r 0 0 = 2 := by rw [assetDeviation_apply, hmean0]; simp [r]
  have hd10 : assetDeviation r 1 0 = -4 := by rw [assetDeviation_apply, hmean0]; simp [r]; norm_num
  have hd20 : assetDeviation r 2 0 = 2 := by rw [assetDeviation_apply, hmean0]; simp [r]
  have hd01 : assetDeviation r 0 1 = -6 := by
    rw [assetDeviation_apply, hmean1]; simp [r]; norm_num
  have hd11 : assetDeviation r 1 1 = 0 := by rw [assetDeviation_apply, hmean1]; simp [r]
  have hd21 : assetDeviation r 2 1 = 6 := by rw [assetDeviation_apply, hmean1]; simp [r]; norm_num
  have hdev_x (x : EuclideanSpace ℝ (Fin 2)) (t : Fin 3) : portfolioDeviation r x t =
      assetDeviation r t 0 * x.ofLp 0 + assetDeviation r t 1 * x.ofLp 1 := by
    rw [portfolioDeviation_eq_sum_assetDeviation, Fin.sum_univ_two]
  have hdev_star0 : portfolioDeviation r xStar 0 = -2 := by
    rw [hdev_x, hd00, hd01]; dsimp [xStar]; norm_num
  have hdev_star1 : portfolioDeviation r xStar 1 = -2 := by
    rw [hdev_x, hd10, hd11]; dsimp [xStar]; norm_num
  have hdev_star2 : portfolioDeviation r xStar 2 = 4 := by
    rw [hdev_x, hd20, hd21]; dsimp [xStar]; norm_num
  have hub_star : ∀ q ∈ fDivProbBall (uniformDist (Fin 3)) tvPhi (1 / 3),
      ∑ t : Fin 3, q t * portfolioDeviation r xStar t ≤ 2 := fun q hq ↦ by
    have hq2 := tvPhi_fin3_q2_le hq
    have hsum := (mem_fDivProbBall_iff.mp hq).1.sum_eq_one
    rw [Fin.sum_univ_three] at hsum ⊢
    rw [hdev_star0, hdev_star1, hdev_star2]; linarith
  have hval_qStar : ∑ t : Fin 3, qStar t * portfolioDeviation r xStar t = 2 := by
    rw [Fin.sum_univ_three, hdev_star0, hdev_star1, hdev_star2]; dsimp [qStar]; norm_num
  have hrisk_star : singlePathFDivRisk φ (1 / 3) (portfolioDeviation r xStar) = 2 := by
    rw [hφ_eq]; exact fin3_tvPhi_risk_eq_of_attained hδ _ qStar hq_mem hval_qStar hub_star
  have hrisk_lb (x : EuclideanSpace ℝ (Fin 2)) :
      x.ofLp 0 + 3 * x.ofLp 1 ≤ singlePathFDivRisk tvPhi (1 / 3) (portfolioDeviation r x) := by
    have hle := fin3_le_singlePathFDivRisk_tvPhi hδ (portfolioDeviation r x) hq_mem
    have hval : ∑ t : Fin 3, qStar t * portfolioDeviation r x t = x.ofLp 0 + 3 * x.ofLp 1 := by
      rw [Fin.sum_univ_three, hdev_x x 0, hdev_x x 1, hdev_x x 2, hd00, hd01, hd10, hd11, hd20,
        hd21]
      dsimp [qStar]; ring
    linarith
  have hb0 : deviationFBeta φ (1 / 3) r xStar qStar 0 = 1 / 2 := by
    rw [deviationFBeta_apply, hrisk_star, Fin.sum_univ_three, hd00, hd10, hd20]
    dsimp [qStar]; norm_num
  have hb1 : deviationFBeta φ (1 / 3) r xStar qStar 1 = 3 / 2 := by
    rw [deviationFBeta_apply, hrisk_star, Fin.sum_univ_three, hd01, hd11, hd21]
    dsimp [qStar]; norm_num
  refine ⟨hmean0, hmean1, hbudget, hpmean, hexcess_star, hrisk_star, fun x hx ↦ ?_, hφ_eq ▸ hq_mem,
    fun q hq ↦ (hub_star q (hφ_eq ▸ hq)).trans_eq hval_qStar.symm, hb0, hb1, fun i ↦ ?_, ?_⟩
  · dsimp only; rw [hrisk_star, hφ_eq, Set.mem_ofPred_eq, hexcess_x] at *; linarith [hrisk_lb x]
  · fin_cases i
    · dsimp only [Fin.zero_eta, Fin.isValue]; rw [hmean0, hb0, hpmean]; norm_num
    · dsimp only [Fin.mk_one, Fin.isValue]; rw [hmean1, hb1, hpmean]; norm_num
  · rw [Fin.sum_univ_two, hb0, hb1]; dsimp [xStar]; norm_num

end Papers.arxiv_2302_00452
