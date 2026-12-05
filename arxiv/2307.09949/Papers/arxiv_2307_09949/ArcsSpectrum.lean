module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Balázs Gerencsér, Julien M. Hendrickx,
   "Improved Mixing Rates of Directed Cycles with Additional Sparse Interconnections",
   arXiv:2307.09949, https://arxiv.org/abs/2307.09949. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_09949.Conditioning
public import Papers.arxiv_2307_09949.LargeAngles
public import Papers.arxiv_2307_09949.LowDimensional
public import Papers.arxiv_2307_09949.SparseWitness

import Mathlib.Analysis.Complex.Exponential

/-!
# Spectral Gap Lower Bounds for the Reconnected Arcs Model

This module establishes the quantitative tail bounds and asymptotic almost sure spectral gap lower
bound for the random transition matrix $G_L(A)$ (`reconnectedArcsMatrix`) of the reconnected arcs
model with independent $\mathrm{Geo}(1/L)$ arc lengths (`arcLengthLaw`) and allowable symmetric
doubly stochastic interconnection matrices $A \in \mathcal{A}_{c,\alpha}$ (`classA`) from
`arXiv:2307.09949`, proved completely in Lean under standard Lean axioms.

First, combining the deterministic small-angle empirical moment criterion from `LowDimensional`
with the Chebyshev first- and second-moment concentration inequalities from `Conditioning`, we prove
small-angle eigenvalue exclusion in $\mathcal{B}_\gamma$ (`smallAngleRegion`) purely from
low-dimensional and moment estimates without appealing to large-angle analysis. Second, combining
the normalized trace polynomial proximity bound $\|1 - P(\mu)\| \le \sqrt{\delta_k}$ from
`LowDimensional` with the disjoint-block anti-concentration tail bound on $\mathrm{Re}(P(\mu))$ over
$\mathcal{U}_\gamma$ (`largeAngleRegion`) from `LargeAngles`, we establish large-angle eigenvalue
exclusion with explicit stretched-exponential plus polynomial tail bounds reusable under
conditioning on $\sum_{i=1}^k L_i = n$. Third, we bridge exclusion of complex eigenvalues from
$\mathcal{R}_\gamma = \mathcal{B}_\gamma \cup \mathcal{U}_\gamma$ (`forbiddenRegion`) to the
absolute spectral gap $\lambda(G_L(A)) \ge (L \log^\gamma k)^{-1}$, prove the main asymptotic almost
sure spectral gap theorem for $G_L(A)$, and verify joint hypothesis non-vacuity on both dense
(`uniformMatrix`) and sparse (`lazyHypercubeMatrix`) expander families.

## Main declarations

* **Exponential-over-polylogarithmic tail decay**:
  `tendsto_rpow_mul_exp_neg_div_log_rpow_zero`, `tendsto_exp_neg_div_log_rpow_zero`.
* **Small-angle impossibility for $G_L(A)$**:
  `exists_measureReal_not_disjoint_smallAngleRegion_arcs_le`,
  `prop_imposs_small_angles_arclength_of_gt_three_pi`,
  `prop_imposs_small_angles_arclength`.
* **Large-angle impossibility for $G_L(A)$**:
  `exists_measureReal_not_disjoint_largeAngleRegion_arcs_le`,
  `prp_largeangle_main_arcs`.
* **Deterministic spectral-gap bridge and main theorem for $G_L(A)$**:
  `le_spectralGap_reconnectedArcsMatrix_of_disjoint_forbiddenRegion`,
  `exists_measureReal_not_disjoint_forbiddenRegion_arcs_le`,
  `exists_measureReal_spectralGap_reconnectedArcsMatrix_ge`,
  `thm_indep`.
* **Dense and sparse intended-domain witnesses**:
  `exists_dense_witness_thm_indep`, `exists_sparse_witness_thm_indep`.

## Source correspondence

Source file: `main_arXiv.tex` (`arXiv:2307.09949`):

* Proposition 15 (`\label{prop:imposs_small_angles_arclength}`, Section 4.2, lines 558–568):
  `exists_measureReal_not_disjoint_smallAngleRegion_arcs_le`,
  `prop_imposs_small_angles_arclength_of_gt_three_pi`,
  `prop_imposs_small_angles_arclength`.
* Proposition 19 (`\label{prp:largeangle_main}`, first part, Section 5, lines 723–726 and 851–870):
  `exists_measureReal_not_disjoint_largeAngleRegion_arcs_le`,
  `prp_largeangle_main_arcs`.
* Theorem 5 (`\label{thm:indep}`, Section 2.2, lines 166–172, and Section 5.2, lines 877–879):
  `le_spectralGap_reconnectedArcsMatrix_of_disjoint_forbiddenRegion`,
  `exists_measureReal_not_disjoint_forbiddenRegion_arcs_le`,
  `exists_measureReal_spectralGap_reconnectedArcsMatrix_ge`,
  `thm_indep`, `exists_dense_witness_thm_indep`, `exists_sparse_witness_thm_indep`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators Matrix ENNReal NNReal Topology
open Filter Finset MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2307_09949

/-! ### 1. Parameter Ratio Bounds and Stretched-Exponential Decay Helpers -/

private lemma deltaParam_le_two_mul_epsParam_div_deltaGap {c α M γ : ℝ} {k : ℕ}
    (hc : 0 < c) (hM : 0 < M) (hk : 2 ≤ k) {A : Matrix (Fin k) (Fin k) ℝ}
    (hA : A ∈ classA c α k) (hratio : epsParam M γ k / deltaGap c α k ≤ 1 / 2) :
    0 ≤ deltaParam c α M γ k ∧
      deltaParam c α M γ k ≤ 2 * (epsParam M γ k / deltaGap c α k) := by
  have hk1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (show 1 < k by omega)
  have hlog_pos : 0 < Real.log (k : ℝ) := Real.log_pos hk1
  set Δ : ℝ := deltaGap c α k
  set ε : ℝ := epsParam M γ k
  have hΔ_pos : 0 < Δ := deltaGap_pos hc hk
  have hΔ_le_one : Δ ≤ 1 := deltaGap_le_one_of_mem_classA hA
  have hε_pos : 0 < ε := by
    dsimp only [ε]; rw [epsParam_def]
    exact mul_pos (by positivity) (Real.rpow_pos_of_pos hlog_pos _)
  have hε_le : ε ≤ Δ / 2 := by linarith [(div_le_iff₀ hΔ_pos).mp hratio]
  have hdenom_ge : Δ / 2 ≤ 2 * Δ - Δ ^ 2 - ε := by nlinarith
  have hdenom_pos : 0 < 2 * Δ - Δ ^ 2 - ε := lt_of_lt_of_le (half_pos hΔ_pos) hdenom_ge
  rw [deltaParam_def]
  refine ⟨div_nonneg hε_pos.le hdenom_pos.le, ?_⟩
  calc ε / (2 * Δ - Δ ^ 2 - ε)
      ≤ ε / (Δ / 2) := div_le_div_of_nonneg_left hε_pos.le (half_pos hΔ_pos) hdenom_ge
    _ = 2 * (ε / Δ) := by ring

private lemma tendsto_measureReal_one_of_compl_le {k : ℕ → ℕ} {L : ℕ → ℝ}
    {E : ∀ m : ℕ, Set (Fin (k m) → ℕ)} {ub : ℕ → ℝ} (hub : Tendsto ub atTop (𝓝 0))
    (hle : ∀ᶠ m in atTop, (arcLengthLaw (k m) (L m)).real (E m)ᶜ ≤ ub m) :
    Tendsto (fun m ↦ (arcLengthLaw (k m) (L m)).real (E m)) atTop (𝓝 1) := by
  have h0 : Tendsto (fun m ↦ (arcLengthLaw (k m) (L m)).real (E m)ᶜ) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hub
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) hle
  have h1 : Tendsto (fun m ↦ 1 - (arcLengthLaw (k m) (L m)).real (E m)ᶜ) atTop (𝓝 1) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub h0
  refine h1.congr fun m ↦ ?_
  have hc := probReal_compl_eq_one_sub (μ := arcLengthLaw (k m) (L m)) (s := E m)
    MeasurableSet.of_discrete
  linarith

private lemma measureReal_ae_pos_compl_zero {k : ℕ} {L : ℝ} (hL : 1 ≤ L) :
    (arcLengthLaw k L).real {ω : Fin k → ℕ | ¬ ∀ i : Fin k, 1 ≤ ω i} = 0 := by
  rw [Measure.real, ae_iff.mp (ae_one_le_arcLengthLaw k hL), ENNReal.toReal_zero]

/-- For every $r \in \mathbb{R}$, $c_{\mathrm{exp}} > 0$, and $\theta \in \mathbb{R}$, the product
$k^r \exp(-c_{\mathrm{exp}} k / \log^\theta k)$ tends to $0$ as $k \to \infty$. -/
theorem tendsto_rpow_mul_exp_neg_div_log_rpow_zero (r : ℝ) {c_exp : ℝ} (hc_exp : 0 < c_exp)
    (θ : ℝ) :
    Tendsto (fun k : ℕ ↦ (k : ℝ) ^ r * Real.exp (-c_exp * (k : ℝ) / Real.log (k : ℝ) ^ θ))
      atTop (𝓝 0) := by
  set N : ℕ := ⌈max θ 0⌉₊
  set c' : ℝ := c_exp / ((N + 2).factorial : ℝ)
  have hc'_pos : 0 < c' := div_pos hc_exp (Nat.cast_pos.mpr (Nat.factorial_pos _))
  set B : ℝ := max (r + 1) 1
  have hlog_atTop : Tendsto (fun k : ℕ ↦ Real.log (k : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hub_zero : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ (-1 : ℝ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop zero_lt_one).comp tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hub_zero
    (Eventually.of_forall fun k ↦ mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg k) r)
      (Real.exp_pos _).le) ?_
  filter_upwards [eventually_ge_atTop 2, hlog_atTop.eventually_ge_atTop (max 1 (B / c'))] with
    k _hk2 hu_ge
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  set u : ℝ := Real.log (k : ℝ)
  have hu1 : 1 ≤ u := (le_max_left _ _).trans hu_ge
  have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu1
  have hu_Bc : B / c' ≤ u := (le_max_right _ _).trans hu_ge
  have huθ_le : u ^ θ ≤ u ^ N :=
    (Real.rpow_le_rpow_of_exponent_le hu1 ((le_max_left θ 0).trans (Nat.le_ceil _))).trans_eq
      (Real.rpow_natCast u N)
  have huθ_pos : 0 < u ^ θ := Real.rpow_pos_of_pos hu_pos θ
  have huN_pos : 0 < u ^ N := pow_pos hu_pos N
  have hexp_ge : u ^ (N + 2) / ((N + 2).factorial : ℝ) ≤ (k : ℝ) :=
    (Real.pow_div_factorial_le_exp u hu_pos.le (N + 2)).trans_eq (Real.exp_log hk_pos)
  have hdiv_ge : u ^ 2 / ((N + 2).factorial : ℝ) ≤ (k : ℝ) / u ^ θ := by
    calc u ^ 2 / ((N + 2).factorial : ℝ)
        = (u ^ (N + 2) / ((N + 2).factorial : ℝ)) / u ^ N := by
          rw [pow_add]; field_simp [huN_pos.ne']
      _ ≤ (k : ℝ) / u ^ N := div_le_div_of_nonneg_right hexp_ge huN_pos.le
      _ ≤ (k : ℝ) / u ^ θ := div_le_div_of_nonneg_left hk_pos.le huθ_pos huθ_le
  have hrate_ge : (r + 1) * u ≤ c_exp * (k : ℝ) / u ^ θ := by
    have hBu : B ≤ c' * u := by linarith [(div_le_iff₀ hc'_pos).mp hu_Bc]
    calc (r + 1) * u ≤ B * u := mul_le_mul_of_nonneg_right (le_max_left _ _) hu_pos.le
      _ ≤ (c' * u) * u := mul_le_mul_of_nonneg_right hBu hu_pos.le
      _ = c_exp * (u ^ 2 / ((N + 2).factorial : ℝ)) := by dsimp only [c']; ring
      _ ≤ c_exp * ((k : ℝ) / u ^ θ) := mul_le_mul_of_nonneg_left hdiv_ge hc_exp.le
      _ = c_exp * (k : ℝ) / u ^ θ := by ring
  have hexp_le : Real.exp (-c_exp * (k : ℝ) / u ^ θ) ≤ (k : ℝ) ^ (-(r + 1)) := by
    have hexp_eq : Real.exp (-(r + 1) * u) = (k : ℝ) ^ (-(r + 1)) := by
      rw [Real.rpow_def_of_pos hk_pos]; congr 1; dsimp only [u]; ring
    rw [← hexp_eq]; refine Real.exp_le_exp.mpr ?_
    have hneg : -c_exp * (k : ℝ) / u ^ θ = -(c_exp * (k : ℝ) / u ^ θ) := by ring
    linarith
  calc (k : ℝ) ^ r * Real.exp (-c_exp * (k : ℝ) / u ^ θ)
      ≤ (k : ℝ) ^ r * (k : ℝ) ^ (-(r + 1)) :=
        mul_le_mul_of_nonneg_left hexp_le (Real.rpow_nonneg hk_pos.le r)
    _ = (k : ℝ) ^ (-1 : ℝ) := by rw [← Real.rpow_add hk_pos]; congr 1; ring

/-- For every $c_{\mathrm{exp}} > 0$ and $\theta \in \mathbb{R}$,
$\exp(-c_{\mathrm{exp}} k / \log^\theta k) \to 0$ as $k \to \infty$. -/
theorem tendsto_exp_neg_div_log_rpow_zero {c_exp : ℝ} (hc_exp : 0 < c_exp) (θ : ℝ) :
    Tendsto (fun k : ℕ ↦ Real.exp (-c_exp * (k : ℝ) / Real.log (k : ℝ) ^ θ)) atTop (𝓝 0) := by
  simpa only [Real.rpow_zero, one_mul] using
    tendsto_rpow_mul_exp_neg_div_log_rpow_zero 0 hc_exp θ

private lemma tendsto_exp_add_const_div_zero {c_exp : ℝ} (hc_exp : 0 < c_exp) (θ C : ℝ) :
    Tendsto
      (fun n : ℕ ↦ Real.exp (-c_exp * (n : ℝ) / Real.log (n : ℝ) ^ θ) + C / (n : ℝ))
      atTop (𝓝 0) := by
  have h1 := tendsto_exp_neg_div_log_rpow_zero hc_exp θ
  have h2 : Tendsto (fun n : ℕ ↦ C / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  simpa only [add_zero] using h1.add h2

/-! ### 2. Small-Angle Eigenvalue Impossibility for $G_L(A)$ -/

/-- Quantitative explicit-tail small-angle exclusion for $G_L(A)$: for $c > 0$, $\alpha \ge 0$,
$M > 1$, $M_\varphi \ge 3 \pi M$, and $\gamma > \alpha + 1$, there exists $k_0 \in \mathbb{N}$
such that for all $k \ge k_0$, all $L \ge 1$, and all $A \in \mathcal{A}_{c,\alpha}$, the
probability under `arcLengthLaw k L` that `reconnectedArcsMatrix A ω` has a complex eigenvalue in
`smallAngleRegion M_φ L k γ` is at most $2 k^{1 - M} + 9 / k$. -/
theorem exists_measureReal_not_disjoint_smallAngleRegion_arcs_le {c α M M_φ γ : ℝ}
    (hc : 0 < c) (hα : 0 ≤ α) (hM : 1 < M) (hM_φ : 3 * Real.pi * M ≤ M_φ) (hγ : α + 1 < γ) :
    ∃ k₀ : ℕ, ∀ ⦃k : ℕ⦄, k₀ ≤ k → ∀ ⦃L : ℝ⦄, 1 ≤ L →
      ∀ ⦃A : Matrix (Fin k) (Fin k) ℝ⦄, A ∈ classA c α k →
      (arcLengthLaw k L).real
        {ω : Fin k → ℕ |
          ¬ Disjoint (spectrum ℂ ((reconnectedArcsMatrix A ω).map Complex.ofReal))
              (smallAngleRegion M_φ L k γ)} ≤
        2 * (k : ℝ) ^ (1 - M) + 9 / (k : ℝ) := by
  obtain ⟨k₁, hk₁⟩ :=
    exists_smallAngle_empirical_moment_bound_of_mem_spectrum hc hα hM hM_φ hγ
  obtain ⟨k₂, hk₂⟩ := eventually_atTop.mp
    ((tendsto_epsParam_div_deltaGap_zero (M := M) hc hγ).eventually
      (gt_mem_nhds (by positivity : (0 : ℝ) < 1 / 384)))
  refine ⟨max (max k₁ k₂) 2, fun k hk L hL A hA ↦ ?_⟩
  have hk_ge2 : 2 ≤ k := le_of_max_le_right hk
  have hk_ge1 : 1 ≤ k := by omega
  have hk_ge_k₁ : k₁ ≤ k := le_of_max_le_left (le_of_max_le_left hk)
  have hratio_lt : epsParam M γ k / deltaGap c α k < 1 / 384 :=
    hk₂ k (le_of_max_le_right (le_of_max_le_left hk))
  obtain ⟨hδ_nn, hδ_le⟩ :=
    deltaParam_le_two_mul_epsParam_div_deltaGap (M := M) (γ := γ) hc (zero_lt_one.trans hM) hk_ge2
      hA (hratio_lt.le.trans (by norm_num))
  have hδ_lt : deltaParam c α M γ k < 1 / 192 := by linarith
  set Bad : Set (Fin k → ℕ) :=
    {ω : Fin k → ℕ |
      ¬ Disjoint (spectrum ℂ ((reconnectedArcsMatrix A ω).map Complex.ofReal))
          (smallAngleRegion M_φ L k γ)}
  set E₀ : Set (Fin k → ℕ) := {ω : Fin k → ℕ | ¬ ∀ i : Fin k, 1 ≤ ω i}
  set E₁ : Set (Fin k → ℕ) := (boundedArcEvent k M L)ᶜ
  set E₂ : Set (Fin k → ℕ) := {ω : Fin k → ℕ | (1 / (k : ℝ)) * ∑ i : Fin k, (ω i : ℝ) ≤ L / 2}
  set E₃ : Set (Fin k → ℕ) :=
    {ω : Fin k → ℕ | 4 * L ^ 2 ≤ (1 / (k : ℝ)) * ∑ i : Fin k, (ω i : ℝ) ^ 2}
  have hsub : Bad ⊆ (E₀ ∪ E₁) ∪ (E₂ ∪ E₃) := by
    intro ω hω
    by_contra hnot
    simp only [Set.mem_union, not_or] at hnot
    rcases hnot with ⟨⟨hn0, hn1⟩, ⟨hn2, hn3⟩⟩
    have hω_pos : ∀ i : Fin k, 1 ≤ ω i := by
      simpa only [E₀, Set.mem_ofPred_eq, not_not] using hn0
    have hω_bdd : ω ∈ boundedArcEvent k M L := by
      simpa only [E₁, Set.mem_compl_iff, not_not] using hn1
    have hω_mean : L / 2 < (1 / (k : ℝ)) * ∑ i : Fin k, (ω i : ℝ) :=
      lt_of_not_ge (by simpa only [E₂, Set.mem_ofPred_eq] using hn2)
    have hω_sq : (1 / (k : ℝ)) * ∑ i : Fin k, (ω i : ℝ) ^ 2 < 4 * L ^ 2 :=
      lt_of_not_ge (by simpa only [E₃, Set.mem_ofPred_eq] using hn3)
    obtain ⟨μ, hμ_spec, hμ_small⟩ := Set.not_disjoint_iff.mp hω
    have hmom := hk₁ hk_ge_k₁ hL hA hω_pos hω_bdd hμ_small hμ_spec
    set S₁ : ℝ := (1 / (k : ℝ)) * ∑ i : Fin k, (ω i : ℝ)
    set S₂ : ℝ := (1 / (k : ℝ)) * ∑ i : Fin k, (ω i : ℝ) ^ 2
    have hS₂_nn : 0 ≤ S₂ :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
    have hL_half : 0 < L / 2 := by linarith
    have hlb : (L / 2) ^ 2 < S₁ ^ 2 := by nlinarith [hω_mean]
    have hub : 12 * deltaParam c α M γ k * S₂ ≤ (L / 2) ^ 2 := by
      calc 12 * deltaParam c α M γ k * S₂
          ≤ 12 * deltaParam c α M γ k * (4 * L ^ 2) :=
            mul_le_mul_of_nonneg_left hω_sq.le (by positivity)
        _ ≤ 12 * (1 / 192 : ℝ) * (4 * L ^ 2) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = (L / 2) ^ 2 := by ring
    linarith
  calc (arcLengthLaw k L).real Bad
      ≤ (arcLengthLaw k L).real ((E₀ ∪ E₁) ∪ (E₂ ∪ E₃)) := measureReal_mono hsub
    _ ≤ (arcLengthLaw k L).real (E₀ ∪ E₁) + (arcLengthLaw k L).real (E₂ ∪ E₃) :=
        measureReal_union_le _ _
    _ ≤ ((arcLengthLaw k L).real E₀ + (arcLengthLaw k L).real E₁) +
          ((arcLengthLaw k L).real E₂ + (arcLengthLaw k L).real E₃) :=
        add_le_add (measureReal_union_le _ _) (measureReal_union_le _ _)
    _ ≤ (0 + 2 * (k : ℝ) ^ (1 - M)) + (4 / (k : ℝ) + 5 / (k : ℝ)) := by
        gcongr
        · exact (measureReal_ae_pos_compl_zero hL).le
        · exact measureReal_compl_boundedArcEvent_le hL hk_ge1
        · exact measureReal_avg_arcLength_le_half hk_ge1 hL
        · exact measureReal_avg_sq_arcLength_ge_four hk_ge1 hL
    _ = 2 * (k : ℝ) ^ (1 - M) + 9 / (k : ℝ) := by ring

/-- Sequential asymptotic almost sure small-angle exclusion for $G_L(A)$ proved purely from
low-dimensional eigenvector concentration and moment bounds: for $c > 0$, $\alpha \ge 0$,
$\gamma > \alpha + 1$, and $M_\varphi > 3 \pi$, whenever $k_m \to \infty$, $L_m \ge 1$ eventually,
and $A_m \in \mathcal{A}_{c,\alpha}$ eventually, the probability that $G_{L_m}(A_m)$ has no
eigenvalue in $\mathcal{B}_\gamma$ tends to $1$. -/
theorem prop_imposs_small_angles_arclength_of_gt_three_pi {c α γ M_φ : ℝ}
    (hc : 0 < c) (hα : 0 ≤ α) (hγ : α + 1 < γ) (hM_φ : 3 * Real.pi < M_φ)
    {k : ℕ → ℕ} {L : ℕ → ℝ} (hk : Tendsto k atTop atTop) (hL : ∀ᶠ m in atTop, 1 ≤ L m)
    {A : ∀ m : ℕ, Matrix (Fin (k m)) (Fin (k m)) ℝ}
    (hA : ∀ᶠ m in atTop, A m ∈ classA c α (k m)) :
    Tendsto
      (fun m ↦ (arcLengthLaw (k m) (L m)).real
        {ω : Fin (k m) → ℕ |
          Disjoint (spectrum ℂ ((reconnectedArcsMatrix (A m) ω).map Complex.ofReal))
            (smallAngleRegion M_φ (L m) (k m) γ)})
      atTop (𝓝 1) := by
  have hpi3 : 0 < 3 * Real.pi := by positivity
  set M : ℝ := (1 + M_φ / (3 * Real.pi)) / 2
  have hdiv : 1 < M_φ / (3 * Real.pi) := (one_lt_div hpi3).mpr hM_φ
  have hM : 1 < M := by dsimp only [M]; linarith
  have hM_le : 3 * Real.pi * M ≤ M_φ := by
    have heq : 3 * Real.pi * M = (3 * Real.pi + M_φ) / 2 := by
      dsimp only [M]; field_simp [hpi3.ne']
    linarith
  obtain ⟨k₀, hk₀⟩ :=
    exists_measureReal_not_disjoint_smallAngleRegion_arcs_le hc hα hM hM_le hγ
  have hub_k : Tendsto (fun n : ℕ ↦ 2 * (n : ℝ) ^ (1 - M) + 9 / (n : ℝ)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(M - 1))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by linarith : 0 < M - 1)).comp tendsto_natCast_atTop_atTop
    have h1 : Tendsto (fun n : ℕ ↦ 2 * (n : ℝ) ^ (1 - M)) atTop (𝓝 0) := by
      rw [show (1 - M : ℝ) = -(M - 1) by ring]; simpa only [mul_zero] using h0.const_mul 2
    have h2 : Tendsto (fun n : ℕ ↦ 9 / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa only [add_zero] using h1.add h2
  refine tendsto_measureReal_one_of_compl_le (hub_k.comp hk) ?_
  filter_upwards [hk.eventually_ge_atTop k₀, hL, hA] with m hkm hLm hAm
  exact hk₀ hkm hLm hAm

/-! ### 3. Large-Angle Eigenvalue Impossibility for $G_L(A)$ -/

/-- Quantitative explicit-tail large-angle exclusion for $G_L(A)$: for $c > 0$, $\alpha \ge 0$,
$0 < \rho_l < \rho_u$, $M_\varphi > 0$, $\gamma > 7 + \alpha$, $M > 1$, and $\theta > 1$, there
exist $c_{\mathrm{exp}} > 0$ and $k_0 \in \mathbb{N}$ such that for all $k \ge k_0$, all $L \ge 1$
with $\rho_l < \log L / \log k < \rho_u$, and all $A \in \mathcal{A}_{c,\alpha}$, the probability
under `arcLengthLaw k L` that `reconnectedArcsMatrix A ω` has a complex eigenvalue in
`largeAngleRegion M_φ L k γ` is at most $\exp(-c_{\mathrm{exp}} k / \log^\theta k) + 2 k^{1 - M}$.
-/
theorem exists_measureReal_not_disjoint_largeAngleRegion_arcs_le {c α ρ_l ρ_u M_φ γ M θ : ℝ}
    (hc : 0 < c) (hα : 0 ≤ α) (hρ_l : 0 < ρ_l) (hρ_u : ρ_l < ρ_u) (hM_φ : 0 < M_φ)
    (hγ : 7 + α < γ) (hM : 1 < M) (hθ : 1 < θ) :
    ∃ c_exp > 0, ∃ k₀ : ℕ, ∀ ⦃k : ℕ⦄, k₀ ≤ k → ∀ ⦃L : ℝ⦄, 1 ≤ L →
      ρ_l < Real.log L / Real.log (k : ℝ) →
      Real.log L / Real.log (k : ℝ) < ρ_u →
      ∀ ⦃A : Matrix (Fin k) (Fin k) ℝ⦄, A ∈ classA c α k →
      (arcLengthLaw k L).real
        {ω : Fin k → ℕ |
          ¬ Disjoint (spectrum ℂ ((reconnectedArcsMatrix A ω).map Complex.ofReal))
              (largeAngleRegion M_φ L k γ)} ≤
        Real.exp (-c_exp * (k : ℝ) / Real.log (k : ℝ) ^ θ) + 2 * (k : ℝ) ^ (1 - M) := by
  set η : ℝ := (6 + (γ - 1 - α)) / 4
  have hη : 3 < η := by dsimp only [η]; linarith
  have hγ_gt : α + 1 < γ := by linarith
  set β_gap : ℝ := (γ - 1 - α) - 2 * η
  have hβ_pos : 0 < β_gap := by dsimp only [β_gap, η]; linarith
  obtain ⟨c_exp, hc_exp, k₁, hk₁⟩ :=
    largeAngle_arcPoly_re_compl_bound (γ := γ) hρ_l hρ_u hM_φ hη hθ
  obtain ⟨k₂, hk₂⟩ :=
    exists_norm_one_sub_arcPoly_le_sqrt_deltaParam_of_mem_spectrum hc hα hM hγ_gt
  obtain ⟨k₃, hk₃⟩ := eventually_atTop.mp
    ((tendsto_epsParam_div_deltaGap_zero (M := M) hc hγ_gt).eventually
      (ge_mem_nhds (by positivity : (0 : ℝ) < 1 / 2)))
  have hgap_zero :
      Tendsto (fun k : ℕ ↦ (8 * M / c) * Real.log (k : ℝ) ^ (-β_gap)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun k : ℕ ↦ Real.log (k : ℝ) ^ (-β_gap)) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop hβ_pos).comp
        (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    simpa only [mul_zero] using h0.const_mul (8 * M / c)
  obtain ⟨k₄, hk₄⟩ := eventually_atTop.mp (hgap_zero.eventually (gt_mem_nhds zero_lt_one))
  refine ⟨c_exp, hc_exp, max (max (max k₁ k₂) (max k₃ k₄)) 2,
    fun k hk L hL hρ_lo hρ_hi A hA ↦ ?_⟩
  have hk_ge2 : 2 ≤ k := le_of_max_le_right hk
  have hk_ge1 : 1 ≤ k := by omega
  have hk_left := le_of_max_le_left hk
  have hk_ge_k₁ : k₁ ≤ k := le_of_max_le_left (le_of_max_le_left hk_left)
  have hk_ge_k₂ : k₂ ≤ k := le_of_max_le_right (le_of_max_le_left hk_left)
  have hk_ge_k₃ : k₃ ≤ k := le_of_max_le_left (le_of_max_le_right hk_left)
  have hk_ge_k₄ : k₄ ≤ k := le_of_max_le_right (le_of_max_le_right hk_left)
  set u : ℝ := Real.log (k : ℝ)
  have hu_pos : 0 < u := Real.log_pos (by exact_mod_cast (show 1 < k by omega))
  have huη_pos : 0 < u ^ η := Real.rpow_pos_of_pos hu_pos η
  obtain ⟨hδ_nn, hδ_le⟩ :=
    deltaParam_le_two_mul_epsParam_div_deltaGap hc (zero_lt_one.trans hM) hk_ge2 hA (hk₃ k hk_ge_k₃)
  have hsqrt_lt : Real.sqrt (deltaParam c α M γ k) < 1 / u ^ η := by
    have hratio_eq :
        2 * (epsParam M γ k / deltaGap c α k) =
          ((8 * M / c) * u ^ (-β_gap)) * (1 / u ^ η) ^ 2 := by
      have huα_ne : u ^ (-α) ≠ 0 := (Real.rpow_pos_of_pos hu_pos (-α)).ne'
      have h1 : 2 * (epsParam M γ k / deltaGap c α k) = (8 * M / c) * u ^ (-(γ - 1 - α)) := by
        rw [epsParam_def, deltaGap_def, show -(γ - 1 - α) = -(γ - 1) - (-α) by ring,
          Real.rpow_sub hu_pos]
        dsimp only [u]; field_simp [hc.ne', huα_ne]; ring
      have h2 : (1 / u ^ η) ^ 2 = u ^ (-2 * η) := by
        rw [one_div, ← Real.rpow_neg hu_pos.le η, ← Real.rpow_natCast (u ^ (-η)) 2,
          ← Real.rpow_mul hu_pos.le]
        congr 1; push_cast; ring
      rw [h1, h2, mul_assoc, ← Real.rpow_add hu_pos]
      congr 2; dsimp only [β_gap]; ring
    have hδ_lt_sq : deltaParam c α M γ k < (1 / u ^ η) ^ 2 := by
      calc deltaParam c α M γ k
          ≤ 2 * (epsParam M γ k / deltaGap c α k) := hδ_le
        _ = ((8 * M / c) * u ^ (-β_gap)) * (1 / u ^ η) ^ 2 := hratio_eq
        _ < 1 * (1 / u ^ η) ^ 2 := mul_lt_mul_of_pos_right (hk₄ k hk_ge_k₄) (by positivity)
        _ = (1 / u ^ η) ^ 2 := one_mul _
    exact (Real.sqrt_lt_sqrt hδ_nn hδ_lt_sq).trans_eq (Real.sqrt_sq (by positivity))
  set Bad : Set (Fin k → ℕ) :=
    {ω : Fin k → ℕ |
      ¬ Disjoint (spectrum ℂ ((reconnectedArcsMatrix A ω).map Complex.ofReal))
          (largeAngleRegion M_φ L k γ)}
  set E₀ : Set (Fin k → ℕ) := {ω : Fin k → ℕ | ¬ ∀ i : Fin k, 1 ≤ ω i}
  set E₁ : Set (Fin k → ℕ) :=
    ({ω : Fin k → ℕ | ∀ μ ∈ largeAngleRegion M_φ L k γ, (arcPoly ω μ).re ≤ 1 - 1 / u ^ η})ᶜ
  set E₂ : Set (Fin k → ℕ) := (boundedArcEvent k M L)ᶜ
  have hsub : Bad ⊆ E₀ ∪ (E₁ ∪ E₂) := by
    intro ω hω
    by_contra hnot
    simp only [Set.mem_union, not_or] at hnot
    rcases hnot with ⟨hn0, hn1, hn2⟩
    have hω_pos : ∀ i : Fin k, 1 ≤ ω i := by
      simpa only [E₀, Set.mem_ofPred_eq, not_not] using hn0
    have hω_poly : ∀ μ ∈ largeAngleRegion M_φ L k γ, (arcPoly ω μ).re ≤ 1 - 1 / u ^ η := by
      simpa only [E₁, Set.mem_compl_iff, Set.mem_ofPred_eq, not_not] using hn1
    have hω_bdd : ω ∈ boundedArcEvent k M L := by
      simpa only [E₂, Set.mem_compl_iff, not_not] using hn2
    obtain ⟨μ, hμ_spec, hμ_large⟩ := Set.not_disjoint_iff.mp hω
    have hμ_forb : μ ∈ forbiddenRegion L k γ :=
      largeAngleRegion_subset_forbiddenRegion M_φ L k γ hμ_large
    have hnorm_le : ‖1 - arcPoly ω μ‖ ≤ Real.sqrt (deltaParam c α M γ k) :=
      hk₂ hk_ge_k₂ hL hA hω_pos hω_bdd hμ_forb hμ_spec
    have hre_le : 1 - (arcPoly ω μ).re ≤ ‖1 - arcPoly ω μ‖ := by
      simpa only [Complex.sub_re, Complex.one_re] using Complex.re_le_norm (1 - arcPoly ω μ)
    linarith [hω_poly μ hμ_large]
  calc (arcLengthLaw k L).real Bad
      ≤ (arcLengthLaw k L).real (E₀ ∪ (E₁ ∪ E₂)) := measureReal_mono hsub
    _ ≤ (arcLengthLaw k L).real E₀ + (arcLengthLaw k L).real (E₁ ∪ E₂) :=
        measureReal_union_le _ _
    _ ≤ (arcLengthLaw k L).real E₀ +
          ((arcLengthLaw k L).real E₁ + (arcLengthLaw k L).real E₂) :=
        add_le_add le_rfl (measureReal_union_le _ _)
    _ ≤ 0 + (Real.exp (-c_exp * (k : ℝ) / u ^ θ) + 2 * (k : ℝ) ^ (1 - M)) := by
        gcongr
        · exact (measureReal_ae_pos_compl_zero hL).le
        · exact hk₁ k hk_ge_k₁ L hρ_lo hρ_hi
        · exact measureReal_compl_boundedArcEvent_le hL hk_ge1
    _ = Real.exp (-c_exp * (k : ℝ) / u ^ θ) + 2 * (k : ℝ) ^ (1 - M) := zero_add _

/-- Sequential asymptotic almost sure large-angle exclusion for $G_L(A)$: for $c > 0$,
$\alpha \ge 0$, $0 < \rho_l < \rho_u$, $M_\varphi > 0$, and $\gamma > 7 + \alpha$, whenever
$k_m, L_m \to \infty$ with $\rho_l < \log L_m / \log k_m < \rho_u$ eventually and
$A_m \in \mathcal{A}_{c,\alpha}$ eventually, the probability that $G_{L_m}(A_m)$ has no eigenvalue
in $\mathcal{U}_\gamma$ tends to $1$. -/
theorem prp_largeangle_main_arcs {c α ρ_l ρ_u M_φ γ : ℝ}
    (hc : 0 < c) (hα : 0 ≤ α) (hρ_l : 0 < ρ_l) (hρ_u : ρ_l < ρ_u) (hM_φ : 0 < M_φ)
    (hγ : 7 + α < γ) {k : ℕ → ℕ} {L : ℕ → ℝ} (hk : Tendsto k atTop atTop)
    (hL : Tendsto L atTop atTop)
    (hρ : ∀ᶠ m in atTop,
      ρ_l < Real.log (L m) / Real.log (k m : ℝ) ∧ Real.log (L m) / Real.log (k m : ℝ) < ρ_u)
    {A : ∀ m : ℕ, Matrix (Fin (k m)) (Fin (k m)) ℝ}
    (hA : ∀ᶠ m in atTop, A m ∈ classA c α (k m)) :
    Tendsto
      (fun m ↦ (arcLengthLaw (k m) (L m)).real
        {ω : Fin (k m) → ℕ |
          Disjoint (spectrum ℂ ((reconnectedArcsMatrix (A m) ω).map Complex.ofReal))
            (largeAngleRegion M_φ (L m) (k m) γ)})
      atTop (𝓝 1) := by
  obtain ⟨c_exp, hc_exp, k₀, hk₀⟩ :=
    exists_measureReal_not_disjoint_largeAngleRegion_arcs_le hc hα hρ_l hρ_u hM_φ hγ
      (M := 2) (θ := 2) one_lt_two one_lt_two
  refine tendsto_measureReal_one_of_compl_le
    ((tendsto_exp_add_const_div_zero hc_exp 2 2).comp hk) ?_
  filter_upwards [hk.eventually_ge_atTop (max k₀ 1), hL.eventually_ge_atTop 1, hρ, hA] with
    m hkm hLm hρm hAm
  have hrpow : (k m : ℝ) ^ (1 - (2 : ℝ)) = 1 / (k m : ℝ) := by
    rw [show (1 - (2 : ℝ)) = -1 by ring, Real.rpow_neg_one, one_div]
  refine (hk₀ (le_of_max_le_left hkm) hLm hρm.1 hρm.2 hAm).trans_eq ?_
  dsimp only [Function.comp_apply]; rw [hrpow]; ring

/-! ### 4. Deterministic Spectral-Gap Bridge and Main Theorem for $G_L(A)$ -/

/-- Deterministic bridge from forbidden-annulus disjointness to the absolute spectral gap of
`reconnectedArcsMatrix A ω`: when $c > 0$, $k \ge 2$, $A \in \mathcal{A}_{c,\alpha}$, and
$\omega_i \ge 1$ for all $i$, if the complex spectrum of `reconnectedArcsMatrix A ω` is disjoint
from `forbiddenRegion L k γ`, then $\lambda(G_L(A)) \ge (L \log^\gamma k)^{-1}$. -/
theorem le_spectralGap_reconnectedArcsMatrix_of_disjoint_forbiddenRegion {c α L γ : ℝ} {k : ℕ}
    (hc : 0 < c) (hk : 2 ≤ k) {A : Matrix (Fin k) (Fin k) ℝ} (hA : A ∈ classA c α k)
    {ω : Fin k → ℕ} (hω : ∀ i : Fin k, 1 ≤ ω i)
    (hdisj : Disjoint (spectrum ℂ ((reconnectedArcsMatrix A ω).map Complex.ofReal))
      (forbiddenRegion L k γ)) :
    1 / (L * Real.log (k : ℝ) ^ γ) ≤ spectralGap (reconnectedArcsMatrix A ω) := by
  have hG_ds : reconnectedArcsMatrix A ω ∈ doublyStochastic ℝ (ArcNode k ω) :=
    reconnectedArcsMatrix_mem_doublyStochastic hω (mem_classA_iff.mp hA).1
  have hG_stoch : IsStochasticMatrix (reconnectedArcsMatrix A ω) :=
    isStochasticMatrix_of_mem_doublyStochastic hG_ds
  have hG_irr : (reconnectedArcsMatrix A ω).IsIrreducible :=
    isIrreducible_reconnectedArcsMatrix_of_mem_classA hc hk hA hω
  have hcard : 2 ≤ Fintype.card (ArcNode k ω) := by
    rw [card_arcNode]
    calc 2 ≤ k := hk
      _ = ∑ _i : Fin k, 1 := by simp
      _ ≤ ∑ i : Fin k, ω i := Finset.sum_le_sum fun i _ ↦ hω i
  refine le_spectralGap_of_card_ge_two hG_ds hG_irr hcard fun μ hμ hne ↦ ?_
  have hnorm_le : ‖μ‖ ≤ 1 := Matrix.norm_le_one_of_mem_spectrum_of_isStochasticMatrix hG_stoch hμ
  by_contra! hlt
  exact Set.disjoint_left.mp hdisj hμ (mem_forbiddenRegion_iff.mpr ⟨hne, hnorm_le, by linarith⟩)

/-- Quantitative uniform bound on the probability that `reconnectedArcsMatrix A ω` has a complex
eigenvalue in `forbiddenRegion L k γ`: for $c > 0$, $\alpha \ge 0$, $0 < \rho_l < \rho_u$, and
$\gamma > 7 + \alpha$, there exist $c_{\mathrm{exp}} > 0$ and $k_0 \in \mathbb{N}$ such that for all
$k \ge k_0$, $L \ge 1$ with $\rho_l < \log L / \log k < \rho_u$, and $A \in \mathcal{A}_{c,\alpha}$,
the exception probability is at most $\exp(-c_{\mathrm{exp}} k / \log^2 k) + 13 / k$. -/
theorem exists_measureReal_not_disjoint_forbiddenRegion_arcs_le {c α ρ_l ρ_u γ : ℝ}
    (hc : 0 < c) (hα : 0 ≤ α) (hρ_l : 0 < ρ_l) (hρ_u : ρ_l < ρ_u) (hγ : 7 + α < γ) :
    ∃ c_exp > 0, ∃ k₀ : ℕ, ∀ ⦃k : ℕ⦄, k₀ ≤ k → ∀ ⦃L : ℝ⦄, 1 ≤ L →
      ρ_l < Real.log L / Real.log (k : ℝ) →
      Real.log L / Real.log (k : ℝ) < ρ_u →
      ∀ ⦃A : Matrix (Fin k) (Fin k) ℝ⦄, A ∈ classA c α k →
      (arcLengthLaw k L).real
        {ω : Fin k → ℕ |
          ¬ Disjoint (spectrum ℂ ((reconnectedArcsMatrix A ω).map Complex.ofReal))
              (forbiddenRegion L k γ)} ≤
        Real.exp (-c_exp * (k : ℝ) / Real.log (k : ℝ) ^ (2 : ℝ)) + 13 / (k : ℝ) := by
  set M_φ : ℝ := 7 * Real.pi
  have hM_φ_pos : 0 < M_φ := by dsimp only [M_φ]; positivity
  have hM_φ_ge : 3 * Real.pi * 2 ≤ M_φ := by dsimp only [M_φ]; linarith [Real.pi_pos]
  obtain ⟨k₁, hk₁⟩ := exists_measureReal_not_disjoint_smallAngleRegion_arcs_le hc hα
    (M := 2) one_lt_two hM_φ_ge (by linarith : α + 1 < γ)
  obtain ⟨c_exp, hc_exp, k₂, hk₂⟩ :=
    exists_measureReal_not_disjoint_largeAngleRegion_arcs_le hc hα hρ_l hρ_u hM_φ_pos hγ
      (M := 2) (θ := 2) one_lt_two one_lt_two
  refine ⟨c_exp, hc_exp, max k₁ k₂, fun k hk L hL hρ_lo hρ_hi A hA ↦ ?_⟩
  set BadF : Set (Fin k → ℕ) :=
    {ω | ¬ Disjoint (spectrum ℂ ((reconnectedArcsMatrix A ω).map Complex.ofReal))
        (forbiddenRegion L k γ)}
  set BadS : Set (Fin k → ℕ) :=
    {ω | ¬ Disjoint (spectrum ℂ ((reconnectedArcsMatrix A ω).map Complex.ofReal))
        (smallAngleRegion M_φ L k γ)}
  set BadL : Set (Fin k → ℕ) :=
    {ω | ¬ Disjoint (spectrum ℂ ((reconnectedArcsMatrix A ω).map Complex.ofReal))
        (largeAngleRegion M_φ L k γ)}
  have hsub : BadF ⊆ BadS ∪ BadL := by
    intro ω hω; by_contra hnot
    simp only [Set.mem_union, not_or, BadS, BadL, Set.mem_ofPred_eq, not_not] at hnot
    apply hω
    rw [← smallAngleRegion_union_largeAngleRegion M_φ L k γ, Set.disjoint_union_right]
    exact hnot
  have hrpow : (k : ℝ) ^ (1 - (2 : ℝ)) = 1 / (k : ℝ) := by
    rw [show (1 - (2 : ℝ)) = -1 by ring, Real.rpow_neg_one, one_div]
  calc (arcLengthLaw k L).real BadF
      ≤ (arcLengthLaw k L).real (BadS ∪ BadL) := measureReal_mono hsub
    _ ≤ (arcLengthLaw k L).real BadS + (arcLengthLaw k L).real BadL := measureReal_union_le _ _
    _ ≤ (2 * (k : ℝ) ^ (1 - (2 : ℝ)) + 9 / (k : ℝ)) +
          (Real.exp (-c_exp * (k : ℝ) / Real.log (k : ℝ) ^ (2 : ℝ)) +
            2 * (k : ℝ) ^ (1 - (2 : ℝ))) :=
        add_le_add (hk₁ (le_of_max_le_left hk) hL hA)
          (hk₂ (le_of_max_le_right hk) hL hρ_lo hρ_hi hA)
    _ = Real.exp (-c_exp * (k : ℝ) / Real.log (k : ℝ) ^ (2 : ℝ)) + 13 / (k : ℝ) := by
        rw [hrpow]; ring

/-- Quantitative high-probability spectral gap lower bound for the reconnected arcs model $G_L(A)$:
for $c > 0$, $\alpha \ge 0$, $0 < \rho_l < \rho_u$, and $\gamma > 7 + \alpha$, there exist
$c_{\mathrm{exp}} > 0$ and $k_0 \in \mathbb{N}$ such that for all $k \ge k_0$, $L \ge 1$ with
$\rho_l < \log L / \log k < \rho_u$, and $A \in \mathcal{A}_{c,\alpha}$, with probability at least
$1 - \exp(-c_{\mathrm{exp}} k / \log^2 k) - 13 / k$ under `arcLengthLaw k L` one has
$\lambda(G_L(A)) \ge (L \log^\gamma k)^{-1}$. -/
theorem exists_measureReal_spectralGap_reconnectedArcsMatrix_ge {c α ρ_l ρ_u γ : ℝ}
    (hc : 0 < c) (hα : 0 ≤ α) (hρ_l : 0 < ρ_l) (hρ_u : ρ_l < ρ_u) (hγ : 7 + α < γ) :
    ∃ c_exp > 0, ∃ k₀ : ℕ, ∀ ⦃k : ℕ⦄, k₀ ≤ k → ∀ ⦃L : ℝ⦄, 1 ≤ L →
      ρ_l < Real.log L / Real.log (k : ℝ) →
      Real.log L / Real.log (k : ℝ) < ρ_u →
      ∀ ⦃A : Matrix (Fin k) (Fin k) ℝ⦄, A ∈ classA c α k →
      1 - Real.exp (-c_exp * (k : ℝ) / Real.log (k : ℝ) ^ (2 : ℝ)) - 13 / (k : ℝ) ≤
        (arcLengthLaw k L).real
          {ω : Fin k → ℕ |
            1 / (L * Real.log (k : ℝ) ^ γ) ≤ spectralGap (reconnectedArcsMatrix A ω)} := by
  obtain ⟨c_exp, hc_exp, k₁, hk₁⟩ :=
    exists_measureReal_not_disjoint_forbiddenRegion_arcs_le hc hα hρ_l hρ_u hγ
  refine ⟨c_exp, hc_exp, max k₁ 2, fun k hk L hL hρ_lo hρ_hi A hA ↦ ?_⟩
  set Good : Set (Fin k → ℕ) :=
    {ω | 1 / (L * Real.log (k : ℝ) ^ γ) ≤ spectralGap (reconnectedArcsMatrix A ω)}
  set E₀ : Set (Fin k → ℕ) := {ω | ¬ ∀ i : Fin k, 1 ≤ ω i}
  set BadF : Set (Fin k → ℕ) :=
    {ω | ¬ Disjoint (spectrum ℂ ((reconnectedArcsMatrix A ω).map Complex.ofReal))
        (forbiddenRegion L k γ)}
  have hsub : Goodᶜ ⊆ E₀ ∪ BadF := by
    intro ω hω; by_contra hnot
    simp only [Set.mem_union, not_or, E₀, BadF, Set.mem_ofPred_eq, not_not] at hnot
    exact hω (le_spectralGap_reconnectedArcsMatrix_of_disjoint_forbiddenRegion hc
      (le_of_max_le_right hk) hA hnot.1 hnot.2)
  have hcompl_le :
      (arcLengthLaw k L).real Goodᶜ ≤
        Real.exp (-c_exp * (k : ℝ) / Real.log (k : ℝ) ^ (2 : ℝ)) + 13 / (k : ℝ) := by
    calc (arcLengthLaw k L).real Goodᶜ
        ≤ (arcLengthLaw k L).real (E₀ ∪ BadF) := measureReal_mono hsub
      _ ≤ (arcLengthLaw k L).real E₀ + (arcLengthLaw k L).real BadF := measureReal_union_le _ _
      _ ≤ 0 + (Real.exp (-c_exp * (k : ℝ) / Real.log (k : ℝ) ^ (2 : ℝ)) + 13 / (k : ℝ)) :=
          add_le_add (measureReal_ae_pos_compl_zero hL).le
            (hk₁ (le_of_max_le_left hk) hL hρ_lo hρ_hi hA)
      _ = Real.exp (-c_exp * (k : ℝ) / Real.log (k : ℝ) ^ (2 : ℝ)) + 13 / (k : ℝ) := zero_add _
  have hprob := probReal_compl_eq_one_sub (μ := arcLengthLaw k L) (s := Good)
    MeasurableSet.of_discrete
  linarith

/-- Main asymptotic almost sure spectral gap lower bound for the reconnected arcs model $G_L(A)$:
assume $k_m, L_m \to \infty$ with $\rho_l < \log L_m / \log k_m < \rho_u$ eventually for constants
$0 < \rho_l < \rho_u$, and $A_m \in \mathcal{A}_{c,\alpha}$ eventually for constants $c > 0$,
$\alpha \ge 0$. Then for every $\gamma > 7 + \alpha$, the probability under
`arcLengthLaw (k m) (L m)` that $\lambda(G_{L_m}(A_m)) \ge (L_m \log^\gamma k_m)^{-1}$ tends to $1$
as $m \to \infty$. -/
theorem thm_indep {c α ρ_l ρ_u γ : ℝ}
    (hc : 0 < c) (hα : 0 ≤ α) (hρ_l : 0 < ρ_l) (hρ_u : ρ_l < ρ_u) (hγ : 7 + α < γ)
    {k : ℕ → ℕ} {L : ℕ → ℝ} (hk : Tendsto k atTop atTop) (hL : Tendsto L atTop atTop)
    (hρ : ∀ᶠ m in atTop,
      ρ_l < Real.log (L m) / Real.log (k m : ℝ) ∧ Real.log (L m) / Real.log (k m : ℝ) < ρ_u)
    {A : ∀ m : ℕ, Matrix (Fin (k m)) (Fin (k m)) ℝ}
    (hA : ∀ᶠ m in atTop, A m ∈ classA c α (k m)) :
    Tendsto
      (fun m ↦ (arcLengthLaw (k m) (L m)).real
        {ω : Fin (k m) → ℕ |
          1 / (L m * Real.log (k m : ℝ) ^ γ) ≤
            spectralGap (reconnectedArcsMatrix (A m) ω)})
      atTop (𝓝 1) := by
  obtain ⟨c_exp, hc_exp, k₀, hk₀⟩ :=
    exists_measureReal_spectralGap_reconnectedArcsMatrix_ge hc hα hρ_l hρ_u hγ
  refine tendsto_measureReal_one_of_compl_le
    ((tendsto_exp_add_const_div_zero hc_exp 2 13).comp hk) ?_
  filter_upwards [hk.eventually_ge_atTop k₀, hL.eventually_ge_atTop 1, hρ, hA] with
    m hkm hLm hρm hAm
  set Good : Set (Fin (k m) → ℕ) :=
    {ω | 1 / (L m * Real.log (k m : ℝ) ^ γ) ≤ spectralGap (reconnectedArcsMatrix (A m) ω)}
  have hge := hk₀ hkm hLm hρm.1 hρm.2 hAm
  have hprob := probReal_compl_eq_one_sub (μ := arcLengthLaw (k m) (L m)) (s := Good)
    MeasurableSet.of_discrete
  dsimp only [Function.comp_apply]
  linarith

/-- Asymptotic almost sure small-angle exclusion for $G_L(A)$ at an arbitrary angle-cutoff constant
$M_\varphi \in \mathbb{R}$ under the parallel growth regime $k_m, L_m \to \infty$,
$\rho_l < \log L_m / \log k_m < \rho_u$, $A_m \in \mathcal{A}_{c,\alpha}$, and
$\gamma > 7 + \alpha$. -/
theorem prop_imposs_small_angles_arclength {c α ρ_l ρ_u γ : ℝ} (M_φ : ℝ)
    (hc : 0 < c) (hα : 0 ≤ α) (hρ_l : 0 < ρ_l) (hρ_u : ρ_l < ρ_u) (hγ : 7 + α < γ)
    {k : ℕ → ℕ} {L : ℕ → ℝ} (hk : Tendsto k atTop atTop) (hL : Tendsto L atTop atTop)
    (hρ : ∀ᶠ m in atTop,
      ρ_l < Real.log (L m) / Real.log (k m : ℝ) ∧ Real.log (L m) / Real.log (k m : ℝ) < ρ_u)
    {A : ∀ m : ℕ, Matrix (Fin (k m)) (Fin (k m)) ℝ}
    (hA : ∀ᶠ m in atTop, A m ∈ classA c α (k m)) :
    Tendsto
      (fun m ↦ (arcLengthLaw (k m) (L m)).real
        {ω : Fin (k m) → ℕ |
          Disjoint (spectrum ℂ ((reconnectedArcsMatrix (A m) ω).map Complex.ofReal))
            (smallAngleRegion M_φ (L m) (k m) γ)})
      atTop (𝓝 1) := by
  obtain ⟨c_exp, hc_exp, k₀, hk₀⟩ :=
    exists_measureReal_not_disjoint_forbiddenRegion_arcs_le hc hα hρ_l hρ_u hγ
  refine tendsto_measureReal_one_of_compl_le
    ((tendsto_exp_add_const_div_zero hc_exp 2 13).comp hk) ?_
  filter_upwards [hk.eventually_ge_atTop k₀, hL.eventually_ge_atTop 1, hρ, hA] with
    m hkm hLm hρm hAm
  have hsub :
      {ω : Fin (k m) → ℕ |
        Disjoint (spectrum ℂ ((reconnectedArcsMatrix (A m) ω).map Complex.ofReal))
          (smallAngleRegion M_φ (L m) (k m) γ)}ᶜ ⊆
      {ω : Fin (k m) → ℕ |
        ¬ Disjoint (spectrum ℂ ((reconnectedArcsMatrix (A m) ω).map Complex.ofReal))
            (forbiddenRegion (L m) (k m) γ)} := by
    intro ω hω; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq] at hω ⊢
    exact fun hdisj ↦ hω (hdisj.mono_right
      (smallAngleRegion_subset_forbiddenRegion M_φ (L m) (k m) γ))
  exact (measureReal_mono hsub).trans (hk₀ hkm hLm hρm.1 hρm.2 hAm)

/-! ### 5. Concrete Dense and Sparse Intended-Domain Non-Vacuity Witnesses -/

private lemma log_self_div_mem_Ioo {n : ℕ} (hn : 2 ≤ n) :
    (1 / 2 : ℝ) < Real.log (n : ℝ) / Real.log (n : ℝ) ∧
      Real.log (n : ℝ) / Real.log (n : ℝ) < (3 / 2 : ℝ) := by
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
  rw [div_self (Real.log_pos hn1).ne']
  constructor <;> norm_num

/-- Concrete dense witness for `thm_indep`: taking $k_m = m + 2$, $L_m = m + 2$, and
$A_m = \mathrm{uniformMatrix}(m + 2) \in \mathcal{A}_{1,0}$ jointly satisfies all hypotheses of
`thm_indep` (with $c = 1$, $\alpha = 0$, $\rho_l = 1/2$, $\rho_u = 3/2$) and achieves the asymptotic
almost sure spectral gap lower bound $\lambda(G_{L_m}(A_m)) \ge (L_m \log^\gamma k_m)^{-1}$ for
every $\gamma > 7$. -/
theorem exists_dense_witness_thm_indep :
    ∃ (k : ℕ → ℕ) (L : ℕ → ℝ) (A : ∀ m : ℕ, Matrix (Fin (k m)) (Fin (k m)) ℝ),
      Tendsto k atTop atTop ∧
      Tendsto L atTop atTop ∧
      (∀ m : ℕ,
        (1 / 2 : ℝ) < Real.log (L m) / Real.log (k m : ℝ) ∧
          Real.log (L m) / Real.log (k m : ℝ) < (3 / 2 : ℝ)) ∧
      (∀ m : ℕ, A m ∈ classA 1 0 (k m)) ∧
      ∀ γ : ℝ, 7 < γ →
        Tendsto
          (fun m ↦ (arcLengthLaw (k m) (L m)).real
            {ω : Fin (k m) → ℕ |
              1 / (L m * Real.log (k m : ℝ) ^ γ) ≤
                spectralGap (reconnectedArcsMatrix (A m) ω)})
          atTop (𝓝 1) := by
  let k : ℕ → ℕ := fun m ↦ m + 2
  let L : ℕ → ℝ := fun m ↦ (k m : ℝ)
  let A : ∀ m : ℕ, Matrix (Fin (k m)) (Fin (k m)) ℝ := fun m ↦ uniformMatrix (k m)
  have hk : Tendsto k atTop atTop := tendsto_add_atTop_nat 2
  have hL : Tendsto L atTop atTop := tendsto_natCast_atTop_atTop.comp hk
  have hρ : ∀ m : ℕ,
      (1 / 2 : ℝ) < Real.log (L m) / Real.log (k m : ℝ) ∧
        Real.log (L m) / Real.log (k m : ℝ) < (3 / 2 : ℝ) :=
    fun m ↦ log_self_div_mem_Ioo (by dsimp only [k]; omega)
  have hA : ∀ m : ℕ, A m ∈ classA 1 0 (k m) := fun m ↦
    uniformMatrix_mem_classA (by dsimp only [k]; omega) (by simp [deltaGap_def])
  refine ⟨k, L, A, hk, hL, hρ, hA, fun γ hγ ↦ ?_⟩
  exact thm_indep zero_lt_one le_rfl (by norm_num) (by norm_num) (by linarith) hk hL
    (Eventually.of_forall hρ) (Eventually.of_forall hA)

/-- Genuine sparse intended-domain witness for `thm_indep`: taking $k_d = 2^{d+1}$,
$L_d = 2^{d+1}$, and $A_d = \mathrm{lazyHypercubeMatrix}(d + 1) \in \mathcal{A}_{\log 2, 1}$ gives
symmetric doubly stochastic expanders with vanishing row-support density
$|\{j : (A_d)_{i,j} \ne 0\}| / k_d \to 0$ that jointly satisfy every hypothesis of `thm_indep`
(with $c = \log 2$, $\alpha = 1$, $\rho_l = 1/2$, $\rho_u = 3/2$) and achieve
$\lambda(G_{L_d}(A_d)) \ge (L_d \log^\gamma k_d)^{-1}$ asymptotically almost surely for every
$\gamma > 8$. -/
theorem exists_sparse_witness_thm_indep :
    ∃ (k : ℕ → ℕ) (L : ℕ → ℝ) (A : ∀ d : ℕ, Matrix (Fin (k d)) (Fin (k d)) ℝ),
      Tendsto k atTop atTop ∧
      Tendsto L atTop atTop ∧
      (∀ d : ℕ,
        (1 / 2 : ℝ) < Real.log (L d) / Real.log (k d : ℝ) ∧
          Real.log (L d) / Real.log (k d : ℝ) < (3 / 2 : ℝ)) ∧
      (∀ d : ℕ, A d ∈ classA (Real.log 2) 1 (k d)) ∧
      (∀ i : ∀ d : ℕ, Fin (k d),
        Tendsto
          (fun d : ℕ ↦
            ((Finset.univ.filter fun j : Fin (k d) ↦ A d (i d) j ≠ 0).card : ℝ) / (k d : ℝ))
          atTop (𝓝 0)) ∧
      ∀ γ : ℝ, 8 < γ →
        Tendsto
          (fun d ↦ (arcLengthLaw (k d) (L d)).real
            {ω : Fin (k d) → ℕ |
              1 / (L d * Real.log (k d : ℝ) ^ γ) ≤
                spectralGap (reconnectedArcsMatrix (A d) ω)})
          atTop (𝓝 1) := by
  let k : ℕ → ℕ := fun d ↦ 2 ^ (d + 1)
  let L : ℕ → ℝ := fun d ↦ (k d : ℝ)
  let A : ∀ d : ℕ, Matrix (Fin (k d)) (Fin (k d)) ℝ := fun d ↦ lazyHypercubeMatrix (d + 1)
  have hk : Tendsto k atTop atTop :=
    tendsto_atTop_mono (fun d ↦ (Nat.lt_two_pow_self (n := d + 1)).le) (tendsto_add_atTop_nat 1)
  have hL : Tendsto L atTop atTop := tendsto_natCast_atTop_atTop.comp hk
  have hρ : ∀ d : ℕ,
      (1 / 2 : ℝ) < Real.log (L d) / Real.log (k d : ℝ) ∧
        Real.log (L d) / Real.log (k d : ℝ) < (3 / 2 : ℝ) := fun d ↦
    log_self_div_mem_Ioo (le_trans (by norm_num : 2 ≤ 2 ^ 1)
      (Nat.pow_le_pow_right two_pos (by omega)))
  have hA : ∀ d : ℕ, A d ∈ classA (Real.log 2) 1 (k d) := fun d ↦
    lazyHypercubeMatrix_mem_classA (by omega : 1 ≤ d + 1)
  have hsparse : ∀ i : ∀ d : ℕ, Fin (k d),
      Tendsto
        (fun d : ℕ ↦
          ((Finset.univ.filter fun j : Fin (k d) ↦ A d (i d) j ≠ 0).card : ℝ) / (k d : ℝ))
        atTop (𝓝 0) := by
    intro i
    refine (tendsto_lazyHypercubeMatrix_degree_density.comp (tendsto_add_atTop_nat 1)).congr
      fun d ↦ ?_
    simp only [Function.comp_apply, A, k, card_row_support_lazyHypercubeMatrix_eq]
  refine ⟨k, L, A, hk, hL, hρ, hA, hsparse, fun γ hγ ↦ ?_⟩
  exact thm_indep (Real.log_pos one_lt_two) zero_le_one (by norm_num) (by norm_num)
    (by linarith) hk hL (Eventually.of_forall hρ) (Eventually.of_forall hA)

end Papers.arxiv_2307_09949
