module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florent Barret, Niccolò Torri,
   "Hydrodynamic limit of the Schelling model with spontaneous Glauber and Kawasaki dynamics",
   arXiv:2302.09866v4, https://arxiv.org/abs/2302.09866, DOI: https://doi.org/10.1214/24-ejp1078.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_09866.DiscreteRates
public import TauCeti.Analysis.Convex.Subdifferential

import Mathlib.Probability.Moments.SubGaussian

/-!
# One-Dimensional Binomial and Limiting Nonlinearities for the Schelling Model

This module develops the one-dimensional binomial cumulative distribution polynomial $F_{K, p}(m)$,
the finite-range and limiting reaction nonlinearities $g_K, g_\infty, r_K', h_K, h_\infty,
h_\infty^+, H_\infty$, the exact convex subdifferential characterization
$\partial H_\infty(q) = [h_\infty(q), h_\infty^+(q)]$, and the local mean-field law of large
numbers and drift convergence estimates for the Schelling model (`arXiv:2302.09866v4`). All
results are proved under standard Lean axioms.

## Main declarations

- **Binomial CDF and Hoeffding concentration**: `binomCdf`,
  `binomCdf_add_one_sub_le_one`, `binomCdf_eq_bernoulliHomMeasure`,
  `abs_binomCdf_sub_indicator_le`, and
  `abs_binomCdf_sub_indicator_lt_le`.
- **1D finite-range and limiting reaction nonlinearities**: `schellingG` ($g_K$),
  `schellingDrift_const`, `schellingGInf` ($g_\infty$),
  `abs_schellingG_sub_schellingGInf_le`,
  `schellingG_two_mul_lt_neg_and_gt`, `schellingRDeriv` ($r_K'$),
  `schellingH` ($h_K$), `lipschitzWith_schellingH`,
  `abs_schellingH_le_one`, and `schellingH_bounds_near_threshold`.
- **Limiting envelopes, convex potential, and subdifferential**: `schellingHInf`
  ($h_\infty$), `schellingHInfRight` ($h_\infty^+$),
  `schellingPotential` ($H_\infty$), and
  `mem_subdifferential_schellingPotential_iff`.
- **Local mean-field law of large numbers and drift convergence**:
  `tendsto_meanField_prob_zero` and
  `tendsto_schellingDrift_and_schellingG`.

## Source correspondence

Corresponds to `schelling_fin1_arxiv_fev2023_v2.tex`:
- Section 6 (`\label{eq:hinfty}`): `schellingRDeriv`, `schellingH`,
  `lipschitzWith_schellingH`, `schellingHInf`,
  `schellingHInfRight`, `schellingPotential`,
  `mem_subdifferential_schellingPotential_iff`.
- Appendix B (`\label{prop:g_K1}`, `\label{eq:g_K1}`, `\label{prop:conv_rho}`,
  `\label{cor:conv_rho}`, `\label{lemma:h_Kbounded}`): `binomCdf`,
  `schellingG`, `schellingDrift_const`,
  `schellingGInf`, `schellingG_zero`,
  `schellingG_one`, `abs_schellingG_sub_schellingGInf_le`,
  `schellingG_two_mul_lt_neg_and_gt`, `tendsto_meanField_prob_zero`,
  `tendsto_schellingDrift_and_schellingG`, `abs_schellingH_le_one`,
  `schellingH_bounds_near_threshold`.

## Formalization notes

1. **1D binomial drift $g_K$** (Appendix B and Section 6): the paper writes strict inequality
   $X > K - \kappa(K, T)$ (equivalently $X < \kappa(K, T)$ under $1 - p$), which disagrees with
   $G(i, \mathrm{const}\ p)$ at the boundary atom $X = K - \kappa(K, T)$; we use the consistent
   non-strict inequality $X \ge K - \kappa(K, T)$ (i.e. `binomCdf K (1 - p) (schellingKappa K T)`),
   restoring exact $G(i, \mathrm{const}\ p) = g_{K_N}(p)$ and $g_K(1 - p) = -g_K(p)$.
2. **Potential $H_\infty$ and $\partial H_\infty$** (Section 6): the left branch of $H_\infty(q)$
   is written $-q + 2\rho + 2\rho^2$ (discontinuous at $q = -2\rho$), repaired here to
   $-q - 2\rho + 2\rho^2$; the subdifferential is taken over all $q' \in \mathbb{R}$ via
   `TauCeti.subdifferential` rather than $q' \in [-1, 1]$, matching the stated formula for
   $|q| > 2\rho$.
3. **Corollary B.4 (`\label{cor:conv_rho}`)**: convergence fails at the jump points
   $v_0 \in \{p_0(T), 1 - p_0(T)\}$ and for constant $K_N$; we require
   $v_0 \notin \{p_0(T), 1 - p_0(T)\}$ together with explicit $K_N \to \infty$ and shrinking
   neighborhood radius $\max_{j \in V_N} d(j/N, 0) \to 0$.
-/

@[expose] public section

namespace Papers.arxiv_2302_09866

open MeasureTheory ProbabilityTheory
open scoped NNReal

/-! ### One-dimensional binomial and limiting nonlinearities -/

section OneDimNonlinearities

/-- Lower cumulative distribution polynomial
$F_{K, p}(m) = \sum_{0 \le k \le \min(K, m)} \binom{K}{k} p^k (1 - p)^{K - k}$ of
$\mathrm{Binomial}(K, p)$ at integer threshold $m \in \mathbb{Z}$. -/
noncomputable def binomCdf (K : ℕ) (p : ℝ) (m : ℤ) : ℝ :=
  ∑ k ∈ (Finset.range (K + 1)).filter (fun k : ℕ ↦ (k : ℤ) ≤ m),
    (Nat.choose K k : ℝ) * p ^ k * (1 - p) ^ (K - k)

/-- Definitional expansion of `binomCdf`. -/
theorem binomCdf_def (K : ℕ) (p : ℝ) (m : ℤ) :
    binomCdf K p m =
      ∑ k ∈ (Finset.range (K + 1)).filter (fun k : ℕ ↦ (k : ℤ) ≤ m),
        (Nat.choose K k : ℝ) * p ^ k * (1 - p) ^ (K - k) := rfl

/-- Nonnegativity $0 \le F_{K, p}(m)$ for $p \in [0, 1]$. -/
theorem binomCdf_nonneg (K : ℕ) {p : ℝ} (hp : p ∈ Set.Icc 0 1) (m : ℤ) :
    0 ≤ binomCdf K p m := by
  rw [binomCdf_def]
  exact Finset.sum_nonneg fun k _ ↦
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp.1 k))
      (pow_nonneg (sub_nonneg.mpr hp.2) (K - k))

/-- Upper bound $F_{K, p}(m) \le 1$ for $p \in [0, 1]$. -/
theorem binomCdf_le_one (K : ℕ) {p : ℝ} (hp : p ∈ Set.Icc 0 1) (m : ℤ) :
    binomCdf K p m ≤ 1 := by
  rw [binomCdf_def]
  calc ∑ k ∈ (Finset.range (K + 1)).filter (fun k : ℕ ↦ (k : ℤ) ≤ m),
          (Nat.choose K k : ℝ) * p ^ k * (1 - p) ^ (K - k)
      ≤ ∑ k ∈ Finset.range (K + 1), (Nat.choose K k : ℝ) * p ^ k * (1 - p) ^ (K - k) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun k _ _ ↦
          mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp.1 k))
            (pow_nonneg (sub_nonneg.mpr hp.2) (K - k))
    _ = (p + (1 - p)) ^ K := by
        rw [add_pow]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    _ = 1 := by simp

/-- Complementary binomial tail bound: for $2 m < K$ and $p \in [0, 1]$,
$F_{K, p}(m) + F_{K, 1 - p}(m) \le 1$. -/
theorem binomCdf_add_one_sub_le_one (K : ℕ) {p : ℝ} (hp : p ∈ Set.Icc 0 1) {m : ℤ}
    (hm : 2 * m < (K : ℤ)) :
    binomCdf K p m + binomCdf K (1 - p) m ≤ 1 := by
  let S₁ := (Finset.range (K + 1)).filter (fun k : ℕ ↦ (k : ℤ) ≤ m)
  let S₂ := (Finset.range (K + 1)).filter (fun k : ℕ ↦ (K : ℤ) - m ≤ (k : ℤ))
  have hrefl : binomCdf K (1 - p) m =
      ∑ k ∈ S₂, (Nat.choose K k : ℝ) * p ^ k * (1 - p) ^ (K - k) := by
    rw [binomCdf_def]
    refine Finset.sum_nbij' (fun k ↦ K - k) (fun k ↦ K - k) ?_ ?_ ?_ ?_ ?_
    · intro k hk; simp only [S₂, Finset.mem_filter, Finset.mem_range] at hk ⊢
      exact ⟨by omega, by omega⟩
    · intro k hk; simp only [S₂, Finset.mem_filter, Finset.mem_range] at hk ⊢
      exact ⟨by omega, by omega⟩
    · intro k hk; simp only [Finset.mem_filter, Finset.mem_range] at hk; omega
    · intro k hk; simp only [S₂, Finset.mem_filter, Finset.mem_range] at hk; omega
    · intro k hk; simp only [Finset.mem_filter, Finset.mem_range] at hk
      have hle : k ≤ K := Nat.lt_succ_iff.mp hk.1
      rw [Nat.choose_symm hle, Nat.sub_sub_self hle, sub_sub_cancel]; ring
  have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun k hk1 hk2 ↦ by
    simp only [S₁, S₂, Finset.mem_filter] at hk1 hk2; omega
  rw [binomCdf_def, hrefl, ← Finset.sum_union hdisj]
  calc ∑ k ∈ S₁ ∪ S₂, (Nat.choose K k : ℝ) * p ^ k * (1 - p) ^ (K - k)
      ≤ ∑ k ∈ Finset.range (K + 1), (Nat.choose K k : ℝ) * p ^ k * (1 - p) ^ (K - k) :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
          fun k _ _ ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp.1 k))
            (pow_nonneg (sub_nonneg.mpr hp.2) (K - k))
    _ = (p + (1 - p)) ^ K := by
        rw [add_pow]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    _ = 1 := by simp

/-- At $p = 1$, $F_{K, 1}(m) = 0$ whenever $m < K$. -/
theorem binomCdf_one_of_lt {K : ℕ} {m : ℤ} (hm : m < (K : ℤ)) : binomCdf K 1 m = 0 := by
  rw [binomCdf_def]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_range] at hk
  simp [zero_pow (show K - k ≠ 0 by omega)]

/-- Identification of `binomCdf K p m` with the tail probability of the coordinate sum under
`bernoulliHomMeasure (Fin K) ⟨p, hp⟩`. -/
theorem binomCdf_eq_bernoulliHomMeasure (K : ℕ) {p : ℝ} (hp : p ∈ Set.Icc 0 1) (m : ℤ) :
    binomCdf K p m =
      (bernoulliHomMeasure (Fin K) ⟨p, hp⟩).real
        {ω | ((Finset.univ.filter (fun j : Fin K ↦ ω j = true)).card : ℤ) ≤ m} := by
  let q : unitInterval := ⟨p, hp⟩
  let cnt : (Fin K → Bool) → ℕ := fun ω ↦ (Finset.univ.filter (fun j : Fin K ↦ ω j = true)).card
  let A : Finset (Fin K → Bool) := Finset.univ.filter fun ω ↦ (cnt ω : ℤ) ≤ m
  have hset : {ω : Fin K → Bool | (cnt ω : ℤ) ≤ m} = (A : Set (Fin K → Bool)) := by
    ext ω; simp [A]
  rw [hset, bernoulliHomMeasure_def, bernoulliProdMeasure_real_apply_finset]
  have hterm : ∀ ω : Fin K → Bool,
      ∏ j : Fin K, (q : ℝ) ^ (ω j).toNat * (1 - (q : ℝ)) ^ (1 - (ω j).toNat) =
        p ^ cnt ω * (1 - p) ^ (K - cnt ω) := by
    intro ω
    rw [Finset.prod_mul_distrib]
    have h1 : ∏ j : Fin K, p ^ (ω j).toNat = p ^ cnt ω := by
      rw [Finset.prod_pow_eq_pow_sum]; congr 1
      dsimp only [cnt]
      rw [Finset.card_filter]; exact Finset.sum_congr rfl fun j _ ↦ by cases ω j <;> simp
    have h2 : ∏ j : Fin K, (1 - p) ^ (1 - (ω j).toNat) = (1 - p) ^ (K - cnt ω) := by
      rw [Finset.prod_pow_eq_pow_sum]; congr 1
      have hpart := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin K))) (p := fun j ↦ ω j = true)
      rw [Finset.card_univ, Fintype.card_fin] at hpart
      change cnt ω + (Finset.univ.filter (fun j : Fin K ↦ ¬ ω j = true)).card = K at hpart
      have hsum : ∑ j : Fin K, (1 - (ω j).toNat) =
          (Finset.univ.filter (fun j : Fin K ↦ ¬ ω j = true)).card := by
        rw [Finset.card_filter]; exact Finset.sum_congr rfl fun j _ ↦ by cases ω j <;> simp
      omega
    exact congrArg₂ (· * ·) h1 h2
  rw [Finset.sum_congr rfl fun ω _ ↦ hterm ω, binomCdf_def]; symm
  rw [← Finset.sum_fiberwise_of_maps_to (g := cnt)
      (t := (Finset.range (K + 1)).filter (fun k : ℕ ↦ (k : ℤ) ≤ m)) (fun ω hω ↦ by
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hω ⊢
    exact ⟨Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans (by simp)), hω⟩)]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hconst : ∑ ω ∈ A.filter (fun ω ↦ cnt ω = k), p ^ cnt ω * (1 - p) ^ (K - cnt ω) =
      ((A.filter (fun ω ↦ cnt ω = k)).card : ℝ) * (p ^ k * (1 - p) ^ (K - k)) := by
    rw [Finset.sum_congr rfl fun ω hω ↦ by rw [(Finset.mem_filter.mp hω).2]]
    simp
  rw [hconst, mul_assoc]; congr 1
  have hkm : (k : ℤ) ≤ m := (Finset.mem_filter.mp hk).2
  have hbij : (A.filter (fun ω ↦ cnt ω = k)).card =
      ((Finset.univ : Finset (Fin K)).powersetCard k).card := by
    refine Finset.card_nbij (fun ω ↦ Finset.univ.filter (fun j : Fin K ↦ ω j = true)) ?_ ?_ ?_
    · intro ω hω
      rw [Finset.mem_coe, Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, (Finset.mem_filter.mp (Finset.mem_coe.mp hω)).2⟩
    · intro ω₁ _ ω₂ _ heq; funext j
      have := Finset.ext_iff.mp heq j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
      cases h1 : ω₁ j <;> cases h2 : ω₂ j <;> simp_all
    · intro S hS; rw [Finset.mem_coe, Finset.mem_powersetCard] at hS
      refine ⟨fun j ↦ decide (j ∈ S), ?_, by ext j; simp⟩
      rw [Finset.mem_coe, Finset.mem_filter]
      simp [A, cnt, hS.2, hkm]
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private lemma hasSubgaussianMGF_centered_sum_bernoulli {ι : Type*}
    (p : ι → unitInterval) (S : Finset ι) :
    HasSubgaussianMGF (fun ω : ι → Bool ↦ ∑ j ∈ S, (occInd (ω j) - (p j : ℝ)))
      (S.card • ((1 : ℝ≥0) / 4)) (bernoulliProdMeasure p) := by
  have hind : iIndepFun (fun j (ω : ι → Bool) ↦ occInd (ω j) - (p j : ℝ))
      (bernoulliProdMeasure p) :=
    (iIndepFun_eval_bernoulliProdMeasure p).comp (fun j b ↦ occInd b - (p j : ℝ))
      (fun _ ↦ measurable_of_countable _)
  have hterm : ∀ j ∈ S, HasSubgaussianMGF (fun ω : ι → Bool ↦ occInd (ω j) - (p j : ℝ))
      ((1 : ℝ≥0) / 4) (bernoulliProdMeasure p) := fun j _ ↦ by
    have hmean : (bernoulliProdMeasure p)[fun ω : ι → Bool ↦ occInd (ω j)] = (p j : ℝ) := by
      have hm : MeasurableSet {ω : ι → Bool | ω j = true} :=
        (measurableSet_singleton true).preimage (measurable_pi_apply j)
      have heq : (fun ω : ι → Bool ↦ occInd (ω j)) = {ω | ω j = true}.indicator 1 := by
        ext ω
        simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
        cases ω j <;> simp
      rw [heq, integral_indicator_one hm, bernoulliProdMeasure_real_eval_true]
    have hsg := hasSubgaussianMGF_of_mem_Icc (μ := bernoulliProdMeasure p)
      (X := fun ω : ι → Bool ↦ occInd (ω j)) (a := (0 : ℝ)) (b := (1 : ℝ))
      ((measurable_of_countable occInd).comp (measurable_pi_apply j)).aemeasurable
      (Filter.Eventually.of_forall fun ω ↦ ⟨occInd_nonneg _, occInd_le_one _⟩)
    have hc : ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : ℝ≥0) = (1 : ℝ≥0) / 4 := by ext; norm_num
    rwa [hmean, hc] at hsg
  simpa only [Finset.sum_const] using HasSubgaussianMGF.sum_of_iIndepFun hind hterm

/-- Sharp Hoeffding bound for the binomial CDF at the Schelling cutoff $\kappa(K, T)$:
$|F_{K, p}(\kappa(K, T)) - \mathbf{1}_{p \le p_0(T)}| \le \exp(-2 K (p_0(T) - p)^2)$. -/
theorem abs_binomCdf_sub_indicator_le {K : ℕ} (hK : 0 < K) (T : ℝ) {p : ℝ}
    (hp : p ∈ Set.Icc 0 1) :
    |binomCdf K p (schellingKappa K T) - (if p ≤ thresholdMin T then 1 else 0)| ≤
      Real.exp (-2 * (K : ℝ) * (thresholdMin T - p) ^ 2) := by
  have hKr : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  obtain ⟨hkl, hku⟩ := schellingKappa_bounds K T
  let q : unitInterval := ⟨p, hp⟩
  let μ := bernoulliHomMeasure (Fin K) q
  have hsg := hasSubgaussianMGF_centered_sum_bernoulli (fun _ : Fin K ↦ q) Finset.univ
  rw [show (Finset.univ : Finset (Fin K)).card = K by simp] at hsg
  have hsum_eq : ∀ ω : Fin K → Bool,
      ∑ j : Fin K, (occInd (ω j) - p) =
        ((Finset.univ.filter (fun j : Fin K ↦ ω j = true)).card : ℝ) - (K : ℝ) * p := fun ω ↦ by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Finset.card_filter, Nat.cast_sum]
    congr 1; exact Finset.sum_congr rfl fun j _ ↦ by cases ω j <;> simp
  have hexp_simp : ∀ t : ℝ, Real.exp (-((K : ℝ) * t) ^ 2 /
      (2 * ((K • ((1 : ℝ≥0) / 4) : ℝ≥0) : ℝ))) = Real.exp (-2 * (K : ℝ) * t ^ 2) := fun t ↦ by
    congr 1
    simp only [nsmul_eq_mul, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_div,
      NNReal.coe_one, NNReal.coe_ofNat]
    field_simp [hKr.ne']; ring
  split_ifs with hle
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (binomCdf_le_one K hp _)),
      binomCdf_eq_bernoulliHomMeasure K hp]
    have hm : MeasurableSet {ω : Fin K → Bool |
        ((Finset.univ.filter (fun j : Fin K ↦ ω j = true)).card : ℤ) ≤ schellingKappa K T} :=
      Set.to_countable _ |>.measurableSet
    rw [← probReal_compl_eq_one_sub hm]
    have hincl : {ω : Fin K → Bool |
          ((Finset.univ.filter (fun j : Fin K ↦ ω j = true)).card : ℤ) ≤ schellingKappa K T}ᶜ ⊆
        {ω | (K : ℝ) * (thresholdMin T - p) ≤ ∑ j : Fin K, (occInd (ω j) - p)} := fun ω hω ↦ by
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hω ⊢
      rw [hsum_eq ω]
      have hge : (schellingKappa K T : ℝ) + 1 ≤
          ((Finset.univ.filter (fun j : Fin K ↦ ω j = true)).card : ℝ) := by
        exact_mod_cast Int.add_one_le_iff.mpr hω
      linarith
    calc μ.real _ ≤ μ.real _ := measureReal_mono hincl
      _ ≤ Real.exp _ := hsg.measure_ge_le (mul_nonneg hKr.le (sub_nonneg.mpr hle))
      _ = Real.exp (-2 * (K : ℝ) * (thresholdMin T - p) ^ 2) := hexp_simp _
  · push Not at hle
    rw [sub_zero, abs_of_nonneg (binomCdf_nonneg K hp _), binomCdf_eq_bernoulliHomMeasure K hp]
    have hincl : {ω : Fin K → Bool |
          ((Finset.univ.filter (fun j : Fin K ↦ ω j = true)).card : ℤ) ≤ schellingKappa K T} ⊆
        {ω | (K : ℝ) * (p - thresholdMin T) ≤ -(∑ j : Fin K, (occInd (ω j) - p))} := fun ω hω ↦ by
      simp only [Set.mem_ofPred_eq] at hω ⊢
      rw [hsum_eq ω]
      have hle' : ((Finset.univ.filter (fun j : Fin K ↦ ω j = true)).card : ℝ) ≤
          (schellingKappa K T : ℝ) := by exact_mod_cast hω
      linarith
    calc μ.real _ ≤ μ.real _ := measureReal_mono hincl
      _ ≤ Real.exp _ := hsg.neg.measure_ge_le (mul_nonneg hKr.le (sub_nonneg.mpr hle.le))
      _ = Real.exp (-2 * (K : ℝ) * (thresholdMin T - p) ^ 2) := by
          rw [hexp_simp]; congr 1; ring

/-- Strict-indicator variant of `abs_binomCdf_sub_indicator_le`:
$|F_{K, p}(\kappa(K, T)) - \mathbf{1}_{p < p_0(T)}| \le \exp(-2 K (p_0(T) - p)^2)$. -/
theorem abs_binomCdf_sub_indicator_lt_le {K : ℕ} (hK : 0 < K) (T : ℝ) {p : ℝ}
    (hp : p ∈ Set.Icc 0 1) :
    |binomCdf K p (schellingKappa K T) - (if p < thresholdMin T then 1 else 0)| ≤
      Real.exp (-2 * (K : ℝ) * (thresholdMin T - p) ^ 2) := by
  by_cases heq : p = thresholdMin T
  · subst heq
    simp only [lt_self_iff_false, ↓reduceIte, sub_zero, sub_self, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero, Real.exp_zero]
    rw [abs_of_nonneg (binomCdf_nonneg K hp _)]
    exact binomCdf_le_one K hp _
  · have hiff : (p < thresholdMin T) ↔ (p ≤ thresholdMin T) :=
      ⟨le_of_lt, fun h ↦ lt_of_le_of_ne h heq⟩
    simp only [hiff]; exact abs_binomCdf_sub_indicator_le hK T hp

/-- One-dimensional finite-range Schelling drift
$g_K(p) = (1 - p) F_{K, 1 - p}(\kappa(K, T)) - p F_{K, p}(\kappa(K, T))$. -/
noncomputable def schellingG (K : ℕ) (T p : ℝ) : ℝ :=
  (1 - p) * binomCdf K (1 - p) (schellingKappa K T) - p * binomCdf K p (schellingKappa K T)

/-- Definitional expansion of `schellingG`. -/
theorem schellingG_def (K : ℕ) (T p : ℝ) :
    schellingG K T p =
      (1 - p) * binomCdf K (1 - p) (schellingKappa K T) -
        p * binomCdf K p (schellingKappa K T) := rfl

@[simp, grind =]
theorem schellingG_one_sub (K : ℕ) (T p : ℝ) : schellingG K T (1 - p) = -schellingG K T p := by
  rw [schellingG_def, schellingG_def, sub_sub_cancel]; ring

/-- Vanishing of $g_K(0)$ for $K > 0$. -/
@[simp]
theorem schellingG_zero {K : ℕ} (hK : 0 < K) (T : ℝ) : schellingG K T 0 = 0 := by
  rw [schellingG_def, sub_zero, one_mul, zero_mul, sub_zero]
  exact binomCdf_one_of_lt (schellingKappa_lt_self hK T)

/-- Vanishing of $g_K(1)$ for $K > 0$. -/
@[simp]
theorem schellingG_one {K : ℕ} (hK : 0 < K) (T : ℝ) : schellingG K T 1 = 0 := by
  have h := schellingG_one_sub K T 0
  rw [sub_zero, schellingG_zero hK T, neg_zero] at h; exact h

/-- Pointwise bounds $-p \le g_K(p) \le 1 - p$ for $p \in [0, 1]$. -/
theorem schellingG_bounds (K : ℕ) (T : ℝ) {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    -p ≤ schellingG K T p ∧ schellingG K T p ≤ 1 - p := by
  have hp' : 1 - p ∈ Set.Icc 0 1 := ⟨sub_nonneg.mpr hp.2, by linarith [hp.1]⟩
  rw [schellingG_def]
  have h1 := binomCdf_nonneg K hp' (schellingKappa K T)
  have h2 := binomCdf_le_one K hp' (schellingKappa K T)
  have h3 := binomCdf_nonneg K hp (schellingKappa K T)
  have h4 := binomCdf_le_one K hp (schellingKappa K T)
  constructor <;> nlinarith [hp.1, hp.2]

/-- On constant density profiles $u \equiv p \in [0, 1]$, the discrete drift $G(i, u)$ equals
$g_{|V|}(p)$. -/
theorem schellingDrift_const {d N : ℕ} {V : Finset (Fin d → ZMod N)} (hV : V.Nonempty) (T : ℝ)
    (i : Fin d → ZMod N) {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    schellingDrift V T i (fun _ ↦ p) = schellingG V.card T p := by
  have hcplus : ∀ {q : ℝ}, q ∈ Set.Icc 0 1 →
      cPlusProfile V T 0 (fun _ ↦ q) = binomCdf V.card (1 - q) (schellingKappa V.card T) := by
    intro q hq
    rw [cPlusProfile_zero_eq_sum hV T, binomCdf_def]
    simp_rw [Set.projIcc_of_mem zero_le_one hq, Finset.prod_const]
    rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card)
      (t := (Finset.range (V.card + 1)).filter (fun k : ℕ ↦ (k : ℤ) ≤ schellingKappa V.card T))
      (fun A hA ↦ by
        simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_range] at hA ⊢
        exact ⟨Nat.lt_succ_of_le (Finset.card_le_card hA.1), hA.2⟩)]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hsum : ∑ A ∈ (V.powerset.filter (fun A ↦ (A.card : ℤ) ≤ schellingKappa V.card T)).filter
          (fun A ↦ A.card = k),
        (1 - q) ^ A.card * q ^ (V \ A).card =
        ∑ _A ∈ (V.powerset.filter (fun A ↦ (A.card : ℤ) ≤ schellingKappa V.card T)).filter
          (fun A ↦ A.card = k), (1 - q) ^ k * q ^ (V.card - k) :=
      Finset.sum_congr rfl fun A hA ↦ by
        have hA' := Finset.mem_filter.mp hA
        have hAV := Finset.mem_powerset.mp (Finset.mem_filter.mp hA'.1).1
        rw [Finset.card_sdiff_of_subset hAV, hA'.2]
    rw [hsum, Finset.sum_const, nsmul_eq_mul, sub_sub_cancel, mul_assoc]; congr 1
    have hfilt : (V.powerset.filter (fun A ↦ (A.card : ℤ) ≤ schellingKappa V.card T)).filter
        (fun A ↦ A.card = k) = V.powersetCard k := by
      ext A; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
      exact ⟨fun ⟨⟨hAV, _⟩, hc⟩ ↦ ⟨hAV, hc⟩,
        fun ⟨hAV, hc⟩ ↦ ⟨⟨hAV, hc ▸ (Finset.mem_filter.mp hk).2⟩, hc⟩⟩
    rw [hfilt, Finset.card_powersetCard]
  rw [schellingDrift_shift, schellingDrift_eq_of_mem_Icc V T 0 hp,
    ← cPlusProfile_one_sub hV T 0 (fun _ ↦ p), hcplus hp,
    hcplus (⟨sub_nonneg.mpr hp.2, by linarith [hp.1]⟩ : 1 - p ∈ Set.Icc 0 1),
    sub_sub_cancel, schellingG_def]; ring

/-- Limiting reaction nonlinearity
$g_\infty(p) = (1 - p)\mathbf{1}_{1 - p < p_0(T)} - p\mathbf{1}_{p \le p_0(T)}$. -/
noncomputable def schellingGInf (T p : ℝ) : ℝ :=
  (1 - p) * (if 1 - p < thresholdMin T then 1 else 0) -
    p * (if p ≤ thresholdMin T then 1 else 0)

/-- Definitional expansion of `schellingGInf`. -/
theorem schellingGInf_def (T p : ℝ) :
    schellingGInf T p =
      (1 - p) * (if 1 - p < thresholdMin T then 1 else 0) -
        p * (if p ≤ thresholdMin T then 1 else 0) := rfl

/-- Vanishing of $g_\infty(0)$. -/
@[simp]
theorem schellingGInf_zero (T : ℝ) : schellingGInf T 0 = 0 := by
  have h : ¬ (1 : ℝ) < thresholdMin T := not_lt.mpr ((thresholdMin_le_half T).trans (by norm_num))
  simp [schellingGInf_def, h]

/-- Vanishing of $g_\infty(1)$. -/
@[simp]
theorem schellingGInf_one (T : ℝ) : schellingGInf T 1 = 0 := by
  have h : ¬ (1 : ℝ) ≤ thresholdMin T :=
    not_le.mpr ((thresholdMin_le_half T).trans_lt (by norm_num))
  simp [schellingGInf_def, h]

/-- **Exponential convergence of $g_K$ to $g_\infty$**: for all $K > 0$, $T \in \mathbb{R}$, and
$p \in [0, 1]$,
$|g_K(p) - g_\infty(p)| \le \exp(-2K(p_0(T) - p)^2) + \exp(-2K(p_0(T) - (1 - p))^2)$. -/
theorem abs_schellingG_sub_schellingGInf_le {K : ℕ} (hK : 0 < K) (T : ℝ) {p : ℝ}
    (hp : p ∈ Set.Icc 0 1) :
    |schellingG K T p - schellingGInf T p| ≤
      Real.exp (-2 * (K : ℝ) * (thresholdMin T - p) ^ 2) +
        Real.exp (-2 * (K : ℝ) * (thresholdMin T - (1 - p)) ^ 2) := by
  have hp' : 1 - p ∈ Set.Icc 0 1 := ⟨sub_nonneg.mpr hp.2, by linarith [hp.1]⟩
  have h1 := abs_binomCdf_sub_indicator_le hK T hp
  have h2 := abs_binomCdf_sub_indicator_lt_le hK T hp'
  have hsplit : schellingG K T p - schellingGInf T p =
      (1 - p) * (binomCdf K (1 - p) (schellingKappa K T) -
          if 1 - p < thresholdMin T then 1 else 0) -
        p * (binomCdf K p (schellingKappa K T) - if p ≤ thresholdMin T then 1 else 0) := by
    rw [schellingG_def, schellingGInf_def]; ring
  rw [hsplit]
  calc |(1 - p) * (binomCdf K (1 - p) (schellingKappa K T) -
            if 1 - p < thresholdMin T then 1 else 0) -
          p * (binomCdf K p (schellingKappa K T) - if p ≤ thresholdMin T then 1 else 0)|
      ≤ (1 - p) * |binomCdf K (1 - p) (schellingKappa K T) -
            if 1 - p < thresholdMin T then 1 else 0| +
          p * |binomCdf K p (schellingKappa K T) - if p ≤ thresholdMin T then 1 else 0| := by
        refine (abs_sub _ _).trans_eq ?_
        rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hp.2), abs_of_nonneg hp.1]
    _ ≤ 1 * Real.exp (-2 * (K : ℝ) * (thresholdMin T - (1 - p)) ^ 2) +
          1 * Real.exp (-2 * (K : ℝ) * (thresholdMin T - p) ^ 2) :=
        add_le_add (mul_le_mul (by linarith [hp.1]) h2 (abs_nonneg _) zero_le_one)
          (mul_le_mul hp.2 h1 (abs_nonneg _) zero_le_one)
    _ = Real.exp (-2 * (K : ℝ) * (thresholdMin T - p) ^ 2) +
          Real.exp (-2 * (K : ℝ) * (thresholdMin T - (1 - p)) ^ 2) := by ring

/-- Boundary drift signs: for $0 < \delta < 1 / (4e)$, $T \in [4\delta, 1 - 4\delta]$, and
$K > |\log \delta| / (4 \delta^2)$, we have $g_K(2\delta) < -\delta$ and
$g_K(1 - 2\delta) > \delta$. -/
theorem schellingG_two_mul_lt_neg_and_gt {K : ℕ} {T δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ < 1 / (4 * Real.exp 1)) (hT : T ∈ Set.Icc (4 * δ) (1 - 4 * δ))
    (hK : |Real.log δ| / (4 * δ ^ 2) < (K : ℝ)) :
    schellingG K T (2 * δ) < -δ ∧ δ < schellingG K T (1 - 2 * δ) := by
  have he : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
  have hδ_lt : δ < 1 / 8 :=
    hδ1.trans (by rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith)
  have hKpos : 0 < K := by
    by_contra h0
    have hK0 : K = 0 := Nat.eq_zero_of_not_pos h0
    rw [hK0, Nat.cast_zero] at hK
    exact not_lt_of_ge (div_nonneg (abs_nonneg _) (by positivity)) hK
  have hp0 : 4 * δ ≤ thresholdMin T := le_min hT.1 (by linarith [hT.2])
  have hp2 : 2 * δ ∈ Set.Icc 0 1 := ⟨by linarith, by linarith⟩
  have hgInf : schellingGInf T (2 * δ) = -(2 * δ) := by
    rw [schellingGInf_def]
    have hlt1 : ¬ (1 - 2 * δ < thresholdMin T) := by linarith [thresholdMin_le_half T]
    have hle2 : 2 * δ ≤ thresholdMin T := by linarith
    simp [hlt1, hle2]
  have hexp1 : Real.exp (-2 * (K : ℝ) * (thresholdMin T - 2 * δ) ^ 2) ≤
      Real.exp (-8 * (K : ℝ) * δ ^ 2) := by
    apply Real.exp_le_exp.mpr
    have hsq : (2 * δ) ^ 2 ≤ (thresholdMin T - 2 * δ) ^ 2 := by nlinarith
    nlinarith [Nat.cast_nonneg (α := ℝ) K]
  have hexp2 : Real.exp (-2 * (K : ℝ) * (thresholdMin T - (1 - 2 * δ)) ^ 2) ≤
      Real.exp (-8 * (K : ℝ) * δ ^ 2) := by
    apply Real.exp_le_exp.mpr
    have hsq : (2 * δ) ^ 2 ≤ (thresholdMin T - (1 - 2 * δ)) ^ 2 := by
      nlinarith [thresholdMin_le_half T]
    nlinarith [Nat.cast_nonneg (α := ℝ) K]
  have hlog : Real.log δ < 0 := Real.log_neg hδ0 (by linarith)
  have hKmul : -Real.log δ < 4 * (K : ℝ) * δ ^ 2 := by
    rw [abs_of_neg hlog, div_lt_iff₀ (by positivity)] at hK; linarith
  have hexp_lt : Real.exp (-8 * (K : ℝ) * δ ^ 2) < δ ^ 2 := by
    have hlt : -8 * (K : ℝ) * δ ^ 2 < Real.log (δ ^ 2) := by
      rw [Real.log_pow]; norm_num; linarith
    calc Real.exp (-8 * (K : ℝ) * δ ^ 2) < Real.exp (Real.log (δ ^ 2)) := Real.exp_lt_exp.mpr hlt
      _ = δ ^ 2 := Real.exp_log (by positivity)
  have hbound := abs_schellingG_sub_schellingGInf_le hKpos T hp2
  rw [hgInf] at hbound
  have hlt : schellingG K T (2 * δ) < -δ := by nlinarith [(abs_le.mp hbound).2]
  exact ⟨hlt, by rw [schellingG_one_sub]; linarith⟩

/-- Derivative $r_K'(q) = -2 g_K((q + 1)/2)$ of the centered finite-range potential. -/
noncomputable def schellingRDeriv (K : ℕ) (T q : ℝ) : ℝ :=
  -2 * schellingG K T ((q + 1) / 2)

/-- Definitional expansion of `schellingRDeriv`. -/
theorem schellingRDeriv_def (K : ℕ) (T q : ℝ) :
    schellingRDeriv K T q = -2 * schellingG K T ((q + 1) / 2) := rfl

@[simp]
theorem schellingRDeriv_neg_one {K : ℕ} (hK : 0 < K) (T : ℝ) : schellingRDeriv K T (-1) = 0 := by
  simp [schellingRDeriv_def, schellingG_zero hK T]

@[simp]
theorem schellingRDeriv_one {K : ℕ} (hK : 0 < K) (T : ℝ) : schellingRDeriv K T 1 = 0 := by
  rw [schellingRDeriv_def]; norm_num [schellingG_one hK T]

/-- Truncated centered nonlinearity $h_K(q)$ equal to $-r_K'(q) + q$ on $[-1, 1]$, $-1$ for
$q < -1$, and $1$ for $q > 1$. -/
noncomputable def schellingH (K : ℕ) (T q : ℝ) : ℝ :=
  if q < -1 then -1 else if q ≤ 1 then -schellingRDeriv K T q + q else 1

/-- Definitional expansion of `schellingH`. -/
theorem schellingH_def (K : ℕ) (T q : ℝ) :
    schellingH K T q =
      if q < -1 then -1 else if q ≤ 1 then -schellingRDeriv K T q + q else 1 := rfl

/-- On $[-1, 1]$, $h_K(q) = 2 g_K((q + 1)/2) + q$. -/
theorem schellingH_eq_two_mul_schellingG_add (K : ℕ) (T : ℝ) {q : ℝ} (hq : q ∈ Set.Icc (-1) 1) :
    schellingH K T q = 2 * schellingG K T ((q + 1) / 2) + q := by
  rw [schellingH_def]; split_ifs <;> try linarith [hq.1, hq.2]
  rw [schellingRDeriv_def]; ring

/-- Odd symmetry $h_K(-q) = -h_K(q)$ on all of $\mathbb{R}$. -/
theorem schellingH_neg (K : ℕ) (T q : ℝ) : schellingH K T (-q) = -schellingH K T q := by
  rw [schellingH_def, schellingH_def]
  split_ifs <;> try linarith
  rw [schellingRDeriv_def, schellingRDeriv_def,
    show (-q + 1) / 2 = 1 - (q + 1) / 2 by ring, schellingG_one_sub]; ring

/-- Global Lipschitz continuity of $h_K$ on $\mathbb{R}$ for every $K > 0$. -/
theorem lipschitzWith_schellingH {K : ℕ} (hK : 0 < K) (T : ℝ) :
    ∃ L : ℝ≥0, LipschitzWith L (schellingH K T) := by
  let f : ℝ → ℝ := fun q ↦ 2 * schellingG K T ((q + 1) / 2) + q
  have hcd_cdf : ∀ m : ℤ, ContDiff ℝ 1 (fun p : ℝ ↦ binomCdf K p m) := fun m ↦
    ContDiff.sum fun k _ ↦
      ((contDiff_const.mul (contDiff_id.pow k)).mul ((contDiff_const.sub contDiff_id).pow (K - k)))
  have hcd_g : ContDiff ℝ 1 (fun p : ℝ ↦ schellingG K T p) :=
    ((contDiff_const.sub contDiff_id).mul
        ((hcd_cdf _).comp (contDiff_const.sub contDiff_id))).sub
      (contDiff_id.mul (hcd_cdf _))
  have hcd_f : ContDiff ℝ 1 f :=
    (contDiff_const.mul
      (hcd_g.comp ((contDiff_id.add contDiff_const).div_const 2))).add contDiff_id
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (hcd_f.continuous_deriv le_rfl).continuousOn
  let L : ℝ≥0 := Real.toNNReal (max C 0)
  have hf_lip : LipschitzOnWith L f (Set.Icc (-1) 1) := by
    refine (convex_Icc (-1 : ℝ) 1).lipschitzOnWith_of_nnNorm_deriv_le
      (fun x _ ↦ hcd_f.differentiable one_ne_zero x) fun x hx ↦ ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm]
    exact (hC x hx).trans ((le_max_left C 0).trans (Real.le_coe_toNNReal _))
  have hproj : ∀ q : ℝ, schellingH K T q = f (Set.projIcc (-1) 1 (by norm_num) q : ℝ) := fun q ↦ by
    rcases lt_or_ge q (-1) with h1 | h1
    · rw [schellingH_def, Set.projIcc_of_le_left (by norm_num) h1.le]
      simp [f, h1, schellingG_zero hK T]
    · rcases le_or_gt q 1 with h2 | h2
      · rw [schellingH_eq_two_mul_schellingG_add K T ⟨h1, h2⟩,
          Set.projIcc_of_mem (by norm_num) ⟨h1, h2⟩]
      · rw [schellingH_def, Set.projIcc_of_right_le (by norm_num) h2.le]
        have hn1 : ¬ (q < -1) := by linarith
        have hn2 : ¬ (q ≤ 1) := not_le.mpr h2
        simp [f, hn1, hn2, show (1 + 1 : ℝ) / 2 = 1 by norm_num, schellingG_one hK T]
  refine ⟨L, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  rw [hproj x, hproj y]
  have hlip := hf_lip.dist_le_mul (Set.projIcc (-1) 1 (by norm_num) x)
    (Set.projIcc (-1) 1 (by norm_num) x).2 (Set.projIcc (-1) 1 (by norm_num) y)
    (Set.projIcc (-1) 1 (by norm_num) y).2
  have hproj_lip :
      dist (Set.projIcc (-1) 1 (by norm_num) x : ℝ) (Set.projIcc (-1) 1 (by norm_num) y : ℝ) ≤
        dist x y := by
    simpa only [Subtype.dist_eq, NNReal.coe_one, one_mul] using
      (LipschitzWith.projIcc (by norm_num : (-1 : ℝ) ≤ 1)).dist_le_mul x y
  exact hlip.trans (mul_le_mul_of_nonneg_left hproj_lip L.2)

/-- Continuity of $h_K$ on $\mathbb{R}$ for $K > 0$. -/
theorem continuous_schellingH {K : ℕ} (hK : 0 < K) (T : ℝ) : Continuous (schellingH K T) :=
  let ⟨_, hL⟩ := lipschitzWith_schellingH hK T; hL.continuous

/-- Uniform bound $|h_K(q)| \le 1$ for all $K \in \mathbb{N}$ and $T, q \in \mathbb{R}$. -/
theorem abs_schellingH_le_one (K : ℕ) (T q : ℝ) : |schellingH K T q| ≤ 1 := by
  rw [schellingH_def]
  split_ifs with h1 h2
  · norm_num
  · have hq : q ∈ Set.Icc (-1) 1 := ⟨not_lt.mp h1, h2⟩
    have hp : (q + 1) / 2 ∈ Set.Icc 0 1 := ⟨by linarith [hq.1], by linarith [hq.2]⟩
    set cp := binomCdf K (1 - (q + 1) / 2) (schellingKappa K T)
    set cm := binomCdf K ((q + 1) / 2) (schellingKappa K T)
    have hcp0 : 0 ≤ cp := binomCdf_nonneg K ⟨by linarith [hp.2], by linarith [hp.1]⟩ _
    have hcm0 : 0 ≤ cm := binomCdf_nonneg K hp _
    have hsum : cm + cp ≤ 1 := binomCdf_add_one_sub_le_one K hp (two_mul_schellingKappa_lt K T)
    have hrew : -schellingRDeriv K T q + q = cp - cm + q * (1 - cp - cm) := by
      rw [schellingRDeriv_def, schellingG_def]; ring
    rw [hrew, abs_le]; constructor <;> nlinarith [hq.1, hq.2]
  · norm_num

/-- Sharp one-sided asymptotic bounds for $h_K$ near $\pm 2\rho(T)$ for $K \ge K_0$. -/
theorem schellingH_bounds_near_threshold {T ε : ℝ} (hT : T ∈ Set.Icc 0 1) (hε : 0 < ε)
    (hρε : 0 < 2 * thresholdShift T - ε) :
    ∃ K₀ : ℕ, ∀ K ≥ K₀,
      (∀ q ∈ Set.Icc (2 * thresholdShift T - ε) (2 * thresholdShift T + ε),
        2 * thresholdShift T - 2 * ε ≤ schellingH K T q ∧ schellingH K T q ≤ 1) ∧
      (∀ q ∈ Set.Icc (-2 * thresholdShift T - ε) (-2 * thresholdShift T + ε),
        -1 ≤ schellingH K T q ∧ schellingH K T q ≤ -2 * thresholdShift T + 2 * ε) := by
  set ρ := thresholdShift T
  have hρpos : 0 < ρ := by linarith
  have hlim : Filter.Tendsto (fun K : ℕ ↦ 2 * Real.exp (-2 * (K : ℝ) * ρ ^ 2))
      Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun K : ℕ ↦ -(2 * ρ ^ 2) * (K : ℝ)) Filter.atTop Filter.atBot :=
      Filter.Tendsto.const_mul_atTop_of_neg (by positivity |> neg_lt_zero.mpr)
        tendsto_natCast_atTop_atTop
    have h2 : Filter.Tendsto (fun K : ℕ ↦ 2 * Real.exp (-(2 * ρ ^ 2) * (K : ℝ)))
        Filter.atTop (nhds 0) := by
      simpa only [mul_zero, Function.comp_def] using (Real.tendsto_exp_atBot.comp h1).const_mul 2
    exact h2.congr fun K ↦ by congr 2; ring
  obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.mp hlim ε hε
  refine ⟨max K₁ 1, fun K hK ↦ ?_⟩
  have hKpos : 0 < K := Nat.lt_of_lt_of_le Nat.zero_lt_one (le_of_max_le_right hK)
  have hKe : 2 * Real.exp (-2 * (K : ℝ) * ρ ^ 2) ≤ ε := by
    have hd := hK₁ K (le_of_max_le_left hK)
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at hd; exact hd.le
  have hpos_side : ∀ q ∈ Set.Icc (2 * ρ - ε) (2 * ρ + ε),
      2 * ρ - 2 * ε ≤ schellingH K T q ∧ schellingH K T q ≤ 1 := by
    intro q hq
    refine ⟨?_, (abs_le.mp (abs_schellingH_le_one K T q)).2⟩
    rcases le_or_gt q 1 with hq1 | hq1
    · have hqIcc : q ∈ Set.Icc (-1) 1 := ⟨by linarith [hq.1], hq1⟩
      have hp : (q + 1) / 2 ∈ Set.Icc 0 1 := ⟨by linarith [hqIcc.1], by linarith [hqIcc.2]⟩
      rw [schellingH_eq_two_mul_schellingG_add K T hqIcc, schellingG_def]
      have hcp0 := binomCdf_nonneg K (⟨by linarith [hp.2], by linarith [hp.1]⟩ :
        1 - (q + 1) / 2 ∈ Set.Icc 0 1) (schellingKappa K T)
      have hcm0 := binomCdf_nonneg K hp (schellingKappa K T)
      have hpgt : thresholdMin T < (q + 1) / 2 := by
        linarith [thresholdMin_add_thresholdShift T, hq.1]
      have hcm_le : binomCdf K ((q + 1) / 2) (schellingKappa K T) ≤
          Real.exp (-2 * (K : ℝ) * ρ ^ 2) := by
        have hb := abs_binomCdf_sub_indicator_le hKpos T hp
        simp only [not_le.mpr hpgt, ↓reduceIte, sub_zero, abs_of_nonneg hcm0] at hb
        refine hb.trans (Real.exp_le_exp.mpr ?_)
        have hsq : ρ ^ 2 ≤ (thresholdMin T - (q + 1) / 2) ^ 2 := by
          nlinarith [thresholdMin_add_thresholdShift T, hq.1]
        nlinarith [Nat.cast_nonneg (α := ℝ) K]
      nlinarith [hq.1, hq1, hcp0, hcm0, hcm_le, hKe]
    · rw [schellingH_def]
      split_ifs <;> linarith [thresholdShift_le_half hT]
  refine ⟨hpos_side, fun q hq ↦ ?_⟩
  have hneg := hpos_side (-q) ⟨by linarith [hq.2], by linarith [hq.1]⟩
  rw [schellingH_neg K T q] at hneg
  exact ⟨by linarith [hneg.2], by linarith [hneg.1]⟩

/-- Limiting left-continuous reaction nonlinearity
$h_\infty(q) = -\mathbf{1}_{q \le -2\rho} + q\mathbf{1}_{-2\rho < q \le 2\rho} +
\mathbf{1}_{q > 2\rho}$. -/
noncomputable def schellingHInf (T q : ℝ) : ℝ :=
  if q ≤ -2 * thresholdShift T then -1 else if q ≤ 2 * thresholdShift T then q else 1

/-- Definitional expansion of `schellingHInf`. -/
theorem schellingHInf_def (T q : ℝ) :
    schellingHInf T q =
      if q ≤ -2 * thresholdShift T then -1 else if q ≤ 2 * thresholdShift T then q else 1 := rfl

/-- Right-continuous envelope
$h_\infty^+(q) = -\mathbf{1}_{q < -2\rho} + q\mathbf{1}_{-2\rho \le q < 2\rho} +
\mathbf{1}_{q \ge 2\rho}$ giving the upper endpoint of $\partial H_\infty(q)$. -/
noncomputable def schellingHInfRight (T q : ℝ) : ℝ :=
  if q < -2 * thresholdShift T then -1 else if q < 2 * thresholdShift T then q else 1

/-- Definitional expansion of `schellingHInfRight`. -/
theorem schellingHInfRight_def (T q : ℝ) :
    schellingHInfRight T q =
      if q < -2 * thresholdShift T then -1 else if q < 2 * thresholdShift T then q else 1 := rfl

/-- Exact identity $h_\infty(q) = 2 g_\infty((q + 1)/2) + q$ for all $T, q \in \mathbb{R}$. -/
theorem schellingHInf_eq_two_mul_schellingGInf_add (T q : ℝ) :
    schellingHInf T q = 2 * schellingGInf T ((q + 1) / 2) + q := by
  have hρ0 := thresholdShift_nonneg T
  have hp0 : thresholdMin T = 1 / 2 - thresholdShift T := by
    linarith [thresholdMin_add_thresholdShift T]
  rw [schellingHInf_def, schellingGInf_def, hp0]
  split_ifs <;> linarith

/-- Monotonicity of $h_\infty$ on $\mathbb{R}$ for $T \in [0, 1]$. -/
theorem schellingHInf_mono {T : ℝ} (hT : T ∈ Set.Icc 0 1) : Monotone (schellingHInf T) := by
  have h2ρ : 2 * thresholdShift T ≤ 1 := by linarith [thresholdShift_le_half hT]
  intro x y hxy; rw [schellingHInf_def, schellingHInf_def]; split_ifs <;> linarith

/-- Pointwise dominance $h_\infty(q) \le h_\infty^+(q)$ for $T \in [0, 1]$. -/
theorem schellingHInf_le_schellingHInfRight {T : ℝ} (hT : T ∈ Set.Icc 0 1) (q : ℝ) :
    schellingHInf T q ≤ schellingHInfRight T q := by
  have h2ρ : 2 * thresholdShift T ≤ 1 := by linarith [thresholdShift_le_half hT]
  rw [schellingHInf_def, schellingHInfRight_def]; split_ifs <;> linarith

/-- Convex limiting potential $H_\infty(q)$ (repaired continuous left branch
$-q - 2\rho + 2\rho^2$) whose subdifferential is $[h_\infty(q), h_\infty^+(q)]$. -/
noncomputable def schellingPotential (T q : ℝ) : ℝ :=
  if q ≤ -2 * thresholdShift T then -q - 2 * thresholdShift T + 2 * thresholdShift T ^ 2
  else if q ≤ 2 * thresholdShift T then q ^ 2 / 2
  else q - 2 * thresholdShift T + 2 * thresholdShift T ^ 2

/-- Definitional expansion of `schellingPotential`. -/
theorem schellingPotential_def (T q : ℝ) :
    schellingPotential T q =
      if q ≤ -2 * thresholdShift T then -q - 2 * thresholdShift T + 2 * thresholdShift T ^ 2
      else if q ≤ 2 * thresholdShift T then q ^ 2 / 2
      else q - 2 * thresholdShift T + 2 * thresholdShift T ^ 2 := rfl

@[simp, grind =]
theorem schellingPotential_neg (T q : ℝ) : schellingPotential T (-q) = schellingPotential T q := by
  have hρ0 := thresholdShift_nonneg T
  rw [schellingPotential_def, schellingPotential_def]
  split_ifs <;> nlinarith

private lemma schellingPotential_eq_sq_div_two (T : ℝ) {x : ℝ}
    (hx : x ∈ Set.Icc (-2 * thresholdShift T) (2 * thresholdShift T)) :
    schellingPotential T x = x ^ 2 / 2 := by
  rw [schellingPotential_def]
  split_ifs with h1 h2
  · have heq : x = -2 * thresholdShift T := le_antisymm h1 hx.1
    rw [heq]; ring
  · rfl
  · exfalso; exact h2 hx.2

/-- Exact subdifferential characterization of the limiting convex potential $H_\infty$ for
$T \in [0, 1]$: $w \in \partial H_\infty(q)$ if and only if
$h_\infty(q) \le w \le h_\infty^+(q)$. -/
theorem mem_subdifferential_schellingPotential_iff {T : ℝ} (hT : T ∈ Set.Icc 0 1) (q w : ℝ) :
    w ∈ TauCeti.subdifferential (LinearMap.mul ℝ ℝ)
        (fun x ↦ (schellingPotential T x : EReal)) q ↔
      schellingHInf T q ≤ w ∧ w ≤ schellingHInfRight T q := by
  rw [TauCeti.mem_subdifferential_coe_iff]
  simp only [LinearMap.mul_apply']
  set ρ := thresholdShift T
  have hρ0 : 0 ≤ ρ := thresholdShift_nonneg T
  have h2ρ : 2 * ρ ≤ 1 := by linarith [thresholdShift_le_half hT]
  constructor
  · intro htest
    rcases lt_or_ge q (-2 * ρ) with hql | hql
    · have hlo := htest (q - 1)
      have hhi := htest ((q - 2 * ρ) / 2)
      simp_rw [schellingPotential_def] at hlo hhi
      split_ifs at hlo hhi <;> try linarith
      rw [schellingHInf_def, schellingHInfRight_def]
      refine ⟨?_, ?_⟩ <;> (split_ifs <;> nlinarith)
    · rcases lt_or_ge (2 * ρ) q with hqr | hqr
      · have hhi := htest (q + 1)
        have hlo := htest ((q + 2 * ρ) / 2)
        simp_rw [schellingPotential_def] at hlo hhi
        split_ifs at hlo hhi <;> try linarith
        rw [schellingHInf_def, schellingHInfRight_def]
        refine ⟨?_, ?_⟩ <;> (split_ifs <;> nlinarith)
      · rcases eq_or_lt_of_le hρ0 with hρ_zero | hρ_pos
        · have hq0 : q = 0 := by linarith
          subst hq0
          have hlo := htest (-1)
          have hhi := htest 1
          simp_rw [schellingPotential_def] at hlo hhi
          split_ifs at hlo hhi <;> try linarith
          rw [schellingHInf_def, schellingHInfRight_def]
          refine ⟨?_, ?_⟩ <;> (split_ifs <;> linarith)
        · refine ⟨?_, ?_⟩
          · rcases eq_or_lt_of_le hql with hq_eq | hq_gt
            · have hlo := htest (q - 1)
              simp_rw [schellingPotential_def] at hlo
              split_ifs at hlo <;> try linarith
              rw [schellingHInf_def]
              split_ifs; linarith
            · have hw : q ≤ w := by
                by_contra hlt; push Not at hlt
                let t := min (q + 2 * ρ) (q - w)
                have ht0 : 0 < t := lt_min (by linarith) (by linarith)
                have hlo := htest (q - t)
                rw [schellingPotential_eq_sq_div_two T ⟨hql, hqr⟩,
                  schellingPotential_eq_sq_div_two T
                    ⟨by linarith [min_le_left (q + 2 * ρ) (q - w)], by linarith⟩] at hlo
                nlinarith [min_le_right (q + 2 * ρ) (q - w)]
              rw [schellingHInf_def]
              split_ifs <;> linarith
          · rcases eq_or_lt_of_le hqr with hq_eq | hq_lt
            · have hhi := htest (q + 1)
              rw [schellingPotential_eq_sq_div_two T ⟨hql, hqr⟩] at hhi
              rw [schellingPotential_def] at hhi
              split_ifs at hhi <;> try linarith
              rw [schellingHInfRight_def]
              split_ifs <;> nlinarith
            · have hw : w ≤ q := by
                by_contra hgt; push Not at hgt
                let t := min (2 * ρ - q) (w - q)
                have ht0 : 0 < t := lt_min (by linarith) (by linarith)
                have hhi := htest (q + t)
                rw [schellingPotential_eq_sq_div_two T ⟨hql, hqr⟩,
                  schellingPotential_eq_sq_div_two T
                    ⟨by linarith, by linarith [min_le_left (2 * ρ - q) (w - q)]⟩] at hhi
                nlinarith [min_le_right (2 * ρ - q) (w - q)]
              rw [schellingHInfRight_def]
              split_ifs <;> linarith
  · rintro ⟨hwl, hwu⟩ q'
    rw [schellingHInf_def] at hwl; rw [schellingHInfRight_def] at hwu
    rw [schellingPotential_def, schellingPotential_def]
    split_ifs at hwl hwu ⊢ <;>
      nlinarith [sq_nonneg (q' - q), sq_nonneg (q' + 2 * ρ), sq_nonneg (q' - 2 * ρ)]

end OneDimNonlinearities

/-! ### Local mean-field law of large numbers and drift convergence -/

section LawOfLargeNumbers

variable {d : ℕ}

/-- **Law of large numbers for the local mean field**: if $v : \mathbb{T}^d \to [0, 1]$ is
continuous at $0$, $K_N = |V_N| \to \infty$, and $\max_{j \in V_N} d(j/N, 0) \to 0$, then
$\rho_0(\eta)$ converges to $v(0)$ in probability under $\nu_{v(\cdot / N)}$. -/
theorem tendsto_meanField_prob_zero {v : UnitAddTorus (Fin d) → ℝ}
    (hv_cont : ContinuousAt v 0) (hv_mem : ∀ x, v x ∈ Set.Icc 0 1)
    {V : ∀ N : ℕ+, Finset (Fin d → ZMod N)}
    (hK : Filter.Tendsto (fun N : ℕ+ ↦ (V N).card) Filter.atTop Filter.atTop)
    (hV : Filter.Tendsto (fun N : ℕ+ ↦ (V N).sup (fun j ↦ nndist (torusEmbed j) 0))
      Filter.atTop (nhds 0))
    {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto
      (fun N : ℕ+ ↦ (bernoulliProdProfile (fun i ↦ v (torusEmbed i))).real
        {η | ε ≤ |meanField (V N) 0 η - v 0|})
      Filter.atTop (nhds 0) := by
  have hbound_lim : Filter.Tendsto
      (fun N : ℕ+ ↦ 2 * Real.exp (-((V N).card : ℝ) * ε ^ 2 / 2))
      Filter.atTop (nhds 0) := by
    have hKreal : Filter.Tendsto (fun N : ℕ+ ↦ ((V N).card : ℝ)) Filter.atTop Filter.atTop :=
      tendsto_natCast_atTop_atTop.comp hK
    have hneg : Filter.Tendsto (fun N : ℕ+ ↦ -(ε ^ 2 / 2) * ((V N).card : ℝ))
        Filter.atTop Filter.atBot :=
      Filter.Tendsto.const_mul_atTop_of_neg (by positivity |> neg_lt_zero.mpr) hKreal
    have h2 : Filter.Tendsto (fun N : ℕ+ ↦ 2 * Real.exp (-(ε ^ 2 / 2) * ((V N).card : ℝ)))
        Filter.atTop (nhds 0) := by
      simpa only [mul_zero, Function.comp_def] using (Real.tendsto_exp_atBot.comp hneg).const_mul 2
    exact h2.congr fun N ↦ by congr 2; ring
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hbound_lim
  obtain ⟨δ, hδpos, hδ⟩ := Metric.continuousAt_iff.mp hv_cont (ε / 2) (half_pos hε)
  have hev_rad : ∀ᶠ N : ℕ+ in Filter.atTop, ∀ j ∈ V N, dist (torusEmbed j) 0 < δ := by
    have hlt : ∀ᶠ N : ℕ+ in Filter.atTop,
        (V N).sup (fun j ↦ nndist (torusEmbed j) 0) < ⟨δ, hδpos.le⟩ :=
      (tendsto_order.mp hV).2 ⟨δ, hδpos.le⟩ (by exact_mod_cast hδpos)
    filter_upwards [hlt] with N hN j hj
    exact_mod_cast (Finset.sup_lt_iff (by exact_mod_cast hδpos)).mp hN j hj
  filter_upwards [hev_rad, Filter.tendsto_atTop.mp hK 1] with N hrad hcard
  have hKpos : (0 : ℝ) < ((V N).card : ℝ) :=
    Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hcard)
  let u : (Fin d → ZMod N) → ℝ := fun i ↦ v (torusEmbed i)
  let p : (Fin d → ZMod N) → unitInterval := fun i ↦ Set.projIcc 0 1 zero_le_one (u i)
  have hp_val : ∀ i, (p i : ℝ) = u i := fun i ↦ by
    dsimp only [p]; rw [Set.projIcc_of_mem zero_le_one (hv_mem (torusEmbed i))]
  let m : ℝ := (∑ j ∈ V N, u j) / ((V N).card : ℝ)
  have hm_close : |m - v 0| ≤ ε / 2 := by
    have hdiff : m - v 0 = (∑ j ∈ V N, (u j - v 0)) / ((V N).card : ℝ) := by
      simp only [m, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, sub_div,
        mul_div_cancel_left₀ _ hKpos.ne']
    rw [hdiff, abs_div, abs_of_pos hKpos, div_le_iff₀ hKpos]
    calc |∑ j ∈ V N, (u j - v 0)| ≤ ∑ j ∈ V N, |u j - v 0| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ V N, (ε / 2) := Finset.sum_le_sum fun j hj ↦ by
          have := hδ (hrad j hj); rw [Real.dist_eq] at this; exact this.le
      _ = ε / 2 * ((V N).card : ℝ) := by simp [mul_comm]
  have hsg := hasSubgaussianMGF_centered_sum_bernoulli p (V N)
  have hsum_eq : ∀ η : (Fin d → ZMod N) → Bool,
      ∑ j ∈ V N, (occInd (η j) - (p j : ℝ)) = ((V N).card : ℝ) * (meanField (V N) 0 η - m) := by
    intro η; simp_rw [hp_val]; rw [Finset.sum_sub_distrib, meanField_def]
    simp only [zero_add, m, ← sub_div, mul_div_cancel₀ _ hKpos.ne']
  have hsub : {η : (Fin d → ZMod N) → Bool | ε ≤ |meanField (V N) 0 η - v 0|} ⊆
      {η | ((V N).card : ℝ) * (ε / 2) ≤ ∑ j ∈ V N, (occInd (η j) - (p j : ℝ))} ∪
      {η | ((V N).card : ℝ) * (ε / 2) ≤ -(∑ j ∈ V N, (occInd (η j) - (p j : ℝ)))} := fun η hη ↦ by
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hη ⊢
    have hge : ε / 2 ≤ |meanField (V N) 0 η - m| := by
      linarith [abs_sub_le (meanField (V N) 0 η) m (v 0)]
    rw [hsum_eq η]
    rcases le_abs.mp hge with h1 | h1
    · left; nlinarith
    · right; nlinarith
  have hε2 : 0 ≤ ((V N).card : ℝ) * (ε / 2) := by positivity
  have hexp_eq : Real.exp (-(((V N).card : ℝ) * (ε / 2)) ^ 2 /
      (2 * (((V N).card • ((1 : ℝ≥0) / 4) : ℝ≥0) : ℝ))) =
      Real.exp (-((V N).card : ℝ) * ε ^ 2 / 2) := by
    congr 1; simp only [nsmul_eq_mul, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_div,
      NNReal.coe_one, NNReal.coe_ofNat]; field_simp [hKpos.ne']; ring
  have ht1 := hexp_eq ▸ hsg.measure_ge_le hε2
  have ht2 := hexp_eq ▸ hsg.neg.measure_ge_le hε2
  rw [bernoulliProdProfile_def]
  calc (bernoulliProdMeasure p).real _
      ≤ (bernoulliProdMeasure p).real (_ ∪ _) := measureReal_mono hsub
    _ ≤ _ + _ := measureReal_union_le _ _
    _ ≤ Real.exp (-((V N).card : ℝ) * ε ^ 2 / 2) + Real.exp (-((V N).card : ℝ) * ε ^ 2 / 2) :=
        add_le_add ht1 ht2
    _ = 2 * Real.exp (-((V N).card : ℝ) * ε ^ 2 / 2) := by ring

private lemma tendsto_cMinusProfile_of_ne {T : ℝ} {v : UnitAddTorus (Fin d) → ℝ}
    (hv_cont : ContinuousAt v 0) (hv_mem : ∀ x, v x ∈ Set.Icc 0 1)
    {V : ∀ N : ℕ+, Finset (Fin d → ZMod N)}
    (hK : Filter.Tendsto (fun N : ℕ+ ↦ (V N).card) Filter.atTop Filter.atTop)
    (hV : Filter.Tendsto (fun N : ℕ+ ↦ (V N).sup (fun j ↦ nndist (torusEmbed j) 0))
      Filter.atTop (nhds 0))
    (hne : v 0 ≠ thresholdMin T) :
    Filter.Tendsto (fun N : ℕ+ ↦ cMinusProfile (V N) T 0 (fun i ↦ v (torusEmbed i)))
      Filter.atTop (nhds (if v 0 ≤ thresholdMin T then 1 else 0)) := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · simp only [hlt.le, ↓reduceIte]
    have hε : 0 < (thresholdMin T - v 0) / 2 := by linarith
    have hprob := tendsto_meanField_prob_zero hv_cont hv_mem hK hV hε
    have hsub_lim : Filter.Tendsto
        (fun N : ℕ+ ↦ 1 - (bernoulliProdProfile (fun i ↦ v (torusEmbed i))).real
          {η | (thresholdMin T - v 0) / 2 ≤ |meanField (V N) 0 η - v 0|})
        Filter.atTop (nhds 1) := by simpa only [sub_zero] using tendsto_const_nhds.sub hprob
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hsub_lim tendsto_const_nhds ?_
      (Filter.Eventually.of_forall fun N ↦ cMinusProfile_le_one _ _ _ _)
    have hev_K : ∀ᶠ N : ℕ+ in Filter.atTop, 1 / ((V N).card : ℝ) ≤ (thresholdMin T - v 0) / 2 :=
      ((tendsto_order.mp (tendsto_one_div_atTop_nhds_zero_nat.comp hK)).2 _ hε).mono
        fun _ h ↦ h.le
    filter_upwards [hev_K, Filter.tendsto_atTop.mp hK 1] with N hKε hK1
    have hkb := (schellingKappa_div_bounds (Nat.lt_of_lt_of_le Nat.zero_lt_one hK1) T).1
    rw [cMinusProfile_eq_measureReal]
    have hm : MeasurableSet {η : (Fin d → ZMod N) → Bool |
        meanField (V N) 0 η ≤ (schellingKappa (V N).card T : ℝ) / ((V N).card : ℝ)} :=
      measurableSet_le (hasCylinderSupport_meanField (V N) 0).measurable measurable_const
    have hincl : {η : (Fin d → ZMod N) → Bool |
          meanField (V N) 0 η ≤ (schellingKappa (V N).card T : ℝ) / ((V N).card : ℝ)}ᶜ ⊆
        {η | (thresholdMin T - v 0) / 2 ≤ |meanField (V N) 0 η - v 0|} := fun η hη ↦ by
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hη ⊢
      exact le_trans (by linarith) (le_abs_self _)
    have hle := measureReal_mono (μ := bernoulliProdProfile (fun i ↦ v (torusEmbed i))) hincl
    rw [probReal_compl_eq_one_sub hm] at hle; linarith
  · simp only [not_le.mpr hgt, ↓reduceIte]
    have hε : 0 < (v 0 - thresholdMin T) / 2 := by linarith
    have hprob := tendsto_meanField_prob_zero hv_cont hv_mem hK hV hε
    refine squeeze_zero' (Filter.Eventually.of_forall fun N ↦ cMinusProfile_nonneg _ _ _ _)
      ?_ hprob
    filter_upwards [Filter.tendsto_atTop.mp hK 1] with N hK1
    have hkb := (schellingKappa_div_bounds (Nat.lt_of_lt_of_le Nat.zero_lt_one hK1) T).2
    rw [cMinusProfile_eq_measureReal]
    refine measureReal_mono fun η hη ↦ ?_
    simp only [Set.mem_ofPred_eq] at hη ⊢
    exact le_trans (by linarith) (neg_le_abs _)

/-- **Convergence of discrete and 1D finite-range drifts**: under the hypotheses of
`tendsto_meanField_prob_zero` and $v(0) \notin \{p_0(T), 1 - p_0(T)\}$, both
$G(0, v(\cdot / N))$ and $g_{|V_N|}(v(0))$ converge to $g_\infty(v(0))$ as $N \to \infty$. -/
theorem tendsto_schellingDrift_and_schellingG {T : ℝ} {v : UnitAddTorus (Fin d) → ℝ}
    (hv_cont : ContinuousAt v 0) (hv_mem : ∀ x, v x ∈ Set.Icc 0 1)
    {V : ∀ N : ℕ+, Finset (Fin d → ZMod N)}
    (hK : Filter.Tendsto (fun N : ℕ+ ↦ (V N).card) Filter.atTop Filter.atTop)
    (hV : Filter.Tendsto (fun N : ℕ+ ↦ (V N).sup (fun j ↦ nndist (torusEmbed j) 0))
      Filter.atTop (nhds 0))
    (hne₁ : v 0 ≠ thresholdMin T) (hne₂ : v 0 ≠ 1 - thresholdMin T) :
    Filter.Tendsto (fun N : ℕ+ ↦ schellingDrift (V N) T 0 (fun i ↦ v (torusEmbed i)))
      Filter.atTop (nhds (schellingGInf T (v 0))) ∧
    Filter.Tendsto (fun N : ℕ+ ↦ schellingG (V N).card T (v 0))
      Filter.atTop (nhds (schellingGInf T (v 0))) := by
  constructor
  · have hminus := tendsto_cMinusProfile_of_ne hv_cont hv_mem hK hV hne₁
    have h1_cont : ContinuousAt (fun x ↦ 1 - v x) 0 := continuousAt_const.sub hv_cont
    have h1_mem : ∀ x, 1 - v x ∈ Set.Icc 0 1 := fun x ↦
      ⟨sub_nonneg.mpr (hv_mem x).2, by linarith [(hv_mem x).1]⟩
    have hne1' : 1 - v 0 ≠ thresholdMin T := fun heq ↦ hne₂ (by linarith)
    have hplus_raw := tendsto_cMinusProfile_of_ne h1_cont h1_mem hK hV hne1'
    have hplus : Filter.Tendsto
        (fun N : ℕ+ ↦ cPlusProfile (V N) T 0 (fun i ↦ v (torusEmbed i)))
        Filter.atTop (nhds (if 1 - v 0 < thresholdMin T then 1 else 0)) := by
      have hiff : (1 - v 0 ≤ thresholdMin T) ↔ (1 - v 0 < thresholdMin T) :=
        ⟨fun h ↦ lt_of_le_of_ne h hne1', le_of_lt⟩
      simp only [hiff] at hplus_raw
      refine hplus_raw.congr' ?_
      filter_upwards [Filter.tendsto_atTop.mp hK 1] with N hK1
      have hVne : (V N).Nonempty := Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one hK1)
      have hsym := cPlusProfile_one_sub hVne T 0 (fun i ↦ 1 - v (torusEmbed i))
      simpa only [sub_sub_cancel] using hsym.symm
    have hcomb := (hplus.mul_const (1 - v 0)).sub (hminus.mul_const (v 0))
    have heq_lim : (if 1 - v 0 < thresholdMin T then (1 : ℝ) else 0) * (1 - v 0) -
        (if v 0 ≤ thresholdMin T then 1 else 0) * v 0 = schellingGInf T (v 0) := by
      rw [schellingGInf_def]; ring
    rw [heq_lim] at hcomb
    refine hcomb.congr fun N ↦ ?_
    rw [schellingDrift_eq_of_mem_Icc (V N) T 0 (by simpa using hv_mem 0)]
    simp
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    simp_rw [Real.norm_eq_abs]
    have hKreal : Filter.Tendsto (fun N : ℕ+ ↦ ((V N).card : ℝ)) Filter.atTop Filter.atTop :=
      tendsto_natCast_atTop_atTop.comp hK
    have hexp_lim : ∀ c : ℝ, 0 < c →
        Filter.Tendsto (fun N : ℕ+ ↦ Real.exp (-2 * ((V N).card : ℝ) * c))
          Filter.atTop (nhds 0) := fun c hc ↦ by
      have h1 : Filter.Tendsto (fun N : ℕ+ ↦ -(2 * c) * ((V N).card : ℝ))
          Filter.atTop Filter.atBot :=
        Filter.Tendsto.const_mul_atTop_of_neg (by linarith) hKreal
      exact (Real.tendsto_exp_atBot.comp h1).congr fun N ↦ by
        simp only [Function.comp_apply]; congr 1; ring
    have hsum_lim : Filter.Tendsto
        (fun N : ℕ+ ↦ Real.exp (-2 * ((V N).card : ℝ) * (thresholdMin T - v 0) ^ 2) +
          Real.exp (-2 * ((V N).card : ℝ) * (thresholdMin T - (1 - v 0)) ^ 2))
        Filter.atTop (nhds 0) := by
      simpa only [add_zero] using
        (hexp_lim _ (sq_pos_of_ne_zero (sub_ne_zero.mpr hne₁.symm))).add
          (hexp_lim _ (sq_pos_of_ne_zero (by intro h; apply hne₂; linarith)))
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _) ?_ hsum_lim
    filter_upwards [Filter.tendsto_atTop.mp hK 1] with N hK1
    exact abs_schellingG_sub_schellingGInf_le (Nat.lt_of_lt_of_le Nat.zero_lt_one hK1) T (hv_mem 0)

end LawOfLargeNumbers

end Papers.arxiv_2302_09866
