module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vered Paslev, Wasim Huleihel, "Testing
   Dependency of Unlabeled Databases", arXiv:2311.05874, https://arxiv.org/abs/2311.05874, DOI:
   https://doi.org/10.1109/tit.2024.3442977. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.Combinatorics.RandomPermutation.PoissonApproximation
public import Mathlib.Order.LiminfLimsup
public import Papers.arxiv_2311_05874.PoissonSecondMoment

/-!
# Asymptotic Cycle Moments and Total-Variation Poisson Bridge (arXiv:2311.05874)

Formalization of the cycle-moment expectation `permCycleMoment`, the Lemma 3
Arratia--Tavaré total-variation comparison bridge for truncated cycle prefixes, and all four parts
of Lemma 5 from Section 4.2 (`lines 625--880`) of Vered Paslev and
Wasim Huleihel, *Testing Dependency of Unlabeled Databases* (arXiv:2311.05874v1).

## Main declarations

* `Papers.arxiv_2311_05874.permCycleMoment`,
  `Papers.arxiv_2311_05874.permCycleMoment_def`,
  `Papers.arxiv_2311_05874.permCycleMoment_eq_avg`,
  `Papers.arxiv_2311_05874.permCycleMoment_nonneg`,
  `Papers.arxiv_2311_05874.permCycleMoment_zero_n`,
  `Papers.arxiv_2311_05874.permCycleMoment_zero_d`,
  `Papers.arxiv_2311_05874.permCycleMoment_eq_one_of_tail_zero`,
  `Papers.arxiv_2311_05874.poissonMomentBound_eq_one_of_tail_zero`:
  expectation $\mathbb{E}_\sigma[\prod_{k=1}^n g_k^{d N_k(\sigma)}]$ under the uniform measure on
  `Equiv.Perm (Fin n)` and basic identities.
* `Papers.arxiv_2311_05874.poissPermLaw_eq_poissonCycleProduct`,
  `Papers.arxiv_2311_05874.lem_PoisApp`,
  `Papers.arxiv_2311_05874.integral_permCyclePrefix_le_poissPermLaw`,
  `Papers.arxiv_2311_05874.permCycleMoment_le_exp_tail_mul_poissonMomentBound_add_tv`:
  bridge from `poissPermLaw` to `Equiv.Perm.poissonCycleProduct`, total-variation envelope
  bound (`lem:PoisApp`), bounded-function TV comparison on truncated cycle prefixes, and the
  master finite-`(n, d, m)` upper bound.
* `Papers.arxiv_2311_05874.permCycleMoment_le_exp` (`lem:asymptoticReg` Part 1):
  unconditional upper bound $\exp(d n \sum_{i \ge 1} \lambda_i^2)$ for all $(n, d)$.
* `Papers.arxiv_2311_05874.eventually_permCycleMoment_le_one_add_of_tendsto_zero`,
  `Papers.arxiv_2311_05874.limsup_permCycleMoment_le_one_of_tendsto_zero`
  (`lem:asymptoticReg` Part 2, generalized without needing $\max(n, d) \to \infty$):
  $1 + o(1)$ asymptotic upper bound and $\limsup \le 1$ when
  $d \sum_{i \ge 1} \lambda_i^2 / (1 - \lambda_i^2) \to 0$.
* `Papers.arxiv_2311_05874.eventually_permCycleMoment_le_one_add_mul_poissonMomentBound`
  (`lem:asymptoticReg` Part 3):
  $(1 + o(1)) \cdot \mathcal{B}_{n,d}(\boldsymbol{\lambda})$ bound when $n, d \to \infty$ and
  $d \sum_{i \ge 1} \lambda_i^2 / (1 - \lambda_i^2) \le 1 - \varepsilon$.
* `Papers.arxiv_2311_05874.eventually_permCycleMoment_le_one_add_mul_poissonMomentBound_const`
  (`lem:asymptoticReg` Part 4):
  $(1 + o(1)) \cdot \mathcal{B}_{n,d}(\boldsymbol{\lambda})$ bound for constant $d \ge 1$ and
  constant spectrum satisfying $d < -\log \lambda_1^2 / \log \sum_{i \in \mathbb{N}} \lambda_i^2$
  as $n \to \infty$.
* `Papers.arxiv_2311_05874.witness_permCycleMoment_le_exp`,
  `Papers.arxiv_2311_05874.witness_strong_const_regime`:
  concrete non-vacuity witnesses on `witnessLam`.

## Source correspondence

* `main.tex` (`arXiv:2311.05874v1`, Section 4.2, lines 625--880):
  - `\label{eq:PermProd2}` (`line 591`): `permCycleMoment`, `permCycleMoment_eq_avg`.
  - `\label{lem:PoisApp}` (`lines 628--634`): `poissPermLaw_eq_poissonCycleProduct`, `lem_PoisApp`.
  - `\eqref{eq:LBfBound2}`--`\eqref{eq:LBprefBound2}` (`lines 764--808`):
    `integral_permCyclePrefix_le_poissPermLaw`,
    `permCycleMoment_le_exp_tail_mul_poissonMomentBound_add_tv`.
  - `\label{lem:asymptoticReg}` Part 1 (`\eqref{eq:bound-Dconst2}`, `lines 714--718`, `740--751`):
    `permCycleMoment_le_exp`.
  - `\label{lem:asymptoticReg}` Part 2 (`\eqref{eq:ProdBound}`, `lines 719--722`, `753--815`):
    `eventually_permCycleMoment_le_one_add_of_tendsto_zero`,
    `limsup_permCycleMoment_le_one_of_tendsto_zero`.
  - `\label{lem:asymptoticReg}` Part 3 (`\eqref{eq:bound-Dconst1}`, `lines 723--727`, `753--811`):
    `eventually_permCycleMoment_le_one_add_mul_poissonMomentBound`.
  - `\label{lem:asymptoticReg}` Part 4 (`\eqref{eq:bound-Dconst}`, `lines 728--733`, `816--867`):
    `eventually_permCycleMoment_le_one_add_mul_poissonMomentBound_const`.

## Formalization Notes

None.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal Topology

namespace Papers.arxiv_2311_05874

/-! ### 1. Cycle-moment expectation `permCycleMoment` -/

/-- Expectation of the spectral cycle-count product
$\prod_{k=1}^n g_k^{d N_k(\sigma)}$ under the uniform probability measure on
`Equiv.Perm (Fin n)` equipped with the discrete $\sigma$-algebra `⊤`. -/
noncomputable def permCycleMoment (n d : ℕ) (lam : ℕ → ℝ) : ℝ :=
  let _ : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
  ∫ σ : Equiv.Perm (Fin n),
    ∏ k ∈ Finset.Icc 1 n, (eigPowSum lam k) ^ (d * σ.cycleCount k)
    ∂Equiv.Perm.uniformMeasure (Fin n)

/-- Definitional unfolding of `permCycleMoment`. -/
theorem permCycleMoment_def (n d : ℕ) (lam : ℕ → ℝ) :
    permCycleMoment n d lam =
      let _ : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
      ∫ σ : Equiv.Perm (Fin n),
        ∏ k ∈ Finset.Icc 1 n, (eigPowSum lam k) ^ (d * σ.cycleCount k)
        ∂Equiv.Perm.uniformMeasure (Fin n) := by
  rfl

/-- Exact finite-average representation of `permCycleMoment n d lam` over `Equiv.Perm (Fin n)`. -/
theorem permCycleMoment_eq_avg (n d : ℕ) (lam : ℕ → ℝ) :
    permCycleMoment n d lam =
      (n.factorial : ℝ)⁻¹ *
        ∑ σ : Equiv.Perm (Fin n),
          ∏ k ∈ Finset.Icc 1 n, (eigPowSum lam k) ^ (d * σ.cycleCount k) := by
  let _ : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
  have _ : MeasurableSingletonClass (Equiv.Perm (Fin n)) := ⟨fun _ ↦ trivial⟩
  rw [permCycleMoment_def, Equiv.Perm.integral_uniformMeasure, Fintype.card_fin, smul_eq_mul]

/-- Every cycle-moment expectation `permCycleMoment n d lam` is nonnegative. -/
theorem permCycleMoment_nonneg (n d : ℕ) (lam : ℕ → ℝ) : 0 ≤ permCycleMoment n d lam := by
  rw [permCycleMoment_eq_avg]
  refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun σ _ ↦ ?_)
  exact Finset.prod_nonneg fun k _ ↦ pow_nonneg (eigPowSum_nonneg lam k) _

/-- On `Fin 0`, the empty cycle product yields `permCycleMoment 0 d lam = 1`. -/
@[simp]
theorem permCycleMoment_zero_n (d : ℕ) (lam : ℕ → ℝ) : permCycleMoment 0 d lam = 1 := by
  rw [permCycleMoment_eq_avg]
  simp [Finset.Icc_eq_empty_of_lt]

/-- For `d = 0`, every factor has exponent `0`, so `permCycleMoment n 0 lam = 1`. -/
@[simp]
theorem permCycleMoment_zero_d (n : ℕ) (lam : ℕ → ℝ) : permCycleMoment n 0 lam = 1 := by
  rw [permCycleMoment_eq_avg]
  simp only [zero_mul, pow_zero, Finset.prod_const_one, Finset.sum_const, Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, mul_one]
  exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))

/-- When `lam 0 = 1` and all higher eigenvalues vanish, `permCycleMoment n d lam = 1`. -/
theorem permCycleMoment_eq_one_of_tail_zero (n d : ℕ) {lam : ℕ → ℝ} (h0 : lam 0 = 1)
    (htail : ∀ i : ℕ, lam (i + 1) = 0) : permCycleMoment n d lam = 1 := by
  have heig : ∀ k : ℕ, 1 ≤ k → eigPowSum lam k = 1 := fun k hk ↦ by
    rw [eigPowSum_def, tsum_eq_single 0]
    · rw [h0, one_pow]
    · intro i hi
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
      rw [htail j, zero_pow (by omega : 2 * k ≠ 0)]
  have hprod : ∀ σ : Equiv.Perm (Fin n),
      ∏ k ∈ Finset.Icc 1 n, (eigPowSum lam k) ^ (d * σ.cycleCount k) = 1 := fun σ ↦
    Finset.prod_eq_one fun k hk ↦ by rw [heig k (Finset.mem_Icc.mp hk).1, one_pow]
  rw [permCycleMoment_eq_avg]
  simp only [hprod, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul, mul_one]
  exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))

/-- When all higher eigenvalues vanish, `poissonMomentBound d lam = 1`. -/
theorem poissonMomentBound_eq_one_of_tail_zero (d : ℕ) {lam : ℕ → ℝ}
    (htail : ∀ i : ℕ, lam (i + 1) = 0) : poissonMomentBound d lam = 1 := by
  have hrat : spectralRatioSum lam = 0 := by simp [spectralRatioSum_def, htail]
  rw [poissonMomentBound_def, hrat, mul_zero, sq, mul_zero, mul_zero, add_zero, Real.exp_zero]

/-! ### 2. Lemma 3 (`lem:PoisApp`) and truncated TV-comparison bridge -/

/-- Exact equality between `poissPermLaw m` (`PoissonSecondMoment.lean`) and the canonical
`Equiv.Perm.poissonCycleProduct m` (`PoissonApproximation.lean`). -/
theorem poissPermLaw_eq_poissonCycleProduct (m : ℕ) :
    poissPermLaw m = Equiv.Perm.poissonCycleProduct m := by
  rw [poissPermLaw_def, Equiv.Perm.poissonCycleProduct_def]

/-- Total-variation approximation bound (`\label{lem:PoisApp}`, Arratia--Tavaré Theorem 2)
between `Equiv.Perm.cyclePrefixLaw n m` and `poissPermLaw m`. -/
theorem lem_PoisApp (n m : ℕ) :
    let _ : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
    have _ : MeasurableSingletonClass (Equiv.Perm (Fin n)) := ⟨fun _ ↦ trivial⟩
    ProbabilityTheory.probTvDist (Equiv.Perm.cyclePrefixLaw n m) (poissPermLaw m) ≤
      Equiv.Perm.poissonCycleTvBound ((n : ℝ) / m) := by
  let _ : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
  have _ : MeasurableSingletonClass (Equiv.Perm (Fin n)) := ⟨fun _ ↦ trivial⟩
  rw [poissPermLaw_eq_poissonCycleProduct]
  exact Equiv.Perm.probTvDist_cyclePrefixLaw_poissonCycleProduct_le n m

private lemma measurable_of_countable_singleton {α β : Type*} [Countable α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [MeasurableSpace β] (f : α → β) : Measurable f :=
  fun s _ ↦ (_root_.Set.to_countable (f ⁻¹' s)).measurableSet

private lemma eigPowSum_ge_one_of_one {lam : ℕ → ℝ} (h0 : lam 0 = 1)
    (hsum : Summable fun i : ℕ ↦ lam i ^ 2) (hle : ∀ i : ℕ, |lam i| ≤ 1) {k : ℕ}
    (hk : 1 ≤ k) : 1 ≤ eigPowSum lam k :=
  one_le_eigPowSum h0 (summable_eigPow hsum hle hk)

private lemma prod_fin_eigPowSum_eq_exp {m d : ℕ} {lam : ℕ → ℝ} (h0 : lam 0 = 1)
    (hsum : Summable fun i : ℕ ↦ lam i ^ 2) (hle : ∀ i : ℕ, |lam i| ≤ 1) (c : Fin m → ℕ) :
    ∏ k : Fin m, (eigPowSum lam (k.1 + 1)) ^ (d * c k) =
      Real.exp ((d : ℝ) * ∑ k : Fin m, (c k : ℝ) * Real.log (eigPowSum lam (k.1 + 1))) := by
  rw [Finset.mul_sum, Real.exp_sum]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  have hpos : 0 < eigPowSum lam (k.1 + 1) :=
    lt_of_lt_of_le zero_lt_one (eigPowSum_ge_one_of_one h0 hsum hle (Nat.succ_pos _))
  have hexp : (d : ℝ) * ((c k : ℝ) * Real.log (eigPowSum lam (k.1 + 1))) =
      ((d * c k : ℕ) : ℝ) * Real.log (eigPowSum lam (k.1 + 1)) := by push_cast; ring
  rw [hexp, Real.exp_nat_mul, Real.exp_log hpos]

/-- Bounded-function total-variation comparison for the truncated cycle-count product over
`1 ≤ k ≤ m`:
$\mathbb{E}_\sigma\bigl[\prod_{k=1}^m g_k^{d N_k}\bigr] \le
 \mathbb{E}_P\bigl[\exp(d \sum_{k=1}^m P_k \log g_k)\bigr] +
 2 F(n/m) g_1^{d n}$. -/
theorem integral_permCyclePrefix_le_poissPermLaw (n m d : ℕ) {lam : ℕ → ℝ}
    (h0 : lam 0 = 1) (hle : ∀ i : ℕ, |lam i| ≤ 1)
    (hsum : Summable fun i : ℕ ↦ lam i ^ 2) :
    (let _ : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
     ∫ σ : Equiv.Perm (Fin n),
       ∏ k ∈ Finset.Icc 1 m, (eigPowSum lam k) ^ (d * σ.cycleCount k)
       ∂Equiv.Perm.uniformMeasure (Fin n)) ≤
      (∫ p : Fin m → ℕ,
        Real.exp ((d : ℝ) * ∑ k : Fin m, (p k : ℝ) * Real.log (eigPowSum lam (k.1 + 1)))
        ∂(poissPermLaw m)) +
      2 * Equiv.Perm.poissonCycleTvBound ((n : ℝ) / m) * (eigPowSum lam 1) ^ (d * n) := by
  let _ : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
  have _ : MeasurableSingletonClass (Equiv.Perm (Fin n)) := ⟨fun _ ↦ trivial⟩
  let f : (Fin m → ℕ) → ℝ := fun c ↦
    if ∑ k : Fin m, c k ≤ n then ∏ k : Fin m, (eigPowSum lam (k.1 + 1)) ^ (d * c k) else 0
  let B : ℝ := (eigPowSum lam 1) ^ (d * n)
  have hB_nn : 0 ≤ B := pow_nonneg (eigPowSum_nonneg lam 1) _
  have hp_nn : ∀ c : Fin m → ℕ, 0 ≤ ∏ k : Fin m, (eigPowSum lam (k.1 + 1)) ^ (d * c k) :=
    fun c ↦ Finset.prod_nonneg fun k _ ↦ pow_nonneg (eigPowSum_nonneg lam _) _
  have hf_nn : ∀ c : Fin m → ℕ, 0 ≤ f c := fun c ↦ by
    dsimp only [f]; split_ifs <;> [exact hp_nn c; exact le_rfl]
  have hf_le_prod : ∀ c : Fin m → ℕ,
      f c ≤ ∏ k : Fin m, (eigPowSum lam (k.1 + 1)) ^ (d * c k) := fun c ↦ by
    dsimp only [f]; split_ifs <;> [exact le_rfl; exact hp_nn c]
  have hf_le_B : ∀ c : Fin m → ℕ, f c ≤ B := fun c ↦ by
    dsimp only [f]; split_ifs with hc
    · have hprod : ∏ k : Fin m, (eigPowSum lam (k.1 + 1)) ^ (d * c k) ≤
          ∏ k : Fin m, (eigPowSum lam 1) ^ (d * c k) :=
        Finset.prod_le_prod₀ (fun k _ ↦ pow_nonneg (eigPowSum_nonneg lam _) _) fun k _ ↦
          pow_le_pow_left₀ (eigPowSum_nonneg lam _)
            (antitone_eigPowSum hsum hle le_rfl (Nat.succ_pos _)) _
      have heq : ∏ k : Fin m, (eigPowSum lam 1) ^ (d * c k) =
          (eigPowSum lam 1) ^ (d * ∑ k : Fin m, c k) := by
        rw [Finset.prod_pow_eq_pow_sum, Finset.mul_sum]
      exact hprod.trans (heq ▸ pow_le_pow_right₀ (eigPowSum_ge_one_of_one h0 hsum hle le_rfl)
        (Nat.mul_le_mul_left d hc))
    · exact hB_nn
  have hf_abs : ∀ c : Fin m → ℕ, |f c| ≤ B := fun c ↦
    abs_le.mpr ⟨(neg_nonpos.mpr hB_nn).trans (hf_nn c), hf_le_B c⟩
  have hmap_eq :
      ∫ σ : Equiv.Perm (Fin n),
          ∏ k ∈ Finset.Icc 1 m, (eigPowSum lam k) ^ (d * σ.cycleCount k)
          ∂Equiv.Perm.uniformMeasure (Fin n) =
        ∫ c : Fin m → ℕ, f c ∂(Equiv.Perm.cyclePrefixLaw n m) := by
    have hφ_meas : Measurable
        (fun σ : Equiv.Perm (Fin n) ↦ fun k : Fin m ↦ σ.cycleCount (k.1 + 1)) :=
      fun s _ ↦ (_root_.Set.toFinite _).measurableSet
    rw [Equiv.Perm.cyclePrefixLaw_def, MeasureTheory.integral_map hφ_meas.aemeasurable
      (measurable_of_countable_singleton f).aestronglyMeasurable]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun σ ↦ ?_)
    have hsum_le : ∑ k : Fin m, σ.cycleCount (k.1 + 1) ≤ n := by
      have hfin : ∑ k : Fin m, σ.cycleCount (k.1 + 1) = ∑ k ∈ Finset.Icc 1 m, σ.cycleCount k := by
        rw [Fin.sum_univ_eq_sum_range (fun k ↦ σ.cycleCount (k + 1)) m,
          ← Finset.Ico_succ_right_eq_Icc, Order.succ_eq_add_one, Finset.sum_Ico_eq_sum_range,
          Nat.add_sub_cancel]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [Nat.add_comm 1 k]
      rw [hfin]; simpa [Fintype.card_fin] using σ.sum_cycleCount_le_card m
    dsimp only [f]
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hsum_le h),
      Fin.prod_univ_eq_prod_range (fun k ↦ (eigPowSum lam (k + 1)) ^ (d * σ.cycleCount (k + 1)))
        m, ← Finset.Ico_succ_right_eq_Icc, Order.succ_eq_add_one, Finset.prod_Ico_eq_prod_range,
      Nat.add_sub_cancel]
    exact Finset.prod_congr rfl fun k _ ↦ by rw [Nat.add_comm 1 k]
  have htv_diff := ProbabilityTheory.abs_integral_sub_integral_le_two_mul_probTvDist
    (Equiv.Perm.cyclePrefixLaw n m) (poissPermLaw m) (measurable_of_countable_singleton f)
    hB_nn (Filter.Eventually.of_forall hf_abs) (Filter.Eventually.of_forall hf_abs)
  have h1 := (le_abs_self _).trans htv_diff
  have h2 := mul_le_mul_of_nonneg_left (lem_PoisApp n m)
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hB_nn)
  have hpois_le_exp :
      ∫ c : Fin m → ℕ, f c ∂(poissPermLaw m) ≤
        ∫ p : Fin m → ℕ,
          Real.exp ((d : ℝ) * ∑ k : Fin m, (p k : ℝ) * Real.log (eigPowSum lam (k.1 + 1)))
          ∂(poissPermLaw m) := by
    have hf_int : Integrable f (poissPermLaw m) :=
      Integrable.of_bound (measurable_of_countable_singleton f).aestronglyMeasurable B
        (Filter.Eventually.of_forall fun c ↦ by simpa [Real.norm_eq_abs] using hf_abs c)
    refine MeasureTheory.integral_mono hf_int
      (integrable_exp_mul_log_eigPowSum_poissPermLaw d m lam) fun c ↦ ?_
    rw [← prod_fin_eigPowSum_eq_exp h0 hsum hle c]; exact hf_le_prod c
  rw [hmap_eq]; linarith

/-- Master finite-`(n, d, m)` upper bound on `permCycleMoment n d lam` combining the tail
cycle-product bound (`prod_Icc_eigPowSum_le_exp_of_sum_le`), the truncated TV comparison
(`integral_permCyclePrefix_le_poissPermLaw`), and the Poissonized second-moment bound
(`lem_PoisSecond_le_poissonMomentBound`). -/
theorem permCycleMoment_le_exp_tail_mul_poissonMomentBound_add_tv (n m d : ℕ)
    {lam : ℕ → ℝ} (h0 : lam 0 = 1) (hle : ∀ i : ℕ, |lam i| ≤ 1)
    (hlt : ∀ i : ℕ, lam (i + 1) ^ 2 < 1) (hsum : Summable fun i : ℕ ↦ lam i ^ 2) :
    permCycleMoment n d lam ≤
      Real.exp ((d : ℝ) * (n : ℝ) * ∑' i : ℕ, lam (i + 1) ^ (2 * (m + 1))) *
        (poissonMomentBound d lam +
          2 * Equiv.Perm.poissonCycleTvBound ((n : ℝ) / m) * (eigPowSum lam 1) ^ (d * n)) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [permCycleMoment_zero_d, poissonMomentBound_zero]
    have htv_nn : 0 ≤ 2 * Equiv.Perm.poissonCycleTvBound ((n : ℝ) / m) *
        (eigPowSum lam 1) ^ (0 * n) :=
      mul_nonneg (mul_nonneg (by norm_num) (Equiv.Perm.poissonCycleTvBound_pos _).le)
        (pow_nonneg (eigPowSum_nonneg lam 1) _)
    simpa using mul_le_mul (by simp : (1 : ℝ) ≤ Real.exp (((0 : ℕ) : ℝ) * (n : ℝ) *
      ∑' i : ℕ, lam (i + 1) ^ (2 * (m + 1)))) (le_add_of_nonneg_right htv_nn)
      zero_le_one (Real.exp_pos _).le
  · let _ : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
    have _ : MeasurableSingletonClass (Equiv.Perm (Fin n)) := ⟨fun _ ↦ trivial⟩
    let E₁ : ℝ := Real.exp ((d : ℝ) * (n : ℝ) * ∑' i : ℕ, lam (i + 1) ^ (2 * (m + 1)))
    have hE₁_ge : 1 ≤ E₁ := Real.one_le_exp (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (Nat.cast_nonneg _)) (tsum_nonneg fun i ↦ by rw [mul_comm, pow_mul]; positivity))
    have hpoint : ∀ σ : Equiv.Perm (Fin n),
        ∏ k ∈ Finset.Icc 1 n, (eigPowSum lam k) ^ (d * σ.cycleCount k) ≤
          E₁ * ∏ k ∈ Finset.Icc 1 m, (eigPowSum lam k) ^ (d * σ.cycleCount k) := by
      intro σ
      rcases le_or_gt m n with hmn | hnm
      · have hsplit : Finset.Icc 1 n = Finset.Icc 1 m ∪ Finset.Icc (m + 1) n := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
        have hdisj : _root_.Disjoint (Finset.Icc 1 m) (Finset.Icc (m + 1) n) :=
          Finset.disjoint_left.mpr fun k h1 h2 ↦ by simp only [Finset.mem_Icc] at h1 h2; omega
        rw [hsplit, Finset.prod_union hdisj, mul_comm]
        have htail_sum : ∑ k ∈ Finset.Icc (m + 1) n, σ.cycleCount k ≤ n :=
          (Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc_left (Nat.succ_pos m))).trans
            (by simpa [Fintype.card_fin] using σ.sum_cycleCount_le_card n)
        exact mul_le_mul_of_nonneg_right (prod_Icc_eigPowSum_le_exp_of_sum_le (m := m + 1)
          (n := n) (d := d) (lam := lam) (N := σ.cycleCount) (Nat.succ_pos m) hsum hle htail_sum)
          (Finset.prod_nonneg fun k _ ↦ pow_nonneg (eigPowSum_nonneg lam k) _)
      · have hsplit : Finset.Icc 1 m = Finset.Icc 1 n ∪ Finset.Icc (n + 1) m := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
        have hdisj : _root_.Disjoint (Finset.Icc 1 n) (Finset.Icc (n + 1) m) :=
          Finset.disjoint_left.mpr fun k h1 h2 ↦ by simp only [Finset.mem_Icc] at h1 h2; omega
        have htail_ge :
            1 ≤ ∏ k ∈ Finset.Icc (n + 1) m, (eigPowSum lam k) ^ (d * σ.cycleCount k) :=
          Finset.prod_induction _ (1 ≤ ·) (fun _ _ ha hb ↦ one_le_mul_of_one_le_of_one_le ha hb)
            le_rfl fun k hk ↦ one_le_pow₀ (eigPowSum_ge_one_of_one h0 hsum hle
              (by have := (Finset.mem_Icc.mp hk).1; omega))
        have hle_pref : ∏ k ∈ Finset.Icc 1 n, (eigPowSum lam k) ^ (d * σ.cycleCount k) ≤
            ∏ k ∈ Finset.Icc 1 m, (eigPowSum lam k) ^ (d * σ.cycleCount k) := by
          rw [hsplit, Finset.prod_union hdisj]
          exact le_mul_of_one_le_right
            (Finset.prod_nonneg fun k _ ↦ pow_nonneg (eigPowSum_nonneg lam k) _) htail_ge
        exact hle_pref.trans (le_mul_of_one_le_left
          (Finset.prod_nonneg fun k _ ↦ pow_nonneg (eigPowSum_nonneg lam k) _) hE₁_ge)
    have hint_le : permCycleMoment n d lam ≤ E₁ * ∫ σ : Equiv.Perm (Fin n),
        ∏ k ∈ Finset.Icc 1 m, (eigPowSum lam k) ^ (d * σ.cycleCount k)
        ∂Equiv.Perm.uniformMeasure (Fin n) := by
      rw [permCycleMoment_def, ← MeasureTheory.integral_const_mul]
      exact MeasureTheory.integral_mono (Equiv.Perm.integrable_uniformMeasure _)
        (Equiv.Perm.integrable_uniformMeasure _) hpoint
    have hsum_le := (integral_permCyclePrefix_le_poissPermLaw n m d h0 hle hsum).trans
      (add_le_add_left (lem_PoisSecond_le_poissonMomentBound (m := m) hd h0 hle hlt hsum) _)
    exact hint_le.trans (mul_le_mul_of_nonneg_left hsum_le (Real.exp_pos _).le)

/-! ### 3. Lemma 5 (`lem:asymptoticReg`), Parts 1--4 -/

/-- **Lemma 5, Part 1 (`\eqref{eq:bound-Dconst2}`)**: for all `(n, d)` and every square-summable
sequence `lam` with `∀ i, |lam i| ≤ 1`,
`permCycleMoment n d lam ≤ Real.exp (d * n * ∑' i, lam (i + 1) ^ 2)`. -/
theorem permCycleMoment_le_exp (n d : ℕ) {lam : ℕ → ℝ}
    (hsum : Summable fun i : ℕ ↦ lam i ^ 2) (hle : ∀ i : ℕ, |lam i| ≤ 1) :
    permCycleMoment n d lam ≤ Real.exp ((d : ℝ) * (n : ℝ) * ∑' i : ℕ, lam (i + 1) ^ 2) := by
  rw [permCycleMoment_eq_avg]
  have hsum_le : ∑ σ : Equiv.Perm (Fin n),
      ∏ k ∈ Finset.Icc 1 n, (eigPowSum lam k) ^ (d * σ.cycleCount k) ≤
        (n.factorial : ℝ) * Real.exp ((d : ℝ) * (n : ℝ) * ∑' i : ℕ, lam (i + 1) ^ 2) :=
    (Finset.sum_le_sum fun σ _ ↦ prod_Icc_one_eigPowSum_le_exp_of_sum_le hsum hle
      (by simpa [Fintype.card_fin] using σ.sum_cycleCount_le_card n)).trans_eq (by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul])
  calc
    (n.factorial : ℝ)⁻¹ * _ ≤ (n.factorial : ℝ)⁻¹ * ((n.factorial : ℝ) * _) :=
      mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr (Nat.cast_nonneg _))
    _ = _ := by
      rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), one_mul]

private lemma tsum_pow_le_pow_tsum {a : ℕ → ℝ} (ha : ∀ i : ℕ, 0 ≤ a i) (hsum : Summable a)
    {m : ℕ} (hm : 1 ≤ m) :
    (∑' i : ℕ, a i ^ m) ≤ (∑' i : ℕ, a i) ^ m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have hterm : ∀ i : ℕ, a i ^ (k + 1) ≤ a i * (∑' j : ℕ, a j) ^ k := fun i ↦ by
    rw [pow_add, pow_one, mul_comm]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (ha i) (hsum.le_tsum i fun j _ ↦ ha j) k) (ha i)
  have hsum_pow : Summable fun i : ℕ ↦ a i ^ (k + 1) :=
    .of_nonneg_of_le (fun i ↦ pow_nonneg (ha i) _) hterm (hsum.mul_right _)
  calc
    (∑' i : ℕ, a i ^ (k + 1)) ≤ ∑' i : ℕ, a i * (∑' j : ℕ, a j) ^ k :=
      hsum_pow.tsum_le_tsum hterm (hsum.mul_right _)
    _ = (∑' i : ℕ, a i) ^ (k + 1) := by rw [tsum_mul_right, pow_add, pow_one, mul_comm]

private lemma tsum_tail_pow_succ_le_mul_pow {lam : ℕ → ℝ} {L : ℝ}
    (hsum : Summable fun i : ℕ ↦ lam i ^ 2) (hL : ∀ i : ℕ, lam (i + 1) ^ 2 ≤ L) (m : ℕ) :
    (∑' i : ℕ, lam (i + 1) ^ (2 * (m + 1))) ≤ (∑' i : ℕ, lam (i + 1) ^ 2) * L ^ m := by
  have htail : Summable fun i : ℕ ↦ lam (i + 1) ^ 2 := hsum.comp_injective Nat.succ_injective
  have hterm : ∀ i : ℕ, lam (i + 1) ^ (2 * (m + 1)) ≤ lam (i + 1) ^ 2 * L ^ m := fun i ↦ by
    rw [pow_mul, pow_succ']
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) (hL i) m) (sq_nonneg _)
  have hpow_sum : Summable fun i : ℕ ↦ lam (i + 1) ^ (2 * (m + 1)) :=
    .of_nonneg_of_le (fun i ↦ by rw [mul_comm, pow_mul]; positivity) hterm (htail.mul_right _)
  exact (hpow_sum.tsum_le_tsum hterm (htail.mul_right _)).trans_eq tsum_mul_right

private lemma tail_pow_succ_mul_le_of_le_exp_neg_two {lam : ℕ → ℝ} (d : ℕ) {n : ℕ}
    (hn : 1 ≤ n) (hsum : Summable fun i : ℕ ↦ lam i ^ 2)
    (hS_exp : (∑' i : ℕ, lam (i + 1) ^ 2) ≤ Real.exp (-2)) :
    (d : ℝ) * (n : ℝ) * ∑' i : ℕ, lam (i + 1) ^ (2 * (Nat.ceil (Real.log (n : ℝ)) + 1)) ≤
      ((d : ℝ) * ∑' i : ℕ, lam (i + 1) ^ 2) * (n : ℝ)⁻¹ := by
  let m : ℕ := Nat.ceil (Real.log (n : ℝ))
  let S : ℝ := ∑' i : ℕ, lam (i + 1) ^ 2
  have htail_pow : (∑' i : ℕ, lam (i + 1) ^ (2 * (m + 1))) ≤ S * S ^ m := by
    have heq : (fun i : ℕ ↦ lam (i + 1) ^ (2 * (m + 1))) =
        fun i ↦ (lam (i + 1) ^ 2) ^ (m + 1) := funext fun i ↦ pow_mul _ 2 (m + 1)
    rw [heq, ← pow_succ']
    exact tsum_pow_le_pow_tsum (fun i ↦ sq_nonneg _) (hsum.comp_injective Nat.succ_injective)
      (Nat.succ_pos _)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hSm_le : S ^ m ≤ ((n : ℝ) ^ 2)⁻¹ := by
    have hpow1 := pow_le_pow_left₀ (tsum_nonneg fun i ↦ sq_nonneg _ : 0 ≤ S) hS_exp m
    have harg : (m : ℝ) * (-2) ≤ -2 * Real.log (n : ℝ) := by
      linarith [Nat.le_ceil (Real.log (n : ℝ))]
    rw [← Real.exp_nat_mul] at hpow1
    calc
      S ^ m ≤ Real.exp (-2 * Real.log (n : ℝ)) := hpow1.trans (Real.exp_le_exp.mpr harg)
      _ = (Real.exp (Real.log (n : ℝ) * 2))⁻¹ := by rw [← Real.exp_neg]; congr 1; ring
      _ = ((n : ℝ) ^ 2)⁻¹ := by rw [Real.exp_mul, Real.exp_log hn_pos, Real.rpow_two]
  calc
    (d : ℝ) * (n : ℝ) * ∑' i : ℕ, lam (i + 1) ^ (2 * (m + 1))
        ≤ ((d : ℝ) * S) * ((n : ℝ) * S ^ m) := by
          have := mul_le_mul_of_nonneg_left htail_pow
            (mul_nonneg (Nat.cast_nonneg d) hn_pos.le)
          linarith
    _ ≤ ((d : ℝ) * S) * ((n : ℝ) * ((n : ℝ) ^ 2)⁻¹) := by gcongr
    _ = ((d : ℝ) * S) * (n : ℝ)⁻¹ := by congr 1; field_simp [hn_pos.ne']

private lemma tvBound_le_exp_of_log_div_le {n m : ℕ} {c : ℝ} (hn : 1 ≤ n)
    (hlog : Real.log (Equiv.Perm.poissonCycleTvBound ((n : ℝ) / (m : ℝ))) / (n : ℝ) ≤ c) :
    Equiv.Perm.poissonCycleTvBound ((n : ℝ) / (m : ℝ)) ≤ Real.exp (c * (n : ℝ)) :=
  (Real.exp_log (Equiv.Perm.poissonCycleTvBound_pos _)).symm.le.trans
    (Real.exp_le_exp.mpr ((div_le_iff₀ (by positivity : (0 : ℝ) < n)).mp hlog))

private lemma one_le_poissonMomentBound (d : ℕ) {lam : ℕ → ℝ}
    (hlt : ∀ i : ℕ, lam (i + 1) ^ 2 < 1) : 1 ≤ poissonMomentBound d lam :=
  Real.one_le_exp (add_nonneg (mul_nonneg (Nat.cast_nonneg d) (spectralRatioSum_nonneg hlt))
    (mul_nonneg (Real.rpow_nonneg (eigPowSum_nonneg lam 1) _) (sq_nonneg _)))

private lemma eigPowSum_one_pow_le_exp {lam : ℕ → ℝ} (d n : ℕ) (h0 : lam 0 = 1)
    (hsum : Summable fun i : ℕ ↦ lam i ^ 2) :
    (eigPowSum lam 1) ^ (d * n) ≤
      Real.exp ((d : ℝ) * (n : ℝ) * ∑' i : ℕ, lam (i + 1) ^ 2) := by
  have hs1 : Summable fun i : ℕ ↦ lam i ^ (2 * 1) := by simpa using hsum
  have heig : eigPowSum lam 1 = 1 + ∑' i : ℕ, lam (i + 1) ^ 2 := by
    simpa using eigPowSum_eq_one_add_tsum h0 hs1
  have hbase : eigPowSum lam 1 ≤ Real.exp (∑' i : ℕ, lam (i + 1) ^ 2) := by
    rw [heig]; linarith [Real.add_one_le_exp (∑' i : ℕ, lam (i + 1) ^ 2)]
  have hpow := pow_le_pow_left₀ (eigPowSum_nonneg lam 1) hbase (d * n)
  rw [← Real.exp_nat_mul] at hpow
  simpa [Nat.cast_mul, mul_assoc] using hpow

private lemma tendsto_sqrt_atTop : Tendsto Real.sqrt atTop atTop :=
  tendsto_atTop_atTop.mpr fun b ↦
    ⟨(max b 0) ^ 2, fun _ hx ↦ (le_max_left b 0).trans ((Real.sqrt_sq (le_max_right b 0)).symm ▸
      Real.sqrt_le_sqrt hx)⟩

private lemma log_le_two_mul_sqrt {x : ℝ} (hx_pos : 0 < x) : Real.log x ≤ 2 * Real.sqrt x := by
  have hlog_sq : Real.log x = 2 * Real.log (Real.sqrt x) := by
    conv_lhs => rw [← Real.sq_sqrt hx_pos.le, Real.log_pow]
    ring
  linarith [Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hx_pos)]

private lemma tendsto_log_div_self :
    Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop tendsto_sqrt_atTop) ?_ ?_
  · exact (eventually_ge_atTop (1 : ℝ)).mono fun x hx ↦
      div_nonneg (Real.log_nonneg hx) (by linarith)
  · refine (eventually_ge_atTop (1 : ℝ)).mono fun x hx ↦ ?_
    have hx_pos : 0 < x := by linarith
    have hsq_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx_pos
    calc
      Real.log x / x ≤ (2 * Real.sqrt x) / x :=
        div_le_div_of_nonneg_right (log_le_two_mul_sqrt hx_pos) hx_pos.le
      _ = (2 * Real.sqrt x) / (Real.sqrt x * Real.sqrt x) := by rw [Real.mul_self_sqrt hx_pos.le]
      _ = 2 / Real.sqrt x := by have hne : Real.sqrt x ≠ 0 := hsq_pos.ne'; field_simp

private lemma tendsto_div_log_atTop :
    Tendsto (fun x : ℝ ↦ x / Real.log x) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_
    (tendsto_sqrt_atTop.atTop_div_const (by norm_num : (0 : ℝ) < 2))
  refine (eventually_gt_atTop (1 : ℝ)).mono fun x hx ↦ ?_
  have hx_pos : 0 < x := by linarith
  have hsq_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx_pos
  calc
    Real.sqrt x / 2 = (Real.sqrt x * Real.sqrt x) / (2 * Real.sqrt x) := by
      have hne : Real.sqrt x ≠ 0 := hsq_pos.ne'; field_simp
    _ = x / (2 * Real.sqrt x) := by rw [Real.mul_self_sqrt hx_pos.le]
    _ ≤ x / Real.log x :=
      div_le_div_of_nonneg_left hx_pos.le (Real.log_pos hx) (log_le_two_mul_sqrt hx_pos)

private lemma tendsto_mul_exp_neg_mul_atTop {c a : ℝ} (hc : 0 < c) {f : ℕ → ℝ}
    (hf : Tendsto f atTop atTop) :
    Tendsto (fun r ↦ a * Real.exp (-c * f r)) atTop (𝓝 0) := by
  have harg : Tendsto (fun r ↦ -c * f r) atTop atBot :=
    (tendsto_neg_atTop_atBot.comp (hf.const_mul_atTop hc)).congr fun r ↦ (neg_mul c (f r)).symm
  simpa using (Real.tendsto_exp_atBot.comp harg).const_mul a

private lemma tendsto_log_poissonCycleTvBound_div_mul {α : ℝ} (hα : 0 < α) :
    Tendsto (fun n : ℕ ↦ Real.log (Equiv.Perm.poissonCycleTvBound
      ((n : ℝ) / (Nat.ceil (α * Real.log (n : ℝ)) : ℝ))) / (n : ℝ)) atTop (𝓝 (-(1 / α))) := by
  let m : ℕ → ℕ := fun n ↦ Nat.ceil (α * Real.log (n : ℝ))
  let x : ℕ → ℝ := fun n ↦ (n : ℝ) / (m n : ℝ)
  have hnat_atTop : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlogn_atTop : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp hnat_atTop
  have hα_log_ev : ∀ᶠ n : ℕ in atTop,
      1 ≤ α * Real.log (n : ℝ) ∧ 0 < Real.log (n : ℝ) ∧ 1 ≤ n :=
    ((hlogn_atTop.eventually_ge_atTop (1 / α)).and (eventually_ge_atTop 1)).mono
      fun n ⟨hn, hn1⟩ ↦ ⟨by nlinarith [mul_div_cancel₀ (1 : ℝ) hα.ne'],
        lt_of_lt_of_le (by positivity) hn, hn1⟩
  have hm_ratio : Tendsto (fun n : ℕ ↦ (m n : ℝ) / (α * Real.log (n : ℝ))) atTop (𝓝 1) := by
    have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (α * Real.log (n : ℝ))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (hlogn_atTop.const_mul_atTop hα)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add h0) ?_ ?_
    · exact hα_log_ev.mono fun n ⟨hαl, _, _⟩ ↦ (one_le_div (by linarith)).mpr (Nat.le_ceil _)
    · refine hα_log_ev.mono fun n ⟨hαl, _, _⟩ ↦ ?_
      have hpos : 0 < α * Real.log (n : ℝ) := by linarith
      calc
        (m n : ℝ) / (α * Real.log (n : ℝ))
            ≤ (α * Real.log (n : ℝ) + 1) / (α * Real.log (n : ℝ)) :=
              div_le_div_of_nonneg_right (Nat.ceil_lt_add_one hpos.le).le hpos.le
        _ = 1 + 1 / (α * Real.log (n : ℝ)) := by rw [add_div, div_self hpos.ne']
  have hm_inv : Tendsto (fun n : ℕ ↦ (α * Real.log (n : ℝ)) / (m n : ℝ)) atTop (𝓝 1) := by
    simpa [inv_div] using hm_ratio.inv₀ (by norm_num : (1 : ℝ) ≠ 0)
  have hx_atTop : Tendsto x atTop atTop := by
    have hx_eq : ∀ᶠ n : ℕ in atTop,
        x n = ((n : ℝ) / Real.log (n : ℝ)) * ((α * Real.log (n : ℝ)) / (m n : ℝ)) * (1 / α) :=
      hα_log_ev.mono fun n ⟨_, hln, _⟩ ↦ by dsimp only [x]; field_simp [hln.ne', hα.ne']
    exact Tendsto.congr' (EventuallyEq.symm hx_eq)
      (((tendsto_div_log_atTop.comp hnat_atTop).atTop_mul_pos (by norm_num) hm_inv).atTop_mul_const
        (by positivity))
  have hlogm_div : Tendsto (fun n : ℕ ↦ Real.log (m n : ℝ) / Real.log (n : ℝ)) atTop (𝓝 0) := by
    have hhi : Tendsto (fun n : ℕ ↦
        Real.log (2 * α) / Real.log (n : ℝ) + Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ))
        atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds.div_atTop hlogn_atTop).add
        (tendsto_log_div_self.comp hlogn_atTop)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi ?_ ?_
    · exact hα_log_ev.mono fun n ⟨hαl, hln, _⟩ ↦
        div_nonneg (Real.log_nonneg (hαl.trans (Nat.le_ceil _))) hln.le
    · refine (hα_log_ev.and (hm_ratio.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 2)))).mono
        fun n ⟨⟨hαl, hln, _⟩, hmr⟩ ↦ ?_
      have hm_pos : (0 : ℝ) < (m n : ℝ) := lt_of_lt_of_le zero_lt_one (hαl.trans (Nat.le_ceil _))
      have hm_le : (m n : ℝ) ≤ (2 * α) * Real.log (n : ℝ) := by
        have := (div_lt_iff₀ (by linarith : 0 < α * Real.log (n : ℝ))).mp hmr; linarith
      have hbd := (Real.log_le_log hm_pos hm_le).trans_eq (Real.log_mul (by positivity) hln.ne')
      exact (div_le_div_of_nonneg_right hbd hln.le).trans_eq (add_div _ _ _)
  have hlogx_div : Tendsto (fun n : ℕ ↦ Real.log (x n) / Real.log (n : ℝ)) atTop (𝓝 1) := by
    have hev_eq : ∀ᶠ n : ℕ in atTop,
        Real.log (x n) / Real.log (n : ℝ) = 1 - Real.log (m n : ℝ) / Real.log (n : ℝ) :=
      hα_log_ev.mono fun n ⟨hαl, hln, hn1⟩ ↦ by
        have hm_pos : (0 : ℝ) < (m n : ℝ) := lt_of_lt_of_le zero_lt_one (hαl.trans (Nat.le_ceil _))
        dsimp only [x]; rw [Real.log_div (by positivity) hm_pos.ne', sub_div, div_self hln.ne']
    exact Tendsto.congr' (EventuallyEq.symm hev_eq)
      (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hlogm_div)
  have hev_prod : ∀ᶠ n : ℕ in atTop,
      Real.log (Equiv.Perm.poissonCycleTvBound (x n)) / (n : ℝ) =
        (Real.log (Equiv.Perm.poissonCycleTvBound (x n)) / (x n * Real.log (x n))) *
          (Real.log (x n) / Real.log (n : ℝ)) *
          ((α * Real.log (n : ℝ)) / (m n : ℝ)) * (1 / α) :=
    ((hx_atTop.eventually_gt_atTop (1 : ℝ)).and hα_log_ev).mono fun n ⟨hx1, hαl, hln, hn1⟩ ↦ by
      have hm_pos : (0 : ℝ) < (m n : ℝ) := lt_of_lt_of_le zero_lt_one (hαl.trans (Nat.le_ceil _))
      have hlogx_pos : 0 < Real.log (x n) := Real.log_pos hx1
      dsimp only [x] at hlogx_pos ⊢
      field_simp [(by positivity : (0 : ℝ) < n).ne', hm_pos.ne', hln.ne', hlogx_pos.ne', hα.ne']
  have hprod_lim := (((Equiv.Perm.tendsto_log_poissonCycleTvBound_div.comp hx_atTop).mul
    hlogx_div).mul hm_inv).mul (tendsto_const_nhds (x := 1 / α))
  rw [show (-1 : ℝ) * 1 * 1 * (1 / α) = -(1 / α) by ring] at hprod_lim
  exact Tendsto.congr' (EventuallyEq.symm hev_prod) hprod_lim

/-- **Lemma 5, Part 2 (`\eqref{eq:ProdBound}`)**: whenever
`(d_seq r : ℝ) * spectralRatioSum (lam_seq r) → 0`, there exists `ε : ℕ → ℝ` with `ε r → 0`
such that eventually `permCycleMoment (n_seq r) (d_seq r) (lam_seq r) ≤ 1 + ε r`
(generalized beyond `max (n_seq r) (d_seq r) → ∞` and `1 ≤ n_seq r, 1 ≤ d_seq r`). -/
theorem eventually_permCycleMoment_le_one_add_of_tendsto_zero
    (n_seq d_seq : ℕ → ℕ) {lam_seq : ℕ → ℕ → ℝ}
    (h0 : ∀ᶠ r in atTop, lam_seq r 0 = 1)
    (hle : ∀ᶠ r in atTop, ∀ i : ℕ, |lam_seq r i| ≤ 1)
    (hlt : ∀ᶠ r in atTop, ∀ i : ℕ, lam_seq r (i + 1) ^ 2 < 1)
    (hsum : ∀ᶠ r in atTop, Summable fun i : ℕ ↦ lam_seq r i ^ 2)
    (htend : Tendsto (fun r ↦ (d_seq r : ℝ) * spectralRatioSum (lam_seq r)) atTop (𝓝 0)) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ᶠ r in atTop, permCycleMoment (n_seq r) (d_seq r) (lam_seq r) ≤ 1 + ε r := by
  have hstep : ∀ η : ℝ, 0 < η →
      ∀ᶠ r in atTop, permCycleMoment (n_seq r) (d_seq r) (lam_seq r) ≤ 1 + η := by
    intro η hη
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
      ((tendsto_log_poissonCycleTvBound_div_mul (α := 1) one_pos).eventually
        (gt_mem_nhds (by norm_num : -(1 / (1 : ℝ)) < -(1 / 2))))
    obtain ⟨N₂, hN₂⟩ := exists_nat_gt (4 * Real.log (8 / η))
    let N₀ : ℕ := max (max N₁ 3) N₂
    have hN₁3 : 3 ≤ N₀ := le_trans (le_max_right N₁ 3) (le_max_left _ _)
    have hN₀_tv : ∀ n : ℕ, N₀ ≤ n →
        2 * Equiv.Perm.poissonCycleTvBound ((n : ℝ) / (Nat.ceil (Real.log (n : ℝ)) : ℝ)) *
          Real.exp ((1 / 4 : ℝ) * (n : ℝ)) ≤ η / 4 := by
      intro n hn_le
      have hn1 : 1 ≤ n := by have := hN₁3.trans hn_le; omega
      have htv_n : Equiv.Perm.poissonCycleTvBound ((n : ℝ) / (Nat.ceil (Real.log (n : ℝ)) : ℝ)) ≤
          Real.exp (-(1 / 2 : ℝ) * (n : ℝ)) :=
        tvBound_le_exp_of_log_div_le hn1 (by simpa [one_mul] using
          (hN₁ n ((le_max_left N₁ 3).trans ((le_max_left _ N₂).trans hn_le))).le)
      have hN₂_lt : 4 * Real.log (8 / η) < (n : ℝ) :=
        hN₂.trans_le (by exact_mod_cast (le_max_right _ _).trans hn_le)
      have hlog_eq : Real.log (η / 8) = -Real.log (8 / η) := by
        rw [Real.log_div (by positivity) (by positivity),
          Real.log_div (by positivity) (by positivity)]; ring
      have hexp_q : Real.exp (-(1 / 4 : ℝ) * (n : ℝ)) ≤ η / 8 :=
        (Real.exp_le_exp.mpr (by linarith : -(1 / 4 : ℝ) * (n : ℝ) ≤
          Real.log (η / 8))).trans_eq (Real.exp_log (by positivity))
      calc
        2 * Equiv.Perm.poissonCycleTvBound ((n : ℝ) / (Nat.ceil (Real.log (n : ℝ)) : ℝ)) *
            Real.exp ((1 / 4 : ℝ) * (n : ℝ))
            ≤ 2 * Real.exp (-(1 / 2 : ℝ) * (n : ℝ)) * Real.exp ((1 / 4 : ℝ) * (n : ℝ)) := by gcongr
        _ = 2 * Real.exp (-(1 / 4 : ℝ) * (n : ℝ)) := by
              rw [mul_assoc, ← Real.exp_add]; congr 2; ring
        _ ≤ η / 4 := by linarith
    let u : ℕ → ℝ := fun r ↦ (d_seq r : ℝ) * spectralRatioSum (lam_seq r)
    have hu_small : ∀ᶠ r in atTop, u r ≤ min (1 / 4) (Real.exp (-2)) :=
      (htend.eventually (gt_mem_nhds (lt_min (by norm_num) (Real.exp_pos _)))).mono
        fun _ hr ↦ hr.le
    have hcase1 : ∀ᶠ r in atTop, Real.exp ((N₀ : ℝ) * u r) ≤ 1 + η :=
      ((Real.tendsto_exp_nhds_zero_nhds_one.comp (by simpa [u] using htend.const_mul (N₀ : ℝ)))
        |>.eventually (gt_mem_nhds (by linarith))).mono fun _ hr ↦ hr.le
    have hprod_lim : Tendsto (fun r ↦
        Real.exp (u r) * (poissonMomentBound (d_seq r) (lam_seq r) + η / 4))
        atTop (𝓝 (1 + η / 4)) := by
      simpa using (Real.tendsto_exp_nhds_zero_nhds_one.comp htend).mul
        ((tendsto_poissonMomentBound_one h0 hlt hsum htend).add tendsto_const_nhds)
    have hcase2 : ∀ᶠ r in atTop,
        Real.exp (u r) * (poissonMomentBound (d_seq r) (lam_seq r) + η / 4) ≤ 1 + η :=
      (hprod_lim.eventually (gt_mem_nhds (by linarith))).mono fun _ hr ↦ hr.le
    filter_upwards [h0, hle, hlt, hsum, hu_small, hcase1, hcase2] with r
      hr0 hrle hrlt hrsum hu_r hc1 hc2
    rcases Nat.eq_zero_or_pos (d_seq r) with hd0 | hdr
    · rw [hd0, permCycleMoment_zero_d]; linarith
    · have hS_le_rat := tsum_tail_sq_le_spectralRatioSum hrsum hrlt
      rcases le_or_gt (n_seq r) N₀ with hn_le | hn_gt
      · have htail_nn : 0 ≤ ∑' i : ℕ, lam_seq r (i + 1) ^ 2 := tsum_nonneg fun i ↦ sq_nonneg _
        have hn_cast : (n_seq r : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast hn_le
        have hexp_le : (d_seq r : ℝ) * (n_seq r : ℝ) * ∑' i : ℕ, lam_seq r (i + 1) ^ 2 ≤
            (N₀ : ℝ) * u r := by
          have h1 : (d_seq r : ℝ) * (n_seq r : ℝ) * ∑' i : ℕ, lam_seq r (i + 1) ^ 2 ≤
              (N₀ : ℝ) * ((d_seq r : ℝ) * ∑' i : ℕ, lam_seq r (i + 1) ^ 2) := by
            have := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hn_cast (Nat.cast_nonneg (d_seq r))) htail_nn
            linarith
          exact h1.trans (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hS_le_rat (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
        exact ((permCycleMoment_le_exp (n_seq r) (d_seq r) hrsum hrle).trans
          (Real.exp_le_exp.mpr hexp_le)).trans hc1
      · have hn_ge : N₀ ≤ n_seq r := hn_gt.le
        have hn1 : 1 ≤ n_seq r := by have := hN₁3.trans hn_ge; omega
        let m : ℕ := Nat.ceil (Real.log (n_seq r : ℝ))
        have hd1 : (1 : ℝ) ≤ (d_seq r : ℝ) := by exact_mod_cast hdr
        have hS_le_u : (∑' i : ℕ, lam_seq r (i + 1) ^ 2) ≤ u r :=
          hS_le_rat.trans (le_mul_of_one_le_left (spectralRatioSum_nonneg hrlt) hd1)
        have hdu_le_u : (d_seq r : ℝ) * ∑' i : ℕ, lam_seq r (i + 1) ^ 2 ≤ u r :=
          mul_le_mul_of_nonneg_left hS_le_rat (Nat.cast_nonneg _)
        have hE1_le : (d_seq r : ℝ) * (n_seq r : ℝ) *
            ∑' i : ℕ, lam_seq r (i + 1) ^ (2 * (m + 1)) ≤ u r := by
          have hinv1 : (n_seq r : ℝ)⁻¹ ≤ 1 :=
            (inv_le_one₀ (by positivity)).mpr (by exact_mod_cast hn1)
          have hdu_nn : 0 ≤ (d_seq r : ℝ) * ∑' i : ℕ, lam_seq r (i + 1) ^ 2 :=
            mul_nonneg (Nat.cast_nonneg _) (tsum_nonneg fun _ ↦ sq_nonneg _)
          exact (tail_pow_succ_mul_le_of_le_exp_neg_two (d_seq r) hn1 hrsum
            (hS_le_u.trans (hu_r.trans (min_le_right _ _)))).trans
            ((mul_le_mul_of_nonneg_left hinv1 hdu_nn).trans (by linarith))
        have heig_pow : (eigPowSum (lam_seq r) 1) ^ (d_seq r * n_seq r) ≤
            Real.exp ((1 / 4 : ℝ) * (n_seq r : ℝ)) := by
          have h2 := mul_le_mul_of_nonneg_right
            (hdu_le_u.trans (hu_r.trans (min_le_left _ _))) (Nat.cast_nonneg (n_seq r))
          exact (eigPowSum_one_pow_le_exp (d_seq r) (n_seq r) hr0 hrsum).trans
            (Real.exp_le_exp.mpr (by linarith))
        have htv_prod : 2 * Equiv.Perm.poissonCycleTvBound ((n_seq r : ℝ) / (m : ℝ)) *
            (eigPowSum (lam_seq r) 1) ^ (d_seq r * n_seq r) ≤ η / 4 :=
          (mul_le_mul_of_nonneg_left heig_pow
            (mul_nonneg (by norm_num) (Equiv.Perm.poissonCycleTvBound_pos _).le)).trans
            (hN₀_tv (n_seq r) hn_ge)
        have hsum_nn : 0 ≤ poissonMomentBound (d_seq r) (lam_seq r) +
            2 * Equiv.Perm.poissonCycleTvBound ((n_seq r : ℝ) / (m : ℝ)) *
              (eigPowSum (lam_seq r) 1) ^ (d_seq r * n_seq r) :=
          add_nonneg (zero_le_one.trans (one_le_poissonMomentBound _ hrlt))
            (mul_nonneg (mul_nonneg (by norm_num) (Equiv.Perm.poissonCycleTvBound_pos _).le)
              (pow_nonneg (eigPowSum_nonneg _ _) _))
        exact ((permCycleMoment_le_exp_tail_mul_poissonMomentBound_add_tv
          (n_seq r) m (d_seq r) hr0 hrle hrlt hrsum).trans (by gcongr)).trans hc2
  let ε : ℕ → ℝ := fun r ↦ max (permCycleMoment (n_seq r) (d_seq r) (lam_seq r) - 1) 0
  refine ⟨ε, Metric.tendsto_atTop.mpr fun η hη ↦ ?_,
    Filter.Eventually.of_forall fun r ↦ sub_le_iff_le_add'.mp (le_max_left _ 0)⟩
  obtain ⟨R, hR⟩ := eventually_atTop.mp (hstep (η / 2) (half_pos hη))
  refine ⟨R, fun r hr ↦ ?_⟩
  have hle_r := hR r hr
  have hε_nn : 0 ≤ ε r := le_max_right _ _
  have hε_le : ε r ≤ η / 2 := max_le (by linarith) (by positivity)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hε_nn]; linarith

/-- **Lemma 5, Part 2 (`\eqref{eq:ProdBound}`, `limsup` form)**:
`limsup (fun r ↦ permCycleMoment (n_seq r) (d_seq r) (lam_seq r)) atTop ≤ 1`. -/
theorem limsup_permCycleMoment_le_one_of_tendsto_zero
    (n_seq d_seq : ℕ → ℕ) {lam_seq : ℕ → ℕ → ℝ}
    (h0 : ∀ᶠ r in atTop, lam_seq r 0 = 1)
    (hle : ∀ᶠ r in atTop, ∀ i : ℕ, |lam_seq r i| ≤ 1)
    (hlt : ∀ᶠ r in atTop, ∀ i : ℕ, lam_seq r (i + 1) ^ 2 < 1)
    (hsum : ∀ᶠ r in atTop, Summable fun i : ℕ ↦ lam_seq r i ^ 2)
    (htend : Tendsto (fun r ↦ (d_seq r : ℝ) * spectralRatioSum (lam_seq r)) atTop (𝓝 0)) :
    limsup (fun r ↦ permCycleMoment (n_seq r) (d_seq r) (lam_seq r)) atTop ≤ 1 := by
  obtain ⟨ε, hε_lim, hε_le⟩ :=
    eventually_permCycleMoment_le_one_add_of_tendsto_zero n_seq d_seq h0 hle hlt hsum htend
  have h1_lim : Tendsto (fun r ↦ 1 + ε r) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add hε_lim
  have hbdd_le_rhs : IsBoundedUnder (· ≤ ·) atTop (fun r ↦ 1 + ε r) :=
    ⟨2, (h1_lim.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 2))).mono fun _ hr ↦ hr.le⟩
  have hbdd_ge_lhs : IsBoundedUnder (· ≥ ·) atTop
      (fun r ↦ permCycleMoment (n_seq r) (d_seq r) (lam_seq r)) :=
    Filter.isBoundedUnder_of
      ⟨0, fun r ↦ permCycleMoment_nonneg (n_seq r) (d_seq r) (lam_seq r)⟩
  exact (limsup_le_limsup hε_le hbdd_ge_lhs.isCoboundedUnder_le hbdd_le_rhs).trans_eq
    h1_lim.limsup_eq

private lemma tail_mul_nonneg (d n : ℕ) (lam : ℕ → ℝ) (m : ℕ) :
    0 ≤ (d : ℝ) * (n : ℝ) * ∑' i : ℕ, lam (i + 1) ^ (2 * (m + 1)) :=
  mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (tsum_nonneg fun i ↦ by rw [mul_comm, pow_mul]; positivity)

private lemma tv_mul_eigPow_nonneg (n m d : ℕ) (lam : ℕ → ℝ) :
    0 ≤ 2 * Equiv.Perm.poissonCycleTvBound ((n : ℝ) / (m : ℝ)) * (eigPowSum lam 1) ^ (d * n) :=
  mul_nonneg (mul_nonneg (by norm_num) (Equiv.Perm.poissonCycleTvBound_pos _).le)
    (pow_nonneg (eigPowSum_nonneg _ _) _)

private lemma exists_tendsto_one_add_mul_poissonMomentBound_of_tendsto
    {n_seq d_seq m_seq : ℕ → ℕ} {lam_seq : ℕ → ℕ → ℝ}
    (h0 : ∀ᶠ r in atTop, lam_seq r 0 = 1)
    (hle : ∀ᶠ r in atTop, ∀ i : ℕ, |lam_seq r i| ≤ 1)
    (hlt : ∀ᶠ r in atTop, ∀ i : ℕ, lam_seq r (i + 1) ^ 2 < 1)
    (hsum : ∀ᶠ r in atTop, Summable fun i : ℕ ↦ lam_seq r i ^ 2)
    (hE1 : Tendsto (fun r ↦ (d_seq r : ℝ) * (n_seq r : ℝ) *
      ∑' i : ℕ, lam_seq r (i + 1) ^ (2 * (m_seq r + 1))) atTop (𝓝 0))
    (hE2 : Tendsto (fun r ↦ 2 * Equiv.Perm.poissonCycleTvBound ((n_seq r : ℝ) / (m_seq r : ℝ)) *
      (eigPowSum (lam_seq r) 1) ^ (d_seq r * n_seq r)) atTop (𝓝 0)) :
    ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧
      ∀ᶠ r in atTop,
        permCycleMoment (n_seq r) (d_seq r) (lam_seq r) ≤
          (1 + δ r) * poissonMomentBound (d_seq r) (lam_seq r) := by
  let E₁ : ℕ → ℝ := fun r ↦
    (d_seq r : ℝ) * (n_seq r : ℝ) * ∑' i : ℕ, lam_seq r (i + 1) ^ (2 * (m_seq r + 1))
  let E₂ : ℕ → ℝ := fun r ↦
    2 * Equiv.Perm.poissonCycleTvBound ((n_seq r : ℝ) / (m_seq r : ℝ)) *
      (eigPowSum (lam_seq r) 1) ^ (d_seq r * n_seq r)
  let δ : ℕ → ℝ := fun r ↦ Real.exp (E₁ r) * (1 + E₂ r) - 1
  refine ⟨δ, ?_, ?_⟩
  · simpa [δ] using ((Real.tendsto_exp_nhds_zero_nhds_one.comp hE1).mul
      ((tendsto_const_nhds (x := (1 : ℝ))).add hE2)).sub (tendsto_const_nhds (x := (1 : ℝ)))
  · filter_upwards [h0, hle, hlt, hsum] with r hr0 hrle hrlt hrsum
    have hm_master := permCycleMoment_le_exp_tail_mul_poissonMomentBound_add_tv
      (n_seq r) (m_seq r) (d_seq r) hr0 hrle hrlt hrsum
    have hB1 : 1 ≤ poissonMomentBound (d_seq r) (lam_seq r) := one_le_poissonMomentBound _ hrlt
    have hE2_nn : 0 ≤ E₂ r := tv_mul_eigPow_nonneg _ _ _ _
    have hsum_le : poissonMomentBound (d_seq r) (lam_seq r) + E₂ r ≤
        (1 + E₂ r) * poissonMomentBound (d_seq r) (lam_seq r) := by nlinarith
    have hfin := hm_master.trans (mul_le_mul_of_nonneg_left hsum_le (Real.exp_pos _).le)
    dsimp only [δ, E₁, E₂] at hfin ⊢
    linarith

/-- **Lemma 5, Part 3 (`\eqref{eq:bound-Dconst1}`)**: when `n_seq → ∞`, `d_seq → ∞`, and
`(d_seq r : ℝ) * spectralRatioSum (lam_seq r) ≤ 1 - eps` eventually for some `0 < eps`, there
exists `δ : ℕ → ℝ` with `δ r → 0` such that eventually
`permCycleMoment (n_seq r) (d_seq r) (lam_seq r) ≤ (1 + δ r) * poissonMomentBound (d_seq r)
(lam_seq r)`. -/
theorem eventually_permCycleMoment_le_one_add_mul_poissonMomentBound
    {n_seq d_seq : ℕ → ℕ} {lam_seq : ℕ → ℕ → ℝ} {eps : ℝ}
    (heps : 0 < eps)
    (hn : Tendsto n_seq atTop atTop)
    (hd : Tendsto d_seq atTop atTop)
    (h0 : ∀ᶠ r in atTop, lam_seq r 0 = 1)
    (hle : ∀ᶠ r in atTop, ∀ i : ℕ, |lam_seq r i| ≤ 1)
    (hlt : ∀ᶠ r in atTop, ∀ i : ℕ, lam_seq r (i + 1) ^ 2 < 1)
    (hsum : ∀ᶠ r in atTop, Summable fun i : ℕ ↦ lam_seq r i ^ 2)
    (hcond : ∀ᶠ r in atTop, (d_seq r : ℝ) * spectralRatioSum (lam_seq r) ≤ 1 - eps) :
    ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧
      ∀ᶠ r in atTop,
        permCycleMoment (n_seq r) (d_seq r) (lam_seq r) ≤
          (1 + δ r) * poissonMomentBound (d_seq r) (lam_seq r) := by
  let m_seq : ℕ → ℕ := fun r ↦ Nat.ceil (Real.log (n_seq r : ℝ))
  have hn_cast : Tendsto (fun r ↦ (n_seq r : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hn
  have hE1_lim : Tendsto (fun r ↦ (d_seq r : ℝ) * (n_seq r : ℝ) *
      ∑' i : ℕ, lam_seq r (i + 1) ^ (2 * (m_seq r + 1))) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_inv_atTop_zero.comp hn_cast)
      (Filter.Eventually.of_forall fun r ↦ tail_mul_nonneg _ _ _ _) ?_
    have hd_exp : ∀ᶠ r in atTop, (d_seq r : ℝ)⁻¹ ≤ Real.exp (-2) :=
      ((tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hd)).eventually
        (gt_mem_nhds (Real.exp_pos (-2)))).mono fun _ hr ↦ hr.le
    filter_upwards [hn.eventually (eventually_ge_atTop 1), hd.eventually (eventually_ge_atTop 1),
      hd_exp, hlt, hsum, hcond] with r hnr hdr hd_e hrlt hrsum hrcond
    have hS_rat := tsum_tail_sq_le_spectralRatioSum hrsum hrlt
    have hd_pos : (0 : ℝ) < (d_seq r : ℝ) := by positivity
    have hdu1 : (d_seq r : ℝ) * spectralRatioSum (lam_seq r) ≤ 1 := by linarith
    have hS_dinv : (∑' i : ℕ, lam_seq r (i + 1) ^ 2) ≤ (d_seq r : ℝ)⁻¹ :=
      hS_rat.trans (by rw [inv_eq_one_div, le_div_iff₀ hd_pos, mul_comm]; exact hdu1)
    have hbd := tail_pow_succ_mul_le_of_le_exp_neg_two (d_seq r) hnr hrsum (hS_dinv.trans hd_e)
    have hdu_S : (d_seq r : ℝ) * ∑' i : ℕ, lam_seq r (i + 1) ^ 2 ≤ 1 :=
      (mul_le_mul_of_nonneg_left hS_rat hd_pos.le).trans hdu1
    exact hbd.trans (mul_le_mul_of_nonneg_right hdu_S
      (inv_nonneg.mpr (Nat.cast_nonneg _)) |>.trans_eq (one_mul _))
  have hE2_lim : Tendsto (fun r ↦ 2 * Equiv.Perm.poissonCycleTvBound
      ((n_seq r : ℝ) / (m_seq r : ℝ)) * (eigPowSum (lam_seq r) 1) ^ (d_seq r * n_seq r))
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_mul_exp_neg_mul_atTop (a := 2) (half_pos heps) hn_cast)
      (Filter.Eventually.of_forall fun r ↦ tv_mul_eigPow_nonneg _ _ _ _) ?_
    have htv_ev : ∀ᶠ r in atTop, Real.log (Equiv.Perm.poissonCycleTvBound
        ((n_seq r : ℝ) / (m_seq r : ℝ))) / (n_seq r : ℝ) ≤ -(1 - eps / 2) := by
      simpa [m_seq] using (((tendsto_log_poissonCycleTvBound_div_mul (α := 1) one_pos).comp
        hn).eventually (gt_mem_nhds (by linarith : -(1 / (1 : ℝ)) < -(1 - eps / 2)))).mono
          fun _ hr ↦ hr.le
    filter_upwards [htv_ev, hn.eventually (eventually_ge_atTop 1), h0, hlt, hsum, hcond] with
      r htvr hnr hr0 hrlt hrsum hrcond
    have htv_le := tvBound_le_exp_of_log_div_le hnr htvr
    have heig_le : (eigPowSum (lam_seq r) 1) ^ (d_seq r * n_seq r) ≤
        Real.exp ((1 - eps) * (n_seq r : ℝ)) := by
      have hdu : (d_seq r : ℝ) * ∑' i : ℕ, lam_seq r (i + 1) ^ 2 ≤ 1 - eps :=
        (mul_le_mul_of_nonneg_left (tsum_tail_sq_le_spectralRatioSum hrsum hrlt)
          (Nat.cast_nonneg _)).trans hrcond
      have h2 := mul_le_mul_of_nonneg_right hdu (Nat.cast_nonneg (n_seq r))
      exact (eigPowSum_one_pow_le_exp (d_seq r) (n_seq r) hr0 hrsum).trans
        (Real.exp_le_exp.mpr (by linarith))
    calc
      2 * Equiv.Perm.poissonCycleTvBound ((n_seq r : ℝ) / (m_seq r : ℝ)) *
          (eigPowSum (lam_seq r) 1) ^ (d_seq r * n_seq r)
          ≤ 2 * Real.exp (-(1 - eps / 2) * (n_seq r : ℝ)) *
              Real.exp ((1 - eps) * (n_seq r : ℝ)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left htv_le (by norm_num)) heig_le
              (pow_nonneg (eigPowSum_nonneg _ _) _) (by positivity)
      _ = 2 * Real.exp (-(eps / 2) * (n_seq r : ℝ)) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  exact exists_tendsto_one_add_mul_poissonMomentBound_of_tendsto h0 hle hlt hsum hE1_lim hE2_lim

/-- **Lemma 5, Part 4 (`\eqref{eq:bound-Dconst}`)**: for constant `1 ≤ d` and constant
square-summable eigenvalue sequence `lam` with `lam 0 = 1`, `∀ i, |lam i| ≤ 1`,
`∀ i, lam (i + 1) ^ 2 < 1`, `∀ i, |lam (i + 1)| ≤ |lam 1|`, `lam 1 ≠ 0`, and
`(d : ℝ) < -Real.log (lam 1 ^ 2) / Real.log (eigPowSum lam 1)`, if `n_seq → ∞`, then there
exists `δ : ℕ → ℝ` with `δ r → 0` such that eventually
`permCycleMoment (n_seq r) d lam ≤ (1 + δ r) * poissonMomentBound d lam`.
(When `lam 1 = 0`, `permCycleMoment n d lam = 1 = poissonMomentBound d lam` by
`permCycleMoment_eq_one_of_tail_zero` and `poissonMomentBound_eq_one_of_tail_zero`.) -/
theorem eventually_permCycleMoment_le_one_add_mul_poissonMomentBound_const
    {d : ℕ} (hd : 1 ≤ d) {lam : ℕ → ℝ}
    (h0 : lam 0 = 1)
    (hle : ∀ i : ℕ, |lam i| ≤ 1)
    (hlt : ∀ i : ℕ, lam (i + 1) ^ 2 < 1)
    (hsum : Summable fun i : ℕ ↦ lam i ^ 2)
    (hmax : ∀ i : ℕ, |lam (i + 1)| ≤ |lam 1|)
    (hne1 : lam 1 ≠ 0)
    (hcond : (d : ℝ) < -Real.log (lam 1 ^ 2) / Real.log (eigPowSum lam 1))
    {n_seq : ℕ → ℕ} (hn : Tendsto n_seq atTop atTop) :
    ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧
      ∀ᶠ r in atTop,
        permCycleMoment (n_seq r) d lam ≤ (1 + δ r) * poissonMomentBound d lam := by
  let L : ℝ := lam 1 ^ 2
  let G : ℝ := eigPowSum lam 1
  have hL_pos : 0 < L := sq_pos_of_ne_zero hne1
  have hlogL_neg : Real.log L < 0 := Real.log_neg hL_pos (hlt 0)
  have hneglogL_pos : 0 < -Real.log L := neg_pos.mpr hlogL_neg
  have hS_pos : 0 < ∑' i : ℕ, lam (i + 1) ^ 2 :=
    lt_of_lt_of_le hL_pos ((hsum.comp_injective Nat.succ_injective).le_tsum 0 fun _ _ ↦ sq_nonneg _)
  have hG_eq : G = 1 + ∑' i : ℕ, lam (i + 1) ^ 2 := by
    have hs1 : Summable fun i : ℕ ↦ lam i ^ (2 * 1) := by simpa using hsum
    simpa [G] using eigPowSum_eq_one_add_tsum h0 hs1
  have hG_gt1 : 1 < G := by linarith
  have hlogG_pos : 0 < Real.log G := Real.log_pos hG_gt1
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  let Δ : ℝ := -Real.log L - (d : ℝ) * Real.log G
  have hΔ_pos : 0 < Δ := sub_pos.mpr ((lt_div_iff₀ hlogG_pos).mp hcond)
  let ε₀ : ℝ := Δ / (2 * ((d : ℝ) * Real.log G * (-Real.log L)))
  have hε₀_pos : 0 < ε₀ := div_pos hΔ_pos (by positivity)
  let α : ℝ := -1 / Real.log L + ε₀
  have hα_pos : 0 < α := by
    have : 0 < -1 / Real.log L := by rw [neg_div, ← div_neg]; exact div_pos one_pos hneglogL_pos
    linarith
  have hdenom_pos : 0 < 1 - ε₀ * Real.log L := by
    linarith [mul_neg_of_pos_of_neg hε₀_pos hlogL_neg]
  have hinvα_eq : 1 / α = (-Real.log L) / (1 - ε₀ * Real.log L) := by
    have hα_eq : α = (1 - ε₀ * Real.log L) / (-Real.log L) := by
      dsimp only [α]; field_simp [hlogL_neg.ne]; ring
    rw [hα_eq, one_div_div]
  let γ : ℝ := 1 / α - (d : ℝ) * Real.log G
  have hγ_pos : 0 < γ := by
    have heq_eps : (d : ℝ) * Real.log G * (-Real.log L) * ε₀ = Δ / 2 := by
      dsimp only [ε₀]; have hne : (d : ℝ) * Real.log G * (-Real.log L) ≠ 0 := by positivity
      field_simp [hne, hlogL_neg.ne]
    have hnum : (d : ℝ) * Real.log G * (1 - ε₀ * Real.log L) < -Real.log L := by
      linarith [show (d : ℝ) * Real.log G * (1 - ε₀ * Real.log L) =
        (d : ℝ) * Real.log G + (d : ℝ) * Real.log G * (-Real.log L) * ε₀ by ring]
    dsimp only [γ]; rw [hinvα_eq]; linarith [(lt_div_iff₀ hdenom_pos).mpr hnum]
  let m_seq : ℕ → ℕ := fun r ↦ Nat.ceil (α * Real.log (n_seq r : ℝ))
  have hn_cast : Tendsto (fun r ↦ (n_seq r : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hn
  have hlogn_atTop : Tendsto (fun r ↦ Real.log (n_seq r : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp hn_cast
  have hE1_lim : Tendsto (fun r ↦ (d : ℝ) * (n_seq r : ℝ) *
      ∑' i : ℕ, lam (i + 1) ^ (2 * (m_seq r + 1))) atTop (𝓝 0) := by
    let S : ℝ := ∑' i : ℕ, lam (i + 1) ^ 2
    have hhi : Tendsto
        (fun r ↦ (d : ℝ) * S * Real.exp ((ε₀ * Real.log L) * Real.log (n_seq r : ℝ)))
        atTop (𝓝 0) := by
      have hc_pos : 0 < -(ε₀ * Real.log L) := neg_pos.mpr (mul_neg_of_pos_of_neg hε₀_pos hlogL_neg)
      simpa [neg_mul, neg_neg] using
        tendsto_mul_exp_neg_mul_atTop hc_pos hlogn_atTop (a := (d : ℝ) * S)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi
      (Filter.Eventually.of_forall fun r ↦ tail_mul_nonneg _ _ _ _) ?_
    filter_upwards [hn.eventually (eventually_ge_atTop 1)] with r hnr
    have hL_bound : ∀ i : ℕ, lam (i + 1) ^ 2 ≤ L := fun i ↦ by
      dsimp only [L]; rw [← sq_abs (lam (i + 1)), ← sq_abs (lam 1)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hmax i) 2
    have htail_bd := tsum_tail_pow_succ_le_mul_pow hsum hL_bound (m_seq r)
    have hn_pos : (0 : ℝ) < (n_seq r : ℝ) := by positivity
    have hLm : L ^ (m_seq r) ≤ Real.exp ((α * Real.log L) * Real.log (n_seq r : ℝ)) := by
      conv_lhs => rw [← Real.exp_log hL_pos, ← Real.exp_nat_mul]
      exact Real.exp_le_exp.mpr ((mul_le_mul_of_nonpos_right (Nat.le_ceil _) hlogL_neg.le).trans_eq
        (by ring))
    have hαL : α * Real.log L = -1 + ε₀ * Real.log L := by dsimp only [α]; field_simp [hlogL_neg.ne]
    have hnLm : (n_seq r : ℝ) * L ^ (m_seq r) ≤
        Real.exp ((ε₀ * Real.log L) * Real.log (n_seq r : ℝ)) := by
      calc
        (n_seq r : ℝ) * L ^ (m_seq r)
            ≤ Real.exp (Real.log (n_seq r : ℝ)) *
                Real.exp ((α * Real.log L) * Real.log (n_seq r : ℝ)) := by
              rw [Real.exp_log hn_pos]; exact mul_le_mul_of_nonneg_left hLm hn_pos.le
        _ = Real.exp ((ε₀ * Real.log L) * Real.log (n_seq r : ℝ)) := by
              rw [← Real.exp_add]; congr 1
              rw [show Real.log (n_seq r : ℝ) + α * Real.log L * Real.log (n_seq r : ℝ) =
                (1 + α * Real.log L) * Real.log (n_seq r : ℝ) by ring, hαL]; ring
    have h1 := mul_le_mul_of_nonneg_left htail_bd (mul_nonneg (Nat.cast_nonneg d) hn_pos.le)
    calc
      (d : ℝ) * (n_seq r : ℝ) * ∑' i : ℕ, lam (i + 1) ^ (2 * (m_seq r + 1))
          ≤ (d : ℝ) * S * ((n_seq r : ℝ) * L ^ (m_seq r)) := by linarith
      _ ≤ (d : ℝ) * S * Real.exp ((ε₀ * Real.log L) * Real.log (n_seq r : ℝ)) := by gcongr
  have hE2_lim : Tendsto (fun r ↦ 2 * Equiv.Perm.poissonCycleTvBound
      ((n_seq r : ℝ) / (m_seq r : ℝ)) * (eigPowSum lam 1) ^ (d * n_seq r)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_mul_exp_neg_mul_atTop (a := 2) (half_pos hγ_pos) hn_cast)
      (Filter.Eventually.of_forall fun r ↦ tv_mul_eigPow_nonneg _ _ _ _) ?_
    have htv_ev : ∀ᶠ r in atTop, Real.log (Equiv.Perm.poissonCycleTvBound
        ((n_seq r : ℝ) / (m_seq r : ℝ))) / (n_seq r : ℝ) ≤ -(1 / α) + γ / 2 := by
      simpa [m_seq] using (((tendsto_log_poissonCycleTvBound_div_mul hα_pos).comp
        hn).eventually (gt_mem_nhds (by linarith : -(1 / α) < -(1 / α) + γ / 2))).mono
          fun _ hr ↦ hr.le
    filter_upwards [htv_ev, hn.eventually (eventually_ge_atTop 1)] with r htvr hnr
    have htv_le := tvBound_le_exp_of_log_div_le hnr htvr
    have hG_pow : G ^ (d * n_seq r) = Real.exp ((d : ℝ) * Real.log G * (n_seq r : ℝ)) := by
      conv_lhs => rw [← Real.exp_log (zero_lt_one.trans hG_gt1), ← Real.exp_nat_mul]
      congr 1; push_cast; ring
    have hexp_comb : (-(1 / α) + γ / 2) * (n_seq r : ℝ) + (d : ℝ) * Real.log G * (n_seq r : ℝ) =
        -(γ / 2) * (n_seq r : ℝ) := by dsimp only [γ]; ring
    calc
      2 * Equiv.Perm.poissonCycleTvBound ((n_seq r : ℝ) / (m_seq r : ℝ)) * G ^ (d * n_seq r)
          ≤ 2 * Real.exp ((-(1 / α) + γ / 2) * (n_seq r : ℝ)) *
              Real.exp ((d : ℝ) * Real.log G * (n_seq r : ℝ)) := by rw [hG_pow]; gcongr
      _ = 2 * Real.exp (-(γ / 2) * (n_seq r : ℝ)) := by
            rw [mul_assoc, ← Real.exp_add, hexp_comb]
  exact exists_tendsto_one_add_mul_poissonMomentBound_of_tendsto
    (Filter.Eventually.of_forall fun _ ↦ h0) (Filter.Eventually.of_forall fun _ ↦ hle)
    (Filter.Eventually.of_forall fun _ ↦ hlt) (Filter.Eventually.of_forall fun _ ↦ hsum)
    hE1_lim hE2_lim

/-! ### 4. Concrete numerical and asymptotic witnesses -/

private lemma witnessLam_zero : witnessLam 0 = 1 := rfl
private lemma witnessLam_one : witnessLam 1 = 1 / 2 := rfl
private lemma witnessLam_succ_succ (i : ℕ) : witnessLam (i + 2) = 0 := rfl

private lemma witnessLam_abs_le_one (i : ℕ) : |witnessLam i| ≤ 1 := by
  rcases i with _ | _ | i
  · rw [witnessLam_zero]; norm_num
  · rw [witnessLam_one]; norm_num
  · rw [witnessLam_succ_succ]; norm_num

private lemma witnessLam_summable_sq : Summable fun i : ℕ ↦ witnessLam i ^ 2 := by
  refine summable_of_ne_finset_zero (s := {0, 1}) fun i hi ↦ ?_
  rcases i with _ | _ | i <;> [simp at hi; simp at hi; (rw [witnessLam_succ_succ]; ring)]

/-- Concrete verification of Lemma 5 Part 1 (`permCycleMoment_le_exp`) on `witnessLam`
(`(1, 1/2, 0, ...)`) with `n = 2` and `d = 1`: `permCycleMoment 2 1 witnessLam ≤ Real.exp (1 / 2)`.
-/
theorem witness_permCycleMoment_le_exp :
    permCycleMoment 2 1 witnessLam ≤ Real.exp (1 / 2) := by
  have hbd := permCycleMoment_le_exp 2 1 witnessLam_summable_sq witnessLam_abs_le_one
  have htail : ∑' i : ℕ, witnessLam (i + 1) ^ 2 = 1 / 4 := by
    rw [tsum_eq_single 0]
    · rw [witnessLam_one]; norm_num
    · intro i hi
      rcases i with _ | i <;> [contradiction; (rw [witnessLam_succ_succ]; norm_num)]
  rw [htail] at hbd; norm_num at hbd; exact hbd

/-- Concrete non-vacuity witness for Lemma 5 Part 4 on `witnessLam` (`(1, 1/2, 0, ...)`),
`d = 1`, and `n_seq r = r`: the strict spectral condition
`1 < -Real.log (witnessLam 1 ^ 2) / Real.log (eigPowSum witnessLam 1)` holds, giving
`permCycleMoment n 1 witnessLam ≤ (1 + δ n) * Real.exp (19 / 45)` eventually with `δ n → 0`. -/
theorem witness_strong_const_regime :
    (1 : ℝ) < -Real.log (witnessLam 1 ^ 2) / Real.log (eigPowSum witnessLam 1) ∧
      ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧
        ∀ᶠ n in atTop, permCycleMoment n 1 witnessLam ≤ (1 + δ n) * Real.exp (19 / 45) := by
  have hlt : ∀ i : ℕ, witnessLam (i + 1) ^ 2 < 1 := fun i ↦ by
    rcases i with _ | i <;> [rw [witnessLam_one]; rw [witnessLam_succ_succ]] <;> norm_num
  have hmax : ∀ i : ℕ, |witnessLam (i + 1)| ≤ |witnessLam 1| := fun i ↦ by
    rcases i with _ | i
    · exact le_rfl
    · rw [witnessLam_succ_succ, witnessLam_one]; norm_num
  have heig : eigPowSum witnessLam 1 = 5 / 4 := by
    rw [eigPowSum_def, tsum_eq_sum (s := ({0, 1} : Finset ℕ))]
    · simp only [Finset.sum_insert (by norm_num : (0 : ℕ) ∉ ({1} : Finset ℕ)),
        Finset.sum_singleton, mul_one, witnessLam_zero, witnessLam_one]
      norm_num
    · intro i hi
      rcases i with _ | _ | i <;>
        [simp at hi; simp at hi; (rw [witnessLam_succ_succ]; norm_num)]
  have hcond : (1 : ℝ) < -Real.log (witnessLam 1 ^ 2) / Real.log (eigPowSum witnessLam 1) := by
    rw [heig, witnessLam_one]
    have hlog54 : 0 < Real.log (5 / 4 : ℝ) := Real.log_pos (by norm_num)
    have hlog54_le : Real.log (5 / 4 : ℝ) ≤ 1 / 4 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5 / 4)]
    have h14_sub : Real.log ((1 / 2 : ℝ) ^ 2) ≤ -3 / 4 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (1 / 2 : ℝ) ^ 2)]
    rw [lt_div_iff₀ hlog54]; linarith
  refine ⟨hcond, ?_⟩
  obtain ⟨δ, hδ_lim, hδ_ev⟩ :=
    eventually_permCycleMoment_le_one_add_mul_poissonMomentBound_const (d := 1) le_rfl
      witnessLam_zero witnessLam_abs_le_one hlt witnessLam_summable_sq hmax
      (by rw [witnessLam_one]; norm_num) (by simpa using hcond) tendsto_id
  exact ⟨δ, hδ_lim, by simpa [witness_poissonMomentBound_two.1] using hδ_ev⟩

end Papers.arxiv_2311_05874
