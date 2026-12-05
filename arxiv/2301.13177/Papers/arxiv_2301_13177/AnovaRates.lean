module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kumar Harsha, Michael Gnewuch, Marcin Wnuk,
   "Infinite-Variate $L^2$-Approximation with Nested Subspace Sampling", arXiv:2301.13177,
   https://arxiv.org/abs/2301.13177, DOI: https://doi.org/10.1007/978-3-031-59762-6_16. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_13177.AnovaOptimality

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# ANOVA Multilevel Decomposition, Level Cardinalities, and Convergence Rates

This module formalizes the multilevel decomposition and polynomial convergence rate analysis of
Section 3 (`sec:ANOVA`) of Harsha, Gnewuch, and Wnuk (`arXiv:2301.13177`):

- Multilevel index sets `M(ε, k)` (`anovaOptLevelFinset`), univariate level slices
  `Mbar(ε, k)` (`anovaOptBarFinset`), maximum active level `m_ε` (`maxOptLevel`), and the exact
  level-by-level NSS cost decomposition of `A_opt` (`eq:opt_set_k`, `eq:opt_algo_ml`);
- Two-sided asymptotic bounds on `m_ε` (`lem:m_eps_UL`);
- Prefix subset product-weight bounds (`eq:prodWt`);
- Recursive decomposition, cardinality recurrence, and level-size estimates (`lem:M_eps_k` items
  1–6);
- Reusable upper complexity bound `cost_anovaOpt_le_of_cost_le`.

## Main declarations

- `Papers.«arxiv-2301.13177».prefixI`, `anovaOptLevelFinset`, `anovaOptBarFinset`, `maxOptLevel`.
- `Papers.«arxiv-2301.13177».anovaOptLinAlgo_cost_eq_sum_levels`,
  `anovaOptLinAlgo_cost_ge_sum_levels`.
- `Papers.«arxiv-2301.13177».maxOptLevel_lower_bound`, `maxOptLevel_upper_bound`.
- `Papers.«arxiv-2301.13177».sum_weightSubset_pow_prefix_bounds`,
  `sum_weightSubset_pow_prefix_asymp`.
- `Papers.«arxiv-2301.13177».anovaOptLevel_succ_equiv`, `card_anovaOptLevel_succ`,
  `card_anovaOptBar_ge`, `card_anovaOptBar_ge_of_nonempty`,
  `card_anovaOptBar_ge_of_eigval_le_one`, `card_anovaOptBar_le`, `card_anovaOptLevel_le_sum`,
  `card_anovaOptLevel_le`.
- `Papers.«arxiv-2301.13177».cost_anovaOpt_le_of_cost_le`.

## Source correspondence

- `HGW_L2_Approx_MCQMC2022_rev1.tex`, Section 3 (multilevel decomposition, Lemma 4, and Lemma 5).
- Note on Lemma 4: `maxOptLevel_add_one_ge` proves the $+1$-shifted lower bound globally for all
  $\varepsilon > 0$, while `maxOptLevel_lower_bound` proves the unshifted lower bound for
  $\varepsilon < \sqrt{\gamma_1 \lambda_1}$.
- Note on Lemma 5, item 3: when $\lambda_1 > 1$, the condition $k \in [m_\varepsilon]$ does not
  prevent $\overline{M}(\varepsilon, k) = \emptyset$, so the literal unshifted inequality
  $|\overline{M}(\varepsilon, k)| \gtrsim \gamma_k^{1/q_1} \varepsilon^{-2/q_1}$ fails
  (disproved in `AnovaConvergence.lean` by `lem_M_eps_k_item3_literal_false`).
  `card_anovaOptBar_ge` proves the sharp $+1$-shifted lower bound, while
  `card_anovaOptBar_ge_of_nonempty` and `card_anovaOptBar_ge_of_eigval_le_one` recover the
  unshifted lower bound under $\varepsilon^2 < \gamma_k \lambda_1$ or $\lambda_1 \le 1$.
-/

public noncomputable section

open scoped ENNReal
open Filter MeasureTheory

namespace Papers.arxiv_2301_13177

/-! ### Prefix Finsets and Arithmetic Helpers -/

section Helpers

private lemma pnat_ext {a b : ℕ+} (h : (a : ℕ) = (b : ℕ)) : a = b := Subtype.ext h

private lemma toPNat'_val {n : ℕ} (hn : 0 < n) : (n.toPNat' : ℕ) = n := by
  rw [Nat.toPNat'_coe]; exact ite_eq_left_iff.mpr fun h ↦ absurd hn h

/-- Prefix set $[k] = \{1, \dots, k\} \subset \mathbb{N}^+$. -/
def prefixI (k : ℕ+) : Finset ℕ+ :=
  (Finset.range (k : ℕ)).image Nat.succPNat

@[simp]
theorem mem_prefixI_iff (k j : ℕ+) : j ∈ prefixI k ↔ j ≤ k := by
  rw [prefixI, Finset.mem_image]
  refine ⟨?_, fun hjk ↦ ⟨(j : ℕ) - 1, Finset.mem_range.mpr
    (by have := j.pos; have : (j : ℕ) ≤ k := hjk; omega),
    pnat_ext (by rw [Nat.succPNat_coe]; have := j.pos; omega)⟩⟩
  rintro ⟨i, hi, rfl⟩; rw [Finset.mem_range] at hi
  change (i.succPNat : ℕ) ≤ (k : ℕ); rw [Nat.succPNat_coe]; omega

theorem prefixI_one : prefixI 1 = {1} := by
  ext j; simp only [mem_prefixI_iff, Finset.mem_singleton]
  exact ⟨fun h ↦ le_antisymm h one_le, fun h ↦ h ▸ le_rfl⟩

theorem prefixI_succ (k : ℕ+) : prefixI (k + 1) = insert (k + 1) (prefixI k) := by
  ext j; simp only [mem_prefixI_iff, Finset.mem_insert]
  change (j : ℕ) ≤ (k : ℕ) + 1 ↔ (j = k + 1 ∨ (j : ℕ) ≤ (k : ℕ))
  exact ⟨fun h ↦ if hjk : (j : ℕ) = (k : ℕ) + 1 then Or.inl (Subtype.ext hjk)
    else Or.inr (by omega), by rintro (rfl | h) <;> [change (k : ℕ) + 1 ≤ _; skip] <;> omega⟩

theorem succ_notMem_prefixI (k : ℕ+) : k + 1 ∉ prefixI k := by
  rw [mem_prefixI_iff]; exact not_le_of_gt (PNat.lt_add_right k 1)

theorem prefixI_mono {a b : ℕ+} (hab : a ≤ b) : prefixI a ⊆ prefixI b := fun _ hj ↦
  (mem_prefixI_iff b _).mpr (((mem_prefixI_iff a _).mp hj).trans hab)

theorem prefixI_card (k : ℕ+) : (prefixI k).card = (k : ℕ) := by
  rw [prefixI, Finset.card_image_of_injective _ (fun a b h ↦ by
    have := congrArg (fun x : ℕ+ ↦ (x : ℕ)) h
    rw [Nat.succPNat_coe, Nat.succPNat_coe] at this; omega), Finset.card_range]

private lemma finsetMax_eq_zero_iff (u : Finset ℕ+) : finsetMax u = 0 ↔ u = ∅ :=
  ⟨fun h ↦ Finset.eq_empty_iff_forall_notMem.mpr fun j hj ↦ by
    have := j.pos; have := le_finsetMax hj; omega, by rintro rfl; exact finsetMax_empty⟩

private lemma finsetMax_eq_pnat_iff (u : Finset ℕ+) (k : ℕ+) :
    finsetMax u = (k : ℕ) ↔ k ∈ u ∧ ∀ i ∈ u, i ≤ k := by
  refine ⟨fun h ↦ ?_, fun ⟨hk, hle⟩ ↦ ?_⟩
  · have hle : ∀ i ∈ u, i ≤ k := fun i hi ↦ by
      have := le_finsetMax hi; change (i : ℕ) ≤ (k : ℕ); omega
    refine ⟨by_contra fun hk_not ↦ ?_, hle⟩
    have hmax_lt := (finsetMax_lt_iff k.pos).mpr fun i hi ↦
      lt_of_le_of_ne (hle i hi) (Subtype.coe_injective.ne fun h_eq ↦ hk_not (h_eq ▸ hi))
    omega
  · have := le_finsetMax hk
    have hlt := (finsetMax_lt_iff (Nat.succ_pos k)).mpr fun i hi ↦ by
      have : (i : ℕ) ≤ (k : ℕ) := hle i hi; omega
    omega

private lemma prodEigval_eq_one_of_empty {f : ℕ+ → ℝ} {u : Finset ℕ+} (hu : u = ∅)
    (j : u → ℕ+) : prodEigval f u j = 1 := by
  subst hu; exact prodEigval_empty f j

private lemma summable_pnat_rpow_neg {p : ℝ} (hp : 1 < p) :
    Summable (fun n : ℕ+ ↦ (n : ℝ) ^ (-p)) := by
  have h2 : Summable (fun k : ℕ ↦ ((k + 1 : ℝ) ^ p)⁻¹) := by
    simpa using (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow_inv.mpr hp)
  refine (Equiv.pnatEquivNat.symm.summable_iff).mp ?_
  convert h2 using 1; ext k; simp [Real.rpow_neg (Nat.cast_nonneg _)]

private lemma finset_prod_rpow_of_nonneg {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (r : ℝ) : (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, f i ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hs_nn : ∀ i ∈ s, 0 ≤ f i := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, Real.mul_rpow (hf a (Finset.mem_insert_self a s))
      (Finset.prod_nonneg hs_nn), ih hs_nn, Finset.prod_insert ha]

private lemma rpow_le_of_mul_rpow_neg_le {a b c r : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hr : 0 < r) (h : b * a ^ (-r) ≤ c) : (b / c) ^ (1 / r) ≤ a := by
  have hm := mul_le_mul_of_nonneg_right h (Real.rpow_pos_of_pos ha r).le
  rw [mul_assoc, ← Real.rpow_add ha, neg_add_cancel, Real.rpow_zero, mul_one] at hm
  have h3 := Real.rpow_le_rpow (div_nonneg hb.le hc.le) ((div_le_iff₀ hc).mpr (by linarith))
    (one_div_pos.mpr hr).le
  rwa [← Real.rpow_mul ha.le, mul_one_div_cancel hr.ne', Real.rpow_one] at h3

private lemma rpow_lt_of_lt_mul_rpow_neg {a b c r : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hr : 0 < r) (h : b < c * a ^ (-r)) : a < (c / b) ^ (1 / r) := by
  have hm := mul_lt_mul_of_pos_right h (Real.rpow_pos_of_pos ha r)
  rw [mul_assoc, ← Real.rpow_add ha, neg_add_cancel, Real.rpow_zero, mul_one] at hm
  have h2 : a ^ r < c / b := (lt_div_iff₀ hb).mpr (by linarith)
  have h3 := Real.rpow_lt_rpow (Real.rpow_nonneg ha.le r) h2 (one_div_pos.mpr hr)
  rwa [← Real.rpow_mul ha.le, mul_one_div_cancel hr.ne', Real.rpow_one] at h3

private lemma div_sq_rpow_eq {a ε q : ℝ} (ha : 0 ≤ a) (hε : 0 < ε) :
    (a / ε ^ 2) ^ (1 / q) = a ^ (1 / q) * ε ^ (-2 / q) := by
  rw [div_eq_mul_inv, Real.mul_rpow ha (inv_nonneg.mpr (sq_nonneg ε)),
    ← Real.rpow_natCast ε 2, ← Real.rpow_neg hε.le, ← Real.rpow_mul hε.le]
  congr 2; push_cast; ring

private lemma sigma_active_ext {w : ProductWeights}
    {p q : (u : ActiveSubsets w) × (u.1 → ℕ+)} (hu : p.1.1 = q.1.1)
    (hj : ∀ (x : ℕ+) (hx1 : x ∈ p.1.1) (hx2 : x ∈ q.1.1), p.2 ⟨x, hx1⟩ = q.2 ⟨x, hx2⟩) :
    p = q := by
  rcases p with ⟨⟨up, hp⟩, jp⟩; rcases q with ⟨⟨uq, hq⟩, jq⟩
  dsimp only at hu hj; subst hu; congr 1; ext ⟨x, hx⟩; exact hj x hx hx

private lemma univEigval_isMonotonePosNullSeq {D : Type*} [MeasurableSpace D] {ρ : Measure D}
    {H₁ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [RKHS ℝ H₁ D ℝ] (hk : IsUnivariateKernel ρ H₁) :
    IsMonotonePosNullSeq (univEigval hk) :=
  (isMonotonePosNullSeq_def _).mpr
    ⟨(isPosNullSeq_def _).mpr ⟨univEigval_pos hk, univEigval_tendsto hk⟩, univEigval_antitone hk⟩

private lemma exists_real_between_of_ennreal_lt {a b : ℝ≥0∞} (hab : a < b) :
    ∃ x : ℝ, a < ENNReal.ofReal x ∧ ENNReal.ofReal x < b := by
  obtain ⟨y, hy1, hy2⟩ := exists_between (lt_min hab
    (ENNReal.lt_add_right (ne_top_of_lt (lt_of_lt_of_le hab le_top)) one_ne_zero))
  have hy_ne : y ≠ ⊤ := ne_top_of_lt (lt_of_lt_of_le hy2 (min_le_right _ _))
  exact ⟨y.toReal, (ENNReal.ofReal_toReal hy_ne).symm ▸ hy1,
    (ENNReal.ofReal_toReal hy_ne).symm ▸ hy2.trans_le (min_le_left _ _)⟩

private lemma pos_of_lt_ofReal {a : ℝ≥0∞} {x : ℝ} (h : a < ENNReal.ofReal x) : 0 < x := by
  by_contra! hle; rw [ENNReal.ofReal_of_nonpos hle] at h; exact not_lt_of_ge zero_le h

private lemma sum_Icc_rpow_le {α : ℝ} (hα : -1 < α) (m : ℕ) :
    ∑ k ∈ Finset.Icc 1 m, (k : ℝ) ^ α ≤ (1 + 1 / (1 + α)) * (m : ℝ) ^ (1 + α) := by
  have h1α : 0 < 1 + α := by linarith
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [Real.zero_rpow h1α.ne']
  · have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hm_rpow : 1 ≤ (m : ℝ) ^ (1 + α) := Real.one_le_rpow hm_ge1 h1α.le
    by_cases hα0 : 0 ≤ α
    · calc ∑ k ∈ Finset.Icc 1 m, (k : ℝ) ^ α
        _ ≤ ∑ _k ∈ Finset.Icc 1 m, (m : ℝ) ^ α := Finset.sum_le_sum fun k hk ↦
            Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast (Finset.mem_Icc.mp hk).2) hα0
        _ = (m : ℝ) ^ (1 + α) := by
            rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
              Real.rpow_add hm_pos, Real.rpow_one]
        _ ≤ (1 + 1 / (1 + α)) * (m : ℝ) ^ (1 + α) :=
            le_mul_of_one_le_left (Real.rpow_nonneg hm_pos.le _) (by linarith [one_div_pos.mpr h1α])
    · push Not at hα0
      have hsplit : Finset.Icc 1 m = insert 1 ((Finset.Ico 1 m).image (fun k : ℕ ↦ k + 1)) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_image, Finset.mem_Ico]
        exact ⟨fun ⟨h1, hm'⟩ ↦ if hk1 : k = 1 then Or.inl hk1
          else Or.inr ⟨k - 1, ⟨by omega, by omega⟩, by omega⟩,
          by rintro (rfl | ⟨j, ⟨_, _⟩, rfl⟩) <;> omega⟩
      have hint : ∀ j ∈ Finset.Ico 1 m,
          IntervalIntegrable (fun x : ℝ ↦ x ^ α) volume (j : ℝ) ((j + 1 : ℕ) : ℝ) := fun j hj ↦
        ContinuousOn.intervalIntegrable (continuousOn_id.rpow_const fun x hx ↦ Or.inl (by
          rw [Set.uIcc_of_le (by push_cast; linarith)] at hx
          exact (lt_of_lt_of_le (by exact_mod_cast (Finset.mem_Ico.mp hj).1) hx.1).ne'))
      have hstep : ∀ j ∈ Finset.Ico 1 m,
          ((j + 1 : ℕ) : ℝ) ^ α ≤ ∫ x in (j : ℝ)..((j + 1 : ℕ) : ℝ), x ^ α := fun j hj ↦ by
        have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hj).1
        simpa using intervalIntegral.integral_mono_on (by push_cast; linarith)
          intervalIntegrable_const (hint j hj) fun x hx ↦
            Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le hj_pos hx.1) hx.2 hα0.le
      have h0_notin : (0 : ℝ) ∉ Set.uIcc ((1 : ℕ) : ℝ) (m : ℝ) := by
        rw [Set.uIcc_of_le (by simpa using hm_ge1)]; rintro ⟨h0, _⟩; norm_num at h0
      have hsum_int :
          ∑ j ∈ Finset.Ico 1 m, ∫ x in (j : ℝ)..((j + 1 : ℕ) : ℝ), x ^ α =
            ((m : ℝ) ^ (1 + α) - 1) / (1 + α) := by
        have heq : (∑ j ∈ Finset.Ico 1 m, ∫ x in (j : ℝ)..((j + 1 : ℕ) : ℝ), x ^ α) =
            ∫ x in ((1 : ℕ) : ℝ)..(m : ℝ), x ^ α := by
          simpa using intervalIntegral.sum_integral_adjacent_intervals_Ico hm
            fun j hj ↦ hint j (Finset.mem_Ico.mpr hj)
        rw [heq, integral_rpow (Or.inr ⟨hα.ne', h0_notin⟩)]
        simp only [Nat.cast_one, Real.one_rpow, show α + 1 = 1 + α by ring]
      have htail : ∑ k ∈ (Finset.Ico 1 m).image (fun k : ℕ ↦ k + 1), (k : ℝ) ^ α ≤
          (m : ℝ) ^ (1 + α) / (1 + α) := by
        rw [Finset.sum_image (fun a _ b _ h ↦ by omega)]
        exact (Finset.sum_le_sum hstep).trans
          (hsum_int ▸ div_le_div_of_nonneg_right (by linarith) h1α.le)
      rw [hsplit, Finset.sum_insert (by simp), Nat.cast_one, Real.one_rpow]
      nlinarith [add_le_add hm_rpow htail, show (1 + 1 / (1 + α)) * (m : ℝ) ^ (1 + α) =
        (m : ℝ) ^ (1 + α) + (m : ℝ) ^ (1 + α) / (1 + α) by ring]

end Helpers

/-! ### Multilevel Decomposition (`eq:opt_set_k`, `eq:opt_algo_ml`) -/

section MultilevelDecomp

variable {D : Type*} [MeasurableSpace D] {ρ : Measure D}
  {H₁ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
  [CompleteSpace H₁] [RKHS ℝ H₁ D ℝ]

/-- Level-$k$ index set $M(\varepsilon, k) = \{(\mathbf{u}, \mathbf{j}) \in
M_{\boldsymbol{\gamma}}(\varepsilon) : k \in \mathbf{u} \subseteq [k]\}$ (`eq:opt_set_k`). -/
def anovaOptLevelFinset [IsProbabilityMeasure ρ] (hk : IsUnivariateKernel ρ H₁)
    {w : ProductWeights} (hw : IsAssump2 hk w) (ε : ℝ) (hε : 0 < ε) (k : ℕ+) :
    Finset ((u : ActiveSubsets w) × (u.1 → ℕ+)) := by
  classical
  exact (anovaOptFinset hk hw ε hε).filter fun p ↦ k ∈ p.1.1 ∧ ∀ i ∈ p.1.1, i ≤ k

@[simp]
theorem mem_anovaOptLevelFinset_iff [IsProbabilityMeasure ρ] (hk : IsUnivariateKernel ρ H₁)
    {w : ProductWeights} (hw : IsAssump2 hk w) (ε : ℝ) (hε : 0 < ε) (k : ℕ+)
    (p : (u : ActiveSubsets w) × (u.1 → ℕ+)) :
    p ∈ anovaOptLevelFinset hk hw ε hε k ↔
      p ∈ anovaOptFinset hk hw ε hε ∧ k ∈ p.1.1 ∧ ∀ i ∈ p.1.1, i ≤ k := by
  classical
  simp [anovaOptLevelFinset]

theorem mem_anovaOptLevelFinset_iff_finsetMax [IsProbabilityMeasure ρ]
    (hk : IsUnivariateKernel ρ H₁) {w : ProductWeights} (hw : IsAssump2 hk w)
    (ε : ℝ) (hε : 0 < ε) (k : ℕ+) (p : (u : ActiveSubsets w) × (u.1 → ℕ+)) :
    p ∈ anovaOptLevelFinset hk hw ε hε k ↔
      p ∈ anovaOptFinset hk hw ε hε ∧ finsetMax p.1.1 = (k : ℕ) := by
  rw [mem_anovaOptLevelFinset_iff, finsetMax_eq_pnat_iff]

theorem mem_anovaOptLevelFinset_iff_prefixI [IsProbabilityMeasure ρ]
    (hk : IsUnivariateKernel ρ H₁) {w : ProductWeights} (hw : IsAssump2 hk w)
    (ε : ℝ) (hε : 0 < ε) (k : ℕ+) (p : (u : ActiveSubsets w) × (u.1 → ℕ+)) :
    p ∈ anovaOptLevelFinset hk hw ε hε k ↔
      ε ^ 2 < weightSubset w p.1.1 * prodEigval (univEigval hk) p.1.1 p.2 ∧
        k ∈ p.1.1 ∧ p.1.1 ⊆ prefixI k := by
  rw [mem_anovaOptLevelFinset_iff, mem_anovaOptFinset_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  exact ⟨fun h _ hi ↦ (mem_prefixI_iff k _).mpr (h _ hi),
    fun h _ hi ↦ (mem_prefixI_iff k _).mp (h hi)⟩

private lemma anovaOptBarSet_finite (hk : IsUnivariateKernel ρ H₁) (w : ProductWeights)
    {ε : ℝ} (hε : 0 < ε) (k : ℕ+) :
    { j : ℕ+ | ε ^ 2 < w.γ k * univEigval hk j }.Finite := by
  have htend : Tendsto (fun j : ℕ+ ↦ w.γ k * univEigval hk j) atTop (nhds 0) := by
    simpa only [mul_zero] using (univEigval_tendsto hk).const_mul (w.γ k)
  have hev : ∀ᶠ j : ℕ+ in atTop, w.γ k * univEigval hk j < ε ^ 2 := by
    filter_upwards [Metric.tendsto_nhds.mp htend (ε ^ 2) (sq_pos_of_pos hε)] with j hj
    have hnn : 0 ≤ w.γ k * univEigval hk j := mul_nonneg (w.γ_nonneg k) (univEigval_pos hk j).le
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hj
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
  refine (prefixI N).finite_toSet.subset fun j (hj : ε ^ 2 < w.γ k * univEigval hk j) ↦ ?_
  rw [Finset.mem_coe, mem_prefixI_iff]
  by_contra hnot
  linarith [hN j (not_le.mp hnot).le]

/-- Univariate level-$k$ index set $\overline{M}(\varepsilon, k) = \{ j \in \mathbb{N}^+ :
\gamma_k \lambda_j > \varepsilon^2 \}$. -/
def anovaOptBarFinset (hk : IsUnivariateKernel ρ H₁) (w : ProductWeights)
    (ε : ℝ) (hε : 0 < ε) (k : ℕ+) : Finset ℕ+ :=
  (anovaOptBarSet_finite hk w hε k).toFinset

@[simp]
theorem mem_anovaOptBarFinset_iff (hk : IsUnivariateKernel ρ H₁) (w : ProductWeights)
    (ε : ℝ) (hε : 0 < ε) (k j : ℕ+) :
    j ∈ anovaOptBarFinset hk w ε hε k ↔ ε ^ 2 < w.γ k * univEigval hk j := by
  simp [anovaOptBarFinset]

theorem card_anovaOptBar_le_level [IsProbabilityMeasure ρ] (hk : IsUnivariateKernel ρ H₁)
    {w : ProductWeights} (hw_pos : ∀ j : ℕ+, 0 < w.γ j) (hw : IsAssump2 hk w)
    {ε : ℝ} (hε : 0 < ε) (k : ℕ+) :
    (anovaOptBarFinset hk w ε hε k).card ≤ (anovaOptLevelFinset hk hw ε hε k).card := by
  let u : ActiveSubsets w := ⟨{k}, by simp [hw_pos k]⟩
  let f : anovaOptBarFinset hk w ε hε k → anovaOptLevelFinset hk hw ε hε k := fun j ↦
    ⟨⟨u, fun _ ↦ j.1⟩, (mem_anovaOptLevelFinset_iff hk hw ε hε k _).mpr ⟨by
      rw [mem_anovaOptFinset_iff]
      simpa [u, weightSubset_singleton, prodEigval_def] using
        (mem_anovaOptBarFinset_iff hk w ε hε k j.1).mp j.2,
      Finset.mem_singleton_self k, fun i hi ↦ (Finset.mem_singleton.mp hi).le⟩⟩
  have hinj : Function.Injective f := fun j₁ j₂ h ↦
    Subtype.ext (congrFun (eq_of_heq (Sigma.ext_iff.mp (congrArg Subtype.val h)).2)
      ⟨k, Finset.mem_singleton_self k⟩)
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f hinj

/-- Maximum active level $m_\varepsilon = \max \{ \max \mathbf{u} : (\mathbf{u}, \mathbf{j}) \in
M_{\boldsymbol{\gamma}}(\varepsilon) \}$ (`eq:opt_algo_ml`), with $m_\varepsilon = 0$ if
only $\mathbf{u} = \emptyset$ is active or $M_{\boldsymbol{\gamma}}(\varepsilon) = \emptyset$. -/
def maxOptLevel [IsProbabilityMeasure ρ] (hk : IsUnivariateKernel ρ H₁)
    {w : ProductWeights} (hw : IsAssump2 hk w) (ε : ℝ) (hε : 0 < ε) : ℕ :=
  (anovaOptFinset hk hw ε hε).sup fun p ↦ finsetMax p.1.1

theorem finsetMax_le_maxOptLevel [IsProbabilityMeasure ρ] (hk : IsUnivariateKernel ρ H₁)
    {w : ProductWeights} (hw : IsAssump2 hk w) {ε : ℝ} (hε : 0 < ε)
    {p : (u : ActiveSubsets w) × (u.1 → ℕ+)} (hp : p ∈ anovaOptFinset hk hw ε hε) :
    finsetMax p.1.1 ≤ maxOptLevel hk hw ε hε :=
  Finset.le_sup (f := fun q : (u : ActiveSubsets w) × (u.1 → ℕ+) ↦ finsetMax q.1.1) hp

theorem one_le_maxOptLevel_of_lt [IsProbabilityMeasure ρ] (hk : IsUnivariateKernel ρ H₁)
    {w : ProductWeights} (hw : IsAssump2 hk w) (hw1 : 0 < w.γ 1) {ε : ℝ} (hε : 0 < ε)
    (h1 : ε ^ 2 < w.γ 1 * univEigval hk 1) : 1 ≤ maxOptLevel hk hw ε hε := by
  let p₁ : (u : ActiveSubsets w) × (u.1 → ℕ+) := ⟨⟨{1}, by simp [hw1]⟩, fun _ ↦ 1⟩
  have hp₁ : p₁ ∈ anovaOptFinset hk hw ε hε := by
    rw [mem_anovaOptFinset_iff]; simpa [p₁, weightSubset_singleton, prodEigval_def] using h1
  simpa [p₁, finsetMax_singleton] using finsetMax_le_maxOptLevel hk hw hε hp₁

/-- Exact multilevel decomposition of the NSS cost of $\mathcal{A}_{\mathrm{opt}}$
(`eq:opt_algo_ml`), accounting for the $\mathbf{u} = \emptyset$ term of cost $\$(0)$ when
$\varepsilon < 1$. -/
theorem anovaOptLinAlgo_cost_eq_sum_levels [IsProbabilityMeasure ρ]
    (hk : IsUnivariateKernel ρ H₁) {w : ProductWeights} (hw : IsAssump2 hk w)
    (hx₀ : Nonempty (DomainX H₁ w)) (cost : ℕ → ℝ) {ε : ℝ} (hε : 0 < ε) :
    nssCost cost (anovaOptLinAlgo hk hw hx₀ ε hε) =
      (if ε < 1 then cost 0 else 0) +
        ∑ k ∈ Finset.Icc 1 (maxOptLevel hk hw ε hε),
          ((anovaOptLevelFinset hk hw ε hε k.toPNat').card : ℝ) * cost k := by
  classical
  let M := anovaOptFinset hk hw ε hε
  rw [anovaOptLinAlgo_cost hk hw hx₀ cost hε,
    ← Finset.sum_filter_add_sum_filter_not M (fun p ↦ finsetMax p.1.1 = 0)]
  congr 1
  · let p₀ : (u : ActiveSubsets w) × (u.1 → ℕ+) :=
      ⟨emptyActive w, fun i ↦ (Finset.notMem_empty i.1 (emptyActive_val w ▸ i.2)).elim⟩
    have hp₀_mem : p₀ ∈ M ↔ ε < 1 := by
      rw [mem_anovaOptFinset_iff, prodEigval_eq_one_of_empty (emptyActive_val w), emptyActive_val,
        weightSubset_empty, mul_one]
      exact ⟨fun h ↦ by nlinarith [sq_nonneg (ε - 1)], fun h ↦ pow_lt_one₀ hε.le h two_ne_zero⟩
    have hM₀_eq : ∀ p ∈ M.filter (fun q ↦ finsetMax q.1.1 = 0), p = p₀ := fun p hp ↦ by
      have hu : p.1.1 = ∅ := (finsetMax_eq_zero_iff p.1.1).mp (Finset.mem_filter.mp hp).2
      exact sigma_active_ext (hu.trans (emptyActive_val w).symm) fun x hx _ ↦
        (Finset.notMem_empty x (hu ▸ hx)).elim
    by_cases hε1 : ε < 1
    · have hM₀ : M.filter (fun p ↦ finsetMax p.1.1 = 0) = {p₀} :=
        Finset.eq_singleton_iff_unique_mem.mpr
          ⟨Finset.mem_filter.mpr ⟨hp₀_mem.mpr hε1, by simp [p₀]⟩, hM₀_eq⟩
      simp [hε1, hM₀, p₀]
    · have hM₀ : M.filter (fun p ↦ finsetMax p.1.1 = 0) = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
        fun p hp ↦ hε1 (hp₀_mem.mp (hM₀_eq p hp ▸ (Finset.mem_filter.mp hp).1))
      simp [hε1, hM₀]
  · let Mpos := M.filter (fun p ↦ finsetMax p.1.1 ≠ 0)
    have hmaps : ∀ p ∈ Mpos, finsetMax p.1.1 ∈ Finset.Icc 1 (maxOptLevel hk hw ε hε) :=
      fun p hp ↦ Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero (Finset.mem_filter.mp hp).2,
        finsetMax_le_maxOptLevel hk hw hε (Finset.mem_filter.mp hp).1⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps fun p ↦ cost (finsetMax p.1.1)]
    refine Finset.sum_congr rfl fun k hk_mem ↦ ?_
    have hk0 : 0 < k := (Finset.mem_Icc.mp hk_mem).1
    have hcoe : (k.toPNat' : ℕ) = k := toPNat'_val hk0
    have hfilt : Mpos.filter (fun p ↦ finsetMax p.1.1 = k) =
        anovaOptLevelFinset hk hw ε hε k.toPNat' := by
      ext p; rw [Finset.mem_filter, Finset.mem_filter, mem_anovaOptLevelFinset_iff_finsetMax, hcoe]
      exact ⟨fun ⟨h, hm⟩ ↦ ⟨h.1, hm⟩, fun ⟨h, hm⟩ ↦ ⟨⟨h, hm ▸ hk0.ne'⟩, hm⟩⟩
    rw [hfilt, Finset.sum_congr rfl fun p hp ↦ by
      rw [((mem_anovaOptLevelFinset_iff_finsetMax hk hw ε hε k.toPNat' p).mp hp).2, hcoe],
      Finset.sum_const, nsmul_eq_mul]

/-- Lower bound dropping the $\mathbf{u} = \emptyset$ term when $0 \le \$(0)$. -/
theorem anovaOptLinAlgo_cost_ge_sum_levels [IsProbabilityMeasure ρ]
    (hk : IsUnivariateKernel ρ H₁) {w : ProductWeights} (hw : IsAssump2 hk w)
    (hx₀ : Nonempty (DomainX H₁ w)) {cost : ℕ → ℝ} (hcost0 : 0 ≤ cost 0)
    {ε : ℝ} (hε : 0 < ε) :
    (∑ k ∈ Finset.Icc 1 (maxOptLevel hk hw ε hε),
        ((anovaOptLevelFinset hk hw ε hε k.toPNat').card : ℝ) * cost k) ≤
      nssCost cost (anovaOptLinAlgo hk hw hx₀ ε hε) := by
  rw [anovaOptLinAlgo_cost_eq_sum_levels hk hw hx₀ cost hε]
  have hnonneg : 0 ≤ (if ε < 1 then cost 0 else 0) := by split_ifs <;> [exact hcost0; exact le_rfl]
  linarith

end MultilevelDecomp

/-! ### Bounds on Maximum Active Level $m_\varepsilon$ (`lem:m_eps_UL`) -/

section MaxOptLevelBounds

variable {D : Type*} [MeasurableSpace D] {ρ : Measure D}
  {H₁ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
  [CompleteSpace H₁] [RKHS ℝ H₁ D ℝ]

/-- Lemma `lem:m_eps_UL` (lower bound, shifted by $+1$ valid for all $\varepsilon > 0$):
$c_1 \varepsilon^{-2/p_1} \le m_\varepsilon + 1$ for every
$p_1 > d_{\boldsymbol{\gamma}}^{\mathrm{up}}$. -/
theorem maxOptLevel_add_one_ge [IsProbabilityMeasure ρ] (hk : IsUnivariateKernel ρ H₁)
    {w : ProductWeights} (hw_pos : ∀ j : ℕ+, 0 < w.γ j) (hw : IsAssump2 hk w) {p₁ : ℝ}
    (hp₁ : upperDecayRate w.γ < ENNReal.ofReal p₁) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ ε : ℝ, ∀ hε : 0 < ε,
      c₁ * ε ^ (-2 / p₁) ≤ (maxOptLevel hk hw ε hε : ℝ) + 1 := by
  have hp₁_pos : 0 < p₁ := pos_of_lt_ofReal hp₁
  have hlam1 : 0 < univEigval hk 1 := univEigval_pos hk 1
  obtain ⟨c_γ, hc_γ, hge_γ⟩ := (asympGe_def _ _).mp (asympGe_of_upperDecayRate_lt w.γ_nonneg hp₁)
  refine ⟨(c_γ * univEigval hk 1) ^ (1 / p₁), Real.rpow_pos_of_pos (mul_pos hc_γ hlam1) _,
    fun ε hε ↦ ?_⟩
  let m₁ : ℕ+ := (maxOptLevel hk hw ε hε).succPNat
  let p : (u : ActiveSubsets w) × (u.1 → ℕ+) := ⟨⟨{m₁}, by simp [hw_pos m₁]⟩, fun _ ↦ 1⟩
  have hp_not : p ∉ anovaOptFinset hk hw ε hε := fun hp_mem ↦ by
    have hle := finsetMax_le_maxOptLevel hk hw hε hp_mem
    have heq : finsetMax p.1.1 = maxOptLevel hk hw ε hε + 1 := by
      dsimp only [p]; rw [finsetMax_singleton]; exact Nat.succPNat_coe _
    omega
  rw [mem_anovaOptFinset_iff, not_lt] at hp_not
  have hle_eps : w.γ m₁ * univEigval hk 1 ≤ ε ^ 2 := by
    simpa [p, weightSubset_singleton, prodEigval_def] using hp_not
  have hpow_le : c_γ * univEigval hk 1 * ((m₁ : ℝ)) ^ (-p₁) ≤ ε ^ 2 :=
    ((by ring : c_γ * univEigval hk 1 * (m₁ : ℝ) ^ (-p₁) =
        c_γ * (m₁ : ℝ) ^ (-p₁) * univEigval hk 1) ▸
      mul_le_mul_of_nonneg_right (hge_γ m₁) hlam1.le).trans hle_eps
  have hbound := rpow_le_of_mul_rpow_neg_le (by exact_mod_cast m₁.pos) (mul_pos hc_γ hlam1)
    (sq_pos_of_pos hε) hp₁_pos hpow_le
  rw [div_sq_rpow_eq (mul_pos hc_γ hlam1).le hε] at hbound
  simpa [m₁, Nat.succPNat_coe] using hbound

/-- Lemma `lem:m_eps_UL` (lower bound for small $\varepsilon$):
$m_\varepsilon \gtrsim \varepsilon^{-2/p_1}$ for all $\varepsilon \in (0, \varepsilon_0)$ and
every $p_1 > d_{\boldsymbol{\gamma}}^{\mathrm{up}}$. -/
theorem maxOptLevel_lower_bound [IsProbabilityMeasure ρ] (hk : IsUnivariateKernel ρ H₁)
    {w : ProductWeights} (hw_pos : ∀ j : ℕ+, 0 < w.γ j) (hw : IsAssump2 hk w) {p₁ : ℝ}
    (hp₁ : upperDecayRate w.γ < ENNReal.ofReal p₁) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ ε : ℝ, ∀ hε : 0 < ε, ε < ε₀ →
      c₁ * ε ^ (-2 / p₁) ≤ (maxOptLevel hk hw ε hε : ℝ) := by
  obtain ⟨c₁, hc₁, hge⟩ := maxOptLevel_add_one_ge hk hw_pos hw hp₁
  refine ⟨Real.sqrt (w.γ 1 * univEigval hk 1),
    Real.sqrt_pos.mpr (mul_pos (hw_pos 1) (univEigval_pos hk 1)), c₁ / 2, half_pos hc₁,
    fun ε hε hlt ↦ ?_⟩
  have hsq : ε ^ 2 < w.γ 1 * univEigval hk 1 := by
    have h1 := pow_lt_pow_left₀ hlt hε.le two_ne_zero
    rwa [Real.sq_sqrt (mul_nonneg (w.γ_nonneg 1) (univEigval_pos hk 1).le)] at h1
  have hm_real : (1 : ℝ) ≤ (maxOptLevel hk hw ε hε : ℝ) := by
    exact_mod_cast one_le_maxOptLevel_of_lt hk hw (hw_pos 1) hε hsq
  linarith [hge ε hε]

/-- Lemma `lem:m_eps_UL` (upper bound):
$m_\varepsilon \le c_2 \varepsilon^{-2/p_2}$ for all $\varepsilon > 0$ and every
$p_2 \in (0, d_{\boldsymbol{\gamma}}^{\mathrm{low}})$. -/
theorem maxOptLevel_upper_bound [IsProbabilityMeasure ρ] (hk : IsUnivariateKernel ρ H₁)
    {w : ProductWeights} (hw_mono : IsMonotonePosNullSeq w.γ) (hw : IsAssump2 hk w) {p₂ : ℝ}
    (hp₂_pos : 0 < p₂) (hp₂ : ENNReal.ofReal p₂ < lowerDecayRate w.γ) :
    ∃ c₂ : ℝ, 0 < c₂ ∧ ∀ ε : ℝ, ∀ hε : 0 < ε,
      (maxOptLevel hk hw ε hε : ℝ) ≤ c₂ * ε ^ (-2 / p₂) := by
  have hlam1 : 0 < univEigval hk 1 := univEigval_pos hk 1
  obtain ⟨c_γ, hc_γ, hle_γ⟩ := (asympLe_def _ _).mp (asympLe_of_lt_lowerDecayRate hw_mono hp₂)
  have hbdd := bddAbove_weightSubset_rpow_mul w hw_mono.tendsto zero_lt_one hlam1.le
  let M₀ : ℝ := sSup (Set.range fun u : ActiveSubsets w ↦
    weightSubset w u.1 ^ (1 : ℝ) * univEigval hk 1 ^ u.1.card)
  have hM₀_ge1 : 1 ≤ M₀ :=
    (by simp : (1 : ℝ) = weightSubset w (emptyActive w).1 ^ (1 : ℝ) *
      univEigval hk 1 ^ (emptyActive w).1.card) ▸ le_csSup hbdd ⟨emptyActive w, rfl⟩
  let c₂ : ℝ := (c_γ * univEigval hk 1 * M₀) ^ (1 / p₂)
  have hc₂_pos : 0 < c₂ :=
    Real.rpow_pos_of_pos (mul_pos (mul_pos hc_γ hlam1) (zero_lt_one.trans_le hM₀_ge1)) _
  refine ⟨c₂, hc₂_pos, fun ε hε ↦ ?_⟩
  by_cases hm0 : maxOptLevel hk hw ε hε = 0
  · rw [hm0, Nat.cast_zero]; exact mul_nonneg hc₂_pos.le (Real.rpow_nonneg hε.le _)
  · have hm_pos : 0 < maxOptLevel hk hw ε hε := Nat.pos_of_ne_zero hm0
    have hne : (anovaOptFinset hk hw ε hε).Nonempty := by
      by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
      exact hm0 (by simp [maxOptLevel, hempty])
    obtain ⟨p, hp_mem, hp_sup⟩ :=
      Finset.exists_mem_eq_sup (anovaOptFinset hk hw ε hε) hne fun q ↦ finsetMax q.1.1
    change maxOptLevel hk hw ε hε = finsetMax p.1.1 at hp_sup
    let m₀ : ℕ+ := (maxOptLevel hk hw ε hε).toPNat'
    have hm₀_coe : (m₀ : ℕ) = maxOptLevel hk hw ε hε := toPNat'_val hm_pos
    have hm₀_mem : m₀ ∈ p.1.1 :=
      ((finsetMax_eq_pnat_iff p.1.1 m₀).mp (hm₀_coe ▸ hp_sup.symm)).1
    let v : ActiveSubsets w := ⟨p.1.1.erase m₀, active_subset_pos (Finset.erase_subset m₀ p.1.1)⟩
    have hw_split : weightSubset w p.1.1 = w.γ m₀ * weightSubset w v.1 := by
      simpa only [v, weightSubset_def] using (Finset.mul_prod_erase p.1.1 w.γ hm₀_mem).symm
    have heig_le : prodEigval (univEigval hk) p.1.1 p.2 ≤
        univEigval hk 1 * univEigval hk 1 ^ v.1.card := by
      have h1 := prodEigval_le_pow hk p.1.1 p.2
      rwa [← Finset.card_erase_add_one hm₀_mem, pow_succ'] at h1
    have hv_le : weightSubset w v.1 * univEigval hk 1 ^ v.1.card ≤ M₀ := by
      dsimp only [M₀]; simpa only [Real.rpow_one] using le_csSup hbdd ⟨v, rfl⟩
    have hm₀_lt : ε ^ 2 < (c_γ * univEigval hk 1 * M₀) * (m₀ : ℝ) ^ (-p₂) := calc
      ε ^ 2 < weightSubset w p.1.1 * prodEigval (univEigval hk) p.1.1 p.2 :=
          (mem_anovaOptFinset_iff hk hw ε hε p).mp hp_mem
      _ ≤ (w.γ m₀ * weightSubset w v.1) * (univEigval hk 1 * univEigval hk 1 ^ v.1.card) := by
          rw [hw_split]; exact mul_le_mul_of_nonneg_left heig_le
            (mul_nonneg (w.γ_nonneg m₀) (weightSubset_nonneg w v.1))
      _ = (w.γ m₀ * univEigval hk 1) * (weightSubset w v.1 * univEigval hk 1 ^ v.1.card) := by ring
      _ ≤ (c_γ * (m₀ : ℝ) ^ (-p₂) * univEigval hk 1) * M₀ := mul_le_mul
          (mul_le_mul_of_nonneg_right (hle_γ m₀) hlam1.le) hv_le
          (mul_nonneg (weightSubset_nonneg w v.1) (pow_nonneg hlam1.le _)) (by positivity)
      _ = (c_γ * univEigval hk 1 * M₀) * (m₀ : ℝ) ^ (-p₂) := by ring
    have hbound := rpow_lt_of_lt_mul_rpow_neg (by exact_mod_cast m₀.pos) (sq_pos_of_pos hε)
      hp₂_pos hm₀_lt
    rw [div_sq_rpow_eq (mul_pos (mul_pos hc_γ hlam1) (zero_lt_one.trans_le hM₀_ge1)).le hε]
      at hbound
    exact hm₀_coe ▸ hbound.le

end MaxOptLevelBounds

/-! ### Prefix Product-Weight Sums (`eq:prodWt`) -/

section PrefixProductWeights

private lemma sum_powerset_filter_mem {s : Finset ℕ+} {a : ℕ+} (ha : a ∈ s)
    (f : Finset ℕ+ → ℝ) :
    ∑ u ∈ s.powerset.filter (a ∈ ·), f u = ∑ v ∈ (s.erase a).powerset, f (insert a v) := by
  classical
  refine (Finset.sum_bij (i := fun v _ ↦ insert a v) ?_ ?_ ?_ fun _ _ ↦ rfl).symm
  · intro v hv; rw [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨Finset.insert_subset ha ((Finset.mem_powerset.mp hv).trans (Finset.erase_subset _ _)),
      Finset.mem_insert_self a v⟩
  · intro v₁ hv₁ v₂ hv₂ heq
    have h1 : a ∉ v₁ := fun h ↦ (Finset.mem_erase.mp (Finset.mem_powerset.mp hv₁ h)).1 rfl
    have h2 : a ∉ v₂ := fun h ↦ (Finset.mem_erase.mp (Finset.mem_powerset.mp hv₂ h)).1 rfl
    simpa [Finset.erase_insert h1, Finset.erase_insert h2] using
      congrArg (fun t : Finset ℕ+ ↦ t.erase a) heq
  · intro u hu; rw [Finset.mem_filter, Finset.mem_powerset] at hu
    exact ⟨u.erase a, Finset.mem_powerset.mpr fun j hj ↦
      Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hj).1, hu.1 (Finset.mem_erase.mp hj).2⟩,
      Finset.insert_erase hu.2⟩

/-- Equation `eq:prodWt` (indexed with $C^{|\mathbf{u}|-1}$): for $0 < \tau <
d_{\boldsymbol{\gamma}}^{\mathrm{low}}$ and $C \ge 0$, the prefix sum $\sum_{k \in \mathbf{u}
\subseteq [k]} \gamma_{\mathbf{u}}^{1/\tau} C^{|\mathbf{u}|-1}$ is sandwiched between
$\gamma_k^{1/\tau}$ and $\exp(C \sum_j \gamma_j^{1/\tau}) \gamma_k^{1/\tau}$. -/
theorem sum_weightSubset_pow_prefix_bounds (w : ProductWeights) {τ C : ℝ} (hτ : 0 < τ)
    (hlt : ENNReal.ofReal τ < lowerDecayRate w.γ) (hC : 0 ≤ C) (k : ℕ+) :
    w.γ k ^ (1 / τ) ≤
        (∑ u ∈ (prefixI k).powerset.filter (k ∈ ·),
          weightSubset w u ^ (1 / τ) * C ^ (u.card - 1)) ∧
      (∑ u ∈ (prefixI k).powerset.filter (k ∈ ·),
          weightSubset w u ^ (1 / τ) * C ^ (u.card - 1)) ≤
        Real.exp (C * ∑' j : ℕ+, w.γ j ^ (1 / τ)) * w.γ k ^ (1 / τ) := by
  classical
  have hsum := summable_rpow_inv_of_lt_lowerDecayRate w.γ_nonneg hτ hlt
  have hterm : ∀ v ∈ ((prefixI k).erase k).powerset,
      weightSubset w (insert k v) ^ (1 / τ) * C ^ ((insert k v).card - 1) =
        w.γ k ^ (1 / τ) * ∏ j ∈ v, (C * w.γ j ^ (1 / τ)) := fun v hv ↦ by
    have hnot : k ∉ v := fun h ↦ (Finset.mem_erase.mp (Finset.mem_powerset.mp hv h)).1 rfl
    rw [weightSubset_def, Finset.prod_insert hnot, Finset.card_insert_of_notMem hnot,
      Nat.add_sub_cancel, Real.mul_rpow (w.γ_nonneg k) (Finset.prod_nonneg fun _ _ ↦ w.γ_nonneg _),
      finset_prod_rpow_of_nonneg v (fun _ _ ↦ w.γ_nonneg _) (1 / τ), mul_assoc,
      ← Finset.prod_const, ← Finset.prod_mul_distrib]
    exact congrArg _ (Finset.prod_congr rfl fun j _ ↦ mul_comm _ _)
  rw [sum_powerset_filter_mem ((mem_prefixI_iff k k).mpr le_rfl),
    Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← Finset.prod_one_add]
  have hprod_ge1 : 1 ≤ ∏ j ∈ (prefixI k).erase k, (1 + C * w.γ j ^ (1 / τ)) :=
    Finset.one_le_prod₀ fun j _ ↦ by
      linarith [mul_nonneg hC (Real.rpow_nonneg (w.γ_nonneg j) (1 / τ))]
  have hprod_le : ∏ j ∈ (prefixI k).erase k, (1 + C * w.γ j ^ (1 / τ)) ≤
      Real.exp (C * ∑' j : ℕ+, w.γ j ^ (1 / τ)) := by
    refine (Real.prod_one_add_le_exp_sum _ fun j ↦
      mul_nonneg hC (Real.rpow_nonneg (w.γ_nonneg j) _)).trans (Real.exp_le_exp.mpr ?_)
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left
      (hsum.sum_le_tsum _ fun j _ ↦ Real.rpow_nonneg (w.γ_nonneg j) _) hC
  have hγ_nn : 0 ≤ w.γ k ^ (1 / τ) := Real.rpow_nonneg (w.γ_nonneg k) _
  exact ⟨by simpa only [mul_one] using mul_le_mul_of_nonneg_left hprod_ge1 hγ_nn,
    (mul_le_mul_of_nonneg_left hprod_le hγ_nn).trans_eq (mul_comm _ _)⟩

/-- Equation `eq:prodWt` in literal $C^{|\mathbf{u}|}$ form: for $0 < \tau <
d_{\boldsymbol{\gamma}}^{\mathrm{low}}$ and $C > 0$, $\sum_{k \in \mathbf{u} \subseteq [k]}
\gamma_{\mathbf{u}}^{1/\tau} C^{|\mathbf{u}|} \asymp \gamma_k^{1/\tau}$. -/
theorem sum_weightSubset_pow_prefix_asymp (w : ProductWeights) {τ C : ℝ} (hτ : 0 < τ)
    (hlt : ENNReal.ofReal τ < lowerDecayRate w.γ) (hC : 0 < C) :
    ∃ K₁ K₂ : ℝ, 0 < K₁ ∧ 0 < K₂ ∧ ∀ k : ℕ+,
      K₁ * w.γ k ^ (1 / τ) ≤
          (∑ u ∈ (prefixI k).powerset.filter (k ∈ ·),
            weightSubset w u ^ (1 / τ) * C ^ u.card) ∧
        (∑ u ∈ (prefixI k).powerset.filter (k ∈ ·),
            weightSubset w u ^ (1 / τ) * C ^ u.card) ≤
          K₂ * w.γ k ^ (1 / τ) := by
  refine ⟨C, C * Real.exp (C * ∑' j : ℕ+, w.γ j ^ (1 / τ)), hC,
    mul_pos hC (Real.exp_pos _), fun k ↦ ?_⟩
  have hsum_eq :
      ∑ u ∈ (prefixI k).powerset.filter (k ∈ ·), weightSubset w u ^ (1 / τ) * C ^ u.card =
        C * ∑ u ∈ (prefixI k).powerset.filter (k ∈ ·),
          weightSubset w u ^ (1 / τ) * C ^ (u.card - 1) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u hu ↦ ?_
    have h1 : 1 ≤ u.card := Finset.card_pos.mpr ⟨k, (Finset.mem_filter.mp hu).2⟩
    rw [show C ^ u.card = C ^ (u.card - 1) * C by
      conv_lhs => rw [← Nat.sub_add_cancel h1, pow_succ]]; ring
  obtain ⟨hlo, hhi⟩ := sum_weightSubset_pow_prefix_bounds w hτ hlt hC.le k
  rw [hsum_eq]
  exact ⟨mul_le_mul_of_nonneg_left hlo hC.le,
    (mul_le_mul_of_nonneg_left hhi hC.le).trans_eq (by ring)⟩

end PrefixProductWeights

/-! ### Level Cardinality Recurrence and Upper Bounds (`lem:M_eps_k`) -/

section LevelCardinalities

variable {D : Type*} [MeasurableSpace D] {ρ : Measure D}
  {H₁ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
  [CompleteSpace H₁] [RKHS ℝ H₁ D ℝ]

private lemma prodEigval_erase_pnat (f : ℕ+ → ℝ) {u : Finset ℕ+} {k : ℕ+} (hk : k ∈ u)
    (p : u → ℕ+) :
    prodEigval f u p = f (p ⟨k, hk⟩) *
      prodEigval f (u.erase k) fun i ↦ p ⟨i.1, Finset.erase_subset k u i.2⟩ := by
  rw [prodEigval_def, prodEigval_def,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ⟨k, hk⟩)]
  congr 1
  refine Finset.prod_bij (fun i hi ↦ (⟨i.1, Finset.mem_erase.mpr
      ⟨fun h ↦ (Finset.mem_erase.mp hi).1 (Subtype.ext h), i.2⟩⟩ : u.erase k))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ Subtype.ext (congrArg (fun z : u.erase k ↦ z.1) h))
    (fun b _ ↦ ⟨⟨b.1, Finset.erase_subset k u b.2⟩, Finset.mem_erase.mpr
      ⟨fun h ↦ (Finset.mem_erase.mp b.2).1 (congrArg Subtype.val h), Finset.mem_univ _⟩, rfl⟩)
    fun _ _ ↦ rfl

private lemma prodEigval_insert_pnat (f : ℕ+ → ℝ) {v : Finset ℕ+} {k : ℕ+} (hk : k ∉ v)
    (j : ℕ+) (q : v → ℕ+) :
    prodEigval f (insert k v) (fun i ↦
        if hi : i.1 = k then j else q ⟨i.1, (Finset.mem_insert.mp i.2).resolve_left hi⟩) =
      f j * prodEigval f v q := by
  rw [prodEigval_def, prodEigval_def, ← Finset.mul_prod_erase Finset.univ _
    (Finset.mem_univ (⟨k, Finset.mem_insert_self k v⟩ : ↥(insert k v)))]
  congr 1
  · simp
  · refine Finset.prod_bij (fun i hi ↦ (⟨i.1, (Finset.mem_insert.mp i.2).resolve_left
        fun h ↦ (Finset.mem_erase.mp hi).1 (Subtype.ext h)⟩ : v))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Subtype.ext (congrArg (fun z : v ↦ z.1) h))
      (fun b _ ↦ ⟨⟨b.1, Finset.mem_insert_of_mem b.2⟩, Finset.mem_erase.mpr
        ⟨fun h ↦ hk (by cases h; exact b.2), Finset.mem_univ _⟩, rfl⟩)
      fun i hi ↦ by
        have hne : i.1 ≠ k := fun h ↦ (Finset.mem_erase.mp hi).1 (Subtype.ext h)
        simp [hne]

private def anovaOptLevelSuccTo [IsProbabilityMeasure ρ] (hk : IsUnivariateKernel ρ H₁)
    {w : ProductWeights} (hw_pos : ∀ j : ℕ+, 0 < w.γ j) (hw : IsAssump2 hk w)
    {ε : ℝ} (hε : 0 < ε) (k : ℕ+)
    (x : { p // p ∈ anovaOptLevelFinset hk hw ε hε (k + 1) }) :
    { j // j ∈ anovaOptBarFinset hk w ε hε (k + 1) } ⊕
      ((ℓ : { ℓ : ℕ+ // ℓ ≤ k }) × (j : ℕ+) ×
        { q // q ∈ anovaOptLevelFinset hk hw
          (ε / Real.sqrt (w.γ (k + 1) * univEigval hk j))
          (div_pos hε (Real.sqrt_pos.mpr (mul_pos (hw_pos (k + 1)) (univEigval_pos hk j))))
          ℓ.1 }) := by
  classical
  rcases x with ⟨p, hp⟩
  have hp_spec := (mem_anovaOptLevelFinset_iff hk hw ε hε (k + 1) p).mp hp
  have hp_M := (mem_anovaOptFinset_iff hk hw ε hε p).mp hp_spec.1
  have hk_mem := hp_spec.2.1
  let j : ℕ+ := p.2 ⟨k + 1, hk_mem⟩
  let v : Finset ℕ+ := p.1.1.erase (k + 1)
  by_cases hv : v = ∅
  · exact Sum.inl ⟨j, (mem_anovaOptBarFinset_iff hk w ε hε (k + 1) j).mpr (by
      have heig := prodEigval_erase_pnat (univEigval hk) hk_mem p.2
      have hve := prodEigval_eq_one_of_empty (f := univEigval hk) hv
        (fun i ↦ p.2 ⟨i.1, Finset.erase_subset (k + 1) p.1.1 i.2⟩)
      rw [heig, hve, mul_one, weightSubset_def, ← Finset.mul_prod_erase _ w.γ hk_mem,
        show p.1.1.erase (k + 1) = v from rfl, hv, Finset.prod_empty, mul_one] at hp_M
      exact hp_M)⟩
  · have hv_ne : v.Nonempty := Finset.nonempty_iff_ne_empty.mpr hv
    let ℓ : { ℓ : ℕ+ // ℓ ≤ k } :=
      ⟨⟨finsetMax v, by obtain ⟨a, ha⟩ := hv_ne; exact lt_of_lt_of_le a.pos (le_finsetMax ha)⟩, by
        have hlt : finsetMax v < (k : ℕ) + 1 := (finsetMax_lt_iff (Nat.succ_pos k)).mpr fun i hi ↦
          lt_of_le_of_ne (hp_spec.2.2 i (Finset.erase_subset _ _ hi))
            (Subtype.coe_injective.ne (Finset.mem_erase.mp hi).1)
        change finsetMax v ≤ (k : ℕ); omega⟩
    let q : (u : ActiveSubsets w) × (u.1 → ℕ+) :=
      ⟨⟨v, active_subset_pos (Finset.erase_subset (k + 1) p.1.1)⟩,
        fun i ↦ p.2 ⟨i.1, Finset.erase_subset (k + 1) p.1.1 i.2⟩⟩
    let hpos := mul_pos (hw_pos (k + 1)) (univEigval_pos hk j)
    let δ := ε / Real.sqrt (w.γ (k + 1) * univEigval hk j)
    let hδ := div_pos hε (Real.sqrt_pos.mpr hpos)
    exact Sum.inr ⟨ℓ, j, ⟨q, (mem_anovaOptLevelFinset_iff_finsetMax hk hw δ hδ ℓ.1 q).mpr ⟨by
      rw [mem_anovaOptFinset_iff]
      have hw_sp : weightSubset w p.1.1 = w.γ (k + 1) * weightSubset w v := by
        simpa only [v, weightSubset_def] using (Finset.mul_prod_erase p.1.1 w.γ hk_mem).symm
      change δ ^ 2 < weightSubset w v * prodEigval (univEigval hk) v q.2
      rw [show δ ^ 2 = ε ^ 2 / (w.γ (k + 1) * univEigval hk j) by
        dsimp only [δ]; rw [div_pow, Real.sq_sqrt hpos.le], div_lt_iff₀' hpos]
      calc ε ^ 2 < weightSubset w p.1.1 * prodEigval (univEigval hk) p.1.1 p.2 := hp_M
        _ = (w.γ (k + 1) * univEigval hk j) *
              (weightSubset w v * prodEigval (univEigval hk) v q.2) := by
            rw [hw_sp, prodEigval_erase_pnat (univEigval hk) hk_mem p.2]; ring, rfl⟩⟩⟩

private def anovaOptLevelSuccInv [IsProbabilityMeasure ρ] (hk : IsUnivariateKernel ρ H₁)
    {w : ProductWeights} (hw_pos : ∀ j : ℕ+, 0 < w.γ j) (hw : IsAssump2 hk w)
    {ε : ℝ} (hε : 0 < ε) (k : ℕ+)
    (x : { j // j ∈ anovaOptBarFinset hk w ε hε (k + 1) } ⊕
      ((ℓ : { ℓ : ℕ+ // ℓ ≤ k }) × (j : ℕ+) ×
        { q // q ∈ anovaOptLevelFinset hk hw
          (ε / Real.sqrt (w.γ (k + 1) * univEigval hk j))
          (div_pos hε (Real.sqrt_pos.mpr (mul_pos (hw_pos (k + 1)) (univEigval_pos hk j))))
          ℓ.1 })) :
    { p // p ∈ anovaOptLevelFinset hk hw ε hε (k + 1) } :=
  match x with
  | Sum.inl ⟨j, hj⟩ =>
    ⟨⟨⟨{k + 1}, by simp [hw_pos (k + 1)]⟩, fun _ ↦ j⟩,
      (mem_anovaOptLevelFinset_iff hk hw ε hε (k + 1) _).mpr ⟨by
        rw [mem_anovaOptFinset_iff]
        simpa [weightSubset_singleton, prodEigval_def] using
          (mem_anovaOptBarFinset_iff hk w ε hε (k + 1) j).mp hj,
        Finset.mem_singleton_self _, fun i hi ↦ (Finset.mem_singleton.mp hi).le⟩⟩
  | Sum.inr ⟨ℓ, j, ⟨q, hq⟩⟩ =>
    let hpos := mul_pos (hw_pos (k + 1)) (univEigval_pos hk j)
    let δ := ε / Real.sqrt (w.γ (k + 1) * univEigval hk j)
    let hδ := div_pos hε (Real.sqrt_pos.mpr hpos)
    let hq_spec := (mem_anovaOptLevelFinset_iff hk hw δ hδ ℓ.1 q).mp hq
    have hk1_not : k + 1 ∉ q.1.1 := fun hm ↦
      (PNat.lt_add_right k 1).not_ge ((hq_spec.2.2 (k + 1) hm).trans ℓ.2)
    let u : ActiveSubsets w := ⟨insert (k + 1) q.1.1, by
      rw [weightSubset_def, Finset.prod_insert hk1_not, ← weightSubset_def]
      exact mul_pos (hw_pos (k + 1)) q.1.2⟩
    let p_j : u.1 → ℕ+ := fun i ↦
      if hi : i.1 = k + 1 then j else q.2 ⟨i.1, (Finset.mem_insert.mp i.2).resolve_left hi⟩
    ⟨⟨u, p_j⟩, (mem_anovaOptLevelFinset_iff hk hw ε hε (k + 1) _).mpr ⟨by
      rw [mem_anovaOptFinset_iff]
      have hq_M := (mem_anovaOptFinset_iff hk hw δ hδ q).mp hq_spec.1
      rw [show δ ^ 2 = ε ^ 2 / (w.γ (k + 1) * univEigval hk j) by
        dsimp only [δ]; rw [div_pow, Real.sq_sqrt hpos.le], div_lt_iff₀' hpos] at hq_M
      have hw_sp : weightSubset w u.1 = w.γ (k + 1) * weightSubset w q.1.1 := by
        simpa only [u, weightSubset_def] using Finset.prod_insert hk1_not
      change ε ^ 2 < weightSubset w u.1 * prodEigval (univEigval hk) u.1 p_j
      rw [hw_sp, prodEigval_insert_pnat (univEigval hk) hk1_not j q.2]; linarith,
      Finset.mem_insert_self _ _, fun i hi ↦ by
        rcases Finset.mem_insert.mp hi with rfl | hi_q
        · exact le_rfl
        · exact (hq_spec.2.2 i hi_q).trans (ℓ.2.trans (PNat.lt_add_right k 1).le)⟩⟩

/-- Lemma `lem:M_eps_k`, item 1: explicit bijection decomposing $M(\varepsilon, k + 1)$ into
$\overline{M}(\varepsilon, k + 1)$ together with pairs $((\{k + 1\}, j), q)$ for $\ell \in [k]$,
$j \in \mathbb{N}^+$, and $q \in M(\varepsilon / \sqrt{\gamma_{k+1} \lambda_j}, \ell)$. -/
def anovaOptLevel_succ_equiv [IsProbabilityMeasure ρ] (hk : IsUnivariateKernel ρ H₁)
    {w : ProductWeights} (hw_pos : ∀ j : ℕ+, 0 < w.γ j) (hw : IsAssump2 hk w)
    {ε : ℝ} (hε : 0 < ε) (k : ℕ+) :
    { p // p ∈ anovaOptLevelFinset hk hw ε hε (k + 1) } ≃
      { j // j ∈ anovaOptBarFinset hk w ε hε (k + 1) } ⊕
        ((ℓ : { ℓ : ℕ+ // ℓ ≤ k }) × (j : ℕ+) ×
          { q // q ∈ anovaOptLevelFinset hk hw
            (ε / Real.sqrt (w.γ (k + 1) * univEigval hk j))
            (div_pos hε (Real.sqrt_pos.mpr (mul_pos (hw_pos (k + 1)) (univEigval_pos hk j))))
            ℓ.1 }) :=
  { toFun := anovaOptLevelSuccTo hk hw_pos hw hε k
    invFun := anovaOptLevelSuccInv hk hw_pos hw hε k
    left_inv := fun ⟨p, hp⟩ ↦ by
      have hp_spec := (mem_anovaOptLevelFinset_iff hk hw ε hε (k + 1) p).mp hp
      dsimp only [anovaOptLevelSuccTo]
      split_ifs with hv
      · refine Subtype.ext (sigma_active_ext ?_ fun x hx1 _ ↦ ?_)
        · dsimp only [anovaOptLevelSuccInv]; rw [← Finset.insert_erase hp_spec.2.1, hv]; rfl
        · dsimp only [anovaOptLevelSuccInv] at hx1 ⊢
          exact congrArg p.2 (Subtype.ext (Finset.mem_singleton.mp hx1).symm)
      · refine Subtype.ext (sigma_active_ext ?_ fun x _ _ ↦ ?_)
        · dsimp only [anovaOptLevelSuccInv]; exact Finset.insert_erase hp_spec.2.1
        · dsimp only [anovaOptLevelSuccInv]; split_ifs with hx
          · exact congrArg p.2 (Subtype.ext hx.symm)
          · rfl
    right_inv := by
      rintro (⟨j, hj⟩ | ⟨ℓ, j, ⟨q, hq⟩⟩)
      · dsimp only [anovaOptLevelSuccInv, anovaOptLevelSuccTo]
        split_ifs with h <;> [rfl; simp at h]
      · dsimp only [anovaOptLevelSuccInv, anovaOptLevelSuccTo]
        let δ : ℕ+ → ℝ := fun j' ↦ ε / Real.sqrt (w.γ (k + 1) * univEigval hk j')
        let hδ : ∀ j' : ℕ+, 0 < δ j' := fun j' ↦
          div_pos hε (Real.sqrt_pos.mpr (mul_pos (hw_pos (k + 1)) (univEigval_pos hk j')))
        have hq_spec := (mem_anovaOptLevelFinset_iff hk hw (δ j) (hδ j) ℓ.1 q).mp hq
        have hk1_not : k + 1 ∉ q.1.1 := fun hm ↦
          (PNat.lt_add_right k 1).not_ge ((hq_spec.2.2 (k + 1) hm).trans ℓ.2)
        have her_eq : (insert (k + 1) q.1.1).erase (k + 1) = q.1.1 := Finset.erase_insert hk1_not
        have hne : (insert (k + 1) q.1.1).erase (k + 1) ≠ ∅ := by
          rw [her_eq]; exact Finset.Nonempty.ne_empty ⟨ℓ.1, hq_spec.2.1⟩
        have hq_ext : ∀ (ℓ' : { ℓ : ℕ+ // ℓ ≤ k }) (_ : ℓ' = ℓ) (j' : ℕ+) (_ : j' = j)
            (q' : { q' // q' ∈ anovaOptLevelFinset hk hw (δ j') (hδ j') ℓ'.1 })
            (_ : q'.1.1.1 = q.1.1) (_ : ∀ x hx1 hx2, q'.1.2 ⟨x, hx1⟩ = q.2 ⟨x, hx2⟩),
            (⟨ℓ', j', q'⟩ : (ℓ : { ℓ : ℕ+ // ℓ ≤ k }) × (j : ℕ+) ×
              { q // q ∈ anovaOptLevelFinset hk hw (δ j) (hδ j) ℓ.1 }) = ⟨ℓ, j, ⟨q, hq⟩⟩ := by
          rintro ℓ' rfl j' rfl q' hu hj
          exact congrArg (fun z : { q' // q' ∈ anovaOptLevelFinset hk hw (δ j') (hδ j') ℓ'.1 } ↦
              (⟨ℓ', j', z⟩ : (ℓ : { ℓ : ℕ+ // ℓ ≤ k }) × (j : ℕ+) ×
                { q // q ∈ anovaOptLevelFinset hk hw (δ j) (hδ j) ℓ.1 }))
            (Subtype.ext (sigma_active_ext hu hj))
        split_ifs with h1 h2
        all_goals first | exact (hne h1).elim | exact (h2 rfl).elim |
          (refine congrArg Sum.inr (hq_ext _ ?_ _ (by simp) _ her_eq fun x _ hx2 ↦ ?_);
           · apply Subtype.ext; apply Subtype.coe_injective
             have hmax := ((mem_anovaOptLevelFinset_iff_finsetMax hk hw (δ j) (hδ j) ℓ.1 q).mp
               hq).2
             change finsetMax ((insert (k + 1) q.1.1).erase (k + 1)) = (ℓ.1 : ℕ)
             rw [her_eq, hmax]
           · simp [show x ≠ k + 1 from fun hx ↦ hk1_not (hx ▸ hx2)]) }

private lemma anovaOptLevelFinset_div_empty_eventually [IsProbabilityMeasure ρ]
    (hk : IsUnivariateKernel ρ H₁) {w : ProductWeights} (hw_pos : ∀ j : ℕ+, 0 < w.γ j)
    (hw : IsAssump2 hk w) {ε : ℝ} (hε : 0 < ε) (k : ℕ+) :
    ∃ J : Finset ℕ+, ∀ ℓ ∈ prefixI k, ∀ j ∉ J,
      anovaOptLevelFinset hk hw (ε / Real.sqrt (w.γ (k + 1) * univEigval hk j))
        (div_pos hε (Real.sqrt_pos.mpr (mul_pos (hw_pos (k + 1)) (univEigval_pos hk j)))) ℓ =
        ∅ := by
  let M_k : ℝ := (max (univEigval hk 1) 1) ^ (k : ℕ)
  have hM_ge1 : 1 ≤ max (univEigval hk 1) 1 := le_max_right _ _
  have htend : Tendsto (fun j : ℕ+ ↦ w.γ (k + 1) * univEigval hk j) atTop (nhds 0) := by
    simpa only [mul_zero] using (univEigval_tendsto hk).const_mul (w.γ (k + 1))
  have hev : ∀ᶠ j : ℕ+ in atTop, w.γ (k + 1) * univEigval hk j < ε ^ 2 / M_k := by
    filter_upwards [Metric.tendsto_nhds.mp htend (ε ^ 2 / M_k) (by positivity)] with j hj
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (w.γ_nonneg _)
      (univEigval_pos hk j).le)] at hj
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
  refine ⟨prefixI N, fun ℓ hℓ j hj_not ↦ Finset.eq_empty_iff_forall_notMem.mpr fun q hq ↦ ?_⟩
  have hlt_eig := hN j (not_le.mp (fun h ↦ hj_not ((mem_prefixI_iff N j).mpr h))).le
  have hq_spec := (mem_anovaOptLevelFinset_iff_prefixI hk hw _ _ ℓ q).mp hq
  have hq_card : q.1.1.card ≤ (k : ℕ) := (Finset.card_le_card
    (hq_spec.2.2.trans (prefixI_mono ((mem_prefixI_iff k ℓ).mp hℓ)))).trans_eq (prefixI_card k)
  have hprod_le : weightSubset w q.1.1 * prodEigval (univEigval hk) q.1.1 q.2 ≤ M_k := calc
    weightSubset w q.1.1 * prodEigval (univEigval hk) q.1.1 q.2
      ≤ 1 * univEigval hk 1 ^ q.1.1.card := mul_le_mul (weightSubset_le_one w q.1.1)
          (prodEigval_le_pow hk q.1.1 q.2) (prodEigval_pos hk q.1.1 q.2).le zero_le_one
    _ ≤ (max (univEigval hk 1) 1) ^ q.1.1.card := by
        rw [one_mul]; exact pow_le_pow_left₀ (univEigval_pos hk 1).le (le_max_left _ _) _
    _ ≤ M_k := pow_le_pow_right₀ hM_ge1 hq_card
  have hpos_prod := mul_pos (hw_pos (k + 1)) (univEigval_pos hk j)
  have hcontra : ε ^ 2 / (w.γ (k + 1) * univEigval hk j) < M_k := by
    rw [← Real.sq_sqrt hpos_prod.le, ← div_pow]; exact hq_spec.1.trans_le hprod_le
  linarith [(div_lt_iff₀ hpos_prod).mp hcontra,
    (lt_div_iff₀ (pow_pos (zero_lt_one.trans_le hM_ge1) _)).mp hlt_eig]

theorem summable_card_anovaOptLevel_div [IsProbabilityMeasure ρ]
    (hk : IsUnivariateKernel ρ H₁) {w : ProductWeights} (hw_pos : ∀ j : ℕ+, 0 < w.γ j)
    (hw : IsAssump2 hk w) {ε : ℝ} (hε : 0 < ε) (k ℓ : ℕ+) (hℓ : ℓ ≤ k) :
    Summable fun j : ℕ+ ↦
      ((anovaOptLevelFinset hk hw (ε / Real.sqrt (w.γ (k + 1) * univEigval hk j))
        (div_pos hε (Real.sqrt_pos.mpr (mul_pos (hw_pos (k + 1)) (univEigval_pos hk j))))
        ℓ).card : ℝ) := by
  obtain ⟨J, hJ⟩ := anovaOptLevelFinset_div_empty_eventually hk hw_pos hw hε k
  exact summable_of_ne_finset_zero (s := J) fun j hj ↦ by
    rw [hJ ℓ ((mem_prefixI_iff k ℓ).mpr hℓ) j hj, Finset.card_empty, Nat.cast_zero]

/-- Lemma `lem:M_eps_k`, item 2: exact cardinality recurrence for $|M(\varepsilon, k + 1)|$. -/
theorem card_anovaOptLevel_succ [IsProbabilityMeasure ρ] (hk : IsUnivariateKernel ρ H₁)
    {w : ProductWeights} (hw_pos : ∀ j : ℕ+, 0 < w.γ j) (hw : IsAssump2 hk w)
    {ε : ℝ} (hε : 0 < ε) (k : ℕ+) :
    ((anovaOptLevelFinset hk hw ε hε (k + 1)).card : ℝ) =
      ((anovaOptBarFinset hk w ε hε (k + 1)).card : ℝ) +
        ∑ ℓ ∈ prefixI k, ∑' j : ℕ+,
          ((anovaOptLevelFinset hk hw (ε / Real.sqrt (w.γ (k + 1) * univEigval hk j))
            (div_pos hε (Real.sqrt_pos.mpr (mul_pos (hw_pos (k + 1)) (univEigval_pos hk j))))
            ℓ).card : ℝ) := by
  classical
  obtain ⟨J, hJ⟩ := anovaOptLevelFinset_div_empty_eventually hk hw_pos hw hε k
  let δ : ℕ+ → ℝ := fun j ↦ ε / Real.sqrt (w.γ (k + 1) * univEigval hk j)
  let hδ : ∀ j : ℕ+, 0 < δ j := fun j ↦
    div_pos hε (Real.sqrt_pos.mpr (mul_pos (hw_pos (k + 1)) (univEigval_pos hk j)))
  let eTail :
      ((ℓ : { ℓ : ℕ+ // ℓ ≤ k }) × (j : ℕ+) ×
        { q // q ∈ anovaOptLevelFinset hk hw (δ j) (hδ j) ℓ.1 }) ≃
      ((ℓ : prefixI k) × (j : J) × { q // q ∈ anovaOptLevelFinset hk hw (δ j.1) (hδ j.1) ℓ.1 }) :=
    { toFun := fun ⟨ℓ, j, q, hq⟩ ↦ ⟨⟨ℓ.1, (mem_prefixI_iff k ℓ.1).mpr ℓ.2⟩, ⟨j, by
        by_contra hj_not
        exact Finset.notMem_empty q (hJ ℓ.1 ((mem_prefixI_iff k ℓ.1).mpr ℓ.2) j hj_not ▸ hq)⟩,
        ⟨q, hq⟩⟩
      invFun := fun ⟨ℓ, j, q, hq⟩ ↦ ⟨⟨ℓ.1, (mem_prefixI_iff k ℓ.1).mp ℓ.2⟩, j.1, ⟨q, hq⟩⟩
      left_inv := fun ⟨_, _, _, _⟩ ↦ rfl, right_inv := fun ⟨_, _, _, _⟩ ↦ rfl }
  have hcard := Fintype.card_congr
    ((anovaOptLevel_succ_equiv hk hw_pos hw hε k).trans (Equiv.sumCongr (Equiv.refl _) eTail))
  rw [Fintype.card_coe, Fintype.card_sum, Fintype.card_coe, Fintype.card_sigma] at hcard
  have hnat : (anovaOptLevelFinset hk hw ε hε (k + 1)).card =
      (anovaOptBarFinset hk w ε hε (k + 1)).card +
        ∑ ℓ ∈ prefixI k, ∑ j ∈ J, (anovaOptLevelFinset hk hw (δ j) (hδ j) ℓ).card := by
    rw [hcard]; congr 1; rw [← Finset.sum_coe_sort (prefixI k)]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [Fintype.card_sigma, ← Finset.sum_coe_sort J]
    exact Finset.sum_congr rfl fun j _ ↦ Fintype.card_coe _
  have hreal := congrArg (Nat.cast (R := ℝ)) hnat
  push_cast at hreal; rw [hreal]; congr 1
  exact Finset.sum_congr rfl fun ℓ hℓ ↦
    (tsum_eq_sum (s := J) fun j hj ↦ by rw [hJ ℓ hℓ j hj, Finset.card_empty, Nat.cast_zero]).symm

/-- Lemma `lem:M_eps_k`, item 3 (shifted form valid unconditionally):
$|\overline{M}(\varepsilon, k)| + 1 \ge c_1 \gamma_k^{1/q_1} \varepsilon^{-2/q_1}$ for
$q_1 > d_{\boldsymbol{\lambda}}^{\mathrm{up}}$. The $+1$ offset is sharp when $\lambda_1 > 1$;
see `card_anovaOptBar_ge_of_eigval_le_one` for the unshifted bound under $\lambda_1 \le 1$. -/
theorem card_anovaOptBar_ge (hk : IsUnivariateKernel ρ H₁) (w : ProductWeights) {q₁ : ℝ}
    (hq₁ : upperDecayRate (univEigval hk) < ENNReal.ofReal q₁) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ ε : ℝ, ∀ hε : 0 < ε, ∀ k : ℕ+,
      c₁ * w.γ k ^ (1 / q₁) * ε ^ (-2 / q₁) ≤
        ((anovaOptBarFinset hk w ε hε k).card : ℝ) + 1 := by
  have hq₁_pos : 0 < q₁ := pos_of_lt_ofReal hq₁
  obtain ⟨cLam, hcLam, hgeLam⟩ := (asympGe_def _ _).mp
    (asympGe_of_upperDecayRate_lt (fun j ↦ (univEigval_pos hk j).le) hq₁)
  refine ⟨cLam ^ (1 / q₁), Real.rpow_pos_of_pos hcLam _, fun ε hε k ↦ ?_⟩
  by_cases hγ0 : w.γ k = 0
  · rw [hγ0, Real.zero_rpow (by positivity), mul_zero, zero_mul]; positivity
  · have hγ_pos : 0 < w.γ k := lt_of_le_of_ne (w.γ_nonneg k) (Ne.symm hγ0)
    let j₀ : ℕ+ := (anovaOptBarFinset hk w ε hε k).card.succPNat
    have hj₀_coe : (j₀ : ℕ) = (anovaOptBarFinset hk w ε hε k).card + 1 := Nat.succPNat_coe _
    have hj₀_not : j₀ ∉ anovaOptBarFinset hk w ε hε k := fun hj₀ ↦ by
      have hsub : prefixI j₀ ⊆ anovaOptBarFinset hk w ε hε k := fun i hi ↦ by
        rw [mem_prefixI_iff] at hi; rw [mem_anovaOptBarFinset_iff] at hj₀ ⊢
        exact hj₀.trans_le (mul_le_mul_of_nonneg_left (univEigval_antitone hk hi) hγ_pos.le)
      have := (prefixI_card j₀).symm.trans_le (Finset.card_le_card hsub); omega
    rw [mem_anovaOptBarFinset_iff, not_lt] at hj₀_not
    have hpow_le : (cLam * w.γ k) * (j₀ : ℝ) ^ (-q₁) ≤ ε ^ 2 :=
      ((by ring : cLam * w.γ k * (j₀ : ℝ) ^ (-q₁) = w.γ k * (cLam * (j₀ : ℝ) ^ (-q₁))) ▸
        mul_le_mul_of_nonneg_left (hgeLam j₀) hγ_pos.le).trans hj₀_not
    have hbound := rpow_le_of_mul_rpow_neg_le (by exact_mod_cast j₀.pos) (mul_pos hcLam hγ_pos)
      (sq_pos_of_pos hε) hq₁_pos hpow_le
    rw [div_sq_rpow_eq (mul_pos hcLam hγ_pos).le hε, Real.mul_rpow hcLam.le hγ_pos.le] at hbound
    simpa [hj₀_coe] using hbound

/-- Lemma `lem:M_eps_k`, item 3 (unshifted form on nonempty slice $\varepsilon^2 <
\gamma_k \lambda_1$): $|\overline{M}(\varepsilon, k)| \ge c_1 \gamma_k^{1/q_1}
\varepsilon^{-2/q_1}$ for $q_1 > d_{\boldsymbol{\lambda}}^{\mathrm{up}}$. -/
theorem card_anovaOptBar_ge_of_nonempty (hk : IsUnivariateKernel ρ H₁) (w : ProductWeights)
    {q₁ : ℝ} (hq₁ : upperDecayRate (univEigval hk) < ENNReal.ofReal q₁) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ ε : ℝ, ∀ hε : 0 < ε, ∀ k : ℕ+,
      ε ^ 2 < w.γ k * univEigval hk 1 →
        c₁ * w.γ k ^ (1 / q₁) * ε ^ (-2 / q₁) ≤
          ((anovaOptBarFinset hk w ε hε k).card : ℝ) := by
  obtain ⟨c₁, hc₁, hge⟩ := card_anovaOptBar_ge hk w hq₁
  refine ⟨c₁ / 2, half_pos hc₁, fun ε hε k h1 ↦ ?_⟩
  have hmem : (1 : ℕ+) ∈ anovaOptBarFinset hk w ε hε k :=
    (mem_anovaOptBarFinset_iff hk w ε hε k 1).mpr h1
  have hcard1 : (1 : ℝ) ≤ ((anovaOptBarFinset hk w ε hε k).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨1, hmem⟩
  have hle := hge ε hε k
  have hdiv : c₁ / 2 * w.γ k ^ (1 / q₁) * ε ^ (-2 / q₁) =
      (c₁ * w.γ k ^ (1 / q₁) * ε ^ (-2 / q₁)) / 2 := by ring
  rw [hdiv]
  linarith

/-- Lemma `lem:M_eps_k`, item 3 (unshifted repaired form under $\lambda_1 \le 1$): for any
$\varepsilon > 0$ and $k \in [m_\varepsilon]$, $|\overline{M}(\varepsilon, k)| \ge
c_1 \gamma_k^{1/q_1} \varepsilon^{-2/q_1}$ whenever $q_1 > d_{\boldsymbol{\lambda}}^{\mathrm{up}}$
and $\lambda_1 \le 1$. -/
theorem card_anovaOptBar_ge_of_eigval_le_one [IsProbabilityMeasure ρ]
    (hk : IsUnivariateKernel ρ H₁) {w : ProductWeights} (hw : IsAssump2 hk w)
    (hlam1 : univEigval hk 1 ≤ 1) {q₁ : ℝ}
    (hq₁ : upperDecayRate (univEigval hk) < ENNReal.ofReal q₁) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ ε : ℝ, ∀ hε : 0 < ε, ∀ k : ℕ+,
      (k : ℕ) ≤ maxOptLevel hk hw ε hε →
        c₁ * w.γ k ^ (1 / q₁) * ε ^ (-2 / q₁) ≤
          ((anovaOptBarFinset hk w ε hε k).card : ℝ) := by
  obtain ⟨c₁, hc₁, hge⟩ := card_anovaOptBar_ge_of_nonempty hk w hq₁
  refine ⟨c₁, hc₁, fun ε hε k hk_le ↦ hge ε hε k ?_⟩
  have hm_pos : 0 < maxOptLevel hk hw ε hε := lt_of_lt_of_le k.pos hk_le
  have hne : (anovaOptFinset hk hw ε hε).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have : maxOptLevel hk hw ε hε = 0 := by simp [maxOptLevel, hempty]
    omega
  obtain ⟨p, hp_mem, hp_sup⟩ :=
    Finset.exists_mem_eq_sup (anovaOptFinset hk hw ε hε) hne fun q ↦ finsetMax q.1.1
  change maxOptLevel hk hw ε hε = finsetMax p.1.1 at hp_sup
  let m : ℕ+ := (maxOptLevel hk hw ε hε).toPNat'
  have hm_coe : (m : ℕ) = maxOptLevel hk hw ε hε := toPNat'_val hm_pos
  have hm_mem : m ∈ p.1.1 :=
    ((finsetMax_eq_pnat_iff p.1.1 m).mp (hm_coe ▸ hp_sup.symm)).1
  have hkm : k ≤ m := by
    change (k : ℕ) ≤ (m : ℕ)
    rw [hm_coe]; exact hk_le
  have hw_le : weightSubset w p.1.1 ≤ w.γ k := by
    rw [weightSubset_def, ← Finset.mul_prod_erase p.1.1 w.γ hm_mem]
    have hprod_le : ∏ i ∈ p.1.1.erase m, w.γ i ≤ 1 := by
      simpa only [weightSubset_def] using weightSubset_le_one w (p.1.1.erase m)
    exact (mul_le_of_le_one_right (w.γ_nonneg m) hprod_le).trans (w.γ_antitone hkm)
  have heig_le : prodEigval (univEigval hk) p.1.1 p.2 ≤ univEigval hk 1 := by
    have hcard : 1 ≤ p.1.1.card := Finset.card_pos.mpr ⟨m, hm_mem⟩
    exact (prodEigval_le_pow hk p.1.1 p.2).trans
      ((pow_le_pow_of_le_one (univEigval_pos hk 1).le hlam1 hcard).trans_eq (pow_one _))
  have hp_lt := (mem_anovaOptFinset_iff hk hw ε hε p).mp hp_mem
  exact hp_lt.trans_le (mul_le_mul hw_le heig_le (prodEigval_pos hk p.1.1 p.2).le (w.γ_nonneg k))

/-- Lemma `lem:M_eps_k`, item 4: upper bound $|\overline{M}(\varepsilon, k)| \le
c_2 \gamma_k^{1/q_2} \varepsilon^{-2/q_2}$ for $0 < q_2 < d_{\boldsymbol{\lambda}}^{\mathrm{low}}$.
-/
theorem card_anovaOptBar_le (hk : IsUnivariateKernel ρ H₁) (w : ProductWeights) {q₂ : ℝ}
    (hq₂_pos : 0 < q₂) (hq₂ : ENNReal.ofReal q₂ < lowerDecayRate (univEigval hk)) :
    ∃ c₂ : ℝ, 0 < c₂ ∧ ∀ ε : ℝ, ∀ hε : 0 < ε, ∀ k : ℕ+,
      ((anovaOptBarFinset hk w ε hε k).card : ℝ) ≤
        c₂ * w.γ k ^ (1 / q₂) * ε ^ (-2 / q₂) := by
  obtain ⟨cLam, hcLam, hleLam⟩ := (asympLe_def _ _).mp
    (asympLe_of_lt_lowerDecayRate (univEigval_isMonotonePosNullSeq hk) hq₂)
  refine ⟨cLam ^ (1 / q₂), Real.rpow_pos_of_pos hcLam _, fun ε hε k ↦ ?_⟩
  let n : ℕ := (anovaOptBarFinset hk w ε hε k).card
  rcases Nat.eq_zero_or_pos n with hn0 | hn_pos
  · simp only [n] at hn0; rw [hn0, Nat.cast_zero]
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hcLam.le _) (Real.rpow_nonneg (w.γ_nonneg k) _))
      (Real.rpow_nonneg hε.le _)
  · let n₀ : ℕ+ := n.toPNat'
    have hn₀_coe : (n₀ : ℕ) = n := toPNat'_val hn_pos
    have hn₀_mem : n₀ ∈ anovaOptBarFinset hk w ε hε k := by
      by_contra hnot
      have hsub : anovaOptBarFinset hk w ε hε k ⊆ (Finset.range (n - 1)).image
          Nat.succPNat := fun j hj ↦ by
        have hlt_n : j < n₀ := by
          by_contra! hge
          exact hnot ((mem_anovaOptBarFinset_iff hk w ε hε k n₀).mpr
            (((mem_anovaOptBarFinset_iff hk w ε hε k j).mp hj).trans_le
              (mul_le_mul_of_nonneg_left (univEigval_antitone hk hge) (w.γ_nonneg k))))
        have hjn : (j : ℕ) < n := hn₀_coe ▸ hlt_n
        have hj1 : 1 ≤ (j : ℕ) := j.pos
        exact Finset.mem_image.mpr ⟨(j : ℕ) - 1, Finset.mem_range.mpr (by omega),
          pnat_ext (by rw [Nat.succPNat_coe]; omega)⟩
      have hcard_le := (Finset.card_le_card hsub).trans (Finset.card_image_le.trans_eq
        (Finset.card_range (n - 1)))
      change n ≤ n - 1 at hcard_le; omega
    have hn₀_lt : ε ^ 2 < (cLam * w.γ k) * (n₀ : ℝ) ^ (-q₂) := calc
      ε ^ 2 < w.γ k * univEigval hk n₀ := (mem_anovaOptBarFinset_iff hk w ε hε k n₀).mp hn₀_mem
      _ ≤ w.γ k * (cLam * (n₀ : ℝ) ^ (-q₂)) :=
          mul_le_mul_of_nonneg_left (hleLam n₀) (w.γ_nonneg k)
      _ = cLam * w.γ k * (n₀ : ℝ) ^ (-q₂) := by ring
    have hbound := rpow_lt_of_lt_mul_rpow_neg (by exact_mod_cast n₀.pos) (sq_pos_of_pos hε)
      hq₂_pos hn₀_lt
    rw [div_sq_rpow_eq (mul_nonneg hcLam.le (w.γ_nonneg k)) hε,
      Real.mul_rpow hcLam.le (w.γ_nonneg k)] at hbound
    exact le_trans (by exact_mod_cast hn₀_coe.symm.le) hbound.le

private lemma card_anovaOptLevel_one [IsProbabilityMeasure ρ] (hk : IsUnivariateKernel ρ H₁)
    {w : ProductWeights} (hw_pos : ∀ j : ℕ+, 0 < w.γ j) (hw : IsAssump2 hk w)
    {ε : ℝ} (hε : 0 < ε) :
    (anovaOptLevelFinset hk hw ε hε 1).card = (anovaOptBarFinset hk w ε hε 1).card := by
  classical
  have hu1_of : ∀ {p : (u : ActiveSubsets w) × (u.1 → ℕ+)},
      p ∈ anovaOptLevelFinset hk hw ε hε 1 → p.1.1 = {1} := fun hp ↦ by
    have hs := (mem_anovaOptLevelFinset_iff hk hw ε hε 1 _).mp hp
    ext i; rw [Finset.mem_singleton]
    exact ⟨fun hi ↦ le_antisymm (hs.2.2 i hi) one_le, fun hi ↦ hi ▸ hs.2.1⟩
  let e1 : { p // p ∈ anovaOptLevelFinset hk hw ε hε 1 } ≃
      { j // j ∈ anovaOptBarFinset hk w ε hε 1 } :=
    { toFun := fun ⟨p, hp⟩ ↦
        ⟨p.2 ⟨1, ((mem_anovaOptLevelFinset_iff hk hw ε hε 1 p).mp hp).2.1⟩, by
          have hs := (mem_anovaOptLevelFinset_iff hk hw ε hε 1 p).mp hp
          have hM := (mem_anovaOptFinset_iff hk hw ε hε p).mp hs.1
          have her : p.1.1.erase 1 = ∅ := by rw [hu1_of hp]; simp
          rw [mem_anovaOptBarFinset_iff]
          rw [prodEigval_erase_pnat (univEigval hk) hs.2.1 p.2,
            prodEigval_eq_one_of_empty (f := univEigval hk) her _, mul_one, weightSubset_def,
            ← Finset.mul_prod_erase _ w.γ hs.2.1, her, Finset.prod_empty, mul_one] at hM
          exact hM⟩
      invFun := fun ⟨j, hj⟩ ↦ ⟨⟨⟨{1}, by simp [hw_pos 1]⟩, fun _ ↦ j⟩,
        (mem_anovaOptLevelFinset_iff hk hw ε hε 1 _).mpr ⟨by
          rw [mem_anovaOptFinset_iff]
          simpa [weightSubset_singleton, prodEigval_def] using
            (mem_anovaOptBarFinset_iff hk w ε hε 1 j).mp hj,
          Finset.mem_singleton_self 1, fun i hi ↦ (Finset.mem_singleton.mp hi).le⟩⟩
      left_inv := fun ⟨p, hp⟩ ↦ Subtype.ext (sigma_active_ext (hu1_of hp).symm fun _ hx1 _ ↦
        congrArg p.2 (Subtype.ext (Finset.mem_singleton.mp hx1).symm))
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  simpa only [Fintype.card_coe] using Fintype.card_congr e1

private lemma sum_prefixI_succ_step (w : ProductWeights) (q₂ cLam : ℝ) (k' : ℕ+) :
    w.γ (k' + 1) ^ (1 / q₂) * (1 + ∑ ℓ ∈ prefixI k', cLam *
        ∑ u ∈ (prefixI ℓ).powerset.filter (ℓ ∈ ·),
          weightSubset w u ^ (1 / q₂) * cLam ^ (u.card - 1)) =
      ∑ u ∈ (prefixI (k' + 1)).powerset.filter (k' + 1 ∈ ·),
        weightSubset w u ^ (1 / q₂) * cLam ^ (u.card - 1) := by
  classical
  have hpart_sum :
      ∑ ℓ ∈ prefixI k', cLam * ∑ u ∈ (prefixI ℓ).powerset.filter (ℓ ∈ ·),
          weightSubset w u ^ (1 / q₂) * cLam ^ (u.card - 1) =
        ∑ u ∈ (prefixI k').powerset.filter Finset.Nonempty,
          weightSubset w u ^ (1 / q₂) * cLam ^ u.card := by
    have hinner : ∀ ℓ ∈ prefixI k',
        cLam * ∑ u ∈ (prefixI ℓ).powerset.filter (ℓ ∈ ·),
          weightSubset w u ^ (1 / q₂) * cLam ^ (u.card - 1) =
          ∑ u ∈ (prefixI ℓ).powerset.filter (ℓ ∈ ·),
            weightSubset w u ^ (1 / q₂) * cLam ^ u.card := fun ℓ _ ↦ by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u hu ↦ ?_
      have h1 : 1 ≤ u.card := Finset.card_pos.mpr ⟨ℓ, (Finset.mem_filter.mp hu).2⟩
      rw [show cLam ^ u.card = cLam ^ (u.card - 1) * cLam by
        conv_lhs => rw [← Nat.sub_add_cancel h1, pow_succ]]; ring
    have hdisj : (prefixI k' : Set ℕ+).PairwiseDisjoint
        fun ℓ ↦ (prefixI ℓ).powerset.filter (ℓ ∈ ·) := fun a _ b _ hab ↦ by
      rw [Function.onFun, Finset.disjoint_left]; intro u hua hub
      rw [Finset.mem_filter, Finset.mem_powerset] at hua hub
      exact hab (le_antisymm ((mem_prefixI_iff b a).mp (hub.1 hua.2))
        ((mem_prefixI_iff a b).mp (hua.1 hub.2)))
    rw [Finset.sum_congr rfl hinner, ← Finset.sum_biUnion hdisj]
    congr 1; ext u; rw [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_powerset]
    refine ⟨fun ⟨ℓ, hℓ, hu⟩ ↦ ⟨(Finset.mem_powerset.mp (Finset.mem_filter.mp hu).1).trans
      (prefixI_mono ((mem_prefixI_iff k' ℓ).mp hℓ)), ⟨ℓ, (Finset.mem_filter.mp hu).2⟩⟩,
      fun ⟨hu_pre, a, ha⟩ ↦ ?_⟩
    let ℓ : ℕ+ := (finsetMax u).toPNat'
    have hspec := (finsetMax_eq_pnat_iff u ℓ).mp
      (toPNat'_val (by have := a.pos; have := le_finsetMax ha; omega)).symm
    exact ⟨ℓ, hu_pre hspec.1, Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr fun i hi ↦ (mem_prefixI_iff ℓ i).mpr (hspec.2 i hi), hspec.1⟩⟩
  have hk1_not := succ_notMem_prefixI k'
  have hterm : ∀ v ∈ (prefixI k').powerset,
      weightSubset w (insert (k' + 1) v) ^ (1 / q₂) * cLam ^ ((insert (k' + 1) v).card - 1) =
        w.γ (k' + 1) ^ (1 / q₂) * (weightSubset w v ^ (1 / q₂) * cLam ^ v.card) := fun v hv ↦ by
    have hnot : k' + 1 ∉ v := fun h ↦ hk1_not (Finset.mem_powerset.mp hv h)
    rw [weightSubset_def, Finset.prod_insert hnot, Finset.card_insert_of_notMem hnot,
      Nat.add_sub_cancel, Real.mul_rpow (w.γ_nonneg _)
        (Finset.prod_nonneg fun _ _ ↦ w.γ_nonneg _), ← weightSubset_def, mul_assoc]
  have hsplit_pow : (prefixI k').powerset =
      insert ∅ ((prefixI k').powerset.filter Finset.Nonempty) := by
    ext v; rw [Finset.mem_insert, Finset.mem_filter, Finset.mem_powerset]
    exact ⟨fun hv ↦ if hve : v = ∅ then Or.inl hve
        else Or.inr ⟨hv, Finset.nonempty_iff_ne_empty.mpr hve⟩,
      by rintro (rfl | ⟨hv, _⟩) <;> [exact Finset.empty_subset _; exact hv]⟩
  rw [hpart_sum, sum_powerset_filter_mem ((mem_prefixI_iff (k' + 1) (k' + 1)).mpr le_rfl),
    prefixI_succ, Finset.erase_insert hk1_not, Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  congr 1; conv_rhs => rw [hsplit_pow, Finset.sum_insert (by simp)]
  simp

/-- Lemma `lem:M_eps_k`, item 5: inductive bound on $|M(\varepsilon, k)|$ in terms of the
prefix product-weight sum with $c(\boldsymbol{\lambda}, q_2) = \sum_{j \in \mathbb{N}^+}
\lambda_j^{1/q_2}$. -/
theorem card_anovaOptLevel_le_sum [IsProbabilityMeasure ρ] (hk : IsUnivariateKernel ρ H₁)
    {w : ProductWeights} (hw_pos : ∀ j : ℕ+, 0 < w.γ j) (hw : IsAssump2 hk w) {q₂ : ℝ}
    (hq₂_pos : 0 < q₂) (hq₂ : ENNReal.ofReal q₂ < lowerDecayRate (univEigval hk)) :
    ∃ c₂ : ℝ, 0 < c₂ ∧ ∀ ε : ℝ, ∀ hε : 0 < ε, ∀ k : ℕ+,
      ((anovaOptLevelFinset hk hw ε hε k).card : ℝ) ≤
        c₂ * ε ^ (-2 / q₂) *
          ∑ u ∈ (prefixI k).powerset.filter (k ∈ ·),
            weightSubset w u ^ (1 / q₂) *
              (∑' j : ℕ+, univEigval hk j ^ (1 / q₂)) ^ (u.card - 1) := by
  classical
  obtain ⟨c₂, hc₂, hbar_le⟩ := card_anovaOptBar_le hk w hq₂_pos hq₂
  let cLam : ℝ := ∑' j : ℕ+, univEigval hk j ^ (1 / q₂)
  have hsum_lam : Summable fun j : ℕ+ ↦ univEigval hk j ^ (1 / q₂) :=
    summable_rpow_inv_of_lt_lowerDecayRate (fun j ↦ (univEigval_pos hk j).le) hq₂_pos hq₂
  refine ⟨c₂, hc₂, fun ε hε k ↦ ?_⟩
  suffices hmain : ∀ m : ℕ, ∀ (k : ℕ+), (k : ℕ) = m → ∀ ε : ℝ, ∀ hε : 0 < ε,
      ((anovaOptLevelFinset hk hw ε hε k).card : ℝ) ≤
        c₂ * ε ^ (-2 / q₂) * ∑ u ∈ (prefixI k).powerset.filter (k ∈ ·),
          weightSubset w u ^ (1 / q₂) * cLam ^ (u.card - 1) from hmain (k : ℕ) k rfl ε hε
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro k hm ε hε
    by_cases hm1 : m = 1
    · obtain rfl : k = 1 := Subtype.ext (hm.trans hm1)
      have hfilt1 : (prefixI 1).powerset.filter (1 ∈ ·) = {{1}} := by
        ext u; rw [Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton, prefixI_one]
        exact ⟨fun ⟨h1, h2⟩ ↦ Finset.Subset.antisymm h1 (Finset.singleton_subset_iff.mpr h2),
          by rintro rfl; exact ⟨le_rfl, Finset.mem_singleton_self 1⟩⟩
      rw [card_anovaOptLevel_one hk hw_pos hw hε, hfilt1, Finset.sum_singleton,
        Finset.card_singleton, Nat.sub_self, pow_zero, mul_one, weightSubset_singleton]
      exact (hbar_le ε hε 1).trans_eq (by ring)
    · have hm_pos := k.pos
      let k' : ℕ+ := (m - 1).toPNat'
      have hk'_coe : (k' : ℕ) = m - 1 := toPNat'_val (by omega)
      have hk_eq : k = k' + 1 := Subtype.ext (by change (k : ℕ) = (k' : ℕ) + 1; omega)
      subst hk_eq
      rw [card_anovaOptLevel_succ hk hw_pos hw hε k']
      let δ : ℕ+ → ℝ := fun j ↦ ε / Real.sqrt (w.γ (k' + 1) * univEigval hk j)
      let hδ : ∀ j : ℕ+, 0 < δ j := fun j ↦
        div_pos hε (Real.sqrt_pos.mpr (mul_pos (hw_pos (k' + 1)) (univEigval_pos hk j)))
      have hℓ_bound : ∀ ℓ ∈ prefixI k',
          (∑' j : ℕ+, ((anovaOptLevelFinset hk hw (δ j) (hδ j) ℓ).card : ℝ)) ≤
            c₂ * ε ^ (-2 / q₂) * w.γ (k' + 1) ^ (1 / q₂) * cLam *
              ∑ u ∈ (prefixI ℓ).powerset.filter (ℓ ∈ ·),
                weightSubset w u ^ (1 / q₂) * cLam ^ (u.card - 1) := fun ℓ hℓ ↦ by
        have hℓ_le : (ℓ : ℕ) < m := by
          have h1 : (ℓ : ℕ) ≤ (k' : ℕ) := (mem_prefixI_iff k' ℓ).mp hℓ
          change (k' : ℕ) + 1 = m at hm; omega
        let S_ℓ : ℝ := ∑ u ∈ (prefixI ℓ).powerset.filter (ℓ ∈ ·),
          weightSubset w u ^ (1 / q₂) * cLam ^ (u.card - 1)
        have hterm_le : ∀ j : ℕ+, ((anovaOptLevelFinset hk hw (δ j) (hδ j) ℓ).card : ℝ) ≤
            (c₂ * ε ^ (-2 / q₂) * w.γ (k' + 1) ^ (1 / q₂) * S_ℓ) *
              univEigval hk j ^ (1 / q₂) := fun j ↦ by
          have hprod_pos := mul_pos (hw_pos (k' + 1)) (univEigval_pos hk j)
          have hsqrt_pos := Real.sqrt_pos.mpr hprod_pos
          have hδ_pow : δ j ^ (-2 / q₂) =
              ε ^ (-2 / q₂) * w.γ (k' + 1) ^ (1 / q₂) * univEigval hk j ^ (1 / q₂) := by
            dsimp only [δ]
            rw [div_eq_mul_inv, Real.mul_rpow hε.le (inv_nonneg.mpr hsqrt_pos.le),
              Real.inv_rpow hsqrt_pos.le, ← Real.rpow_neg hsqrt_pos.le,
              show -(-2 / q₂) = 2 / q₂ by ring, Real.sqrt_eq_rpow, ← Real.rpow_mul hprod_pos.le,
              Real.mul_rpow (hw_pos (k' + 1)).le (univEigval_pos hk j).le,
              show (1 / 2 : ℝ) * (2 / q₂) = 1 / q₂ by ring, mul_assoc]
          exact (ih (ℓ : ℕ) hℓ_le ℓ rfl (δ j) (hδ j)).trans_eq
            (by change c₂ * δ j ^ (-2 / q₂) * S_ℓ = _; rw [hδ_pow]; ring)
        have hts := (summable_card_anovaOptLevel_div hk hw_pos hw hε k' ℓ
          ((mem_prefixI_iff k' ℓ).mp hℓ)).tsum_le_tsum hterm_le (hsum_lam.mul_left _)
        rw [tsum_mul_left] at hts
        exact hts.trans_eq (by dsimp only [cLam, S_ℓ]; ring)
      calc ((anovaOptBarFinset hk w ε hε (k' + 1)).card : ℝ) +
            ∑ ℓ ∈ prefixI k', ∑' j : ℕ+, ((anovaOptLevelFinset hk hw (δ j) (hδ j) ℓ).card : ℝ)
        _ ≤ c₂ * ε ^ (-2 / q₂) * w.γ (k' + 1) ^ (1 / q₂) + ∑ ℓ ∈ prefixI k',
              c₂ * ε ^ (-2 / q₂) * w.γ (k' + 1) ^ (1 / q₂) * cLam *
                ∑ u ∈ (prefixI ℓ).powerset.filter (ℓ ∈ ·),
                  weightSubset w u ^ (1 / q₂) * cLam ^ (u.card - 1) :=
            add_le_add ((hbar_le ε hε (k' + 1)).trans_eq (by ring)) (Finset.sum_le_sum hℓ_bound)
        _ = c₂ * ε ^ (-2 / q₂) * (w.γ (k' + 1) ^ (1 / q₂) * (1 + ∑ ℓ ∈ prefixI k', cLam *
              ∑ u ∈ (prefixI ℓ).powerset.filter (ℓ ∈ ·),
                weightSubset w u ^ (1 / q₂) * cLam ^ (u.card - 1))) := by
            symm; rw [mul_add, mul_one, mul_add, Finset.mul_sum, Finset.mul_sum]
            exact congrArg (_ + ·) (Finset.sum_congr rfl fun _ _ ↦ by ring)
        _ = c₂ * ε ^ (-2 / q₂) * ∑ u ∈ (prefixI (k' + 1)).powerset.filter (k' + 1 ∈ ·),
              weightSubset w u ^ (1 / q₂) * cLam ^ (u.card - 1) := by
            rw [sum_prefixI_succ_step w q₂ cLam k']

/-- Lemma `lem:M_eps_k`, item 6: level-$k$ cardinality upper bound $|M(\varepsilon, k)| \le
C \varepsilon^{-2/q_2} \gamma_k^{1/q_2}$ for
$0 < q_2 < \min\{d_{\boldsymbol{\lambda}}^{\mathrm{low}}, d_{\boldsymbol{\gamma}}^{\mathrm{low}}\}$.
-/
theorem card_anovaOptLevel_le [IsProbabilityMeasure ρ] (hk : IsUnivariateKernel ρ H₁)
    {w : ProductWeights} (hw_pos : ∀ j : ℕ+, 0 < w.γ j) (hw : IsAssump2 hk w) {q₂ : ℝ}
    (hq₂_pos : 0 < q₂) (hq₂_lam : ENNReal.ofReal q₂ < lowerDecayRate (univEigval hk))
    (hq₂_gam : ENNReal.ofReal q₂ < lowerDecayRate w.γ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, ∀ hε : 0 < ε, ∀ k : ℕ+,
      ((anovaOptLevelFinset hk hw ε hε k).card : ℝ) ≤
        C * ε ^ (-2 / q₂) * w.γ k ^ (1 / q₂) := by
  obtain ⟨c₂, hc₂, hsum_le⟩ := card_anovaOptLevel_le_sum hk hw_pos hw hq₂_pos hq₂_lam
  let cLam : ℝ := ∑' j : ℕ+, univEigval hk j ^ (1 / q₂)
  have hcLam_nn : 0 ≤ cLam := tsum_nonneg fun j ↦ Real.rpow_nonneg (univEigval_pos hk j).le _
  let K : ℝ := Real.exp (cLam * ∑' j : ℕ+, w.γ j ^ (1 / q₂))
  refine ⟨c₂ * K, mul_pos hc₂ (Real.exp_pos _), fun ε hε k ↦ ?_⟩
  have hwt := (sum_weightSubset_pow_prefix_bounds w hq₂_pos hq₂_gam hcLam_nn k).2
  calc ((anovaOptLevelFinset hk hw ε hε k).card : ℝ)
    _ ≤ c₂ * ε ^ (-2 / q₂) * ∑ u ∈ (prefixI k).powerset.filter (k ∈ ·),
          weightSubset w u ^ (1 / q₂) * cLam ^ (u.card - 1) := hsum_le ε hε k
    _ ≤ c₂ * ε ^ (-2 / q₂) * (K * w.γ k ^ (1 / q₂)) :=
        mul_le_mul_of_nonneg_left hwt (mul_nonneg hc₂.le (Real.rpow_nonneg hε.le _))
    _ = c₂ * K * ε ^ (-2 / q₂) * w.γ k ^ (1 / q₂) := by ring

end LevelCardinalities

/-! ### Upper Complexity Bound for Arbitrary Product Weights (`cost_anovaOpt_le_of_cost_le`) -/

section UpperComplexityBound

variable {D : Type*} [MeasurableSpace D] {ρ : Measure D}
  {H₁ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
  [CompleteSpace H₁] [RKHS ℝ H₁ D ℝ]

private lemma levelSum_term_le [IsProbabilityMeasure ρ] (hk : IsUnivariateKernel ρ H₁)
    {w : ProductWeights} (hw : IsAssump2 hk w) {cost : ℕ → ℝ} {C_lev C_s c_γ p₂ q₂ s : ℝ}
    (hC_lev : 0 < C_lev) (hC_s : 0 < C_s) (hc_γ : 0 < c_γ) (hq₂ : 0 < q₂)
    (hlev : ∀ ε : ℝ, ∀ hε : 0 < ε, ∀ k : ℕ+,
      ((anovaOptLevelFinset hk hw ε hε k).card : ℝ) ≤ C_lev * ε ^ (-2 / q₂) * w.γ k ^ (1 / q₂))
    (hcost : ∀ k : ℕ+, cost k ≤ C_s * (k : ℝ) ^ s)
    (hγ : ∀ k : ℕ+, w.γ k ≤ c_γ * (k : ℝ) ^ (-p₂))
    {ε : ℝ} (hε : 0 < ε) (k : ℕ) (hk0 : 0 < k) :
    ((anovaOptLevelFinset hk hw ε hε k.toPNat').card : ℝ) * cost k ≤
      (C_lev * C_s * c_γ ^ (1 / q₂) * ε ^ (-2 / q₂)) * (k : ℝ) ^ (s - p₂ / q₂) := by
  let kp : ℕ+ := k.toPNat'
  have hkp_coe : (kp : ℕ) = k := toPNat'_val hk0
  have hkp_pos : (0 : ℝ) < (kp : ℝ) := by exact_mod_cast kp.pos
  have hγ_pow : w.γ kp ^ (1 / q₂) ≤ c_γ ^ (1 / q₂) * (kp : ℝ) ^ (-(p₂ / q₂)) := by
    have h1 := Real.rpow_le_rpow (w.γ_nonneg kp) (hγ kp) (one_div_pos.mpr hq₂).le
    rw [Real.mul_rpow hc_γ.le (Real.rpow_nonneg hkp_pos.le _), ← Real.rpow_mul hkp_pos.le] at h1
    exact h1.trans_eq (by congr 2; ring)
  have hγ_nn := w.γ_nonneg kp
  have hc1 : ((anovaOptLevelFinset hk hw ε hε kp).card : ℝ) * cost (kp : ℕ) ≤
      (C_lev * ε ^ (-2 / q₂) * w.γ kp ^ (1 / q₂)) * (C_s * (kp : ℝ) ^ s) := by
    by_cases hck : 0 ≤ cost kp
    · exact mul_le_mul (hlev ε hε kp) (hcost kp) hck (by positivity)
    · exact (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (not_le.mp hck).le).trans
        (by positivity)
  calc ((anovaOptLevelFinset hk hw ε hε kp).card : ℝ) * cost k
    _ = ((anovaOptLevelFinset hk hw ε hε kp).card : ℝ) * cost (kp : ℕ) := by rw [hkp_coe]
    _ ≤ (C_lev * ε ^ (-2 / q₂) * w.γ kp ^ (1 / q₂)) * (C_s * (kp : ℝ) ^ s) := hc1
    _ ≤ (C_lev * ε ^ (-2 / q₂) * (c_γ ^ (1 / q₂) * (kp : ℝ) ^ (-(p₂ / q₂)))) *
          (C_s * (kp : ℝ) ^ s) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hγ_pow (by positivity))
          (by positivity)
    _ = (C_lev * C_s * c_γ ^ (1 / q₂) * ε ^ (-2 / q₂)) * (k : ℝ) ^ (s - p₂ / q₂) := by
        rw [← hkp_coe, show s - p₂ / q₂ = -(p₂ / q₂) + s by ring, Real.rpow_add hkp_pos]; ring

private lemma combine_cost_eps_bound [IsProbabilityMeasure ρ] (hk : IsUnivariateKernel ρ H₁)
    {w : ProductWeights} (hw : IsAssump2 hk w) (hx₀ : Nonempty (DomainX H₁ w)) (cost : ℕ → ℝ)
    {K r ε : ℝ} (p : ℝ) (hε : 0 < ε) (hε1 : ε < 1) (hr : 0 < r) (hK : 0 ≤ K) (hpr : -2 / r ≤ p)
    (hS : (∑ k ∈ Finset.Icc 1 (maxOptLevel hk hw ε hε),
      ((anovaOptLevelFinset hk hw ε hε k.toPNat').card : ℝ) * cost k) ≤ K * ε ^ p) :
    nssCost cost (anovaOptLinAlgo hk hw hx₀ ε hε) ≤ (max (cost 0) 0 + K + 1) * ε ^ (-2 / r) := by
  rw [anovaOptLinAlgo_cost_eq_sum_levels hk hw hx₀ cost hε]; simp only [hε1, ↓reduceIte]
  have hone : 1 ≤ ε ^ (-2 / r) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hε hε1.le
    (by rw [neg_div]; exact neg_nonpos.mpr (div_nonneg zero_le_two hr.le))
  have h1 : max (cost 0) 0 ≤ max (cost 0) 0 * ε ^ (-2 / r) := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hone (le_max_right (cost 0) 0)
  have h2 : K * ε ^ p ≤ K * ε ^ (-2 / r) :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hε hε1.le hpr) hK
  nlinarith [le_max_left (cost 0) 0, Real.rpow_pos_of_pos hε (-2 / r)]

/-- General polynomial upper bound on the NSS cost of $\mathcal{A}_{\mathrm{opt}}$ for any
monotone positive null product weights $\boldsymbol{\gamma}$ with
$d_{\boldsymbol{\gamma}}^{\mathrm{low}} > 1$, $d_{\boldsymbol{\lambda}}^{\mathrm{low}} > 1$,
and cost function $\$(k) \lesssim k^s$: for every
$0 < r < \min(d_{\boldsymbol{\lambda}}^{\mathrm{low}},
d_{\boldsymbol{\gamma}}^{\mathrm{low}} / (1 + s))$,
$\mathrm{cost}(\mathcal{A}_{\mathrm{opt}}) \le C \varepsilon^{-2/r}$ for all
$\varepsilon \in (0, 1)$. -/
theorem cost_anovaOpt_le_of_cost_le [IsProbabilityMeasure ρ] (hk : IsUnivariateKernel ρ H₁)
    {w : ProductWeights} (hw_mono : IsMonotonePosNullSeq w.γ) (hw : IsAssump2 hk w)
    (hx₀ : Nonempty (DomainX H₁ w)) (hw_low : 1 < lowerDecayRate w.γ)
    (hlam_low : 1 < lowerDecayRate (univEigval hk)) {s : ℝ} (hs : 0 < s)
    {cost : ℕ → ℝ} (hcost_le : AsympLe (fun k : ℕ+ ↦ cost k) (fun k : ℕ+ ↦ (k : ℝ) ^ s))
    {r : ℝ} (hr : 0 < r)
    (hr_lt : ENNReal.ofReal r <
      min (lowerDecayRate (univEigval hk)) (lowerDecayRate w.γ / ENNReal.ofReal (1 + s))) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, ∀ hε : 0 < ε, ε < 1 →
      nssCost cost (anovaOptLinAlgo hk hw hx₀ ε hε) ≤ C * ε ^ (-2 / r) := by
  obtain ⟨C_s, hC_s, hcost_bound⟩ := (asympLe_def _ _).mp hcost_le
  have hs1_pos : 0 < 1 + s := by linarith
  have hr_gam_mul : ENNReal.ofReal (r * (1 + s)) < lowerDecayRate w.γ := by
    rw [ENNReal.ofReal_mul hr.le]
    exact (ENNReal.lt_div_iff_mul_lt (Or.inl (ENNReal.ofReal_pos.mpr hs1_pos).ne')
      (Or.inl ENNReal.ofReal_ne_top)).mp (lt_of_lt_of_le hr_lt (min_le_right _ _))
  have hmax_p : ENNReal.ofReal (max (r * (1 + s)) 1) < lowerDecayRate w.γ := by
    rcases le_total (r * (1 + s)) 1 with h | h <;>
      [simpa [max_eq_right h] using hw_low; rwa [max_eq_left h]]
  obtain ⟨p₂, hp₂_gt_enn, hp₂_lt⟩ := exists_real_between_of_ennreal_lt hmax_p
  have hp₂_pos : 0 < p₂ := pos_of_lt_ofReal hp₂_gt_enn
  have hp₂_gt_mul : r * (1 + s) < p₂ :=
    (le_max_left _ _).trans_lt ((ENNReal.ofReal_lt_ofReal_iff hp₂_pos).mp hp₂_gt_enn)
  obtain ⟨c_γ, hc_γ, hγ_le⟩ := (asympLe_def _ _).mp (asympLe_of_lt_lowerDecayRate hw_mono hp₂_lt)
  have h1_min := lt_min hlam_low hw_low
  have hr_gam : ENNReal.ofReal r < lowerDecayRate w.γ :=
    ((ENNReal.ofReal_lt_ofReal_iff (by nlinarith)).mpr (by nlinarith)).trans hp₂_lt
  have hmax_q : ENNReal.ofReal (max 1 r) <
      min (lowerDecayRate (univEigval hk)) (lowerDecayRate w.γ) := by
    rcases le_total 1 r with h | h
    · rw [max_eq_right h]; exact lt_min (lt_of_lt_of_le hr_lt (min_le_left _ _)) hr_gam
    · simpa [max_eq_left h] using h1_min
  by_cases hsplit : max 1 r < p₂ / (1 + s)
  · obtain ⟨q₂, hq₂_gt_enn, hq₂_lt⟩ := exists_real_between_of_ennreal_lt
      (lt_min ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hsplit) hmax_q)
    have hq₂_pos : 0 < q₂ := pos_of_lt_ofReal hq₂_gt_enn
    have hq₂_gt_max : max 1 r < q₂ := (ENNReal.ofReal_lt_ofReal_iff hq₂_pos).mp hq₂_gt_enn
    have hq₂_lt_div : q₂ < p₂ / (1 + s) :=
      (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp (lt_of_lt_of_le hq₂_lt (min_le_left _ _))
    obtain ⟨C_lev, hC_lev, hlev⟩ := card_anovaOptLevel_le hk hw_mono.pos hw hq₂_pos
      ((lt_of_lt_of_le hq₂_lt (min_le_right _ _)).trans_le (min_le_left _ _))
      ((lt_of_lt_of_le hq₂_lt (min_le_right _ _)).trans_le (min_le_right _ _))
    have hexp_gt1 : 1 < p₂ / q₂ - s := by
      have h1 : q₂ * (1 + s) < p₂ := (lt_div_iff₀ hs1_pos).mp hq₂_lt_div
      have h2 : 1 + s < p₂ / q₂ := (lt_div_iff₀ hq₂_pos).mpr (by linarith); linarith
    have hsum_k := summable_pnat_rpow_neg hexp_gt1
    let S_sum : ℝ := ∑' k : ℕ+, (k : ℝ) ^ (-(p₂ / q₂ - s))
    let C₁ : ℝ := C_lev * C_s * c_γ ^ (1 / q₂)
    have hC₁_pos : 0 < C₁ := mul_pos (mul_pos hC_lev hC_s) (Real.rpow_pos_of_pos hc_γ _)
    have hS_nn : 0 ≤ S_sum := tsum_nonneg fun _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _
    refine ⟨max (cost 0) 0 + C₁ * S_sum + 1, by positivity, fun ε hε hε1 ↦
      combine_cost_eps_bound hk hw hx₀ cost (-2 / q₂) hε hε1 hr (mul_nonneg hC₁_pos.le hS_nn)
        (by
          rw [neg_div, neg_div, neg_le_neg_iff]
          exact div_le_div_of_nonneg_left zero_le_two hr
            ((le_max_right _ _).trans_lt hq₂_gt_max).le)
        ?_⟩
    have hinj : Set.InjOn Nat.toPNat' (Finset.Icc 1 (maxOptLevel hk hw ε hε)) :=
      fun a ha b hb heq ↦ by
        have hcoe := congrArg (fun x : ℕ+ ↦ (x : ℕ)) heq
        rwa [toPNat'_val (Finset.mem_Icc.mp ha).1, toPNat'_val (Finset.mem_Icc.mp hb).1] at hcoe
    have h1 : ∑ k ∈ Finset.Icc 1 (maxOptLevel hk hw ε hε),
          ((anovaOptLevelFinset hk hw ε hε k.toPNat').card : ℝ) * cost k ≤
        (C₁ * ε ^ (-2 / q₂)) *
          ∑ k ∈ Finset.Icc 1 (maxOptLevel hk hw ε hε), (k.toPNat' : ℝ) ^ (-(p₂ / q₂ - s)) := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k hk_mem ↦ ?_
      have hk0 := (Finset.mem_Icc.mp hk_mem).1
      exact (levelSum_term_le hk hw hC_lev hC_s hc_γ hq₂_pos hlev hcost_bound hγ_le hε k hk0
        ).trans_eq (by
          rw [toPNat'_val hk0]; dsimp only [C₁]; rw [show s - p₂ / q₂ = -(p₂ / q₂ - s) by ring])
    have h2 : ∑ k ∈ Finset.Icc 1 (maxOptLevel hk hw ε hε),
          (k.toPNat' : ℝ) ^ (-(p₂ / q₂ - s)) ≤ S_sum := by
      rw [← Finset.sum_image (f := fun x : ℕ+ ↦ (x : ℝ) ^ (-(p₂ / q₂ - s))) hinj]
      exact hsum_k.sum_le_tsum _ fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _
    exact h1.trans ((mul_le_mul_of_nonneg_left h2
      (mul_nonneg hC₁_pos.le (Real.rpow_nonneg hε.le _))).trans_eq (by ring))
  · push Not at hsplit
    have hp₂_div_le1 : p₂ / (1 + s) ≤ 1 := by
      rcases le_max_iff.mp hsplit with hle1 | hler
      · exact hle1
      · exact False.elim (((lt_div_iff₀ hs1_pos).mpr hp₂_gt_mul).not_ge hler)
    obtain ⟨q₂, hq₂_gt_enn, hq₂_lt⟩ := exists_real_between_of_ennreal_lt h1_min
    have hq₂_pos : 0 < q₂ := pos_of_lt_ofReal hq₂_gt_enn
    have hq₂_gt1 : 1 < q₂ := (ENNReal.ofReal_lt_ofReal_iff hq₂_pos).mp (by simpa using hq₂_gt_enn)
    obtain ⟨C_lev, hC_lev, hlev⟩ := card_anovaOptLevel_le hk hw_mono.pos hw hq₂_pos
      (lt_of_lt_of_le hq₂_lt (min_le_left _ _)) (lt_of_lt_of_le hq₂_lt (min_le_right _ _))
    obtain ⟨C_m, hC_m, hm_le⟩ := maxOptLevel_upper_bound hk hw_mono hw hp₂_pos hp₂_lt
    let α : ℝ := s - p₂ / q₂
    have hα_gt : -1 < α := by
      have hmul_q : p₂ < q₂ * (1 + s) := (div_lt_iff₀ hs1_pos).mp (hp₂_div_le1.trans_lt hq₂_gt1)
      have : p₂ / q₂ < 1 + s := (div_lt_iff₀ hq₂_pos).mpr (by linarith)
      dsimp only [α]; linarith
    have h1α_pos : 0 < 1 + α := by linarith
    let C₁ : ℝ := C_lev * C_s * c_γ ^ (1 / q₂)
    let C₂ : ℝ := 1 + 1 / (1 + α)
    have hC₁_pos : 0 < C₁ := mul_pos (mul_pos hC_lev hC_s) (Real.rpow_pos_of_pos hc_γ _)
    refine ⟨max (cost 0) 0 + C₁ * C₂ * C_m ^ (1 + α) + 1, by positivity, fun ε hε hε1 ↦
      combine_cost_eps_bound hk hw hx₀ cost (-2 * (1 + s) / p₂) hε hε1 hr (by positivity) (by
        have hdiv : 2 * (1 + s) / p₂ ≤ 2 / r := (div_le_div_iff₀ hp₂_pos hr).mpr (by nlinarith)
        rw [show -2 * (1 + s) / p₂ = -(2 * (1 + s) / p₂) by ring, show -2 / r = -(2 / r) by ring]
        linarith) ?_⟩
    have hm_rpow : ((maxOptLevel hk hw ε hε : ℕ) : ℝ) ^ (1 + α) ≤
        C_m ^ (1 + α) * ε ^ (-2 * (1 + α) / p₂) := by
      have h1 := Real.rpow_le_rpow (Nat.cast_nonneg _) (hm_le ε hε) h1α_pos.le
      rw [Real.mul_rpow hC_m.le (Real.rpow_nonneg hε.le _), ← Real.rpow_mul hε.le] at h1
      exact h1.trans_eq (by congr 2; ring)
    calc ∑ k ∈ Finset.Icc 1 (maxOptLevel hk hw ε hε),
          ((anovaOptLevelFinset hk hw ε hε k.toPNat').card : ℝ) * cost k
      _ ≤ (C₁ * ε ^ (-2 / q₂)) * ∑ k ∈ Finset.Icc 1 (maxOptLevel hk hw ε hε), (k : ℝ) ^ α := by
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum fun k hk_mem ↦ levelSum_term_le hk hw hC_lev hC_s hc_γ hq₂_pos
            hlev hcost_bound hγ_le hε k (Finset.mem_Icc.mp hk_mem).1
      _ ≤ (C₁ * ε ^ (-2 / q₂)) * (C₂ * (C_m ^ (1 + α) * ε ^ (-2 * (1 + α) / p₂))) :=
          mul_le_mul_of_nonneg_left ((sum_Icc_rpow_le hα_gt _).trans
            (mul_le_mul_of_nonneg_left hm_rpow (by positivity)))
            (mul_nonneg hC₁_pos.le (Real.rpow_nonneg hε.le _))
      _ = (C₁ * C₂ * C_m ^ (1 + α)) * (ε ^ (-2 / q₂) * ε ^ (-2 * (1 + α) / p₂)) := by ring
      _ = (C₁ * C₂ * C_m ^ (1 + α)) * ε ^ (-2 * (1 + s) / p₂) := by
          rw [← Real.rpow_add hε]; congr 2; dsimp only [α]; field_simp; ring

end UpperComplexityBound

end Papers.arxiv_2301_13177
