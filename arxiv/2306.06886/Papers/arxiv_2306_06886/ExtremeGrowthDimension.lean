module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Brown-Sarre, Gerardo González Robert,
   Mumtaz Hussain, "Metrical properties of weighted products of consecutive L\"uroth digits",
   arXiv:2306.06886 (arXiv:2306.06886v1), https://arxiv.org/abs/2306.06886v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_06886.LuczakSingleDigit
public import Papers.arxiv_2306_06886.SingleDigitDimension

/-!
# Hausdorff Dimension of Lüroth Limsup Sets in Extreme and Single-Digit Growth Regimes

This module formalizes Shen's Hausdorff dimension theorem for unweighted Lüroth limsup sets
$\mathcal{E}(\Psi)$ and the Hausdorff dimension theorem for weighted products of consecutive
Lüroth digits $\mathcal{E}_{\mathbf{t}}(\Psi)$ in the extreme growth regimes $B = 1$ and
$B = \infty$ from Sections 1 and 4 of Brown-Sarre, González Robert, and Hussain
(`arXiv:2306.06886v1`), proved under standard Lean axioms:

* **Theorem 1.2** (`\label{TEO:WAWU:L}`, Shen 2017 Theorem 4.2): complete determination of
  $\dim_{\mathrm{H}} \mathcal{E}(\Psi)$ across $B = 1$ ($\dim_{\mathrm{H}} = 1$),
  $1 < B < \infty$ ($\dim_{\mathrm{H}} = s(B)$, the unique positive solution of
  $\sum_{k=2}^{\infty} (B k (k - 1))^{-s} = 1$), and $B = \infty$
  ($\dim_{\mathrm{H}} = (b + 1)^{-1}$, including $b = 1 \mapsto 1/2$,
  $1 < b < \infty \mapsto 1/(b + 1)$, and $b = \infty \mapsto 0$).
* **Theorem 1.5**: for every $m \ge 1$ and $\mathbf{t} \in \mathbb{R}_{>0}^m$,
  $\dim_{\mathrm{H}} \mathcal{E}_{\mathbf{t}}(\Psi) = 1$ when $B = 1$, and
  $\dim_{\mathrm{H}} \mathcal{E}_{\mathbf{t}}(\Psi) = (b + 1)^{-1}$ when $B = \infty$.

## Main declarations

* `Papers.arxiv_2306_06886.dimH_lurothLimsupSet_eq_one_of_lowerGrowthRate_eq_one`,
  `Papers.arxiv_2306_06886.dimH_lurothLimsupSet_eq_of_lowerGrowthRate_eq_ofReal`,
  `Papers.arxiv_2306_06886.dimH_lurothLimsupSet_eq_singlePressureRoot_of_ofReal`,
  `Papers.arxiv_2306_06886.dimH_lurothLimsupSet_eq_of_lowerGrowthRate_eq_top`,
  `Papers.arxiv_2306_06886.dimH_lurothLimsupSet_eq_half_of_top_one`,
  `Papers.arxiv_2306_06886.dimH_lurothLimsupSet_eq_of_top_ofReal`,
  `Papers.arxiv_2306_06886.dimH_lurothLimsupSet_eq_zero_of_top_top`:
  Hausdorff dimension of $\mathcal{E}(\Psi)$ across all regimes of $(B, b)$ (Theorem 1.2).
* `Papers.arxiv_2306_06886.lurothLimsupSet_rpow_subset_weightedLurothSet`,
  `Papers.arxiv_2306_06886.dimH_weightedLurothSet_eq_one_of_lowerGrowthRate_eq_one`,
  `Papers.arxiv_2306_06886.dimH_weightedLurothSet_eq_of_lowerGrowthRate_eq_top`,
  `Papers.arxiv_2306_06886.dimH_weightedLurothSet_eq_half_of_top_one`,
  `Papers.arxiv_2306_06886.dimH_weightedLurothSet_eq_of_top_ofReal`,
  `Papers.arxiv_2306_06886.dimH_weightedLurothSet_eq_zero_of_top_top`:
  Hausdorff dimension of $\mathcal{E}_{\mathbf{t}}(\Psi)$ for $B = 1$ and $B = \infty$
  (Theorem 1.5).

## Source correspondence

* Section 1 (`\label{TEO:WAWU:L}`, lines 87–113): Hausdorff dimension of $\mathcal{E}(\Psi)$
  (`dimH_lurothLimsupSet_eq_one_of_lowerGrowthRate_eq_one`,
  `dimH_lurothLimsupSet_eq_of_lowerGrowthRate_eq_ofReal`,
  `dimH_lurothLimsupSet_eq_of_lowerGrowthRate_eq_top`, and explicit subcases for $b = 1$,
  $1 < b < \infty$, $b = \infty$).
* Section 1 (`\label{TEO:02}`, lines 167–177) and Section 4 (`\label{SEC:PROOF:TEO:02}`,
  lines 691–812): Hausdorff dimension of $\mathcal{E}_{\mathbf{t}}(\Psi)$ for $B = 1$ and
  $B = \infty$ (`dimH_weightedLurothSet_eq_one_of_lowerGrowthRate_eq_one`,
  `dimH_weightedLurothSet_eq_of_lowerGrowthRate_eq_top`, and explicit subcases for $b = 1$,
  $1 < b < \infty$, $b = \infty$).

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2306_06886

/-! ### 1. Auxiliary Limsup-Set, Growth-Rate, and Product Estimates -/

private lemma dimH_le_one_real (s : Set ℝ) : dimH s ≤ 1 :=
  (dimH_mono (Set.subset_univ s)).trans_eq Real.dimH_univ

private lemma lurothLimsupSet_subset_of_eventually_le {Ψ₁ Ψ₂ : ℕ → ℝ}
    (h : ∀ᶠ n in atTop, Ψ₁ n ≤ Ψ₂ n) : lurothLimsupSet Ψ₂ ⊆ lurothLimsupSet Ψ₁ := by
  intro x hx
  rw [mem_lurothLimsupSet_iff_frequently] at hx ⊢
  exact ⟨hx.1, (hx.2.and_eventually h).mono fun _ ⟨h1, h2⟩ ↦ h2.trans h1⟩

private lemma expLurothStrictSetAlong_subset_lurothLimsupSet {B : ℝ} {Ψ : ℕ → ℝ} :
    expLurothStrictSetAlong B {n : ℕ | 1 ≤ n ∧ Ψ n ≤ B ^ n} ⊆ lurothLimsupSet Ψ := by
  intro x hx
  rw [mem_expLurothStrictSetAlong_iff] at hx
  rw [mem_lurothLimsupSet_iff]
  refine ⟨hx.1, hx.2.mono ?_⟩
  rintro n ⟨hS, hn1, hlt⟩
  exact ⟨hn1, hS.2.trans hlt.le⟩

private lemma ofReal_expLurothDim_le_dimH_lurothLimsupSet_of_lowerGrowthRate_lt {Ψ : ℕ → ℝ}
    {B' : ℝ} (hB' : 1 < B') (h : lowerGrowthRate Ψ < ENNReal.ofReal B') :
    ENNReal.ofReal (expLurothDim B') ≤ dimH (lurothLimsupSet Ψ) := by
  have hinf := infinite_le_pow_of_lowerGrowthRate_lt (zero_lt_one.trans hB') h
  rw [expLurothDim_eq_singlePressureRoot hB']
  exact (singlePressureRoot_le_dimH_expLurothStrictSetAlong hB' hinf).trans
    (dimH_mono expLurothStrictSetAlong_subset_lurothLimsupSet)

private lemma dimH_lurothLimsupSet_le_ofReal_expLurothDim_of_lt_lowerGrowthRate {Ψ : ℕ → ℝ}
    {B'' : ℝ} (hB'' : 1 < B'') (h : ENNReal.ofReal B'' < lowerGrowthRate Ψ) :
    dimH (lurothLimsupSet Ψ) ≤ ENNReal.ofReal (expLurothDim B'') := by
  have hev := eventually_pow_lt_of_lt_lowerGrowthRate (zero_lt_one.trans hB'') h
  have hsub := lurothLimsupSet_subset_of_eventually_le (hev.mono fun _ hn ↦ hn.le)
  rw [expLurothDim_eq_singlePressureRoot hB'', ← dimH_lurothLimsupSet_pow_eq hB'']
  exact dimH_mono hsub

private lemma lowerGrowthRate_congr {Ψ₁ Ψ₂ : ℕ → ℝ} (h : Ψ₁ =ᶠ[atTop] Ψ₂) :
    lowerGrowthRate Ψ₁ = lowerGrowthRate Ψ₂ := by
  rw [lowerGrowthRate_def, lowerGrowthRate_def, lowerGrowthLog_def, lowerGrowthLog_def]
  congr 1
  refine Filter.liminf_congr ?_
  filter_upwards [(tendsto_add_atTop_nat 1).eventually h] with k hk
  rw [hk]

private lemma weightedLurothSet_congr {m : ℕ} (t : Fin m → ℝ) {Ψ₁ Ψ₂ : ℕ → ℝ}
    (h : Ψ₁ =ᶠ[atTop] Ψ₂) : weightedLurothSet t Ψ₁ = weightedLurothSet t Ψ₂ := by
  ext x
  simp only [mem_weightedLurothSet_iff_frequently]
  exact and_congr_right fun _ ↦ Filter.frequently_congr (h.mono fun _ hn ↦ by rw [hn])

private lemma one_le_lurothDigit_rpow {x : ℝ} (hx : x ∈ Set.Ioc 0 1) {n : ℕ} (hn : 1 ≤ n)
    {r : ℝ} (hr : 0 < r) : (1 : ℝ) ≤ (lurothDigit n x : ℝ) ^ r := by
  have hd : (2 : ℝ) ≤ (lurothDigit n x : ℝ) := by exact_mod_cast two_le_lurothDigit hx hn
  exact Real.one_le_rpow (by linarith) hr.le

private lemma lurothDigit_zero_rpow_le_prod {m : ℕ} [NeZero m] {t : Fin m → ℝ}
    (ht : ∀ i, 0 < t i) {x : ℝ} (hx : x ∈ Set.Ioc 0 1) {n : ℕ} (hn : 1 ≤ n) :
    (lurothDigit n x : ℝ) ^ (t 0) ≤ ∏ i : Fin m, (lurothDigit (n + i.1) x : ℝ) ^ (t i) := by
  have h1 : ∀ i : Fin m, (1 : ℝ) ≤ (lurothDigit (n + i.1) x : ℝ) ^ (t i) :=
    fun i ↦ one_le_lurothDigit_rpow hx (by omega) (ht i)
  have hprod_ge1 : (1 : ℝ) ≤
      ∏ i ∈ Finset.univ.erase (0 : Fin m), (lurothDigit (n + i.1) x : ℝ) ^ (t i) := by
    calc
      (1 : ℝ) = ∏ _i ∈ Finset.univ.erase (0 : Fin m), (1 : ℝ) := by simp
      _ ≤ ∏ i ∈ Finset.univ.erase (0 : Fin m), (lurothDigit (n + i.1) x : ℝ) ^ (t i) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ zero_le_one) fun i _ ↦ h1 i
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (0 : Fin m))]
  simpa using le_mul_of_one_le_right (zero_le_one.trans (h1 0)) hprod_ge1

private lemma exists_factor_ge_of_pow_le_prod {m : ℕ} [NeZero m] {f : Fin m → ℝ}
    (hf : ∀ i, 0 ≤ f i) {M : ℝ} (hM : M ^ m ≤ ∏ i : Fin m, f i) :
    ∃ i : Fin m, M ≤ f i := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty f
  refine ⟨i, ?_⟩
  have hprod : ∏ j : Fin m, f j ≤ (f i) ^ m := by
    calc
      ∏ j : Fin m, f j ≤ ∏ _j : Fin m, f i :=
        Finset.prod_le_prod₀ (fun j _ ↦ hf j) (fun j _ ↦ hi ▸ Finset.le_sup' f (Finset.mem_univ j))
      _ = (f i) ^ m := by simp
  exact le_of_pow_le_pow_left₀ (NeZero.ne m) (hf i) (hM.trans hprod)

private lemma inv_ofReal_add_one {b : ℝ} (hb : 0 ≤ b) :
    (ENNReal.ofReal b + 1)⁻¹ = ENNReal.ofReal (1 / (b + 1)) := by
  rw [one_div, ENNReal.ofReal_inv_of_pos (by linarith), ENNReal.ofReal_add hb zero_le_one,
    ENNReal.ofReal_one]

private lemma inv_one_add_one : (1 + 1 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2) := by
  calc
    (1 + 1 : ℝ≥0∞)⁻¹ = (ENNReal.ofReal 1 + 1)⁻¹ := by rw [ENNReal.ofReal_one]
    _ = ENNReal.ofReal (1 / (1 + 1)) := inv_ofReal_add_one zero_le_one
    _ = ENNReal.ofReal (1 / 2) := by norm_num

private lemma tendsto_add_one_div_succ (b : ℝ) :
    Tendsto (fun k : ℕ ↦ b + 1 / ((k + 1 : ℕ) : ℝ)) atTop (𝓝 b) := by
  have h0 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  simpa using tendsto_const_nhds.add h0

private lemma tendsto_sub_div_add_two (b : ℝ) :
    Tendsto (fun k : ℕ ↦ b - (b - 1) / ((k + 2 : ℕ) : ℝ)) atTop (𝓝 b) := by
  have h0 : Tendsto (fun k : ℕ ↦ (b - 1) / ((k + 2 : ℕ) : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2))
  simpa using tendsto_const_nhds.sub h0

/-- Inclusion $\mathcal{E}(\Psi^{1 / t_0}) \subseteq \mathcal{E}_{\mathbf{t}}(\Psi)$ for positive
weights $\mathbf{t} \in \mathbb{R}_{>0}^m$ and positive $\Psi$ on $n \ge 1$. -/
theorem lurothLimsupSet_rpow_subset_weightedLurothSet {m : ℕ} [NeZero m] {t : Fin m → ℝ}
    (ht : ∀ i, 0 < t i) {Ψ : ℕ → ℝ} (hΨ : ∀ n ≥ 1, 0 < Ψ n) :
    lurothLimsupSet (fun n ↦ (Ψ n) ^ (1 / t 0)) ⊆ weightedLurothSet t Ψ := by
  intro x hx
  rw [mem_lurothLimsupSet_iff] at hx
  rw [mem_weightedLurothSet_iff]
  refine ⟨hx.1, hx.2.mono ?_⟩
  rintro n ⟨hn1, hle⟩
  refine ⟨hn1, ?_⟩
  have hpow : Ψ n ≤ (lurothDigit n x : ℝ) ^ (t 0) := by
    calc
      Ψ n = ((Ψ n) ^ (1 / t 0)) ^ (t 0) := by
        rw [← Real.rpow_mul (hΨ n hn1).le, one_div_mul_cancel (ht 0).ne', Real.rpow_one]
      _ ≤ (lurothDigit n x : ℝ) ^ (t 0) :=
        Real.rpow_le_rpow (Real.rpow_nonneg (hΨ n hn1).le _) hle (ht 0).le
  exact hpow.trans (lurothDigit_zero_rpow_le_prod ht hx.1 hn1)

/-! ### 2. Extreme-Growth Dimension Bounds for $\mathcal{E}_{\mathbf{t}}(\Psi)$ at $B = \infty$ -/

private lemma ofReal_inv_add_one_le_dimH_weightedLurothSet {m : ℕ} [NeZero m] {t : Fin m → ℝ}
    (ht : ∀ i, 0 < t i) {Ψ : ℕ → ℝ} {c : ℝ} (hc : 1 < c)
    (hlt : lowerIteratedGrowthRate Ψ < ENNReal.ofReal c) :
    ENNReal.ofReal (1 / (c + 1)) ≤ dimH (weightedLurothSet t Ψ) := by
  let a : ℝ := Real.exp (1 / t 0)
  have ha : 1 < a := Real.one_lt_exp_iff.mpr (div_pos zero_lt_one (ht 0))
  have hinf := infinite_le_exp_pow_of_lowerIteratedGrowthRate_lt (zero_lt_one.trans hc) hlt
  have hsub : luczakAllSet a c ⊆ weightedLurothSet t Ψ := by
    intro x hx
    rw [mem_luczakAllSet_iff] at hx
    rw [mem_weightedLurothSet_iff]
    refine ⟨hx.1, hinf.mono ?_⟩
    rintro n ⟨hn1, hΨn⟩
    refine ⟨hn1, ?_⟩
    have hdig : Real.exp ((1 / t 0) * c ^ n) ≤ (lurothDigit n x : ℝ) := by
      simpa [a, ← Real.exp_mul] using hx.2 n hn1
    have hpow : Real.exp (c ^ n) ≤ (lurothDigit n x : ℝ) ^ (t 0) := by
      calc
        Real.exp (c ^ n) = (Real.exp ((1 / t 0) * c ^ n)) ^ (t 0) := by
          rw [← Real.exp_mul]
          congr 1
          field_simp [(ht 0).ne']
        _ ≤ (lurothDigit n x : ℝ) ^ (t 0) :=
          Real.rpow_le_rpow (Real.exp_pos _).le hdig (ht 0).le
    exact hΨn.trans (hpow.trans (lurothDigit_zero_rpow_le_prod ht hx.1 hn1))
  rw [← dimH_luczakAllSet ha hc]
  exact dimH_mono hsub

private lemma dimH_weightedLurothSet_le_ofReal_inv_add_one {m : ℕ} [NeZero m] {t : Fin m → ℝ}
    (ht : ∀ i, 0 < t i) {Ψ : ℕ → ℝ} {c : ℝ} (hc : 1 < c)
    (hlt : ENNReal.ofReal c < lowerIteratedGrowthRate Ψ) :
    dimH (weightedLurothSet t Ψ) ≤ ENNReal.ofReal (1 / (c + 1)) := by
  let T : ℝ := maxWeight t
  have hT_pos : 0 < T := maxWeight_pos ht
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
  have hc_pos : 0 < c := zero_lt_one.trans hc
  let a : Fin m → ℝ := fun i ↦ Real.exp (1 / ((m : ℝ) * T * c ^ i.1))
  have ha : ∀ i : Fin m, 1 < a i := fun i ↦
    Real.one_lt_exp_iff.mpr
      (div_pos zero_lt_one (mul_pos (mul_pos hm_pos hT_pos) (pow_pos hc_pos _)))
  have hev := eventually_exp_pow_le_of_lt_lowerIteratedGrowthRate hc_pos hlt
  have hsub : weightedLurothSet t Ψ ⊆ ⋃ i : Fin m, luczakInfOftenSet (a i) c := by
    intro x hx
    rw [mem_weightedLurothSet_iff_frequently] at hx
    have hfreq : ∃ᶠ n in atTop,
        1 ≤ n ∧ Real.exp (c ^ n) ≤ ∏ i : Fin m, (lurothDigit (n + i.1) x : ℝ) ^ (t i) :=
      (hx.2.and_eventually ((eventually_ge_atTop 1).and hev)).mono fun _ ⟨h1, hn1, h2⟩ ↦
        ⟨hn1, h2.trans h1⟩
    have hfreq_ex : ∃ᶠ n in atTop, ∃ i : Fin m,
        1 ≤ n ∧ (a i) ^ (c ^ (n + i.1)) ≤ (lurothDigit (n + i.1) x : ℝ) := by
      refine hfreq.mono fun n ⟨hn1, hprod⟩ ↦ ?_
      have hM : (Real.exp (c ^ n / (m : ℝ))) ^ m ≤
          ∏ i : Fin m, (lurothDigit (n + i.1) x : ℝ) ^ (t i) := by
        rw [← Real.exp_nat_mul, mul_div_cancel₀ _ hm_pos.ne']
        exact hprod
      obtain ⟨i, hi⟩ := exists_factor_ge_of_pow_le_prod
        (fun i ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _) hM
      refine ⟨i, hn1, ?_⟩
      have hd1 : (1 : ℝ) ≤ (lurothDigit (n + i.1) x : ℝ) := by
        have := two_le_lurothDigit hx.1 (by omega : 1 ≤ n + i.1)
        exact_mod_cast (by omega : 1 ≤ lurothDigit (n + i.1) x)
      have hiT : Real.exp (c ^ n / (m : ℝ)) ≤ (lurothDigit (n + i.1) x : ℝ) ^ T :=
        hi.trans (Real.rpow_le_rpow_of_exponent_le hd1 (le_maxWeight t i))
      have hpow : (Real.exp (c ^ n / (m : ℝ))) ^ (1 / T) ≤ (lurothDigit (n + i.1) x : ℝ) := by
        calc
          (Real.exp (c ^ n / (m : ℝ))) ^ (1 / T)
            ≤ ((lurothDigit (n + i.1) x : ℝ) ^ T) ^ (1 / T) :=
              Real.rpow_le_rpow (Real.exp_pos _).le hiT (div_nonneg zero_le_one hT_pos.le)
          _ = (lurothDigit (n + i.1) x : ℝ) := by
              rw [← Real.rpow_mul (zero_le_one.trans hd1), mul_one_div_cancel hT_pos.ne',
                Real.rpow_one]
      have hlhs : (a i) ^ (c ^ (n + i.1)) = (Real.exp (c ^ n / (m : ℝ))) ^ (1 / T) := by
        dsimp [a]
        rw [← Real.exp_mul, ← Real.exp_mul]
        congr 1
        rw [pow_add]
        have hci : c ^ i.1 ≠ 0 := (pow_pos hc_pos i.1).ne'
        field_simp [hm_pos.ne', hT_pos.ne', hci]
      rwa [hlhs]
    have hinf_union : (⋃ i : Fin m,
        {n : ℕ | 1 ≤ n ∧ (a i) ^ (c ^ (n + i.1)) ≤ (lurothDigit (n + i.1) x : ℝ)}).Infinite := by
      rw [← Nat.frequently_atTop_iff_infinite]
      exact hfreq_ex.mono fun _ ⟨i, hi⟩ ↦ Set.mem_iUnion.mpr ⟨i, hi⟩
    have hex_i : ∃ i : Fin m,
        {n : ℕ | 1 ≤ n ∧ (a i) ^ (c ^ (n + i.1)) ≤ (lurothDigit (n + i.1) x : ℝ)}.Infinite := by
      by_contra hall
      push Not at hall
      exact hinf_union (Set.finite_iUnion hall)
    obtain ⟨i, hi_inf⟩ := hex_i
    refine Set.mem_iUnion.mpr ⟨i, mem_luczakInfOftenSet_iff.mpr ⟨hx.1, ?_⟩⟩
    have himg : ((· + i.1) '' {n : ℕ | 1 ≤ n ∧
        (a i) ^ (c ^ (n + i.1)) ≤ (lurothDigit (n + i.1) x : ℝ)}).Infinite :=
      hi_inf.image (add_left_injective i.1).injOn
    exact himg.mono (by
      rintro _ ⟨n, ⟨hn1, hle⟩, rfl⟩
      exact ⟨hn1.trans (Nat.le_add_right n i.1), hle⟩)
  calc
    dimH (weightedLurothSet t Ψ) ≤ dimH (⋃ i : Fin m, luczakInfOftenSet (a i) c) := dimH_mono hsub
    _ = ⨆ i : Fin m, dimH (luczakInfOftenSet (a i) c) := dimH_iUnion _
    _ ≤ ENNReal.ofReal (1 / (c + 1)) := iSup_le fun i ↦ (dimH_luczakInfOftenSet (ha i) hc).le

private lemma dimH_weightedLurothSet_le_half_of_lowerGrowthRate_eq_top {m : ℕ} [NeZero m]
    {t : Fin m → ℝ} (ht : ∀ i, 0 < t i) {Ψ : ℕ → ℝ} (hB : lowerGrowthRate Ψ = ⊤) :
    dimH (weightedLurothSet t Ψ) ≤ ENNReal.ofReal (1 / 2) := by
  let T : ℝ := maxWeight t
  have hT_pos : 0 < T := maxWeight_pos ht
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
  have hbound : ∀ A' : ℝ, 1 < A' →
      dimH (weightedLurothSet t Ψ) ≤ ENNReal.ofReal (expLurothDim A') := by
    intro A' hA'
    have hA'_pos : 0 < A' := zero_lt_one.trans hA'
    let A : ℝ := A' ^ (2 * (m : ℝ) * T)
    have hA_gt1 : 1 < A := Real.one_lt_rpow hA' (by positivity)
    have hev := eventually_pow_lt_of_lowerGrowthRate_eq_top hB (zero_lt_one.trans hA_gt1)
    have hsub : weightedLurothSet t Ψ ⊆ lurothLimsupSet (fun k ↦ A' ^ k) := by
      intro x hx
      rw [mem_weightedLurothSet_iff_frequently] at hx
      rw [mem_lurothLimsupSet_iff_frequently]
      refine ⟨hx.1, Filter.frequently_atTop.mpr fun N ↦ ?_⟩
      have hcomb := hx.2.and_eventually ((eventually_ge_atTop (max m N)).and hev)
      obtain ⟨n, _, hprod, hmn, hAn⟩ := Filter.frequently_atTop.mp hcomb 0
      have hmn_le : m ≤ n := (le_max_left m N).trans hmn
      have hN_le : N ≤ n := (le_max_right m N).trans hmn
      have hm1 : 1 ≤ m := NeZero.one_le
      have hM_eq : ((A' ^ (2 * n)) ^ T) ^ m = A ^ n := by
        dsimp [A]
        rw [← Real.rpow_natCast A' (2 * n), ← Real.rpow_mul hA'_pos.le,
          ← Real.rpow_natCast _ m, ← Real.rpow_mul hA'_pos.le,
          ← Real.rpow_natCast _ n, ← Real.rpow_mul hA'_pos.le]
        congr 1
        push_cast
        ring
      have hM_le : ((A' ^ (2 * n)) ^ T) ^ m ≤
          ∏ i : Fin m, (lurothDigit (n + i.1) x : ℝ) ^ (t i) := by
        rw [hM_eq]
        exact hAn.le.trans hprod
      obtain ⟨i, hi⟩ := exists_factor_ge_of_pow_le_prod
        (fun i ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _) hM_le
      have hd1 : (1 : ℝ) ≤ (lurothDigit (n + i.1) x : ℝ) := by
        have := two_le_lurothDigit hx.1 (by omega : 1 ≤ n + i.1)
        exact_mod_cast (by omega : 1 ≤ lurothDigit (n + i.1) x)
      have hiT : (A' ^ (2 * n)) ^ T ≤ (lurothDigit (n + i.1) x : ℝ) ^ T :=
        hi.trans (Real.rpow_le_rpow_of_exponent_le hd1 (le_maxWeight t i))
      have h2n : A' ^ (2 * n) ≤ (lurothDigit (n + i.1) x : ℝ) :=
        (Real.rpow_le_rpow_iff (pow_nonneg hA'_pos.le _) (Nat.cast_nonneg _) hT_pos).mp hiT
      refine ⟨n + i.1, by omega, ?_⟩
      exact (pow_le_pow_right₀ hA'.le (by have := i.2; omega : n + i.1 ≤ 2 * n)).trans h2n
    rw [expLurothDim_eq_singlePressureRoot hA', ← dimH_lurothLimsupSet_pow_eq hA']
    exact dimH_mono hsub
  have hu_tend : Tendsto (fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)
  have htend : Tendsto (fun k : ℕ ↦ ENNReal.ofReal (expLurothDim ((k + 2 : ℕ) : ℝ))) atTop
      (𝓝 (ENNReal.ofReal (1 / 2))) :=
    ENNReal.tendsto_ofReal (tendsto_expLurothDim_atTop.comp hu_tend)
  exact ge_of_tendsto htend (Eventually.of_forall fun k ↦
    hbound ((k + 2 : ℕ) : ℝ) (by exact_mod_cast (by omega : 1 < k + 2)))

/-! ### 3. Theorem 1.5: Hausdorff Dimension of $\mathcal{E}_{\mathbf{t}}(\Psi)$
for $B = \infty$ -/

/-- **Theorem 1.5 ($B = \infty$, unified form)**: for every $m \ge 1$ and
$\mathbf{t} \in \mathbb{R}_{>0}^m$, if $B(\Psi) = \infty$, then
$\dim_{\mathrm{H}} \mathcal{E}_{\mathbf{t}}(\Psi) = (b(\Psi) + 1)^{-1}$. -/
theorem dimH_weightedLurothSet_eq_of_lowerGrowthRate_eq_top {m : ℕ} [NeZero m] {t : Fin m → ℝ}
    (ht : ∀ i, 0 < t i) {Ψ : ℕ → ℝ} (hB : lowerGrowthRate Ψ = ⊤) :
    dimH (weightedLurothSet t Ψ) = (lowerIteratedGrowthRate Ψ + 1)⁻¹ := by
  have hb_ge1 : 1 ≤ lowerIteratedGrowthRate Ψ :=
    one_le_lowerIteratedGrowthRate_of_lowerGrowthRate_eq_top hB
  refine le_antisymm ?_ ?_
  · rcases eq_or_ne (lowerIteratedGrowthRate Ψ) 1 with hb1 | hb_ne1
    · rw [hb1, inv_one_add_one]
      exact dimH_weightedLurothSet_le_half_of_lowerGrowthRate_eq_top ht hB
    · rcases eq_or_ne (lowerIteratedGrowthRate Ψ) ⊤ with hbtop | hb_netop
      · rw [hbtop, top_add, ENNReal.inv_top]
        have hc_tend : Tendsto (fun k : ℕ ↦ (1 : ℝ) / (((k + 2 : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            ((tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)).atTop_add
              tendsto_const_nhds)
        have htend : Tendsto (fun k : ℕ ↦ ENNReal.ofReal (1 / (((k + 2 : ℕ) : ℝ) + 1))) atTop
            (𝓝 0) := by
          simpa [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hc_tend
        exact ge_of_tendsto htend (Eventually.of_forall fun k ↦
          dimH_weightedLurothSet_le_ofReal_inv_add_one ht
            (by exact_mod_cast (by omega : 1 < k + 2))
            (by rw [hbtop]; exact ENNReal.ofReal_lt_top))
      · let b : ℝ := (lowerIteratedGrowthRate Ψ).toReal
        have hb_eq : ENNReal.ofReal b = lowerIteratedGrowthRate Ψ := ENNReal.ofReal_toReal hb_netop
        have hb_gt1 : 1 < b := by
          have h1 : 1 < lowerIteratedGrowthRate Ψ := lt_of_le_of_ne hb_ge1 hb_ne1.symm
          simpa [b] using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hb_netop).mpr h1
        let c : ℕ → ℝ := fun k ↦ b - (b - 1) / ((k + 2 : ℕ) : ℝ)
        have hcont : ContinuousAt (fun u : ℝ ↦ 1 / (u + 1)) b :=
          continuousAt_const.div (continuousAt_id.add continuousAt_const) (by linarith)
        have htend : Tendsto (fun k : ℕ ↦ ENNReal.ofReal (1 / (c k + 1))) atTop
            (𝓝 (ENNReal.ofReal (1 / (b + 1)))) :=
          ENNReal.tendsto_ofReal (hcont.tendsto.comp (tendsto_sub_div_add_two b))
        rw [← hb_eq, inv_ofReal_add_one (zero_le_one.trans hb_gt1.le)]
        refine ge_of_tendsto htend (Eventually.of_forall fun k ↦ ?_)
        have hck_gt1 : 1 < c k := by
          have hdiv : (b - 1) / ((k + 2 : ℕ) : ℝ) < b - 1 :=
            div_lt_self (sub_pos.mpr hb_gt1) (by exact_mod_cast (by omega : 1 < k + 2))
          dsimp [c]; linarith
        have hck_ltb : c k < b := by
          have hdiv : 0 < (b - 1) / ((k + 2 : ℕ) : ℝ) :=
            div_pos (sub_pos.mpr hb_gt1) (by positivity)
          dsimp [c]; linarith
        exact dimH_weightedLurothSet_le_ofReal_inv_add_one ht hck_gt1 <| by
          rw [← hb_eq]
          exact (ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hb_gt1)).mpr hck_ltb
  · rcases eq_or_ne (lowerIteratedGrowthRate Ψ) ⊤ with hbtop | hb_netop
    · rw [hbtop, top_add, ENNReal.inv_top]
      exact zero_le
    · let b : ℝ := (lowerIteratedGrowthRate Ψ).toReal
      have hb_eq : ENNReal.ofReal b = lowerIteratedGrowthRate Ψ := ENNReal.ofReal_toReal hb_netop
      have hb_le1 : 1 ≤ b := by
        simpa [b] using ENNReal.toReal_mono hb_netop hb_ge1
      let c : ℕ → ℝ := fun k ↦ b + 1 / ((k + 1 : ℕ) : ℝ)
      have hcont : ContinuousAt (fun u : ℝ ↦ 1 / (u + 1)) b :=
        continuousAt_const.div (continuousAt_id.add continuousAt_const) (by linarith)
      have htend : Tendsto (fun k : ℕ ↦ ENNReal.ofReal (1 / (c k + 1))) atTop
          (𝓝 (ENNReal.ofReal (1 / (b + 1)))) :=
        ENNReal.tendsto_ofReal (hcont.tendsto.comp (tendsto_add_one_div_succ b))
      rw [← hb_eq, inv_ofReal_add_one (zero_le_one.trans hb_le1)]
      refine le_of_tendsto htend (Eventually.of_forall fun k ↦ ?_)
      have hck_gtb : b < c k := lt_add_of_pos_right b (by positivity)
      have hck_gt1 : 1 < c k := lt_of_le_of_lt hb_le1 hck_gtb
      exact ofReal_inv_add_one_le_dimH_weightedLurothSet ht hck_gt1 <| by
        rw [← hb_eq]
        exact (ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hck_gt1)).mpr hck_gtb

/-- **Theorem 1.5 ($B = \infty$, $b = 1$)**: for every $m \ge 1$ and
$\mathbf{t} \in \mathbb{R}_{>0}^m$, if $B(\Psi) = \infty$ and $b(\Psi) = 1$, then
$\dim_{\mathrm{H}} \mathcal{E}_{\mathbf{t}}(\Psi) = \frac{1}{2}$. -/
theorem dimH_weightedLurothSet_eq_half_of_top_one {m : ℕ} [NeZero m] {t : Fin m → ℝ}
    (ht : ∀ i, 0 < t i) {Ψ : ℕ → ℝ} (hB : lowerGrowthRate Ψ = ⊤)
    (hb : lowerIteratedGrowthRate Ψ = 1) :
    dimH (weightedLurothSet t Ψ) = ENNReal.ofReal (1 / 2) := by
  rw [dimH_weightedLurothSet_eq_of_lowerGrowthRate_eq_top ht hB, hb, inv_one_add_one]

/-- **Theorem 1.5 ($B = \infty$, $1 < b < \infty$)**: for every $m \ge 1$ and
$\mathbf{t} \in \mathbb{R}_{>0}^m$, if $B(\Psi) = \infty$ and $b(\Psi) = b \in (1, \infty)$, then
$\dim_{\mathrm{H}} \mathcal{E}_{\mathbf{t}}(\Psi) = \frac{1}{b + 1}$. -/
theorem dimH_weightedLurothSet_eq_of_top_ofReal {m : ℕ} [NeZero m] {t : Fin m → ℝ}
    (ht : ∀ i, 0 < t i) {Ψ : ℕ → ℝ} {b : ℝ} (hB : lowerGrowthRate Ψ = ⊤) (hb1 : 1 < b)
    (hb : lowerIteratedGrowthRate Ψ = ENNReal.ofReal b) :
    dimH (weightedLurothSet t Ψ) = ENNReal.ofReal (1 / (b + 1)) := by
  rw [dimH_weightedLurothSet_eq_of_lowerGrowthRate_eq_top ht hB, hb,
    inv_ofReal_add_one (zero_le_one.trans hb1.le)]

/-- **Theorem 1.5 ($B = \infty$, $b = \infty$)**: for every $m \ge 1$ and
$\mathbf{t} \in \mathbb{R}_{>0}^m$, if $B(\Psi) = \infty$ and $b(\Psi) = \infty$, then
$\dim_{\mathrm{H}} \mathcal{E}_{\mathbf{t}}(\Psi) = 0$. -/
theorem dimH_weightedLurothSet_eq_zero_of_top_top {m : ℕ} [NeZero m] {t : Fin m → ℝ}
    (ht : ∀ i, 0 < t i) {Ψ : ℕ → ℝ} (hB : lowerGrowthRate Ψ = ⊤)
    (hb : lowerIteratedGrowthRate Ψ = ⊤) :
    dimH (weightedLurothSet t Ψ) = 0 := by
  rw [dimH_weightedLurothSet_eq_of_lowerGrowthRate_eq_top ht hB, hb, top_add, ENNReal.inv_top]

/-! ### 4. Theorem 1.2: Shen's Hausdorff Dimension Theorem for
$\mathcal{E}(\Psi)$ -/

/-- **Theorem 1.2 (Case 1, $B = 1$)**: if $B(\Psi) = 1$, then
$\dim_{\mathrm{H}} \mathcal{E}(\Psi) = 1$. -/
theorem dimH_lurothLimsupSet_eq_one_of_lowerGrowthRate_eq_one {Ψ : ℕ → ℝ}
    (hB : lowerGrowthRate Ψ = 1) :
    dimH (lurothLimsupSet Ψ) = 1 := by
  refine le_antisymm (dimH_le_one_real _) ?_
  let u : ℕ → ℝ := fun k ↦ 1 + 1 / ((k + 1 : ℕ) : ℝ)
  have hu_gt1 : ∀ k : ℕ, 1 < u k := fun k ↦ lt_add_of_pos_right 1 (by positivity)
  have hu_tend : Tendsto u atTop (𝓝[>] 1) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within u
      (tendsto_add_one_div_succ 1) (Eventually.of_forall hu_gt1)
  have htend : Tendsto (fun k : ℕ ↦ ENNReal.ofReal (expLurothDim (u k))) atTop (𝓝 1) := by
    simpa [ENNReal.ofReal_one] using
      ENNReal.tendsto_ofReal (tendsto_expLurothDim_nhdsGT_one.comp hu_tend)
  refine le_of_tendsto htend (Eventually.of_forall fun k ↦ ?_)
  exact ofReal_expLurothDim_le_dimH_lurothLimsupSet_of_lowerGrowthRate_lt (hu_gt1 k)
    (by rw [hB]; exact ENNReal.one_lt_ofReal.mpr (hu_gt1 k))

/-- **Theorem 1.2 (Case 2, $1 < B < \infty$)**: if $B(\Psi) = B \in (1, \infty)$, then
$\dim_{\mathrm{H}} \mathcal{E}(\Psi) = s(B)$, where $s(B)$ is the unique positive solution of
$\sum_{k=2}^{\infty} \bigl(\frac{1}{B k (k - 1)}\bigr)^s = 1$
(`expLurothDim_is_unique_solution`). -/
theorem dimH_lurothLimsupSet_eq_of_lowerGrowthRate_eq_ofReal {Ψ : ℕ → ℝ} {B : ℝ}
    (hB1 : 1 < B) (hB : lowerGrowthRate Ψ = ENNReal.ofReal B) :
    dimH (lurothLimsupSet Ψ) = ENNReal.ofReal (expLurothDim B) := by
  have hcont : ContinuousAt expLurothDim B :=
    continuousOn_expLurothDim.continuousAt (isOpen_Ioi.mem_nhds hB1)
  refine le_antisymm ?_ ?_
  · let v : ℕ → ℝ := fun k ↦ B - (B - 1) / ((k + 2 : ℕ) : ℝ)
    have htend : Tendsto (fun k : ℕ ↦ ENNReal.ofReal (expLurothDim (v k))) atTop
        (𝓝 (ENNReal.ofReal (expLurothDim B))) :=
      ENNReal.tendsto_ofReal (hcont.tendsto.comp (tendsto_sub_div_add_two B))
    refine ge_of_tendsto htend (Eventually.of_forall fun k ↦ ?_)
    have hv_gt1 : 1 < v k := by
      have hdiv : (B - 1) / ((k + 2 : ℕ) : ℝ) < B - 1 :=
        div_lt_self (sub_pos.mpr hB1) (by exact_mod_cast (by omega : 1 < k + 2))
      dsimp [v]; linarith
    have hv_ltB : v k < B := by
      have hdiv : 0 < (B - 1) / ((k + 2 : ℕ) : ℝ) := div_pos (sub_pos.mpr hB1) (by positivity)
      dsimp [v]; linarith
    exact dimH_lurothLimsupSet_le_ofReal_expLurothDim_of_lt_lowerGrowthRate hv_gt1
      (by rw [hB]; exact (ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hB1)).mpr hv_ltB)
  · let u : ℕ → ℝ := fun k ↦ B + 1 / ((k + 1 : ℕ) : ℝ)
    have htend : Tendsto (fun k : ℕ ↦ ENNReal.ofReal (expLurothDim (u k))) atTop
        (𝓝 (ENNReal.ofReal (expLurothDim B))) :=
      ENNReal.tendsto_ofReal (hcont.tendsto.comp (tendsto_add_one_div_succ B))
    refine le_of_tendsto htend (Eventually.of_forall fun k ↦ ?_)
    have hu_gtB : B < u k := lt_add_of_pos_right B (by positivity)
    have hu_gt1 : 1 < u k := hB1.trans hu_gtB
    exact ofReal_expLurothDim_le_dimH_lurothLimsupSet_of_lowerGrowthRate_lt hu_gt1
      (by rw [hB]; exact (ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hu_gt1)).mpr hu_gtB)

/-- **Theorem 1.2 (Case 2, pressure-root form)**: if $B(\Psi) = B \in (1, \infty)$, then
$\dim_{\mathrm{H}} \mathcal{E}(\Psi) = \sigma(B)$, stated directly via `singlePressureRoot B`. -/
theorem dimH_lurothLimsupSet_eq_singlePressureRoot_of_ofReal {Ψ : ℕ → ℝ}
    {B : ℝ} (hB1 : 1 < B) (hB : lowerGrowthRate Ψ = ENNReal.ofReal B) :
    dimH (lurothLimsupSet Ψ) = ENNReal.ofReal (singlePressureRoot B) := by
  rw [dimH_lurothLimsupSet_eq_of_lowerGrowthRate_eq_ofReal hB1 hB,
    expLurothDim_eq_singlePressureRoot hB1]

/-- **Theorem 1.2 (Case 3, $B = \infty$, unified form)**: if $B(\Psi) = \infty$, then
$\dim_{\mathrm{H}} \mathcal{E}(\Psi) = (b(\Psi) + 1)^{-1}$. -/
theorem dimH_lurothLimsupSet_eq_of_lowerGrowthRate_eq_top {Ψ : ℕ → ℝ}
    (hB : lowerGrowthRate Ψ = ⊤) :
    dimH (lurothLimsupSet Ψ) = (lowerIteratedGrowthRate Ψ + 1)⁻¹ := by
  rw [← weightedLurothSet_fin_one Ψ]
  exact dimH_weightedLurothSet_eq_of_lowerGrowthRate_eq_top
    (fun i ↦ by fin_cases i; norm_num) hB

/-- **Theorem 1.2 (Case 3(i), $B = \infty$, $b = 1$)**: if $B(\Psi) = \infty$ and $b(\Psi) = 1$,
then $\dim_{\mathrm{H}} \mathcal{E}(\Psi) = \frac{1}{2}$. -/
theorem dimH_lurothLimsupSet_eq_half_of_top_one {Ψ : ℕ → ℝ} (hB : lowerGrowthRate Ψ = ⊤)
    (hb : lowerIteratedGrowthRate Ψ = 1) :
    dimH (lurothLimsupSet Ψ) = ENNReal.ofReal (1 / 2) := by
  rw [dimH_lurothLimsupSet_eq_of_lowerGrowthRate_eq_top hB, hb, inv_one_add_one]

/-- **Theorem 1.2 (Case 3(ii), $B = \infty$, $1 < b < \infty$)**: if $B(\Psi) = \infty$ and
$b(\Psi) = b \in (1, \infty)$, then $\dim_{\mathrm{H}} \mathcal{E}(\Psi) = \frac{1}{b + 1}$. -/
theorem dimH_lurothLimsupSet_eq_of_top_ofReal {Ψ : ℕ → ℝ} {b : ℝ} (hB : lowerGrowthRate Ψ = ⊤)
    (hb1 : 1 < b) (hb : lowerIteratedGrowthRate Ψ = ENNReal.ofReal b) :
    dimH (lurothLimsupSet Ψ) = ENNReal.ofReal (1 / (b + 1)) := by
  rw [dimH_lurothLimsupSet_eq_of_lowerGrowthRate_eq_top hB, hb,
    inv_ofReal_add_one (zero_le_one.trans hb1.le)]

/-- **Theorem 1.2 (Case 3(iii), $B = \infty$, $b = \infty$)**: if $B(\Psi) = \infty$ and
$b(\Psi) = \infty$, then $\dim_{\mathrm{H}} \mathcal{E}(\Psi) = 0$. -/
theorem dimH_lurothLimsupSet_eq_zero_of_top_top {Ψ : ℕ → ℝ} (hB : lowerGrowthRate Ψ = ⊤)
    (hb : lowerIteratedGrowthRate Ψ = ⊤) :
    dimH (lurothLimsupSet Ψ) = 0 := by
  rw [dimH_lurothLimsupSet_eq_of_lowerGrowthRate_eq_top hB, hb, top_add, ENNReal.inv_top]

/-! ### 5. Theorem 1.5: Hausdorff Dimension of $\mathcal{E}_{\mathbf{t}}(\Psi)$
for $B = 1$ -/

/-- **Theorem 1.5 ($B = 1$)**: for every $m \ge 1$ and $\mathbf{t} \in \mathbb{R}_{>0}^m$, if
$B(\Psi) = 1$, then $\dim_{\mathrm{H}} \mathcal{E}_{\mathbf{t}}(\Psi) = 1$. -/
theorem dimH_weightedLurothSet_eq_one_of_lowerGrowthRate_eq_one {m : ℕ} [NeZero m] {t : Fin m → ℝ}
    (ht : ∀ i, 0 < t i) {Ψ : ℕ → ℝ} (hB : lowerGrowthRate Ψ = 1) :
    dimH (weightedLurothSet t Ψ) = 1 := by
  refine le_antisymm (dimH_le_one_real _) ?_
  have hev_pos : ∀ᶠ n in atTop, 0 < Ψ n := by
    have hlt : ENNReal.ofReal (1 / 2) < lowerGrowthRate Ψ := by
      rw [hB]; exact ENNReal.ofReal_lt_one.mpr (by norm_num)
    exact (eventually_pow_lt_of_lt_lowerGrowthRate (by norm_num) hlt).mono fun n hn ↦
      (pow_pos (by norm_num : (0 : ℝ) < 1 / 2) n).trans hn
  let Ψ' : ℕ → ℝ := fun n ↦ if 0 < Ψ n then Ψ n else 1
  have hΨ'_pos : ∀ n ≥ 1, 0 < Ψ' n := fun n _ ↦ by
    dsimp [Ψ']; split_ifs with h <;> [exact h; exact zero_lt_one]
  have hΨ'_eq : Ψ' =ᶠ[atTop] Ψ := hev_pos.mono fun n hn ↦ by simp [Ψ', hn]
  have hB' : lowerGrowthRate Ψ' = 1 := (lowerGrowthRate_congr hΨ'_eq).trans hB
  have hB_rpow : lowerGrowthRate (fun n ↦ (Ψ' n) ^ (1 / t 0)) = 1 := by
    rw [lowerGrowthRate_rpow hΨ'_pos (div_pos zero_lt_one (ht 0)), hB', ENNReal.one_rpow]
  have hsub := lurothLimsupSet_rpow_subset_weightedLurothSet ht hΨ'_pos
  rw [← weightedLurothSet_congr t hΨ'_eq,
    ← dimH_lurothLimsupSet_eq_one_of_lowerGrowthRate_eq_one hB_rpow]
  exact dimH_mono hsub

end Papers.arxiv_2306_06886
end
