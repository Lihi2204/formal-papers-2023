module

/- Source paper attribution (adapted work):
   Adapted from: Wlodzimierz Bryc and Yizao Wang, "Limit theorems for random Motzkin paths near
   boundary", arXiv:2304.00924 (https://arxiv.org/abs/2304.00924), Bernoulli (2024),
   DOI: https://doi.org/10.3150/23-bej1669. Copyright (c) 2023 Wlodzimierz Bryc and Yizao Wang.
   Licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (CC BY 4.0
   Section 5). Modifications: AI-generated Lean 4 formalization adapted from the source preprint;
   no endorsement by the original authors is implied.
-/

public import Mathlib.Probability.Distributions.Geometric
public import Papers.arxiv_2304_00924.Defs
import Mathlib.Probability.Independence.Integration

/-!
# Matrix–Markov Step Identities, Increment MGF, and Two-Geometric Initial Law

Unified tridiagonal matrix–Markov transition identities for the limit Bessel and `q`-Bessel Markov
chains, product moment generating function of the i.i.d. increment sequence `ξ_k`, and the
two-geometric decomposition of the initial law `Z_0` for Bryc and Wang,
*Limit theorems for random Motzkin paths near boundary* (`arXiv:2304.00924`).

## Main declarations

- One-step matrix–Markov identities: `tridiagOp_qNat_mul_eq_integral_markovChainLaw`,
  `tridiagOp_chebyshev_mul_eq_integral_markovChainLaw`,
  `tridiagOp_one_mul_eq_integral_besselChainLaw`.
- Iterated `K`-step Markov expectations & initial-law averages:
  `integrable_prod_zpow_step_markovChainLaw`,
  `listFoldr_tridiagOp_chebyshev_eq_integral_markovChainLaw`,
  `listFoldr_tridiagOp_one_eq_integral_besselChainLaw`,
  `tsum_alpha_zpow_listFoldr_tridiagOp_chebyshev_eq_integral_qChainLaw`,
  `tsum_alpha_zpow_listFoldr_tridiagOp_one_eq_integral_besselChainLaw`.
- Increment generating function: `integral_zpow_motzkinXiPMF`,
  `prod_motzkinXi_mgf_eq_integral_motzkinXiSeqLaw`.
- Two-geometric initial law identification: `geom_param_one_mem_unitInterval`,
  `geom_param_two_mem_unitInterval`, `motzkinInitAlphaRhoNormConst_geom`,
  `motzkinInitAlphaRhoPMF_geom_apply`,
  `motzkinInitAlphaRhoPMF_toMeasure_geom_eq_add_geometricMeasure`.

## Source correspondence (`arXiv:2304.00924v3`)

- Section 1.4 (`\label{eq:Z_0 1}`, Corollary 1.8): two-geometric decomposition of `Z_0` when
  `α_n = ρ₀^n` and `β_n = ρ₁^n`.
- Section 3 (`\label{eq:1}`): matrix–Markov step identity and iterated expectation for `X_k`
  (`ρ = 1`).
- Section 4 (`\label{eq:s}`, `\label{eq:2}`, `\label{eq:t}`): i.i.d. increment MGF and unified
  Chebyshev matrix–Markov identity for `Z_k` (`ρ > 0`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

namespace Papers.arxiv_2304_00924

/-! ### Helper for discrete finite-support integrability -/

private lemma integrable_of_finset_support {α : Type*} [Countable α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {μ : Measure α} [IsProbabilityMeasure μ]
    (S : Finset α) (hS : ∀ y ∉ S, μ {y} = 0) (g : α → ℝ) : Integrable g μ := by
  refine Integrable.of_bound (measurable_of_countable g).aestronglyMeasurable
    (∑ y ∈ S, ‖g y‖) ?_
  have hae : ∀ᵐ y ∂μ, y ∈ S := by
    rw [ae_iff, ← Measure.tsum_indicator_apply_singleton _ _ (Set.to_countable _).measurableSet]
    refine tsum_eq_zero_iff.mpr fun y ↦ ?_
    by_cases hy : y ∈ S
    · simp [hy]
    · rw [Set.indicator_of_mem (by exact hy), hS y hy]
  filter_upwards [hae] with y hy
  exact Finset.single_le_sum (fun z _ ↦ norm_nonneg (g z)) hy

/-! ### One-step tridiagonal matrix–Markov identities -/

private lemma dirac_compProd_eq_map (m : ℕ) (κ : Kernel ℕ ℕ) [IsMarkovKernel κ] :
    (Measure.dirac m) ⊗ₘ κ = (κ m).map (Prod.mk m) := by
  ext s hs
  rw [Measure.compProd_apply hs, lintegral_dirac' _ (Kernel.measurable_kernel_prodMk_left hs),
    Measure.map_apply measurable_prodMk_left hs]

private lemma tridiagOp_chebyshev_alg {s ρ t : ℝ} (hs : 0 ≤ s) (hρ : 0 < ρ) (ht : t ≠ 0)
    (f : ℕ → ℝ) (m : ℕ) :
    (ρ + ρ⁻¹ + s)⁻¹ *
        (tridiagOp s t
          (fun n ↦ (Polynomial.Chebyshev.S ℝ (n : ℤ)).eval (ρ + ρ⁻¹) * f n)) m =
      (Polynomial.Chebyshev.S ℝ (m : ℤ)).eval (ρ + ρ⁻¹) *
        ∑' y : ℕ, motzkinQWeight s ρ m y * (t ^ ((y : ℤ) - (m : ℤ)) * f y) := by
  have hsupp : ∀ y ∉ ({m - 1, m, m + 1} : Finset ℕ),
      motzkinQWeight s ρ m y * (t ^ ((y : ℤ) - (m : ℤ)) * f y) = 0 := fun y hy ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
    rw [motzkinQWeight_def]
    simp [hy.2.2, hy.2.1, show y + 1 ≠ m from fun h ↦ hy.1 (by omega)]
  have hden1 : ρ + ρ⁻¹ + s ≠ 0 := by positivity
  have hden2 : ρ ^ 2 + 1 + ρ * s ≠ 0 := by positivity
  rw [tsum_eq_sum hsupp]
  cases m with
  | zero =>
    rw [show ({0 - 1, 0, 0 + 1} : Finset ℕ) = {0, 1} by ext x; simp,
      Finset.sum_pair (by omega), tridiagOp_apply_zero,
      chebyshev_S_eval_add_inv hρ.ne' 0, chebyshev_S_eval_add_inv hρ.ne' 1,
      motzkinQWeight_def, motzkinQWeight_def, qNat_succ (ρ ^ 2) 1, qNat_one]
    simp only [pow_zero, one_mul, pow_one, Nat.cast_zero, sub_self, zpow_zero, Nat.cast_one,
      sub_zero, zpow_one, ↓reduceIte, zero_ne_one, one_ne_zero, Nat.add_eq_zero_iff, and_false,
      add_zero, zero_add]
    field_simp [hρ.ne', hden1, hden2]
  | succ m' =>
    rw [show ({m' + 1 - 1, m' + 1, m' + 1 + 1} : Finset ℕ) =
        insert m' (insert (m' + 1) {m' + 2}) by ext x; simp,
      Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton,
      tridiagOp_apply_succ, chebyshev_S_eval_add_inv hρ.ne' m',
      chebyshev_S_eval_add_inv hρ.ne' (m' + 1), chebyshev_S_eval_add_inv hρ.ne' (m' + 2),
      motzkinQWeight_def, motzkinQWeight_def, motzkinQWeight_def]
    have hq1 : qNat (ρ ^ 2) (m' + 1) ≠ 0 := (qNat_pos (sq_nonneg ρ) m').ne'
    have hq2 : qNat (ρ ^ 2) (m' + 2) ≠ 0 := (qNat_pos (sq_nonneg ρ) (m' + 1)).ne'
    have he1 : ((m' : ℤ) - ((m' + 1 : ℕ) : ℤ)) = -1 := by push_cast; ring
    have he2 : (((m' + 1 : ℕ) : ℤ) - ((m' + 1 : ℕ) : ℤ)) = 0 := sub_self _
    have he3 : (((m' + 2 : ℕ) : ℤ) - ((m' + 1 : ℕ) : ℤ)) = 1 := by push_cast; ring
    simp only [show m' ≠ m' + 2 by omega, show m' ≠ m' + 1 by omega, ↓reduceIte,
      show m' + 1 ≠ m' + 2 by omega, show m' + 1 + 1 ≠ m' + 1 by omega,
      show m' + 2 + 1 ≠ m' + 1 by omega, zero_add, add_zero, he1, he2, he3, zpow_neg_one,
      zpow_zero, zpow_one, one_mul, pow_succ ρ⁻¹ m', pow_succ ρ⁻¹ (m' + 1)]
    field_simp [hρ.ne', ht, hq1, hq2, hden1, hden2]; ring

private lemma integral_step_markovChainLaw_dirac {s ρ : ℝ} (hs : 0 ≤ s) (hρ : 0 < ρ)
    (t : ℝ) (f : ℕ → ℝ) (m : ℕ) :
    ∫ x, t ^ ((x 1 : ℤ) - (x 0 : ℤ)) * f (x 1)
        ∂(TauCeti.Probability.markovChainLaw (Measure.dirac m) (motzkinQKernel s ρ)) =
      ∑' y : ℕ, motzkinQWeight s ρ m y * (t ^ ((y : ℤ) - (m : ℤ)) * f y) := by
  let φ : ℕ × ℕ → ℝ := fun p ↦ t ^ ((p.2 : ℤ) - (p.1 : ℤ)) * f p.2
  have hmeas : Measurable (fun x : ℕ → ℕ ↦ (x 0, x 1)) :=
    (measurable_pi_apply 0).prodMk (measurable_pi_apply 1)
  have hint_φ : Integrable (fun y : ℕ ↦ φ (m, y)) (motzkinQKernel s ρ m) := by
    refine integrable_of_finset_support {m - 1, m, m + 1} (fun y hy ↦ ?_) _
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
    rw [motzkinQKernel_apply_singleton hs hρ.le, motzkinQWeight_def]
    simp [hy.2.2, hy.2.1, show y + 1 ≠ m from fun h ↦ hy.1 (by omega)]
  calc ∫ x, t ^ ((x 1 : ℤ) - (x 0 : ℤ)) * f (x 1)
          ∂(TauCeti.Probability.markovChainLaw (Measure.dirac m) (motzkinQKernel s ρ))
      = ∫ p, φ p ∂((TauCeti.Probability.markovChainLaw (Measure.dirac m)
          (motzkinQKernel s ρ)).map (fun x ↦ (x 0, x 1))) := by
        rw [integral_map hmeas.aemeasurable (measurable_of_countable _).aestronglyMeasurable]
    _ = ∫ y : ℕ, φ (m, y) ∂(motzkinQKernel s ρ m) := by
        rw [TauCeti.Probability.markovChainLaw_map_pair_succ,
          TauCeti.Probability.markovChainLaw_map_eval_zero, dirac_compProd_eq_map,
          integral_map measurable_prodMk_left.aemeasurable
            (measurable_of_countable _).aestronglyMeasurable]
    _ = ∑' y : ℕ, motzkinQWeight s ρ m y * (t ^ ((y : ℤ) - (m : ℤ)) * f y) := by
        rw [integral_countable hint_φ]
        refine tsum_congr fun y ↦ ?_
        rw [smul_eq_mul, motzkinQKernel_real_singleton hs hρ.le]

/-- Unified one-step matrix–Markov identity (`\eqref{eq:1}` and `\eqref{eq:2}`) in Chebyshev
form: applying `M_t` to `n ↦ S_n(ρ + ρ⁻¹) f(n)` and dividing by `ρ + ρ⁻¹ + σ` computes the
one-step transition expectation of `t^{Z_1 - Z_0} f(Z_1)` under `motzkinQKernel σ ρ`. -/
theorem tridiagOp_chebyshev_mul_eq_integral_markovChainLaw {s ρ t : ℝ} (hs : 0 ≤ s) (hρ : 0 < ρ)
    (ht : t ≠ 0) (f : ℕ → ℝ) (m : ℕ) :
    (ρ + ρ⁻¹ + s)⁻¹ *
        (tridiagOp s t
          (fun n ↦ (Polynomial.Chebyshev.S ℝ (n : ℤ)).eval (ρ + ρ⁻¹) * f n)) m =
      (Polynomial.Chebyshev.S ℝ (m : ℤ)).eval (ρ + ρ⁻¹) *
        ∫ x, t ^ ((x 1 : ℤ) - (x 0 : ℤ)) * f (x 1)
          ∂(TauCeti.Probability.markovChainLaw (Measure.dirac m) (motzkinQKernel s ρ)) := by
  rw [integral_step_markovChainLaw_dirac hs hρ]
  exact tridiagOp_chebyshev_alg hs hρ ht f m

/-- One-step matrix–Markov identity written in `q`-integer weights `ρ⁻¹^n [n+1]_{ρ^2}`. -/
theorem tridiagOp_qNat_mul_eq_integral_markovChainLaw {s ρ t : ℝ} (hs : 0 ≤ s) (hρ : 0 < ρ)
    (ht : t ≠ 0) (f : ℕ → ℝ) (m : ℕ) :
    (ρ + ρ⁻¹ + s)⁻¹ *
        (tridiagOp s t (fun n ↦ ρ⁻¹ ^ n * qNat (ρ ^ 2) (n + 1) * f n)) m =
      ρ⁻¹ ^ m * qNat (ρ ^ 2) (m + 1) *
        ∫ x, t ^ ((x 1 : ℤ) - (x 0 : ℤ)) * f (x 1)
          ∂(TauCeti.Probability.markovChainLaw (Measure.dirac m) (motzkinQKernel s ρ)) := by
  simpa only [chebyshev_S_eval_add_inv hρ.ne'] using
    tridiagOp_chebyshev_mul_eq_integral_markovChainLaw hs hρ ht f m

/-- Specialization at `ρ = 1` (`\eqref{eq:1}`) for the discrete 3-dimensional Bessel chain. -/
theorem tridiagOp_one_mul_eq_integral_besselChainLaw {s t : ℝ} (hs : 0 ≤ s) (ht : t ≠ 0)
    (f : ℕ → ℝ) (m : ℕ) :
    (2 + s)⁻¹ * (tridiagOp s t (fun n ↦ ((n : ℝ) + 1) * f n)) m =
      ((m : ℝ) + 1) *
        ∫ x, t ^ ((x 1 : ℤ) - (x 0 : ℤ)) * f (x 1)
          ∂(TauCeti.Probability.markovChainLaw (Measure.dirac m) (motzkinPKernel s)) := by
  have h := tridiagOp_chebyshev_mul_eq_integral_markovChainLaw hs zero_lt_one ht f m
  have hS : ∀ n : ℕ, (Polynomial.Chebyshev.S ℝ (n : ℤ)).eval ((1 : ℝ) + (1 : ℝ)⁻¹) =
      (n : ℝ) + 1 := fun n ↦ by norm_num
  simp only [hS] at h
  simpa only [inv_one, one_add_one_eq_two, motzkinPKernel_def] using h

/-! ### Iterated `K`-step Markov expectations and initial-law averages -/

private def prefixStepProd {K : ℕ} (t : Fin K → ℝ) (w : Fin (K + 1) → ℕ) : ℝ :=
  ∏ j : Fin K, t j ^ ((w j.succ : ℤ) - (w j.castSucc : ℤ))

private def prefixChainMass (s ρ : ℝ) (K m : ℕ) (w : Fin (K + 1) → ℕ) : ℝ :=
  (if w 0 = m then 1 else 0) * ∏ j : Fin K, motzkinQWeight s ρ (w j.castSucc) (w j.succ)

private lemma prefixChainMass_eq_zero_of_notMem (s ρ : ℝ) (K m : ℕ) {w : Fin (K + 1) → ℕ}
    (hw : w ∉ Fintype.piFinset fun _ : Fin (K + 1) ↦ Finset.range (m + K + 1)) :
    prefixChainMass s ρ K m w = 0 := by
  rw [prefixChainMass]
  by_cases h0 : w 0 = m
  · simp only [Fintype.mem_piFinset, Finset.mem_range, not_forall, not_lt] at hw
    rcases hw with ⟨i, hi⟩
    have hstep : ∃ j : Fin K, ¬ Int.natAbs ((w j.succ : ℤ) - (w j.castSucc : ℤ)) ≤ 1 := by
      by_contra hall
      push Not at hall
      have hbound : ∀ k : ℕ, (hk : k < K + 1) → w ⟨k, hk⟩ ≤ m + k := by
        intro k
        induction k with
        | zero => intro _; simp [h0]
        | succ k ih =>
          intro hk
          have h1 := hall ⟨k, by omega⟩
          have h2 := ih (by omega)
          change Int.natAbs ((w ⟨k + 1, hk⟩ : ℤ) - (w ⟨k, by omega⟩ : ℤ)) ≤ 1 at h1
          omega
      have hwi : w i ≤ m + i.1 := by simpa using hbound i.1 i.2
      omega
    rcases hstep with ⟨j, hj⟩
    have hqw : motzkinQWeight s ρ (w j.castSucc) (w j.succ) = 0 := by
      rw [motzkinQWeight_def]
      simp [show w j.succ ≠ w j.castSucc + 1 by omega, show w j.succ ≠ w j.castSucc by omega,
        show w j.succ + 1 ≠ w j.castSucc by omega]
    rw [Finset.prod_eq_zero (Finset.mem_univ j) hqw, mul_zero]
  · simp [h0]

private lemma summable_prefixChainMass_mul (s ρ : ℝ) (K m : ℕ) (g : (Fin (K + 1) → ℕ) → ℝ) :
    Summable (fun w : Fin (K + 1) → ℕ ↦ prefixChainMass s ρ K m w * g w) :=
  summable_of_ne_finset_zero
    (s := Fintype.piFinset fun _ : Fin (K + 1) ↦ Finset.range (m + K + 1))
    fun w hw ↦ by rw [prefixChainMass_eq_zero_of_notMem s ρ K m hw, zero_mul]

private lemma prefix_map_real_singleton {s ρ : ℝ} (hs : 0 ≤ s) (hρ : 0 < ρ)
    (K m : ℕ) (w : Fin (K + 1) → ℕ) :
    ((TauCeti.Probability.markovChainLaw (Measure.dirac m) (motzkinQKernel s ρ)).map
        fun x (i : Fin (K + 1)) ↦ x i.1).real {w} = prefixChainMass s ρ K m w := by
  rw [measureReal_def, TauCeti.Probability.markovChainLaw_map_prefix_apply_singleton,
    ENNReal.toReal_mul, Measure.dirac_apply' _ (measurableSet_singleton _), prefixChainMass]
  congr 1
  · by_cases h : w 0 = m <;> simp [h]
  · rw [ENNReal.toReal_prod]
    exact Finset.prod_congr rfl fun j _ ↦ motzkinQKernel_real_singleton hs hρ.le _ _

private lemma integral_prefixStepProd_markovChainLaw_dirac {s ρ : ℝ} (hs : 0 ≤ s) (hρ : 0 < ρ)
    {K : ℕ} (t : Fin K → ℝ) (m : ℕ) :
    ∫ x, (∏ j : Fin K, t j ^ ((x (j.1 + 1) : ℤ) - (x j.1 : ℤ)))
        ∂(TauCeti.Probability.markovChainLaw (Measure.dirac m) (motzkinQKernel s ρ)) =
      ∑' w : Fin (K + 1) → ℕ, prefixChainMass s ρ K m w * prefixStepProd t w := by
  let π : (ℕ → ℕ) → (Fin (K + 1) → ℕ) := fun x i ↦ x i.1
  have hπ : Measurable π := measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1
  have hint : Integrable (prefixStepProd t)
      ((TauCeti.Probability.markovChainLaw (Measure.dirac m) (motzkinQKernel s ρ)).map π) := by
    refine integrable_of_finset_support
      (Fintype.piFinset fun _ : Fin (K + 1) ↦ Finset.range (m + K + 1)) (fun w hw ↦ ?_) _
    have h0 := prefixChainMass_eq_zero_of_notMem s ρ K m hw
    rw [← prefix_map_real_singleton hs hρ, measureReal_def, ENNReal.toReal_eq_zero_iff] at h0
    rcases h0 with h0 | htop
    · exact h0
    · exact absurd htop (measure_ne_top _ _)
  calc ∫ x, (∏ j : Fin K, t j ^ ((x (j.1 + 1) : ℤ) - (x j.1 : ℤ)))
          ∂(TauCeti.Probability.markovChainLaw (Measure.dirac m) (motzkinQKernel s ρ))
      = ∫ w : Fin (K + 1) → ℕ, prefixStepProd t w
          ∂((TauCeti.Probability.markovChainLaw (Measure.dirac m)
              (motzkinQKernel s ρ)).map π) := by
        rw [integral_map hπ.aemeasurable (measurable_of_countable _).aestronglyMeasurable]; rfl
    _ = ∑' w : Fin (K + 1) → ℕ, prefixChainMass s ρ K m w * prefixStepProd t w := by
        rw [integral_countable hint]
        exact tsum_congr fun w ↦ by rw [smul_eq_mul, prefix_map_real_singleton hs hρ]

private lemma tsum_fin_cons {K : ℕ} (g : (Fin (K + 1) → ℕ) → ℝ) (hg : Summable g) :
    (∑' w : Fin (K + 1) → ℕ, g w) = ∑' a : ℕ, ∑' w' : Fin K → ℕ, g (Fin.cons a w') := by
  let e : ℕ × (Fin K → ℕ) ≃ (Fin (K + 1) → ℕ) := Fin.consEquiv (fun _ : Fin (K + 1) ↦ ℕ)
  have h1 : (fun p : ℕ × (Fin K → ℕ) ↦ g (Fin.cons p.1 p.2)) = g ∘ e :=
    funext fun p ↦ by simp [e]
  have hs : Summable (fun p : ℕ × (Fin K → ℕ) ↦ g (Fin.cons p.1 p.2)) := by
    rw [h1]; exact e.summable_iff.mpr hg
  rw [← e.tsum_eq g]
  simp only [e, Fin.consEquiv_apply]
  exact hs.tsum_prod' fun a ↦ hs.prod_factor a

private lemma listFoldr_tridiagOp_chebyshev_tsum {s ρ : ℝ} (hs : 0 ≤ s) (hρ : 0 < ρ) :
    ∀ {K : ℕ} (t : Fin K → ℝ), (∀ j, t j ≠ 0) → ∀ m : ℕ,
      ((ρ + ρ⁻¹ + s) ^ K)⁻¹ *
          ((List.ofFn t).foldr (fun r w ↦ tridiagOp s r w)
            (fun n ↦ (Polynomial.Chebyshev.S ℝ (n : ℤ)).eval (ρ + ρ⁻¹))) m =
        (Polynomial.Chebyshev.S ℝ (m : ℤ)).eval (ρ + ρ⁻¹) *
          ∑' w : Fin (K + 1) → ℕ, prefixChainMass s ρ K m w * prefixStepProd t w
  | 0, t, _, m => by
    have h1 : ∀ w : Fin 1 → ℕ, prefixChainMass s ρ 0 m w * prefixStepProd t w =
        if w = fun _ ↦ m then 1 else 0 := fun w ↦ by
      simp only [prefixChainMass, prefixStepProd, Finset.univ_eq_empty, Finset.prod_empty, mul_one]
      split_ifs with h0 hw hw
      · rfl
      · exact absurd (funext fun i ↦ by rw [Fin.fin_one_eq_zero i, h0]) hw
      · exact absurd (congrFun hw 0) h0
      · rfl
    simp only [pow_zero, inv_one, one_mul, List.ofFn_zero, List.foldr_nil, h1, tsum_ite_eq, mul_one]
  | K + 1, t, ht, m => by
    let t' : Fin K → ℝ := t ∘ Fin.succ
    let f : ℕ → ℝ := fun n ↦
      ∑' w : Fin (K + 1) → ℕ, prefixChainMass s ρ K n w * prefixStepProd t' w
    have ih : ∀ n : ℕ,
        ((List.ofFn t').foldr (fun r w ↦ tridiagOp s r w)
          (fun k ↦ (Polynomial.Chebyshev.S ℝ (k : ℤ)).eval (ρ + ρ⁻¹))) n =
        (ρ + ρ⁻¹ + s) ^ K * ((Polynomial.Chebyshev.S ℝ (n : ℤ)).eval (ρ + ρ⁻¹) * f n) := by
      intro n
      have hpos : (ρ + ρ⁻¹ + s) ^ K ≠ 0 := by positivity
      rw [← listFoldr_tridiagOp_chebyshev_tsum hs hρ t' (fun j ↦ ht j.succ) n]
      field_simp [hpos]
    have hsplit : ∑' w : Fin (K + 2) → ℕ,
        prefixChainMass s ρ (K + 1) m w * prefixStepProd t w =
        ∑' n : ℕ, motzkinQWeight s ρ m n * ((t 0) ^ ((n : ℤ) - (m : ℤ)) * f n) := by
      rw [tsum_fin_cons _ (summable_prefixChainMass_mul s ρ (K + 1) m _)]
      have h_a : ∀ a : ℕ,
          (∑' w' : Fin (K + 1) → ℕ,
            prefixChainMass s ρ (K + 1) m (Fin.cons a w') *
              prefixStepProd t (Fin.cons a w')) =
          if a = m then
            ∑' n : ℕ, motzkinQWeight s ρ m n * ((t 0) ^ ((n : ℤ) - (m : ℤ)) * f n)
          else 0 := by
        intro a
        by_cases ha : a = m
        · subst ha
          rw [ite_eq_left_iff.mpr (fun hne ↦ absurd rfl hne),
            tsum_fin_cons (fun w' : Fin (K + 1) → ℕ ↦
              prefixChainMass s ρ (K + 1) a (Fin.cons a w') *
                prefixStepProd t (Fin.cons a w'))
              ((summable_prefixChainMass_mul s ρ (K + 1) a (prefixStepProd t)).comp_injective
                (Fin.cons_right_injective (α := fun _ : Fin (K + 2) ↦ ℕ) a))]
          refine tsum_congr fun n ↦ ?_
          have hterm : ∀ w'' : Fin K → ℕ,
              prefixChainMass s ρ (K + 1) a (Fin.cons a (Fin.cons n w'')) *
                prefixStepProd t (Fin.cons a (Fin.cons n w'')) =
              (motzkinQWeight s ρ a n * (t 0) ^ ((n : ℤ) - (a : ℤ))) *
                (prefixChainMass s ρ K n (Fin.cons n w'') *
                  prefixStepProd t' (Fin.cons n w'')) := by
            intro w''
            dsimp only [prefixChainMass, prefixStepProd, t']
            rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
            simp only [Fin.castSucc_zero, Fin.castSucc_succ, Fin.cons_zero, Fin.cons_succ,
              ↓reduceIte, one_mul, Function.comp_apply]
            ring
          simp_rw [hterm, tsum_mul_left, ← mul_assoc]
          have hfn : (∑' w'' : Fin K → ℕ,
              prefixChainMass s ρ K n (Fin.cons n w'') *
                prefixStepProd t' (Fin.cons n w'')) = f n := by
            have hcons := tsum_fin_cons
              (fun w : Fin (K + 1) → ℕ ↦ prefixChainMass s ρ K n w * prefixStepProd t' w)
              (summable_prefixChainMass_mul s ρ K n _)
            have h_b : ∀ b : ℕ, (∑' w'' : Fin K → ℕ,
                prefixChainMass s ρ K n (Fin.cons b w'') *
                  prefixStepProd t' (Fin.cons b w'')) =
                if b = n then ∑' w'' : Fin K → ℕ,
                  prefixChainMass s ρ K n (Fin.cons n w'') *
                    prefixStepProd t' (Fin.cons n w'') else 0 := fun b ↦ by
              by_cases hb : b = n
              · subst hb; simp
              · rw [ite_eq_right_iff.mpr fun heq ↦ absurd heq hb]; simp [prefixChainMass, hb]
            dsimp only [f]
            rw [hcons, tsum_congr h_b, tsum_ite_eq]
          rw [hfn]
        · rw [ite_eq_right_iff.mpr (fun heq ↦ absurd heq ha)]
          simp [prefixChainMass, ha]
      simp_rw [h_a, tsum_ite_eq]
    have hfun : ((List.ofFn t').foldr (fun r w ↦ tridiagOp s r w)
          (fun k ↦ (Polynomial.Chebyshev.S ℝ (k : ℤ)).eval (ρ + ρ⁻¹))) =
        (ρ + ρ⁻¹ + s) ^ K •
          (fun (n : ℕ) ↦ (Polynomial.Chebyshev.S ℝ (n : ℤ)).eval (ρ + ρ⁻¹) * f n) := funext ih
    rw [List.ofFn_succ, List.foldr_cons]
    change ((ρ + ρ⁻¹ + s) ^ (K + 1))⁻¹ *
        (tridiagOp s (t 0) ((List.ofFn t').foldr (fun r w ↦ tridiagOp s r w)
          (fun k ↦ (Polynomial.Chebyshev.S ℝ (k : ℤ)).eval (ρ + ρ⁻¹)))) m = _
    rw [hfun, map_smul, Pi.smul_apply, smul_eq_mul]
    have hpos : (ρ + ρ⁻¹ + s) ^ K ≠ 0 := by positivity
    calc ((ρ + ρ⁻¹ + s) ^ (K + 1))⁻¹ * ((ρ + ρ⁻¹ + s) ^ K *
            (tridiagOp s (t 0)
              (fun (n : ℕ) ↦ (Polynomial.Chebyshev.S ℝ (n : ℤ)).eval (ρ + ρ⁻¹) * f n)) m)
        = (ρ + ρ⁻¹ + s)⁻¹ *
            (tridiagOp s (t 0)
              (fun (n : ℕ) ↦ (Polynomial.Chebyshev.S ℝ (n : ℤ)).eval (ρ + ρ⁻¹) * f n)) m := by
          rw [pow_succ, mul_inv]; field_simp [hpos]
      _ = (Polynomial.Chebyshev.S ℝ (m : ℤ)).eval (ρ + ρ⁻¹) *
            ∑' n : ℕ, motzkinQWeight s ρ m n * ((t 0) ^ ((n : ℤ) - (m : ℤ)) * f n) :=
          tridiagOp_chebyshev_alg hs hρ (ht 0) f m
      _ = (Polynomial.Chebyshev.S ℝ (m : ℤ)).eval (ρ + ρ⁻¹) *
            ∑' w : Fin (K + 2) → ℕ, prefixChainMass s ρ (K + 1) m w * prefixStepProd t w := by
          rw [hsplit]

private lemma ae_abs_prod_zpow_step_le {s ρ : ℝ} (hs : 0 ≤ s) (hρ : 0 < ρ)
    (ν : Measure ℕ) {K : ℕ} (t : Fin K → ℝ) (ht : ∀ j, 0 < t j) :
    ∀ᵐ x ∂(TauCeti.Probability.markovChainLaw ν (motzkinQKernel s ρ)),
      |∏ j : Fin K, t j ^ ((x (j.1 + 1) : ℤ) - (x j.1 : ℤ))| ≤
        ∏ j : Fin K, max (t j) (t j)⁻¹ := by
  let μ := TauCeti.Probability.markovChainLaw ν (motzkinQKernel s ρ)
  have hae_step : ∀ j : Fin K,
      ∀ᵐ x ∂μ, Int.natAbs ((x (j.1 + 1) : ℤ) - (x j.1 : ℤ)) ≤ 1 := by
    intro j
    let E : Set (ℕ × ℕ) := {p | 1 < Int.natAbs ((p.2 : ℤ) - (p.1 : ℤ))}
    have hE : MeasurableSet E := (Set.to_countable E).measurableSet
    have hmeas : Measurable (fun x : ℕ → ℕ ↦ (x j.1, x (j.1 + 1))) :=
      (measurable_pi_apply j.1).prodMk (measurable_pi_apply (j.1 + 1))
    rw [ae_iff]
    simp only [not_le]
    change μ ((fun x : ℕ → ℕ ↦ (x j.1, x (j.1 + 1))) ⁻¹' E) = 0
    rw [← Measure.map_apply hmeas hE, TauCeti.Probability.markovChainLaw_map_pair_succ,
      Measure.compProd_apply hE]
    refine lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun a ↦ ?_)
    dsimp only
    rw [← Measure.tsum_indicator_apply_singleton (motzkinQKernel s ρ a) (Prod.mk a ⁻¹' E)
      (Set.to_countable _).measurableSet]
    refine tsum_eq_zero_iff.mpr fun b ↦ ?_
    by_cases hb : b ∈ Prod.mk a ⁻¹' E
    · rw [Set.indicator_of_mem hb, motzkinQKernel_apply_singleton hs hρ.le, motzkinQWeight_def]
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, E] at hb
      simp [show b ≠ a + 1 by omega, show b ≠ a by omega, show b + 1 ≠ a by omega]
    · exact Set.indicator_of_notMem hb _
  filter_upwards [ae_all_iff.mpr hae_step] with x hx
  rw [Finset.abs_prod]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun j _ ↦ ?_
  have hj := hx j
  have hcases : (x (j.1 + 1) : ℤ) - (x j.1 : ℤ) = -1 ∨
      (x (j.1 + 1) : ℤ) - (x j.1 : ℤ) = 0 ∨
      (x (j.1 + 1) : ℤ) - (x j.1 : ℤ) = 1 := by omega
  rcases hcases with h | h | h
  · rw [h, zpow_neg_one, abs_of_pos (inv_pos.mpr (ht j))]; exact le_max_right _ _
  · rw [h, zpow_zero, abs_one]
    rcases le_total 1 (t j) with h1 | h1
    · exact h1.trans (le_max_left _ _)
    · exact (one_le_inv₀ (ht j)).mpr h1 |>.trans (le_max_right _ _)
  · rw [h, zpow_one, abs_of_pos (ht j)]; exact le_max_left _ _

/-- Integrability of any finite-step exponential product under
`markovChainLaw ν (motzkinQKernel σ ρ)` for any probability initial law `ν`. -/
theorem integrable_prod_zpow_step_markovChainLaw {s ρ : ℝ} (hs : 0 ≤ s) (hρ : 0 < ρ)
    (ν : Measure ℕ) [IsProbabilityMeasure ν] {K : ℕ} (t : Fin K → ℝ) (ht : ∀ j, 0 < t j) :
    Integrable (fun x : ℕ → ℕ ↦ ∏ j : Fin K, t j ^ ((x (j.1 + 1) : ℤ) - (x j.1 : ℤ)))
      (TauCeti.Probability.markovChainLaw ν (motzkinQKernel s ρ)) := by
  refine Integrable.of_bound
    (Measurable.aestronglyMeasurable (by fun_prop)) (∏ j : Fin K, max (t j) (t j)⁻¹) ?_
  filter_upwards [ae_abs_prod_zpow_step_le hs hρ ν t ht] with x hx
  simpa only [Real.norm_eq_abs] using hx

/-- Iterated `K`-step matrix–Markov identity (`\eqref{eq:t}`): applying `M_{t_1} ⋯ M_{t_K}` to
`n ↦ S_n(ρ + ρ⁻¹)` and dividing by `(ρ + ρ⁻¹ + σ)^K` yields `S_m(ρ + ρ⁻¹)` times the conditional
expectation of `∏_{j=1}^K t_j^{Z_j - Z_{j-1}}` given `Z_0 = m`. -/
theorem listFoldr_tridiagOp_chebyshev_eq_integral_markovChainLaw {s ρ : ℝ} (hs : 0 ≤ s)
    (hρ : 0 < ρ) {K : ℕ} (t : Fin K → ℝ) (ht : ∀ j, 0 < t j) (m : ℕ) :
    ((ρ + ρ⁻¹ + s) ^ K)⁻¹ *
        ((List.ofFn t).foldr (fun r w ↦ tridiagOp s r w)
          (fun n ↦ (Polynomial.Chebyshev.S ℝ (n : ℤ)).eval (ρ + ρ⁻¹))) m =
      (Polynomial.Chebyshev.S ℝ (m : ℤ)).eval (ρ + ρ⁻¹) *
        ∫ x, (∏ j : Fin K, t j ^ ((x (j.1 + 1) : ℤ) - (x j.1 : ℤ)))
          ∂(TauCeti.Probability.markovChainLaw (Measure.dirac m) (motzkinQKernel s ρ)) := by
  rw [integral_prefixStepProd_markovChainLaw_dirac hs hρ]
  exact listFoldr_tridiagOp_chebyshev_tsum hs hρ t (fun j ↦ (ht j).ne') m

/-- Iterated `K`-step matrix–Markov identity at `ρ = 1` for the discrete 3-dimensional Bessel
Markov chain. -/
theorem listFoldr_tridiagOp_one_eq_integral_besselChainLaw {s : ℝ} (hs : 0 ≤ s)
    {K : ℕ} (t : Fin K → ℝ) (ht : ∀ j, 0 < t j) (m : ℕ) :
    ((2 + s) ^ K)⁻¹ *
        ((List.ofFn t).foldr (fun r w ↦ tridiagOp s r w) (fun n ↦ (n : ℝ) + 1)) m =
      ((m : ℝ) + 1) *
        ∫ x, (∏ j : Fin K, t j ^ ((x (j.1 + 1) : ℤ) - (x j.1 : ℤ)))
          ∂(TauCeti.Probability.markovChainLaw (Measure.dirac m) (motzkinPKernel s)) := by
  have h := listFoldr_tridiagOp_chebyshev_eq_integral_markovChainLaw hs zero_lt_one t ht m
  have hS : ∀ n : ℕ, (Polynomial.Chebyshev.S ℝ (n : ℤ)).eval ((1 : ℝ) + (1 : ℝ)⁻¹) =
      (n : ℝ) + 1 := fun n ↦ by norm_num
  simp only [hS] at h
  simpa only [inv_one, one_add_one_eq_two, motzkinPKernel_def] using h

/-- Averaging the `K`-step matrix–Markov identity over the initial law `motzkinInitAlphaRhoPMF α ρ`
yields the joint generating function `𝔼[z₀^{Z_0} ∏_{j=1}^K t_j^{Z_j - Z_{j-1}}]` under
`motzkinQChainLaw σ ρ α`. -/
theorem tsum_alpha_zpow_listFoldr_tridiagOp_chebyshev_eq_integral_qChainLaw
    {s ρ z₀ : ℝ} {α : ℕ → ℝ} (hα : ∀ n, 0 ≤ α n) (hm : ∃ m, 0 < α m) (hρ : 1 ≤ ρ)
    (hs : Summable (fun n : ℕ ↦ (n : ℝ) * α n * ρ ^ n))
    (hs₀ : 0 ≤ s) (hz₀ : 0 < z₀) (hz₁ : z₀ ≤ 1) {K : ℕ} (t : Fin K → ℝ) (ht : ∀ j, 0 < t j) :
    (motzkinInitAlphaRhoNormConst α ρ * (ρ + ρ⁻¹ + s) ^ K)⁻¹ *
        (∑' m : ℕ, (z₀ ^ m * α m) *
          ((List.ofFn t).foldr (fun r w ↦ tridiagOp s r w)
            (fun n ↦ (Polynomial.Chebyshev.S ℝ (n : ℤ)).eval (ρ + ρ⁻¹))) m) =
      ∫ x, z₀ ^ (x 0) * (∏ j : Fin K, t j ^ ((x (j.1 + 1) : ℤ) - (x j.1 : ℤ)))
        ∂(motzkinQChainLaw s ρ α) := by
  have hρpos : 0 < ρ := by linarith
  have hs_norm := summable_motzkinInitAlphaRhoNormConst hα hρ hs
  have hC := motzkinInitAlphaRhoNormConst_pos hα hm hρpos hs_norm
  let G : (ℕ → ℕ) → ℝ := fun x ↦
    z₀ ^ (x 0) * (∏ j : Fin K, t j ^ ((x (j.1 + 1) : ℤ) - (x j.1 : ℤ)))
  let B : ℝ := ∏ j : Fin K, max (t j) (t j)⁻¹
  have hB_nn : 0 ≤ B := Finset.prod_nonneg fun j _ ↦ by positivity [ht j]
  have hG_ae_dirac : ∀ m : ℕ,
      G =ᵐ[TauCeti.Probability.markovChainLaw (Measure.dirac m) (motzkinQKernel s ρ)]
        fun x ↦ z₀ ^ m * (∏ j : Fin K, t j ^ ((x (j.1 + 1) : ℤ) - (x j.1 : ℤ))) := fun m ↦ by
    filter_upwards [TauCeti.Probability.markovChainLaw_dirac_ae_apply_zero
      (motzkinQKernel s ρ) m] with x hx
    simp [G, hx]
  have hG_int_dirac : ∀ m : ℕ,
      Integrable G (TauCeti.Probability.markovChainLaw (Measure.dirac m) (motzkinQKernel s ρ)) :=
    fun m ↦ ((integrable_prod_zpow_step_markovChainLaw hs₀ hρpos (Measure.dirac m) t ht).const_mul
      (z₀ ^ m)).congr (hG_ae_dirac m).symm
  have hG_int_law : Integrable G (motzkinQChainLaw s ρ α) := by
    have hint := integrable_prod_zpow_step_markovChainLaw hs₀ hρpos
      (motzkinInitAlphaRhoPMF α ρ).toMeasure t ht
    refine hint.mono' (Measurable.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun x ↦ ?_)
    have hprod_nn : 0 ≤ ∏ j : Fin K, t j ^ ((x (j.1 + 1) : ℤ) - (x j.1 : ℤ)) :=
      Finset.prod_nonneg fun j _ ↦ zpow_nonneg (ht j).le _
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hz₀.le _),
      abs_of_nonneg hprod_nn]
    exact mul_le_of_le_one_left hprod_nn (pow_le_one₀ hz₀.le hz₁)
  have hpmf : ∀ m : ℕ, ((motzkinInitAlphaRhoPMF α ρ) m).toReal =
      α m * (Polynomial.Chebyshev.S ℝ (m : ℤ)).eval (ρ + ρ⁻¹) /
        motzkinInitAlphaRhoNormConst α ρ := fun m ↦ by
    rw [motzkinInitAlphaRhoPMF_apply hα hm hρ hs m, ENNReal.toReal_ofReal]
    rw [chebyshev_S_eval_add_inv hρpos.ne']
    exact div_nonneg (mul_nonneg (hα m) (mul_nonneg (pow_nonneg (inv_nonneg.mpr hρpos.le) m)
      (qNat_pos (sq_nonneg ρ) m).le)) hC.le
  have hsum_int : Summable (fun m : ℕ ↦
      ((motzkinInitAlphaRhoPMF α ρ) m).toReal *
        ∫ x, G x ∂(TauCeti.Probability.markovChainLaw (Measure.dirac m) (motzkinQKernel s ρ))) := by
    refine Summable.of_norm_bounded
      ((hs_norm.div_const (motzkinInitAlphaRhoNormConst α ρ)).mul_right B) fun m ↦ ?_
    have hbd_m : |∫ x, G x
        ∂(TauCeti.Probability.markovChainLaw (Measure.dirac m) (motzkinQKernel s ρ))| ≤ B := by
      refine (abs_integral_le_integral_abs).trans ?_
      refine (integral_mono_ae (hG_int_dirac m).abs (integrable_const B) ?_).trans
        (by simp [Measure.real])
      filter_upwards [ae_abs_prod_zpow_step_le hs₀ hρpos (Measure.dirac m) t ht] with x hx
      rw [abs_mul, abs_of_nonneg (pow_nonneg hz₀.le _)]
      calc z₀ ^ x 0 * |∏ j : Fin K, t j ^ ((x (j.1 + 1) : ℤ) - (x j.1 : ℤ))|
          ≤ 1 * B := mul_le_mul (pow_le_one₀ hz₀.le hz₁) hx (abs_nonneg _) zero_le_one
        _ = B := one_mul B
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg, hpmf m]
    exact mul_le_mul_of_nonneg_left hbd_m (by
      rw [chebyshev_S_eval_add_inv hρpos.ne']
      exact div_nonneg (mul_nonneg (hα m) (mul_nonneg (pow_nonneg (inv_nonneg.mpr hρpos.le) m)
        (qNat_pos (sq_nonneg ρ) m).le)) hC.le)
  have hlaw_int : ∫ x, G x ∂(motzkinQChainLaw s ρ α) =
      ∑' m : ℕ, ((motzkinInitAlphaRhoPMF α ρ) m).toReal *
        ∫ x, G x ∂(TauCeti.Probability.markovChainLaw (Measure.dirac m) (motzkinQKernel s ρ)) := by
    rw [motzkinQChainLaw_def, Measure.markovChainLaw_eq_comp, Measure.comp_eq_sum_of_countable,
      integral_sum_measure]
    · refine tsum_congr fun m ↦ ?_
      rw [integral_smul_measure, smul_eq_mul,
        PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton m),
        Kernel.markovChainKernel_apply]
    · rw [← Measure.comp_eq_sum_of_countable, ← Measure.markovChainLaw_eq_comp]
      exact hG_int_law
  rw [hlaw_int, ← tsum_mul_left]
  refine tsum_congr fun m ↦ ?_
  have hstep := listFoldr_tridiagOp_chebyshev_eq_integral_markovChainLaw hs₀ hρpos t ht m
  have hden : (ρ + ρ⁻¹ + s) ^ K ≠ 0 := by positivity
  have hfold : ((List.ofFn t).foldr (fun r w ↦ tridiagOp s r w)
      (fun n ↦ (Polynomial.Chebyshev.S ℝ (n : ℤ)).eval (ρ + ρ⁻¹))) m =
      (ρ + ρ⁻¹ + s) ^ K * ((Polynomial.Chebyshev.S ℝ (m : ℤ)).eval (ρ + ρ⁻¹) *
        ∫ x, (∏ j : Fin K, t j ^ ((x (j.1 + 1) : ℤ) - (x j.1 : ℤ)))
          ∂(TauCeti.Probability.markovChainLaw (Measure.dirac m) (motzkinQKernel s ρ))) := by
    rw [← hstep]; field_simp [hden]
  rw [hpmf m, integral_congr_ae (hG_ae_dirac m), integral_const_mul, hfold]
  field_simp [hC.ne', hden]

/-- Specialization at `ρ = 1` of the initial-law `K`-step expectation formula for
`motzkinBesselChainLaw σ α`. -/
theorem tsum_alpha_zpow_listFoldr_tridiagOp_one_eq_integral_besselChainLaw
    {s z₀ : ℝ} {α : ℕ → ℝ} (hα : ∀ n, 0 ≤ α n) (hm : ∃ m, 0 < α m)
    (hs : Summable (fun n : ℕ ↦ (n : ℝ) * α n))
    (hs₀ : 0 ≤ s) (hz₀ : 0 < z₀) (hz₁ : z₀ ≤ 1) {K : ℕ} (t : Fin K → ℝ) (ht : ∀ j, 0 < t j) :
    (motzkinInitAlphaRhoNormConst α 1 * (2 + s) ^ K)⁻¹ *
        (∑' m : ℕ, (z₀ ^ m * α m) *
          ((List.ofFn t).foldr (fun r w ↦ tridiagOp s r w) (fun n ↦ (n : ℝ) + 1)) m) =
      ∫ x, z₀ ^ (x 0) * (∏ j : Fin K, t j ^ ((x (j.1 + 1) : ℤ) - (x j.1 : ℤ)))
        ∂(motzkinBesselChainLaw s α) := by
  have hs' : Summable (fun n : ℕ ↦ (n : ℝ) * α n * (1 : ℝ) ^ n) := by simpa using hs
  have h := tsum_alpha_zpow_listFoldr_tridiagOp_chebyshev_eq_integral_qChainLaw
    hα hm le_rfl hs' hs₀ hz₀ hz₁ t ht
  have hS : ∀ n : ℕ, (Polynomial.Chebyshev.S ℝ (n : ℤ)).eval ((1 : ℝ) + (1 : ℝ)⁻¹) =
      (n : ℝ) + 1 := fun n ↦ by norm_num
  simp only [hS] at h
  simpa only [inv_one, one_add_one_eq_two, motzkinQChainLaw_one_eq_motzkinBesselChainLaw] using h

/-! ### i.i.d. increment generating function (`\eqref{eq:s}`) -/

/-- Moment generating function `𝔼[r^{ξ_1}]` of a single increment under `motzkinXiPMF σ ρ`. -/
theorem integral_zpow_motzkinXiPMF {s ρ r : ℝ} (hs : 0 ≤ s) (hρ : 0 < ρ) (hr : 0 < r) :
    ∫ ε : ℤ, r ^ ε ∂(motzkinXiPMF s ρ).toMeasure =
      (r * ρ⁻¹ + s + ρ * r⁻¹) / (ρ + ρ⁻¹ + s) := by
  have hint : Integrable (fun ε : ℤ ↦ r ^ ε) (motzkinXiPMF s ρ).toMeasure := by
    refine integrable_of_finset_support {(-1 : ℤ), 0, 1} (fun ε hε ↦ ?_) _
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hε
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      motzkinXiPMF_apply_of_notMem hs hρ hε.2.2 hε.2.1 hε.1]
  have hsupp : ∀ ε ∉ ({(-1 : ℤ), 0, 1} : Finset ℤ),
      ((motzkinXiPMF s ρ) ε).toReal * r ^ ε = 0 := fun ε hε ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hε
    rw [motzkinXiPMF_apply_of_notMem hs hρ hε.2.2 hε.2.1 hε.1, ENNReal.toReal_zero, zero_mul]
  rw [integral_countable hint, tsum_eq_sum (s := {(-1 : ℤ), 0, 1}) (fun ε hε ↦ by
    rw [smul_eq_mul, measureReal_def,
      PMF.toMeasure_apply_singleton (motzkinXiPMF s ρ) ε (measurableSet_singleton ε)]
    exact hsupp ε hε)]
  have hterm : ∀ ε : ℤ, ((motzkinXiPMF s ρ).toMeasure.real {ε}) • (r ^ ε) =
      ((motzkinXiPMF s ρ) ε).toReal * r ^ ε := fun ε ↦ by
    rw [smul_eq_mul, measureReal_def,
      PMF.toMeasure_apply_singleton (motzkinXiPMF s ρ) ε (measurableSet_singleton ε)]
  simp_rw [hterm]
  rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp),
    Finset.sum_singleton, motzkinXiPMF_apply_neg_one hs hρ, motzkinXiPMF_apply_zero hs hρ,
    motzkinXiPMF_apply_one hs hρ]
  have hden : 0 < ρ + ρ⁻¹ + s := by positivity
  rw [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (by positivity), zpow_neg_one, zpow_zero, zpow_one]
  field_simp [hρ.ne', hr.ne', hden.ne']; ring

/-- Product moment generating function (`\eqref{eq:s}`) of the first `K` increments `ξ_1, …, ξ_K`
under `motzkinXiSeqLaw σ ρ`. -/
theorem prod_motzkinXi_mgf_eq_integral_motzkinXiSeqLaw {s₀ ρ : ℝ} (hs₀ : 0 ≤ s₀) (hρ : 0 < ρ)
    {K : ℕ} (s : Fin K → ℝ) (hs : ∀ j, 0 < s j) :
    ∏ j : Fin K, (s j * ρ⁻¹ + s₀ + ρ * (s j)⁻¹) / (ρ + ρ⁻¹ + s₀) =
      ∫ ω, (∏ j : Fin K, s j ^ (ω ⟨j.1 + 1, Nat.succ_pos j.1⟩)) ∂(motzkinXiSeqLaw s₀ ρ) := by
  let idx : Fin K → ℕ+ := fun j ↦ ⟨j.1 + 1, Nat.succ_pos j.1⟩
  have hinj : Function.Injective idx := fun j₁ j₂ h ↦
    Fin.ext (by have := congrArg Subtype.val h; dsimp [idx] at this; omega)
  have hindep : iIndepFun (fun (j : Fin K) (ω : ℕ+ → ℤ) ↦ ω (idx j)) (motzkinXiSeqLaw s₀ ρ) :=
    (iIndepFun_motzkinXiSeqLaw s₀ ρ).precomp hinj
  rw [hindep.integral_fun_prod_comp (f := fun j (ε : ℤ) ↦ s j ^ ε)
    (fun j ↦ (measurable_pi_apply (idx j)).aemeasurable)
    (fun _ ↦ (measurable_of_countable _).aestronglyMeasurable)]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [← integral_map (measurable_pi_apply (idx j)).aemeasurable
    (measurable_of_countable _).aestronglyMeasurable,
    motzkinXiSeqLaw_map_eval s₀ ρ (idx j), integral_zpow_motzkinXiPMF hs₀ hρ (hs j)]

/-! ### Two-geometric initial law identification (`Corollary 1.8`) -/

/-- Success probability `1 - ρ₀ * max 1 ρ₁` of the first geometric component lies in `[0, 1]`. -/
theorem geom_param_one_mem_unitInterval {ρ₀ ρ₁ : ℝ} (hρ₀ : 0 < ρ₀) (hρ₀1 : ρ₀ < 1)
    (hρ₀ρ₁ : ρ₀ * ρ₁ < 1) : 1 - ρ₀ * max 1 ρ₁ ∈ unitInterval := by
  refine ⟨?_, ?_⟩
  · rcases max_cases (1 : ℝ) ρ₁ with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> linarith
  · have : 0 ≤ ρ₀ * max 1 ρ₁ := mul_nonneg hρ₀.le (zero_le_one.trans (le_max_left 1 ρ₁))
    linarith

/-- Success probability `1 - ρ₀ / max 1 ρ₁` of the second geometric component lies in `[0, 1]`. -/
theorem geom_param_two_mem_unitInterval {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) (hρ₀1 : ρ₀ < 1)
    (ρ₁ : ℝ) : 1 - ρ₀ / max 1 ρ₁ ∈ unitInterval := by
  have hmax1 : 1 ≤ max 1 ρ₁ := le_max_left 1 ρ₁
  have hmax0 : 0 < max 1 ρ₁ := lt_of_lt_of_le zero_lt_one hmax1
  refine ⟨?_, ?_⟩
  · have : ρ₀ / max 1 ρ₁ ≤ ρ₀ := div_le_self hρ₀.le hmax1
    linarith
  · have : 0 ≤ ρ₀ / max 1 ρ₁ := div_nonneg hρ₀.le hmax0.le
    linarith

private lemma geometric_conv_singleton_eq_chebyshev (ρ₀ : ℝ) {ρ_hat : ℝ} (hρ_hat : 0 < ρ_hat)
    (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (ρ₀ * ρ_hat) ^ k * (ρ₀ / ρ_hat) ^ (n - k) =
      ρ₀ ^ n * (Polynomial.Chebyshev.S ℝ (n : ℤ)).eval (ρ_hat + ρ_hat⁻¹) := by
  have hterm : ∀ k ∈ Finset.range (n + 1),
      (ρ₀ * ρ_hat) ^ k * (ρ₀ / ρ_hat) ^ (n - k) =
        ρ₀ ^ n * ρ_hat⁻¹ ^ n * (ρ_hat ^ 2) ^ k := by
    intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [mul_pow, div_eq_mul_inv, mul_pow]
    have hρ₀_pow : ρ₀ ^ k * ρ₀ ^ (n - k) = ρ₀ ^ n := by
      rw [← pow_add, Nat.add_sub_of_le hkn]
    have hρ_pow : ρ_hat ^ k * ρ_hat⁻¹ ^ (n - k) = ρ_hat⁻¹ ^ n * (ρ_hat ^ 2) ^ k := by
      refine mul_right_cancel₀ (pow_ne_zero n hρ_hat.ne') ?_
      have h1 : ρ_hat⁻¹ ^ (n - k) * ρ_hat ^ n = ρ_hat ^ k := by
        calc ρ_hat⁻¹ ^ (n - k) * ρ_hat ^ n
            = (ρ_hat⁻¹ ^ (n - k) * ρ_hat ^ (n - k)) * ρ_hat ^ k := by
              rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hkn]
          _ = ρ_hat ^ k := by
              rw [← mul_pow, inv_mul_cancel₀ hρ_hat.ne', one_pow, one_mul]
      have h2 : ρ_hat⁻¹ ^ n * (ρ_hat ^ 2) ^ k * ρ_hat ^ n = (ρ_hat ^ 2) ^ k := by
        calc ρ_hat⁻¹ ^ n * (ρ_hat ^ 2) ^ k * ρ_hat ^ n
            = (ρ_hat⁻¹ ^ n * ρ_hat ^ n) * (ρ_hat ^ 2) ^ k := by ring
          _ = (ρ_hat ^ 2) ^ k := by
              rw [← mul_pow, inv_mul_cancel₀ hρ_hat.ne', one_pow, one_mul]
      calc ρ_hat ^ k * ρ_hat⁻¹ ^ (n - k) * ρ_hat ^ n
          = ρ_hat ^ k * (ρ_hat⁻¹ ^ (n - k) * ρ_hat ^ n) := by ring
        _ = ρ_hat ^ k * ρ_hat ^ k := by rw [h1]
        _ = (ρ_hat ^ 2) ^ k := by rw [← pow_add, ← two_mul, pow_mul]
        _ = ρ_hat⁻¹ ^ n * (ρ_hat ^ 2) ^ k * ρ_hat ^ n := h2.symm
    calc ρ₀ ^ k * ρ_hat ^ k * (ρ₀ ^ (n - k) * ρ_hat⁻¹ ^ (n - k))
        = (ρ₀ ^ k * ρ₀ ^ (n - k)) * (ρ_hat ^ k * ρ_hat⁻¹ ^ (n - k)) := by ring
      _ = ρ₀ ^ n * (ρ_hat⁻¹ ^ n * (ρ_hat ^ 2) ^ k) := by rw [hρ₀_pow, hρ_pow]
      _ = ρ₀ ^ n * ρ_hat⁻¹ ^ n * (ρ_hat ^ 2) ^ k := by ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← qNat_def,
    chebyshev_S_eval_add_inv hρ_hat.ne', mul_assoc]

private lemma map_add_geometricMeasure_singleton {p₁ p₂ : unitInterval} (hp₁ : p₁ ≠ 0)
    (hp₂ : p₂ ≠ 0) (n : ℕ) :
    (((ProbabilityTheory.geometricMeasure p₁).prod
        (ProbabilityTheory.geometricMeasure p₂)).map (fun x : ℕ × ℕ ↦ x.1 + x.2)) {n} =
      ENNReal.ofReal ((p₁ : ℝ) * (p₂ : ℝ) *
        ∑ k ∈ Finset.range (n + 1), (1 - (p₁ : ℝ)) ^ k * (1 - (p₂ : ℝ)) ^ (n - k)) := by
  have hmeas : Measurable (fun x : ℕ × ℕ ↦ x.1 + x.2) := measurable_fst.add measurable_snd
  have hpre : (fun x : ℕ × ℕ ↦ x.1 + x.2) ⁻¹' {n} =
      ⋃ k ∈ Finset.range (n + 1), ({k} ×ˢ {n - k} : Set (ℕ × ℕ)) := by
    ext ⟨a, b⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_prod,
      Finset.mem_range]
    exact ⟨fun h ↦ ⟨a, by omega, rfl, by omega⟩, fun ⟨k, _, ha, hb⟩ ↦ by omega⟩
  rw [Measure.map_apply hmeas (measurableSet_singleton n), hpre, measure_biUnion_finset]
  · simp_rw [Measure.prod_prod, ProbabilityTheory.geometricMeasure_singleton hp₁,
      ProbabilityTheory.geometricMeasure_singleton hp₂]
    have hmul : ∀ k ∈ Finset.range (n + 1),
        ENNReal.ofReal ((1 - (p₁ : ℝ)) ^ k * (p₁ : ℝ)) *
          ENNReal.ofReal ((1 - (p₂ : ℝ)) ^ (n - k) * (p₂ : ℝ)) =
        ENNReal.ofReal ((p₁ : ℝ) * (p₂ : ℝ) *
          ((1 - (p₁ : ℝ)) ^ k * (1 - (p₂ : ℝ)) ^ (n - k))) := fun k _ ↦ by
      rw [← ENNReal.ofReal_mul (ProbabilityTheory.geometricMeasure_nonneg p₁ k)]
      congr 1; ring
    rw [Finset.sum_congr rfl hmul, ← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ by
      have := ProbabilityTheory.geometricMeasure_nonneg p₁ k
      have := ProbabilityTheory.geometricMeasure_nonneg p₂ (n - k)
      nlinarith), ← Finset.mul_sum]
  · intro i _ j _ hij
    rw [Function.onFun, Set.disjoint_left]
    rintro ⟨a, b⟩ ⟨ha1, _⟩ ⟨ha2, _⟩
    exact hij (ha1.symm.trans ha2)
  · intro k _
    exact (measurableSet_singleton k).prod (measurableSet_singleton (n - k))

/-- Exact normalizing constant `C_{α, ρ̂} = ((1 - ρ₀ ρ̂)(1 - ρ₀ / ρ̂))⁻¹` in Corollary 1.8 for
geometric weights `α_n = ρ₀^n` and `ρ̂ = max 1 ρ₁`. -/
theorem motzkinInitAlphaRhoNormConst_geom {ρ₀ ρ₁ : ℝ} (hρ₀ : 0 < ρ₀) (hρ₀1 : ρ₀ < 1)
    (hρ₀ρ₁ : ρ₀ * ρ₁ < 1) :
    let ρ_hat := max 1 ρ₁
    motzkinInitAlphaRhoNormConst (fun n ↦ ρ₀ ^ n) ρ_hat =
      ((1 - ρ₀ * ρ_hat) * (1 - ρ₀ / ρ_hat))⁻¹ := by
  intro ρ_hat
  have hp₁ := geom_param_one_mem_unitInterval hρ₀ hρ₀1 hρ₀ρ₁
  have hp₂ := geom_param_two_mem_unitInterval hρ₀ hρ₀1 ρ₁
  have hmax1 : 1 ≤ ρ_hat := le_max_left 1 ρ₁
  have hmax0 : 0 < ρ_hat := lt_of_lt_of_le zero_lt_one hmax1
  have hp₁_pos : 0 < 1 - ρ₀ * ρ_hat := by
    rcases max_cases (1 : ℝ) ρ₁ with ⟨h, _⟩ | ⟨h, _⟩ <;> simp only [ρ_hat, h] <;> linarith
  have hp₂_pos : 0 < 1 - ρ₀ / ρ_hat := by
    have : ρ₀ / ρ_hat ≤ ρ₀ := div_le_self hρ₀.le hmax1
    linarith
  have hp₁_ne : (⟨1 - ρ₀ * ρ_hat, hp₁⟩ : unitInterval) ≠ 0 := by
    intro h; have := congrArg Subtype.val h; dsimp at this; linarith
  have hp₂_ne : (⟨1 - ρ₀ / ρ_hat, hp₂⟩ : unitInterval) ≠ 0 := by
    intro h; have := congrArg Subtype.val h; dsimp at this; linarith
  let μ_conv : Measure ℕ :=
    ((ProbabilityTheory.geometricMeasure ⟨1 - ρ₀ * ρ_hat, hp₁⟩).prod
      (ProbabilityTheory.geometricMeasure ⟨1 - ρ₀ / ρ_hat, hp₂⟩)).map
      (fun x : ℕ × ℕ ↦ x.1 + x.2)
  have hmeas : Measurable (fun x : ℕ × ℕ ↦ x.1 + x.2) := measurable_fst.add measurable_snd
  have htot : ∑' n : ℕ, μ_conv {n} = 1 := by
    rw [← measure_iUnion (fun i j hij ↦ Set.disjoint_singleton.mpr hij)
      (fun _ ↦ measurableSet_singleton _), Set.iUnion_of_singleton]
    dsimp [μ_conv]
    rw [Measure.map_apply hmeas MeasurableSet.univ, Set.preimage_univ, measure_univ]
  have hs_geom : Summable (fun n : ℕ ↦ (n : ℝ) * ρ₀ ^ n * ρ_hat ^ n) := by
    have hr_nn : 0 ≤ ρ₀ * ρ_hat := mul_nonneg hρ₀.le hmax0.le
    have hr_lt : ρ₀ * ρ_hat < 1 := by linarith
    simpa only [pow_one, mul_pow, mul_assoc] using
      summable_pow_mul_geometric_of_norm_lt_one 1 (r := ρ₀ * ρ_hat)
        (by simpa [Real.norm_of_nonneg hr_nn] using hr_lt)
  have hs_norm := summable_motzkinInitAlphaRhoNormConst (fun n ↦ pow_nonneg hρ₀.le n) hmax1 hs_geom
  have hterm : ∀ n : ℕ, μ_conv {n} = ENNReal.ofReal
      ((1 - ρ₀ * ρ_hat) * (1 - ρ₀ / ρ_hat) *
        (ρ₀ ^ n * (Polynomial.Chebyshev.S ℝ (n : ℤ)).eval (ρ_hat + ρ_hat⁻¹))) := fun n ↦ by
    rw [map_add_geometricMeasure_singleton hp₁_ne hp₂_ne n]
    simp only [sub_sub_cancel, geometric_conv_singleton_eq_chebyshev ρ₀ hmax0 n]
  have hnn_term : ∀ n : ℕ, 0 ≤ (1 - ρ₀ * ρ_hat) * (1 - ρ₀ / ρ_hat) *
      (ρ₀ ^ n * (Polynomial.Chebyshev.S ℝ (n : ℤ)).eval (ρ_hat + ρ_hat⁻¹)) := fun n ↦ by
    rw [chebyshev_S_eval_add_inv hmax0.ne']
    exact mul_nonneg (mul_nonneg hp₁_pos.le hp₂_pos.le)
      (mul_nonneg (pow_nonneg hρ₀.le n)
        (mul_nonneg (pow_nonneg (inv_nonneg.mpr hmax0.le) n) (qNat_pos (sq_nonneg ρ_hat) n).le))
  simp_rw [hterm] at htot
  rw [← ENNReal.ofReal_tsum_of_nonneg hnn_term (hs_norm.mul_left _), tsum_mul_left,
    ← motzkinInitAlphaRhoNormConst_def] at htot
  have hprod_pos : 0 < (1 - ρ₀ * ρ_hat) * (1 - ρ₀ / ρ_hat) := mul_pos hp₁_pos hp₂_pos
  have hC_nn : 0 ≤ motzkinInitAlphaRhoNormConst (fun n ↦ ρ₀ ^ n) ρ_hat :=
    (motzkinInitAlphaRhoNormConst_pos (fun n ↦ pow_nonneg hρ₀.le n)
      ⟨0, by simp⟩ hmax0 hs_norm).le
  have heq1 : (1 - ρ₀ * ρ_hat) * (1 - ρ₀ / ρ_hat) *
      motzkinInitAlphaRhoNormConst (fun n ↦ ρ₀ ^ n) ρ_hat = 1 := by
    have h := congrArg ENNReal.toReal htot
    rwa [ENNReal.toReal_ofReal (mul_nonneg hprod_pos.le hC_nn), ENNReal.toReal_one] at h
  exact eq_inv_of_mul_eq_one_right heq1

/-- Singleton probability mass of `motzkinInitAlphaRhoPMF (fun n ↦ ρ₀ ^ n) (max 1 ρ₁)` in
Corollary 1.8. -/
theorem motzkinInitAlphaRhoPMF_geom_apply {ρ₀ ρ₁ : ℝ} (hρ₀ : 0 < ρ₀) (hρ₀1 : ρ₀ < 1)
    (hρ₀ρ₁ : ρ₀ * ρ₁ < 1) (n : ℕ) :
    let ρ_hat := max 1 ρ₁
    motzkinInitAlphaRhoPMF (fun n ↦ ρ₀ ^ n) ρ_hat n =
      ENNReal.ofReal ((1 - ρ₀ * ρ_hat) * (1 - ρ₀ / ρ_hat) *
        ∑ k ∈ Finset.range (n + 1), (ρ₀ * ρ_hat) ^ k * (ρ₀ / ρ_hat) ^ (n - k)) := by
  intro ρ_hat
  have hmax1 : 1 ≤ ρ_hat := le_max_left 1 ρ₁
  have hmax0 : 0 < ρ_hat := lt_of_lt_of_le zero_lt_one hmax1
  have hp₁_pos : 0 < 1 - ρ₀ * ρ_hat := by
    rcases max_cases (1 : ℝ) ρ₁ with ⟨h, _⟩ | ⟨h, _⟩ <;> simp only [ρ_hat, h] <;> linarith
  have hs_geom : Summable (fun n : ℕ ↦ (n : ℝ) * ρ₀ ^ n * ρ_hat ^ n) := by
    have hr_nn : 0 ≤ ρ₀ * ρ_hat := mul_nonneg hρ₀.le hmax0.le
    simpa only [pow_one, mul_pow, mul_assoc] using
      summable_pow_mul_geometric_of_norm_lt_one 1 (r := ρ₀ * ρ_hat)
        (by simpa [Real.norm_of_nonneg hr_nn] using hp₁_pos)
  rw [motzkinInitAlphaRhoPMF_apply (fun k ↦ pow_nonneg hρ₀.le k) ⟨0, by simp⟩ hmax1 hs_geom n,
    motzkinInitAlphaRhoNormConst_geom hρ₀ hρ₀1 hρ₀ρ₁,
    geometric_conv_singleton_eq_chebyshev ρ₀ hmax0 n, div_inv_eq_mul]
  congr 1; ring

/-- Corollary 1.8 initial law identification: for `α_n = ρ₀^n`, `β_n = ρ₁^n` with `0 < ρ₀ < 1`
and `ρ₀ * ρ₁ < 1`, the initial law `Z_0` under `motzkinInitAlphaRhoPMF α (max 1 ρ₁)` is the
convolution of two independent geometric distributions with success probabilities
`1 - ρ₀ * max 1 ρ₁` and `1 - ρ₀ / max 1 ρ₁`. -/
theorem motzkinInitAlphaRhoPMF_toMeasure_geom_eq_add_geometricMeasure
    {ρ₀ ρ₁ : ℝ} (hρ₀ : 0 < ρ₀) (hρ₀1 : ρ₀ < 1) (hρ₀ρ₁ : ρ₀ * ρ₁ < 1) :
    (motzkinInitAlphaRhoPMF (fun n ↦ ρ₀ ^ n) (max 1 ρ₁)).toMeasure =
      ((ProbabilityTheory.geometricMeasure
          ⟨1 - ρ₀ * max 1 ρ₁, geom_param_one_mem_unitInterval hρ₀ hρ₀1 hρ₀ρ₁⟩).prod
        (ProbabilityTheory.geometricMeasure
          ⟨1 - ρ₀ / max 1 ρ₁, geom_param_two_mem_unitInterval hρ₀ hρ₀1 ρ₁⟩)).map
        (fun x : ℕ × ℕ ↦ x.1 + x.2) := by
  let ρ_hat := max 1 ρ₁
  have hp₁ := geom_param_one_mem_unitInterval hρ₀ hρ₀1 hρ₀ρ₁
  have hp₂ := geom_param_two_mem_unitInterval hρ₀ hρ₀1 ρ₁
  have hmax1 : 1 ≤ ρ_hat := le_max_left 1 ρ₁
  have hp₁_ne : (⟨1 - ρ₀ * ρ_hat, hp₁⟩ : unitInterval) ≠ 0 := by
    intro h; have := congrArg Subtype.val h; dsimp at this
    rcases max_cases (1 : ℝ) ρ₁ with ⟨hm, _⟩ | ⟨hm, _⟩ <;>
      simp only [ρ_hat, hm] at this <;> linarith
  have hp₂_ne : (⟨1 - ρ₀ / ρ_hat, hp₂⟩ : unitInterval) ≠ 0 := by
    intro h; have := congrArg Subtype.val h; dsimp at this
    have : ρ₀ / ρ_hat ≤ ρ₀ := div_le_self hρ₀.le hmax1
    linarith
  refine Measure.ext_of_singleton fun n ↦ ?_
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton n),
    motzkinInitAlphaRhoPMF_geom_apply hρ₀ hρ₀1 hρ₀ρ₁ n,
    map_add_geometricMeasure_singleton hp₁_ne hp₂_ne n]
  simp only [sub_sub_cancel]
  rfl

end Papers.arxiv_2304_00924
end
