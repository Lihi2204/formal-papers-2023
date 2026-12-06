module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. Colombo, I. Sabadini, D. C. Struppa, A.
   Yger, "Analyticity and supershift with irregular sampling", arXiv:2312.05089,
   https://arxiv.org/abs/2312.05089. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_05089.OscillatorySampling

/-!
# Almost Regular Superoscillating Sequences

Formalizes Section 2, Proposition 2.3 of F. Colombo, I. Sabadini, D. C.
Struppa, and A. Yger, *Analyticity and supershift with irregular sampling* (`arXiv:2312.05089`):

1. **Exponential-type convergence**: `almostRegularTrigPoly_tendstoUniformlyInExpC` proving that
   $z \mapsto T_{n+1}^{\boldsymbol{\Xi}}[a](z)$ converges in $\mathrm{Exp}(\mathbb{C})$ towards
   $z \mapsto e^{i a z}$, uniformly with respect to $a \in K_{\mathbb{R}}$ and the almost regular
   sampling data $\boldsymbol{\Xi}$.
2. **Generalized trigonometric polynomial expansion and superoscillation**:
   `almostRegularCoeff`, `genTrigPoly_almostRegular_eq`, and
   `almostRegularTrigPoly_isSuperoscillating`.

## Main declarations

* `almostRegularTrigPoly_tendstoUniformlyInExpC`: Proposition 2.3.
* `almostRegularCoeff`, `genTrigPoly_almostRegular_eq`,
  `almostRegularTrigPoly_isSuperoscillating`: expansion over $H^{\boldsymbol{\Xi}}$ and
  superoscillation corollary.

## Source correspondence

In `main.tex` (`arXiv:2312.05089`):

* Section 2, Proposition 2.3 —
  `almostRegularTrigPoly_tendstoUniformlyInExpC`, `almostRegularCoeff`,
  `genTrigPoly_almostRegular_eq`, `almostRegularTrigPoly_isSuperoscillating`.
-/

public section

open Filter Metric Set Topology
open scoped BigOperators

namespace Papers.arxiv_2312_05089

/-- For any compact $K_{\mathbb{R}} \subset \mathbb{R}$, the sequence of entire functions
$z \mapsto T_{n+1}^{\boldsymbol{\Xi}}[a](z)$ converges in $\mathrm{Exp}(\mathbb{C})$ towards
$z \mapsto e^{i a z}$ uniformly with respect to both $a \in K_{\mathbb{R}}$ and the almost
regular sampling collection $\boldsymbol{\Xi}$. -/
theorem almostRegularTrigPoly_tendstoUniformlyInExpC {KR : Set ℝ} (hKR : IsCompact KR) :
    TendstoUniformlyInExpC
      (fun n (q : {p : ℝ × (∀ m : ℕ, Fin (m + 1) → ℝ) // p.1 ∈ KR ∧ IsAlmostRegularData p.2})
        (z : ℂ) ↦ almostRegularTrigPoly q.1.2 n q.1.1 z)
      (fun q z ↦ Complex.exp (Complex.I * (q.1.1 : ℂ) * z)) := by
  obtain ⟨M₀, hM₀⟩ := isBounded_iff_forall_norm_le.mp hKR.isBounded
  let Ma : ℝ := max M₀ 1
  have hMa_ge1 : 1 ≤ Ma := le_max_right M₀ 1
  have ha_le : ∀ a ∈ KR, |a| ≤ Ma := fun a ha ↦ by
    have h := (hM₀ a ha).trans (le_max_left M₀ 1)
    rwa [Real.norm_eq_abs] at h
  have hstep_bound : ∀ {Ξ : ∀ m : ℕ, Fin (m + 1) → ℝ}, IsAlmostRegularData Ξ →
      ∀ (n : ℕ) (k : Fin (n + 1)),
        0 ≤ almostRegularStep Ξ n k ∧ almostRegularStep Ξ n k ≤ 1 / ((n + 1 : ℕ) : ℝ) := by
    intro Ξ hΞ n k
    have hN : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have h0 : 0 ≤ Ξ n k := (hΞ n k).1
    have h1 : Ξ n k ≤ 1 := (hΞ n k).2
    have hdiv_le : Ξ n k / ((n + 1 : ℕ) : ℝ) ≤ 1 :=
      (div_le_one hN).mpr (h1.trans (by exact_mod_cast Nat.le_add_left 1 n))
    refine ⟨div_nonneg (sub_nonneg.mpr hdiv_le) hN.le, ?_⟩
    rw [almostRegularStep_def]
    exact div_le_div_of_nonneg_right (by linarith [div_nonneg h0 hN.le]) hN.le
  have hfactor : ∀ (Ξ : ∀ m : ℕ, Fin (m + 1) → ℝ) (n : ℕ) (k : Fin (n + 1)) (a : ℝ) (z : ℂ),
      ((((1 + a) / 2 : ℝ) : ℂ) *
          Complex.exp (Complex.I * z * (almostRegularStep Ξ n k : ℂ)) +
        (((1 - a) / 2 : ℝ) : ℂ) *
          Complex.exp (-Complex.I * z * (almostRegularStep Ξ n k : ℂ))) =
      Complex.cos (z * (almostRegularStep Ξ n k : ℂ)) +
        Complex.I * (a : ℂ) * Complex.sin (z * (almostRegularStep Ξ n k : ℂ)) := by
    intro Ξ n k a z
    set w : ℂ := z * (almostRegularStep Ξ n k : ℂ)
    rw [show Complex.I * z * (almostRegularStep Ξ n k : ℂ) = w * Complex.I by dsimp [w]; ring,
      show -Complex.I * z * (almostRegularStep Ξ n k : ℂ) = (-w) * Complex.I by dsimp [w]; ring,
      Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
    push_cast
    ring
  refine ⟨?_, ?_, ?_⟩
  · intro n q
    simp_rw [almostRegularTrigPoly_def]
    fun_prop
  · refine ⟨1, zero_lt_one, Ma + 1, by positivity, fun n q z ↦ ?_⟩
    dsimp only
    rw [one_mul, almostRegularTrigPoly_def]
    set N : ℕ := n + 1
    have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
    calc
      ‖∏ k : Fin N,
          ((((1 + q.1.1) / 2 : ℝ) : ℂ) *
              Complex.exp (Complex.I * z * (almostRegularStep q.1.2 n k : ℂ)) +
            (((1 - q.1.1) / 2 : ℝ) : ℂ) *
              Complex.exp (-Complex.I * z * (almostRegularStep q.1.2 n k : ℂ)))‖
          ≤ ∏ k : Fin N,
              ‖((((1 + q.1.1) / 2 : ℝ) : ℂ) *
                  Complex.exp (Complex.I * z * (almostRegularStep q.1.2 n k : ℂ)) +
                (((1 - q.1.1) / 2 : ℝ) : ℂ) *
                  Complex.exp (-Complex.I * z * (almostRegularStep q.1.2 n k : ℂ)))‖ :=
            Finset.norm_prod_le Finset.univ _
      _ ≤ ∏ _k : Fin N, Real.exp ((Ma + 1) * ‖z‖ / (N : ℝ)) := by
            gcongr with k _
            rw [hfactor]
            refine (norm_cos_add_I_mul_sin_le_exp q.1.1 _).trans (Real.exp_le_exp.mpr ?_)
            have hα := hstep_bound q.2.2 n k
            have hw_norm : ‖z * (almostRegularStep q.1.2 n k : ℂ)‖ ≤ ‖z‖ / (N : ℝ) := by
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hα.1]
              calc
                ‖z‖ * almostRegularStep q.1.2 n k ≤ ‖z‖ * (1 / (N : ℝ)) :=
                  mul_le_mul_of_nonneg_left hα.2 (norm_nonneg z)
                _ = ‖z‖ / (N : ℝ) := by ring
            have ha := ha_le q.1.1 q.2.1
            calc
              (|q.1.1| + 1) * ‖z * (almostRegularStep q.1.2 n k : ℂ)‖
                  ≤ (Ma + 1) * (‖z‖ / (N : ℝ)) := by gcongr
              _ = (Ma + 1) * ‖z‖ / (N : ℝ) := by ring
      _ = Real.exp ((Ma + 1) * ‖z‖) := by
            simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]
            congr 1
            field_simp [ne_of_gt hN_pos]
  · intro KC hKC
    obtain ⟨M₁, hM₁⟩ := isBounded_iff_forall_norm_le.mp hKC.isBounded
    let Mz : ℝ := max M₁ 1
    have hMz_ge1 : 1 ≤ Mz := le_max_right M₁ 1
    have hz_le : ∀ z ∈ KC, ‖z‖ ≤ Mz := fun z hz ↦ (hM₁ z hz).trans (le_max_left M₁ 1)
    let B : ℝ := Real.exp ((Ma + 1) * Mz)
    let C₂ : ℝ := Real.cosh Mz + Ma * Real.cosh Mz + Ma ^ 2 * Real.exp (Ma * Mz)
    have hC₂_nn : 0 ≤ C₂ := by positivity
    let Ctot : ℝ := B * C₂ * Mz ^ 2 + Real.exp (Ma * Mz) * (Ma * Mz)
    rw [Metric.tendstoUniformlyOn_iff]
    intro δ hδ
    have h_inv : ∀ᶠ n in atTop, Ctot / ((n + 1 : ℕ) : ℝ) < δ := by
      have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)
      exact (tendsto_order.mp (tendsto_const_nhds.div_atTop ht)).2 δ hδ
    filter_upwards [h_inv] with n hn_inv ⟨q, z⟩ hqz
    rw [dist_eq_norm]
    dsimp only
    have ha : |q.1.1| ≤ Ma := ha_le q.1.1 q.2.1
    have hz : ‖z‖ ≤ Mz := hz_le z hqz.2
    set N : ℕ := n + 1
    have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
    have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    let Bstep : ℝ := Real.exp ((Ma + 1) * Mz / (N : ℝ))
    have hBstep_ge1 : 1 ≤ Bstep := Real.one_le_exp (by positivity)
    have hBstep_pow : Bstep ^ N = B := by
      dsimp [Bstep, B]
      rw [← Real.exp_nat_mul]
      congr 1
      field_simp [ne_of_gt hN_pos]
    let u : Fin N → ℂ := fun k ↦
      Complex.cos (z * (almostRegularStep q.1.2 n k : ℂ)) +
        Complex.I * (q.1.1 : ℂ) * Complex.sin (z * (almostRegularStep q.1.2 n k : ℂ))
    let v : Fin N → ℂ := fun k ↦
      Complex.exp (Complex.I * (q.1.1 : ℂ) * (z * (almostRegularStep q.1.2 n k : ℂ)))
    have hw_norm : ∀ k : Fin N, ‖z * (almostRegularStep q.1.2 n k : ℂ)‖ ≤ Mz / (N : ℝ) := by
      intro k
      have hα := hstep_bound q.2.2 n k
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hα.1]
      calc
        ‖z‖ * almostRegularStep q.1.2 n k ≤ Mz * (1 / (N : ℝ)) :=
          mul_le_mul hz hα.2 hα.1 (zero_le_one.trans hMz_ge1)
        _ = Mz / (N : ℝ) := by ring
    have hw_le_Mz : ∀ k : Fin N, ‖z * (almostRegularStep q.1.2 n k : ℂ)‖ ≤ Mz := fun k ↦
      (hw_norm k).trans (div_le_self (zero_le_one.trans hMz_ge1)
        (by exact_mod_cast Nat.le_add_left 1 n))
    have hu_bound : ∀ k : Fin N, ‖u k‖ ≤ Bstep := fun k ↦ by
      refine (norm_cos_add_I_mul_sin_le_exp q.1.1 _).trans (Real.exp_le_exp.mpr ?_)
      calc
        (|q.1.1| + 1) * ‖z * (almostRegularStep q.1.2 n k : ℂ)‖ ≤ (Ma + 1) * (Mz / (N : ℝ)) := by
          gcongr
          exact hw_norm k
        _ = (Ma + 1) * Mz / (N : ℝ) := by ring
    have hv_bound : ∀ k : Fin N, ‖v k‖ ≤ Bstep := fun k ↦ by
      dsimp [v]
      rw [Complex.norm_exp]
      refine Real.exp_le_exp.mpr ?_
      calc
        (Complex.I * (q.1.1 : ℂ) * (z * (almostRegularStep q.1.2 n k : ℂ))).re
            ≤ ‖Complex.I * (q.1.1 : ℂ) * (z * (almostRegularStep q.1.2 n k : ℂ))‖ :=
              Complex.re_le_norm _
        _ = |q.1.1| * ‖z * (almostRegularStep q.1.2 n k : ℂ)‖ := by
            rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
        _ ≤ (Ma + 1) * (Mz / (N : ℝ)) := by
            calc
              |q.1.1| * ‖z * (almostRegularStep q.1.2 n k : ℂ)‖ ≤ Ma * (Mz / (N : ℝ)) :=
                mul_le_mul ha (hw_norm k) (norm_nonneg _) (zero_le_one.trans hMa_ge1)
              _ ≤ (Ma + 1) * (Mz / (N : ℝ)) := by gcongr; linarith
        _ = (Ma + 1) * Mz / (N : ℝ) := by ring
    have huv_bound : ∀ k : Fin N, ‖u k - v k‖ ≤ C₂ * (Mz / (N : ℝ)) ^ 2 := fun k ↦ by
      refine (norm_cos_add_I_mul_sin_sub_exp_le q.1.1 (hw_le_Mz k)).trans ?_
      have hM₂ : Real.cosh Mz + |q.1.1| * Real.cosh Mz + |q.1.1| ^ 2 * Real.exp (|q.1.1| * Mz) ≤
          C₂ := by
        dsimp [C₂]
        gcongr
      exact mul_le_mul hM₂ (pow_le_pow_left₀ (norm_nonneg _) (hw_norm k) 2) (sq_nonneg _) hC₂_nn
    have hprod := norm_prod_fin_sub_prod_fin_le N u v hBstep_ge1 (by positivity)
      hu_bound hv_bound huv_bound
    rw [hBstep_pow] at hprod
    have hprod_simpl : (N : ℝ) * B * (C₂ * (Mz / (N : ℝ)) ^ 2) = B * C₂ * Mz ^ 2 / (N : ℝ) := by
      field_simp [ne_of_gt hN_pos]
    rw [hprod_simpl] at hprod
    have hu_eq : almostRegularTrigPoly q.1.2 n q.1.1 z = ∏ k : Fin N, u k := by
      rw [almostRegularTrigPoly_def]
      refine Finset.prod_congr rfl fun k _ ↦ hfactor q.1.2 n k q.1.1 z
    let z₁ : ℂ := ∑ k : Fin N,
      Complex.I * (q.1.1 : ℂ) * (z * (almostRegularStep q.1.2 n k : ℂ))
    let z₂ : ℂ := Complex.I * (q.1.1 : ℂ) * z
    have hv_eq : (∏ k : Fin N, v k) = Complex.exp z₁ := by
      dsimp [v, z₁]
      rw [← Complex.exp_sum]
    have hre1 : z₁.re ≤ Ma * Mz := by
      calc
        z₁.re ≤ ‖z₁‖ := Complex.re_le_norm _
        _ ≤ ∑ k : Fin N, ‖Complex.I * (q.1.1 : ℂ) * (z * (almostRegularStep q.1.2 n k : ℂ))‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _k : Fin N, Ma * (Mz / (N : ℝ)) := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
            exact mul_le_mul ha (hw_norm k) (norm_nonneg _) (zero_le_one.trans hMa_ge1)
        _ = Ma * Mz := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp [ne_of_gt hN_pos]
    have hre2 : z₂.re ≤ Ma * Mz := by
      calc
        z₂.re ≤ ‖z₂‖ := Complex.re_le_norm _
        _ = |q.1.1| * ‖z‖ := by
            dsimp [z₂]
            rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
        _ ≤ Ma * Mz := mul_le_mul ha hz (norm_nonneg z) (zero_le_one.trans hMa_ge1)
    have hdiff_z : ‖z₁ - z₂‖ ≤ Ma * Mz / (N : ℝ) := by
      have hsum_step : ∑ k : Fin N, (almostRegularStep q.1.2 n k : ℂ) =
          1 - (∑ k : Fin N, (q.1.2 n k : ℂ)) / (N : ℂ) ^ 2 := by
        simp only [almostRegularStep_def, Complex.ofReal_div, Complex.ofReal_sub,
          Complex.ofReal_one]
        dsimp [N]
        rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, mul_one, sub_div, div_self hN_ne]
        congr 1
        rw [← Finset.sum_div]
        field_simp [hN_ne]
      have hz1_eq : z₁ = Complex.I * (q.1.1 : ℂ) * z *
          ∑ k : Fin N, (almostRegularStep q.1.2 n k : ℂ) := by
        dsimp [z₁]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hz1_eq, hsum_step]
      have hsub : Complex.I * (q.1.1 : ℂ) * z *
          (1 - (∑ k : Fin N, (q.1.2 n k : ℂ)) / (N : ℂ) ^ 2) - z₂ =
          -(Complex.I * (q.1.1 : ℂ) * z * ((∑ k : Fin N, (q.1.2 n k : ℂ)) / (N : ℂ) ^ 2)) := by
        dsimp [z₂]
        ring
      rw [hsub, norm_neg, norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul,
        Complex.norm_real, Real.norm_eq_abs, norm_div, norm_pow, Complex.norm_natCast]
      have hsum_ξ : ‖∑ k : Fin N, (q.1.2 n k : ℂ)‖ ≤ (N : ℝ) := by
        calc
          ‖∑ k : Fin N, (q.1.2 n k : ℂ)‖ ≤ ∑ k : Fin N, ‖(q.1.2 n k : ℂ)‖ := norm_sum_le _ _
          _ ≤ ∑ _k : Fin N, (1 : ℝ) := by
              refine Finset.sum_le_sum fun k _ ↦ ?_
              rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (q.2.2 n k).1]
              exact (q.2.2 n k).2
          _ = (N : ℝ) := by simp
      calc
        |q.1.1| * ‖z‖ * (‖∑ k : Fin N, (q.1.2 n k : ℂ)‖ / (N : ℝ) ^ 2)
            ≤ Ma * Mz * ((N : ℝ) / (N : ℝ) ^ 2) := by gcongr
        _ = Ma * Mz / (N : ℝ) := by field_simp [ne_of_gt hN_pos]
    have hexp_diff :
        ‖Complex.exp z₁ - Complex.exp z₂‖ ≤ Real.exp (Ma * Mz) * (Ma * Mz / (N : ℝ)) := by
      refine (norm_exp_sub_exp_le z₁ z₂).trans ?_
      exact mul_le_mul (Real.exp_le_exp.mpr (max_le hre1 hre2)) hdiff_z (norm_nonneg _)
        (Real.exp_pos _).le
    rw [hu_eq, norm_sub_rev]
    rw [hv_eq] at hprod
    calc
      ‖∏ k : Fin N, u k - Complex.exp (Complex.I * (q.1.1 : ℂ) * z)‖
          ≤ ‖∏ k : Fin N, u k - Complex.exp z₁‖ +
              ‖Complex.exp z₁ - Complex.exp (Complex.I * (q.1.1 : ℂ) * z)‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ B * C₂ * Mz ^ 2 / (N : ℝ) + Real.exp (Ma * Mz) * (Ma * Mz / (N : ℝ)) :=
            add_le_add hprod hexp_diff
      _ = Ctot / (N : ℝ) := by
            dsimp [Ctot]
            ring
      _ < δ := hn_inv

/-- Grouped polynomial amplitudes of the almost regular sequence $T_{n+1}^{\boldsymbol{\Xi}}[a]$
indexed by the distinct Minkowski-sum frequencies in $H^{\boldsymbol{\Xi}}$. -/
noncomputable def almostRegularCoeff {Ξ : ∀ n : ℕ, Fin (n + 1) → ℝ} (hΞ : IsAlmostRegularData Ξ)
    (n : ℕ) (ν : Fin ((almostRegularFreqArray hΞ).deg n + 1)) (a : ℝ) : ℂ :=
  ∑ σ : Fin (n + 1) → Bool,
    if almostRegularSignedSum Ξ n σ = (almostRegularFreqArray hΞ).freq n ν then
      ∏ k : Fin (n + 1),
        (if σ k then (((1 - a) / 2 : ℝ) : ℂ) else (((1 + a) / 2 : ℝ) : ℂ))
    else 0

/-- Definitional unfolding of `almostRegularCoeff`. -/
theorem almostRegularCoeff_def {Ξ : ∀ n : ℕ, Fin (n + 1) → ℝ} (hΞ : IsAlmostRegularData Ξ)
    (n : ℕ) (ν : Fin ((almostRegularFreqArray hΞ).deg n + 1)) (a : ℝ) :
    almostRegularCoeff hΞ n ν a =
      ∑ σ : Fin (n + 1) → Bool,
        if almostRegularSignedSum Ξ n σ = (almostRegularFreqArray hΞ).freq n ν then
          ∏ k : Fin (n + 1),
            (if σ k then (((1 - a) / 2 : ℝ) : ℂ) else (((1 + a) / 2 : ℝ) : ℂ))
        else 0 := by
  rfl

/-- Expansion of `almostRegularTrigPoly` as a generalized trigonometric polynomial over
`almostRegularFreqArray hΞ`. -/
theorem genTrigPoly_almostRegular_eq {Ξ : ∀ n : ℕ, Fin (n + 1) → ℝ} (hΞ : IsAlmostRegularData Ξ)
    (n : ℕ) (a x : ℝ) :
    genTrigPoly (almostRegularFreqArray hΞ) (almostRegularCoeff hΞ) n a x =
      almostRegularTrigPoly Ξ n a x := by
  classical
  rw [genTrigPoly_def, almostRegularTrigPoly_def]
  have hterm : ∀ σ : Fin (n + 1) → Bool,
      (∏ k : Fin (n + 1),
        if σ k = true then
          (((1 - a) / 2 : ℝ) : ℂ) *
            Complex.exp (-Complex.I * (x : ℂ) * (almostRegularStep Ξ n k : ℂ))
        else
          (((1 + a) / 2 : ℝ) : ℂ) *
            Complex.exp (Complex.I * (x : ℂ) * (almostRegularStep Ξ n k : ℂ))) =
      (∏ k : Fin (n + 1), if σ k then (((1 - a) / 2 : ℝ) : ℂ) else (((1 + a) / 2 : ℝ) : ℂ)) *
        Complex.exp (Complex.I * (x : ℂ) * (almostRegularSignedSum Ξ n σ : ℂ)) := by
    intro σ
    rw [almostRegularSignedSum_def, Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    cases σ k <;> simp
  simp_rw [almostRegularCoeff, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hprod_add :
      (∏ k : Fin (n + 1),
        ((((1 + a) / 2 : ℝ) : ℂ) *
            Complex.exp (Complex.I * (x : ℂ) * (almostRegularStep Ξ n k : ℂ)) +
          (((1 - a) / 2 : ℝ) : ℂ) *
            Complex.exp (-Complex.I * (x : ℂ) * (almostRegularStep Ξ n k : ℂ)))) =
      ∑ σ : Fin (n + 1) → Bool,
        ∏ k : Fin (n + 1),
          if σ k = true then
            (((1 - a) / 2 : ℝ) : ℂ) *
              Complex.exp (-Complex.I * (x : ℂ) * (almostRegularStep Ξ n k : ℂ))
          else
            (((1 + a) / 2 : ℝ) : ℂ) *
              Complex.exp (Complex.I * (x : ℂ) * (almostRegularStep Ξ n k : ℂ)) := by
    have hpair : ∀ k : Fin (n + 1),
        ((((1 + a) / 2 : ℝ) : ℂ) *
            Complex.exp (Complex.I * (x : ℂ) * (almostRegularStep Ξ n k : ℂ)) +
          (((1 - a) / 2 : ℝ) : ℂ) *
            Complex.exp (-Complex.I * (x : ℂ) * (almostRegularStep Ξ n k : ℂ))) =
        ∑ b ∈ (Finset.univ : Finset Bool),
          if b = true then
            (((1 - a) / 2 : ℝ) : ℂ) *
              Complex.exp (-Complex.I * (x : ℂ) * (almostRegularStep Ξ n k : ℂ))
          else
            (((1 + a) / 2 : ℝ) : ℂ) *
              Complex.exp (Complex.I * (x : ℂ) * (almostRegularStep Ξ n k : ℂ)) := by
      intro k
      simp [add_comm]
    simp_rw [hpair]
    conv_rhs => rw [← Fintype.piFinset_univ]
    exact Finset.prod_univ_sum (t := fun _ : Fin (n + 1) ↦ (Finset.univ : Finset Bool))
      (f := fun (k : Fin (n + 1)) (b : Bool) ↦
        if b = true then
          (((1 - a) / 2 : ℝ) : ℂ) *
            Complex.exp (-Complex.I * (x : ℂ) * (almostRegularStep Ξ n k : ℂ))
        else
          (((1 + a) / 2 : ℝ) : ℂ) *
            Complex.exp (Complex.I * (x : ℂ) * (almostRegularStep Ξ n k : ℂ)))
  rw [hprod_add]
  simp_rw [hterm]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have hexists : ∃! ν : Fin ((almostRegularFreqArray hΞ).deg n + 1),
      almostRegularSignedSum Ξ n σ = (almostRegularFreqArray hΞ).freq n ν := by
    have hmem : almostRegularSignedSum Ξ n σ ∈ almostRegularNodeFinset Ξ n :=
      Finset.mem_image_of_mem _ (Finset.mem_univ σ)
    rw [← Finset.mem_sort (r := (· ≥ ·))] at hmem
    obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp hmem
    let ν₀ : Fin ((almostRegularFreqArray hΞ).deg n + 1) :=
      ⟨idx, by rw [almostRegularFreqArray_deg, almostRegularNodes_def]; omega⟩
    refine ⟨ν₀, hidx_eq.symm, fun ν hν ↦ ?_⟩
    have hnodup : (almostRegularNodes Ξ n).Nodup :=
      (almostRegularNodeFinset Ξ n).sort_nodup (· ≥ ·)
    ext
    exact (List.Nodup.getElem_inj_iff hnodup).mp (hν.symm.trans hidx_eq.symm)
  obtain ⟨ν₀, hν₀_eq, hν₀_uniq⟩ := hexists
  rw [Finset.sum_eq_single ν₀]
  · simp [hν₀_eq]
  · intro ν _ hne
    have hne' : almostRegularSignedSum Ξ n σ ≠ (almostRegularFreqArray hΞ).freq n ν :=
      fun h ↦ hne (hν₀_uniq ν h)
    simp [hne']
  · intro hnot
    exact False.elim (hnot (Finset.mem_univ ν₀))

/-- For any almost regular sampling data $\boldsymbol{\Xi}$,
$\{T_{n+1}^{\boldsymbol{\Xi}}[\lambda] : \lambda \in \mathbb{R}\}$ is superoscillating on
$U = \mathbb{R}$. -/
theorem almostRegularTrigPoly_isSuperoscillating {Ξ : ∀ n : ℕ, Fin (n + 1) → ℝ}
    (hΞ : IsAlmostRegularData Ξ) :
    IsSuperoscillating univ univ (almostRegularFreqArray hΞ) (almostRegularCoeff hΞ) := by
  refine ⟨⟨isOpen_univ, fun n ν ↦ ?_⟩,
    isOpen_univ, univ_nonempty, fun a ↦ (a : ℂ), fun _ ↦ (1 : ℝ),
    Complex.continuous_ofReal.continuousOn, continuous_const.continuousOn, ?_, ?_, ?_⟩
  · have hsum_cont : ∀ (s : Finset (Fin (n + 1) → Bool)),
        Continuous (fun a : ℝ ↦ ∑ σ ∈ s,
          if almostRegularSignedSum Ξ n σ = (almostRegularFreqArray hΞ).freq n ν then
            ∏ k : Fin (n + 1),
              (if σ k then (((1 - a) / 2 : ℝ) : ℂ) else (((1 + a) / 2 : ℝ) : ℂ))
          else 0) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [continuous_const]
      | @insert σ s hσ ih =>
        simp only [Finset.sum_insert hσ]
        refine Continuous.add ?_ ih
        split_ifs
        · have hprod_cont : ∀ (t : Finset (Fin (n + 1))),
              Continuous (fun a : ℝ ↦ ∏ k ∈ t,
                (if σ k then (((1 - a) / 2 : ℝ) : ℂ) else (((1 + a) / 2 : ℝ) : ℂ))) := by
            intro t
            induction t using Finset.induction_on with
            | empty => simp [continuous_const]
            | @insert k t hk iht =>
              simp only [Finset.prod_insert hk]
              refine Continuous.mul ?_ iht
              cases σ k <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> fun_prop
          exact hprod_cont Finset.univ
        · exact continuous_const
    exact (hsum_cont Finset.univ).continuousOn.congr fun a _ ↦ almostRegularCoeff_def hΞ n ν a
  · have hV : {a ∈ (univ : Set ℝ) | (1 : ℝ) ≠ 0 ∧ 1 < ‖(a : ℂ)‖} = {a : ℝ | 1 < |a|} := by
      ext a
      simp [Real.norm_eq_abs]
    rw [hV]
    exact isOpen_lt continuous_const continuous_abs
  · refine ⟨2, mem_univ _, one_ne_zero, ?_⟩
    simp
  · rw [tendstoLocallyUniformlyOn_iff_forall_isCompact (isOpen_univ.prod isOpen_univ)]
    intro K _ hK
    have hK₁ : IsCompact (Prod.fst '' K) := hK.image continuous_fst
    have hK₂ : IsCompact ((fun p : ℝ × ℝ ↦ (p.2 : ℂ)) '' K) :=
      hK.image (Complex.continuous_ofReal.comp continuous_snd)
    have hexp := (almostRegularTrigPoly_tendstoUniformlyInExpC hK₁).2.2 _ hK₂
    rw [Metric.tendstoUniformlyOn_iff] at hexp ⊢
    intro δ hδ
    filter_upwards [hexp δ hδ] with n hn p hp
    have hmem : (⟨⟨p.1, Ξ⟩, ⟨mem_image_of_mem Prod.fst hp, hΞ⟩⟩, (p.2 : ℂ)) ∈
        (univ : Set {q : ℝ × (∀ m : ℕ, Fin (m + 1) → ℝ) //
          q.1 ∈ Prod.fst '' K ∧ IsAlmostRegularData q.2}) ×ˢ
        ((fun q : ℝ × ℝ ↦ (q.2 : ℂ)) '' K) :=
      ⟨mem_univ _, mem_image_of_mem _ hp⟩
    have hspec := hn _ hmem
    simpa only [genTrigPoly_almostRegular_eq, one_mul, Complex.ofReal_one] using hspec

end Papers.arxiv_2312_05089
