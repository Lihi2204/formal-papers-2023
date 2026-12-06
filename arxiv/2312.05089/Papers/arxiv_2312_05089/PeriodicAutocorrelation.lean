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

public import Papers.arxiv_2312_05089.EntireSupershift
public import Mathlib.Analysis.Fourier.AddCircle

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Periodic Autocorrelation and Fourier–Bernstein Estimates for Regular Supershifts

Formalizes the first part of Section 3 (lines 974–1078 of
`main.tex`) of F. Colombo, I. Sabadini, D. C. Struppa, and A. Yger,
*Analyticity and supershift with irregular sampling* (`arXiv:2312.05089`):

1. **Conjecture 3.4**:
   `PaperLib.Complex.RegularSupershiftEntireConjecture` (from
   `PaperLib.Analysis.Complex.RegularSupershift`) and its unfolding lemma
   `regularSupershiftEntireConjecture_def`, asserting that a continuous function
   $\psi : \mathbb{R} \to \mathbb{C}$ is a regular $\mathbb{C}$-supershift on $\mathbb{R}$ if
   and only if $\psi$ extends to an entire function on $\mathbb{C}$.
2. **Periodic autocorrelation preserves regular $\mathbb{C}$-supershifts**:
   `periodicAutocorr`, `periodic_periodicAutocorr`, `continuous_periodicAutocorr`, and
   `isRegularSupershift_periodicAutocorr`, showing that
   $\widetilde{\psi}(a) = \frac{1}{T} \int_0^T \psi(a - \tau) \psi(\tau)\, d\tau$
   remains $T$-periodic, continuous, and a regular $\mathbb{C}$-supershift on $\mathbb{R}$.
3. **Fourier squaring, Fourier inversion, Bernstein identity, and Parseval
   bound**:
   `periodicFourierCoeff`, `hasSum_periodicFourierCoeff_mul_exp`,
   `periodicFourierCoeff_periodicAutocorr`, `periodicAutocorr_eq_tsum_fourier`,
   `regularTrigPoly_periodicAutocorr_eq_tsum`, `bernstein_fourier_partial_sum_le`, and
   `exists_bernstein_fourier_uniform_bound`.

## Main declarations

* `PaperLib.Complex.RegularSupershiftEntireConjecture` (from
  `PaperLib.Analysis.Complex.RegularSupershift`), `regularSupershiftEntireConjecture_def`:
  entire-extension conjecture for regular $\mathbb{C}$-supershifts on $\mathbb{R}$.
* `periodicAutocorr`, `periodic_periodicAutocorr`, `continuous_periodicAutocorr`,
  `isRegularSupershift_periodicAutocorr`: periodic autocorrelation and preservation of regular
  $\mathbb{C}$-supershifts.
* `periodicFourierCoeff`, `hasSum_periodicFourierCoeff_mul_exp`,
  `hasSum_sq_periodicFourierCoeff`, `summable_sq_periodicFourierCoeff`,
  `periodicFourierCoeff_periodicAutocorr`, `periodicAutocorr_hasSum_fourier`,
  `periodicAutocorr_eq_tsum_fourier`: $T$-periodic Fourier coefficients, inversion, Parseval
  identity, and autocorrelation squaring.
* `regularTrigPoly_periodicAutocorr_eq_tsum`, `bernstein_fourier_partial_sum_le`,
  `exists_bernstein_fourier_uniform_bound`: mode-by-mode Bernstein identity and uniform Parseval
  bound.

## Source correspondence

In `main.tex` (`arXiv:2312.05089`):

* Section 3, Problem / Conjecture 3.4 —
  `PaperLib.Complex.RegularSupershiftEntireConjecture` (from
  `PaperLib.Analysis.Complex.RegularSupershift`), `regularSupershiftEntireConjecture_def`.
* Section 3, Theorem 3.6 proof —
  `isRegularSupershift_periodicAutocorr`, `periodicFourierCoeff_periodicAutocorr`,
  `regularTrigPoly_periodicAutocorr_eq_tsum`, `bernstein_fourier_partial_sum_le`,
  `exists_bernstein_fourier_uniform_bound`.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped BigOperators Nat NNReal

namespace Papers.arxiv_2312_05089

/-! ### 1. The Entire-Extension Conjecture for Regular $\mathbb{C}$-Supershifts -/

/-- Definitional unfolding of `PaperLib.Complex.RegularSupershiftEntireConjecture`
(`PaperLib.Analysis.Complex.RegularSupershift`). -/
theorem regularSupershiftEntireConjecture_def.{u} :
    PaperLib.Complex.RegularSupershiftEntireConjecture.{u} ↔
      ∀ ψ : ℝ → ℂ, Continuous ψ →
        (IsRegularSupershift.{u} univ ψ ↔
          ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ ∀ a : ℝ, F a = ψ a) :=
  Iff.rfl

/-! ### 2. Periodic Autocorrelation Preserves Regular $\mathbb{C}$-Supershifts -/

/-- Periodic autocorrelation (self-convolution) of a $T$-periodic function
$\psi : \mathbb{R} \to \mathbb{C}$, defined by
$\widetilde{\psi}(a) = \frac{1}{T} \int_0^T \psi(a - \tau) \psi(\tau)\, d\tau$. -/
noncomputable def periodicAutocorr (T : ℝ) (ψ : ℝ → ℂ) (a : ℝ) : ℂ :=
  (1 / (T : ℂ)) * ∫ τ in (0 : ℝ)..T, ψ (a - τ) * ψ τ

/-- Definitional unfolding of `periodicAutocorr`. -/
theorem periodicAutocorr_def (T : ℝ) (ψ : ℝ → ℂ) (a : ℝ) :
    periodicAutocorr T ψ a = (1 / (T : ℂ)) * ∫ τ in (0 : ℝ)..T, ψ (a - τ) * ψ τ := by
  rfl

/-- If $\psi : \mathbb{R} \to \mathbb{C}$ is $T$-periodic, then its periodic autocorrelation
`periodicAutocorr T ψ` is also $T$-periodic. -/
theorem periodic_periodicAutocorr {T : ℝ} {ψ : ℝ → ℂ} (hper : Function.Periodic ψ T) :
    Function.Periodic (periodicAutocorr T ψ) T := by
  intro a
  simp only [periodicAutocorr_def]
  congr 2; ext τ
  rw [show a + T - τ = (a - τ) + T by ring, hper (a - τ)]

/-- Continuity of `periodicAutocorr T ψ` whenever $T > 0$ and $\psi : \mathbb{R} \to \mathbb{C}$
is continuous. -/
theorem continuous_periodicAutocorr {T : ℝ} (hT : 0 < T) {ψ : ℝ → ℂ}
    (hψ : Continuous ψ) : Continuous (periodicAutocorr T ψ) := by
  rw [Metric.continuous_iff]
  intro a₀ δ hδ
  have hunif := (isCompact_Icc (a := a₀ - 1) (b := a₀ + 1) |>.prod
    (isCompact_Icc (a := (0 : ℝ)) (b := T))).uniformContinuousOn_of_continuous
    (by fun_prop : Continuous fun p : ℝ × ℝ ↦ ψ (p.1 - p.2) * ψ p.2).continuousOn
  rw [Metric.uniformContinuousOn_iff] at hunif
  obtain ⟨η₀, hη₀_pos, hη₀⟩ := hunif (δ / 2) (half_pos hδ)
  refine ⟨min 1 (η₀ / 2), lt_min zero_lt_one (half_pos hη₀_pos), fun a ha ↦ ?_⟩
  rw [Real.dist_eq] at ha
  have ha_sub_1 : |a - a₀| < 1 := lt_of_lt_of_le ha (min_le_left _ _)
  have ha_sub_η : |a - a₀| < η₀ := by linarith [lt_of_lt_of_le ha (min_le_right _ _)]
  have ha_mem : a ∈ Icc (a₀ - 1) (a₀ + 1) := by
    rw [abs_lt] at ha_sub_1; exact ⟨by linarith, by linarith⟩
  have ha₀_mem : a₀ ∈ Icc (a₀ - 1) (a₀ + 1) := ⟨by linarith, by linarith⟩
  have hint_a : IntervalIntegrable (fun τ ↦ ψ (a - τ) * ψ τ) volume 0 T :=
    (by fun_prop : Continuous fun τ ↦ ψ (a - τ) * ψ τ).intervalIntegrable 0 T
  have hint_a₀ : IntervalIntegrable (fun τ ↦ ψ (a₀ - τ) * ψ τ) volume 0 T :=
    (by fun_prop : Continuous fun τ ↦ ψ (a₀ - τ) * ψ τ).intervalIntegrable 0 T
  rw [dist_eq_norm, periodicAutocorr_def, periodicAutocorr_def, ← mul_sub, norm_mul,
    ← intervalIntegral.integral_sub hint_a hint_a₀, norm_div, norm_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hT]
  have hbound :
      ‖∫ τ in (0 : ℝ)..T, (ψ (a - τ) * ψ τ - ψ (a₀ - τ) * ψ τ)‖ ≤ (δ / 2) * |T - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun τ hτ ↦ ?_
    rw [uIoc_of_le hT.le] at hτ
    have hτ_mem : τ ∈ Icc (0 : ℝ) T := Ioc_subset_Icc_self hτ
    have hdist_pt : dist (a, τ) (a₀, τ) < η₀ := by
      rw [Prod.dist_eq, Real.dist_eq, dist_self, max_eq_left (abs_nonneg _)]; exact ha_sub_η
    have hg_pt := hη₀ (a, τ) ⟨ha_mem, hτ_mem⟩ (a₀, τ) ⟨ha₀_mem, hτ_mem⟩ hdist_pt
    rw [dist_eq_norm] at hg_pt; exact hg_pt.le
  rw [sub_zero, abs_of_pos hT] at hbound
  calc
    (1 / T) * ‖∫ τ in (0 : ℝ)..T, (ψ (a - τ) * ψ τ - ψ (a₀ - τ) * ψ τ)‖
        ≤ (1 / T) * ((δ / 2) * T) := mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = δ / 2 := by field_simp [ne_of_gt hT]
    _ < δ := half_lt_self hδ

/-- Uniform $({\rm TCSP})_{\mathbb{C}}$ for `periodicAutocorr T ψ` across uniformly null
families. -/
private theorem periodicAutocorr_tcsp_uniform.{u} {T : ℝ} (hT : 0 < T) {ψ : ℝ → ℂ}
    (hψ : IsRegularSupershift.{u} univ ψ) {ι : Type u} {ε : ι → ℕ → ℝ}
    (hε_mem : ∀ i n, ε i n ∈ Ico (0 : ℝ) 1)
    (hε_unif : TendstoUniformlyOn (fun n i ↦ ε i n) (fun _ ↦ 0) atTop univ)
    {K : Set (ℝ × ℝ)} (hK : IsCompact K) :
    TendstoUniformlyOn
      (fun n (q : ι × ℝ × ℝ) ↦
        ∑ ν : Fin (n + 2),
          regularCoeff n ν q.2.1 * periodicAutocorr T ψ (q.2.2 + regularFreq (ε q.1) n ν))
      (fun q ↦ periodicAutocorr T ψ (q.2.1 + q.2.2)) atTop (univ ×ˢ K) := by
  have hψ_cont : Continuous ψ := continuousOn_univ.mp hψ.continuousOn_ψ
  obtain ⟨M₀, hM₀⟩ := isBounded_iff_forall_norm_le.mp
    ((isCompact_Icc (a := (0 : ℝ)) (b := T)).image hψ_cont).isBounded
  let Mψ : ℝ := max M₀ 1
  have hMψ_pos : 0 < Mψ := lt_of_lt_of_le zero_lt_one (le_max_right M₀ 1)
  have hψ_Icc : ∀ τ ∈ Icc (0 : ℝ) T, ‖ψ τ‖ ≤ Mψ := fun τ hτ ↦
    (hM₀ (ψ τ) ⟨τ, hτ, rfl⟩).trans (le_max_left M₀ 1)
  let K_shift : Set (ℝ × ℝ) :=
    (fun r : ℝ × (ℝ × ℝ) ↦ (r.2.1, r.2.2 - r.1)) '' (Icc (0 : ℝ) T ×ˢ K)
  have hK_shift : IsCompact K_shift :=
    (isCompact_Icc.prod hK).image
      (continuous_snd.fst.prodMk (continuous_snd.snd.sub continuous_fst))
  have hunif := Metric.tendstoUniformlyOn_iff.mp
    (hψ.tcsp_uniform hε_mem hε_unif K_shift (fun _ _ ↦ by simp) hK_shift)
  rw [Metric.tendstoUniformlyOn_iff]
  intro δ hδ
  filter_upwards [hunif (δ / (2 * Mψ)) (by positivity)] with n hn q hq
  rw [dist_eq_norm, norm_sub_rev]
  have hswap :
      (∑ ν : Fin (n + 2),
        regularCoeff n ν q.2.1 * periodicAutocorr T ψ (q.2.2 + regularFreq (ε q.1) n ν)) =
      (1 / (T : ℂ)) *
        ∫ τ in (0 : ℝ)..T,
          (∑ ν : Fin (n + 2),
            regularCoeff n ν q.2.1 * ψ ((q.2.2 - τ) + regularFreq (ε q.1) n ν)) * ψ τ := by
    simp_rw [periodicAutocorr_def, ← mul_assoc, mul_comm (regularCoeff n _ q.2.1) (1 / (T : ℂ)),
      mul_assoc (1 / (T : ℂ))]
    rw [← Finset.mul_sum]
    congr 1
    simp_rw [← intervalIntegral.integral_const_mul]
    have hsum_int : ∀ s : Finset (Fin (n + 2)),
        (∑ ν ∈ s, ∫ τ in (0 : ℝ)..T,
          regularCoeff n ν q.2.1 * (ψ (q.2.2 + regularFreq (ε q.1) n ν - τ) * ψ τ)) =
        ∫ τ in (0 : ℝ)..T, ∑ ν ∈ s,
          regularCoeff n ν q.2.1 * (ψ (q.2.2 + regularFreq (ε q.1) n ν - τ) * ψ τ) := by
      classical
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert ν s hν ih =>
        rw [Finset.sum_insert hν, ih, ← intervalIntegral.integral_add]
        · congr 1
          ext τ
          rw [Finset.sum_insert hν]
        · exact (by fun_prop : Continuous fun τ : ℝ ↦
            regularCoeff n ν q.2.1 *
              (ψ (q.2.2 + regularFreq (ε q.1) n ν - τ) * ψ τ)).intervalIntegrable 0 T
        · exact (by fun_prop : Continuous fun τ : ℝ ↦ ∑ i ∈ s,
            regularCoeff n i q.2.1 *
              (ψ (q.2.2 + regularFreq (ε q.1) n i - τ) * ψ τ)).intervalIntegrable 0 T
    rw [hsum_int Finset.univ]
    congr 1
    ext τ
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    have harg : q.2.2 + regularFreq (ε q.1) n ν - τ =
        (q.2.2 - τ) + regularFreq (ε q.1) n ν := by ring
    rw [harg]
    ring
  rw [hswap, periodicAutocorr_def, ← mul_sub, norm_mul]
  have hnorm_inv : ‖(1 / (T : ℂ))‖ = 1 / T := by
    rw [norm_div, norm_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hT]
  rw [hnorm_inv]
  have hint1 :
      IntervalIntegrable
        (fun τ ↦
          (∑ ν : Fin (n + 2),
            regularCoeff n ν q.2.1 * ψ ((q.2.2 - τ) + regularFreq (ε q.1) n ν)) * ψ τ)
        volume 0 T :=
    (by fun_prop : Continuous fun τ : ℝ ↦
      (∑ ν : Fin (n + 2),
        regularCoeff n ν q.2.1 *
          ψ ((q.2.2 - τ) + regularFreq (ε q.1) n ν)) * ψ τ).intervalIntegrable 0 T
  have hint2 : IntervalIntegrable (fun τ ↦ ψ (q.2.1 + q.2.2 - τ) * ψ τ) volume 0 T :=
    (by fun_prop : Continuous fun τ : ℝ ↦ ψ (q.2.1 + q.2.2 - τ) * ψ τ).intervalIntegrable 0 T
  rw [← intervalIntegral.integral_sub hint1 hint2]
  have hbound :
      ‖∫ τ in (0 : ℝ)..T,
        ((∑ ν : Fin (n + 2),
            regularCoeff n ν q.2.1 * ψ ((q.2.2 - τ) + regularFreq (ε q.1) n ν)) * ψ τ -
          ψ (q.2.1 + q.2.2 - τ) * ψ τ)‖ ≤ (δ / 2) * |T - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun τ hτ ↦ ?_
    rw [uIoc_of_le hT.le] at hτ
    have hτ_mem : τ ∈ Icc (0 : ℝ) T := Ioc_subset_Icc_self hτ
    have hq_shift : (q.1, (q.2.1, q.2.2 - τ)) ∈ univ ×ˢ K_shift :=
      ⟨mem_univ _, ⟨(τ, q.2), ⟨hτ_mem, hq.2⟩, rfl⟩⟩
    have hpt := hn (q.1, (q.2.1, q.2.2 - τ)) hq_shift
    rw [dist_eq_norm, norm_sub_rev] at hpt
    have harg_lim : q.2.1 + q.2.2 - τ = q.2.1 + (q.2.2 - τ) := by ring
    rw [harg_lim, ← sub_mul, norm_mul]
    calc
      ‖(∑ ν : Fin (n + 2),
          regularCoeff n ν q.2.1 * ψ ((q.2.2 - τ) + regularFreq (ε q.1) n ν)) -
          ψ (q.2.1 + (q.2.2 - τ))‖ * ‖ψ τ‖
          ≤ (δ / (2 * Mψ)) * Mψ :=
            mul_le_mul hpt.le (hψ_Icc τ hτ_mem) (norm_nonneg _) (by positivity)
      _ = δ / 2 := by field_simp [ne_of_gt hMψ_pos]
  rw [sub_zero, abs_of_pos hT] at hbound
  calc
    (1 / T) *
        ‖∫ τ in (0 : ℝ)..T,
          ((∑ ν : Fin (n + 2),
              regularCoeff n ν q.2.1 * ψ ((q.2.2 - τ) + regularFreq (ε q.1) n ν)) * ψ τ -
            ψ (q.2.1 + q.2.2 - τ) * ψ τ)‖
        ≤ (1 / T) * ((δ / 2) * T) := mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = δ / 2 := by field_simp [ne_of_gt hT]
    _ < δ := half_lt_self hδ

/-- If $T > 0$ and $\psi : \mathbb{R} \to \mathbb{C}$ is a regular $\mathbb{C}$-supershift on
$\mathbb{R}$, then its periodic autocorrelation `periodicAutocorr T ψ` is also a regular
$\mathbb{C}$-supershift on $\mathbb{R}$. -/
theorem isRegularSupershift_periodicAutocorr.{u} {T : ℝ} (hT : 0 < T) {ψ : ℝ → ℂ}
    (hψ : IsRegularSupershift.{u} univ ψ) :
    IsRegularSupershift.{u} univ (periodicAutocorr T ψ) where
  isOpen_A := isOpen_univ
  ordConnected_A := ordConnected_univ
  length_gt_two := ⟨0, mem_univ _, 3, mem_univ _, by norm_num⟩
  continuousOn_ψ :=
    (continuous_periodicAutocorr hT (continuousOn_univ.mp hψ.continuousOn_ψ)).continuousOn
  tcsp_single {ε} hε K _ hK := by
    have hunif_const :
        TendstoUniformlyOn (fun n (_ : PUnit.{u + 1}) ↦ ε n) (fun _ ↦ 0) atTop univ := by
      rw [Metric.tendstoUniformlyOn_iff]
      intro δ hδ
      filter_upwards [(Metric.tendsto_nhds.mp hε.2) δ hδ] with n hn _ _
      rw [dist_comm] at hn
      exact hn
    have hspec := periodicAutocorr_tcsp_uniform hT hψ (ι := PUnit.{u + 1}) (ε := fun _ ↦ ε)
      (fun _ n ↦ hε.1 n) hunif_const hK
    rw [Metric.tendstoUniformlyOn_iff] at hspec ⊢
    intro δ hδ
    filter_upwards [hspec δ hδ] with n hn p hp
    exact hn (PUnit.unit, p) ⟨mem_univ _, hp⟩
  tcsp_uniform hε_mem hε_unif K _ hK :=
    periodicAutocorr_tcsp_uniform hT hψ hε_mem hε_unif hK

/-! ### 3. $T$-Periodic Fourier Coefficients, Parseval, and Autocorrelation Squaring -/

/-- The $\kappa$-th $T$-periodic Fourier coefficient of $\psi : \mathbb{R} \to \mathbb{C}$,
given by $\gamma_\kappa = \frac{1}{T} \int_0^T e^{-2\pi i \kappa t / T} \psi(t)\, dt$. -/
noncomputable def periodicFourierCoeff (T : ℝ) (ψ : ℝ → ℂ) (κ : ℤ) : ℂ :=
  (1 / (T : ℂ)) *
    ∫ t in (0 : ℝ)..T,
      Complex.exp (-(2 * Real.pi * Complex.I * (κ : ℂ) * (t : ℂ) / (T : ℂ))) * ψ t

/-- Definitional unfolding of `periodicFourierCoeff`. -/
theorem periodicFourierCoeff_def (T : ℝ) (ψ : ℝ → ℂ) (κ : ℤ) :
    periodicFourierCoeff T ψ κ =
      (1 / (T : ℂ)) *
        ∫ t in (0 : ℝ)..T,
          Complex.exp (-(2 * Real.pi * Complex.I * (κ : ℂ) * (t : ℂ) / (T : ℂ))) * ψ t := by
  rfl

/-- `periodicFourierCoeff T ψ κ` coincides with Mathlib's `fourierCoeffOn` on `(0, T]`. -/
private theorem periodicFourierCoeff_eq_fourierCoeffOn {T : ℝ} (hT : 0 < T) (ψ : ℝ → ℂ) (κ : ℤ) :
    periodicFourierCoeff T ψ κ = fourierCoeffOn hT ψ κ := by
  rw [periodicFourierCoeff_def, fourierCoeffOn_eq_integral]
  simp only [sub_zero, smul_eq_mul, Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one,
    fourier_coe_apply, Int.cast_neg]
  congr 2
  ext t
  congr 2
  ring

/-- Lifting a continuous $T$-periodic function `f : ℝ → ℂ` to `C(AddCircle T, ℂ)`. -/
private noncomputable def periodicToCircle {T : ℝ} {f : ℝ → ℂ} (hf : Continuous f)
    (hper : Function.Periodic f T) : C(AddCircle T, ℂ) where
  toFun := hper.lift
  continuous_toFun := hf.quotient_lift _

/-- `periodicFourierCoeff T f κ` agrees with `fourierCoeff` of `periodicToCircle hf hper`. -/
private theorem periodicFourierCoeff_eq_fourierCoeff_lift {T : ℝ} (hT : 0 < T) {f : ℝ → ℂ}
    (hf : Continuous f) (hper : Function.Periodic f T) (κ : ℤ) :
    periodicFourierCoeff T f κ =
      fourierCoeff (T := T) (hT := ⟨hT⟩) (periodicToCircle hf hper) κ := by
  have : Fact (0 < T) := ⟨hT⟩
  rw [fourierCoeff_eq_intervalIntegral _ _ 0, zero_add, periodicFourierCoeff_def]
  simp only [smul_eq_mul, Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one,
    fourier_coe_apply, Int.cast_neg]
  congr 2
  ext t
  change Complex.exp (-(2 * Real.pi * Complex.I * (κ : ℂ) * (t : ℂ) / (T : ℂ))) * f t =
    Complex.exp (2 * Real.pi * Complex.I * -(κ : ℂ) * (t : ℂ) / (T : ℂ)) *
      hper.lift (t : AddCircle T)
  rw [Function.Periodic.lift_coe]
  congr 2
  ring

/-- Pointwise Fourier inversion for a continuous $T$-periodic function
$f : \mathbb{R} \to \mathbb{C}$ whose $T$-periodic Fourier coefficients are absolutely summable:
$f(a) = \sum_{\kappa \in \mathbb{Z}} \widehat{f}(\kappa) e^{2\pi i \kappa a / T}$. -/
theorem hasSum_periodicFourierCoeff_mul_exp {T : ℝ} (hT : 0 < T) {f : ℝ → ℂ}
    (hf : Continuous f) (hper : Function.Periodic f T)
    (hsumm : Summable (fun κ : ℤ ↦ ‖periodicFourierCoeff T f κ‖)) (a : ℝ) :
    HasSum
      (fun κ : ℤ ↦
        periodicFourierCoeff T f κ *
          Complex.exp (2 * Real.pi * Complex.I * (κ : ℂ) * (a : ℂ) / (T : ℂ)))
      (f a) := by
  have : Fact (0 < T) := ⟨hT⟩
  let g : C(AddCircle T, ℂ) := periodicToCircle hf hper
  have hcoeff : ∀ κ : ℤ, fourierCoeff g κ = periodicFourierCoeff T f κ := fun κ ↦
    (periodicFourierCoeff_eq_fourierCoeff_lift hT hf hper κ).symm
  have hsumm_g : Summable (fourierCoeff g) :=
    Summable.of_norm (by simpa only [hcoeff] using hsumm)
  have hpt := has_pointwise_sum_fourier_series_of_summable hsumm_g (a : AddCircle T)
  change HasSum (fun κ : ℤ ↦ fourierCoeff g κ • fourier κ (a : AddCircle T))
    (hper.lift (a : AddCircle T)) at hpt
  rw [Function.Periodic.lift_coe] at hpt
  convert hpt using 2 with κ
  rw [hcoeff κ, smul_eq_mul, fourier_coe_apply]

/-- Parseval's identity on $[0, T]$ for a continuous function $f : \mathbb{R} \to \mathbb{C}$:
$\sum_{\kappa \in \mathbb{Z}} \|\widehat{f}(\kappa)\|^2 = \frac{1}{T} \int_0^T \|f(t)\|^2\, dt$. -/
theorem hasSum_sq_periodicFourierCoeff {T : ℝ} (hT : 0 < T) {f : ℝ → ℂ} (hf : Continuous f) :
    HasSum (fun κ : ℤ ↦ ‖periodicFourierCoeff T f κ‖ ^ 2)
      ((1 / T) * ∫ t in (0 : ℝ)..T, ‖f t‖ ^ 2) := by
  obtain ⟨Mf, hMf⟩ := isBounded_iff_forall_norm_le.mp
    ((isCompact_Icc (a := (0 : ℝ)) (b := T)).image hf).isBounded
  have hL2 : MemLp f 2 (volume.restrict (Ioc 0 T)) :=
    MemLp.of_bound hf.aestronglyMeasurable Mf
      (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦
        hMf (f t) ⟨t, Ioc_subset_Icc_self ht, rfl⟩)
  have hparseval := hasSum_sq_fourierCoeffOn hT hL2
  simp only [sub_zero, smul_eq_mul, one_div] at hparseval ⊢
  convert hparseval using 2 with κ
  rw [periodicFourierCoeff_eq_fourierCoeffOn hT]

/-- Square-summability of the $T$-periodic Fourier coefficients of a continuous function
$f : \mathbb{R} \to \mathbb{C}$ when $T > 0$. -/
theorem summable_sq_periodicFourierCoeff {T : ℝ} (hT : 0 < T) {f : ℝ → ℂ} (hf : Continuous f) :
    Summable (fun κ : ℤ ↦ ‖periodicFourierCoeff T f κ‖ ^ 2) :=
  (hasSum_sq_periodicFourierCoeff hT hf).summable

/-- The $\kappa$-th $T$-periodic Fourier coefficient of the periodic autocorrelation
`periodicAutocorr T ψ` equals the square `(periodicFourierCoeff T ψ κ) ^ 2`. -/
theorem periodicFourierCoeff_periodicAutocorr {T : ℝ} (hT : 0 < T) {ψ : ℝ → ℂ}
    (hψ : Continuous ψ) (hper : Function.Periodic ψ T) (κ : ℤ) :
    periodicFourierCoeff T (periodicAutocorr T ψ) κ = (periodicFourierCoeff T ψ κ) ^ 2 := by
  let e : ℝ → ℂ := fun t ↦
    Complex.exp (-(2 * Real.pi * Complex.I * (κ : ℂ) * (t : ℂ) / (T : ℂ)))
  have he_cont : Continuous e := by
    dsimp [e]
    fun_prop
  have he_per : Function.Periodic e T := by
    intro t
    dsimp [e]
    have hT_ne : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT.ne'
    have hexp :
        -(2 * Real.pi * Complex.I * (κ : ℂ) * ((t + T : ℝ) : ℂ) / (T : ℂ)) =
        -(2 * Real.pi * Complex.I * (κ : ℂ) * (t : ℂ) / (T : ℂ)) +
          ((-κ : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast
      field_simp [hT_ne]
      ring
    rw [hexp, Complex.exp_add]
    simp only [Int.cast_neg, neg_mul, Complex.exp_neg, Complex.exp_int_mul_two_pi_mul_I, inv_one,
      mul_one]
  have he_add : ∀ u τ : ℝ, e (u + τ) = e τ * e u := by
    intro u τ
    dsimp [e]
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp only [periodicFourierCoeff_def]
  have h1 :
      (∫ a in (0 : ℝ)..T, e a * periodicAutocorr T ψ a) =
      (1 / (T : ℂ)) *
        ∫ a in (0 : ℝ)..T, ∫ τ in (0 : ℝ)..T, e a * ψ (a - τ) * ψ τ := by
    have hinner_eq : (fun a : ℝ ↦ e a * periodicAutocorr T ψ a) =
        fun a : ℝ ↦ (1 / (T : ℂ)) * ∫ τ in (0 : ℝ)..T, e a * ψ (a - τ) * ψ τ := by
      ext a
      rw [periodicAutocorr_def, ← mul_assoc, mul_comm (e a) (1 / (T : ℂ)), mul_assoc,
        ← intervalIntegral.integral_const_mul]
      congr 1
      refine intervalIntegral.integral_congr fun τ _ ↦ ?_
      ring
    rw [hinner_eq, intervalIntegral.integral_const_mul (1 / (T : ℂ))
      (fun a : ℝ ↦ ∫ τ in (0 : ℝ)..T, e a * ψ (a - τ) * ψ τ)]
  rw [h1]
  have hsq_factor : ∀ I : ℂ,
      (1 / (T : ℂ)) * ((1 / (T : ℂ)) * (I * I)) = ((1 / (T : ℂ)) * I) ^ 2 := fun I ↦ by ring
  rw [← hsq_factor]
  congr 2
  rw [intervalIntegral.integral_of_le hT.le]
  simp_rw [intervalIntegral.integral_of_le hT.le]
  let g : ℝ → ℝ → ℂ := fun a τ ↦ e a * ψ (a - τ) * ψ τ
  have hg_cont : Continuous (Function.uncurry g) := by
    dsimp [g, Function.uncurry]
    fun_prop
  have hg_int :
      Integrable (Function.uncurry g)
        ((volume.restrict (Ioc 0 T)).prod (volume.restrict (Ioc 0 T))) := by
    rw [Measure.prod_restrict]
    have hrect : IntegrableOn (Function.uncurry g) (Icc (0 : ℝ) T ×ˢ Icc (0 : ℝ) T) := by
      rw [Set.Icc_prod_Icc]
      exact hg_cont.integrableOn_Icc
    exact hrect.mono_set (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  change ∫ a in Ioc 0 T, ∫ τ in Ioc 0 T, g a τ =
    (∫ t in Ioc 0 T, e t * ψ t) * ∫ t in Ioc 0 T, e t * ψ t
  rw [MeasureTheory.integral_integral_swap hg_int]
  have hinner : ∀ τ : ℝ,
      (∫ a in Ioc 0 T, g a τ) = (∫ u in (0 : ℝ)..T, e u * ψ u) * (e τ * ψ τ) := by
    intro τ
    dsimp [g]
    rw [← intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_mul_const, ← mul_assoc]
    congr 1
    have hshift := intervalIntegral.integral_comp_sub_right (fun x : ℝ ↦ e (x + τ) * ψ x) τ
      (a := (0 : ℝ)) (b := T)
    have hfun : (fun x : ℝ ↦ e (x - τ + τ) * ψ (x - τ)) = (fun a : ℝ ↦ e a * ψ (a - τ)) := by
      ext a
      rw [sub_add_cancel]
    rw [hfun] at hshift
    rw [hshift]
    simp_rw [he_add _ τ, mul_assoc]
    rw [intervalIntegral.integral_const_mul, mul_comm (e τ)]
    congr 1
    have hper_prod : Function.Periodic (fun u : ℝ ↦ e u * ψ u) T := fun u ↦ by
      dsimp only
      rw [he_per u, hper u]
    have hrange : T - τ = (0 - τ) + T := by ring
    rw [hrange, hper_prod.intervalIntegral_add_eq (0 - τ) 0, zero_add]
  simp_rw [hinner]
  rw [← intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_of_le hT.le, mul_comm]

/-- Pointwise Fourier series convergence for `periodicAutocorr T ψ`:
$\widetilde{\psi}(a) = \sum_{\kappa \in \mathbb{Z}} \gamma_\kappa^2 e^{2\pi i \kappa a / T}$. -/
theorem periodicAutocorr_hasSum_fourier {T : ℝ} (hT : 0 < T) {ψ : ℝ → ℂ}
    (hψ : Continuous ψ) (hper : Function.Periodic ψ T) (a : ℝ) :
    HasSum
      (fun κ : ℤ ↦
        (periodicFourierCoeff T ψ κ) ^ 2 *
          Complex.exp (2 * Real.pi * Complex.I * (κ : ℂ) * (a : ℂ) / (T : ℂ)))
      (periodicAutocorr T ψ a) := by
  have hsumm : Summable (fun κ : ℤ ↦ ‖periodicFourierCoeff T (periodicAutocorr T ψ) κ‖) := by
    simp_rw [periodicFourierCoeff_periodicAutocorr hT hψ hper, norm_pow]
    exact summable_sq_periodicFourierCoeff hT hψ
  have hpt := hasSum_periodicFourierCoeff_mul_exp hT (continuous_periodicAutocorr hT hψ)
    (periodic_periodicAutocorr hper) hsumm a
  simpa only [periodicFourierCoeff_periodicAutocorr hT hψ hper] using hpt

/-- Series identity for `periodicAutocorr T ψ` expressing $\widetilde{\psi}(a)$ as the sum of its
squared Fourier modes $\sum_{\kappa \in \mathbb{Z}} \gamma_\kappa^2 e^{2\pi i \kappa a / T}$. -/
theorem periodicAutocorr_eq_tsum_fourier {T : ℝ} (hT : 0 < T) {ψ : ℝ → ℂ}
    (hψ : Continuous ψ) (hper : Function.Periodic ψ T) (a : ℝ) :
    periodicAutocorr T ψ a =
      ∑' κ : ℤ,
        (periodicFourierCoeff T ψ κ) ^ 2 *
          Complex.exp (2 * Real.pi * Complex.I * (κ : ℂ) * (a : ℂ) / (T : ℂ)) :=
  (periodicAutocorr_hasSum_fourier hT hψ hper a).tsum_eq.symm

/-! ### 4. Mode-by-Mode Bernstein Identity and Uniform Parseval Bound -/

/-- Closed-form Fourier expansion of the zero-offset regular superoscillating polynomial applied to
`periodicAutocorr T ψ`:
$$\sum_{\nu=0}^{n+1} C_{n+1,\nu}(R)\, \widetilde{\psi}\!\left(a' + 1 - \frac{2\nu}{n+1}\right)
  = \sum_{\kappa \in \mathbb{Z}} \gamma_\kappa^2
    \left(\cos\frac{2\pi\kappa}{(n+1)T} + i R \sin\frac{2\pi\kappa}{(n+1)T}\right)^{n+1}
    e^{2\pi i \kappa a' / T}.$$ -/
theorem regularTrigPoly_periodicAutocorr_eq_tsum {T : ℝ} (hT : 0 < T) {ψ : ℝ → ℂ}
    (hψ : Continuous ψ) (hper : Function.Periodic ψ T) (n : ℕ) (R a' : ℝ) :
    (∑ ν : Fin (n + 2),
      regularCoeff n ν R * periodicAutocorr T ψ (a' + regularFreq (fun _ ↦ 0) n ν)) =
    ∑' κ : ℤ,
      (periodicFourierCoeff T ψ κ) ^ 2 *
        (Complex.cos (2 * Real.pi * (κ : ℂ) / (((n + 1 : ℕ) : ℂ) * (T : ℂ))) +
          Complex.I * (R : ℂ) *
            Complex.sin (2 * Real.pi * (κ : ℂ) / (((n + 1 : ℕ) : ℂ) * (T : ℂ)))) ^ (n + 1) *
        Complex.exp (2 * Real.pi * Complex.I * (κ : ℂ) * (a' : ℂ) / (T : ℂ)) := by
  have hT_ne : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT.ne'
  have hN_ne : (((n + 1 : ℕ) : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  have hterm_hasSum : ∀ ν : Fin (n + 2),
      HasSum
        (fun κ : ℤ ↦
          regularCoeff n ν R *
            ((periodicFourierCoeff T ψ κ) ^ 2 *
              Complex.exp
                (2 * Real.pi * Complex.I * (κ : ℂ) *
                  ((a' + regularFreq (fun _ ↦ 0) n ν : ℝ) : ℂ) / (T : ℂ))))
        (regularCoeff n ν R * periodicAutocorr T ψ (a' + regularFreq (fun _ ↦ 0) n ν)) :=
    fun ν ↦ (periodicAutocorr_hasSum_fourier hT hψ hper _).mul_left (regularCoeff n ν R)
  have htot := hasSum_sum fun ν (_ : ν ∈ Finset.univ) ↦ hterm_hasSum ν
  rw [← htot.tsum_eq]
  refine tsum_congr fun κ ↦ ?_
  have hbin := regularTrigPoly_eq_mul_pow (fun _ ↦ 0) n R (2 * Real.pi * (κ : ℝ) / T)
  have hexp_split : ∀ ν : Fin (n + 2),
      regularCoeff n ν R *
        ((periodicFourierCoeff T ψ κ) ^ 2 *
          Complex.exp
            (2 * Real.pi * Complex.I * (κ : ℂ) *
              ((a' + regularFreq (fun _ ↦ 0) n ν : ℝ) : ℂ) / (T : ℂ))) =
      ((periodicFourierCoeff T ψ κ) ^ 2 *
        Complex.exp (2 * Real.pi * Complex.I * (κ : ℂ) * (a' : ℂ) / (T : ℂ))) *
        (regularCoeff n ν R *
          Complex.exp
            (Complex.I * ((2 * Real.pi * (κ : ℝ) / T : ℝ) : ℂ) *
              (regularFreq (fun _ ↦ 0) n ν : ℂ))) := by
    intro ν
    have hexp_arg :
        2 * Real.pi * Complex.I * (κ : ℂ) *
            ((a' + regularFreq (fun _ ↦ 0) n ν : ℝ) : ℂ) / (T : ℂ) =
        2 * Real.pi * Complex.I * (κ : ℂ) * (a' : ℂ) / (T : ℂ) +
          Complex.I * ((2 * Real.pi * (κ : ℝ) / T : ℝ) : ℂ) *
            (regularFreq (fun _ ↦ 0) n ν : ℂ) := by
      push_cast
      field_simp [hT_ne]
    rw [hexp_arg, Complex.exp_add]
    ring
  simp_rw [hexp_split]
  rw [← Finset.mul_sum]
  have hsum_bin :
      (∑ ν : Fin (n + 2),
        regularCoeff n ν R *
          Complex.exp
            (Complex.I * ((2 * Real.pi * (κ : ℝ) / T : ℝ) : ℂ) *
              (regularFreq (fun _ ↦ 0) n ν : ℂ))) =
      regularTrigPoly (fun _ ↦ 0) n R (2 * Real.pi * (κ : ℝ) / T) := rfl
  rw [hsum_bin, hbin]
  have harg_div :
      ((2 * Real.pi * (κ : ℝ) / T : ℝ) : ℂ) * ((1 - (0 : ℝ) : ℝ) : ℂ) / (((n + 1 : ℕ) : ℂ)) =
      2 * Real.pi * (κ : ℂ) / (((n + 1 : ℕ) : ℂ) * (T : ℂ)) := by
    push_cast
    field_simp [hT_ne, hN_ne]
    ring
  rw [harg_div]
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, neg_zero, Complex.exp_zero, one_mul]
  ring

/-- Mode-by-mode Parseval inequality for the regular Bernstein polynomial applied to
`periodicAutocorr T ψ`: for $M, N \ge 1$ and $R \in \mathbb{R}$,
$$\sum_{\kappa=-N}^{N} |\gamma_\kappa|^4
  \left|\cos\frac{2\pi\kappa}{MNT} + i R \sin\frac{2\pi\kappa}{MNT}\right|^{2MN}
  \le \frac{1}{T} \int_0^T
    \left|\sum_{\nu=0}^{MN} C_{MN,\nu}(R)\, \widetilde{\psi}\!\left(a' + 1 - \frac{2\nu}{MN}\right)
    \right|^2 da'.$$ -/
theorem bernstein_fourier_partial_sum_le {T : ℝ} (hT : 0 < T) {ψ : ℝ → ℂ}
    (hψ : Continuous ψ) (hper : Function.Periodic ψ T) (R : ℝ)
    {M N : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N) :
    (∑ κ ∈ Finset.Icc (-(N : ℤ)) N,
      ‖periodicFourierCoeff T ψ κ‖ ^ 4 *
        ‖Complex.cos (2 * Real.pi * (κ : ℂ) / ((M : ℂ) * (N : ℂ) * (T : ℂ))) +
          Complex.I * (R : ℂ) *
            Complex.sin (2 * Real.pi * (κ : ℂ) / ((M : ℂ) * (N : ℂ) * (T : ℂ)))‖ ^
          (2 * M * N)) ≤
    (1 / T) * ∫ a' in (0 : ℝ)..T,
      ‖∑ ν : Fin (M * N - 1 + 2),
        regularCoeff (M * N - 1) ν R *
          periodicAutocorr T ψ (a' + regularFreq (fun _ ↦ 0) (M * N - 1) ν)‖ ^ 2 := by
  have : Fact (0 < T) := ⟨hT⟩
  have hMN_pos : 1 ≤ M * N := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  let n : ℕ := M * N - 1
  have hn1 : n + 1 = M * N := Nat.sub_add_cancel hMN_pos
  let S : ℝ → ℂ := fun a' ↦
    ∑ ν : Fin (n + 2),
      regularCoeff n ν R * periodicAutocorr T ψ (a' + regularFreq (fun _ ↦ 0) n ν)
  have hcont_auto : Continuous (periodicAutocorr T ψ) := continuous_periodicAutocorr hT hψ
  have hper_auto : Function.Periodic (periodicAutocorr T ψ) T := periodic_periodicAutocorr hper
  have hS_cont : Continuous S := by
    dsimp [S]
    fun_prop
  have hS_per : Function.Periodic S T := by
    intro a'
    dsimp [S]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    have harg : a' + T + regularFreq (fun _ ↦ 0) n ν = (a' + regularFreq (fun _ ↦ 0) n ν) + T := by
      ring
    rw [harg, hper_auto _]
  let c : ℤ → ℂ := fun κ ↦
    (periodicFourierCoeff T ψ κ) ^ 2 *
      (Complex.cos (2 * Real.pi * (κ : ℂ) / (((n + 1 : ℕ) : ℂ) * (T : ℂ))) +
        Complex.I * (R : ℂ) *
          Complex.sin (2 * Real.pi * (κ : ℂ) / (((n + 1 : ℕ) : ℂ) * (T : ℂ)))) ^ (n + 1)
  have hc_norm_le : ∀ κ : ℤ,
      ‖c κ‖ ≤ (1 + |R|) ^ (n + 1) * ‖periodicFourierCoeff T ψ κ‖ ^ 2 := by
    intro κ
    dsimp [c]
    rw [norm_mul, norm_pow, norm_pow, mul_comm]
    gcongr
    let w : ℝ := 2 * Real.pi * (κ : ℝ) / (((n + 1 : ℕ) : ℝ) * T)
    have hw_cast :
        2 * Real.pi * (κ : ℂ) / (((n + 1 : ℕ) : ℂ) * (T : ℂ)) = (w : ℂ) := by
      dsimp [w]
      push_cast
      rfl
    rw [hw_cast, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    calc
      ‖(Real.cos w : ℂ) + Complex.I * (R : ℂ) * (Real.sin w : ℂ)‖
          ≤ ‖(Real.cos w : ℂ)‖ + ‖Complex.I * (R : ℂ) * (Real.sin w : ℂ)‖ := norm_add_le _ _
      _ = |Real.cos w| + |R| * |Real.sin w| := by
            rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, norm_mul, Complex.norm_I, one_mul,
              Complex.norm_real, Real.norm_eq_abs, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ 1 + |R| * 1 := by
            gcongr
            · exact Real.abs_cos_le_one w
            · exact Real.abs_sin_le_one w
      _ = 1 + |R| := by ring
  have hc_summ_norm : Summable (fun κ : ℤ ↦ ‖c κ‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hc_norm_le
      ((summable_sq_periodicFourierCoeff hT hψ).mul_left _)
  let gS : C(AddCircle T, ℂ) := periodicToCircle hS_cont hS_per
  have hgS_eq : ∀ x : AddCircle T, gS x = ∑' κ : ℤ, fourier κ x • c κ := by
    intro x
    induction x using QuotientAddGroup.induction_on with
    | H a' =>
      change hS_per.lift (a' : AddCircle T) =
        ∑' κ : ℤ, fourier κ (a' : AddCircle T) • c κ
      rw [Function.Periodic.lift_coe]
      dsimp [S]
      rw [regularTrigPoly_periodicAutocorr_eq_tsum hT hψ hper n R a']
      refine tsum_congr fun κ ↦ ?_
      rw [fourier_coe_apply']
      dsimp [c]
      ring
  have hfcoeff_S : ∀ κ : ℤ, periodicFourierCoeff T S κ = c κ := by
    intro κ
    rw [periodicFourierCoeff_eq_fourierCoeff_lift hT hS_cont hS_per κ]
    have hts := fourierCoeff_tsum_fourier_smul (T := T) hc_summ_norm
    have hgS_fun : gS = fun x : AddCircle T ↦ ∑' i : ℤ, fourier i x • c i := by
      ext x
      exact hgS_eq x
    rw [hgS_fun]
    exact congr_fun hts κ
  have hparseval := hasSum_sq_periodicFourierCoeff hT hS_cont
  have hsum_le := hparseval.summable.sum_le_tsum (Finset.Icc (-(N : ℤ)) N)
    (fun _ _ ↦ sq_nonneg _)
  rw [hparseval.tsum_eq] at hsum_le
  have hterm_eq : ∀ κ : ℤ,
      ‖periodicFourierCoeff T S κ‖ ^ 2 =
      ‖periodicFourierCoeff T ψ κ‖ ^ 4 *
        ‖Complex.cos (2 * Real.pi * (κ : ℂ) / ((M : ℂ) * (N : ℂ) * (T : ℂ))) +
          Complex.I * (R : ℂ) *
            Complex.sin (2 * Real.pi * (κ : ℂ) / ((M : ℂ) * (N : ℂ) * (T : ℂ)))‖ ^
          (2 * M * N) := by
    intro κ
    rw [hfcoeff_S κ]
    dsimp [c]
    rw [norm_mul, norm_pow, norm_pow, mul_pow, ← pow_mul, ← pow_mul, hn1]
    have hcast_MN : (((M * N : ℕ) : ℂ)) * (T : ℂ) = (M : ℂ) * (N : ℂ) * (T : ℂ) := by
      push_cast
      ring
    rw [hcast_MN]
    have hexp4 : 2 * 2 = 4 := rfl
    have hexp2MN : M * N * 2 = 2 * M * N := by ring
    rw [hexp4, hexp2MN]
  simp_rw [hterm_eq] at hsum_le
  exact hsum_le

/-- Uniform Bernstein–Parseval bound for a $T$-periodic regular $\mathbb{C}$-supershift: for each
$R \in \mathbb{R}$, there exists a constant $C > 0$ independent of $M, N \ge 1$ bounding
$\sum_{\kappa = -N}^N |\gamma_\kappa|^4 |\cos(2\pi\kappa/(MNT)) + i R \sin(2\pi\kappa/(MNT))|^{2MN}
\le C$. -/
theorem exists_bernstein_fourier_uniform_bound.{u} {T : ℝ} (hT : 0 < T) {ψ : ℝ → ℂ}
    (hper : Function.Periodic ψ T) (hψ : IsRegularSupershift.{u} univ ψ) (R : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ M N : ℕ, 1 ≤ M → 1 ≤ N →
      (∑ κ ∈ Finset.Icc (-(N : ℤ)) N,
        ‖periodicFourierCoeff T ψ κ‖ ^ 4 *
          ‖Complex.cos (2 * Real.pi * (κ : ℂ) / ((M : ℂ) * (N : ℂ) * (T : ℂ))) +
            Complex.I * (R : ℂ) *
              Complex.sin (2 * Real.pi * (κ : ℂ) / ((M : ℂ) * (N : ℂ) * (T : ℂ)))‖ ^
            (2 * M * N)) ≤ C := by
  have hψ_cont : Continuous ψ := continuousOn_univ.mp hψ.continuousOn_ψ
  have hauto_reg : IsRegularSupershift.{u} univ (periodicAutocorr T ψ) :=
    isRegularSupershift_periodicAutocorr.{u} hT hψ
  have hauto_cont : Continuous (periodicAutocorr T ψ) := continuous_periodicAutocorr hT hψ_cont
  let K : Set (ℝ × ℝ) := {R} ×ˢ Icc (0 : ℝ) T
  have hK : IsCompact K := isCompact_singleton.prod isCompact_Icc
  have hε0 : IsNullOffsetSeq (fun _ : ℕ ↦ (0 : ℝ)) :=
    ⟨fun _ ↦ ⟨le_rfl, zero_lt_one⟩, tendsto_const_nhds⟩
  have hunif := Metric.tendstoUniformlyOn_iff.mp
    (hauto_reg.tcsp_single hε0 K (fun _ _ ↦ by simp) hK) 1 zero_lt_one
  rw [Filter.eventually_atTop] at hunif
  obtain ⟨k₀, hk₀⟩ := hunif
  obtain ⟨B_inf, hB_inf⟩ := isBounded_iff_forall_norm_le.mp
    ((isCompact_Icc (a := (0 : ℝ)) (b := T)).image
      (by fun_prop : Continuous fun a' : ℝ ↦ periodicAutocorr T ψ (R + a'))).isBounded
  let termBound : ℕ → ℝ := fun k ↦
    sSup ((fun a' : ℝ ↦
      ‖∑ ν : Fin (k + 2),
        regularCoeff k ν R * periodicAutocorr T ψ (a' + regularFreq (fun _ ↦ 0) k ν)‖) ''
      Icc (0 : ℝ) T)
  let B : ℝ := max (max B_inf 0 + 1) (∑ k ∈ Finset.range k₀, max (termBound k) 0)
  have hB_pos : 0 < B := lt_of_lt_of_le (by positivity : 0 < max B_inf 0 + 1) (le_max_left _ _)
  have hunif_sup : ∀ (k : ℕ) {a' : ℝ}, a' ∈ Icc (0 : ℝ) T →
      ‖∑ ν : Fin (k + 2),
        regularCoeff k ν R * periodicAutocorr T ψ (a' + regularFreq (fun _ ↦ 0) k ν)‖ ≤ B := by
    intro k a' ha'
    by_cases hk : k₀ ≤ k
    · have hpt := hk₀ k hk (R, a') ⟨mem_singleton R, ha'⟩
      rw [dist_eq_norm, norm_sub_rev] at hpt
      have hlim : ‖periodicAutocorr T ψ (R + a')‖ ≤ max B_inf 0 :=
        (hB_inf (periodicAutocorr T ψ (R + a')) ⟨a', ha', rfl⟩).trans (le_max_left _ _)
      have htri :
          ‖∑ ν : Fin (k + 2),
              regularCoeff k ν R * periodicAutocorr T ψ (a' + regularFreq (fun _ ↦ 0) k ν)‖ ≤
            ‖(∑ ν : Fin (k + 2),
                regularCoeff k ν R * periodicAutocorr T ψ (a' + regularFreq (fun _ ↦ 0) k ν)) -
                periodicAutocorr T ψ (R + a')‖ + ‖periodicAutocorr T ψ (R + a')‖ := by
        simpa [sub_add_cancel] using
          norm_add_le
            ((∑ ν : Fin (k + 2),
                regularCoeff k ν R * periodicAutocorr T ψ (a' + regularFreq (fun _ ↦ 0) k ν)) -
              periodicAutocorr T ψ (R + a'))
            (periodicAutocorr T ψ (R + a'))
      calc
        ‖∑ ν : Fin (k + 2),
            regularCoeff k ν R * periodicAutocorr T ψ (a' + regularFreq (fun _ ↦ 0) k ν)‖
            ≤ ‖(∑ ν : Fin (k + 2),
                regularCoeff k ν R * periodicAutocorr T ψ (a' + regularFreq (fun _ ↦ 0) k ν)) -
                periodicAutocorr T ψ (R + a')‖ + ‖periodicAutocorr T ψ (R + a')‖ := htri
        _ ≤ 1 + max B_inf 0 := add_le_add hpt.le hlim
        _ = max B_inf 0 + 1 := add_comm _ _
        _ ≤ B := le_max_left _ _
    · push Not at hk
      have hk_mem : k ∈ Finset.range k₀ := Finset.mem_range.mpr hk
      have hbdd : BddAbove ((fun a' : ℝ ↦
          ‖∑ ν : Fin (k + 2),
            regularCoeff k ν R * periodicAutocorr T ψ (a' + regularFreq (fun _ ↦ 0) k ν)‖) ''
          Icc (0 : ℝ) T) :=
        ((isCompact_Icc (a := (0 : ℝ)) (b := T)).image
          (by fun_prop : Continuous fun a' : ℝ ↦
            ‖∑ ν : Fin (k + 2),
              regularCoeff k ν R *
                periodicAutocorr T ψ (a' + regularFreq (fun _ ↦ 0) k ν)‖)).bddAbove
      have hle_sup :
          ‖∑ ν : Fin (k + 2),
            regularCoeff k ν R * periodicAutocorr T ψ (a' + regularFreq (fun _ ↦ 0) k ν)‖ ≤
          termBound k :=
        le_csSup hbdd ⟨a', ha', rfl⟩
      have hle_sum : max (termBound k) 0 ≤ ∑ j ∈ Finset.range k₀, max (termBound j) 0 :=
        Finset.single_le_sum (fun j _ ↦ le_max_right _ _) hk_mem
      exact (hle_sup.trans (le_max_left _ _)).trans (hle_sum.trans (le_max_right _ _))
  refine ⟨B ^ 2, sq_pos_of_pos hB_pos, fun M N hM hN ↦ ?_⟩
  refine (bernstein_fourier_partial_sum_le hT hψ_cont hper R hM hN).trans ?_
  have hint_nonneg :
      0 ≤ ∫ a' in (0 : ℝ)..T,
        ‖∑ ν : Fin (M * N - 1 + 2),
          regularCoeff (M * N - 1) ν R *
            periodicAutocorr T ψ (a' + regularFreq (fun _ ↦ 0) (M * N - 1) ν)‖ ^ 2 :=
    intervalIntegral.integral_nonneg hT.le fun _ _ ↦ sq_nonneg _
  have hint_norm :
      ‖∫ a' in (0 : ℝ)..T,
        ‖∑ ν : Fin (M * N - 1 + 2),
          regularCoeff (M * N - 1) ν R *
            periodicAutocorr T ψ (a' + regularFreq (fun _ ↦ 0) (M * N - 1) ν)‖ ^ 2‖ ≤
      B ^ 2 * |T - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun a' ha' ↦ ?_
    rw [uIoc_of_le hT.le] at ha'
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hunif_sup (M * N - 1) (Ioc_subset_Icc_self ha')) 2
  have hint_le :
      ∫ a' in (0 : ℝ)..T,
        ‖∑ ν : Fin (M * N - 1 + 2),
          regularCoeff (M * N - 1) ν R *
            periodicAutocorr T ψ (a' + regularFreq (fun _ ↦ 0) (M * N - 1) ν)‖ ^ 2 ≤
      B ^ 2 * T := by
    rw [Real.norm_of_nonneg hint_nonneg, sub_zero, abs_of_pos hT] at hint_norm
    exact hint_norm
  calc
    (1 / T) *
        ∫ a' in (0 : ℝ)..T,
          ‖∑ ν : Fin (M * N - 1 + 2),
            regularCoeff (M * N - 1) ν R *
              periodicAutocorr T ψ (a' + regularFreq (fun _ ↦ 0) (M * N - 1) ν)‖ ^ 2
        ≤ (1 / T) * (B ^ 2 * T) := mul_le_mul_of_nonneg_left hint_le (by positivity)
    _ = B ^ 2 := by field_simp [ne_of_gt hT]

end Papers.arxiv_2312_05089
