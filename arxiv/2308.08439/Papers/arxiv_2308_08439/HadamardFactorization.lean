module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Biljana Vojvodić, Nebojša Djurić, and
Vladimir Vladičić, "On recovering Dirac operators with two delays", arXiv:2308.08439 (v1),
https://arxiv.org/abs/2308.08439. Original paper copyright (c) 2023 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.Analysis.Complex.HadamardOrderTwo
public import Papers.arxiv_2308_08439.CharacteristicAsymptotics

import Papers.arxiv_2308_08439.InfiniteProduct
import Papers.arxiv_2308_08439.SpectralAsymptotics
import TauCeti.Analysis.Complex.GrowthOrder.Zero.Summability
import TauCeti.Analysis.Meromorphic.Divisor
import TauCeti.Analysis.Meromorphic.Order

/-!
# Hadamard Factorization and Uniqueness of Characteristic Functions from Spectra

This module formalizes the genus-one Hadamard product representation (with vanishing quadratic
exponent $q_2 = 0$), the explicit normalized Weierstrass infinite-product representations of
Lemma 3.1, and the spectral uniqueness result for the characteristic functions
$\Delta_1^m(\lambda)$ and $\Delta_2^m(\lambda)$ of two-delay Dirac operators from
`arXiv:2308.08439v1` (under standard Lean axioms). Asymptotic normalization limits along rays
and real lattice sequences are re-exported from `CharacteristicAsymptotics.lean`.

## Main declarations

* **Uniqueness from divisors and spectra**:
  `charIntegral1_eq_of_divisor_eq`, `charIntegral2_eq_of_divisor_eq`,
  `charFun_eq_of_divisor_eq`, `charFun_eq_of_spectral_divisor_eq`.
* **Hadamard factorization ($q_2 = 0$), explicit normalized products, and sign counterexamples**:
  `charFun_eq_canonicalProductGenusOne_mul_exp`,
  `charFun_eq_canonicalProductGenusOne_mul_exp_of_eval_zero_ne_zero`,
  `charFun_zero_eq_neg_pi_mul_tprod`, `charFun_one_eq_neg_tprod`,
  `exists_spectral_charFun_prod`,
  `lemma3_1_charFun1_sign_counterexample`, `lemma3_1_charFun2_sign_counterexample`.
-/

public section

noncomputable section

namespace Papers.arxiv_2308_08439

/-! ### 1. Hadamard Factorization Helpers and Uniqueness from Divisors -/

private lemma zeroConvergenceExponent_lt_two_of_orderLE_three_halves {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hf0 : f 0 ≠ 0) (ho : TauCeti.OrderLE f (3 / 2 : ℝ)) :
    Complex.zeroConvergenceExponent f < 2 := by
  let _ := hf0
  have hsum : Summable (fun ρ : (MeromorphicOn.divisor f Set.univ).support ↦
      (MeromorphicOn.divisor f Set.univ ρ : ℝ) * ‖(ρ : ℂ)‖ ^ (-(7 / 4 : ℝ))) := by
    have := ho.summable_divisor_mul_norm_rpow hf (p := 7 / 4) (by norm_num)
    simpa using this
  exact (Complex.zeroConvergenceExponent_le_of_summable (by norm_num) hsum).trans_lt (by norm_num)

private lemma divisor_comp_add_eq {f : ℂ → ℂ} (hf : Differentiable ℂ f) (z₀ w : ℂ) :
    MeromorphicOn.divisor (fun u ↦ f (u + z₀)) Set.univ w =
      MeromorphicOn.divisor f Set.univ (w + z₀) := by
  have han : AnalyticOnNhd ℂ f Set.univ := fun z _ ↦ hf.analyticAt z
  have hshift : Differentiable ℂ (fun u : ℂ ↦ f (u + z₀)) :=
    hf.comp (differentiable_id.add_const z₀)
  have han' : AnalyticOnNhd ℂ (fun u ↦ f (u + z₀)) Set.univ := fun z _ ↦ hshift.analyticAt z
  rw [MeromorphicOn.divisor_eq_analyticOrderNatAt han'.meromorphicOn (hshift.analyticAt w)
      (Set.mem_univ w),
    MeromorphicOn.divisor_eq_analyticOrderNatAt han.meromorphicOn (hf.analyticAt (w + z₀))
      (Set.mem_univ (w + z₀))]
  simp only [analyticOrderNatAt]
  congr 2
  have hlin : AnalyticAt ℂ (fun u : ℂ ↦ u + z₀) w := analyticAt_id.add analyticAt_const
  exact analyticOrderAt_comp_of_deriv_ne_zero (f := f) (g := fun u : ℂ ↦ u + z₀) hlin (by simp)

private lemma divisor_div_const_eq {f : ℂ → ℂ} (hf : Differentiable ℂ f) {c : ℂ} (hc : c ≠ 0)
    (w : ℂ) :
    MeromorphicOn.divisor (fun u ↦ f u / c) Set.univ w = MeromorphicOn.divisor f Set.univ w := by
  have han : AnalyticOnNhd ℂ f Set.univ := fun z _ ↦ hf.analyticAt z
  have hdiv : Differentiable ℂ (fun u : ℂ ↦ f u / c) := hf.div_const c
  have han' : AnalyticOnNhd ℂ (fun u ↦ f u / c) Set.univ := fun z _ ↦ hdiv.analyticAt z
  rw [MeromorphicOn.divisor_eq_analyticOrderNatAt han'.meromorphicOn (hdiv.analyticAt w)
      (Set.mem_univ w),
    MeromorphicOn.divisor_eq_analyticOrderNatAt han.meromorphicOn (hf.analyticAt w)
      (Set.mem_univ w)]
  simp only [analyticOrderNatAt]
  congr 2
  have heq : (fun u : ℂ ↦ f u / c) = (fun _ : ℂ ↦ c⁻¹) * f := by
    ext u; simp [div_eq_mul_inv, mul_comm]
  rw [heq, analyticOrderAt_mul analyticAt_const (hf.analyticAt w),
    analyticAt_const.analyticOrderAt_eq_zero.mpr (inv_ne_zero hc), zero_add]

private lemma exists_quadratic_cexp_factor_of_divisor_eq {f f' : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hf' : Differentiable ℂ f')
    (ho : TauCeti.OrderLE f (3 / 2 : ℝ)) (ho' : TauCeti.OrderLE f' (3 / 2 : ℝ))
    (hf_ne : ∃ z₀ : ℂ, f z₀ ≠ 0) (hf'_ne : ∃ z₁ : ℂ, f' z₁ ≠ 0)
    (hdiv : MeromorphicOn.divisor f Set.univ = MeromorphicOn.divisor f' Set.univ) :
    ∃ q₀ q₁ q₂ : ℂ, ∀ z : ℂ, f' z = f z * Complex.exp (q₀ + q₁ * z + q₂ * z ^ 2) := by
  obtain ⟨z₀, hz₀⟩ := hf_ne
  obtain ⟨z₁, hz₁⟩ := hf'_ne
  have han : AnalyticOnNhd ℂ f Set.univ := fun z _ ↦ hf.analyticAt z
  have han' : AnalyticOnNhd ℂ f' Set.univ := fun z _ ↦ hf'.analyticAt z
  have hz₀' : f' z₀ ≠ 0 := by
    intro h0
    have hord_f : MeromorphicOn.divisor f Set.univ z₀ = 0 := by
      rw [MeromorphicOn.divisor_eq_analyticOrderNatAt han.meromorphicOn (hf.analyticAt z₀)
          (Set.mem_univ z₀),
        analyticOrderNatAt, (hf.analyticAt z₀).analyticOrderAt_eq_zero.mpr hz₀]
      simp
    have hord_f' : MeromorphicOn.divisor f' Set.univ z₀ ≠ 0 := by
      rw [MeromorphicOn.divisor_eq_analyticOrderNatAt han'.meromorphicOn (hf'.analyticAt z₀)
          (Set.mem_univ z₀),
        ne_eq, Nat.cast_eq_zero, analyticOrderNatAt, ENat.toNat_eq_zero]
      rintro (h | h)
      · exact ((hf'.analyticAt z₀).analyticOrderAt_eq_zero.mp h) h0
      · have hm := han'.meromorphicOrderAt_ne_top_of_exists_ne_zero isConnected_univ
          ⟨z₁, Set.mem_univ z₁, hz₁⟩ (Set.mem_univ z₀)
        rw [(hf'.analyticAt z₀).meromorphicOrderAt_eq] at hm
        exact hm (by simp [h])
    exact hord_f' (by rw [← hdiv, hord_f])
  let g : ℂ → ℂ := fun w ↦ f (w + z₀) / f z₀
  let g' : ℂ → ℂ := fun w ↦ f' (w + z₀) / f' z₀
  have hg_diff : Differentiable ℂ g := (hf.comp (differentiable_id.add_const z₀)).div_const _
  have hg'_diff : Differentiable ℂ g' := (hf'.comp (differentiable_id.add_const z₀)).div_const _
  have hg0 : g 0 = 1 := by simp [g, hz₀]
  have hg'0 : g' 0 = 1 := by simp [g', hz₀']
  have hg_ord : TauCeti.OrderLE g (3 / 2 : ℝ) := by
    have heq : g = fun w ↦ (f z₀)⁻¹ * f (1 * w + z₀) := by
      ext w; simp [g, div_eq_mul_inv, mul_comm]
    rw [heq]
    exact (ho.comp_mul_add 1 z₀).const_mul (f z₀)⁻¹
  have hg'_ord : TauCeti.OrderLE g' (3 / 2 : ℝ) := by
    have heq : g' = fun w ↦ (f' z₀)⁻¹ * f' (1 * w + z₀) := by
      ext w; simp [g', div_eq_mul_inv, mul_comm]
    rw [heq]
    exact (ho'.comp_mul_add 1 z₀).const_mul (f' z₀)⁻¹
  have hdiv_g : MeromorphicOn.divisor g Set.univ = MeromorphicOn.divisor g' Set.univ := by
    ext w
    have hfs : Differentiable ℂ (fun u : ℂ ↦ f (u + z₀)) := hf.comp (differentiable_id.add_const z₀)
    have hfs' : Differentiable ℂ (fun u : ℂ ↦ f' (u + z₀)) :=
      hf'.comp (differentiable_id.add_const z₀)
    dsimp only [g, g']
    rw [divisor_div_const_eq hfs hz₀, divisor_div_const_eq hfs' hz₀',
      divisor_comp_add_eq hf z₀ w, divisor_comp_add_eq hf' z₀ w]
    exact DFunLike.congr_fun hdiv (w + z₀)
  obtain ⟨a₁, a₂, hfac_g⟩ := Complex.exists_hadamard_factorization_orderTwo hg_diff hg0
    (hg_ord.mono (by norm_num))
    (zeroConvergenceExponent_lt_two_of_orderLE_three_halves hg_diff (by simp [hg0]) hg_ord)
  obtain ⟨b₁, b₂, hfac_g'⟩ := Complex.exists_hadamard_factorization_orderTwo hg'_diff hg'0
    (hg'_ord.mono (by norm_num))
    (zeroConvergenceExponent_lt_two_of_orderLE_three_halves hg'_diff (by simp [hg'0]) hg'_ord)
  have hcan_eq : Complex.canonicalProductGenusOne g' = Complex.canonicalProductGenusOne g := by
    ext w
    rw [Complex.canonicalProductGenusOne_def, Complex.canonicalProductGenusOne_def, hdiv_g]
  let c₀ : ℂ := Complex.log (f' z₀ / f z₀)
  have hc₀ : Complex.exp c₀ = f' z₀ / f z₀ := Complex.exp_log (div_ne_zero hz₀' hz₀)
  refine ⟨c₀ + (b₂ - a₂) * z₀ ^ 2 - (b₁ - a₁) * z₀,
    (b₁ - a₁) - 2 * (b₂ - a₂) * z₀, b₂ - a₂, fun z ↦ ?_⟩
  have hgz : f z = f z₀ * g (z - z₀) := by simp [g, mul_div_cancel₀ _ hz₀]
  have hg'z : f' z = f' z₀ * g' (z - z₀) := by simp [g', mul_div_cancel₀ _ hz₀']
  have hf'z₀ : f' z₀ = f z₀ * Complex.exp c₀ := by
    rw [hc₀, mul_div_cancel₀ _ hz₀]
  rw [hg'z, hfac_g', hcan_eq, hgz, hfac_g, hf'z₀]
  have hexp_comb :
      Complex.exp c₀ * Complex.exp (b₂ * (z - z₀) ^ 2 + b₁ * (z - z₀)) =
        Complex.exp (a₂ * (z - z₀) ^ 2 + a₁ * (z - z₀)) *
          Complex.exp
            ((c₀ + (b₂ - a₂) * z₀ ^ 2 - (b₁ - a₁) * z₀) +
              ((b₁ - a₁) - 2 * (b₂ - a₂) * z₀) * z + (b₂ - a₂) * z ^ 2) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    ring
  calc f z₀ * Complex.exp c₀ *
          (Complex.exp (b₂ * (z - z₀) ^ 2 + b₁ * (z - z₀)) *
            Complex.canonicalProductGenusOne g (z - z₀))
      = f z₀ * (Complex.exp c₀ * Complex.exp (b₂ * (z - z₀) ^ 2 + b₁ * (z - z₀))) *
          Complex.canonicalProductGenusOne g (z - z₀) := by ring
    _ = f z₀ * (Complex.exp (a₂ * (z - z₀) ^ 2 + a₁ * (z - z₀)) *
          Complex.exp
            ((c₀ + (b₂ - a₂) * z₀ ^ 2 - (b₁ - a₁) * z₀) +
              ((b₁ - a₁) - 2 * (b₂ - a₂) * z₀) * z + (b₂ - a₂) * z ^ 2)) *
          Complex.canonicalProductGenusOne g (z - z₀) := by rw [hexp_comb]
    _ = f z₀ * (Complex.exp (a₂ * (z - z₀) ^ 2 + a₁ * (z - z₀)) *
          Complex.canonicalProductGenusOne g (z - z₀)) *
          Complex.exp
            ((c₀ + (b₂ - a₂) * z₀ ^ 2 - (b₁ - a₁) * z₀) +
              ((b₁ - a₁) - 2 * (b₂ - a₂) * z₀) * z + (b₂ - a₂) * z ^ 2) := by ring

private lemma exists_ne_zero_of_tendsto_div_one {ι : Type*} [Preorder ι] [Nonempty ι]
    [IsDirectedOrder ι] {f g : ι → ℂ}
    (ht : Filter.Tendsto (fun i : ι ↦ f i / g i) Filter.atTop (nhds 1)) :
    ∃ i : ι, f i ≠ 0 := by
  obtain ⟨i, hi⟩ := (ht.eventually_ne one_ne_zero).exists
  exact ⟨i, (div_ne_zero_iff.mp hi).1⟩

private lemma tendsto_cexp_quad_along_ray {f f' Φ : ℝ → ℂ} {q₀ q₁ q₂ : ℂ} {c : ℂ}
    (hfac : ∀ y : ℝ, f' y = f y * Complex.exp (q₀ + q₁ * (c * y) + q₂ * (c * y) ^ 2))
    (ht : Filter.Tendsto (fun y : ℝ ↦ f y / Φ y) Filter.atTop (nhds 1))
    (ht' : Filter.Tendsto (fun y : ℝ ↦ f' y / Φ y) Filter.atTop (nhds 1)) :
    Filter.Tendsto
      (fun y : ℝ ↦ Complex.exp (q₀ + q₁ * (c * y) + q₂ * (c * y) ^ 2))
      Filter.atTop (nhds 1) := by
  have hdiv : Filter.Tendsto (fun y : ℝ ↦ (f' y / Φ y) / (f y / Φ y)) Filter.atTop (nhds 1) := by
    conv_rhs => rw [← div_one (1 : ℂ)]
    exact ht'.div ht one_ne_zero
  refine hdiv.congr' ?_
  filter_upwards [ht.eventually_ne one_ne_zero] with y hy
  rw [hfac y, mul_div_right_comm, mul_div_cancel_left₀ _ hy]

private lemma tendsto_re_zero_of_tendsto_cexp_one {u : ℝ → ℂ}
    (ht : Filter.Tendsto (fun y : ℝ ↦ Complex.exp (u y)) Filter.atTop (nhds 1)) :
    Filter.Tendsto (fun y : ℝ ↦ (u y).re) Filter.atTop (nhds 0) := by
  have hnorm : Filter.Tendsto (fun y : ℝ ↦ Real.exp (u y).re) Filter.atTop (nhds 1) := by
    simpa only [Complex.norm_exp, norm_one] using ht.norm
  have hlog : Filter.Tendsto (fun y : ℝ ↦ Real.log (Real.exp (u y).re))
      Filter.atTop (nhds (Real.log 1)) :=
    (Real.continuousAt_log one_ne_zero).tendsto.comp hnorm
  simpa only [Real.log_exp, Real.log_one] using hlog

private lemma quadratic_re_coeffs_eq_zero_of_tendsto_pm_I {q₀ q₁ q₂ : ℂ}
    (hpos : Filter.Tendsto
      (fun y : ℝ ↦ (q₀ + q₁ * (Complex.I * y) + q₂ * (Complex.I * y) ^ 2).re)
      Filter.atTop (nhds 0))
    (hneg : Filter.Tendsto
      (fun y : ℝ ↦ (q₀ + q₁ * (-Complex.I * y) + q₂ * (-Complex.I * y) ^ 2).re)
      Filter.atTop (nhds 0)) :
    q₀.re = 0 ∧ q₁.im = 0 ∧ q₂.re = 0 := by
  have hpos' : Filter.Tendsto (fun y : ℝ ↦ q₀.re - q₁.im * y - q₂.re * y ^ 2)
      Filter.atTop (nhds 0) := by
    refine hpos.congr fun y ↦ ?_
    simp [Complex.add_re, Complex.mul_re, sq]
    ring
  have hneg' : Filter.Tendsto (fun y : ℝ ↦ q₀.re + q₁.im * y - q₂.re * y ^ 2)
      Filter.atTop (nhds 0) := by
    refine hneg.congr fun y ↦ ?_
    simp [Complex.add_re, Complex.mul_re, sq]
    ring
  have hlin : Filter.Tendsto (fun y : ℝ ↦ (2 * q₁.im) * y) Filter.atTop (nhds 0) := by
    have hsub := hneg'.sub hpos'
    rw [sub_self] at hsub
    refine hsub.congr fun y ↦ by ring
  have hq1_im : q₁.im = 0 := by
    by_contra hne
    rcases lt_trichotomy (2 * q₁.im) 0 with hlt | heq | hgt
    · exact not_tendsto_atBot_of_tendsto_nhds hlin
        (Filter.Tendsto.const_mul_atTop_of_neg hlt Filter.tendsto_id)
    · exact hne (by linarith)
    · exact not_tendsto_atTop_of_tendsto_nhds hlin
        (Filter.Tendsto.const_mul_atTop hgt Filter.tendsto_id)
  have hquad : Filter.Tendsto (fun y : ℝ ↦ q₀.re - q₂.re * y ^ 2) Filter.atTop (nhds 0) := by
    simpa [hq1_im] using hpos'
  have hq2_re : q₂.re = 0 := by
    by_contra hne
    have hsq : Filter.Tendsto (fun y : ℝ ↦ y ^ 2) Filter.atTop Filter.atTop :=
      Filter.tendsto_pow_atTop (by decide : 2 ≠ 0)
    rcases lt_trichotomy (-q₂.re) 0 with hlt | heq | hgt
    · have hbot := Filter.tendsto_atBot_add_const_left Filter.atTop q₀.re
        (Filter.Tendsto.const_mul_atTop_of_neg hlt hsq)
      exact not_tendsto_atBot_of_tendsto_nhds hquad
        (hbot.congr fun y ↦ by ring)
    · exact hne (by linarith)
    · have htop := Filter.tendsto_atTop_add_const_left Filter.atTop q₀.re
        (Filter.Tendsto.const_mul_atTop hgt hsq)
      exact not_tendsto_atTop_of_tendsto_nhds hquad
        (htop.congr fun y ↦ by ring)
  have hconst : Filter.Tendsto (fun _ : ℝ ↦ q₀.re) Filter.atTop (nhds 0) := by
    simpa [hq2_re] using hquad
  exact ⟨tendsto_nhds_unique tendsto_const_nhds hconst, hq1_im, hq2_re⟩

private lemma quadratic_im_coeffs_eq_zero_of_tendsto_one_add_I {q₀ q₁ q₂ : ℂ}
    (hq1_im : q₁.im = 0) (hq2_re : q₂.re = 0)
    (hdiag : Filter.Tendsto
      (fun y : ℝ ↦ (q₀ + q₁ * ((1 + Complex.I) * y) + q₂ * ((1 + Complex.I) * y) ^ 2).re)
      Filter.atTop (nhds 0)) :
    q₁.re = 0 ∧ q₂.im = 0 := by
  have hdiag' : Filter.Tendsto (fun y : ℝ ↦ q₀.re + q₁.re * y - 2 * q₂.im * y ^ 2)
      Filter.atTop (nhds 0) := by
    refine hdiag.congr fun y ↦ ?_
    simp [Complex.add_re, Complex.mul_re, sq, hq1_im, hq2_re]
    ring
  have hq2_im : q₂.im = 0 := by
    by_contra hne
    have hfactor : Filter.Tendsto
        (fun y : ℝ ↦ y * (q₁.re - 2 * q₂.im * y) + q₀.re) Filter.atTop (nhds 0) :=
      hdiag'.congr fun y ↦ by ring
    rcases lt_trichotomy (-2 * q₂.im) 0 with hlt | heq | hgt
    · have hinner : Filter.Tendsto (fun y : ℝ ↦ q₁.re - 2 * q₂.im * y)
          Filter.atTop Filter.atBot := by
        have h1 := Filter.tendsto_atBot_add_const_right Filter.atTop q₁.re
          (Filter.Tendsto.const_mul_atTop_of_neg hlt Filter.tendsto_id)
        exact h1.congr fun y ↦ by simp only [id_eq]; ring
      have hprod := Filter.Tendsto.atTop_mul_atBot₀ Filter.tendsto_id hinner
      exact not_tendsto_atBot_of_tendsto_nhds hfactor
        (Filter.tendsto_atBot_add_const_right Filter.atTop q₀.re hprod)
    · exact hne (by linarith)
    · have hinner : Filter.Tendsto (fun y : ℝ ↦ q₁.re - 2 * q₂.im * y)
          Filter.atTop Filter.atTop := by
        have h1 := Filter.tendsto_atTop_add_const_right Filter.atTop q₁.re
          (Filter.Tendsto.const_mul_atTop hgt Filter.tendsto_id)
        exact h1.congr fun y ↦ by simp only [id_eq]; ring
      have hprod := Filter.Tendsto.atTop_mul_atTop₀ Filter.tendsto_id hinner
      exact not_tendsto_atTop_of_tendsto_nhds hfactor
        (Filter.tendsto_atTop_add_const_right Filter.atTop q₀.re hprod)
  have hlin : Filter.Tendsto (fun y : ℝ ↦ q₀.re + q₁.re * y) Filter.atTop (nhds 0) := by
    simpa [hq2_im] using hdiag'
  have hq1_re : q₁.re = 0 := by
    by_contra hne
    rcases lt_trichotomy q₁.re 0 with hlt | heq | hgt
    · exact not_tendsto_atBot_of_tendsto_nhds hlin
        (Filter.tendsto_atBot_add_const_left Filter.atTop q₀.re
          (Filter.Tendsto.const_mul_atTop_of_neg hlt Filter.tendsto_id))
    · exact hne heq
    · exact not_tendsto_atTop_of_tendsto_nhds hlin
        (Filter.tendsto_atTop_add_const_left Filter.atTop q₀.re
          (Filter.Tendsto.const_mul_atTop hgt Filter.tendsto_id))
  exact ⟨hq1_re, hq2_im⟩

private lemma eq_of_divisor_eq_of_tendsto_ratios {f f' Φ : ℂ → ℂ} {seq ψ : ℕ → ℂ}
    (hf : Differentiable ℂ f) (hf' : Differentiable ℂ f')
    (ho : TauCeti.OrderLE f (3 / 2 : ℝ)) (ho' : TauCeti.OrderLE f' (3 / 2 : ℝ))
    (hdiv : MeromorphicOn.divisor f Set.univ = MeromorphicOn.divisor f' Set.univ)
    (ht_pos : Filter.Tendsto (fun y : ℝ ↦ f (Complex.I * y) / Φ (Complex.I * y))
      Filter.atTop (nhds 1))
    (ht'_pos : Filter.Tendsto (fun y : ℝ ↦ f' (Complex.I * y) / Φ (Complex.I * y))
      Filter.atTop (nhds 1))
    (ht_neg : Filter.Tendsto (fun y : ℝ ↦ f (-Complex.I * y) / Φ (-Complex.I * y))
      Filter.atTop (nhds 1))
    (ht'_neg : Filter.Tendsto (fun y : ℝ ↦ f' (-Complex.I * y) / Φ (-Complex.I * y))
      Filter.atTop (nhds 1))
    (ht_diag : Filter.Tendsto (fun y : ℝ ↦ f ((1 + Complex.I) * y) / Φ ((1 + Complex.I) * y))
      Filter.atTop (nhds 1))
    (ht'_diag : Filter.Tendsto (fun y : ℝ ↦ f' ((1 + Complex.I) * y) / Φ ((1 + Complex.I) * y))
      Filter.atTop (nhds 1))
    (hseq : Filter.Tendsto (fun k : ℕ ↦ f (seq k) / ψ k) Filter.atTop (nhds 1))
    (hseq' : Filter.Tendsto (fun k : ℕ ↦ f' (seq k) / ψ k) Filter.atTop (nhds 1)) :
    f = f' := by
  obtain ⟨y₀, hy₀⟩ := exists_ne_zero_of_tendsto_div_one ht_pos
  obtain ⟨y₁, hy₁⟩ := exists_ne_zero_of_tendsto_div_one ht'_pos
  obtain ⟨q₀, q₁, q₂, hfac⟩ := exists_quadratic_cexp_factor_of_divisor_eq
    hf hf' ho ho' ⟨Complex.I * y₀, hy₀⟩ ⟨Complex.I * y₁, hy₁⟩ hdiv
  have hcexp_pos := tendsto_cexp_quad_along_ray (fun y ↦ hfac (Complex.I * y)) ht_pos ht'_pos
  have hcexp_neg := tendsto_cexp_quad_along_ray (fun y ↦ hfac (-Complex.I * y)) ht_neg ht'_neg
  have hcexp_diag :=
    tendsto_cexp_quad_along_ray (fun y ↦ hfac ((1 + Complex.I) * y)) ht_diag ht'_diag
  obtain ⟨hq0_re, hq1_im, hq2_re⟩ := quadratic_re_coeffs_eq_zero_of_tendsto_pm_I
    (tendsto_re_zero_of_tendsto_cexp_one hcexp_pos)
    (tendsto_re_zero_of_tendsto_cexp_one hcexp_neg)
  obtain ⟨hq1_re, hq2_im⟩ := quadratic_im_coeffs_eq_zero_of_tendsto_one_add_I
    hq1_im hq2_re (tendsto_re_zero_of_tendsto_cexp_one hcexp_diag)
  have hq1 : q₁ = 0 := Complex.ext hq1_re hq1_im
  have hq2 : q₂ = 0 := Complex.ext hq2_re hq2_im
  have hconst_tendsto : Filter.Tendsto (fun _ : ℕ ↦ Complex.exp q₀) Filter.atTop (nhds 1) := by
    have hdiv_seq : Filter.Tendsto
        (fun k : ℕ ↦ (f' (seq k) / ψ k) / (f (seq k) / ψ k)) Filter.atTop (nhds 1) := by
      conv_rhs => rw [← div_one (1 : ℂ)]
      exact hseq'.div hseq one_ne_zero
    refine hdiv_seq.congr' ?_
    filter_upwards [hseq.eventually_ne one_ne_zero] with k hk
    rw [hfac (seq k), hq1, hq2, zero_mul, zero_mul, add_zero, add_zero,
      mul_div_right_comm, mul_div_cancel_left₀ _ hk]
  have hexp_q0 : Complex.exp q₀ = 1 := tendsto_nhds_unique tendsto_const_nhds hconst_tendsto
  ext z
  symm
  calc f' z = f z * Complex.exp (q₀ + q₁ * z + q₂ * z ^ 2) := hfac z
    _ = f z * Complex.exp q₀ := by simp [hq1, hq2]
    _ = f z := by rw [hexp_q0, mul_one]

/-- **Lemma 3.1 (first component)**: For $0 < b \le \pi / 2$, two first
characteristic integrals `charIntegral1 K G b` and `charIntegral1 K' G' b` with integrable
kernels $K, G, K', G' \in L^1([b, \pi - b])$ that share the same whole-plane zero divisor are
identically equal on $\mathbb{C}$. -/
theorem charIntegral1_eq_of_divisor_eq {K G K' G' : ℝ → ℂ} {b : ℝ}
    (hb0 : 0 < b) (hbpi : b ≤ Real.pi / 2)
    (hK : MeasureTheory.IntegrableOn K (Set.Icc b (Real.pi - b)))
    (hG : MeasureTheory.IntegrableOn G (Set.Icc b (Real.pi - b)))
    (hK' : MeasureTheory.IntegrableOn K' (Set.Icc b (Real.pi - b)))
    (hG' : MeasureTheory.IntegrableOn G' (Set.Icc b (Real.pi - b)))
    (hdiv : MeromorphicOn.divisor (charIntegral1 K G b) Set.univ =
      MeromorphicOn.divisor (charIntegral1 K' G' b) Set.univ) :
    charIntegral1 K G b = charIntegral1 K' G' b :=
  eq_of_divisor_eq_of_tendsto_ratios
    (Φ := fun z ↦ Complex.sin (z * Real.pi)) (seq := fun k : ℕ ↦ ((k : ℝ) + 1 / 2 : ℂ))
    (ψ := fun k : ℕ ↦ (-1 : ℂ) ^ k)
    (differentiable_charIntegral1 hb0.le hbpi hK hG)
    (differentiable_charIntegral1 hb0.le hbpi hK' hG')
    ((orderLE_charIntegral1_one hb0.le hbpi hK hG).mono (by norm_num))
    ((orderLE_charIntegral1_one hb0.le hbpi hK' hG').mono (by norm_num))
    hdiv
    (tendsto_charIntegral1_div_sin_I_mul hb0 hbpi hK hG)
    (tendsto_charIntegral1_div_sin_I_mul hb0 hbpi hK' hG')
    (tendsto_charIntegral1_div_sin_neg_I_mul hb0 hbpi hK hG)
    (tendsto_charIntegral1_div_sin_neg_I_mul hb0 hbpi hK' hG')
    (tendsto_charIntegral1_div_sin_one_add_I_mul hb0 hbpi hK hG)
    (tendsto_charIntegral1_div_sin_one_add_I_mul hb0 hbpi hK' hG')
    (tendsto_charIntegral1_div_neg_one_pow hbpi hK hG)
    (tendsto_charIntegral1_div_neg_one_pow hbpi hK' hG')

/-- **Lemma 3.1 (second component)**: For $0 < b \le \pi / 2$, two second
characteristic integrals `charIntegral2 K G b` and `charIntegral2 K' G' b` with integrable
kernels $K, G, K', G' \in L^1([b, \pi - b])$ that share the same whole-plane zero divisor are
identically equal on $\mathbb{C}$. -/
theorem charIntegral2_eq_of_divisor_eq {K G K' G' : ℝ → ℂ} {b : ℝ}
    (hb0 : 0 < b) (hbpi : b ≤ Real.pi / 2)
    (hK : MeasureTheory.IntegrableOn K (Set.Icc b (Real.pi - b)))
    (hG : MeasureTheory.IntegrableOn G (Set.Icc b (Real.pi - b)))
    (hK' : MeasureTheory.IntegrableOn K' (Set.Icc b (Real.pi - b)))
    (hG' : MeasureTheory.IntegrableOn G' (Set.Icc b (Real.pi - b)))
    (hdiv : MeromorphicOn.divisor (charIntegral2 K G b) Set.univ =
      MeromorphicOn.divisor (charIntegral2 K' G' b) Set.univ) :
    charIntegral2 K G b = charIntegral2 K' G' b :=
  eq_of_divisor_eq_of_tendsto_ratios
    (Φ := fun z ↦ -Complex.cos (z * Real.pi)) (seq := fun k : ℕ ↦ (k : ℂ))
    (ψ := fun k : ℕ ↦ -(-1 : ℂ) ^ k)
    (differentiable_charIntegral2 hb0.le hbpi hK hG)
    (differentiable_charIntegral2 hb0.le hbpi hK' hG')
    ((orderLE_charIntegral2_one hb0.le hbpi hK hG).mono (by norm_num))
    ((orderLE_charIntegral2_one hb0.le hbpi hK' hG').mono (by norm_num))
    hdiv
    (tendsto_charIntegral2_div_neg_cos_I_mul hb0 hbpi hK hG)
    (tendsto_charIntegral2_div_neg_cos_I_mul hb0 hbpi hK' hG')
    (tendsto_charIntegral2_div_neg_cos_neg_I_mul hb0 hbpi hK hG)
    (tendsto_charIntegral2_div_neg_cos_neg_I_mul hb0 hbpi hK' hG')
    (tendsto_charIntegral2_div_neg_cos_one_add_I_mul hb0 hbpi hK hG)
    (tendsto_charIntegral2_div_neg_cos_one_add_I_mul hb0 hbpi hK' hG')
    (tendsto_charIntegral2_div_neg_neg_one_pow hbpi hK hG)
    (tendsto_charIntegral2_div_neg_neg_one_pow hbpi hK' hG')

/-- **Lemma 3.1**: For $\pi / 3 \le a_1 \le a_2 < \pi$, two Dirac potential
pairs $(P, Q)$ and $(P', Q')$ whose characteristic functions $\Delta_j^m(\lambda)$ have the same
whole-plane zero divisor induce identical characteristic functions $\Delta_j^m(\lambda)$ on
$\mathbb{C}$. -/
theorem charFun_eq_of_divisor_eq
    {P Q P' Q' : ℝ → Matrix (Fin 2) (Fin 2) ℂ} {a₁ a₂ : ℝ}
    (ha₁ : Real.pi / 3 ≤ a₁) (ha₁₂ : a₁ ≤ a₂) (ha₂pi : a₂ < Real.pi)
    (hP : IsDiracPotential a₁ P) (hQ : IsDiracPotential a₂ Q)
    (hP' : IsDiracPotential a₁ P') (hQ' : IsDiracPotential a₂ Q')
    (m j : Fin 2)
    (hdiv : MeromorphicOn.divisor (charFun P Q a₁ a₂ m j) Set.univ =
      MeromorphicOn.divisor (charFun P' Q' a₁ a₂ m j) Set.univ) :
    charFun P Q a₁ a₂ m j = charFun P' Q' a₁ a₂ m j := by
  obtain ⟨hK, hG⟩ := integrableOn_kernelK_and_kernelG_half ha₁ ha₁₂ hP hQ m
  obtain ⟨hK', hG'⟩ := integrableOn_kernelK_and_kernelG_half ha₁ ha₁₂ hP' hQ' m
  fin_cases j
  · have heq : charFun P Q a₁ a₂ m ((fun i ↦ i) ⟨0, by decide⟩) =
        charIntegral1 (kernelK P Q a₁ a₂ m) (kernelG P Q a₁ a₂ m) (a₁ / 2) := by
      ext lam; simpa using charFun_zero_eq_charIntegral1 ha₁ ha₁₂ ha₂pi hP hQ m lam
    have heq' : charFun P' Q' a₁ a₂ m ((fun i ↦ i) ⟨0, by decide⟩) =
        charIntegral1 (kernelK P' Q' a₁ a₂ m) (kernelG P' Q' a₁ a₂ m) (a₁ / 2) := by
      ext lam; simpa using charFun_zero_eq_charIntegral1 ha₁ ha₁₂ ha₂pi hP' hQ' m lam
    rw [heq, heq'] at hdiv ⊢
    exact charIntegral1_eq_of_divisor_eq (by linarith) (by linarith) hK hG hK' hG' hdiv
  · have heq : charFun P Q a₁ a₂ m ((fun i ↦ i) ⟨1, by decide⟩) =
        charIntegral2 (kernelK P Q a₁ a₂ m) (kernelG P Q a₁ a₂ m) (a₁ / 2) := by
      ext lam; simpa using charFun_one_eq_charIntegral2 ha₁ ha₁₂ ha₂pi hP hQ m lam
    have heq' : charFun P' Q' a₁ a₂ m ((fun i ↦ i) ⟨1, by decide⟩) =
        charIntegral2 (kernelK P' Q' a₁ a₂ m) (kernelG P' Q' a₁ a₂ m) (a₁ / 2) := by
      ext lam; simpa using charFun_one_eq_charIntegral2 ha₁ ha₁₂ ha₂pi hP' hQ' m lam
    rw [heq, heq'] at hdiv ⊢
    exact charIntegral2_eq_of_divisor_eq (by linarith) (by linarith) hK hG hK' hG' hdiv

/-- **Lemma 3.1 (spectral sequence specification)**: If a sequence
$(\lambda_{n, j}^m)_{n \in \mathbb{Z}}$ enumerates the zeros of both $\Delta_j^m(\lambda; P, Q)$
and $\Delta_j^m(\lambda; P', Q')$ with identical multiplicities, then the two characteristic
functions are identically equal on $\mathbb{C}$. -/
theorem charFun_eq_of_spectral_divisor_eq
    {P Q P' Q' : ℝ → Matrix (Fin 2) (Fin 2) ℂ} {a₁ a₂ : ℝ}
    (ha₁ : Real.pi / 3 ≤ a₁) (ha₁₂ : a₁ ≤ a₂) (ha₂pi : a₂ < Real.pi)
    (hP : IsDiracPotential a₁ P) (hQ : IsDiracPotential a₂ Q)
    (hP' : IsDiracPotential a₁ P') (hQ' : IsDiracPotential a₂ Q')
    (m j : Fin 2) (lamSeq : ℤ → ℂ)
    (hspec : ∀ z : ℂ, ∃ s : Finset ℤ,
      (∀ n : ℤ, n ∈ s ↔ lamSeq n = z) ∧
      MeromorphicOn.divisor (charFun P Q a₁ a₂ m j) Set.univ z = (s.card : ℤ))
    (hspec' : ∀ z : ℂ, ∃ s : Finset ℤ,
      (∀ n : ℤ, n ∈ s ↔ lamSeq n = z) ∧
      MeromorphicOn.divisor (charFun P' Q' a₁ a₂ m j) Set.univ z = (s.card : ℤ)) :
    charFun P Q a₁ a₂ m j = charFun P' Q' a₁ a₂ m j := by
  refine charFun_eq_of_divisor_eq ha₁ ha₁₂ ha₂pi hP hQ hP' hQ' m j ?_
  ext z
  obtain ⟨s, hs, hdiv⟩ := hspec z
  obtain ⟨s', hs', hdiv'⟩ := hspec' z
  have hss' : s = s' := by
    ext n; rw [hs, hs']
  rw [hdiv, hdiv', hss']

/-! ### 3. Genus-One Hadamard Factorization and Sign Discrepancy in Lemma 3.1 -/

private lemma exists_factor_pow_zero_mul_ne_zero {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hf_ne : ∃ z₀ : ℂ, f z₀ ≠ 0) :
    ∃ h : ℂ → ℂ, Differentiable ℂ h ∧ h 0 ≠ 0 ∧
      ∀ z : ℂ, f z = z ^ (MeromorphicOn.divisor f Set.univ 0).toNat * h z := by
  have han : AnalyticOnNhd ℂ f Set.univ := fun z _ ↦ hf.analyticAt z
  have hm := han.meromorphicOrderAt_ne_top_of_exists_ne_zero isConnected_univ
    (let ⟨z₀, hz₀⟩ := hf_ne; ⟨z₀, Set.mem_univ z₀, hz₀⟩) (Set.mem_univ 0)
  rw [(hf.analyticAt 0).meromorphicOrderAt_eq] at hm
  have hne_top : analyticOrderAt f 0 ≠ ⊤ := fun h ↦ hm (by simp [h])
  set k : ℕ := analyticOrderNatAt f 0
  have hk_eq : (MeromorphicOn.divisor f Set.univ 0).toNat = k := by
    rw [MeromorphicOn.divisor_eq_analyticOrderNatAt han.meromorphicOn (hf.analyticAt 0)
      (Set.mem_univ 0), Int.toNat_natCast]
  have hord : analyticOrderAt f 0 = (k : ℕ∞) := (ENat.natCast_toNat hne_top).symm
  obtain ⟨g, hg_an, hg0, hfg⟩ := (hf.analyticAt 0).analyticOrderAt_eq_natCast.mp hord
  let h : ℂ → ℂ := fun z ↦ if z = 0 then g 0 else f z / z ^ k
  have hh_prod : ∀ z : ℂ, f z = z ^ k * h z := by
    intro z
    by_cases hz : z = 0
    · subst hz
      simp only [h, ↓reduceIte]
      have h0 := hfg.self_of_nhds
      simpa using h0
    · simp only [h, hz, ↓reduceIte]
      rw [mul_div_cancel₀ _ (pow_ne_zero k hz)]
  have hh_ev : h =ᶠ[nhds 0] g := by
    filter_upwards [hfg] with z hz
    by_cases h0 : z = 0
    · simp [h, h0]
    · simp only [h, h0, ↓reduceIte, hz, sub_zero, smul_eq_mul]
      rw [mul_div_cancel_left₀ _ (pow_ne_zero k h0)]
  have hh_diff : Differentiable ℂ h := by
    intro z
    by_cases hz : z = 0
    · subst hz
      exact hh_ev.differentiableAt_iff.mpr hg_an.differentiableAt
    · have h_open : {w : ℂ | w ≠ 0} ∈ nhds z := isOpen_ne.mem_nhds hz
      have h_eq : h =ᶠ[nhds z] fun w : ℂ ↦ f w / w ^ k := by
        filter_upwards [h_open] with w hw
        simp [h, hw]
      exact h_eq.differentiableAt_iff.mpr
        ((hf z).div ((differentiable_id z).pow k) (pow_ne_zero k hz))
  refine ⟨h, hh_diff, by simp [h, hg0], fun z ↦ ?_⟩
  rw [hk_eq]
  exact hh_prod z

private lemma canonicalProductGenusOne_eq_of_pow_mul {f h : ℂ → ℂ} {k : ℕ}
    (hf : Differentiable ℂ f) (hh : Differentiable ℂ h) (hh0 : h 0 ≠ 0)
    (hprod : ∀ z : ℂ, f z = z ^ k * h z) (z : ℂ) :
    Complex.canonicalProductGenusOne f z = Complex.canonicalProductGenusOne h z := by
  classical
  have han_f : AnalyticOnNhd ℂ f Set.univ := fun w _ ↦ hf.analyticAt w
  have han_h : AnalyticOnNhd ℂ h Set.univ := fun w _ ↦ hh.analyticAt w
  have hdiv_ne (w : ℂ) (hw : w ≠ 0) :
      MeromorphicOn.divisor f Set.univ w = MeromorphicOn.divisor h Set.univ w := by
    rw [MeromorphicOn.divisor_eq_analyticOrderNatAt han_f.meromorphicOn (hf.analyticAt w)
        (Set.mem_univ w),
      MeromorphicOn.divisor_eq_analyticOrderNatAt han_h.meromorphicOn (hh.analyticAt w)
        (Set.mem_univ w)]
    simp only [analyticOrderNatAt]
    congr 2
    have hpow_an : AnalyticAt ℂ (fun u : ℂ ↦ u ^ k) w := analyticAt_id.pow k
    have heq_fn : f = (fun u : ℂ ↦ u ^ k) * h := funext hprod
    rw [heq_fn, analyticOrderAt_mul hpow_an (hh.analyticAt w),
      hpow_an.analyticOrderAt_eq_zero.mpr (pow_ne_zero k hw), zero_add]
  have hdiv_h0 : MeromorphicOn.divisor h Set.univ 0 = 0 := by
    rw [MeromorphicOn.divisor_eq_analyticOrderNatAt han_h.meromorphicOn (hh.analyticAt 0)
        (Set.mem_univ 0),
      analyticOrderNatAt, (hh.analyticAt 0).analyticOrderAt_eq_zero.mpr hh0]
    simp
  have h0_not_supp_h : (0 : ℂ) ∉ (MeromorphicOn.divisor h Set.univ).support := by
    simp [Function.mem_support, hdiv_h0]
  let S_f := (MeromorphicOn.divisor f Set.univ).support
  let S_h := (MeromorphicOn.divisor h Set.univ).support
  let e : {ρ : S_f | (ρ : ℂ) ≠ 0} ≃ S_h :=
    { toFun := fun ρ ↦ ⟨(ρ : ℂ), by
        rw [Function.mem_support, ← hdiv_ne (ρ : ℂ) ρ.2]
        exact ρ.1.2⟩
      invFun := fun ρ ↦ ⟨⟨(ρ : ℂ), by
        have hρ0 : (ρ : ℂ) ≠ 0 := fun h0 ↦ h0_not_supp_h (h0 ▸ ρ.2)
        rw [Function.mem_support, hdiv_ne (ρ : ℂ) hρ0]
        exact ρ.2⟩, fun h0 ↦ h0_not_supp_h (h0 ▸ ρ.2)⟩
      left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ ↦ Subtype.ext rfl }
  rw [Complex.canonicalProductGenusOne_def, Complex.canonicalProductGenusOne_def]
  have hsub_eq :
      (∏' ρ : S_f,
        Complex.weierstrassFactor 1 (z / (ρ : ℂ)) ^ (MeromorphicOn.divisor f Set.univ ρ).toNat) =
      ∏' ρ : {ρ : S_f | (ρ : ℂ) ≠ 0},
        Complex.weierstrassFactor 1 (z / ((ρ : S_f) : ℂ)) ^
          (MeromorphicOn.divisor f Set.univ (ρ : S_f)).toNat := by
    refine (tprod_subtype_eq_of_mulSupport_subset
      (s := {ρ : ↥S_f | (ρ : ℂ) ≠ 0})
      (f := fun ρ : ↥S_f ↦ Complex.weierstrassFactor 1 (z / (ρ : ℂ)) ^
        (MeromorphicOn.divisor f Set.univ ρ).toNat) fun ρ hρ ↦ ?_).symm
    rw [Function.mem_mulSupport] at hρ
    intro h0
    apply hρ
    rw [h0, div_zero, Complex.weierstrassFactor_zero, one_pow]
  rw [hsub_eq, ← e.tprod_eq]
  refine tprod_congr fun ρ ↦ ?_
  have hm_eq : (MeromorphicOn.divisor h Set.univ ((e ρ : S_h) : ℂ)).toNat =
      (MeromorphicOn.divisor f Set.univ (ρ : S_f)).toNat := by
    change (MeromorphicOn.divisor h Set.univ (ρ : ℂ)).toNat =
      (MeromorphicOn.divisor f Set.univ (ρ : ℂ)).toNat
    rw [hdiv_ne (ρ : ℂ) ρ.2]
  simp only [hm_eq]
  rfl

/-- **Genus-one Hadamard factorization of $\Delta_j^m(\lambda)$**: For
$\pi / 3 \le a_1 \le a_2 < \pi$ and any Dirac potentials $(P, Q)$, $\Delta_j^m(\lambda)$ factors
into a nonzero constant, the monomial $\lambda^{\mathrm{ord}_0(\Delta_j^m)}$, a linear
exponential factor $\exp(q_1 \lambda)$ (with vanishing quadratic coefficient $q_2 = 0$), and the
genus-one Weierstrass canonical product
`Complex.canonicalProductGenusOne (charFun P Q a₁ a₂ m j)`. -/
theorem charFun_eq_canonicalProductGenusOne_mul_exp
    {P Q : ℝ → Matrix (Fin 2) (Fin 2) ℂ} {a₁ a₂ : ℝ}
    (ha₁ : Real.pi / 3 ≤ a₁) (ha₁₂ : a₁ ≤ a₂) (ha₂pi : a₂ < Real.pi)
    (hP : IsDiracPotential a₁ P) (hQ : IsDiracPotential a₂ Q)
    (m j : Fin 2) :
    ∃ c q₁ : ℂ, c ≠ 0 ∧ ∀ lam : ℂ,
      charFun P Q a₁ a₂ m j lam =
        c * lam ^ (MeromorphicOn.divisor (charFun P Q a₁ a₂ m j) Set.univ 0).toNat *
          Complex.exp (q₁ * lam) *
          Complex.canonicalProductGenusOne (charFun P Q a₁ a₂ m j) lam := by
  let f := charFun P Q a₁ a₂ m j
  have hf_diff : Differentiable ℂ f := differentiable_charFun ha₁ ha₁₂ ha₂pi hP hQ m j
  have hf_ord : TauCeti.OrderLE f 1 := orderLE_charFun_one ha₁ ha₁₂ ha₂pi hP hQ m j
  have hf_ne : ∃ z₀ : ℂ, f z₀ ≠ 0 := by
    fin_cases j
    · obtain ⟨k, hk⟩ := exists_ne_zero_of_tendsto_div_one
        (tendsto_charFun_zero_div_neg_one_pow ha₁ ha₁₂ ha₂pi hP hQ m)
      exact ⟨((k : ℝ) + 1 / 2 : ℂ), hk⟩
    · obtain ⟨k, hk⟩ := exists_ne_zero_of_tendsto_div_one
        (tendsto_charFun_one_div_neg_neg_one_pow ha₁ ha₁₂ ha₂pi hP hQ m)
      exact ⟨(k : ℝ), hk⟩
  obtain ⟨h, hh_diff, hh0, hprod⟩ := exists_factor_pow_zero_mul_ne_zero hf_diff hf_ne
  let h' : ℂ → ℂ := fun lam ↦ h lam / h 0
  have hh'_diff : Differentiable ℂ h' := hh_diff.div_const (h 0)
  have hh'0 : h' 0 = 1 := div_self hh0
  have hh_ord1 : TauCeti.OrderLE h 1 := by
    have hO : h =O[Bornology.cobounded ℂ] f := by
      refine Asymptotics.IsBigO.of_bound 1 ?_
      have hev : ∀ᶠ z : ℂ in Bornology.cobounded ℂ, 1 ≤ ‖z‖ :=
        Filter.hasBasis_cobounded_norm.eventually_iff.mpr ⟨1, trivial, fun _ hz ↦ hz⟩
      filter_upwards [hev] with z hz
      rw [one_mul, hprod z, norm_mul, norm_pow]
      exact le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ hz)
    exact hO.orderLE hf_ord
  have hh'_ord1 : TauCeti.OrderLE h' 1 := by
    have heq : h' = fun lam ↦ (h 0)⁻¹ * h lam := by
      ext lam; simp [h', div_eq_mul_inv, mul_comm]
    rw [heq]
    exact hh_ord1.const_mul (h 0)⁻¹
  obtain ⟨q₁, q₂, hfac⟩ := Complex.exists_hadamard_factorization_orderTwo hh'_diff hh'0
    (hh'_ord1.mono (by norm_num))
    (zeroConvergenceExponent_lt_two_of_orderLE_three_halves hh'_diff (by simp [hh'0])
      (hh'_ord1.mono (by norm_num)))
  have hq2 : q₂ = 0 :=
    eq_zero_of_orderLE_one_canonicalProductGenusOne_fac hh'_diff hh'0 hh'_ord1 hfac
  have hcan_eq : Complex.canonicalProductGenusOne f = Complex.canonicalProductGenusOne h' := by
    ext lam
    rw [canonicalProductGenusOne_eq_of_pow_mul hf_diff hh_diff hh0 hprod lam,
      Complex.canonicalProductGenusOne_def, Complex.canonicalProductGenusOne_def]
    have hdiv_h' : MeromorphicOn.divisor h' Set.univ = MeromorphicOn.divisor h Set.univ := by
      ext w; exact divisor_div_const_eq hh_diff hh0 w
    rw [hdiv_h']
  refine ⟨h 0, q₁, hh0, fun lam ↦ ?_⟩
  have hlam : h lam = h 0 * h' lam := by simp [h', mul_div_cancel₀ _ hh0]
  calc f lam
      = lam ^ (MeromorphicOn.divisor f Set.univ 0).toNat * h lam := hprod lam
    _ = lam ^ (MeromorphicOn.divisor f Set.univ 0).toNat *
          (h 0 * (Complex.exp (q₁ * lam) *
            Complex.canonicalProductGenusOne h' lam)) := by
          rw [hlam, hfac lam, hq2, zero_mul, zero_add]
    _ = h 0 * lam ^ (MeromorphicOn.divisor f Set.univ 0).toNat *
          Complex.exp (q₁ * lam) *
          Complex.canonicalProductGenusOne f lam := by rw [hcan_eq]; ring

/-- When $\Delta_j^m(0) \ne 0$, the genus-one Hadamard factorization simplifies to
$\Delta_j^m(\lambda) = \Delta_j^m(0) \exp(q_1 \lambda) \prod_\rho E_1(\lambda/\rho)^{m_\rho}$. -/
theorem charFun_eq_canonicalProductGenusOne_mul_exp_of_eval_zero_ne_zero
    {P Q : ℝ → Matrix (Fin 2) (Fin 2) ℂ} {a₁ a₂ : ℝ}
    (ha₁ : Real.pi / 3 ≤ a₁) (ha₁₂ : a₁ ≤ a₂) (ha₂pi : a₂ < Real.pi)
    (hP : IsDiracPotential a₁ P) (hQ : IsDiracPotential a₂ Q)
    (m j : Fin 2) (hf0 : charFun P Q a₁ a₂ m j 0 ≠ 0) :
    ∃ q₁ : ℂ, ∀ lam : ℂ,
      charFun P Q a₁ a₂ m j lam =
        charFun P Q a₁ a₂ m j 0 * Complex.exp (q₁ * lam) *
          Complex.canonicalProductGenusOne (charFun P Q a₁ a₂ m j) lam := by
  obtain ⟨c, q₁, _, hfac⟩ :=
    charFun_eq_canonicalProductGenusOne_mul_exp ha₁ ha₁₂ ha₂pi hP hQ m j
  have hord0 : (MeromorphicOn.divisor (charFun P Q a₁ a₂ m j) Set.univ 0).toNat = 0 := by
    have hf_diff := differentiable_charFun ha₁ ha₁₂ ha₂pi hP hQ m j
    have han : AnalyticOnNhd ℂ (charFun P Q a₁ a₂ m j) Set.univ := fun z _ ↦ hf_diff.analyticAt z
    rw [MeromorphicOn.divisor_eq_analyticOrderNatAt han.meromorphicOn (hf_diff.analyticAt 0)
        (Set.mem_univ 0),
      Int.toNat_natCast, analyticOrderNatAt,
      (hf_diff.analyticAt 0).analyticOrderAt_eq_zero.mpr hf0]
    simp
  have hc : c = charFun P Q a₁ a₂ m j 0 := by
    have h0 := hfac 0
    simpa [hord0] using h0.symm
  refine ⟨q₁, fun lam ↦ ?_⟩
  simpa [hord0, hc] using hfac lam

private lemma charFun_eq_zero_of_mem_divisor_spec {f : ℂ → ℂ} {lamSeq : ℤ → ℂ}
    (hf_diff : Differentiable ℂ f) (_hf_ne : ∃ z₀ : ℂ, f z₀ ≠ 0)
    (hspec : ∀ z : ℂ, ∃ s : Finset ℤ,
      (∀ n : ℤ, n ∈ s ↔ lamSeq n = z) ∧
      MeromorphicOn.divisor f Set.univ z = (s.card : ℤ))
    (n : ℤ) : f (lamSeq n) = 0 := by
  obtain ⟨s, hs, hdiv⟩ := hspec (lamSeq n)
  have hpos : 0 < s.card := Finset.card_pos.mpr ⟨n, (hs n).mpr rfl⟩
  have han : AnalyticOnNhd ℂ f Set.univ := fun z _ ↦ hf_diff.analyticAt z
  have hord_pos : 0 < analyticOrderNatAt f (lamSeq n) := by
    have heq := MeromorphicOn.divisor_eq_analyticOrderNatAt han.meromorphicOn
      (hf_diff.analyticAt (lamSeq n)) (Set.mem_univ (lamSeq n))
    rw [hdiv] at heq
    have heq' : s.card = analyticOrderNatAt f (lamSeq n) := Int.ofNat.inj heq
    omega
  by_contra hne
  rw [analyticOrderNatAt,
    (hf_diff.analyticAt (lamSeq n)).analyticOrderAt_eq_zero.mpr hne] at hord_pos
  simp at hord_pos

private lemma sin_mul_pi_ne_zero_of_im_ne_zero {z : ℂ} (hz : z.im ≠ 0) :
    Complex.sin (z * Real.pi) ≠ 0 := by
  intro h0
  obtain ⟨k, hk⟩ := Complex.sin_eq_zero_iff.mp h0
  have him : z.im * Real.pi = 0 := by
    have h := congrArg Complex.im hk
    simpa [Complex.mul_im] using h
  exact hz ((mul_eq_zero.mp him).resolve_right Real.pi_ne_zero)

private lemma cos_mul_pi_ne_zero_of_im_ne_zero {z : ℂ} (hz : z.im ≠ 0) :
    Complex.cos (z * Real.pi) ≠ 0 := by
  intro h0
  obtain ⟨k, hk⟩ := Complex.cos_eq_zero_iff.mp h0
  have him : z.im * Real.pi = 0 := by
    have h := congrArg Complex.im hk
    simpa [Complex.mul_im] using h
  exact hz ((mul_eq_zero.mp him).resolve_right Real.pi_ne_zero)

private lemma tendsto_normProdFactor_zero_div_sin_along_ray
    {lamSeq : ℤ → ℂ}
    (hdiff_sq : Summable fun n : {n : ℤ // n ≠ 0} ↦ ‖lamSeq n.1 - (n.1 : ℂ)‖ ^ 2)
    {d : ℂ} (hd : |d.im| = 1) :
    Filter.Tendsto
      (fun y : ℝ ↦
        (-(Real.pi : ℂ) * (lamSeq 0 - d * y) *
          ∏' n : {n : ℤ // n ≠ 0},
            normProdFactor (fun n ↦ lamSeq n.1) (fun n ↦ (n.1 : ℝ)) n (d * y)) /
          Complex.sin ((d * y) * Real.pi))
      Filter.atTop (nhds 1) := by
  let c₀ : {n : ℤ // n ≠ 0} → ℝ := fun n ↦ (n.1 : ℝ)
  have hc₀ : ∀ n : {n : ℤ // n ≠ 0}, c₀ n ≠ 0 := fun n ↦ Int.cast_ne_zero.mpr n.2
  let varkappa : {n : ℤ // n ≠ 0} → ℂ := fun n ↦ lamSeq n.1 - (n.1 : ℂ)
  have hray := tendsto_sum_norm_div_sub_ray c₀ Subtype.val Subtype.coe_injective 0
    le_rfl zero_le_one (fun n ↦ by simp [c₀]) hdiff_sq hd
  let a : ℝ → {n : ℤ // n ≠ 0} → ℂ := fun y n ↦
    if 1 ≤ y then varkappa n / ((c₀ n : ℂ) - d * y) else 0
  have ha_sum : ∀ y : ℝ, Summable (fun n : {n : ℤ // n ≠ 0} ↦ ‖a y n‖) := by
    intro y
    by_cases hy : 1 ≤ y
    · simpa [a, hy, varkappa, c₀] using hray.1 y hy
    · simp [a, hy]
  have ht_sum : Filter.Tendsto (fun y : ℝ ↦ ∑' n : {n : ℤ // n ≠ 0}, ‖a y n‖)
      Filter.atTop (nhds 0) := by
    refine hray.2.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with y hy
    simp [a, hy, varkappa, c₀]
  have ht_prod : Filter.Tendsto (fun y : ℝ ↦ ∏' n : {n : ℤ // n ≠ 0}, (1 + a y n))
      Filter.atTop (nhds 1) :=
    tendsto_tprod_one_add_of_summable_norm a ha_sum ht_sum
  have ht_pref : Filter.Tendsto (fun y : ℝ ↦ 1 - lamSeq 0 / (d * (y : ℂ)))
      Filter.atTop (nhds 1) := by
    have hd_ne : d ≠ 0 := by intro h; simp [h] at hd
    have hnorm : Filter.Tendsto (fun y : ℝ ↦ ‖d * (y : ℂ)‖) Filter.atTop Filter.atTop := by
      have hd_pos : 0 < ‖d‖ := norm_pos_iff.mpr hd_ne
      have hmul := Filter.Tendsto.const_mul_atTop hd_pos Filter.tendsto_id
      refine hmul.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with y hy
      simp [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hy]
    have hdiv0 : Filter.Tendsto (fun y : ℝ ↦ lamSeq 0 / (d * (y : ℂ))) Filter.atTop (nhds 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      simpa [norm_div] using tendsto_const_nhds.div_atTop hnorm
    simpa using tendsto_const_nhds.sub hdiv0
  have ht_mul := ht_pref.mul ht_prod
  rw [mul_one] at ht_mul
  refine ht_mul.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with y hy
  have hy_pos : 0 < y := by linarith
  have him : (d * (y : ℂ)).im ≠ 0 := by
    have : |(d * (y : ℂ)).im| = y := by
      simp [abs_mul, hd, abs_of_pos hy_pos]
    intro h0; rw [h0, abs_zero] at this; linarith
  have hlam_ne : (0 : ℂ) - d * y ≠ 0 := by
    intro h0; apply him
    have h := congrArg Complex.im h0
    simp only [zero_sub, Complex.neg_im, Complex.zero_im, neg_eq_zero] at h
    exact h
  have hz_all : ∀ n : {n : ℤ // n ≠ 0}, (c₀ n : ℂ) - d * y ≠ 0 := by
    intro n h0; apply him
    have h := congrArg Complex.im h0
    simp only [c₀, Complex.sub_im, Complex.ofReal_im, zero_sub] at h
    exact neg_eq_zero.mp h
  have hsin_ne : Complex.sin ((d * (y : ℂ)) * Real.pi) ≠ 0 :=
    sin_mul_pi_ne_zero_of_im_ne_zero him
  have hsin_eq := sin_mul_pi_eq_tprod (d * y)
  have hc0_cast : (fun n : {n : ℤ // n ≠ 0} ↦ (c₀ n : ℂ)) = fun n ↦ (n.1 : ℂ) := by
    ext n; simp [c₀]
  have hprod_ne : (∏' n : {n : ℤ // n ≠ 0},
      normProdFactor (fun n ↦ (c₀ n : ℂ)) c₀ n (d * y)) ≠ 0 := by
    intro h0; apply hsin_ne
    rw [hsin_eq, ← hc0_cast]
    dsimp only [c₀] at h0 ⊢
    rw [h0, mul_zero]
  have hdiv_tprod := tprod_normProdFactor_div_eq (fun n : {n : ℤ // n ≠ 0} ↦ lamSeq n.1)
    c₀ hc₀ summable_inv_sq_int_ne_zero hdiff_sq hz_all hprod_ne
  have hlam0_ne : d * (y : ℂ) ≠ 0 := fun h0 ↦ hlam_ne (by simp [h0])
  have hpref : (-(Real.pi : ℂ) * (lamSeq 0 - d * y)) / (-(Real.pi : ℂ) * (0 - d * y)) =
      1 - lamSeq 0 / (d * (y : ℂ)) := by
    have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    rw [mul_div_mul_left _ _ (neg_ne_zero.mpr hpi_ne), zero_sub, div_neg, sub_div,
      div_self hlam0_ne]
    ring
  calc (1 - lamSeq 0 / (d * (y : ℂ))) * ∏' n : {n : ℤ // n ≠ 0}, (1 + a y n)
      = ((-(Real.pi : ℂ) * (lamSeq 0 - d * y)) / (-(Real.pi : ℂ) * (0 - d * y))) *
          ((∏' n : {n : ℤ // n ≠ 0},
              normProdFactor (fun n ↦ lamSeq n.1) c₀ n (d * y)) /
            ∏' n : {n : ℤ // n ≠ 0}, normProdFactor (fun n ↦ (c₀ n : ℂ)) c₀ n (d * y)) := by
          rw [hpref, hdiv_tprod]
          congr 1
          exact tprod_congr fun n ↦ by simp [a, hy, varkappa, c₀]
    _ = (-(Real.pi : ℂ) * (lamSeq 0 - d * y) *
          ∏' n : {n : ℤ // n ≠ 0},
            normProdFactor (fun n ↦ lamSeq n.1) c₀ n (d * y)) /
          Complex.sin ((d * y) * Real.pi) := by
          rw [hsin_eq, ← hc0_cast]
          dsimp only [c₀]
          ring

private lemma tendsto_normProdFactor_one_div_neg_cos_along_ray
    {lamSeq : ℤ → ℂ}
    (hdiff_sq : Summable fun n : ℤ ↦ ‖lamSeq n - ((n : ℂ) - 1 / 2)‖ ^ 2)
    {d : ℂ} (hd : |d.im| = 1) :
    Filter.Tendsto
      (fun y : ℝ ↦
        (-∏' n : ℤ,
            normProdFactor lamSeq (fun n : ℤ ↦ (n : ℝ) - 1 / 2) n (d * y)) /
          (-Complex.cos ((d * y) * Real.pi)))
      Filter.atTop (nhds 1) := by
  let c₁ : ℤ → ℝ := fun n ↦ (n : ℝ) - 1 / 2
  have hc₁ : ∀ n : ℤ, c₁ n ≠ 0 := by
    intro n h0
    dsimp [c₁] at h0
    have : (2 * n - 1 : ℤ) = 0 := by exact_mod_cast (by linarith : 2 * (n : ℝ) - 1 = 0)
    omega
  let varkappa : ℤ → ℂ := fun n ↦ lamSeq n - ((n : ℂ) - 1 / 2)
  have hray := tendsto_sum_norm_div_sub_ray c₁ id Function.injective_id (1 / 2)
    (by norm_num) (by norm_num) (fun n ↦ by simp [c₁]) hdiff_sq hd
  let a : ℝ → ℤ → ℂ := fun y n ↦
    if 1 ≤ y then varkappa n / ((c₁ n : ℂ) - d * y) else 0
  have ha_sum : ∀ y : ℝ, Summable (fun n : ℤ ↦ ‖a y n‖) := by
    intro y
    by_cases hy : 1 ≤ y
    · simpa [a, hy, varkappa, c₁] using hray.1 y hy
    · simp [a, hy]
  have ht_sum : Filter.Tendsto (fun y : ℝ ↦ ∑' n : ℤ, ‖a y n‖) Filter.atTop (nhds 0) := by
    refine hray.2.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with y hy
    simp [a, hy, varkappa, c₁]
  have ht_prod : Filter.Tendsto (fun y : ℝ ↦ ∏' n : ℤ, (1 + a y n)) Filter.atTop (nhds 1) :=
    tendsto_tprod_one_add_of_summable_norm a ha_sum ht_sum
  refine ht_prod.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with y hy
  have hy_pos : 0 < y := by linarith
  have him : (d * (y : ℂ)).im ≠ 0 := by
    have : |(d * (y : ℂ)).im| = y := by
      simp [abs_mul, hd, abs_of_pos hy_pos]
    intro h0; rw [h0, abs_zero] at this; linarith
  have hz_all : ∀ n : ℤ, (c₁ n : ℂ) - d * y ≠ 0 := by
    intro n h0; apply him
    have h := congrArg Complex.im h0
    simp only [c₁, Complex.sub_im, Complex.ofReal_im, zero_sub] at h
    exact neg_eq_zero.mp h
  have hcos_ne : Complex.cos ((d * (y : ℂ)) * Real.pi) ≠ 0 :=
    cos_mul_pi_ne_zero_of_im_ne_zero him
  have hcos_eq := cos_mul_pi_eq_tprod (d * y)
  have hc1_cast : (fun n : ℤ ↦ (c₁ n : ℂ)) = (fun n : ℤ ↦ ((n : ℂ) - 1 / 2)) := by
    ext n; simp [c₁]
  have hprod_ne : (∏' n : ℤ, normProdFactor (fun n : ℤ ↦ (c₁ n : ℂ)) c₁ n (d * y)) ≠ 0 := by
    intro h0; apply hcos_ne; rw [hcos_eq, ← hc1_cast]; exact h0
  have hdiv_tprod := tprod_normProdFactor_div_eq lamSeq c₁ hc₁ summable_inv_sq_int_sub_half
    (by simpa [c₁] using hdiff_sq) hz_all hprod_ne
  rw [hcos_eq, neg_div_neg_eq, ← hc1_cast]
  refine (tprod_congr fun n ↦ ?_).trans hdiv_tprod.symm
  simp [a, hy, varkappa, c₁]

/-- **Lemma 3.1 (explicit normalized infinite-product representation of $\Delta_1^m(\lambda)$)**:
For $\pi / 3 \le a_1 \le a_2 < \pi$ and any Dirac potentials $(P, Q)$, if
$(\lambda_{n,1}^m)_{n \in \mathbb{Z}}$ enumerates all zeros of $\Delta_1^m$ with exact
multiplicity and satisfies $\lambda_{n,1}^m - n \to 0$ as $|n| \to \infty$, then the normalized
Weierstrass product over $n \in \mathbb{Z} \setminus \{0\}$ converges unconditionally on
$\mathbb{C}$ and equals
$$\Delta_1^m(\lambda) = -\pi (\lambda_{0,1}^m - \lambda)
  \prod_{n \in \mathbb{Z} \setminus \{0\}} \frac{\lambda_{n,1}^m - \lambda}{n} e^{\lambda / n}$$
(correcting the missing overall minus sign in Lemma 3.1, line 313 of `DiracTwoDelays.tex`). -/
theorem charFun_zero_eq_neg_pi_mul_tprod
    {P Q : ℝ → Matrix (Fin 2) (Fin 2) ℂ} {a₁ a₂ : ℝ}
    (ha₁ : Real.pi / 3 ≤ a₁) (ha₁₂ : a₁ ≤ a₂) (ha₂pi : a₂ < Real.pi)
    (hP : IsDiracPotential a₁ P) (hQ : IsDiracPotential a₂ Q) (m : Fin 2)
    {lamSeq : ℤ → ℂ}
    (hspec : ∀ z : ℂ, ∃ s : Finset ℤ,
      (∀ n : ℤ, n ∈ s ↔ lamSeq n = z) ∧
      MeromorphicOn.divisor (charFun P Q a₁ a₂ m 0) Set.univ z = (s.card : ℤ))
    (hlim : Filter.Tendsto (fun n : ℤ ↦ lamSeq n - (n : ℂ)) (Filter.cocompact ℤ) (nhds 0)) :
    (∀ lam : ℂ, Multipliable fun n : {n : ℤ // n ≠ 0} ↦
      ((lamSeq n.1 - lam) / (n.1 : ℂ)) * Complex.exp (lam / (n.1 : ℂ))) ∧
    ∀ lam : ℂ, charFun P Q a₁ a₂ m 0 lam =
      -(Real.pi : ℂ) * (lamSeq 0 - lam) *
        ∏' n : {n : ℤ // n ≠ 0},
          ((lamSeq n.1 - lam) / (n.1 : ℂ)) * Complex.exp (lam / (n.1 : ℂ)) := by
  let f := charFun P Q a₁ a₂ m 0
  have hf_diff : Differentiable ℂ f := differentiable_charFun ha₁ ha₁₂ ha₂pi hP hQ m 0
  have hf_ord : TauCeti.OrderLE f 1 := orderLE_charFun_one ha₁ ha₁₂ ha₂pi hP hQ m 0
  have hf_ne : ∃ z₀ : ℂ, f z₀ ≠ 0 := by
    obtain ⟨k, hk⟩ := exists_ne_zero_of_tendsto_div_one
      (tendsto_charFun_zero_div_neg_one_pow ha₁ ha₁₂ ha₂pi hP hQ m)
    exact ⟨((k : ℝ) + 1 / 2 : ℂ), hk⟩
  have hzero_lam : ∀ n : ℤ, f (lamSeq n) = 0 :=
    charFun_eq_zero_of_mem_divisor_spec hf_diff hf_ne hspec
  have hdiff_all : Summable (fun n : ℤ ↦ ‖lamSeq n - (n : ℂ)‖ ^ 2) := by
    have h := summable_sq_eigenvalue_remainder ha₁ ha₁₂ ha₂pi hP hQ m 0
      (Filter.Eventually.of_forall hzero_lam) (by simpa using hlim)
    simpa using h
  let lam₀ : {n : ℤ // n ≠ 0} → ℂ := fun n ↦ lamSeq n.1
  let c₀ : {n : ℤ // n ≠ 0} → ℝ := fun n ↦ (n.1 : ℝ)
  have hc₀ : ∀ n : {n : ℤ // n ≠ 0}, c₀ n ≠ 0 := fun n ↦ Int.cast_ne_zero.mpr n.2
  have hc0_cast : (fun n : {n : ℤ // n ≠ 0} ↦ (c₀ n : ℂ)) = fun n ↦ (n.1 : ℂ) := by
    ext n; simp [c₀]
  have hdiff_sq : Summable (fun n : {n : ℤ // n ≠ 0} ↦ ‖lam₀ n - (c₀ n : ℂ)‖ ^ 2) := by
    simp only [lam₀, c₀, Complex.ofReal_intCast]
    exact hdiff_all.subtype (· ≠ 0)
  have hmult : ∀ lam : ℂ, Multipliable fun n : {n : ℤ // n ≠ 0} ↦
      ((lamSeq n.1 - lam) / (n.1 : ℂ)) * Complex.exp (lam / (n.1 : ℂ)) := fun lam ↦ by
    simpa [normProdFactor_def, lam₀, c₀] using
      multipliable_normProdFactor lam₀ c₀ hc₀ summable_inv_sq_int_ne_zero hdiff_sq lam
  refine ⟨hmult, ?_⟩
  let P₀ : ℂ → ℂ := fun lam ↦
    ∏' n : {n : ℤ // n ≠ 0}, normProdFactor lam₀ c₀ n lam
  let P_prod : ℂ → ℂ := fun lam ↦ -(Real.pi : ℂ) * (lamSeq 0 - lam) * P₀ lam
  have hP₀_diff : Differentiable ℂ P₀ :=
    differentiable_tprod_normProdFactor lam₀ c₀ hc₀ summable_inv_sq_int_ne_zero hdiff_sq
  have hP_diff : Differentiable ℂ P_prod := by fun_prop
  have hP_ord : TauCeti.OrderLE P_prod (3 / 2 : ℝ) := by
    have hlin : TauCeti.OrderLE (fun lam : ℂ ↦ -(Real.pi : ℂ) * (lamSeq 0 - lam)) (3 / 2 : ℝ) :=
      ((orderLE_const_sub_id (lamSeq 0)).mono (by norm_num : (0 : ℝ) ≤ 3 / 2)).const_mul
        (-(Real.pi : ℂ))
    have hP₀_ord : TauCeti.OrderLE P₀ (3 / 2 : ℝ) :=
      orderLE_tprod_normProdFactor lam₀ c₀ hc₀
        summable_inv_sq_int_ne_zero summable_inv_rpow_int_ne_zero hdiff_sq
    exact hlin.mul hP₀_ord
  have hc0_pt : ∀ n : {n : ℤ // n ≠ 0}, (c₀ n : ℂ) = (n.1 : ℂ) := fun n ↦ congrFun hc0_cast n
  have hdiff_sub : Summable fun n : {n : ℤ // n ≠ 0} ↦ ‖lamSeq n.1 - (n.1 : ℂ)‖ ^ 2 := by
    refine hdiff_sq.congr fun n ↦ ?_
    dsimp only [lam₀]
    rw [hc0_pt n]
  have hP_pos : Filter.Tendsto
      (fun y : ℝ ↦ P_prod (Complex.I * y) / Complex.sin ((Complex.I * y) * Real.pi))
      Filter.atTop (nhds 1) := by
    dsimp only [P_prod, P₀, lam₀, c₀]
    exact tendsto_normProdFactor_zero_div_sin_along_ray hdiff_sub (by simp)
  have hP_neg : Filter.Tendsto
      (fun y : ℝ ↦ P_prod (-Complex.I * y) / Complex.sin ((-Complex.I * y) * Real.pi))
      Filter.atTop (nhds 1) := by
    dsimp only [P_prod, P₀, lam₀, c₀]
    exact tendsto_normProdFactor_zero_div_sin_along_ray hdiff_sub (by simp)
  have hP_diag : Filter.Tendsto
      (fun y : ℝ ↦ P_prod ((1 + Complex.I) * y) / Complex.sin (((1 + Complex.I) * y) * Real.pi))
      Filter.atTop (nhds 1) := by
    dsimp only [P_prod, P₀, lam₀, c₀]
    exact tendsto_normProdFactor_zero_div_sin_along_ray hdiff_sub (by simp)
  have hdiv_eq : MeromorphicOn.divisor f Set.univ = MeromorphicOn.divisor P_prod Set.univ := by
    classical
    ext w
    obtain ⟨s, hs, hdiv_f⟩ := hspec w
    let s₀ : Finset {n : ℤ // n ≠ 0} := s.subtype (· ≠ 0)
    have hs₀ : ∀ n : {n : ℤ // n ≠ 0}, n ∈ s₀ ↔ lam₀ n = w := fun n ↦ by
      simp only [s₀, lam₀, Finset.mem_subtype, hs]
    have hord_P₀ : analyticOrderNatAt P₀ w = s₀.card :=
      analyticOrderNatAt_tprod_normProdFactor lam₀ c₀ hc₀
        summable_inv_sq_int_ne_zero hdiff_sq w s₀ hs₀
    have han_P : AnalyticOnNhd ℂ P_prod Set.univ := fun z _ ↦ hP_diff.analyticAt z
    have hlin_an : AnalyticAt ℂ (fun lam : ℂ ↦ -(Real.pi : ℂ) * (lamSeq 0 - lam)) w := by
      fun_prop
    have hord_prod : analyticOrderAt P_prod w =
        analyticOrderAt (fun lam : ℂ ↦ -(Real.pi : ℂ) * (lamSeq 0 - lam)) w +
          analyticOrderAt P₀ w := by
      have hfn : P_prod = (fun lam : ℂ ↦ -(Real.pi : ℂ) * (lamSeq 0 - lam)) * P₀ := rfl
      rw [hfn, analyticOrderAt_mul hlin_an (hP₀_diff.analyticAt w)]
    have hord_nat : analyticOrderNatAt P_prod w = s.card := by
      have hcard_filter : s₀.card = (s.erase 0).card := by
        rw [Finset.card_subtype, Finset.filter_ne']
      by_cases h0 : lamSeq 0 = w
      · have h0s : (0 : ℤ) ∈ s := (hs 0).mpr h0
        have hlin_ord :
            analyticOrderAt (fun lam : ℂ ↦ -(Real.pi : ℂ) * (lamSeq 0 - lam)) w = 1 := by
          have hd : deriv (fun lam : ℂ ↦ -(Real.pi : ℂ) * (lamSeq 0 - lam)) w ≠ 0 := by
            have hderiv : HasDerivAt (fun lam : ℂ ↦ -(Real.pi : ℂ) * (lamSeq 0 - lam))
                (Real.pi : ℂ) w := by
              have h1 := ((hasDerivAt_id w).const_sub (lamSeq 0)).const_mul (-(Real.pi : ℂ))
              simpa using h1
            rw [hderiv.deriv]
            exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
          have hsub0 : (-(Real.pi : ℂ) * (lamSeq 0 - w)) = 0 := by simp [h0]
          have hcomp := analyticOrderAt_comp_of_deriv_ne_zero (f := id)
            (g := fun lam : ℂ ↦ -(Real.pi : ℂ) * (lamSeq 0 - lam)) hlin_an hd
          simpa [hsub0] using hcomp
        have hP₀_ne_top : analyticOrderAt P₀ w ≠ ⊤ := by
          obtain ⟨y, hy⟩ := exists_ne_zero_of_tendsto_div_one hP_pos
          have hP₀_ne : P₀ (Complex.I * y) ≠ 0 := right_ne_zero_of_mul hy
          have han_P₀ : AnalyticOnNhd ℂ P₀ Set.univ := fun z _ ↦ hP₀_diff.analyticAt z
          have hm := han_P₀.meromorphicOrderAt_ne_top_of_exists_ne_zero isConnected_univ
            ⟨Complex.I * y, Set.mem_univ _, hP₀_ne⟩ (Set.mem_univ w)
          rw [(hP₀_diff.analyticAt w).meromorphicOrderAt_eq] at hm
          exact fun htop ↦ hm (by simp [htop])
        have hP₀_enat : analyticOrderAt P₀ w = (s₀.card : ℕ∞) := by
          rw [← hord_P₀, analyticOrderNatAt, ENat.natCast_toNat hP₀_ne_top]
        rw [analyticOrderNatAt, hord_prod, hlin_ord, hP₀_enat,
          show (1 : ℕ∞) + (s₀.card : ℕ∞) = ((1 + s₀.card : ℕ) : ℕ∞) by norm_cast,
          ENat.toNat_natCast, add_comm, hcard_filter, Finset.card_erase_add_one h0s]
      · have h0s : (0 : ℤ) ∉ s := fun hmem ↦ h0 ((hs 0).mp hmem)
        have hlin_ord : analyticOrderAt (fun lam : ℂ ↦ -(Real.pi : ℂ) * (lamSeq 0 - lam)) w = 0 :=
          hlin_an.analyticOrderAt_eq_zero.mpr
            (mul_ne_zero (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
              (sub_ne_zero.mpr h0))
        rw [analyticOrderNatAt, hord_prod, hlin_ord, zero_add]
        change analyticOrderNatAt P₀ w = s.card
        rw [hord_P₀, hcard_filter, Finset.erase_eq_of_notMem h0s]
    rw [hdiv_f, MeromorphicOn.divisor_eq_analyticOrderNatAt han_P.meromorphicOn
        (hP_diff.analyticAt w) (Set.mem_univ w), hord_nat]
  obtain ⟨hK, hG⟩ := integrableOn_kernelK_and_kernelG_half ha₁ ha₁₂ hP hQ m
  have hchar_eq : f = fun lam ↦ charIntegral1 (kernelK P Q a₁ a₂ m) (kernelG P Q a₁ a₂ m) (a₁ / 2)
      lam := by
    ext lam; exact charFun_zero_eq_charIntegral1 ha₁ ha₁₂ ha₂pi hP hQ m lam
  have hseq_P : Filter.Tendsto (fun k : ℕ ↦ P_prod ((k : ℝ) + 1 / 2 : ℂ) / (-1 : ℂ) ^ k)
      Filter.atTop (nhds 1) := by
    let varkappa : {n : ℤ // n ≠ 0} → ℂ := fun n ↦ lam₀ n - (c₀ n : ℂ)
    have hreal_t := tendsto_sum_norm_div_sub_real c₀ Subtype.val Subtype.coe_injective (1 / 2)
      (fun _ ↦ rfl) (varkappa := varkappa) hdiff_sq
    let a : ℕ → {n : ℤ // n ≠ 0} → ℂ := fun k n ↦
      varkappa n / ((c₀ n : ℂ) - ((k : ℝ) + (1 / 2 : ℝ)))
    have ht_prod : Filter.Tendsto (fun k : ℕ ↦ ∏' n : {n : ℤ // n ≠ 0}, (1 + a k n))
        Filter.atTop (nhds 1) := tendsto_tprod_one_add_of_summable_norm a hreal_t.1 hreal_t.2
    have ht_pref : Filter.Tendsto (fun k : ℕ ↦ 1 - lamSeq 0 / ((k : ℝ) + 1 / 2 : ℂ))
        Filter.atTop (nhds 1) := by
      have hnorm : Filter.Tendsto (fun k : ℕ ↦ ‖((k : ℝ) + 1 / 2 : ℂ)‖)
          Filter.atTop Filter.atTop := by
        refine (Filter.tendsto_atTop_add_const_right _ (1 / 2 : ℝ)
          tendsto_natCast_atTop_atTop).congr fun k ↦ ?_
        rw [show ((k : ℝ) + 1 / 2 : ℂ) = (((k : ℝ) + 1 / 2 : ℝ) : ℂ) by norm_num,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      have hdiv0 : Filter.Tendsto (fun k : ℕ ↦ lamSeq 0 / ((k : ℝ) + 1 / 2 : ℂ))
          Filter.atTop (nhds 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        simpa [norm_div] using tendsto_const_nhds.div_atTop hnorm
      simpa using tendsto_const_nhds.sub hdiv0
    have ht_mul := ht_pref.mul ht_prod
    rw [mul_one] at ht_mul
    refine ht_mul.congr fun k ↦ ?_
    have hlam_ne : ((k : ℝ) + 1 / 2 : ℂ) ≠ 0 := by
      intro h0
      have hre := congrArg Complex.re h0
      simp only [Complex.add_re, Complex.ofReal_re, Complex.one_re, Complex.div_ofNat_re,
        Complex.zero_re] at hre
      linarith
    have hz_all : ∀ n : {n : ℤ // n ≠ 0}, (c₀ n : ℂ) - ((k : ℝ) + 1 / 2 : ℂ) ≠ 0 := by
      intro n h0
      have hre := congrArg Complex.re h0
      simp only [c₀, Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.one_re,
        Complex.div_ofNat_re, Complex.zero_re] at hre
      have h2 : (2 * n.1 : ℤ) = 2 * k + 1 := by
        exact_mod_cast (by linarith : (2 * (n.1 : ℝ)) = 2 * k + 1)
      omega
    have hsin_k : Complex.sin (((k : ℝ) + 1 / 2 : ℂ) * Real.pi) = (-1 : ℂ) ^ k := by
      simpa using sin_nat_add_half_mul_pi k
    have hsin_ne : Complex.sin (((k : ℝ) + 1 / 2 : ℂ) * Real.pi) ≠ 0 := by
      rw [hsin_k]; exact pow_ne_zero k (by norm_num)
    have hsin_eq := sin_mul_pi_eq_tprod ((k : ℝ) + 1 / 2 : ℂ)
    have hprod_ne : (∏' n : {n : ℤ // n ≠ 0},
        normProdFactor (fun n ↦ (c₀ n : ℂ)) c₀ n ((k : ℝ) + 1 / 2 : ℂ)) ≠ 0 := by
      intro h0; apply hsin_ne; rw [hsin_eq, ← hc0_cast]
      dsimp only [c₀] at h0 ⊢; rw [h0, mul_zero]
    have hdiv_tprod := tprod_normProdFactor_div_eq lam₀ c₀ hc₀ summable_inv_sq_int_ne_zero
      hdiff_sq hz_all hprod_ne
    have hpref : (-(Real.pi : ℂ) * (lamSeq 0 - ((k : ℝ) + 1 / 2 : ℂ))) /
        (-(Real.pi : ℂ) * (0 - ((k : ℝ) + 1 / 2 : ℂ))) =
        1 - lamSeq 0 / ((k : ℝ) + 1 / 2 : ℂ) := by
      have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      rw [mul_div_mul_left _ _ (neg_ne_zero.mpr hpi_ne), zero_sub, div_neg, sub_div,
        div_self hlam_ne]
      ring
    have hD : (∏' n : {n : ℤ // n ≠ 0},
          normProdFactor (fun n ↦ (c₀ n : ℂ)) c₀ n ((k : ℝ) + 1 / 2 : ℂ)) =
        ∏' n : {n : ℤ // n ≠ 0},
          normProdFactor (fun n ↦ (n.1 : ℂ)) (fun n ↦ (n.1 : ℝ)) n ((k : ℝ) + 1 / 2 : ℂ) :=
      tprod_congr fun n ↦ by simp only [c₀, Complex.ofReal_intCast]
    have hnum : -(Real.pi : ℂ) * (lamSeq 0 - ((k : ℝ) + 1 / 2 : ℂ)) *
        (∏' n : {n : ℤ // n ≠ 0}, normProdFactor lam₀ c₀ n ((k : ℝ) + 1 / 2 : ℂ)) =
        P_prod ((k : ℝ) + 1 / 2 : ℂ) := rfl
    have hden : -(Real.pi : ℂ) * (0 - ((k : ℝ) + 1 / 2 : ℂ)) *
        (∏' n : {n : ℤ // n ≠ 0},
          normProdFactor (fun n ↦ (c₀ n : ℂ)) c₀ n ((k : ℝ) + 1 / 2 : ℂ)) =
        (-1 : ℂ) ^ k := by
      rw [hD, ← hsin_eq, hsin_k]
    calc (1 - lamSeq 0 / ((k : ℝ) + 1 / 2 : ℂ)) * ∏' n : {n : ℤ // n ≠ 0}, (1 + a k n)
        = ((-(Real.pi : ℂ) * (lamSeq 0 - ((k : ℝ) + 1 / 2 : ℂ))) /
            (-(Real.pi : ℂ) * (0 - ((k : ℝ) + 1 / 2 : ℂ)))) *
            ((∏' n : {n : ℤ // n ≠ 0}, normProdFactor lam₀ c₀ n ((k : ℝ) + 1 / 2 : ℂ)) /
              ∏' n : {n : ℤ // n ≠ 0},
                normProdFactor (fun n ↦ (c₀ n : ℂ)) c₀ n ((k : ℝ) + 1 / 2 : ℂ)) := by
            rw [hpref, hdiv_tprod]; congr 1
            exact tprod_congr fun n ↦ by simp [a, varkappa]
      _ = P_prod ((k : ℝ) + 1 / 2 : ℂ) / (-1 : ℂ) ^ k := by rw [div_mul_div_comm, hnum, hden]
  have hf_pos : Filter.Tendsto
      (fun y : ℝ ↦ f (Complex.I * y) / Complex.sin ((Complex.I * y) * Real.pi))
      Filter.atTop (nhds 1) := by
    rw [hchar_eq]
    exact tendsto_charIntegral1_div_sin_I_mul (by linarith) (by linarith) hK hG
  have hf_neg : Filter.Tendsto
      (fun y : ℝ ↦ f (-Complex.I * y) / Complex.sin ((-Complex.I * y) * Real.pi))
      Filter.atTop (nhds 1) := by
    rw [hchar_eq]
    exact tendsto_charIntegral1_div_sin_neg_I_mul (by linarith) (by linarith) hK hG
  have hf_diag : Filter.Tendsto
      (fun y : ℝ ↦ f ((1 + Complex.I) * y) / Complex.sin (((1 + Complex.I) * y) * Real.pi))
      Filter.atTop (nhds 1) := by
    rw [hchar_eq]
    exact tendsto_charIntegral1_div_sin_one_add_I_mul (by linarith) (by linarith) hK hG
  have heq := eq_of_divisor_eq_of_tendsto_ratios
    (Φ := fun z ↦ Complex.sin (z * Real.pi))
    (seq := fun k : ℕ ↦ ((k : ℝ) + 1 / 2 : ℂ))
    (ψ := fun k : ℕ ↦ (-1 : ℂ) ^ k)
    hf_diff hP_diff (hf_ord.mono (by norm_num)) hP_ord hdiv_eq
    hf_pos hP_pos hf_neg hP_neg hf_diag hP_diag
    (tendsto_charFun_zero_div_neg_one_pow ha₁ ha₁₂ ha₂pi hP hQ m)
    hseq_P
  intro lam
  have h := congrFun heq lam
  dsimp only [f, P_prod, P₀, lam₀] at h
  simp only [normProdFactor_def, hc0_pt] at h
  exact h

/-- **Lemma 3.1 (explicit normalized infinite-product representation of $\Delta_2^m(\lambda)$)**:
For $\pi / 3 \le a_1 \le a_2 < \pi$ and any Dirac potentials $(P, Q)$, if
$(\lambda_{n,2}^m)_{n \in \mathbb{Z}}$ enumerates all zeros of $\Delta_2^m$ with exact
multiplicity and satisfies $\lambda_{n,2}^m - (n - 1 / 2) \to 0$ as $|n| \to \infty$, then the
normalized Weierstrass product over $n \in \mathbb{Z}$ converges unconditionally on $\mathbb{C}$
$$\Delta_2^m(\lambda) = -\prod_{n \in \mathbb{Z}}
  \frac{\lambda_{n,2}^m - \lambda}{n - 1 / 2} e^{\lambda / (n - 1 / 2)}$$
(correcting the missing overall minus sign in Lemma 3.1, line 314 of `DiracTwoDelays.tex`). -/
theorem charFun_one_eq_neg_tprod
    {P Q : ℝ → Matrix (Fin 2) (Fin 2) ℂ} {a₁ a₂ : ℝ}
    (ha₁ : Real.pi / 3 ≤ a₁) (ha₁₂ : a₁ ≤ a₂) (ha₂pi : a₂ < Real.pi)
    (hP : IsDiracPotential a₁ P) (hQ : IsDiracPotential a₂ Q) (m : Fin 2)
    {lamSeq : ℤ → ℂ}
    (hspec : ∀ z : ℂ, ∃ s : Finset ℤ,
      (∀ n : ℤ, n ∈ s ↔ lamSeq n = z) ∧
      MeromorphicOn.divisor (charFun P Q a₁ a₂ m 1) Set.univ z = (s.card : ℤ))
    (hlim : Filter.Tendsto (fun n : ℤ ↦ lamSeq n - ((n : ℂ) - 1 / 2))
      (Filter.cocompact ℤ) (nhds 0)) :
    (∀ lam : ℂ, Multipliable fun n : ℤ ↦
      ((lamSeq n - lam) / ((n : ℂ) - 1 / 2)) * Complex.exp (lam / ((n : ℂ) - 1 / 2))) ∧
    ∀ lam : ℂ, charFun P Q a₁ a₂ m 1 lam =
      -∏' n : ℤ,
        ((lamSeq n - lam) / ((n : ℂ) - 1 / 2)) * Complex.exp (lam / ((n : ℂ) - 1 / 2)) := by
  let f := charFun P Q a₁ a₂ m 1
  have hf_diff : Differentiable ℂ f := differentiable_charFun ha₁ ha₁₂ ha₂pi hP hQ m 1
  have hf_ord : TauCeti.OrderLE f 1 := orderLE_charFun_one ha₁ ha₁₂ ha₂pi hP hQ m 1
  have hf_ne : ∃ z₀ : ℂ, f z₀ ≠ 0 := by
    obtain ⟨k, hk⟩ := exists_ne_zero_of_tendsto_div_one
      (tendsto_charFun_one_div_neg_neg_one_pow ha₁ ha₁₂ ha₂pi hP hQ m)
    exact ⟨(k : ℝ), hk⟩
  have hzero_lam : ∀ n : ℤ, f (lamSeq n) = 0 :=
    charFun_eq_zero_of_mem_divisor_spec hf_diff hf_ne hspec
  let c₁ : ℤ → ℝ := fun n ↦ (n : ℝ) - 1 / 2
  have hc₁ : ∀ n : ℤ, c₁ n ≠ 0 := by
    intro n h0
    dsimp [c₁] at h0
    have : (2 * n - 1 : ℤ) = 0 := by exact_mod_cast (by linarith : 2 * (n : ℝ) - 1 = 0)
    omega
  have hc1_cast : (fun n : ℤ ↦ (c₁ n : ℂ)) = fun n : ℤ ↦ (n : ℂ) - 1 / 2 := by
    ext n; simp [c₁]
  have hc1_pt : ∀ n : ℤ, (c₁ n : ℂ) = (n : ℂ) - 1 / 2 := fun n ↦ congrFun hc1_cast n
  have hdiff_all := summable_sq_eigenvalue_remainder ha₁ ha₁₂ ha₂pi hP hQ m 1
    (Filter.Eventually.of_forall hzero_lam) (by simpa using hlim)
  have hdiff_sq : Summable (fun n : ℤ ↦ ‖lamSeq n - (c₁ n : ℂ)‖ ^ 2) := by
    refine hdiff_all.congr fun n ↦ ?_
    have hc1_r : (((n : ℝ) - ((1 : Fin 2).val : ℝ) / 2 : ℝ) : ℂ) = (c₁ n : ℂ) := by
      simp [c₁]
    rw [hc1_r]
  have hmult : ∀ lam : ℂ, Multipliable fun n : ℤ ↦
      ((lamSeq n - lam) / ((n : ℂ) - 1 / 2)) * Complex.exp (lam / ((n : ℂ) - 1 / 2)) := fun lam ↦ by
    simpa [normProdFactor_def, c₁] using
      multipliable_normProdFactor lamSeq c₁ hc₁ summable_inv_sq_int_sub_half hdiff_sq lam
  refine ⟨hmult, ?_⟩
  let P₀ : ℂ → ℂ := fun lam ↦ ∏' n : ℤ, normProdFactor lamSeq c₁ n lam
  let P_prod : ℂ → ℂ := fun lam ↦ -P₀ lam
  have hP₀_diff : Differentiable ℂ P₀ :=
    differentiable_tprod_normProdFactor lamSeq c₁ hc₁ summable_inv_sq_int_sub_half hdiff_sq
  have hP_diff : Differentiable ℂ P_prod := hP₀_diff.neg
  have hP_ord : TauCeti.OrderLE P_prod (3 / 2 : ℝ) := by
    have hP₀_ord : TauCeti.OrderLE P₀ (3 / 2 : ℝ) :=
      orderLE_tprod_normProdFactor lamSeq c₁ hc₁ summable_inv_sq_int_sub_half
        summable_inv_rpow_int_sub_half hdiff_sq
    have hP_eq : P_prod = fun lam ↦ (-1 : ℂ) * P₀ lam := by ext lam; simp [P_prod]
    rw [hP_eq]
    exact hP₀_ord.const_mul (-1)
  have hdiv_eq : MeromorphicOn.divisor f Set.univ = MeromorphicOn.divisor P_prod Set.univ := by
    ext w
    obtain ⟨s, hs, hdiv_f⟩ := hspec w
    have hord_P₀ : analyticOrderNatAt P₀ w = s.card :=
      analyticOrderNatAt_tprod_normProdFactor lamSeq c₁ hc₁ summable_inv_sq_int_sub_half hdiff_sq
        w s hs
    have han_P : AnalyticOnNhd ℂ P_prod Set.univ := fun z _ ↦ hP_diff.analyticAt z
    have hord_neg : analyticOrderAt P_prod w = analyticOrderAt P₀ w := by
      have hfn : P_prod = (fun _ : ℂ ↦ (-1 : ℂ)) * P₀ := by ext z; simp [P_prod]
      rw [hfn, analyticOrderAt_mul analyticAt_const (hP₀_diff.analyticAt w),
        analyticAt_const.analyticOrderAt_eq_zero.mpr (by norm_num), zero_add]
    rw [hdiv_f, MeromorphicOn.divisor_eq_analyticOrderNatAt han_P.meromorphicOn
        (hP_diff.analyticAt w) (Set.mem_univ w),
      analyticOrderNatAt, hord_neg, ← analyticOrderNatAt, hord_P₀]
  obtain ⟨hK, hG⟩ := integrableOn_kernelK_and_kernelG_half ha₁ ha₁₂ hP hQ m
  have hchar_eq : f = fun lam ↦ charIntegral2 (kernelK P Q a₁ a₂ m) (kernelG P Q a₁ a₂ m) (a₁ / 2)
      lam := by
    ext lam; exact charFun_one_eq_charIntegral2 ha₁ ha₁₂ ha₂pi hP hQ m lam
  have hseq_P : Filter.Tendsto (fun k : ℕ ↦ P_prod (k : ℝ) / (-(-1 : ℂ) ^ k))
      Filter.atTop (nhds 1) := by
    let varkappa : ℤ → ℂ := fun n ↦ lamSeq n - (c₁ n : ℂ)
    have hreal_t := tendsto_sum_norm_div_sub_real c₁ id Function.injective_id 0
      (fun n ↦ by simp [c₁]) hdiff_sq
    let a : ℕ → ℤ → ℂ := fun k n ↦ varkappa n / ((c₁ n : ℂ) - ((k : ℝ) + (0 : ℝ)))
    have ht_prod : Filter.Tendsto (fun k : ℕ ↦ ∏' n : ℤ, (1 + a k n)) Filter.atTop (nhds 1) :=
      tendsto_tprod_one_add_of_summable_norm a hreal_t.1 hreal_t.2
    refine ht_prod.congr fun k ↦ ?_
    have hz_all : ∀ n : ℤ, (c₁ n : ℂ) - (k : ℝ) ≠ 0 := by
      intro n h0
      have hre := congrArg Complex.re h0
      simp only [c₁, Complex.sub_re, Complex.ofReal_re, Complex.zero_re] at hre
      have h2 : (2 * n - 1 : ℤ) = 2 * k := by
        exact_mod_cast (by linarith : (2 * (n : ℝ) - 1) = 2 * k)
      omega
    have hcos_k : Complex.cos (((k : ℝ) : ℂ) * Real.pi) = (-1 : ℂ) ^ k := by
      simpa using cos_nat_mul_pi k
    have hcos_ne : Complex.cos (((k : ℝ) : ℂ) * Real.pi) ≠ 0 := by
      rw [hcos_k]; exact pow_ne_zero k (by norm_num)
    have hcos_eq := cos_mul_pi_eq_tprod ((k : ℝ) : ℂ)
    have hprod_ne :
        (∏' n : ℤ, normProdFactor (fun n : ℤ ↦ (c₁ n : ℂ)) c₁ n ((k : ℝ) : ℂ)) ≠ 0 := by
      intro h0; apply hcos_ne; rw [hcos_eq, ← hc1_cast]; exact h0
    have hdiv_tprod := tprod_normProdFactor_div_eq lamSeq c₁ hc₁ summable_inv_sq_int_sub_half
      hdiff_sq (by simpa using hz_all) hprod_ne
    have hD : (∏' n : ℤ, normProdFactor (fun n : ℤ ↦ (c₁ n : ℂ)) c₁ n ((k : ℝ) : ℂ)) =
        ∏' n : ℤ, normProdFactor (fun n : ℤ ↦ (n : ℂ) - 1 / 2)
          (fun n : ℤ ↦ (n : ℝ) - 1 / 2) n ((k : ℝ) : ℂ) :=
      tprod_congr fun n ↦ by simp [c₁]
    calc (∏' n : ℤ, (1 + a k n))
        = (∏' n : ℤ, normProdFactor lamSeq c₁ n ((k : ℝ) : ℂ)) /
            ∏' n : ℤ, normProdFactor (fun n : ℤ ↦ (c₁ n : ℂ)) c₁ n ((k : ℝ) : ℂ) := by
            refine (tprod_congr fun n ↦ ?_).trans hdiv_tprod.symm
            simp [a, varkappa]
      _ = P_prod (k : ℝ) / (-(-1 : ℂ) ^ k) := by
            rw [hD, ← hcos_eq, hcos_k, ← neg_div_neg_eq]
  have hf_pos : Filter.Tendsto
      (fun y : ℝ ↦ f (Complex.I * y) / (-Complex.cos ((Complex.I * y) * Real.pi)))
      Filter.atTop (nhds 1) := by
    rw [hchar_eq]
    exact tendsto_charIntegral2_div_neg_cos_I_mul (by linarith) (by linarith) hK hG
  have hf_neg : Filter.Tendsto
      (fun y : ℝ ↦ f (-Complex.I * y) / (-Complex.cos ((-Complex.I * y) * Real.pi)))
      Filter.atTop (nhds 1) := by
    rw [hchar_eq]
    exact tendsto_charIntegral2_div_neg_cos_neg_I_mul (by linarith) (by linarith) hK hG
  have hf_diag : Filter.Tendsto
      (fun y : ℝ ↦ f ((1 + Complex.I) * y) / (-Complex.cos (((1 + Complex.I) * y) * Real.pi)))
      Filter.atTop (nhds 1) := by
    rw [hchar_eq]
    exact tendsto_charIntegral2_div_neg_cos_one_add_I_mul (by linarith) (by linarith) hK hG
  have hdiff_sub : Summable fun n : ℤ ↦ ‖lamSeq n - ((n : ℂ) - 1 / 2)‖ ^ 2 := by
    refine hdiff_sq.congr fun n ↦ ?_
    rw [hc1_pt n]
  have hP_pos : Filter.Tendsto
      (fun y : ℝ ↦ P_prod (Complex.I * y) / (-Complex.cos ((Complex.I * y) * Real.pi)))
      Filter.atTop (nhds 1) := by
    dsimp only [P_prod, P₀, c₁]
    exact tendsto_normProdFactor_one_div_neg_cos_along_ray hdiff_sub (by simp)
  have hP_neg : Filter.Tendsto
      (fun y : ℝ ↦ P_prod (-Complex.I * y) / (-Complex.cos ((-Complex.I * y) * Real.pi)))
      Filter.atTop (nhds 1) := by
    dsimp only [P_prod, P₀, c₁]
    exact tendsto_normProdFactor_one_div_neg_cos_along_ray hdiff_sub (by simp)
  have hP_diag : Filter.Tendsto
      (fun y : ℝ ↦
        P_prod ((1 + Complex.I) * y) / (-Complex.cos (((1 + Complex.I) * y) * Real.pi)))
      Filter.atTop (nhds 1) := by
    dsimp only [P_prod, P₀, c₁]
    exact tendsto_normProdFactor_one_div_neg_cos_along_ray hdiff_sub (by simp)
  have heq := eq_of_divisor_eq_of_tendsto_ratios
    (Φ := fun z ↦ -Complex.cos (z * Real.pi)) (seq := fun k : ℕ ↦ ((k : ℝ) : ℂ))
    (ψ := fun k : ℕ ↦ -(-1 : ℂ) ^ k)
    hf_diff hP_diff (hf_ord.mono (by norm_num)) hP_ord hdiv_eq
    hf_pos hP_pos hf_neg hP_neg hf_diag hP_diag
    (tendsto_charFun_one_div_neg_neg_one_pow ha₁ ha₁₂ ha₂pi hP hQ m)
    hseq_P
  intro lam
  have h := congrFun heq lam
  dsimp only [f, P_prod, P₀] at h
  simp only [normProdFactor_def, hc1_pt] at h
  exact h

private lemma exists_divisor_spec_of_eigenvalue_enumeration
    {P Q : ℝ → Matrix (Fin 2) (Fin 2) ℂ} {a₁ a₂ : ℝ}
    (ha₁ : Real.pi / 3 ≤ a₁) (ha₁₂ : a₁ ≤ a₂) (ha₂pi : a₂ < Real.pi)
    (hP : IsDiracPotential a₁ P) (hQ : IsDiracPotential a₂ Q) (m j : Fin 2) :
    ∃ lamSeq : ℤ → ℂ,
      Filter.Tendsto (fun n : ℤ ↦ lamSeq n - (((n : ℝ) - (j : ℝ) / 2 : ℝ) : ℂ))
        (Filter.cocompact ℤ) (nhds 0) ∧
      ∀ z : ℂ, ∃ s : Finset ℤ,
        (∀ n : ℤ, n ∈ s ↔ lamSeq n = z) ∧
        MeromorphicOn.divisor (charFun P Q a₁ a₂ m j) Set.univ z = (s.card : ℤ) := by
  obtain ⟨lamSeq, _, hball, hlim, hwin⟩ :=
    exists_eigenvalue_enumeration ha₁ ha₁₂ ha₂pi hP hQ m j
  refine ⟨lamSeq, hlim, fun z ↦ ?_⟩
  rw [Filter.eventually_iff, Filter.mem_cocompact] at hball
  obtain ⟨K_comp, hK_comp, hK_sub⟩ := hball
  obtain ⟨B, hB⟩ := hK_comp.isBounded.subset_closedBall 0
  obtain ⟨K₀, hK₀⟩ := exists_nat_ge (B + 2)
  rw [Filter.eventually_atTop] at hwin
  obtain ⟨N₁, hN₁⟩ := hwin
  let N : ℕ := max (max K₀ N₁) (Nat.ceil ‖z‖ + 3)
  have hN_ge_K₀ : K₀ ≤ N := (le_max_left K₀ N₁).trans (le_max_left _ _)
  have hN_ge_N₁ : N₁ ≤ N := (le_max_right K₀ N₁).trans (le_max_left _ _)
  have hN_ge_z : Nat.ceil ‖z‖ + 3 ≤ N := le_max_right _ _
  have hz_mem : z ∈ Metric.ball (0 : ℂ) ((N : ℝ) + (1 - (j : ℝ)) / 2) := by
    rw [Metric.mem_ball, dist_zero_right]
    have hceil : ‖z‖ ≤ Nat.ceil ‖z‖ := Nat.le_ceil ‖z‖
    have hj_le : (j : ℝ) ≤ 1 := by fin_cases j <;> norm_num
    have : (Nat.ceil ‖z‖ : ℝ) + 3 ≤ N := by exact_mod_cast hN_ge_z
    linarith
  let s : Finset ℤ := (latticeWindow N j).filter (fun n ↦ lamSeq n = z)
  refine ⟨s, fun n ↦ ?_, ?_⟩
  · simp only [s, Finset.mem_filter, and_iff_right_iff_imp]
    intro hn_eq
    by_contra hn_not
    have hn_abs : N ≤ n.natAbs := by
      fin_cases j
      · change n ∉ latticeWindow N 0 at hn_not
        rw [latticeWindow_zero, Finset.mem_Icc] at hn_not
        omega
      · change n ∉ latticeWindow N 1 at hn_not
        rw [latticeWindow_one, Finset.mem_Icc] at hn_not
        omega
    have hn_not_K : n ∉ K_comp := fun hmem ↦ by
      have hdist : dist n 0 ≤ B := Metric.mem_closedBall.mp (hB hmem)
      rw [Int.dist_eq, Int.cast_zero, sub_zero] at hdist
      have h1 : |(n : ℝ)| ≤ B := hdist
      have h2 : (K₀ : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge_K₀
      have h3z : (N : ℤ) ≤ |n| := by rw [← Int.natCast_natAbs]; exact_mod_cast hn_abs
      have h3 : (N : ℝ) ≤ |(n : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast h3z
      linarith
    have hnb : lamSeq n ∈ Metric.ball (((n : ℝ) - (j : ℝ) / 2 : ℝ) : ℂ) (1 / 4) :=
      hK_sub hn_not_K
    rw [Metric.mem_ball, dist_eq_norm] at hnb
    have hj_nonneg : (0 : ℝ) ≤ (j : ℝ) := by positivity
    have hj_le : (j : ℝ) ≤ 1 := by fin_cases j <;> norm_num
    have hnorm_lat : (N : ℝ) - 1 / 2 ≤ ‖(((n : ℝ) - (j : ℝ) / 2 : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      have htri : |(n : ℝ)| - |(j : ℝ) / 2| ≤ |(n : ℝ) - (j : ℝ) / 2| :=
        abs_sub_abs_le_abs_sub (n : ℝ) ((j : ℝ) / 2)
      have hn_z : (N : ℤ) ≤ |n| := by rw [← Int.natCast_natAbs]; exact_mod_cast hn_abs
      have hn_r : (N : ℝ) ≤ |(n : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast hn_z
      have hj_r : |(j : ℝ) / 2| ≤ 1 / 2 := by
        rw [abs_of_nonneg (by positivity)]; linarith
      linarith
    have hnorm_lam : (N : ℝ) - 3 / 4 < ‖lamSeq n‖ := by
      have htri := norm_sub_norm_le (((n : ℝ) - (j : ℝ) / 2 : ℝ) : ℂ) (lamSeq n)
      rw [norm_sub_rev] at htri
      linarith
    have hceil : ‖z‖ ≤ Nat.ceil ‖z‖ := Nat.le_ceil ‖z‖
    have hN_real : (Nat.ceil ‖z‖ : ℝ) + 3 ≤ N := by exact_mod_cast hN_ge_z
    rw [hn_eq] at hnorm_lam
    linarith
  · have hf_diff := differentiable_charFun ha₁ ha₁₂ ha₂pi hP hQ m j
    have han : AnalyticOnNhd ℂ (charFun P Q a₁ a₂ m j) Set.univ := fun w _ ↦ hf_diff.analyticAt w
    rw [MeromorphicOn.divisor_eq_analyticOrderNatAt han.meromorphicOn
        (hf_diff.analyticAt z) (Set.mem_univ z),
      hN₁ N hN_ge_N₁ z hz_mem]

/-- **Lemma 3.1 (unconditional normalized infinite-product existence)**: For all delays
$\pi / 3 \le a_1 \le a_2 < \pi$ and Dirac potentials $(P, Q)$, there exist spectral enumerations
$(\lambda_{n,1}^m)_{n \in \mathbb{Z}}$ and $(\lambda_{n,2}^m)_{n \in \mathbb{Z}}$ satisfying the
theorem asymptotics and multiplicity counts for which both normalized Weierstrass infinite products
converge unconditionally on $\mathbb{C}$ and represent $\Delta_1^m$ and $\Delta_2^m$ (with the
corrected overall minus signs). -/
theorem exists_spectral_charFun_prod
    {P Q : ℝ → Matrix (Fin 2) (Fin 2) ℂ} {a₁ a₂ : ℝ}
    (ha₁ : Real.pi / 3 ≤ a₁) (ha₁₂ : a₁ ≤ a₂) (ha₂pi : a₂ < Real.pi)
    (hP : IsDiracPotential a₁ P) (hQ : IsDiracPotential a₂ Q) (m : Fin 2) :
    (∃ lam₀ : ℤ → ℂ,
      Filter.Tendsto (fun n : ℤ ↦ lam₀ n - (n : ℂ)) (Filter.cocompact ℤ) (nhds 0) ∧
      (∀ z : ℂ, ∃ s : Finset ℤ,
        (∀ n : ℤ, n ∈ s ↔ lam₀ n = z) ∧
        MeromorphicOn.divisor (charFun P Q a₁ a₂ m 0) Set.univ z = (s.card : ℤ)) ∧
      (∀ lam : ℂ, Multipliable fun n : {n : ℤ // n ≠ 0} ↦
        ((lam₀ n.1 - lam) / (n.1 : ℂ)) * Complex.exp (lam / (n.1 : ℂ))) ∧
      ∀ lam : ℂ, charFun P Q a₁ a₂ m 0 lam =
        -(Real.pi : ℂ) * (lam₀ 0 - lam) *
          ∏' n : {n : ℤ // n ≠ 0},
            ((lam₀ n.1 - lam) / (n.1 : ℂ)) * Complex.exp (lam / (n.1 : ℂ))) ∧
    (∃ lam₁ : ℤ → ℂ,
      Filter.Tendsto (fun n : ℤ ↦ lam₁ n - ((n : ℂ) - 1 / 2)) (Filter.cocompact ℤ) (nhds 0) ∧
      (∀ z : ℂ, ∃ s : Finset ℤ,
        (∀ n : ℤ, n ∈ s ↔ lam₁ n = z) ∧
        MeromorphicOn.divisor (charFun P Q a₁ a₂ m 1) Set.univ z = (s.card : ℤ)) ∧
      (∀ lam : ℂ, Multipliable fun n : ℤ ↦
        ((lam₁ n - lam) / ((n : ℂ) - 1 / 2)) * Complex.exp (lam / ((n : ℂ) - 1 / 2))) ∧
      ∀ lam : ℂ, charFun P Q a₁ a₂ m 1 lam =
        -∏' n : ℤ,
          ((lam₁ n - lam) / ((n : ℂ) - 1 / 2)) * Complex.exp (lam / ((n : ℂ) - 1 / 2))) := by
  obtain ⟨lam₀, hlim₀, hspec₀⟩ :=
    exists_divisor_spec_of_eigenvalue_enumeration ha₁ ha₁₂ ha₂pi hP hQ m 0
  obtain ⟨hmult₀, hprod₀⟩ :=
    charFun_zero_eq_neg_pi_mul_tprod ha₁ ha₁₂ ha₂pi hP hQ m hspec₀ (by simpa using hlim₀)
  obtain ⟨lam₁, hlim₁, hspec₁⟩ :=
    exists_divisor_spec_of_eigenvalue_enumeration ha₁ ha₁₂ ha₂pi hP hQ m 1
  obtain ⟨hmult₁, hprod₁⟩ :=
    charFun_one_eq_neg_tprod ha₁ ha₁₂ ha₂pi hP hQ m hspec₁ (by simpa using hlim₁)
  exact ⟨⟨lam₀, by simpa using hlim₀, hspec₀, hmult₀, hprod₀⟩,
    ⟨lam₁, by simpa using hlim₁, hspec₁, hmult₁, hprod₁⟩⟩

/-- **Counterexample to the sign in the displayed $\Delta_1^m(\lambda)$ product of Lemma 3.1**:
For the trivial Dirac potentials $(P, Q) = (0, 0)$ (which satisfy all hypotheses of Lemma 3.1 for
every $\pi / 3 \le a_1 \le a_2 < \pi$), $\Delta_1^m(\lambda) = \sin(\lambda \pi)$ has exact simple
zeros $\lambda_{n,1}^m = n$ ($n \in \mathbb{Z}$), whereas the displayed infinite product
$\pi (\lambda_{0,1}^m - \lambda)
  \prod_{n \neq 0} \frac{\lambda_{n,1}^m - \lambda}{n} e^{\lambda / n}$
evaluates to $-\sin(\lambda \pi) = -\Delta_1^m(\lambda)$, and in particular at $\lambda = 1 / 2$
evaluates to $-1 \ne 1 = \Delta_1^m(1 / 2)$. -/
theorem lemma3_1_charFun1_sign_counterexample {a₁ a₂ : ℝ}
    (ha₁ : Real.pi / 3 ≤ a₁) (ha₁₂ : a₁ ≤ a₂) (ha₂pi : a₂ < Real.pi) (m : Fin 2) :
    IsDiracPotential a₁ 0 ∧ IsDiracPotential a₂ 0 ∧
      charFun 0 0 a₁ a₂ m 0 (1 / 2) = 1 ∧
      (Real.pi : ℂ) * ((0 : ℂ) - 1 / 2) *
        (∏' n : {n : ℤ // n ≠ 0},
          ((((n.1 : ℂ) - 1 / 2) / (n.1 : ℂ)) * Complex.exp ((1 / 2 : ℂ) / (n.1 : ℂ)))) = -1 ∧
      (Real.pi : ℂ) * ((0 : ℂ) - 1 / 2) *
        (∏' n : {n : ℤ // n ≠ 0},
          ((((n.1 : ℂ) - 1 / 2) / (n.1 : ℂ)) * Complex.exp ((1 / 2 : ℂ) / (n.1 : ℂ)))) ≠
        charFun 0 0 a₁ a₂ m 0 (1 / 2) := by
  have hchar : ∀ lam : ℂ, charFun 0 0 a₁ a₂ m 0 lam = Complex.sin (lam * Real.pi) := fun lam ↦ by
    rw [charFun_zero_eq_charIntegral1 ha₁ ha₁₂ ha₂pi (IsDiracPotential.zero a₁)
      (IsDiracPotential.zero a₂) m lam]
    simp [charIntegral1_def]
  have hval : charFun 0 0 a₁ a₂ m 0 (1 / 2) = 1 := by
    rw [hchar, show ((1 / 2 : ℂ) * Real.pi) = (Real.pi : ℂ) / 2 by ring, Complex.sin_pi_div_two]
  have hprod_sin : (Real.pi : ℂ) * ((0 : ℂ) - 1 / 2) *
      (∏' n : {n : ℤ // n ≠ 0},
        ((((n.1 : ℂ) - 1 / 2) / (n.1 : ℂ)) * Complex.exp ((1 / 2 : ℂ) / (n.1 : ℂ)))) =
      -Complex.sin ((1 / 2 : ℂ) * Real.pi) := by
    have hsin := sin_mul_pi_eq_tprod (1 / 2 : ℂ)
    simpa [normProdFactor_def] using congrArg Neg.neg hsin.symm
  have hprod_val : (Real.pi : ℂ) * ((0 : ℂ) - 1 / 2) *
      (∏' n : {n : ℤ // n ≠ 0},
        ((((n.1 : ℂ) - 1 / 2) / (n.1 : ℂ)) * Complex.exp ((1 / 2 : ℂ) / (n.1 : ℂ)))) = -1 := by
    rw [hprod_sin, show ((1 / 2 : ℂ) * Real.pi) = (Real.pi : ℂ) / 2 by ring, Complex.sin_pi_div_two]
  refine ⟨IsDiracPotential.zero a₁, IsDiracPotential.zero a₂, hval, hprod_val, ?_⟩
  rw [hval, hprod_val]; norm_num

/-- **Counterexample to the sign in the displayed $\Delta_2^m(\lambda)$ product of Lemma 3.1**:
For the trivial Dirac potentials $(P, Q) = (0, 0)$ (which satisfy all hypotheses of Lemma 3.1 for
every $\pi / 3 \le a_1 \le a_2 < \pi$), $\Delta_2^m(\lambda) = -\cos(\lambda \pi)$ evaluates at
$\lambda = 0$ to $-1 \ne 1$, whereas the displayed infinite product
$\prod_{n \in \mathbb{Z}} \frac{\lambda_{n, 2}^m - \lambda}{n - 1/2} e^{\lambda / (n - 1/2)}$
with $\lambda_{n, 2}^m = n - 1/2$ evaluates at $\lambda = 0$ to $+1$. -/
theorem lemma3_1_charFun2_sign_counterexample {a₁ a₂ : ℝ}
    (ha₁ : Real.pi / 3 ≤ a₁) (ha₁₂ : a₁ ≤ a₂) (ha₂pi : a₂ < Real.pi) (m : Fin 2) :
    IsDiracPotential a₁ 0 ∧ IsDiracPotential a₂ 0 ∧
      charFun 0 0 a₁ a₂ m 1 0 = -1 ∧ charFun 0 0 a₁ a₂ m 1 0 ≠ 1 := by
  have hval : charFun 0 0 a₁ a₂ m 1 0 = -1 := by
    rw [charFun_one_eq_charIntegral2 ha₁ ha₁₂ ha₂pi (IsDiracPotential.zero a₁)
      (IsDiracPotential.zero a₂) m 0]
    simp [charIntegral2_def]
  exact ⟨IsDiracPotential.zero a₁, IsDiracPotential.zero a₂, hval, by rw [hval]; norm_num⟩

end Papers.arxiv_2308_08439
