module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Nguyen, "A note on $\theta_2$",
   arXiv:2303.08093v1, https://arxiv.org/abs/2303.08093. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.LFunctions.ApproxFunctionalEq
public import PaperLib.NumberTheory.Sieve.Kloosterman
public import Papers.arxiv_2303_08093.Defs

import PaperLib.NumberTheory.LSeries.CriticalLineZeros.Basic
import PaperLib.NumberTheory.Kloosterman.WeilBound.SharpBound
import PaperLib.NumberTheory.LFunctions.DirichletBounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.LSeries.Convolution
import Mathlib.NumberTheory.LSeries.Deriv
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.LSeries.Nonvanishing
import TauCeti.NumberTheory.ArithmeticFunction.DivisorBounds
import TauCeti.NumberTheory.DirichletCharacter.Even

/-!
# Section 4 and Theorem 1: Unconditional Level of Distribution $2/3$ for $\tau_2$

Formalizes Section 4 and Theorem 1 (`thm:1`, `eq:tau2`, `eq:2over3`) of David Nguyen, *A note on
$\theta_2$* (`arXiv:2303.08093v1`), proving unconditionally that $\tau_2$ has smooth-weight level
of distribution $2/3$ modulo primes, and exporting `dualKernel`, `kloostermanDualIntegral`, and
their holomorphicity, decay, and contour-shift API for Section 6. Uses only standard Lean axioms.
-/

public section

namespace Papers.arxiv_2303_08093

open Complex DirichletCharacter Filter MeasureTheory PaperLib Set
open scoped Topology

/-! ## Section 1: Compact-support finiteness and character orthogonality -/

private lemma tsum_weight_eq_sum {W : ℝ → ℂ} (hsupp : Function.support W ⊆ Set.Icc (1 : ℝ) 2)
    {X : ℝ} (hX : 0 < X) (f : ℕ → ℂ) :
    (∑' n : ℕ, f n * W ((n : ℝ) / X)) = ∑ n ∈ Finset.Icc 1 ⌊2 * X⌋₊, f n * W ((n : ℝ) / X) := by
  refine tsum_eq_sum fun n hn ↦ ?_
  suffices W ((n : ℝ) / X) = 0 by rw [this, mul_zero]
  by_contra hne; have hmem := hsupp hne
  refine hn (Finset.mem_Icc.mpr ⟨?_, Nat.le_floor ((div_le_iff₀ hX).mp hmem.2)⟩)
  by_contra h0; have hn0 : n = 0 := by omega
  rw [hn0, Nat.cast_zero, zero_div] at hmem; linarith [hmem.1]

private lemma sum_allChars_mul_conj_nat {p a n : ℕ} [Fact p.Prime] (ha : Nat.Coprime a p) :
    ∑ χ : DirichletCharacter ℂ p, χ (a : ZMod p) * starRingEnd ℂ (χ (n : ZMod p)) =
      if (n : ZMod p) = (a : ZMod p) then (p : ℂ) - 1 else 0 := by
  have hp : p.Prime := Fact.out
  obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime a p).mpr ha
  by_cases hn : Nat.Coprime n p
  · obtain ⟨v, hv⟩ := (ZMod.isUnit_iff_coprime n p).mpr hn
    have hterm (χ : DirichletCharacter ℂ p) :
        χ (a : ZMod p) * starRingEnd ℂ (χ (n : ZMod p)) = χ ((u * v⁻¹ : (ZMod p)ˣ) : ZMod p) := by
      have hstar : starRingEnd ℂ (χ (n : ZMod p)) = χ⁻¹ (n : ZMod p) := by
        change star (χ (n : ZMod p)) = _; rw [← MulChar.star_apply, MulChar.star_eq_inv]
      rw [hstar, ← hu, ← hv, MulChar.inv_apply', Units.val_mul, map_mul, Units.val_inv_eq_inv_val]
    simp_rw [hterm]
    rw [DirichletCharacter.sum_characters_eq, Nat.totient_prime hp, Nat.cast_sub hp.one_le,
      Nat.cast_one]
    have hiff : ((u * v⁻¹ : (ZMod p)ˣ) : ZMod p) = 1 ↔ (n : ZMod p) = (a : ZMod p) := by
      rw [← hu, ← hv]
      exact ⟨fun h ↦ congrArg Units.val (mul_inv_eq_one.mp (Units.ext h)).symm,
        fun h ↦ by rw [Units.ext h.symm, mul_inv_cancel, Units.val_one]⟩
    by_cases hna : (n : ZMod p) = (a : ZMod p)
    · rw [ite_eq_left_iff.mpr fun h ↦ (h (hiff.mpr hna)).elim,
        ite_eq_left_iff.mpr fun h ↦ (h hna).elim]
    · rw [ite_eq_right_iff.mpr fun h ↦ (hna (hiff.mp h)).elim,
        ite_eq_right_iff.mpr fun h ↦ (hna h).elim]
  · have hnonunit : ¬ IsUnit (n : ZMod p) := fun h ↦ hn ((ZMod.isUnit_iff_coprime n p).mp h)
    rw [ite_eq_right_iff.mpr fun (h : (n : ZMod p) = (a : ZMod p)) ↦ (hnonunit (h ▸ ⟨u, hu⟩)).elim]
    exact Finset.sum_eq_zero fun χ _ ↦ by rw [MulChar.map_nonunit χ hnonunit, map_zero, mul_zero]

private lemma prime_sub_one_ne_zero {p : ℕ} (hp : p.Prime) : ((p : ℂ) - 1) ≠ 0 := by
  have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  intro h; have hre := congrArg Complex.re h; simp at hre; linarith

/-- Character orthogonality decomposition separating the principal character main term from the
non-principal character remainder $\Delta_{2,w}(X; p, a)$ (`eq:535`, `main.tex:1445-1478`). -/
theorem smoothedDivisorSumAP_eq_coprime_add_delta2w {W : ℝ → ℂ}
    (hW : ArithmeticFunction.IsSmoothMellinWeight W) {X : ℝ} (hX : 0 < X)
    {p a : ℕ} (hp : p.Prime) (ha : Nat.Coprime a p) :
    smoothedDivisorSumAP W X p a =
      ((p : ℂ) - 1)⁻¹ * smoothedDivisorCoprimeSum W X p + delta2w W X p (a : ZMod p) := by
  classical
  have : Fact p.Prime := ⟨hp⟩; have hp1_ne := prime_sub_one_ne_zero hp
  have hsupp := ((ArithmeticFunction.isSmoothMellinWeight_iff W).mp hW).2.1
  have hua : IsUnit (a : ZMod p) := (ZMod.isUnit_iff_coprime a p).mpr ha
  have htsum (P : ℕ → Prop) [DecidablePred P] :
      (∑' n : ℕ, if P n then (n.divisors.card : ℂ) * W ((n : ℝ) / X) else 0) =
        ∑ n ∈ Finset.Icc 1 ⌊2 * X⌋₊,
          (if P n then (n.divisors.card : ℂ) else 0) * W ((n : ℝ) / X) := by
    rw [← tsum_weight_eq_sum hsupp hX]; exact tsum_congr fun n ↦ by split_ifs <;> simp
  rw [smoothedDivisorSumAP_def, smoothedDivisorCoprimeSum_def, delta2w_def, htsum, htsum]
  simp_rw [fun χ : DirichletCharacter ℂ p ↦ tsum_weight_eq_sum hsupp hX
    (fun n ↦ (n.divisors.card : ℂ) * starRingEnd ℂ (χ (n : ZMod p)))]
  have hswap : (∑ χ ∈ primChars p, χ (a : ZMod p) * ∑ n ∈ Finset.Icc 1 ⌊2 * X⌋₊,
          ((n.divisors.card : ℂ) * starRingEnd ℂ (χ (n : ZMod p))) * W ((n : ℝ) / X)) =
      ∑ n ∈ Finset.Icc 1 ⌊2 * X⌋₊,
        (∑ χ ∈ primChars p, χ (a : ZMod p) * starRingEnd ℂ (χ (n : ZMod p))) *
          (n.divisors.card : ℂ) * W ((n : ℝ) / X) := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Finset.sum_mul, Finset.sum_mul]; exact Finset.sum_congr rfl fun χ _ ↦ by ring
  rw [hswap, ← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hsplit := Finset.add_sum_erase Finset.univ
    (fun χ : DirichletCharacter ℂ p ↦ χ (a : ZMod p) * starRingEnd ℂ (χ (n : ZMod p)))
    (Finset.mem_univ 1)
  rw [show Finset.univ.erase (1 : DirichletCharacter ℂ p) = primChars p by ext χ; simp,
    sum_allChars_mul_conj_nat ha, MulChar.one_apply hua, one_mul,
    show starRingEnd ℂ ((1 : DirichletCharacter ℂ p) (n : ZMod p)) =
      if Nat.Coprime n p then 1 else 0 from by
      by_cases hn : Nat.Coprime n p
      · simp [hn, MulChar.one_apply ((ZMod.isUnit_iff_coprime n p).mpr hn)]
      · simp [hn, MulChar.map_nonunit _ fun hu ↦ hn ((ZMod.isUnit_iff_coprime n p).mp hu)]]
    at hsplit
  rw [show ((if Nat.Coprime n p then (n.divisors.card : ℂ) else 0) * W ((n : ℝ) / X) +
        (∑ χ ∈ primChars p, χ (a : ZMod p) * starRingEnd ℂ (χ (n : ZMod p))) *
          (n.divisors.card : ℂ) * W ((n : ℝ) / X)) =
      ((if Nat.Coprime n p then (1 : ℂ) else 0) +
        ∑ χ ∈ primChars p, χ (a : ZMod p) * starRingEnd ℂ (χ (n : ZMod p))) *
          ((n.divisors.card : ℂ) * W ((n : ℝ) / X)) by split_ifs <;> ring, hsplit]
  by_cases hna : (n : ZMod p) = (a : ZMod p)
  · simp [hna, ← mul_assoc, inv_mul_cancel₀ hp1_ne]
  · simp [hna]

/-! ## Section 2: Analytic machinery (Mellin entirety, Gamma ratio, contour shift, $L$-series) -/

private lemma differentiable_mellin_of_isSmoothMellinWeight {W : ℝ → ℂ}
    (hW : ArithmeticFunction.IsSmoothMellinWeight W) : Differentiable ℂ (mellin W) := by
  obtain ⟨hW_smooth, hW_supp, _⟩ := (ArithmeticFunction.isSmoothMellinWeight_iff W).mp hW
  intro s
  refine mellin_differentiableAt_of_isBigO_rpow
    (hW_smooth.continuous.locallyIntegrable.locallyIntegrableOn _)
    (Asymptotics.IsBigO.of_bound 0 <| by
      filter_upwards [eventually_gt_atTop (2 : ℝ)] with x hx
      have hWx : W x = 0 := by by_contra hne; linarith [(hW_supp hne).2]
      simp [hWx] : W =O[atTop] (· ^ (-(|s.re| + 1)))) (by linarith [le_abs_self s.re])
    (Asymptotics.IsBigO.of_bound 0 <| by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
      have hWx : W x = 0 := by by_contra hne; linarith [(hW_supp hne).1, hx.2]
      simp [hWx] : W =O[𝓝[>] 0] (· ^ (-(-(|s.re| + 1))))) (by linarith [neg_abs_le s.re])

private lemma integrable_inv_one_add_abs_sq :
    Integrable (fun t : ℝ ↦ (1 + |t|) ^ (-(2 : ℤ))) volume := by
  refine integrable_inv_one_add_sq.mono'
    ((continuous_const.add continuous_abs).zpow₀ _ fun t ↦
      .inl (ne_of_gt (by linarith [abs_nonneg t] : (0 : ℝ) < 1 + |t|))).aestronglyMeasurable
    (Filter.Eventually.of_forall fun t ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), zpow_neg, zpow_two, ← sq]
  exact inv_anti₀ (by positivity) (by nlinarith [sq_abs t, abs_nonneg t])

private lemma vertical_integral_eq_of_inv_sq_bound {F : ℂ → ℂ} {σ₁ σ₂ C : ℝ} (hσ : σ₁ ≤ σ₂)
    (hcont : ContinuousOn F {s : ℂ | σ₁ ≤ s.re ∧ s.re ≤ σ₂})
    (hdiff : DifferentiableOn ℂ F {s : ℂ | σ₁ < s.re ∧ s.re < σ₂})
    (hbd : ∀ s : ℂ, σ₁ ≤ s.re → s.re ≤ σ₂ → ‖F s‖ ≤ C / (1 + |s.im|) ^ 2) :
    (∫ t : ℝ, F ((σ₁ : ℂ) + (t : ℂ) * I)) = ∫ t : ℝ, F ((σ₂ : ℂ) + (t : ℂ) * I) := by
  have hint_line : ∀ {σ : ℝ}, σ₁ ≤ σ → σ ≤ σ₂ → Complex.VerticalIntegrable F σ :=
    fun {σ} hlo hhi ↦ (integrable_inv_one_add_abs_sq.const_mul C).mono'
      (hcont.comp_continuous (continuous_const.add (continuous_ofReal.mul continuous_const))
        fun t ↦ by simp [hlo, hhi]).aestronglyMeasurable
      (Filter.Eventually.of_forall fun t ↦ by
        simpa [div_eq_mul_inv, zpow_neg] using hbd ((σ : ℂ) + (t : ℂ) * I)
          (by simp [hlo]) (by simp [hhi]))
  have hdecay : ∀ sgn : ℝ, |sgn| = 1 →
      Tendsto (fun T : ℝ ↦ ∫ x in σ₁..σ₂, ‖F ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * I)‖)
        atTop (𝓝 0) := fun sgn hsgn ↦ by
    refine squeeze_zero (g := fun T : ℝ ↦ (σ₂ - σ₁) * (C / (1 + |T|) ^ 2))
      (fun T ↦ intervalIntegral.integral_nonneg hσ fun _ _ ↦ norm_nonneg _) (fun T ↦ ?_) <| by
        simpa [mul_zero] using (tendsto_const_nhds.div_atTop
          ((tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).comp (tendsto_atTop_add_const_left
            atTop 1 (tendsto_abs_atTop_atTop.comp tendsto_id)))).const_mul (σ₂ - σ₁)
    calc ∫ x in σ₁..σ₂, ‖F ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * I)‖
        ≤ ∫ _ in σ₁..σ₂, C / (1 + |T|) ^ 2 :=
          intervalIntegral.integral_mono_on hσ
            ((hcont.norm.comp ((continuous_ofReal.add continuous_const).continuousOn)
              fun x hx ↦ by simp [hx.1, hx.2]).intervalIntegrable_of_Icc hσ)
            intervalIntegrable_const fun x hx ↦ by
              have him : |((x : ℂ) + ((sgn * T : ℝ) : ℂ) * I).im| = |T| := by simp [abs_mul, hsgn]
              rw [← him]; exact hbd _ (by simp [hx.1]) (by simp [hx.2])
      _ = (σ₂ - σ₁) * (C / (1 + |T|) ^ 2) := by rw [intervalIntegral.integral_const, smul_eq_mul]
  exact CriticalLineZeros.vertical_integral_eq_of_decay hσ hcont hdiff
    (hint_line le_rfl hσ) (hint_line hσ le_rfl)
    (by simpa using hdecay 1 (by norm_num))
    (by simpa [sub_eq_add_neg, neg_mul] using hdecay (-1) (by norm_num))

private noncomputable def gammaRatio (r : ℕ) (s : ℂ) : ℂ :=
  Complex.Gamma ((s + (r : ℂ)) / 2) / Complex.Gamma ((1 - s + (r : ℂ)) / 2)

private lemma norm_sin_le_exp_abs_im (z : ℂ) : ‖Complex.sin z‖ ≤ Real.exp |z.im| := by
  rw [Complex.sin]
  calc ‖(Complex.exp (-z * I) - Complex.exp (z * I)) * I / 2‖
      = ‖Complex.exp (-z * I) - Complex.exp (z * I)‖ / 2 := by
        rw [norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat]
    _ ≤ (‖Complex.exp (-z * I)‖ + ‖Complex.exp (z * I)‖) / 2 := by gcongr; exact norm_sub_le _ _
    _ = (Real.exp z.im + Real.exp (-z.im)) / 2 := by
        rw [Complex.norm_exp, Complex.norm_exp]; simp [Complex.mul_re]
    _ ≤ (Real.exp |z.im| + Real.exp |z.im|) / 2 := by
        gcongr; exacts [le_abs_self z.im, neg_le_abs z.im]
    _ = Real.exp |z.im| := by ring

private lemma gammaRatio_eq_mul_sin {r : ℕ} (hr : r ≤ 1) {s : ℂ} (hs : 0 < s.re) :
    gammaRatio r s = (Real.pi : ℂ)⁻¹ * Complex.Gamma ((s + (r : ℂ)) / 2) *
      Complex.Gamma ((1 + s - (r : ℂ)) / 2) *
      Complex.sin ((Real.pi : ℂ) * ((1 - s + (r : ℂ)) / 2)) := by
  dsimp [gammaRatio]; set z : ℂ := (1 - s + (r : ℂ)) / 2
  have h1z : 1 - z = (1 + s - (r : ℂ)) / 2 := by dsimp [z]; ring
  have hz_re : z.re < 1 := by
    have : (r : ℝ) ≤ 1 := by exact_mod_cast hr
    dsimp [z]; simp only [Complex.div_ofNat_re, add_re, sub_re, one_re, natCast_re]; linarith
  by_cases hneg : ∃ m : ℕ, z = -(m : ℂ)
  · obtain ⟨m, hm⟩ := hneg
    rw [hm, Complex.Gamma_neg_nat_eq_zero m, div_zero, mul_neg, Complex.sin_neg,
      mul_comm (Real.pi : ℂ) (m : ℂ), Complex.sin_nat_mul_pi, neg_zero, mul_zero]
  · push Not at hneg
    have hG_ne : Complex.Gamma z ≠ 0 := Complex.Gamma_ne_zero hneg
    have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hsin_ne : Complex.sin ((Real.pi : ℂ) * z) ≠ 0 := fun h0 ↦ by
      obtain ⟨k, hk⟩ := Complex.sin_eq_zero_iff.mp h0
      have hzk : z = (k : ℂ) := mul_left_cancel₀ hpi_ne (by rw [hk, mul_comm])
      have hk_lt : k < 1 := by
        have := congrArg Complex.re hzk; simp only [intCast_re] at this
        exact_mod_cast (show (k : ℝ) < 1 by linarith)
      exact hneg (-k).toNat (by rw [hzk]; exact_mod_cast show (k : ℤ) = -((-k).toNat : ℤ) by omega)
    have hrefl := Complex.Gamma_mul_Gamma_one_sub z; rw [h1z] at hrefl
    have h1 : Complex.Gamma z * (Complex.Gamma ((1 + s - (r : ℂ)) / 2) *
        Complex.sin ((Real.pi : ℂ) * z)) = (Real.pi : ℂ) := by
      rw [← mul_assoc, hrefl, div_mul_cancel₀ _ hsin_ne]
    rw [div_eq_iff hG_ne]
    calc Complex.Gamma ((s + (r : ℂ)) / 2)
        = (Real.pi : ℂ)⁻¹ * Complex.Gamma ((s + (r : ℂ)) / 2) * (Real.pi : ℂ) := by
          field_simp [hpi_ne]
      _ = (Real.pi : ℂ)⁻¹ * Complex.Gamma ((s + (r : ℂ)) / 2) *
            (Complex.Gamma z * (Complex.Gamma ((1 + s - (r : ℂ)) / 2) *
              Complex.sin ((Real.pi : ℂ) * z))) := by rw [h1]
      _ = _ := by ring

private lemma differentiableOn_gammaRatio {r : ℕ} (hr : r ≤ 1) :
    DifferentiableOn ℂ (gammaRatio r) {s : ℂ | 0 < s.re} := by
  refine DifferentiableOn.congr (f := fun s : ℂ ↦ (Real.pi : ℂ)⁻¹ *
      Complex.Gamma ((s + (r : ℂ)) / 2) * Complex.Gamma ((1 + s - (r : ℂ)) / 2) *
      Complex.sin ((Real.pi : ℂ) * ((1 - s + (r : ℂ)) / 2))) ?_
    (fun s hs ↦ gammaRatio_eq_mul_sin hr hs)
  intro s hs; have hs_pos : 0 < s.re := hs; have hr' : (r : ℝ) ≤ 1 := by exact_mod_cast hr
  have hG1 : DifferentiableAt ℂ (fun z : ℂ ↦ Complex.Gamma ((z + (r : ℂ)) / 2)) s :=
    (Complex.differentiableAt_Gamma _ fun m hm ↦ by
      have hre := congrArg Complex.re hm
      simp only [Complex.div_ofNat_re, add_re, natCast_re, neg_re] at hre
      linarith [Nat.cast_nonneg (α := ℝ) r, Nat.cast_nonneg (α := ℝ) m]).comp s
      ((differentiableAt_id.add (differentiableAt_const _)).div_const 2)
  have hG2 : DifferentiableAt ℂ (fun z : ℂ ↦ Complex.Gamma ((1 + z - (r : ℂ)) / 2)) s :=
    (Complex.differentiableAt_Gamma _ fun m hm ↦ by
      have hre := congrArg Complex.re hm
      simp only [Complex.div_ofNat_re, sub_re, add_re, one_re, natCast_re, neg_re] at hre
      linarith [Nat.cast_nonneg (α := ℝ) m]).comp s
      ((((differentiableAt_const _).add differentiableAt_id).sub
        (differentiableAt_const _)).div_const 2)
  have hsin : DifferentiableAt ℂ
      (fun z : ℂ ↦ Complex.sin ((Real.pi : ℂ) * ((1 - z + (r : ℂ)) / 2))) s :=
    Complex.differentiable_sin.differentiableAt.comp s ((differentiableAt_const _).mul
      ((((differentiableAt_const _).sub differentiableAt_id).add
        (differentiableAt_const _)).div_const 2))
  exact ((((differentiableAt_const _).mul hG1).mul hG2).mul hsin).differentiableWithinAt

private lemma exists_norm_gammaRatio_le_on_strip {r : ℕ} (hr : r ≤ 1) {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) :
    ∃ C : ℝ, 0 < C ∧ ∃ d : ℕ, ∀ s : ℂ, σ₁ ≤ s.re → s.re ≤ σ₂ →
      ‖gammaRatio r s‖ ≤ C * (1 + |s.im|) ^ d := by
  obtain ⟨C₁, hC₁, T₁, hT₁, hG₁⟩ :=
    CriticalLineZeros.exists_norm_Gamma_le_on_strip ((σ₁ + (r : ℝ)) / 2) ((σ₂ + (r : ℝ)) / 2)
  obtain ⟨C₂, hC₂, T₂, hT₂, hG₂⟩ :=
    CriticalLineZeros.exists_norm_Gamma_le_on_strip ((1 + σ₁ - (r : ℝ)) / 2)
      ((1 + σ₂ - (r : ℝ)) / 2)
  set T₀ : ℝ := max (2 * T₁) (2 * T₂)
  have hT₀ : 2 ≤ T₀ := le_trans (by linarith) (le_max_left _ _)
  obtain ⟨M, hM⟩ := ((isCompact_Icc (a := σ₁) (b := σ₂)).reProdIm
    (isCompact_Icc (a := -T₀) (b := T₀))).exists_bound_of_continuousOn
      ((differentiableOn_gammaRatio hr).continuousOn.mono fun s hs ↦ by
        change 0 < s.re; linarith [hs.1.1])
  set d : ℕ := Nat.ceil (max σ₂ 0); set C : ℝ := max (Real.pi⁻¹ * C₁ * C₂) (max M 0 + 1)
  refine ⟨C, by positivity, d, fun s hs₁ hs₂ ↦ ?_⟩
  rcases le_or_gt |s.im| T₀ with hsmall | hlarge
  · calc ‖gammaRatio r s‖ ≤ M := hM s ⟨⟨hs₁, hs₂⟩, abs_le.mp hsmall⟩
      _ ≤ C := le_trans (by linarith [le_max_left M 0]) (le_max_right _ _)
      _ ≤ C * (1 + |s.im|) ^ d :=
          le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by linarith [abs_nonneg s.im]))
  · rw [gammaRatio_eq_mul_sin hr (by linarith), norm_mul, norm_mul, norm_mul, norm_inv,
      Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    set u₁ : ℂ := (s + (r : ℂ)) / 2; set u₂ : ℂ := (1 + s - (r : ℂ)) / 2
    have hu₁_re : u₁.re = (s.re + (r : ℝ)) / 2 := by simp [u₁, Complex.div_ofNat_re]
    have hu₂_re : u₂.re = (1 + s.re - (r : ℝ)) / 2 := by simp [u₂, Complex.div_ofNat_re]
    have hu₁_im : |u₁.im| = |s.im| / 2 := by simp [u₁, Complex.div_ofNat_im, abs_div]
    have hu₂_im : |u₂.im| = |s.im| / 2 := by simp [u₂, Complex.div_ofNat_im, abs_div]
    have hb₁ := hG₁ u₁ ⟨by linarith, by linarith⟩
      (by rw [hu₁_im]; linarith [le_max_left (2 * T₁) (2 * T₂)])
    have hb₂ := hG₂ u₂ ⟨by linarith, by linarith⟩
      (by rw [hu₂_im]; linarith [le_max_right (2 * T₁) (2 * T₂)])
    rw [hu₁_im, hu₁_re] at hb₁; rw [hu₂_im, hu₂_re] at hb₂
    have hsin : ‖Complex.sin ((Real.pi : ℂ) * ((1 - s + (r : ℂ)) / 2))‖ ≤
        Real.exp ((Real.pi / 2) * |s.im|) := by
      have him : |((Real.pi : ℂ) * ((1 - s + (r : ℂ)) / 2)).im| = (Real.pi / 2) * |s.im| := by
        simp only [Complex.mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, Complex.div_ofNat_im,
          add_im, sub_im, one_im, natCast_im, zero_sub, abs_mul, abs_div, abs_neg,
          abs_of_pos Real.pi_pos, Nat.abs_ofNat]; ring
      rw [← him]; exact norm_sin_le_exp_abs_im _
    have hhalf_pos : (0 : ℝ) < |s.im| / 2 := by linarith
    have hexp_cancel : Real.exp (-(Real.pi / 2) * (|s.im| / 2)) *
        Real.exp (-(Real.pi / 2) * (|s.im| / 2)) * Real.exp ((Real.pi / 2) * |s.im|) = 1 := by
      rw [← Real.exp_add, ← Real.exp_add]; convert Real.exp_zero using 2; ring
    have hpow_comb : (|s.im| / 2) ^ ((s.re + (r : ℝ)) / 2 - 1 / 2) *
        (|s.im| / 2) ^ ((1 + s.re - (r : ℝ)) / 2 - 1 / 2) ≤ (1 + |s.im|) ^ d := by
      rw [← Real.rpow_add hhalf_pos, show ((s.re + (r : ℝ)) / 2 - 1 / 2) +
        ((1 + s.re - (r : ℝ)) / 2 - 1 / 2) = s.re - 1 / 2 by ring]
      refine le_trans (Real.rpow_le_rpow_of_exponent_le (x := |s.im| / 2) (y := s.re - 1 / 2)
        (z := (d : ℝ)) (by linarith) (by linarith [Nat.le_ceil (max σ₂ 0), le_max_left σ₂ 0])) ?_
      rw [Real.rpow_natCast]; exact pow_le_pow_left₀ hhalf_pos.le (by linarith [abs_nonneg s.im]) d
    calc Real.pi⁻¹ * ‖Complex.Gamma u₁‖ * ‖Complex.Gamma u₂‖ *
            ‖Complex.sin ((Real.pi : ℂ) * ((1 - s + (r : ℂ)) / 2))‖
        ≤ Real.pi⁻¹ * (C₁ * (|s.im| / 2) ^ ((s.re + (r : ℝ)) / 2 - 1 / 2) *
              Real.exp (-(Real.pi / 2) * (|s.im| / 2))) *
            (C₂ * (|s.im| / 2) ^ ((1 + s.re - (r : ℝ)) / 2 - 1 / 2) *
              Real.exp (-(Real.pi / 2) * (|s.im| / 2))) *
            Real.exp ((Real.pi / 2) * |s.im|) := by gcongr
      _ = (Real.pi⁻¹ * C₁ * C₂) * ((|s.im| / 2) ^ ((s.re + (r : ℝ)) / 2 - 1 / 2) *
              (|s.im| / 2) ^ ((1 + s.re - (r : ℝ)) / 2 - 1 / 2)) *
            (Real.exp (-(Real.pi / 2) * (|s.im| / 2)) * Real.exp (-(Real.pi / 2) * (|s.im| / 2)) *
              Real.exp ((Real.pi / 2) * |s.im|)) := by ring
      _ ≤ C * (1 + |s.im|) ^ d := by rw [hexp_cancel, mul_one]; gcongr; exact le_max_left _ _

private lemma summable_card_divisors_mul_rpow_neg {σ : ℝ} (hσ : 1 < σ) :
    Summable fun n : ℕ ↦ (n.divisors.card : ℝ) * (n : ℝ) ^ (-σ) := by
  obtain ⟨C, hC, hbd⟩ := TauCeti.exists_pos_card_divisors_le_rpow (by linarith : 0 < (σ - 1) / 2)
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
    ((Real.summable_nat_rpow.mpr (by linarith : -(1 + (σ - 1) / 2) < -1)).mul_left C)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Nat.divisors_zero, Finset.card_empty, Nat.cast_zero, zero_mul]; positivity
  · calc (n.divisors.card : ℝ) * (n : ℝ) ^ (-σ)
        ≤ (C * (n : ℝ) ^ ((σ - 1) / 2)) * (n : ℝ) ^ (-σ) := by gcongr; exact hbd n
      _ = C * (n : ℝ) ^ (-(1 + (σ - 1) / 2)) := by
          rw [mul_assoc, ← Real.rpow_add (Nat.cast_pos.mpr hn)]; congr 2; ring

private lemma LFunction_sq_eq_tsum_divisors {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 < s.re) :
    χ.LFunction s ^ 2 = ∑' n : ℕ, (n.divisors.card : ℂ) * χ (n : ZMod q) * (n : ℂ) ^ (-s) := by
  have hsum : LSeriesSummable (fun n : ℕ ↦ χ (n : ZMod q)) s :=
    LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun n _ ↦ χ.norm_le_one _) hs
  rw [sq, DirichletCharacter.LFunction_eq_LSeries χ hs, ← LSeries_convolution' hsum hsum, LSeries]
  refine tsum_congr fun n ↦ ?_; rw [LSeries.term_def]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hn.ne' h).elim), LSeries.convolution_def]; dsimp only
    rw [Nat.sum_divisorsAntidiagonal (fun d e ↦ χ (d : ZMod q) * χ (e : ZMod q)),
      Finset.sum_congr rfl (fun d hd ↦ by
        rw [← map_mul, ← Nat.cast_mul, Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)]),
      Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv, ← Complex.cpow_neg]

private noncomputable def tailCoeff {p : ℕ} (χ : DirichletCharacter ℂ p) (n : ℕ) : ℂ :=
  if p < n then (n.divisors.card : ℂ) * χ (n : ZMod p) else 0

private lemma norm_tailCoeff_term_le {p : ℕ} (χ : DirichletCharacter ℂ p) (s : ℂ) (n : ℕ) :
    ‖LSeries.term (tailCoeff χ) s n‖ ≤
      if p < n then (n.divisors.card : ℝ) * (n : ℝ) ^ (-s.re) else 0 := by
  rw [LSeries.term_def]; dsimp [tailCoeff]
  by_cases hn : n = 0
  · subst hn; simp
  · by_cases hpn : p < n
    · rw [ite_eq_right_iff.mpr (fun h ↦ (hn h).elim), ite_eq_left_iff.mpr (fun h ↦ (h hpn).elim),
        ite_eq_left_iff.mpr (fun h ↦ (h hpn).elim), norm_div, norm_mul, Complex.norm_natCast,
        Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn), div_eq_mul_inv,
        ← Real.rpow_neg (Nat.cast_nonneg n)]
      simpa [mul_one] using mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (χ.norm_le_one (n : ZMod p)) (Nat.cast_nonneg _))
        (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    · simp [hn, hpn]

private lemma summable_tail_term {p : ℕ} (χ : DirichletCharacter ℂ p) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (tailCoeff χ) s :=
  (summable_card_divisors_mul_rpow_neg hs).of_norm_bounded fun n ↦
    (norm_tailCoeff_term_le χ s n).trans <| by
      by_cases h : p < n
      · simp only [h, ↓reduceIte, le_rfl]
      · simp only [h, ↓reduceIte]; positivity

private lemma differentiableOn_LSeries_tailCoeff {p : ℕ} (χ : DirichletCharacter ℂ p) :
    DifferentiableOn ℂ (LSeries (tailCoeff χ)) {s : ℂ | 1 < s.re} :=
  (LSeries_differentiableOn (tailCoeff χ)).mono fun _ hs ↦ lt_of_le_of_lt
    (LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun _ hy ↦
      summable_tail_term χ (by simpa using hy)) (by exact_mod_cast hs)

private lemma LFunction_sq_eq_Ico_add_tail {p : ℕ} [Fact p.Prime] (χ : DirichletCharacter ℂ p)
    {s : ℂ} (hs : 1 < s.re) :
    χ.LFunction s ^ 2 =
      (∑ n ∈ Finset.Ico 1 p, (n.divisors.card : ℂ) * χ (n : ZMod p) * (n : ℂ) ^ (-s)) +
        LSeries (tailCoeff χ) s := by
  rw [LFunction_sq_eq_tsum_divisors χ hs, LSeries]
  have hsum_all : Summable fun n : ℕ ↦ (n.divisors.card : ℂ) * χ (n : ZMod p) * (n : ℂ) ^ (-s) :=
    (summable_card_divisors_mul_rpow_neg hs).of_norm_bounded fun n ↦ by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_natCast_cpow_of_pos hn, neg_re]
        simpa [mul_one] using mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (χ.norm_le_one (n : ZMod p)) (Nat.cast_nonneg _))
          (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have htail_eq : (∑' n : ℕ, LSeries.term (tailCoeff χ) s n) = ∑' n : ℕ,
      if n ∈ Finset.Ico 1 p then 0 else (n.divisors.card : ℂ) * χ (n : ZMod p) * (n : ℂ) ^ (-s) :=
    tsum_congr fun n ↦ by
      rw [LSeries.term_def]; dsimp [tailCoeff]
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · by_cases hlt : n < p
        · simp [hn.ne', Finset.mem_Ico.mpr ⟨hn, hlt⟩, show ¬ p < n by omega]
        · have hmem : n ∉ Finset.Ico 1 p := fun h ↦ hlt (Finset.mem_Ico.mp h).2
          by_cases heq : n = p
          · subst heq
            have : Nontrivial (ZMod n) := ZMod.nontrivial_iff.mpr (Fact.out : n.Prime).ne_one
            simp [hn.ne', hmem, MulChar.map_nonunit χ not_isUnit_zero]
          · simp [hn.ne', hmem, show p < n by omega, div_eq_mul_inv, ← Complex.cpow_neg]
  have hsum_lo : Summable fun n : ℕ ↦ if n ∈ Finset.Ico 1 p then
      (n.divisors.card : ℂ) * χ (n : ZMod p) * (n : ℂ) ^ (-s) else 0 :=
    summable_of_ne_finset_zero (s := Finset.Ico 1 p) fun n hn ↦ by simp [hn]
  rw [htail_eq, show (∑ n ∈ Finset.Ico 1 p, (n.divisors.card : ℂ) * χ (n : ZMod p) * (n : ℂ) ^ (-s))
      = ∑' n : ℕ, if n ∈ Finset.Ico 1 p then (n.divisors.card : ℂ) * χ (n : ZMod p) * (n : ℂ) ^ (-s)
        else 0 from by
    rw [tsum_eq_sum (s := Finset.Ico 1 p) (fun n hn ↦ by simp [hn])]
    exact Finset.sum_congr rfl fun n hn ↦ by simp [hn],
    ← hsum_lo.tsum_add ((hsum_all.sub hsum_lo).congr fun n ↦ by
      by_cases h : n ∈ Finset.Ico 1 p <;> simp [h])]
  exact tsum_congr fun n ↦ by by_cases h : n ∈ Finset.Ico 1 p <;> simp [h]

private lemma norm_LSeries_tailCoeff_le_strip {p : ℕ} (χ : DirichletCharacter ℂ p)
    {σ : ℝ} (hσ : 1 < σ) {s : ℂ} (hs : σ ≤ s.re) :
    ‖LSeries (tailCoeff χ) s‖ ≤ ∑' n : ℕ, (n.divisors.card : ℝ) * (n : ℝ) ^ (-σ) := by
  have hsum_term := summable_tail_term χ (lt_of_lt_of_le hσ hs)
  refine (norm_tsum_le_tsum_norm hsum_term.norm).trans
    (hsum_term.norm.tsum_le_tsum (fun n ↦ (norm_tailCoeff_term_le χ s n).trans ?_)
      (summable_card_divisors_mul_rpow_neg hσ))
  split_ifs with hpn
  · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
    gcongr
  · positivity

private lemma exists_norm_LSeries_tailCoeff_le_rpow :
    ∃ K : ℝ, 0 < K ∧
      ∀ {p : ℕ} [Fact p.Prime] (χ : DirichletCharacter ℂ p) {s : ℂ}, 3 ≤ s.re →
        ‖LSeries (tailCoeff χ) s‖ ≤ K * (p : ℝ) ^ (5 / 2 - s.re) := by
  obtain ⟨C, hC, hdiv⟩ := TauCeti.exists_pos_card_divisors_le_rpow (by norm_num : (0 : ℝ) < 1 / 2)
  have hsum2 : Summable fun n : ℕ ↦ (n : ℝ) ^ (-(2 : ℝ)) := Real.summable_nat_rpow.mpr (by norm_num)
  set S₂ : ℝ := ∑' n : ℕ, (n : ℝ) ^ (-(2 : ℝ))
  have hS₂_pos : 0 < S₂ := lt_of_lt_of_le (by norm_num : (0 : ℝ) < ((1 : ℕ) : ℝ) ^ (-(2 : ℝ)))
    (hsum2.le_tsum 1 fun k _ ↦ Real.rpow_nonneg (Nat.cast_nonneg k) _)
  refine ⟨C * S₂, by positivity, fun {p} _ χ {s} hs ↦ ?_⟩
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hsum_term := summable_tail_term χ (by linarith)
  calc ‖∑' n : ℕ, LSeries.term (tailCoeff χ) s n‖
      ≤ ∑' n : ℕ, ‖LSeries.term (tailCoeff χ) s n‖ := norm_tsum_le_tsum_norm hsum_term.norm
    _ ≤ ∑' n : ℕ, (C * (p : ℝ) ^ (5 / 2 - s.re)) * (n : ℝ) ^ (-(2 : ℝ)) := by
        refine hsum_term.norm.tsum_le_tsum
          (fun n ↦ (norm_tailCoeff_term_le χ s n).trans ?_) (hsum2.mul_left _)
        split_ifs with hpn
        · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
          have hstep : (n : ℝ) ^ (5 / 2 - s.re) ≤ (p : ℝ) ^ (5 / 2 - s.re) :=
            Real.rpow_le_rpow_of_nonpos hp_pos (by exact_mod_cast hpn.le) (by linarith)
          calc (n.divisors.card : ℝ) * (n : ℝ) ^ (-s.re)
              ≤ (C * (n : ℝ) ^ (1 / 2 : ℝ)) * (n : ℝ) ^ (-s.re) := by gcongr; exact hdiv n
            _ = C * ((n : ℝ) ^ (5 / 2 - s.re) * (n : ℝ) ^ (-(2 : ℝ))) := by
                rw [mul_assoc, ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]; congr 2; ring
            _ ≤ (C * (p : ℝ) ^ (5 / 2 - s.re)) * (n : ℝ) ^ (-(2 : ℝ)) := by rw [mul_assoc]; gcongr
        · positivity
    _ = (C * S₂) * (p : ℝ) ^ (5 / 2 - s.re) := by rw [tsum_mul_left]; dsimp [S₂]; ring

/-! ## Section 3: Dual Mellin--Gamma kernel and Kloosterman contour integrals -/

/-- Parity-indexed dual Mellin--Gamma kernel (`r = 0` even, `r = 1` odd) from `eq:645c`. -/
noncomputable def dualKernel (r : ℕ) (W : ℝ → ℂ) (X : ℝ) (p : ℕ) (s : ℂ) : ℂ :=
  mellin W (1 - s) * (((X : ℂ) / ((p : ℂ) ^ 2)) ^ (1 - s)) *
    ((Complex.I ^ r) * (Real.pi : ℂ) ^ ((1 / 2 : ℂ) - s) *
      (Complex.Gamma ((s + (r : ℂ)) / 2) / Complex.Gamma ((1 - s + (r : ℂ)) / 2))) ^ 2

theorem dualKernel_def (r : ℕ) (W : ℝ → ℂ) (X : ℝ) (p : ℕ) (s : ℂ) :
    dualKernel r W X p s =
      mellin W (1 - s) * (((X : ℂ) / ((p : ℂ) ^ 2)) ^ (1 - s)) *
        ((Complex.I ^ r) * (Real.pi : ℂ) ^ ((1 / 2 : ℂ) - s) *
          (Complex.Gamma ((s + (r : ℂ)) / 2) / Complex.Gamma ((1 - s + (r : ℂ)) / 2))) ^ 2 := by
  rfl

/-- Kloosterman-weighted vertical contour integral on `Re(s) = σ` summed over $N_1 < n < N_2$. -/
noncomputable def kloostermanDualIntegral (r : ℕ) (W : ℝ → ℂ) (σ X : ℝ) (p : ℕ) (a : ℤ)
    (N₁ N₂ : ℕ) : ℂ :=
  (2 * Real.pi : ℂ)⁻¹ *
    ∫ t : ℝ,
      let s : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
      dualKernel r W X p s *
        ∑ n ∈ Finset.Ioo N₁ N₂,
          (n.divisors.card : ℂ) * Int.kloostermanSum 1 (a * (n : ℤ)) p / (n : ℂ) ^ s

theorem kloostermanDualIntegral_def (r : ℕ) (W : ℝ → ℂ) (σ X : ℝ) (p : ℕ) (a : ℤ)
    (N₁ N₂ : ℕ) :
    kloostermanDualIntegral r W σ X p a N₁ N₂ =
      (2 * Real.pi : ℂ)⁻¹ *
        ∫ t : ℝ,
          let s : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
          dualKernel r W X p s *
            ∑ n ∈ Finset.Ioo N₁ N₂,
              (n.divisors.card : ℂ) * Int.kloostermanSum 1 (a * (n : ℤ)) p / (n : ℂ) ^ s := by
  rfl

private lemma dualKernel_eq_factorized (r : ℕ) (W : ℝ → ℂ) {X : ℝ} (hX : 0 < X)
    {p : ℕ} (hp : 0 < p) (s : ℂ) :
    dualKernel r W X p s = mellin W (1 - s) * (X : ℂ) ^ (1 - s) *
      ((Complex.I ^ r) * (Real.pi : ℂ) ^ ((1 / 2 : ℂ) - s) * (p : ℂ) ^ (s - 1) *
        gammaRatio r s) ^ 2 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hq_pos : 0 < X / (p : ℝ) ^ 2 := div_pos hX (sq_pos_of_pos hp_pos)
  rw [dualKernel_def, show ((X : ℂ) / ((p : ℂ) ^ 2)) ^ (1 - s) =
      (X : ℂ) ^ (1 - s) * ((p : ℂ) ^ (s - 1)) ^ 2 from by
    rw [show ((X : ℂ) / ((p : ℂ) ^ 2)) = ((X / (p : ℝ) ^ 2 : ℝ) : ℂ) by push_cast; rfl,
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hq_pos.ne'),
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hX.ne'),
      show (p : ℂ) = ((p : ℝ) : ℂ) by norm_cast,
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hp_pos.ne'),
      ← Complex.ofReal_log hq_pos.le, ← Complex.ofReal_log hX.le, ← Complex.ofReal_log hp_pos.le,
      Real.log_div hX.ne' (sq_pos_of_pos hp_pos).ne', Real.log_pow, sq,
      ← Complex.exp_add, ← Complex.exp_add]
    congr 1; push_cast; ring]
  dsimp [gammaRatio]; ring

/-- The dual Mellin--Gamma kernel `dualKernel r W X p` is holomorphic on $\mathrm{Re}(s) > 0$
for `r ≤ 1`, `0 < X`, and `0 < p`. -/
theorem differentiableOn_dualKernel {r : ℕ} (hr : r ≤ 1)
    {W : ℝ → ℂ} (hW : ArithmeticFunction.IsSmoothMellinWeight W)
    {X : ℝ} (hX : 0 < X) {p : ℕ} (hp : 0 < p) :
    DifferentiableOn ℂ (dualKernel r W X p) {s : ℂ | 0 < s.re} := by
  have hbase_ne : ((X : ℂ) / ((p : ℂ) ^ 2)) ≠ 0 :=
    div_ne_zero (Complex.ofReal_ne_zero.mpr hX.ne') (pow_ne_zero 2 (Nat.cast_ne_zero.mpr hp.ne'))
  have hM : Differentiable ℂ (fun s : ℂ ↦ mellin W (1 - s)) :=
    (differentiable_mellin_of_isSmoothMellinWeight hW).comp
      ((differentiable_const _).sub differentiable_id)
  have hXpow : Differentiable ℂ (fun s : ℂ ↦ ((X : ℂ) / ((p : ℂ) ^ 2)) ^ (1 - s)) :=
    ((differentiable_const _).sub differentiable_id).const_cpow (.inl hbase_ne)
  have hpi : Differentiable ℂ (fun s : ℂ ↦ (Real.pi : ℂ) ^ ((1 / 2 : ℂ) - s)) :=
    ((differentiable_const _).sub differentiable_id).const_cpow
      (.inl (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
  exact ((hM.differentiableOn.mul hXpow.differentiableOn).mul
    ((((differentiableOn_const _).mul hpi.differentiableOn).mul
      (differentiableOn_gammaRatio hr)).pow 2)).congr fun s _ ↦ dualKernel_def r W X p s

private lemma rpow_le_max_endpoints {b x σ₁ σ₂ : ℝ} (hb : 0 < b) (h₁ : σ₁ ≤ x) (h₂ : x ≤ σ₂) :
    b ^ x ≤ max (b ^ σ₁) (b ^ σ₂) := by
  rcases le_total 1 b with hb1 | hb1
  · exact (Real.rpow_le_rpow_of_exponent_le hb1 h₂).trans (le_max_right _ _)
  · exact (Real.rpow_le_rpow_of_exponent_ge hb hb1 h₁).trans (le_max_left _ _)

/-- Uniform vertical decay of `dualKernel r W X p` on any closed strip `σ₁ ≤ Re(s) ≤ σ₂`
with `0 < σ₁`, uniformly in `X > 0` and `p > 0`. -/
theorem exists_norm_dualKernel_le {r : ℕ} (hr : r ≤ 1)
    {W : ℝ → ℂ} (hW : ArithmeticFunction.IsSmoothMellinWeight W)
    {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (ℓ : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {X : ℝ}, 0 < X → ∀ {p : ℕ}, 0 < p → ∀ s : ℂ, σ₁ ≤ s.re → s.re ≤ σ₂ →
        ‖dualKernel r W X p s‖ ≤ C * (X / (p : ℝ) ^ 2) ^ (1 - s.re) / (1 + |s.im|) ^ ℓ := by
  obtain ⟨_, _, hW_dec⟩ := (ArithmeticFunction.isSmoothMellinWeight_iff W).mp hW
  obtain ⟨C_G, hC_G, d, hG⟩ := exists_norm_gammaRatio_le_on_strip hr (σ₂ := σ₂) hσ₁
  obtain ⟨C_W, hC_W, hM⟩ := hW_dec (max |1 - σ₁| |1 - σ₂| + 1) (by positivity) (ℓ + 2 * d)
  set C_π : ℝ := max (Real.pi ^ (1 / 2 - σ₂)) (Real.pi ^ (1 / 2 - σ₁))
  have hC_π : 0 < C_π := lt_of_lt_of_le (Real.rpow_pos_of_pos Real.pi_pos _) (le_max_left _ _)
  refine ⟨C_W * (C_π * C_G) ^ 2, by positivity, fun {X} hX {p} hp s hs₁ hs₂ ↦ ?_⟩
  have hq_pos : 0 < X / (p : ℝ) ^ 2 := div_pos hX (sq_pos_of_pos (Nat.cast_pos.mpr hp))
  have hM_bd : ‖mellin W (1 - s)‖ ≤ C_W / (1 + |s.im|) ^ (ℓ + 2 * d) := by
    simpa using hM (1 - s) (by
      rw [show (1 - s).re = 1 - s.re by simp, abs_le]
      exact ⟨by linarith [neg_abs_le (1 - σ₂), le_max_right |1 - σ₁| |1 - σ₂|],
        by linarith [le_abs_self (1 - σ₁), le_max_left |1 - σ₁| |1 - σ₂|]⟩)
  have hinner_bd : ‖(Complex.I ^ r) * (Real.pi : ℂ) ^ ((1 / 2 : ℂ) - s) * gammaRatio r s‖ ≤
      C_π * C_G * (1 + |s.im|) ^ d := by
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul, mul_assoc]
    refine mul_le_mul ?_ (hG s hs₁ hs₂) (norm_nonneg _) hC_π.le
    rw [Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos,
      show ((1 / 2 : ℂ) - s).re = 1 / 2 - s.re by simp]
    exact rpow_le_max_endpoints Real.pi_pos (by linarith) (by linarith)
  have hden_pos : (0 : ℝ) < (1 + |s.im|) := by positivity
  rw [dualKernel_def, norm_mul, norm_mul,
    show ‖((X : ℂ) / ((p : ℂ) ^ 2)) ^ (1 - s)‖ = (X / (p : ℝ) ^ 2) ^ (1 - s.re) from by
      rw [show ((X : ℂ) / ((p : ℂ) ^ 2)) = ((X / (p : ℝ) ^ 2 : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_cpow_eq_rpow_re_of_pos hq_pos]; simp, norm_pow]
  change ‖mellin W (1 - s)‖ * (X / (p : ℝ) ^ 2) ^ (1 - s.re) *
      ‖(Complex.I ^ r) * (Real.pi : ℂ) ^ ((1 / 2 : ℂ) - s) * gammaRatio r s‖ ^ 2 ≤ _
  calc ‖mellin W (1 - s)‖ * (X / (p : ℝ) ^ 2) ^ (1 - s.re) *
          ‖(Complex.I ^ r) * (Real.pi : ℂ) ^ ((1 / 2 : ℂ) - s) * gammaRatio r s‖ ^ 2
      ≤ (C_W / (1 + |s.im|) ^ (ℓ + 2 * d)) * (X / (p : ℝ) ^ 2) ^ (1 - s.re) *
          (C_π * C_G * (1 + |s.im|) ^ d) ^ 2 := by gcongr
    _ = C_W * (C_π * C_G) ^ 2 * (X / (p : ℝ) ^ 2) ^ (1 - s.re) / (1 + |s.im|) ^ ℓ := by
        rw [mul_pow, ← pow_mul, pow_add, mul_comm d 2]
        field_simp [pow_ne_zero _ hden_pos.ne']

private lemma differentiable_dirichletFinsetSum {S : Finset ℕ} (hS : ∀ n ∈ S, 0 < n)
    (c : ℕ → ℂ) : Differentiable ℂ (fun s : ℂ ↦ ∑ n ∈ S, c n / (n : ℂ) ^ s) :=
  Differentiable.fun_sum fun n hn ↦ by
    have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (hS n hn).ne'
    exact (differentiable_const _).div (differentiable_id.const_cpow (.inl hn0))
      fun _ ↦ Complex.cpow_ne_zero_iff.mpr (.inl hn0)

/-- Contour-shift invariance of `kloostermanDualIntegral` between vertical lines
$0 < \sigma_1 \le \sigma_2$. -/
theorem kloostermanDualIntegral_eq_of_contour_shift {r : ℕ} (hr : r ≤ 1)
    {W : ℝ → ℂ} (hW : ArithmeticFunction.IsSmoothMellinWeight W)
    {σ₁ σ₂ X : ℝ} (hσ₁ : 0 < σ₁) (hσ : σ₁ ≤ σ₂) (hX : 0 < X)
    {p : ℕ} (hp : 0 < p) (a : ℤ) (N₁ N₂ : ℕ) :
    kloostermanDualIntegral r W σ₁ X p a N₁ N₂ =
      kloostermanDualIntegral r W σ₂ X p a N₁ N₂ := by
  rw [kloostermanDualIntegral_def, kloostermanDualIntegral_def]; congr 1
  set S : ℂ → ℂ := fun s ↦ ∑ n ∈ Finset.Ioo N₁ N₂,
    (n.divisors.card : ℂ) * Int.kloostermanSum 1 (a * (n : ℤ)) p / (n : ℂ) ^ s
  have hF_diff : DifferentiableOn ℂ (fun s ↦ dualKernel r W X p s * S s) {s : ℂ | 0 < s.re} :=
    (differentiableOn_dualKernel hr hW hX hp).mul
      (differentiable_dirichletFinsetSum
        (fun n hn ↦ Nat.lt_of_le_of_lt (Nat.zero_le N₁) (Finset.mem_Ioo.mp hn).1)
        _).differentiableOn
  obtain ⟨C_K, hC_K, hK⟩ := exists_norm_dualKernel_le hr hW (σ₂ := σ₂) hσ₁ 2
  have hq_pos : 0 < X / (p : ℝ) ^ 2 := div_pos hX (sq_pos_of_pos (Nat.cast_pos.mpr hp))
  set M_q : ℝ := max ((X / (p : ℝ) ^ 2) ^ (1 - σ₂)) ((X / (p : ℝ) ^ 2) ^ (1 - σ₁))
  set M_S : ℝ := ∑ n ∈ Finset.Ioo N₁ N₂,
    (n.divisors.card : ℝ) * ‖Int.kloostermanSum 1 (a * (n : ℤ)) p‖
  refine vertical_integral_eq_of_inv_sq_bound (C := C_K * M_q * M_S) hσ
    (hF_diff.continuousOn.mono fun s hs ↦ by change 0 < s.re; linarith [hs.1])
    (hF_diff.mono fun s hs ↦ by change 0 < s.re; linarith [hs.1]) fun s hs₁ hs₂ ↦ ?_
  have hS_bd : ‖S s‖ ≤ M_S := (norm_sum_le _ _).trans <| Finset.sum_le_sum fun n hn ↦ by
    have hn_pos : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le N₁) (Finset.mem_Ioo.mp hn).1
    rw [norm_div, norm_mul, Complex.norm_natCast, Complex.norm_natCast_cpow_of_pos hn_pos]
    exact div_le_self (by positivity) (Real.one_le_rpow (by exact_mod_cast hn_pos) (by linarith))
  have hM_q_nn : 0 ≤ M_q := le_trans (Real.rpow_nonneg hq_pos.le _) (le_max_left _ _)
  rw [norm_mul]
  calc ‖dualKernel r W X p s‖ * ‖S s‖
      ≤ (C_K * (X / (p : ℝ) ^ 2) ^ (1 - s.re) / (1 + |s.im|) ^ 2) * M_S := by
        gcongr; exact hK hX hp s hs₁ hs₂
    _ ≤ (C_K * M_q / (1 + |s.im|) ^ 2) * M_S := by
        gcongr; exact rpow_le_max_endpoints hq_pos (by linarith) (by linarith)
    _ = C_K * M_q * M_S / (1 + |s.im|) ^ 2 := by ring

private lemma integrable_dualKernel_mul {r : ℕ} (hr : r ≤ 1)
    {W : ℝ → ℂ} (hW : ArithmeticFunction.IsSmoothMellinWeight W)
    {σ X : ℝ} (hσ : 0 < σ) (hX : 0 < X) {p : ℕ} (hp : 0 < p)
    {g : ℂ → ℂ} (hg : ContinuousOn g {z : ℂ | z.re = σ})
    {M : ℝ} (hM : ∀ t : ℝ, ‖g ((σ : ℂ) + (t : ℂ) * I)‖ ≤ M) :
    Integrable (fun t : ℝ ↦ dualKernel r W X p ((σ : ℂ) + (t : ℂ) * I) *
      g ((σ : ℂ) + (t : ℂ) * I)) volume := by
  obtain ⟨C_K, _, hK⟩ := exists_norm_dualKernel_le hr hW (σ₁ := σ) (σ₂ := σ) hσ 2
  have hs_c : Continuous (fun t : ℝ ↦ (σ : ℂ) + (t : ℂ) * I) :=
    continuous_const.add (continuous_ofReal.mul continuous_const)
  have hcont := ((differentiableOn_dualKernel hr hW hX hp).continuousOn.comp_continuous hs_c
      fun t ↦ by change 0 < ((σ : ℂ) + (t : ℂ) * I).re; simp [hσ]).mul
    (hg.comp_continuous hs_c fun t ↦ by simp)
  refine (integrable_inv_one_add_abs_sq.const_mul
      (C_K * (X / (p : ℝ) ^ 2) ^ (1 - σ) * max M 0)).mono'
    hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun t ↦ ?_)
  have hdk := hK hX hp ((σ : ℂ) + (t : ℂ) * I) (by simp) (by simp)
  simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
    add_zero, add_im, mul_im, zero_add] at hdk
  rw [norm_mul]
  calc ‖dualKernel r W X p ((σ : ℂ) + (t : ℂ) * I)‖ * ‖g ((σ : ℂ) + (t : ℂ) * I)‖
      ≤ (C_K * (X / (p : ℝ) ^ 2) ^ (1 - σ) / (1 + |t|) ^ 2) * max M 0 :=
        mul_le_mul hdk ((hM t).trans (le_max_left _ _)) (norm_nonneg _) ((norm_nonneg _).trans hdk)
    _ = _ := by rw [div_eq_mul_inv, zpow_neg]; norm_cast; ring

private lemma norm_integral_dualKernel_mul_le {r : ℕ} (hr : r ≤ 1)
    {W : ℝ → ℂ} (hW : ArithmeticFunction.IsSmoothMellinWeight W)
    {σ X C_K : ℝ} (hσ : 0 < σ) (hX : 0 < X) {p : ℕ} (hp : 0 < p)
    (hK : ∀ t : ℝ, ‖dualKernel r W X p ((σ : ℂ) + (t : ℂ) * I)‖ ≤
      C_K * (X / (p : ℝ) ^ 2) ^ (1 - σ) / (1 + |t|) ^ 2)
    {g : ℂ → ℂ} (hg : ContinuousOn g {z : ℂ | z.re = σ})
    {M : ℝ} (hM : ∀ t : ℝ, ‖g ((σ : ℂ) + (t : ℂ) * I)‖ ≤ M) :
    ‖∫ t : ℝ, dualKernel r W X p ((σ : ℂ) + (t : ℂ) * I) * g ((σ : ℂ) + (t : ℂ) * I)‖ ≤
      C_K * (X / (p : ℝ) ^ 2) ^ (1 - σ) * M * ∫ t : ℝ, (1 + |t|) ^ (-(2 : ℤ)) := by
  calc ‖∫ t : ℝ, _‖ ≤ ∫ t : ℝ, ‖_‖ := MeasureTheory.norm_integral_le_integral_norm _
    _ ≤ ∫ t : ℝ, (C_K * (X / (p : ℝ) ^ 2) ^ (1 - σ) * M) * (1 + |t|) ^ (-(2 : ℤ)) :=
        MeasureTheory.integral_mono (integrable_dualKernel_mul hr hW hσ hX hp hg hM).norm
          (integrable_inv_one_add_abs_sq.const_mul _) fun t ↦ by
            rw [norm_mul]
            calc ‖dualKernel r W X p ((σ : ℂ) + (t : ℂ) * I)‖ * ‖g ((σ : ℂ) + (t : ℂ) * I)‖
                ≤ (C_K * (X / (p : ℝ) ^ 2) ^ (1 - σ) / (1 + |t|) ^ 2) * M :=
                  mul_le_mul (hK t) (hM t) (norm_nonneg _) ((norm_nonneg _).trans (hK t))
              _ = _ := by rw [div_eq_mul_inv, zpow_neg]; norm_cast; ring
    _ = _ := MeasureTheory.integral_const_mul _ _

private lemma sum_Ico_mul_integral_dualKernel {r : ℕ} (hr : r ≤ 1)
    {W : ℝ → ℂ} (hW : ArithmeticFunction.IsSmoothMellinWeight W)
    {ε X : ℝ} (hε : 0 < ε) (hX : 0 < X) {p : ℕ} (hp : 0 < p) (c : ℕ → ℂ) :
    (∑ n ∈ Finset.Ico 1 p, c n * ∫ t : ℝ,
          let s : ℂ := ((1 + ε : ℝ) : ℂ) + (t : ℂ) * Complex.I
          dualKernel r W X p s * (n : ℂ) ^ (-s)) =
      ∫ t : ℝ, let s : ℂ := ((1 + ε : ℝ) : ℂ) + (t : ℂ) * Complex.I
        dualKernel r W X p s * ∑ n ∈ Finset.Ico 1 p, c n / (n : ℂ) ^ s := by
  set s : ℝ → ℂ := fun t ↦ ((1 + ε : ℝ) : ℂ) + (t : ℂ) * Complex.I
  have hint_n : ∀ n ∈ Finset.Ico 1 p,
      Integrable (fun t : ℝ ↦ c n * (dualKernel r W X p (s t) * (n : ℂ) ^ (-s t))) volume :=
    fun n hn ↦ by
      have hn_pos : 0 < n := (Finset.mem_Ico.mp hn).1
      exact (integrable_dualKernel_mul hr hW (by linarith) hX hp
        (continuous_neg.const_cpow (.inl (Nat.cast_ne_zero.mpr hn_pos.ne'))).continuousOn
        (M := (n : ℝ) ^ (-(1 + ε))) fun t ↦ by
          rw [Complex.norm_natCast_cpow_of_pos hn_pos]; simp).const_mul _
  calc (∑ n ∈ Finset.Ico 1 p, c n * ∫ t : ℝ, dualKernel r W X p (s t) * (n : ℂ) ^ (-s t))
      = ∑ n ∈ Finset.Ico 1 p, ∫ t : ℝ, c n * (dualKernel r W X p (s t) * (n : ℂ) ^ (-s t)) :=
        Finset.sum_congr rfl fun n _ ↦ (MeasureTheory.integral_const_mul _ _).symm
    _ = ∫ t : ℝ, ∑ n ∈ Finset.Ico 1 p, c n * (dualKernel r W X p (s t) * (n : ℂ) ^ (-s t)) :=
        (MeasureTheory.integral_finsetSum _ hint_n).symm
    _ = ∫ t : ℝ, dualKernel r W X p (s t) * ∑ n ∈ Finset.Ico 1 p, c n / (n : ℂ) ^ (s t) :=
        MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t ↦ by
          dsimp only; rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun n _ ↦ by rw [Complex.cpow_neg, div_eq_mul_inv]; ring)

/-! ## Section 4: Mellin inversion, contour shift, functional equation, and tail truncation -/

private lemma charParity_le_one {p : ℕ} (χ : DirichletCharacter ℂ p) : charParity χ ≤ 1 := by
  rcases χ.even_or_odd with h | h <;> simp [h]

private lemma cpow_nat_div_real_neg {X : ℝ} (hX : 0 < X) {n : ℕ} (hn : 0 < n) (s : ℂ) :
    (((n : ℝ) / X : ℂ) ^ (-s)) = (X : ℂ) ^ s * (n : ℂ) ^ (-s) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [show ((n : ℝ) / X : ℂ) = (((n : ℝ) / X : ℝ) : ℂ) by push_cast; rfl,
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (div_pos hn_pos hX).ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hX.ne'),
    show (n : ℂ) = ((n : ℝ) : ℂ) by norm_cast,
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hn_pos.ne'),
    ← Complex.ofReal_log (div_pos hn_pos hX).le, ← Complex.ofReal_log hX.le,
    ← Complex.ofReal_log hn_pos.le, Real.log_div hn_pos.ne' hX.ne', ← Complex.exp_add]
  congr 1; push_cast; ring

private lemma cpow_nat_mul_real_neg {X : ℝ} (hX : 0 < X) {n : ℕ} (hn : 0 < n) (s : ℂ) :
    (X : ℂ) * (((n : ℝ) * X : ℂ) ^ (-s)) = (X : ℂ) ^ (1 - s) * (n : ℂ) ^ (-s) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [show ((n : ℝ) * X : ℂ) = (((n : ℝ) * X : ℝ) : ℂ) by push_cast; rfl,
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (mul_pos hn_pos hX).ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hX.ne'),
    show (n : ℂ) = ((n : ℝ) : ℂ) by norm_cast,
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hn_pos.ne'),
    ← Complex.ofReal_log (mul_pos hn_pos hX).le, ← Complex.ofReal_log hX.le,
    ← Complex.ofReal_log hn_pos.le, Real.log_mul hn_pos.ne' hX.ne',
    show (X : ℂ) = Complex.exp (Real.log X : ℂ) from by rw [← Complex.ofReal_exp, Real.exp_log hX],
    ← Complex.exp_add, ← Complex.exp_add]
  congr 1; push_cast; ring

private lemma c2w_l2w_eq_sum_dualKernel {W : ℝ → ℂ} {ε X : ℝ} (hX : 0 < X)
    {p : ℕ} [NeZero p] (hp : p.Prime) (a : ZMod p) :
    (c2w W ε X p a = ((p : ℂ) - 1)⁻¹ * ∑ n ∈ Finset.Ico 1 p, (n.divisors.card : ℂ) *
      (∑ χ ∈ evenPrimChars p,
        χ (a * (n : ZMod p)) * (starRingEnd ℂ (gaussSum χ ZMod.stdAddChar)) ^ 2) *
      ((2 * Real.pi : ℂ)⁻¹ * ∫ t : ℝ,
        let s : ℂ := ((1 + ε : ℝ) : ℂ) + (t : ℂ) * Complex.I
        dualKernel 0 W X p s * (n : ℂ) ^ (-s))) ∧
    (l2w W ε X p a = ((p : ℂ) - 1)⁻¹ * ∑ n ∈ Finset.Ico 1 p, (n.divisors.card : ℂ) *
      (∑ χ ∈ oddPrimChars p,
        χ (a * (n : ZMod p)) * (starRingEnd ℂ (gaussSum χ ZMod.stdAddChar)) ^ 2) *
      ((2 * Real.pi : ℂ)⁻¹ * ∫ t : ℝ,
        let s : ℂ := ((1 + ε : ℝ) : ℂ) + (t : ℂ) * Complex.I
        dualKernel 1 W X p s * (n : ℂ) ^ (-s))) := by
  have hstep : ∀ (r : ℕ) {n : ℕ}, 0 < n →
      ((X : ℂ) * ∫ t : ℝ, let s : ℂ := ((1 + ε : ℝ) : ℂ) + (t : ℂ) * Complex.I
        ((n : ℝ) * X : ℂ) ^ (-s) * mellin W (1 - s) *
          ((Complex.I ^ r) * (Real.pi : ℂ) ^ ((1 / 2 : ℂ) - s) * (p : ℂ) ^ (s - 1) *
            gammaRatio r s) ^ 2) =
      ∫ t : ℝ, let s : ℂ := ((1 + ε : ℝ) : ℂ) + (t : ℂ) * Complex.I
        dualKernel r W X p s * (n : ℂ) ^ (-s) := fun r {n} hn ↦ by
    rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
    dsimp only; set s : ℂ := ((1 + ε : ℝ) : ℂ) + (t : ℂ) * Complex.I
    rw [dualKernel_eq_factorized r W hX hp.pos s, ← mul_assoc, ← mul_assoc,
      cpow_nat_mul_real_neg hX hn s]; ring
  constructor
  · rw [c2w_def, mul_assoc, Finset.mul_sum]; congr 1
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have h := hstep 0 (Finset.mem_Ico.mp hn).1
    simp only [gammaRatio, pow_zero, one_mul, Nat.cast_zero, add_zero] at h
    linear_combination ((n.divisors.card : ℂ) * (∑ χ ∈ evenPrimChars p,
      χ (a * (n : ZMod p)) * (starRingEnd ℂ (gaussSum χ ZMod.stdAddChar)) ^ 2) *
      (2 * Real.pi : ℂ)⁻¹) * h
  · rw [l2w_def, mul_assoc, Finset.mul_sum]; congr 1
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have h := hstep 1 (Finset.mem_Ico.mp hn).1
    simp only [gammaRatio, pow_one, Nat.cast_one,
      show ∀ s : ℂ, (1 - s + 1) / 2 = (2 - s) / 2 from fun _ ↦ by ring] at h
    linear_combination ((n.divisors.card : ℂ) * (∑ χ ∈ oddPrimChars p,
      χ (a * (n : ZMod p)) * (starRingEnd ℂ (gaussSum χ ZMod.stdAddChar)) ^ 2) *
      (2 * Real.pi : ℂ)⁻¹) * h

private lemma char_divisor_sum_eq_vertical_integral {W : ℝ → ℂ}
    (hW : ArithmeticFunction.IsSmoothMellinWeight W) {ε X : ℝ} (hε : 0 < ε) (hX : 0 < X)
    {p : ℕ} [NeZero p] (χ : DirichletCharacter ℂ p) :
    (∑' n : ℕ, (n.divisors.card : ℂ) * starRingEnd ℂ (χ (n : ZMod p)) * W ((n : ℝ) / X)) =
      (2 * Real.pi : ℂ)⁻¹ * ∫ t : ℝ,
        let s : ℂ := ((1 + ε : ℝ) : ℂ) + (t : ℂ) * Complex.I
        mellin W s * (X : ℂ) ^ s * χ⁻¹.LFunction s ^ 2 := by
  obtain ⟨hW_smooth, hW_supp, hW_dec⟩ := (ArithmeticFunction.isSmoothMellinWeight_iff W).mp hW
  set s : ℝ → ℂ := fun t ↦ ((1 + ε : ℝ) : ℂ) + (t : ℂ) * Complex.I
  set f : ℕ → ℝ → ℂ := fun n t ↦ (n.divisors.card : ℂ) * χ⁻¹ (n : ZMod p) *
    (mellin W (s t) * (X : ℂ) ^ (s t) * (n : ℂ) ^ (-s t))
  have hterm : ∀ n : ℕ, (n.divisors.card : ℂ) * starRingEnd ℂ (χ (n : ZMod p)) * W ((n : ℝ) / X) =
      (2 * Real.pi : ℂ)⁻¹ * ∫ t : ℝ, f n t := fun n ↦ by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [f]
    · have hstar : starRingEnd ℂ (χ (n : ZMod p)) = χ⁻¹ (n : ZMod p) := by
        change star (χ (n : ZMod p)) = _; rw [← MulChar.star_apply, MulChar.star_eq_inv]
      rw [hstar, mellin_inversion_weight_integral hW_smooth.continuous hW_supp hW_dec hX hn
        (σ := 1 + ε), ← mul_assoc, mul_comm ((n.divisors.card : ℂ) * χ⁻¹ (n : ZMod p)), mul_assoc,
        ← MeasureTheory.integral_const_mul]
      exact congrArg _ <| MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t ↦ by
        dsimp only; rw [cpow_nat_div_real_neg hX hn (s t)]; dsimp [f]; ring)
  simp_rw [hterm]; rw [tsum_mul_left]; congr 1
  have hs_cont : Continuous s := continuous_const.add (continuous_ofReal.mul continuous_const)
  have hf_meas : ∀ n : ℕ, AEStronglyMeasurable (f n) volume := fun n ↦ by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simpa [f] using aestronglyMeasurable_const
    · exact (continuous_const.mul
        ((((differentiable_mellin_of_isSmoothMellinWeight hW).continuous.comp hs_cont).mul
          (hs_cont.const_cpow (.inl (Complex.ofReal_ne_zero.mpr hX.ne')))).mul
          (hs_cont.neg.const_cpow (.inl (Nat.cast_ne_zero.mpr hn.ne'))))).aestronglyMeasurable
  obtain ⟨C_W, hC_W, hM⟩ := hW_dec (1 + ε + 1) (by positivity) 2
  have hsum_nn := (summable_card_divisors_mul_rpow_neg (by linarith : 1 < 1 + ε)).mul_left
    (C_W * X ^ (1 + ε))
  have hsum_fin : (∑' n : ℕ, ∫⁻ t : ℝ, ‖f n t‖ₑ) ≠ ⊤ := by
    set J : ENNReal := ∫⁻ t : ℝ, ENNReal.ofReal ((1 + |t|) ^ (-(2 : ℤ)))
    have hJ_ne : J ≠ ⊤ := by
      rw [show J = ∫⁻ t : ℝ, ‖(1 + |t|) ^ (-(2 : ℤ))‖ₑ from
        lintegral_congr fun _ ↦ (Real.eNorm_eq_ofReal (by positivity)).symm]
      exact integrable_inv_one_add_abs_sq.hasFiniteIntegral.ne
    have htsum_ne : (∑' n : ℕ, ENNReal.ofReal
        ((C_W * X ^ (1 + ε)) * ((n.divisors.card : ℝ) * (n : ℝ) ^ (-(1 + ε))))) ≠ ⊤ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum_nn]
      exact ENNReal.ofReal_ne_top
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top htsum_ne hJ_ne) ?_
    rw [← ENNReal.tsum_mul_right]
    refine tsum_le_tsum fun n ↦ ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun t ↦ ?_
    rw [← ENNReal.ofReal_mul (by positivity), ← eNorm_norm, Real.eNorm_eq_ofReal (norm_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [f, Nat.divisors_zero, Finset.card_empty, Nat.cast_zero, zero_mul, norm_zero]
      positivity
    · have hMt : ‖mellin W (s t)‖ ≤ C_W * (1 + |t|) ^ (-(2 : ℤ)) := by
        have h := hM (s t) (by simp [s, abs_of_pos (by linarith : (0 : ℝ) < 1 + ε)])
        rwa [show (s t).im = t by simp [s], div_eq_mul_inv,
          show ((1 + |t|) ^ 2)⁻¹ = (1 + |t|) ^ (-(2 : ℤ)) by rw [zpow_neg, zpow_two, ← sq]] at h
      dsimp [f]; rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_natCast,
        Complex.norm_cpow_eq_rpow_re_of_pos hX, Complex.norm_natCast_cpow_of_pos hn]
      simp only [s, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
        sub_self, add_zero, neg_re]
      calc (n.divisors.card : ℝ) * ‖χ⁻¹ (n : ZMod p)‖ *
            (‖mellin W (((1 + ε : ℝ) : ℂ) + (t : ℂ) * I)‖ * X ^ (1 + ε) * (n : ℝ) ^ (-(1 + ε)))
          ≤ (n.divisors.card : ℝ) * 1 *
              ((C_W * (1 + |t|) ^ (-(2 : ℤ))) * X ^ (1 + ε) * (n : ℝ) ^ (-(1 + ε))) := by
            gcongr; exact χ⁻¹.norm_le_one _
        _ = _ := by ring
  rw [← MeasureTheory.integral_tsum hf_meas hsum_fin]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp only; rw [LFunction_sq_eq_tsum_divisors χ⁻¹ (by simp [hε]), ← tsum_mul_left]
  exact tsum_congr fun n ↦ by dsimp [f, s]; ring

private lemma vertical_integral_shift_and_fe {W : ℝ → ℂ}
    (hW : ArithmeticFunction.IsSmoothMellinWeight W) {ε X : ℝ} (hε : 0 < ε) (hε_le : ε ≤ 1 / 2)
    (hX : 0 < X) {p : ℕ} [Fact p.Prime] {χ : DirichletCharacter ℂ p} (hχ : χ ∈ primChars p) :
    (∫ t : ℝ, let s : ℂ := ((1 + ε : ℝ) : ℂ) + (t : ℂ) * Complex.I
        mellin W s * (X : ℂ) ^ s * χ⁻¹.LFunction s ^ 2) =
      (starRingEnd ℂ (gaussSum χ ZMod.stdAddChar)) ^ 2 *
        ∫ t : ℝ, let s : ℂ := ((1 + ε : ℝ) : ℂ) + (t : ℂ) * Complex.I
          dualKernel (charParity χ) W X p s * χ.LFunction s ^ 2 := by
  have hp : p.Prime := Fact.out
  have hχ_prim : χ.IsPrimitive := mem_primChars_iff_isPrimitive.mp hχ
  have hχi_ne : χ⁻¹ ≠ 1 := inv_ne_one.mpr (mem_primChars.mp hχ)
  have hχi_prim : χ⁻¹.IsPrimitive := mem_primChars_iff_isPrimitive.mp (mem_primChars.mpr hχi_ne)
  obtain ⟨_, _, hW_dec⟩ := (ArithmeticFunction.isSmoothMellinWeight_iff W).mp hW
  set F : ℂ → ℂ := fun s ↦ mellin W s * (X : ℂ) ^ s * χ⁻¹.LFunction s ^ 2
  have hL_diff : Differentiable ℂ χ⁻¹.LFunction :=
    fun s ↦ DirichletCharacter.differentiableAt_LFunction χ⁻¹ s (.inr hχi_ne)
  have hF_diff : Differentiable ℂ F :=
    ((differentiable_mellin_of_isSmoothMellinWeight hW).mul
      (differentiable_id.const_cpow (.inl (Complex.ofReal_ne_zero.mpr hX.ne')))).mul (hL_diff.pow 2)
  obtain ⟨C_L, A_L, B_L, hC_L, _, _, hL_bd⟩ :=
    DirichletCharacter.exists_norm_LFunction_le_on_strip (-ε) (1 + ε)
  set d : ℕ := Nat.ceil B_L
  obtain ⟨C_W, hC_W, hM⟩ := hW_dec (1 + ε + 1) (by positivity) (2 * d + 2)
  set M_X : ℝ := max (X ^ (-ε)) (X ^ (1 + ε))
  have hM_X_pos : 0 < M_X := lt_of_lt_of_le (Real.rpow_pos_of_pos hX _) (le_max_left _ _)
  have hshift : (∫ t : ℝ, F (((-ε : ℝ) : ℂ) + (t : ℂ) * I)) =
      ∫ t : ℝ, F (((1 + ε : ℝ) : ℂ) + (t : ℂ) * I) := by
    refine vertical_integral_eq_of_inv_sq_bound (F := F)
      (C := C_W * M_X * (C_L * (p : ℝ) ^ A_L * (4 : ℝ) ^ d) ^ 2)
      (by linarith) hF_diff.continuous.continuousOn hF_diff.differentiableOn fun s hs₁ hs₂ ↦ ?_
    have hMs := hM s (abs_le.mpr ⟨by linarith, by linarith⟩)
    have hXs : ‖(X : ℂ) ^ s‖ ≤ M_X := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hX]; exact rpow_le_max_endpoints hX hs₁ hs₂
    have hLs : ‖χ⁻¹.LFunction s‖ ≤ C_L * (p : ℝ) ^ A_L * (4 : ℝ) ^ d * (1 + |s.im|) ^ d := by
      have h2 : (|s.im| + 4) ^ B_L ≤ (4 : ℝ) ^ d * (1 + |s.im|) ^ d := by
        rw [← mul_pow]
        refine (Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg s.im])
          (Nat.le_ceil B_L)).trans ?_
        rw [Real.rpow_natCast]
        exact pow_le_pow_left₀ (by positivity) (by linarith [abs_nonneg s.im]) d
      exact (hL_bd χ⁻¹ hχi_prim hχi_ne s hs₁ hs₂).trans <| by rw [mul_assoc (C_L * _)]; gcongr
    have hden_pos : (0 : ℝ) < 1 + |s.im| := by positivity
    rw [show F s = mellin W s * (X : ℂ) ^ s * χ⁻¹.LFunction s ^ 2 from rfl,
      norm_mul, norm_mul, norm_pow]
    calc ‖mellin W s‖ * ‖(X : ℂ) ^ s‖ * ‖χ⁻¹.LFunction s‖ ^ 2
        ≤ (C_W / (1 + |s.im|) ^ (2 * d + 2)) * M_X *
            (C_L * (p : ℝ) ^ A_L * (4 : ℝ) ^ d * (1 + |s.im|) ^ d) ^ 2 := by gcongr
      _ = C_W * M_X * (C_L * (p : ℝ) ^ A_L * (4 : ℝ) ^ d) ^ 2 / (1 + |s.im|) ^ 2 := by
          rw [mul_pow, ← pow_mul, pow_add, mul_comm d 2]; field_simp [pow_ne_zero _ hden_pos.ne']
  rw [← hshift, ← (by
    have h := (Homeomorph.neg ℝ).isClosedEmbedding.measurableEmbedding.integral_map (μ := volume)
      (fun t : ℝ ↦ F (((-ε : ℝ) : ℂ) + (t : ℂ) * I))
    change (∫ y : ℝ, F (((-ε : ℝ) : ℂ) + (y : ℂ) * I) ∂Measure.map Neg.neg volume) = _ at h
    rw [Measure.map_neg_eq_self (volume : Measure ℝ)] at h; exact h.symm :
      (∫ t : ℝ, F (((-ε : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * I)) =
        ∫ t : ℝ, F (((-ε : ℝ) : ℂ) + (t : ℂ) * I)), ← MeasureTheory.integral_const_mul]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp only; set s : ℂ := ((1 + ε : ℝ) : ℂ) + (t : ℂ) * Complex.I
  rw [show ((-ε : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * I = 1 - s by dsimp [s]; push_cast; ring]
  have hsre : s.re = 1 + ε := by simp [s]
  have hΓ : Complex.Gamma (((1 - s) + (charParity χ : ℂ)) / 2) ≠ 0 :=
    Complex.Gamma_ne_zero fun m hm ↦ by
      have hre := congrArg Complex.re hm
      simp only [Complex.div_ofNat_re, add_re, sub_re, one_re, hsre, natCast_re, neg_re] at hre
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (charParity_le_one χ) with h0 | h1
      · rw [h0, Nat.cast_zero] at hre
        rcases Nat.eq_zero_or_pos m with rfl | hm_pos
        · simp at hre; linarith
        · have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
          linarith
      · rw [h1, Nat.cast_one] at hre; linarith [Nat.cast_nonneg (α := ℝ) m]
  have hΓ' : Complex.Gamma ((s + (charParity χ : ℂ)) / 2) ≠ 0 :=
    Complex.Gamma_ne_zero fun m hm ↦ by
      have hre := congrArg Complex.re hm
      simp only [Complex.div_ofNat_re, add_re, hsre, natCast_re, neg_re] at hre
      linarith [Nat.cast_nonneg (α := ℝ) (charParity χ), Nat.cast_nonneg (α := ℝ) m]
  dsimp [F]
  rw [fe_LFunction hp.ne_one hχ_prim hΓ hΓ', dualKernel_eq_factorized (charParity χ) W hX hp.pos s]
  dsimp [gammaRatio]; ring

private lemma delta2w_sub_c2w_add_l2w_eq_tail {W : ℝ → ℂ}
    (hW : ArithmeticFunction.IsSmoothMellinWeight W) {ε X : ℝ} (hε : 0 < ε) (hε_le : ε ≤ 1 / 2)
    (hX : 0 < X) {p : ℕ} [Fact p.Prime] (a : ℕ) :
    delta2w W X p (a : ZMod p) - (c2w W ε X p (a : ZMod p) + l2w W ε X p (a : ZMod p)) =
      ((p : ℂ) - 1)⁻¹ * ∑ χ ∈ primChars p,
        χ (a : ZMod p) * (starRingEnd ℂ (gaussSum χ ZMod.stdAddChar)) ^ 2 *
          ((2 * Real.pi : ℂ)⁻¹ * ∫ t : ℝ,
            let s : ℂ := ((1 + ε : ℝ) : ℂ) + (t : ℂ) * Complex.I
            dualKernel (charParity χ) W X p s * LSeries (tailCoeff χ) s) := by
  classical
  have hp : p.Prime := Fact.out
  set s : ℝ → ℂ := fun t ↦ ((1 + ε : ℝ) : ℂ) + (t : ℂ) * Complex.I
  have hchar_split : ∀ χ ∈ primChars p,
      (∑' n : ℕ, (n.divisors.card : ℂ) * starRingEnd ℂ (χ (n : ZMod p)) * W ((n : ℝ) / X)) =
        (starRingEnd ℂ (gaussSum χ ZMod.stdAddChar)) ^ 2 *
          ((2 * Real.pi : ℂ)⁻¹ * (∑ n ∈ Finset.Ico 1 p, (n.divisors.card : ℂ) * χ (n : ZMod p) *
              ∫ t : ℝ, dualKernel (charParity χ) W X p (s t) * (n : ℂ) ^ (-s t)) +
           (2 * Real.pi : ℂ)⁻¹ *
            ∫ t : ℝ, dualKernel (charParity χ) W X p (s t) * LSeries (tailCoeff χ) (s t)) := by
    intro χ hχ
    rw [char_divisor_sum_eq_vertical_integral hW hε hX χ,
      vertical_integral_shift_and_fe hW hε hε_le hX hχ]
    set g : ℂ → ℂ := fun z ↦ ∑ n ∈ Finset.Ico 1 p, (n.divisors.card : ℂ) * χ (n : ZMod p) /
      (n : ℂ) ^ z
    have hint_lo : Integrable (fun t : ℝ ↦ dualKernel (charParity χ) W X p (s t) * g (s t))
        volume := integrable_dualKernel_mul (charParity_le_one χ) hW (by linarith) hX hp.pos
      (differentiable_dirichletFinsetSum (fun n hn ↦ (Finset.mem_Ico.mp hn).1)
        (fun n ↦ (n.divisors.card : ℂ) * χ (n : ZMod p))).continuous.continuousOn
      (M := ∑ n ∈ Finset.Ico 1 p, (n.divisors.card : ℝ)) fun t ↦
        (norm_sum_le _ _).trans <| Finset.sum_le_sum fun n hn ↦ by
          have hn_pos := (Finset.mem_Ico.mp hn).1
          rw [norm_div, norm_mul, Complex.norm_natCast, Complex.norm_natCast_cpow_of_pos hn_pos]
          refine (div_le_self (by positivity) (Real.one_le_rpow (by exact_mod_cast hn_pos)
            (by simp; linarith))).trans ?_
          simpa using mul_le_mul_of_nonneg_left (χ.norm_le_one (n : ZMod p)) (Nat.cast_nonneg _)
    have hint_tail : Integrable (fun t : ℝ ↦ dualKernel (charParity χ) W X p (s t) *
        LSeries (tailCoeff χ) (s t)) volume :=
      integrable_dualKernel_mul (charParity_le_one χ) hW (by linarith) hX hp.pos
        ((differentiableOn_LSeries_tailCoeff χ).continuousOn.mono fun z hz ↦ by
          change 1 < z.re; linarith [Set.mem_ofPred.mp hz])
        (M := ∑' n : ℕ, (n.divisors.card : ℝ) * (n : ℝ) ^ (-(1 + ε))) fun t ↦
          norm_LSeries_tailCoeff_le_strip χ (by linarith) (by simp)
    rw [show (∫ t : ℝ, dualKernel (charParity χ) W X p (s t) * χ.LFunction (s t) ^ 2) =
        (∫ t : ℝ, dualKernel (charParity χ) W X p (s t) * g (s t)) +
          ∫ t : ℝ, dualKernel (charParity χ) W X p (s t) * LSeries (tailCoeff χ) (s t) from by
      rw [← MeasureTheory.integral_add hint_lo hint_tail]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
      dsimp only [g]; rw [LFunction_sq_eq_Ico_add_tail χ (by simp [s, hε]), mul_add]
      congr 2; exact Finset.sum_congr rfl fun n _ ↦ by rw [Complex.cpow_neg, div_eq_mul_inv],
      ← sum_Ico_mul_integral_dualKernel (charParity_le_one χ) hW hε hX hp.pos]; ring
  have hswap : ∀ (S : Finset (DirichletCharacter ℂ p)) (r : ℕ),
      (∑ n ∈ Finset.Ico 1 p, (n.divisors.card : ℂ) *
          (∑ χ ∈ S, χ ((a : ZMod p) * (n : ZMod p)) *
            (starRingEnd ℂ (gaussSum χ ZMod.stdAddChar)) ^ 2) *
          ((2 * Real.pi : ℂ)⁻¹ * ∫ t : ℝ, dualKernel r W X p (s t) * (n : ℂ) ^ (-s t))) =
        ∑ χ ∈ S, χ (a : ZMod p) * (starRingEnd ℂ (gaussSum χ ZMod.stdAddChar)) ^ 2 *
          ((2 * Real.pi : ℂ)⁻¹ * ∑ n ∈ Finset.Ico 1 p, (n.divisors.card : ℂ) * χ (n : ZMod p) *
            ∫ t : ℝ, dualKernel r W X p (s t) * (n : ℂ) ^ (-s t)) := fun S r ↦ by
    trans ∑ n ∈ Finset.Ico 1 p, ∑ χ ∈ S, χ (a : ZMod p) *
      (starRingEnd ℂ (gaussSum χ ZMod.stdAddChar)) ^ 2 * ((2 * Real.pi : ℂ)⁻¹ *
        ((n.divisors.card : ℂ) * χ (n : ZMod p) *
          ∫ t : ℝ, dualKernel r W X p (s t) * (n : ℂ) ^ (-s t)))
    · refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun χ _ ↦ by rw [map_mul]; ring
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun χ _ ↦ by rw [Finset.mul_sum, Finset.mul_sum]
  rw [delta2w_def, show c2w W ε X p (a : ZMod p) + l2w W ε X p (a : ZMod p) =
      ((p : ℂ) - 1)⁻¹ * ∑ χ ∈ primChars p,
        χ (a : ZMod p) * (starRingEnd ℂ (gaussSum χ ZMod.stdAddChar)) ^ 2 *
          ((2 * Real.pi : ℂ)⁻¹ * ∑ n ∈ Finset.Ico 1 p, (n.divisors.card : ℂ) * χ (n : ZMod p) *
            ∫ t : ℝ, dualKernel (charParity χ) W X p (s t) * (n : ℂ) ^ (-s t)) from by
    rw [(c2w_l2w_eq_sum_dualKernel hX hp _).1, (c2w_l2w_eq_sum_dualKernel hX hp _).2, hswap, hswap,
      ← mul_add, ← evenPrimChars_union_oddPrimChars p,
      Finset.sum_union (disjoint_evenPrimChars_oddPrimChars p)]
    exact congrArg _ <| congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun χ hχ ↦ by rw [charParity_even (mem_evenPrimChars.mp hχ).2])
      (Finset.sum_congr rfl fun χ hχ ↦ by rw [charParity_odd (mem_oddPrimChars.mp hχ).2]),
    ← mul_sub, ← Finset.sum_sub_distrib]
  exact congrArg _ <| Finset.sum_congr rfl fun χ hχ ↦ by rw [hchar_split χ hχ]; ring

/-- Mellin inversion, contour shift, functional equation, and tail truncation for
$\Delta_{2,w}(X; p, a)$ (`eq:916`, `main.tex:1479-1560`). -/
theorem delta2w_sub_c2w_add_l2w_bound {W : ℝ → ℂ}
    (hW : ArithmeticFunction.IsSmoothMellinWeight W)
    {ε₀ ε A : ℝ} (hε₀ : 0 < ε₀) (hε : 0 < ε) (hε_le : ε ≤ 1 / 2) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {p : ℕ} (hp : p.Prime) (a : ℕ) {X : ℝ},
        1 ≤ X → (p : ℝ) ≤ X ^ (1 - ε₀) →
        have : NeZero p := ⟨hp.ne_zero⟩
        ‖delta2w W X p (a : ZMod p) -
            (c2w W ε X p (a : ZMod p) + l2w W ε X p (a : ZMod p))‖ ≤
          C * X ^ (-A) := by
  set B : ℝ := max (A + 2) ((A + 3) / ε₀); set σ₂ : ℝ := B + 1
  have hB2 : 2 ≤ B := (by linarith : (2 : ℝ) ≤ A + 2).trans (le_max_left _ _)
  have hσ_le : 1 + ε ≤ σ₂ := by linarith
  obtain ⟨C₀, hC₀, hK₀⟩ := exists_norm_dualKernel_le (r := 0) (by omega) hW (σ₁ := 1 + ε)
    (σ₂ := σ₂) (by linarith) 2
  obtain ⟨C₁, _, hK₁⟩ := exists_norm_dualKernel_le (r := 1) (by omega) hW (σ₁ := 1 + ε)
    (σ₂ := σ₂) (by linarith) 2
  set C_K : ℝ := max C₀ C₁; have hC_K : 0 < C_K := lt_of_lt_of_le hC₀ (le_max_left _ _)
  obtain ⟨K_tail, hK_tail, htail_bd⟩ := exists_norm_LSeries_tailCoeff_le_rpow
  set I₂ : ℝ := ∫ t : ℝ, (1 + |t|) ^ (-(2 : ℤ))
  have hI₂_nn : 0 ≤ I₂ := MeasureTheory.integral_nonneg fun _ ↦ by positivity
  set C : ℝ := (2 * Real.pi)⁻¹ * C_K * K_tail * (I₂ + 1)
  refine ⟨C, by positivity, fun {p} hp a {X} hX hpX ↦ ?_⟩
  dsimp only; have : Fact p.Prime := ⟨hp⟩; have hX_pos : 0 < X := by linarith
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    linarith
  rw [delta2w_sub_c2w_add_l2w_eq_tail hW hε hε_le hX_pos a, norm_mul, norm_inv,
    show (p : ℂ) - 1 = (((p : ℝ) - 1 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
    Real.norm_of_nonneg hp1_pos.le]
  have hterm_bd : ∀ χ ∈ primChars p,
      ‖χ (a : ZMod p) * (starRingEnd ℂ (gaussSum χ ZMod.stdAddChar)) ^ 2 *
          ((2 * Real.pi : ℂ)⁻¹ * ∫ t : ℝ,
            let s : ℂ := ((1 + ε : ℝ) : ℂ) + (t : ℂ) * Complex.I
            dualKernel (charParity χ) W X p s * LSeries (tailCoeff χ) s)‖ ≤
        C * X ^ (-A) := fun χ hχ ↦ by
    have hK_strip : ∀ s : ℂ, 1 + ε ≤ s.re → s.re ≤ σ₂ →
        ‖dualKernel (charParity χ) W X p s‖ ≤
          C_K * (X / (p : ℝ) ^ 2) ^ (1 - s.re) / (1 + |s.im|) ^ 2 := fun s hs₁ hs₂ ↦ by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (charParity_le_one χ) with h0 | h1
      · rw [h0]; exact (hK₀ hX_pos hp.pos s hs₁ hs₂).trans (by gcongr; exact le_max_left _ _)
      · rw [h1]; exact (hK₁ hX_pos hp.pos s hs₁ hs₂).trans (by gcongr; exact le_max_right _ _)
    set G : ℂ → ℂ := fun s ↦ dualKernel (charParity χ) W X p s * LSeries (tailCoeff χ) s
    have hG_diff : DifferentiableOn ℂ G {s : ℂ | 1 < s.re} :=
      ((differentiableOn_dualKernel (charParity_le_one χ) hW hX_pos hp.pos).mono fun s hs ↦
        by change 0 < s.re; linarith [Set.mem_ofPred.mp hs]).mul
        (differentiableOn_LSeries_tailCoeff χ)
    have hq_pos : 0 < X / (p : ℝ) ^ 2 := div_pos hX_pos (sq_pos_of_pos hp_pos)
    set M_q : ℝ := max ((X / (p : ℝ) ^ 2) ^ (1 - σ₂)) ((X / (p : ℝ) ^ 2) ^ (1 - (1 + ε)))
    set M_t : ℝ := ∑' n : ℕ, (n.divisors.card : ℝ) * (n : ℝ) ^ (-(1 + ε))
    have hshift : (∫ t : ℝ, G (((1 + ε : ℝ) : ℂ) + (t : ℂ) * I)) =
        ∫ t : ℝ, G ((σ₂ : ℂ) + (t : ℂ) * I) := by
      refine vertical_integral_eq_of_inv_sq_bound (F := G) (C := C_K * M_q * M_t) hσ_le
        (hG_diff.continuousOn.mono fun s hs ↦ by change 1 < s.re; linarith [hs.1])
        (hG_diff.mono fun s hs ↦ by change 1 < s.re; linarith [hs.1]) fun s hs₁ hs₂ ↦ ?_
      have hM_q_nn : 0 ≤ M_q := le_trans (Real.rpow_nonneg hq_pos.le _) (le_max_left _ _)
      have hM_t_nn : 0 ≤ M_t := tsum_nonneg fun _ ↦ by positivity
      rw [show G s = dualKernel (charParity χ) W X p s * LSeries (tailCoeff χ) s from rfl, norm_mul]
      calc ‖dualKernel (charParity χ) W X p s‖ * ‖LSeries (tailCoeff χ) s‖
          ≤ (C_K * (X / (p : ℝ) ^ 2) ^ (1 - s.re) / (1 + |s.im|) ^ 2) * M_t := by
            gcongr; exacts [hK_strip s hs₁ hs₂, norm_LSeries_tailCoeff_le_strip χ (by linarith) hs₁]
        _ ≤ (C_K * M_q / (1 + |s.im|) ^ 2) * M_t := by
            gcongr; exact rpow_le_max_endpoints hq_pos (by linarith) (by linarith)
        _ = _ := by ring
    have hint_bd : ‖∫ t : ℝ, G ((σ₂ : ℂ) + (t : ℂ) * I)‖ ≤
        C_K * (X / (p : ℝ) ^ 2) ^ (-B) * (K_tail * (p : ℝ) ^ (3 / 2 - B)) * I₂ := by
      rw [show -B = 1 - σ₂ by dsimp [σ₂]; ring]
      exact norm_integral_dualKernel_mul_le (charParity_le_one χ) hW (by linarith) hX_pos hp.pos
        (fun t ↦ by simpa using hK_strip ((σ₂ : ℂ) + (t : ℂ) * I) (by simp [hσ_le]) (by simp))
        ((differentiableOn_LSeries_tailCoeff χ).continuousOn.mono fun z hz ↦ by
          change 1 < z.re; linarith [Set.mem_ofPred.mp hz])
        (fun t ↦ by
          simpa [σ₂, show 5 / 2 - (B + 1) = 3 / 2 - B by ring] using
            htail_bd χ (s := (σ₂ : ℂ) + (t : ℂ) * I) (by simp [σ₂]; linarith))
    have hpow_comb : (p : ℝ) * ((X / (p : ℝ) ^ 2) ^ (-B) * (p : ℝ) ^ (3 / 2 - B)) ≤ X ^ (-A) := by
      rw [Real.div_rpow hX_pos.le (sq_nonneg _), div_eq_mul_inv, ← Real.rpow_neg (sq_nonneg _),
        neg_neg, ← Real.rpow_natCast (p : ℝ) 2, ← Real.rpow_mul hp_pos.le,
        show (p : ℝ) * (X ^ (-B) * (p : ℝ) ^ ((2 : ℕ) * B) * (p : ℝ) ^ (3 / 2 - B)) =
            X ^ (-B) * ((p : ℝ) ^ (1 : ℝ) * (p : ℝ) ^ ((2 : ℕ) * B) * (p : ℝ) ^ (3 / 2 - B)) by
          rw [Real.rpow_one]; ring,
        ← Real.rpow_add hp_pos, ← Real.rpow_add hp_pos,
        show (1 : ℝ) + (2 : ℕ) * B + (3 / 2 - B) = B + 5 / 2 by push_cast; ring]
      have hBe : A + 3 ≤ B * ε₀ := (div_le_iff₀ hε₀).mp (le_max_right _ _)
      calc X ^ (-B) * (p : ℝ) ^ (B + 5 / 2) ≤ X ^ (-B) * (X ^ (1 - ε₀)) ^ (B + 5 / 2) := by gcongr
        _ = X ^ (-B + (1 - ε₀) * (B + 5 / 2)) := by
            rw [← Real.rpow_mul hX_pos.le, ← Real.rpow_add hX_pos]
        _ ≤ X ^ (-A) := Real.rpow_le_rpow_of_exponent_le hX (by nlinarith)
    rw [norm_mul, norm_mul, norm_mul, norm_pow, RCLike.norm_conj,
      DirichletCharacter.norm_gaussSum_stdAddChar (mem_primChars_iff_isPrimitive.mp hχ),
      Real.sq_sqrt hp_pos.le, norm_inv,
      show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    change ‖χ (a : ZMod p)‖ * (p : ℝ) *
        ((2 * Real.pi)⁻¹ * ‖∫ t : ℝ, G (((1 + ε : ℝ) : ℂ) + (t : ℂ) * I)‖) ≤ _
    rw [hshift]
    calc ‖χ (a : ZMod p)‖ * (p : ℝ) * ((2 * Real.pi)⁻¹ * ‖∫ t : ℝ, G ((σ₂ : ℂ) + (t : ℂ) * I)‖)
        ≤ 1 * (p : ℝ) * ((2 * Real.pi)⁻¹ *
            (C_K * (X / (p : ℝ) ^ 2) ^ (-B) * (K_tail * (p : ℝ) ^ (3 / 2 - B)) * I₂)) := by
          gcongr; exact χ.norm_le_one _
      _ = ((2 * Real.pi)⁻¹ * C_K * K_tail * I₂) *
            ((p : ℝ) * ((X / (p : ℝ) ^ 2) ^ (-B) * (p : ℝ) ^ (3 / 2 - B))) := by ring
      _ ≤ ((2 * Real.pi)⁻¹ * C_K * K_tail * (I₂ + 1)) * X ^ (-A) := by gcongr; linarith
  have hcard : ((primChars p).card : ℝ) ≤ (p : ℝ) - 1 := by
    have htot : Fintype.card (DirichletCharacter ℂ p) = p.totient := by
      have hsum := DirichletCharacter.sum_characters_eq (R := ℂ) (1 : ZMod p)
      simp only [map_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
        ite_true] at hsum
      exact Nat.cast_injective hsum
    have h1 : (primChars p).card ≤ p - 1 :=
      (Finset.card_le_univ _).trans (by rw [htot, Nat.totient_prime hp])
    simpa [Nat.cast_sub hp.one_le] using (Nat.cast_le (α := ℝ)).mpr h1
  calc ((p : ℝ) - 1)⁻¹ * ‖∑ χ ∈ primChars p, _‖
      ≤ ((p : ℝ) - 1)⁻¹ * ∑ χ ∈ primChars p, ‖_‖ := by gcongr; exact norm_sum_le _ _
    _ ≤ ((p : ℝ) - 1)⁻¹ * (((primChars p).card : ℝ) * (C * X ^ (-A))) := by
        gcongr; exact (Finset.sum_le_sum hterm_bd).trans (by rw [Finset.sum_const, nsmul_eq_mul])
    _ ≤ ((p : ℝ) - 1)⁻¹ * (((p : ℝ) - 1) * (C * X ^ (-A))) := by gcongr
    _ = C * X ^ (-A) := by rw [← mul_assoc, inv_mul_cancel₀ hp1_pos.ne', one_mul]

/-! ## Section 5: Kloosterman decompositions, Weil bounds, and Theorem 1 -/

private lemma sum_parity_gaussSum_sq_eq_kloosterman {p a n : ℕ} [Fact p.Prime]
    (ha : Nat.Coprime a p) (hn : n ∈ Finset.Ico 1 p) :
    (∑ χ ∈ evenPrimChars p,
        χ ((a : ZMod p) * (n : ZMod p)) * (starRingEnd ℂ (gaussSum χ ZMod.stdAddChar)) ^ 2) =
      ((p : ℂ) - 1) / 2 * (Int.kloostermanSum 1 ((a : ℤ) * (n : ℤ)) p +
          Int.kloostermanSum 1 ((-(a : ℤ)) * (n : ℤ)) p) - 1 ∧
    (∑ χ ∈ oddPrimChars p,
        χ ((a : ZMod p) * (n : ZMod p)) * (starRingEnd ℂ (gaussSum χ ZMod.stdAddChar)) ^ 2) =
      ((p : ℂ) - 1) / 2 * (Int.kloostermanSum 1 ((a : ℤ) * (n : ℤ)) p -
          Int.kloostermanSum 1 ((-(a : ℤ)) * (n : ℤ)) p) := by
  have hp : p.Prime := Fact.out
  have hdvd : ¬ (p : ℤ) ∣ ((a : ℤ) * (n : ℤ)) := fun h ↦ by
    have hn_cop : Nat.Coprime n p := (hp.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt (Finset.mem_Ico.mp hn).1 (Finset.mem_Ico.mp hn).2)).symm
    exact (hp.coprime_iff_not_dvd.mp (ha.mul_left hn_cop).symm)
      (Int.ofNat_dvd.mp (by simpa [Nat.cast_mul] using h))
  have hdvd_neg : ¬ (p : ℤ) ∣ ((-(a : ℤ)) * (n : ℤ)) :=
    fun h ↦ hdvd (dvd_neg.mp (by simpa [neg_mul] using h))
  set u : (ZMod p)ˣ := Units.mk0 (((a : ℤ) * (n : ℤ) : ℤ) : ZMod p)
    (fun h ↦ hdvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h))
  have hnu : -u = Units.mk0 (((-(a : ℤ) * (n : ℤ) : ℤ) : ZMod p))
      (fun h ↦ hdvd_neg ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h)) := Units.ext (by simp [u])
  have hu_val : (u : ZMod p) = (a : ZMod p) * (n : ZMod p) := by simp [u]
  have hk1 := hyperKloostermanSum_two_eq_kloostermanSum ((a : ℤ) * (n : ℤ)) hdvd
  have hk2 := hyperKloostermanSum_two_eq_kloostermanSum ((-(a : ℤ)) * (n : ℤ)) hdvd_neg
  exact ⟨by rw [← hu_val, sum_evenPrimChars_mul_conj_gaussSum_pow u 2, hnu, hk1, hk2]; ring,
    by rw [← hu_val, sum_oddPrimChars_mul_conj_gaussSum_pow u 2, hnu, hk1, hk2]; ring⟩

private lemma Ioo_zero_eq_Ico_one (p : ℕ) : Finset.Ioo 0 p = Finset.Ico 1 p := by
  ext n; simp only [Finset.mem_Ioo, Finset.mem_Ico]; omega

private lemma norm_sum_divisors_mul_cpow_le {S : Finset ℕ} (hS : ∀ n ∈ S, 0 < n)
    {ε M : ℝ} (hε : 0 < ε) (hM_nn : 0 ≤ M) {w : ℕ → ℂ} (hw : ∀ n ∈ S, ‖w n‖ ≤ M) (t : ℝ) :
    ‖∑ n ∈ S, (n.divisors.card : ℂ) * w n / (n : ℂ) ^ (((1 + ε : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤
      M * ∑' n : ℕ, (n.divisors.card : ℝ) * (n : ℝ) ^ (-(1 + ε)) := by
  calc ‖∑ n ∈ S, (n.divisors.card : ℂ) * w n / (n : ℂ) ^ (((1 + ε : ℝ) : ℂ) + (t : ℂ) * I)‖
      ≤ ∑ n ∈ S, ‖(n.divisors.card : ℂ) * w n / (n : ℂ) ^ (((1 + ε : ℝ) : ℂ) + (t : ℂ) * I)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ n ∈ S, M * ((n.divisors.card : ℝ) * (n : ℝ) ^ (-(1 + ε))) :=
        Finset.sum_le_sum fun n hn ↦ by
          rw [norm_div, norm_mul, Complex.norm_natCast, Complex.norm_natCast_cpow_of_pos (hS n hn),
            div_eq_mul_inv, ← Real.rpow_neg (Nat.cast_nonneg _),
            show (((1 + ε : ℝ) : ℂ) + (t : ℂ) * I).re = 1 + ε by simp]
          calc (n.divisors.card : ℝ) * ‖w n‖ * (n : ℝ) ^ (-(1 + ε))
              ≤ (n.divisors.card : ℝ) * M * (n : ℝ) ^ (-(1 + ε)) := by gcongr; exact hw n hn
            _ = _ := by ring
    _ = M * ∑ n ∈ S, (n.divisors.card : ℝ) * (n : ℝ) ^ (-(1 + ε)) := by rw [← Finset.mul_sum]
    _ ≤ M * ∑' n : ℕ, (n.divisors.card : ℝ) * (n : ℝ) ^ (-(1 + ε)) := by
        gcongr; exact (summable_card_divisors_mul_rpow_neg (by linarith)).sum_le_tsum _
          fun _ _ ↦ by positivity

/-- Exact decomposition of $C_{2,w}(X; p, a)$ into symmetric Kloosterman dual integrals and a
$O(p^{-1})$ diagonal remainder via the repaired even Gauss-sum identity (`eq:645`, `eq:645c`). -/
theorem c2w_eq_kloostermanDualIntegral_add {W : ℝ → ℂ}
    (hW : ArithmeticFunction.IsSmoothMellinWeight W)
    {ε X : ℝ} (hε : 0 < ε) (hX : 0 < X)
    {p a : ℕ} [NeZero p] (hp : p.Prime) (ha : Nat.Coprime a p) :
    c2w W ε X p (a : ZMod p) =
      (1 / 2 : ℂ) * (kloostermanDualIntegral 0 W (1 + ε) X p (a : ℤ) 0 p +
          kloostermanDualIntegral 0 W (1 + ε) X p (-(a : ℤ)) 0 p) -
        ((p : ℂ) - 1)⁻¹ * (2 * Real.pi : ℂ)⁻¹ * ∫ t : ℝ,
          let s : ℂ := ((1 + ε : ℝ) : ℂ) + (t : ℂ) * Complex.I
          dualKernel 0 W X p s * ∑ n ∈ Finset.Ico 1 p, (n.divisors.card : ℂ) / (n : ℂ) ^ s := by
  have : Fact p.Prime := ⟨hp⟩; have hp1_ne := prime_sub_one_ne_zero hp
  rw [(c2w_l2w_eq_sum_dualKernel hX hp _).1, kloostermanDualIntegral_def,
    kloostermanDualIntegral_def, Ioo_zero_eq_Ico_one,
    ← sum_Ico_mul_integral_dualKernel (by omega) hW hε hX hp.pos,
    ← sum_Ico_mul_integral_dualKernel (by omega) hW hε hX hp.pos,
    ← sum_Ico_mul_integral_dualKernel (by omega) hW hε hX hp.pos,
    mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  set J : ℂ := ∫ t : ℝ, let s : ℂ := ((1 + ε : ℝ) : ℂ) + (t : ℂ) * Complex.I
    dualKernel 0 W X p s * (n : ℂ) ^ (-s)
  rw [(sum_parity_gaussSum_sq_eq_kloosterman ha hn).1]; field_simp [hp1_ne]

/-- Exact decomposition of $L_{2,w}(X; p, a)$ into antisymmetric Kloosterman dual integrals via
the repaired odd Gauss-sum identity. -/
theorem l2w_eq_kloostermanDualIntegral {W : ℝ → ℂ}
    (hW : ArithmeticFunction.IsSmoothMellinWeight W)
    {ε X : ℝ} (hε : 0 < ε) (hX : 0 < X)
    {p a : ℕ} [NeZero p] (hp : p.Prime) (ha : Nat.Coprime a p) :
    l2w W ε X p (a : ZMod p) =
      (1 / 2 : ℂ) * (kloostermanDualIntegral 1 W (1 + ε) X p (a : ℤ) 0 p -
          kloostermanDualIntegral 1 W (1 + ε) X p (-(a : ℤ)) 0 p) := by
  have : Fact p.Prime := ⟨hp⟩; have hp1_ne := prime_sub_one_ne_zero hp
  rw [(c2w_l2w_eq_sum_dualKernel hX hp _).2, kloostermanDualIntegral_def,
    kloostermanDualIntegral_def, Ioo_zero_eq_Ico_one,
    ← sum_Ico_mul_integral_dualKernel (by omega) hW hε hX hp.pos,
    ← sum_Ico_mul_integral_dualKernel (by omega) hW hε hX hp.pos,
    mul_sub, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  set J : ℂ := ∫ t : ℝ, let s : ℂ := ((1 + ε : ℝ) : ℂ) + (t : ℂ) * Complex.I
    dualKernel 1 W X p s * (n : ℂ) ^ (-s)
  rw [(sum_parity_gaussSum_sq_eq_kloosterman ha hn).2]; field_simp [hp1_ne]

/-- Bound on the diagonal $-1$ remainder term in `c2w_eq_kloostermanDualIntegral_add`. -/
theorem norm_c2w_sub_kloosterman_le {W : ℝ → ℂ}
    (hW : ArithmeticFunction.IsSmoothMellinWeight W) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {p : ℕ} (hp : p.Prime) (a : ℕ) {X : ℝ},
        Nat.Coprime a p → 0 < X →
        have : NeZero p := ⟨hp.ne_zero⟩
        ‖c2w W ε X p (a : ZMod p) -
            (1 / 2 : ℂ) * (kloostermanDualIntegral 0 W (1 + ε) X p (a : ℤ) 0 p +
                kloostermanDualIntegral 0 W (1 + ε) X p (-(a : ℤ)) 0 p)‖ ≤
          C * (p : ℝ)⁻¹ * (X / (p : ℝ) ^ 2) ^ (-ε) := by
  obtain ⟨C_K, hC_K, hK⟩ := exists_norm_dualKernel_le (r := 0) (by omega) hW (σ₁ := 1 + ε)
    (σ₂ := 1 + ε) (by linarith) 2
  set S_ε : ℝ := ∑' n : ℕ, (n.divisors.card : ℝ) * (n : ℝ) ^ (-(1 + ε))
  set I₂ : ℝ := ∫ t : ℝ, (1 + |t|) ^ (-(2 : ℤ))
  have hS_nn : 0 ≤ S_ε := tsum_nonneg fun _ ↦ by positivity
  have hI₂_nn : 0 ≤ I₂ := MeasureTheory.integral_nonneg fun _ ↦ by positivity
  refine ⟨2 * (2 * Real.pi)⁻¹ * C_K * (S_ε + 1) * (I₂ + 1), by positivity,
    fun {p} hp a {X} ha hX ↦ ?_⟩
  dsimp only; have : NeZero p := ⟨hp.ne_zero⟩
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hp1_inv : ((p : ℝ) - 1)⁻¹ ≤ 2 * (p : ℝ)⁻¹ := by
    rw [inv_le_iff_one_le_mul₀ hp1_pos]; field_simp [show (p : ℝ) ≠ 0 by linarith]; linarith
  rw [c2w_eq_kloostermanDualIntegral_add hW hε hX hp ha, sub_sub_cancel_left, norm_neg,
    norm_mul, norm_mul, norm_inv, norm_inv,
    show (p : ℂ) - 1 = (((p : ℝ) - 1 : ℝ) : ℂ) by push_cast; rfl,
    show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg hp1_pos.le, Real.norm_of_nonneg (by positivity)]
  have hint_bd := norm_integral_dualKernel_mul_le (r := 0) (by omega) hW (σ := 1 + ε)
    (by linarith) hX hp.pos (C_K := C_K)
    (fun t ↦ by simpa using hK hX hp.pos (((1 + ε : ℝ) : ℂ) + (t : ℂ) * I) (by simp) (by simp))
    (differentiable_dirichletFinsetSum (S := Finset.Ico 1 p) (fun n hn ↦ (Finset.mem_Ico.mp hn).1)
      (fun n ↦ (n.divisors.card : ℂ))).continuous.continuousOn (M := S_ε) fun t ↦ by
    have h := norm_sum_divisors_mul_cpow_le (S := Finset.Ico 1 p)
      (fun n hn ↦ (Finset.mem_Ico.mp hn).1) hε zero_le_one (w := fun _ ↦ (1 : ℂ))
      (fun _ _ ↦ by simp) t
    simpa only [mul_one, one_mul] using h
  rw [show 1 - (1 + ε) = -ε by ring] at hint_bd
  calc ((p : ℝ) - 1)⁻¹ * (2 * Real.pi)⁻¹ * ‖∫ t : ℝ, _‖
      ≤ (2 * (p : ℝ)⁻¹) * (2 * Real.pi)⁻¹ * (C_K * (X / (p : ℝ) ^ 2) ^ (-ε) * S_ε * I₂) := by gcongr
    _ = (2 * (2 * Real.pi)⁻¹ * C_K * S_ε * I₂) * (p : ℝ)⁻¹ * (X / (p : ℝ) ^ 2) ^ (-ε) := by ring
    _ ≤ _ := by gcongr <;> linarith

/-- Unconditional Weil-bound estimate on `kloostermanDualIntegral r W (1 + ε) X p a 0 p`. -/
theorem norm_kloostermanDualIntegral_le_weil {r : ℕ} (hr : r ≤ 1)
    {W : ℝ → ℂ} (hW : ArithmeticFunction.IsSmoothMellinWeight W) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {p : ℕ}, p.Prime → ∀ (a : ℤ) {X : ℝ}, 0 < X →
        ‖kloostermanDualIntegral r W (1 + ε) X p a 0 p‖ ≤
          C * (X / (p : ℝ) ^ 2) ^ (-ε) * (p : ℝ) ^ (1 / 2 : ℝ) := by
  obtain ⟨C_K, hC_K, hK⟩ := exists_norm_dualKernel_le hr hW (σ₁ := 1 + ε) (σ₂ := 1 + ε)
    (by linarith) 2
  set S_ε : ℝ := ∑' n : ℕ, (n.divisors.card : ℝ) * (n : ℝ) ^ (-(1 + ε))
  set I₂ : ℝ := ∫ t : ℝ, (1 + |t|) ^ (-(2 : ℤ))
  have hS_nn : 0 ≤ S_ε := tsum_nonneg fun _ ↦ by positivity
  have hI₂_nn : 0 ≤ I₂ := MeasureTheory.integral_nonneg fun _ ↦ by positivity
  refine ⟨2 * (2 * Real.pi)⁻¹ * C_K * (S_ε + 1) * (I₂ + 1), by positivity, fun {p} hp a {X} hX ↦ ?_⟩
  rw [kloostermanDualIntegral_def, norm_mul, norm_inv,
    show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hint_bd := norm_integral_dualKernel_mul_le hr hW (σ := 1 + ε) (by linarith) hX hp.pos
    (C_K := C_K)
    (fun t ↦ by simpa using hK hX hp.pos (((1 + ε : ℝ) : ℂ) + (t : ℂ) * I) (by simp) (by simp))
    (differentiable_dirichletFinsetSum (fun n hn ↦ (Finset.mem_Ioo.mp hn).1) (fun n ↦
      (n.divisors.card : ℂ) * Int.kloostermanSum 1 (a * (n : ℤ)) p)).continuous.continuousOn
    (M := 2 * (p : ℝ) ^ (1 / 2 : ℝ) * S_ε) fun t ↦ by
      refine norm_sum_divisors_mul_cpow_le (S := Finset.Ioo 0 p)
        (fun n hn ↦ (Finset.mem_Ioo.mp hn).1) hε (by positivity)
        (w := fun n ↦ Int.kloostermanSum 1 (a * (n : ℤ)) p) (fun n _ ↦ ?_) t
      simpa [Real.sqrt_eq_rpow] using Int.norm_kloostermanSum_prime_le_of_not_dvd hp (a := 1)
        (b := a * (n : ℤ)) fun h ↦ hp.not_dvd_one (Int.ofNat_dvd.mp h.1)
  rw [show 1 - (1 + ε) = -ε by ring] at hint_bd
  calc (2 * Real.pi)⁻¹ * ‖∫ t : ℝ, _‖
      ≤ (2 * Real.pi)⁻¹ *
          (C_K * (X / (p : ℝ) ^ 2) ^ (-ε) * (2 * (p : ℝ) ^ (1 / 2 : ℝ) * S_ε) * I₂) := by gcongr
    _ = (2 * (2 * Real.pi)⁻¹ * C_K * S_ε * I₂) * (X / (p : ℝ) ^ 2) ^ (-ε) *
          (p : ℝ) ^ (1 / 2 : ℝ) := by ring
    _ ≤ _ := by gcongr <;> linarith

/-- Unconditional Weil-bound estimate on $C_{2,w}(X; p, a)$ (`main.tex:1659-1665`). -/
theorem norm_c2w_le {W : ℝ → ℂ} (hW : ArithmeticFunction.IsSmoothMellinWeight W)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {p : ℕ} (hp : p.Prime) (a : ℕ) {X : ℝ}, Nat.Coprime a p → 0 < X →
        have : NeZero p := ⟨hp.ne_zero⟩
        ‖c2w W ε X p (a : ZMod p)‖ ≤ C * (X / (p : ℝ) ^ 2) ^ (-ε) * (p : ℝ) ^ (1 / 2 : ℝ) := by
  obtain ⟨C₁, hC₁, hW₁⟩ := norm_kloostermanDualIntegral_le_weil (r := 0) (by omega) hW hε
  obtain ⟨C₂, hC₂, hR⟩ := norm_c2w_sub_kloosterman_le hW hε
  refine ⟨C₁ + C₂, by positivity, fun {p} hp a {X} ha hX ↦ ?_⟩
  dsimp only; have : NeZero p := ⟨hp.ne_zero⟩
  set K : ℂ := (1 / 2 : ℂ) * (kloostermanDualIntegral 0 W (1 + ε) X p (a : ℤ) 0 p +
    kloostermanDualIntegral 0 W (1 + ε) X p (-(a : ℤ)) 0 p)
  have hK_bd : ‖K‖ ≤ C₁ * (X / (p : ℝ) ^ 2) ^ (-ε) * (p : ℝ) ^ (1 / 2 : ℝ) := by
    rw [show K = _ from rfl, norm_mul, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
    linarith [hW₁ hp (a : ℤ) hX, hW₁ hp (-(a : ℤ)) hX, norm_add_le
      (kloostermanDualIntegral 0 W (1 + ε) X p (a : ℤ) 0 p)
      (kloostermanDualIntegral 0 W (1 + ε) X p (-(a : ℤ)) 0 p)]
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.one_le
  have hpinv : (p : ℝ)⁻¹ ≤ (p : ℝ) ^ (1 / 2 : ℝ) :=
    (inv_le_one_of_one_le₀ hp1).trans (Real.one_le_rpow hp1 (by norm_num))
  calc ‖c2w W ε X p (a : ZMod p)‖ = ‖K + (c2w W ε X p (a : ZMod p) - K)‖ := by congr 1; ring
    _ ≤ ‖K‖ + ‖c2w W ε X p (a : ZMod p) - K‖ := norm_add_le _ _
    _ ≤ C₁ * (X / (p : ℝ) ^ 2) ^ (-ε) * (p : ℝ) ^ (1 / 2 : ℝ) +
          C₂ * (p : ℝ)⁻¹ * (X / (p : ℝ) ^ 2) ^ (-ε) := add_le_add hK_bd (hR hp a ha hX)
    _ ≤ C₁ * (X / (p : ℝ) ^ 2) ^ (-ε) * (p : ℝ) ^ (1 / 2 : ℝ) +
          C₂ * (p : ℝ) ^ (1 / 2 : ℝ) * (X / (p : ℝ) ^ 2) ^ (-ε) := by gcongr
    _ = _ := by ring

/-- Unconditional Weil-bound estimate on $L_{2,w}(X; p, a)$ (`main.tex:1674-1678`). -/
theorem norm_l2w_le {W : ℝ → ℂ} (hW : ArithmeticFunction.IsSmoothMellinWeight W)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {p : ℕ} (hp : p.Prime) (a : ℕ) {X : ℝ}, Nat.Coprime a p → 0 < X →
        have : NeZero p := ⟨hp.ne_zero⟩
        ‖l2w W ε X p (a : ZMod p)‖ ≤ C * (X / (p : ℝ) ^ 2) ^ (-ε) * (p : ℝ) ^ (1 / 2 : ℝ) := by
  obtain ⟨C₁, hC₁, hW₁⟩ := norm_kloostermanDualIntegral_le_weil (r := 1) (by omega) hW hε
  refine ⟨C₁, hC₁, fun {p} hp a {X} ha hX ↦ ?_⟩
  dsimp only; have : NeZero p := ⟨hp.ne_zero⟩
  rw [l2w_eq_kloostermanDualIntegral hW hε hX hp ha, norm_mul,
    show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
  linarith [hW₁ hp (a : ℤ) hX, hW₁ hp (-(a : ℤ)) hX, norm_sub_le
    (kloostermanDualIntegral 1 W (1 + ε) X p (a : ℤ) 0 p)
    (kloostermanDualIntegral 1 W (1 + ε) X p (-(a : ℤ)) 0 p)]

/-- Theorem 1 (`thm:1`, `eq:tau2`, `eq:2over3`, `main.tex:452-467`): unconditionally, the divisor
function $\tau_2$ has smooth-weight level of distribution $2/3$ modulo primes. -/
theorem theorem_one_prime_level_two_thirds {W : ℝ → ℂ}
    (hW : ArithmeticFunction.IsSmoothMellinWeight W) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 < C ∧
      ∀ {p : ℕ}, p.Prime → ∀ (a : ℕ) {X : ℝ},
        Nat.Coprime a p → 1 ≤ X → (p : ℝ) ≤ X ^ ((2 / 3 : ℝ) - ε) →
        ‖smoothedDivisorSumAP W X p a -
            ((p : ℂ) - 1)⁻¹ * smoothedDivisorCoprimeSum W X p‖ ≤
          C * X ^ (1 - δ) / (p : ℝ) := by
  set η : ℝ := min (1 / 2) ε; have hη : 0 < η := lt_min (by norm_num) hε
  obtain ⟨C_tail, hC_tail, htail⟩ := delta2w_sub_c2w_add_l2w_bound hW (ε₀ := 1 / 3) (ε := η)
    (A := 1) (by norm_num) hη (min_le_left _ _) (by norm_num)
  obtain ⟨C_c, hC_c, hc⟩ := norm_c2w_le hW hη; obtain ⟨C_l, hC_l, hl⟩ := norm_l2w_le hW hη
  refine ⟨η, hη, C_tail + C_c + C_l, by positivity, fun {p} hp a {X} ha hX hpX ↦ ?_⟩
  have : NeZero p := ⟨hp.ne_zero⟩; have hX_pos : 0 < X := by linarith
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hη_le : η ≤ ε := min_le_right _ _
  have hpX3 : (p : ℝ) ≤ X ^ (1 - (1 / 3 : ℝ)) :=
    hpX.trans (Real.rpow_le_rpow_of_exponent_le hX (by linarith))
  rw [smoothedDivisorSumAP_eq_coprime_add_delta2w hW hX_pos hp ha, add_sub_cancel_left]
  have htri : ‖delta2w W X p (a : ZMod p)‖ ≤
      ‖delta2w W X p (a : ZMod p) - (c2w W η X p (a : ZMod p) + l2w W η X p (a : ZMod p))‖ +
        ‖c2w W η X p (a : ZMod p)‖ + ‖l2w W η X p (a : ZMod p)‖ := by
    have h1 := norm_add_le (delta2w W X p (a : ZMod p) -
      (c2w W η X p (a : ZMod p) + l2w W η X p (a : ZMod p)))
      (c2w W η X p (a : ZMod p) + l2w W η X p (a : ZMod p))
    rw [sub_add_cancel] at h1
    linarith [norm_add_le (c2w W η X p (a : ZMod p)) (l2w W η X p (a : ZMod p))]
  have htail_pow : X ^ (-(1 : ℝ)) ≤ X ^ (1 - η) / (p : ℝ) := by
    rw [le_div_iff₀ hp_pos]
    calc X ^ (-(1 : ℝ)) * (p : ℝ) ≤ X ^ (-(1 : ℝ)) * X ^ (1 - (1 / 3 : ℝ)) := by gcongr
      _ = X ^ (-(1 : ℝ) + (1 - 1 / 3)) := (Real.rpow_add hX_pos _ _).symm
      _ ≤ X ^ (1 - η) := Real.rpow_le_rpow_of_exponent_le hX (by linarith [min_le_left (1 / 2) ε])
  have hweil_pow : (X / (p : ℝ) ^ 2) ^ (-η) * (p : ℝ) ^ (1 / 2 : ℝ) ≤ X ^ (1 - η) / (p : ℝ) := by
    rw [le_div_iff₀ hp_pos, Real.div_rpow hX_pos.le (sq_nonneg _), div_eq_mul_inv,
      ← Real.rpow_neg (sq_nonneg _), neg_neg, ← Real.rpow_natCast (p : ℝ) 2,
      ← Real.rpow_mul hp_pos.le,
      show X ^ (-η) * (p : ℝ) ^ ((2 : ℕ) * η) * (p : ℝ) ^ (1 / 2 : ℝ) * (p : ℝ) =
          X ^ (-η) * ((p : ℝ) ^ ((2 : ℕ) * η) * (p : ℝ) ^ (1 / 2 : ℝ) * (p : ℝ) ^ (1 : ℝ)) by
        rw [Real.rpow_one]; ring,
      ← Real.rpow_add hp_pos, ← Real.rpow_add hp_pos,
      show (2 : ℕ) * η + (1 / 2 : ℝ) + 1 = 3 / 2 + 2 * η by push_cast; ring]
    calc X ^ (-η) * (p : ℝ) ^ (3 / 2 + 2 * η)
        ≤ X ^ (-η) * (X ^ ((2 / 3 : ℝ) - ε)) ^ (3 / 2 + 2 * η) := by gcongr
      _ = X ^ (-η + ((2 / 3 : ℝ) - ε) * (3 / 2 + 2 * η)) := by
          rw [← Real.rpow_mul hX_pos.le, ← Real.rpow_add hX_pos]
      _ ≤ X ^ (1 - η) := Real.rpow_le_rpow_of_exponent_le hX (by nlinarith)
  calc ‖delta2w W X p (a : ZMod p)‖
      ≤ C_tail * X ^ (-(1 : ℝ)) + C_c * (X / (p : ℝ) ^ 2) ^ (-η) * (p : ℝ) ^ (1 / 2 : ℝ) +
          C_l * (X / (p : ℝ) ^ 2) ^ (-η) * (p : ℝ) ^ (1 / 2 : ℝ) :=
        htri.trans (add_le_add (add_le_add (htail hp a hX hpX3) (hc hp a ha hX_pos))
          (hl hp a ha hX_pos))
    _ ≤ C_tail * (X ^ (1 - η) / (p : ℝ)) + C_c * (X ^ (1 - η) / (p : ℝ)) +
          C_l * (X ^ (1 - η) / (p : ℝ)) := by rw [mul_assoc C_c, mul_assoc C_l]; gcongr
    _ = _ := by ring

/-- Theorem 1 packaged as `ArithmeticFunction.HasSmoothDivisorLevel (2 / 3) Nat.Prime`. -/
theorem theorem_one_hasSmoothDivisorLevel :
    ArithmeticFunction.HasSmoothDivisorLevel (2 / 3 : ℝ) Nat.Prime := by
  rw [ArithmeticFunction.hasSmoothDivisorLevel_iff]; intro W hW ε hε
  obtain ⟨δ, hδ, C, hC, hbd⟩ := theorem_one_prime_level_two_thirds hW hε
  refine ⟨δ, hδ, C, hC, fun q a X hq hX ha hqX ↦ ?_⟩
  have htot_eq : (q.totient : ℂ) = (q : ℂ) - 1 := by
    rw [Nat.totient_prime hq, Nat.cast_sub hq.one_le, Nat.cast_one]
  have htot_pos : (0 : ℝ) < (q.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq.pos)
  have htot_le : (q.totient : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.totient_le q
  have hmain := hbd hq a ha hX hqX
  rw [smoothedDivisorSumAP_def, smoothedDivisorCoprimeSum_def] at hmain
  rw [htot_eq]; exact hmain.trans (by rw [mul_div_assoc]; gcongr)

end Papers.arxiv_2303_08093
