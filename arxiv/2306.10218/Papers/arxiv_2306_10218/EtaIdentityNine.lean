module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir Akbary, Zafer Selcuk Aygin, "Bounds
   for orders of zeros of a class of Eisenstein series and their applications on dual pairs of
   eta quotients", arXiv:2306.10218, https://arxiv.org/abs/2306.10218, DOI:
   https://doi.org/10.1090/proc/16533. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_10218.EtaCuspOrder
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.E2.Summable
import TauCeti.NumberTheory.ModularForms.DedekindEta.Basic
import TauCeti.NumberTheory.ModularForms.QExpansion.Basic
import TauCeti.NumberTheory.ModularForms.SturmBound

/-!
# Level-9 Weight-2 Eta-Quotient and Eisenstein Series Identity

Formal proof under standard Lean axioms of the level-9 weight-2 eta-quotient identity from
Corollary 1.4(1) of Akbary–Aygin (`arXiv:2306.10218`, `main.tex` line 350):

$$\frac{\eta(3z)^{10}}{\eta(z)^3 \eta(9z)^3} = 3 E_2(z) - 27 E_2(9z) \in \mathcal{E}_2(9).$$

## Proof outline

Let $f(z) = \eta(3z)^{10} / (\eta(z)^3 \eta(9z)^3)$ and
$g(z) = 3 E_2(z) - 27 E_2(9z) \in M_2(\Gamma_0(9))$.
1. **Logarithmic derivative of $f$**: By `ramanujanDeriv_etaQuotient_div`,
   $D(f)/f = 3 E_2(z) - 30 E_2(3z) + 27 E_2(9z)$, so
   $H(z) := D(f)/f + 4 E_2(z) = 10(E_2(z) - 3 E_2(3z)) - 3(E_2(z) - 9 E_2(9z))$ lies in
   $M_2(\Gamma_0(9))$.
2. **Differential identity in $M_4(\Gamma_0(9))$**: The Serre derivative
   $\partial_2 g = D(g) + 4 E_2 g$ and the product $H \cdot g$ both lie in $M_4(\Gamma_0(9))$,
   where the Sturm bound is $4 \cdot [\mathrm{SL}_2(\mathbb{Z}) : \Gamma_0(9)] / 12 = 4$. Matching
   their Fourier coefficients for $n \le 4$ yields $\partial_2 g = H \cdot g$, hence
   $D(g) = (D(f)/f) \cdot g$ on $\mathbb{H}$.
3. **Zero derivative of $g / f$**: Since $f$ is nonvanishing on $\mathbb{H}$, $D(g / f) = 0$ on
   $\mathbb{H}$, so $g / f$ is constant on the connected upper half-plane.
4. **Limit at $i\infty$**: Both $f(z) \to 1$ and $g(z) \to 1$ as $\mathrm{Im}\, z \to \infty$,
   so $g / f \equiv 1$, i.e. $f(z) = g(z)$ for all $z \in \mathbb{H}$.

## Main declarations

- `etaExpNine`: exponent function `1 ↦ -3, 3 ↦ 10, 9 ↦ -3, _ ↦ 0`.
- `etaQuotient_nine_eq`: explicit expansion `η(3z)^10 / (η(z)^3 * η(9z)^3)`.
- `etaNineMF`: the weight-2 level-9 modular form `3 • eisensteinDiffMF 9 9 _ _`.
- `etaNineMF_mem_eisensteinSpace`: membership `etaNineMF ∈ eisensteinSpace 2 9`.
- `etaQuotient_nine_eq_eisenstein`, `etaNineMF_apply_eq_etaQuotient`: the pointwise identity
  `η(3z)^10 / (η(z)^3 η(9z)^3) = 3 E_2(z) - 27 E_2(9z)` on `ℍ`.
-/

public section

open scoped ArithmeticFunction.sigma MatrixGroups ModularForm Manifold Pointwise Topology
open Complex CongruenceSubgroup Filter Matrix Matrix.SpecialLinearGroup UpperHalfPlane

namespace Papers.arxiv_2306_10218

/-! ### Exponent function and modular form definition -/

/-- The exponent function for the level-9 weight-2 eta quotient `η(3z)^10 / (η(z)^3 η(9z)^3)`. -/
def etaExpNine (t : ℕ) : ℤ :=
  if t = 1 then -3 else if t = 3 then 10 else if t = 9 then -3 else 0

theorem etaExpNine_def :
    etaExpNine =
      fun t : ℕ ↦ if t = 1 then -3 else if t = 3 then 10 else if t = 9 then -3 else 0 := by
  rfl

@[simp]
theorem etaExpNine_apply (t : ℕ) :
    etaExpNine t = if t = 1 then -3 else if t = 3 then 10 else if t = 9 then -3 else 0 := by
  rfl

/-- Explicit expansion of `etaQuotient 9 etaExpNine z` as `η(3z)^10 / (η(z)^3 η(9z)^3)`. -/
theorem etaQuotient_nine_eq (z : ℍ) :
    etaQuotient 9 etaExpNine z =
      ModularForm.eta ((3 : ℂ) * (z : ℂ)) ^ 10 /
        (ModularForm.eta (z : ℂ) ^ 3 * ModularForm.eta ((9 : ℂ) * (z : ℂ)) ^ 3) := by
  have hdiv : (9 : ℕ).divisors = {1, 3, 9} := by decide
  rw [etaQuotient_def, hdiv]
  simp only [Finset.prod_insert (show (1 : ℕ) ∉ ({3, 9} : Finset ℕ) by decide),
    Finset.prod_insert (show (3 : ℕ) ∉ ({9} : Finset ℕ) by decide), Finset.prod_singleton,
    etaExpNine_apply, Nat.cast_one, one_mul, Nat.cast_ofNat]
  norm_num; rw [div_eq_mul_inv, mul_inv]; ring

/-- The weight-2 level-9 Eisenstein modular form `3 * (E_2(z) - 9 E_2(9z))`. -/
noncomputable def etaNineMF : ModularForm ((Gamma0 9).map (mapGL ℝ)) 2 :=
  (3 : ℂ) • eisensteinDiffMF 9 9 (by norm_num) dvd_rfl

theorem etaNineMF_def :
    etaNineMF = (3 : ℂ) • eisensteinDiffMF 9 9 (by norm_num) dvd_rfl := by rfl

@[simp]
theorem etaNineMF_apply (z : ℍ) :
    etaNineMF z =
      3 * eisensteinSeries 2 z - 27 * eisensteinSeries 2 (scaleUHP 9 (by norm_num) z) := by
  rw [etaNineMF_def, smul_apply, eisensteinDiffMF_apply]
  simp only [smul_eq_mul, Nat.cast_ofNat]; ring

/-- `etaNineMF` belongs to the level-9 weight-2 Eisenstein space `ℰ_2(9)`. -/
theorem etaNineMF_mem_eisensteinSpace : etaNineMF ∈ eisensteinSpace 2 9 := by
  rw [etaNineMF_def, show (3 : ℂ) = ((3 : ℚ) : ℂ) by norm_num]
  exact rat_smul_mem_eisensteinSpace 3 (eisensteinDiffMF_mem_eisensteinSpace (by norm_num) dvd_rfl)

/-! ### Step 1: Logarithmic derivative of `etaQuotient 9 etaExpNine` and companion form `H` -/

/-- The companion weight-2 modular form
`H(z) = 10(E_2(z) - 3 E_2(3z)) - 3(E_2(z) - 9 E_2(9z)) = D(f)/f + 4 E_2(z)` in `M_2(Γ₀(9))`. -/
private noncomputable def logDerivShiftMF : ModularForm ((Gamma0 9).map (mapGL ℝ)) 2 :=
  (10 : ℂ) • eisensteinDiffMF 9 3 (by norm_num) (by decide) -
    (3 : ℂ) • eisensteinDiffMF 9 9 (by norm_num) dvd_rfl

private lemma logDerivShiftMF_apply (z : ℍ) :
    logDerivShiftMF z =
      7 * eisensteinSeries 2 z - 30 * eisensteinSeries 2 (scaleUHP 3 (by norm_num) z) +
        27 * eisensteinSeries 2 (scaleUHP 9 (by norm_num) z) := by
  change ((10 : ℂ) • eisensteinDiffMF 9 3 (by norm_num) (by decide) -
      (3 : ℂ) • eisensteinDiffMF 9 9 (by norm_num) dvd_rfl) z = _
  rw [sub_apply, smul_apply, smul_apply, eisensteinDiffMF_apply, eisensteinDiffMF_apply]
  simp only [smul_eq_mul, Nat.cast_ofNat]; ring

private lemma ramanujanDeriv_etaQuotient_nine_div (z : ℍ) :
    Derivative.normalizedDerivOfComplex (etaQuotient 9 etaExpNine) z /
        etaQuotient 9 etaExpNine z =
      logDerivShiftMF z + (2 : ℂ) * 12⁻¹ * EisensteinSeries.E2 z := by
  have hlog := ramanujanDeriv_etaQuotient_div 9 etaExpNine z
  rw [ramanujanDeriv_apply] at hlog
  have hdiv : (9 : ℕ).divisors = {1, 3, 9} := by decide
  have hsum : ∑ t ∈ (9 : ℕ).divisors.attach,
      ((t.1 : ℂ) * (etaExpNine t.1 : ℂ)) *
        eisensteinSeries 2 (scaleUHP t.1 (Nat.pos_of_mem_divisors t.2) z) =
      -3 * eisensteinSeries 2 z + 30 * eisensteinSeries 2 (scaleUHP 3 (by norm_num) z) -
        27 * eisensteinSeries 2 (scaleUHP 9 (by norm_num) z) := by
    have hattach : (9 : ℕ).divisors.attach =
        {⟨1, by decide⟩, ⟨3, by decide⟩, ⟨9, by decide⟩} := by
      ext ⟨t, ht⟩
      have : t ∈ ({1, 3, 9} : Finset ℕ) := hdiv ▸ ht
      simp only [Finset.mem_attach, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq,
        true_iff] at this ⊢
      exact this
    rw [hattach,
      Finset.sum_insert (show (⟨1, by decide⟩ : {x // x ∈ (9 : ℕ).divisors}) ∉
        ({⟨3, by decide⟩, ⟨9, by decide⟩} : Finset _) by decide),
      Finset.sum_insert (show (⟨3, by decide⟩ : {x // x ∈ (9 : ℕ).divisors}) ∉
        ({⟨9, by decide⟩} : Finset _) by decide),
      Finset.sum_singleton]
    simp only [etaExpNine_apply, scaleUHP_one, Nat.cast_one, Nat.cast_ofNat]
    norm_num; ring
  rw [hlog, hsum, logDerivShiftMF_apply, eisensteinSeries_two_apply]
  ring

/-! ### Step 2: Serre-derivative identity `∂₂(etaNineMF) = logDerivShiftMF * etaNineMF` -/

private lemma analyticAt_cuspFunction_E2_local :
    AnalyticAt ℂ (UpperHalfPlane.cuspFunction 1 EisensteinSeries.E2) 0 := by
  have hper : Function.Periodic (EisensteinSeries.E2 ∘ UpperHalfPlane.ofComplex) 1 := by
    refine UpperHalfPlane.periodic_comp_ofComplex fun τ ↦ ?_
    have h := eisensteinSeries_T_smul (k := 2) (by decide) (by norm_num) τ
    rw [UpperHalfPlane.modular_T_smul, eisensteinSeries_two_apply, eisensteinSeries_two_apply] at h
    exact mul_left_cancel₀ (by norm_num : (-1 / 24 : ℂ) ≠ 0) h
  exact UpperHalfPlane.analyticAt_cuspFunction_zero one_pos hper _root_.E2_mdifferentiable
    EisensteinSeries.isBoundedAtImInfty_E2

private lemma qExpansion_E2_coeff_local (m : ℕ) :
    (UpperHalfPlane.qExpansion 1 EisensteinSeries.E2).coeff m =
      if m = 0 then 1 else -24 * (σ 1 m : ℂ) := by
  have hsum : ∀ τ : ℍ,
      HasSum (fun n : ℕ ↦ (if n = 0 then (1 : ℂ) else -24 * σ 1 n) •
        Function.Periodic.qParam 1 τ ^ n) (EisensteinSeries.E2 τ) := fun τ ↦ by
    simpa [Function.Periodic.qParam, Complex.ofReal_one, div_one] using
      EisensteinSeries.hasSum_qExpansion_E2 (z := τ)
  exact (TauCeti.UpperHalfPlane.qExpansion_coeff_unique one_pos
    analyticAt_cuspFunction_E2_local hsum m).symm

private lemma qExpansion_normalizedDeriv_eq {f : ℍ → ℂ}
    (hfper : Function.Periodic (f ∘ UpperHalfPlane.ofComplex) 1) (hfhol : MDiff f)
    (hfbdd : IsBoundedAtImInfty f) :
    UpperHalfPlane.qExpansion 1 (Derivative.normalizedDerivOfComplex f) =
      PowerSeries.X * PowerSeries.derivative (UpperHalfPlane.qExpansion 1 f) := by
  have hanF := UpperHalfPlane.analyticAt_cuspFunction_zero one_pos hfper hfhol hfbdd
  have hdiff := UpperHalfPlane.differentiableOn_cuspFunction_ball one_pos hfper hfhol hfbdd
  have hcusp : UpperHalfPlane.cuspFunction 1 (Derivative.normalizedDerivOfComplex f) =ᶠ[𝓝[≠] 0]
      fun q ↦ q * deriv (UpperHalfPlane.cuspFunction 1 f) q := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) one_pos)] with q hq hqb
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hq
    have hqb' : ‖q‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hqb
    have him := Function.Periodic.im_invQParam_pos_of_norm_lt_one one_pos hqb' hq
    set τ : ℍ := ⟨Function.Periodic.invQParam 1 q, him⟩
    have hqτ : Function.Periodic.qParam 1 (τ : ℂ) = q :=
      Function.Periodic.qParam_right_inv one_ne_zero hq
    rw [TauCeti.UpperHalfPlane.cuspFunction_of_ne_zero hq,
      UpperHalfPlane.ofComplex_apply_of_im_pos him]
    have hev : f ∘ UpperHalfPlane.ofComplex =ᶠ[𝓝 (τ : ℂ)]
        (UpperHalfPlane.cuspFunction 1 f) ∘ (Function.Periodic.qParam 1) := by
      filter_upwards [UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos] with w hw
      rw [Function.comp_apply, Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos hw,
        ← UpperHalfPlane.eq_cuspFunction ⟨w, hw⟩ one_ne_zero hfper]
    have hd1 : DifferentiableAt ℂ (UpperHalfPlane.cuspFunction 1 f)
        (Function.Periodic.qParam 1 (τ : ℂ)) :=
      hqτ ▸ hdiff.differentiableAt (Metric.isOpen_ball.mem_nhds hqb)
    have hd2 : HasDerivAt (Function.Periodic.qParam 1)
        (2 * Real.pi * Complex.I * Function.Periodic.qParam 1 (τ : ℂ)) (τ : ℂ) := by
      simpa [mul_comm, Complex.ofReal_one, div_one] using
        TauCeti.Periodic.hasDerivAt_qParam 1 (τ : ℂ)
    rw [Derivative.normalizedDerivOfComplex, hev.deriv_eq,
      (hd1.hasDerivAt.comp (τ : ℂ) hd2).deriv, hqτ]
    field_simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hcusp0 := TauCeti.UpperHalfPlane.cuspFunction_eventuallyEq_nhds_of_continuousAt hcusp
    (continuousAt_id.mul hanF.deriv.continuousAt)
  ext m
  rcases m with _ | m
  · simp [UpperHalfPlane.qExpansion_coeff, hcusp0.eq_of_nhds]
  · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative,
      UpperHalfPlane.qExpansion_coeff, UpperHalfPlane.qExpansion_coeff, hcusp0.iteratedDeriv_eq,
      iteratedDeriv_fun_mul (f := fun q ↦ q) contDiffAt_id hanF.deriv.contDiffAt,
      Finset.sum_eq_single 1]
    · simp only [Nat.choose_one_right, Nat.cast_add, Nat.cast_one, iteratedDeriv_fun_id_zero,
        ite_true, mul_one, Nat.add_sub_cancel, ← iteratedDeriv_succ', Nat.factorial_succ,
        Nat.cast_mul]
      have hfac : ((m.factorial : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
      have hm1 : (m : ℂ) + 1 ≠ 0 := by exact_mod_cast m.succ_ne_zero
      field_simp [hfac, hm1]
    · intro i _ hi
      rw [iteratedDeriv_fun_id_zero, ite_eq_right_iff.mpr (fun h ↦ (hi h).elim), mul_zero, zero_mul]
    · exact fun h ↦ absurd (Finset.mem_range.mpr (by omega)) h

private lemma qExpansion_coeff_eisensteinDiffMF_nine {d : ℕ} (hd1 : 1 < d) (hd9 : d ∣ 9) (n : ℕ) :
    (UpperHalfPlane.qExpansion 1 (eisensteinDiffMF 9 d hd1 hd9)).coeff n =
      if n = 0 then ((d : ℂ) - 1) / 24
      else (σ 1 n : ℂ) - if d ∣ n then (d : ℂ) * (σ 1 (n / d) : ℂ) else 0 := by
  have h1per := TauCeti.one_mem_strictPeriods_Gamma0_map 9
  have hEq : (⇑(eisensteinDiffMF 9 d hd1 hd9) : ℍ → ℂ) =
      (-1 / 24 : ℂ) • ⇑(TauCeti.EisensteinSeries.correctedE2AtLevel 9 ⟨d, hd1, hd9⟩) := by
    rw [eisensteinDiffMF_def]; rfl
  have han := ModularFormClass.analyticAt_cuspFunction_zero
    (f := TauCeti.EisensteinSeries.correctedE2AtLevel 9 ⟨d, hd1, hd9⟩) one_pos h1per
  rw [hEq, UpperHalfPlane.qExpansion_smul han, map_smul,
    TauCeti.EisensteinSeries.qExpansion_coeff_correctedE2AtLevel]
  by_cases hn : n = 0
  · simp [hn]; ring
  · simp only [hn, ↓reduceIte, smul_eq_mul]; split_ifs <;> ring

private lemma qExpansion_etaNineMF_coeff_lt_five (n : ℕ) (hn : n < 5) :
    (UpperHalfPlane.qExpansion 1 etaNineMF).coeff n = (![1, 3, 9, 12, 21] : Fin 5 → ℂ) ⟨n, hn⟩ := by
  have h1per := TauCeti.one_mem_strictPeriods_Gamma0_map 9
  have hEq : (⇑etaNineMF : ℍ → ℂ) = (3 : ℂ) • ⇑(eisensteinDiffMF 9 9 (by norm_num) dvd_rfl) := by
    rw [etaNineMF_def]; rfl
  have han := ModularFormClass.analyticAt_cuspFunction_zero
    (f := eisensteinDiffMF 9 9 (by norm_num) dvd_rfl) one_pos h1per
  rw [hEq, UpperHalfPlane.qExpansion_smul han, map_smul, qExpansion_coeff_eisensteinDiffMF_nine]
  have hs1 : σ 1 1 = 1 := by decide
  have hs2 : σ 1 2 = 3 := by decide
  have hs3 : σ 1 3 = 4 := by decide
  have hs4 : σ 1 4 = 7 := by decide
  interval_cases n <;> simp [hs1, hs2, hs3, hs4] <;> norm_num

private lemma qExpansion_logDerivShiftMF_coeff_lt_five (n : ℕ) (hn : n < 5) :
    (UpperHalfPlane.qExpansion 1 logDerivShiftMF).coeff n =
      (![-1 / 6, 7, 21, -2, 49] : Fin 5 → ℂ) ⟨n, hn⟩ := by
  have h1per := TauCeti.one_mem_strictPeriods_Gamma0_map 9
  let f3 := eisensteinDiffMF 9 3 (by norm_num) (by decide)
  let f9 := eisensteinDiffMF 9 9 (by norm_num) dvd_rfl
  have han3 := ModularFormClass.analyticAt_cuspFunction_zero (f := f3) one_pos h1per
  have han9 := ModularFormClass.analyticAt_cuspFunction_zero (f := f9) one_pos h1per
  have hsub : UpperHalfPlane.qExpansion 1 logDerivShiftMF =
      (10 : ℂ) • UpperHalfPlane.qExpansion 1 f3 - (3 : ℂ) • UpperHalfPlane.qExpansion 1 f9 := by
    change UpperHalfPlane.qExpansion 1 (⇑((10 : ℂ) • f3) - ⇑((3 : ℂ) • f9)) = _
    rw [ModularForm.qExpansion_sub one_pos h1per ((10 : ℂ) • f3) ((3 : ℂ) • f9)]
    have hs3 : (⇑((10 : ℂ) • f3) : ℍ → ℂ) = (10 : ℂ) • ⇑f3 := rfl
    have hs9 : (⇑((3 : ℂ) • f9) : ℍ → ℂ) = (3 : ℂ) • ⇑f9 := rfl
    rw [hs3, hs9, UpperHalfPlane.qExpansion_smul han3, UpperHalfPlane.qExpansion_smul han9]
  rw [hsub, map_sub, map_smul, map_smul, qExpansion_coeff_eisensteinDiffMF_nine,
    qExpansion_coeff_eisensteinDiffMF_nine]
  have hs1 : σ 1 1 = 1 := by decide
  have hs2 : σ 1 2 = 3 := by decide
  have hs3 : σ 1 3 = 4 := by decide
  have hs4 : σ 1 4 = 7 := by decide
  interval_cases n <;> simp [hs1, hs2, hs3, hs4] <;> norm_num

private lemma coeff_X_mul_deriv (p : PowerSeries ℂ) (n : ℕ) :
    (PowerSeries.X * PowerSeries.derivative p).coeff n = (n : ℂ) * p.coeff n := by
  rcases n with _ | n
  · simp [PowerSeries.coeff_zero_X_mul]
  · simp [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, mul_comm]

private lemma serreDerivative_etaNineMF_eq_mul :
    Derivative.serreDerivativeMF 2 etaNineMF (Subgroup.map_le_range (mapGL ℝ) (Gamma0 9)) =
      logDerivShiftMF.mul etaNineMF := by
  have h1per := TauCeti.one_mem_strictPeriods_Gamma0_map 9
  have hcard : Nat.card (𝒮ℒ ⧸ (((Gamma0 9).map (mapGL ℝ)).subgroupOf 𝒮ℒ)) = 12 := by
    rw [← Subgroup.index_eq_card, ← Subgroup.relIndex, MonoidHom.range_eq_map (mapGL ℝ),
      ← Subgroup.relIndex_comap,
      Subgroup.comap_map_eq_self_of_injective Matrix.SpecialLinearGroup.mapGL_injective,
      Subgroup.relIndex_top_right, show (9 : ℕ) = 3 ^ 2 by norm_num,
      CongruenceSubgroup.Gamma0_prime_power_index 3 Nat.prime_three 2 (by norm_num)]
    norm_num
  have hper_g : Function.Periodic (⇑etaNineMF ∘ UpperHalfPlane.ofComplex) 1 :=
    SlashInvariantFormClass.periodic_comp_ofComplex etaNineMF h1per
  have hhol_g : MDiff (⇑etaNineMF) := ModularFormClass.holo etaNineMF
  have hbdd_g : IsBoundedAtImInfty (⇑etaNineMF) := ModularFormClass.bdd_at_infty etaNineMF
  have han_g := ModularFormClass.analyticAt_cuspFunction_zero (f := etaNineMF) one_pos h1per
  have han_Dg : AnalyticAt ℂ
      (UpperHalfPlane.cuspFunction 1 (Derivative.normalizedDerivOfComplex ⇑etaNineMF)) 0 := by
    have hper_Dg : Function.Periodic
        (Derivative.normalizedDerivOfComplex ⇑etaNineMF ∘ UpperHalfPlane.ofComplex) 1 := by
      refine UpperHalfPlane.periodic_comp_ofComplex fun τ ↦ ?_
      have hT : (ModularGroup.T : SL(2, ℤ)) ∈ Gamma0 9 :=
        CongruenceSubgroup.mem_Gamma0_iff_dvd.mpr (by simp [ModularGroup.T])
      have hslash : (⇑etaNineMF : ℍ → ℂ) ∣[(2 : ℤ)] ModularGroup.T = ⇑etaNineMF := by
        rw [ModularForm.SL_slash, Matrix.SpecialLinearGroup.coe_GL_eq_mapGL]
        exact etaNineMF.slash_action_eq' (mapGL ℝ ModularGroup.T) (Subgroup.mem_map_of_mem _ hT)
      have hD :=
        Derivative.normalizedDerivOfComplex_SL_slash (k := 2) hhol_g (γ := ModularGroup.T)
      rw [hslash] at hD
      have hw := congrFun hD τ
      rw [Pi.sub_apply, ModularForm.SL_slash_apply, UpperHalfPlane.modular_T_smul] at hw
      have hden : denom ModularGroup.T τ = 1 := by
        change (((ModularGroup.T 1 0 : ℤ) : ℝ) : ℂ) * (τ : ℂ) +
          (((ModularGroup.T 1 1 : ℤ) : ℝ) : ℂ) = 1
        simp [ModularGroup.T]
      have h10 : ((ModularGroup.T 1 0 : ℤ) : ℂ) = 0 := by simp [ModularGroup.T]
      rw [hden, h10, _root_.one_zpow, mul_one, zero_div, mul_zero, zero_mul, sub_zero] at hw
      exact hw.symm
    exact UpperHalfPlane.analyticAt_cuspFunction_zero one_pos hper_Dg
      (Derivative.normalizedDerivOfComplex_mdifferentiable hhol_g)
      (Derivative.isBoundedAtImInfty_normalizedDerivOfComplex hhol_g hbdd_g)
  have han_E2 : AnalyticAt ℂ (UpperHalfPlane.cuspFunction 1 EisensteinSeries.E2) 0 :=
    analyticAt_cuspFunction_E2_local
  have han_E2g : AnalyticAt ℂ
      (UpperHalfPlane.cuspFunction 1 (EisensteinSeries.E2 * ⇑etaNineMF)) 0 := by
    have hmul : UpperHalfPlane.cuspFunction 1 (EisensteinSeries.E2 * ⇑etaNineMF) =ᶠ[𝓝 0]
        fun q ↦ UpperHalfPlane.cuspFunction 1 EisensteinSeries.E2 q *
          UpperHalfPlane.cuspFunction 1 (⇑etaNineMF) q :=
      TauCeti.UpperHalfPlane.cuspFunction_eventuallyEq_nhds_of_continuousAt
        (TauCeti.UpperHalfPlane.cuspFunction_map₂_eventuallyEq (· * ·) _ _)
        (han_E2.continuousAt.mul han_g.continuousAt)
    exact (han_E2.mul han_g).congr hmul.symm
  have hq_serre : UpperHalfPlane.qExpansion 1
      ⇑(Derivative.serreDerivativeMF 2 etaNineMF (Subgroup.map_le_range (mapGL ℝ) (Gamma0 9))) =
      PowerSeries.X * PowerSeries.derivative (UpperHalfPlane.qExpansion 1 etaNineMF) -
        ((2 : ℂ) * 12⁻¹) • (UpperHalfPlane.qExpansion 1 EisensteinSeries.E2 *
          UpperHalfPlane.qExpansion 1 etaNineMF) := by
    have hcoe : (⇑(Derivative.serreDerivativeMF 2 etaNineMF
        (Subgroup.map_le_range (mapGL ℝ) (Gamma0 9))) : ℍ → ℂ) =
        Derivative.normalizedDerivOfComplex (⇑etaNineMF) -
          ((2 : ℂ) * 12⁻¹) • (EisensteinSeries.E2 * ⇑etaNineMF) := by
      ext z
      rw [Derivative.coe_serreDerivativeMF, Derivative.serreDerivative_apply]
      simp only [Pi.sub_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul, Int.cast_ofNat]
      ring
    rw [hcoe, UpperHalfPlane.qExpansion_sub han_Dg (by
        have hsm : UpperHalfPlane.cuspFunction 1
            (((2 : ℂ) * 12⁻¹) • (EisensteinSeries.E2 * ⇑etaNineMF)) =ᶠ[𝓝 0]
            fun q ↦ ((2 : ℂ) * 12⁻¹) *
              UpperHalfPlane.cuspFunction 1 (EisensteinSeries.E2 * ⇑etaNineMF) q :=
          TauCeti.UpperHalfPlane.cuspFunction_eventuallyEq_nhds_of_continuousAt
            (TauCeti.UpperHalfPlane.cuspFunction_map_eventuallyEq (((2 : ℂ) * 12⁻¹) * ·) _)
            (continuousAt_const.mul han_E2g.continuousAt)
        exact (analyticAt_const.mul han_E2g).congr hsm.symm),
      qExpansion_normalizedDeriv_eq hper_g hhol_g hbdd_g,
      UpperHalfPlane.qExpansion_smul han_E2g, UpperHalfPlane.qExpansion_mul han_E2 han_g]
  apply ModularForm.eq_of_sturm_bound
  intro i hi
  rw [hcard] at hi
  rw [CongruenceSubgroup.strictWidthInfty_Gamma0 9, hq_serre,
    ModularForm.qExpansion_mul one_pos h1per, map_sub, map_smul, coeff_X_mul_deriv,
    PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  have hg0 := qExpansion_etaNineMF_coeff_lt_five 0 (by omega)
  have hg1 := qExpansion_etaNineMF_coeff_lt_five 1 (by omega)
  have hg2 := qExpansion_etaNineMF_coeff_lt_five 2 (by omega)
  have hg3 := qExpansion_etaNineMF_coeff_lt_five 3 (by omega)
  have hg4 := qExpansion_etaNineMF_coeff_lt_five 4 (by omega)
  have hH0 := qExpansion_logDerivShiftMF_coeff_lt_five 0 (by omega)
  have hH1 := qExpansion_logDerivShiftMF_coeff_lt_five 1 (by omega)
  have hH2 := qExpansion_logDerivShiftMF_coeff_lt_five 2 (by omega)
  have hH3 := qExpansion_logDerivShiftMF_coeff_lt_five 3 (by omega)
  have hH4 := qExpansion_logDerivShiftMF_coeff_lt_five 4 (by omega)
  have hE0 := qExpansion_E2_coeff_local 0
  have hE1 := qExpansion_E2_coeff_local 1
  have hE2 := qExpansion_E2_coeff_local 2
  have hE3 := qExpansion_E2_coeff_local 3
  have hE4 := qExpansion_E2_coeff_local 4
  have hs1 : σ 1 1 = 1 := by decide
  have hs2 : σ 1 2 = 3 := by decide
  have hs3 : σ 1 3 = 4 := by decide
  have hs4 : σ 1 4 = 7 := by decide
  have hi5 : i ≤ 4 := by omega
  interval_cases i <;>
    simp only [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
      Finset.sum_range_zero, zero_add, smul_eq_mul, hg0, hg1, hg2, hg3, hg4,
      hH0, hH1, hH2, hH3, hH4, hE0, hE1, hE2, hE3, hE4, hs1, hs2, hs3, hs4] <;>
    norm_num

/-! ### Step 3: Limit at `i∞` and constancy of `etaNineMF / etaQuotient 9 etaExpNine` -/

private lemma tendsto_etaQuotient_nine_atImInfty :
    Tendsto (etaQuotient 9 etaExpNine) atImInfty (𝓝 1) := by
  let ep : ℂ → ℂ := fun q ↦ ∏' n : ℕ, (1 - q ^ (n + 1))
  have h0 : ep 0 = 1 := by simp [ep]
  have hc1 : ContinuousAt ep 0 :=
    ((ModularForm.differentiableOn_tprod_one_sub_pow.analyticOnNhd Metric.isOpen_ball) 0
      (Metric.mem_ball_self zero_lt_one)).continuousAt
  have hc3 : ContinuousAt (fun q : ℂ ↦ ep (q ^ 3)) 0 :=
    hc1.comp_of_eq (continuousAt_id.pow 3) (by simp)
  have hc9 : ContinuousAt (fun q : ℂ ↦ ep (q ^ 9)) 0 :=
    hc1.comp_of_eq (continuousAt_id.pow 9) (by simp)
  have hcont : ContinuousAt (fun q : ℂ ↦ ep (q ^ 3) ^ 10 / (ep q ^ 3 * ep (q ^ 9) ^ 3)) 0 :=
    (hc3.pow 10).div ((hc1.pow 3).mul (hc9.pow 3)) (by simp [h0])
  have hq_tend : Tendsto (fun z : ℍ ↦ Function.Periodic.qParam 1 z) atImInfty (𝓝 (0 : ℂ)) := by
    rw [tendsto_zero_iff_norm_tendsto_zero,
      show (fun w : ℍ ↦ ‖Function.Periodic.qParam 1 w‖) =
          fun w ↦ Real.exp (-(2 * Real.pi * w.im)) from funext fun w ↦ by
        rw [Function.Periodic.norm_qParam, div_one, UpperHalfPlane.coe_im]; congr 1; ring]
    exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      ((Filter.tendsto_comap : Tendsto UpperHalfPlane.im atImInfty atTop).const_mul_atTop
        (by positivity)))
  have hcomp := hcont.tendsto.comp hq_tend
  have heq : (fun q : ℂ ↦ ep (q ^ 3) ^ 10 / (ep q ^ 3 * ep (q ^ 9) ^ 3)) ∘
      (fun z : ℍ ↦ Function.Periodic.qParam 1 z) = etaQuotient 9 etaExpNine := funext fun z ↦ by
    dsimp only [Function.comp_apply]
    symm
    rw [etaQuotient_nine_eq, TauCeti.ModularForm.eta_eq_exp_mul_tprod,
      TauCeti.ModularForm.eta_eq_exp_mul_tprod, TauCeti.ModularForm.eta_eq_exp_mul_tprod]
    have hq : Function.Periodic.qParam 1 z = Complex.exp (2 * Real.pi * Complex.I * (z : ℂ)) := by
      simp [Function.Periodic.qParam]
    have hqk (k : ℕ) : Complex.exp (2 * Real.pi * Complex.I * ((k : ℂ) * (z : ℂ))) =
        Function.Periodic.qParam 1 z ^ k := by rw [hq, ← Complex.exp_nat_mul]; congr 1; ring
    rw [← hq, show (3 : ℂ) = ((3 : ℕ) : ℂ) from rfl, show (9 : ℂ) = ((9 : ℕ) : ℂ) from rfl,
      hqk 3, hqk 9]
    change (Complex.exp (2 * Real.pi * Complex.I * (((3 : ℕ) : ℂ) * (z : ℂ)) / 24) *
        ep (Function.Periodic.qParam 1 z ^ 3)) ^ 10 /
      ((Complex.exp (2 * Real.pi * Complex.I * (z : ℂ) / 24) *
          ep (Function.Periodic.qParam 1 z)) ^ 3 *
        (Complex.exp (2 * Real.pi * Complex.I * (((9 : ℕ) : ℂ) * (z : ℂ)) / 24) *
          ep (Function.Periodic.qParam 1 z ^ 9)) ^ 3) = _
    rw [mul_pow, mul_pow, mul_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul,
      ← Complex.exp_nat_mul, show
        Complex.exp ((10 : ℕ) * (2 * Real.pi * Complex.I * (((3 : ℕ) : ℂ) * (z : ℂ)) / 24)) =
        Complex.exp ((3 : ℕ) * (2 * Real.pi * Complex.I * (z : ℂ) / 24)) *
          Complex.exp ((3 : ℕ) * (2 * Real.pi * Complex.I * (((9 : ℕ) : ℂ) * (z : ℂ)) / 24)) by
        rw [← Complex.exp_add]; congr 1; push_cast; ring]
    have hq1 : ‖Function.Periodic.qParam 1 z‖ < 1 := by
      rw [Function.Periodic.norm_qParam, div_one, Real.exp_lt_one_iff, UpperHalfPlane.coe_im]
      nlinarith [Real.pi_pos, z.im_pos]
    have hp1 : ep (Function.Periodic.qParam 1 z) ≠ 0 := TauCeti.tprod_one_sub_pow_ne_zero hq1
    have hp9 : ep (Function.Periodic.qParam 1 z ^ 9) ≠ 0 :=
      TauCeti.tprod_one_sub_pow_ne_zero (by
        rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq1 (by norm_num))
    field_simp [Complex.exp_ne_zero, hp1, hp9]
  rw [heq] at hcomp
  simpa only [zero_pow (by norm_num : 3 ≠ 0), zero_pow (by norm_num : 9 ≠ 0), h0,
    one_pow, mul_one, div_one] using hcomp

/-- The level-9 weight-2 eta quotient equals `3 E_2(z) - 27 E_2(9z)` identically on `ℍ`
(Corollary 1.4(1) of Akbary–Aygin, `main.tex` line 350). -/
theorem etaQuotient_nine_eq_eisenstein (z : ℍ) :
    etaQuotient 9 etaExpNine z =
      3 * eisensteinSeries 2 z - 27 * eisensteinSeries 2 (scaleUHP 9 (by norm_num) z) := by
  let f : ℍ → ℂ := etaQuotient 9 etaExpNine
  let g : ℍ → ℂ := etaNineMF
  have hf_hol : MDiff f := etaQuotient_mdifferentiable 9 etaExpNine
  have hg_hol : MDiff g := ModularFormClass.holo etaNineMF
  have hf_ne : ∀ w : ℍ, f w ≠ 0 := etaQuotient_ne_zero 9 etaExpNine
  have hDg_eq : ∀ w : ℍ,
      Derivative.normalizedDerivOfComplex g w * f w =
        g w * Derivative.normalizedDerivOfComplex f w := fun w ↦ by
    have hserre := congrFun (congrArg DFunLike.coe serreDerivative_etaNineMF_eq_mul) w
    rw [Derivative.coe_serreDerivativeMF, Derivative.serreDerivative_apply] at hserre
    change Derivative.normalizedDerivOfComplex g w -
        (2 : ℂ) * 12⁻¹ * EisensteinSeries.E2 w * g w = logDerivShiftMF w * g w at hserre
    have hlog := ramanujanDeriv_etaQuotient_nine_div w
    change Derivative.normalizedDerivOfComplex f w / f w =
      logDerivShiftMF w + (2 : ℂ) * 12⁻¹ * EisensteinSeries.E2 w at hlog
    have hDf : Derivative.normalizedDerivOfComplex f w =
        (logDerivShiftMF w + (2 : ℂ) * 12⁻¹ * EisensteinSeries.E2 w) * f w :=
      (div_eq_iff (hf_ne w)).mp hlog
    rw [hDf]
    linear_combination f w * hserre
  let qfun : ℍ → ℂ := fun w ↦ g w / f w
  have hq_diff : DifferentiableOn ℂ (qfun ∘ UpperHalfPlane.ofComplex)
      UpperHalfPlane.upperHalfPlaneSet := by
    have hq_hol : MDiff qfun := fun w ↦ (hg_hol w).div (hf_hol w) (hf_ne w)
    exact UpperHalfPlane.mdifferentiable_iff.mp hq_hol
  have hq_deriv_zero : UpperHalfPlane.upperHalfPlaneSet.EqOn
      (deriv (qfun ∘ UpperHalfPlane.ofComplex)) 0 := by
    intro w hw
    let τ : ℍ := ⟨w, hw⟩
    have hcoe : (τ : ℂ) = w := rfl
    have hf_d : DifferentiableAt ℂ (f ∘ UpperHalfPlane.ofComplex) w :=
      (UpperHalfPlane.mdifferentiable_iff.mp hf_hol).differentiableAt
        (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hw)
    have hg_d : DifferentiableAt ℂ (g ∘ UpperHalfPlane.ofComplex) w :=
      (UpperHalfPlane.mdifferentiable_iff.mp hg_hol).differentiableAt
        (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hw)
    have hcomp : qfun ∘ UpperHalfPlane.ofComplex =
        fun u ↦ (g ∘ UpperHalfPlane.ofComplex) u / (f ∘ UpperHalfPlane.ofComplex) u := rfl
    have hfw : (f ∘ UpperHalfPlane.ofComplex) w = f τ := by
      simp [UpperHalfPlane.ofComplex_apply_of_im_pos hw, τ]
    have hgw : (g ∘ UpperHalfPlane.ofComplex) w = g τ := by
      simp [UpperHalfPlane.ofComplex_apply_of_im_pos hw, τ]
    have hne : (f ∘ UpperHalfPlane.ofComplex) w ≠ 0 := hfw ▸ hf_ne τ
    rw [hcomp, deriv_fun_div hg_d hf_d hne, hfw, hgw, Pi.zero_apply]
    have hDτ := hDg_eq τ
    simp only [Derivative.normalizedDerivOfComplex, hcoe] at hDτ
    have hnum : deriv (g ∘ UpperHalfPlane.ofComplex) w * f τ -
        g τ * deriv (f ∘ UpperHalfPlane.ofComplex) w = 0 := by
      have hc : (2 * (Real.pi : ℂ) * Complex.I)⁻¹ ≠ 0 :=
        inv_ne_zero (mul_ne_zero
          (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
          Complex.I_ne_zero)
      exact mul_left_cancel₀ hc (by linear_combination hDτ)
    rw [hnum, zero_div]
  have hpre : IsPreconnected UpperHalfPlane.upperHalfPlaneSet := by
    refine Convex.isPreconnected (fun x hx y hy a b ha hb hab ↦ ?_)
    change 0 < (a • x + b • y).im
    simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero]
    have hax : 0 < x.im := hx
    have hby : 0 < y.im := hy
    rcases ha.eq_or_lt with rfl | ha'
    · rw [zero_add] at hab; subst hab; simpa using hby
    · nlinarith
  have hq_const : ∀ w : ℍ, qfun w = qfun UpperHalfPlane.I := fun w ↦ by
    have h := UpperHalfPlane.isOpen_upperHalfPlaneSet.is_const_of_deriv_eq_zero hpre hq_diff
      hq_deriv_zero w.im_pos UpperHalfPlane.I.im_pos
    change qfun (UpperHalfPlane.ofComplex (w : ℂ)) =
      qfun (UpperHalfPlane.ofComplex (UpperHalfPlane.I : ℂ)) at h
    rwa [UpperHalfPlane.ofComplex_apply_of_im_pos w.im_pos,
      UpperHalfPlane.ofComplex_apply_of_im_pos UpperHalfPlane.I.im_pos,
      UpperHalfPlane.mk_coe, UpperHalfPlane.mk_coe] at h
  have hlim_g : Tendsto g atImInfty (𝓝 1) := by
    have h := ModularFormClass.tendsto_atImInfty (f := etaNineMF) one_pos
      (TauCeti.one_mem_strictPeriods_Gamma0_map 9)
    rwa [qExpansion_etaNineMF_coeff_lt_five 0 (by norm_num)] at h
  have hlim_q : Tendsto qfun atImInfty (𝓝 1) := by
    simpa only [div_one, Pi.div_def] using
      hlim_g.div tendsto_etaQuotient_nine_atImInfty one_ne_zero
  have hlim_q_const : Tendsto qfun atImInfty (𝓝 (qfun UpperHalfPlane.I)) := by
    rw [show qfun = fun _ ↦ qfun UpperHalfPlane.I from funext hq_const]; exact tendsto_const_nhds
  have hqI : qfun UpperHalfPlane.I = 1 := tendsto_nhds_unique hlim_q_const hlim_q
  have hqz : g z / f z = 1 := (hq_const z).trans hqI
  have hfg : f z = g z := ((div_eq_one_iff_eq (hf_ne z)).mp hqz).symm
  exact hfg.trans (etaNineMF_apply z)

/-- Pointwise evaluation of `etaNineMF` recovers `etaQuotient 9 etaExpNine`. -/
theorem etaNineMF_apply_eq_etaQuotient (z : ℍ) :
    etaNineMF z = etaQuotient 9 etaExpNine z := by
  rw [etaNineMF_apply, etaQuotient_nine_eq_eisenstein]

end Papers.arxiv_2306_10218
