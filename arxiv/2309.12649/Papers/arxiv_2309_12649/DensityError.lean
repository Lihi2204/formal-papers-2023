module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Gabriela Ileana Sebe and Dan Lascu,
"On the ψ-mixing coefficients of Rényi-type maps", arXiv:2309.12649 (v1),
https://arxiv.org/abs/2309.12649. Original paper copyright (c) 2023 Gabriela Ileana Sebe
and Dan Lascu, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2309_12649.LevyContraction

import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Future-Tail Uniform Relative Error $\varepsilon_{N, n}$ and Exact Formula for $n = 1$

Uniform relative error $\varepsilon_{N, n}$ of $\rho^t_N$ against $\rho_N$ on the tail
$\sigma$-algebras $\mathcal{B}^\infty_n$, its equivalence with the density-ratio supremum
$\varepsilon'_{N, n}$, and the exact closed form for $n = 1$ together with the series expansion for
$f^t_{N, 1}(x)$:

1. **Iterate densities (`renyiIterateDensity`)**: integral representation of
   $\frac{\mathrm{d}F^t_{N, n}(x)}{\mathrm{d}x}$ and the stationary identity for $\nu_N(x)$,
   together with the pushforward density formula on $\mathcal{B}^\infty_n$.
2. **Equivalence $\varepsilon_{N, n} = \varepsilon'_{N, n}$ (`renyiFutureError`,
   `renyiDensityError`)**: monotonicity in $n$ and proof of eqs. `(4.2)`–`(4.5)`.
3. **Exact formula for $\varepsilon_{N, 1}$ and series for $f^t_{N, 1}$**:
   $\varepsilon_{N, 1} = N \log(N / (N - 1)) - 1$ and
   $f^t_{N, 1}(x) = \sum_{i=N}^\infty \frac{t + N - 1}{(x + i + t - 1)^2}$.

## Main declarations

- `renyiIterateDensity`, `renyiDensity_eq_integral`,
  `Papers.arxiv_2309_12649.map_iterate_renyiMap_real_eq_integral`
- `Papers.arxiv_2309_12649.renyiFutureError`, `Papers.arxiv_2309_12649.renyiDensityError`,
  `renyiFutureError_antitone`, `renyiFutureError_eq_renyiDensityError`
- `renyiFutureError_one_eq`, `renyiIterateDensity_one_eq_tsum`

## Source correspondence

In `arXiv:2309.12649v1`:
- Section 4, eqs. `(4.2)`–`(4.5)` (lines 795–843): `renyiFutureError`, `renyiDensityError`,
  `renyiFutureError_antitone`, `renyiFutureError_eq_renyiDensityError`.
- Section 4, lines 844–895: `renyiFutureError_one_eq`, `renyiIterateDensity_one_eq_tsum`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped unitInterval ENNReal NNReal Topology Interval

namespace Papers.arxiv_2309_12649

private lemma coe_lt_one_of_ne_one {x : I} (hx : x ≠ 1) : (x : ℝ) < 1 :=
  lt_of_le_of_ne x.2.2 fun h ↦ hx (Subtype.ext h)
private lemma zero_le_I (x : I) : (0 : I) ≤ x := Subtype.coe_le_coe.1 x.2.1
private lemma le_one_I (x : I) : x ≤ (1 : I) := Subtype.coe_le_coe.1 x.2.2
private lemma Iic_one_eq_univ : Set.Iic (1 : I) = Set.univ := by
  ext x; exact ⟨fun _ ↦ trivial, fun _ ↦ le_one_I x⟩

/-! ### 1. Iterate Densities and Stationary Kernel Identity -/

/-- Density $\frac{\mathrm{d}F^t_{N, n}(x)}{\mathrm{d}x} =
\int_I \frac{N(N - 1 + s)}{[N - (1 - x)(1 - s)]^2}\,\mathrm{d}(\rho^t_N \circ (s^t_{N, n})^{-1})(s)$
for $x \in [0, 1]$. -/
@[nolint defsWithUnderscore]
def renyiIterateDensity (N : ℕ) (t : I) (n : ℕ) (x : ℝ) : ℝ :=
  ∫ s : I, (N : ℝ) * ((N : ℝ) - 1 + (s : ℝ)) / ((N : ℝ) - (1 - x) * (1 - (s : ℝ))) ^ 2
    ∂((renyiCondMeasure N t).map (renyiState N t n))
theorem renyiIterateDensity_def (N : ℕ) (t : I) (n : ℕ) (x : ℝ) :
    renyiIterateDensity N t n x =
      ∫ s : I, (N : ℝ) * ((N : ℝ) - 1 + (s : ℝ)) / ((N : ℝ) - (1 - x) * (1 - (s : ℝ))) ^ 2
        ∂((renyiCondMeasure N t).map (renyiState N t n)) := by rfl

private lemma renyiCondDenom_pos {N : ℕ} (hN : 2 ≤ N) {s x : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    0 < (N : ℝ) - (1 - x) * (1 - s) := by
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  nlinarith [hs.1, hs.2, hx.1, hx.2]

private lemma renyiCondDenom_ge {N : ℕ} (hN : 2 ≤ N) {s x : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (N : ℝ) - 1 ≤ (N : ℝ) - (1 - x) * (1 - s) := by
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  nlinarith [hs.1, hs.2, hx.1, hx.2]

theorem renyiIterateDensity_nonneg {N : ℕ} (hN : 2 ≤ N) (t : I) (n : ℕ) (x : ℝ) :
    0 ≤ renyiIterateDensity N t n x := by
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  rw [renyiIterateDensity_def]
  refine integral_nonneg fun s ↦ ?_
  exact div_nonneg (mul_nonneg (by positivity) (by linarith [s.2.1])) (sq_nonneg _)

/-- Continuity of $x \mapsto f^t_{N, n}(x)$ on $[0, 1]$. -/
theorem renyiIterateDensity_continuousOn {N : ℕ} (hN : 2 ≤ N) (t : I) (n : ℕ) :
    ContinuousOn (renyiIterateDensity N t n) (Set.Icc (0 : ℝ) 1) := by
  have := isProbabilityMeasure_renyiCondMeasure hN t
  have : IsProbabilityMeasure ((renyiCondMeasure N t).map (renyiState N t n)) :=
    ⟨by rw [Measure.map_apply (measurable_renyiState N t n) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  rw [continuousOn_iff_continuous_domRestrict]
  change Continuous fun x : Set.Icc (0 : ℝ) 1 ↦
    ∫ s : I, (N : ℝ) * ((N : ℝ) - 1 + (s : ℝ)) /
      ((N : ℝ) - (1 - (x : ℝ)) * (1 - (s : ℝ))) ^ 2
      ∂((renyiCondMeasure N t).map (renyiState N t n))
  refine continuous_of_dominated (bound := fun _ ↦ (N : ℝ) ^ 2 / ((N : ℝ) - 1) ^ 2) ?_ ?_
    (integrable_const _) ?_
  · intro x
    refine ((continuous_const.mul (continuous_const.add continuous_subtype_val)).div
      ((continuous_const.sub
        (continuous_const.mul (continuous_const.sub continuous_subtype_val))).pow 2)
      fun s ↦ (pow_pos (renyiCondDenom_pos hN s.2 x.2) 2).ne').aestronglyMeasurable
  · intro x
    refine Eventually.of_forall fun s ↦ ?_
    rw [Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (mul_nonneg (by positivity) (by linarith [s.2.1]))
      (sq_nonneg _))]
    have hden : ((N : ℝ) - 1) ^ 2 ≤ ((N : ℝ) - (1 - (x : ℝ)) * (1 - (s : ℝ))) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (renyiCondDenom_ge hN s.2 x.2) 2
    refine div_le_div₀ (by positivity) ?_ (pow_pos (by linarith) 2) hden
    nlinarith [s.2.2]
  · refine Eventually.of_forall fun s ↦ ?_
    refine Continuous.div continuous_const
      ((continuous_const.sub
        ((continuous_const.sub continuous_subtype_val).mul continuous_const)).pow 2)
      fun x ↦ (pow_pos (renyiCondDenom_pos hN s.2 x.2) 2).ne'

/-- Fundamental theorem of calculus for $f^t_{N, n}$:
$\int_0^x f^t_{N, n}(y)\,\mathrm{d}y = F^t_{N, n}(x)$ for all $x \in I$. -/
theorem integral_renyiIterateDensity_eq_renyiIterateCDF {N : ℕ} (hN : 2 ≤ N) (t : I) (n : ℕ)
    (x : I) :
    (∫ y in (0 : ℝ)..(x : ℝ), renyiIterateDensity N t n y) = renyiIterateCDF N t n x := by
  have := isProbabilityMeasure_renyiCondMeasure hN t
  let μ : Measure I := (renyiCondMeasure N t).map (renyiState N t n)
  have : IsProbabilityMeasure μ :=
    ⟨by rw [Measure.map_apply (measurable_renyiState N t n) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  let ν : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) (x : ℝ))
  have hν_fin : IsFiniteMeasure ν :=
    { measure_univ_lt_top := by
        rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top }
  let g : I × ℝ → ℝ := fun p ↦
    (N : ℝ) * ((N : ℝ) - 1 + (p.1 : ℝ)) / ((N : ℝ) - (1 - p.2) * (1 - (p.1 : ℝ))) ^ 2
  have hg_cont : ContinuousOn g (Set.univ ×ˢ Set.Icc (0 : ℝ) 1) := by
    refine (continuousOn_const.mul
      (continuousOn_const.add (continuous_subtype_val.comp continuous_fst).continuousOn)).div ?_
      fun (p : I × ℝ) (hp : p ∈ Set.univ ×ˢ Set.Icc (0 : ℝ) 1) ↦
        (pow_pos (renyiCondDenom_pos hN p.1.2 hp.2) 2).ne'
    exact ((continuous_const.sub ((continuous_const.sub continuous_snd).mul
      (continuous_const.sub (continuous_subtype_val.comp continuous_fst)))).pow 2).continuousOn
  have hsub_ioc : Set.Ioc (0 : ℝ) (x : ℝ) ⊆ Set.Icc (0 : ℝ) 1 :=
    fun y hy ↦ ⟨hy.1.le, hy.2.trans x.2.2⟩
  have hae_prod : ∀ᵐ p : I × ℝ ∂(μ.prod ν), p.2 ∈ Set.Ioc (0 : ℝ) (x : ℝ) :=
    (Measure.ae_prod_iff_ae_ae (measurable_snd measurableSet_Ioc)).2
      (Eventually.of_forall fun _ ↦ ae_restrict_mem measurableSet_Ioc)
  let g₂ : I → ℝ → ℝ := fun s y ↦
    (N : ℝ) * ((N : ℝ) - 1 + (s : ℝ)) / ((N : ℝ) - (1 - y) * (1 - (s : ℝ))) ^ 2
  have hg_int : Integrable (Function.uncurry g₂) (μ.prod ν) := by
    have hrest : (μ.prod ν).restrict (Set.univ ×ˢ Set.Icc (0 : ℝ) 1) = μ.prod ν :=
      Measure.restrict_eq_self_of_ae_mem
        (hae_prod.mono fun (p : I × ℝ) hp ↦
          (⟨trivial, hsub_ioc hp⟩ : p ∈ Set.univ ×ˢ Set.Icc (0 : ℝ) 1))
    have hg_meas : AEStronglyMeasurable (Function.uncurry g₂) (μ.prod ν) := by
      rw [← hrest]
      exact hg_cont.aestronglyMeasurable (MeasurableSet.univ.prod measurableSet_Icc)
    refine Integrable.of_bound hg_meas ((N : ℝ) ^ 2 / ((N : ℝ) - 1) ^ 2) ?_
    filter_upwards [hae_prod] with p hp
    have hy1 : p.2 ∈ Set.Icc (0 : ℝ) 1 := hsub_ioc hp
    rw [Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (mul_nonneg (by positivity) (by linarith [p.1.2.1]))
      (sq_nonneg _))]
    have hden : ((N : ℝ) - 1) ^ 2 ≤ ((N : ℝ) - (1 - p.2) * (1 - (p.1 : ℝ))) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (renyiCondDenom_ge hN p.1.2 hy1) 2
    refine div_le_div₀ (by positivity) ?_ (pow_pos (by linarith) 2) hden
    nlinarith [p.1.2.2]
  have hswap := integral_integral_swap hg_int
  rw [intervalIntegral.integral_of_le x.2.1]
  have hlhs_eq : (∫ y in Set.Ioc (0 : ℝ) (x : ℝ), renyiIterateDensity N t n y) =
      ∫ y : ℝ, ∫ s : I, g₂ s y ∂μ ∂ν := by
    refine setIntegral_congr_fun measurableSet_Ioc fun y _ ↦ ?_
    rw [renyiIterateDensity_def]
  rw [hlhs_eq, ← hswap, renyiIterateCDF_eq_integral hN t n x]
  refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
  dsimp only
  rw [← intervalIntegral.integral_of_le x.2.1]
  have hsub_uIcc : Set.uIcc (0 : ℝ) (x : ℝ) ⊆ Set.Icc (0 : ℝ) 1 := by
    rw [Set.uIcc_of_le x.2.1]; exact Set.Icc_subset_Icc le_rfl x.2.2
  have hF : ∀ y ∈ Set.uIcc (0 : ℝ) (x : ℝ),
      HasDerivAt (fun z : ℝ ↦ (N : ℝ) * z / ((N : ℝ) - (1 - z) * (1 - (s : ℝ)))) (g₂ s y) y :=
    fun y hy ↦ by
      have hy1 := hsub_uIcc hy
      have hd1 : HasDerivAt (fun z : ℝ ↦ (N : ℝ) * z) (N : ℝ) y := by
        simpa using (hasDerivAt_id y).const_mul (N : ℝ)
      have hd2 : HasDerivAt (fun z : ℝ ↦ (N : ℝ) - (1 - z) * (1 - (s : ℝ))) (1 - (s : ℝ)) y := by
        simpa [mul_comm] using
          (((hasDerivAt_id y).const_sub 1).const_mul (1 - (s : ℝ))).const_sub (N : ℝ)
      refine (hd1.div hd2 (renyiCondDenom_pos hN s.2 hy1).ne').congr_deriv ?_
      dsimp [g₂]; field_simp; ring
  have hint_g : IntervalIntegrable (fun y ↦ g₂ s y) volume 0 (x : ℝ) := by
    have hcont_s : ContinuousOn (fun y ↦ g₂ s y) (Set.Icc (0 : ℝ) 1) :=
      hg_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun y hy ↦ ⟨trivial, hy⟩
    exact (hcont_s.mono (Set.Icc_subset_Icc le_rfl x.2.2)).intervalIntegrable_of_Icc x.2.1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint_g]
  simp

private lemma setIntegral_renyiIterateDensity_Ico {N : ℕ} (hN : 2 ≤ N) (t : I) (n : ℕ)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    (∫ z in ((↑) : I → ℝ) ⁻¹' Set.Ico a b, renyiIterateDensity N t n (z : ℝ)) =
      ∫ y in a..b, renyiIterateDensity N t n y := by
  have hf_cont := renyiIterateDensity_continuousOn hN t n
  have hsub : Set.Ico a b ⊆ Set.Icc (0 : ℝ) 1 := fun y hy ↦ ⟨ha.trans hy.1, hy.2.le.trans hb⟩
  have hmeas_map : AEStronglyMeasurable (renyiIterateDensity N t n)
      (Measure.map ((↑) : I → ℝ) volume) := by
    rw [unitInterval.measurePreserving_coe.map_eq]
    exact hf_cont.aestronglyMeasurable measurableSet_Icc
  rw [← setIntegral_map measurableSet_Ico hmeas_map
      (measurable_subtype_coe : Measurable ((↑) : I → ℝ)).aemeasurable,
    unitInterval.measurePreserving_coe.map_eq,
    Measure.restrict_restrict measurableSet_Ico,
    Set.inter_eq_self_of_subset_left hsub,
    integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hab]

/-- Pushforward of $\rho^t_N$ under $R_N^n$ has density $f^t_{N, n}$ with respect to Lebesgue
measure on $I$: for every measurable set $E \subseteq I$,
$((\rho^t_N).\mathrm{map}(R_N^n)).\mathrm{real}(E) =
\int_{x \in E} f^t_{N, n}(x)\,\mathrm{d}\lambda(x)$. -/
theorem map_iterate_renyiMap_real_eq_integral {N : ℕ} (hN : 2 ≤ N) (t : I) (n : ℕ)
    {E : Set I} (hE : MeasurableSet E) :
    ((renyiCondMeasure N t).map ((renyiMap N)^[n])).real E =
      ∫ x in E, renyiIterateDensity N t n (x : ℝ) := by
  have := isProbabilityMeasure_renyiCondMeasure hN t
  let μ₁ : Measure I := (renyiCondMeasure N t).map ((renyiMap N)^[n])
  have hμ₁_prob : IsProbabilityMeasure μ₁ :=
    ⟨by rw [Measure.map_apply ((measurable_renyiMap N).iterate n) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  have hf_cont : Continuous fun x : I ↦ renyiIterateDensity N t n (x : ℝ) :=
    (renyiIterateDensity_continuousOn hN t n).comp_continuous continuous_subtype_val
      fun x ↦ x.2
  let μ₂ : Measure I := (volume : Measure I).withDensity
    (fun x : I ↦ ENNReal.ofReal (renyiIterateDensity N t n (x : ℝ)))
  have hμ₂_set : ∀ {S : Set I}, MeasurableSet S →
      μ₂.real S = ∫ z in S, renyiIterateDensity N t n (z : ℝ) := fun {S} hS ↦ by
    rw [measureReal_def, withDensity_apply _ hS]
    symm
    exact integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun z : I ↦ renyiIterateDensity_nonneg hN t n (z : ℝ))
      hf_cont.aestronglyMeasurable
  have hμ₂_Iio : ∀ x : I, μ₂.real (Set.Iio x) = renyiIterateCDF N t n x := fun x ↦ by
    have hIio_eq : Set.Iio x = ((↑) : I → ℝ) ⁻¹' Set.Ico (0 : ℝ) (x : ℝ) := by
      ext z
      simp only [Set.mem_Iio, Set.mem_preimage, Set.mem_Ico, z.2.1, true_and,
        Subtype.coe_lt_coe]
    rw [hμ₂_set measurableSet_Iio, hIio_eq,
      setIntegral_renyiIterateDensity_Ico hN t n le_rfl x.2.1 x.2.2,
      integral_renyiIterateDensity_eq_renyiIterateCDF hN t n x]
  have hμ₂_univ : μ₂ Set.univ = 1 := by
    have h1_vol : (volume : Measure I) {(1 : I)} = 0 := measure_singleton (1 : I)
    have h1_μ₂ : μ₂ {(1 : I)} = 0 := withDensity_absolutelyContinuous _ _ h1_vol
    have huniv_eq : (Set.univ : Set I) = Set.Iio 1 ∪ {(1 : I)} := by
      ext z
      simp only [Set.mem_univ, Set.mem_union, Set.mem_Iio, Set.mem_singleton_iff, true_iff]
      exact lt_or_eq_of_le (le_one_I z)
    have hfin : μ₂ Set.univ ≠ ⊤ := by
      have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
      have : IsProbabilityMeasure ((renyiCondMeasure N t).map (renyiState N t n)) :=
        ⟨by rw [Measure.map_apply (measurable_renyiState N t n) MeasurableSet.univ,
          Set.preimage_univ, measure_univ]⟩
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      refine ne_top_of_le_ne_top (b := ENNReal.ofReal ((N : ℝ) ^ 2 / ((N : ℝ) - 1) ^ 2))
        ENNReal.ofReal_ne_top ?_
      refine (lintegral_mono fun z : I ↦ ENNReal.ofReal_le_ofReal ?_).trans_eq
        (by rw [lintegral_const, measure_univ, mul_one])
      rw [renyiIterateDensity_def]
      refine (integral_mono_of_nonneg (Eventually.of_forall fun s ↦ div_nonneg
          (mul_nonneg (by positivity) (by linarith [s.2.1])) (sq_nonneg _))
          (integrable_const _) (Eventually.of_forall fun s ↦ ?_)).trans_eq
        (by rw [integral_const, smul_eq_mul, probReal_univ, one_mul])
      have hden : ((N : ℝ) - 1) ^ 2 ≤ ((N : ℝ) - (1 - (z : ℝ)) * (1 - (s : ℝ))) ^ 2 :=
        pow_le_pow_left₀ (by linarith) (renyiCondDenom_ge hN s.2 z.2) 2
      refine div_le_div₀ (by positivity) ?_ (pow_pos (by linarith) 2) hden
      nlinarith [s.2.2]
    have hIio1 : renyiIterateCDF N t n 1 = 1 := by
      rw [renyiIterateCDF_def]
      have h1 : (renyiCondMeasure N t) ((renyiMap N)^[n] ⁻¹' {(1 : I)}) = 0 := by
        have hsub : ((renyiMap N)^[n] ⁻¹' {(1 : I)}) ⊆ {(1 : I)} := by
          intro u hu
          simp only [Set.mem_preimage, Set.mem_singleton_iff] at hu ⊢
          cases n with
          | zero => exact hu
          | succ m =>
            exfalso
            rw [Function.iterate_succ_apply'] at hu
            have hlt : ((renyiMap N ((renyiMap N)^[m] u) : I) : ℝ) < 1 := by
              by_cases hx : (renyiMap N)^[m] u = 1
              · rw [hx, renyiMap_one]; norm_num
              · rw [coe_renyiMap_of_ne_one N hx]; exact Int.fract_lt_one _
            rw [hu, Set.Icc.coe_one] at hlt
            exact lt_irrefl (1 : ℝ) hlt
        exact measure_mono_null hsub (measure_singleton (1 : I))
      have huniv_pre : ((renyiMap N)^[n] ⁻¹' Set.Iio (1 : I)) ∪
          ((renyiMap N)^[n] ⁻¹' {(1 : I)}) = Set.univ := by
        rw [← Set.preimage_union, ← huniv_eq, Set.preimage_univ]
      have hdisj : Disjoint ((renyiMap N)^[n] ⁻¹' Set.Iio (1 : I))
          ((renyiMap N)^[n] ⁻¹' {(1 : I)}) :=
        (Set.disjoint_singleton_right.2 (lt_irrefl (1 : I))).preimage _
      have hprob : (renyiCondMeasure N t).real Set.univ = 1 := probReal_univ
      rw [← huniv_pre, measureReal_union hdisj
          ((measurableSet_singleton _).preimage ((measurable_renyiMap N).iterate n)),
        measureReal_def, measureReal_def, h1, ENNReal.toReal_zero, add_zero] at hprob
      exact hprob
    have hfin_Iio : μ₂ (Set.Iio 1) ≠ ⊤ :=
      ne_top_of_le_ne_top hfin (measure_mono (Set.subset_univ _))
    have hfin_sing : μ₂ {(1 : I)} ≠ ⊤ := by simp [h1_μ₂]
    have hμ₂_real_univ : μ₂.real Set.univ = 1 := by
      rw [huniv_eq, measureReal_union (Set.disjoint_singleton_right.2 (lt_irrefl (1 : I)))
          (measurableSet_singleton _) hfin_Iio hfin_sing,
        hμ₂_Iio 1, measureReal_def, h1_μ₂, ENNReal.toReal_zero, add_zero, hIio1]
    rwa [measureReal_def, ENNReal.toReal_eq_one_iff] at hμ₂_real_univ
  have hμ₂_prob : IsProbabilityMeasure μ₂ := ⟨hμ₂_univ⟩
  let C : Set (Set I) := Set.range (fun r : ℝ ↦ ((↑) : I → ℝ) ⁻¹' Set.Iio r)
  have hC_gen : MeasurableSpace.generateFrom C = (inferInstance : MeasurableSpace I) := by
    rw [show C = Set.image (fun s : Set ℝ ↦ ((↑) : I → ℝ) ⁻¹' s) (Set.range Set.Iio) by
        ext S; simp [C],
      ← MeasurableSpace.comap_generateFrom, ← borel_eq_generateFrom_Iio ℝ]
    rfl
  have hC_pi : IsPiSystem C := by
    rintro _ ⟨r₁, rfl⟩ _ ⟨r₂, rfl⟩ _
    refine ⟨min r₁ r₂, ?_⟩
    ext z; simp [Set.mem_Iio, lt_min_iff]
  have hμ_eq : μ₁ = μ₂ := by
    refine ext_of_generate_finite C hC_gen.symm hC_pi (fun S hS ↦ ?_) (by simp [measure_univ])
    rcases hS with ⟨r, rfl⟩
    dsimp only
    by_cases hr0 : r ≤ 0
    · have hemp : ((↑) : I → ℝ) ⁻¹' Set.Iio r = ∅ := by
        ext z; simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_empty_iff_false, iff_false, not_lt]
        exact hr0.trans z.2.1
      rw [hemp, measure_empty, measure_empty]
    · push Not at hr0
      by_cases hr1 : 1 < r
      · have huniv : ((↑) : I → ℝ) ⁻¹' Set.Iio r = Set.univ := by
          ext z; simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_univ, iff_true]
          exact z.2.2.trans_lt hr1
        rw [huniv, measure_univ, measure_univ]
      · push Not at hr1
        let y : I := ⟨r, ⟨hr0.le, hr1⟩⟩
        have hy_eq : ((↑) : I → ℝ) ⁻¹' Set.Iio r = Set.Iio y := by
          ext z; simp [Set.mem_Iio, ← Subtype.coe_lt_coe, y]
        rw [hy_eq]
        have hreal : μ₁.real (Set.Iio y) = μ₂.real (Set.Iio y) := by
          rw [hμ₂_Iio y, renyiIterateCDF_def, measureReal_def, measureReal_def,
            Measure.map_apply ((measurable_renyiMap N).iterate n) measurableSet_Iio]
        rwa [measureReal_eq_measureReal_iff (measure_ne_top _ _) (measure_ne_top _ _)] at hreal
  change μ₁.real E = ∫ x in E, renyiIterateDensity N t n (x : ℝ)
  rw [hμ_eq]
  exact hμ₂_set hE

/-- Stationary integral identity for $\nu_N$ (line 955): for $2 \le N$ and $x \in [0, 1]$,
$$\nu_N(x) = \int_{s : I} \frac{N(N - 1 + s)}{[N - (1 - x)(1 - s)]^2}\,\mathrm{d}\rho_N(s).$$ -/
theorem renyiDensity_eq_integral {N : ℕ} (hN : 2 ≤ N) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    renyiDensity N x =
      ∫ s : I, (N : ℝ) * ((N : ℝ) - 1 + (s : ℝ)) / ((N : ℝ) - (1 - x) * (1 - (s : ℝ))) ^ 2
        ∂(renyiMeasure N) := by
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < N := by linarith
  have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  have hlog_pos : 0 < Real.log ((N : ℝ) / ((N : ℝ) - 1)) :=
    Real.log_pos ((one_lt_div hN1_pos).2 (by linarith))
  let c : ℝ := (Real.log ((N : ℝ) / ((N : ℝ) - 1)))⁻¹
  have hdens_nn : ∀ s : I, 0 ≤ renyiDensity N (s : ℝ) := fun s ↦ by
    rw [renyiDensity_def]
    exact div_nonneg (inv_nonneg.2 hlog_pos.le) (by linarith [s.2.1])
  let gNN : I → ℝ≥0 := fun s ↦ ⟨renyiDensity N (s : ℝ), hdens_nn s⟩
  have hgNN_meas : Measurable gNN := by
    refine Measurable.subtype_mk ?_
    simp_rw [renyiDensity_def]
    exact measurable_const.div ((measurable_subtype_coe.add measurable_const).sub measurable_const)
  have hrm_eq : renyiMeasure N = (volume : Measure I).withDensity (fun s : I ↦ (gNN s : ℝ≥0∞)) := by
    rw [renyiMeasure_def]
    congr 1; ext s
    exact ENNReal.ofReal_eq_coe_nnreal (hdens_nn s)
  let φ : ℝ → ℝ := fun s ↦
    c * (N : ℝ) / ((N : ℝ) - (1 - x) * (1 - s)) ^ 2
  have hφ_cont : ContinuousOn φ (Set.Icc (0 : ℝ) 1) := by
    refine continuousOn_const.div ?_ fun s hs ↦
      (pow_pos (renyiCondDenom_pos hN hs hx) 2).ne'
    exact ((continuous_const.sub
      (continuous_const.mul (continuous_const.sub continuous_id))).pow 2).continuousOn
  have hsmul : ∀ s : I, gNN s •
      ((N : ℝ) * ((N : ℝ) - 1 + (s : ℝ)) / ((N : ℝ) - (1 - x) * (1 - (s : ℝ))) ^ 2) =
      φ (s : ℝ) := fun s ↦ by
    have hpos : 0 < (s : ℝ) + (N : ℝ) - 1 := by linarith [s.2.1]
    rw [NNReal.smul_def, smul_eq_mul]
    change renyiDensity N (s : ℝ) *
      ((N : ℝ) * ((N : ℝ) - 1 + (s : ℝ)) / ((N : ℝ) - (1 - x) * (1 - (s : ℝ))) ^ 2) =
      c * (N : ℝ) / ((N : ℝ) - (1 - x) * (1 - (s : ℝ))) ^ 2
    rw [renyiDensity_def]
    dsimp only [c]
    field_simp
    ring
  have hφ_meas : AEStronglyMeasurable φ (Measure.map ((↑) : I → ℝ) volume) := by
    rw [unitInterval.measurePreserving_coe.map_eq]
    exact hφ_cont.aestronglyMeasurable measurableSet_Icc
  rw [hrm_eq, integral_withDensity_eq_integral_smul hgNN_meas]
  simp_rw [hsmul]
  rw [← integral_map (measurable_subtype_coe : Measurable ((↑) : I → ℝ)).aemeasurable hφ_meas,
    unitInterval.measurePreserving_coe.map_eq,
    integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one]
  by_cases hx1 : x = 1
  · subst hx1
    have hconst : ∀ s : ℝ, φ s = c / (N : ℝ) := fun s ↦ by
      dsimp [φ]; field_simp [hN_pos.ne']; ring
    simp_rw [hconst]
    rw [intervalIntegral.integral_const, sub_zero, one_smul, renyiDensity_def]
    dsimp [c]; field_simp [hN_pos.ne']; ring
  · have h1x_pos : 0 < 1 - x := sub_pos.2 (lt_of_le_of_ne hx.2 hx1)
    let H : ℝ → ℝ := fun s ↦
      -(c * (N : ℝ)) / ((1 - x) * ((N : ℝ) - (1 - x) * (1 - s)))
    have hH : ∀ s ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt H (φ s) s := fun s hs ↦ by
      rw [Set.uIcc_of_le zero_le_one] at hs
      have hden_pos : 0 < (1 - x) * ((N : ℝ) - (1 - x) * (1 - s)) :=
        mul_pos h1x_pos (renyiCondDenom_pos hN hs hx)
      have hd : HasDerivAt (fun z : ℝ ↦ (1 - x) * ((N : ℝ) - (1 - x) * (1 - z)))
          ((1 - x) ^ 2) s := by
        have hd1 : HasDerivAt (fun z : ℝ ↦ (N : ℝ) - (1 - x) * (1 - z)) (1 - x) s := by
          simpa using (((hasDerivAt_id s).const_sub 1).const_mul (1 - x)).const_sub (N : ℝ)
        simpa [sq] using hd1.const_mul (1 - x)
      refine ((hasDerivAt_const s (-(c * (N : ℝ)))).div hd hden_pos.ne').congr_deriv ?_
      dsimp [φ]; field_simp; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hH
      (hφ_cont.intervalIntegrable_of_Icc zero_le_one), renyiDensity_def]
    dsimp [H, c]
    have hxN_pos : 0 < x + (N : ℝ) - 1 := by linarith [hx.1]
    have hsub0 : (N : ℝ) - (1 - x) * (1 - 0) = x + (N : ℝ) - 1 := by ring
    have hsub1 : (N : ℝ) - (1 - x) * (1 - 1) = (N : ℝ) := by ring
    rw [hsub1, hsub0]
    field_simp; ring

/-- Positivity of the invariant density $\nu_N(x)$ on $[0, 1]$ for $2 \le N$. -/
theorem renyiDensity_pos_of_mem {N : ℕ} (hN : 2 ≤ N) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    0 < renyiDensity N x := by
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  have hlog_pos : 0 < Real.log ((N : ℝ) / ((N : ℝ) - 1)) :=
    Real.log_pos ((one_lt_div hN1_pos).2 (by linarith))
  rw [renyiDensity_def]
  exact div_pos (inv_pos.2 hlog_pos) (by linarith [hx.1])

/-- Continuity of the invariant density $\nu_N$ on $[0, 1]$ for $2 \le N$. -/
theorem renyiDensity_continuousOn {N : ℕ} (hN : 2 ≤ N) :
    ContinuousOn (renyiDensity N) (Set.Icc (0 : ℝ) 1) := by
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  have hlog_pos : 0 < Real.log ((N : ℝ) / ((N : ℝ) - 1)) :=
    Real.log_pos ((one_lt_div hN1_pos).2 (by linarith))
  rw [continuousOn_iff_continuous_domRestrict]
  have heq : (Set.Icc (0 : ℝ) 1).domRestrict (renyiDensity N) =
      fun x : Set.Icc (0 : ℝ) 1 ↦
        (Real.log ((N : ℝ) / ((N : ℝ) - 1)))⁻¹ / ((x : ℝ) + (N : ℝ) - 1) :=
    funext fun x ↦ renyiDensity_def N (x : ℝ)
  rw [heq]
  exact continuous_const.div
    ((continuous_subtype_val.add continuous_const).sub continuous_const)
    fun x ↦ by linarith [x.2.1]

private lemma renyiMeasure_real_eq_integral {N : ℕ} (hN : 2 ≤ N)
    {E : Set I} (hE : MeasurableSet E) :
    (renyiMeasure N).real E = ∫ x in E, renyiDensity N (x : ℝ) := by
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  have hlog_pos : 0 < Real.log ((N : ℝ) / ((N : ℝ) - 1)) :=
    Real.log_pos ((one_lt_div hN1_pos).2 (by linarith))
  have hdens_nn : ∀ x : I, 0 ≤ renyiDensity N (x : ℝ) := fun x ↦ by
    rw [renyiDensity_def]
    exact div_nonneg (inv_nonneg.2 hlog_pos.le) (by linarith [x.2.1])
  have hdens_cont : Continuous fun x : I ↦ renyiDensity N (x : ℝ) :=
    (renyiDensity_continuousOn hN).comp_continuous continuous_subtype_val fun x ↦ x.2
  have hrm_eq : renyiMeasure N = (volume : Measure I).withDensity
      (fun x : I ↦ ENNReal.ofReal (renyiDensity N (x : ℝ))) := by
    rw [renyiMeasure_def]
  rw [hrm_eq, measureReal_def, withDensity_apply _ hE,
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hdens_nn)
      hdens_cont.aestronglyMeasurable]

/-! ### 2. Future-Tail Relative Error $\varepsilon_{N, n}$ and Density Ratio
$\varepsilon'_{N, n}$ -/

/-- Uniform relative error `(4.2)` on the tail $\sigma$-algebra $\mathcal{B}^\infty_n$:
$$\varepsilon_{N, n} = \sup \left\{ \left|\frac{\rho^t_N(B)}{\rho_N(B)} - 1\right| :
t \in I,\ B \in \mathcal{B}^\infty_n,\ \rho_N(B) > 0 \right\}.$$ -/
@[nolint defsWithUnderscore]
def renyiFutureError (N n : ℕ) : ℝ :=
  sSup { r : ℝ | ∃ (t : I) (B : Set I), MeasurableSet[renyiFutureSigma N n] B ∧
    0 < (renyiMeasure N).real B ∧
    r = |(renyiCondMeasure N t).real B / (renyiMeasure N).real B - 1| }
theorem renyiFutureError_def (N n : ℕ) :
    renyiFutureError N n =
      sSup { r : ℝ | ∃ (t : I) (B : Set I), MeasurableSet[renyiFutureSigma N n] B ∧
        0 < (renyiMeasure N).real B ∧
        r = |(renyiCondMeasure N t).real B / (renyiMeasure N).real B - 1| } := by rfl

/-- Density-ratio supremum `(4.3)`:
$$\varepsilon'_{N, n} = \sup_{t, x \in I}
\left| \frac{f^t_{N, n - 1}(x)}{\nu_N(x)} - 1 \right|.$$ -/
@[nolint defsWithUnderscore]
def renyiDensityError (N n : ℕ) : ℝ :=
  sSup { r : ℝ | ∃ (t x : I),
    r = |renyiIterateDensity N t (n - 1) (x : ℝ) / renyiDensity N (x : ℝ) - 1| }
theorem renyiDensityError_def (N n : ℕ) :
    renyiDensityError N n =
      sSup { r : ℝ | ∃ (t x : I),
        r = |renyiIterateDensity N t (n - 1) (x : ℝ) / renyiDensity N (x : ℝ) - 1| } := by rfl

private lemma bddAbove_renyiDensityError {N : ℕ} (hN : 2 ≤ N) (n : ℕ) :
    BddAbove { r : ℝ | ∃ (t x : I),
      r = |renyiIterateDensity N t (n - 1) (x : ℝ) / renyiDensity N (x : ℝ) - 1| } := by
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  have hlog_pos : 0 < Real.log ((N : ℝ) / ((N : ℝ) - 1)) :=
    Real.log_pos ((one_lt_div hN1_pos).2 (by linarith))
  let c : ℝ := (Real.log ((N : ℝ) / ((N : ℝ) - 1)))⁻¹
  refine ⟨((N : ℝ) ^ 2 / ((N : ℝ) - 1) ^ 2) / (c / (N : ℝ)) + 1, ?_⟩
  rintro r ⟨t, x, rfl⟩
  have := isProbabilityMeasure_renyiCondMeasure hN t
  have : IsProbabilityMeasure ((renyiCondMeasure N t).map (renyiState N t (n - 1))) :=
    ⟨by rw [Measure.map_apply (measurable_renyiState N t (n - 1)) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  have hf_le : renyiIterateDensity N t (n - 1) (x : ℝ) ≤ (N : ℝ) ^ 2 / ((N : ℝ) - 1) ^ 2 := by
    rw [renyiIterateDensity_def]
    refine (integral_mono_of_nonneg (Eventually.of_forall fun s ↦ div_nonneg
        (mul_nonneg (by positivity) (by linarith [s.2.1])) (sq_nonneg _))
        (integrable_const _) (Eventually.of_forall fun s ↦ ?_)).trans_eq
      (by rw [integral_const, smul_eq_mul, probReal_univ, one_mul])
    have hden : ((N : ℝ) - 1) ^ 2 ≤ ((N : ℝ) - (1 - (x : ℝ)) * (1 - (s : ℝ))) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (renyiCondDenom_ge hN s.2 x.2) 2
    refine div_le_div₀ (by positivity) ?_ (pow_pos (by linarith) 2) hden
    nlinarith [s.2.2]
  have hν_ge : c / (N : ℝ) ≤ renyiDensity N (x : ℝ) := by
    rw [renyiDensity_def]
    exact div_le_div_of_nonneg_left (inv_nonneg.2 hlog_pos.le) (by linarith [x.2.1])
      (by linarith [x.2.2])
  have hdiv_le : renyiIterateDensity N t (n - 1) (x : ℝ) / renyiDensity N (x : ℝ) ≤
      ((N : ℝ) ^ 2 / ((N : ℝ) - 1) ^ 2) / (c / (N : ℝ)) :=
    div_le_div₀ (by positivity) hf_le (div_pos (inv_pos.2 hlog_pos) (by linarith)) hν_ge
  have hdiv_nn : 0 ≤ renyiIterateDensity N t (n - 1) (x : ℝ) / renyiDensity N (x : ℝ) :=
    div_nonneg (renyiIterateDensity_nonneg hN t (n - 1) (x : ℝ))
      (renyiDensity_pos_of_mem hN x.2).le
  rw [abs_le]
  constructor
  · linarith
  · linarith

theorem abs_renyiIterateDensity_div_sub_one_le {N : ℕ} (hN : 2 ≤ N) (n : ℕ) (t x : I) :
    |renyiIterateDensity N t (n - 1) (x : ℝ) / renyiDensity N (x : ℝ) - 1| ≤
      renyiDensityError N n :=
  le_csSup (bddAbove_renyiDensityError hN n) ⟨t, x, rfl⟩

theorem renyiDensityError_nonneg {N : ℕ} (hN : 2 ≤ N) (n : ℕ) :
    0 ≤ renyiDensityError N n :=
  (abs_nonneg _).trans (abs_renyiIterateDensity_div_sub_one_le hN n 0 0)

theorem renyiDensityError_le_of_forall {N : ℕ} (n : ℕ) {B : ℝ}
    (h : ∀ t x : I, |renyiIterateDensity N t (n - 1) (x : ℝ) / renyiDensity N (x : ℝ) - 1| ≤ B) :
    renyiDensityError N n ≤ B := by
  rw [renyiDensityError_def]
  refine csSup_le ⟨|renyiIterateDensity N 0 (n - 1) 0 / renyiDensity N 0 - 1|, 0, 0, rfl⟩ ?_
  rintro r ⟨t, x, rfl⟩
  exact h t x

private lemma abs_cond_div_inv_sub_one_le_densityError {N n : ℕ} (hN : 2 ≤ N) (hn : 1 ≤ n)
    (t : I) {B : Set I} (hB_fut : MeasurableSet[renyiFutureSigma N n] B)
    (hB_pos : 0 < (renyiMeasure N).real B) :
    |(renyiCondMeasure N t).real B / (renyiMeasure N).real B - 1| ≤ renyiDensityError N n := by
  rw [renyiFutureSigma_eq_comap hN hn] at hB_fut
  rcases hB_fut with ⟨E, hE, rfl⟩
  have hcond_eq : (renyiCondMeasure N t).real (((renyiMap N)^[n - 1]) ⁻¹' E) =
      ∫ x in E, renyiIterateDensity N t (n - 1) (x : ℝ) := by
    rw [← map_iterate_renyiMap_real_eq_integral hN t (n - 1) hE, measureReal_def, measureReal_def,
      Measure.map_apply_of_aemeasurable ((measurable_renyiMap N).iterate (n - 1)).aemeasurable hE]
  have hinv_eq : (renyiMeasure N).real (((renyiMap N)^[n - 1]) ⁻¹' E) =
      ∫ x in E, renyiDensity N (x : ℝ) := by
    have hmp : MeasurePreserving ((renyiMap N)^[n - 1]) (renyiMeasure N) (renyiMeasure N) :=
      (measurePreserving_renyiMap hN).iterate (n - 1)
    rw [← renyiMeasure_real_eq_integral hN hE, measureReal_def, measureReal_def,
      hmp.measure_preimage hE.nullMeasurableSet]
  have hf_int : IntegrableOn (fun x : I ↦ renyiIterateDensity N t (n - 1) (x : ℝ)) E :=
    (((renyiIterateDensity_continuousOn hN t (n - 1)).comp_continuous continuous_subtype_val
      fun x ↦ x.2).continuousOn.integrableOn_compact isCompact_univ).mono_set (Set.subset_univ E)
  have hν_int : IntegrableOn (fun x : I ↦ renyiDensity N (x : ℝ)) E :=
    (((renyiDensity_continuousOn hN).comp_continuous continuous_subtype_val
      fun x ↦ x.2).continuousOn.integrableOn_compact isCompact_univ).mono_set (Set.subset_univ E)
  have hpt : ∀ x : I, |renyiIterateDensity N t (n - 1) (x : ℝ) - renyiDensity N (x : ℝ)| ≤
      renyiDensityError N n * renyiDensity N (x : ℝ) := fun x ↦ by
    have hpos := renyiDensity_pos_of_mem hN x.2
    have h1 := abs_renyiIterateDensity_div_sub_one_le hN n t x
    rw [div_sub_one hpos.ne', abs_div, abs_of_pos hpos, div_le_iff₀ hpos] at h1
    exact h1
  have hint_diff : |(∫ x in E, renyiIterateDensity N t (n - 1) (x : ℝ)) -
      (∫ x in E, renyiDensity N (x : ℝ))| ≤
      renyiDensityError N n * (∫ x in E, renyiDensity N (x : ℝ)) := by
    rw [← integral_sub hf_int hν_int, ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    simpa [Real.norm_eq_abs, integral_const_mul] using
      integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
        (hν_int.const_mul (renyiDensityError N n)) (Eventually.of_forall hpt)
  rw [hinv_eq] at hB_pos
  rw [hcond_eq, hinv_eq, div_sub_one hB_pos.ne', abs_div, abs_of_pos hB_pos, div_le_iff₀ hB_pos]
  exact hint_diff

private lemma bddAbove_renyiFutureError {N n : ℕ} (hN : 2 ≤ N) (hn : 1 ≤ n) :
    BddAbove { r : ℝ | ∃ (t : I) (B : Set I), MeasurableSet[renyiFutureSigma N n] B ∧
      0 < (renyiMeasure N).real B ∧
      r = |(renyiCondMeasure N t).real B / (renyiMeasure N).real B - 1| } :=
  ⟨renyiDensityError N n, fun _ ⟨t, _B, hB_fut, hB_pos, hr⟩ ↦
    hr ▸ abs_cond_div_inv_sub_one_le_densityError hN hn t hB_fut hB_pos⟩

theorem abs_cond_div_inv_sub_one_le_futureError {N n : ℕ} (hN : 2 ≤ N) (hn : 1 ≤ n)
    (t : I) {B : Set I} (hB_fut : MeasurableSet[renyiFutureSigma N n] B)
    (hB_pos : 0 < (renyiMeasure N).real B) :
    |(renyiCondMeasure N t).real B / (renyiMeasure N).real B - 1| ≤ renyiFutureError N n :=
  le_csSup (bddAbove_renyiFutureError hN hn) ⟨t, B, hB_fut, hB_pos, rfl⟩

theorem renyiFutureError_nonneg {N n : ℕ} (hN : 2 ≤ N) (hn : 1 ≤ n) :
    0 ≤ renyiFutureError N n := by
  have := isProbabilityMeasure_renyiMeasure hN
  exact (abs_nonneg _).trans
    (abs_cond_div_inv_sub_one_le_futureError hN hn 0 MeasurableSet.univ (by simp [probReal_univ]))

/-- Antitonicity of $n \mapsto \varepsilon_{N, n}$ for $1 \le n \le m$ (line 801):
$\varepsilon_{N, m} \le \varepsilon_{N, n}$. -/
theorem renyiFutureError_antitone {N n m : ℕ} (hN : 2 ≤ N) (hn : 1 ≤ n) (hnm : n ≤ m) :
    renyiFutureError N m ≤ renyiFutureError N n := by
  have := isProbabilityMeasure_renyiMeasure hN
  rw [renyiFutureError_def, renyiFutureError_def]
  refine csSup_le ⟨|(renyiCondMeasure N 0).real Set.univ / (renyiMeasure N).real Set.univ - 1|,
      0, Set.univ, MeasurableSet.univ, by simp [probReal_univ], rfl⟩ ?_
  rintro r ⟨t, B, hB_fut, hB_pos, rfl⟩
  exact abs_cond_div_inv_sub_one_le_futureError hN hn t
    (renyiFutureSigma_anti N hnm B hB_fut) hB_pos

/-- Equivalence $\varepsilon_{N, n} = \varepsilon'_{N, n}$ (`(4.2)`–`(4.5)`, lines 803–842):
for all $2 \le N$ and $1 \le n$, `renyiFutureError N n = renyiDensityError N n`. -/
theorem renyiFutureError_eq_renyiDensityError {N n : ℕ} (hN : 2 ≤ N) (hn : 1 ≤ n) :
    renyiFutureError N n = renyiDensityError N n := by
  have := isProbabilityMeasure_renyiMeasure hN
  refine le_antisymm ?_ ?_
  · rw [renyiFutureError_def]
    refine csSup_le ⟨|(renyiCondMeasure N 0).real Set.univ / (renyiMeasure N).real Set.univ - 1|,
        0, Set.univ, MeasurableSet.univ, by simp [probReal_univ], rfl⟩ ?_
    rintro r ⟨t, B, hB_fut, hB_pos, rfl⟩
    exact abs_cond_div_inv_sub_one_le_densityError hN hn t hB_fut hB_pos
  · refine renyiDensityError_le_of_forall n fun t x ↦ ?_
    have hf_cont : Continuous fun z : I ↦ renyiIterateDensity N t (n - 1) (z : ℝ) :=
      (renyiIterateDensity_continuousOn hN t (n - 1)).comp_continuous continuous_subtype_val
        fun z ↦ z.2
    have hν_cont : Continuous fun z : I ↦ renyiDensity N (z : ℝ) :=
      (renyiDensity_continuousOn hN).comp_continuous continuous_subtype_val fun z ↦ z.2
    have hνx_pos : 0 < renyiDensity N (x : ℝ) := renyiDensity_pos_of_mem hN x.2
    refine le_of_forall_pos_le_add fun η hη ↦ ?_
    let η' : ℝ := min η 1
    have hη'_pos : 0 < η' := lt_min hη zero_lt_one
    have hη'_le1 : η' ≤ 1 := min_le_right η 1
    let M : ℝ := |renyiIterateDensity N t (n - 1) (x : ℝ) / renyiDensity N (x : ℝ) - 1| + 2
    have hM_ge2 : 2 ≤ M := by linarith [abs_nonneg (renyiIterateDensity N t (n - 1) (x : ℝ) /
      renyiDensity N (x : ℝ) - 1)]
    let δ₀ : ℝ := η' * renyiDensity N (x : ℝ) / (4 * M)
    have hδ₀_pos : 0 < δ₀ := div_pos (mul_pos hη'_pos hνx_pos) (by linarith)
    have hδ₀_half : δ₀ ≤ renyiDensity N (x : ℝ) / 2 := by
      dsimp [δ₀]
      rw [div_le_div_iff₀ (by linarith) zero_lt_two]
      nlinarith
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuous_iff.1 hf_cont x δ₀ hδ₀_pos
    obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.continuous_iff.1 hν_cont x δ₀ hδ₀_pos
    have hkey : ∀ {E : Set I}, MeasurableSet E → 0 < volume.real E →
        (∀ z ∈ E, |(z : ℝ) - (x : ℝ)| < min δ₁ δ₂) →
        |renyiIterateDensity N t (n - 1) (x : ℝ) / renyiDensity N (x : ℝ) - 1| ≤
          renyiFutureError N n + η := by
      intro E hE hvol_pos hE_ball
      let L : ℝ := volume.real E
      let A : ℝ := ∫ z in E, renyiIterateDensity N t (n - 1) (z : ℝ)
      let B : ℝ := ∫ z in E, renyiDensity N (z : ℝ)
      have hint_f_sub : |A - L * renyiIterateDensity N t (n - 1) (x : ℝ)| ≤ δ₀ * L := by
        have hconst : (∫ _ in E, renyiIterateDensity N t (n - 1) (x : ℝ)) =
            L * renyiIterateDensity N t (n - 1) (x : ℝ) := by
          rw [setIntegral_const, smul_eq_mul]
        dsimp [A]
        rw [← hconst, ← integral_sub ((hf_cont.continuousOn.integrableOn_compact
            isCompact_univ).mono_set (Set.subset_univ E)) ((integrable_const _).integrableOn),
          ← Real.norm_eq_abs]
        refine (norm_integral_le_integral_norm _).trans ?_
        refine (setIntegral_mono_of_nonneg (fun _ _ ↦ norm_nonneg _) (fun z hz ↦ ?_)
            ((integrable_const δ₀).integrableOn)).trans_eq
          (by rw [setIntegral_const, smul_eq_mul, mul_comm])
        rw [Real.norm_eq_abs]
        refine (hδ₁ z ?_).le
        rw [Subtype.dist_eq, Real.dist_eq]
        exact (hE_ball z hz).trans_le (min_le_left _ _)
      have hint_ν_sub : |B - L * renyiDensity N (x : ℝ)| ≤ δ₀ * L := by
        have hconst : (∫ _ in E, renyiDensity N (x : ℝ)) = L * renyiDensity N (x : ℝ) := by
          rw [setIntegral_const, smul_eq_mul]
        dsimp [B]
        rw [← hconst, ← integral_sub ((hν_cont.continuousOn.integrableOn_compact
            isCompact_univ).mono_set (Set.subset_univ E)) ((integrable_const _).integrableOn),
          ← Real.norm_eq_abs]
        refine (norm_integral_le_integral_norm _).trans ?_
        refine (setIntegral_mono_of_nonneg (fun _ _ ↦ norm_nonneg _) (fun z hz ↦ ?_)
            ((integrable_const δ₀).integrableOn)).trans_eq
          (by rw [setIntegral_const, smul_eq_mul, mul_comm])
        rw [Real.norm_eq_abs]
        refine (hδ₂ z ?_).le
        rw [Subtype.dist_eq, Real.dist_eq]
        exact (hE_ball z hz).trans_le (min_le_right _ _)
      have hB_ge : L * (renyiDensity N (x : ℝ) / 2) ≤ B := by
        have h1 := (abs_le.1 hint_ν_sub).1
        nlinarith
      have hB_pos : 0 < B := lt_of_lt_of_le (mul_pos hvol_pos (half_pos hνx_pos)) hB_ge
      let Pre : Set I := ((renyiMap N)^[n - 1]) ⁻¹' E
      have hPre_fut : MeasurableSet[renyiFutureSigma N n] Pre := by
        rw [renyiFutureSigma_eq_comap hN hn]
        exact ⟨E, hE, rfl⟩
      have hcond_Pre : (renyiCondMeasure N t).real Pre = A := by
        dsimp [A, Pre]
        rw [← map_iterate_renyiMap_real_eq_integral hN t (n - 1) hE,
          measureReal_def, measureReal_def,
          Measure.map_apply_of_aemeasurable
            ((measurable_renyiMap N).iterate (n - 1)).aemeasurable hE]
      have hinv_Pre : (renyiMeasure N).real Pre = B := by
        have hmp : MeasurePreserving ((renyiMap N)^[n - 1]) (renyiMeasure N) (renyiMeasure N) :=
          (measurePreserving_renyiMap hN).iterate (n - 1)
        dsimp [B, Pre]
        rw [← renyiMeasure_real_eq_integral hN hE, measureReal_def, measureReal_def,
          hmp.measure_preimage hE.nullMeasurableSet]
      have hAB_err : |A / B - 1| ≤ renyiFutureError N n := by
        rw [← hcond_Pre, ← hinv_Pre]
        exact abs_cond_div_inv_sub_one_le_futureError hN hn t hPre_fut (hinv_Pre ▸ hB_pos)
      have hfx_le : renyiIterateDensity N t (n - 1) (x : ℝ) ≤ M * renyiDensity N (x : ℝ) := by
        have h1 := le_abs_self
          (renyiIterateDensity N t (n - 1) (x : ℝ) / renyiDensity N (x : ℝ) - 1)
        rw [div_sub_one hνx_pos.ne', div_le_iff₀ hνx_pos, sub_div, div_self hνx_pos.ne'] at h1
        dsimp [M]; nlinarith
      have hfx_nn : 0 ≤ renyiIterateDensity N t (n - 1) (x : ℝ) :=
        renyiIterateDensity_nonneg hN t (n - 1) (x : ℝ)
      have hdiff_quot : |renyiIterateDensity N t (n - 1) (x : ℝ) / renyiDensity N (x : ℝ) - A / B| ≤
          η' := by
        rw [div_sub_div _ _ hνx_pos.ne' hB_pos.ne', abs_div,
          abs_of_pos (mul_pos hνx_pos hB_pos), div_le_iff₀ (mul_pos hνx_pos hB_pos)]
        have hid : renyiIterateDensity N t (n - 1) (x : ℝ) * B - renyiDensity N (x : ℝ) * A =
            renyiIterateDensity N t (n - 1) (x : ℝ) * (B - L * renyiDensity N (x : ℝ)) +
              renyiDensity N (x : ℝ) * (L * renyiIterateDensity N t (n - 1) (x : ℝ) - A) := by
          ring
        have hnum_le : |renyiIterateDensity N t (n - 1) (x : ℝ) * B - renyiDensity N (x : ℝ) * A| ≤
            (renyiIterateDensity N t (n - 1) (x : ℝ) + renyiDensity N (x : ℝ)) * (δ₀ * L) := by
          rw [hid]
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul, abs_of_nonneg hfx_nn, abs_of_pos hνx_pos,
            abs_sub_comm (L * renyiIterateDensity N t (n - 1) (x : ℝ)) A]
          nlinarith [hint_f_sub, hint_ν_sub]
        have hprod_le : (renyiIterateDensity N t (n - 1) (x : ℝ) + renyiDensity N (x : ℝ)) *
            (δ₀ * L) ≤ η' * (renyiDensity N (x : ℝ) * B) := by
          have hsum_le : renyiIterateDensity N t (n - 1) (x : ℝ) + renyiDensity N (x : ℝ) ≤
              2 * M * renyiDensity N (x : ℝ) := by nlinarith
          have h1 : (renyiIterateDensity N t (n - 1) (x : ℝ) + renyiDensity N (x : ℝ)) *
              (δ₀ * L) ≤ (2 * M * renyiDensity N (x : ℝ)) * (δ₀ * L) :=
            mul_le_mul_of_nonneg_right hsum_le (mul_nonneg hδ₀_pos.le hvol_pos.le)
          have h2 : (2 * M * renyiDensity N (x : ℝ)) * (δ₀ * L) =
              η' * (renyiDensity N (x : ℝ) * (L * (renyiDensity N (x : ℝ) / 2))) := by
            dsimp [δ₀]; field_simp; ring
          have h3 : η' * (renyiDensity N (x : ℝ) * (L * (renyiDensity N (x : ℝ) / 2))) ≤
              η' * (renyiDensity N (x : ℝ) * B) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hB_ge hνx_pos.le) hη'_pos.le
          linarith
        exact hnum_le.trans hprod_le
      have htri : |renyiIterateDensity N t (n - 1) (x : ℝ) / renyiDensity N (x : ℝ) - 1| ≤
          |renyiIterateDensity N t (n - 1) (x : ℝ) / renyiDensity N (x : ℝ) - A / B| +
            |A / B - 1| := by
        simpa using abs_sub_le (renyiIterateDensity N t (n - 1) (x : ℝ) / renyiDensity N (x : ℝ))
          (A / B) 1
      have hη'_le : η' ≤ η := min_le_left η 1
      linarith
    have hδ_pos : 0 < min δ₁ δ₂ := lt_min hδ₁_pos hδ₂_pos
    by_cases hx1 : x = 1
    · subst hx1
      let a : ℝ := max 0 (1 - min δ₁ δ₂ / 2)
      have ha0 : 0 ≤ a := le_max_left _ _
      have ha1 : a < 1 := max_lt zero_lt_one (by linarith)
      let E : Set I := ((↑) : I → ℝ) ⁻¹' Set.Icc a 1
      have hE_meas : MeasurableSet E := measurable_subtype_coe measurableSet_Icc
      have hvol_E : volume.real E = 1 - a := by
        rw [measureReal_def,
          unitInterval.measurePreserving_coe.measure_preimage measurableSet_Icc.nullMeasurableSet,
          Measure.restrict_apply measurableSet_Icc, Set.Icc_inter_Icc,
          max_eq_left ha0, min_self, Real.volume_Icc,
          ENNReal.toReal_ofReal (by linarith)]
      refine hkey hE_meas (by linarith) fun z hz ↦ ?_
      rw [Set.Icc.coe_one, abs_lt]
      have hza : 1 - min δ₁ δ₂ / 2 ≤ (z : ℝ) := (le_max_right 0 _).trans hz.1
      exact ⟨by linarith, by linarith [z.2.2]⟩
    · have hx1R : (x : ℝ) < 1 := coe_lt_one_of_ne_one hx1
      let b : ℝ := min 1 ((x : ℝ) + min δ₁ δ₂ / 2)
      have hxb : (x : ℝ) < b := lt_min hx1R (by linarith)
      have hb1 : b ≤ 1 := min_le_left _ _
      let E : Set I := ((↑) : I → ℝ) ⁻¹' Set.Ico (x : ℝ) b
      have hE_meas : MeasurableSet E := measurable_subtype_coe measurableSet_Ico
      have hvol_E : volume.real E = b - (x : ℝ) := by
        have hinter : Set.Ico (x : ℝ) b ∩ Set.Icc 0 1 = Set.Ico (x : ℝ) b :=
          Set.inter_eq_left.2 (Set.Ico_subset_Icc_self.trans (Set.Icc_subset_Icc x.2.1 hb1))
        rw [measureReal_def,
          unitInterval.measurePreserving_coe.measure_preimage measurableSet_Ico.nullMeasurableSet,
          Measure.restrict_apply measurableSet_Ico, hinter, Real.volume_Ico,
          ENNReal.toReal_ofReal (by linarith)]
      refine hkey hE_meas (by linarith) fun z hz ↦ ?_
      rw [abs_lt]
      have hzb : (z : ℝ) < (x : ℝ) + min δ₁ δ₂ / 2 := hz.2.trans_le (min_le_right _ _)
      exact ⟨by linarith [hz.1], by linarith⟩

/-! ### 3. Exact Closed Forms for $\varepsilon_{N, 1}$ and $\varepsilon_{N, 2}$ -/

private lemma two_le_two_mul_sub_one_mul_log {N : ℕ} (hN : 2 ≤ N) :
    2 ≤ (2 * (N : ℝ) - 1) * Real.log ((N : ℝ) / ((N : ℝ) - 1)) := by
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < N := by linarith
  have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  let m : ℝ := (N : ℝ) - 1 / 2
  have hm_pos : 0 < m := by dsimp [m]; linarith
  have hpt : ∀ s ∈ Set.Icc ((N : ℝ) - 1) (N : ℝ),
      1 / m - (s - m) / m ^ 2 ≤ s⁻¹ := fun s hs ↦ by
    have hs_pos : 0 < s := by linarith [hs.1]
    rw [← sub_nonneg]
    have hid : s⁻¹ - (1 / m - (s - m) / m ^ 2) = (s - m) ^ 2 / (s * m ^ 2) := by
      field_simp; ring
    rw [hid]
    exact div_nonneg (sq_nonneg _) (mul_nonneg hs_pos.le (sq_nonneg _))
  have hint1 :
      IntervalIntegrable (fun s : ℝ ↦ 1 / m - (s - m) / m ^ 2) volume ((N : ℝ) - 1) (N : ℝ) :=
    ((continuous_const.sub ((continuous_id.sub continuous_const).div_const _)).continuousOn
      ).intervalIntegrable_of_Icc
      (by linarith)
  have hint2 : IntervalIntegrable (fun s : ℝ ↦ s⁻¹) volume ((N : ℝ) - 1) (N : ℝ) :=
    (continuousOn_inv₀.mono fun s hs ↦ by
      exact (show 0 < s by linarith [hs.1]).ne').intervalIntegrable_of_Icc (by linarith)
  have hmono := intervalIntegral.integral_mono_on (by linarith) hint1 hint2 hpt
  have heval1 : (∫ s in ((N : ℝ) - 1)..(N : ℝ), (1 / m - (s - m) / m ^ 2)) = 1 / m := by
    have hF : ∀ y ∈ Set.uIcc ((N : ℝ) - 1) (N : ℝ),
        HasDerivAt (fun z : ℝ ↦ z / m - (z - m) ^ 2 / (2 * m ^ 2))
          (1 / m - (y - m) / m ^ 2) y := fun y _ ↦ by
      have hd1 : HasDerivAt (fun z : ℝ ↦ z / m) (1 / m) y := by
        simpa [one_div] using (hasDerivAt_id' y).div_const m
      have hd2 : HasDerivAt (fun z : ℝ ↦ ((z - m) * (z - m)) / (2 * m ^ 2))
          ((1 * (y - m) + (y - m) * 1) / (2 * m ^ 2)) y := by
        have hsub : HasDerivAt (fun z : ℝ ↦ z - m) 1 y := (hasDerivAt_id' y).sub_const m
        exact (hsub.mul hsub).div_const (2 * m ^ 2)
      have hd2' : HasDerivAt (fun z : ℝ ↦ (z - m) ^ 2 / (2 * m ^ 2))
          ((1 * (y - m) + (y - m) * 1) / (2 * m ^ 2)) y := by
        simpa only [sq] using hd2
      refine (hd1.sub hd2').congr_deriv ?_
      field_simp [hm_pos.ne']; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint1]
    have hsq1 : ((N : ℝ) - m) ^ 2 = ((N : ℝ) - 1 - m) ^ 2 := by dsimp [m]; ring
    rw [hsq1]
    field_simp [hm_pos.ne']
    ring
  have heval2 : (∫ s in ((N : ℝ) - 1)..(N : ℝ), s⁻¹) = Real.log ((N : ℝ) / ((N : ℝ) - 1)) := by
    have hlogF : ∀ y ∈ Set.uIcc ((N : ℝ) - 1) (N : ℝ), HasDerivAt Real.log y⁻¹ y := fun y hy ↦ by
      rw [Set.uIcc_of_le (by linarith)] at hy
      exact Real.hasDerivAt_log (show y ≠ 0 by linarith [hy.1])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hlogF hint2,
      Real.log_div hN_pos.ne' hN1_pos.ne']
  rw [heval1, heval2] at hmono
  have hm_eq : 1 / m = 2 / (2 * (N : ℝ) - 1) := by dsimp [m]; field_simp
  rw [hm_eq, div_le_iff₀ (by linarith)] at hmono
  linarith

/-- Exact formula for $\varepsilon_{N, 1}$ (line 861): for every $2 \le N$,
$$\varepsilon_{N, 1} = N \log\left(\frac{N}{N - 1}\right) - 1.$$ -/
theorem renyiFutureError_one_eq {N : ℕ} (hN : 2 ≤ N) :
    renyiFutureError N 1 = (N : ℝ) * Real.log ((N : ℝ) / ((N : ℝ) - 1)) - 1 := by
  have := isProbabilityMeasure_renyiCondMeasure hN 1
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < N := by linarith
  have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  let L : ℝ := Real.log ((N : ℝ) / ((N : ℝ) - 1))
  have hL_pos : 0 < L := Real.log_pos ((one_lt_div hN1_pos).2 (by linarith))
  have hL_ge : 2 ≤ (2 * (N : ℝ) - 1) * L := two_le_two_mul_sub_one_mul_log hN
  have hNL_ge1 : 1 ≤ (N : ℝ) * L := by nlinarith
  have hratio_eq : ∀ t x : I,
      renyiIterateDensity N t 0 (x : ℝ) / renyiDensity N (x : ℝ) =
        (N : ℝ) * ((N : ℝ) - 1 + (t : ℝ)) * ((N : ℝ) - 1 + (x : ℝ)) /
          ((N : ℝ) - (1 - (x : ℝ)) * (1 - (t : ℝ))) ^ 2 * L := fun t x ↦ by
    have := isProbabilityMeasure_renyiCondMeasure hN t
    rw [renyiIterateDensity_def, renyiDensity_def]
    have hmap0 : ((renyiCondMeasure N t).map (renyiState N t 0)) = Measure.dirac t := by
      have heq : renyiState N t 0 = fun _ ↦ t := funext (renyiState_zero N t)
      rw [heq, Measure.map_const, measure_univ, one_smul]
    rw [hmap0, integral_dirac (fun s : I ↦
      (N : ℝ) * ((N : ℝ) - 1 + (s : ℝ)) / ((N : ℝ) - (1 - (x : ℝ)) * (1 - (s : ℝ))) ^ 2) t]
    have hden1 : 0 < (N : ℝ) - (1 - (x : ℝ)) * (1 - (t : ℝ)) :=
      renyiCondDenom_pos hN t.2 x.2
    have hden2 : 0 < (x : ℝ) + (N : ℝ) - 1 := by linarith [x.2.1]
    dsimp [L]; field_simp; ring
  rw [renyiFutureError_eq_renyiDensityError hN le_rfl]
  refine le_antisymm ?_ ?_
  · refine renyiDensityError_le_of_forall 1 fun t x ↦ ?_
    rw [Nat.sub_self, hratio_eq t x]
    have hden_pos : 0 < (N : ℝ) - (1 - (x : ℝ)) * (1 - (t : ℝ)) :=
      renyiCondDenom_pos hN t.2 x.2
    let u : ℝ := 1 - (x : ℝ)
    let v : ℝ := 1 - (t : ℝ)
    have hu0 : 0 ≤ u := sub_nonneg.2 x.2.2
    have hu1 : u ≤ 1 := by dsimp [u]; linarith [x.2.1]
    have hv0 : 0 ≤ v := sub_nonneg.2 t.2.2
    have hv1 : v ≤ 1 := by dsimp [v]; linarith [t.2.1]
    have huv_le1 : u * v ≤ 1 := (mul_le_of_le_one_left hv0 hu1).trans hv1
    have h1u : 0 ≤ 1 - u := sub_nonneg.2 hu1
    have h1v : 0 ≤ 1 - v := sub_nonneg.2 hv1
    have hlow : (N : ℝ) - 1 ≤ (N : ℝ) * ((N : ℝ) - 1 + (t : ℝ)) * ((N : ℝ) - 1 + (x : ℝ)) /
        ((N : ℝ) - (1 - (x : ℝ)) * (1 - (t : ℝ))) ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hden_pos), ← sub_nonneg]
      have hpoly : (N : ℝ) * ((N : ℝ) - 1 + (t : ℝ)) * ((N : ℝ) - 1 + (x : ℝ)) -
          ((N : ℝ) - 1) * ((N : ℝ) - (1 - (x : ℝ)) * (1 - (t : ℝ))) ^ 2 =
          (N : ℝ) ^ 2 * (1 - u) * (1 - v) +
            u * v * ((N : ℝ) * ((N : ℝ) - 1 - u * v) + u * v) := by
        dsimp [u, v]; ring
      rw [hpoly]
      have hN1uv : 0 ≤ (N : ℝ) - 1 - u * v := by linarith
      positivity
    have hhigh : (N : ℝ) * ((N : ℝ) - 1 + (t : ℝ)) * ((N : ℝ) - 1 + (x : ℝ)) /
        ((N : ℝ) - (1 - (x : ℝ)) * (1 - (t : ℝ))) ^ 2 ≤ (N : ℝ) := by
      rw [div_le_iff₀ (sq_pos_of_pos hden_pos), ← sub_nonneg]
      have hpoly : (N : ℝ) * ((N : ℝ) - (1 - (x : ℝ)) * (1 - (t : ℝ))) ^ 2 -
          (N : ℝ) * ((N : ℝ) - 1 + (t : ℝ)) * ((N : ℝ) - 1 + (x : ℝ)) =
          (N : ℝ) * (((N : ℝ) - 1) * (u * (1 - v) + v * (1 - u)) +
            u * (1 - v) ^ 2 + v * (1 - u) ^ 2 + u * v * (1 - u) * (1 - v)) := by
        dsimp [u, v]; ring
      rw [hpoly]
      positivity
    rw [abs_le]
    constructor
    · nlinarith
    · nlinarith
  · have h1 := abs_renyiIterateDensity_div_sub_one_le hN 1 1 1
    rw [Nat.sub_self, hratio_eq 1 1, Set.Icc.coe_one] at h1
    have hval : (N : ℝ) * ((N : ℝ) - 1 + 1) * ((N : ℝ) - 1 + 1) /
        ((N : ℝ) - (1 - 1) * (1 - 1)) ^ 2 * L = (N : ℝ) * L := by
      field_simp [hN_pos.ne']; ring
    rw [hval, abs_of_nonneg (by linarith)] at h1
    exact h1

/-- Series representation of the first iterate density $f^t_{N, 1}(x)$ (line 890):
for $2 \le N$ and $t, x \in I$,
$$f^t_{N, 1}(x) = \sum_{i = N}^\infty \frac{t + N - 1}{(x + i + t - 1)^2}.$$ -/
theorem renyiIterateDensity_one_eq_tsum {N : ℕ} (hN : 2 ≤ N) (t x : I) :
    renyiIterateDensity N t 1 (x : ℝ) =
      ∑' i : ℕ, if N ≤ i then
        ((t : ℝ) + (N : ℝ) - 1) / ((x : ℝ) + (i : ℝ) + (t : ℝ) - 1) ^ 2
      else 0 := by
  have := isProbabilityMeasure_renyiCondMeasure hN t
  have hN1 : 1 ≤ N := Nat.one_le_of_lt hN
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < N := by linarith
  have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  let φ : I → ℝ := fun s ↦
    (N : ℝ) * ((N : ℝ) - 1 + (s : ℝ)) / ((N : ℝ) - (1 - (x : ℝ)) * (1 - (s : ℝ))) ^ 2
  have hφ_cont : Continuous φ := by
    refine continuous_const.mul (continuous_const.add continuous_subtype_val) |>.div
      ((continuous_const.sub
        (continuous_const.mul (continuous_const.sub continuous_subtype_val))).pow 2)
      fun s ↦ (pow_pos (renyiCondDenom_pos hN s.2 x.2) 2).ne'
  have hφ_int : Integrable (fun u : I ↦ φ (renyiState N t 1 u)) (renyiCondMeasure N t) :=
    Integrable.of_bound
      (hφ_cont.measurable.comp (measurable_renyiState N t 1)).aestronglyMeasurable
      ((N : ℝ) ^ 2 / ((N : ℝ) - 1) ^ 2) (Eventually.of_forall fun u ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (mul_nonneg (by positivity)
          (by linarith [(renyiState N t 1 u).2.1])) (sq_nonneg _))]
        have hden : ((N : ℝ) - 1) ^ 2 ≤
            ((N : ℝ) - (1 - (x : ℝ)) * (1 - (renyiState N t 1 u : ℝ))) ^ 2 :=
          pow_le_pow_left₀ (by linarith) (renyiCondDenom_ge hN (renyiState N t 1 u).2 x.2) 2
        refine div_le_div₀ (by positivity) ?_ (pow_pos hN1_pos 2) hden
        nlinarith [(renyiState N t 1 u).2.2])
  rw [renyiIterateDensity_def, integral_map (measurable_renyiState N t 1).aemeasurable
    hφ_cont.aestronglyMeasurable]
  let C : ℕ → Set I := fun k ↦ renyiCylinder N (fun _ : Fin 1 ↦ N + k)
  have hC_meas : ∀ k : ℕ, MeasurableSet (C k) := fun k ↦
    measurableSet_renyiCylinder N (fun _ : Fin 1 ↦ N + k)
  have hC_disj : Pairwise (Disjoint on C) := by
    intro k₁ k₂ hne
    dsimp only [Function.onFun]
    rw [Set.disjoint_left]
    intro u hu1 hu2
    dsimp [C] at hu1 hu2
    rw [renyiCylinder_def, Set.mem_ofPred_eq] at hu1 hu2
    have h1 := hu1 ⟨0, zero_lt_one⟩
    have h2 := hu2 ⟨0, zero_lt_one⟩
    rw [h1] at h2
    have hk_eq : k₁ = k₂ := by
      have := ENat.natCast_inj.1 h2
      omega
    exact hne hk_eq
  have hC_union : (⋃ k : ℕ, C k) = {u : I | u ≠ (1 : I)} := by
    ext u
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨k, hk⟩ rfl
      dsimp [C] at hk
      rw [renyiCylinder_def, Set.mem_ofPred_eq] at hk
      have h0 : renyiDigit N 1 1 = ↑(N + k) := hk ⟨0, zero_lt_one⟩
      simp only [renyiDigit_one_eq, renyiDigit₁_one] at h0
      norm_cast at h0
    · intro hu1
      refine ⟨renyiNatDigit N 1 u - N, ?_⟩
      dsimp [C]
      rw [renyiCylinder_def, Set.mem_ofPred_eq]
      intro j
      fin_cases j
      have hge := le_renyiNatDigit (n := 1) hN1 (Or.inl hu1)
      rw [Nat.add_sub_of_le hge, renyiDigit_eq_coe_renyiNatDigit N (Or.inl hu1)]
  have hne1 : ∀ᵐ u ∂(renyiCondMeasure N t), u ∈ (⋃ k : ℕ, C k) := by
    rw [hC_union]
    change (renyiCondMeasure N t) {u : I | ¬u ≠ (1 : I)} = 0; simp [measure_singleton]
  have hint_union : (∫ u : I, φ (renyiState N t 1 u) ∂(renyiCondMeasure N t)) =
      ∑' k : ℕ, ∫ u in C k, φ (renyiState N t 1 u) ∂(renyiCondMeasure N t) := by
    rw [← integral_add_compl (MeasurableSet.iUnion hC_meas) hφ_int]
    have hcompl0 :
        (∫ u in (⋃ k : ℕ, C k)ᶜ, φ (renyiState N t 1 u) ∂(renyiCondMeasure N t)) = 0 := by
      refine setIntegral_measure_zero _ ?_
      rwa [ae_iff] at hne1
    rw [hcompl0, add_zero, integral_iUnion hC_meas hC_disj hφ_int.integrableOn]
  have hterm_k : ∀ k : ℕ,
      (∫ u in C k, φ (renyiState N t 1 u) ∂(renyiCondMeasure N t)) =
        ((t : ℝ) + (N : ℝ) - 1) / ((x : ℝ) + ((N + k : ℕ) : ℝ) + (t : ℝ) - 1) ^ 2 := by
    intro k
    have hcongr : Set.EqOn (fun u : I ↦ φ (renyiState N t 1 u))
        (fun _ ↦ φ (renyiBranch N (N + k) t)) (C k) := by
      intro u hu
      dsimp [C] at hu
      rw [renyiCylinder_def, Set.mem_ofPred_eq] at hu
      have hu1 : u ≠ 1 := by
        intro h1; subst h1; have h0 : renyiDigit N 1 1 = ↑(N + k) := hu ⟨0, zero_lt_one⟩
        simp only [renyiDigit_one_eq, renyiDigit₁_one] at h0; norm_cast at h0
      have hdig : renyiNatDigit N 1 u = N + k := by
        have h0 := hu ⟨0, zero_lt_one⟩
        rw [renyiDigit_eq_coe_renyiNatDigit N (Or.inl hu1)] at h0
        exact ENat.natCast_inj.1 h0
      dsimp only
      congr 1
      ext1
      rw [show (1 : ℕ) = 0 + 1 from rfl, coe_renyiState_succ_of_ne_one hN1 t 0 hu1,
        renyiState_zero, zero_add, hdig, coe_renyiBranch hN1 (Nat.le_add_right N k) t]
      ring
    have hCk_eq : C k = renyiCylinder N ![N + k] := by
      dsimp [C]; congr 1; ext j; fin_cases j; rfl
    rw [setIntegral_congr_fun (hC_meas k) hcongr, setIntegral_const, smul_eq_mul,
      hCk_eq, renyiCondMeasure_real_renyiCylinder_one hN (Nat.le_add_right N k) t]
    dsimp [φ]
    rw [renyiTransProb_def, coe_renyiBranch hN1 (Nat.le_add_right N k) t]
    have hden1 : (t : ℝ) + ((N + k : ℕ) : ℝ) ≠ 0 := by push_cast; linarith [t.2.1, hN2]
    have hden2 : (t : ℝ) + ((N + k : ℕ) : ℝ) - 1 ≠ 0 := by push_cast; linarith [t.2.1, hN2]
    have hden3 : (x : ℝ) + ((N + k : ℕ) : ℝ) + (t : ℝ) - 1 ≠ 0 := by
      push_cast; linarith [x.2.1, t.2.1, hN2]
    have hid : (N : ℝ) - (1 - (x : ℝ)) * (1 - (1 - (N : ℝ) / ((t : ℝ) + ((N + k : ℕ) : ℝ)))) =
        (N : ℝ) * ((x : ℝ) + ((N + k : ℕ) : ℝ) + (t : ℝ) - 1) /
          ((t : ℝ) + ((N + k : ℕ) : ℝ)) := by
      field_simp [hden1]; ring
    rw [hid]
    field_simp [hden1, hden2, hden3]
    ring
  rw [hint_union]
  simp_rw [hterm_k]
  symm
  refine tsum_eq_tsum_of_ne_zero_bij (fun k ↦ N + k.1)
    (fun k₁ k₂ h ↦ Subtype.ext (by dsimp at h; omega)) ?_ (fun k ↦ by simp)
  intro m hm
  have hNm : N ≤ m := by
    by_contra hlt; simp [hlt] at hm
  have hsub_mem : m - N ∈ Function.support fun k : ℕ ↦
      ((t : ℝ) + (N : ℝ) - 1) / ((x : ℝ) + ((N + k : ℕ) : ℝ) + (t : ℝ) - 1) ^ 2 := by
    simp only [Function.mem_support, ne_eq]
    exact div_ne_zero (by linarith [t.2.1, hN2])
      (pow_ne_zero 2 (by push_cast; linarith [x.2.1, t.2.1, hN2]))
  exact ⟨⟨m - N, hsub_mem⟩, Nat.add_sub_of_le hNm⟩

private lemma summable_inv_sq_shift (a : ℝ) (ha : 0 < a) :
    Summable fun i : ℕ ↦ 1 / ((i : ℝ) + a) ^ 2 := by
  have h1 : Summable fun i : ℕ ↦ (1 : ℝ) / (i : ℝ) ^ 2 := hasSum_zeta_two.summable
  have h2 : Summable fun i : ℕ ↦ (1 : ℝ) / ((i + 1 : ℕ) : ℝ) ^ 2 :=
    (summable_nat_add_iff 1).2 h1
  let c : ℝ := max 1 (1 / a)
  have hc1 : 1 ≤ c := le_max_left _ _
  have hca : 1 ≤ c * a := by
    rw [← div_le_iff₀ ha]; exact le_max_right _ _
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun i ↦ ?_)
    (h2.mul_left (c ^ 2))
  have hprod : ((i + 1 : ℕ) : ℝ) ≤ c * ((i : ℝ) + a) := by
    push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) i]
  have hsq : ((i + 1 : ℕ) : ℝ) ^ 2 ≤ c ^ 2 * ((i : ℝ) + a) ^ 2 := by
    nlinarith [sq_nonneg c, sq_nonneg ((i : ℝ) + a)]
  have hden1 : 0 < ((i : ℝ) + a) ^ 2 := by
    have : (0 : ℝ) ≤ i := Nat.cast_nonneg _
    positivity
  have hden2 : 0 < ((i + 1 : ℕ) : ℝ) ^ 2 := by positivity
  rw [div_le_iff₀ hden1]
  have hmul : c ^ 2 * (1 / ((i + 1 : ℕ) : ℝ) ^ 2) * ((i : ℝ) + a) ^ 2 =
      (c ^ 2 * ((i : ℝ) + a) ^ 2) / ((i + 1 : ℕ) : ℝ) ^ 2 := by ring
  rw [hmul, le_div_iff₀ hden2]
  linarith

private lemma summable_hurwitz_two (M : ℕ) :
    Summable fun i : ℕ ↦ if M ≤ i then 1 / (i : ℝ) ^ 2 else 0 :=
  hasSum_zeta_two.summable.of_nonneg_of_le
    (fun i ↦ by split_ifs <;> positivity)
    (fun i ↦ by split_ifs <;> [exact le_rfl; positivity])

/-- Telescoping upper bound $\sum_{i \ge M} i^{-2} \le (M - 1)^{-1}$ for $2 \le M$. -/
theorem tsum_inv_sq_ge_sub_one_le {M : ℕ} (hM : 2 ≤ M) :
    (∑' i : ℕ, if M ≤ i then 1 / (i : ℝ) ^ 2 else 0) ≤ 1 / ((M : ℝ) - 1) := by
  have hM2 : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have hM1_pos : (0 : ℝ) < (M : ℝ) - 1 := by linarith
  have htel : HasSum (fun k : ℕ ↦ 1 / ((M : ℝ) - 1 + (k : ℝ)) - 1 / ((M : ℝ) + (k : ℝ)))
      (1 / ((M : ℝ) - 1)) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg (fun k ↦ by
      have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
      rw [sub_nonneg]
      exact div_le_div_of_nonneg_left zero_le_one (by linarith) (by linarith))]
    have hsum_eq : ∀ n : ℕ,
        (∑ k ∈ Finset.range n, (1 / ((M : ℝ) - 1 + (k : ℝ)) - 1 / ((M : ℝ) + (k : ℝ)))) =
          1 / ((M : ℝ) - 1) - 1 / ((M : ℝ) - 1 + (n : ℝ)) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, ih]
        push_cast; ring
    simp_rw [hsum_eq]
    have htend : Tendsto (fun n : ℕ ↦ 1 / ((M : ℝ) - 1 + (n : ℝ))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_const_nhds.add_atTop tendsto_natCast_atTop_atTop)
    simpa using tendsto_const_nhds.sub htend
  have hshift : (∑' i : ℕ, if M ≤ i then 1 / (i : ℝ) ^ 2 else 0) =
      ∑' k : ℕ, 1 / ((k : ℝ) + (M : ℝ)) ^ 2 := by
    rw [← (summable_hurwitz_two M).sum_add_tsum_nat_add M]
    have hfin0 : ∑ i ∈ Finset.range M, (if M ≤ i then 1 / (i : ℝ) ^ 2 else 0) = 0 := by
      refine Finset.sum_eq_zero fun b hb ↦ ?_
      rw [Finset.mem_range] at hb; simp [not_le.2 hb]
    rw [hfin0, zero_add]
    refine tsum_congr fun k ↦ ?_
    simp [show M ≤ k + M by omega]
  rw [hshift, ← htel.tsum_eq]
  refine (summable_inv_sq_shift (M : ℝ) (by linarith)).tsum_le_tsum (fun k ↦ ?_) htel.summable
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  rw [div_sub_div _ _ (by linarith) (by linarith),
    div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith


end Papers.arxiv_2309_12649
end
