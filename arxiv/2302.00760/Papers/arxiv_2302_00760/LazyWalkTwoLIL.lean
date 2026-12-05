module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omer Angel, Jacob Richey, Yinon Spinka,
   Amir Yehudayoff, "Random walks on regular trees can not be slowed down", arXiv:2302.00760,
   https://arxiv.org/abs/2302.00760, DOI: https://doi.org/10.1214/24-ejp1109. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2302_00760/README.md.
-/

public import Papers.arxiv_2302_00760.LazyWalkTwoLaw

import PaperLib.Probability.CentralLimitTheorem.BerryEsseen.Rate
import PaperLib.Probability.Concentration.BoundedLil
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.Independence.InfinitePi

/-!
# Laws of the Iterated Logarithm for the Lazy Random Walk on $\mathbb{Z} \cong \mathbb{T}_2$

Proves the quantitative upper and lower laws of the iterated logarithm for the standard lazy
random walk on $\mathbb{Z}$ (and via `regularTreeTwoIsoIntLine` on $\mathbb{T}_2$), with the sharp
scaling $\sqrt{\frac{4}{3} t \log \log t}$ used in Section 5.1 of `arXiv:2302.00760`.

## Main declarations

* `Papers.arxiv_2302_00760.lazyWalkL`, `Papers.arxiv_2302_00760.lazyWalkL_def`.
* `Papers.arxiv_2302_00760.ae_eventually_abs_lazyWalk_two_le`.
* `Papers.arxiv_2302_00760.ae_frequently_lazyWalk_two_ge`.
* `Papers.arxiv_2302_00760.ae_forall_dist_succ_le_one_lazyWalk_two`,
  `Papers.arxiv_2302_00760.ae_eventually_dist_lazyWalk_two_le`,
  `Papers.arxiv_2302_00760.ae_frequently_dist_lazyWalk_two_ge`.

## Source correspondence

* `permuted-RW-20.tex` Section 5.1 (lines 720–738).

## Formalization Notes

None.
-/

public section

open scoped ENNReal BigOperators Topology
open Filter Finset MeasureTheory ProbabilityTheory SimpleGraph

namespace Papers.arxiv_2302_00760

section LazyWalkTwoLIL

/-- Iterated-logarithm scaling $L(t) = \sqrt{\frac{4}{3} t \log \log t}$ for the lazy walk on
$\mathbb{Z}$. -/
noncomputable def lazyWalkL (t : ℕ) : ℝ :=
  Real.sqrt (4 / 3 * (t : ℝ) * Real.log (Real.log (t : ℝ)))

theorem lazyWalkL_def (t : ℕ) :
    lazyWalkL t = Real.sqrt (4 / 3 * (t : ℝ) * Real.log (Real.log (t : ℝ))) := by
  rw [lazyWalkL]

/-- Upper law of the iterated logarithm for the lazy random walk on $\mathbb{Z}$: for every
$\varepsilon > 0$, almost surely eventually $|S_t| \le (1 + \varepsilon)\sqrt{\frac{4}{3} t \log
\log t}$. -/
theorem ae_eventually_abs_lazyWalk_two_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂iidMeasureZ, ∀ᶠ t in atTop, |(partialSumZ ω t : ℝ)| ≤
      (1 + ε) * Real.sqrt (4 / 3 * (t : ℝ) * Real.log (Real.log (t : ℝ))) := by
  have hb : ∀ i : ℕ, ∀ᵐ ω ∂iidMeasureZ, |stepReal i ω| ≤ (1 : ℝ) := fun i ↦
    (unifStepZ_mem_ae i).mono fun ω hω ↦ by rcases Finset.mem_insert.mp hω with h | h <;>
      [simp [stepReal_def, h]; rcases Finset.mem_insert.mp h with h | h <;> simp_all [stepReal_def]]
  have hvar : ∀ i : ℕ, ∫ ω, stepReal i ω ^ 2 ∂iidMeasureZ ≤ (Real.sqrt (2 / 3)) ^ 2 := fun i ↦ by
    rw [stepReal_sq_integral i, Real.sq_sqrt (by norm_num)]
  filter_upwards [stepReal_iIndepFun.ae_eventually_abs_sum_range_le_of_abs_le
    stepReal_aemeasurable stepReal_mean hb hvar (Real.sqrt_nonneg _) hε] with ω hω
  exact hω.mono fun t ht ↦ by
    rw [show (partialSumZ ω t : ℝ) = ∑ i ∈ Finset.range t, stepReal i ω by
      rw [partialSumZ_def]; simp [stepReal_def]]
    refine ht.trans_eq ?_
    rw [show Real.sqrt 2 * Real.sqrt (2 / 3) * (1 + ε) * Real.sqrt ((t : ℝ) *
        Real.log (Real.log (t : ℝ))) = (1 + ε) * (Real.sqrt (4 / 3) * Real.sqrt ((t : ℝ) *
        Real.log (Real.log (t : ℝ)))) by rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]; ring_nf,
      ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4 / 3), mul_assoc]

private lemma exp_neg_sq_div_two_tail_ge (x : ℝ) :
    (x / (x ^ 2 + 1)) * Real.exp (-x ^ 2 / 2) ≤ ∫ u in Set.Ioi x, Real.exp (-u ^ 2 / 2) := by
  let F : ℝ → ℝ := fun u ↦ -((u / (u ^ 2 + 1)) * Real.exp (-u ^ 2 / 2))
  let F' : ℝ → ℝ := fun u ↦ (u ^ 4 + 2 * u ^ 2 - 1) / (u ^ 2 + 1) ^ 2 * Real.exp (-u ^ 2 / 2)
  have hderiv : ∀ u : ℝ, HasDerivAt F (F' u) u := fun u ↦ by
    have hden : u ^ 2 + 1 ≠ 0 := by positivity
    refine (((hasDerivAt_id u).div ((hasDerivAt_pow 2 u).add_const 1) hden).mul
      ((hasDerivAt_pow 2 u).neg.div_const 2).exp).neg.congr_deriv ?_
    dsimp [F']; field_simp [hden]; ring
  have hint_exp : IntegrableOn (fun u : ℝ ↦ Real.exp (-u ^ 2 / 2)) (Set.Ioi x) := by
    rw [show (fun u : ℝ ↦ Real.exp (-u ^ 2 / 2)) = fun u ↦ Real.exp (-(1 / 2 : ℝ) * u ^ 2) by
      ext u; ring_nf]
    exact (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).integrableOn
  have hbound : ∀ u : ℝ, |F' u| ≤ Real.exp (-u ^ 2 / 2) := fun u ↦ by
    dsimp [F']; rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    refine mul_le_of_le_one_left (Real.exp_pos _).le ?_
    rw [abs_div, abs_of_pos (by positivity : 0 < (u ^ 2 + 1) ^ 2), div_le_one (by positivity),
      abs_le]; constructor <;> nlinarith [sq_nonneg u, sq_nonneg (u ^ 2)]
  have hint_F' : IntegrableOn F' (Set.Ioi x) := hint_exp.mono'
    (Continuous.mul (Continuous.div (by fun_prop) (by fun_prop) (fun _ ↦ by positivity))
      (Real.continuous_exp.comp (by fun_prop))).aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioi fun u _ ↦ hbound u)
  have hlim : Tendsto F atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ tendsto_inv_atTop_zero
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
    have hle1 : u / (u ^ 2 + 1) ≤ u⁻¹ := by
      rw [div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ (by linarith)]; nlinarith
    have hexp1 : Real.exp (-u ^ 2 / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg u])
    rw [Real.norm_eq_abs]; dsimp [F]; rw [abs_neg, abs_mul, abs_of_nonneg (div_nonneg (by linarith)
      (by positivity)), abs_of_pos (Real.exp_pos _)]
    exact (mul_le_mul hle1 hexp1 (Real.exp_pos _).le (by positivity)).trans_eq (mul_one _)
  simpa [F, zero_sub, neg_neg] using (integral_Ioi_of_hasDerivAt_of_tendsto' (fun u _ ↦ hderiv u)
    hint_F' hlim).symm.trans_le (setIntegral_mono_on hint_F' hint_exp measurableSet_Ioi
      fun u _ ↦ (le_abs_self _).trans (hbound u))

private lemma one_sub_cdf_gaussianReal_ge (x : ℝ) :
    (x / (3 * (x ^ 2 + 1))) * Real.exp (-x ^ 2 / 2) ≤ 1 - cdf (gaussianReal 0 1) x := by
  have hcdf : 1 - cdf (gaussianReal 0 1) x = (gaussianReal 0 1).real (Set.Ioi x) := by
    rw [cdf_eq_real, ← Set.compl_Iic, measureReal_compl measurableSet_Iic, probReal_univ]
  rw [hcdf, measureReal_def, gaussianReal_apply_eq_integral 0 one_ne_zero (Set.Ioi x),
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioi fun _ _ ↦
      gaussianPDFReal_nonneg _ _ _), show (fun u : ℝ ↦ gaussianPDFReal 0 1 u) = fun u ↦
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-u ^ 2 / 2) by ext u; simp [gaussianPDFReal_def],
    integral_const_mul]
  have hsqrt : (1 / 3 : ℝ) ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by
    rw [one_div, inv_le_inv₀ (by norm_num) (Real.sqrt_pos.mpr (by positivity))]
    exact Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith [Real.pi_lt_four]⟩
  calc (x / (3 * (x ^ 2 + 1))) * Real.exp (-x ^ 2 / 2)
    _ = (1 / 3 : ℝ) * ((x / (x ^ 2 + 1)) * Real.exp (-x ^ 2 / 2)) := by
        rw [div_eq_mul_inv, mul_inv]; ring
    _ ≤ (1 / 3 : ℝ) * ∫ u in Set.Ioi x, Real.exp (-u ^ 2 / 2) :=
        mul_le_mul_of_nonneg_left (exp_neg_sq_div_two_tail_ge x) (by norm_num)
    _ ≤ (Real.sqrt (2 * Real.pi))⁻¹ * ∫ u in Set.Ioi x, Real.exp (-u ^ 2 / 2) :=
        mul_le_mul_of_nonneg_right hsqrt
          (setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ (Real.exp_pos _).le)

private lemma nat_add_one_le_two_pow (k : ℕ) : k + 1 ≤ 2 ^ k := by
  induction k with | zero => norm_num | succ k _ => rw [pow_succ]; omega

private lemma iIndepSet_blockSums {tSeq : ℕ → ℕ} (ht_mono : StrictMono tSeq) (xThresh : ℕ → ℝ) :
    iIndepSet (fun k : ℕ ↦ {ω : ℕ → ℤ |
      xThresh k ≤ ∑ i ∈ Finset.Ico (tSeq k) (tSeq (k + 1)), (ω i : ℝ)}) iidMeasureZ := by
  let I : ℕ → Finset ℕ := fun k ↦ Finset.Ico (tSeq k) (tSeq (k + 1))
  let E : ℕ → Set (ℕ → ℤ) := fun k ↦ {ω | xThresh k ≤ ∑ i ∈ I k, (ω i : ℝ)}
  have hI_disj : Pairwise fun j k ↦ Disjoint (I j) (I k) := fun j k hne ↦ by
    wlog hjk : j < k generalizing j k
    · exact (this k j hne.symm (lt_of_le_of_ne (not_lt.mp hjk) hne.symm)).symm
    refine Finset.disjoint_left.mpr fun m hmj hmk ↦ ?_; simp only [I, Finset.mem_Ico] at hmj hmk
    have := ht_mono.monotone (Nat.succ_le_of_lt hjk); rw [Nat.succ_eq_add_one] at this; omega
  have hE_meas : ∀ k, MeasurableSet (E k) := fun k ↦ measurableSet_Ici.preimage
    (Finset.measurable_sum _ fun i _ ↦
      (Measurable.of_discrete (f := fun z : ℤ ↦ (z : ℝ))).comp (measurable_pi_apply i))
  have hφ_inj : Function.Injective (fun p : Σ k : ℕ, I k ↦ p.2.1) := by
    rintro ⟨k₁, i₁, hi₁⟩ ⟨k₂, i₂, hi₂⟩ heq; dsimp at heq
    obtain rfl : k₁ = k₂ := by
      by_contra hne; exact Finset.disjoint_left.mp (hI_disj hne) hi₁ (heq ▸ hi₂)
    exact congrArg (Sigma.mk k₁) (Subtype.ext heq)
  let Ψ : (ℕ → ℤ) → (Π k : ℕ, I k → ℤ) := fun ω k i ↦ ω i.1
  have hΨ_meas : Measurable Ψ :=
    measurable_pi_iff.mpr fun _ ↦ measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1
  have hΨ_map : iidMeasureZ.map Ψ = Measure.infinitePi
      (fun k : ℕ ↦ Measure.infinitePi (fun _ : I k ↦ unifStepZ.toMeasure)) := by
    rw [show Ψ = ⇑(MeasurableEquiv.piCurry (fun _ _ ↦ ℤ)) ∘ (fun ω p ↦ ω p.2.1) from rfl,
      ← Measure.map_map (MeasurableEquiv.piCurry _).measurable (measurable_pi_iff.mpr fun p ↦
        measurable_pi_apply p.2.1), iidMeasureZ_def,
      Measure.map_infinitePi_infinitePi_of_inj hφ_inj,
      Measure.infinitePi_map_piCurry (X := fun _ _ ↦ ℤ) (fun _ _ ↦ unifStepZ.toMeasure)]
  let fB : (k : ℕ) → (I k → ℤ) → ℝ := fun _ y ↦ ∑ i, (y i : ℝ)
  let gB : (k : ℕ) → (Π j : ℕ, I j → ℤ) → ℝ := fun k y ↦ fB k (y k)
  have hfB_meas : ∀ k, Measurable (fB k) := fun _ ↦ Finset.measurable_sum Finset.univ
    fun i _ ↦ (Measurable.of_discrete (f := fun z : ℤ ↦ (z : ℝ))).comp (measurable_pi_apply i)
  have hgB_meas : ∀ k, Measurable (gB k) := fun k ↦ (hfB_meas k).comp (measurable_pi_apply k)
  have hindB : iIndepFun gB (iidMeasureZ.map Ψ) := hΨ_map ▸ iIndepFun_infinitePi hfB_meas
  refine (iIndepSet_iff_meas_biInter hE_meas).mpr fun S ↦ ?_
  have hpre : ∀ k, E k = Ψ ⁻¹' (gB k ⁻¹' Set.Ici (xThresh k)) := fun k ↦ by
    ext ω; simp [E, gB, fB, Ψ, Finset.sum_attach (I k) (fun i ↦ (ω i : ℝ))]
  have hpreS : ⋂ k ∈ S, E k = Ψ ⁻¹' (⋂ k ∈ S, gB k ⁻¹' Set.Ici (xThresh k)) := by
    ext ω; simp only [Set.mem_iInter, Set.mem_preimage]
    exact forall₂_congr fun k _ ↦ by simp only [hpre k, Set.mem_preimage]
  have hmap_S : (iidMeasureZ.map Ψ) (⋂ k ∈ S, gB k ⁻¹' Set.Ici (xThresh k)) =
      iidMeasureZ (⋂ k ∈ S, E k) := by
    rw [hpreS]; exact Measure.map_apply hΨ_meas (MeasurableSet.biInter S.countable_toSet
      fun k _ ↦ (measurableSet_Ici (a := xThresh k)).preimage (hgB_meas k))
  have hmap_k : ∀ k, iidMeasureZ (E k) = (iidMeasureZ.map Ψ) (gB k ⁻¹' Set.Ici (xThresh k)) :=
    fun k ↦ by rw [Measure.map_apply hΨ_meas (measurableSet_Ici.preimage (hgB_meas k)), ← hpre k]
  exact hmap_S.symm.trans ((hindB.measure_inter_preimage_eq_mul S
    (sets := fun k ↦ Set.Ici (xThresh k)) (fun _ _ ↦ measurableSet_Ici)).trans
    (Finset.prod_congr rfl fun k _ ↦ (hmap_k k).symm))

private lemma one_sub_cdf_lower_of_lil {A : ℕ} (hA16 : 16 ≤ A) {δ : ℝ} (hδ_pos : 0 < δ)
    (hδ_le : δ ≤ 1 / 8) (hratioA : (1 - δ) ^ 2 * ((A : ℝ) / ((A : ℝ) - 1)) ≤ 1 - δ) (k : ℕ) :
    (6 * Real.sqrt (2 / δ) * Real.log (A : ℝ))⁻¹ / ((k : ℝ) + 1) ≤
      1 - cdf (gaussianReal 0 1) ((1 - δ) * lazyWalkL (A ^ (k + 1)) /
        (Real.sqrt (2 / 3) * Real.sqrt (((A - 1) * A ^ k : ℕ) : ℝ))) := by
  let x := (1 - δ) * lazyWalkL (A ^ (k + 1)) /
    (Real.sqrt (2 / 3) * Real.sqrt (((A - 1) * A ^ k : ℕ) : ℝ))
  let z : ℝ := ((k : ℝ) + 1) * Real.log (A : ℝ); let u : ℝ := Real.log z
  have h1δ_nn : 0 ≤ 1 - δ := by linarith
  have hA_real : (16 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA16
  have hlogA_gt1 : 1 < Real.log (A : ℝ) := by
    linarith [one_lt_log_log_of_sixteen_le hA16,
      Real.log_le_sub_one_of_pos (Real.log_pos (by linarith : (1 : ℝ) < A))]
  have hlog_eq : Real.log ((A ^ (k + 1) : ℕ) : ℝ) = z := by
    dsimp [z]; rw [Nat.cast_pow, Real.log_pow]; push_cast; ring
  have hu_eq : Real.log (Real.log ((A ^ (k + 1) : ℕ) : ℝ)) = u := by rw [hlog_eq]
  have hu_gt1 : 1 < u := by
    rw [← hu_eq]; exact one_lt_log_log_of_sixteen_le (hA16.trans (Nat.le_self_pow (by omega) A))
  have hz_gt1 : 1 < z := by dsimp [z]; nlinarith [show (1 : ℝ) ≤ (k : ℝ) + 1 by linarith]
  have hz_nn : 0 ≤ z := (zero_lt_one.trans hz_gt1).le
  have hx_nn : 0 ≤ x := by dsimp [x]; rw [lazyWalkL_def]; positivity
  have hx_sq : x ^ 2 = 2 * (1 - δ) ^ 2 * ((A : ℝ) / ((A : ℝ) - 1)) * u := by
    have hn_c : (((A - 1) * A ^ k : ℕ) : ℝ) = ((A : ℝ) - 1) * (A : ℝ) ^ k := by
      push_cast [Nat.cast_sub (by omega : 1 ≤ A)]; rfl
    have ht_c : ((A ^ (k + 1) : ℕ) : ℝ) = (A : ℝ) * (A : ℝ) ^ k := by rw [pow_succ']; push_cast; rfl
    dsimp [x]; rw [lazyWalkL_def, div_pow, mul_pow, mul_pow,
      Real.sq_sqrt (by rw [hu_eq]; positivity),
      Real.sq_sqrt (by norm_num), Real.sq_sqrt (Nat.cast_nonneg _), hu_eq, ht_c, hn_c]
    field_simp [show (A : ℝ) ^ k ≠ 0 by positivity, show (A : ℝ) - 1 ≠ 0 by linarith]; ring
  have hx_sq_le : x ^ 2 / 2 ≤ (1 - δ) * u := by
    rw [hx_sq]; nlinarith [mul_le_mul_of_nonneg_right hratioA (zero_lt_one.trans hu_gt1).le]
  have hx_ge1 : 1 ≤ x := by
    have : (1 : ℝ) ≤ (A : ℝ) / ((A : ℝ) - 1) :=
      (one_le_div (by linarith : (0 : ℝ) < (A : ℝ) - 1)).mpr (by linarith)
    have : (49 / 64 : ℝ) ≤ (1 - δ) ^ 2 * ((A : ℝ) / ((A : ℝ) - 1)) := by
      nlinarith [show (49 / 64 : ℝ) ≤ (1 - δ) ^ 2 by nlinarith]
    exact le_of_sq_le_sq (by nlinarith [show 2 * (49 / 64 : ℝ) * 1 ≥ 1 ^ 2 by norm_num, hx_sq])
      hx_nn
  have hu_le_rpow : u ≤ δ⁻¹ * z ^ δ := (mul_le_mul_iff_right₀ hδ_pos).mp (by
    simpa [mul_inv_cancel_left₀ hδ_pos.ne'] using show δ * u ≤ z ^ δ from by
      rw [← Real.log_rpow (by linarith)]
      exact (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos (by linarith) δ)).trans (by linarith))
  have hx_le : x ≤ Real.sqrt (2 / δ) * z ^ (δ / 2) := by
    have hx2 : x ^ 2 ≤ 2 * u := by
      linarith [mul_le_of_le_one_left (zero_lt_one.trans hu_gt1).le (by linarith : 1 - δ ≤ 1)]
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt (by positivity), ← Real.rpow_natCast (z ^ (δ / 2)) 2,
      ← Real.rpow_mul hz_nn, show (δ / 2) * ((2 : ℕ) : ℝ) = δ by push_cast; ring,
      show 2 / δ = 2 * δ⁻¹ by ring, mul_assoc]
    exact hx2.trans (mul_le_mul_of_nonneg_left hu_le_rpow (by norm_num))
  have hexp_ge : z ^ (-(1 - δ)) ≤ Real.exp (-x ^ 2 / 2) := by
    rw [Real.rpow_def_of_pos (by linarith), Real.exp_le_exp]; linarith
  have hfrac_ge : (6 * (Real.sqrt (2 / δ) * z ^ (δ / 2)))⁻¹ ≤ x / (3 * (x ^ 2 + 1)) :=
    (inv_anti₀ (by linarith) (mul_le_mul_of_nonneg_left hx_le (by norm_num))).trans <| by
      rw [inv_eq_one_div, div_le_div_iff₀ (by linarith) (by positivity)]; nlinarith
  have hpow_ge : z ^ (-1 : ℝ) ≤ z ^ (-(δ / 2)) * z ^ (-(1 - δ)) :=
    (Real.rpow_le_rpow_of_exponent_le hz_gt1.le (by linarith)).trans_eq
      (Real.rpow_add (by linarith) _ _)
  have hcalc : (6 * Real.sqrt (2 / δ) * Real.log (A : ℝ))⁻¹ / ((k : ℝ) + 1) ≤
      (6 * (Real.sqrt (2 / δ) * z ^ (δ / 2)))⁻¹ * z ^ (-(1 - δ)) := by
    rw [show (6 * Real.sqrt (2 / δ) * Real.log (A : ℝ))⁻¹ / ((k : ℝ) + 1) = (6 * Real.sqrt
        (2 / δ))⁻¹ * z ^ (-1 : ℝ) by rw [Real.rpow_neg_one]; dsimp [z]; field_simp,
      show (6 * (Real.sqrt (2 / δ) * z ^ (δ / 2)))⁻¹ * z ^ (-(1 - δ)) = (6 * Real.sqrt
        (2 / δ))⁻¹ * (z ^ (-(δ / 2)) * z ^ (-(1 - δ))) by
        rw [Real.rpow_neg hz_nn (δ / 2), Real.rpow_neg hz_nn (1 - δ)]; field_simp]
    exact mul_le_mul_of_nonneg_left hpow_ge (by positivity)
  exact hcalc.trans ((mul_le_mul hfrac_ge hexp_ge (Real.rpow_nonneg hz_nn _)
    (by positivity)).trans (one_sub_cdf_gaussianReal_ge x))

private lemma prob_blockSum_lower_bound {A : ℕ} (hA16 : 16 ≤ A) {δ : ℝ} (hδ_pos : 0 < δ)
    (hδ_le : δ ≤ 1 / 8) (hratioA : (1 - δ) ^ 2 * ((A : ℝ) / ((A : ℝ) - 1)) ≤ 1 - δ) :
    ∃ c > 0, ∀ᶠ k : ℕ in atTop, c / ((k : ℝ) + 1) ≤ iidMeasureZ.real {ω : ℕ → ℤ |
      (1 - δ) * lazyWalkL (A ^ (k + 1)) ≤ ∑ i ∈ Finset.Ico (A ^ k) (A ^ (k + 1)), (ω i : ℝ)} := by
  let tSeq : ℕ → ℕ := fun k ↦ A ^ k; let nSeq : ℕ → ℕ := fun k ↦ (A - 1) * A ^ k
  have ht_eq : ∀ k, tSeq (k + 1) = tSeq k + nSeq k := fun k ↦ by
    dsimp [tSeq, nSeq]; zify [show 1 ≤ A by omega]; ring
  have hn_pos : ∀ k, 1 ≤ nSeq k := fun k ↦ Nat.mul_pos (by omega) (pow_pos (by omega) k)
  let σ : ℝ := Real.sqrt (2 / 3); have hσ_pos : 0 < σ := Real.sqrt_pos.mpr (by norm_num)
  have hlogA_pos : 0 < Real.log (A : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < A))
  let c₁ : ℝ := (6 * Real.sqrt (2 / δ) * Real.log (A : ℝ))⁻¹
  have hc₁_pos : 0 < c₁ := by dsimp [c₁]; positivity
  refine ⟨c₁ / 2, by positivity, ?_⟩
  let xThresh : ℕ → ℝ := fun k ↦ (1 - δ) * lazyWalkL (tSeq (k + 1))
  let normSum : ℕ → (ℕ → ℤ) → ℝ := fun k ω ↦
    (σ * Real.sqrt (nSeq k : ℝ))⁻¹ * ∑ j ∈ Finset.range (nSeq k), stepReal j ω
  have hm_sum : ∀ k, Measurable (normSum k) := fun k ↦ by
    dsimp only [normSum]
    simp_rw [stepReal_def]
    exact (Finset.measurable_sum _ fun j _ ↦
      (Measurable.of_discrete (f := fun z : ℤ ↦ (z : ℝ))).comp
        (measurable_pi_apply j)).const_mul _
  have h_real_E : ∀ k, iidMeasureZ.real {ω : ℕ → ℤ |
        xThresh k ≤ ∑ i ∈ Finset.Ico (tSeq k) (tSeq (k + 1)), (ω i : ℝ)} =
      iidMeasureZ.real {ω | xThresh k / (σ * Real.sqrt (nSeq k : ℝ)) ≤ normSum k ω} := fun k ↦ by
    let shift : (ℕ → ℤ) → (ℕ → ℤ) := fun ω j ↦ ω (tSeq k + j)
    have hshift : iidMeasureZ.map shift = iidMeasureZ := by
      rw [iidMeasureZ_def]; exact Measure.map_infinitePi_infinitePi_of_inj (add_right_injective _)
    have hset : {ω : ℕ → ℤ | xThresh k ≤ ∑ i ∈ Finset.Ico (tSeq k) (tSeq (k + 1)), (ω i : ℝ)} =
        shift ⁻¹' {ω | xThresh k ≤ ∑ j ∈ Finset.range (nSeq k), stepReal j ω} := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_preimage, stepReal_def, shift]
      rw [Finset.sum_Ico_eq_sum_range, show tSeq (k + 1) - tSeq k = nSeq k by rw [ht_eq k]; omega]
    have hs_meas : MeasurableSet {ω : ℕ → ℤ | xThresh k ≤ ∑ j ∈ Finset.range (nSeq k),
        stepReal j ω} := by
      simp_rw [stepReal_def]
      exact measurableSet_Ici.preimage (Finset.measurable_sum _ fun j _ ↦
        (Measurable.of_discrete (f := fun z : ℤ ↦ (z : ℝ))).comp (measurable_pi_apply j))
    rw [hset, ← map_measureReal_apply (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _) hs_meas,
      hshift]; congr 1; ext ω; simp only [Set.mem_ofPred_eq, div_eq_inv_mul, normSum]
    rw [mul_le_mul_iff_right₀ (inv_pos.mpr (mul_pos hσ_pos (Real.sqrt_pos.mpr
      (Nat.cast_pos.mpr (hn_pos k)))))]
  let C_BE : ℝ := 27 * (2 / 3 : ℝ) / σ ^ 3; have hC_nn : 0 ≤ C_BE := by dsimp [C_BE]; positivity
  have hBE_bound : ∀ k, |iidMeasureZ.real {ω | normSum k ω ≤ xThresh k /
      (σ * Real.sqrt (nSeq k : ℝ))} - cdf (gaussianReal 0 1) (xThresh k /
      (σ * Real.sqrt (nSeq k : ℝ)))| ≤ C_BE / Real.sqrt (nSeq k : ℝ) := fun k ↦ by
    have hBE := sSup_abs_measureReal_iid_sum_sub_cdf_gaussianReal_le stepReal_iIndepFun
      stepReal_identDistrib stepReal_abs_cube_integrable (by rw [stepReal_var]; norm_num) (hn_pos k)
    have hcube : ∫ ω, |stepReal 0 ω - iidMeasureZ[stepReal 0]| ^ 3 ∂iidMeasureZ = 2 / 3 := by
      simpa [stepReal_mean 0] using stepReal_abs_cube_integral
    rw [show Real.sqrt Var[stepReal 0; iidMeasureZ] = σ by rw [stepReal_var], hcube,
      stepReal_mean 0] at hBE; simp only [sub_zero] at hBE
    have hbdd : BddAbove (Set.range fun x : ℝ ↦
        |iidMeasureZ.real {ω | normSum k ω ≤ x} - cdf (gaussianReal 0 1) x|) := ⟨1, by
      rintro _ ⟨x, rfl⟩; rw [abs_le]; constructor <;>
        linarith [measureReal_nonneg (μ := iidMeasureZ) (s := {ω | normSum k ω ≤ x}),
          measureReal_le_one (μ := iidMeasureZ) (s := {ω | normSum k ω ≤ x}),
          cdf_nonneg (gaussianReal 0 1) x, cdf_le_one (gaussianReal 0 1) x]⟩
    exact (le_csSup hbdd (Set.mem_range_self _)).trans (hBE.trans_eq (by dsimp [C_BE]; ring))
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt
    (by norm_num : (1 : ℝ) < 2)).eventually_ge_atTop (2 * C_BE / c₁)] with k hk
  have hsqrt_nk : ((k : ℝ) + 1) * (2 : ℝ) ^ k ≤ Real.sqrt (nSeq k : ℝ) := by
    have hnk_ge : (16 : ℝ) ^ k ≤ (nSeq k : ℝ) := by
      exact_mod_cast ((Nat.pow_le_pow_left hA16 k).trans
        ((one_mul _).symm.trans_le (Nat.mul_le_mul_right _ (by omega : 1 ≤ A - 1))))
    have hk2 : (k : ℝ) + 1 ≤ (2 : ℝ) ^ k := by exact_mod_cast nat_add_one_le_two_pow k
    have h4k : (4 : ℝ) ^ k ≤ Real.sqrt (nSeq k : ℝ) :=
      Real.le_sqrt_of_sq_le (by rw [← pow_mul, mul_comm k 2, pow_mul]; norm_num; exact hnk_ge)
    exact ((mul_le_mul_of_nonneg_right hk2 (by positivity)).trans_eq
      (by rw [← mul_pow]; norm_num)).trans h4k
  have hBE_err : C_BE / Real.sqrt (nSeq k : ℝ) ≤ (c₁ / 2) / ((k : ℝ) + 1) := by
    rw [div_le_iff₀ hc₁_pos] at hk
    exact (div_le_div_of_nonneg_left hC_nn (by positivity) hsqrt_nk).trans <| (div_le_div_iff₀
      (by positivity) (by positivity)).mpr (by nlinarith [show (0 : ℝ) < (k : ℝ) + 1 by positivity])
  have hcompl : iidMeasureZ.real {ω : ℕ → ℤ | xThresh k ≤ ∑ i ∈ Finset.Ico (tSeq k)
      (tSeq (k + 1)), (ω i : ℝ)} = 1 - iidMeasureZ.real {ω | normSum k ω < xThresh k /
      (σ * Real.sqrt (nSeq k : ℝ))} := by
    rw [h_real_E k, ← show {ω | normSum k ω < xThresh k / (σ * Real.sqrt (nSeq k : ℝ))}ᶜ =
        {ω | xThresh k / (σ * Real.sqrt (nSeq k : ℝ)) ≤ normSum k ω} by ext; simp [not_lt],
      measureReal_compl (measurableSet_lt (hm_sum k) measurable_const), probReal_univ]
  have hmono_lt : iidMeasureZ.real {ω | normSum k ω < xThresh k / (σ * Real.sqrt (nSeq k : ℝ))} ≤
      iidMeasureZ.real {ω | normSum k ω ≤ xThresh k / (σ * Real.sqrt (nSeq k : ℝ))} :=
    measureReal_mono fun _ (h : _ < _) ↦ le_of_lt h
  have hbe_k := (abs_sub_le_iff.mp (hBE_bound k)).1
  have hc₁_k := one_sub_cdf_lower_of_lil hA16 hδ_pos hδ_le hratioA k
  have hsplit_c : c₁ / ((k : ℝ) + 1) = 2 * (c₁ / 2 / ((k : ℝ) + 1)) := by ring
  change c₁ / 2 / ((k : ℝ) + 1) ≤
    iidMeasureZ.real {ω | xThresh k ≤ ∑ i ∈ Finset.Ico (tSeq k) (tSeq (k + 1)), (ω i : ℝ)}
  linarith

/-- Lower law of the iterated logarithm for the lazy random walk on $\mathbb{Z}$: for every
$\varepsilon > 0$, almost surely infinitely often $(1 - \varepsilon)\sqrt{\frac{4}{3} t \log \log t}
\le S_t$. -/
theorem ae_frequently_lazyWalk_two_ge {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂iidMeasureZ, ∃ᶠ t : ℕ in atTop, (1 - ε) *
      Real.sqrt (4 / 3 * (t : ℝ) * Real.log (Real.log (t : ℝ))) ≤ (partialSumZ ω t : ℝ) := by
  let ε₀ : ℝ := min ε (1 / 2); let δ : ℝ := ε₀ / 4
  have hδ_pos : 0 < δ := by dsimp [δ, ε₀]; positivity
  have hδ_le : δ ≤ 1 / 8 := by dsimp [δ, ε₀]; linarith [min_le_right ε (1 / 2)]
  let A : ℕ := Nat.ceil (4 / δ ^ 2) + 16
  have hA16 : 16 ≤ A := Nat.le_add_left _ _; have hA1 : 1 < A := by omega
  have hA_real : (4 : ℝ) / δ ^ 2 ≤ (A : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_add_right _ 16)
  have hsqrtA : 2 / Real.sqrt (A : ℝ) ≤ δ := le_of_sq_le_sq (by
    rw [div_pow, Real.sq_sqrt (by positivity), show (2 : ℝ) ^ 2 = 4 by norm_num,
      div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ (by positivity)] at hA_real; linarith) hδ_pos.le
  have hratioA : (1 - δ) ^ 2 * ((A : ℝ) / ((A : ℝ) - 1)) ≤ 1 - δ := by
    have h1 := (div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (by nlinarith : δ ^ 2 ≤ δ)).trans hA_real
    rw [div_le_iff₀ hδ_pos] at h1
    have hA1' : (0 : ℝ) < (A : ℝ) - 1 := by linarith [show (16 : ℝ) ≤ A by exact_mod_cast hA16]
    rw [mul_div_assoc', div_le_iff₀ hA1', sq]; nlinarith [show 0 < 1 - δ by linarith]
  let tSeq : ℕ → ℕ := fun k ↦ A ^ k; let xThresh : ℕ → ℝ := fun k ↦ (1 - δ) * lazyWalkL
    (tSeq (k + 1))
  let E : ℕ → Set (ℕ → ℤ) := fun k ↦
    {ω | xThresh k ≤ ∑ i ∈ Finset.Ico (tSeq k) (tSeq (k + 1)), (ω i : ℝ)}
  have hE_meas : ∀ k, MeasurableSet (E k) := fun k ↦ measurableSet_Ici.preimage
    (Finset.measurable_sum _ fun i _ ↦
      (Measurable.of_discrete (f := fun z : ℤ ↦ (z : ℝ))).comp (measurable_pi_apply i))
  obtain ⟨c, hc_pos, hc_ev⟩ := prob_blockSum_lower_bound hA16 hδ_pos hδ_le hratioA
  have htsum_top : (∑' k, iidMeasureZ (E k)) = ∞ := by
    by_contra hne; obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp hc_ev
    have hsum_real : Summable (fun k ↦ iidMeasureZ.real (E k)) :=
      summable_of_sum_range_le (fun _ ↦ measureReal_nonneg) fun N ↦ by
        simp_rw [measureReal_def]; rw [← ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _]
        exact ENNReal.toReal_mono hne (sum_le_tsum _)
    have hharm : Summable (fun k : ℕ ↦ ((k + K₀ + 1 : ℕ) : ℝ)⁻¹) :=
      ((hsum_real.comp_injective (add_left_injective K₀)).mul_left c⁻¹).of_nonneg_of_le
        (fun _ ↦ by positivity) fun k ↦ (mul_le_mul_of_nonneg_left
          (hK₀ (k + K₀) (Nat.le_add_left K₀ k)) (by positivity)).trans_eq' <| by
            push_cast; field_simp [hc_pos.ne']
    exact Real.not_summable_natCast_inv ((summable_nat_add_iff (K₀ + 1)).mp
      (by simpa only [Nat.cast_add, add_assoc] using hharm))
  have hlim_meas : MeasurableSet (limsup E atTop) := by
    rw [show limsup E atTop = ⋂ N : ℕ, ⋃ k : ℕ, ⋃ (_ : N ≤ k), E k by
      ext ω; simp [Filter.mem_limsup_iff_frequently_mem, Filter.frequently_atTop]]
    exact .iInter fun _ ↦ .iUnion fun _ ↦ .iUnion fun _ ↦ hE_meas _
  have hae_freq : ∀ᵐ ω ∂iidMeasureZ, ∃ᶠ k in atTop, ω ∈ E k := by
    have h1 := measure_limsup_eq_one hE_meas
      (iIndepSet_blockSums (fun _ _ h ↦ Nat.pow_lt_pow_right hA1 h) xThresh) htsum_top
    have hc : iidMeasureZ (limsup E atTop)ᶜ = 0 := by
      rw [measure_compl hlim_meas (measure_ne_top _ _), measure_univ, h1, tsub_self]
    exact (ae_iff.mpr hc).mono fun _ hω ↦ by simpa [Filter.mem_limsup_iff_frequently_mem] using hω
  filter_upwards [hae_freq, ae_eventually_abs_lazyWalk_two_le zero_lt_one] with ω hE hU
  have ht_top : Tendsto (fun k : ℕ ↦ A ^ k) atTop atTop := tendsto_natCast_atTop_iff.mp
    (by simpa [← Nat.cast_pow] using
      tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast hA1 : (1 : ℝ) < A))
  have hcomb := hE.and_eventually ((eventually_ge_atTop 1).and
    ((ht_top.eventually hU).mono fun k hk ↦ by simpa only [one_add_one_eq_two] using hk))
  rw [Filter.frequently_atTop] at hcomb ⊢; intro N; obtain ⟨k, hkN, hωE, hk1, hkU⟩ := hcomb N
  refine ⟨tSeq (k + 1), by
    have := (Nat.le_add_right (k + 1) 1).trans (nat_add_one_le_two_pow _)
    have : 2 ^ (k + 1) ≤ tSeq (k + 1) := Nat.pow_le_pow_left (by omega : 2 ≤ A) (k + 1); omega, ?_⟩
  have hsum_split : (partialSumZ ω (tSeq (k + 1)) : ℝ) = (partialSumZ ω (tSeq k) : ℝ) +
      ∑ i ∈ Finset.Ico (tSeq k) (tSeq (k + 1)), (ω i : ℝ) := by
    dsimp only [tSeq]; rw [partialSumZ_def, partialSumZ_def,
      ← Finset.sum_range_add_sum_Ico (fun i ↦ ω i)
        (Nat.pow_le_pow_right (by omega : 1 ≤ A) (Nat.le_succ k)), Int.cast_add]; push_cast; rfl
  have htk_16 : 16 ≤ tSeq k := hA16.trans (Nat.le_self_pow (by omega) A)
  have htk1 : (1 : ℝ) < (tSeq k : ℝ) := by exact_mod_cast (by omega : 1 < tSeq k)
  have htk_le : (tSeq k : ℝ) ≤ (tSeq (k + 1) : ℝ) := by
    exact_mod_cast Nat.pow_le_pow_right (by omega : 1 ≤ A) (Nat.le_succ k)
  have hll_mono := Real.log_le_log (Real.log_pos htk1) (Real.log_le_log (by positivity) htk_le)
  have hsqrt_le : lazyWalkL (tSeq k) ≤ (Real.sqrt (A : ℝ))⁻¹ * lazyWalkL (tSeq (k + 1)) := by
    have ht_ratio : (tSeq k : ℝ) = (A : ℝ)⁻¹ * (tSeq (k + 1) : ℝ) := by
      dsimp [tSeq]; rw [pow_succ', Nat.cast_mul, inv_mul_cancel_left₀ (by positivity)]
    have h1 : 4 / 3 * (tSeq k : ℝ) * Real.log (Real.log (tSeq k : ℝ)) ≤
        (A : ℝ)⁻¹ * (4 / 3 * (tSeq (k + 1) : ℝ) * Real.log (Real.log (tSeq (k + 1) : ℝ))) := by
      rw [show 4 / 3 * (tSeq k : ℝ) = (A : ℝ)⁻¹ * (4 / 3 * (tSeq (k + 1) : ℝ)) by
        rw [ht_ratio]; ring, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hll_mono (by positivity)) (by positivity)
    rw [lazyWalkL_def, lazyWalkL_def]
    exact (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_mul (by positivity) _ |>.trans (by
      rw [Real.sqrt_inv]))
  have hcoeff : 1 - ε ≤ 1 - δ - 2 / Real.sqrt (A : ℝ) := by
    have : δ ≤ ε / 4 := by dsimp [δ, ε₀]; linarith [min_le_left ε (1 / 2)]
    linarith
  have habs : -(2 * lazyWalkL (tSeq k)) ≤ (partialSumZ ω (tSeq k) : ℝ) := by
    rw [lazyWalkL_def]; exact (abs_le.mp hkU).1
  have h2 := mul_le_mul_of_nonneg_left hsqrt_le (by norm_num : (0 : ℝ) ≤ 2)
  have hEω : (1 - δ) * lazyWalkL (tSeq (k + 1)) ≤
      ∑ i ∈ Finset.Ico (tSeq k) (tSeq (k + 1)), (ω i : ℝ) := hωE
  have hS_ge : (1 - δ - 2 / Real.sqrt (A : ℝ)) * lazyWalkL (tSeq (k + 1)) ≤
      (partialSumZ ω (tSeq (k + 1)) : ℝ) := by linarith [show 2 * ((Real.sqrt (A : ℝ))⁻¹ *
    lazyWalkL (tSeq (k + 1))) = (2 / Real.sqrt (A : ℝ)) * lazyWalkL (tSeq (k + 1)) by ring]
  rw [← lazyWalkL_def]
  exact (mul_le_mul_of_nonneg_right hcoeff (by rw [lazyWalkL_def]; exact Real.sqrt_nonneg _)).trans
    hS_ge

private lemma measurable_dist_root_two (t : ℕ) : Measurable (fun x : ℕ → RegularTreeVertex 2 ↦
    ((regularTreeGraph 2).dist (regularTreeRoot 2) (x t) : ℝ)) :=
  (Measurable.of_discrete (f := fun v : RegularTreeVertex 2 ↦
    ((regularTreeGraph 2).dist (regularTreeRoot 2) v : ℝ))).comp (measurable_pi_apply t)

theorem measurableSet_forall_dist_succ_le_one : MeasurableSet {x : ℕ → RegularTreeVertex 2 |
    ∀ t : ℕ, (regularTreeGraph 2).dist (x t) (x (t + 1)) ≤ 1} := by
  let F : RegularTreeVertex 2 × RegularTreeVertex 2 → ℕ := fun q ↦ (regularTreeGraph 2).dist q.1 q.2
  rw [show {x : ℕ → RegularTreeVertex 2 | ∀ t, (regularTreeGraph 2).dist (x t) (x (t + 1)) ≤ 1} =
      ⋂ t : ℕ, (fun x ↦ F (x t, x (t + 1))) ⁻¹' Set.Iic 1 by ext x; simp [F]]
  exact .iInter fun t ↦ measurableSet_Iic.preimage ((Measurable.of_discrete (f := F)).comp
    ((measurable_pi_apply t).prodMk (measurable_pi_apply _)))

theorem measurableSet_eventually_dist_le (c : ℝ) :
    MeasurableSet {x : ℕ → RegularTreeVertex 2 | ∀ᶠ t in atTop,
      ((regularTreeGraph 2).dist (regularTreeRoot 2) (x t) : ℝ) ≤ c * lazyWalkL t} := by
  rw [show {x : ℕ → RegularTreeVertex 2 | ∀ᶠ t in atTop, ((regularTreeGraph 2).dist
      (regularTreeRoot 2) (x t) : ℝ) ≤ c * lazyWalkL t} = ⋃ N : ℕ, ⋂ t : ℕ, ⋂ (_ : N ≤ t),
      (fun x ↦ ((regularTreeGraph 2).dist (regularTreeRoot 2) (x t) : ℝ)) ⁻¹'
        Set.Iic (c * lazyWalkL t) by ext x; simp [Filter.eventually_atTop]]
  exact .iUnion fun _ ↦ .iInter fun t ↦ .iInter fun _ ↦
    measurableSet_Iic.preimage (measurable_dist_root_two t)

theorem measurableSet_frequently_dist_ge (c : ℝ) :
    MeasurableSet {x : ℕ → RegularTreeVertex 2 | ∃ᶠ t in atTop,
      c * lazyWalkL t ≤ ((regularTreeGraph 2).dist (regularTreeRoot 2) (x t) : ℝ)} := by
  rw [show {x : ℕ → RegularTreeVertex 2 | ∃ᶠ t in atTop, c * lazyWalkL t ≤
        ((regularTreeGraph 2).dist (regularTreeRoot 2) (x t) : ℝ)} =
      ⋂ N : ℕ, ⋃ t : ℕ, ⋃ (_ : N ≤ t), (fun x ↦
        ((regularTreeGraph 2).dist (regularTreeRoot 2) (x t) : ℝ)) ⁻¹'
        Set.Ici (c * lazyWalkL t) by ext x; simp [Filter.frequently_atTop]]
  exact .iInter fun _ ↦ .iUnion fun t ↦ .iUnion fun _ ↦
    measurableSet_Ici.preimage (measurable_dist_root_two t)

theorem ae_forall_dist_succ_le_one_lazyWalk_two :
    ∀ᵐ x ∂lazyWalkMeasure (regularTreeGraph 2) (regularTreeRoot 2),
      ∀ t : ℕ, (regularTreeGraph 2).dist (x t) (x (t + 1)) ≤ 1 := by
  rw [← infinitePi_map_partialSums_eq_lazyWalkMeasure,
    ae_map_iff measurable_partialSumTree.aemeasurable measurableSet_forall_dist_succ_le_one]
  filter_upwards [ae_all_iff.mpr unifStepZ_mem_ae] with ω hω t
  rw [dist_regularTreeTwo_eq, partialSumTree_def, partialSumTree_def,
    regularTreeTwoIsoIntLine_apply_symm, regularTreeTwoIsoIntLine_apply_symm, partialSumZ_succ,
    sub_add_cancel_left, Int.natAbs_neg]
  rcases Finset.mem_insert.mp (hω t) with h | h <;> [simp [h];
    rcases Finset.mem_insert.mp h with h | h <;> simp_all]

private lemma cast_natAbs_eq_abs (z : ℤ) : (z.natAbs : ℝ) = |(z : ℝ)| := by
  simp [Int.cast_abs]

theorem ae_eventually_dist_lazyWalk_two_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ x ∂lazyWalkMeasure (regularTreeGraph 2) (regularTreeRoot 2), ∀ᶠ t : ℕ in atTop,
      ((regularTreeGraph 2).dist (regularTreeRoot 2) (x t) : ℝ) ≤ (1 + ε) * lazyWalkL t := by
  rw [← infinitePi_map_partialSums_eq_lazyWalkMeasure,
    ae_map_iff measurable_partialSumTree.aemeasurable (measurableSet_eventually_dist_le (1 + ε))]
  exact (ae_eventually_abs_lazyWalk_two_le hε).mono fun _ h ↦ h.mono fun _ ht ↦ by
    rwa [dist_regularTreeTwo_root, partialSumTree_def, regularTreeTwoIsoIntLine_apply_symm,
      cast_natAbs_eq_abs, lazyWalkL_def]

theorem ae_frequently_dist_lazyWalk_two_ge {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ x ∂lazyWalkMeasure (regularTreeGraph 2) (regularTreeRoot 2), ∃ᶠ t : ℕ in atTop,
      (1 - ε) * lazyWalkL t ≤ ((regularTreeGraph 2).dist (regularTreeRoot 2) (x t) : ℝ) := by
  rw [← infinitePi_map_partialSums_eq_lazyWalkMeasure,
    ae_map_iff measurable_partialSumTree.aemeasurable (measurableSet_frequently_dist_ge (1 - ε))]
  exact (ae_frequently_lazyWalk_two_ge hε).mono fun _ h ↦ h.mono fun _ ht ↦ by
    rw [dist_regularTreeTwo_root, partialSumTree_def, regularTreeTwoIsoIntLine_apply_symm,
      cast_natAbs_eq_abs, lazyWalkL_def]
    exact ht.trans (le_abs_self _)

end LazyWalkTwoLIL

end Papers.arxiv_2302_00760
