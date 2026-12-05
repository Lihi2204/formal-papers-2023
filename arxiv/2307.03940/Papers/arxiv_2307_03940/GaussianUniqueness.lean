module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rima Alaifari, Francesca Bartolucci,
   Matthias Wellershoff, "Uncovering the limits of uniqueness in sampled Gabor phase retrieval:
   A dense set of counterexamples in $L^2(\mathbb{R})$", arXiv:2307.03940 (v1),
   https://arxiv.org/abs/2307.03940, DOI: https://doi.org/10.1109/SampTA59647.2023.10301382.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.IyerPfluger
public import Papers.arxiv_2307_03940.Density

/-!
# Uniqueness for the Normalized Gaussian on Dense Quadratic Lattices (Section 4)

This module formalizes Section 4 (`\label{sec:Gauss}`, `final.tex:415--479`) of Alaifari,
Bartolucci, and Wellershoff (`arXiv:2307.03940v1`):

* `bargmannTransform_normalizedGaussian`: the Bargmann transform of the normalized Gaussian
  $\varphi(t) = 2^{1/4} e^{-\pi t^2}$ is identically $1$.
* `iyerPfluger_uniqueness`: Theorem 4.3 (`\label{thm:coreresult}`), the Iyer--Pfluger uniqueness
  theorem for entire functions with $\limsup_{r \to \infty} \log M_h(r) / r^2 < \pi / 2$ bounded
  on $\mathbb{Z} + \mathrm{i}\mathbb{Z}$.
* `bargmannFock_const_of_norm_eq_one_on_quadraticLattice`: Lemma 4.2 (`\label{lem:restated}`),
  showing that any $F \in \mathcal{F}^2(\mathbb{C})$ with $|F(z)| = 1$ on $a\mathbb{Z} +
  \mathrm{i}a\mathbb{Z}$ for $0 < a < 1$ is a unimodular constant $e^{\mathrm{i}\alpha}$.
* `gabor_gaussian_uniqueness`: Theorem 4.1 (`\label{thm:original}`), showing that if $0 < a < 1$
  and $f \in L^2(\mathbb{R})$ satisfies $|\mathcal{G} f(x, \omega)|^2 = |\mathcal{G}
  \varphi(x, \omega)|^2$ on $a\mathbb{Z}^2$, then $f = e^{\mathrm{i}\alpha} \varphi$ for some
  $\alpha \in \mathbb{R}$.
* `normalizedGaussian_not_mem_counterexampleSet_quadraticLattice`,
  `counterexampleSet_quadraticLattice_ne_univ`,
  `dense_and_ne_univ_counterexampleSet_quadraticLattice`:
  $\varphi \notin \mathfrak{C}(a\mathbb{Z}^2)$ and
  $\mathfrak{C}(a\mathbb{Z}^2) \neq L^2(\mathbb{R})$ for $0 < a < 1$, contrasting with density in
  Theorem 3.3 (`\label{thm:main}`).
-/

public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate Complex

namespace Papers.arxiv_2307_03940

/-! ### Bargmann Transform of the Normalized Gaussian -/

/-- The Bargmann transform of the normalized Gaussian `\varphi(t) = 2^{1/4} e^{-\pi t^2}` is
identically `1` (`final.tex:427` of `arXiv:2307.03940v1`). -/
theorem bargmannTransform_normalizedGaussian (z : ℂ) :
    bargmannTransform normalizedGaussian z = 1 := by
  rw [bargmannTransform_eq_integral]
  have hae : ∫ t : ℝ, (normalizedGaussian : ℝ → ℂ) t *
        Complex.exp (2 * Real.pi * (t : ℂ) * z - Real.pi * (t : ℂ) ^ 2 -
          (Real.pi / 2 : ℂ) * z ^ 2) =
      (((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) *
        ∫ t : ℝ, Complex.exp (-(2 * Real.pi : ℂ) * (t : ℂ) ^ 2 +
          (2 * Real.pi * z) * (t : ℂ) + (-(Real.pi / 2 : ℂ) * z ^ 2)) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (coeFn_normalizedGaussian.mono fun t ht ↦ ?_)
    dsimp only at ht ⊢
    rw [ht, normalizedGaussianFun_apply, mul_assoc, ← Complex.exp_add]
    congr 2
    ring
  rw [hae]
  have hb : (-(2 * Real.pi : ℂ)).re < 0 := by
    simp [Real.pi_pos]
  rw [integral_cexp_quadratic (b := -(2 * Real.pi : ℂ)) hb
    (2 * Real.pi * z) (-(Real.pi / 2 : ℂ) * z ^ 2)]
  have hexp0 : -(Real.pi / 2 : ℂ) * z ^ 2 -
      (2 * Real.pi * z) ^ 2 / (4 * -(2 * Real.pi : ℂ)) = 0 := by
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
    field_simp [hpi]
    ring
  rw [hexp0, Complex.exp_zero, mul_one]
  have hpi_cancel : (Real.pi : ℂ) / -(-(2 * Real.pi : ℂ)) = ((1 / 2 : ℝ) : ℂ) := by
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
    push_cast
    field_simp [hpi]
  have hcpow : (((1 / 2 : ℝ) : ℂ) ^ (((1 / 2 : ℝ) : ℂ))) =
      (((1 / 2 : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) :=
    (Complex.ofReal_cpow (by norm_num : (0 : ℝ) ≤ 1 / 2) (1 / 2 : ℝ)).symm
  rw [hpi_cancel, show (1 : ℂ) / 2 = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, hcpow]
  norm_cast
  calc (2 : ℝ) ^ (1 / 4 : ℝ) * ((2 : ℝ) ^ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (1 / 2 : ℝ))
      = ((2 : ℝ) ^ (1 / 4 : ℝ) * (2 : ℝ) ^ (1 / 4 : ℝ)) * (1 / 2 : ℝ) ^ (1 / 2 : ℝ) := by ring
    _ = (2 : ℝ) ^ (1 / 4 + 1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_add zero_lt_two]
    _ = (2 * (1 / 2 : ℝ)) ^ (1 / 2 : ℝ) := by
        norm_num [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    _ = 1 := by norm_num

/-! ### Theorem 4.3, Lemma 4.2, and Theorem 4.1 -/

/-- Theorem 4.3 (`\label{thm:coreresult}`, `final.tex:440` of `arXiv:2307.03940v1`; Iyer--Pfluger):
let `h` be an entire function with upper-bounded quadratic log-maximum-modulus ratio such that
`\limsup_{r \to \infty} \log M_h(r) / r^2 < \pi / 2`, where `M_h(r) = \max_{|z| = r} |h(z)|`.
If there exists a constant `\kappa > 0` such that `|h(m + i n)| \le \kappa` for all
`m, n \in \mathbb{Z}`, then `h` is constant. -/
theorem iyerPfluger_uniqueness
    {h : ℂ → ℂ} (hh : Differentiable ℂ h)
    (hbdd_limsup : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
      (fun r : ℝ ↦ Real.log (Complex.maxModulus h r) / r ^ 2))
    (hgrowth : Filter.limsup (fun r : ℝ ↦ Real.log (Complex.maxModulus h r) / r ^ 2)
      Filter.atTop < Real.pi / 2)
    {κ : ℝ} (hκ : 0 < κ)
    (hbdd : ∀ m n : ℤ, ‖h ((m : ℂ) + (n : ℂ) * Complex.I)‖ ≤ κ) :
    Function.IsConst h :=
  Complex.isConst_of_limsup_log_maxModulus_div_sq_lt_pi_div_two hh hbdd_limsup hgrowth hκ hbdd

/-- Lemma 4.2 (`\label{lem:restated}`, `final.tex:429` of `arXiv:2307.03940v1`):
let `0 < a < 1` and let `F \in \mathcal{F}^2(\mathbb{C})` satisfy
`|F(z)| = 1 = |\mathcal{B}\varphi(z)|` for all `z \in a\mathbb{Z} + i a\mathbb{Z}`.
Then there exists `\alpha \in \mathbb{R}` such that `F(z) = e^{i \alpha}` for all
`z \in \mathbb{C}`. -/
theorem bargmannFock_const_of_norm_eq_one_on_quadraticLattice
    {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (F : Complex.BargmannFockSpace Real.pi)
    (hF : ∀ m n : ℤ,
      ‖F ((a : ℂ) * (m : ℂ) + Complex.I * ((a : ℂ) * (n : ℂ)))‖ = 1) :
    ∃ α : ℝ, ∀ z : ℂ, F z = Complex.exp (Complex.I * (α : ℂ)) := by
  let h : ℂ → ℂ := fun z ↦ F ((a : ℂ) * z)
  have hh : Differentiable ℂ h := F.differentiable.comp (differentiable_id.const_mul (a : ℂ))
  have hF_norm_ge_one : 1 ≤ ‖F‖ := by
    have h0 : ‖F 0‖ = 1 := by
      simpa using hF 0 0
    have hle := F.norm_apply_le 0
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      Real.exp_zero, one_mul, h0] at hle
    exact hle
  have hF_pos : 0 < ‖F‖ := zero_lt_one.trans_le hF_norm_ge_one
  have hh_bound : ∀ z : ℂ, ‖h z‖ ≤ ‖F‖ * Real.exp ((Real.pi * a ^ 2 / 2) * ‖z‖ ^ 2) := by
    intro z
    dsimp only [h]
    calc ‖F ((a : ℂ) * z)‖
        ≤ Real.exp (Real.pi / 2 * ‖(a : ℂ) * z‖ ^ 2) * ‖F‖ := F.norm_apply_le ((a : ℂ) * z)
      _ = ‖F‖ * Real.exp ((Real.pi * a ^ 2 / 2) * ‖z‖ ^ 2) := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ha0.le, mul_pow, mul_comm]
          congr 2
          ring
  set q : ℝ → ℝ := fun r ↦ Real.log (Complex.maxModulus h r) / r ^ 2
  have hM0_ge : 1 ≤ Complex.maxModulus h 0 := by
    have hh0 : ‖h 0‖ = 1 := by simpa [h] using hF 0 0
    have hle : ‖h 0‖ ≤ Complex.maxModulus h 0 := by
      simp
    linarith
  have hM1_pos : 0 < Complex.maxModulus h 1 := by
    have hmono : Complex.maxModulus h 0 ≤ Complex.maxModulus h 1 :=
      Complex.maxModulus_mono hh le_rfl zero_le_one
    linarith
  have hq_up : ∀ᶠ r : ℝ in Filter.atTop,
      q r ≤ Real.log ‖F‖ / r ^ 2 + Real.pi * a ^ 2 / 2 := by
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with r hr
    have hr_pos : 0 < r := zero_lt_one.trans_le hr
    have hMr_pos : 0 < Complex.maxModulus h r :=
      hM1_pos.trans_le (Complex.maxModulus_mono hh zero_le_one hr)
    have hM_le : Complex.maxModulus h r ≤ ‖F‖ * Real.exp ((Real.pi * a ^ 2 / 2) * r ^ 2) := by
      refine (Complex.maxModulus_le_iff hh.continuous hr_pos.le).mpr fun z hz ↦ ?_
      have hzr : ‖z‖ = r := by simpa [Metric.mem_sphere, dist_eq_norm] using hz
      simpa [hzr] using hh_bound z
    have hlog : Real.log (Complex.maxModulus h r) ≤
        Real.log ‖F‖ + (Real.pi * a ^ 2 / 2) * r ^ 2 := by
      calc Real.log (Complex.maxModulus h r)
          ≤ Real.log (‖F‖ * Real.exp ((Real.pi * a ^ 2 / 2) * r ^ 2)) :=
            Real.log_le_log hMr_pos hM_le
        _ = Real.log ‖F‖ + (Real.pi * a ^ 2 / 2) * r ^ 2 := by
            rw [Real.log_mul hF_pos.ne' (Real.exp_pos _).ne', Real.log_exp]
    dsimp only [q]
    rw [div_le_iff₀ (sq_pos_of_pos hr_pos), add_mul, div_mul_cancel₀ _ (sq_pos_of_pos hr_pos).ne']
    exact hlog
  have hbdd_limsup : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop q := by
    refine ⟨Real.log ‖F‖ + Real.pi * a ^ 2 / 2, Filter.eventually_map.mpr ?_⟩
    filter_upwards [hq_up, Filter.eventually_ge_atTop (1 : ℝ)] with r hr_up hr1
    have hr2 : (1 : ℝ) ≤ r ^ 2 := by nlinarith
    have hlog_nn : 0 ≤ Real.log ‖F‖ := Real.log_nonneg hF_norm_ge_one
    have hdiv : Real.log ‖F‖ / r ^ 2 ≤ Real.log ‖F‖ := by
      rw [div_le_iff₀ (by positivity)]
      calc Real.log ‖F‖ = Real.log ‖F‖ * 1 := (mul_one _).symm
        _ ≤ Real.log ‖F‖ * r ^ 2 := mul_le_mul_of_nonneg_left hr2 hlog_nn
    linarith
  have hcobdd_up : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop q := by
    refine Filter.IsBoundedUnder.isCoboundedUnder_le ⟨0, Filter.eventually_map.mpr ?_⟩
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with r hr
    have hMr_ge : 1 ≤ Complex.maxModulus h r :=
      hM0_ge.trans (Complex.maxModulus_mono hh le_rfl (zero_le_one.trans hr))
    exact div_nonneg (Real.log_nonneg hMr_ge) (sq_nonneg r)
  have hlim_up : Tendsto (fun r : ℝ ↦ Real.log ‖F‖ / r ^ 2 + Real.pi * a ^ 2 / 2)
      Filter.atTop (𝓝 (Real.pi * a ^ 2 / 2)) := by
    simpa using (tendsto_const_nhds (x := Real.log ‖F‖).div_atTop
      (tendsto_pow_atTop two_ne_zero)).add
      (tendsto_const_nhds (x := Real.pi * a ^ 2 / 2))
  have hgrowth : Filter.limsup q Filter.atTop < Real.pi / 2 := by
    have hle : Filter.limsup q Filter.atTop ≤ Real.pi * a ^ 2 / 2 :=
      (Filter.limsup_le_limsup hq_up hcobdd_up
        hlim_up.isBoundedUnder_le).trans_eq hlim_up.limsup_eq
    have ha_sq : a ^ 2 < 1 := by nlinarith
    have hlt : Real.pi * a ^ 2 / 2 < Real.pi / 2 := by nlinarith [Real.pi_pos]
    exact hle.trans_lt hlt
  have hbdd_lat : ∀ m n : ℤ, ‖h ((m : ℂ) + (n : ℂ) * Complex.I)‖ ≤ 1 := by
    intro m n
    have heq : (a : ℂ) * ((m : ℂ) + (n : ℂ) * Complex.I) =
        (a : ℂ) * (m : ℂ) + Complex.I * ((a : ℂ) * (n : ℂ)) := by ring
    dsimp only [h]
    rw [heq, hF m n]
  have hh_const : Function.IsConst h :=
    iyerPfluger_uniqueness hh hbdd_limsup hgrowth zero_lt_one hbdd_lat
  have hF_const : ∀ z : ℂ, F z = F 0 := by
    intro z
    have ha_ne : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha0.ne'
    have h1 := hh_const (z / (a : ℂ)) 0
    dsimp only [h] at h1
    rw [mul_div_cancel₀ _ ha_ne, mul_zero] at h1
    exact h1
  have hF0_norm : ‖F 0‖ = 1 := by simpa using hF 0 0
  refine ⟨Complex.arg (F 0), fun z ↦ ?_⟩
  rw [hF_const z]
  have hpolar := Complex.norm_mul_exp_arg_mul_I (F 0)
  rw [hF0_norm, Complex.ofReal_one, one_mul, mul_comm (Complex.arg (F 0) : ℂ)] at hpolar
  exact hpolar.symm

/-- Theorem 4.1 (`\label{thm:original}`, `final.tex:419` of `arXiv:2307.03940v1`):
let `0 < a < 1` and `f \in L^2(\mathbb{R})` be such that
`|\mathcal{G} f(x, \omega)|^2 = |\mathcal{G} \varphi(x, \omega)|^2` for all
`(x, \omega) \in a\mathbb{Z}^2`. Then there exists `\alpha \in \mathbb{R}` such that
`f = e^{i \alpha} \varphi`. -/
theorem gabor_gaussian_uniqueness
    {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    {f : Lp ℂ 2 (volume : Measure ℝ)}
    (hf : ∀ p ∈ quadraticLattice a,
      ‖gaborTransform f p.1 p.2‖ ^ 2 = ‖gaborTransform normalizedGaussian p.1 p.2‖ ^ 2) :
    ∃ α : ℝ, f = Complex.exp (Complex.I * (α : ℂ)) • normalizedGaussian := by
  have hF_lat : ∀ m n : ℤ,
      ‖bargmannTransform f ((a : ℂ) * (m : ℂ) + Complex.I * ((a : ℂ) * (n : ℂ)))‖ = 1 := by
    intro m n
    have hmem : (a * (m : ℝ), a * ((-n : ℤ) : ℝ)) ∈ quadraticLattice a :=
      mem_quadraticLattice_iff.mpr ⟨m, -n, rfl⟩
    have hsq := hf (a * (m : ℝ), a * ((-n : ℤ) : ℝ)) hmem
    have hmag : ‖gaborTransform f (a * (m : ℝ)) (a * ((-n : ℤ) : ℝ))‖ =
        ‖gaborTransform normalizedGaussian (a * (m : ℝ)) (a * ((-n : ℤ) : ℝ))‖ := by
      nlinarith [norm_nonneg (gaborTransform f (a * (m : ℝ)) (a * ((-n : ℤ) : ℝ))),
        norm_nonneg (gaborTransform normalizedGaussian (a * (m : ℝ)) (a * ((-n : ℤ) : ℝ)))]
    rw [norm_gaborTransform_eq_norm_bargmannTransform,
      norm_gaborTransform_eq_norm_bargmannTransform,
      bargmannTransform_normalizedGaussian, norm_one, one_mul] at hmag
    have hexp_ne : Real.exp (-(Real.pi / 2) *
        ((a * (m : ℝ)) ^ 2 + (a * ((-n : ℤ) : ℝ)) ^ 2)) ≠ 0 := (Real.exp_pos _).ne'
    have hB : ‖bargmannTransform f
        ((a * (m : ℝ) : ℝ) - (a * ((-n : ℤ) : ℝ) : ℝ) * Complex.I)‖ = 1 :=
      mul_right_cancel₀ hexp_ne (by simpa using hmag)
    have hz_eq : ((a * (m : ℝ) : ℝ) : ℂ) - ((a * ((-n : ℤ) : ℝ) : ℝ) : ℂ) * Complex.I =
        (a : ℂ) * (m : ℂ) + Complex.I * ((a : ℂ) * (n : ℂ)) := by
      push_cast
      ring
    rwa [hz_eq] at hB
  obtain ⟨α, hα⟩ := bargmannFock_const_of_norm_eq_one_on_quadraticLattice ha0 ha1
    (bargmannTransform f) hF_lat
  refine ⟨α, bargmannTransform.injective ?_⟩
  ext z
  rw [hα z, map_smul, RKHS.coe_smul, Pi.smul_apply, smul_eq_mul,
    bargmannTransform_normalizedGaussian, mul_one]

/-! ### Non-Membership of the Gaussian in `counterexampleSet (quadraticLattice a)` -/

/-- For `0 < a < 1`, the normalized Gaussian `\varphi` does not belong to
`counterexampleSet (quadraticLattice a)` (`Section 4`, `final.tex:417` of `arXiv:2307.03940v1`). -/
theorem normalizedGaussian_not_mem_counterexampleSet_quadraticLattice
    {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    normalizedGaussian ∉ counterexampleSet (quadraticLattice a) := by
  rw [mem_counterexampleSet_iff]
  rintro ⟨g, hmag, hne⟩
  obtain ⟨α, hα⟩ := gabor_gaussian_uniqueness ha0 ha1 (f := g) fun p hp ↦ by
    rw [hmag p hp]
  exact hne (phaseEquiv_iff.mpr ⟨-α, by
    rw [hα, smul_smul, ← Complex.exp_add]
    have hexp0 : Complex.I * ((-α : ℝ) : ℂ) + Complex.I * (α : ℂ) = 0 := by
      push_cast; ring
    rw [hexp0, Complex.exp_zero, one_smul]⟩)

/-- For `0 < a < 1`, `counterexampleSet (quadraticLattice a)` is a proper subset of `L²(ℝ)`
(`Section 4`, `final.tex:474` of `arXiv:2307.03940v1`). -/
theorem counterexampleSet_quadraticLattice_ne_univ
    {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    counterexampleSet (quadraticLattice a) ≠ Set.univ := by
  intro huniv
  have hmem : normalizedGaussian ∈ counterexampleSet (quadraticLattice a) := by
    rw [huniv]; trivial
  exact normalizedGaussian_not_mem_counterexampleSet_quadraticLattice ha0 ha1 hmem

/-- Combined summary of Theorems 3.3 and 4.1 (`final.tex:381, 419, 474` of `arXiv:2307.03940v1`):
for `0 < a < 1`, `counterexampleSet (quadraticLattice a)` is dense in `L²(ℝ)` yet strictly
smaller than `L²(ℝ)`. -/
theorem dense_and_ne_univ_counterexampleSet_quadraticLattice
    {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    Dense (counterexampleSet (quadraticLattice a)) ∧
      counterexampleSet (quadraticLattice a) ≠ Set.univ :=
  ⟨dense_counterexampleSet (Or.inr (quadraticLattice_isLattice2D ha0.ne')),
    counterexampleSet_quadraticLattice_ne_univ ha0 ha1⟩

end Papers.arxiv_2307_03940
