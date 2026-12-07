module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruchira Ray, Marco Avella Medina, Cynthia
   Rush, "Asymptotics for power posterior mean estimation", arXiv:2310.07900 (v2),
   https://arxiv.org/abs/2310.07900, DOI: https://doi.org/10.1109/Allerton58177.2023.10313460.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_07900.TechnicalLemmas
public import Papers.arxiv_2310_07900.LikelihoodRatioLAN

import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Convergence of Power Posterior Moments (Theorem 1)

Formalizes Theorem 1 (lines 133–154) and its supporting moment bounds of Ruchira Ray,
Marco Avella Medina, and Cynthia Rush, *Asymptotics for power posterior mean estimation*
(`arXiv:2310.07900v2`, Sections II-C and IV-A).

## Main declarations

* `Papers.arxiv_2310_07900.integral_tensorOneNorm_mul_abs_sub_le`: Euclidean $k$-th moment bound
  for the tensor $1$-norm discrepancy $Z_0 \le p^{k/2} Z$ (Eqs. 7–9).
* `Papers.arxiv_2310_07900.uniform_rpow_moment_bound`: uniform $(1+\gamma)$-th moment bound for
  $\int \|h\|_2^k |\pi_{n,\alpha}^{LAN}(h) - \phi_n(h)|\,dh$ on
  $\{\|\sqrt{n}(\hat{\theta}^{ML}_n - \theta^*)\|_2 \le C\}$ (Section V-A).
* `Papers.arxiv_2310_07900.tendsto_expectation_restricted_momentDiff`: $L^1(P_{0,n})$ convergence
  of $\int \|h\|_2^k |\pi_{n,\alpha}^{LAN}(h) - \phi_n(h)|\,dh$ restricted to
  $\{\|\sqrt{n}(\hat{\theta}^{ML}_n - \theta^*)\|_2 \le C\}$ (Eqs. 13–22).
* `Papers.arxiv_2310_07900.tendstoInProbability_tensorMomentDiff`: **Theorem 1**
  (lines 133–154), convergence in $P_{0,n}$-probability of
  $\int \|h^{\otimes k}\|_1 |\pi_{n,\alpha}^{LAN}(h) - \phi_n(h)|\,dh$ to $0$ for
  $1 \le k \le k_0$.

## Source correspondence

From `conference_101719.tex` (`arXiv:2310.07900v2`):

* Section II-C, Theorem 1 (lines 133–154) & Section V-A (Eqs. (7)–(22)):
  `integral_tensorOneNorm_mul_abs_sub_le`, `uniform_rpow_moment_bound`,
  `tendsto_expectation_restricted_momentDiff`, `tendstoInProbability_tensorMomentDiff`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2310_07900

/-! ### 1. Elementary Inequalities and Measurability/Integrability Helpers -/

section Helpers

private lemma holderConjugate_one_add {γ : ℝ} (hγ : 0 < γ) :
    (1 + γ).HolderConjugate ((1 + γ) / γ) := by
  rw [Real.holderConjugate_iff]; refine ⟨by linarith, ?_⟩; field_simp [hγ.ne']

private lemma add_rpow_le_two_rpow {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 0 ≤ p) :
    (a + b) ^ p ≤ (2 : ℝ) ^ p * (a ^ p + b ^ p) := by
  have hr : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x ≤ y → (x + y) ^ p ≤ (2 : ℝ) ^ p * (x ^ p + y ^ p) :=
    fun x y hx hy _ ↦ (Real.rpow_le_rpow (add_nonneg hx hy) (by linarith) hp).trans
      ((Real.mul_rpow (by norm_num) hy).le.trans (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_left (Real.rpow_nonneg hx _)) (Real.rpow_nonneg (by norm_num) _)))
  rcases le_total a b with h | h
  · exact hr a b ha hb h
  · simpa only [add_comm] using hr b a hb ha h

private lemma rpow_le_one_add_rpow {x m M : ℝ} (hx : 0 ≤ x) (hm : 0 ≤ m) (hmM : m ≤ M) :
    x ^ m ≤ 1 + x ^ M := by
  rcases le_total x 1 with h1 | h1
  · exact le_add_of_le_of_nonneg (Real.rpow_le_one hx h1 hm) (Real.rpow_nonneg hx _)
  · exact le_add_of_nonneg_of_le zero_le_one (Real.rpow_le_rpow_of_exponent_le h1 hmM)

private lemma integral_rpow_le_of_integral_eq_one {ι : Type*} [Fintype ι]
    {f g : EuclideanSpace ℝ ι → ℝ} (hf_nn : ∀ h, 0 ≤ f h) (hg_nn : ∀ h, 0 ≤ g h)
    (hg_int : Integrable g volume) (hg_one : ∫ h, g h ∂volume = 1)
    {p : ℝ} (hp : 1 < p) (hfp_int : Integrable (fun h ↦ f h ^ p * g h) volume) :
    (∫ h, f h * g h ∂volume) ^ p ≤ ∫ h, f h ^ p * g h ∂volume := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hIp_nn : 0 ≤ ∫ h, f h ^ p * g h ∂volume :=
    integral_nonneg fun h ↦ mul_nonneg (Real.rpow_nonneg (hf_nn h) _) (hg_nn h)
  rcases eq_or_lt_of_le hIp_nn with hIp0 | hIp_pos
  · have hae := (integral_eq_zero_iff_of_nonneg_ae
      (ae_of_all _ fun h ↦ mul_nonneg (Real.rpow_nonneg (hf_nn h) _) (hg_nn h))
      hfp_int).mp hIp0.symm
    have hae0 : ∀ᵐ h ∂volume, f h * g h = 0 := hae.mono fun h hh ↦ by
      rcases mul_eq_zero.mp hh with hfp | hg
      · rw [(Real.rpow_eq_zero (hf_nn h) hp_pos.ne').mp hfp, zero_mul]
      · rw [hg, mul_zero]
    rw [integral_congr_ae hae0, integral_zero, Real.zero_rpow hp_pos.ne', ← hIp0]
  · set A : ℝ := (∫ h, f h ^ p * g h ∂volume) ^ (1 / p); set q : ℝ := p / (p - 1)
    have hA_pos : 0 < A := Real.rpow_pos_of_pos hIp_pos _
    have hAp : A ^ p = ∫ h, f h ^ p * g h ∂volume := by
      dsimp only [A]; rw [one_div, Real.rpow_inv_rpow hIp_nn hp_pos.ne']
    have hpq : p.HolderConjugate q := by
      rw [Real.holderConjugate_iff]; refine ⟨hp, ?_⟩
      dsimp only [q]; field_simp [hp_pos.ne', sub_ne_zero.mpr hp.ne']; ring
    have h_mono : ∫ h, f h * g h ∂volume ≤
        ∫ h, ((A / (p * A ^ p)) * (f h ^ p * g h) + (A / q) * g h) ∂volume := by
      refine integral_mono_of_nonneg (ae_of_all _ fun h ↦ mul_nonneg (hf_nn h) (hg_nn h))
        ((hfp_int.const_mul _).add (hg_int.const_mul _)) (ae_of_all _ fun h ↦ ?_)
      have hy := Real.young_inequality_of_nonneg (div_nonneg (hf_nn h) hA_pos.le) zero_le_one hpq
      rw [mul_one, Real.one_rpow, Real.div_rpow (hf_nn h) hA_pos.le] at hy
      have := mul_le_mul_of_nonneg_left hy hA_pos.le
      have h1 : A * (f h / A) = f h := mul_div_cancel₀ _ hA_pos.ne'
      have h2 : A * (f h ^ p / A ^ p / p + 1 / q) = (A / (p * A ^ p)) * f h ^ p + A / q := by ring
      nlinarith [hg_nn h]
    rw [integral_add (hfp_int.const_mul _) (hg_int.const_mul _),
      integral_const_mul, integral_const_mul, ← hAp, hg_one] at h_mono
    have h_id : A / (p * A ^ p) * A ^ p + A / q * 1 = A := by
      have : A / (p * A ^ p) * A ^ p + A / q * 1 = A * (p⁻¹ + q⁻¹) := by
        field_simp [hp_pos.ne', hpq.symm.pos.ne', (Real.rpow_pos_of_pos hA_pos p).ne']
      rw [this, hpq.inv_add_inv_eq_one, mul_one]
    exact (Real.rpow_le_rpow (integral_nonneg fun h ↦ mul_nonneg (hf_nn h) (hg_nn h))
      (h_mono.trans_eq h_id) hp_pos.le).trans_eq hAp

private lemma setIntegral_le_rpow_mul_measureReal_rpow {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {Z : α → ℝ} (hZ_nn : ∀ ω, 0 ≤ Z ω)
    {p q : ℝ} (hpq : p.HolderConjugate q) (hZp_int : Integrable (fun ω ↦ Z ω ^ p) μ)
    {E : Set α} (hE : NullMeasurableSet E μ) :
    ∫ ω in E, Z ω ∂μ ≤ (∫ ω, Z ω ^ p ∂μ) ^ (1 / p) * (μ.real E) ^ (1 / q) := by
  have hp_pos : 0 < p := hpq.pos; have hq_pos : 0 < q := hpq.symm.pos
  have hIp_nn : 0 ≤ ∫ ω, Z ω ^ p ∂μ := integral_nonneg fun ω ↦ Real.rpow_nonneg (hZ_nn ω) _
  rcases eq_or_lt_of_le (measureReal_nonneg (μ := μ) (s := E)) with hE0 | hE_pos
  · rw [Measure.restrict_eq_zero.mpr (((ENNReal.toReal_eq_zero_iff _).1 hE0.symm).resolve_right
      (measure_ne_top μ E)), integral_zero_measure]; positivity
  · rcases eq_or_lt_of_le hIp_nn with hIp0 | hIp_pos
    · have hae := (integral_eq_zero_iff_of_nonneg_ae
        (ae_of_all _ fun ω ↦ Real.rpow_nonneg (hZ_nn ω) _) hZp_int).mp hIp0.symm
      rw [integral_congr_ae ((ae_restrict_of_ae hae).mono fun ω hω ↦
        (Real.rpow_eq_zero (hZ_nn ω) hp_pos.ne').mp hω), integral_zero]; positivity
    · set A : ℝ := (∫ ω, Z ω ^ p ∂μ) ^ (1 / p); set B : ℝ := (μ.real E) ^ (1 / q)
      have hA_pos : 0 < A := Real.rpow_pos_of_pos hIp_pos _
      have hB_pos : 0 < B := Real.rpow_pos_of_pos hE_pos _
      have hAp : A ^ p = ∫ ω, Z ω ^ p ∂μ := by
        dsimp only [A]; rw [one_div, Real.rpow_inv_rpow hIp_nn hp_pos.ne']
      have hBq : B ^ q = μ.real E := by
        dsimp only [B]; rw [one_div, Real.rpow_inv_rpow measureReal_nonneg hq_pos.ne']
      have hpt : ∀ ω ∈ E, Z ω ≤ (A * B / (p * A ^ p)) * Z ω ^ p + (A * B / (q * B ^ q)) := by
        intro ω _
        have hy := Real.young_inequality_of_nonneg
          (div_nonneg (hZ_nn ω) hA_pos.le) (div_nonneg zero_le_one hB_pos.le) hpq
        rw [Real.div_rpow (hZ_nn ω) hA_pos.le, Real.div_rpow zero_le_one hB_pos.le,
          Real.one_rpow] at hy
        have := mul_le_mul_of_nonneg_left hy (mul_pos hA_pos hB_pos).le
        have h1 : A * B * ((Z ω / A) * (1 / B)) = Z ω := by field_simp [hA_pos.ne', hB_pos.ne']
        have h2 : A * B * (Z ω ^ p / A ^ p / p + 1 / B ^ q / q) =
            (A * B / (p * A ^ p)) * Z ω ^ p + (A * B / (q * B ^ q)) := by ring
        linarith
      have h1 := integral_mono_of_nonneg (ae_of_all _ hZ_nn)
        (((hZp_int.const_mul (A * B / (p * A ^ p))).add
          (integrable_const (A * B / (q * B ^ q)))).integrableOn) ((ae_restrict_mem₀ hE).mono hpt)
      simp only [Pi.add_apply] at h1
      rw [integral_add ((hZp_int.const_mul _).integrableOn) integrableOn_const,
        integral_const_mul, setIntegral_const, smul_eq_mul, mul_comm (μ.real E)] at h1
      have h2 := setIntegral_le_integral (s := E) hZp_int
        (ae_of_all _ fun ω ↦ Real.rpow_nonneg (hZ_nn ω) _)
      have h3 : (A * B / (p * A ^ p)) * (∫ ω, Z ω ^ p ∂μ) +
          (A * B / (q * B ^ q)) * μ.real E = A * B := by
        rw [← hAp, ← hBq]
        have : A * B / (p * A ^ p) * A ^ p + A * B / (q * B ^ q) * B ^ q = A * B * (p⁻¹ + q⁻¹) := by
          field_simp [hp_pos.ne', hq_pos.ne',
            (Real.rpow_pos_of_pos hA_pos p).ne', (Real.rpow_pos_of_pos hB_pos q).ne']
        rw [this, hpq.inv_add_inv_eq_one, mul_one]
      have hcoeff_nn : 0 ≤ A * B / (p * A ^ p) := by positivity
      nlinarith

section ModelMeasurability

variable {ι : Type*} [Fintype ι] {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
  {P₀ : (n : ℕ) → Measure (Ω n)} {f : (n : ℕ) → Ω n → EuclideanSpace ℝ ι → ℝ}
  {π : EuclideanSpace ℝ ι → ℝ} {Θ : Set (EuclideanSpace ℝ ι)} {α : ℝ}

private noncomputable abbrev φDens (f : (n : ℕ) → Ω n → EuclideanSpace ℝ ι → ℝ)
    (π : EuclideanSpace ℝ ι → ℝ) (Θ : Set (EuclideanSpace ℝ ι)) (α : ℝ)
    (n : ℕ) (ω : Ω n) (θStar : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι → ℝ :=
  scaledPowerPosteriorDensity (f n ω) π Θ α n θStar

private noncomputable abbrev ψDens [DecidableEq ι] (α : ℝ) (n : ℕ)
    (θHat θStar : EuclideanSpace ℝ ι) (V : Matrix ι ι ℝ) : EuclideanSpace ℝ ι → ℝ :=
  scaledLimitingGaussianDensity α n θHat θStar V

private noncomputable abbrev postMom (f : (n : ℕ) → Ω n → EuclideanSpace ℝ ι → ℝ)
    (π : EuclideanSpace ℝ ι → ℝ) (Θ : Set (EuclideanSpace ℝ ι)) (α : ℝ)
    (n : ℕ) (θStar : EuclideanSpace ℝ ι) (m : ℝ) (ω : Ω n) : ℝ :=
  ∫ h, ‖h‖ ^ m * φDens f π Θ α n ω θStar h ∂volume

private noncomputable abbrev postTail (f : (n : ℕ) → Ω n → EuclideanSpace ℝ ι → ℝ)
    (π : EuclideanSpace ℝ ι → ℝ) (Θ : Set (EuclideanSpace ℝ ι)) (α : ℝ)
    (n : ℕ) (θStar : EuclideanSpace ℝ ι) (r : ℝ) (ω : Ω n) : ℝ :=
  ∫ h in {h : EuclideanSpace ℝ ι | r < ‖h‖}, φDens f π Θ α n ω θStar h ∂volume

private noncomputable abbrev postTailMom (f : (n : ℕ) → Ω n → EuclideanSpace ℝ ι → ℝ)
    (π : EuclideanSpace ℝ ι → ℝ) (Θ : Set (EuclideanSpace ℝ ι)) (α : ℝ)
    (n : ℕ) (θStar : EuclideanSpace ℝ ι) (r m : ℝ) (ω : Ω n) : ℝ :=
  ∫ h in {h : EuclideanSpace ℝ ι | r < ‖h‖}, ‖h‖ ^ m * φDens f π Θ α n ω θStar h ∂volume

private noncomputable abbrev momDiff [DecidableEq ι]
    (f : (n : ℕ) → Ω n → EuclideanSpace ℝ ι → ℝ) (π : EuclideanSpace ℝ ι → ℝ)
    (Θ : Set (EuclideanSpace ℝ ι)) (α : ℝ) (θHat : (n : ℕ) → Ω n → EuclideanSpace ℝ ι)
    (θStar : EuclideanSpace ℝ ι) (V : Matrix ι ι ℝ) (n : ℕ) (m : ℝ) (ω : Ω n) : ℝ :=
  ∫ h, ‖h‖ ^ m * |φDens f π Θ α n ω θStar h - ψDens α n (θHat n ω) θStar V h| ∂volume

private lemma postMom_nonneg (hReg : IsRegularStatisticalModel f π Θ α)
    (n : ℕ) (θStar : EuclideanSpace ℝ ι) (m : ℝ) (ω : Ω n) : 0 ≤ postMom f π Θ α n θStar m ω := by
  obtain ⟨_, _, _, hπ, _, hf, _, hZ⟩ := (isRegularStatisticalModel_def ..).mp hReg
  exact integral_nonneg fun h ↦ mul_nonneg (Real.rpow_nonneg (norm_nonneg h) _)
    (scaledPowerPosteriorDensity_nonneg n θStar (hf n ω) hπ (hZ n ω).le h)

private lemma postTail_nonneg (hReg : IsRegularStatisticalModel f π Θ α)
    (n : ℕ) (θStar : EuclideanSpace ℝ ι) (r : ℝ) (ω : Ω n) : 0 ≤ postTail f π Θ α n θStar r ω := by
  obtain ⟨_, _, _, hπ, _, hf, _, hZ⟩ := (isRegularStatisticalModel_def ..).mp hReg
  exact setIntegral_nonneg (isOpen_lt continuous_const continuous_norm).measurableSet fun h _ ↦
    scaledPowerPosteriorDensity_nonneg n θStar (hf n ω) hπ (hZ n ω).le h

private lemma momDiff_nonneg (h g : EuclideanSpace ℝ ι → ℝ) (m : ℝ) :
    0 ≤ ∫ x : EuclideanSpace ℝ ι, ‖x‖ ^ m * |h x - g x| ∂volume :=
  integral_nonneg fun x ↦ mul_nonneg (Real.rpow_nonneg (norm_nonneg x) _) (abs_nonneg _)

private lemma measurable_powerPosteriorNormConst
    (hReg : IsRegularStatisticalModel f π Θ α) (n : ℕ) :
    Measurable (fun ω ↦ powerPosteriorNormConst (f n ω) π Θ α) := by
  obtain ⟨_, hΘ, hπ_meas, _, hf_meas, _, _, _⟩ := (isRegularStatisticalModel_def ..).mp hReg
  simpa only [powerPosteriorNormConst_def, Function.uncurry_apply_pair, Pi.mul_apply,
    Function.comp_apply] using (StronglyMeasurable.integral_prod_right' (ν := volume.restrict Θ)
      (((hf_meas n).pow_const α).mul (hπ_meas.comp measurable_snd)).stronglyMeasurable).measurable

private lemma measurable_uncurry_scaledPowerPosteriorDensity
    (hReg : IsRegularStatisticalModel f π Θ α) (n : ℕ) (θStar : EuclideanSpace ℝ ι) :
    Measurable (Function.uncurry fun ω h ↦ φDens f π Θ α n ω θStar h) := by
  have hZ_meas := measurable_powerPosteriorNormConst hReg n
  obtain ⟨_, hΘ, hπ_meas, _, hf_meas, _, _, _⟩ := (isRegularStatisticalModel_def ..).mp hReg
  let g_quot : Ω n × EuclideanSpace ℝ ι → ℝ :=
    fun p ↦ f n p.1 p.2 ^ α * π p.2 / powerPosteriorNormConst (f n p.1) π Θ α
  have h_quot : Measurable g_quot :=
    (((hf_meas n).pow_const α).mul (hπ_meas.comp measurable_snd)).div (hZ_meas.comp measurable_fst)
  have h_eq : Function.uncurry (fun ω h ↦ φDens f π Θ α n ω θStar h) =
      fun p : Ω n × EuclideanSpace ℝ ι ↦ (n : ℝ) ^ (-(Fintype.card ι : ℝ) / 2) *
        (Set.univ ×ˢ Θ).indicator g_quot (p.1, θStar + (Real.sqrt n)⁻¹ • p.2) := by
    ext ⟨ω, h⟩; by_cases hh : θStar + (Real.sqrt n)⁻¹ • h ∈ Θ <;>
      simp [scaledPowerPosteriorDensity_def, powerPosteriorDensity_apply_of_mem,
        powerPosteriorDensity_apply_of_notMem, g_quot, hh]
  rw [h_eq]
  exact measurable_const.mul ((h_quot.indicator (MeasurableSet.univ.prod hΘ)).comp (by fun_prop))

/-- Measurability of `scaledPowerPosteriorDensity` under model regularity. -/
lemma measurable_scaledPowerPosteriorDensity (hReg : IsRegularStatisticalModel f π Θ α)
    (n : ℕ) (ω : Ω n) (θStar : EuclideanSpace ℝ ι) :
    Measurable (scaledPowerPosteriorDensity (f n ω) π Θ α n θStar) :=
  (measurable_uncurry_scaledPowerPosteriorDensity hReg n θStar).comp
    (measurable_const.prodMk measurable_id)

private lemma integrable_scaledPowerPosteriorDensity_of_pos
    (hReg : IsRegularStatisticalModel f π Θ α) {n : ℕ} (hn : 1 ≤ n) (ω : Ω n)
    (θStar : EuclideanSpace ℝ ι) : Integrable (φDens f π Θ α n ω θStar) volume := by
  obtain ⟨_, hΘ, _, _, _, _, hint, _⟩ := (isRegularStatisticalModel_def ..).mp hReg
  simpa only [scaledPowerPosteriorDensity_def, Function.comp_apply] using Integrable.const_mul
    (((integrable_powerPosteriorDensity hΘ (hint n ω)).comp_add_left θStar).comp_smul
      (inv_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne')) ((n : ℝ) ^ (-(Fintype.card ι : ℝ) / 2))

/-- Monotonicity of integrability for polynomial moments of `scaledPowerPosteriorDensity`. -/
lemma integrable_norm_rpow_mul_scaledPowerPosteriorDensity_of_le
    (hReg : IsRegularStatisticalModel f π Θ α) {n : ℕ} (hn : 1 ≤ n) (ω : Ω n)
    (θStar : EuclideanSpace ℝ ι) {m Mexp : ℝ} (hm : 0 ≤ m) (hmM : m ≤ Mexp)
    (hintM : Integrable (fun h ↦ ‖h‖ ^ Mexp *
      scaledPowerPosteriorDensity (f n ω) π Θ α n θStar h) volume) :
    Integrable (fun h ↦ ‖h‖ ^ m *
      scaledPowerPosteriorDensity (f n ω) π Θ α n θStar h) volume := by
  obtain ⟨_, _, _, hπ_nn, _, hf_nn, _, hZ_pos⟩ := (isRegularStatisticalModel_def ..).mp hReg
  refine ((integrable_scaledPowerPosteriorDensity_of_pos hReg hn ω θStar).add hintM).mono'
    ((continuous_norm.rpow_const fun _ ↦ Or.inr hm).measurable.mul
      (measurable_scaledPowerPosteriorDensity hReg n ω θStar)).aestronglyMeasurable
    (ae_of_all _ fun h ↦ ?_)
  rw [Pi.add_apply, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg h) _)
    (scaledPowerPosteriorDensity_nonneg n θStar (hf_nn n ω) hπ_nn (hZ_pos n ω).le h))]
  nlinarith [rpow_le_one_add_rpow (norm_nonneg h) hm hmM,
    scaledPowerPosteriorDensity_nonneg n θStar (hf_nn n ω) hπ_nn (hZ_pos n ω).le h]

private lemma powerPosterior_moment_le_one_add
    (hReg : IsRegularStatisticalModel f π Θ α) {n : ℕ} (hn : 1 ≤ n) (ω : Ω n)
    (θStar : EuclideanSpace ℝ ι) {m Mexp : ℝ} (hm : 0 ≤ m) (hmM : m ≤ Mexp)
    (hintM : Integrable (fun h ↦ ‖h‖ ^ Mexp * φDens f π Θ α n ω θStar h) volume) :
    postMom f π Θ α n θStar m ω ≤ 1 + postMom f π Θ α n θStar Mexp ω := by
  obtain ⟨_, hΘ, _, hπ_nn, _, hf_nn, _, hZ_pos⟩ := (isRegularStatisticalModel_def ..).mp hReg
  have hφ_nn := scaledPowerPosteriorDensity_nonneg n θStar (hf_nn n ω) hπ_nn (hZ_pos n ω).le
  have hdens := integrable_scaledPowerPosteriorDensity_of_pos hReg hn ω θStar
  have h1 := integral_mono_of_nonneg
    (ae_of_all _ fun h ↦ mul_nonneg (Real.rpow_nonneg (norm_nonneg h) _) (hφ_nn h))
    (hdens.add hintM) (ae_of_all _ fun h ↦ by
      simpa only [Pi.add_apply, add_mul, one_mul] using mul_le_mul_of_nonneg_right
        (rpow_le_one_add_rpow (norm_nonneg h) hm hmM) (hφ_nn h))
  simp only [Pi.add_apply] at h1
  rwa [integral_add hdens hintM,
    integral_scaledPowerPosteriorDensity_eq_one hn hΘ (hZ_pos n ω) θStar] at h1

private lemma powerPosteriorMoment_rpow_le_one_add
    (hReg : IsRegularStatisticalModel f π Θ α) {n : ℕ} (hn : 1 ≤ n) (ω : Ω n)
    (θStar : EuclideanSpace ℝ ι) {k₀ k : ℕ} (hk2 : k ≤ k₀) {p : ℝ} (hp : 1 < p)
    (hint_in : Integrable (fun h ↦ ‖h‖ ^ ((k₀ : ℝ) * p) * φDens f π Θ α n ω θStar h) volume) :
    (postMom f π Θ α n θStar (k : ℝ) ω) ^ p ≤ 1 + postMom f π Θ α n θStar ((k₀ : ℝ) * p) ω := by
  obtain ⟨_, hΘ, _, hπ_nn, _, hf_nn, _, hZ_pos⟩ := (isRegularStatisticalModel_def ..).mp hReg
  have hkp_le : (k : ℝ) * p ≤ (k₀ : ℝ) * p :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk2) (zero_lt_one.trans hp).le
  have hint_in_pow : Integrable (fun h ↦ (‖h‖ ^ (k : ℝ)) ^ p * φDens f π Θ α n ω θStar h) volume :=
    (integrable_norm_rpow_mul_scaledPowerPosteriorDensity_of_le hReg hn ω θStar
      (by positivity) hkp_le hint_in).congr
      (ae_of_all _ fun h ↦ by dsimp only; rw [← Real.rpow_mul (norm_nonneg h)])
  have hj := integral_rpow_le_of_integral_eq_one (fun h ↦ Real.rpow_nonneg (norm_nonneg h) _)
    (scaledPowerPosteriorDensity_nonneg n θStar (hf_nn n ω) hπ_nn (hZ_pos n ω).le)
    (integrable_scaledPowerPosteriorDensity_of_pos hReg hn ω θStar)
    (integral_scaledPowerPosteriorDensity_eq_one hn hΘ (hZ_pos n ω) θStar) hp hint_in_pow
  have hcongr : (∫ h, (‖h‖ ^ (k : ℝ)) ^ p * φDens f π Θ α n ω θStar h ∂volume) =
      ∫ h, ‖h‖ ^ ((k : ℝ) * p) * φDens f π Θ α n ω θStar h ∂volume :=
    integral_congr_ae (ae_of_all _ fun h ↦ by dsimp only; rw [← Real.rpow_mul (norm_nonneg h)])
  rw [hcongr] at hj
  exact hj.trans (powerPosterior_moment_le_one_add hReg hn ω θStar (by positivity) hkp_le hint_in)

private lemma measurable_setIntegral_postMom (hReg : IsRegularStatisticalModel f π Θ α)
    (n : ℕ) (θStar : EuclideanSpace ℝ ι) (S : Set (EuclideanSpace ℝ ι)) (m : ℝ) (hm : 0 ≤ m) :
    Measurable (fun ω ↦ ∫ h in S, ‖h‖ ^ m * φDens f π Θ α n ω θStar h ∂volume) :=
  (StronglyMeasurable.integral_prod_right' (ν := volume.restrict S)
    (((continuous_norm.rpow_const fun _ ↦ Or.inr hm).measurable.comp measurable_snd).mul
      (measurable_uncurry_scaledPowerPosteriorDensity hReg n θStar)).stronglyMeasurable).measurable

private lemma measurable_postMom (hReg : IsRegularStatisticalModel f π Θ α)
    (n : ℕ) (θStar : EuclideanSpace ℝ ι) (m : ℝ) (hm : 0 ≤ m) :
    Measurable (postMom f π Θ α n θStar m) := by
  simpa only [Measure.restrict_univ] using measurable_setIntegral_postMom hReg n θStar univ m hm

private lemma measurable_postTail (hReg : IsRegularStatisticalModel f π Θ α)
    (n : ℕ) (θStar : EuclideanSpace ℝ ι) (r : ℝ) : Measurable (postTail f π Θ α n θStar r) := by
  simpa only [Real.rpow_zero, one_mul] using
    measurable_setIntegral_postMom hReg n θStar {h | r < ‖h‖} 0 le_rfl

private lemma integrable_postMom_and_integral_le [∀ n, IsProbabilityMeasure (P₀ n)]
    (hReg : IsRegularStatisticalModel f π Θ α) {θStar : EuclideanSpace ℝ ι}
    {k₀ k : ℕ} {γ M : ℝ} (hγ : 0 < γ) (hk1 : 1 ≤ k) (hk2 : k ≤ k₀)
    (hint_in : ∀ n ω, Integrable (fun h ↦ ‖h‖ ^ ((k₀ : ℝ) * (1 + γ)) *
      φDens f π Θ α n ω θStar h) volume)
    (hint_out : ∀ n, Integrable (postMom f π Θ α n θStar ((k₀ : ℝ) * (1 + γ))) (P₀ n))
    (hbound : ∀ n, ∫ ω, postMom f π Θ α n θStar ((k₀ : ℝ) * (1 + γ)) ω ∂(P₀ n) ≤ M)
    {n : ℕ} (hn : 1 ≤ n) :
    Integrable (postMom f π Θ α n θStar (k : ℝ)) (P₀ n) ∧
      ∫ ω, postMom f π Θ α n θStar (k : ℝ) ω ∂(P₀ n) ≤ 1 + M := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  have hk_le : (k : ℝ) ≤ (k₀ : ℝ) * (1 + γ) :=
    le_trans (Nat.cast_le.mpr hk2) (le_mul_of_one_le_right (Nat.cast_nonneg k₀) (by linarith))
  have hMom_nn := postMom_nonneg hReg n θStar (k : ℝ)
  have hpt := fun ω ↦ powerPosterior_moment_le_one_add hReg hn ω θStar hk_pos.le hk_le (hint_in n ω)
  have hint : Integrable (postMom f π Θ α n θStar (k : ℝ)) (P₀ n) :=
    ((integrable_const (1 : ℝ)).add (hint_out n)).mono'
      (measurable_postMom hReg n θStar (k : ℝ) hk_pos.le).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by
        rw [Pi.add_apply, Real.norm_eq_abs, abs_of_nonneg (hMom_nn ω)]; exact hpt ω)
  refine ⟨hint, ?_⟩
  have h1 := integral_mono_of_nonneg (ae_of_all _ hMom_nn)
    ((integrable_const (1 : ℝ)).add (hint_out n)) (ae_of_all _ hpt)
  simp only [Pi.add_apply] at h1
  rw [integral_add (integrable_const (1 : ℝ)) (hint_out n), integral_const] at h1
  simp only [smul_eq_mul, probReal_univ, one_mul] at h1; linarith [hbound n]

/-- Integrability of `‖h‖ ^ m * scaledLimitingGaussianDensity α n θHat θStar V h` for `m ≥ 0`. -/
lemma integrable_norm_rpow_mul_scaledLimitingGaussianDensity
    [DecidableEq ι] {α : ℝ} (hα : 0 < α) (n : ℕ) (θHat θStar : EuclideanSpace ℝ ι)
    {V : Matrix ι ι ℝ} (hV : V.PosDef) {m : ℝ} (hm : 0 ≤ m) :
    Integrable (fun h ↦ ‖h‖ ^ m * scaledLimitingGaussianDensity α n θHat θStar V h) volume := by
  have hCov : (α⁻¹ • V⁻¹).PosDef := hV.inv.smul (inv_pos.mpr hα)
  have h1 := integrable_norm_rpow_multivariateGaussian
    (Real.sqrt (n : ℝ) • (θHat - θStar)) hCov.posSemidef hm
  rw [multivariateGaussian_eq_withDensity hCov _,
    integrable_withDensity_iff (measurable_multivariateGaussianPDF _ _)
      (ae_of_all _ fun h ↦ multivariateGaussianPDF_lt_top _ _ h)] at h1
  exact h1.congr (ae_of_all _ fun h ↦ by
    simp [scaledLimitingGaussianDensity_def, toReal_multivariateGaussianPDF])

private lemma integrable_scaledLimitingGaussianDensity
    [DecidableEq ι] {α : ℝ} (hα : 0 < α) (n : ℕ) (θHat θStar : EuclideanSpace ℝ ι)
    {V : Matrix ι ι ℝ} (hV : V.PosDef) : Integrable (ψDens α n θHat θStar V) volume := by
  simpa using integrable_norm_rpow_mul_scaledLimitingGaussianDensity hα n θHat θStar hV le_rfl

private lemma measurable_uncurry_scaledLimitingGaussianDensity
    [DecidableEq ι] (α : ℝ) (n : ℕ) {θHat : Ω n → EuclideanSpace ℝ ι}
    (hθHat : Measurable θHat) (θStar : EuclideanSpace ℝ ι) (V : Matrix ι ι ℝ) :
    Measurable (Function.uncurry fun ω h ↦ ψDens α n (θHat ω) θStar V h) := by
  have h_unfold : Function.uncurry (fun ω h ↦ ψDens α n (θHat ω) θStar V h) =
      fun p : Ω n × EuclideanSpace ℝ ι ↦
        (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * (α⁻¹ • V⁻¹).det ^ (-(1 : ℝ) / 2) *
          Real.exp (-⟪p.2 - Real.sqrt n • (θHat p.1 - θStar),
            (α⁻¹ • V⁻¹)⁻¹.toEuclideanLin (p.2 - Real.sqrt n • (θHat p.1 - θStar))⟫ / 2) := by
    ext ⟨ω, h⟩; dsimp only [ψDens]
    rw [Function.uncurry_apply_pair, scaledLimitingGaussianDensity_def,
      multivariateGaussianPDFReal_def]
  rw [h_unfold]
  have _ : Continuous ((α⁻¹ • V⁻¹)⁻¹.toEuclideanLin) := LinearMap.continuous_of_finiteDimensional _
  have h_inn : Measurable (fun p : Ω n × EuclideanSpace ℝ ι ↦
      ⟪p.2 - Real.sqrt n • (θHat p.1 - θStar),
        (α⁻¹ • V⁻¹)⁻¹.toEuclideanLin (p.2 - Real.sqrt n • (θHat p.1 - θStar))⟫) := by fun_prop
  exact measurable_const.mul (Real.measurable_exp.comp ((h_inn.neg).div_const 2))

/-- Integrability of the weighted density difference `‖h‖ ^ m * |π_{n,α}^{LAN}(h) - φ_n(h)|`. -/
lemma integrable_norm_rpow_mul_abs_sub_densities
    [DecidableEq ι] (hReg : IsRegularStatisticalModel f π Θ α) (n : ℕ) (ω : Ω n)
    (θHat θStar : EuclideanSpace ℝ ι) {V : Matrix ι ι ℝ} (hV : V.PosDef) {m : ℝ} (hm : 0 ≤ m)
    (hint_φ : Integrable (fun h ↦ ‖h‖ ^ m *
      scaledPowerPosteriorDensity (f n ω) π Θ α n θStar h) volume) :
    Integrable (fun h ↦ ‖h‖ ^ m *
      |scaledPowerPosteriorDensity (f n ω) π Θ α n θStar h -
        scaledLimitingGaussianDensity α n θHat θStar V h|) volume := by
  obtain ⟨hα, _, _, hπ_nn, _, hf_nn, _, hZ_pos⟩ := (isRegularStatisticalModel_def ..).mp hReg
  have hint_ψ := integrable_norm_rpow_mul_scaledLimitingGaussianDensity hα n θHat θStar hV hm
  have hmeas : Measurable (fun h : EuclideanSpace ℝ ι ↦ ‖h‖ ^ m *
      |scaledPowerPosteriorDensity (f n ω) π Θ α n θStar h -
        scaledLimitingGaussianDensity α n θHat θStar V h|) :=
    Measurable.mul (continuous_norm.rpow_const fun _ ↦ Or.inr hm).measurable
      ((measurable_scaledPowerPosteriorDensity hReg n ω θStar).sub
        (measurable_scaledLimitingGaussianDensity α n θHat θStar V)).norm
  refine (hint_φ.add hint_ψ).mono' hmeas.aestronglyMeasurable (ae_of_all _ fun h ↦ ?_)
  have hφ_nn := scaledPowerPosteriorDensity_nonneg n θStar (hf_nn n ω) hπ_nn (hZ_pos n ω).le h
  have hψ_nn := scaledLimitingGaussianDensity_nonneg α n θHat θStar V h
  rw [Pi.add_apply, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg h) _) (abs_nonneg _))]
  have habs : |scaledPowerPosteriorDensity (f n ω) π Θ α n θStar h -
      scaledLimitingGaussianDensity α n θHat θStar V h| ≤
      scaledPowerPosteriorDensity (f n ω) π Θ α n θStar h +
        scaledLimitingGaussianDensity α n θHat θStar V h :=
    (abs_sub _ _).trans_eq (by rw [abs_of_nonneg hφ_nn, abs_of_nonneg hψ_nn])
  nlinarith [Real.rpow_nonneg (norm_nonneg h) m]

private lemma aemeasurable_momDiff [DecidableEq ι] (hReg : IsRegularStatisticalModel f π Θ α)
    (n : ℕ) {θHat : (n : ℕ) → Ω n → EuclideanSpace ℝ ι} (hθHat : AEMeasurable (θHat n) (P₀ n))
    (θStar : EuclideanSpace ℝ ι) (V : Matrix ι ι ℝ) (m : ℝ) (hm : 0 ≤ m) :
    AEMeasurable (momDiff f π Θ α θHat θStar V n m) (P₀ n) := by
  let θHat' := hθHat.mk (θHat n)
  have hm_j : Measurable (fun p : Ω n × EuclideanSpace ℝ ι ↦
      ‖p.2‖ ^ m * |φDens f π Θ α n p.1 θStar p.2 - ψDens α n (θHat' p.1) θStar V p.2|) :=
    ((continuous_norm.rpow_const fun _ ↦ Or.inr hm).measurable.comp measurable_snd).mul
      ((measurable_uncurry_scaledPowerPosteriorDensity hReg n θStar).sub
        (measurable_uncurry_scaledLimitingGaussianDensity α n hθHat.measurable_mk θStar V)).norm
  have hm_int : Measurable (fun ω ↦ ∫ h, ‖h‖ ^ m *
      |φDens f π Θ α n ω θStar h - ψDens α n (θHat' ω) θStar V h| ∂volume) :=
    (StronglyMeasurable.integral_prod_right' (ν := volume) hm_j.stronglyMeasurable).measurable
  refine hm_int.aestronglyMeasurable.aemeasurable.congr
    (hθHat.ae_eq_mk.symm.mono fun ω hω ↦ ?_)
  dsimp only [momDiff, θHat'] at hω ⊢; rw [hω]

private lemma integrable_mismatch_prod [∀ n, IsProbabilityMeasure (P₀ n)]
    (hReg : IsRegularStatisticalModel f π Θ α) (n : ℕ) (θStar : EuclideanSpace ℝ ι)
    {k : ℕ} (hk1 : 1 ≤ k) (r M_ψ δ₁ : ℝ) (hM_ψ : 0 ≤ M_ψ) (hδ₁ : 0 ≤ δ₁)
    (hint_Mom : Integrable (postMom f π Θ α n θStar (k : ℝ)) (P₀ n)) :
    Integrable (fun ω ↦ min 1 (2 * δ₁ + 2 * postTail f π Θ α n θStar r ω) *
      (M_ψ + postMom f π Θ α n θStar (k : ℝ) ω)) (P₀ n) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  have hmeas_mm : Measurable (fun ω ↦ min 1 (2 * δ₁ + 2 * postTail f π Θ α n θStar r ω) *
      (M_ψ + postMom f π Θ α n θStar (k : ℝ) ω)) :=
    (measurable_const.min (measurable_const.add
      (measurable_const.mul (measurable_postTail hReg n θStar r)))).mul
      (measurable_const.add (measurable_postMom hReg n θStar (k : ℝ) hk_pos.le))
  refine ((integrable_const M_ψ).add hint_Mom).mono' hmeas_mm.aestronglyMeasurable
    (ae_of_all _ fun ω ↦ ?_)
  have hnn1 : 0 ≤ min 1 (2 * δ₁ + 2 * postTail f π Θ α n θStar r ω) :=
    le_min zero_le_one (by linarith [postTail_nonneg hReg n θStar r ω])
  have hnn2 := add_nonneg hM_ψ (postMom_nonneg hReg n θStar (k : ℝ) ω)
  rw [Pi.add_apply, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hnn1 hnn2)]
  exact mul_le_of_le_one_left hnn2 (min_le_left _ _)

private lemma integral_mismatch_term_le [∀ n, IsProbabilityMeasure (P₀ n)]
    (hReg : IsRegularStatisticalModel f π Θ α) {θStar : EuclideanSpace ℝ ι}
    {k₀ k : ℕ} {γ M : ℝ} (hγ : 0 < γ) (hM_nn : 0 ≤ M) (hk1 : 1 ≤ k) (hk2 : k ≤ k₀)
    (hint_in : ∀ n ω, Integrable (fun h ↦ ‖h‖ ^ ((k₀ : ℝ) * (1 + γ)) *
      φDens f π Θ α n ω θStar h) volume)
    (hint_out : ∀ n, Integrable (postMom f π Θ α n θStar ((k₀ : ℝ) * (1 + γ))) (P₀ n))
    (hbound : ∀ n, ∫ ω, postMom f π Θ α n θStar ((k₀ : ℝ) * (1 + γ)) ω ∂(P₀ n) ≤ M)
    {n : ℕ} (hn : 1 ≤ n) {r M_ψ δ₁ δ₃ : ℝ} (hM_ψ : 0 ≤ M_ψ) (hδ₁ : 0 ≤ δ₁) (hδ₃ : 0 < δ₃) :
    ∫ ω, min 1 (2 * δ₁ + 2 * postTail f π Θ α n θStar r ω) *
      (M_ψ + postMom f π Θ α n θStar (k : ℝ) ω) ∂(P₀ n) ≤
    2 * (δ₁ + δ₃) * (M_ψ + (2 : ℝ) ^ (1 + γ) * ((M_ψ + 1) ^ (1 + γ) + 1 + M)) +
      ((2 : ℝ) ^ (1 + γ) * ((M_ψ + 1) ^ (1 + γ) + 1 + M)) ^ (1 / (1 + γ)) *
        ((∫ ω, postTail f π Θ α n θStar r ω ∂(P₀ n)) / δ₃) ^ (γ / (1 + γ)) := by
  obtain ⟨_, hΘ, _, hπ_nn, _, hf_nn, _, hZ_pos⟩ := (isRegularStatisticalModel_def ..).mp hReg
  let p : ℝ := 1 + γ; let q : ℝ := (1 + γ) / γ
  have hpq : p.HolderConjugate q := holderConjugate_one_add hγ
  have hp : 1 < p := by dsimp only [p]; linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  let B_mm : ℝ := (2 : ℝ) ^ p * ((M_ψ + 1) ^ p + 1 + M)
  have hB_mm_nn : 0 ≤ B_mm := by positivity
  let Mom_φ := postMom f π Θ α n θStar (k : ℝ); let Tail_φ0 := postTail f π Θ α n θStar r
  have hMom_nn := postMom_nonneg hReg n θStar (k : ℝ)
  have hTail_nn := postTail_nonneg hReg n θStar r
  obtain ⟨hint_Mom, _⟩ :=
    integrable_postMom_and_integral_le hReg hγ hk1 hk2 hint_in hint_out hbound hn
  have hpow_pt : ∀ ω, (M_ψ + Mom_φ ω) ^ p ≤ (2 : ℝ) ^ p *
      ((M_ψ + 1) ^ p + 1 + postMom f π Θ α n θStar ((k₀ : ℝ) * p) ω) := fun ω ↦ by
    have h1 := add_rpow_le_two_rpow hM_ψ (hMom_nn ω) (p := p) (zero_lt_one.trans hp).le
    have h2 : M_ψ ^ p ≤ (M_ψ + 1) ^ p := Real.rpow_le_rpow hM_ψ (by linarith) (by linarith)
    have h3 := powerPosteriorMoment_rpow_le_one_add hReg hn ω θStar hk2 hp (hint_in n ω)
    dsimp only [Mom_φ]; exact h1.trans (mul_le_mul_of_nonneg_left (by linarith [add_le_add h2 h3])
      (Real.rpow_nonneg (by norm_num) _))
  have hdom_pow :=
    (((integrable_const ((M_ψ + 1) ^ p + 1)).add (hint_out n)).const_mul ((2 : ℝ) ^ p))
  have hint_pow : Integrable (fun ω ↦ (M_ψ + Mom_φ ω) ^ p) (P₀ n) :=
    hdom_pow.mono' ((Measurable.pow_const (measurable_const.add
      (measurable_postMom hReg n θStar (k : ℝ) hk_pos.le)) p).aestronglyMeasurable)
      (ae_of_all _ fun ω ↦ by
        rw [Pi.add_apply, Real.norm_eq_abs,
          abs_of_nonneg (Real.rpow_nonneg (add_nonneg hM_ψ (hMom_nn ω)) _)]; exact hpow_pt ω)
  have hpow_int_le : ∫ ω, (M_ψ + Mom_φ ω) ^ p ∂(P₀ n) ≤ B_mm := by
    have h1 := integral_mono_of_nonneg
      (ae_of_all _ fun ω ↦ Real.rpow_nonneg (add_nonneg hM_ψ (hMom_nn ω)) _)
      hdom_pow (ae_of_all _ hpow_pt)
    simp only [Pi.add_apply] at h1
    rw [integral_const_mul, integral_add (integrable_const _) (hint_out n), integral_const] at h1
    simp only [smul_eq_mul, probReal_univ, one_mul] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (by linarith [hbound n])
      (Real.rpow_nonneg (by norm_num) _))
  have hint_mm := integrable_mismatch_prod hReg n θStar hk1 r M_ψ δ₁ hM_ψ hδ₁ hint_Mom
  let S_low := {ω : Ω n | Tail_φ0 ω ≤ δ₃}
  have hS_low_meas : MeasurableSet S_low :=
    measurableSet_le (measurable_postTail hReg n θStar r) measurable_const
  have h_low : ∫ ω in S_low, min 1 (2 * δ₁ + 2 * Tail_φ0 ω) * (M_ψ + Mom_φ ω) ∂(P₀ n) ≤
      2 * (δ₁ + δ₃) * (M_ψ + B_mm) := by
    have hB_ge : 1 + M ≤ B_mm := by
      have h2p : (1 : ℝ) ≤ (2 : ℝ) ^ p := Real.one_le_rpow (by norm_num) (by linarith)
      have h0 : 0 ≤ (M_ψ + 1) ^ p := Real.rpow_nonneg (by linarith) _
      dsimp only [B_mm]; nlinarith
    have h1 := setIntegral_mono_on hint_mm.integrableOn
      (((integrable_const M_ψ).add hint_Mom).const_mul (2 * (δ₁ + δ₃))).integrableOn hS_low_meas
      fun ω hω ↦ by
        rw [mem_ofPred_eq] at hω; simp only [Pi.add_apply]
        exact mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (by linarith))
          (add_nonneg hM_ψ (hMom_nn ω))
    have h2 := setIntegral_le_integral (s := S_low) ((integrable_const M_ψ).add hint_Mom)
      (ae_of_all _ fun ω ↦ add_nonneg hM_ψ (hMom_nn ω))
    simp only [Pi.add_apply] at h1 h2
    have h_int_rhs : ∫ ω, (M_ψ + Mom_φ ω) ∂(P₀ n) = M_ψ + ∫ ω, Mom_φ ω ∂(P₀ n) := by
      rw [integral_add (integrable_const M_ψ) hint_Mom, integral_const,
        smul_eq_mul, probReal_univ, one_mul]
    have h_int_lhs : ∫ ω in S_low, 2 * (δ₁ + δ₃) * (M_ψ + Mom_φ ω) ∂(P₀ n) =
        2 * (δ₁ + δ₃) * ∫ ω in S_low, (M_ψ + Mom_φ ω) ∂(P₀ n) :=
      integral_const_mul _ _
    dsimp only [Mom_φ] at h_int_rhs h_int_lhs
    rw [h_int_lhs] at h1
    rw [h_int_rhs] at h2
    exact h1.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  have h_high : ∫ ω in S_lowᶜ, min 1 (2 * δ₁ + 2 * Tail_φ0 ω) * (M_ψ + Mom_φ ω) ∂(P₀ n) ≤
      B_mm ^ (1 / (1 + γ)) * ((∫ ω, Tail_φ0 ω ∂(P₀ n)) / δ₃) ^ (γ / (1 + γ)) := by
    have h_step1 := setIntegral_mono_on hint_mm.integrableOn
      ((integrable_const M_ψ).add hint_Mom).integrableOn hS_low_meas.compl fun ω _ ↦
      mul_le_of_le_one_left (add_nonneg hM_ψ (hMom_nn ω)) (min_le_left _ _)
    have h_holder := setIntegral_le_rpow_mul_measureReal_rpow
      (μ := P₀ n) (Z := fun ω ↦ M_ψ + Mom_φ ω) (fun ω ↦ add_nonneg hM_ψ (hMom_nn ω))
      hpq hint_pow hS_low_meas.compl.nullMeasurableSet
    have hint_Tail : Integrable Tail_φ0 (P₀ n) :=
      (integrable_const (1 : ℝ)).mono'
        (measurable_postTail hReg n θStar r).aestronglyMeasurable (ae_of_all _ fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (hTail_nn ω)]
          exact (setIntegral_le_integral
            (integrable_scaledPowerPosteriorDensity_of_pos hReg hn ω θStar)
            (ae_of_all _ fun h ↦ scaledPowerPosteriorDensity_nonneg n θStar (hf_nn n ω) hπ_nn
              (hZ_pos n ω).le h)).trans_eq
            (integral_scaledPowerPosteriorDensity_eq_one hn hΘ (hZ_pos n ω) θStar))
    have h_markov : (P₀ n).real S_lowᶜ ≤ (∫ ω, Tail_φ0 ω ∂(P₀ n)) / δ₃ := by
      have hm := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hTail_nn) hint_Tail δ₃
      have hSc : S_lowᶜ = {ω : Ω n | δ₃ < Tail_φ0 ω} := by ext ω; simp [S_low]
      rw [le_div_iff₀ hδ₃, hSc, mul_comm]
      exact (mul_le_mul_of_nonneg_left (measureReal_mono (Set.ofPred_subset_ofPred.mpr
        fun ω hω ↦ le_of_lt hω)) hδ₃.le).trans hm
    have hq_eq : 1 / q = γ / (1 + γ) := by dsimp only [q]; field_simp [hγ.ne']
    refine h_step1.trans (h_holder.trans ?_); rw [hq_eq]
    exact mul_le_mul (Real.rpow_le_rpow (integral_nonneg fun ω ↦ Real.rpow_nonneg
      (add_nonneg hM_ψ (hMom_nn ω)) _) hpow_int_le (by positivity))
      (Real.rpow_le_rpow measureReal_nonneg h_markov (by positivity))
      (Real.rpow_nonneg measureReal_nonneg _) (Real.rpow_nonneg hB_mm_nn _)
  rw [← integral_add_compl hS_low_meas hint_mm]; exact add_le_add h_low h_high

end ModelMeasurability

end Helpers

/-! ### 2. Theorem 1: Moment Convergence in Probability -/

section MomentConvergence

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]

/-- **Tensor-norm moment bound (Eqs. 7–9)**:
$\int \|h^{\otimes k}\|_1 |\pi_{n,\alpha}^{LAN}(h) - \phi_n(h)|\,dh \le
p^{k/2} \int \|h\|_2^k |\pi_{n,\alpha}^{LAN}(h) - \phi_n(h)|\,dh$. -/
theorem integral_tensorOneNorm_mul_abs_sub_le
    {f : (n : ℕ) → Ω n → EuclideanSpace ℝ ι → ℝ}
    {π : EuclideanSpace ℝ ι → ℝ} {Θ : Set (EuclideanSpace ℝ ι)} {α : ℝ}
    (hReg : IsRegularStatisticalModel f π Θ α)
    (n : ℕ) (ω : Ω n) (θHat θStar : EuclideanSpace ℝ ι)
    {V : Matrix ι ι ℝ} (hV : V.PosDef) (k : ℕ)
    (hint : Integrable (fun h ↦ ‖h‖ ^ (k : ℝ) *
      scaledPowerPosteriorDensity (f n ω) π Θ α n θStar h) volume) :
    ∫ h, tensorOneNorm k h *
      |scaledPowerPosteriorDensity (f n ω) π Θ α n θStar h -
        scaledLimitingGaussianDensity α n θHat θStar V h| ∂volume ≤
    (Fintype.card ι : ℝ) ^ ((k : ℝ) / 2) *
      ∫ h, ‖h‖ ^ (k : ℝ) *
        |scaledPowerPosteriorDensity (f n ω) π Θ α n θStar h -
          scaledLimitingGaussianDensity α n θHat θStar V h| ∂volume := by
  have hdom := (integrable_norm_rpow_mul_abs_sub_densities hReg n ω θHat θStar hV
    (Nat.cast_nonneg k) hint).const_mul ((Fintype.card ι : ℝ) ^ ((k : ℝ) / 2))
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg
    (ae_of_all _ fun h ↦ mul_nonneg (tensorOneNorm_nonneg k h) (abs_nonneg _)) hdom
    (ae_of_all _ fun h ↦ ?_)
  have htn := tensorOneNorm_le_card_rpow_mul_norm_pow k h; rw [← Real.rpow_natCast] at htn
  nlinarith [abs_nonneg (φDens f π Θ α n ω θStar h - ψDens α n θHat θStar V h)]

private lemma integrableOn_momDiff {P₀ : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsFiniteMeasure (P₀ n)] {f : (n : ℕ) → Ω n → EuclideanSpace ℝ ι → ℝ}
    {π : EuclideanSpace ℝ ι → ℝ} {Θ : Set (EuclideanSpace ℝ ι)} {α : ℝ}
    {θHat : (n : ℕ) → Ω n → EuclideanSpace ℝ ι} {θStar : EuclideanSpace ℝ ι}
    {V : Matrix ι ι ℝ} {k : ℕ} {C γu : ℝ} (hReg : IsRegularStatisticalModel f π Θ α)
    (hθHat : ∀ n, AEMeasurable (θHat n) (P₀ n)) (hk1 : 1 ≤ k) (hγu : 0 < γu) (n : ℕ)
    (hint_u : IntegrableOn (fun ω ↦ (momDiff f π Θ α θHat θStar V n (k : ℝ) ω) ^ (1 + γu))
      {ω | ‖Real.sqrt n • (θHat n ω - θStar)‖ ≤ C} (P₀ n)) :
    IntegrableOn (momDiff f π Θ α θHat θStar V n (k : ℝ))
      {ω | ‖Real.sqrt n • (θHat n ω - θStar)‖ ≤ C} (P₀ n) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  refine (IntegrableOn.add (integrableOn_const (C := (1 : ℝ)) (hs := measure_ne_top (P₀ n) _))
    hint_u).mono'
    ((aemeasurable_momDiff hReg n (hθHat n) θStar V (k : ℝ) hk_pos.le).aestronglyMeasurable
      |>.restrict) (ae_of_all _ fun ω ↦ ?_)
  have hY_nn : 0 ≤ momDiff f π Θ α θHat θStar V n (k : ℝ) ω := momDiff_nonneg _ _ _
  rw [Pi.add_apply, Real.norm_eq_abs, abs_of_nonneg hY_nn]
  simpa only [Real.rpow_one] using
    rpow_le_one_add_rpow hY_nn zero_le_one (by linarith : (1 : ℝ) ≤ 1 + γu)

/-- **Uniform $(1+\gamma)$-th moment bound (Section V-A)**: under `IsRegularStatisticalModel` and
`AssumptionA3` with $1 \le k \le k_0$, on $\{\omega \mid \|\sqrt{n}(\hat{\theta}^{ML}_n(\omega) -
\theta^*)\|_2 \le C\}$, the integral $\int_{\{\|\Delta_n\|_2 \le C\}} (\int \|h\|_2^k
|\pi_{n,\alpha}^{LAN}(h) - \phi_n(h)|\,dh)^{1+\gamma}\,dP_{0,n}$ is uniformly bounded in $n$ by a
finite constant. -/
theorem uniform_rpow_moment_bound
    {P₀ : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P₀ n)]
    {f : (n : ℕ) → Ω n → EuclideanSpace ℝ ι → ℝ}
    {π : EuclideanSpace ℝ ι → ℝ} {Θ : Set (EuclideanSpace ℝ ι)} {α : ℝ}
    {θHat : (n : ℕ) → Ω n → EuclideanSpace ℝ ι}
    {θStar : EuclideanSpace ℝ ι} {V : Matrix ι ι ℝ} {k₀ k : ℕ} {C : ℝ}
    (hReg : IsRegularStatisticalModel f π Θ α)
    (hV : V.PosDef)
    (hθHat : ∀ n, AEMeasurable (θHat n) (P₀ n))
    (hA3 : AssumptionA3 P₀ f π Θ α θStar k₀)
    (hk1 : 1 ≤ k) (hk2 : k ≤ k₀) (hC : 0 ≤ C) :
    ∃ γ : ℝ, 0 < γ ∧ ∃ B : ℝ, 0 ≤ B ∧
      (∀ n, IntegrableOn
        (fun ω ↦ (∫ h, ‖h‖ ^ (k : ℝ) *
          |scaledPowerPosteriorDensity (f n ω) π Θ α n θStar h -
            scaledLimitingGaussianDensity α n (θHat n ω) θStar V h| ∂volume) ^ (1 + γ))
        {ω | ‖Real.sqrt n • (θHat n ω - θStar)‖ ≤ C} (P₀ n)) ∧
      (∀ n, ∫ ω in {ω | ‖Real.sqrt n • (θHat n ω - θStar)‖ ≤ C},
        (∫ h, ‖h‖ ^ (k : ℝ) *
          |scaledPowerPosteriorDensity (f n ω) π Θ α n θStar h -
            scaledLimitingGaussianDensity α n (θHat n ω) θStar V h| ∂volume) ^ (1 + γ)
        ∂(P₀ n) ≤ B) := by
  obtain ⟨hα, _, _, hπ_nn, _, hf_nn, _, hZ_pos⟩ := (isRegularStatisticalModel_def ..).mp hReg
  obtain ⟨γ, hγ, M, hM_nn, hint_in, hint_out, hbound⟩ := (assumptionA3_def ..).mp hA3
  let p : ℝ := 1 + γ; have hp : 1 < p := by dsimp only [p]; linarith
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  let M_gauss : ℝ := (2 : ℝ) ^ ((k : ℝ) * p) * (C ^ ((k : ℝ) * p) +
    ∫ z, ‖z‖ ^ ((k : ℝ) * p) ∂multivariateGaussian (0 : EuclideanSpace ℝ ι) (α⁻¹ • V⁻¹))
  have hM_gauss_nn : 0 ≤ M_gauss := mul_nonneg (Real.rpow_nonneg (by norm_num) _)
    (add_nonneg (Real.rpow_nonneg hC _)
      (integral_nonneg fun z ↦ Real.rpow_nonneg (norm_nonneg z) _))
  let B : ℝ := max ((2 : ℝ) ^ p * (1 + M + M_gauss))
    (∫ ω in {ω | ‖Real.sqrt (0 : ℕ) • (θHat 0 ω - θStar)‖ ≤ C},
      (momDiff f π Θ α θHat θStar V 0 (k : ℝ) ω) ^ p ∂(P₀ 0))
  have hB_nn : 0 ≤ B :=
    le_max_of_le_left (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (by linarith))
  have h_pt_n : ∀ (n : ℕ) (hn : 1 ≤ n) (ω : Ω n), ‖Real.sqrt n • (θHat n ω - θStar)‖ ≤ C →
      (momDiff f π Θ α θHat θStar V n (k : ℝ) ω) ^ p ≤
        (2 : ℝ) ^ p * (1 + postMom f π Θ α n θStar ((k₀ : ℝ) * p) ω + M_gauss) := by
    intro n hn ω hΔ
    have hφ_nn := scaledPowerPosteriorDensity_nonneg n θStar (hf_nn n ω) hπ_nn (hZ_pos n ω).le
    have hψ_nn := scaledLimitingGaussianDensity_nonneg α n (θHat n ω) θStar V
    have hint_φ_k := integrable_norm_rpow_mul_scaledPowerPosteriorDensity_of_le hReg hn ω θStar
      hk_pos.le (le_trans (Nat.cast_le.mpr hk2)
        (le_mul_of_one_le_right (Nat.cast_nonneg k₀) hp.le)) (hint_in n ω)
    have hint_ψ_kp := integrable_norm_rpow_mul_scaledLimitingGaussianDensity hα n (θHat n ω) θStar
      hV (by positivity : 0 ≤ (k : ℝ) * p)
    have hint_ψ_k := integrable_norm_rpow_mul_scaledLimitingGaussianDensity hα n (θHat n ω) θStar
      hV hk_pos.le
    have h_tri : momDiff f π Θ α θHat θStar V n (k : ℝ) ω ≤
        postMom f π Θ α n θStar (k : ℝ) ω +
          ∫ h, ‖h‖ ^ (k : ℝ) * ψDens α n (θHat n ω) θStar V h ∂volume := by
      rw [← integral_add hint_φ_k hint_ψ_k]
      refine integral_mono_of_nonneg
        (ae_of_all _ fun h ↦ mul_nonneg (Real.rpow_nonneg (norm_nonneg h) _) (abs_nonneg _))
        (hint_φ_k.add hint_ψ_k) (ae_of_all _ fun h ↦ ?_)
      have habs : |φDens f π Θ α n ω θStar h - ψDens α n (θHat n ω) θStar V h| ≤
          φDens f π Θ α n ω θStar h + ψDens α n (θHat n ω) θStar V h :=
        (abs_sub _ _).trans_eq (by rw [abs_of_nonneg (hφ_nn h), abs_of_nonneg (hψ_nn h)])
      nlinarith [Real.rpow_nonneg (norm_nonneg h) (k : ℝ)]
    have h_jensen_φ := powerPosteriorMoment_rpow_le_one_add hReg hn ω θStar hk2 hp (hint_in n ω)
    have h_jensen_ψ : (∫ h, ‖h‖ ^ (k : ℝ) * ψDens α n (θHat n ω) θStar V h ∂volume) ^ p ≤
        M_gauss := by
      have hcongr : (∫ h, (‖h‖ ^ (k : ℝ)) ^ p * ψDens α n (θHat n ω) θStar V h ∂volume) =
          ∫ h, ‖h‖ ^ ((k : ℝ) * p) * ψDens α n (θHat n ω) θStar V h ∂volume :=
        integral_congr_ae (ae_of_all _ fun h ↦ by dsimp only; rw [← Real.rpow_mul (norm_nonneg h)])
      have h1 := integral_rpow_le_of_integral_eq_one
        (fun h ↦ Real.rpow_nonneg (norm_nonneg h) _) hψ_nn
        (integrable_scaledLimitingGaussianDensity hα n (θHat n ω) θStar hV)
        (integral_scaledLimitingGaussianDensity_eq_one hα n (θHat n ω) θStar hV) hp
        (hint_ψ_kp.congr (ae_of_all _ fun h ↦ by dsimp only; rw [← Real.rpow_mul (norm_nonneg h)]))
      rw [hcongr] at h1
      have h3 := integral_norm_rpow_mul_scaledLimitingGaussianDensity_le hα n
        (θHat n ω) θStar hV (by positivity : 0 ≤ (k : ℝ) * p) hΔ
      linarith
    have h4 := Real.rpow_le_rpow (momDiff_nonneg _ _ _) h_tri hp_pos.le
    have h5 := add_rpow_le_two_rpow (postMom_nonneg hReg n θStar (k : ℝ) ω)
      (integral_nonneg (μ := volume) fun h ↦
        mul_nonneg (Real.rpow_nonneg (norm_nonneg h) (k : ℝ)) (hψ_nn h)) hp_pos.le
    exact h4.trans (h5.trans
      (mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg (by norm_num) _)))
  have h_pair : ∀ m : ℕ, IntegrableOn (fun ω ↦ (momDiff f π Θ α θHat θStar V m (k : ℝ) ω) ^ p)
      {ω | ‖Real.sqrt m • (θHat m ω - θStar)‖ ≤ C} (P₀ m) ∧
      ∫ ω in {ω | ‖Real.sqrt m • (θHat m ω - θStar)‖ ≤ C},
        (momDiff f π Θ α θHat θStar V m (k : ℝ) ω) ^ p ∂(P₀ m) ≤ B := by
    intro m
    have hae_m : AEStronglyMeasurable (fun ω ↦ (momDiff f π Θ α θHat θStar V m (k : ℝ) ω) ^ p)
        ((P₀ m).restrict {ω | ‖Real.sqrt m • (θHat m ω - θStar)‖ ≤ C}) :=
      ((aemeasurable_momDiff hReg m (hθHat m) θStar V (k : ℝ) hk_pos.le).pow_const
        p).aestronglyMeasurable.restrict
    cases m with
    | zero =>
      have hint_0 : ∀ ω, momDiff f π Θ α θHat θStar V 0 (k : ℝ) ω ≤
          ∫ h, ‖h‖ ^ (k : ℝ) * ψDens α 0 0 θStar V h ∂volume := fun ω ↦ by
        rw [show momDiff f π Θ α θHat θStar V 0 (k : ℝ) ω =
            ∫ h, ‖h‖ ^ (k : ℝ) * |φDens f π Θ α 0 ω θStar h - ψDens α 0 0 θStar V h| ∂volume by
              simp [momDiff, scaledLimitingGaussianDensity_def]]
        refine integral_mono_of_nonneg
          (ae_of_all _ fun h ↦ mul_nonneg (Real.rpow_nonneg (norm_nonneg h) _) (abs_nonneg _))
          (integrable_norm_rpow_mul_scaledLimitingGaussianDensity hα 0 0 θStar hV hk_pos.le)
          (ae_of_all _ fun h ↦ ?_)
        dsimp only; by_cases hcard : Fintype.card ι = 0
        · have : IsEmpty ι := Fintype.card_eq_zero_iff.mp hcard
          have : Subsingleton (EuclideanSpace ℝ ι) := inferInstance
          rw [Subsingleton.elim h 0, norm_zero, Real.zero_rpow hk_pos.ne', zero_mul, zero_mul]
        · have hexp : -(Fintype.card ι : ℝ) / 2 ≠ 0 := by
            have : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hcard); linarith
          have h0h : φDens f π Θ α 0 ω θStar h = 0 := by
            dsimp only [φDens]; rw [scaledPowerPosteriorDensity_def]; simp [Real.zero_rpow hexp]
          rw [h0h, zero_sub, abs_neg,
            abs_of_nonneg (scaledLimitingGaussianDensity_nonneg α 0 0 θStar V h)]
      refine ⟨(integrableOn_const
        (C := (∫ h, ‖h‖ ^ (k : ℝ) * ψDens α 0 0 θStar V h ∂volume) ^ p)
        (hs := measure_ne_top (P₀ 0) _)).mono' hae_m (ae_of_all _ fun ω ↦ ?_), le_max_right _ _⟩
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (momDiff_nonneg _ _ _) _)]
      exact Real.rpow_le_rpow (momDiff_nonneg _ _ _) (hint_0 ω) hp_pos.le
    | succ m =>
      let n := m + 1
      have hS_null : NullMeasurableSet {ω | ‖Real.sqrt n • (θHat n ω - θStar)‖ ≤ C} (P₀ n) :=
        nullMeasurableSet_le
          (((hθHat n).sub aemeasurable_const).const_smul (Real.sqrt n) |>.norm) aemeasurable_const
      let I := postMom f π Θ α n θStar ((k₀ : ℝ) * p)
      have hdom_m : Integrable (fun ω ↦ (2 : ℝ) ^ p * (1 + I ω + M_gauss)) (P₀ n) :=
        (((integrable_const (1 : ℝ)).add (hint_out n)).add
          (integrable_const M_gauss)).const_mul ((2 : ℝ) ^ p)
      have hint_on : IntegrableOn (fun ω ↦ (momDiff f π Θ α θHat θStar V n (k : ℝ) ω) ^ p)
          {ω | ‖Real.sqrt n • (θHat n ω - θStar)‖ ≤ C} (P₀ n) := by
        refine hdom_m.integrableOn.mono' hae_m ((ae_restrict_mem₀ hS_null).mono fun ω hω ↦ ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (momDiff_nonneg _ _ _) _)]
        exact h_pt_n n (Nat.succ_le_succ (Nat.zero_le m)) ω hω
      refine ⟨hint_on, le_trans ?_ (le_max_left _ _)⟩
      have h1 := integral_mono_of_nonneg
        (ae_of_all _ fun ω ↦ Real.rpow_nonneg (momDiff_nonneg _ _ _) _)
        hdom_m.integrableOn ((ae_restrict_mem₀ hS_null).mono
          (h_pt_n n (Nat.succ_le_succ (Nat.zero_le m))))
      have h2 := setIntegral_le_integral (s := {ω | ‖Real.sqrt n • (θHat n ω - θStar)‖ ≤ C})
        hdom_m (ae_of_all _ fun ω ↦ mul_nonneg (Real.rpow_nonneg (by norm_num) _)
          (by linarith [postMom_nonneg hReg n θStar ((k₀ : ℝ) * p) ω]))
      have hi1 : Integrable (fun ω ↦ (1 : ℝ) + postMom f π Θ α n θStar ((k₀ : ℝ) * p) ω) (P₀ n) :=
        (integrable_const (1 : ℝ)).add (hint_out n)
      have h_int_dom :
          ∫ ω, (2 : ℝ) ^ p * (1 + I ω + M_gauss) ∂(P₀ n) =
            (2 : ℝ) ^ p * (1 + (∫ ω, I ω ∂(P₀ n)) + M_gauss) := by
        rw [integral_const_mul]
        congr 1
        rw [integral_add hi1 (integrable_const M_gauss),
          integral_add (integrable_const (1 : ℝ)) (hint_out n),
          integral_const, integral_const, smul_eq_mul, smul_eq_mul, probReal_univ, one_mul, one_mul]
      rw [h_int_dom] at h2
      dsimp only [I, p] at h2
      exact h1.trans (h2.trans
        (mul_le_mul_of_nonneg_left (by linarith [hbound n]) (Real.rpow_nonneg (by norm_num) _)))
  exact ⟨γ, hγ, B, hB_nn, fun m ↦ (h_pair m).1, fun m ↦ (h_pair m).2⟩

private lemma pointwise_momentTVbound_on_ball
    {f : (n : ℕ) → Ω n → EuclideanSpace ℝ ι → ℝ} {π : EuclideanSpace ℝ ι → ℝ}
    {Θ : Set (EuclideanSpace ℝ ι)} {α : ℝ} (hReg : IsRegularStatisticalModel f π Θ α)
    {n : ℕ} (hn : 1 ≤ n) (ω : Ω n) (θHat θStar : EuclideanSpace ℝ ι)
    {V : Matrix ι ι ℝ} (hV : V.PosDef) {k : ℕ} {r η C M_ψ : ℝ} (hr : 1 ≤ r) (hη : 0 < η)
    (hΘ_sub : Metric.closedBall θStar (r / Real.sqrt n) ⊆ Θ)
    (hπ_pos : ∀ θ ∈ Metric.closedBall θStar (r / Real.sqrt n), 0 < π θ)
    (hf_pos : ∀ h ∈ Metric.closedBall (0 : EuclideanSpace ℝ ι) r,
      0 < f n ω (θStar + (Real.sqrt n)⁻¹ • h))
    (hint_φ_k : Integrable (fun h ↦ ‖h‖ ^ (k : ℝ) * φDens f π Θ α n ω θStar h) volume)
    (hΔ : ‖Real.sqrt n • (θHat - θStar)‖ ≤ C)
    (hM_ψ_def : M_ψ = (2 : ℝ) ^ (k : ℝ) * (C ^ (k : ℝ) +
      ∫ z, ‖z‖ ^ (k : ℝ) ∂multivariateGaussian (0 : EuclideanSpace ℝ ι) (α⁻¹ • V⁻¹)))
    (hSpos : sSup ((fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      lrRatioPos (φDens f π Θ α n ω θStar) (ψDens α n θHat θStar V) p.1 p.2) ''
      (Metric.closedBall (0 : EuclideanSpace ℝ ι) r ×ˢ
        Metric.closedBall (0 : EuclideanSpace ℝ ι) r)) ≤ η)
    (hSneg : sSup ((fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      lrRatioNeg (φDens f π Θ α n ω θStar) (ψDens α n θHat θStar V) p.1 p.2) ''
      (Metric.closedBall (0 : EuclideanSpace ℝ ι) r ×ˢ
        Metric.closedBall (0 : EuclideanSpace ℝ ι) r)) ≤ η)
    (hψ_tail_half : ∫ h in {h : EuclideanSpace ℝ ι | r < ‖h‖},
      ψDens α n θHat θStar V h ∂volume ≤ 1 / 2) :
    ∫ h, ‖h‖ ^ (k : ℝ) * |φDens f π Θ α n ω θStar h - ψDens α n θHat θStar V h| ∂volume ≤
      η * M_ψ + η * postMom f π Θ α n θStar (k : ℝ) ω +
        min 1 (2 * (∫ h in {h : EuclideanSpace ℝ ι | r < ‖h‖}, ψDens α n θHat θStar V h ∂volume) +
          2 * postTail f π Θ α n θStar r ω) * (M_ψ + postMom f π Θ α n θStar (k : ℝ) ω) +
        (∫ h in {h : EuclideanSpace ℝ ι | r < ‖h‖},
          ‖h‖ ^ (k : ℝ) * ψDens α n θHat θStar V h ∂volume) +
        postTailMom f π Θ α n θStar r (k : ℝ) ω := by
  obtain ⟨hα, hΘ, _, hπ_nn, _, hf_nn, _, hZ_pos⟩ := (isRegularStatisticalModel_def ..).mp hReg
  let K := Metric.closedBall (0 : EuclideanSpace ℝ ι) r
  have hK_comp : IsCompact K := isCompact_closedBall 0 r
  have hKc : Kᶜ = {h : EuclideanSpace ℝ ι | r < ‖h‖} := by
    ext h; simp [K, Metric.mem_closedBall, dist_zero_right]
  have htail_meas : MeasurableSet {h : EuclideanSpace ℝ ι | r < ‖h‖} :=
    (isOpen_lt continuous_const continuous_norm).measurableSet
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hφ_nn := scaledPowerPosteriorDensity_nonneg n θStar (hf_nn n ω) hπ_nn (hZ_pos n ω).le
  have hψ_nn := scaledLimitingGaussianDensity_nonneg α n θHat θStar V
  have hφ_pos : ∀ h ∈ K, 0 < φDens f π Θ α n ω θStar h := fun h hh ↦ by
    have hu : θStar + (Real.sqrt n)⁻¹ • h ∈ Metric.closedBall θStar (r / Real.sqrt n) := by
      rw [Metric.mem_closedBall, dist_zero_right] at hh
      rw [Metric.mem_closedBall, dist_self_add_left, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hsqrt_pos.le), inv_mul_eq_div]
      exact div_le_div_of_nonneg_right hh hsqrt_pos.le
    dsimp only [φDens]; rw [scaledPowerPosteriorDensity_def]; dsimp only
    rw [powerPosteriorDensity_apply_of_mem (hΘ_sub hu)]
    exact mul_pos (Real.rpow_pos_of_pos hn_pos _)
      (div_pos (mul_pos (Real.rpow_pos_of_pos (hf_pos h hh) _) (hπ_pos _ hu)) (hZ_pos n ω))
  have hint_φ_0 := integrable_scaledPowerPosteriorDensity_of_pos hReg hn ω θStar
  have hint_ψ_0 := integrable_scaledLimitingGaussianDensity hα n θHat θStar hV
  have hint_ψ_k := integrable_norm_rpow_mul_scaledLimitingGaussianDensity hα n θHat θStar hV
    (Nat.cast_nonneg k)
  have hIψ_gt : 1 / 2 ≤ ∫ g in K, ψDens α n θHat θStar V g ∂volume := by
    have hsplit := integral_add_compl hK_comp.measurableSet hint_ψ_0
    rw [integral_scaledLimitingGaussianDensity_eq_one hα n θHat θStar hV, hKc] at hsplit; linarith
  have hIψ_pos : 0 < ∫ g in K, ψDens α n θHat θStar V g ∂volume := by linarith
  have hIφ_pos : 0 < ∫ g in K, φDens f π Θ α n ω θStar g ∂volume := by
    have hsupp : Function.support (φDens f π Θ α n ω θStar) ∩ K = K :=
      inter_eq_right.mpr fun h hh ↦ (hφ_pos h hh).ne'
    rw [setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ hφ_nn) hint_φ_0.integrableOn, hsupp]
    exact lt_of_lt_of_le
      (Metric.isOpen_ball.measure_pos volume ⟨0, Metric.mem_ball_self zero_lt_one⟩)
      (measure_mono (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall hr)))
  have hmtv := momentTVbound hK_comp ⟨0, Metric.mem_closedBall_self (by positivity)⟩
    (fun h ↦ Real.rpow_nonneg (norm_nonneg h) _) hφ_nn hψ_nn hφ_pos
    (fun h _ ↦ scaledLimitingGaussianDensity_pos hα n θHat θStar hV h)
    hint_φ_0.integrableOn hint_ψ_0.integrableOn hIφ_pos hIψ_pos hint_φ_k hint_ψ_k
  have hψ_mom_le : ∫ h, ‖h‖ ^ (k : ℝ) * ψDens α n θHat θStar V h ∂volume ≤ M_ψ :=
    hM_ψ_def ▸ integral_norm_rpow_mul_scaledLimitingGaussianDensity_le hα n θHat θStar hV
      (Nat.cast_nonneg k) hΔ
  have h_term1 := mul_le_mul hSpos hψ_mom_le (integral_nonneg (μ := volume) fun h ↦
    mul_nonneg (Real.rpow_nonneg (norm_nonneg h) (k : ℝ)) (hψ_nn h)) hη.le
  have h_term2 := mul_le_mul_of_nonneg_right hSneg (integral_nonneg (μ := volume) fun h ↦
    mul_nonneg (Real.rpow_nonneg (norm_nonneg h) (k : ℝ)) (hφ_nn h))
  let Iφ_K := ∫ g in K, φDens f π Θ α n ω θStar g ∂volume
  let Iψ_K := ∫ g in K, ψDens α n θHat θStar V g ∂volume
  have h_ratio_le : |Iφ_K - Iψ_K| / max Iφ_K Iψ_K ≤
      min 1 (2 * (∫ h in {h : EuclideanSpace ℝ ι | r < ‖h‖}, ψDens α n θHat θStar V h ∂volume) +
        2 * (∫ h in {h : EuclideanSpace ℝ ι | r < ‖h‖}, φDens f π Θ α n ω θStar h ∂volume)) := by
    rw [le_min_iff]; refine ⟨?_, ?_⟩
    · have h1 : 0 ≤ Iφ_K := hIφ_pos.le; have h2 : 0 ≤ Iψ_K := hIψ_pos.le
      have hmax_pos : 0 < max Iφ_K Iψ_K := lt_of_lt_of_le hIψ_pos (le_max_right _ _)
      clear_value Iφ_K Iψ_K; rw [div_le_one hmax_pos, abs_le]
      exact ⟨by linarith [le_max_right Iφ_K Iψ_K], by linarith [le_max_left Iφ_K Iψ_K]⟩
    · have hsplit_φ := integral_add_compl hK_comp.measurableSet hint_φ_0
      have hsplit_ψ := integral_add_compl hK_comp.measurableSet hint_ψ_0
      rw [integral_scaledPowerPosteriorDensity_eq_one hn hΘ (hZ_pos n ω) θStar, hKc] at hsplit_φ
      rw [integral_scaledLimitingGaussianDensity_eq_one hα n θHat θStar hV, hKc] at hsplit_ψ
      have hdiff : |Iφ_K - Iψ_K| ≤
          (∫ h in {h : EuclideanSpace ℝ ι | r < ‖h‖}, ψDens α n θHat θStar V h ∂volume) +
            (∫ h in {h : EuclideanSpace ℝ ι | r < ‖h‖}, φDens f π Θ α n ω θStar h ∂volume) := by
        rw [show Iφ_K - Iψ_K =
            (∫ h in {h : EuclideanSpace ℝ ι | r < ‖h‖}, ψDens α n θHat θStar V h ∂volume) -
              (∫ h in {h : EuclideanSpace ℝ ι | r < ‖h‖}, φDens f π Θ α n ω θStar h ∂volume)
            by dsimp only [Iφ_K, Iψ_K]; linarith]
        exact (abs_sub _ _).trans_eq (by
          rw [abs_of_nonneg (setIntegral_nonneg htail_meas fun h _ ↦ hψ_nn h),
            abs_of_nonneg (setIntegral_nonneg htail_meas fun h _ ↦ hφ_nn h)])
      have hdiv := div_le_div_of_nonneg_left (abs_nonneg (Iφ_K - Iψ_K))
        (by norm_num : (0 : ℝ) < 1 / 2) (le_trans hIψ_gt (le_max_right Iφ_K Iψ_K))
      have hhalf : |Iφ_K - Iψ_K| / (1 / 2 : ℝ) = 2 * |Iφ_K - Iψ_K| := by ring
      linarith
  have h_max_int_le : ∫ h in K, ‖h‖ ^ (k : ℝ) *
      max (φDens f π Θ α n ω θStar h) (ψDens α n θHat θStar V h) ∂volume ≤
      M_ψ + ∫ h, ‖h‖ ^ (k : ℝ) * φDens f π Θ α n ω θStar h ∂volume := by
    have hdom_max := hint_ψ_k.add hint_φ_k
    have hint_max : IntegrableOn (fun h ↦ ‖h‖ ^ (k : ℝ) *
        max (φDens f π Θ α n ω θStar h) (ψDens α n θHat θStar V h)) K volume := by
      refine hdom_max.integrableOn.mono' ((Measurable.mul
        (continuous_norm.rpow_const fun _ ↦ Or.inr (Nat.cast_nonneg k)).measurable
        ((measurable_scaledPowerPosteriorDensity hReg n ω θStar).sup
          (measurable_scaledLimitingGaussianDensity α n θHat θStar V))).aestronglyMeasurable)
        (ae_of_all _ fun h ↦ ?_)
      rw [Pi.add_apply, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg h) _)
          (le_max_of_le_left (hφ_nn h)))]
      nlinarith [max_le (le_add_of_nonneg_left (hψ_nn h)) (le_add_of_nonneg_right (hφ_nn h)),
        Real.rpow_nonneg (norm_nonneg h) (k : ℝ)]
    have h1 := setIntegral_mono_on hint_max hdom_max.integrableOn hK_comp.measurableSet fun h _ ↦ by
      rw [Pi.add_apply]; nlinarith [max_le (le_add_of_nonneg_left (hψ_nn h))
        (le_add_of_nonneg_right (hφ_nn h)), Real.rpow_nonneg (norm_nonneg h) (k : ℝ)]
    have h2 := setIntegral_le_integral (s := K) hdom_max (ae_of_all _ fun h ↦ add_nonneg
      (mul_nonneg (Real.rpow_nonneg (norm_nonneg h) _) (hψ_nn h))
      (mul_nonneg (Real.rpow_nonneg (norm_nonneg h) _) (hφ_nn h)))
    simp only [Pi.add_apply] at h2; rw [integral_add hint_ψ_k hint_φ_k] at h2
    exact h1.trans (h2.trans (add_le_add hψ_mom_le le_rfl))
  have h_term3 := mul_le_mul h_ratio_le h_max_int_le
    (setIntegral_nonneg hK_comp.measurableSet fun h _ ↦
      mul_nonneg (Real.rpow_nonneg (norm_nonneg h) _) (le_max_of_le_left (hφ_nn h)))
    (le_min zero_le_one (add_nonneg
      (mul_nonneg zero_le_two (setIntegral_nonneg htail_meas fun h _ ↦ hψ_nn h))
      (mul_nonneg zero_le_two (setIntegral_nonneg htail_meas fun h _ ↦ hφ_nn h))))
  have h_tail_split : ∫ h in Kᶜ, ‖h‖ ^ (k : ℝ) *
      (ψDens α n θHat θStar V h + φDens f π Θ α n ω θStar h) ∂volume =
      (∫ h in {h : EuclideanSpace ℝ ι | r < ‖h‖}, ‖h‖ ^ (k : ℝ) * ψDens α n θHat θStar V h) +
        (∫ h in {h : EuclideanSpace ℝ ι | r < ‖h‖}, ‖h‖ ^ (k : ℝ) * φDens f π Θ α n ω θStar h) := by
    rw [hKc, ← integral_add hint_ψ_k.integrableOn hint_φ_k.integrableOn]
    exact setIntegral_congr_fun htail_meas fun h _ ↦ by ring
  dsimp only [Iφ_K, Iψ_K] at h_term3; linarith

/-- **$L^1(P_{0,n})$ moment difference convergence on $\{\|\Delta_{n,\theta^*}\|_2 \le C\}$
(Eqs. 13–22)**: under `IsRegularStatisticalModel`, `AssumptionA1`, `AssumptionA2`, and
`AssumptionA3` with $1 \le k \le k_0$, for every $C > 0$,
$\mathbb{E}_{P_{0,n}}[\mathbf{1}_{\{\|\Delta_{n,\theta^*}\|_2 \le C\}} \int \|h\|_2^k
|\pi_{n,\alpha}^{LAN}(h) - \phi_n(h)|\,dh] \to 0$ as $n \to \infty$. -/
theorem tendsto_expectation_restricted_momentDiff
    {P₀ : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P₀ n)]
    {f : (n : ℕ) → Ω n → EuclideanSpace ℝ ι → ℝ}
    {π : EuclideanSpace ℝ ι → ℝ} {Θ : Set (EuclideanSpace ℝ ι)} {α : ℝ}
    {θHat : (n : ℕ) → Ω n → EuclideanSpace ℝ ι}
    {θStar : EuclideanSpace ℝ ι} {V : Matrix ι ι ℝ} {k₀ k : ℕ}
    (hReg : IsRegularStatisticalModel f π Θ α)
    (hθHat : ∀ n, AEMeasurable (θHat n) (P₀ n))
    (hA1 : AssumptionA1 π Θ θStar)
    (hA2 : AssumptionA2 P₀ f θHat θStar V)
    (hA3 : AssumptionA3 P₀ f π Θ α θStar k₀)
    (hk1 : 1 ≤ k) (hk2 : k ≤ k₀) {C : ℝ} (hC : 0 < C) :
    Tendsto (fun n ↦ ∫ ω in {ω | ‖Real.sqrt n • (θHat n ω - θStar)‖ ≤ C},
      ∫ h, ‖h‖ ^ (k : ℝ) *
        |scaledPowerPosteriorDensity (f n ω) π Θ α n θStar h -
          scaledLimitingGaussianDensity α n (θHat n ω) θStar V h| ∂volume ∂(P₀ n))
      atTop (𝓝 0) := by
  obtain ⟨hα, _, _, hπ_nn, _, hf_nn, _, hZ_pos⟩ := (isRegularStatisticalModel_def ..).mp hReg
  obtain ⟨hV, _, _⟩ := (assumptionA2_def ..).mp hA2
  obtain ⟨γ, hγ, M, hM_nn, hint_in, hint_out, hbound⟩ := (assumptionA3_def ..).mp hA3
  obtain ⟨γu, hγu, Bu, hBu_nn, hint_u, hbound_u⟩ :=
    uniform_rpow_moment_bound hReg hV hθHat hA3 hk1 hk2 hC.le
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  have hk_le_k₀ : (k : ℝ) ≤ (k₀ : ℝ) := Nat.cast_le.mpr hk2
  have hp_ge_one : (1 : ℝ) ≤ 1 + γ := by linarith
  let M_ψ : ℝ := (2 : ℝ) ^ (k : ℝ) * (C ^ (k : ℝ) +
    ∫ z, ‖z‖ ^ (k : ℝ) ∂multivariateGaussian (0 : EuclideanSpace ℝ ι) (α⁻¹ • V⁻¹))
  have hM_ψ_nn : 0 ≤ M_ψ := mul_nonneg (Real.rpow_nonneg (by norm_num) _)
    (add_nonneg (Real.rpow_nonneg hC.le _)
      (integral_nonneg fun z ↦ Real.rpow_nonneg (norm_nonneg z) _))
  obtain ⟨r, hr_ge_one, hr_tendsto, _, h_ball_ev, h_f_pos_tendsto, h_pos_tendsto, h_neg_tendsto⟩ :=
    exists_ball_radius_tendsto_and_lrRatio_small hReg hA1 hA2
  have hint_Y := fun n ↦ integrableOn_momDiff hReg hθHat hk1 hγu n (hint_u n)
  refine tendsto_order.mpr ⟨fun a ha ↦ Eventually.of_forall fun n ↦
    lt_of_lt_of_le ha (integral_nonneg fun ω ↦ momDiff_nonneg _ _ _), fun ε hε ↦ ?_⟩
  let B_mm : ℝ := (2 : ℝ) ^ (1 + γ) * ((M_ψ + 1) ^ (1 + γ) + 1 + M)
  let η : ℝ := min (ε / (12 * (M_ψ + 1))) (ε / (12 * (1 + M + 1)))
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  let δ₃ : ℝ := ε / (24 * (M_ψ + B_mm + 1))
  have hδ₃ : 0 < δ₃ := by positivity
  let δ₁ : ℝ := min (1 / 2) (ε / (24 * (M_ψ + B_mm + 1)))
  have hδ₁ : 0 < δ₁ := lt_min (by norm_num) (by positivity)
  have h_tail_ψ0 := tendsto_tail_integral_scaledLimitingGaussianDensity hα hV
    (m := 0) (C := C) le_rfl hr_tendsto hδ₁
  have h_tail_ψk := tendsto_tail_integral_scaledLimitingGaussianDensity hα hV
    (m := (k : ℝ)) (C := C) hk_pos.le hr_tendsto (by positivity : 0 < ε / 12)
  have h_tail_φ0 :=
    tendsto_posterior_tail_prob_of_assumptionA3 (le_trans hk1 hk2) hReg hA3 hr_tendsto
  let γk : ℝ := ((k₀ : ℝ) * (1 + γ)) / (k : ℝ) - 1
  have hγk : 0 < γk := by dsimp only [γk]; rw [sub_pos, lt_div_iff₀ hk_pos]; nlinarith
  have h_tail_φk : ∀ᶠ n in atTop,
      ∫ ω, postTailMom f π Θ α n θStar (r n) (k : ℝ) ω ∂(P₀ n) < ε / 12 := by
    have hexp : (k : ℝ) * (1 + γk) = (k₀ : ℝ) * (1 + γ) := by
      dsimp only [γk]; field_simp [hk_pos.ne']; ring
    refine tendsto_expectation_tail_moment
      (fun n ↦ measurable_uncurry_scaledPowerPosteriorDensity hReg n θStar)
      (fun n ω h ↦ scaledPowerPosteriorDensity_nonneg n θStar (hf_nn n ω) hπ_nn (hZ_pos n ω).le h)
      hk1 hγk (M := M) (fun n ω ↦ by convert hint_in n ω using 2; rw [hexp])
      (fun n ↦ by convert hint_out n using 2; rw [hexp])
      (fun n ↦ by convert hbound n using 2; rw [hexp]) hr_tendsto (by positivity : 0 < ε / 12)
  let A : ∀ n, Set (Ω n) := fun n ↦ {ω | sSup ((fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
    lrRatioPos (φDens f π Θ α n ω θStar) (ψDens α n (θHat n ω) θStar V) p.1 p.2) ''
    (Metric.closedBall (0 : EuclideanSpace ℝ ι) (r n) ×ˢ
      Metric.closedBall (0 : EuclideanSpace ℝ ι) (r n))) ≤ η}
  let B_ev : ∀ n, Set (Ω n) := fun n ↦ {ω | sSup ((fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
    lrRatioNeg (φDens f π Θ α n ω θStar) (ψDens α n (θHat n ω) θStar V) p.1 p.2) ''
    (Metric.closedBall (0 : EuclideanSpace ℝ ι) (r n) ×ˢ
      Metric.closedBall (0 : EuclideanSpace ℝ ι) (r n))) ≤ η}
  let Good_f : ∀ n, Set (Ω n) := fun n ↦ {ω | 0 < f n ω θStar ∧
    ∀ h ∈ Metric.closedBall (0 : EuclideanSpace ℝ ι) (r n),
      0 < f n ω (θStar + (Real.sqrt n)⁻¹ • h)}
  let pu : ℝ := 1 + γu; let qu : ℝ := (1 + γu) / γu
  have hpqu : pu.HolderConjugate qu := holderConjugate_one_add hγu
  have h_bad_ev : ∀ᶠ n in atTop,
      Bu ^ (1 / pu) * ((P₀ n).real (A n)ᶜ +
        ((P₀ n).real (B_ev n)ᶜ + (P₀ n).real (Good_f n)ᶜ)) ^ (1 / qu) < ε / 6 := by
    have h_sum_t : Tendsto (fun n ↦ (P₀ n).real (A n)ᶜ +
        ((P₀ n).real (B_ev n)ᶜ + (P₀ n).real (Good_f n)ᶜ))
        atTop (𝓝 (0 + (0 + 0))) := by
      have hA_eq : ∀ n, (A n)ᶜ =
          {ω | η < sSup ((fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
            lrRatioPos (φDens f π Θ α n ω θStar) (ψDens α n (θHat n ω) θStar V) p.1 p.2) ''
            (Metric.closedBall (0 : EuclideanSpace ℝ ι) (r n) ×ˢ
              Metric.closedBall (0 : EuclideanSpace ℝ ι) (r n)))} := fun n ↦ by ext ω; simp [A]
      have hB_eq : ∀ n, (B_ev n)ᶜ =
          {ω | η < sSup ((fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
            lrRatioNeg (φDens f π Θ α n ω θStar) (ψDens α n (θHat n ω) θStar V) p.1 p.2) ''
            (Metric.closedBall (0 : EuclideanSpace ℝ ι) (r n) ×ˢ
              Metric.closedBall (0 : EuclideanSpace ℝ ι) (r n)))} := fun n ↦ by
        ext ω; simp [B_ev]
      have hG_eq : ∀ n, (Good_f n)ᶜ =
          {ω | ¬ (0 < f n ω θStar ∧
            ∀ h ∈ Metric.closedBall (0 : EuclideanSpace ℝ ι) (r n),
              0 < f n ω (θStar + (Real.sqrt n)⁻¹ • h))} := fun n ↦ by
        ext ω; simp [Good_f]
      simp_rw [hA_eq, hB_eq, hG_eq]
      exact (h_pos_tendsto η hη).add ((h_neg_tendsto η hη).add h_f_pos_tendsto)
    rw [add_zero, add_zero] at h_sum_t
    exact (by simpa [one_div, Real.zero_rpow (inv_ne_zero hpqu.symm.pos.ne')] using
      Tendsto.const_mul (Bu ^ (1 / pu)) (h_sum_t.rpow_const (Or.inr (by positivity : 0 ≤ 1 / qu))) :
      Tendsto (fun n ↦ Bu ^ (1 / pu) * ((P₀ n).real (A n)ᶜ +
          ((P₀ n).real (B_ev n)ᶜ + (P₀ n).real (Good_f n)ᶜ)) ^ (1 / qu))
        atTop (𝓝 0)).eventually (eventually_lt_nhds (by positivity))
  have h_tail_φ0_ev : ∀ᶠ n in atTop, B_mm ^ (1 / (1 + γ)) *
      ((∫ ω, postTail f π Θ α n θStar (r n) ω ∂(P₀ n)) / δ₃) ^ (γ / (1 + γ)) < ε / 12 := by
    have h_div_t := h_tail_φ0.div_const δ₃; rw [zero_div] at h_div_t
    have h_exp_nn : 0 ≤ γ / (1 + γ) := by positivity
    have h_exp_ne : γ / (1 + γ) ≠ 0 := by positivity
    have h_lim : Tendsto (fun n ↦ B_mm ^ (1 / (1 + γ)) *
        ((∫ ω, postTail f π Θ α n θStar (r n) ω ∂(P₀ n)) / δ₃) ^ (γ / (1 + γ)))
        atTop (𝓝 0) := by
      simpa [Real.zero_rpow h_exp_ne] using
        Tendsto.const_mul (B_mm ^ (1 / (1 + γ))) (h_div_t.rpow_const (Or.inr h_exp_nn))
    exact h_lim.eventually (eventually_lt_nhds (by positivity))
  filter_upwards [eventually_ge_atTop 1, h_ball_ev, h_tail_ψ0, h_tail_ψk, h_tail_φk,
    h_bad_ev, h_tail_φ0_ev] with
    n hn ⟨hΘ_sub, hπ_pos⟩ hψ0_small hψk_small hφk_small h_bad_small h_tail_φ0_small
  let E_C := {ω : Ω n | ‖Real.sqrt n • (θHat n ω - θStar)‖ ≤ C}
  let N_bad := toMeasurable (P₀ n) ((A n)ᶜ ∪ ((B_ev n)ᶜ ∪ (Good_f n)ᶜ))
  have hN_meas : MeasurableSet N_bad := measurableSet_toMeasurable _ _
  have h_split_EC := (integral_add_compl hN_meas (hint_Y n)).symm
  have h_part_bad :
      ∫ ω in N_bad, momDiff f π Θ α θHat θStar V n (k : ℝ) ω ∂((P₀ n).restrict E_C) < ε / 6 := by
    have h_holder := setIntegral_le_rpow_mul_measureReal_rpow (μ := (P₀ n).restrict E_C)
      (Z := momDiff f π Θ α θHat θStar V n (k : ℝ))
      (fun ω ↦ momDiff_nonneg _ _ _) hpqu (hint_u n) hN_meas.nullMeasurableSet
    have h_meas_le : ((P₀ n).restrict E_C).real N_bad ≤
        (P₀ n).real (A n)ᶜ + ((P₀ n).real (B_ev n)ᶜ + (P₀ n).real (Good_f n)ᶜ) := by
      have h1 : ((P₀ n).restrict E_C).real N_bad ≤ (P₀ n).real N_bad := by
        simp only [Measure.real]
        exact ENNReal.toReal_mono (measure_ne_top _ _) (Measure.restrict_apply_le _ _)
      have h2 : (P₀ n).real N_bad = (P₀ n).real ((A n)ᶜ ∪ ((B_ev n)ᶜ ∪ (Good_f n)ᶜ)) := by
        simp only [N_bad, Measure.real, measure_toMeasurable]
      have h3 : (P₀ n).real ((A n)ᶜ ∪ ((B_ev n)ᶜ ∪ (Good_f n)ᶜ)) ≤
          (P₀ n).real (A n)ᶜ + (P₀ n).real ((B_ev n)ᶜ ∪ (Good_f n)ᶜ) :=
        measureReal_union_le _ _
      have h4 : (P₀ n).real ((B_ev n)ᶜ ∪ (Good_f n)ᶜ) ≤
          (P₀ n).real (B_ev n)ᶜ + (P₀ n).real (Good_f n)ᶜ :=
        measureReal_union_le _ _
      linarith
    refine lt_of_le_of_lt h_holder (lt_of_le_of_lt ?_ h_bad_small)
    exact mul_le_mul (Real.rpow_le_rpow (integral_nonneg fun ω ↦
      Real.rpow_nonneg (momDiff_nonneg _ _ _) _) (hbound_u n) (by positivity))
      (Real.rpow_le_rpow measureReal_nonneg h_meas_le (by positivity))
      (Real.rpow_nonneg measureReal_nonneg _) (Real.rpow_nonneg hBu_nn _)
  let Mom_φ := postMom f π Θ α n θStar (k : ℝ); let Tail_φ0 := postTail f π Θ α n θStar (r n)
  let Tail_φk := postTailMom f π Θ α n θStar (r n) (k : ℝ)
  have hMom_nn := postMom_nonneg hReg n θStar (k : ℝ)
  have hTail0_nn := postTail_nonneg hReg n θStar (r n)
  have hTailk_nn : ∀ ω, 0 ≤ Tail_φk ω := fun ω ↦ setIntegral_nonneg
    (isOpen_lt continuous_const continuous_norm).measurableSet fun h _ ↦
    mul_nonneg (Real.rpow_nonneg (norm_nonneg h) _)
      (scaledPowerPosteriorDensity_nonneg n θStar (hf_nn n ω) hπ_nn (hZ_pos n ω).le h)
  obtain ⟨hint_Mom, hMom_int_le⟩ :=
    integrable_postMom_and_integral_le hReg hγ hk1 hk2 hint_in hint_out hbound hn
  have hint_Tailk : Integrable Tail_φk (P₀ n) := by
    refine hint_Mom.mono' (measurable_setIntegral_postMom hReg n θStar {h | r n < ‖h‖} (k : ℝ)
      hk_pos.le).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hTailk_nn ω)]
    exact setIntegral_le_integral (integrable_norm_rpow_mul_scaledPowerPosteriorDensity_of_le hReg
      hn ω θStar hk_pos.le (le_trans hk_le_k₀ (le_mul_of_one_le_right (Nat.cast_nonneg k₀)
        hp_ge_one)) (hint_in n ω)) (ae_of_all _ fun h ↦ mul_nonneg (Real.rpow_nonneg
          (norm_nonneg h) _) (scaledPowerPosteriorDensity_nonneg n θStar (hf_nn n ω) hπ_nn
            (hZ_pos n ω).le h))
  have hint_mm := integrable_mismatch_prod hReg n θStar hk1 (r n) M_ψ δ₁ hM_ψ_nn hδ₁.le hint_Mom
  have h_mm_bound := integral_mismatch_term_le hReg hγ hM_nn hk1 hk2 hint_in hint_out hbound
    hn (r := r n) hM_ψ_nn hδ₁.le hδ₃
  have h_part_good :
      ∫ ω in N_badᶜ, momDiff f π Θ α θHat θStar V n (k : ℝ) ω ∂((P₀ n).restrict E_C) <
        5 * ε / 6 := by
    let U : Ω n → ℝ := fun ω ↦ η * M_ψ + η * Mom_φ ω +
      min 1 (2 * δ₁ + 2 * Tail_φ0 ω) * (M_ψ + Mom_φ ω) + (ε / 12) + Tail_φk ω
    have hint_U : Integrable U (P₀ n) :=
      ((((integrable_const (η * M_ψ)).add (hint_Mom.const_mul η)).add hint_mm).add
        (integrable_const (ε / 12))).add hint_Tailk
    have hU_nn : ∀ ω, 0 ≤ U ω := fun ω ↦ add_nonneg (add_nonneg (add_nonneg
      (add_nonneg (mul_nonneg hη.le hM_ψ_nn) (mul_nonneg hη.le (hMom_nn ω)))
      (mul_nonneg (le_min zero_le_one (by linarith [hTail0_nn ω, hδ₁.le]))
        (add_nonneg hM_ψ_nn (hMom_nn ω)))) (by positivity)) (hTailk_nn ω)
    have h_pt_U : ∀ ω ∈ N_badᶜ ∩ E_C, momDiff f π Θ α θHat θStar V n (k : ℝ) ω ≤ U ω := by
      rintro ω ⟨hω_N, hω_EC⟩
      have hω_AB : ω ∈ A n ∩ (B_ev n ∩ Good_f n) := by
        by_contra hnot
        exact hω_N (subset_toMeasurable (P₀ n) _ (by rw [← compl_inter, ← compl_inter]; exact hnot))
      have hψ0_lt : ∫ h in {h : EuclideanSpace ℝ ι | r n < ‖h‖},
          ψDens α n (θHat n ω) θStar V h ∂volume < δ₁ := by
        simpa only [Real.rpow_zero, one_mul] using hψ0_small (θHat n ω) θStar hω_EC
      have hpt := pointwise_momentTVbound_on_ball hReg hn ω (θHat n ω) θStar hV
        (hr_ge_one n) hη hΘ_sub hπ_pos hω_AB.2.2.2
        (integrable_norm_rpow_mul_scaledPowerPosteriorDensity_of_le hReg hn ω θStar hk_pos.le
          (le_trans hk_le_k₀ (le_mul_of_one_le_right (Nat.cast_nonneg k₀) hp_ge_one)) (hint_in n ω))
        hω_EC rfl hω_AB.1 hω_AB.2.1 (le_trans hψ0_lt.le (min_le_left _ _))
      have h_mul_mono := mul_le_mul_of_nonneg_right (min_le_min (le_refl (1 : ℝ))
        (show 2 * (∫ h in {h : EuclideanSpace ℝ ι | r n < ‖h‖},
            ψDens α n (θHat n ω) θStar V h ∂volume) + 2 * Tail_φ0 ω ≤
          2 * δ₁ + 2 * Tail_φ0 ω by linarith)) (add_nonneg hM_ψ_nn (hMom_nn ω))
      have hψk_le := (hψk_small (θHat n ω) θStar hω_EC).le
      dsimp only [U, Mom_φ, Tail_φ0, Tail_φk] at h_mul_mono ⊢; linarith
    have h_int_U : ∫ ω, U ω ∂(P₀ n) = η * M_ψ + η * (∫ ω, Mom_φ ω ∂(P₀ n)) +
        (∫ ω, min 1 (2 * δ₁ + 2 * Tail_φ0 ω) * (M_ψ + Mom_φ ω) ∂(P₀ n)) +
        ε / 12 + ∫ ω, Tail_φk ω ∂(P₀ n) := by
      have hi1 : Integrable (fun ω ↦ η * M_ψ + η * Mom_φ ω) (P₀ n) :=
        (integrable_const (η * M_ψ)).add (hint_Mom.const_mul η)
      have hi2 : Integrable (fun ω ↦ η * M_ψ + η * Mom_φ ω +
          min 1 (2 * δ₁ + 2 * Tail_φ0 ω) * (M_ψ + Mom_φ ω)) (P₀ n) := hi1.add hint_mm
      have hi3 : Integrable (fun ω ↦ η * M_ψ + η * Mom_φ ω +
          min 1 (2 * δ₁ + 2 * Tail_φ0 ω) * (M_ψ + Mom_φ ω) + ε / 12) (P₀ n) :=
        hi2.add (integrable_const (ε / 12))
      dsimp only [U]
      rw [integral_add hi3 hint_Tailk, integral_add hi2 (integrable_const _),
        integral_add hi1 hint_mm, integral_add (integrable_const _) (hint_Mom.const_mul η),
        integral_const, integral_const, smul_eq_mul, smul_eq_mul, probReal_univ, one_mul, one_mul,
        integral_const_mul]
    have h1_lt : η * M_ψ < ε / 12 :=
      ((mul_le_mul_of_nonneg_right (min_le_left _ _) hM_ψ_nn).trans_lt
        (mul_lt_mul_of_pos_left (lt_add_one M_ψ) (by positivity))).trans_eq
        (by field_simp [show M_ψ + 1 ≠ 0 by linarith])
    have h2_lt : η * (∫ ω, Mom_φ ω ∂(P₀ n)) < ε / 12 :=
      (((mul_le_mul_of_nonneg_left hMom_int_le hη.le).trans
        (mul_le_mul_of_nonneg_right (min_le_right _ _) (by linarith))).trans_lt
        (mul_lt_mul_of_pos_left (lt_add_one (1 + M)) (by positivity))).trans_eq
        (by field_simp [show 1 + M + 1 ≠ 0 by linarith])
    have h3_lt : 2 * (δ₁ + δ₃) * (M_ψ + B_mm) < ε / 6 := by
      have hB_mm_nn : 0 ≤ B_mm := by positivity
      have hδ₁_le : δ₁ ≤ ε / (24 * (M_ψ + B_mm + 1)) := min_le_right _ _
      have h_half : ε / (24 * (M_ψ + B_mm + 1)) + ε / (24 * (M_ψ + B_mm + 1)) =
          ε / (12 * (M_ψ + B_mm + 1)) := by
        field_simp [show M_ψ + B_mm + 1 ≠ 0 by linarith]; norm_num
      have hδ_sum : δ₁ + δ₃ ≤ ε / (12 * (M_ψ + B_mm + 1)) := by dsimp only [δ₃] at *; linarith
      calc 2 * (δ₁ + δ₃) * (M_ψ + B_mm) ≤
            2 * (ε / (12 * (M_ψ + B_mm + 1))) * (M_ψ + B_mm) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδ_sum zero_le_two) (by linarith)
        _ < 2 * (ε / (12 * (M_ψ + B_mm + 1))) * (M_ψ + B_mm + 1) :=
            mul_lt_mul_of_pos_left (by linarith) (by positivity)
        _ = ε / 6 := by field_simp [show M_ψ + B_mm + 1 ≠ 0 by linarith]; norm_num
    rw [Measure.restrict_restrict hN_meas.compl]
    have h_set_le := setIntegral_mono_on₀ ((hint_Y n).mono_set inter_subset_right)
      hint_U.integrableOn (hN_meas.compl.nullMeasurableSet.inter (nullMeasurableSet_le
        (((hθHat n).sub aemeasurable_const).const_smul (Real.sqrt n) |>.norm) aemeasurable_const))
      h_pt_U
    have h_to_univ := setIntegral_le_integral (s := N_badᶜ ∩ E_C) hint_U (ae_of_all _ hU_nn)
    linarith
  linarith

/-- **Theorem 1** (lines 133–154): under `IsRegularStatisticalModel`
and Assumptions `(A0)`–`(A3)`, for any $k \in \mathbb{N}$ with $1 \le k \le k_0$,
$\int_{\mathbb{R}^p} \|h^{\otimes k}\|_1 |\pi_{n,\alpha}^{LAN}(h \mid X^n) - \phi_n(h)|\,dh
\to 0$ in $P_{0,n}$-probability as $n \to \infty$. -/
theorem tendstoInProbability_tensorMomentDiff
    {P₀ : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P₀ n)]
    {f : (n : ℕ) → Ω n → EuclideanSpace ℝ ι → ℝ}
    {π : EuclideanSpace ℝ ι → ℝ} {Θ : Set (EuclideanSpace ℝ ι)} {α : ℝ}
    {θHat : (n : ℕ) → Ω n → EuclideanSpace ℝ ι}
    {θStar : EuclideanSpace ℝ ι} {V V_tilde : Matrix ι ι ℝ} {k₀ k : ℕ}
    (hReg : IsRegularStatisticalModel f π Θ α)
    (hA0 : AssumptionA0 P₀ Θ θHat θStar V_tilde)
    (hA1 : AssumptionA1 π Θ θStar)
    (hA2 : AssumptionA2 P₀ f θHat θStar V)
    (hA3 : AssumptionA3 P₀ f π Θ α θStar k₀)
    (hk1 : 1 ≤ k) (hk2 : k ≤ k₀) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (P₀ n).real
      {ω | ε < ∫ h, tensorOneNorm k h *
        |scaledPowerPosteriorDensity (f n ω) π Θ α n θStar h -
          scaledLimitingGaussianDensity α n (θHat n ω) θStar V h| ∂volume})
      atTop (𝓝 0) := by
  obtain ⟨_, _, hθHat, _, _⟩ := (assumptionA0_def ..).mp hA0
  obtain ⟨hV, _, _⟩ := (assumptionA2_def ..).mp hA2
  obtain ⟨γ, hγ, _, _, hint_in, _, _⟩ := (assumptionA3_def ..).mp hA3
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  have hk_le_k₀ : (k : ℝ) ≤ (k₀ : ℝ) := Nat.cast_le.mpr hk2
  have hp_ge_one : (1 : ℝ) ≤ 1 + γ := by linarith
  refine tendsto_order.mpr ⟨fun a ha ↦ Eventually.of_forall fun n ↦
    lt_of_lt_of_le ha measureReal_nonneg, fun δ hδ ↦ ?_⟩
  obtain ⟨C, hC, h_tight⟩ := exists_bound_eventually_measureReal_norm_gt_lt hA0 (half_pos hδ)
  have h_exp : Tendsto (fun n ↦ ∫ ω in {ω | ‖Real.sqrt n • (θHat n ω - θStar)‖ ≤ C},
      momDiff f π Θ α θHat θStar V n (k : ℝ) ω ∂(P₀ n)) atTop (𝓝 0) :=
    tendsto_expectation_restricted_momentDiff hReg hθHat hA1 hA2 hA3 hk1 hk2 hC
  let p_card : ℝ := (Fintype.card ι : ℝ) ^ ((k : ℝ) / 2)
  have hp_card_nn : 0 ≤ p_card := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have h_exp_scaled : Tendsto (fun n ↦ p_card *
      ∫ ω in {ω | ‖Real.sqrt n • (θHat n ω - θStar)‖ ≤ C},
        momDiff f π Θ α θHat θStar V n (k : ℝ) ω ∂(P₀ n))
      atTop (𝓝 0) := by simpa using Tendsto.const_mul p_card h_exp
  filter_upwards [eventually_ge_atTop 1, h_tight,
    h_exp_scaled.eventually (eventually_lt_nhds (mul_pos hε (half_pos hδ)))] with
    n hn h_out_small h_in_small
  let Z₀ : Ω n → ℝ := fun ω ↦ ∫ h, tensorOneNorm k h *
    |φDens f π Θ α n ω θStar h - ψDens α n (θHat n ω) θStar V h| ∂volume
  let Y := momDiff f π Θ α θHat θStar V n (k : ℝ)
  let E_C : Set (Ω n) := {ω | ‖Real.sqrt n • (θHat n ω - θStar)‖ ≤ C}
  have h_sub : {ω | ε < Z₀ ω} ⊆
      ({ω | ε < Z₀ ω} ∩ E_C) ∪ {ω | C < ‖Real.sqrt n • (θHat n ω - θStar)‖} := fun ω hω ↦ by
    by_cases hCω : ‖Real.sqrt n • (θHat n ω - θStar)‖ ≤ C
    · exact Or.inl ⟨hω, hCω⟩
    · exact Or.inr (not_le.mp hCω)
  have h_good_le : (P₀ n).real ({ω | ε < Z₀ ω} ∩ E_C) < δ / 2 := by
    have hZ₀_le : ∀ ω, Z₀ ω ≤ p_card * Y ω := fun ω ↦
      integral_tensorOneNorm_mul_abs_sub_le hReg n ω (θHat n ω) θStar hV k
        (integrable_norm_rpow_mul_scaledPowerPosteriorDensity_of_le hReg hn ω θStar hk_pos.le
          (le_trans hk_le_k₀ (le_mul_of_one_le_right (Nat.cast_nonneg k₀) hp_ge_one)) (hint_in n ω))
    have h_sub2 : {ω | ε < Z₀ ω} ∩ E_C ⊆ {ω | ε ≤ p_card * Y ω} ∩ E_C := by
      rintro ω ⟨hω1, hω2⟩; exact ⟨le_of_lt (lt_of_lt_of_le hω1 (hZ₀_le ω)), hω2⟩
    have hm_Y := (aemeasurable_momDiff hReg n (hθHat n) θStar V (k : ℝ) hk_pos.le).const_mul p_card
    have h_meas_eq : (P₀ n).real ({ω | ε ≤ p_card * Y ω} ∩ E_C) =
        ((P₀ n).restrict E_C).real {ω | ε ≤ p_card * Y ω} := by
      simp only [Measure.real]; exact congrArg ENNReal.toReal
        (Measure.restrict_apply₀ (nullMeasurableSet_le aemeasurable_const hm_Y.restrict)).symm
    obtain ⟨γu, hγu, _, _, hint_u, _⟩ := uniform_rpow_moment_bound hReg hV hθHat hA3 hk1 hk2 hC.le
    have hint_Y_EC := integrableOn_momDiff hReg hθHat hk1 hγu n (hint_u n)
    have h_markov := mul_meas_ge_le_integral_of_nonneg (μ := (P₀ n).restrict E_C)
      (ae_of_all _ fun ω ↦ mul_nonneg hp_card_nn (momDiff_nonneg _ _ _))
      (hint_Y_EC.const_mul p_card) ε
    dsimp only [Y] at h_meas_eq; rw [integral_const_mul, ← h_meas_eq] at h_markov
    exact (mul_lt_mul_iff_right₀ hε).mp (lt_of_le_of_lt
      ((mul_le_mul_of_nonneg_left (measureReal_mono h_sub2) hε.le).trans h_markov) h_in_small)
  have h_tot := (measureReal_mono h_sub).trans
    (measureReal_union_le (μ := P₀ n) ({ω | ε < Z₀ ω} ∩ E_C)
      {ω | C < ‖Real.sqrt n • (θHat n ω - θStar)‖})
  linarith

end MomentConvergence

end Papers.arxiv_2310_07900
