module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Bildhauer, Martin Fuchs,
   "Splitting-type variational problems with asymmetrical growth conditions", arXiv:2301.01072,
   https://arxiv.org/abs/2301.01072. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_01072.Assumptions
public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import TauCeti.Analysis.Sobolev.W1p.Zero

import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.LocallyConvex.Mazur
import TauCeti.Analysis.Sobolev.Mollification.Interior
import TauCeti.Analysis.Sobolev.W1p.Restriction
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity

/-!
# Regularization Mollification, Weak Lower Semicontinuity, and Fatou Limit Passage

Core mollification and lower-semicontinuity machinery for Section 3 (`Lemma 3.1`) of Bildhauer &
Fuchs (`arXiv:2301.01072v1`):

1. `integrableOn_and_integral_le_of_ae_tendsto_gradient`: Fatou limit passage for the weighted
   higher-integrability functionals $\int_V f_i(\partial_i u_m)\Gamma^{1+\gamma}(|\partial_i u_m|)
   \eta^{2k}\,dx \le C$.
2. `exists_mollified_seq_of_energy_class`: for a bounded local-energy Sobolev function
   $u \in E_f(\Omega) \cap L^\infty(\Omega)$ and a ball $D = B_R(x_0) \Subset \Omega$, proves
   $u|_D \in W^{1,q}(D)$ for any $1 < q \le \min_i \underline{q}_i$ and constructs smooth
   mollifications $\varphi_m \in C^\infty(\mathbb{R}^n)$ with $|\varphi_m| \le M_0$ on
   $\overline{D}$, $\varphi_m \to u$ strongly in $W^{1,q}(D)$, and
   $\int_D f(\nabla \varphi_m)\,dx \to \int_D f(\nabla u)\,dx$.
3. Shared helpers (`strictConvexOn_of_regularGrowth`, `norm_rpow_le_splittingIntegrand`,
   `splittingEnergy_weak_lsc`) reused by `RegularizationLimit.lean`.

## Source correspondence

* `asymmetrical_splitting.tex` (`arXiv:2301.01072v1`):
  - Section 3 (`\label{regular}`, `Lemma \ref{regular lem 1}`, `(\ref{regular 1})`):
    `exists_mollified_seq_of_energy_class`, `integrableOn_and_integral_le_of_ae_tendsto_gradient`,
    `splittingEnergy_weak_lsc`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped ContDiff Convolution Distributions ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2301_01072

section SharedHelpers

private lemma continuous_piLp_apply_rm {n : ℕ} (j : Fin n) :
    Continuous (fun Z : EuclideanSpace ℝ (Fin n) ↦ Z j) :=
  (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) j).continuous

/-- Strict convexity of a regular-growth component $f_i$ from $f_i'' > 0$. -/
theorem strictConvexOn_of_regularGrowth {fi : ℝ → ℝ} {d th qP qN : ℝ}
    (hfi : IsRegularGrowthComponent fi d th qP qN) : StrictConvexOn ℝ univ fi :=
  strictConvexOn_of_deriv2_pos convex_univ hfi.contDiff.continuous.continuousOn
    fun x _ ↦ by simpa only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply,
      id_eq] using hfi.secondDeriv_pos x

/-- General Fatou limit passage for nonnegative real-valued functions on a set `s`. -/
theorem integrableOn_and_integral_le_of_ae_tendsto_of_nonneg {E : Type*} [MeasurableSpace E]
    {μ : Measure E} {s : Set E} {g : ℕ → E → ℝ} {g_lim : E → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hmeas : ∀ m, AEStronglyMeasurable (g m) (μ.restrict s))
    (hg0 : ∀ m, ∀ᵐ x ∂μ.restrict s, 0 ≤ g m x)
    (hf0 : ∀ᵐ x ∂μ.restrict s, 0 ≤ g_lim x)
    (hae : ∀ᵐ x ∂μ.restrict s, Tendsto (fun m ↦ g m x) atTop (𝓝 (g_lim x)))
    (hbound : ∀ m, IntegrableOn (g m) s μ ∧ (∫ x in s, g m x ∂μ) ≤ C) :
    IntegrableOn g_lim s μ ∧ (∫ x in s, g_lim x ∂μ) ≤ C := by
  have hlim_aesm : AEStronglyMeasurable g_lim (μ.restrict s) :=
    aestronglyMeasurable_of_tendsto_ae atTop hmeas hae
  have hlint_le : ∀ m, (∫⁻ x in s, ENNReal.ofReal (g m x) ∂μ) ≤ ENNReal.ofReal C := fun m ↦ by
    rw [← ofReal_integral_eq_lintegral_ofReal (hbound m).1 (hg0 m)]
    exact ENNReal.ofReal_le_ofReal (hbound m).2
  have hfatou : (∫⁻ x in s, ENNReal.ofReal (g_lim x) ∂μ) ≤ ENNReal.ofReal C := by
    have hae_liminf : (fun x ↦ ENNReal.ofReal (g_lim x)) =ᵐ[μ.restrict s]
        fun x ↦ liminf (fun m ↦ ENNReal.ofReal (g m x)) atTop := by
      filter_upwards [hae] with x hx
      exact ((ENNReal.continuous_ofReal.continuousAt.tendsto.comp hx).liminf_eq).symm
    calc
      (∫⁻ x in s, ENNReal.ofReal (g_lim x) ∂μ)
        = ∫⁻ x in s, liminf (fun m ↦ ENNReal.ofReal (g m x)) atTop ∂μ :=
            lintegral_congr_ae hae_liminf
      _ ≤ liminf (fun m ↦ ∫⁻ x in s, ENNReal.ofReal (g m x) ∂μ) atTop :=
            lintegral_liminf_le' fun m ↦ (hmeas m).aemeasurable.ennreal_ofReal
      _ ≤ ENNReal.ofReal C := liminf_le_of_le ⟨0, Filter.Eventually.of_forall fun _ ↦ bot_le⟩
            fun b hb ↦ by
              obtain ⟨m, hm⟩ := hb.exists
              exact hm.trans (hlint_le m)
  have hfin : HasFiniteIntegral g_lim (μ.restrict s) := by
    rw [hasFiniteIntegral_iff_ofReal hf0]
    exact hfatou.trans_lt ENNReal.ofReal_lt_top
  have hint : IntegrableOn g_lim s μ := ⟨hlim_aesm, hfin⟩
  refine ⟨hint, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff hC, ofReal_integral_eq_lintegral_ofReal hint hf0]
  exact hfatou

/-- Coercivity of `splittingIntegrand f`: `‖Z‖ ^ q ≤ C * (1 + splittingIntegrand f Z)`. -/
theorem norm_rpow_le_splittingIntegrand {n : ℕ}
    {f : Fin n → ℝ → ℝ} {delta theta qPos qNeg : Fin n → ℝ}
    (hf : ∀ i : Fin n, IsRegularGrowthComponent (f i) (delta i) (theta i) (qPos i) (qNeg i))
    {q : ℝ} (hq1 : 1 < q) (hq_le : ∀ i : Fin n, q ≤ qLower (qPos i) (qNeg i)) :
    ∃ C > (0 : ℝ), ∀ Z : EuclideanSpace ℝ (Fin n), ‖Z‖ ^ q ≤ C * (1 + splittingIntegrand f Z) := by
  have hq0 : 0 < q := zero_lt_one.trans hq1
  have hcoord : ∀ i : Fin n, ∃ Ci > (0 : ℝ), ∀ t : ℝ, |t| ^ q ≤ Ci * (1 + f i t) := fun i ↦ by
    have hspec := (isRegularGrowthComponent_def (f i) (delta i) (theta i) (qPos i) (qNeg i)).mp
      (hf i)
    obtain ⟨hfi0, _, _, _, _, _, _, _, _, _, _, _, ⟨c4, hc4, _, _, T3, hT3, hasym⟩⟩ := hspec
    let Ci : ℝ := max (T3 ^ q) c4⁻¹
    have hCi : 0 < Ci := lt_of_lt_of_le (inv_pos.mpr hc4) (le_max_right _ _)
    refine ⟨Ci, hCi, fun t ↦ ?_⟩
    by_cases ht : T3 ≤ |t|
    · obtain ⟨hlo, _⟩ := hasym t ht
      have h1 : |t| ^ q ≤ gammaWeight |t| ^ (q / 2) := by
        have hsq : |t| ^ q = (|t| ^ 2) ^ (q / 2) := by
          rw [← Real.rpow_natCast |t| 2, ← Real.rpow_mul (abs_nonneg t)]
          congr 1; push_cast; ring
        rw [hsq, gammaWeight_abs]
        exact Real.rpow_le_rpow (sq_nonneg _) (by rw [sq_abs]; exact sq_le_gammaWeight t)
          (by positivity)
      have h2 : gammaWeight |t| ^ (q / 2) ≤ gammaAsymPow (qPos i) (qNeg i) t :=
        (gammaWeight_rpow_le_gammaWeight_rpow (div_le_div_of_nonneg_right (hq_le i) zero_le_two)
          |t|).trans (gammaWeight_qLower_le_gammaAsymPow (qPos i) (qNeg i) t)
      have h3 : gammaAsymPow (qPos i) (qNeg i) t ≤ c4⁻¹ * f i t := by
        rw [← div_eq_inv_mul, le_div_iff₀ hc4]; linarith
      calc
        |t| ^ q ≤ c4⁻¹ * f i t := (h1.trans h2).trans h3
        _ ≤ Ci * (1 + f i t) := mul_le_mul (le_max_right _ _) (by linarith) (hfi0 t) hCi.le
    · push Not at ht
      have h1 : |t| ^ q ≤ T3 ^ q := Real.rpow_le_rpow (abs_nonneg t) ht.le hq0.le
      calc
        |t| ^ q ≤ T3 ^ q * 1 := by rw [mul_one]; exact h1
        _ ≤ Ci * (1 + f i t) :=
          mul_le_mul (le_max_left _ _) (by linarith [hfi0 t]) zero_le_one hCi.le
  choose Ci hCi hCi_spec using hcoord
  rcases n with _ | m
  · refine ⟨1, zero_lt_one, fun Z ↦ ?_⟩
    have hZ0 : Z = 0 := Subsingleton.elim Z 0
    rw [hZ0, norm_zero, Real.zero_rpow hq0.ne', one_mul]
    exact add_nonneg zero_le_one (splittingIntegrand_nonneg (fun i ↦ (hf i).nonneg) 0)
  · let Cmax : ℝ := Finset.univ.sup' Finset.univ_nonempty Ci
    have hCmax : 0 < Cmax := lt_of_lt_of_le (hCi 0) (Finset.le_sup' Ci (Finset.mem_univ 0))
    let C : ℝ := ((m + 1 : ℕ) : ℝ) ^ (q / 2) * Cmax * ((m + 1 : ℕ) : ℝ)
    have hC : 0 < C := by positivity
    refine ⟨C, hC, fun Z ↦ ?_⟩
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ (fun i : Fin (m + 1) ↦ |Z i|)
      Finset.univ_nonempty
    have hnorm_sq : ‖Z‖ ^ 2 ≤ ((m + 1 : ℕ) : ℝ) * |Z i₀| ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      calc
        ∑ i : Fin (m + 1), ‖Z i‖ ^ 2
          ≤ ∑ _i : Fin (m + 1), |Z i₀| ^ 2 := Finset.sum_le_sum fun i _ ↦ by
              rw [Real.norm_eq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) (hi₀ i (Finset.mem_univ i)) 2
        _ = ((m + 1 : ℕ) : ℝ) * |Z i₀| ^ 2 := by simp
    have hnorm_q : ‖Z‖ ^ q ≤ ((m + 1 : ℕ) : ℝ) ^ (q / 2) * |Z i₀| ^ q := by
      have h1 : ‖Z‖ ^ q = (‖Z‖ ^ 2) ^ (q / 2) := by
        rw [← Real.rpow_natCast ‖Z‖ 2, ← Real.rpow_mul (norm_nonneg Z)]
        congr 1; push_cast; ring
      have h2 : |Z i₀| ^ q = (|Z i₀| ^ 2) ^ (q / 2) := by
        rw [← Real.rpow_natCast |Z i₀| 2, ← Real.rpow_mul (abs_nonneg _)]
        congr 1; push_cast; ring
      rw [h1, h2, ← Real.mul_rpow (Nat.cast_nonneg _) (sq_nonneg _)]
      exact Real.rpow_le_rpow (sq_nonneg _) hnorm_sq (by positivity)
    have hsum_q : |Z i₀| ^ q ≤ Cmax * (((m + 1 : ℕ) : ℝ) + splittingIntegrand f Z) := by
      have hle_sum : |Z i₀| ^ q ≤ ∑ i : Fin (m + 1), |Z i| ^ q :=
        Finset.single_le_sum (fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) _) (Finset.mem_univ i₀)
      calc
        |Z i₀| ^ q ≤ ∑ i : Fin (m + 1), Ci i * (1 + f i (Z i)) :=
            hle_sum.trans (Finset.sum_le_sum fun i _ ↦ hCi_spec i (Z i))
        _ ≤ ∑ i : Fin (m + 1), Cmax * (1 + f i (Z i)) :=
            Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
              (Finset.le_sup' Ci (Finset.mem_univ i)) (by linarith [(hf i).nonneg (Z i)])
        _ = Cmax * (((m + 1 : ℕ) : ℝ) + splittingIntegrand f Z) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul, mul_one, splittingIntegrand_def]
    have h1_le : ((m + 1 : ℕ) : ℝ) + splittingIntegrand f Z ≤
        ((m + 1 : ℕ) : ℝ) * (1 + splittingIntegrand f Z) := by
      have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
      have hsf : 0 ≤ splittingIntegrand f Z := splittingIntegrand_nonneg (fun i ↦ (hf i).nonneg) Z
      nlinarith
    calc
      ‖Z‖ ^ q ≤ ((m + 1 : ℕ) : ℝ) ^ (q / 2) *
            (Cmax * (((m + 1 : ℕ) : ℝ) * (1 + splittingIntegrand f Z))) :=
          hnorm_q.trans (mul_le_mul_of_nonneg_left (hsum_q.trans
            (mul_le_mul_of_nonneg_left h1_le hCmax.le)) (by positivity))
      _ = C * (1 + splittingIntegrand f Z) := by dsimp [C]; ring

/-- Weak lower semicontinuity of `∫_D splittingIntegrand f (∇ w)` on `W^{1,q}(D)` via Mazur's
lemma and Fatou's lemma. -/
theorem splittingEnergy_weak_lsc {n : ℕ}
    {f : Fin n → ℝ → ℝ} {delta theta qPos qNeg : Fin n → ℝ}
    (hf : ∀ i : Fin n, IsRegularGrowthComponent (f i) (delta i) (theta i) (qPos i) (qNeg i))
    {D : Opens (EuclideanSpace ℝ (Fin n))}
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq0 : q ≠ 0)
    {w_seq : ℕ → W1p volume D q} {w : W1p volume D q}
    (hweak : Tendsto (fun m ↦ toWeakSpace ℝ (W1p volume D q) (w_seq m)) atTop
      (𝓝 (toWeakSpace ℝ (W1p volume D q) w)))
    {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ m, IntegrableOn (fun x ↦ splittingIntegrand f (W1p.gradient (w_seq m) x))
        (D : Set (EuclideanSpace ℝ (Fin n))) volume ∧
      (∫ x in (D : Set (EuclideanSpace ℝ (Fin n))),
        splittingIntegrand f (W1p.gradient (w_seq m) x)) ≤ M) :
    IntegrableOn (fun x ↦ splittingIntegrand f (W1p.gradient w x))
      (D : Set (EuclideanSpace ℝ (Fin n))) volume ∧
    (∫ x in (D : Set (EuclideanSpace ℝ (Fin n))),
      splittingIntegrand f (W1p.gradient w x)) ≤ M := by
  let E := EuclideanSpace ℝ (Fin n)
  let Ds : Set E := D
  have hf_conv : ConvexOn ℝ univ (splittingIntegrand f) :=
    convexOn_splittingIntegrand fun i ↦ (strictConvexOn_of_regularGrowth (hf i)).convexOn
  have hf_cont : Continuous (splittingIntegrand f) :=
    (contDiff_splittingIntegrand fun i ↦ (hf i).contDiff).continuous
  obtain ⟨s, c, hc_nn, hc_sum, hz_tendsto⟩ :=
    TauCeti.exists_tendsto_sum_smul_of_tendsto_weak hweak
  let z : ℕ → W1p volume D q := fun k ↦ ∑ j ∈ s k, c k j • w_seq (k + j)
  have hgrad_tendsto : Tendsto (fun k ↦ eLpNorm
      ((W1p.gradient (z k) : E → E) - (W1p.gradient w : E → E)) q (volume.restrict Ds))
      atTop (𝓝 0) := by
    have hgrad_norm : Tendsto (fun k ↦ ‖W1p.gradient (z k) - W1p.gradient w‖) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k ↦ ‖z k - w‖) atTop (𝓝 0) :=
        tendsto_iff_norm_sub_tendsto_zero.mp hz_tendsto
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) h1
      rw [← W1p.gradient_sub, W1p.gradient_coe]
      exact Sobolev1JetLp.norm_gradient_le ((z k - w : W1p volume D q) : Sobolev1JetLp volume D q)
    have h2 := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hgrad_norm
    rw [ENNReal.ofReal_zero] at h2
    refine h2.congr fun k ↦ ?_
    dsimp only [Function.comp_apply]
    rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
    exact eLpNorm_congr_ae (Lp.coeFn_sub _ _)
  have hmeas_conv : TendstoInMeasure (volume.restrict Ds) (fun k x ↦ W1p.gradient (z k) x)
      atTop (fun x ↦ W1p.gradient w x) :=
    tendstoInMeasure_of_tendsto_eLpNorm hq0 hgrad_tendsto
  obtain ⟨τ, _, hτ_ae⟩ := hmeas_conv.exists_seq_tendsto_ae
  have hz_bound : ∀ k,
    IntegrableOn (fun x ↦ splittingIntegrand f (W1p.gradient (z k) x)) Ds volume ∧
      (∫ x in Ds, splittingIntegrand f (W1p.gradient (z k) x)) ≤ M := fun k ↦ by
    have hgrad_z_ae : ∀ᵐ x ∂volume.restrict Ds,
        W1p.gradient (z k) x = ∑ j ∈ s k, c k j • W1p.gradient (w_seq (k + j)) x := by
      have hmap : W1p.gradient (z k) = ∑ j ∈ s k, c k j • W1p.gradient (w_seq (k + j)) := by
        dsimp [z]
        rw [← W1p.gradientL_apply, map_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_smul, W1p.gradientL_apply]
      rw [hmap]
      induction (s k) using Finset.cons_induction with
      | empty =>
        filter_upwards [Lp.coeFn_zero E q (volume.restrict Ds)] with x hx
        simp only [Finset.sum_empty]
        exact hx
      | cons a s' ha ih =>
        rw [Finset.sum_cons]
        filter_upwards [Lp.coeFn_add (c k a • W1p.gradient (w_seq (k + a)))
            (∑ j ∈ s', c k j • W1p.gradient (w_seq (k + j))),
          Lp.coeFn_smul (c k a) (W1p.gradient (w_seq (k + a))), ih] with x hadd hsmul hsum
        rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, hsum, Finset.sum_cons]
    have hsum_int_all : ∀ t : Finset ℕ,
        IntegrableOn
          (fun x ↦ ∑ j ∈ t, c k j * splittingIntegrand f (W1p.gradient (w_seq (k + j)) x))
          Ds volume ∧
        (∫ x in Ds, ∑ j ∈ t, c k j * splittingIntegrand f (W1p.gradient (w_seq (k + j)) x)) =
          ∑ j ∈ t, c k j * ∫ x in Ds, splittingIntegrand f (W1p.gradient (w_seq (k + j)) x) := by
      classical
      intro t
      induction t using Finset.induction_on with
      | empty => simp
      | insert a s' ha ih =>
        simp only [Finset.sum_insert ha]
        exact ⟨((hbound (k + a)).1.const_mul (c k a)).add ih.1,
          by rw [integral_add ((hbound (k + a)).1.const_mul (c k a)) ih.1,
            integral_const_mul, ih.2]⟩
    have hdom_int := (hsum_int_all (s k)).1
    have hpt_ae : ∀ᵐ x ∂volume.restrict Ds,
        splittingIntegrand f (W1p.gradient (z k) x) ≤
          ∑ j ∈ s k, c k j * splittingIntegrand f (W1p.gradient (w_seq (k + j)) x) := by
      filter_upwards [hgrad_z_ae] with x hx
      rw [hx]
      simpa only [smul_eq_mul] using
        hf_conv.map_sum_le (fun j hj ↦ hc_nn k j hj) (hc_sum k) (fun _ _ ↦ mem_univ _)
    have hint_zk : IntegrableOn (fun x ↦ splittingIntegrand f (W1p.gradient (z k) x))
        Ds volume := by
      refine hdom_int.mono' (hf_cont.comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable (W1p.gradient (z k)))) ?_
      filter_upwards [hpt_ae] with x hx
      rw [Real.norm_of_nonneg (splittingIntegrand_nonneg (fun i ↦ (hf i).nonneg) _)]
      exact hx
    refine ⟨hint_zk, ?_⟩
    calc
      (∫ x in Ds, splittingIntegrand f (W1p.gradient (z k) x))
        ≤ ∫ x in Ds, ∑ j ∈ s k, c k j *
            splittingIntegrand f (W1p.gradient (w_seq (k + j)) x) :=
            integral_mono_ae hint_zk hdom_int hpt_ae
      _ = ∑ j ∈ s k, c k j *
            ∫ x in Ds, splittingIntegrand f (W1p.gradient (w_seq (k + j)) x) :=
            (hsum_int_all (s k)).2
      _ ≤ ∑ j ∈ s k, c k j * M := Finset.sum_le_sum fun j hj ↦
            mul_le_mul_of_nonneg_left (hbound (k + j)).2 (hc_nn k j hj)
      _ = M := by rw [← Finset.sum_mul, hc_sum k, one_mul]
  exact integrableOn_and_integral_le_of_ae_tendsto_of_nonneg hM
    (fun k ↦ hf_cont.comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable (W1p.gradient (z (τ k)))))
    (fun k ↦ Filter.Eventually.of_forall fun _ ↦
      splittingIntegrand_nonneg (fun i ↦ (hf i).nonneg) _)
    (Filter.Eventually.of_forall fun _ ↦ splittingIntegrand_nonneg (fun i ↦ (hf i).nonneg) _)
    (by filter_upwards [hτ_ae] with x hx; exact hf_cont.continuousAt.tendsto.comp hx)
    (fun k ↦ hz_bound (τ k))

private lemma lintegral_finset_sum_aem {E ι : Type*} [MeasurableSpace E] {μ : Measure E}
    (s : Finset ι) {g : ι → E → ℝ≥0∞} (hg : ∀ i ∈ s, AEMeasurable (g i) μ) :
    (∫⁻ x, ∑ i ∈ s, g i x ∂μ) = ∑ i ∈ s, ∫⁻ x, g i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s' ha ih =>
    simp only [Finset.sum_insert ha]
    rw [lintegral_add_left' (hg a (Finset.mem_insert_self a s')),
      ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)]

/-- Jensen + Tonelli energy bound for mollifying `u` on `D = ball x₀ R` by a normalized bump of
outer radius `r` when `ball x₀ (R + r) ⊆ Ω`. -/
private lemma convex_mollification_energy_le {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {f : Fin n → ℝ → ℝ} {delta theta qPos qNeg : Fin n → ℝ}
    (hf : ∀ i : Fin n, IsRegularGrowthComponent (f i) (delta i) (theta i) (qPos i) (qNeg i))
    {u : W1p volume Ω 1} (hE : IsInEnergyClass f Ω u)
    {x₀ : EuclideanSpace ℝ (Fin n)} {R : ℝ}
    {bump : ContDiffBump (0 : EuclideanSpace ℝ (Fin n))}
    (hball_sub : Metric.ball x₀ (R + bump.rOut) ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ_grad : ∀ x ∈ Metric.ball x₀ R,
      gradient φ x = (bump.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        ((Ω : Set (EuclideanSpace ℝ (Fin n))).indicator (W1p.gradient u))) x) :
    (∫ x in Metric.ball x₀ R, splittingIntegrand f (gradient φ x)) ≤
      ∫ z in Metric.ball x₀ (R + bump.rOut), splittingIntegrand f (W1p.gradient u z) := by
  let E := EuclideanSpace ℝ (Fin n)
  let Ds : Set E := Metric.ball x₀ R
  let Bs : Set E := Metric.ball x₀ (R + bump.rOut)
  let ρ : E → ℝ := bump.normed volume
  have hρ_nn : ∀ t, 0 ≤ ρ t := bump.nonneg_normed
  have hρ_int : ∫ t, ρ t = 1 := bump.integral_normed
  have hρ_cont : Continuous ρ := (bump.contDiff_normed (n := (⊤ : ℕ∞))).continuous
  have hρ_meas : Measurable ρ := hρ_cont.measurable
  have hρ_ofReal_meas : Measurable (fun t ↦ ENNReal.ofReal (ρ t)) :=
    ENNReal.measurable_ofReal.comp hρ_meas
  let ν : Measure E := volume.withDensity (fun t ↦ ENNReal.ofReal (ρ t))
  have hν_prob : IsProbabilityMeasure ν := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal bump.integrable_normed
        (Filter.Eventually.of_forall hρ_nn), hρ_int, ENNReal.ofReal_one]
  have hE_Ω : IntegrableOn (fun z ↦ splittingIntegrand f (W1p.gradient u z)) (Ω : Set E) volume :=
    (isInEnergyClass_def f Ω u).mp hE
  have hE_Bs : IntegrableOn (fun z ↦ splittingIntegrand f (W1p.gradient u z)) Bs volume :=
    hE_Ω.mono_set hball_sub
  have hu_grad_int_Ω : Integrable (fun z ↦ W1p.gradient u z) (volume.restrict (Ω : Set E)) :=
    memLp_one_iff_integrable.mp (Lp.memLp (W1p.gradient u))
  have hu_grad_ind_int : Integrable ((Ω : Set E).indicator (W1p.gradient u)) volume :=
    (integrable_indicator_iff Ω.isOpen.measurableSet).mpr hu_grad_int_Ω
  have hcoord_lint : ∀ i : Fin n,
      (∫⁻ x in Ds, ENNReal.ofReal (f i (gradient φ x i))) ≤
        ∫⁻ z in Bs, ENNReal.ofReal (f i (W1p.gradient u z i)) := fun i ↦ by
    let g_i : E → ℝ := (Ω : Set E).indicator (fun z ↦ W1p.gradient u z i)
    have hgi_int : Integrable g_i volume := by
      have h1 : IntegrableOn (fun z ↦ W1p.gradient u z i) (Ω : Set E) volume :=
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) i).integrable_comp hu_grad_int_Ω
      exact (integrable_indicator_iff Ω.isOpen.measurableSet).mpr h1
    have hfi_int_Ω : IntegrableOn (fun z ↦ f i (W1p.gradient u z i)) (Ω : Set E) volume := by
      refine hE_Ω.mono' ((hf i).contDiff.continuous.comp_aestronglyMeasurable
        ((continuous_piLp_apply_rm i).comp_aestronglyMeasurable
          (Lp.aestronglyMeasurable (W1p.gradient u)))) ?_
      filter_upwards with z
      rw [Real.norm_of_nonneg ((hf i).nonneg _), splittingIntegrand_def]
      exact Finset.single_le_sum (fun m _ ↦ (hf m).nonneg _) (Finset.mem_univ i)
    have hfi_Bs : IntegrableOn (fun z ↦ f i (W1p.gradient u z i)) Bs volume :=
      hfi_int_Ω.mono_set hball_sub
    have hF_aem : AEMeasurable
        (fun p : E × E ↦ ENNReal.ofReal (ρ p.2) * ENNReal.ofReal (f i (g_i (p.1 - p.2))))
        ((volume.restrict Ds).prod volume) := by
      have h1 : AEMeasurable (fun p : E × E ↦ ENNReal.ofReal (ρ p.2))
          ((volume.restrict Ds).prod volume) :=
        (hρ_ofReal_meas.comp measurable_snd).aemeasurable
      have h2_full : AEMeasurable (fun p : E × E ↦ g_i (p.1 - p.2)) (volume.prod volume) :=
        hgi_int.aemeasurable.comp_quasiMeasurePreserving
          (Measure.quasiMeasurePreserving_fst.comp
            (measurePreserving_sub_prod (volume : Measure E)
              (volume : Measure E)).quasiMeasurePreserving)
      have h2 : AEMeasurable (fun p : E × E ↦ ENNReal.ofReal (f i (g_i (p.1 - p.2))))
          ((volume.restrict Ds).prod volume) :=
        (ENNReal.measurable_ofReal.comp (hf i).contDiff.continuous.measurable).comp_aemeasurable
          (h2_full.mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl))
      exact h1.mul h2
    have hswap : (∫⁻ x in Ds, ∫⁻ t, ENNReal.ofReal (ρ t) *
          ENNReal.ofReal (f i (g_i (x - t)))) ≤
        ∫⁻ z in Bs, ENNReal.ofReal (f i (W1p.gradient u z i)) := by
      rw [lintegral_lintegral_swap hF_aem]
      have hinner : ∀ t : E,
          ENNReal.ofReal (ρ t) * (∫⁻ x in Ds, ENNReal.ofReal (f i (g_i (x - t)))) ≤
            ENNReal.ofReal (ρ t) * ∫⁻ z in Bs, ENNReal.ofReal (f i (W1p.gradient u z i)) := by
        intro t
        by_cases ht : t ∈ Function.support ρ
        · have ht_ball : ‖t‖ < bump.rOut := by
            rw [bump.support_normed_eq, mem_ball_zero_iff] at ht
            exact ht
          have hshift_sub : (fun x ↦ x - t) '' Ds ⊆ Bs := by
            rintro _ ⟨x, hx, rfl⟩
            simp only [Ds, Bs, mem_ball, dist_eq_norm] at hx ⊢
            calc
              ‖x - t - x₀‖ = ‖(x - x₀) - t‖ := by congr 1; abel
              _ ≤ ‖x - x₀‖ + ‖t‖ := norm_sub_le _ _
              _ < R + bump.rOut := add_lt_add hx ht_ball
          have hle_Bs : (∫⁻ x in Ds, ENNReal.ofReal (f i (g_i (x - t)))) ≤
              ∫⁻ z in Bs, ENNReal.ofReal (f i (W1p.gradient u z i)) := by
            have hle1 : (∫⁻ x in Ds, ENNReal.ofReal (f i (g_i (x - t)))) ≤
                ∫⁻ z in Bs, ENNReal.ofReal (f i (g_i z)) := by
              have hmp : MeasurePreserving (fun x : E ↦ x - t) volume volume :=
                measurePreserving_sub_right volume t
              have h1 : (∫⁻ x in Ds, ENNReal.ofReal (f i (g_i (x - t)))) =
                  ∫⁻ x, (Ds.indicator fun x ↦ ENNReal.ofReal (f i (g_i (x - t)))) x :=
                (lintegral_indicator isOpen_ball.measurableSet _).symm
              have h2 : (∫⁻ z in Bs, ENNReal.ofReal (f i (g_i z))) =
                  ∫⁻ x, (Bs.indicator fun z ↦ ENNReal.ofReal (f i (g_i z))) (x - t) := by
                rw [hmp.lintegral_comp_emb (measurableEmbedding_subRight t),
                  lintegral_indicator isOpen_ball.measurableSet]
              rw [h1, h2]
              refine lintegral_mono fun x ↦ ?_
              by_cases hx : x ∈ Ds
              · rw [indicator_of_mem hx, indicator_of_mem (hshift_sub ⟨x, hx, rfl⟩)]
              · rw [indicator_of_notMem hx]; exact bot_le
            refine hle1.trans_eq (setLIntegral_congr_fun isOpen_ball.measurableSet fun z hz ↦ ?_)
            simp only [g_i, indicator_of_mem (hball_sub hz)]
          exact mul_le_mul_right hle_Bs _
        · rw [Function.notMem_support.mp ht, ENNReal.ofReal_zero, zero_mul, zero_mul]
      calc
        (∫⁻ t, ∫⁻ x in Ds, ENNReal.ofReal (ρ t) * ENNReal.ofReal (f i (g_i (x - t))))
          = ∫⁻ t, ENNReal.ofReal (ρ t) * ∫⁻ x in Ds, ENNReal.ofReal (f i (g_i (x - t))) :=
              lintegral_congr fun t ↦ lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ ≤ ∫⁻ t, ENNReal.ofReal (ρ t) *
              ∫⁻ z in Bs, ENNReal.ofReal (f i (W1p.gradient u z i)) := lintegral_mono hinner
        _ = (∫⁻ t, ENNReal.ofReal (ρ t)) *
              ∫⁻ z in Bs, ENNReal.ofReal (f i (W1p.gradient u z i)) :=
              lintegral_mul_const _ hρ_ofReal_meas
        _ = ∫⁻ z in Bs, ENNReal.ofReal (f i (W1p.gradient u z i)) := by
              rw [← ofReal_integral_eq_lintegral_ofReal bump.integrable_normed
                (Filter.Eventually.of_forall hρ_nn), hρ_int, ENNReal.ofReal_one, one_mul]
    have hBs_lt_top : (∫⁻ z in Bs, ENNReal.ofReal (f i (W1p.gradient u z i))) < ⊤ := by
      rw [← ofReal_integral_eq_lintegral_ofReal hfi_Bs
        (Filter.Eventually.of_forall fun _ ↦ (hf i).nonneg _)]
      exact ENNReal.ofReal_lt_top
    have hae_fin : ∀ᵐ x ∂volume.restrict Ds,
        (∫⁻ t, ENNReal.ofReal (ρ t) * ENNReal.ofReal (f i (g_i (x - t)))) < ⊤ :=
      ae_lt_top' (AEMeasurable.lintegral_prod_right' hF_aem) (hswap.trans_lt hBs_lt_top).ne
    have hpt_jensen : ∀ᵐ x ∂volume.restrict Ds,
        ENNReal.ofReal (f i (gradient φ x i)) ≤
          ∫⁻ t, ENNReal.ofReal (ρ t) * ENNReal.ofReal (f i (g_i (x - t))) := by
      filter_upwards [ae_restrict_mem isOpen_ball.measurableSet, hae_fin] with x hxD hxfin
      have hgrad_x : gradient φ x i = ∫ t, g_i (x - t) ∂ν := by
        have hconv_eq : gradient φ x i = ∫ t, ρ t * g_i (x - t) := by
          rw [hφ_grad x hxD, convolution_def]
          have hpr := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) i).integral_comp_comm
            (φ := fun t ↦ ρ t • (Ω : Set E).indicator (W1p.gradient u) (x - t)) (by
              obtain ⟨M, hM⟩ := hρ_cont.norm.bddAbove_range_of_hasCompactSupport
                bump.hasCompactSupport_normed.norm
              have hgu_int : Integrable (fun t ↦ (Ω : Set E).indicator (W1p.gradient u) (x - t))
                  volume := hu_grad_ind_int.comp_sub_left x
              refine (hgu_int.norm.const_mul (max M 0)).mono'
                (hρ_cont.aestronglyMeasurable.smul hgu_int.aestronglyMeasurable) ?_
              filter_upwards with t
              rw [norm_smul]
              exact mul_le_mul_of_nonneg_right ((hM (mem_range_self t)).trans (le_max_left _ _))
                (norm_nonneg _))
          simp only [ContinuousLinearMap.lsmul_apply]
          change (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) i)
            (∫ t, ρ t • (Ω : Set E).indicator (W1p.gradient u) (x - t)) = _
          rw [← hpr]
          refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
          simp only [map_smul, smul_eq_mul]
          by_cases hxt : x - t ∈ (Ω : Set E)
          · simp [g_i, indicator_of_mem hxt]
          · simp [g_i, indicator_of_notMem hxt]
        rw [hconv_eq]
        symm
        dsimp only [ν]
        rw [integral_withDensity_eq_integral_toReal_smul hρ_ofReal_meas
            (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
        refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
        dsimp only
        rw [ENNReal.toReal_ofReal (hρ_nn t), smul_eq_mul]
      have hg_int_ν : Integrable (fun t ↦ g_i (x - t)) ν := by
        dsimp only [ν]
        rw [integrable_withDensity_iff hρ_ofReal_meas
          (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
        obtain ⟨M, hM⟩ := hρ_cont.norm.bddAbove_range_of_hasCompactSupport
          bump.hasCompactSupport_normed.norm
        have h1 : Integrable (fun t ↦ g_i (x - t)) volume := hgi_int.comp_sub_left x
        refine (h1.norm.const_mul (max M 0)).mono'
          ((h1.aestronglyMeasurable.mul hρ_cont.aestronglyMeasurable).congr
            (Filter.Eventually.of_forall fun t ↦ by simp [ENNReal.toReal_ofReal (hρ_nn t)])) ?_
        filter_upwards with t
        have hMt : ρ t ≤ M := by
          simpa [Real.norm_of_nonneg (hρ_nn t)] using hM (mem_range_self t)
        rw [ENNReal.toReal_ofReal (hρ_nn t), norm_mul, Real.norm_of_nonneg (hρ_nn t), mul_comm]
        exact mul_le_mul_of_nonneg_right (hMt.trans (le_max_left _ _)) (norm_nonneg _)
      have hfg_aem : AEMeasurable (fun t ↦ ENNReal.ofReal (f i (g_i (x - t)))) volume :=
        (ENNReal.measurable_ofReal.comp
          (hf i).contDiff.continuous.measurable).comp_aemeasurable
          (hgi_int.comp_sub_left x).aemeasurable
      have hfg_int_ν : Integrable (fun t ↦ f i (g_i (x - t))) ν := by
        refine ⟨(hf i).contDiff.continuous.comp_aestronglyMeasurable hg_int_ν.aestronglyMeasurable,
          ?_⟩
        dsimp only [ν]
        rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun _ ↦ (hf i).nonneg _),
          lintegral_withDensity_eq_lintegral_mul₀ hρ_ofReal_meas.aemeasurable hfg_aem]
        exact hxfin
      have hjensen := (strictConvexOn_of_regularGrowth (hf i)).convexOn.map_integral_le
        (hf i).contDiff.continuous.continuousOn isClosed_univ
        (Filter.Eventually.of_forall fun _ ↦ mem_univ _) hg_int_ν hfg_int_ν
      rw [← hgrad_x] at hjensen
      calc
        ENNReal.ofReal (f i (gradient φ x i))
          ≤ ENNReal.ofReal (∫ t, f i (g_i (x - t)) ∂ν) := ENNReal.ofReal_le_ofReal hjensen
        _ = ∫⁻ t, ENNReal.ofReal (f i (g_i (x - t))) ∂ν :=
              ofReal_integral_eq_lintegral_ofReal hfg_int_ν
                (Filter.Eventually.of_forall fun _ ↦ (hf i).nonneg _)
        _ = ∫⁻ t, ENNReal.ofReal (ρ t) * ENNReal.ofReal (f i (g_i (x - t))) :=
              lintegral_withDensity_eq_lintegral_mul₀ hρ_ofReal_meas.aemeasurable hfg_aem
    exact (lintegral_mono_ae hpt_jensen).trans hswap
  have hgrad_φ_aem : AEMeasurable (gradient φ) (volume.restrict Ds) := by
    have hconv_cont : Continuous (bump.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        ((Ω : Set E).indicator (W1p.gradient u))) := by
      rw [← convolution_flip]
      exact (bump.hasCompactSupport_normed.contDiff_convolution_right
        (L := (ContinuousLinearMap.lsmul ℝ ℝ).flip) hu_grad_ind_int.locallyIntegrable
        (bump.contDiff_normed (n := (⊤ : ℕ∞)))).continuous
    exact (hconv_cont.aestronglyMeasurable.congr
      (by filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with x hx
          exact (hφ_grad x hx).symm)).aemeasurable
  have hlint_sum : (∫⁻ x in Ds, ENNReal.ofReal (splittingIntegrand f (gradient φ x))) ≤
      ∫⁻ z in Bs, ENNReal.ofReal (splittingIntegrand f (W1p.gradient u z)) := by
    have h1 : (fun x ↦ ENNReal.ofReal (splittingIntegrand f (gradient φ x))) =
        fun x ↦ ∑ i : Fin n, ENNReal.ofReal (f i (gradient φ x i)) := by
      ext x; rw [splittingIntegrand_def, ENNReal.ofReal_sum_of_nonneg fun i _ ↦ (hf i).nonneg _]
    have h2 : (fun z ↦ ENNReal.ofReal (splittingIntegrand f (W1p.gradient u z))) =
        fun z ↦ ∑ i : Fin n, ENNReal.ofReal (f i (W1p.gradient u z i)) := by
      ext z; rw [splittingIntegrand_def, ENNReal.ofReal_sum_of_nonneg fun i _ ↦ (hf i).nonneg _]
    rw [h1, h2, lintegral_finset_sum_aem Finset.univ
        (g := fun i x ↦ ENNReal.ofReal (f i (gradient φ x i))) fun i _ ↦
        (ENNReal.measurable_ofReal.comp (hf i).contDiff.continuous.measurable).comp_aemeasurable
          ((continuous_piLp_apply_rm i).measurable.comp_aemeasurable hgrad_φ_aem),
      lintegral_finset_sum_aem Finset.univ
        (g := fun i z ↦ ENNReal.ofReal (f i (W1p.gradient u z i))) fun i _ ↦
        (ENNReal.measurable_ofReal.comp (hf i).contDiff.continuous.measurable).comp_aemeasurable
          ((continuous_piLp_apply_rm i).measurable.comp_aemeasurable
            ((Lp.aestronglyMeasurable (W1p.gradient u)).mono_measure
              (Measure.restrict_mono hball_sub le_rfl)).aemeasurable)]
    exact Finset.sum_le_sum fun i _ ↦ hcoord_lint i
  have hE_Bs_nn : 0 ≤ ∫ z in Bs, splittingIntegrand f (W1p.gradient u z) :=
    integral_nonneg fun _ ↦ splittingIntegrand_nonneg (fun i ↦ (hf i).nonneg) _
  have hint_φ : IntegrableOn (fun x ↦ splittingIntegrand f (gradient φ x)) Ds volume := by
    have hsf_cont : Continuous (splittingIntegrand f) :=
      (contDiff_splittingIntegrand fun i ↦ (hf i).contDiff).continuous
    refine ⟨hsf_cont.comp_aestronglyMeasurable hgrad_φ_aem.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal
      (Filter.Eventually.of_forall fun _ ↦ splittingIntegrand_nonneg (fun i ↦ (hf i).nonneg) _)]
    refine hlint_sum.trans_lt ?_
    rw [← ofReal_integral_eq_lintegral_ofReal hE_Bs
      (Filter.Eventually.of_forall fun _ ↦ splittingIntegrand_nonneg (fun i ↦ (hf i).nonneg) _)]
    exact ENNReal.ofReal_lt_top
  rw [← ENNReal.ofReal_le_ofReal_iff hE_Bs_nn,
    ofReal_integral_eq_lintegral_ofReal hint_φ
      (Filter.Eventually.of_forall fun _ ↦ splittingIntegrand_nonneg (fun i ↦ (hf i).nonneg) _),
    ofReal_integral_eq_lintegral_ofReal hE_Bs
      (Filter.Eventually.of_forall fun _ ↦ splittingIntegrand_nonneg (fun i ↦ (hf i).nonneg) _)]
  exact hlint_sum

end SharedHelpers

/-! ### Fatou Limit Passage and Smooth Mollification -/

section Mollification

/-- **Fatou limit passage for weighted higher-integrability functionals.**
If $\nabla u_m \to \nabla u$ a.e. on $V \subseteq D$ and the weighted higher-integrability
integrals of $u_m$ are uniformly bounded by $C \ge 0$, then the same bound holds for $u$. -/
theorem integrableOn_and_integral_le_of_ae_tendsto_gradient {n : ℕ}
    {f : Fin n → ℝ → ℝ} (hf0 : ∀ i t, 0 ≤ f i t) (hfc : ∀ i, Continuous (f i))
    {D V : Opens (EuclideanSpace ℝ (Fin n))}
    (hVD : (V : Set (EuclideanSpace ℝ (Fin n))) ⊆ (D : Set (EuclideanSpace ℝ (Fin n))))
    (i : Fin n) (η : 𝓓(V, ℝ)) (hη0 : ∀ x, 0 ≤ η x) (γ : ℝ) (k : ℕ)
    {C : ℝ} (hC : 0 ≤ C)
    {u_seq : ℕ → W1p volume D 1} {u : W1p volume D 1}
    (hae : ∀ᵐ x ∂volume.restrict (V : Set (EuclideanSpace ℝ (Fin n))),
      Tendsto (fun m ↦ W1p.gradient (u_seq m) x) atTop (𝓝 (W1p.gradient u x)))
    (hbound : ∀ m,
      IntegrableOn (fun x ↦ f i (W1p.gradient (u_seq m) x i) *
        gammaWeight |W1p.gradient (u_seq m) x i| ^ (1 + γ) * (η x) ^ (2 * k))
        (V : Set (EuclideanSpace ℝ (Fin n))) volume ∧
      (∫ x in (V : Set (EuclideanSpace ℝ (Fin n))),
        f i (W1p.gradient (u_seq m) x i) *
          gammaWeight |W1p.gradient (u_seq m) x i| ^ (1 + γ) * (η x) ^ (2 * k)) ≤ C) :
    IntegrableOn (fun x ↦ f i (W1p.gradient u x i) *
      gammaWeight |W1p.gradient u x i| ^ (1 + γ) * (η x) ^ (2 * k))
      (V : Set (EuclideanSpace ℝ (Fin n))) volume ∧
    (∫ x in (V : Set (EuclideanSpace ℝ (Fin n))),
      f i (W1p.gradient u x i) *
        gammaWeight |W1p.gradient u x i| ^ (1 + γ) * (η x) ^ (2 * k)) ≤ C := by
  let ψ : ℝ → ℝ := fun t ↦ f i t * gammaWeight |t| ^ (1 + γ)
  have hψ_cont : Continuous ψ :=
    (hfc i).mul (((contDiff_gammaWeight (m := 0)).continuous.comp continuous_abs).rpow_const
      fun s ↦ Or.inl (gammaWeight_pos |s|).ne')
  have hψ_nn : ∀ t, 0 ≤ ψ t := fun t ↦ mul_nonneg (hf0 i t) (gammaWeight_rpow_pos _ _).le
  refine integrableOn_and_integral_le_of_ae_tendsto_of_nonneg hC
    (fun m ↦ (hψ_cont.comp_aestronglyMeasurable
      ((continuous_piLp_apply_rm i).comp_aestronglyMeasurable
        ((Lp.aestronglyMeasurable (W1p.gradient (u_seq m))).mono_measure
          (Measure.restrict_mono hVD le_rfl)))).mul
      (η.contDiff.pow (2 * k)).continuous.aestronglyMeasurable)
    (fun m ↦ Filter.Eventually.of_forall fun x ↦ mul_nonneg (hψ_nn _) (pow_nonneg (hη0 x) _))
    (Filter.Eventually.of_forall fun x ↦ mul_nonneg (hψ_nn _) (pow_nonneg (hη0 x) _))
    ?_ hbound
  filter_upwards [hae] with x hx
  have hcoord : Tendsto (fun m ↦ W1p.gradient (u_seq m) x i) atTop (𝓝 (W1p.gradient u x i)) :=
    (continuous_piLp_apply_rm i).continuousAt.tendsto.comp hx
  exact (hψ_cont.continuousAt.tendsto.comp hcoord).mul_const ((η x) ^ (2 * k))

/-- **Smooth mollification in `W^{1,q}(D)` with energy convergence (`Section 3`).**
For $u \in E_f(\Omega) \cap L^\infty(\Omega)$ with $|u| \le M_0$ a.e. and a ball
$D = B_R(x_0) \Subset \Omega$ ($n \ge 1$, $1 < q \le \min_i \underline{q}_i$), the restriction of
$u$ belongs to $W^{1,q}(D)$ and admits smooth mollifications $\varphi_m \in C^\infty(\mathbb{R}^n)$
satisfying $|\varphi_m| \le M_0$ on $\overline{D}$, $\varphi_m \to u$ strongly in $W^{1,q}(D)$,
and $\int_D f(\nabla \varphi_m)\,dx \to \int_D f(\nabla u)\,dx$. -/
theorem exists_mollified_seq_of_energy_class {n : ℕ} (hn : 1 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {f : Fin n → ℝ → ℝ} {delta theta qPos qNeg : Fin n → ℝ}
    (hf : ∀ i : Fin n, IsRegularGrowthComponent (f i) (delta i) (theta i) (qPos i) (qNeg i))
    {u : W1p volume Ω 1} (hE : IsInEnergyClass f Ω u)
    {M0 : ℝ} (hM0 : 0 ≤ M0)
    (hu_linf : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))), |W1p.value u x| ≤ M0)
    {x₀ : EuclideanSpace ℝ (Fin n)} {R : ℝ} (hR : 0 < R)
    (hDΩ : Metric.closedBall x₀ R ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq1 : 1 < q) (hq_top : q ≠ ⊤)
    (hq_le : ∀ i : Fin n, q.toReal ≤ qLower (qPos i) (qNeg i)) :
    let D : Opens (EuclideanSpace ℝ (Fin n)) := ⟨Metric.ball x₀ R, Metric.isOpen_ball⟩
    ∃ u_q : W1p volume D q,
      W1p.value u_q =ᵐ[volume.restrict (D : Set (EuclideanSpace ℝ (Fin n)))] W1p.value u ∧
      W1p.gradient u_q =ᵐ[volume.restrict (D : Set (EuclideanSpace ℝ (Fin n)))] W1p.gradient u ∧
      ∃ (φ : ℕ → EuclideanSpace ℝ (Fin n) → ℝ) (φ_q : ℕ → W1p volume D q),
        (∀ m, ContDiff ℝ ∞ (φ m)) ∧
        (∀ m, ∀ x ∈ Metric.closedBall x₀ R, |φ m x| ≤ M0) ∧
        (∀ m, W1p.value (φ_q m) =ᵐ[volume.restrict (D : Set (EuclideanSpace ℝ (Fin n)))] φ m ∧
          W1p.gradient (φ_q m) =ᵐ[volume.restrict (D : Set (EuclideanSpace ℝ (Fin n)))]
            gradient (φ m)) ∧
        Tendsto (fun m ↦ ‖φ_q m - u_q‖) atTop (𝓝 0) ∧
        Tendsto (fun m ↦ ∫ x in (D : Set (EuclideanSpace ℝ (Fin n))),
          splittingIntegrand f (gradient (φ m) x)) atTop
          (𝓝 (∫ x in (D : Set (EuclideanSpace ℝ (Fin n))),
            splittingIntegrand f (W1p.gradient u x))) := by
  intro D
  let E := EuclideanSpace ℝ (Fin n)
  let Ds : Set E := D
  have hNontriv : Nontrivial E := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    exact ⟨0, EuclideanSpace.single (0 : Fin (m + 1)) 1, fun h ↦ by
      have := congrArg (fun v : EuclideanSpace ℝ (Fin (m + 1)) ↦ v 0) h
      simp at this⟩
  have hqr_gt1 : 1 < q.toReal := by
    rw [← ENNReal.toReal_one]
    exact ENNReal.toReal_strict_mono hq_top hq1
  have hqr_pos : 0 < q.toReal := zero_lt_one.trans hqr_gt1
  have hq0 : q ≠ 0 := (zero_lt_one.trans hq1).ne'
  have hD_sub_Ω : D ≤ Ω := ball_subset_closedBall.trans hDΩ
  -- Step 1: Thicken `closedBall x₀ R` inside `Ω` to get `B_big = ball x₀ (R + 2 * δ) ⊆ Ω`.
  obtain ⟨δ0, hδ0, hthick⟩ :=
    (isCompact_closedBall x₀ R).exists_thickening_subset_open Ω.isOpen hDΩ
  let δ : ℝ := δ0 / 4
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hBbig_sub : Metric.ball x₀ (R + 2 * δ) ⊆ (Ω : Set E) := by
    intro x hx
    apply hthick
    rw [mem_thickening_iff]
    by_cases hle : dist x x₀ ≤ R
    · exact ⟨x, hle, by rw [dist_self]; exact hδ0⟩
    · push Not at hle
      have hdist_pos : 0 < dist x x₀ := hR.trans hle
      have hnorm_pos : 0 < ‖x - x₀‖ := by rwa [← dist_eq_norm]
      let y : E := x₀ + (R / ‖x - x₀‖) • (x - x₀)
      refine ⟨y, ?_, ?_⟩
      · simp only [y, mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (div_nonneg hR.le hnorm_pos.le)]
        rw [div_mul_cancel₀ _ hnorm_pos.ne']
      · simp only [y, dist_eq_norm]
        have hsub : x - (x₀ + (R / ‖x - x₀‖) • (x - x₀)) =
            (1 - R / ‖x - x₀‖) • (x - x₀) := by rw [sub_smul, one_smul]; abel
        have hle_norm : R < ‖x - x₀‖ := by rwa [← dist_eq_norm]
        rw [hsub, norm_smul, Real.norm_of_nonneg (by
          rw [sub_nonneg, div_le_one hnorm_pos]; exact hle_norm.le),
          sub_mul, one_mul, div_mul_cancel₀ _ hnorm_pos.ne']
        have hx' : ‖x - x₀‖ < R + 2 * δ := by rw [← dist_eq_norm]; exact mem_ball.mp hx
        dsimp [δ] at hx'
        linarith
  have hthick_sub : thickening δ Ds ⊆ Metric.ball x₀ (R + 2 * δ) := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ := mem_thickening_iff.mp hx
    have hy' : dist y x₀ < R := mem_ball.mp hy
    rw [mem_ball]
    exact (dist_triangle x y x₀).trans_lt (by linarith)
  -- Step 2: Prove `MemLp (W1p.value u) q` and `MemLp (W1p.gradient u) q` on `B_big` and build
  -- `u_q`.
  have hBbig_fin : volume (Metric.ball x₀ (R + 2 * δ)) < ⊤ := measure_ball_lt_top
  have hu_mem_big : MemLp (W1p.value u) q (volume.restrict (Metric.ball x₀ (R + 2 * δ))) := by
    have htop : MemLp (W1p.value u) ⊤ (volume.restrict (Metric.ball x₀ (R + 2 * δ))) := by
      refine memLp_top_of_bound ((Lp.aestronglyMeasurable (W1p.value u)).mono_measure
        (Measure.restrict_mono hBbig_sub le_rfl)) M0 ?_
      filter_upwards [hu_linf.filter_mono (ae_mono (Measure.restrict_mono hBbig_sub le_rfl))]
        with x hx
      rwa [Real.norm_eq_abs]
    have : IsFiniteMeasure (volume.restrict (Metric.ball x₀ (R + 2 * δ))) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hBbig_fin⟩
    exact htop.mono_exponent le_top
  obtain ⟨Cq, hCq, hcoerc⟩ := norm_rpow_le_splittingIntegrand hf hqr_gt1 hq_le
  have hgrad_mem_big : MemLp (W1p.gradient u) q (volume.restrict (Metric.ball x₀ (R + 2 * δ))) := by
    have haesm := (Lp.aestronglyMeasurable (W1p.gradient u)).mono_measure
      (Measure.restrict_mono hBbig_sub le_rfl)
    change eLpNorm (W1p.gradient u) q (volume.restrict (Metric.ball x₀ (R + 2 * δ))) < ⊤
    rw [eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hq0 hq_top haesm]
    have hE_big : IntegrableOn (fun x ↦ splittingIntegrand f (W1p.gradient u x))
        (Metric.ball x₀ (R + 2 * δ)) volume :=
      ((isInEnergyClass_def f Ω u).mp hE).mono_set hBbig_sub
    have hdom_int : IntegrableOn (fun x ↦ Cq * (1 + splittingIntegrand f (W1p.gradient u x)))
        (Metric.ball x₀ (R + 2 * δ)) volume :=
      ((integrableOn_const (C := (1 : ℝ)) (hs := hBbig_fin.ne)
        (hC := eNorm_ne_top)).add hE_big).const_mul Cq
    calc
      (∫⁻ x in Metric.ball x₀ (R + 2 * δ), ‖W1p.gradient u x‖ₑ ^ q.toReal)
        ≤ ∫⁻ x in Metric.ball x₀ (R + 2 * δ),
            ENNReal.ofReal (Cq * (1 + splittingIntegrand f (W1p.gradient u x))) := by
            refine lintegral_mono fun x ↦ ?_
            rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hqr_pos.le]
            exact ENNReal.ofReal_le_ofReal (hcoerc (W1p.gradient u x))
      _ < ⊤ := by
            rw [← ofReal_integral_eq_lintegral_ofReal hdom_int (Filter.Eventually.of_forall fun _ ↦
              mul_nonneg hCq.le (add_nonneg zero_le_one
                (splittingIntegrand_nonneg (fun i ↦ (hf i).nonneg) _)))]
            exact ENNReal.ofReal_lt_top
  have hDs_sub_big : Ds ⊆ Metric.ball x₀ (R + 2 * δ) := ball_subset_ball (by linarith)
  have hu_mem_D : MemLp (W1p.value u) q (volume.restrict Ds) :=
    hu_mem_big.mono_measure (Measure.restrict_mono hDs_sub_big le_rfl)
  have hgrad_mem_D : MemLp (W1p.gradient u) q (volume.restrict Ds) :=
    hgrad_mem_big.mono_measure (Measure.restrict_mono hDs_sub_big le_rfl)
  have hweak_D : HasWeakFDerivOn volume D (hu_mem_D.toLp (W1p.value u))
      (fun x ↦ innerSL ℝ ((hgrad_mem_D.toLp (W1p.gradient u)) x)) := by
    have hw := (W1p.hasWeakFDerivOn (W1p.restrictL hD_sub_Ω u)).congr_ae
      ((W1p.value_restrictL_ae hD_sub_Ω u).trans (hu_mem_D.coeFn_toLp.symm))
    refine hw.congr_ae_deriv ?_
    filter_upwards [W1p.gradient_restrictL_ae (mu := volume) (p := 1) hD_sub_Ω u,
      hgrad_mem_D.coeFn_toLp] with x h1 h2
    rw [h1, h2]
  let u_q : W1p volume D q := W1p.mk (hu_mem_D.toLp (W1p.value u))
    (hgrad_mem_D.toLp (W1p.gradient u)) hweak_D
  have hu_q_val : W1p.value u_q =ᵐ[volume.restrict Ds] W1p.value u := by
    rw [W1p.value_mk]; exact hu_mem_D.coeFn_toLp
  have hu_q_grad : W1p.gradient u_q =ᵐ[volume.restrict Ds] W1p.gradient u := by
    rw [W1p.gradient_mk]; exact hgrad_mem_D.coeFn_toLp
  -- Step 3: Define smooth mollifications `φ m` using normalized bumps of radius `r m = δ / (m+2)`.
  let r : ℕ → ℝ := fun m ↦ δ / ((m : ℝ) + 2)
  have hr_pos : ∀ m, 0 < r m := fun m ↦ by dsimp [r]; positivity
  have hr_lt : ∀ m, r m < δ := fun m ↦ by
    dsimp [r]; rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (m : ℝ) + 2)]; nlinarith
  have hr_tendsto : Tendsto r atTop (𝓝 0) := by
    have h1 : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [r, div_eq_mul_inv] using h1.const_mul δ
  let bump : ℕ → ContDiffBump (0 : E) := fun m ↦
    ⟨r m / 2, r m, half_pos (hr_pos m), half_lt_self (hr_pos m)⟩
  let φ : ℕ → E → ℝ := fun m ↦
    ((Ω : Set E).indicator (W1p.value u)) ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume]
      (bump m).normed volume
  have hu_ind_int : Integrable ((Ω : Set E).indicator (W1p.value u)) volume :=
    (integrable_indicator_iff Ω.isOpen.measurableSet).mpr
      (memLp_one_iff_integrable.mp (Lp.memLp (W1p.value u)))
  have hgrad_ind_int : Integrable ((Ω : Set E).indicator (W1p.gradient u)) volume :=
    (integrable_indicator_iff Ω.isOpen.measurableSet).mpr
      (memLp_one_iff_integrable.mp (Lp.memLp (W1p.gradient u)))
  have hφ_cinfty : ∀ m, ContDiff ℝ ∞ (φ m) := fun m ↦
    (bump m).hasCompactSupport_normed.contDiff_convolution_right
      (L := (ContinuousLinearMap.lsmul ℝ ℝ).flip) hu_ind_int.locallyIntegrable
      ((bump m).contDiff_normed (n := (⊤ : ℕ∞)))
  have hball_sub_m : ∀ m, Metric.ball x₀ (R + (bump m).rOut) ⊆ (Ω : Set E) := fun m ↦
    (ball_subset_ball (by change R + r m ≤ R + 2 * δ; linarith [hr_lt m])).trans hBbig_sub
  have hclosedBall_sub_m : ∀ m, ∀ x ∈ Metric.closedBall x₀ R,
      Metric.closedBall x (bump m).rOut ⊆ (Ω : Set E) := fun m x hx y hy ↦ by
    apply hBbig_sub
    rw [mem_ball]
    have hx' : dist x x₀ ≤ R := mem_closedBall.mp hx
    have hy' : dist y x ≤ r m := mem_closedBall.mp hy
    exact (dist_triangle y x x₀).trans_lt (by linarith [hr_lt m])
  -- Uniform `L^∞` bound `|φ m x| ≤ M0` on `closedBall x₀ R`.
  have hφ_linf : ∀ m, ∀ x ∈ Metric.closedBall x₀ R, |φ m x| ≤ M0 := fun m x hx ↦ by
    have hflip : φ m x = ((bump m).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        ((Ω : Set E).indicator (W1p.value u))) x := by
      dsimp [φ]; rw [convolution_flip]
    rw [hflip, convolution_def]
    have hnorm_le : ‖∫ t, (bump m).normed volume t • (Ω : Set E).indicator (W1p.value u) (x - t)‖ ≤
        ∫ t, ‖(bump m).normed volume t • (Ω : Set E).indicator (W1p.value u) (x - t)‖ :=
      norm_integral_le_integral_norm _
    have hpt_ae : ∀ᵐ t ∂volume,
        ‖(bump m).normed volume t • (Ω : Set E).indicator (W1p.value u) (x - t)‖ ≤
          (bump m).normed volume t * M0 := by
      have hae_shift : ∀ᵐ t ∂volume, x - t ∈ (Ω : Set E) → |W1p.value u (x - t)| ≤ M0 := by
        have h1 : ∀ᵐ z ∂volume, z ∈ (Ω : Set E) → |W1p.value u z| ≤ M0 :=
          (ae_restrict_iff' Ω.isOpen.measurableSet).mp hu_linf
        exact (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving.ae h1
      filter_upwards [hae_shift] with t ht
      rw [norm_smul, Real.norm_of_nonneg ((bump m).nonneg_normed t), Real.norm_eq_abs]
      by_cases hxt : x - t ∈ (Ω : Set E)
      · rw [indicator_of_mem hxt]
        exact mul_le_mul_of_nonneg_left (ht hxt) ((bump m).nonneg_normed t)
      · rw [indicator_of_notMem hxt, abs_zero, mul_zero]
        exact mul_nonneg ((bump m).nonneg_normed t) hM0
    have hint_lhs : Integrable (fun t ↦
        ‖(bump m).normed volume t • (Ω : Set E).indicator (W1p.value u) (x - t)‖) volume := by
      refine (((bump m).integrable_normed.mul_const M0).mono' ?_ ?_)
      · exact (((bump m).contDiff_normed (n := (⊤ : ℕ∞))).continuous.aestronglyMeasurable.smul
          (hu_ind_int.comp_sub_left x).aestronglyMeasurable).norm
      · filter_upwards [hpt_ae] with t ht
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        exact ht
    calc
      |∫ t, (bump m).normed volume t • (Ω : Set E).indicator (W1p.value u) (x - t)|
        ≤ ∫ t, ‖(bump m).normed volume t • (Ω : Set E).indicator (W1p.value u) (x - t)‖ := by
            simpa only [Real.norm_eq_abs] using hnorm_le
      _ ≤ ∫ t, (bump m).normed volume t * M0 :=
            integral_mono_ae hint_lhs ((bump m).integrable_normed.mul_const M0) hpt_ae
      _ = M0 := by rw [integral_mul_const, (bump m).integral_normed, one_mul]
  -- Gradient formula `gradient (φ m) x = (bump m).normed ⋆ (Ω.indicator (∇ u)) x` on `closedBall`.
  have hφ_grad : ∀ m, ∀ x ∈ Metric.closedBall x₀ R,
      gradient (φ m) x = ((bump m).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        ((Ω : Set E).indicator (W1p.gradient u))) x := fun m x hx ↦ by
    have htoDual_eq : ∀ v : E, InnerProductSpace.toDual ℝ E v = innerSL ℝ v := fun v ↦ by
      ext w; simp [InnerProductSpace.toDual_apply_apply]
    have hfd := (W1p.hasWeakFDerivOn u).fderiv_indicator_convolution_normed
      (Lp.memLp (W1p.value u))
      ((Lp.memLp (W1p.gradient u)).of_le
        ((InnerProductSpace.toDual ℝ E).continuous.comp_aestronglyMeasurable
          (Lp.aestronglyMeasurable (W1p.gradient u)) |>.congr
            (Filter.Eventually.of_forall fun z ↦ htoDual_eq _))
        (Filter.Eventually.of_forall fun z ↦ by
          change ‖innerSL ℝ (W1p.gradient u z)‖ ≤ ‖W1p.gradient u z‖
          rw [← htoDual_eq]
          exact (LinearIsometryEquiv.norm_map _ _).le))
      le_rfl le_rfl (bump m) x (hclosedBall_sub_m m x hx)
    have hfd_flip : fderiv ℝ (φ m) x =
        ((bump m).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
          ((Ω : Set E).indicator (fun z ↦ innerSL ℝ (W1p.gradient u z)))) x := by
      dsimp [φ]; rw [hfd, convolution_flip]
    refine (InnerProductSpace.toDual ℝ E).injective ?_
    rw [toDual_gradient, hfd_flip, convolution_def, convolution_def]
    have hbm_cont : Continuous ((bump m).normed volume) :=
      ((bump m).contDiff_normed (n := (⊤ : ℕ∞))).continuous
    have hcomm := (InnerProductSpace.toDual ℝ E).toContinuousLinearMap.integral_comp_comm
      (φ := fun t ↦ (bump m).normed volume t • (Ω : Set E).indicator (W1p.gradient u) (x - t)) (by
        obtain ⟨M, hM⟩ := hbm_cont.norm.bddAbove_range_of_hasCompactSupport
          (bump m).hasCompactSupport_normed.norm
        have h1 := hgrad_ind_int.comp_sub_left x
        refine (h1.norm.const_mul (max M 0)).mono'
          (hbm_cont.aestronglyMeasurable.smul h1.aestronglyMeasurable) ?_
        filter_upwards with t
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_right ((hM (mem_range_self t)).trans (le_max_left _ _))
          (norm_nonneg _))
    simp only [ContinuousLinearMap.lsmul_apply]
    change ∫ t, (bump m).normed volume t •
        (Ω : Set E).indicator (fun z ↦ innerSL ℝ (W1p.gradient u z)) (x - t) =
      (InnerProductSpace.toDual ℝ E).toContinuousLinearMap
        (∫ t, (bump m).normed volume t • (Ω : Set E).indicator (W1p.gradient u) (x - t))
    rw [← hcomm]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
    change (bump m).normed volume t •
        (Ω : Set E).indicator (fun z ↦ innerSL ℝ (W1p.gradient u z)) (x - t) =
      InnerProductSpace.toDual ℝ E
        ((bump m).normed volume t • (Ω : Set E).indicator (W1p.gradient u) (x - t))
    rw [map_smul]
    by_cases hxt : x - t ∈ (Ω : Set E)
    · simp [indicator_of_mem hxt, htoDual_eq]
    · simp [indicator_of_notMem hxt]
  -- Build `φ_q m : W1p volume D q`.
  have hφ_mem : ∀ m, MemLp (φ m) q (volume.restrict Ds) ∧
      MemLp (gradient (φ m)) q (volume.restrict Ds) := fun m ↦ by
    have hD_fin : volume Ds < ⊤ := measure_ball_lt_top
    have : IsFiniteMeasure (volume.restrict Ds) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hD_fin⟩
    have h1 : MemLp (φ m) ⊤ (volume.restrict Ds) :=
      memLp_top_of_bound (hφ_cinfty m).continuous.aestronglyMeasurable M0
        (by filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with x hx
            rw [Real.norm_eq_abs]; exact hφ_linf m x (ball_subset_closedBall hx))
    have hgrad_cont : Continuous (gradient (φ m)) := by
      have hfd_cont : Continuous (fderiv ℝ (φ m)) :=
        ((contDiff_succ_iff_fderiv (n := (1 : WithTop ℕ∞))).mp
          ((hφ_cinfty m).of_le (by decide))).2.2.continuous
      exact (InnerProductSpace.toDual ℝ E).symm.continuous.comp hfd_cont
    obtain ⟨Mg, hMg⟩ :=
      (isCompact_closedBall x₀ R).exists_bound_of_continuousOn hgrad_cont.continuousOn
    have h2 : MemLp (gradient (φ m)) ⊤ (volume.restrict Ds) :=
      memLp_top_of_bound hgrad_cont.aestronglyMeasurable (max Mg 0)
        (by filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with x hx
            exact (hMg x (ball_subset_closedBall hx)).trans (le_max_left _ _))
    exact ⟨h1.mono_exponent le_top, h2.mono_exponent le_top⟩
  let φ_q : ℕ → W1p volume D q := fun m ↦
    W1p.mk ((hφ_mem m).1.toLp (φ m)) ((hφ_mem m).2.toLp (gradient (φ m))) (by
      have hcl : HasWeakFDerivOn volume D (φ m) (fun x ↦ innerSL ℝ (gradient (φ m) x)) :=
        hasWeakFDerivOn_gradient_of_contDiffOn (((hφ_cinfty m).of_le (by decide)).contDiffOn)
      exact (hcl.congr_ae (hφ_mem m).1.coeFn_toLp.symm).congr_ae_deriv
        (by filter_upwards [(hφ_mem m).2.coeFn_toLp] with x hx; rw [hx]))
  have hφ_q_ae : ∀ m, W1p.value (φ_q m) =ᵐ[volume.restrict Ds] φ m ∧
      W1p.gradient (φ_q m) =ᵐ[volume.restrict Ds] gradient (φ m) := fun m ↦
    ⟨by rw [W1p.value_mk]; exact (hφ_mem m).1.coeFn_toLp,
     by rw [W1p.gradient_mk]; exact (hφ_mem m).2.coeFn_toLp⟩
  -- Step 4: Strong convergence `‖φ_q m - u_q‖ → 0` via
  -- `tendsto_eLpNorm_normed_convolution_sub_restrict`.
  have hstrong : Tendsto (fun m ↦ ‖φ_q m - u_q‖) atTop (𝓝 0) := by
    have hval_eLp : Tendsto (fun m ↦ eLpNorm
        ((bump m).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
          ((Ω : Set E).indicator (W1p.value u)) - (Ω : Set E).indicator (W1p.value u))
        q (volume.restrict Ds)) atTop (𝓝 0) :=
      TauCeti.tendsto_eLpNorm_normed_convolution_sub_restrict hq_top hr_tendsto hδ (by
        change eLpNorm ((Ω : Set E).indicator (W1p.value u)) q
          (volume.restrict (thickening δ Ds)) < ⊤
        rw [eLpNorm_congr_ae (by
          filter_upwards [ae_restrict_mem isOpen_thickening.measurableSet] with x hx
          exact indicator_of_mem (hBbig_sub (hthick_sub hx)) _)]
        exact hu_mem_big.mono_measure (Measure.restrict_mono hthick_sub le_rfl))
    have hgrad_eLp : Tendsto (fun m ↦ eLpNorm
        ((bump m).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
          ((Ω : Set E).indicator (W1p.gradient u)) - (Ω : Set E).indicator (W1p.gradient u))
        q (volume.restrict Ds)) atTop (𝓝 0) :=
      TauCeti.tendsto_eLpNorm_normed_convolution_sub_restrict hq_top hr_tendsto hδ (by
        change eLpNorm ((Ω : Set E).indicator (W1p.gradient u)) q
          (volume.restrict (thickening δ Ds)) < ⊤
        rw [eLpNorm_congr_ae (by
          filter_upwards [ae_restrict_mem isOpen_thickening.measurableSet] with x hx
          exact indicator_of_mem (hBbig_sub (hthick_sub hx)) _)]
        exact hgrad_mem_big.mono_measure (Measure.restrict_mono hthick_sub le_rfl))
    have hval_norm : Tendsto (fun m ↦ ‖W1p.value (φ_q m - u_q)‖) atTop (𝓝 0) := by
      have h := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hval_eLp
      rw [ENNReal.toReal_zero] at h
      refine h.congr fun m ↦ ?_
      dsimp only [Function.comp_apply]
      rw [Lp.norm_def]
      refine congrArg ENNReal.toReal (eLpNorm_congr_ae ?_).symm
      have hsub : (W1p.value (φ_q m - u_q) : E → ℝ) =ᵐ[volume.restrict Ds]
          (W1p.value (φ_q m) : E → ℝ) - (W1p.value u_q : E → ℝ) := by
        rw [← W1p.valueL_apply, map_sub, W1p.valueL_apply, W1p.valueL_apply]
        exact Lp.coeFn_sub _ _
      filter_upwards [hsub, (hφ_q_ae m).1, hu_q_val, ae_restrict_mem isOpen_ball.measurableSet]
        with x h1 h2 h3 hxD
      simp only [Pi.sub_apply] at h1 ⊢
      rw [h1, h2, h3, indicator_of_mem (hD_sub_Ω hxD)]
      dsimp [φ]; rw [convolution_flip]
    have hgrad_norm : Tendsto (fun m ↦ ‖W1p.gradient (φ_q m - u_q)‖) atTop (𝓝 0) := by
      have h := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hgrad_eLp
      rw [ENNReal.toReal_zero] at h
      refine h.congr fun m ↦ ?_
      dsimp only [Function.comp_apply]
      rw [Lp.norm_def]
      refine congrArg ENNReal.toReal (eLpNorm_congr_ae ?_).symm
      have hsub : (W1p.gradient (φ_q m - u_q) : E → E) =ᵐ[volume.restrict Ds]
          (W1p.gradient (φ_q m) : E → E) - (W1p.gradient u_q : E → E) := by
        rw [← W1p.gradientL_apply, map_sub, W1p.gradientL_apply, W1p.gradientL_apply]
        exact Lp.coeFn_sub _ _
      filter_upwards [hsub, (hφ_q_ae m).2, hu_q_grad, ae_restrict_mem isOpen_ball.measurableSet]
        with x h1 h2 h3 hxD
      simp only [Pi.sub_apply] at h1 ⊢
      rw [h1, h2, h3, indicator_of_mem (hD_sub_Ω hxD), hφ_grad m x (ball_subset_closedBall hxD)]
    refine squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun m ↦ W1p.norm_le_norm_value_add_norm_gradient (φ_q m - u_q)) ?_
    simpa only [add_zero] using hval_norm.add hgrad_norm
  -- Step 5: Energy convergence `∫_D f(∇(φ m)) → ∫_D f(∇ u)` via Jensen upper bound + DCT + LSC.
  have hE_ub : ∀ m, (∫ x in Ds, splittingIntegrand f (gradient (φ m) x)) ≤
      ∫ z in Metric.ball x₀ (R + r m), splittingIntegrand f (W1p.gradient u z) := fun m ↦
    convex_mollification_energy_le hf hE (hball_sub_m m) (fun x hx ↦
      hφ_grad m x (ball_subset_closedBall hx))
  have hE_ub_tendsto : Tendsto (fun m ↦
      ∫ z in Metric.ball x₀ (R + r m), splittingIntegrand f (W1p.gradient u z)) atTop
      (𝓝 (∫ z in Ds, splittingIntegrand f (W1p.gradient u z))) := by
    have hE_Ω : Integrable ((Ω : Set E).indicator
        (fun z ↦ splittingIntegrand f (W1p.gradient u z))) volume :=
      (integrable_indicator_iff Ω.isOpen.measurableSet).mpr ((isInEnergyClass_def f Ω u).mp hE)
    have hrew : ∀ m, (∫ z in Metric.ball x₀ (R + r m), splittingIntegrand f (W1p.gradient u z)) =
        ∫ z, (Metric.ball x₀ (R + r m)).indicator
          (fun z ↦ splittingIntegrand f (W1p.gradient u z)) z := fun m ↦
      (integral_indicator isOpen_ball.measurableSet).symm
    have hrew_D : (∫ z in Ds, splittingIntegrand f (W1p.gradient u z)) =
        ∫ z, Ds.indicator (fun z ↦ splittingIntegrand f (W1p.gradient u z)) z :=
      (integral_indicator isOpen_ball.measurableSet).symm
    simp_rw [hrew, hrew_D]
    refine tendsto_integral_of_dominated_convergence
      (fun z ↦ (Ω : Set E).indicator (fun z ↦ splittingIntegrand f (W1p.gradient u z)) z)
      (fun m ↦ (hE_Ω.aestronglyMeasurable.indicator
        (isOpen_ball (x := x₀) (ε := R + r m)).measurableSet).congr
        (Filter.Eventually.of_forall fun z ↦ by
          by_cases hz : z ∈ Metric.ball x₀ (R + r m)
          · simp [indicator_of_mem hz, indicator_of_mem (hball_sub_m m hz)]
          · simp [indicator_of_notMem hz]))
      hE_Ω
      (fun m ↦ Filter.Eventually.of_forall fun z ↦ by
        by_cases hz : z ∈ Metric.ball x₀ (R + r m)
        · rw [indicator_of_mem hz, indicator_of_mem (hball_sub_m m hz),
            Real.norm_of_nonneg (splittingIntegrand_nonneg (fun i ↦ (hf i).nonneg) _)]
        · rw [indicator_of_notMem hz, norm_zero]
          exact indicator_nonneg
            (fun _ _ ↦ splittingIntegrand_nonneg (fun i ↦ (hf i).nonneg) _) z)
      ?_
    have hsphere : volume (Metric.sphere x₀ R) = 0 := Measure.addHaar_sphere volume x₀ R
    have hae_not_sph : ∀ᵐ z ∂volume, z ∉ Metric.sphere x₀ R := by
      rw [ae_iff]
      convert hsphere using 2
      ext z; simp
    filter_upwards [hae_not_sph] with z hz
    rcases lt_or_gt_of_ne (mt mem_sphere.mpr hz) with hlt | hgt
    · have hzD : z ∈ Ds := mem_ball.mpr hlt
      refine tendsto_const_nhds.congr' (Filter.Eventually.of_forall fun m ↦ ?_)
      dsimp only
      rw [indicator_of_mem hzD, indicator_of_mem (mem_ball.mpr (by linarith [hr_pos m]))]
    · have hzD : z ∉ Ds := fun h ↦ by have := mem_ball.mp h; linarith
      rw [indicator_of_notMem hzD]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hr_tendsto.eventually (gt_mem_nhds (sub_pos.mpr hgt))] with m hm
      rw [indicator_of_notMem (fun h ↦ by have := mem_ball.mp h; linarith)]
  have hE_tendsto : Tendsto (fun m ↦ ∫ x in Ds, splittingIntegrand f (gradient (φ m) x)) atTop
      (𝓝 (∫ x in Ds, splittingIntegrand f (W1p.gradient u x))) := by
    let E_star : ℝ := ∫ x in Ds, splittingIntegrand f (W1p.gradient u x)
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N1, hN1⟩ := (Metric.tendsto_atTop.mp hE_ub_tendsto) ε hε
    have hlow : ∀ᶠ m in atTop,
        E_star - ε < ∫ x in Ds, splittingIntegrand f (gradient (φ m) x) := by
      by_contra hnot
      rw [Filter.not_eventually] at hnot
      obtain ⟨σ, hσ_mono, hσ_le⟩ := Filter.extraction_of_frequently_atTop hnot
      have hweak_σ : Tendsto (fun m ↦ toWeakSpace ℝ (W1p volume D q) (φ_q (σ m))) atTop
          (𝓝 (toWeakSpace ℝ (W1p volume D q) u_q)) := by
        have hstrong_σ : Tendsto (fun m ↦ φ_q (σ m)) atTop (𝓝 u_q) :=
          (tendsto_iff_norm_sub_tendsto_zero.mpr hstrong).comp hσ_mono.tendsto_atTop
        exact (toWeakSpaceCLM ℝ (W1p volume D q)).continuous.continuousAt.tendsto.comp hstrong_σ
      have hlsc := splittingEnergy_weak_lsc hf hq0 hweak_σ
        (M := max (E_star - ε) 0) (le_max_right _ _) (fun m ↦ by
          have hint_m : IntegrableOn (fun x ↦ splittingIntegrand f (W1p.gradient (φ_q (σ m)) x))
              Ds volume := by
            have hcont : Continuous (fun x ↦ splittingIntegrand f (gradient (φ (σ m)) x)) :=
              (contDiff_splittingIntegrand fun i ↦ (hf i).contDiff).continuous.comp
                ((InnerProductSpace.toDual ℝ E).symm.continuous.comp
                  (((contDiff_succ_iff_fderiv (n := (1 : WithTop ℕ∞))).mp
                    ((hφ_cinfty (σ m)).of_le (by decide))).2.2.continuous))
            refine ((hcont.continuousOn.integrableOn_compact
              (isCompact_closedBall x₀ R)).mono_set ball_subset_closedBall).congr_fun_ae ?_
            filter_upwards [(hφ_q_ae (σ m)).2] with x hx; rw [hx]
          have heq_m : (∫ x in Ds, splittingIntegrand f (W1p.gradient (φ_q (σ m)) x)) =
              ∫ x in Ds, splittingIntegrand f (gradient (φ (σ m)) x) :=
            integral_congr_ae (by filter_upwards [(hφ_q_ae (σ m)).2] with x hx; rw [hx])
          have hle_m : (∫ x in Ds, splittingIntegrand f (gradient (φ (σ m)) x)) ≤ E_star - ε :=
            not_lt.mp (hσ_le m)
          exact ⟨hint_m, heq_m.le.trans (hle_m.trans (le_max_left _ _))⟩)
      have hE_eq : (∫ x in Ds, splittingIntegrand f (W1p.gradient u_q x)) = E_star :=
        integral_congr_ae (by filter_upwards [hu_q_grad] with x hx; rw [hx])
      have h0_le : 0 ≤ E_star - ε := by
        have := hσ_le 0; push Not at this
        have hnn : 0 ≤ ∫ x in Ds, splittingIntegrand f (gradient (φ (σ 0)) x) :=
          integral_nonneg fun _ ↦ splittingIntegrand_nonneg (fun i ↦ (hf i).nonneg) _
        linarith
      rw [hE_eq, max_eq_left h0_le] at hlsc
      linarith [hlsc.2]
    obtain ⟨N2, hN2⟩ := Filter.eventually_atTop.mp hlow
    refine ⟨max N1 N2, fun m hm ↦ ?_⟩
    have hhi : (∫ x in Ds, splittingIntegrand f (gradient (φ m) x)) < E_star + ε := by
      have h1 := hN1 m ((le_max_left _ _).trans hm)
      rw [Real.dist_eq] at h1
      exact (hE_ub m).trans_lt (by linarith [(le_abs_self _).trans_lt h1])
    have hlo := hN2 m ((le_max_right _ _).trans hm)
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  exact ⟨u_q, hu_q_val, hu_q_grad, φ, φ_q, hφ_cinfty, hφ_linf, hφ_q_ae, hstrong, hE_tendsto⟩

end Mollification

end Papers.arxiv_2301_01072
