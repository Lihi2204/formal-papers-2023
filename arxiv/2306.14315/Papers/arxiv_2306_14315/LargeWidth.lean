module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. Yu. Glazyrina, Yu. S. Goryacheva, Sz.
   Gy. Révész, "The growth order of the optimal constants in Tur\'{a}n-Er\H{o}d type
   inequalities in $L^q(K,\mu)$", arXiv:2306.14315, https://arxiv.org/abs/2306.14315. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_14315.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Large-Width Turán–Erőd Upper Bound (Normalized Domain)

Upper bound for the Turán–Erőd constant $M_{n,q}(K, \mu)$ on a normalized compact set
$K \subset \mathbb{C}$ ($\mathrm{diam}(K) = 2$, $-1, 1 \in K$) in the large-width regime
$w(K) > (1 - \delta) / (5 + \sqrt{e^2 - 1})$.

## Main declarations

- `sixteen_mul_m_le_121`: elementary numerical bound $16(5 + \sqrt{e^2 - 1}) \le 121$.
- `largeWidth_normalized_of_le_real`: explicit finite-$q$ ($0 < q$) normalized large-width
  bound for all degrees $n \ge 1$ under $(1 - \delta)/m \le w(K)$.
- `largeWidth_normalized`: unified normalized large-width bound for all $n \in \mathbb{N}$ and
  all $q \in (0, \infty]$ under $(1 - \delta)/m < w(K)$.

## Source correspondence

Source paper: `arXiv:2306.14315`, `main.tex`:
- Section 5 (`The case of a large width`, lines 951–1000): `sixteen_mul_m_le_121`,
  `largeWidth_normalized_of_le_real`, `largeWidth_normalized`.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Polynomial Topology

namespace Papers.arxiv_2306_14315

private noncomputable def mVal : ℝ := 5 + Real.sqrt (Real.exp 2 - 1)

private lemma mVal_pos : 0 < mVal := by
  have h0 : 0 ≤ Real.sqrt (Real.exp 2 - 1) := Real.sqrt_nonneg _
  dsimp only [mVal]; linarith

/-- Elementary numerical bound $16(5 + \sqrt{e^2 - 1}) \le 121$. -/
theorem sixteen_mul_m_le_121 : 16 * (5 + Real.sqrt (Real.exp 2 - 1)) ≤ 121 := by
  have hexp1 : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hexp2 : Real.exp 2 < 2.72 ^ 2 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add, ← sq]
    exact sq_lt_sq' (by linarith [Real.exp_pos 1]) hexp1
  have hsqrt : Real.sqrt (Real.exp 2 - 1) ≤ 41 / 16 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
  linarith

private def kSliceLeft (K : Set ℂ) (δ : ℝ) : Set ℂ :=
  {z ∈ kSlice K (-1) 1 δ | z.re ≤ 0}

private def kSliceRight (K : Set ℂ) (δ : ℝ) : Set ℂ :=
  {z ∈ kSlice K (-1) 1 δ | 0 ≤ z.re}

private lemma kSliceLeft_subset (K : Set ℂ) (δ : ℝ) : kSliceLeft K δ ⊆ K :=
  fun _ hz ↦ (kSlice_subset K (-1) 1 δ) hz.1

private lemma kSliceRight_subset (K : Set ℂ) (δ : ℝ) : kSliceRight K δ ⊆ K :=
  fun _ hz ↦ (kSlice_subset K (-1) 1 δ) hz.1

private lemma kSlice_eq_union_halves (K : Set ℂ) (δ : ℝ) :
    kSlice K (-1) 1 δ = kSliceLeft K δ ∪ kSliceRight K δ := by
  ext z; simp only [kSliceLeft, kSliceRight, mem_union, mem_sep_iff]
  exact ⟨fun hz ↦ (le_total z.re 0).imp (fun h ↦ ⟨hz, h⟩) (fun h ↦ ⟨hz, h⟩),
    fun h ↦ h.elim And.left And.left⟩

private lemma isClosed_kSliceLeft {K : Set ℂ} (hK : IsCompact K) (δ : ℝ) :
    IsClosed (kSliceLeft K δ) := by
  have heq : kSliceLeft K δ =
      K ∩ (Complex.re ⁻¹' Set.Icc (-δ) δ) ∩ (Complex.re ⁻¹' Set.Iic 0) := by
    ext z
    simp only [kSliceLeft, kSlice_neg_one_one, mem_inter_iff, mem_preimage, Set.mem_Icc,
      Set.mem_Iic, Set.mem_ofPred_eq]
  rw [heq]
  exact (hK.isClosed.inter (isClosed_Icc.preimage Complex.continuous_re)).inter
    (isClosed_Iic.preimage Complex.continuous_re)

private lemma pow_one_sub_X_mem_polyZerosIn {K : Set ℂ} (hpos1 : (1 : ℂ) ∈ K) (n : ℕ) :
    (1 - Polynomial.X) ^ n ∈ polyZerosIn n K := by
  have h1X : (1 - Polynomial.X : ℂ[X]) = -(Polynomial.X - Polynomial.C 1) := by
    rw [Polynomial.C_1]; ring
  have hne1 : (1 - Polynomial.X : ℂ[X]) ≠ 0 := by
    rw [h1X, neg_ne_zero]; exact (Polynomial.monic_X_sub_C (1 : ℂ)).ne_zero
  have hdeg1 : (1 - Polynomial.X : ℂ[X]).natDegree = 1 := by
    rw [h1X, Polynomial.natDegree_neg, Polynomial.natDegree_X_sub_C]
  rw [mem_polyZerosIn_iff_eval]
  refine ⟨pow_ne_zero n hne1, ?_, fun z hz ↦ ?_⟩
  · rw [Polynomial.natDegree_pow, hdeg1, mul_one]
  · simp only [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_one,
      Polynomial.eval_X] at hz
    have h1z : 1 - z = 0 := by_contra fun h ↦ pow_ne_zero n h hz
    rwa [sub_eq_zero.mp h1z] at hpos1

private lemma norm_eval_pow_one_sub_X (n : ℕ) (z : ℂ) :
    ‖((1 - (Polynomial.X : ℂ[X])) ^ n).eval z‖ = ‖1 - z‖ ^ n := by
  simp only [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X,
    norm_pow]

private lemma norm_eval_derivative_pow_one_sub_X (n : ℕ) (z : ℂ) :
    ‖((1 - (Polynomial.X : ℂ[X])) ^ n).derivative.eval z‖ = (n : ℝ) * ‖1 - z‖ ^ (n - 1) := by
  have hp_deriv : ((1 - (Polynomial.X : ℂ[X])) ^ n).derivative =
      -Polynomial.C (n : ℂ) * (1 - Polynomial.X) ^ (n - 1) := by
    simp only [Polynomial.derivative_pow, Polynomial.derivative_sub, Polynomial.derivative_one,
      Polynomial.derivative_X, zero_sub, mul_neg, mul_one]
    ring
  rw [hp_deriv, Polynomial.eval_mul, Polynomial.eval_neg, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X,
    norm_mul, norm_neg, Complex.norm_natCast, norm_pow]

private lemma one_le_norm_one_sub_of_mem_kSliceLeft {K : Set ℂ} {δ : ℝ} {z : ℂ}
    (hz : z ∈ kSliceLeft K δ) : 1 ≤ ‖1 - z‖ := by
  have hre : (1 : ℝ) ≤ (1 - z).re := by
    simp only [Complex.sub_re, Complex.one_re]; linarith [hz.2]
  exact hre.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))

private lemma one_le_linfNorm_pow_one_sub_X {K : Set ℂ} (hK : IsCompact K) {μ : Measure ℂ}
    (hμ0 : 0 < μ K) (hμ_top : μ K ≠ ⊤) {δ θ : ℝ} (hθ : 0 < θ)
    (hleft : (θ / 2) * (μ K).toReal ≤ (μ (kSliceLeft K δ)).toReal) (n : ℕ) :
    1 ≤ linfNorm K μ ((1 - (Polynomial.X : ℂ[X])) ^ n) := by
  have hμK_pos : 0 < (μ K).toReal := ENNReal.toReal_pos hμ0.ne' hμ_top
  have hμL_pos : 0 < (μ (kSliceLeft K δ)).toReal :=
    lt_of_lt_of_le (mul_pos (half_pos hθ) hμK_pos) hleft
  have hμL_ne0 : μ (kSliceLeft K δ) ≠ 0 := fun h0 ↦ by
    rw [h0, ENNReal.toReal_zero] at hμL_pos; exact lt_irrefl 0 hμL_pos
  have hres_ne0 : μ.restrict (kSliceLeft K δ) ≠ 0 := fun h0 ↦ hμL_ne0 <| by
    have h := DFunLike.congr_fun h0 Set.univ
    simpa [Measure.restrict_apply_univ] using h
  obtain ⟨z₀, hz₀⟩ := Measure.nonempty_support hres_ne0
  have hz₀_mem : z₀ ∈ kSliceLeft K δ := by
    have hsub := Measure.support_restrict_subset (μ := μ) (s := kSliceLeft K δ) hz₀
    rw [(isClosed_kSliceLeft hK δ).closure_eq] at hsub; exact hsub.1
  have hle_p : 1 ≤ ‖((1 - (Polynomial.X : ℂ[X])) ^ n).eval z₀‖ := by
    rw [norm_eval_pow_one_sub_X]
    exact one_le_pow₀ (one_le_norm_one_sub_of_mem_kSliceLeft hz₀_mem)
  have hL_bdd : Bornology.IsBounded (kSliceLeft K δ) :=
    hK.isBounded.subset (kSliceLeft_subset K δ)
  exact hle_p.trans <| (le_linfNorm_of_mem_support hL_bdd hz₀).trans
    (linfNorm_mono_set (kSliceLeft_subset K δ) hK.isBounded μ _)

private lemma largeWidth_J_low {K : Set ℂ} (hK : IsCompact K) {μ : Measure ℂ}
    (hμ_top : μ K ≠ ⊤) {δ θ : ℝ}
    (hleft : (θ / 2) * (μ K).toReal ≤ (μ (kSliceLeft K δ)).toReal)
    (n : ℕ) {q : ℝ} (hq : 0 ≤ q) :
    (θ / 2) * (μ K).toReal ≤
      ∫ z in K, ‖((1 - (Polynomial.X : ℂ[X])) ^ n).eval z‖ ^ q ∂μ := by
  have hμL_top : μ (kSliceLeft K δ) ≠ ⊤ :=
    ((measure_mono (kSliceLeft_subset K δ)).trans_lt hμ_top.lt_top).ne
  have hint_p : IntegrableOn
      (fun z : ℂ ↦ ‖((1 - (Polynomial.X : ℂ[X])) ^ n).eval z‖ ^ q) K μ :=
    integrableOn_norm_rpow_of_isCompact hK hμ_top hq _
  have h1_le : ∫ _ in kSliceLeft K δ, (1 : ℝ) ∂μ ≤
      ∫ z in kSliceLeft K δ, ‖((1 - (Polynomial.X : ℂ[X])) ^ n).eval z‖ ^ q ∂μ := by
    refine setIntegral_mono_on (integrableOn_const hμL_top)
      (hint_p.mono_set (kSliceLeft_subset K δ)) (isClosed_kSliceLeft hK δ).measurableSet
      fun z hz ↦ ?_
    rw [norm_eval_pow_one_sub_X]
    exact Real.one_le_rpow (one_le_pow₀ (one_le_norm_one_sub_of_mem_kSliceLeft hz)) hq
  have h2_le : ∫ z in kSliceLeft K δ, ‖((1 - (Polynomial.X : ℂ[X])) ^ n).eval z‖ ^ q ∂μ ≤
      ∫ z in K, ‖((1 - (Polynomial.X : ℂ[X])) ^ n).eval z‖ ^ q ∂μ :=
    setIntegral_mono_set hint_p (ae_of_all _ fun _ ↦ Real.rpow_nonneg (norm_nonneg _) q)
      (kSliceLeft_subset K δ).eventuallySubset
  rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real_def] at h1_le
  exact hleft.trans (h1_le.trans h2_le)

private lemma norm_deriv_pow_one_sub_X_le_of_re_le {n : ℕ} (hn : 1 ≤ n) {z : ℂ}
    (hz : z.re ≤ 3 / 4) :
    ‖((1 - (Polynomial.X : ℂ[X])) ^ n).derivative.eval z‖ ≤
      4 * (n : ℝ) * ‖((1 - (Polynomial.X : ℂ[X])) ^ n).eval z‖ := by
  have hre : (1 : ℝ) ≤ 4 * ‖1 - z‖ := by
    have h1 : (1 : ℝ) / 4 ≤ (1 - z).re := by
      simp only [Complex.sub_re, Complex.one_re]; linarith
    have h2 : (1 : ℝ) / 4 ≤ ‖1 - z‖ :=
      h1.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))
    linarith
  rw [norm_eval_derivative_pow_one_sub_X, norm_eval_pow_one_sub_X]
  conv_rhs => rhs; rw [show n = (n - 1) + 1 by omega, pow_succ']
  calc (n : ℝ) * ‖1 - z‖ ^ (n - 1)
      = (n : ℝ) * ‖1 - z‖ ^ (n - 1) * 1 := (mul_one _).symm
    _ ≤ (n : ℝ) * ‖1 - z‖ ^ (n - 1) * (4 * ‖1 - z‖) :=
        mul_le_mul_of_nonneg_left hre
          (mul_nonneg (Nat.cast_nonneg n) (pow_nonneg (norm_nonneg _) _))
    _ = 4 * (n : ℝ) * (‖1 - z‖ * ‖1 - z‖ ^ (n - 1)) := by ring

private lemma norm_deriv_pow_one_sub_X_le_of_re_gt {K : Set ℂ} (hK : IsCompact K)
    (hdiam : diam K = 2) (hneg1 : (-1 : ℂ) ∈ K) (n : ℕ) {z : ℂ} (hzK : z ∈ K)
    (hz_re : 3 / 4 < z.re) :
    ‖((1 - (Polynomial.X : ℂ[X])) ^ n).derivative.eval z‖ ≤ (n : ℝ) := by
  have hdist : ‖z + 1‖ ≤ 2 := by
    rw [show z + 1 = z - (-1 : ℂ) by ring, ← dist_eq_norm, ← hdiam, diam_def]
    exact Metric.dist_le_diam_of_mem hK.isBounded hzK hneg1
  have hsq1 : ‖z + 1‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg (z + 1)]
  have hnorm_sq : ∀ w : ℂ, ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := fun w ↦ by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
  have hsq2 : ‖1 - z‖ ^ 2 ≤ 1 := by
    have h1 := hnorm_sq (z + 1)
    have h2 := hnorm_sq (1 - z)
    simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im,
      Complex.sub_re, Complex.sub_im] at h1 h2
    have hid : (1 - z.re) ^ 2 + (0 - z.im) ^ 2 =
        ((z.re + 1) ^ 2 + (z.im + 0) ^ 2) - 4 * z.re := by ring
    linarith
  have hnorm_le : ‖1 - z‖ ≤ 1 := by nlinarith [norm_nonneg (1 - z)]
  rw [norm_eval_derivative_pow_one_sub_X]
  calc (n : ℝ) * ‖1 - z‖ ^ (n - 1)
      ≤ (n : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) hnorm_le) (Nat.cast_nonneg n)
    _ = n := mul_one _

private lemma largeWidth_lq_integral_K1_K2 {K : Set ℂ} (hK : IsCompact K) {μ : Measure ℂ}
    (hμ_top : μ K ≠ ⊤) (hdiam : diam K = 2) (hneg1 : (-1 : ℂ) ∈ K) {θ : ℝ} (hθ : 0 < θ)
    {n : ℕ} (hn : 1 ≤ n) {q : ℝ} (hq : 0 < q)
    (hJ_low : (θ / 2) * (μ K).toReal ≤
      ∫ z in K, ‖((1 - (Polynomial.X : ℂ[X])) ^ n).eval z‖ ^ q ∂μ) :
    ∫ z in K, ‖((1 - (Polynomial.X : ℂ[X])) ^ n).derivative.eval z‖ ^ q ∂μ ≤
      ((4 * (n : ℝ)) ^ q * (1 + 2 / θ)) *
        ∫ z in K, ‖((1 - (Polynomial.X : ℂ[X])) ^ n).eval z‖ ^ q ∂μ := by
  let p : ℂ[X] := (1 - Polynomial.X) ^ n
  let K₁ : Set ℂ := {z ∈ K | z.re ≤ 3 / 4}
  let K₂ : Set ℂ := {z ∈ K | 3 / 4 < z.re}
  have hK₁_sub : K₁ ⊆ K := fun _ hz ↦ hz.1
  have hK₂_sub : K₂ ⊆ K := fun _ hz ↦ hz.1
  have hK_eq : K = K₁ ∪ K₂ := by
    ext z; simp only [K₁, K₂, mem_union, mem_sep_iff]
    exact ⟨fun hz ↦ (le_or_gt z.re (3 / 4)).imp (fun h ↦ ⟨hz, h⟩) (fun h ↦ ⟨hz, h⟩),
      fun h ↦ h.elim And.left And.left⟩
  have hdisj : Disjoint K₁ K₂ := Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1.2 h2.2
  have hK₁_meas : MeasurableSet K₁ :=
    hK.isClosed.measurableSet.inter
      (isClosed_le Complex.continuous_re continuous_const).measurableSet
  have hK₂_meas : MeasurableSet K₂ :=
    hK.isClosed.measurableSet.inter (isOpen_lt continuous_const Complex.continuous_re).measurableSet
  have hint_p : IntegrableOn (fun z : ℂ ↦ ‖p.eval z‖ ^ q) K μ :=
    integrableOn_norm_rpow_of_isCompact hK hμ_top hq.le p
  have hint_d : IntegrableOn (fun z : ℂ ↦ ‖p.derivative.eval z‖ ^ q) K μ :=
    integrableOn_norm_rpow_of_isCompact hK hμ_top hq.le p.derivative
  have hJ₁ : ∫ z in K₁, ‖p.derivative.eval z‖ ^ q ∂μ ≤
      (4 * (n : ℝ)) ^ q * ∫ z in K, ‖p.eval z‖ ^ q ∂μ := by
    have hmono1 : ∫ z in K₁, ‖p.derivative.eval z‖ ^ q ∂μ ≤
        ∫ z in K₁, (4 * (n : ℝ)) ^ q * ‖p.eval z‖ ^ q ∂μ := by
      refine setIntegral_mono_on (hint_d.mono_set hK₁_sub) ((hint_p.mono_set hK₁_sub).const_mul _)
        hK₁_meas fun z hz ↦ ?_
      rw [← Real.mul_rpow (by positivity) (norm_nonneg _)]
      exact Real.rpow_le_rpow (norm_nonneg _)
        (norm_deriv_pow_one_sub_X_le_of_re_le hn hz.2) hq.le
    have hmono2 : ∫ z in K₁, ‖p.eval z‖ ^ q ∂μ ≤ ∫ z in K, ‖p.eval z‖ ^ q ∂μ :=
      setIntegral_mono_set hint_p (ae_of_all _ fun _ ↦ Real.rpow_nonneg (norm_nonneg _) q)
        hK₁_sub.eventuallySubset
    rw [integral_const_mul] at hmono1
    exact hmono1.trans (mul_le_mul_of_nonneg_left hmono2 (by positivity))
  have hμK₂_top : μ K₂ ≠ ⊤ := ((measure_mono hK₂_sub).trans_lt hμ_top.lt_top).ne
  have hJ₂_base : ∫ z in K₂, ‖p.derivative.eval z‖ ^ q ∂μ ≤ (n : ℝ) ^ q * (μ K).toReal := by
    have hmono1 : ∫ z in K₂, ‖p.derivative.eval z‖ ^ q ∂μ ≤ ∫ _ in K₂, (n : ℝ) ^ q ∂μ := by
      refine setIntegral_mono_on (hint_d.mono_set hK₂_sub) (integrableOn_const hμK₂_top)
        hK₂_meas fun z hz ↦ Real.rpow_le_rpow (norm_nonneg _)
          (norm_deriv_pow_one_sub_X_le_of_re_gt hK hdiam hneg1 n hz.1 hz.2) hq.le
    rw [setIntegral_const, smul_eq_mul, Measure.real_def, mul_comm] at hmono1
    exact hmono1.trans (mul_le_mul_of_nonneg_left
      (ENNReal.toReal_mono hμ_top (measure_mono hK₂_sub)) (by positivity))
  have hμ_le_J : (μ K).toReal ≤ (2 / θ) * ∫ z in K, ‖p.eval z‖ ^ q ∂μ := by
    have h := mul_le_mul_of_nonneg_left hJ_low (show (0 : ℝ) ≤ 2 / θ by positivity)
    rwa [← mul_assoc, show (2 / θ) * (θ / 2) = 1 by field_simp, one_mul] at h
  have hJ_nn : 0 ≤ ∫ z in K, ‖p.eval z‖ ^ q ∂μ :=
    MeasureTheory.integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) q
  have hJ₂ : ∫ z in K₂, ‖p.derivative.eval z‖ ^ q ∂μ ≤
      (4 * (n : ℝ)) ^ q * (2 / θ) * ∫ z in K, ‖p.eval z‖ ^ q ∂μ := by
    have hn_le : (n : ℝ) ^ q ≤ (4 * (n : ℝ)) ^ q :=
      Real.rpow_le_rpow (Nat.cast_nonneg n) (by linarith) hq.le
    calc ∫ z in K₂, ‖p.derivative.eval z‖ ^ q ∂μ
        ≤ (n : ℝ) ^ q * (μ K).toReal := hJ₂_base
      _ ≤ (n : ℝ) ^ q * ((2 / θ) * ∫ z in K, ‖p.eval z‖ ^ q ∂μ) :=
          mul_le_mul_of_nonneg_left hμ_le_J (by positivity)
      _ = (n : ℝ) ^ q * (2 / θ) * ∫ z in K, ‖p.eval z‖ ^ q ∂μ := by ring
      _ ≤ (4 * (n : ℝ)) ^ q * (2 / θ) * ∫ z in K, ‖p.eval z‖ ^ q ∂μ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hn_le (by positivity)) hJ_nn
  conv_lhs => rw [hK_eq]
  rw [setIntegral_union hdisj hK₂_meas (hint_d.mono_set hK₁_sub) (hint_d.mono_set hK₂_sub)]
  linarith

private lemma largeWidth_lq_ratio_left {K : Set ℂ} (hK : IsCompact K) {μ : Measure ℂ}
    (hμ0 : 0 < μ K) (hμ_top : μ K ≠ ⊤) (hdiam : diam K = 2) (hneg1 : (-1 : ℂ) ∈ K)
    {δ θ : ℝ} (hδ : δ < 1) (hθ : 0 < θ)
    (hleft : (θ / 2) * (μ K).toReal ≤ (μ (kSliceLeft K δ)).toReal)
    (hw : (1 - δ) / mVal ≤ width K) {n : ℕ} (hn : 1 ≤ n) {q : ℝ} (hq : 0 < q) :
    0 < lqNorm K μ q ((1 - (Polynomial.X : ℂ[X])) ^ n) ∧
      lqNorm K μ q (Polynomial.derivative ((1 - (Polynomial.X : ℂ[X])) ^ n)) /
        lqNorm K μ q ((1 - (Polynomial.X : ℂ[X])) ^ n) ≤
          theorem1Const (ENNReal.ofReal q) δ θ * (width K / 4) * n := by
  let p : ℂ[X] := (1 - Polynomial.X) ^ n
  have hJ_low : (θ / 2) * (μ K).toReal ≤ ∫ z in K, ‖p.eval z‖ ^ q ∂μ :=
    largeWidth_J_low hK hμ_top hleft n hq.le
  have hJ_sum : ∫ z in K, ‖p.derivative.eval z‖ ^ q ∂μ ≤
      ((4 * (n : ℝ)) ^ q * (1 + 2 / θ)) * ∫ z in K, ‖p.eval z‖ ^ q ∂μ :=
    largeWidth_lq_integral_K1_K2 hK hμ_top hdiam hneg1 hθ hn hq hJ_low
  have hμK_pos : 0 < (μ K).toReal := ENNReal.toReal_pos hμ0.ne' hμ_top
  have hJ_pos : 0 < ∫ z in K, ‖p.eval z‖ ^ q ∂μ :=
    lt_of_lt_of_le (mul_pos (half_pos hθ) hμK_pos) hJ_low
  have hnorm_p_pos : 0 < lqNorm K μ q p := by
    rw [lqNorm_def]; exact Real.rpow_pos_of_pos hJ_pos (1 / q)
  have hlq_deriv_le : lqNorm K μ q p.derivative ≤
      4 * (n : ℝ) * (1 + 2 / θ) ^ (1 / q) * lqNorm K μ q p := by
    rw [lqNorm_def, lqNorm_def]
    have hpow := Real.rpow_le_rpow
      (MeasureTheory.integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) q)
      hJ_sum (one_div_nonneg.mpr hq.le)
    rw [Real.mul_rpow (by positivity) hJ_pos.le, Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul (by positivity), mul_one_div_cancel hq.ne', Real.rpow_one] at hpow
    exact hpow
  refine ⟨hnorm_p_pos, ?_⟩
  have hdiv_le : lqNorm K μ q p.derivative / lqNorm K μ q p ≤
      4 * (n : ℝ) * (1 + 2 / θ) ^ (1 / q) :=
    (div_le_iff₀ hnorm_p_pos).mpr hlq_deriv_le
  have hm_w : 1 ≤ mVal * width K / (1 - δ) := by
    have h1 : 1 - δ ≤ mVal * width K := by
      have h' := (div_le_iff₀ mVal_pos).mp hw
      linarith
    exact (one_le_div (sub_pos.mpr hδ)).mpr h1
  have h4_le : (4 : ℝ) ≤ (121 / (1 - δ)) * (width K / 4) := by
    have hw_nn : 0 ≤ width K := width_nonneg hK.isBounded
    have h16 : 16 * mVal ≤ 121 := sixteen_mul_m_le_121
    calc (4 : ℝ) ≤ 4 * (mVal * width K / (1 - δ)) := by linarith
      _ = (16 * mVal / (1 - δ)) * (width K / 4) := by ring
      _ ≤ (121 / (1 - δ)) * (width K / 4) :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h16 (sub_pos.mpr hδ).le)
            (by positivity)
  rw [theorem1Const_ofReal hq δ θ]
  calc lqNorm K μ q p.derivative / lqNorm K μ q p
      ≤ 4 * (n : ℝ) * (1 + 2 / θ) ^ (1 / q) := hdiv_le
    _ = 4 * ((1 + 2 / θ) ^ (1 / q) * (n : ℝ)) := by ring
    _ ≤ ((121 / (1 - δ)) * (width K / 4)) * ((1 + 2 / θ) ^ (1 / q) * (n : ℝ)) :=
        mul_le_mul_of_nonneg_right h4_le (by positivity)
    _ = (121 / (1 - δ)) * (1 + 2 / θ) ^ (1 / q) * (width K / 4) * (n : ℝ) := by ring

private lemma largeWidth_left {K : Set ℂ} (hK : IsCompact K) {μ : Measure ℂ}
    (hμ0 : 0 < μ K) (hμ_top : μ K ≠ ⊤) (hdiam : diam K = 2)
    (hneg1 : (-1 : ℂ) ∈ K) (hpos1 : (1 : ℂ) ∈ K) {δ θ : ℝ} (hδ : δ < 1) (hθ : 0 < θ)
    (hleft : (θ / 2) * (μ K).toReal ≤ (μ (kSliceLeft K δ)).toReal)
    (hw : (1 - δ) / mVal ≤ width K) {n : ℕ} (hn : 1 ≤ n) {q : ℝ≥0∞} (hq : 0 < q) :
    turanErodConst n q K μ ≤ theorem1Const q δ θ * (width K / 4) * n := by
  let p : ℂ[X] := (1 - Polynomial.X) ^ n
  have hp_mem : p ∈ polyZerosIn n K := pow_one_sub_X_mem_polyZerosIn hpos1 n
  by_cases htop : q = ⊤
  · subst htop
    have hp_ne : linfNorm K μ p ≠ 0 := by
      have h1 := one_le_linfNorm_pow_one_sub_X hK hμ0 hμ_top hθ hleft n
      linarith
    have hB_ev : ∀ᶠ r : ℝ in Filter.atTop,
        lqNorm K μ r p.derivative / lqNorm K μ r p ≤
          theorem1Const (ENNReal.ofReal r) δ θ * (width K / 4) * n :=
      Filter.eventually_atTop.mpr ⟨1, fun r hr ↦
        (largeWidth_lq_ratio_left hK hμ0 hμ_top hdiam hneg1 hδ hθ hleft hw hn
          (by linarith)).2⟩
    have hB : Filter.Tendsto
        (fun r : ℝ ↦ theorem1Const (ENNReal.ofReal r) δ θ * (width K / 4) * n)
        Filter.atTop (𝓝 (theorem1Const ⊤ δ θ * (width K / 4) * n)) :=
      ((tendsto_theorem1Const δ hθ).mul_const (width K / 4)).mul_const (n : ℝ)
    exact turanErodConst_le_of_tendsto_lq hK hμ0 hμ_top hp_mem hp_ne hB_ev hB
  · have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq.ne' htop
    have hpair := largeWidth_lq_ratio_left hK hμ0 hμ_top hdiam hneg1 hδ hθ hleft hw hn hq_pos
    have hp_ne : lpNorm K μ q p ≠ 0 := by
      rw [lpNorm_eq_lqNorm _ _ htop]; exact hpair.1.ne'
    have hratio : lpNorm K μ q p.derivative / lpNorm K μ q p ≤
        theorem1Const q δ θ * (width K / 4) * n := by
      rw [lpNorm_eq_lqNorm _ _ htop, lpNorm_eq_lqNorm _ _ htop]
      conv_rhs => rw [← ENNReal.ofReal_toReal htop]
      exact hpair.2
    exact turanErodConst_le_of_mem hp_mem hp_ne hratio

private lemma largeWidth_normalized_of_le_one_le {K : Set ℂ} (hK : IsCompact K) {μ : Measure ℂ}
    (hμ_top : μ K ≠ ⊤) (hdiam : diam K = 2) (hneg1 : (-1 : ℂ) ∈ K) (hpos1 : (1 : ℂ) ∈ K)
    {δ θ : ℝ} (hδ : δ < 1) (hθ : 0 < θ)
    (hslice : ENNReal.ofReal θ * μ K ≤ μ (kSlice K (-1) 1 δ))
    (hw : (1 - δ) / mVal ≤ width K) {n : ℕ} (hn : 1 ≤ n) {q : ℝ≥0∞} (hq : 0 < q) :
    turanErodConst n q K μ ≤ theorem1Const q δ θ * (width K / 4) * n := by
  have hrhs_nn : 0 ≤ theorem1Const q δ θ * (width K / 4) * (n : ℝ) := by
    have hC_nn : 0 ≤ theorem1Const q δ θ := by
      rw [theorem1Const_def]
      exact mul_nonneg (div_nonneg (by norm_num) (sub_pos.mpr hδ).le)
        (Real.rpow_nonneg (by positivity) _)
    exact mul_nonneg (mul_nonneg hC_nn (div_nonneg (width_nonneg hK.isBounded) (by norm_num)))
      (Nat.cast_nonneg n)
  by_cases hμ0 : μ K = 0
  · rwa [turanErodConst_eq_zero_of_measure_zero n hq.ne' hμ0]
  · have hμ_pos : 0 < μ K := pos_iff_ne_zero.mpr hμ0
    have hμ_slice_top : μ (kSlice K (-1) 1 δ) ≠ ⊤ :=
      ((measure_mono (kSlice_subset K (-1) 1 δ)).trans_lt hμ_top.lt_top).ne
    have hμL_top : μ (kSliceLeft K δ) ≠ ⊤ :=
      ((measure_mono (kSliceLeft_subset K δ)).trans_lt hμ_top.lt_top).ne
    have hμR_top : μ (kSliceRight K δ) ≠ ⊤ :=
      ((measure_mono (kSliceRight_subset K δ)).trans_lt hμ_top.lt_top).ne
    have hslice_real : θ * (μ K).toReal ≤ (μ (kSlice K (-1) 1 δ)).toReal := by
      have h := ENNReal.toReal_mono hμ_slice_top hslice
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hθ.le] at h
    have hsum_real : (μ (kSlice K (-1) 1 δ)).toReal ≤
        (μ (kSliceLeft K δ)).toReal + (μ (kSliceRight K δ)).toReal := by
      have hunion : μ (kSlice K (-1) 1 δ) ≤ μ (kSliceLeft K δ) + μ (kSliceRight K δ) := by
        rw [kSlice_eq_union_halves]; exact measure_union_le _ _
      have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hμL_top, hμR_top⟩) hunion
      rwa [ENNReal.toReal_add hμL_top hμR_top] at h
    have hhalves : (θ / 2) * (μ K).toReal ≤ (μ (kSliceLeft K δ)).toReal ∨
        (θ / 2) * (μ K).toReal ≤ (μ (kSliceRight K δ)).toReal := by
      by_contra hnot
      push Not at hnot
      linarith
    rcases hhalves with hleft | hright
    · exact largeWidth_left hK hμ_pos hμ_top hdiam hneg1 hpos1 hδ hθ hleft hw hn hq
    · let φ : ℂ → ℂ := affineMap (-1) 0
      let K' : Set ℂ := φ '' K
      let μ' : Measure ℂ := μ.map φ
      let e : ℂ ≃ₜ ℂ := Homeomorph.neg ℂ
      have hφ_eq : φ = (e : ℂ → ℂ) := by
        ext z; simp [φ, e, affineMap_apply]
      have hκ : (-1 : ℂ) ≠ 0 := by norm_num
      have hκ_norm : ‖(-1 : ℂ)‖ = 1 := by simp
      have hmap_apply : ∀ S : Set ℂ, μ' (φ '' S) = μ S := fun S ↦ by
        dsimp only [μ']
        rw [hφ_eq, e.measurableEmbedding.map_apply, e.injective.preimage_image]
      have hK'_cpt : IsCompact K' := by
        dsimp only [K']; rw [hφ_eq]; exact hK.image e.continuous
      have hμ'_pos : 0 < μ' K' := by rwa [hmap_apply K]
      have hμ'_top : μ' K' ≠ ⊤ := by rwa [hmap_apply K]
      have hdiam' : diam K' = 2 := by
        dsimp only [K']; rw [diam_image_affineMap hκ 0 K, hκ_norm, one_mul, hdiam]
      have hneg1' : (-1 : ℂ) ∈ K' := ⟨1, hpos1, by simp [φ, affineMap_apply]⟩
      have hpos1' : (1 : ℂ) ∈ K' := ⟨-1, hneg1, by simp [φ, affineMap_apply]⟩
      have hw' : (1 - δ) / mVal ≤ width K' := by
        dsimp only [K']; rwa [width_image_affineMap hκ 0 hK.isBounded, hκ_norm, one_mul]
      have himg_right : φ '' kSliceRight K δ = kSliceLeft K' δ := by
        ext w
        simp only [K', kSliceRight, kSliceLeft, kSlice_neg_one_one, mem_image, mem_sep_iff,
          Set.mem_Icc]
        constructor
        · rintro ⟨z, ⟨⟨hzK, hz_lo, hz_hi⟩, hz_nonneg⟩, rfl⟩
          have hre : (φ z).re = -z.re := by simp [φ, affineMap_apply]
          refine ⟨⟨⟨z, hzK, rfl⟩, ?_, ?_⟩, ?_⟩ <;> linarith
        · rintro ⟨⟨⟨z, hzK, rfl⟩, hw_lo, hw_hi⟩, hw_nonpos⟩
          have hre : (φ z).re = -z.re := by simp [φ, affineMap_apply]
          exact ⟨z, ⟨⟨hzK, by linarith, by linarith⟩, by linarith⟩, rfl⟩
      have hleft' : (θ / 2) * (μ' K').toReal ≤ (μ' (kSliceLeft K' δ)).toReal := by
        rw [← himg_right, hmap_apply (kSliceRight K δ), hmap_apply K]; exact hright
      have hbound' :=
        largeWidth_left hK'_cpt hμ'_pos hμ'_top hdiam' hneg1' hpos1' hδ hθ hleft' hw' hn hq
      have hw_eq : width K' = width K := by
        dsimp only [K']; rw [width_image_affineMap hκ 0 hK.isBounded, hκ_norm, one_mul]
      rw [hw_eq] at hbound'
      rw [turanErodConst_affineMap hκ 0 n hq.ne' K μ, hκ_norm, one_mul]
      exact hbound'

/-- Normalized large-width Turán–Erőd upper bound for finite `q > 0` and degree `n ≥ 1`,
assuming `(1 - δ) / (5 + √(e² - 1)) ≤ width K`. -/
theorem largeWidth_normalized_of_le_real {K : Set ℂ} (hK : IsCompact K) {μ : Measure ℂ}
    (hμ_top : μ K ≠ ⊤) (hdiam : diam K = 2) (hneg1 : (-1 : ℂ) ∈ K) (hpos1 : (1 : ℂ) ∈ K)
    {δ θ : ℝ} (hδ : δ < 1) (hθ : 0 < θ)
    (hslice : ENNReal.ofReal θ * μ K ≤ μ (kSlice K (-1) 1 δ))
    (hw : (1 - δ) / (5 + Real.sqrt (Real.exp 2 - 1)) ≤ width K)
    {n : ℕ} (hn : 1 ≤ n) {q : ℝ} (hq : 0 < q) :
    turanErodConst n (ENNReal.ofReal q) K μ ≤
      theorem1Const (ENNReal.ofReal q) δ θ * (width K / 4) * n :=
  largeWidth_normalized_of_le_one_le hK hμ_top hdiam hneg1 hpos1 hδ hθ hslice hw hn
    (ENNReal.ofReal_pos.mpr hq)

/-- Unified normalized large-width Turán–Erőd upper bound for all `n : ℕ` and all `q : ℝ≥0∞`
with `0 < q` (including `q = ⊤`), assuming `(1 - δ) / (5 + √(e² - 1)) < width K`. -/
theorem largeWidth_normalized {K : Set ℂ} (hK : IsCompact K) {μ : Measure ℂ}
    (hμ_top : μ K ≠ ⊤) (hdiam : diam K = 2) (hneg1 : (-1 : ℂ) ∈ K) (hpos1 : (1 : ℂ) ∈ K)
    {δ θ : ℝ} (hδ : δ < 1) (hθ : 0 < θ)
    (hslice : ENNReal.ofReal θ * μ K ≤ μ (kSlice K (-1) 1 δ))
    (hw : (1 - δ) / (5 + Real.sqrt (Real.exp 2 - 1)) < width K)
    (n : ℕ) {q : ℝ≥0∞} (hq : 0 < q) :
    turanErodConst n q K μ ≤ theorem1Const q δ θ * (width K / 4) * n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [turanErodConst_zero hq.ne' K μ]
    have hC_nn : 0 ≤ theorem1Const q δ θ := by
      rw [theorem1Const_def]
      exact mul_nonneg (div_nonneg (by norm_num) (sub_pos.mpr hδ).le)
        (Real.rpow_nonneg (by positivity) _)
    exact mul_nonneg (mul_nonneg hC_nn (div_nonneg (width_nonneg hK.isBounded) (by norm_num)))
      (Nat.cast_nonneg 0)
  · exact largeWidth_normalized_of_le_one_le hK hμ_top hdiam hneg1 hpos1 hδ hθ hslice hw.le hn hq

end Papers.arxiv_2306_14315
