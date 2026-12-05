module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yun-Feng Lo, Yen-Chi Lee, Min-Hsiu Hsieh,
   "Capacity Bounds for Vertically-Drifted First Arrival Position Channels under a Covariance
   Constraint", arXiv:2305.02706 (v1), https://arxiv.org/abs/2305.02706v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Bounds
public import Papers.arxiv_2305_02706.CharacteristicFunction

/-!
# PDF Non-Factorizability, Non-Stability, and Weak Stability of VDFAP Distributions

Formalization of the direct PDF non-factorizability argument of Section 3.A and the
non-stability and weak stability results of Section 3.B of:
Yun-Feng Lo, Yen-Chi Lee, and Min-Hsiu Hsieh, *"Capacity Bounds for Vertically-Drifted First
Arrival Position Channels under a Covariance Constraint"*, `arXiv:2305.02706v1`.

## Main declarations

- **Section 3.A — Direct PDF non-factorizability**:
  - `Papers.arxiv_2305_02706.not_exists_prod_marginal_vdfapDensity`:
    for every $d \ge 2$, the $d$-dimensional VDFAP density cannot be factored as a product of
    univariate coordinate factors $\prod_{k=0}^{d-1} g_k(n_k)$.
- **Section 3.B — Non-stability and weak stability**:
  - `Papers.arxiv_2305_02706.not_isMultivariateSAS_vdfapMeasure`,
    `Papers.arxiv_2305_02706.not_isMultivariateSAS_id_vdfapMeasure`,
    `Papers.arxiv_2305_02706.not_exists_shift_scale_stable_vdfapCF`,
    `Papers.arxiv_2305_02706.not_exists_strictly_stable_vdfapCF`,
    `Papers.arxiv_2305_02706.not_exists_general_stable_vdfapCF`: refutations of multivariate
    $S\alpha S$, $m$-fold shift-scale stability, strict stability, and general $\alpha$-stable
    CF representations.
  - `Papers.arxiv_2305_02706.vdfapCF_mul`, `Papers.arxiv_2305_02706.vdfapMeasure_conv`,
    `Papers.arxiv_2305_02706.IndepFun.map_add_vdfapMeasure`: weak stability under convolution
    and independent addition at common normalized drift $u$.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric ProbabilityTheory Real Set
open scoped ENNReal InnerProductSpace NNReal ProbabilityTheory RealInnerProductSpace Topology

namespace ProbabilityTheory

/-- Spectral scale power $\int_{S} |\langle t, s \rangle|^\alpha \, \mathrm{d}\Gamma(s)$
for multivariate $S\alpha S$ distributions. -/
def spectralScalePow {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] (α : ℝ) (Γ : Measure (Metric.sphere (0 : E) 1)) (t : E) : ℝ :=
  ∫ s : Metric.sphere (0 : E) 1, |⟪t, (s : E)⟫_ℝ| ^ α ∂Γ

private theorem spectralScalePow_smul_right {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] (α : ℝ)
    (Γ : Measure (Metric.sphere (0 : E) 1)) (c : ℝ) (t : E) :
    spectralScalePow α Γ (c • t) = |c| ^ α * spectralScalePow α Γ t := by
  simp only [spectralScalePow, real_inner_smul_left, abs_mul]
  simp_rw [Real.mul_rpow (abs_nonneg c) (abs_nonneg _), integral_const_mul]

/-- Multivariate symmetric $\alpha$-stable ($S\alpha S$) predicate via characteristic function. -/
structure IsMultivariateSAS {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (P : Measure Ω) (α : ℝ) (Γ : Measure (Metric.sphere (0 : E) 1)) (Z : Ω → E) : Prop where
  charFun_eq : ∀ t : E, charFun (P.map Z) t = Complex.exp (-(spectralScalePow α Γ t : ℂ))

end ProbabilityTheory

namespace Papers.arxiv_2305_02706

/-! ### Section 3.A: Direct PDF non-factorizability -/

/-- Direct PDF non-factorizability (Section 3.A): for any $d \ge 2$, $u \ne 0$, $\lambda > 0$, and
$i \ne j$, the $d$-dimensional VDFAP density $f^{(d)}_{\boldsymbol{N}}(\boldsymbol{n})$ cannot
be factored as a product of univariate coordinate functions
$\prod_{k=0}^{d-1} g_k(n_k)$. -/
theorem not_exists_prod_marginal_vdfapDensity (d : ℕ) {u lam : ℝ}
    (hu : u ≠ 0) (hlam : 0 < lam) {i j : Fin d} (hij : i ≠ j) :
    ¬ ∃ g : Fin d → ℝ → ℝ,
      ∀ n : EuclideanSpace ℝ (Fin d), vdfapDensity d u lam n = ∏ k : Fin d, g k (n k) := by
  rintro ⟨g, hg⟩
  have hu_pos : 0 < |u| := abs_pos.mpr hu
  let e_i : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i 1
  let e_j : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single j 1
  have hei : ‖e_i‖ = 1 := by simp [e_i]
  have hej : ‖e_j‖ = 1 := by simp [e_j]
  have hij0 : ⟪e_i, e_j⟫ = 0 := by
    simp [e_i, e_j, EuclideanSpace.inner_single_left, hij.symm]
  have heij_sq : ‖e_i + e_j‖ ^ 2 = 2 := by
    rw [norm_add_sq_real, hei, hej, hij0]; ring
  have hcross (r : ℝ) :
      vdfapDensity d u lam (r • (e_i + e_j)) * vdfapDensity d u lam 0 =
        vdfapDensity d u lam (r • e_i) * vdfapDensity d u lam (r • e_j) := by
    rw [hg, hg, hg, hg, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rcases eq_or_ne k i with rfl | hki
    · simp [e_i, e_j, hij]
    · rcases eq_or_ne k j with rfl | hkj
      · simp [e_i, e_j, hij.symm, mul_comm]
      · simp [e_i, e_j, hki, hkj]
  set C : ℝ :=
    2 * lam * (|u| / Real.sqrt (2 * Real.pi)) ^ (d + 1) * Real.exp (lam * |u|) *
      (Real.sqrt (2 * Real.pi / (|u| * lam)) *
        Real.exp ((((d : ℝ) + 1) / 2) ^ 2 / (2 * (|u| * lam))) /
        (|u| * lam) ^ (((d : ℝ) + 1) / 2))
  have hC_pos : 0 < C := by dsimp [C]; positivity
  have hRHS (r : ℝ) (hr : 0 ≤ r) :
      vdfapDensity d u lam (r • e_i) * vdfapDensity d u lam (r • e_j) ≤
        C ^ 2 * Real.exp (-(2 * |u|) * r) := by
    have hi_le : vdfapDensity d u lam (r • e_i) ≤ C * Real.exp (-|u| * r) := by
      have h := vdfapDensity_le_const_mul_exp d hu hlam (r • e_i)
      rwa [norm_smul, hei, mul_one, Real.norm_eq_abs, abs_of_nonneg hr] at h
    have hj_le : vdfapDensity d u lam (r • e_j) ≤ C * Real.exp (-|u| * r) := by
      have h := vdfapDensity_le_const_mul_exp d hu hlam (r • e_j)
      rwa [norm_smul, hej, mul_one, Real.norm_eq_abs, abs_of_nonneg hr] at h
    calc
      vdfapDensity d u lam (r • e_i) * vdfapDensity d u lam (r • e_j)
          ≤ (C * Real.exp (-|u| * r)) * (C * Real.exp (-|u| * r)) :=
            mul_le_mul hi_le hj_le (vdfapDensity_nonneg d hu hlam _) (by positivity)
      _ = C ^ 2 * Real.exp (-(2 * |u|) * r) := by
            rw [mul_mul_mul_comm, ← sq, ← Real.exp_add]
            congr 2; ring
  let ν : ℝ := ((d : ℝ) + 1) / 2
  set pref : ℝ :=
    2 * lam * (|u| / Real.sqrt (2 * Real.pi)) ^ (d + 1) * Real.exp (lam * |u|)
  have hpref_pos : 0 < pref := by dsimp [pref]; positivity
  set f0 : ℝ := vdfapDensity d u lam 0
  have hf0_pos : 0 < f0 := vdfapDensity_pos d hu hlam 0
  let M : ℝ := |u| * (2 + lam)
  have hM_pos : 0 < M := by dsimp [M]; positivity
  set A₀ : ℝ :=
    pref * f0 * Real.exp (-(|u| * lam + 1)) / M ^ (d + 2)
  have hA₀_pos : 0 < A₀ := by dsimp [A₀]; positivity
  have hLHS (r : ℝ) (hr1 : 1 ≤ r) (hru : 1 / |u| ≤ r) :
      A₀ * Real.exp (-(Real.sqrt 2 * |u|) * r) / r ^ (d + 2) ≤
        vdfapDensity d u lam (r • (e_i + e_j)) * f0 := by
    have hr_pos : 0 < r := zero_lt_one.trans_le hr1
    set n := r • (e_i + e_j)
    set ρ : ℝ := |u| * Real.sqrt (‖n‖ ^ 2 + lam ^ 2)
    have hn_sq : ‖n‖ ^ 2 = 2 * r ^ 2 := by
      dsimp [n]
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr_pos.le, mul_pow, heij_sq]
      ring
    have hsqrt_ge : r ≤ Real.sqrt (‖n‖ ^ 2 + lam ^ 2) := by
      rw [hn_sq]
      exact Real.le_sqrt_of_sq_le (by nlinarith)
    have hρ1 : 1 ≤ ρ := by
      dsimp [ρ]
      calc (1 : ℝ) = |u| * (1 / |u|) := by field_simp [hu_pos.ne']
        _ ≤ |u| * r := mul_le_mul_of_nonneg_left hru hu_pos.le
        _ ≤ |u| * Real.sqrt (‖n‖ ^ 2 + lam ^ 2) :=
            mul_le_mul_of_nonneg_left hsqrt_ge hu_pos.le
    have hsqrt_le : Real.sqrt (‖n‖ ^ 2 + lam ^ 2) ≤ Real.sqrt 2 * r + lam := by
      rw [hn_sq]
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hterm : 0 ≤ 2 * Real.sqrt 2 * r * lam := by positivity
      nlinarith
    have hρ_le_lin : ρ ≤ Real.sqrt 2 * |u| * r + |u| * lam := by
      dsimp [ρ]
      calc |u| * Real.sqrt (‖n‖ ^ 2 + lam ^ 2)
          ≤ |u| * (Real.sqrt 2 * r + lam) := mul_le_mul_of_nonneg_left hsqrt_le hu_pos.le
        _ = Real.sqrt 2 * |u| * r + |u| * lam := by ring
    have hρ_le_Mr : ρ ≤ M * r := by
      have hs2_lt : Real.sqrt 2 ≤ 2 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
      have h1 : Real.sqrt 2 * |u| * r ≤ 2 * |u| * r := by
        calc Real.sqrt 2 * |u| * r
            = Real.sqrt 2 * (|u| * r) := by ring
          _ ≤ 2 * (|u| * r) := mul_le_mul_of_nonneg_right hs2_lt (by positivity)
          _ = 2 * |u| * r := by ring
      have h2 : |u| * lam ≤ |u| * lam * r := le_mul_of_one_le_right (by positivity) hr1
      dsimp [M]
      linarith
    have hK_low := Real.exp_neg_add_one_div_sqrt_le_besselK ν hρ1
    have hden_le : Real.sqrt ρ * ρ ^ ν ≤ ρ ^ (d + 2) := by
      have h1 : Real.sqrt ρ ≤ ρ ^ (1 : ℝ) := by
        rw [Real.sqrt_eq_rpow]
        exact Real.rpow_le_rpow_of_exponent_le hρ1 (by norm_num)
      have h2 : ρ ^ ν ≤ ρ ^ ((d + 1 : ℕ) : ℝ) := by
        refine Real.rpow_le_rpow_of_exponent_le hρ1 ?_
        dsimp [ν]
        push_cast
        linarith
      calc Real.sqrt ρ * ρ ^ ν
          ≤ ρ ^ (1 : ℝ) * ρ ^ ((d + 1 : ℕ) : ℝ) :=
            mul_le_mul h1 h2 (by positivity) (by positivity)
        _ = ρ * ρ ^ (d + 1) := by rw [Real.rpow_one, Real.rpow_natCast]
        _ = ρ ^ (d + 2) := by ring
    have hρ_pow_le : ρ ^ (d + 2) ≤ M ^ (d + 2) * r ^ (d + 2) := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) hρ_le_Mr (d + 2)
    have hratio : Real.exp (-(ρ + 1)) / (M ^ (d + 2) * r ^ (d + 2)) ≤
        Real.besselK ν ρ / ρ ^ ν := by
      have hρ_pos : 0 < ρ := zero_lt_one.trans_le hρ1
      have hdiv1 : Real.exp (-(ρ + 1)) / ρ ^ (d + 2) ≤
          (Real.exp (-(ρ + 1)) / Real.sqrt ρ) / ρ ^ ν := by
        rw [div_div]
        exact div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity) hden_le
      have hdiv2 : Real.exp (-(ρ + 1)) / (M ^ (d + 2) * r ^ (d + 2)) ≤
          Real.exp (-(ρ + 1)) / ρ ^ (d + 2) :=
        div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity) hρ_pow_le
      exact hdiv2.trans (hdiv1.trans (div_le_div_of_nonneg_right hK_low (by positivity)))
    have hexp_ge :
        Real.exp (-(|u| * lam + 1)) * Real.exp (-(Real.sqrt 2 * |u|) * r) ≤
          Real.exp (-(ρ + 1)) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    have hdens : pref * (Real.exp (-(ρ + 1)) / (M ^ (d + 2) * r ^ (d + 2))) ≤
        vdfapDensity d u lam n := by
      rw [vdfapDensity_def]
      exact mul_le_mul_of_nonneg_left hratio hpref_pos.le
    calc
      A₀ * Real.exp (-(Real.sqrt 2 * |u|) * r) / r ^ (d + 2)
          = (pref * (Real.exp (-(|u| * lam + 1)) *
              Real.exp (-(Real.sqrt 2 * |u|) * r) / (M ^ (d + 2) * r ^ (d + 2)))) * f0 := by
            dsimp [A₀]
            field_simp [(pow_pos hM_pos _).ne', (pow_pos hr_pos _).ne']
      _ ≤ (pref * (Real.exp (-(ρ + 1)) / (M ^ (d + 2) * r ^ (d + 2)))) * f0 := by
            refine mul_le_mul_of_nonneg_right ?_ hf0_pos.le
            refine mul_le_mul_of_nonneg_left ?_ hpref_pos.le
            exact div_le_div_of_nonneg_right hexp_ge (by positivity)
      _ ≤ vdfapDensity d u lam n * f0 := mul_le_mul_of_nonneg_right hdens hf0_pos.le
  set δ : ℝ := (2 - Real.sqrt 2) * |u|
  have hsqrt2_lt : Real.sqrt 2 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hδ_pos : 0 < δ := mul_pos (sub_pos.mpr hsqrt2_lt) hu_pos
  set m : ℕ := d + 3
  set R : ℝ := max (max 1 (1 / |u|)) ((C ^ 2 * (m.factorial : ℝ) / A₀ + 1) / δ ^ m)
  have hR1 : 1 ≤ R := (le_max_left 1 _).trans (le_max_left _ _)
  have hRu : 1 / |u| ≤ R := (le_max_right 1 _).trans (le_max_left _ _)
  have hR_big : (C ^ 2 * (m.factorial : ℝ) / A₀ + 1) / δ ^ m ≤ R := le_max_right _ _
  have hR_pos : 0 < R := zero_lt_one.trans_le hR1
  have hcomb :
      A₀ * Real.exp (-(Real.sqrt 2 * |u|) * R) / R ^ (d + 2) ≤
        C ^ 2 * Real.exp (-(2 * |u|) * R) := by
    calc A₀ * Real.exp (-(Real.sqrt 2 * |u|) * R) / R ^ (d + 2)
        ≤ vdfapDensity d u lam (R • (e_i + e_j)) * f0 := hLHS R hR1 hRu
      _ = vdfapDensity d u lam (R • e_i) * vdfapDensity d u lam (R • e_j) := hcross R
      _ ≤ C ^ 2 * Real.exp (-(2 * |u|) * R) := hRHS R hR_pos.le
  have hexp_bound : A₀ * Real.exp (δ * R) ≤ C ^ 2 * R ^ (d + 2) := by
    have hmul := mul_le_mul_of_nonneg_right hcomb
      (by positivity : 0 ≤ R ^ (d + 2) * Real.exp (2 * |u| * R))
    have hl :
        (A₀ * Real.exp (-(Real.sqrt 2 * |u|) * R) / R ^ (d + 2)) *
            (R ^ (d + 2) * Real.exp (2 * |u| * R)) = A₀ * Real.exp (δ * R) := by
      have hrp : R ^ (d + 2) ≠ 0 := (pow_pos hR_pos _).ne'
      calc
        (A₀ * Real.exp (-(Real.sqrt 2 * |u|) * R) / R ^ (d + 2)) *
            (R ^ (d + 2) * Real.exp (2 * |u| * R))
            = A₀ * (Real.exp (-(Real.sqrt 2 * |u|) * R) * Real.exp (2 * |u| * R)) *
                (R ^ (d + 2) / R ^ (d + 2)) := by ring
        _ = A₀ * Real.exp (δ * R) * 1 := by
              rw [div_self hrp, ← Real.exp_add]
              congr 3; dsimp [δ]; ring
        _ = A₀ * Real.exp (δ * R) := mul_one _
    have hr :
        (C ^ 2 * Real.exp (-(2 * |u|) * R)) * (R ^ (d + 2) * Real.exp (2 * |u| * R)) =
          C ^ 2 * R ^ (d + 2) := by
      have hex : Real.exp (-(2 * |u|) * R) * Real.exp (2 * |u| * R) = 1 := by
        rw [← Real.exp_add]; simp [mul_assoc]
      calc
        (C ^ 2 * Real.exp (-(2 * |u|) * R)) * (R ^ (d + 2) * Real.exp (2 * |u| * R))
            = C ^ 2 * R ^ (d + 2) * (Real.exp (-(2 * |u|) * R) * Real.exp (2 * |u| * R)) := by
              ring
        _ = C ^ 2 * R ^ (d + 2) := by rw [hex, mul_one]
    rwa [hl, hr] at hmul
  have hpoly : (δ * R) ^ m / (m.factorial : ℝ) ≤ Real.exp (δ * R) :=
    Real.pow_div_factorial_le_exp (δ * R) (by positivity) m
  have hpoly2 : A₀ * ((δ * R) ^ m / (m.factorial : ℝ)) ≤ C ^ 2 * R ^ (d + 2) :=
    (mul_le_mul_of_nonneg_left hpoly hA₀_pos.le).trans hexp_bound
  have hdiv : A₀ * δ ^ m * R / (m.factorial : ℝ) ≤ C ^ 2 := by
    have hR2_pos : 0 < R ^ (d + 2) := pow_pos hR_pos (d + 2)
    have hpow : (δ * R) ^ m = δ ^ m * R ^ (d + 2) * R := by
      dsimp [m]; rw [mul_pow, pow_succ]; ring
    rw [hpow] at hpoly2
    have hdiv' := div_le_div_of_nonneg_right hpoly2 hR2_pos.le
    rw [mul_div_cancel_right₀ _ hR2_pos.ne'] at hdiv'
    have hEq : A₀ * δ ^ m * R / (m.factorial : ℝ) =
        A₀ * (δ ^ m * R ^ (d + 2) * R / (m.factorial : ℝ)) / R ^ (d + 2) := by
      field_simp [hR2_pos.ne']
    linarith
  have hfac_pos : (0 : ℝ) < (m.factorial : ℝ) := by positivity
  have hbig : C ^ 2 + A₀ / (m.factorial : ℝ) ≤ A₀ * δ ^ m * R / (m.factorial : ℝ) := by
    have h1 := (div_le_iff₀ (pow_pos hδ_pos m)).mp hR_big
    have h2 : A₀ * (C ^ 2 * (m.factorial : ℝ) / A₀ + 1) ≤ A₀ * (R * δ ^ m) :=
      mul_le_mul_of_nonneg_left h1 hA₀_pos.le
    have h3 := div_le_div_of_nonneg_right h2 hfac_pos.le
    have h4 : A₀ * (C ^ 2 * (m.factorial : ℝ) / A₀ + 1) / (m.factorial : ℝ) =
        C ^ 2 + A₀ / (m.factorial : ℝ) := by
      field_simp [hA₀_pos.ne', hfac_pos.ne']
    have h5 : A₀ * (R * δ ^ m) / (m.factorial : ℝ) = A₀ * δ ^ m * R / (m.factorial : ℝ) := by
      ring
    linarith
  linarith [div_pos hA₀_pos hfac_pos]

/-! ### Section 3.B: Non-strict-stability and Weak Stability Property -/

/-- VDFAP distributions are not multivariate symmetric $\alpha$-stable ($S\alpha S$) for any
stability index $\alpha \in (0, 2]$ and spectral measure $\Gamma$,
refuting multivariate stable CF representation via `ProbabilityTheory.IsMultivariateSAS`. -/
theorem not_isMultivariateSAS_vdfapMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} (hd : 0 < d) {u lam α : ℝ} (hu : u ≠ 0) (hlam : 0 < lam)
    (Γ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1))
    (Z : Ω → EuclideanSpace ℝ (Fin d)) (hmap : P.map Z = vdfapMeasure d u lam) :
    ¬ ProbabilityTheory.IsMultivariateSAS P α Γ Z := by
  intro hSAS
  have hu_pos : 0 < |u| := abs_pos.mpr hu
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hcf_eq (k : ℝ) (hk : 0 ≤ k) :
      lam * |u| * (Real.sqrt (k ^ 2 + 1) - 1) =
        k ^ α * (|u| ^ α * ProbabilityTheory.spectralScalePow α Γ e₀) := by
    have hθ := hSAS.charFun_eq ((k * |u|) • e₀)
    rw [hmap, charFun_vdfapMeasure d hu hlam, vdfapCF_def, ← Complex.ofReal_neg,
      ← Complex.ofReal_exp, Complex.ofReal_inj] at hθ
    have hexp := Real.exp_injective hθ
    have hnorm : ‖(k * |u|) • e₀‖ ^ 2 + |u| ^ 2 = (k ^ 2 + 1) * |u| ^ 2 := by
      rw [norm_smul, he₀, mul_one, Real.norm_eq_abs, abs_mul, abs_of_nonneg hk, abs_abs]
      ring
    have hsqrt : Real.sqrt (‖(k * |u|) • e₀‖ ^ 2 + |u| ^ 2) - |u| =
        |u| * (Real.sqrt (k ^ 2 + 1) - 1) := by
      rw [hnorm, Real.sqrt_mul (by positivity), Real.sqrt_sq hu_pos.le]
      ring
    have hspec : ProbabilityTheory.spectralScalePow α Γ ((k * |u|) • e₀) =
        k ^ α * (|u| ^ α * ProbabilityTheory.spectralScalePow α Γ e₀) := by
      rw [ProbabilityTheory.spectralScalePow_smul_right, abs_mul, abs_of_nonneg hk, abs_abs,
        Real.mul_rpow hk hu_pos.le]
      ring
    nlinarith [hexp, hsqrt, hspec]
  set k₀ : ℝ := Real.sqrt 3
  have hk₀_pos : 0 < k₀ := Real.sqrt_pos.mpr (by norm_num)
  have hk₀_sq : k₀ ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h1 := hcf_eq k₀ hk₀_pos.le
  rw [hk₀_sq, show (3 : ℝ) + 1 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at h1
  have h2 := hcf_eq (2 * k₀) (by positivity)
  rw [mul_pow, show (2 : ℝ) ^ 2 * k₀ ^ 2 + 1 = 13 by rw [hk₀_sq]; ring,
    Real.mul_rpow (by norm_num) hk₀_pos.le] at h2
  have h4 := hcf_eq (4 * k₀) (by positivity)
  rw [mul_pow, show (4 : ℝ) ^ 2 * k₀ ^ 2 + 1 = 7 ^ 2 by rw [hk₀_sq]; ring,
    Real.sqrt_sq (by norm_num), Real.mul_rpow (by norm_num) hk₀_pos.le,
    show (4 : ℝ) = 2 * 2 by norm_num, Real.mul_rpow (by norm_num) (by norm_num), ← sq] at h4
  set c : ℝ := |u| ^ α * ProbabilityTheory.spectralScalePow α Γ e₀
  have hc_eq : lam * |u| = k₀ ^ α * c := by dsimp [c]; linarith [h1]
  have h2' : lam * |u| * (Real.sqrt 13 - 1) = (2 : ℝ) ^ α * (lam * |u|) := by
    calc lam * |u| * (Real.sqrt 13 - 1) = (2 : ℝ) ^ α * (k₀ ^ α * c) := by
          dsimp [c]; linarith [h2]
      _ = (2 : ℝ) ^ α * (lam * |u|) := by rw [← hc_eq]
  have h4' : 6 * (lam * |u|) = ((2 : ℝ) ^ α) ^ 2 * (lam * |u|) := by
    calc 6 * (lam * |u|) = ((2 : ℝ) ^ α) ^ 2 * (k₀ ^ α * c) := by
          dsimp [c]; linarith [h4]
      _ = ((2 : ℝ) ^ α) ^ 2 * (lam * |u|) := by rw [← hc_eq]
  have hlamu : lam * |u| ≠ 0 := (mul_pos hlam hu_pos).ne'
  have h2_val : (2 : ℝ) ^ α = Real.sqrt 13 - 1 :=
    mul_right_cancel₀ hlamu (by linarith [h2'])
  have h4_val : ((2 : ℝ) ^ α) ^ 2 = 6 :=
    mul_right_cancel₀ hlamu (by linarith [h4'])
  rw [h2_val] at h4_val
  have hsq13 : Real.sqrt 13 ^ 2 = 13 := Real.sq_sqrt (by norm_num)
  have hsq13_eq : Real.sqrt 13 = 4 := by nlinarith
  have h13 : (13 : ℝ) = 16 := by nlinarith [hsq13, hsq13_eq]
  norm_num at h13

/-- Direct law specialization of `not_isMultivariateSAS_vdfapMeasure` for
`vdfapMeasure d u lam`. -/
theorem not_isMultivariateSAS_id_vdfapMeasure {d : ℕ} (hd : 0 < d) {u lam α : ℝ}
    (hu : u ≠ 0) (hlam : 0 < lam)
    (Γ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) :
    ¬ ProbabilityTheory.IsMultivariateSAS (vdfapMeasure d u lam) α Γ id :=
  not_isMultivariateSAS_vdfapMeasure hd hu hlam Γ id Measure.map_id

/-- VDFAP distributions are not stable under arbitrary $m$-fold shift-scale normalization
(`m ≥ 2`): there do not exist $c \in \mathbb{R}$ and
$\boldsymbol{\gamma} \in \mathbb{R}^d$ such that
$(\Phi^{(d)}_{\boldsymbol{N}}(\boldsymbol{\omega}; u, \lambda))^m =
e^{i\langle\boldsymbol{\gamma}, \boldsymbol{\omega}\rangle}\,
\Phi^{(d)}_{\boldsymbol{N}}(c\boldsymbol{\omega}; u, \lambda)$ for all
$\boldsymbol{\omega} \in \mathbb{R}^d$. -/
theorem not_exists_shift_scale_stable_vdfapCF {d m : ℕ} (hd : 0 < d) (hm : 2 ≤ m) {u lam : ℝ}
    (hu : u ≠ 0) (hlam : 0 < lam) :
    ¬ ∃ (c : ℝ) (γ : EuclideanSpace ℝ (Fin d)), ∀ ω : EuclideanSpace ℝ (Fin d),
      (vdfapCF d u lam ω : ℂ) ^ m =
        Complex.exp (Complex.I * (⟪γ, ω⟫ : ℂ)) * (vdfapCF d u lam (c • ω) : ℂ) := by
  rintro ⟨c, γ, hc⟩
  have hu_pos : 0 < |u| := abs_pos.mpr hu
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hscale (k : ℝ) (hk : 0 ≤ k) :
      (m : ℝ) * Real.sqrt (k + 1) - ((m : ℝ) - 1) = Real.sqrt (k * c ^ 2 + 1) := by
    have hω := congrArg (‖·‖) (hc ((Real.sqrt k * |u|) • e₀))
    have hnormL : ‖(vdfapCF d u lam ((Real.sqrt k * |u|) • e₀) : ℂ) ^ m‖ =
        vdfapCF d u lam ((Real.sqrt k * |u|) • e₀) ^ m := by
      rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg (vdfapCF_pos d u lam _).le]
    have hnormR :
        ‖Complex.exp (Complex.I * (⟪γ, (Real.sqrt k * |u|) • e₀⟫ : ℂ)) *
          (vdfapCF d u lam (c • ((Real.sqrt k * |u|) • e₀)) : ℂ)‖ =
          vdfapCF d u lam (c • ((Real.sqrt k * |u|) • e₀)) := by
      rw [norm_mul, Complex.norm_exp, show (Complex.I * (⟪γ, _⟫ : ℂ)).re = 0 by simp,
        Real.exp_zero, one_mul, Complex.norm_real, Real.norm_of_nonneg (vdfapCF_pos d u lam _).le]
    rw [hnormL, hnormR, vdfapCF_def, vdfapCF_def, ← Real.exp_nat_mul, smul_smul] at hω
    have h1 : ‖(Real.sqrt k * |u|) • e₀‖ ^ 2 + |u| ^ 2 = (k + 1) * |u| ^ 2 := by
      rw [norm_smul, he₀, mul_one, Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt hk]
      ring
    have h2 : ‖(c * (Real.sqrt k * |u|)) • e₀‖ ^ 2 + |u| ^ 2 = (k * c ^ 2 + 1) * |u| ^ 2 := by
      rw [norm_smul, he₀, mul_one, Real.norm_eq_abs, sq_abs, mul_pow, mul_pow, Real.sq_sqrt hk]
      ring
    rw [h1, h2, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
      Real.sqrt_sq hu_pos.le] at hω
    have hexp := Real.exp_injective hω
    have hmul : (lam * |u|) * ((m : ℝ) * Real.sqrt (k + 1) - ((m : ℝ) - 1)) =
        (lam * |u|) * Real.sqrt (k * c ^ 2 + 1) := by
      linear_combination -hexp
    exact mul_left_cancel₀ (mul_pos hlam hu_pos).ne' hmul
  have h3 := congrArg (· ^ 2) (hscale 3 (by norm_num))
  rw [show (3 : ℝ) + 1 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num),
    Real.sq_sqrt (by positivity)] at h3
  have h8 := congrArg (· ^ 2) (hscale 8 (by norm_num))
  rw [show (8 : ℝ) + 1 = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num),
    Real.sq_sqrt (by positivity)] at h8
  have hm_real : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  nlinarith

/-- VDFAP distributions are not strictly stable: specialization of
`not_exists_shift_scale_stable_vdfapCF` to $m = 2$ and $\boldsymbol{\gamma} = \boldsymbol{0}$. -/
theorem not_exists_strictly_stable_vdfapCF {d : ℕ} (hd : 0 < d) {u lam : ℝ}
    (hu : u ≠ 0) (hlam : 0 < lam) :
    ¬ ∃ c : ℝ, ∀ ω : EuclideanSpace ℝ (Fin d),
      (vdfapCF d u lam ω) ^ 2 = vdfapCF d u lam (c • ω) := by
  rintro ⟨c, hc⟩
  refine not_exists_shift_scale_stable_vdfapCF hd le_rfl hu hlam ⟨c, 0, fun ω ↦ ?_⟩
  simp only [inner_zero_left, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul]
  exact_mod_cast hc ω

/-- General stable CF form refutation: for $d \ge 1$, $u \ne 0$,
$\lambda > 0$, and any $\alpha \in \mathbb{R}$ (in particular $\alpha \in (0, 2]$),
`vdfapCF d u lam` cannot admit a stable characteristic function representation
$\exp(i \varphi(\boldsymbol{\omega}) - \psi(\boldsymbol{\omega}))$ with positively
$\alpha$-homogeneous exponent $\psi(t\boldsymbol{\omega}) = t^\alpha \psi(\boldsymbol{\omega})$
($t \ge 0$). -/
theorem not_exists_general_stable_vdfapCF {d : ℕ} (hd : 0 < d) {u lam α : ℝ}
    (hu : u ≠ 0) (hlam : 0 < lam) :
    ¬ ∃ (φ ψ : EuclideanSpace ℝ (Fin d) → ℝ),
      (∀ t : ℝ, 0 ≤ t → ∀ ω, ψ (t • ω) = t ^ α * ψ ω) ∧
      ∀ ω, (vdfapCF d u lam ω : ℂ) = Complex.exp (Complex.I * (φ ω : ℂ) - (ψ ω : ℂ)) := by
  rintro ⟨φ, ψ, hψ_hom, hrep⟩
  have hu_pos : 0 < |u| := abs_pos.mpr hu
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hψ_eq (ω : EuclideanSpace ℝ (Fin d)) :
      lam * (Real.sqrt (‖ω‖ ^ 2 + |u| ^ 2) - |u|) = ψ ω := by
    have hnorm := congrArg (‖·‖) (hrep ω)
    rw [Complex.norm_real, Real.norm_of_nonneg (vdfapCF_pos d u lam ω).le,
      Complex.norm_exp, show (Complex.I * (φ ω : ℂ) - (ψ ω : ℂ)).re = -ψ ω by simp,
      vdfapCF_def] at hnorm
    linarith [Real.exp_injective hnorm]
  have hcf_eq (k : ℝ) (hk : 0 ≤ k) :
      lam * |u| * (Real.sqrt (k ^ 2 + 1) - 1) = k ^ α * ψ (|u| • e₀) := by
    have hk_eq := hψ_eq ((k * |u|) • e₀)
    rw [mul_smul, hψ_hom k hk, norm_smul, norm_smul, he₀, mul_one, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg hk, abs_abs] at hk_eq
    have hsqrt : Real.sqrt ((k * |u|) ^ 2 + |u| ^ 2) - |u| =
        |u| * (Real.sqrt (k ^ 2 + 1) - 1) := by
      rw [show (k * |u|) ^ 2 + |u| ^ 2 = (k ^ 2 + 1) * |u| ^ 2 by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_sq hu_pos.le]
      ring
    nlinarith [hk_eq, hsqrt]
  set k₀ : ℝ := Real.sqrt 3
  have hk₀_pos : 0 < k₀ := Real.sqrt_pos.mpr (by norm_num)
  have hk₀_sq : k₀ ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h1 := hcf_eq k₀ hk₀_pos.le
  rw [hk₀_sq, show (3 : ℝ) + 1 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at h1
  have h2 := hcf_eq (2 * k₀) (by positivity)
  rw [mul_pow, show (2 : ℝ) ^ 2 * k₀ ^ 2 + 1 = 13 by rw [hk₀_sq]; ring,
    Real.mul_rpow (by norm_num) hk₀_pos.le] at h2
  have h4 := hcf_eq (4 * k₀) (by positivity)
  rw [mul_pow, show (4 : ℝ) ^ 2 * k₀ ^ 2 + 1 = 7 ^ 2 by rw [hk₀_sq]; ring,
    Real.sqrt_sq (by norm_num), Real.mul_rpow (by norm_num) hk₀_pos.le,
    show (4 : ℝ) = 2 * 2 by norm_num, Real.mul_rpow (by norm_num) (by norm_num), ← sq] at h4
  have hlamu : lam * |u| ≠ 0 := (mul_pos hlam hu_pos).ne'
  have hc_eq : lam * |u| = k₀ ^ α * ψ (|u| • e₀) := by linarith [h1]
  have h2' : lam * |u| * (Real.sqrt 13 - 1) = (2 : ℝ) ^ α * (lam * |u|) := by
    calc lam * |u| * (Real.sqrt 13 - 1) = (2 : ℝ) ^ α * (k₀ ^ α * ψ (|u| • e₀)) := by
          linarith [h2]
      _ = (2 : ℝ) ^ α * (lam * |u|) := by rw [← hc_eq]
  have h4' : 6 * (lam * |u|) = ((2 : ℝ) ^ α) ^ 2 * (lam * |u|) := by
    calc 6 * (lam * |u|) = ((2 : ℝ) ^ α) ^ 2 * (k₀ ^ α * ψ (|u| • e₀)) := by linarith [h4]
      _ = ((2 : ℝ) ^ α) ^ 2 * (lam * |u|) := by rw [← hc_eq]
  have h2_val : (2 : ℝ) ^ α = Real.sqrt 13 - 1 :=
    mul_right_cancel₀ hlamu (by linarith [h2'])
  have h4_val : ((2 : ℝ) ^ α) ^ 2 = 6 :=
    mul_right_cancel₀ hlamu (by linarith [h4'])
  rw [h2_val] at h4_val
  have hsq13 : Real.sqrt 13 ^ 2 = 13 := Real.sq_sqrt (by norm_num)
  have hsq13_eq : Real.sqrt 13 = 4 := by nlinarith
  have h13 : (13 : ℝ) = 16 := by nlinarith [hsq13, hsq13_eq]
  norm_num at h13

/-- Multiplicativity of the VDFAP characteristic function in the distance parameter $\lambda$ at
fixed normalized drift $u$:
$$\Phi^{(d)}_{\boldsymbol{N}}(\boldsymbol{\omega}; u, \lambda_1)\,
\Phi^{(d)}_{\boldsymbol{N}}(\boldsymbol{\omega}; u, \lambda_2) =
\Phi^{(d)}_{\boldsymbol{N}}(\boldsymbol{\omega}; u, \lambda_1 + \lambda_2).$$ -/
theorem vdfapCF_mul (d : ℕ) (u lam₁ lam₂ : ℝ) (ω : EuclideanSpace ℝ (Fin d)) :
    vdfapCF d u lam₁ ω * vdfapCF d u lam₂ ω = vdfapCF d u (lam₁ + lam₂) ω := by
  rw [vdfapCF_def, vdfapCF_def, vdfapCF_def, ← Real.exp_add]
  congr 1
  ring

/-- Weak stability of VDFAP measures under measure convolution: for
$u \ne 0$, $\lambda_1 > 0$, and $\lambda_2 > 0$,
$$\mathrm{VDFAP}^{(d)}(u, \lambda_1) \ast \mathrm{VDFAP}^{(d)}(u, \lambda_2) =
\mathrm{VDFAP}^{(d)}(u, \lambda_1 + \lambda_2).$$ -/
theorem vdfapMeasure_conv (d : ℕ) {u lam₁ lam₂ : ℝ}
    (hu : u ≠ 0) (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) :
    vdfapMeasure d u lam₁ ∗ vdfapMeasure d u lam₂ = vdfapMeasure d u (lam₁ + lam₂) := by
  have := isProbabilityMeasure_vdfapMeasure d hu hlam₁
  have := isProbabilityMeasure_vdfapMeasure d hu hlam₂
  have := isProbabilityMeasure_vdfapMeasure d hu (add_pos hlam₁ hlam₂)
  refine Measure.ext_of_charFun (funext fun ω ↦ ?_)
  rw [charFun_conv, charFun_vdfapMeasure d hu hlam₁, charFun_vdfapMeasure d hu hlam₂,
    charFun_vdfapMeasure d hu (add_pos hlam₁ hlam₂), ← Complex.ofReal_mul, vdfapCF_mul]

/-- Weak stability of independent VDFAP random vectors: if
$\boldsymbol{N}_1 \sim \mathrm{VDFAP}^{(d)}(u, \lambda_1)$ and
$\boldsymbol{N}_2 \sim \mathrm{VDFAP}^{(d)}(u, \lambda_2)$ are independent with the same
normalized drift $u \ne 0$ ($\lambda_1, \lambda_2 > 0$), then
$\boldsymbol{N}_1 + \boldsymbol{N}_2 \sim \mathrm{VDFAP}^{(d)}(u, \lambda_1 + \lambda_2)$. -/
theorem IndepFun.map_add_vdfapMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} {u lam₁ lam₂ : ℝ}
    {N₁ N₂ : Ω → EuclideanSpace ℝ (Fin d)}
    (hindep : ProbabilityTheory.IndepFun N₁ N₂ P)
    (hN₁ : AEMeasurable N₁ P) (hN₂ : AEMeasurable N₂ P)
    (hu : u ≠ 0) (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    (hmap₁ : P.map N₁ = vdfapMeasure d u lam₁)
    (hmap₂ : P.map N₂ = vdfapMeasure d u lam₂) :
    P.map (fun ω ↦ N₁ ω + N₂ ω) = vdfapMeasure d u (lam₁ + lam₂) := by
  change P.map (N₁ + N₂) = vdfapMeasure d u (lam₁ + lam₂)
  rw [hindep.map_add_eq_map_conv_map₀ hN₁ hN₂, hmap₁, hmap₂,
    vdfapMeasure_conv d hu hlam₁ hlam₂]

end Papers.arxiv_2305_02706

end
