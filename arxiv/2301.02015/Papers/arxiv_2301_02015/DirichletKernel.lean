module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Donatas Surgailis, "Scaling transition for
   singular linear random fields on $\mathbb{Z}^2$: spectral approach", arXiv:2301.02015,
   https://arxiv.org/abs/2301.02015. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2301.02015/README.md.
-/

public import Papers.arxiv_2301_02015.Defs
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Dirichlet Exponential Sums and Scaling Limits

Formalizes the Dirichlet sum bounds and scaling limits (`\eqref{Dlim}`) used in Theorems 1–4 of
Donatas Surgailis, *Scaling transition for singular linear random fields on $\mathbb{Z}^2$:
spectral approach* (`arXiv:2301.02015`).

## Main declarations
- `dirichletSum_conj`, `normSq_dirichletSum`, `norm_dirichletSum_le_nat`, `dirichletSum_eq_div`,
  `norm_dirichletSum_le_pi_div`, `norm_dirichletSum_le_mul_div`, `tendsto_dirichletSum_scaled`,
  `tendsto_dirichletSum_superScaled`.

## Source correspondence
- `arxiv_surgailis_2023_01.tex`: `\eqref{Rcov}`, `\label{Dlim}`.
-/

public section

namespace Papers.arxiv_2301_02015

open MeasureTheory Filter
open scoped Topology

/-! ### 1. Dirichlet Sum Estimates and Scaling Limits -/

/-- Complex conjugation of the Dirichlet exponential sum:
$\overline{D_n(u)} = D_n(-u)$. -/
theorem dirichletSum_conj (n : ℕ) (u : ℝ) :
    starRingEnd ℂ (dirichletSum n u) = dirichletSum n (-u) := by
  simp only [dirichletSum_def, map_sum, ← Complex.exp_conj, map_mul, Complex.conj_I,
    Complex.conj_ofReal, Complex.ofReal_neg, map_intCast]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  congr 1
  ring

/-- Squared modulus identity $|D_n(u)|^2 = \mathrm{Re}(D_n(u) \overline{D_n(u)})$. -/
theorem normSq_dirichletSum (n : ℕ) (u : ℝ) :
    Complex.normSq (dirichletSum n u) =
      (dirichletSum n u * starRingEnd ℂ (dirichletSum n u)).re := by
  rw [Complex.mul_conj, Complex.ofReal_re]

/-- Trivial uniform bound $|D_n(u)| \le n$. -/
theorem norm_dirichletSum_le_nat (n : ℕ) (u : ℝ) :
    ‖dirichletSum n u‖ ≤ (n : ℝ) := by
  rw [dirichletSum_def]
  calc
    ‖∑ t ∈ Finset.Icc (1 : ℤ) n, Complex.exp (Complex.I * (t : ℂ) * (u : ℂ))‖
      ≤ ∑ t ∈ Finset.Icc (1 : ℤ) n, ‖Complex.exp (Complex.I * (t : ℂ) * (u : ℂ))‖ :=
        norm_sum_le _ _
    _ = ∑ _t ∈ Finset.Icc (1 : ℤ) n, (1 : ℝ) := by
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [Complex.norm_exp]; simp
    _ = (n : ℝ) := by simp [Int.card_Icc]

/-- Factorization $1 - e^{\mathrm{i} u} = -2\mathrm{i} e^{\mathrm{i} u / 2} \sin(u / 2)$. -/
private lemma one_sub_exp_I_mul_eq (u : ℝ) :
    1 - Complex.exp (Complex.I * (u : ℂ)) =
      Complex.exp (Complex.I * ((u / 2 : ℝ) : ℂ)) * (-2 * Complex.I * (Real.sin (u / 2) : ℂ)) := by
  rw [Complex.ofReal_sin, Complex.sin]
  have h1 : Complex.exp (Complex.I * ((u / 2 : ℝ) : ℂ)) *
      Complex.exp (((u / 2 : ℝ) : ℂ) * Complex.I) = Complex.exp (Complex.I * (u : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have h2 : Complex.exp (Complex.I * ((u / 2 : ℝ) : ℂ)) *
      Complex.exp (-((u / 2 : ℝ) : ℂ) * Complex.I) = 1 := by
    rw [← Complex.exp_add]
    have harg : Complex.I * ((u / 2 : ℝ) : ℂ) + -((u / 2 : ℝ) : ℂ) * Complex.I = 0 := by ring
    rw [harg, Complex.exp_zero]
  have hid : -2 * Complex.I *
      ((Complex.exp (-((u / 2 : ℝ) : ℂ) * Complex.I) -
        Complex.exp (((u / 2 : ℝ) : ℂ) * Complex.I)) * Complex.I / 2) =
      Complex.exp (-((u / 2 : ℝ) : ℂ) * Complex.I) -
        Complex.exp (((u / 2 : ℝ) : ℂ) * Complex.I) := by
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    calc
      -2 * Complex.I *
          ((Complex.exp (-((u / 2 : ℝ) : ℂ) * Complex.I) -
            Complex.exp (((u / 2 : ℝ) : ℂ) * Complex.I)) * Complex.I / 2)
        = -(Complex.I * Complex.I) *
            (Complex.exp (-((u / 2 : ℝ) : ℂ) * Complex.I) -
              Complex.exp (((u / 2 : ℝ) : ℂ) * Complex.I)) := by ring
      _ = Complex.exp (-((u / 2 : ℝ) : ℂ) * Complex.I) -
            Complex.exp (((u / 2 : ℝ) : ℂ) * Complex.I) := by rw [hI2]; ring
  rw [hid, mul_sub, h2, h1]

/-- Modulus identity $|1 - e^{\mathrm{i} u}| = 2 |\sin(u / 2)|$. -/
private lemma norm_one_sub_exp_I_mul (u : ℝ) :
    ‖1 - Complex.exp (Complex.I * (u : ℂ))‖ = 2 * |Real.sin (u / 2)| := by
  rw [one_sub_exp_I_mul_eq, norm_mul, norm_mul, norm_mul]
  have hexp : ‖Complex.exp (Complex.I * ((u / 2 : ℝ) : ℂ))‖ = 1 := by
    rw [Complex.norm_exp]; simp
  have h2 : ‖(-2 : ℂ)‖ = 2 := by
    rw [norm_neg, ← Complex.ofReal_ofNat, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by norm_num)]
  rw [hexp, one_mul, h2, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]

/-- Jordan lower bound $|1 - e^{\mathrm{i} u}| \ge \frac{2}{\pi} |u|$ on $[-\pi, \pi]$. -/
theorem norm_one_sub_exp_I_mul_ge {u : ℝ} (hu : u ∈ Set.Icc (-Real.pi) Real.pi) :
    (2 / Real.pi) * |u| ≤ ‖1 - Complex.exp (Complex.I * (u : ℂ))‖ := by
  rw [norm_one_sub_exp_I_mul]
  have habs : |u / 2| ≤ Real.pi / 2 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [abs_le.mpr hu]
  have hsin := Real.mul_le_sin (abs_nonneg (u / 2)) habs
  have habs_sin : |u / 2| = |u| / 2 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hsin_abs : Real.sin |u / 2| = |Real.sin (u / 2)| := by
    rcases le_total 0 (u / 2) with h | h
    · have hle : u / 2 ≤ Real.pi := by linarith [(abs_le.mp habs).2, Real.pi_pos]
      rw [abs_of_nonneg h, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h hle)]
    · have hle : -(u / 2) ≤ Real.pi := by linarith [(abs_le.mp habs).1, Real.pi_pos]
      have hnn : 0 ≤ -Real.sin (u / 2) := by
        simpa [Real.sin_neg] using Real.sin_nonneg_of_nonneg_of_le_pi (neg_nonneg.mpr h) hle
      rw [abs_of_nonpos h, Real.sin_neg, ← abs_neg (Real.sin (u / 2)), abs_of_nonneg hnn]
  rw [hsin_abs, habs_sin] at hsin
  linarith [hsin]

private lemma one_sub_exp_mul_dirichletSum (n : ℕ) (u : ℝ) :
    (1 - Complex.exp (Complex.I * (u : ℂ))) * dirichletSum n u =
      Complex.exp (Complex.I * (u : ℂ)) -
        Complex.exp (Complex.I * ((n : ℂ) + 1) * (u : ℂ)) := by
  induction n with
  | zero => simp [dirichletSum_zero]
  | succ k ih =>
    have hIcc : Finset.Icc (1 : ℤ) (k + 1 : ℕ) =
        insert ((k + 1 : ℕ) : ℤ) (Finset.Icc (1 : ℤ) k) := by
      ext t
      simp only [Finset.mem_Icc, Finset.mem_insert, Nat.cast_add, Nat.cast_one]
      omega
    have hnotmem : ((k + 1 : ℕ) : ℤ) ∉ Finset.Icc (1 : ℤ) k := by simp
    rw [dirichletSum_def, hIcc, Finset.sum_insert hnotmem, ← dirichletSum_def, mul_add, ih]
    have hexp : (1 - Complex.exp (Complex.I * (u : ℂ))) *
        Complex.exp (Complex.I * (((k + 1 : ℕ) : ℤ) : ℂ) * (u : ℂ)) =
        Complex.exp (Complex.I * ((k : ℂ) + 1) * (u : ℂ)) -
          Complex.exp (Complex.I * (((k + 1 : ℕ) : ℂ) + 1) * (u : ℂ)) := by
      rw [sub_mul, one_mul, ← Complex.exp_add]
      push_cast
      have harg : Complex.I * (u : ℂ) + Complex.I * ((k : ℂ) + 1) * (u : ℂ) =
          Complex.I * ((k : ℂ) + 1 + 1) * (u : ℂ) := by ring
      rw [harg]
    rw [hexp]
    ring

/-- Closed-form geometric ratio for $D_n(u)$ when $u \in [-\pi, \pi] \setminus \{0\}$. -/
theorem dirichletSum_eq_div (n : ℕ) {u : ℝ} (hu : u ∈ Set.Icc (-Real.pi) Real.pi)
    (hu0 : u ≠ 0) :
    dirichletSum n u =
      (Complex.exp (Complex.I * (u : ℂ)) -
        Complex.exp (Complex.I * ((n : ℂ) + 1) * (u : ℂ))) /
        (1 - Complex.exp (Complex.I * (u : ℂ))) := by
  have hne : 1 - Complex.exp (Complex.I * (u : ℂ)) ≠ 0 := by
    intro hzero
    have hge := norm_one_sub_exp_I_mul_ge hu
    rw [hzero, norm_zero] at hge
    have hpos : 0 < (2 / Real.pi) * |u| :=
      mul_pos (div_pos (by norm_num) Real.pi_pos) (abs_pos.mpr hu0)
    linarith
  rw [eq_div_iff hne, mul_comm]
  exact one_sub_exp_mul_dirichletSum n u

/-- Inverse-frequency bound $|D_n(u)| \le \pi / |u|$ on $[-\pi, \pi] \setminus \{0\}$. -/
theorem norm_dirichletSum_le_pi_div (n : ℕ) {u : ℝ} (hu : u ∈ Set.Icc (-Real.pi) Real.pi)
    (hu0 : u ≠ 0) :
    ‖dirichletSum n u‖ ≤ Real.pi / |u| := by
  rw [dirichletSum_eq_div n hu hu0, norm_div]
  have hnum : ‖Complex.exp (Complex.I * (u : ℂ)) -
      Complex.exp (Complex.I * ((n : ℂ) + 1) * (u : ℂ))‖ ≤ 2 := by
    calc
      ‖Complex.exp (Complex.I * (u : ℂ)) -
          Complex.exp (Complex.I * ((n : ℂ) + 1) * (u : ℂ))‖
        ≤ ‖Complex.exp (Complex.I * (u : ℂ))‖ +
            ‖Complex.exp (Complex.I * ((n : ℂ) + 1) * (u : ℂ))‖ := norm_sub_le _ _
      _ = 1 + 1 := by simp [Complex.norm_exp]
      _ = 2 := by norm_num
  have hden : 0 < (2 / Real.pi) * |u| :=
    mul_pos (div_pos (by norm_num) Real.pi_pos) (abs_pos.mpr hu0)
  calc
    ‖Complex.exp (Complex.I * (u : ℂ)) -
        Complex.exp (Complex.I * ((n : ℂ) + 1) * (u : ℂ))‖ /
        ‖1 - Complex.exp (Complex.I * (u : ℂ))‖
      ≤ 2 / ((2 / Real.pi) * |u|) :=
        div_le_div₀ (by norm_num) hnum hden (norm_one_sub_exp_I_mul_ge hu)
    _ = Real.pi / |u| := by field_simp [Real.pi_pos.ne', abs_ne_zero.mpr hu0]

/-- Combined Fejér-type bound $|D_n(u)| \le \frac{(\pi + 1) n}{1 + n |u|}$ on $[-\pi, \pi]$. -/
theorem norm_dirichletSum_le_mul_div (n : ℕ) {u : ℝ} (hu : u ∈ Set.Icc (-Real.pi) Real.pi) :
    ‖dirichletSum n u‖ ≤ (Real.pi + 1) * (n : ℝ) / (1 + (n : ℝ) * |u|) := by
  have hden_pos : 0 < 1 + (n : ℝ) * |u| := by positivity
  rw [le_div_iff₀ hden_pos]
  by_cases hu0 : u = 0
  · subst hu0
    simp only [abs_zero, mul_zero, add_zero, mul_one]
    calc
      ‖dirichletSum n 0‖ ≤ (n : ℝ) := norm_dirichletSum_le_nat n 0
      _ ≤ (Real.pi + 1) * (n : ℝ) := by nlinarith [Real.pi_pos, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  · have h1 := norm_dirichletSum_le_nat n u
    have h2 : |u| * ‖dirichletSum n u‖ ≤ Real.pi := by
      have h2' := norm_dirichletSum_le_pi_div n hu hu0
      rw [le_div_iff₀ (abs_pos.mpr hu0)] at h2'
      linarith [mul_comm ‖dirichletSum n u‖ |u|]
    calc
      ‖dirichletSum n u‖ * (1 + (n : ℝ) * |u|)
        = ‖dirichletSum n u‖ + (n : ℝ) * (|u| * ‖dirichletSum n u‖) := by ring
      _ ≤ (n : ℝ) + (n : ℝ) * Real.pi := by gcongr
      _ = (Real.pi + 1) * (n : ℝ) := by ring

/-- Scaling limit `\eqref{Dlim}`:
$\lambda^{-1} D_{\lfloor \lambda x \rfloor}(u / \lambda) \to
  \frac{1 - e^{\mathrm{i} x u}}{-\mathrm{i} u}$. -/
theorem tendsto_dirichletSum_scaled {x u : ℝ} (hx : 0 < x) (hu : u ≠ 0) :
    Tendsto (fun lam : ℝ ↦ (lam : ℂ)⁻¹ * dirichletSum ⌊lam * x⌋.toNat (u / lam))
      atTop (𝓝 ((1 - Complex.exp (Complex.I * (x : ℂ) * (u : ℂ))) / (-Complex.I * (u : ℂ)))) := by
  have h_coeff : Tendsto (fun lam : ℝ ↦ ((⌊lam * x⌋.toNat : ℝ) + 1) / lam) atTop (𝓝 x) := by
    have h_low : ∀ᶠ lam : ℝ in atTop, x - 1 / lam ≤ ((⌊lam * x⌋.toNat : ℝ) + 1) / lam := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
      have hnonneg : 0 ≤ ⌊lam * x⌋ := Int.floor_nonneg.mpr (mul_nonneg hlam.le hx.le)
      have hcast : ((⌊lam * x⌋.toNat : ℝ)) = (⌊lam * x⌋ : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg hnonneg
      rw [hcast, le_div_iff₀ hlam]
      have hmul : (x - 1 / lam) * lam = lam * x - 1 := by field_simp [hlam.ne']
      linarith [Int.sub_one_lt_floor (lam * x)]
    have h_high : ∀ᶠ lam : ℝ in atTop, ((⌊lam * x⌋.toNat : ℝ) + 1) / lam ≤ x + 1 / lam := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
      have hnonneg : 0 ≤ ⌊lam * x⌋ := Int.floor_nonneg.mpr (mul_nonneg hlam.le hx.le)
      have hcast : ((⌊lam * x⌋.toNat : ℝ)) = (⌊lam * x⌋ : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg hnonneg
      rw [hcast, div_le_iff₀ hlam]
      have hmul : (x + 1 / lam) * lam = lam * x + 1 := by field_simp [hlam.ne']
      linarith [Int.floor_le (lam * x)]
    have hlim_low : Tendsto (fun lam : ℝ ↦ x - 1 / lam) atTop (𝓝 x) := by
      simpa using (tendsto_const_nhds (x := x)).sub
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_id)
    have hlim_high : Tendsto (fun lam : ℝ ↦ x + 1 / lam) atTop (𝓝 x) := by
      simpa using (tendsto_const_nhds (x := x)).add
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_id)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim_low hlim_high h_low h_high
  have h_u_div : Tendsto (fun lam : ℝ ↦ u / lam) atTop (𝓝 0) :=
    (tendsto_const_nhds (x := u)).div_atTop tendsto_id
  have h_num : Tendsto (fun lam : ℝ ↦
      Complex.exp (Complex.I * ((u / lam : ℝ) : ℂ)) -
        Complex.exp (Complex.I * ((⌊lam * x⌋.toNat : ℂ) + 1) * ((u / lam : ℝ) : ℂ)))
      atTop (𝓝 (1 - Complex.exp (Complex.I * (x : ℂ) * (u : ℂ)))) := by
    have h1 : Tendsto (fun lam : ℝ ↦ Complex.exp (Complex.I * ((u / lam : ℝ) : ℂ)))
        atTop (𝓝 1) := by
      have := (Complex.continuous_exp.comp
        ((continuous_const (y := Complex.I)).mul Complex.continuous_ofReal)).tendsto 0
      simpa [Function.comp_def] using this.comp h_u_div
    have h2 : Tendsto (fun lam : ℝ ↦
        Complex.exp (Complex.I * ((((⌊lam * x⌋.toNat : ℝ) + 1) / lam : ℝ) : ℂ) * (u : ℂ)))
        atTop (𝓝 (Complex.exp (Complex.I * (x : ℂ) * (u : ℂ)))) := by
      have hcont : Continuous (fun r : ℝ ↦ Complex.exp (Complex.I * (r : ℂ) * (u : ℂ))) :=
        Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).mul
          continuous_const)
      exact (hcont.tendsto x).comp h_coeff
    refine (h1.sub h2).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
    congr 2; push_cast; field_simp [hlam.ne']
  have h_den : Tendsto (fun lam : ℝ ↦
      (lam : ℂ) * (1 - Complex.exp (Complex.I * ((u / lam : ℝ) : ℂ))))
      atTop (𝓝 (-Complex.I * (u : ℂ))) := by
    have hderiv : HasDerivAt (fun t : ℝ ↦ Complex.exp (Complex.I * (t : ℂ))) Complex.I 0 := by
      have hd : HasDerivAt (fun t : ℝ ↦ Complex.I * (t : ℂ)) Complex.I 0 := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul Complex.I
      simpa using hd.cexp
    have hslope := hderiv.tendsto_slope_zero
    have h_nhds : Tendsto (fun lam : ℝ ↦ u / lam) atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h_u_div
        (by
          filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
          exact div_ne_zero hu hlam.ne')
    have hcomp := (hslope.comp h_nhds).const_mul (-(u : ℂ))
    simp only [Function.comp_def, zero_add, Complex.ofReal_zero, mul_zero,
      Complex.exp_zero] at hcomp
    have hlim_eq : -(u : ℂ) * Complex.I = -Complex.I * (u : ℂ) := by ring
    rw [hlim_eq] at hcomp
    refine hcomp.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
    have huC : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu
    have hlamC : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam.ne'
    rw [Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_div]
    field_simp [huC, hlamC]
    ring
  have hden_ne : (-Complex.I * (u : ℂ)) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hu)
  refine (h_num.div h_den hden_ne).congr' ?_
  filter_upwards [eventually_gt_atTop (max 1 (|u| / Real.pi))] with lam hlam
  have hlam_pos : 0 < lam := lt_of_lt_of_le zero_lt_one (le_of_lt (max_lt_iff.mp hlam).1)
  have hubd : |u / lam| ≤ Real.pi := by
    rw [abs_div, abs_of_pos hlam_pos, div_le_iff₀ hlam_pos]
    have hpi := (max_lt_iff.mp hlam).2
    rw [div_lt_iff₀ Real.pi_pos] at hpi
    linarith [mul_comm Real.pi lam]
  have hu_mem : u / lam ∈ Set.Icc (-Real.pi) Real.pi := abs_le.mp hubd
  have hu_div_ne : u / lam ≠ 0 := div_ne_zero hu hlam_pos.ne'
  rw [dirichletSum_eq_div _ hu_mem hu_div_ne]
  have hlamC : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam_pos.ne'
  simp only [Pi.div_apply]
  field_simp [hlamC]

/-- Super-linear frequency scaling limit `\eqref{Dlim}`: for $x > 0$ and $\alpha > 1$,
$\lambda^{-1} D_{\lfloor \lambda x \rfloor}(u / \lambda^\alpha) \to x$. -/
theorem tendsto_dirichletSum_superScaled {x alpha : ℝ} (u : ℝ) (hx : 0 < x) (halpha : 1 < alpha) :
    Tendsto (fun lam : ℝ ↦ (lam : ℂ)⁻¹ * dirichletSum ⌊lam * x⌋.toNat (u / lam ^ alpha))
      atTop (𝓝 (x : ℂ)) := by
  have h_main : Tendsto (fun lam : ℝ ↦ (lam : ℂ)⁻¹ * (⌊lam * x⌋.toNat : ℂ)) atTop (𝓝 (x : ℂ)) := by
    have h_real : Tendsto (fun lam : ℝ ↦ lam⁻¹ * (⌊lam * x⌋.toNat : ℝ)) atTop (𝓝 x) := by
      have h_low : ∀ᶠ lam : ℝ in atTop, x - lam⁻¹ ≤ lam⁻¹ * (⌊lam * x⌋.toNat : ℝ) := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
        have hnonneg : 0 ≤ ⌊lam * x⌋ := Int.floor_nonneg.mpr (mul_nonneg hlam.le hx.le)
        have hcast : ((⌊lam * x⌋.toNat : ℝ)) = (⌊lam * x⌋ : ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg hnonneg
        rw [hcast]
        nlinarith [Int.sub_one_lt_floor (lam * x), inv_pos.mpr hlam, mul_inv_cancel₀ hlam.ne']
      have h_high : ∀ᶠ lam : ℝ in atTop, lam⁻¹ * (⌊lam * x⌋.toNat : ℝ) ≤ x := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
        have hnonneg : 0 ≤ ⌊lam * x⌋ := Int.floor_nonneg.mpr (mul_nonneg hlam.le hx.le)
        have hcast : ((⌊lam * x⌋.toNat : ℝ)) = (⌊lam * x⌋ : ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg hnonneg
        rw [hcast]
        nlinarith [Int.floor_le (lam * x), inv_pos.mpr hlam, mul_inv_cancel₀ hlam.ne']
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
        (by simpa using (tendsto_const_nhds (x := x)).sub tendsto_inv_atTop_zero)
        (tendsto_const_nhds (x := x)) h_low h_high
    have h_ofReal := (Complex.continuous_ofReal.tendsto x).comp h_real
    refine h_ofReal.congr fun lam ↦ ?_
    simp
  suffices h_diff : Tendsto (fun lam : ℝ ↦
      (lam : ℂ)⁻¹ * dirichletSum ⌊lam * x⌋.toNat (u / lam ^ alpha) -
        (lam : ℂ)⁻¹ * (⌊lam * x⌋.toNat : ℂ)) atTop (𝓝 0) by
    simpa using h_diff.add h_main
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h_bound : ∀ᶠ lam : ℝ in atTop,
      ‖(lam : ℂ)⁻¹ * dirichletSum ⌊lam * x⌋.toNat (u / lam ^ alpha) -
        (lam : ℂ)⁻¹ * (⌊lam * x⌋.toNat : ℂ)‖ ≤ 2 * x ^ 2 * |u| * lam ^ (1 - alpha) := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with lam hlam
    have hlam_pos : 0 < lam := lt_trans zero_lt_one hlam
    set n := ⌊lam * x⌋.toNat
    have hn_le : (n : ℝ) ≤ lam * x := by
      have hnonneg : 0 ≤ ⌊lam * x⌋ := Int.floor_nonneg.mpr (mul_nonneg hlam_pos.le hx.le)
      have hcast : ((⌊lam * x⌋.toNat : ℝ)) = (⌊lam * x⌋ : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg hnonneg
      rw [hcast]
      exact Int.floor_le (lam * x)
    have hsum_diff : ‖dirichletSum n (u / lam ^ alpha) - (n : ℂ)‖ ≤
        2 * (n : ℝ) ^ 2 * |u / lam ^ alpha| := by
      have hn_eq : (n : ℂ) = ∑ _t ∈ Finset.Icc (1 : ℤ) n, (1 : ℂ) := by
        simp [Int.card_Icc]
      rw [dirichletSum_def, hn_eq, ← Finset.sum_sub_distrib]
      calc
        ‖∑ t ∈ Finset.Icc (1 : ℤ) n,
            (Complex.exp (Complex.I * (t : ℂ) * ((u / lam ^ alpha : ℝ) : ℂ)) - 1)‖
          ≤ ∑ t ∈ Finset.Icc (1 : ℤ) n,
              ‖Complex.exp (Complex.I * (t : ℂ) * ((u / lam ^ alpha : ℝ) : ℂ)) - 1‖ :=
            norm_sum_le _ _
        _ ≤ ∑ t ∈ Finset.Icc (1 : ℤ) n, 2 * ((t : ℝ) * |u / lam ^ alpha|) := by
            refine Finset.sum_le_sum fun t ht ↦ ?_
            have ht_nonneg : (0 : ℝ) ≤ (t : ℝ) := by
              have := (Finset.mem_Icc.mp ht).1
              exact_mod_cast le_trans zero_le_one this
            have hsub_norm :
                ‖Complex.exp (Complex.I * (t : ℂ) * ((u / lam ^ alpha : ℝ) : ℂ)) - 1‖ ≤
                  2 * ((t : ℝ) * |u / lam ^ alpha|) := by
              have harg : Complex.I * (t : ℂ) * ((u / lam ^ alpha : ℝ) : ℂ) =
                  Complex.I * (((t : ℝ) * (u / lam ^ alpha) : ℝ) : ℂ) := by
                push_cast; ring
              rw [harg, norm_sub_rev, norm_one_sub_exp_I_mul]
              have hsin := Real.abs_sin_le_abs (x := (t : ℝ) * (u / lam ^ alpha) / 2)
              rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_mul,
                abs_of_nonneg ht_nonneg] at hsin
              have hnn : 0 ≤ (t : ℝ) * |u / lam ^ alpha| := mul_nonneg ht_nonneg (abs_nonneg _)
              linarith
            exact hsub_norm
        _ ≤ ∑ _t ∈ Finset.Icc (1 : ℤ) n, 2 * ((n : ℝ) * |u / lam ^ alpha|) := by
            refine Finset.sum_le_sum fun t ht ↦ ?_
            have ht_le : (t : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp ht).2
            gcongr
        _ = 2 * (n : ℝ) ^ 2 * |u / lam ^ alpha| := by simp [Int.card_Icc]; ring
    rw [← mul_sub, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hlam_pos]
    have hrpow_pos : 0 < lam ^ alpha := Real.rpow_pos_of_pos hlam_pos alpha
    calc
      lam⁻¹ * ‖dirichletSum n (u / lam ^ alpha) - (n : ℂ)‖
        ≤ lam⁻¹ * (2 * (n : ℝ) ^ 2 * |u / lam ^ alpha|) :=
          mul_le_mul_of_nonneg_left hsum_diff (inv_nonneg.mpr hlam_pos.le)
      _ ≤ lam⁻¹ * (2 * (lam * x) ^ 2 * (|u| / lam ^ alpha)) := by
          rw [abs_div, abs_of_pos hrpow_pos]; gcongr
      _ = 2 * x ^ 2 * |u| * (lam ^ (1 : ℝ) * (lam ^ alpha)⁻¹) := by
          rw [Real.rpow_one]; field_simp [hlam_pos.ne', hrpow_pos.ne']
      _ = 2 * x ^ 2 * |u| * lam ^ (1 - alpha) := by
          rw [← Real.rpow_neg hlam_pos.le, ← Real.rpow_add hlam_pos, sub_eq_add_neg]
  have h_rpow : Tendsto (fun lam : ℝ ↦ 2 * x ^ 2 * |u| * lam ^ (1 - alpha)) atTop (𝓝 0) := by
    have h1 := (tendsto_rpow_neg_atTop (sub_pos.mpr halpha)).const_mul (2 * x ^ 2 * |u|)
    rw [mul_zero] at h1
    refine h1.congr fun lam ↦ ?_
    rw [neg_sub]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_rpow
    (Eventually.of_forall fun _ ↦ norm_nonneg _) h_bound


end Papers.arxiv_2301_02015
