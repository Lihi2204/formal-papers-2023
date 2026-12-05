module

public import Papers.arxiv_2303_10061.SchrodingerAsymptotics

/-!
# Symmetric Two-Slit Step Initial Data and Fringe Intervals for the Schrödinger Model

This module formalizes Section 2.1 of Glenn Webb, *"The nonlocal advection diffusion equation and
the two-slit experiment in quantum mechanics"* (`arXiv:2303.10061v1`), instantiating the free
Schrödinger model on symmetric two-slit rectangular step initial data $\psi_0$:

1. **Symmetric two-slit initial data**: two rectangular slits centered at $\pm s$ of half-width
   $b > 0$ ($b < s$), with density height $1 / (4b)$ and wavefunction amplitude $1 / (2\sqrt{b})$,
   normalized so that $\int_{-s-b}^{-s+b} \rho_0(x)\,dx + \int_{s-b}^{s+b} \rho_0(x)\,dx = 1$.
2. **Weighted domain, PDE, and probability conservation**: `twoSlitStepWave s b` lies in
   $L^1((\mathbb{R}; \mathbb{C}), y^2\,dy) \cap L^2(\mathbb{R}; \mathbb{C})$, hence satisfies the
   free Schrödinger PDE $\partial_t \psi = \frac{i}{2}\partial_x^2 \psi$ and unit total
   probability $\int_{-\infty}^\infty \rho(x, t)\,dx = 1$ for all $t \ge 0$.
3. **Fringe grouping intervals and Figure 3 / Phase 2 parameters**: the concrete parameter choice
   $s = 1$, $b = 1/10$ ($s / b = 10$), the regularly spaced diffraction fringe grouping intervals
   $[-(k+1) s/b, -k s/b]$, $[-s/b, s/b]$, $[k s/b, (k+1) s/b]$ from Remark 2.1, and the
   quantitative Phase 2 space-time dilation error bound from the transition time $T = 1 / \pi$ to
   $t_c = c / \pi$.

## Main declarations

* `Papers.«arxiv-2303.10061».twoSlitStepDensity`: symmetric two-slit rectangular probability
  density $\rho_0(x)$.
* `Papers.«arxiv-2303.10061».twoSlitStepWave`: symmetric two-slit rectangular wavefunction
  $\psi_0(x)$.
* `Papers.«arxiv-2303.10061».freeSchrodingerDensity1D_twoSlitStepWave_zero`,
  `Papers.«arxiv-2303.10061».setIntegral_twoSlitStepDensity_slits_eq_one`,
  `Papers.«arxiv-2303.10061».integral_twoSlitStepDensity_eq_one`: initial density agreement and
  unit slit normalization.
* `Papers.«arxiv-2303.10061».memSchrodingerWeightedDomain1D_twoSlitStepWave`,
  `Papers.«arxiv-2303.10061».integral_freeSchrodingerDensity1D_twoSlitStepWave_eq_one`,
  `Papers.«arxiv-2303.10061».deriv_time_freeSchrodingerWave1D_twoSlit_eq`: weighted-domain
  membership, unit probability conservation, and Schrödinger PDE specialization.
* `Papers.«arxiv-2303.10061».fringeCentralInterval`,
  `Papers.«arxiv-2303.10061».fringePosInterval`,
  `Papers.«arxiv-2303.10061».fringeNegInterval`: fringe grouping intervals from Remark 2.1.
* `Papers.«arxiv-2303.10061».abs_freeSchrodingerDensity1D_twoSlit_dilation_le`,
  `Papers.«arxiv-2303.10061».tendsto_mul_freeSchrodingerDensity1D_twoSlit_fig3`,
  `Papers.«arxiv-2303.10061».not_tendstoUniformly_mul_freeSchrodingerDensity1D_twoSlit_fig3`:
  Phase 2 dilation estimate and asymptotic behavior for $s = 1$, $b = 1/10$.

## Source correspondence

* `QM-November21,2022.tex`:
  - Section 2.1 (`\label{Fig3}`): `twoSlitStepDensity`, `twoSlitStepWave`,
    `freeSchrodingerDensity1D_twoSlitStepWave_zero`,
    `setIntegral_twoSlitStepDensity_slits_eq_one`, `integral_twoSlitStepDensity_eq_one`,
    `memSchrodingerWeightedDomain1D_twoSlitStepWave`,
    `integral_freeSchrodingerDensity1D_twoSlitStepWave_eq_one`,
    `deriv_time_freeSchrodingerWave1D_twoSlit_eq`,
    `tendsto_mul_freeSchrodingerDensity1D_twoSlit_fig3`,
    `not_tendstoUniformly_mul_freeSchrodingerDensity1D_twoSlit_fig3`.
  - Section 2.1, Remark 2.1 (lines 170–179): `fringeCentralInterval`, `fringePosInterval`,
    `fringeNegInterval`, `fringe_fig3_intervals_eq`.
  - Section 3 (lines 249–253): `fringe_eq3_4_additional_intervals_eq`.
  - Section 4, Phase 2 dilation at $t_c = c / \pi$ (`c ≥ 1`) from $T = 1 / \pi$:
    `abs_freeSchrodingerDensity1D_twoSlit_dilation_le`.
-/

public section

noncomputable section

open scoped ENNReal Topology
open Filter Complex MeasureTheory

namespace Papers.arxiv_2303_10061

/-! ### 1. Symmetric Two-Slit Rectangular Step Initial Data -/

/-- The symmetric two-slit rectangular step probability density $\rho_0(x)$ with slit centers at
$\pm s$, slit width $2b$ (supported on $[-s-b, -s+b] \cup [s-b, s+b]$), and height $1 / (4b)$. -/
def twoSlitStepDensity (s b x : ℝ) : ℝ :=
  (1 / (4 * b)) *
    (Set.indicator (Set.Icc (-s - b) (-s + b)) (fun _ ↦ (1 : ℝ)) x +
     Set.indicator (Set.Icc (s - b) (s + b)) (fun _ ↦ (1 : ℝ)) x)

/-- Function-level unfolding of `twoSlitStepDensity`. -/
theorem twoSlitStepDensity_def (s b x : ℝ) :
    twoSlitStepDensity s b x =
      (1 / (4 * b)) *
        (Set.indicator (Set.Icc (-s - b) (-s + b)) (fun _ ↦ (1 : ℝ)) x +
         Set.indicator (Set.Icc (s - b) (s + b)) (fun _ ↦ (1 : ℝ)) x) :=
  (rfl)

/-- Pointwise evaluation of `twoSlitStepDensity`. -/
@[simp, grind =]
theorem twoSlitStepDensity_apply (s b x : ℝ) :
    twoSlitStepDensity s b x =
      (1 / (4 * b)) *
        (Set.indicator (Set.Icc (-s - b) (-s + b)) (fun _ ↦ (1 : ℝ)) x +
         Set.indicator (Set.Icc (s - b) (s + b)) (fun _ ↦ (1 : ℝ)) x) :=
  (rfl)

/-- The symmetric two-slit rectangular step initial wavefunction $\psi_0(x)$ with slit centers at
$\pm s$, slit width $2b$, and amplitude $1 / (2\sqrt{b})$. -/
def twoSlitStepWave (s b x : ℝ) : ℂ :=
  ((1 / (2 * Real.sqrt b) : ℝ) : ℂ) *
    (Set.indicator (Set.Icc (-s - b) (-s + b)) (fun _ ↦ (1 : ℂ)) x +
     Set.indicator (Set.Icc (s - b) (s + b)) (fun _ ↦ (1 : ℂ)) x)

/-- Function-level unfolding of `twoSlitStepWave`. -/
theorem twoSlitStepWave_def (s b x : ℝ) :
    twoSlitStepWave s b x =
      ((1 / (2 * Real.sqrt b) : ℝ) : ℂ) *
        (Set.indicator (Set.Icc (-s - b) (-s + b)) (fun _ ↦ (1 : ℂ)) x +
         Set.indicator (Set.Icc (s - b) (s + b)) (fun _ ↦ (1 : ℂ)) x) :=
  (rfl)

/-- Pointwise evaluation of `twoSlitStepWave`. -/
@[simp, grind =]
theorem twoSlitStepWave_apply (s b x : ℝ) :
    twoSlitStepWave s b x =
      ((1 / (2 * Real.sqrt b) : ℝ) : ℂ) *
        (Set.indicator (Set.Icc (-s - b) (-s + b)) (fun _ ↦ (1 : ℂ)) x +
         Set.indicator (Set.Icc (s - b) (s + b)) (fun _ ↦ (1 : ℂ)) x) :=
  (rfl)

/-- For $b \ge 0$, the two-slit step probability density is everywhere non-negative. -/
theorem twoSlitStepDensity_nonneg {b : ℝ} (hb : 0 ≤ b) (s x : ℝ) :
    0 ≤ twoSlitStepDensity s b x := by
  rw [twoSlitStepDensity_apply]
  refine mul_nonneg (by positivity) (add_nonneg ?_ ?_)
  · exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x
  · exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x

/-- The two-slit step probability density is symmetric about the origin. -/
theorem twoSlitStepDensity_even (s b x : ℝ) :
    twoSlitStepDensity s b (-x) = twoSlitStepDensity s b x := by
  rw [twoSlitStepDensity_apply, twoSlitStepDensity_apply]
  have h1 : (-x ∈ Set.Icc (-s - b) (-s + b)) ↔ x ∈ Set.Icc (s - b) (s + b) := by
    simp only [Set.mem_Icc]
    constructor <;> intro ⟨ha, hb⟩ <;> constructor <;> linarith
  have h2 : (-x ∈ Set.Icc (s - b) (s + b)) ↔ x ∈ Set.Icc (-s - b) (-s + b) := by
    simp only [Set.mem_Icc]
    constructor <;> intro ⟨ha, hb⟩ <;> constructor <;> linarith
  have hind1 : Set.indicator (Set.Icc (-s - b) (-s + b)) (fun _ ↦ (1 : ℝ)) (-x) =
      Set.indicator (Set.Icc (s - b) (s + b)) (fun _ ↦ (1 : ℝ)) x := by
    by_cases hx : x ∈ Set.Icc (s - b) (s + b)
    · rw [Set.indicator_of_mem (h1.2 hx), Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem (mt h1.1 hx), Set.indicator_of_notMem hx]
  have hind2 : Set.indicator (Set.Icc (s - b) (s + b)) (fun _ ↦ (1 : ℝ)) (-x) =
      Set.indicator (Set.Icc (-s - b) (-s + b)) (fun _ ↦ (1 : ℝ)) x := by
    by_cases hx : x ∈ Set.Icc (-s - b) (-s + b)
    · rw [Set.indicator_of_mem (h2.2 hx), Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem (mt h2.1 hx), Set.indicator_of_notMem hx]
  rw [hind1, hind2, add_comm]

/-- The two-slit step wavefunction is symmetric about the origin: `twoSlitStepWave s b (-x) =
twoSlitStepWave s b x`. -/
theorem twoSlitStepWave_even (s b x : ℝ) :
    twoSlitStepWave s b (-x) = twoSlitStepWave s b x := by
  rw [twoSlitStepWave_apply, twoSlitStepWave_apply]
  have h1 : (-x ∈ Set.Icc (-s - b) (-s + b)) ↔ x ∈ Set.Icc (s - b) (s + b) := by
    simp only [Set.mem_Icc]
    constructor <;> intro ⟨ha, hb⟩ <;> constructor <;> linarith
  have h2 : (-x ∈ Set.Icc (s - b) (s + b)) ↔ x ∈ Set.Icc (-s - b) (-s + b) := by
    simp only [Set.mem_Icc]
    constructor <;> intro ⟨ha, hb⟩ <;> constructor <;> linarith
  have hind1 : Set.indicator (Set.Icc (-s - b) (-s + b)) (fun _ ↦ (1 : ℂ)) (-x) =
      Set.indicator (Set.Icc (s - b) (s + b)) (fun _ ↦ (1 : ℂ)) x := by
    by_cases hx : x ∈ Set.Icc (s - b) (s + b)
    · rw [Set.indicator_of_mem (h1.2 hx), Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem (mt h1.1 hx), Set.indicator_of_notMem hx]
  have hind2 : Set.indicator (Set.Icc (s - b) (s + b)) (fun _ ↦ (1 : ℂ)) (-x) =
      Set.indicator (Set.Icc (-s - b) (-s + b)) (fun _ ↦ (1 : ℂ)) x := by
    by_cases hx : x ∈ Set.Icc (-s - b) (-s + b)
    · rw [Set.indicator_of_mem (h2.2 hx), Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem (mt h2.1 hx), Set.indicator_of_notMem hx]
  rw [hind1, hind2, add_comm]

/-- When $b < s$, the two slit intervals $[-s-b, -s+b]$ and $[s-b, s+b]$ are disjoint. -/
theorem disjoint_twoSlit_Icc {s b : ℝ} (hbs : b < s) :
    Disjoint (Set.Icc (-s - b) (-s + b)) (Set.Icc (s - b) (s + b)) := by
  rw [Set.disjoint_iff]
  intro x ⟨hx1, hx2⟩
  linarith [hx1.2, hx2.1]

/-- For $0 < b$ and $b < s$, the initial probability density $\rho(x, 0)$ of `twoSlitStepWave s b`
equals `twoSlitStepDensity s b x` at every point $x \in \mathbb{R}$. -/
theorem freeSchrodingerDensity1D_twoSlitStepWave_zero {s b : ℝ} (hb : 0 < b) (hbs : b < s)
    (x : ℝ) :
    freeSchrodingerDensity1D (twoSlitStepWave s b) x 0 = twoSlitStepDensity s b x := by
  rw [freeSchrodingerDensity1D_zero, twoSlitStepWave_apply, twoSlitStepDensity_apply,
    norm_mul, mul_pow]
  have hamp : ‖((1 / (2 * Real.sqrt b) : ℝ) : ℂ)‖ ^ 2 = 1 / (4 * b) := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), div_pow, one_pow, mul_pow,
      Real.sq_sqrt hb.le]
    ring
  rw [hamp]
  congr 1
  by_cases hx1 : x ∈ Set.Icc (-s - b) (-s + b)
  · have hx2 : x ∉ Set.Icc (s - b) (s + b) :=
      Set.disjoint_left.1 (disjoint_twoSlit_Icc hbs) hx1
    simp [hx1, hx2]
  · by_cases hx2 : x ∈ Set.Icc (s - b) (s + b)
    · simp [hx1, hx2]
    · simp [hx1, hx2]

/-! ### 2. Integrability, Normalization, and Weighted Schrödinger Domain -/

/-- The two-slit step probability density is integrable on $\mathbb{R}$. -/
theorem integrable_twoSlitStepDensity (s b : ℝ) :
    Integrable (twoSlitStepDensity s b) volume := by
  have h1 : Integrable (Set.indicator (Set.Icc (-s - b) (-s + b)) (fun _ ↦ (1 : ℝ))) volume :=
    (integrableOn_const (by simp [Real.volume_Icc])).integrable_indicator measurableSet_Icc
  have h2 : Integrable (Set.indicator (Set.Icc (s - b) (s + b)) (fun _ ↦ (1 : ℝ))) volume :=
    (integrableOn_const (by simp [Real.volume_Icc])).integrable_indicator measurableSet_Icc
  exact (h1.add h2).const_mul (1 / (4 * b))

/-- For $b > 0$, the total spatial integral of `twoSlitStepDensity s b` over $\mathbb{R}$ is $1$. -/
theorem integral_twoSlitStepDensity_eq_one {b : ℝ} (hb : 0 < b) (s : ℝ) :
    ∫ x : ℝ, twoSlitStepDensity s b x = 1 := by
  have h1 : Integrable (Set.indicator (Set.Icc (-s - b) (-s + b)) (fun _ ↦ (1 : ℝ))) volume :=
    (integrableOn_const (by simp [Real.volume_Icc])).integrable_indicator measurableSet_Icc
  have h2 : Integrable (Set.indicator (Set.Icc (s - b) (s + b)) (fun _ ↦ (1 : ℝ))) volume :=
    (integrableOn_const (by simp [Real.volume_Icc])).integrable_indicator measurableSet_Icc
  have heq : (fun x : ℝ ↦ twoSlitStepDensity s b x) =
      fun x : ℝ ↦ (1 / (4 * b)) *
        (Set.indicator (Set.Icc (-s - b) (-s + b)) (fun _ ↦ (1 : ℝ)) x +
         Set.indicator (Set.Icc (s - b) (s + b)) (fun _ ↦ (1 : ℝ)) x) :=
    rfl
  rw [heq, integral_const_mul, integral_add h1 h2,
    integral_indicator measurableSet_Icc, integral_indicator measurableSet_Icc,
    setIntegral_const, setIntegral_const, Measure.real, Measure.real,
    Real.volume_Icc, Real.volume_Icc]
  have hlen1 : (-s + b) - (-s - b) = 2 * b := by ring
  have hlen2 : (s + b) - (s - b) = 2 * b := by ring
  rw [hlen1, hlen2, ENNReal.toReal_ofReal (by positivity), smul_eq_mul, mul_one]
  field_simp [hb.ne']
  ring

/-- For $0 < b$ and $b < s$, the sum of the integrals of `twoSlitStepDensity s b` over the two
slit intervals $[-s-b, -s+b]$ and $[s-b, s+b]$ equals $1$. -/
theorem setIntegral_twoSlitStepDensity_slits_eq_one {s b : ℝ} (hb : 0 < b) (hbs : b < s) :
    (∫ x in Set.Icc (-s - b) (-s + b), twoSlitStepDensity s b x) +
      (∫ x in Set.Icc (s - b) (s + b), twoSlitStepDensity s b x) = 1 := by
  have hleft : (∫ x in Set.Icc (-s - b) (-s + b), twoSlitStepDensity s b x) = 1 / 2 := by
    have hcongr : Set.EqOn (twoSlitStepDensity s b) (fun _ ↦ 1 / (4 * b))
        (Set.Icc (-s - b) (-s + b)) := fun x hx ↦ by
      have hx2 : x ∉ Set.Icc (s - b) (s + b) :=
        Set.disjoint_left.1 (disjoint_twoSlit_Icc hbs) hx
      simp [twoSlitStepDensity_apply, hx, hx2]
    rw [setIntegral_congr_fun measurableSet_Icc hcongr, setIntegral_const, Measure.real,
      Real.volume_Icc]
    have hlen : (-s + b) - (-s - b) = 2 * b := by ring
    rw [hlen, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
    field_simp [hb.ne']
    ring
  have hright : (∫ x in Set.Icc (s - b) (s + b), twoSlitStepDensity s b x) = 1 / 2 := by
    have hcongr : Set.EqOn (twoSlitStepDensity s b) (fun _ ↦ 1 / (4 * b))
        (Set.Icc (s - b) (s + b)) := fun x hx ↦ by
      have hx1 : x ∉ Set.Icc (-s - b) (-s + b) :=
        Set.disjoint_right.1 (disjoint_twoSlit_Icc hbs) hx
      simp [twoSlitStepDensity_apply, hx, hx1]
    rw [setIntegral_congr_fun measurableSet_Icc hcongr, setIntegral_const, Measure.real,
      Real.volume_Icc]
    have hlen : (s + b) - (s - b) = 2 * b := by ring
    rw [hlen, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
    field_simp [hb.ne']
    ring
  rw [hleft, hright]
  norm_num

/-- The two-slit step initial wavefunction belongs to the weighted Schrödinger domain
$L^1((\mathbb{R}; \mathbb{C}), y^2\,dy) \cap L^2(\mathbb{R}; \mathbb{C})$. -/
theorem memSchrodingerWeightedDomain1D_twoSlitStepWave (s b : ℝ) :
    MemSchrodingerWeightedDomain1D (twoSlitStepWave s b) := by
  rw [memSchrodingerWeightedDomain1D_iff]
  constructor
  · have hW : ∀ a c : ℝ,
        Integrable (fun y : ℝ ↦ (y ^ 2 : ℝ) •
          Set.indicator (Set.Icc a c) (fun _ ↦ (1 : ℂ)) y) volume := fun a c ↦ by
      have hcont : Continuous (fun y : ℝ ↦ ((y ^ 2 : ℝ) : ℂ)) := by fun_prop
      have hIcc : IntegrableOn (fun y : ℝ ↦ ((y ^ 2 : ℝ) : ℂ)) (Set.Icc a c) volume :=
        hcont.integrableOn_Icc
      refine (hIcc.integrable_indicator measurableSet_Icc).congr (Eventually.of_forall fun y ↦ ?_)
      by_cases hy : y ∈ Set.Icc a c <;> simp [hy, Complex.real_smul]
    have heq : (fun y : ℝ ↦ (y ^ 2 : ℝ) • twoSlitStepWave s b y) =
        fun y : ℝ ↦ ((1 / (2 * Real.sqrt b) : ℝ) : ℂ) *
          ((y ^ 2 : ℝ) • Set.indicator (Set.Icc (-s - b) (-s + b)) (fun _ ↦ (1 : ℂ)) y +
           (y ^ 2 : ℝ) • Set.indicator (Set.Icc (s - b) (s + b)) (fun _ ↦ (1 : ℂ)) y) := by
      ext y
      rw [twoSlitStepWave_apply]
      simp only [Complex.real_smul]
      ring
    rw [heq]
    exact ((hW (-s - b) (-s + b)).add (hW (s - b) (s + b))).const_mul _
  · have hL2 : ∀ a c : ℝ,
        MemLp (Set.indicator (Set.Icc a c) (fun _ ↦ (1 : ℂ))) 2 volume := fun a c ↦
      memLp_indicator_const 2 measurableSet_Icc.nullMeasurableSet (1 : ℂ)
        (Or.inr (by simp [Real.volume_Icc]))
    exact ((hL2 (-s - b) (-s + b)).add (hL2 (s - b) (s + b))).const_mul _

/-- For $b > 0$, the integral of `twoSlitStepWave s b` over $\mathbb{R}$ is $2\sqrt{b}$. -/
theorem integral_twoSlitStepWave {b : ℝ} (hb : 0 < b) (s : ℝ) :
    ∫ x : ℝ, twoSlitStepWave s b x = ((2 * Real.sqrt b : ℝ) : ℂ) := by
  have h1 : Integrable (Set.indicator (Set.Icc (-s - b) (-s + b)) (fun _ ↦ (1 : ℂ))) volume :=
    (integrableOn_const (by simp [Real.volume_Icc])).integrable_indicator measurableSet_Icc
  have h2 : Integrable (Set.indicator (Set.Icc (s - b) (s + b)) (fun _ ↦ (1 : ℂ))) volume :=
    (integrableOn_const (by simp [Real.volume_Icc])).integrable_indicator measurableSet_Icc
  have heq : (fun x : ℝ ↦ twoSlitStepWave s b x) =
      fun x : ℝ ↦ ((1 / (2 * Real.sqrt b) : ℝ) : ℂ) *
        (Set.indicator (Set.Icc (-s - b) (-s + b)) (fun _ ↦ (1 : ℂ)) x +
         Set.indicator (Set.Icc (s - b) (s + b)) (fun _ ↦ (1 : ℂ)) x) :=
    rfl
  rw [heq, integral_const_mul, integral_add h1 h2,
    integral_indicator measurableSet_Icc, integral_indicator measurableSet_Icc,
    setIntegral_const, setIntegral_const, Measure.real, Measure.real,
    Real.volume_Icc, Real.volume_Icc]
  have hlen1 : (-s + b) - (-s - b) = 2 * b := by ring
  have hlen2 : (s + b) - (s - b) = 2 * b := by ring
  rw [hlen1, hlen2, ENNReal.toReal_ofReal (by positivity), Complex.real_smul, mul_one]
  have hsqrt : (Real.sqrt b : ℂ) ≠ 0 :=
    ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 hb)
  have hb_eq : (b : ℂ) = ((Real.sqrt b : ℝ) : ℂ) ^ 2 := by
    norm_cast
    exact (Real.sq_sqrt hb.le).symm
  push_cast
  rw [hb_eq]
  field_simp [hsqrt]
  ring

/-- For any $s, b \in \mathbb{R}$ and $t > 0$, the free Schrödinger wavefunction evolved from
`twoSlitStepWave s b` satisfies $\partial_t \psi(x, t) = \frac{i}{2}\partial_x^2 \psi(x, t)$
everywhere on $\mathbb{R}$. -/
theorem deriv_time_freeSchrodingerWave1D_twoSlit_eq (s b x : ℝ) {t : ℝ} (ht : 0 < t) :
    deriv (fun r : ℝ ↦ freeSchrodingerWave1D (twoSlitStepWave s b) x r) t =
      (Complex.I / 2) *
        deriv (fun z : ℝ ↦
          deriv (fun w : ℝ ↦ freeSchrodingerWave1D (twoSlitStepWave s b) w t) z) x :=
  deriv_time_freeSchrodingerWave1D_eq (memSchrodingerWeightedDomain1D_twoSlitStepWave s b) x ht

/-- For $0 < b$, $b < s$, and $t \ge 0$, the free Schrödinger probability density evolved from
`twoSlitStepWave s b` has unit total integral $\int_{-\infty}^\infty \rho(x, t)\,dx = 1$. -/
theorem integral_freeSchrodingerDensity1D_twoSlitStepWave_eq_one {s b : ℝ}
    (hb : 0 < b) (hbs : b < s) {t : ℝ} (ht : 0 ≤ t) :
    ∫ x : ℝ, freeSchrodingerDensity1D (twoSlitStepWave s b) x t = 1 := by
  have hdom := memSchrodingerWeightedDomain1D_twoSlitStepWave s b
  refine integral_freeSchrodingerDensity1D_eq_one hdom.integrable
    ((memSchrodingerWeightedDomain1D_iff _).mp hdom).2 ?_ ht
  have h0 : (fun x : ℝ ↦ freeSchrodingerDensity1D (twoSlitStepWave s b) x 0) =
      twoSlitStepDensity s b := by
    ext x
    exact freeSchrodingerDensity1D_twoSlitStepWave_zero hb hbs x
  rw [h0]
  exact integral_twoSlitStepDensity_eq_one hb s

/-! ### 3. Fringe Grouping Intervals, Figure 3 Limit, and Phase 2 Dilation Error Bound -/

/-- The central principal fringe grouping interval $[-s/b, s/b]$. -/
def fringeCentralInterval (s b : ℝ) : Set ℝ :=
  Set.Icc (-s / b) (s / b)

/-- Unfolding of `fringeCentralInterval`. -/
@[simp, grind =]
theorem fringeCentralInterval_def (s b : ℝ) :
    fringeCentralInterval s b = Set.Icc (-s / b) (s / b) :=
  (rfl)

/-- The $k$-th positive side fringe grouping interval $[k s / b, (k + 1) s / b]$ for
$k : \mathbb{N}$. -/
def fringePosInterval (s b : ℝ) (k : ℕ) : Set ℝ :=
  Set.Icc ((k : ℝ) * (s / b)) (((k + 1 : ℕ) : ℝ) * (s / b))

/-- Unfolding of `fringePosInterval`. -/
@[simp, grind =]
theorem fringePosInterval_def (s b : ℝ) (k : ℕ) :
    fringePosInterval s b k = Set.Icc ((k : ℝ) * (s / b)) (((k + 1 : ℕ) : ℝ) * (s / b)) :=
  (rfl)

/-- The $k$-th negative side fringe grouping interval $[-(k + 1) s / b, -k s / b]$ for
$k : \mathbb{N}$. -/
def fringeNegInterval (s b : ℝ) (k : ℕ) : Set ℝ :=
  Set.Icc (-(((k + 1 : ℕ) : ℝ) * (s / b))) (-((k : ℝ) * (s / b)))

/-- Unfolding of `fringeNegInterval`. -/
@[simp, grind =]
theorem fringeNegInterval_def (s b : ℝ) (k : ℕ) :
    fringeNegInterval s b k =
      Set.Icc (-(((k + 1 : ℕ) : ℝ) * (s / b))) (-((k : ℝ) * (s / b))) :=
  (rfl)

/-- For the two-slit parameters $s = 1$ and $b = 1/10$ ($s / b = 10$), the fringe grouping
intervals recover `[-30, -20]`, `[-20, -10]`, `[-10, 10]`, `[10, 20]`, and `[20, 30]`. -/
theorem fringe_fig3_intervals_eq :
    fringeNegInterval 1 (1 / 10) 2 = Set.Icc (-30) (-20) ∧
      fringeNegInterval 1 (1 / 10) 1 = Set.Icc (-20) (-10) ∧
      fringeCentralInterval 1 (1 / 10) = Set.Icc (-10) 10 ∧
      fringePosInterval 1 (1 / 10) 1 = Set.Icc 10 20 ∧
      fringePosInterval 1 (1 / 10) 2 = Set.Icc 20 30 := by
  simp only [fringeNegInterval_def, fringeNegInterval_def, fringeCentralInterval_def,
    fringePosInterval_def]
  norm_num

/-- For any slit half-separation $s$ and half-width $b$, the four additional side fringe grouping
intervals are $[-4s/b, -3s/b]$, $[-3s/b, -2s/b]$, $[2s/b, 3s/b]$, and $[3s/b, 4s/b]$. -/
theorem fringe_eq3_4_additional_intervals_eq (s b : ℝ) :
    fringeNegInterval s b 3 = Set.Icc (-(4 * (s / b))) (-(3 * (s / b))) ∧
      fringeNegInterval s b 2 = Set.Icc (-(3 * (s / b))) (-(2 * (s / b))) ∧
      fringePosInterval s b 2 = Set.Icc (2 * (s / b)) (3 * (s / b)) ∧
      fringePosInterval s b 3 = Set.Icc (3 * (s / b)) (4 * (s / b)) := by
  simp only [fringeNegInterval_def, fringePosInterval_def]
  norm_num

/-- Quantitative Phase 2 space-time dilation error estimate from the transition time $T = 1/\pi$ to
$t_c = c / \pi$ ($c \ge 1$): for the symmetric two-slit initial data `twoSlitStepWave s b`,
$|\rho(x, c/\pi) - \frac{1}{c}\rho(x/c, 1/\pi)| \le
\frac{\sqrt{2}\,\pi}{c} (\int_{\mathbb{R}} y^2 \|\psi_0(y)\|\,dy)(\int_{\mathbb{R}}
\|\psi_0(y)\|\,dy)$. -/
theorem abs_freeSchrodingerDensity1D_twoSlit_dilation_le (s b x : ℝ) {c : ℝ} (hc : 1 ≤ c) :
    |freeSchrodingerDensity1D (twoSlitStepWave s b) x (c / Real.pi) -
        (1 / c) * freeSchrodingerDensity1D (twoSlitStepWave s b) (x / c) (1 / Real.pi)| ≤
      (Real.sqrt 2 * Real.pi / c) *
        (∫ y : ℝ, y ^ 2 * ‖twoSlitStepWave s b y‖) *
        (∫ y : ℝ, ‖twoSlitStepWave s b y‖) := by
  have hdom := memSchrodingerWeightedDomain1D_twoSlitStepWave s b
  have hT : (0 : ℝ) < 1 / Real.pi := by positivity
  have hineq := hdom.abs_freeSchrodingerDensity1D_mul_sub_div_le x hT hc
  have htp : c * (1 / Real.pi) = c / Real.pi := by ring
  have hcoef : Real.sqrt 2 / (Real.pi * c * (1 / Real.pi) ^ 2) =
      Real.sqrt 2 * Real.pi / c := by
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hc0 : c ≠ 0 := (zero_lt_one.trans_le hc).ne'
    field_simp [hpi, hc0]
  rwa [htp, hcoef] at hineq

/-- For the concrete two-slit parameters $s = 1$ and $b = 1/10$ (fringe grouping spacing
$s / b = 10$), the time-scaled probability density $t\,\rho(x, t)$ converges as $t \to \infty$ to
the positive constant $\frac{1}{5\pi}$ at every $x \in \mathbb{R}$. -/
theorem tendsto_mul_freeSchrodingerDensity1D_twoSlit_fig3 (x : ℝ) :
    Tendsto (fun t : ℝ ↦ t * freeSchrodingerDensity1D (twoSlitStepWave 1 (1 / 10)) x t)
      atTop (𝓝 (1 / (5 * Real.pi))) := by
  have hb : (0 : ℝ) < 1 / 10 := by norm_num
  have hdom := memSchrodingerWeightedDomain1D_twoSlitStepWave 1 (1 / 10)
  have hlim := tendsto_mul_freeSchrodingerDensity1D hdom.integrable x
  have hval : (1 / (2 * Real.pi)) * ‖∫ y : ℝ, twoSlitStepWave 1 (1 / 10) y‖ ^ 2 =
      1 / (5 * Real.pi) := by
    rw [integral_twoSlitStepWave hb 1, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), mul_pow, Real.sq_sqrt hb.le]
    ring
  rwa [hval] at hlim

/-- For the concrete two-slit parameters $s = 1$ and $b = 1/10$, global uniform convergence of
$t\,\rho(x, t)$ to $\frac{1}{5\pi}$ on all of $\mathbb{R}$ does not hold. -/
theorem not_tendstoUniformly_mul_freeSchrodingerDensity1D_twoSlit_fig3 :
    ¬ TendstoUniformly
      (fun t x ↦ t * freeSchrodingerDensity1D (twoSlitStepWave 1 (1 / 10)) x t)
      (fun _ ↦ 1 / (5 * Real.pi)) atTop := by
  have hb : (0 : ℝ) < 1 / 10 := by norm_num
  have hdom := memSchrodingerWeightedDomain1D_twoSlitStepWave 1 (1 / 10)
  have hInt : ∫ y : ℝ, twoSlitStepWave 1 (1 / 10) y ≠ 0 := by
    rw [integral_twoSlitStepWave hb 1]
    exact ofReal_ne_zero.2 (by positivity)
  have hval : (1 / (2 * Real.pi)) * ‖∫ y : ℝ, twoSlitStepWave 1 (1 / 10) y‖ ^ 2 =
      1 / (5 * Real.pi) := by
    rw [integral_twoSlitStepWave hb 1, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), mul_pow, Real.sq_sqrt hb.le]
    ring
  rw [← hval]
  exact not_tendstoUniformly_mul_freeSchrodingerDensity1D hdom.integrable
    ((memSchrodingerWeightedDomain1D_iff _).mp hdom).2 hInt

end Papers.arxiv_2303_10061
