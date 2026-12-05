module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dionissios T. Hristopulos, "Non-Separable
   Covariance Kernels for Spatiotemporal Gaussian Processes Based on a Hybrid Spectral Method
   and the Harmonic Oscillator", arXiv:2302.09580, https://arxiv.org/abs/2302.09580, DOI:
   https://doi.org/10.1109/tit.2023.3321215. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_09580.QuadraticDispersion
public import Papers.arxiv_2302_09580.LinearDispersionAndOU

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Probability.Moments.Covariance
import Mathlib.Probability.Moments.Variance

/-!
# Properties of Spatiotemporal LDHO Kernels, Variograms, and Interaction Ratios

Formalization of Section VI, the Section VII.A marginal decay statements, and Supplements S1–S3
of Hristopulos (`arXiv:2302.09580`), proved under standard Lean axioms:

1. **Full space-time symmetry and frozen-field advection** (Section VI):
   full reflection symmetry of all quadratic-dispersion LDHO, linear-dispersion LDHO, and
   Ornstein–Uhlenbeck hybrid spectral kernels; symmetry breaking for `frozenFieldKernel` and
   `advectedLdhoQuadUnder`; and failure of Taylor's frozen-field invariance for every nonzero
   temporal lag via strict positive definiteness.
2. **Hole effect, Adler bound, Schoenberg, and Gneiting families** (Section VI):
   Adler's `-(C 0 / d)` isotropic lower bound, dimension-free Schoenberg nonnegativity,
   nonnegativity of Gneiting's non-separable family, negative hole-effect witnesses and Adler-bound
   violations in every dimension `d ≥ 2` for both `ldhoQuadUnder` and `ldhoLinUnder`, and a
   deep-hole witness (`< -(3 / 4) * C(0, 0)`) at the Figure 3 hyperparameters.
3. **Periodicity and linear-dispersion marginal decay** (Sections VI & VII.A, Supplement S3):
   nonnegativity and periodicity of `mackayPeriodicKernel`, the periodic `τ_c → ∞` limit of
   `ldhoQuadUnder` at `b = 0`, algebraic `O(r^{-(d+1)})` spatial decay across all linear-dispersion
   LDHO regimes, and exponential temporal decay bounds.
4. **Space-time variograms** (Supplement S1):
   definition of `variogram`, equivalence `variogram P Z s r t τ = C 0 0 - C r τ` for weakly
   stationary fields, and exact spatial and temporal marginal variograms for `ldhoQuadUnder`.
5. **Interaction and prediction ratios** (Section VI & Supplement S2):
   unit interaction ratio for separable models and zero lags, exact equivalence with the
   non-separable-to-separable predictor fluctuation ratio, proof that `ldhoQuadUnder` achieves both
   `Q_int > 1` and `Q_int < 0` for all positive parameter tuples, and specialization to Figure 8.

## Source correspondence

* `IEEE-IT-22-0886-Final_Eprint.tex` (`arXiv:2302.09580`):
  Section VI, Section VII.A / Supplement S3,
  Supplement S1 (`\label{eq:variogram}`,
  `\label{eq:vario-ldho-under-marginal-t}` repaired to separate the sill `c₁`), and Supplement S2.
-/

public section

noncomputable section

namespace Papers.arxiv_2302_09580

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped InnerProductSpace Real

/-! ### 1. Full Space-Time Symmetry and Frozen-Field Advection -/

/-- Any radial lag kernel `(r, τ) ↦ Cr ‖r‖ τ` that is even in `τ` satisfies full space-time
reflection symmetry (`IsFullySymmetric`). -/
theorem isFullySymmetric_of_radialLag (d : ℕ) (Cr : ℝ → ℝ → ℝ)
    (heven : ∀ r τ : ℝ, Cr r (-τ) = Cr r τ) :
    IsFullySymmetric d fun (r : EuclideanSpace ℝ (Fin d)) (τ : ℝ) ↦ Cr ‖r‖ τ := by
  rw [isFullySymmetric_iff]
  intro r τ
  simp [norm_neg, heven]

/-- Full space-time reflection symmetry of the quadratic-dispersion underdamped LDHO kernel. -/
theorem isFullySymmetric_ldhoQuadUnder (d : ℕ) (c₀ τc ωd b ε : ℝ) :
    IsFullySymmetric d fun (r : EuclideanSpace ℝ (Fin d)) (τ : ℝ) ↦
      ldhoQuadUnder d c₀ τc ωd b ε ‖r‖ τ :=
  isFullySymmetric_of_radialLag d (ldhoQuadUnder d c₀ τc ωd b ε) fun u τ ↦ by
    simp [ldhoQuadUnder_def, ldhoQuadGre_def, ldhoQuadGim_def, ldhoQuadLambdaSq_def,
      ldhoQuadKappaSq_def, ldhoQuadPhi_def]

/-- Full space-time reflection symmetry of the quadratic-dispersion VLRT LDHO kernel. -/
theorem isFullySymmetric_ldhoQuadVLRT (d : ℕ) (c₀ ω₀ b ε : ℝ) :
    IsFullySymmetric d fun (r : EuclideanSpace ℝ (Fin d)) (τ : ℝ) ↦
      ldhoQuadVLRT d c₀ ω₀ b ε ‖r‖ τ :=
  isFullySymmetric_of_radialLag d (ldhoQuadVLRT d c₀ ω₀ b ε) fun u τ ↦ by
    simp [ldhoQuadVLRT_def, ldhoQuadLambda0Sq_def, ldhoQuadKappa0Sq_def, ldhoQuadPhi0_def]

/-- Full space-time reflection symmetry of the quadratic-dispersion overdamped LDHO kernel. -/
theorem isFullySymmetric_ldhoQuadOver (d : ℕ) (c₀ τc ωd b ε : ℝ) :
    IsFullySymmetric d fun (r : EuclideanSpace ℝ (Fin d)) (τ : ℝ) ↦
      ldhoQuadOver d c₀ τc ωd b ε ‖r‖ τ :=
  isFullySymmetric_of_radialLag d (ldhoQuadOver d c₀ τc ωd b ε) fun u τ ↦ by
    simp [ldhoQuadOver_def]

/-- Full space-time reflection symmetry of the quadratic-dispersion critically damped LDHO
kernel. -/
theorem isFullySymmetric_ldhoQuadCrit (d : ℕ) (c₀ τc b ε : ℝ) :
    IsFullySymmetric d fun (r : EuclideanSpace ℝ (Fin d)) (τ : ℝ) ↦
      ldhoQuadCrit d c₀ τc b ε ‖r‖ τ :=
  isFullySymmetric_of_radialLag d (ldhoQuadCrit d c₀ τc b ε) fun u τ ↦ by
    simp [ldhoQuadCrit_def]

/-- Full space-time reflection symmetry of the linear-dispersion underdamped LDHO kernel. -/
theorem isFullySymmetric_ldhoLinUnder (d : ℕ) (c₀ τc ωd ξ ε : ℝ) :
    IsFullySymmetric d fun (r : EuclideanSpace ℝ (Fin d)) (τ : ℝ) ↦
      ldhoLinUnder d c₀ τc ωd ξ ε ‖r‖ τ :=
  isFullySymmetric_of_radialLag d (ldhoLinUnder d c₀ τc ωd ξ ε) fun u τ ↦ by
    simp [ldhoLinUnder_def, ldhoLinG0_def, ldhoLinGamma_def, ldhoLinPhi_def, ldhoLinARe_def,
      ldhoLinAIm_def]

/-- Full space-time reflection symmetry of the linear-dispersion overdamped LDHO kernel. -/
theorem isFullySymmetric_ldhoLinOver (d : ℕ) (c₀ τc ωd ξ ε : ℝ) :
    IsFullySymmetric d fun (r : EuclideanSpace ℝ (Fin d)) (τ : ℝ) ↦
      ldhoLinOver d c₀ τc ωd ξ ε ‖r‖ τ :=
  isFullySymmetric_of_radialLag d (ldhoLinOver d c₀ τc ωd ξ ε) fun u τ ↦ by
    simp [ldhoLinOver_def]

/-- Full space-time reflection symmetry of the linear-dispersion critically damped LDHO kernel. -/
theorem isFullySymmetric_ldhoLinCrit (d : ℕ) (c₀ τc ξ ε : ℝ) :
    IsFullySymmetric d fun (r : EuclideanSpace ℝ (Fin d)) (τ : ℝ) ↦
      ldhoLinCrit d c₀ τc ξ ε ‖r‖ τ :=
  isFullySymmetric_of_radialLag d (ldhoLinCrit d c₀ τc ξ ε) fun u τ ↦ by
    simp [ldhoLinCrit_def, ldhoLinCritC1_def, ldhoLinCritC2_def, ldhoLinARe_def]

/-- Full space-time reflection symmetry of the quadratic-dispersion Ornstein–Uhlenbeck kernel. -/
theorem isFullySymmetric_ouQuadKernel (d : ℕ) (σ₀ τc a b β : ℝ) :
    IsFullySymmetric d fun (r : EuclideanSpace ℝ (Fin d)) (τ : ℝ) ↦
      ouQuadKernel d σ₀ τc a b β ‖r‖ τ :=
  isFullySymmetric_of_radialLag d (ouQuadKernel d σ₀ τc a b β) fun u τ ↦ by
    simp [ouQuadKernel_def]

/-- Full space-time reflection symmetry of the linear-dispersion Ornstein–Uhlenbeck kernel. -/
theorem isFullySymmetric_ouLinKernel (d : ℕ) (σ₀ τc a ξ β : ℝ) :
    IsFullySymmetric d fun (r : EuclideanSpace ℝ (Fin d)) (τ : ℝ) ↦
      ouLinKernel d σ₀ τc a ξ β ‖r‖ τ :=
  isFullySymmetric_of_radialLag d (ouLinKernel d σ₀ τc a ξ β) fun u τ ↦ by
    simp [ouLinKernel_def]

/-- Frozen-field advection with nonzero velocity breaks full symmetry for any strictly decreasing
radial spatial covariance profile `f ‖r‖`. -/
theorem not_isFullySymmetric_frozenFieldKernel {d : ℕ} {v : EuclideanSpace ℝ (Fin d)}
    (hv : v ≠ 0) {f : ℝ → ℝ} (hf : StrictAntiOn f (Ici 0)) :
    ¬ IsFullySymmetric d (frozenFieldKernel d (fun r ↦ f ‖r‖) v) := by
  intro hsymm
  rw [isFullySymmetric_iff] at hsymm
  have heq := (hsymm v 1).1
  simp only [frozenFieldKernel_apply, neg_one_smul, one_smul, sub_self, norm_zero,
    sub_neg_eq_add, ← two_smul ℝ v, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    at heq
  have hlt := hf (mem_Ici.mpr le_rfl) (mem_Ici.mpr (by positivity))
    (mul_pos two_pos (norm_pos_iff.mpr hv))
  linarith

/-- Frozen-field advection of the squared-exponential spatial kernel breaks full symmetry whenever
`v ≠ 0`. -/
theorem not_isFullySymmetric_frozenFieldKernel_gaussian {d : ℕ}
    {v : EuclideanSpace ℝ (Fin d)} (hv : v ≠ 0) :
    ¬ IsFullySymmetric d (frozenFieldKernel d (fun r ↦ Real.exp (-‖r‖ ^ 2)) v) :=
  not_isFullySymmetric_frozenFieldKernel hv fun _ hx _ hy hxy ↦ by
    rw [mem_Ici] at hx hy
    exact Real.exp_lt_exp.mpr (neg_lt_neg (sq_lt_sq' (by linarith) hxy))

/-- Advected quadratic-dispersion underdamped LDHO kernel `C_adv(r, τ) = C(‖r - τ v‖, τ)`
(Section VI). -/
def advectedLdhoQuadUnder (d : ℕ) (c₀ τc ωd b ε : ℝ)
    (v r : EuclideanSpace ℝ (Fin d)) (τ : ℝ) : ℝ :=
  ldhoQuadUnder d c₀ τc ωd b ε ‖r - τ • v‖ τ

theorem advectedLdhoQuadUnder_def (d : ℕ) (c₀ τc ωd b ε : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    advectedLdhoQuadUnder d c₀ τc ωd b ε v =
      fun r τ ↦ ldhoQuadUnder d c₀ τc ωd b ε ‖r - τ • v‖ τ := by rfl

@[simp]
theorem advectedLdhoQuadUnder_apply (d : ℕ) (c₀ τc ωd b ε : ℝ)
    (v r : EuclideanSpace ℝ (Fin d)) (τ : ℝ) :
    advectedLdhoQuadUnder d c₀ τc ωd b ε v r τ =
      ldhoQuadUnder d c₀ τc ωd b ε ‖r - τ • v‖ τ := by rfl

private lemma ldhoQuadLambdaSq_pos {τc ωd b ε : ℝ} (hτc : 0 < τc) (hb : 0 ≤ b) (hε : 0 < ε)
    (τ : ℝ) : 0 < ldhoQuadLambdaSq τc ωd b ε τ := by
  rw [ldhoQuadLambdaSq_def]; positivity

private lemma tendsto_ldhoQuadUnder_spatial_atTop (d : ℕ) (c₀ : ℝ) {τc ωd b ε : ℝ}
    (hτc : 0 < τc) (hωd : 0 < ωd) (hb : 0 ≤ b) (hε : 0 < ε) (τ : ℝ) :
    Tendsto (fun r : ℝ ↦ ldhoQuadUnder d c₀ τc ωd b ε r τ) atTop (𝓝 0) := by
  let lam := ldhoQuadLambdaSq τc ωd b ε τ
  have hlam : 0 < lam := ldhoQuadLambdaSq_pos hτc hb hε τ
  let D : ℝ := (4 * Real.pi) ^ ((d : ℝ) / 2) *
    ((ε + |τ| * b / (2 * τc)) ^ 2 + b ^ 2 * ωd ^ 2 * |τ| ^ 2) ^ ((d : ℝ) / 4)
  have hD : 0 < D := by dsimp [D]; positivity
  have hG_bd (r : ℝ) : |ldhoQuadGre d τc ωd b ε r τ| ≤ Real.exp (-lam * r ^ 2) / D ∧
      |ldhoQuadGim d τc ωd b ε r τ| ≤ Real.exp (-lam * r ^ 2) / D := by
    rw [ldhoQuadGre_def, ldhoQuadGim_def]
    refine ⟨?_, ?_⟩ <;>
    · rw [abs_div, abs_of_pos hD, abs_mul, abs_of_pos (Real.exp_pos _)]
      gcongr
      exact mul_le_of_le_one_right (Real.exp_pos _).le (by first | exact Real.abs_cos_le_one _ |
        exact Real.abs_sin_le_one _)
  let M : ℝ := |c₀| * Real.exp (-|τ| / (2 * τc)) * (2 + 2 / (2 * ωd * τc)) / D
  have hbound (r : ℝ) : ‖ldhoQuadUnder d c₀ τc ωd b ε r τ‖ ≤ M * Real.exp (-lam * r ^ 2) := by
    rw [Real.norm_eq_abs, ldhoQuadUnder_def, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hgre := (hG_bd r).1
    have hgim := (hG_bd r).2
    have hcos_le : |Real.cos (ωd * τ)| ≤ 1 := Real.abs_cos_le_one _
    have hsin_le : |Real.sin (ωd * |τ|)| ≤ 1 := Real.abs_sin_le_one _
    have hcos_abs_le : |Real.cos (ωd * |τ|)| ≤ 1 := Real.abs_cos_le_one _
    have h1 : |Real.cos (ωd * τ) * ldhoQuadGre d τc ωd b ε r τ +
        Real.sin (ωd * |τ|) * ldhoQuadGim d τc ωd b ε r τ| ≤
        2 * (Real.exp (-lam * r ^ 2) / D) := by
      calc |Real.cos (ωd * τ) * ldhoQuadGre d τc ωd b ε r τ +
            Real.sin (ωd * |τ|) * ldhoQuadGim d τc ωd b ε r τ|
          ≤ |Real.cos (ωd * τ)| * |ldhoQuadGre d τc ωd b ε r τ| +
            |Real.sin (ωd * |τ|)| * |ldhoQuadGim d τc ωd b ε r τ| :=
              (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
        _ ≤ 1 * (Real.exp (-lam * r ^ 2) / D) + 1 * (Real.exp (-lam * r ^ 2) / D) := by
            gcongr
        _ = 2 * (Real.exp (-lam * r ^ 2) / D) := by ring
    have h2 : |(Real.sin (ωd * |τ|) * ldhoQuadGre d τc ωd b ε r τ -
        Real.cos (ωd * |τ|) * ldhoQuadGim d τc ωd b ε r τ) / (2 * ωd * τc)| ≤
        2 / (2 * ωd * τc) * (Real.exp (-lam * r ^ 2) / D) := by
      rw [abs_div, abs_of_pos (by positivity : 0 < 2 * ωd * τc)]
      have hnum : |Real.sin (ωd * |τ|) * ldhoQuadGre d τc ωd b ε r τ -
          Real.cos (ωd * |τ|) * ldhoQuadGim d τc ωd b ε r τ| ≤
          2 * (Real.exp (-lam * r ^ 2) / D) := by
        calc |Real.sin (ωd * |τ|) * ldhoQuadGre d τc ωd b ε r τ -
              Real.cos (ωd * |τ|) * ldhoQuadGim d τc ωd b ε r τ|
            ≤ |Real.sin (ωd * |τ|)| * |ldhoQuadGre d τc ωd b ε r τ| +
              |Real.cos (ωd * |τ|)| * |ldhoQuadGim d τc ωd b ε r τ| :=
                (abs_sub _ _).trans (by rw [abs_mul, abs_mul])
          _ ≤ 1 * (Real.exp (-lam * r ^ 2) / D) + 1 * (Real.exp (-lam * r ^ 2) / D) := by
              gcongr
          _ = 2 * (Real.exp (-lam * r ^ 2) / D) := by ring
      calc |Real.sin (ωd * |τ|) * ldhoQuadGre d τc ωd b ε r τ -
            Real.cos (ωd * |τ|) * ldhoQuadGim d τc ωd b ε r τ| / (2 * ωd * τc)
          ≤ (2 * (Real.exp (-lam * r ^ 2) / D)) / (2 * ωd * τc) := by gcongr
        _ = 2 / (2 * ωd * τc) * (Real.exp (-lam * r ^ 2) / D) := by ring
    calc |c₀| * Real.exp (-|τ| / (2 * τc)) *
          |(Real.cos (ωd * τ) * ldhoQuadGre d τc ωd b ε r τ +
            Real.sin (ωd * |τ|) * ldhoQuadGim d τc ωd b ε r τ) +
            (Real.sin (ωd * |τ|) * ldhoQuadGre d τc ωd b ε r τ -
            Real.cos (ωd * |τ|) * ldhoQuadGim d τc ωd b ε r τ) / (2 * ωd * τc)|
        ≤ |c₀| * Real.exp (-|τ| / (2 * τc)) *
          (2 * (Real.exp (-lam * r ^ 2) / D) +
            2 / (2 * ωd * τc) * (Real.exp (-lam * r ^ 2) / D)) := by
            gcongr; exact (abs_add_le _ _).trans (add_le_add h1 h2)
      _ = M * Real.exp (-lam * r ^ 2) := by dsimp [M]; ring
  have hexp : Tendsto (fun r : ℝ ↦ M * Real.exp (-lam * r ^ 2)) atTop (𝓝 0) := by
    have ht : Tendsto (fun r : ℝ ↦ -lam * r ^ 2) atTop atBot :=
      (tendsto_neg_atBot_iff.mpr ((tendsto_pow_atTop two_ne_zero).const_mul_atTop hlam)).congr
        fun r ↦ by ring
    simpa only [Function.comp_def, mul_zero] using
      ((Real.tendsto_exp_atBot.comp ht).const_mul M)
  exact squeeze_zero_norm hbound hexp

private lemma continuous_ldhoQuadUnder_zero (d : ℕ) (c₀ : ℝ) {τc ωd b ε : ℝ} (hτc : 0 < τc)
    (_hωd : 0 < ωd) (hb : 0 ≤ b) (hε : 0 < ε) :
    Continuous (fun τ : ℝ ↦ ldhoQuadUnder d c₀ τc ωd b ε 0 τ) := by
  have heq : (fun τ : ℝ ↦ ldhoQuadUnder d c₀ τc ωd b ε 0 τ) = fun τ ↦
      c₀ * Real.exp (-|τ| / (2 * τc)) /
        ((4 * Real.pi * ε) ^ ((d : ℝ) / 2) *
          ((b * |τ| / (2 * τc * ε) + 1) ^ 2 + (b * ωd * |τ| / ε) ^ 2) ^ ((d : ℝ) / 4)) *
        (Real.cos (ωd * |τ| - (d : ℝ) * ldhoQuadPhi τc ωd b ε τ / 2) +
          Real.sin (ωd * |τ| - (d : ℝ) * ldhoQuadPhi τc ωd b ε τ / 2) / (2 * ωd * τc)) :=
    funext fun τ ↦ by
      simpa only [temporalMarginal_apply] using
        ldhoQuadUnder_temporalMarginal d c₀ τc ωd b hε τ
  rw [heq]
  have hphi : Continuous (fun τ : ℝ ↦ ldhoQuadPhi τc ωd b ε τ) := by
    simp only [ldhoQuadPhi_def]
    refine Real.continuous_arctan.comp (Continuous.div (by fun_prop) (by fun_prop) fun τ ↦ ?_)
    have : 0 ≤ b * |τ| := mul_nonneg hb (abs_nonneg τ)
    linarith [mul_pos hε hτc]
  have hbase_pos : ∀ τ : ℝ, 0 < (b * |τ| / (2 * τc * ε) + 1) ^ 2 + (b * ωd * |τ| / ε) ^ 2 :=
    fun τ ↦ by have : 0 ≤ b * |τ| / (2 * τc * ε) := by positivity
               positivity
  have hden_cont : Continuous fun τ : ℝ ↦ (4 * Real.pi * ε) ^ ((d : ℝ) / 2) *
      ((b * |τ| / (2 * τc * ε) + 1) ^ 2 + (b * ωd * |τ| / ε) ^ 2) ^ ((d : ℝ) / 4) :=
    continuous_const.mul ((Continuous.rpow_const (by fun_prop) fun τ ↦ Or.inl (hbase_pos τ).ne'))
  have hden_ne : ∀ τ : ℝ, (4 * Real.pi * ε) ^ ((d : ℝ) / 2) *
      ((b * |τ| / (2 * τc * ε) + 1) ^ 2 + (b * ωd * |τ| / ε) ^ 2) ^ ((d : ℝ) / 4) ≠ 0 :=
    fun τ ↦ mul_ne_zero (Real.rpow_pos_of_pos (by positivity) _).ne'
      (Real.rpow_pos_of_pos (hbase_pos τ) _).ne'
  refine (Continuous.div (by fun_prop) hden_cont hden_ne).mul ?_
  have hangle : Continuous fun τ : ℝ ↦ ωd * |τ| - (d : ℝ) * ldhoQuadPhi τc ωd b ε τ / 2 :=
    (continuous_const.mul continuous_abs).sub ((continuous_const.mul hphi).div_const 2)
  exact (Real.continuous_cos.comp hangle).add
    ((Real.continuous_sin.comp hangle).div_const (2 * ωd * τc))

/-- Replacing spatial lag `r` by `r - τ • v` with `v ≠ 0` breaks full symmetry of the
underdamped quadratic-dispersion LDHO kernel (`Section VI`). -/
theorem not_isFullySymmetric_advectedLdhoQuadUnder {d : ℕ} {c₀ τc ωd b ε : ℝ}
    (hc₀ : 0 < c₀) (hτc : 0 < τc) (hωd : 0 < ωd) (hb : 0 ≤ b) (hε : 0 < ε)
    {v : EuclideanSpace ℝ (Fin d)} (hv : v ≠ 0) :
    ¬ IsFullySymmetric d (advectedLdhoQuadUnder d c₀ τc ωd b ε v) := by
  intro hsymm
  rw [isFullySymmetric_iff] at hsymm
  have h0_pos : 0 < ldhoQuadUnder d c₀ τc ωd b ε 0 0 := by
    have hm := ldhoQuadUnder_spatialMarginal d c₀ τc ωd b hε 0
    rw [spatialMarginal_apply] at hm; rw [hm]; positivity
  have hcont := continuous_ldhoQuadUnder_zero d c₀ hτc hωd hb hε
  have hev : ∀ᶠ τ in 𝓝[>] (0 : ℝ), 0 < ldhoQuadUnder d c₀ τc ωd b ε 0 τ :=
    (hcont.continuousAt.eventually (lt_mem_nhds h0_pos)).filter_mono nhdsWithin_le_nhds
  obtain ⟨τ, hCτ_pos, hτ_pos⟩ := (hev.and self_mem_nhdsWithin).exists
  have hstep (n : ℕ) :
      ldhoQuadUnder d c₀ τc ωd b ε (2 * ((n + 1 : ℕ) : ℝ) * (τ * ‖v‖)) τ =
        ldhoQuadUnder d c₀ τc ωd b ε (2 * (n : ℝ) * (τ * ‖v‖)) τ := by
    let rₙ : EuclideanSpace ℝ (Fin d) := (2 * (n : ℝ) + 1) • (τ • v)
    have hr1 : ‖rₙ - τ • v‖ = 2 * (n : ℝ) * (τ * ‖v‖) := by
      have hvec : rₙ - τ • v = (2 * (n : ℝ)) • (τ • v) := by
        dsimp [rₙ]; rw [add_smul, one_smul, add_sub_cancel_right]
      rw [hvec, norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
        Real.norm_of_nonneg hτ_pos.le, mul_assoc]
    have hr2 : ‖rₙ - (-τ) • v‖ = 2 * ((n + 1 : ℕ) : ℝ) * (τ * ‖v‖) := by
      have hvec : rₙ - (-τ) • v = (2 * ((n + 1 : ℕ) : ℝ)) • (τ • v) := by
        dsimp [rₙ]; rw [neg_smul, sub_neg_eq_add, Nat.cast_add, Nat.cast_one]
        calc (2 * (n : ℝ) + 1) • (τ • v) + τ • v
            = (2 * (n : ℝ) + 1) • (τ • v) + (1 : ℝ) • (τ • v) := by rw [one_smul]
          _ = (2 * ((n : ℝ) + 1)) • (τ • v) := by rw [← add_smul]; congr 1; ring
      rw [hvec, norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
        Real.norm_of_nonneg hτ_pos.le, mul_assoc]
    have hev_eq := (hsymm rₙ τ).1
    simp only [advectedLdhoQuadUnder_apply, hr1, hr2] at hev_eq
    have hev_τ : ldhoQuadUnder d c₀ τc ωd b ε (2 * ((n + 1 : ℕ) : ℝ) * (τ * ‖v‖)) (-τ) =
        ldhoQuadUnder d c₀ τc ωd b ε (2 * ((n + 1 : ℕ) : ℝ) * (τ * ‖v‖)) τ := by
      simp [ldhoQuadUnder_def, ldhoQuadGre_def, ldhoQuadGim_def, ldhoQuadLambdaSq_def,
        ldhoQuadKappaSq_def, ldhoQuadPhi_def]
    linarith [hev_eq, hev_τ]
  have hconst (n : ℕ) :
      ldhoQuadUnder d c₀ τc ωd b ε (2 * (n : ℝ) * (τ * ‖v‖)) τ =
        ldhoQuadUnder d c₀ τc ωd b ε 0 τ := by
    induction n with
    | zero => simp
    | succ n ih => exact (hstep n).trans ih
  have hlim_zero :
      Tendsto (fun n : ℕ ↦ ldhoQuadUnder d c₀ τc ωd b ε (2 * (n : ℝ) * (τ * ‖v‖)) τ)
        atTop (𝓝 0) := by
    refine (tendsto_ldhoQuadUnder_spatial_atTop d c₀ hτc hωd hb hε τ).comp ?_
    have hpos : 0 < 2 * (τ * ‖v‖) := mul_pos two_pos (mul_pos hτ_pos (norm_pos_iff.mpr hv))
    exact ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const hpos).congr fun n ↦ by ring
  have hlim_const :
      Tendsto (fun n : ℕ ↦ ldhoQuadUnder d c₀ τc ωd b ε (2 * (n : ℝ) * (τ * ‖v‖)) τ)
        atTop (𝓝 (ldhoQuadUnder d c₀ τc ωd b ε 0 τ)) :=
    tendsto_const_nhds.congr fun n ↦ (hconst n).symm
  exact hCτ_pos.ne' (tendsto_nhds_unique hlim_const hlim_zero)

/-- Failure of Taylor's frozen-field invariance (`Section VI`): for every nonzero temporal lag
`τ ≠ 0`, `C_adv(τ • v, τ) < C_adv(0, 0)` (in fact `|C_adv(τ • v, τ)| < C_adv(0, 0)`), proved
directly from strict positive definiteness of `ldhoQuadUnder`. -/
theorem advectedLdhoQuadUnder_taylor_frozen_field_lt {d : ℕ} {c₀ τc ωd b ε : ℝ}
    (hc₀ : 0 < c₀) (hτc : 0 < τc) (hωd : 0 < ωd) (hb : 0 ≤ b) (hε : 0 < ε)
    (v : EuclideanSpace ℝ (Fin d)) {τ : ℝ} (hτ : τ ≠ 0) :
    |advectedLdhoQuadUnder d c₀ τc ωd b ε v (τ • v) τ| <
      advectedLdhoQuadUnder d c₀ τc ωd b ε v 0 0 := by
  have hpd := isPosDefinite_iff.mp (isPosDefinite_ldhoQuadUnder (d := d) hc₀ hτc hωd hb hε)
  let x : Fin 2 → EuclideanSpace ℝ (Fin d) × ℝ := ![0, (0, τ)]
  have hx : Function.Injective x := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [x, Prod.ext_iff, hτ, hτ.symm] at hij ⊢
  have heven_τ : ldhoQuadUnder d c₀ τc ωd b ε 0 (-τ) = ldhoQuadUnder d c₀ τc ωd b ε 0 τ := by
    simpa only [neg_zero] using ldhoQuadUnder_even d c₀ τc ωd b ε 0 τ
  have hpos_of_w (w : Fin 2 → ℝ) (hw : w ≠ 0) :
      0 < ∑ i : Fin 2, ∑ j : Fin 2, w i *
        spatiotemporalLagKernel d (fun r t ↦ ldhoQuadUnder d c₀ τc ωd b ε ‖r‖ t) (x i) (x j) *
        w j :=
    hpd 2 x hx w hw
  have h1 := hpos_of_w ![1, -1] fun h ↦ by simpa using congrFun h 0
  have h2 := hpos_of_w ![1, 1] fun h ↦ by simpa using congrFun h 0
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, x,
    spatiotemporalLagKernel_apply, Prod.fst_zero, Prod.snd_zero, sub_self, sub_zero,
    norm_zero, zero_sub, heven_τ] at h1 h2
  have hlt : ldhoQuadUnder d c₀ τc ωd b ε 0 τ < ldhoQuadUnder d c₀ τc ωd b ε 0 0 := by linarith
  have hgt : -ldhoQuadUnder d c₀ τc ωd b ε 0 0 < ldhoQuadUnder d c₀ τc ωd b ε 0 τ := by linarith
  rw [advectedLdhoQuadUnder_apply, advectedLdhoQuadUnder_apply, sub_self, norm_zero, zero_smul,
    sub_zero, norm_zero]
  exact abs_lt.mpr ⟨hgt, hlt⟩

/-- Strict inequality `C_adv(τ • v, τ) ≠ C_adv(0, 0)` for every `τ ≠ 0`, expressing failure of
Taylor's frozen-field hypothesis on `advectedLdhoQuadUnder`. -/
theorem advectedLdhoQuadUnder_taylor_frozen_field_ne {d : ℕ} {c₀ τc ωd b ε : ℝ}
    (hc₀ : 0 < c₀) (hτc : 0 < τc) (hωd : 0 < ωd) (hb : 0 ≤ b) (hε : 0 < ε)
    (v : EuclideanSpace ℝ (Fin d)) {τ : ℝ} (hτ : τ ≠ 0) :
    advectedLdhoQuadUnder d c₀ τc ωd b ε v (τ • v) τ ≠
      advectedLdhoQuadUnder d c₀ τc ωd b ε v 0 0 := by
  have hlt := advectedLdhoQuadUnder_taylor_frozen_field_lt hc₀ hτc hωd hb hε v hτ
  exact ((abs_lt.mp hlt).2).ne

/-! ### 2. Hole Effect, Adler Bound, Schoenberg, and Gneiting Families -/

/-- **Adler's isotropic lower bound** (`Section VI`, `\cite[p. 34]{Adler81}`): any non-negative
definite radial kernel `r ↦ C ‖r‖` on `ℝ^d` (`d ≥ 1`) satisfies `-(C 0 / d) ≤ C u` for all
`u ≥ 0`. -/
theorem adler_isotropic_bound {d : ℕ} (hd : 1 ≤ d) {C : ℝ → ℝ}
    (hC : IsNonnegDefinite (stationaryLagKernel fun r : EuclideanSpace ℝ (Fin d) ↦ C ‖r‖))
    {u : ℝ} (hu : 0 ≤ u) :
    -(C 0 / (d : ℝ)) ≤ C u := by
  have hpd := (isNonnegDefinite_stationaryLagKernel_iff fun r : EuclideanSpace ℝ (Fin d) ↦ by
    rw [norm_neg]).mp hC
  simpa [finrank_euclideanSpace_fin] using
    hpd.neg_div_finrank_le_of_radial (by simpa [finrank_euclideanSpace_fin] using hd) hu

/-- **Dimension-free Schoenberg nonnegativity** (`Section VI`): if a radial profile `C : ℝ → ℝ`
defines a non-negative definite kernel on `ℝ^d` for every `d ≥ 1`, then `0 ≤ C u` for all
`u ≥ 0`. -/
theorem schoenberg_nonneg_of_forall_dim {C : ℝ → ℝ}
    (hC : ∀ d : ℕ, 1 ≤ d →
      IsNonnegDefinite (stationaryLagKernel fun r : EuclideanSpace ℝ (Fin d) ↦ C ‖r‖))
    {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ C u :=
  TauCeti.IsPositiveDefiniteSub.nonneg_of_forall_dim_radial
    (fun d hd ↦ (isNonnegDefinite_stationaryLagKernel_iff fun r : EuclideanSpace ℝ (Fin d) ↦ by
      rw [norm_neg]).mp (hC d hd)) hu

/-- Nonnegativity of Gneiting's non-separable family: whenever `φ` and `ψ`
are nonnegative on `[0, ∞)`, `0 ≤ gneitingKernel d σ φ ψ r τ` (no hole effect). -/
theorem gneitingKernel_nonneg (d : ℕ) (σ : ℝ) {φ ψ : ℝ → ℝ}
    (hφ : ∀ x : ℝ, 0 ≤ x → 0 ≤ φ x) (hψ : ∀ y : ℝ, 0 ≤ y → 0 ≤ ψ y) (r τ : ℝ) :
    0 ≤ gneitingKernel d σ φ ψ r τ := by
  rw [gneitingKernel_apply]
  have hψ_nn : 0 ≤ ψ (τ ^ 2) := hψ _ (sq_nonneg τ)
  have hφ_nn : 0 ≤ φ (r ^ 2 / ψ (τ ^ 2)) := hφ _ (div_nonneg (sq_nonneg r) hψ_nn)
  positivity

private lemma continuousAt_ldhoQuadUnder_b_zero (d : ℕ) (c₀ τc ωd ε τ : ℝ) (hτc : 0 < τc)
    (_hωd : 0 < ωd) (hε : 0 < ε) :
    ContinuousAt (fun b : ℝ ↦ ldhoQuadUnder d c₀ τc ωd b ε 0 τ) 0 := by
  have heq : (fun b : ℝ ↦ ldhoQuadUnder d c₀ τc ωd b ε 0 τ) = fun b ↦
      c₀ * Real.exp (-|τ| / (2 * τc)) /
        ((4 * Real.pi * ε) ^ ((d : ℝ) / 2) *
          ((b * |τ| / (2 * τc * ε) + 1) ^ 2 + (b * ωd * |τ| / ε) ^ 2) ^ ((d : ℝ) / 4)) *
        (Real.cos (ωd * |τ| - (d : ℝ) * ldhoQuadPhi τc ωd b ε τ / 2) +
          Real.sin (ωd * |τ| - (d : ℝ) * ldhoQuadPhi τc ωd b ε τ / 2) / (2 * ωd * τc)) :=
    funext fun b ↦ by
      simpa only [temporalMarginal_apply] using
        ldhoQuadUnder_temporalMarginal d c₀ τc ωd b hε τ
  rw [heq]
  have hphi : ContinuousAt (fun b : ℝ ↦ ldhoQuadPhi τc ωd b ε τ) 0 := by
    simp only [ldhoQuadPhi_def]
    refine Real.continuous_arctan.continuousAt.comp
      (ContinuousAt.div (by fun_prop) (by fun_prop) ?_)
    simp [hε.ne', hτc.ne']
  have hden_at_0 : (0 * |τ| / (2 * τc * ε) + 1) ^ 2 + (0 * ωd * |τ| / ε) ^ 2 ≠ 0 := by norm_num
  have hpow : ContinuousAt (fun b : ℝ ↦
      ((b * |τ| / (2 * τc * ε) + 1) ^ 2 + (b * ωd * |τ| / ε) ^ 2) ^ ((d : ℝ) / 4)) 0 :=
    (ContinuousAt.rpow_const (by fun_prop) (Or.inl hden_at_0))
  have hden_ne : (4 * Real.pi * ε) ^ ((d : ℝ) / 2) *
      ((0 * |τ| / (2 * τc * ε) + 1) ^ 2 + (0 * ωd * |τ| / ε) ^ 2) ^ ((d : ℝ) / 4) ≠ 0 := by
    rw [zero_mul, zero_div, zero_add, zero_mul, zero_mul, zero_div, one_pow, zero_pow two_ne_zero,
      add_zero, Real.one_rpow, mul_one]
    positivity
  have hpre := ContinuousAt.div
    (continuousAt_const (y := c₀ * Real.exp (-|τ| / (2 * τc))))
    ((continuousAt_const (y := (4 * Real.pi * ε) ^ ((d : ℝ) / 2))).mul hpow) hden_ne
  have hangle : ContinuousAt (fun b : ℝ ↦ ωd * |τ| - (d : ℝ) * ldhoQuadPhi τc ωd b ε τ / 2) 0 :=
    continuousAt_const.sub ((continuousAt_const.mul hphi).div_const 2)
  exact hpre.mul ((Real.continuous_cos.continuousAt.comp hangle).add
    ((Real.continuous_sin.continuousAt.comp hangle).div_const (2 * ωd * τc)))

private lemma exists_ldhoQuadUnder_lt_neg_half (d : ℕ) :
    ∃ (b : ℝ), 0 < b ∧
      ldhoQuadUnder d 1 1 Real.pi b 1 0 1 <
        -(1 / 2) * ldhoQuadUnder d 1 1 Real.pi b 1 0 0 := by
  have hcont := continuousAt_ldhoQuadUnder_b_zero d 1 1 Real.pi 1 1 one_pos Real.pi_pos one_pos
  have h0_val : ldhoQuadUnder d 1 1 Real.pi 0 1 0 1 =
      -Real.exp (-1 / 2) / (4 * Real.pi) ^ ((d : ℝ) / 2) := by
    rw [ldhoQuadUnder_b_zero d 1 1 Real.pi one_pos 0 1]
    simp only [abs_one, one_mul, mul_one, Real.cos_pi, Real.sin_pi, zero_div, add_zero, zero_pow
      two_ne_zero, neg_zero, Real.exp_zero]
    ring
  have hC00 (b : ℝ) : ldhoQuadUnder d 1 1 Real.pi b 1 0 0 = 1 / (4 * Real.pi) ^ ((d : ℝ) / 2) := by
    simpa [spatialMarginal_apply] using ldhoQuadUnder_spatialMarginal d 1 1 Real.pi b one_pos 0
  have hexp_half : (1 / 2 : ℝ) < Real.exp (-1 / 2) := by
    linarith [Real.add_one_lt_exp (x := (-1 / 2 : ℝ)) (by norm_num)]
  have hlt0 : ldhoQuadUnder d 1 1 Real.pi 0 1 0 1 <
      -(1 / 2) * (1 / (4 * Real.pi) ^ ((d : ℝ) / 2)) := by
    rw [h0_val]
    have hpow_pos : 0 < (4 * Real.pi) ^ ((d : ℝ) / 2) := by positivity
    rw [show -(1 / 2) * (1 / (4 * Real.pi) ^ ((d : ℝ) / 2)) =
        -(1 / 2) / (4 * Real.pi) ^ ((d : ℝ) / 2) by ring]
    exact div_lt_div_of_pos_right (by linarith) hpow_pos
  have hev : ∀ᶠ b in 𝓝[>] (0 : ℝ),
      ldhoQuadUnder d 1 1 Real.pi b 1 0 1 <
        -(1 / 2) * (1 / (4 * Real.pi) ^ ((d : ℝ) / 2)) :=
    (hcont.eventually (gt_mem_nhds hlt0)).filter_mono nhdsWithin_le_nhds
  obtain ⟨b, hb_lt, hb_pos⟩ := (hev.and self_mem_nhdsWithin).exists
  exact ⟨b, hb_pos, hC00 b ▸ hb_lt⟩

/-- **Underdamped LDHO hole effect** (`Section VI`): in every spatial dimension `d`, there exist
strictly positive hyperparameters (`b > 0`) and temporal lag `τ > 0` with `ldhoQuadUnder < 0`. -/
theorem exists_ldhoQuadUnder_hole_effect_lt_zero (d : ℕ) :
    ∃ c₀ τc ωd b ε τ : ℝ, 0 < c₀ ∧ 0 < τc ∧ 0 < ωd ∧ 0 < b ∧ 0 < ε ∧ 0 < τ ∧
      ldhoQuadUnder d c₀ τc ωd b ε 0 τ < 0 := by
  obtain ⟨b, hb_pos, hlt⟩ := exists_ldhoQuadUnder_lt_neg_half d
  have h00 : 0 < ldhoQuadUnder d 1 1 Real.pi b 1 0 0 := by
    have hm := ldhoQuadUnder_spatialMarginal d 1 1 Real.pi b one_pos 0
    rw [spatialMarginal_apply] at hm; rw [hm]; positivity
  exact ⟨1, 1, Real.pi, b, 1, 1, one_pos, one_pos, Real.pi_pos, hb_pos, one_pos, one_pos,
    by linarith⟩

/-- **Violation of Adler's isotropic bound** (`Section VI`): for every `d ≥ 2`, there exist valid
strictly positive underdamped LDHO hyperparameters (`b > 0`) and `τ > 0` where
`C(0, τ) < -(C(0, 0) / d)`. -/
theorem exists_ldhoQuadUnder_violates_adler_bound {d : ℕ} (hd : 2 ≤ d) :
    ∃ c₀ τc ωd b ε τ : ℝ, 0 < c₀ ∧ 0 < τc ∧ 0 < ωd ∧ 0 < b ∧ 0 < ε ∧ 0 < τ ∧
      ldhoQuadUnder d c₀ τc ωd b ε 0 τ < -(ldhoQuadUnder d c₀ τc ωd b ε 0 0 / (d : ℝ)) := by
  obtain ⟨b, hb_pos, hlt⟩ := exists_ldhoQuadUnder_lt_neg_half d
  have hd_le : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have h00 : 0 < ldhoQuadUnder d 1 1 Real.pi b 1 0 0 := by
    have hm := ldhoQuadUnder_spatialMarginal d 1 1 Real.pi b one_pos 0
    rw [spatialMarginal_apply] at hm; rw [hm]; positivity
  have hcmp : -(1 / 2) * ldhoQuadUnder d 1 1 Real.pi b 1 0 0 ≤
      -(ldhoQuadUnder d 1 1 Real.pi b 1 0 0 / (d : ℝ)) := by
    rw [neg_mul, neg_le_neg_iff, one_div_mul_eq_div]
    exact div_le_div_of_nonneg_left h00.le (by positivity) hd_le
  exact ⟨1, 1, Real.pi, b, 1, 1, one_pos, one_pos, Real.pi_pos, hb_pos, one_pos, one_pos,
    lt_of_lt_of_le hlt hcmp⟩

/-- **Figure 3 deep hole effect**: at `d = 2`,
`ω̃_d = 3 π / 2`, `τ̃_c = 3`, `b = 2 / 5`, `ε = 3`, evaluating `ldhoQuadUnder` at `r = 0, τ = 2 / 3`
yields `C(0, 2 / 3) < -(3 / 4) * C(0, 0)` (in particular `< -(1 / 2) * C(0, 0)`, violating the
2D isotropic Adler bound; Figure 3 notes the paper formula's negative peak `-0.7853` near
`τ = 0.7538`). -/
theorem ldhoQuadUnder_fig3_deep_hole {c₀ : ℝ} (hc₀ : 0 < c₀) :
    ldhoQuadUnder 2 c₀ 3 (3 * Real.pi / 2) (2 / 5) 3 0 (2 / 3) <
      -(3 / 4) * ldhoQuadUnder 2 c₀ 3 (3 * Real.pi / 2) (2 / 5) 3 0 0 := by
  have hm := ldhoQuadUnder_temporalMarginal 2 c₀ 3 (3 * Real.pi / 2) (2 / 5) (ε := 3)
    (by positivity) (2 / 3)
  rw [temporalMarginal_apply] at hm
  have h00 : ldhoQuadUnder 2 c₀ 3 (3 * Real.pi / 2) (2 / 5) 3 0 0 = c₀ / (12 * Real.pi) := by
    have hs := ldhoQuadUnder_spatialMarginal 2 c₀ 3 (3 * Real.pi / 2) (2 / 5) (ε := 3)
      (by positivity) 0
    rw [spatialMarginal_apply] at hs
    rw [hs]
    norm_num [Nat.cast_ofNat]
    ring
  let x : ℝ := 18 * Real.pi / 137
  have hx_pos : 0 < x := by dsimp [x]; positivity
  have hphi : ldhoQuadPhi 3 (3 * Real.pi / 2) (2 / 5) 3 (2 / 3) = -Real.arctan x := by
    rw [ldhoQuadPhi_def, ← Real.arctan_neg]; congr 1
    rw [abs_of_pos (by positivity : (0 : ℝ) < 2 / 3)]; dsimp [x]; ring
  have harg : (3 * Real.pi / 2) * |(2 / 3 : ℝ)| -
      (2 : ℝ) * ldhoQuadPhi 3 (3 * Real.pi / 2) (2 / 5) 3 (2 / 3) / 2 =
      Real.arctan x + Real.pi := by
    rw [hphi, abs_of_pos (by positivity : (0 : ℝ) < 2 / 3)]; ring
  have hsqrt_pos : 0 < √(1 + x ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have htrig : Real.cos (Real.arctan x + Real.pi) +
      Real.sin (Real.arctan x + Real.pi) / (2 * (3 * Real.pi / 2) * 3) =
      -(139 / 137) / √(1 + x ^ 2) := by
    rw [Real.cos_add_pi, Real.sin_add_pi, Real.cos_arctan, Real.sin_arctan]
    have hx_div : x / (2 * (3 * Real.pi / 2) * 3) = 2 / 137 := by
      dsimp [x]; field_simp [Real.pi_ne_zero]; ring
    rw [show -(x / √(1 + x ^ 2)) / (2 * (3 * Real.pi / 2) * 3) =
        -(x / (2 * (3 * Real.pi / 2) * 3)) / √(1 + x ^ 2) by ring, hx_div]
    ring
  have hden_eq : ((2 / 5 * |(2 / 3 : ℝ)| / (2 * 3 * 3) + 1) ^ 2 +
      (2 / 5 * (3 * Real.pi / 2) * |(2 / 3 : ℝ)| / 3) ^ 2) ^ ((2 : ℝ) / 4) =
      (137 / 135) * √(1 + x ^ 2) := by
    rw [abs_of_pos (by positivity : (0 : ℝ) < 2 / 3), show ((2 : ℝ) / 4) = 1 / 2 by norm_num,
      ← Real.sqrt_eq_rpow]
    have hsq : (2 / 5 * (2 / 3) / (2 * 3 * 3) + 1) ^ 2 +
        (2 / 5 * (3 * Real.pi / 2) * (2 / 3) / 3) ^ 2 = (137 / 135) ^ 2 * (1 + x ^ 2) := by
      dsimp [x]; ring
    rw [hsq, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  have hexp_eq : Real.exp (-|(2 / 3 : ℝ)| / (2 * 3)) = Real.exp (-1 / 9) := by
    rw [abs_of_pos (by positivity : (0 : ℝ) < 2 / 3)]; ring_nf
  have hpi_eq : (4 * Real.pi * 3) ^ ((2 : ℝ) / 2) = 12 * Real.pi := by norm_num; ring
  have hm_exact : ldhoQuadUnder 2 c₀ 3 (3 * Real.pi / 2) (2 / 5) 3 0 (2 / 3) =
      -(c₀ / (12 * Real.pi)) * Real.exp (-1 / 9) * (18765 / (137 ^ 2 * (1 + x ^ 2))) := by
    rw [hm, Nat.cast_ofNat, harg, htrig, hden_eq, hexp_eq, hpi_eq]
    have hss : √(1 + x ^ 2) * √(1 + x ^ 2) = 1 + x ^ 2 := Real.mul_self_sqrt (by positivity)
    calc c₀ * Real.exp (-1 / 9) / (12 * Real.pi * (137 / 135 * √(1 + x ^ 2))) *
          (-(139 / 137) / √(1 + x ^ 2))
        = -(c₀ / (12 * Real.pi)) * Real.exp (-1 / 9) *
            ((135 * 139) / (137 ^ 2 * (√(1 + x ^ 2) * √(1 + x ^ 2)))) := by ring
      _ = -(c₀ / (12 * Real.pi)) * Real.exp (-1 / 9) * (18765 / (137 ^ 2 * (1 + x ^ 2))) := by
          rw [hss]; norm_num
  rw [hm_exact, h00]
  have hexp_gt : (8 / 9 : ℝ) < Real.exp (-1 / 9) := by
    linarith [Real.add_one_lt_exp (x := (-1 / 9 : ℝ)) (by norm_num)]
  have hdenom_lt : 137 ^ 2 * (1 + x ^ 2) < 22000 := by
    have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
    have hx_lt : x < 18 * 3.15 / 137 := by
      dsimp [x]; exact div_lt_div_of_pos_right (by linarith) (by positivity)
    have hx2_lt : x ^ 2 < (18 * 3.15 / 137) ^ 2 :=
      pow_lt_pow_left₀ hx_lt hx_pos.le (by norm_num)
    nlinarith [show (137 : ℝ) ^ 2 * (1 + (18 * 3.15 / 137) ^ 2) < 22000 by norm_num]
  have hfrac_gt : (3 / 4 : ℝ) < (8 / 9) * (18765 / (137 ^ 2 * (1 + x ^ 2))) := by
    have hpos_d : 0 < 137 ^ 2 * (1 + x ^ 2) := by positivity
    have h1 : (27 : ℝ) / 32 * (137 ^ 2 * (1 + x ^ 2)) < 18765 := by nlinarith
    have h2 : (27 : ℝ) / 32 < 18765 / (137 ^ 2 * (1 + x ^ 2)) := (lt_div_iff₀ hpos_d).mpr h1
    linarith
  have hprod_gt : (3 / 4 : ℝ) < Real.exp (-1 / 9) * (18765 / (137 ^ 2 * (1 + x ^ 2))) := by
    have hfrac_pos : 0 < 18765 / (137 ^ 2 * (1 + x ^ 2)) := by positivity
    nlinarith [mul_lt_mul_of_pos_right hexp_gt hfrac_pos]
  have hpre_pos : 0 < c₀ / (12 * Real.pi) := by positivity
  nlinarith

/-- **Linear-dispersion underdamped hole effect**: in every spatial dimension `d`, there exist
strictly positive parameters (`ξ > 0`) and `τ > 0` where `ldhoLinUnder < 0`. -/
theorem exists_ldhoLinUnder_neg (d : ℕ) :
    ∃ c₀ τc ωd ξ ε τ : ℝ, 0 < c₀ ∧ 0 < τc ∧ 0 < ωd ∧ 0 < ξ ∧ 0 < ε ∧ 0 < τ ∧
      ldhoLinUnder d c₀ τc ωd ξ ε 0 τ < 0 := by
  let g : ℝ → ℝ := fun ξ ↦ ldhoLinUnder d 1 1 Real.pi ξ 1 0 1
  have hcont_g : ContinuousAt g 0 := by
    have heq : g = fun ξ ↦ 1 * Real.exp (-1 / (2 * 1)) * ldhoLinG0 d 1 Real.pi ξ 1 0 1 *
        (Real.cos (Real.pi * 1 + ((d : ℝ) + 1) * ldhoLinGamma 1 Real.pi ξ 1 0 1 / 2 -
            ldhoLinPhi 1 Real.pi ξ 1 1) +
          Real.sin (Real.pi * 1 + ((d : ℝ) + 1) * ldhoLinGamma 1 Real.pi ξ 1 0 1 / 2 -
            ldhoLinPhi 1 Real.pi ξ 1 1) / (2 * Real.pi * 1)) := by
      ext ξ; simp [g, ldhoLinUnder_def]
    rw [heq]
    have haRe_cont : ContinuousAt (fun ξ : ℝ ↦ ldhoLinARe 1 ξ 1 1) 0 := by
      simp only [ldhoLinARe_def]; fun_prop
    have haIm_cont : ContinuousAt (fun ξ : ℝ ↦ ldhoLinAIm Real.pi ξ 1) 0 := by
      simp only [ldhoLinAIm_def]; fun_prop
    have hphi_cont : ContinuousAt (fun ξ : ℝ ↦ ldhoLinPhi 1 Real.pi ξ 1 1) 0 := by
      simp only [ldhoLinPhi_def]
      refine Real.continuous_arctan.continuousAt.comp (haIm_cont.div haRe_cont ?_)
      simp [ldhoLinARe_def]
    have hz0 : (((ldhoLinARe 1 0 1 1 : ℂ) +
        Complex.I * (ldhoLinAIm Real.pi 0 1 : ℂ)) ^ 2 + (0 : ℂ) ^ 2) ∈ Complex.slitPlane := by
      simp [ldhoLinARe_def, ldhoLinAIm_def]
    have hgam_cont : ContinuousAt (fun ξ : ℝ ↦ ldhoLinGamma 1 Real.pi ξ 1 0 1) 0 := by
      simp only [ldhoLinGamma_def]
      have hc1 : ContinuousAt (fun ξ : ℝ ↦ (ldhoLinARe 1 ξ 1 1 : ℂ)) 0 :=
        Complex.continuous_ofReal.continuousAt.comp haRe_cont
      have hc2 : ContinuousAt (fun ξ : ℝ ↦ (ldhoLinAIm Real.pi ξ 1 : ℂ)) 0 :=
        Complex.continuous_ofReal.continuousAt.comp haIm_cont
      have harg_cont : ContinuousAt (fun ξ : ℝ ↦
          ((ldhoLinARe 1 ξ 1 1 : ℂ) + Complex.I * (ldhoLinAIm Real.pi ξ 1 : ℂ)) ^ 2 +
            (0 : ℂ) ^ 2) 0 :=
        ((hc1.add (continuousAt_const.mul hc2)).pow 2).add continuousAt_const
      exact ContinuousAt.comp (g := Complex.arg)
        (f := fun ξ : ℝ ↦
          ((ldhoLinARe 1 ξ 1 1 : ℂ) + Complex.I * (ldhoLinAIm Real.pi ξ 1 : ℂ)) ^ 2 +
            (0 : ℂ) ^ 2)
        (Complex.continuousAt_arg hz0) harg_cont
    have hg0_cont : ContinuousAt (fun ξ : ℝ ↦ ldhoLinG0 d 1 Real.pi ξ 1 0 1) 0 := by
      simp only [ldhoLinG0_def]
      have hsq : ContinuousAt (fun ξ : ℝ ↦
          ldhoLinARe 1 ξ 1 1 ^ 2 + ldhoLinAIm Real.pi ξ 1 ^ 2) 0 :=
        (haRe_cont.pow 2).add (haIm_cont.pow 2)
      have hnum : ContinuousAt (fun ξ : ℝ ↦
          (Real.Gamma (((d : ℝ) + 1) / 2) / Real.pi ^ (((d : ℝ) + 1) / 2)) *
            √(ldhoLinARe 1 ξ 1 1 ^ 2 + ldhoLinAIm Real.pi ξ 1 ^ 2)) 0 :=
        continuousAt_const.mul (hsq.sqrt)
      have hden : ContinuousAt (fun ξ : ℝ ↦
          ((ldhoLinARe 1 ξ 1 1 ^ 2 + ldhoLinAIm Real.pi ξ 1 ^ 2 + 0 ^ 2) ^ 2 -
            4 * ldhoLinAIm Real.pi ξ 1 ^ 2 * 0 ^ 2) ^ (((d : ℝ) + 1) / 4)) 0 :=
        (((hsq.add continuousAt_const).pow 2).sub
          ((continuousAt_const.mul (haIm_cont.pow 2)).mul continuousAt_const)).rpow_const
            (Or.inl (by simp [ldhoLinARe_def, ldhoLinAIm_def]))
      exact hnum.div hden (by simp [ldhoLinARe_def, ldhoLinAIm_def])
    have hphase_cont : ContinuousAt (fun ξ : ℝ ↦
        Real.pi * 1 + ((d : ℝ) + 1) * ldhoLinGamma 1 Real.pi ξ 1 0 1 / 2 -
          ldhoLinPhi 1 Real.pi ξ 1 1) 0 :=
      (continuousAt_const.add ((continuousAt_const.mul hgam_cont).div_const 2)).sub hphi_cont
    exact ((continuousAt_const.mul hg0_cont).mul
      ((Real.continuous_cos.continuousAt.comp hphase_cont).add
        ((Real.continuous_sin.continuousAt.comp hphase_cont).div_const _)))
  have hg0_lt : g 0 < 0 := by
    have h0 : g 0 = -Real.exp (-1 / 2) *
        (Real.Gamma (((d : ℝ) + 1) / 2) / Real.pi ^ (((d : ℝ) + 1) / 2)) := by
      simp [g, ldhoLinUnder_def, ldhoLinG0_def, ldhoLinGamma_def, ldhoLinPhi_def,
        ldhoLinARe_def, ldhoLinAIm_def]
    rw [h0]
    have hgam : 0 < Real.Gamma (((d : ℝ) + 1) / 2) := Real.Gamma_pos_of_pos (by positivity)
    have hpow : 0 < Real.pi ^ (((d : ℝ) + 1) / 2) := by positivity
    have hexp : 0 < Real.exp (-1 / 2) := Real.exp_pos _
    nlinarith [div_pos hgam hpow]
  have hev : ∀ᶠ ξ in 𝓝[>] (0 : ℝ), g ξ < 0 :=
    (hcont_g.eventually (gt_mem_nhds hg0_lt)).filter_mono nhdsWithin_le_nhds
  obtain ⟨ξ, hξ_lt, hξ_pos⟩ := (hev.and self_mem_nhdsWithin).exists
  exact ⟨1, 1, Real.pi, ξ, 1, 1, one_pos, one_pos, Real.pi_pos, hξ_pos, one_pos, one_pos, hξ_lt⟩

/-! ### 3. Periodicity and Linear-Dispersion Asymptotic Decay -/

/-- MacKay's periodic covariance kernel
`C(t, t') = σ² exp(-a sin²(π (t - t') / T))` (Section VI). -/
def mackayPeriodicKernel (σ a T t t' : ℝ) : ℝ :=
  σ ^ 2 * Real.exp (-a * Real.sin (Real.pi * (t - t') / T) ^ 2)

theorem mackayPeriodicKernel_def (σ a T : ℝ) :
    mackayPeriodicKernel σ a T =
      fun t t' ↦ σ ^ 2 * Real.exp (-a * Real.sin (Real.pi * (t - t') / T) ^ 2) := by rfl

@[simp]
theorem mackayPeriodicKernel_apply (σ a T t t' : ℝ) :
    mackayPeriodicKernel σ a T t t' =
      σ ^ 2 * Real.exp (-a * Real.sin (Real.pi * (t - t') / T) ^ 2) := by rfl

/-- Nonnegativity of `mackayPeriodicKernel` everywhere (`Section VI`). -/
theorem mackayPeriodicKernel_nonneg (σ a T t t' : ℝ) :
    0 ≤ mackayPeriodicKernel σ a T t t' := by
  rw [mackayPeriodicKernel_apply]; positivity

/-- `T`-periodicity of `mackayPeriodicKernel` whenever `T ≠ 0`. -/
theorem mackayPeriodicKernel_periodic (σ a : ℝ) {T : ℝ} (hT : T ≠ 0) (t t' : ℝ) :
    mackayPeriodicKernel σ a T (t + T) t' = mackayPeriodicKernel σ a T t t' := by
  rw [mackayPeriodicKernel_apply, mackayPeriodicKernel_apply,
    show Real.pi * (t + T - t') / T = Real.pi * (t - t') / T + Real.pi by
      field_simp [hT]; ring,
    Real.sin_add_pi, neg_sq]

/-- Combining `tendsto_ldhoQuadUnder_atTop` and `ldhoQuadVLRT_b_zero`: at `b = 0`, as `τ_c → ∞`
the underdamped LDHO kernel converges to an undamped temporally periodic kernel
`c₀ cos(ω₀ |τ|) exp(-r² / (4 ε)) / (4 π ε)^{d/2}` (`Section VI`). -/
theorem ldhoQuadUnder_tendsto_periodic_atTop (d : ℕ) (c₀ : ℝ) {ω₀ ε : ℝ} (hω₀ : 0 < ω₀)
    (hε : 0 < ε) (r τ : ℝ) :
    Tendsto (fun τc : ℝ ↦ ldhoQuadUnder d c₀ τc (ldhoOmegaD ω₀ τc) 0 ε r τ) atTop
      (𝓝 ((c₀ * Real.cos (ω₀ * |τ|)) *
        (Real.exp (-r ^ 2 / (4 * ε)) / (4 * Real.pi * ε) ^ ((d : ℝ) / 2)))) :=
  (ldhoQuadVLRT_b_zero d c₀ ω₀ hε r τ) ▸
    tendsto_ldhoQuadUnder_atTop d c₀ hω₀ le_rfl hε r τ

/-- Periodicity of `ldhoQuadVLRT` with period `2 π / ω₀` in `τ` when `b = 0` (`ω₀ > 0`). -/
theorem ldhoQuadVLRT_b_zero_periodic (d : ℕ) (c₀ : ℝ) {ω₀ ε : ℝ} (hω₀ : 0 < ω₀) (hε : 0 < ε)
    (r τ : ℝ) :
    ldhoQuadVLRT d c₀ ω₀ 0 ε r (τ + 2 * Real.pi / ω₀) = ldhoQuadVLRT d c₀ ω₀ 0 ε r τ := by
  have habs (t : ℝ) : Real.cos (ω₀ * |t|) = Real.cos (ω₀ * t) := by
    calc Real.cos (ω₀ * |t|) = Real.cos |ω₀ * t| := by
          congr 1; rw [abs_mul, abs_of_pos hω₀]
      _ = Real.cos (ω₀ * t) := Real.cos_abs _
  rw [ldhoQuadVLRT_b_zero d c₀ ω₀ hε, ldhoQuadVLRT_b_zero d c₀ ω₀ hε, habs, habs,
    show ω₀ * (τ + 2 * Real.pi / ω₀) = ω₀ * τ + 2 * Real.pi by field_simp [hω₀.ne'],
    Real.cos_add_two_pi]

/-- Algebraic `O(r^{-(d+1)})` asymptotic decay of the overdamped linear-dispersion spatial
marginal covariance (`Section VII.A`). -/
theorem isBigO_spatialMarginal_ldhoLinOver (d : ℕ) (c₀ : ℝ) {ω₀ τc : ℝ} (hω₀ : 0 < ω₀)
    (hτc : 0 < τc) (h : ω₀ * τc < 1 / 2) (ξ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    (fun r : ℝ ↦ r ^ (d + 1) *
      spatialMarginal (ldhoLinOver d c₀ τc (ldhoOmegaD ω₀ τc) ξ ε) r) =O[atTop] (1 : ℝ → ℝ) := by
  have heq : (fun r : ℝ ↦ r ^ (d + 1) *
      spatialMarginal (ldhoLinOver d c₀ τc (ldhoOmegaD ω₀ τc) ξ ε) r) =
      fun r : ℝ ↦ r ^ (d + 1) *
        spatialMarginal (ldhoLinUnder d c₀ τc (ldhoOmegaD ω₀ τc) ξ ε) r := by
    ext r
    rw [ldhoLinOver_spatialMarginal d c₀ hω₀ hτc h ξ ε r,
      ldhoLinUnder_spatialMarginal d c₀ τc (ldhoOmegaD ω₀ τc) ξ hε r]
  exact heq ▸ isBigO_spatialMarginal_ldhoLinUnder d c₀ τc (ldhoOmegaD ω₀ τc) ξ hε

/-- Algebraic `O(r^{-(d+1)})` asymptotic decay of the critically damped linear-dispersion spatial
marginal covariance (`Section VII.A`). -/
theorem isBigO_spatialMarginal_ldhoLinCrit (d : ℕ) (c₀ τc ξ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    (fun r : ℝ ↦ r ^ (d + 1) * spatialMarginal (ldhoLinCrit d c₀ τc ξ ε) r) =O[atTop]
      (1 : ℝ → ℝ) := by
  have heq : (fun r : ℝ ↦ r ^ (d + 1) * spatialMarginal (ldhoLinCrit d c₀ τc ξ ε) r) =
      fun r : ℝ ↦ r ^ (d + 1) * spatialMarginal (ldhoLinUnder d c₀ τc 1 ξ ε) r := by
    ext r
    rw [ldhoLinCrit_spatialMarginal d c₀ τc ξ ε r,
      ldhoLinUnder_spatialMarginal d c₀ τc 1 ξ hε r, add_comm (r ^ 2)]
  exact heq ▸ isBigO_spatialMarginal_ldhoLinUnder d c₀ τc 1 ξ hε

/-- Exponential temporal decay bound for the underdamped linear-dispersion marginal covariance
(`Section VII.A` & `Supplement S3`). -/
theorem abs_temporalMarginal_ldhoLinUnder_le (d : ℕ) (c₀ : ℝ) {τc ωd ξ ε : ℝ} (hτc : 0 < τc)
    (hωd : 0 < ωd) (hξ : 0 ≤ ξ) (hε : 0 < ε) (τ : ℝ) :
    |temporalMarginal (ldhoLinUnder d c₀ τc ωd ξ ε) τ| ≤
      (|c₀| * (Real.Gamma (((d : ℝ) + 1) / 2) / Real.pi ^ (((d : ℝ) + 1) / 2)) *
        (ε ^ 2) ^ (-((d : ℝ) / 2)) * (1 + 1 / (2 * ωd * τc))) *
        Real.exp (-|τ| / (2 * τc)) := by
  rw [ldhoLinUnder_temporalMarginal d c₀ τc ωd ξ hτc hξ hε τ, abs_mul, abs_mul, abs_mul,
    abs_mul, abs_of_pos (Real.exp_pos _)]
  set aRe := ldhoLinARe τc ξ ε τ
  set aIm := ldhoLinAIm ωd ξ τ
  have haRe_ge : ε ≤ aRe := by
    dsimp [aRe]; rw [ldhoLinARe_def]; linarith [(by positivity : 0 ≤ ξ * |τ| / (2 * τc))]
  have hsq_ge : ε ^ 2 ≤ aRe ^ 2 + aIm ^ 2 := by
    have : ε ^ 2 ≤ aRe ^ 2 := sq_le_sq' (by linarith) haRe_ge
    linarith [sq_nonneg aIm]
  have hrpow_le : (aRe ^ 2 + aIm ^ 2) ^ (-((d : ℝ) / 2)) ≤ (ε ^ 2) ^ (-((d : ℝ) / 2)) :=
    Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hε) hsq_ge (neg_nonpos.mpr (by positivity))
  have hgam_nn : 0 ≤ Real.Gamma (((d : ℝ) + 1) / 2) / Real.pi ^ (((d : ℝ) + 1) / 2) :=
    div_nonneg (Real.Gamma_pos_of_pos (by positivity)).le (by positivity)
  have hpow_nn : 0 ≤ (aRe ^ 2 + aIm ^ 2) ^ (-((d : ℝ) / 2)) := by positivity
  have htrig : |Real.cos (ωd * |τ| + ((d : ℝ) + 1) * ldhoLinGamma τc ωd ξ ε 0 τ / 2 -
        ldhoLinPhi τc ωd ξ ε τ) +
      Real.sin (ωd * |τ| + ((d : ℝ) + 1) * ldhoLinGamma τc ωd ξ ε 0 τ / 2 -
        ldhoLinPhi τc ωd ξ ε τ) / (2 * ωd * τc)| ≤ 1 + 1 / (2 * ωd * τc) := by
    refine (abs_add_le _ _).trans (add_le_add (Real.abs_cos_le_one _) ?_)
    rw [abs_div, abs_of_pos (by positivity : 0 < 2 * ωd * τc)]
    exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (by positivity)
  rw [abs_of_nonneg hgam_nn, abs_of_nonneg hpow_nn]
  calc |c₀| * Real.exp (-|τ| / (2 * τc)) *
        (Real.Gamma (((d : ℝ) + 1) / 2) / Real.pi ^ (((d : ℝ) + 1) / 2)) *
        (aRe ^ 2 + aIm ^ 2) ^ (-((d : ℝ) / 2)) *
        |Real.cos _ + Real.sin _ / (2 * ωd * τc)|
      ≤ |c₀| * Real.exp (-|τ| / (2 * τc)) *
          (Real.Gamma (((d : ℝ) + 1) / 2) / Real.pi ^ (((d : ℝ) + 1) / 2)) *
          (ε ^ 2) ^ (-((d : ℝ) / 2)) * (1 + 1 / (2 * ωd * τc)) := by gcongr
    _ = _ := by ring

/-- Exponential temporal decay bound for the overdamped linear-dispersion marginal covariance
(`Section VII.A` & `\label{eq:ldho-over-linear-marginal-t}`). -/
theorem abs_temporalMarginal_ldhoLinOver_le (d : ℕ) (c₀ : ℝ) {τc ωd ξ ε : ℝ} (hτc : 0 < τc)
    (hωd : 0 < ωd) (hreg : 2 * τc * ωd < 1) (hξ : 0 ≤ ξ) (hε : 0 < ε) (τ : ℝ) :
    |temporalMarginal (ldhoLinOver d c₀ τc ωd ξ ε) τ| ≤
      (|ldhoLinC0Star d c₀ τc ωd| * 2 / ε ^ d) *
        Real.exp (-ldhoBetaSlow τc ωd * |τ| / (2 * τc)) := by
  have hβs : 0 < ldhoBetaSlow τc ωd := by rw [ldhoBetaSlow_apply]; linarith
  have hβf : 0 < ldhoBetaFast τc ωd := by rw [ldhoBetaFast_apply]; positivity
  rw [ldhoLinOver_temporalMarginal d c₀ τc ωd ξ hτc hξ hε hβs hβf τ]
  set as := ξ * ldhoBetaSlow τc ωd * |τ| / (2 * τc) + ε
  set af := ξ * ldhoBetaFast τc ωd * |τ| / (2 * τc) + ε
  have has_ge : ε ≤ as := by
    dsimp [as]; linarith [(by positivity : 0 ≤ ξ * ldhoBetaSlow τc ωd * |τ| / (2 * τc))]
  have haf_ge : ε ≤ af := by
    dsimp [af]; linarith [(by positivity : 0 ≤ ξ * ldhoBetaFast τc ωd * |τ| / (2 * τc))]
  have hpow_s : ε ^ d ≤ as ^ d := pow_le_pow_left₀ hε.le has_ge d
  have hpow_f : ε ^ d ≤ af ^ d := pow_le_pow_left₀ hε.le haf_ge d
  have hexp_le : Real.exp (-ldhoBetaFast τc ωd * |τ| / (2 * τc)) ≤
      Real.exp (-ldhoBetaSlow τc ωd * |τ| / (2 * τc)) := by
    apply Real.exp_le_exp.mpr
    rw [ldhoBetaFast_apply, ldhoBetaSlow_apply]
    have hnonneg : 0 ≤ 2 * τc * ωd * |τ| / τc := by positivity
    linarith [show -(1 + 2 * τc * ωd) * |τ| / (2 * τc) =
        -(1 - 2 * τc * ωd) * |τ| / (2 * τc) - 2 * τc * ωd * |τ| / τc by
      field_simp [hτc.ne']; ring]
  set Cstar := ldhoLinC0Star d c₀ τc ωd
  have h1 : |Cstar * ldhoBetaFast τc ωd *
      Real.exp (-ldhoBetaSlow τc ωd * |τ| / (2 * τc)) / as ^ d| ≤
      |Cstar| * ldhoBetaFast τc ωd * Real.exp (-ldhoBetaSlow τc ωd * |τ| / (2 * τc)) / ε ^ d := by
    rw [abs_div, abs_mul, abs_mul, abs_of_pos hβf, abs_of_pos (Real.exp_pos _),
      abs_of_pos (pow_pos (lt_of_lt_of_le hε has_ge) d)]
    exact div_le_div_of_nonneg_left (by positivity) (pow_pos hε d) hpow_s
  have h2 : |Cstar * ldhoBetaSlow τc ωd *
      Real.exp (-ldhoBetaFast τc ωd * |τ| / (2 * τc)) / af ^ d| ≤
      |Cstar| * ldhoBetaSlow τc ωd * Real.exp (-ldhoBetaSlow τc ωd * |τ| / (2 * τc)) / ε ^ d := by
    rw [abs_div, abs_mul, abs_mul, abs_of_pos hβs, abs_of_pos (Real.exp_pos _),
      abs_of_pos (pow_pos (lt_of_lt_of_le hε haf_ge) d)]
    calc |Cstar| * ldhoBetaSlow τc ωd * Real.exp (-ldhoBetaFast τc ωd * |τ| / (2 * τc)) / af ^ d
        ≤ |Cstar| * ldhoBetaSlow τc ωd * Real.exp (-ldhoBetaSlow τc ωd * |τ| / (2 * τc)) /
            af ^ d := by gcongr
      _ ≤ |Cstar| * ldhoBetaSlow τc ωd * Real.exp (-ldhoBetaSlow τc ωd * |τ| / (2 * τc)) /
            ε ^ d := div_le_div_of_nonneg_left (by positivity) (pow_pos hε d) hpow_f
  have hsum : ldhoBetaFast τc ωd + ldhoBetaSlow τc ωd = 2 := by
    rw [ldhoBetaFast_apply, ldhoBetaSlow_apply]; ring
  calc |Cstar * ldhoBetaFast τc ωd * Real.exp (-ldhoBetaSlow τc ωd * |τ| / (2 * τc)) / as ^ d -
        Cstar * ldhoBetaSlow τc ωd * Real.exp (-ldhoBetaFast τc ωd * |τ| / (2 * τc)) / af ^ d|
      ≤ |Cstar * ldhoBetaFast τc ωd * Real.exp (-ldhoBetaSlow τc ωd * |τ| / (2 * τc)) / as ^ d| +
        |Cstar * ldhoBetaSlow τc ωd * Real.exp (-ldhoBetaFast τc ωd * |τ| / (2 * τc)) / af ^ d| :=
          abs_sub _ _
    _ ≤ |Cstar| * ldhoBetaFast τc ωd * Real.exp (-ldhoBetaSlow τc ωd * |τ| / (2 * τc)) / ε ^ d +
        |Cstar| * ldhoBetaSlow τc ωd * Real.exp (-ldhoBetaSlow τc ωd * |τ| / (2 * τc)) / ε ^ d :=
          add_le_add h1 h2
    _ = (|Cstar| * (ldhoBetaFast τc ωd + ldhoBetaSlow τc ωd) / ε ^ d) *
          Real.exp (-ldhoBetaSlow τc ωd * |τ| / (2 * τc)) := by ring
    _ = (|Cstar| * 2 / ε ^ d) * Real.exp (-ldhoBetaSlow τc ωd * |τ| / (2 * τc)) := by rw [hsum]

/-- Exponential-polynomial temporal decay bound for the critically damped linear-dispersion
marginal covariance (`Section VII.A` & `\label{eq:ldho-crit-marginal-t-linear}`). -/
theorem abs_temporalMarginal_ldhoLinCrit_le (d : ℕ) (c₀ : ℝ) {τc ξ ε : ℝ} (hτc : 0 < τc)
    (hξ : 0 ≤ ξ) (hε : 0 < ε) (τ : ℝ) :
    |temporalMarginal (ldhoLinCrit d c₀ τc ξ ε) τ| ≤
      (|c₀| * (Real.Gamma (((d : ℝ) + 1) / 2) / Real.pi ^ (((d : ℝ) + 1) / 2)) / ε ^ d) *
        (1 + (d : ℝ) + |τ| / (2 * τc)) * Real.exp (-|τ| / (2 * τc)) := by
  rw [ldhoLinCrit_temporalMarginal d c₀ τc ξ hτc hξ hε τ, abs_mul, abs_mul, abs_div]
  set aRe := ldhoLinARe τc ξ ε τ
  have haRe_pos : 0 < aRe := by dsimp [aRe]; rw [ldhoLinARe_def]; positivity
  have haRe_ge : ε ≤ aRe := by
    dsimp [aRe]; rw [ldhoLinARe_def]; linarith [(by positivity : 0 ≤ ξ * |τ| / (2 * τc))]
  have hfrac_le : ξ * |τ| / (2 * τc) / aRe ≤ 1 :=
    (div_le_one haRe_pos).mpr (by dsimp [aRe]; rw [ldhoLinARe_def]; linarith)
  have hgam_nn : 0 ≤ Real.Gamma (((d : ℝ) + 1) / 2) / Real.pi ^ (((d : ℝ) + 1) / 2) :=
    div_nonneg (Real.Gamma_pos_of_pos (by positivity)).le (by positivity)
  have hbr_nn : 0 ≤ (1 + |τ| / (2 * τc)) + (ξ * |τ| / (2 * τc)) * ((d : ℝ) / aRe) := by positivity
  have hbr_le : (1 + |τ| / (2 * τc)) + (ξ * |τ| / (2 * τc)) * ((d : ℝ) / aRe) ≤
      1 + (d : ℝ) + |τ| / (2 * τc) := by
    have hmul : (ξ * |τ| / (2 * τc)) * ((d : ℝ) / aRe) =
        (ξ * |τ| / (2 * τc) / aRe) * (d : ℝ) := by ring
    nlinarith [show (ξ * |τ| / (2 * τc) / aRe) * (d : ℝ) ≤ 1 * (d : ℝ) from
      mul_le_mul_of_nonneg_right hfrac_le (Nat.cast_nonneg d)]
  have hdiv_le : |c₀| * (Real.Gamma (((d : ℝ) + 1) / 2) / Real.pi ^ (((d : ℝ) + 1) / 2)) /
      aRe ^ d ≤
      |c₀| * (Real.Gamma (((d : ℝ) + 1) / 2) / Real.pi ^ (((d : ℝ) + 1) / 2)) / ε ^ d :=
    div_le_div_of_nonneg_left (by positivity) (pow_pos hε d) (pow_le_pow_left₀ hε.le haRe_ge d)
  rw [abs_mul, abs_of_nonneg hgam_nn, abs_of_pos (pow_pos haRe_pos d),
    abs_of_pos (Real.exp_pos _), abs_of_nonneg hbr_nn]
  calc |c₀| * (Real.Gamma (((d : ℝ) + 1) / 2) / Real.pi ^ (((d : ℝ) + 1) / 2)) / aRe ^ d *
        Real.exp (-|τ| / (2 * τc)) *
        ((1 + |τ| / (2 * τc)) + (ξ * |τ| / (2 * τc)) * ((d : ℝ) / aRe))
      ≤ |c₀| * (Real.Gamma (((d : ℝ) + 1) / 2) / Real.pi ^ (((d : ℝ) + 1) / 2)) / ε ^ d *
          Real.exp (-|τ| / (2 * τc)) * (1 + (d : ℝ) + |τ| / (2 * τc)) := by gcongr
    _ = _ := by ring

/-- Purely exponential asymptotic decay `O(exp(-τ / (4 τ_c)))` of the critically damped
linear-dispersion temporal marginal covariance as `τ → ∞`. -/
theorem isBigO_temporalMarginal_ldhoLinCrit (d : ℕ) (c₀ : ℝ) {τc ξ ε : ℝ} (hτc : 0 < τc)
    (hξ : 0 ≤ ξ) (hε : 0 < ε) :
    (fun τ : ℝ ↦ temporalMarginal (ldhoLinCrit d c₀ τc ξ ε) τ) =O[atTop]
      fun τ : ℝ ↦ Real.exp (-τ / (4 * τc)) := by
  let M : ℝ :=
    (|c₀| * (Real.Gamma (((d : ℝ) + 1) / 2) / Real.pi ^ (((d : ℝ) + 1) / 2)) / ε ^ d) *
      (2 + (d : ℝ))
  refine Asymptotics.IsBigO.of_bound M ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with τ (hτ : 0 ≤ τ)
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hlin : 1 + (d : ℝ) + |τ| / (2 * τc) ≤ (2 + (d : ℝ)) * Real.exp (|τ| / (4 * τc)) := by
    have hexp := Real.add_one_le_exp (|τ| / (4 * τc))
    have hexp_ge : 1 ≤ Real.exp (|τ| / (4 * τc)) := by
      linarith [(by positivity : 0 ≤ |τ| / (4 * τc))]
    nlinarith [show (|τ| / (2 * τc)) = 2 * (|τ| / (4 * τc)) by ring]
  have hexp_split : Real.exp (|τ| / (4 * τc)) * Real.exp (-|τ| / (2 * τc)) =
      Real.exp (-τ / (4 * τc)) := by
    rw [← Real.exp_add, abs_of_nonneg hτ]; congr 1; ring
  have hbd := abs_temporalMarginal_ldhoLinCrit_le d c₀ hτc hξ hε τ
  calc |temporalMarginal (ldhoLinCrit d c₀ τc ξ ε) τ|
      ≤ (|c₀| * (Real.Gamma (((d : ℝ) + 1) / 2) / Real.pi ^ (((d : ℝ) + 1) / 2)) / ε ^ d) *
          (1 + (d : ℝ) + |τ| / (2 * τc)) * Real.exp (-|τ| / (2 * τc)) := hbd
    _ ≤ (|c₀| * (Real.Gamma (((d : ℝ) + 1) / 2) / Real.pi ^ (((d : ℝ) + 1) / 2)) / ε ^ d) *
          ((2 + (d : ℝ)) * Real.exp (|τ| / (4 * τc))) * Real.exp (-|τ| / (2 * τc)) := by gcongr
    _ = M * Real.exp (-τ / (4 * τc)) := by dsimp [M]; rw [← hexp_split]; ring

/-! ### 4. Space-Time Variograms -/

/-- Spatiotemporal semivariogram (variogram)
`γ(r, τ) = (1 / 2) Var[Z(s + r, t + τ) - Z(s, t)]` (Supplement S1). -/
def variogram {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Z : EuclideanSpace ℝ (Fin d) × ℝ → Ω → ℝ) (s r : EuclideanSpace ℝ (Fin d))
    (t τ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Var[fun ω ↦ Z (s + r, t + τ) ω - Z (s, t) ω; P]

theorem variogram_def {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Z : EuclideanSpace ℝ (Fin d) × ℝ → Ω → ℝ) (s r : EuclideanSpace ℝ (Fin d)) (t τ : ℝ) :
    variogram P Z s r t τ =
      (1 / 2 : ℝ) * Var[fun ω ↦ Z (s + r, t + τ) ω - Z (s, t) ω; P] := by rfl

@[simp]
theorem variogram_apply {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Z : EuclideanSpace ℝ (Fin d) × ℝ → Ω → ℝ) (s r : EuclideanSpace ℝ (Fin d)) (t τ : ℝ) :
    variogram P Z s r t τ =
      (1 / 2 : ℝ) * Var[fun ω ↦ Z (s + r, t + τ) ω - Z (s, t) ω; P] := by rfl

/-- Stationary variogram-covariance identity (`Supplement S1`): for any
finite-measure `L²` process with stationary covariance `C(s₁ - s₂, t₁ - t₂)`,
`variogram P Z s r t τ = C 0 0 - C r τ`. -/
theorem variogram_eq_cov_sub {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] {Z : EuclideanSpace ℝ (Fin d) × ℝ → Ω → ℝ}
    {C : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} (hZ : ∀ x, MemLp (Z x) 2 P)
    (hcov : ∀ x₁ x₂, cov[Z x₁, Z x₂; P] = C (x₁.1 - x₂.1) (x₁.2 - x₂.2))
    (s r : EuclideanSpace ℝ (Fin d)) (t τ : ℝ) :
    variogram P Z s r t τ = C 0 0 - C r τ := by
  rw [variogram_apply, show (fun ω ↦ Z (s + r, t + τ) ω - Z (s, t) ω) =
      Z (s + r, t + τ) - Z (s, t) from rfl,
    ProbabilityTheory.variance_sub (hZ (s + r, t + τ)) (hZ (s, t)),
    ← ProbabilityTheory.covariance_self (hZ (s + r, t + τ)).aestronglyMeasurable.aemeasurable,
    ← ProbabilityTheory.covariance_self (hZ (s, t)).aestronglyMeasurable.aemeasurable,
    hcov (s + r, t + τ) (s + r, t + τ), hcov (s, t) (s, t), hcov (s + r, t + τ) (s, t)]
  simp only [sub_self, add_sub_cancel_left]
  ring

/-- Exact spatial marginal variogram for the
underdamped quadratic-dispersion LDHO kernel (`c₁ (1 - exp(-r² / (4 ε)))`). -/
theorem ldhoQuadUnder_marginalVariogram_s (d : ℕ) (c₀ τc ωd b : ℝ) {ε : ℝ} (hε : 0 < ε)
    (r : ℝ) :
    ldhoQuadUnder d c₀ τc ωd b ε 0 0 -
        spatialMarginal (ldhoQuadUnder d c₀ τc ωd b ε) r =
      (c₀ / (4 * Real.pi * ε) ^ ((d : ℝ) / 2)) * (1 - Real.exp (-r ^ 2 / (4 * ε))) := by
  have h00 : ldhoQuadUnder d c₀ τc ωd b ε 0 0 = c₀ / (4 * Real.pi * ε) ^ ((d : ℝ) / 2) := by
    simpa [spatialMarginal_apply] using ldhoQuadUnder_spatialMarginal d c₀ τc ωd b hε 0
  rw [h00, ldhoQuadUnder_spatialMarginal d c₀ τc ωd b hε r]
  ring

/-- Exact temporal marginal variogram `C(0, 0) - C_T(τ)` for the underdamped
quadratic-dispersion LDHO kernel (repaired Supplement S1 `\label{eq:vario-ldho-under-marginal-t}`,
with `- d φ / 2` and the sill `1` outside the `D(τ)` fraction). -/
theorem ldhoQuadUnder_marginalVariogram_t_exact (d : ℕ) (c₀ τc ωd b : ℝ) {ε : ℝ} (hε : 0 < ε)
    (τ : ℝ) :
    ldhoQuadUnder d c₀ τc ωd b ε 0 0 -
        temporalMarginal (ldhoQuadUnder d c₀ τc ωd b ε) τ =
      (c₀ / (4 * Real.pi * ε) ^ ((d : ℝ) / 2)) *
        (1 - Real.exp (-|τ| / (2 * τc)) *
          (Real.cos (ωd * |τ| - (d : ℝ) * ldhoQuadPhi τc ωd b ε τ / 2) +
            Real.sin (ωd * |τ| - (d : ℝ) * ldhoQuadPhi τc ωd b ε τ / 2) / (2 * ωd * τc)) /
          ((b * |τ| / (2 * τc * ε) + 1) ^ 2 + (b * ωd * |τ| / ε) ^ 2) ^ ((d : ℝ) / 4)) := by
  have h00 : ldhoQuadUnder d c₀ τc ωd b ε 0 0 = c₀ / (4 * Real.pi * ε) ^ ((d : ℝ) / 2) := by
    simpa [spatialMarginal_apply] using ldhoQuadUnder_spatialMarginal d c₀ τc ωd b hε 0
  rw [h00, ldhoQuadUnder_temporalMarginal d c₀ τc ωd b hε τ]
  ring

/-! ### 5. Interaction Ratio and Predictor Ratio -/

/-- The interaction ratio equals `1` identically for any separable kernel `K₁(r) K₂(τ)` at
nonvanishing marginals (`Section VI`, `\cite{Rodrigues10}`). -/
theorem interactionRatio_separable (K₁ K₂ : ℝ → ℝ) (r τ : ℝ)
    (h10 : K₁ 0 ≠ 0) (h20 : K₂ 0 ≠ 0) (h1r : K₁ r ≠ 0) (h2τ : K₂ τ ≠ 0) :
    interactionRatio (fun r' τ' ↦ K₁ r' * K₂ τ') r τ = 1 := by
  rw [interactionRatio_apply]; field_simp [h10, h20, h1r, h2τ]

/-- Identity `Q_int(r, 0) = 1` whenever `C(0, 0) ≠ 0` and `C(r, 0) ≠ 0` (`Section VI`). -/
theorem interactionRatio_zero_right (C : ℝ → ℝ → ℝ) (r : ℝ)
    (h00 : C 0 0 ≠ 0) (hr0 : C r 0 ≠ 0) :
    interactionRatio C r 0 = 1 := by
  rw [interactionRatio_apply]; field_simp [h00, hr0]

/-- Identity `Q_int(0, τ) = 1` whenever `C(0, 0) ≠ 0` and `C(0, τ) ≠ 0` (`Section VI`). -/
theorem interactionRatio_zero_left (C : ℝ → ℝ → ℝ) (τ : ℝ)
    (h00 : C 0 0 ≠ 0) (h0τ : C 0 τ ≠ 0) :
    interactionRatio C 0 τ = 1 := by
  rw [interactionRatio_apply]; field_simp [h00, h0τ]

/-- **Predictor fluctuation ratio** (`Supplement S2`): if a separable kernel
`K(r, τ) = K₁(r) K₂(τ)` shares the spatial and temporal marginals of `C`, then the ratio of
single-observation conditional mean fluctuations `zhat' / ztilde'` equals
`interactionRatio C ‖s_* - s₀‖ (t_* - t₀)`. -/
theorem predictionRatio_eq_interactionRatio (C : ℝ → ℝ → ℝ) (K₁ K₂ : ℝ → ℝ)
    (hKS : ∀ r, K₁ r * K₂ 0 = spatialMarginal C r)
    (hKT : ∀ τ, K₁ 0 * K₂ τ = temporalMarginal C τ)
    {d : ℕ} (s_star s₀ : EuclideanSpace ℝ (Fin d)) (t_star t₀ z0' : ℝ)
    (hz : z0' ≠ 0) (h00 : C 0 0 ≠ 0)
    (hS : spatialMarginal C ‖s_star - s₀‖ ≠ 0)
    (hT : temporalMarginal C (t_star - t₀) ≠ 0) :
    let r := ‖s_star - s₀‖
    let τ := t_star - t₀
    let zhat' := (C r τ / C 0 0) * z0'
    let ztilde' := (K₁ r * K₂ τ / (K₁ 0 * K₂ 0)) * z0'
    ztilde' = (spatialMarginal C r * temporalMarginal C τ / C 0 0 ^ 2) * z0' ∧
      zhat' / ztilde' = interactionRatio C r τ := by
  dsimp only
  set r := ‖s_star - s₀‖
  set τ := t_star - t₀
  have hK00 : K₁ 0 * K₂ 0 = C 0 0 := (hKS 0).trans (spatialMarginal_apply C 0)
  have hm_sep : spatialMarginal C r * temporalMarginal C τ = C 0 0 * (K₁ r * K₂ τ) := by
    calc spatialMarginal C r * temporalMarginal C τ
        = (K₁ r * K₂ 0) * (K₁ 0 * K₂ τ) := by rw [hKS r, hKT τ]
      _ = (K₁ 0 * K₂ 0) * (K₁ r * K₂ τ) := by ring
      _ = C 0 0 * (K₁ r * K₂ τ) := by rw [hK00]
  have hztilde : K₁ r * K₂ τ / (K₁ 0 * K₂ 0) * z0' =
      spatialMarginal C r * temporalMarginal C τ / C 0 0 ^ 2 * z0' := by
    rw [hK00, hm_sep]; field_simp [h00]
  refine ⟨hztilde, ?_⟩
  rw [hztilde, interactionRatio_def]
  field_simp [hz, h00, hS, hT]

private lemma ldhoQuadKappaSq_pos {τc ωd b ε τ : ℝ} (hτc : 0 < τc) (hωd : 0 < ωd)
    (hb : 0 < b) (hε : 0 < ε) (hτ : τ ≠ 0) :
    0 < ldhoQuadKappaSq τc ωd b ε τ := by
  have habs : 0 < |τ| := abs_pos.mpr hτ
  rw [ldhoQuadKappaSq_def]; positivity

private lemma ldhoQuadLambdaSq_lt_inv_four_mul_eps {τc ωd b ε τ : ℝ} (hτc : 0 < τc)
    (hb : 0 < b) (hε : 0 < ε) (hτ : τ ≠ 0) :
    ldhoQuadLambdaSq τc ωd b ε τ < 1 / (4 * ε) := by
  have habs : 0 < |τ| := abs_pos.mpr hτ
  let x : ℝ := b * |τ| / (2 * τc)
  let y : ℝ := b * ωd * |τ|
  have hx : 0 < x := by dsimp [x]; positivity
  have hden_pos : 0 < (b * |τ| / τc + 2 * ε) ^ 2 + (2 * b * ωd * |τ|) ^ 2 := by positivity
  rw [ldhoQuadLambdaSq_def, div_lt_div_iff₀ hden_pos (by positivity)]
  have halg : (b * |τ| / τc + 2 * ε) ^ 2 + (2 * b * ωd * |τ|) ^ 2 -
      (b * |τ| / (2 * τc) + ε) * (4 * ε) = 4 * (x ^ 2 + ε * x + y ^ 2) := by
    dsimp [x, y]; ring
  have hpos : 0 < 4 * (x ^ 2 + ε * x + y ^ 2) := by positivity
  linarith

private lemma interactionRatio_ldhoQuadUnder_of_phase_shift (d : ℕ) {c₀ τc ωd b ε r τ : ℝ}
    (hc₀ : c₀ ≠ 0) (hε : 0 < ε) (h0τ : temporalMarginal (ldhoQuadUnder d c₀ τc ωd b ε) τ ≠ 0)
    (m : ℤ) (hm : ldhoQuadKappaSq τc ωd b ε τ * r ^ 2 = m * Real.pi) :
    interactionRatio (ldhoQuadUnder d c₀ τc ωd b ε) r τ =
      (-1 : ℝ) ^ m * Real.exp ((1 / (4 * ε) - ldhoQuadLambdaSq τc ωd b ε τ) * r ^ 2) := by
  have h00 : ldhoQuadUnder d c₀ τc ωd b ε 0 0 = c₀ / (4 * Real.pi * ε) ^ ((d : ℝ) / 2) := by
    simpa [spatialMarginal_apply] using ldhoQuadUnder_spatialMarginal d c₀ τc ωd b hε 0
  have hS : ldhoQuadUnder d c₀ τc ωd b ε r 0 =
      ldhoQuadUnder d c₀ τc ωd b ε 0 0 * Real.exp (-r ^ 2 / (4 * ε)) := by
    have hs := ldhoQuadUnder_spatialMarginal d c₀ τc ωd b hε r
    rw [spatialMarginal_apply] at hs; rw [hs, h00]; ring
  set α := (d : ℝ) * ldhoQuadPhi τc ωd b ε τ / 2
  set θ := ωd * |τ| - α
  have hgre_r : ldhoQuadGre d τc ωd b ε r τ =
      (-1 : ℝ) ^ m * Real.exp (-ldhoQuadLambdaSq τc ωd b ε τ * r ^ 2) *
        ldhoQuadGre d τc ωd b ε 0 τ := by
    rw [ldhoQuadGre_def, ldhoQuadGre_def, hm]
    simp only [zero_pow two_ne_zero, mul_zero, Real.exp_zero, one_mul, zero_add]
    rw [add_comm ((m : ℝ) * Real.pi) α, Real.cos_add_int_mul_pi]
    ring
  have hgim_r : ldhoQuadGim d τc ωd b ε r τ =
      (-1 : ℝ) ^ m * Real.exp (-ldhoQuadLambdaSq τc ωd b ε τ * r ^ 2) *
        ldhoQuadGim d τc ωd b ε 0 τ := by
    rw [ldhoQuadGim_def, ldhoQuadGim_def, hm]
    simp only [zero_pow two_ne_zero, mul_zero, Real.exp_zero, one_mul, zero_add]
    rw [add_comm ((m : ℝ) * Real.pi) α, Real.sin_add_int_mul_pi]
    ring
  have hCrτ : ldhoQuadUnder d c₀ τc ωd b ε r τ =
      (-1 : ℝ) ^ m * Real.exp (-ldhoQuadLambdaSq τc ωd b ε τ * r ^ 2) *
        ldhoQuadUnder d c₀ τc ωd b ε 0 τ := by
    rw [ldhoQuadUnder_def, ldhoQuadUnder_def, hgre_r, hgim_r]; ring
  rw [interactionRatio_apply, hCrτ, hS]
  have h00_ne : ldhoQuadUnder d c₀ τc ωd b ε 0 0 ≠ 0 := by
    rw [h00]; exact div_ne_zero hc₀ (Real.rpow_pos_of_pos (by positivity) _).ne'
  rw [temporalMarginal_apply] at h0τ
  have hexp_ne : Real.exp (-r ^ 2 / (4 * ε)) ≠ 0 := (Real.exp_pos _).ne'
  have hsimp : ldhoQuadUnder d c₀ τc ωd b ε 0 0 *
      ((-1 : ℝ) ^ m * Real.exp (-ldhoQuadLambdaSq τc ωd b ε τ * r ^ 2) *
        ldhoQuadUnder d c₀ τc ωd b ε 0 τ) /
      (ldhoQuadUnder d c₀ τc ωd b ε 0 0 * Real.exp (-r ^ 2 / (4 * ε)) *
        ldhoQuadUnder d c₀ τc ωd b ε 0 τ) =
      (-1 : ℝ) ^ m *
        (Real.exp (-ldhoQuadLambdaSq τc ωd b ε τ * r ^ 2) / Real.exp (-r ^ 2 / (4 * ε))) := by
    field_simp [h00_ne, h0τ, hexp_ne]
  rw [hsimp, ← Real.exp_sub]
  congr 2; ring

private lemma interactionRatio_ldhoQuadUnder_both_of_temporal_ne_zero (d : ℕ)
    {c₀ τc ωd b ε τ : ℝ} (hc₀ : c₀ ≠ 0) (hτc : 0 < τc) (hωd : 0 < ωd) (hb : 0 < b)
    (hε : 0 < ε) (hτ : τ ≠ 0) (h0τ : temporalMarginal (ldhoQuadUnder d c₀ τc ωd b ε) τ ≠ 0) :
    (∃ r₁ > 0, 1 < interactionRatio (ldhoQuadUnder d c₀ τc ωd b ε) r₁ τ) ∧
      (∃ r₂ > 0, interactionRatio (ldhoQuadUnder d c₀ τc ωd b ε) r₂ τ < 0) := by
  have hκ : 0 < ldhoQuadKappaSq τc ωd b ε τ := ldhoQuadKappaSq_pos hτc hωd hb hε hτ
  have hlam : ldhoQuadLambdaSq τc ωd b ε τ < 1 / (4 * ε) :=
    ldhoQuadLambdaSq_lt_inv_four_mul_eps hτc hb hε hτ
  let r₁ : ℝ := √(2 * Real.pi / ldhoQuadKappaSq τc ωd b ε τ)
  let r₂ : ℝ := √(Real.pi / ldhoQuadKappaSq τc ωd b ε τ)
  have hr₁_pos : 0 < r₁ := Real.sqrt_pos.mpr (by positivity)
  have hr₂_pos : 0 < r₂ := Real.sqrt_pos.mpr (by positivity)
  have hκ₁ : ldhoQuadKappaSq τc ωd b ε τ * r₁ ^ 2 = (2 : ℤ) * Real.pi := by
    dsimp [r₁]; rw [Real.sq_sqrt (by positivity)]; field_simp [hκ.ne']; norm_num
  have hκ₂ : ldhoQuadKappaSq τc ωd b ε τ * r₂ ^ 2 = (1 : ℤ) * Real.pi := by
    dsimp [r₂]; rw [Real.sq_sqrt (by positivity)]; field_simp [hκ.ne']; norm_num
  have hQ₁ := interactionRatio_ldhoQuadUnder_of_phase_shift d hc₀ hε h0τ 2 hκ₁
  have hQ₂ := interactionRatio_ldhoQuadUnder_of_phase_shift d hc₀ hε h0τ 1 hκ₂
  refine ⟨⟨r₁, hr₁_pos, ?_⟩, ⟨r₂, hr₂_pos, ?_⟩⟩
  · rw [hQ₁, show (-1 : ℝ) ^ (2 : ℤ) = 1 by norm_num, one_mul]
    exact Real.one_lt_exp_iff.mpr (mul_pos (sub_pos.mpr hlam) (sq_pos_of_pos hr₁_pos))
  · rw [hQ₂]; norm_num; exact Real.exp_pos _

/-- **Interaction ratio exceeds `1`** (`Section VI` & `Supplement S2`): for all strictly positive
parameters (`b > 0`), there exist positive space-time lags `(r, τ)` with
`1 < Q_int(r, τ)`. -/
theorem interactionRatio_ldhoQuadUnder_gt_one (d : ℕ) {c₀ τc ωd b ε : ℝ} (hc₀ : 0 < c₀)
    (hτc : 0 < τc) (hωd : 0 < ωd) (hb : 0 < b) (hε : 0 < ε) :
    ∃ r τ : ℝ, 0 < r ∧ 0 < τ ∧ 1 < interactionRatio (ldhoQuadUnder d c₀ τc ωd b ε) r τ := by
  have h0_pos : 0 < ldhoQuadUnder d c₀ τc ωd b ε 0 0 := by
    have hm := ldhoQuadUnder_spatialMarginal d c₀ τc ωd b hε 0
    rw [spatialMarginal_apply] at hm; rw [hm]; positivity
  have hev : ∀ᶠ τ in 𝓝[>] (0 : ℝ), 0 < ldhoQuadUnder d c₀ τc ωd b ε 0 τ :=
    ((continuous_ldhoQuadUnder_zero d c₀ hτc hωd hb.le hε).continuousAt.eventually
      (lt_mem_nhds h0_pos)).filter_mono nhdsWithin_le_nhds
  obtain ⟨τ, hCτ_pos, hτ_pos⟩ := (hev.and self_mem_nhdsWithin).exists
  have h0τ : temporalMarginal (ldhoQuadUnder d c₀ τc ωd b ε) τ ≠ 0 := by
    rw [temporalMarginal_apply]; exact hCτ_pos.ne'
  obtain ⟨⟨r, hr, hQ⟩, _⟩ := interactionRatio_ldhoQuadUnder_both_of_temporal_ne_zero d
    hc₀.ne' hτc hωd hb hε hτ_pos.ne' h0τ
  exact ⟨r, τ, hr, hτ_pos, hQ⟩

/-- **Negative interaction ratio** (`Section VI` & `Supplement S2`): for all strictly positive
parameters (`b > 0`), there exist positive space-time lags `(r, τ)` with `Q_int(r, τ) < 0`. -/
theorem interactionRatio_ldhoQuadUnder_lt_zero (d : ℕ) {c₀ τc ωd b ε : ℝ} (hc₀ : 0 < c₀)
    (hτc : 0 < τc) (hωd : 0 < ωd) (hb : 0 < b) (hε : 0 < ε) :
    ∃ r τ : ℝ, 0 < r ∧ 0 < τ ∧ interactionRatio (ldhoQuadUnder d c₀ τc ωd b ε) r τ < 0 := by
  have h0_pos : 0 < ldhoQuadUnder d c₀ τc ωd b ε 0 0 := by
    have hm := ldhoQuadUnder_spatialMarginal d c₀ τc ωd b hε 0
    rw [spatialMarginal_apply] at hm; rw [hm]; positivity
  have hev : ∀ᶠ τ in 𝓝[>] (0 : ℝ), 0 < ldhoQuadUnder d c₀ τc ωd b ε 0 τ :=
    ((continuous_ldhoQuadUnder_zero d c₀ hτc hωd hb.le hε).continuousAt.eventually
      (lt_mem_nhds h0_pos)).filter_mono nhdsWithin_le_nhds
  obtain ⟨τ, hCτ_pos, hτ_pos⟩ := (hev.and self_mem_nhdsWithin).exists
  have h0τ : temporalMarginal (ldhoQuadUnder d c₀ τc ωd b ε) τ ≠ 0 := by
    rw [temporalMarginal_apply]; exact hCτ_pos.ne'
  obtain ⟨_, ⟨r, hr, hQ⟩⟩ := interactionRatio_ldhoQuadUnder_both_of_temporal_ne_zero d
    hc₀.ne' hτc hωd hb hε hτ_pos.ne' h0τ
  exact ⟨r, τ, hr, hτ_pos, hQ⟩

private lemma ldhoQuadUnder_fig8_temporal_ne_zero {c₀ b : ℝ} (hc₀ : 0 < c₀) (hb : 0 < b) :
    temporalMarginal (ldhoQuadUnder 2 c₀ 2 (3 * Real.pi / 2) b 3) (2 / 3) ≠ 0 := by
  rw [ldhoQuadUnder_temporalMarginal 2 c₀ 2 (3 * Real.pi / 2) b (by positivity) (2 / 3)]
  have hphi_lt : ldhoQuadPhi 2 (3 * Real.pi / 2) b 3 (2 / 3) < 0 := by
    rw [ldhoQuadPhi_def, Real.arctan_lt_zero]
    rw [abs_of_pos (by positivity : (0 : ℝ) < 2 / 3)]
    exact div_neg_of_neg_of_pos (by nlinarith [Real.pi_pos]) (by positivity)
  have hphi_gt : -(Real.pi / 2) < ldhoQuadPhi 2 (3 * Real.pi / 2) b 3 (2 / 3) := by
    rw [ldhoQuadPhi_def]; exact Real.neg_pi_div_two_lt_arctan _
  have harg : (3 * Real.pi / 2) * |(2 / 3 : ℝ)| -
      (2 : ℝ) * ldhoQuadPhi 2 (3 * Real.pi / 2) b 3 (2 / 3) / 2 =
      Real.pi + (-ldhoQuadPhi 2 (3 * Real.pi / 2) b 3 (2 / 3)) := by
    rw [abs_of_pos (by positivity : (0 : ℝ) < 2 / 3)]; ring
  have hcos_neg : Real.cos (Real.pi + (-ldhoQuadPhi 2 (3 * Real.pi / 2) b 3 (2 / 3))) < 0 := by
    rw [add_comm, Real.cos_add_pi, neg_lt_zero]
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hsin_neg : Real.sin (Real.pi + (-ldhoQuadPhi 2 (3 * Real.pi / 2) b 3 (2 / 3))) < 0 := by
    rw [add_comm, Real.sin_add_pi, neg_lt_zero]
    exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hsum_neg : Real.cos (Real.pi + (-ldhoQuadPhi 2 (3 * Real.pi / 2) b 3 (2 / 3))) +
      Real.sin (Real.pi + (-ldhoQuadPhi 2 (3 * Real.pi / 2) b 3 (2 / 3))) /
        (2 * (3 * Real.pi / 2) * 2) < 0 := by
    have hdiv : Real.sin (Real.pi + (-ldhoQuadPhi 2 (3 * Real.pi / 2) b 3 (2 / 3))) /
        (2 * (3 * Real.pi / 2) * 2) < 0 :=
      div_neg_of_neg_of_pos hsin_neg (by positivity)
    linarith
  have hpre_pos : 0 < c₀ * Real.exp (-|(2 / 3 : ℝ)| / (2 * 2)) /
      ((4 * Real.pi * 3) ^ ((2 : ℝ) / 2) *
        ((b * |(2 / 3 : ℝ)| / (2 * 2 * 3) + 1) ^ 2 +
          (b * (3 * Real.pi / 2) * |(2 / 3 : ℝ)| / 3) ^ 2) ^ ((2 : ℝ) / 4)) := by positivity
  rw [Nat.cast_ofNat, harg]
  exact (mul_neg_of_pos_of_neg hpre_pos hsum_neg).ne

/-- **Figure 8 interaction-ratio specialization (`b = 2 / 5`)**:
at `d = 2, ω̃_d = 3 π / 2, τ̃_c = 2, ε = 3, b = 2 / 5` and `τ = 2 / 3`, `Q_int` takes both
values `> 1` and `< 0`. -/
theorem interactionRatio_ldhoQuadUnder_fig8_b_small {c₀ : ℝ} (hc₀ : 0 < c₀) :
    (∃ r₁ > 0, 1 < interactionRatio (ldhoQuadUnder 2 c₀ 2 (3 * Real.pi / 2) (2 / 5) 3)
        r₁ (2 / 3)) ∧
      (∃ r₂ > 0, interactionRatio (ldhoQuadUnder 2 c₀ 2 (3 * Real.pi / 2) (2 / 5) 3)
        r₂ (2 / 3) < 0) :=
  interactionRatio_ldhoQuadUnder_both_of_temporal_ne_zero 2 hc₀.ne' (by norm_num) (by positivity)
    (by norm_num) (by norm_num) (by norm_num)
    (ldhoQuadUnder_fig8_temporal_ne_zero hc₀ (by norm_num))

/-- **Figure 8 interaction-ratio specialization (`b = 4`)**:
at `d = 2, ω̃_d = 3 π / 2, τ̃_c = 2, ε = 3, b = 4` and `τ = 2 / 3`, `Q_int` takes both values
`> 1` and `< 0`. -/
theorem interactionRatio_ldhoQuadUnder_fig8_b_large {c₀ : ℝ} (hc₀ : 0 < c₀) :
    (∃ r₁ > 0, 1 < interactionRatio (ldhoQuadUnder 2 c₀ 2 (3 * Real.pi / 2) 4 3)
        r₁ (2 / 3)) ∧
      (∃ r₂ > 0, interactionRatio (ldhoQuadUnder 2 c₀ 2 (3 * Real.pi / 2) 4 3)
        r₂ (2 / 3) < 0) :=
  interactionRatio_ldhoQuadUnder_both_of_temporal_ne_zero 2 hc₀.ne' (by norm_num) (by positivity)
    (by norm_num) (by norm_num) (by norm_num)
    (ldhoQuadUnder_fig8_temporal_ne_zero hc₀ (by norm_num))

end Papers.arxiv_2302_09580

end
