/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Donatas Surgailis, "Scaling transition for
   singular linear random fields on $\mathbb{Z}^2$: spectral approach", arXiv:2301.02015,
   https://arxiv.org/abs/2301.02015. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2301.02015/README.md.
-/
module

public import PaperLib.Probability.StochasticProcess.FractionalBrownian
public import PaperLib.Probability.StochasticProcess.ProjectiveLimit.Gaussian
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Core Definitions for Singular Linear Random Fields on $\mathbb{Z}^2$

Formalizes the foundational definitions of Donatas Surgailis, *Scaling transition for singular
linear random fields on $\mathbb{Z}^2$: spectral approach* (`arXiv:2301.02015`):

## Main declarations
- `PosQuad`, `piBox`, `l1Norm2`, `rectIndexSet`, `dirichletSum`: planar domains, $\ell^1$ norm,
  discrete summation rectangles $K_{[\lambda x_1, \lambda^\gamma x_2]}$, and Dirichlet sums.
- `LinearRandomField2D`, `partialSum`, `scaledCov`: stationary linear random fields on
  $\mathbb{Z}^2$ with spectral density $f$, anisotropic partial sums $S_{\lambda,\gamma}$, and
  normalized covariance $R_{\lambda,\gamma}$.
- `TendstoFDD`, `EqFDD`, `IsNontrivialRF`, `ExhibitsScalingTransition`: finite-dimensional
  distribution convergence/equality and scaling transition (`\label{deftrans}`).
- `IsGammaSelfSimilar`, `IsMultiSelfSimilar`: $(\gamma, H)$-self-similarity and
  $(H_1, H_2)$-multi-self-similarity (`\label{Vss,Vmss}`).
- `fbsKernel1D`, `fbsKernel2D`, `isCovarianceKernel_fbsKernel2D`, `fractionalBrownianSheetLaw`:
  standard Fractional Brownian Sheet $B_{H_1,H_2}$ for $(H_1,H_2) \in [0,1]^2$ (`\label{defFBS}`).
- `anisoRadial`, `anisoOrder`, `IsGeneralizedInvariant`, `AssumptionFLRD`, `AssumptionFND`,
  `AssumptionFLRND2`, `AssumptionFHyp`: spectral density regimes in Sections 2 and 4.

## Source correspondence
- `arxiv_surgailis_2023_01.tex`: `\label{Sgamma}`, `\label{VgammaD}`,
  `\label{Xlin}`, `\label{rhosp}`, `\label{deftrans}`, `\label{Rcov}`, `\label{Vss,Vmss}`,
  `\label{defFBS,FBScov}`, `\label{fhyp,Lhyp}`.

## Formalization notes
- In Eqs. (5.8)–(5.9) and (5.12) of Theorem 4, $\upsilon_i \ne 0$
  ($i=1,2$) is required so that $1/|\upsilon_i|$ and the critical exponent
  $\gamma_0 = |\upsilon_1|/|\upsilon_2| > 0$ are well-defined without division by zero.
-/

@[expose] public section

namespace Papers.arxiv_2301_02015

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology Matrix

/-- The positive open quadrant $\mathbb{R}^2_+ = (0, \infty)^2$. -/
abbrev PosQuad : Type := {x : ℝ × ℝ // 0 < x.1 ∧ 0 < x.2}

/-- Construct an element of `PosQuad` from positive coordinates. -/
def mkPosQuad (x₁ x₂ : ℝ) (hx₁ : 0 < x₁) (hx₂ : 0 < x₂) : PosQuad :=
  ⟨(x₁, x₂), ⟨hx₁, hx₂⟩⟩

@[simp]
theorem mkPosQuad_fst (x₁ x₂ : ℝ) (hx₁ : 0 < x₁) (hx₂ : 0 < x₂) :
    (mkPosQuad x₁ x₂ hx₁ hx₂).1.1 = x₁ := rfl

@[simp]
theorem mkPosQuad_snd (x₁ x₂ : ℝ) (hx₁ : 0 < x₁) (hx₂ : 0 < x₂) :
    (mkPosQuad x₁ x₂ hx₁ hx₂).1.2 = x₂ := rfl

/-- The frequency square $\Pi^2 = [-\pi, \pi]^2$. -/
noncomputable def piBox : Set (ℝ × ℝ) :=
  Set.Icc (-Real.pi) Real.pi ×ˢ Set.Icc (-Real.pi) Real.pi

theorem piBox_def :
    piBox = Set.Icc (-Real.pi) Real.pi ×ˢ Set.Icc (-Real.pi) Real.pi := rfl

@[simp]
theorem mem_piBox_iff {u : ℝ × ℝ} :
    u ∈ piBox ↔ u.1 ∈ Set.Icc (-Real.pi) Real.pi ∧ u.2 ∈ Set.Icc (-Real.pi) Real.pi :=
  Iff.rfl

/-- The planar $\ell^1$ norm $|\mathbf{x}| := |x_1| + |x_2|$. -/
def l1Norm2 (x : ℝ × ℝ) : ℝ := |x.1| + |x.2|

theorem l1Norm2_def (x : ℝ × ℝ) : l1Norm2 x = |x.1| + |x.2| := rfl

@[simp]
theorem l1Norm2_apply (x₁ x₂ : ℝ) : l1Norm2 (x₁, x₂) = |x₁| + |x₂| := rfl

@[simp]
theorem l1Norm2_nonneg (x : ℝ × ℝ) : 0 ≤ l1Norm2 x :=
  add_nonneg (abs_nonneg _) (abs_nonneg _)

@[simp]
theorem l1Norm2_eq_zero_iff (x : ℝ × ℝ) : l1Norm2 x = 0 ↔ x = (0, 0) := by
  rw [l1Norm2_def, add_eq_zero_iff_of_nonneg (abs_nonneg _) (abs_nonneg _),
    abs_eq_zero, abs_eq_zero, Prod.ext_iff]

/-- The 1D integer interval
$\{t \in \mathbb{Z} : 1 \le t \le b\} = \{1, \dots, \lfloor b \rfloor\}$. -/
noncomputable def intInterval1To (b : ℝ) : Finset ℤ := Finset.Icc 1 ⌊b⌋

theorem intInterval1To_def (b : ℝ) : intInterval1To b = Finset.Icc 1 ⌊b⌋ := rfl

@[simp]
theorem mem_intInterval1To_iff {b : ℝ} {t : ℤ} :
    t ∈ intInterval1To b ↔ (1 : ℝ) ≤ (t : ℝ) ∧ (t : ℝ) ≤ b := by
  simp only [intInterval1To_def, Finset.mem_Icc, Int.le_floor]
  exact and_congr_left' ⟨fun h ↦ by exact_mod_cast h, fun h ↦ by exact_mod_cast h⟩

/-- The discrete summation rectangle
$K_{[b_1, b_2]} := \{\mathbf{t} \in \mathbb{Z}^2 : 1 \le t_1 \le b_1, 1 \le t_2 \le b_2\}$. -/
noncomputable def rectIndexSet (b₁ b₂ : ℝ) : Finset (ℤ × ℤ) :=
  intInterval1To b₁ ×ˢ intInterval1To b₂

theorem rectIndexSet_def (b₁ b₂ : ℝ) :
    rectIndexSet b₁ b₂ = intInterval1To b₁ ×ˢ intInterval1To b₂ := rfl

@[simp]
theorem mem_rectIndexSet_iff {b₁ b₂ : ℝ} {t : ℤ × ℤ} :
    t ∈ rectIndexSet b₁ b₂ ↔
      (1 : ℝ) ≤ (t.1 : ℝ) ∧ (t.1 : ℝ) ≤ b₁ ∧ (1 : ℝ) ≤ (t.2 : ℝ) ∧ (t.2 : ℝ) ≤ b₂ := by
  simp only [rectIndexSet_def, Finset.mem_product, mem_intInterval1To_iff]
  tauto

/-- The Dirichlet exponential sum $D_n(u) := \sum_{t=1}^n e^{\mathrm{i} t u}$. -/
noncomputable def dirichletSum (n : ℕ) (u : ℝ) : ℂ :=
  ∑ t ∈ Finset.Icc (1 : ℤ) n, Complex.exp (Complex.I * (t : ℂ) * (u : ℂ))

theorem dirichletSum_def (n : ℕ) (u : ℝ) :
    dirichletSum n u =
      ∑ t ∈ Finset.Icc (1 : ℤ) n, Complex.exp (Complex.I * (t : ℂ) * (u : ℂ)) := rfl

@[simp]
theorem dirichletSum_zero (u : ℝ) : dirichletSum 0 u = 0 := by
  simp [dirichletSum_def]

/-- A stationary moving-average (linear) random field on $\mathbb{Z}^2$ with standardized i.i.d.
innovations $\{\varepsilon(\mathbf{s})\}$ and spectral density $f(\mathbf{u})$. -/
structure LinearRandomField2D {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) where
  /-- Moving-average coefficients $a(\mathbf{t})$, $\mathbf{t} \in \mathbb{Z}^2$. -/
  a : ℤ × ℤ → ℝ
  /-- Square-summability $\sum_{\mathbf{t} \in \mathbb{Z}^2} a(\mathbf{t})^2 < \infty$. -/
  summable_a_sq : Summable (fun t ↦ a t ^ 2)
  /-- Standardized i.i.d. innovation random field $\{\varepsilon(\mathbf{s})\}$. -/
  eps : (ℤ × ℤ) → Ω → ℝ
  /-- Square-integrability of innovations. -/
  memLp_eps : ∀ s, MemLp (eps s) 2 P
  /-- Zero mean of innovations: $\mathbb{E}\varepsilon(\mathbf{s}) = 0$. -/
  integral_eps : ∀ s, ∫ ω, eps s ω ∂P = 0
  /-- Unit variance of innovations: $\mathbb{E}\varepsilon(\mathbf{s})^2 = 1$. -/
  integral_eps_sq : ∀ s, ∫ ω, eps s ω ^ 2 ∂P = 1
  /-- Mutual independence of innovations across $\mathbb{Z}^2$. -/
  indep_eps : iIndepFun eps P
  /-- Identical distribution of innovations across $\mathbb{Z}^2$. -/
  ident_eps : ∀ s, IdentDistrib (eps s) (eps (0, 0)) P P
  /-- Moving-average field
  $X(\mathbf{t}) = \sum_{\mathbf{s}} a(\mathbf{t}-\mathbf{s})\varepsilon(\mathbf{s})$. -/
  X : (ℤ × ℤ) → Ω → ℝ
  /-- Square-integrability of $X(\mathbf{t})$. -/
  memLp_X : ∀ t, MemLp (X t) 2 P
  /-- Zero mean of $X(\mathbf{t})$. -/
  integral_X : ∀ t, ∫ ω, X t ω ∂P = 0
  /-- Moving-average $L^2$ expansion of $X(\mathbf{t})$ over symmetric boxes $[-N, N]^2$. -/
  hasL2Expansion : ∀ t : ℤ × ℤ, Tendsto
    (fun N : ℕ ↦ eLpNorm (fun ω ↦ X t ω -
      ∑ s ∈ Finset.Icc (-(N : ℤ), -(N : ℤ)) ((N : ℤ), (N : ℤ)), a (t - s) * eps s ω) 2 P)
    atTop (𝓝 0)
  /-- Spectral density $f : \mathbb{R}^2 \to \mathbb{R}$ on $\Pi^2$. -/
  f : ℝ × ℝ → ℝ
  /-- Nonnegativity of spectral density. -/
  nonneg_f : ∀ u, 0 ≤ f u
  /-- Integrability of spectral density on $\Pi^2$. -/
  integrable_f : IntegrableOn f piBox volume
  /-- Spectral representation of the autocovariance
  $\sum_{\mathbf{s}} a(\mathbf{s}) a(\mathbf{s}+\mathbf{h}) =
    \int_{\Pi^2} e^{\mathrm{i}\mathbf{h}\cdot\mathbf{u}} f(\mathbf{u}) \, \mathrm{d}\mathbf{u}$. -/
  spectral_cov : ∀ h : ℤ × ℤ,
    ∑' s : ℤ × ℤ, a s * a (s + h) =
      ∫ u in piBox,
        (Complex.exp (Complex.I * ((h.1 : ℂ) * (u.1 : ℂ) + (h.2 : ℂ) * (u.2 : ℂ))) *
          (f u : ℂ)).re

/-- Anisotropic rectangular partial sum
$S_{\lambda,\gamma}(\mathbf{x}) :=
  \sum_{\mathbf{t} \in K_{[\lambda x_1, \lambda^\gamma x_2]}} X(\mathbf{t})$. -/
noncomputable def partialSum {Ω : Type*} (X : (ℤ × ℤ) → Ω → ℝ) (lam gamma : ℝ) (x : PosQuad)
    (ω : Ω) : ℝ :=
  ∑ t ∈ rectIndexSet (lam * x.1.1) (lam ^ gamma * x.1.2), X t ω

theorem partialSum_def {Ω : Type*} (X : (ℤ × ℤ) → Ω → ℝ) (lam gamma : ℝ) (x : PosQuad)
    (ω : Ω) :
    partialSum X lam gamma x ω =
      ∑ t ∈ rectIndexSet (lam * x.1.1) (lam ^ gamma * x.1.2), X t ω := rfl

/-- Spectral expression for the normalized partial-sum covariance
$R_{\lambda,\gamma}(\mathbf{x}, \mathbf{y})$. -/
noncomputable def scaledCov (f : ℝ × ℝ → ℝ) (d : ℝ → ℝ → ℝ) (lam gamma : ℝ)
    (x y : PosQuad) : ℝ :=
  (d lam gamma) ^ (-2 : ℤ) *
    ∫ u in piBox,
      (dirichletSum ⌊lam * x.1.1⌋.toNat u.1 *
        starRingEnd ℂ (dirichletSum ⌊lam * y.1.1⌋.toNat u.1) *
        dirichletSum ⌊lam ^ gamma * x.1.2⌋.toNat u.2 *
        starRingEnd ℂ (dirichletSum ⌊lam ^ gamma * y.1.2⌋.toNat u.2) *
        (f u : ℂ)).re

theorem scaledCov_def (f : ℝ × ℝ → ℝ) (d : ℝ → ℝ → ℝ) (lam gamma : ℝ) (x y : PosQuad) :
    scaledCov f d lam gamma x y =
      (d lam gamma) ^ (-2 : ℤ) *
        ∫ u in piBox,
          (dirichletSum ⌊lam * x.1.1⌋.toNat u.1 *
            starRingEnd ℂ (dirichletSum ⌊lam * y.1.1⌋.toNat u.1) *
            dirichletSum ⌊lam ^ gamma * x.1.2⌋.toNat u.2 *
            starRingEnd ℂ (dirichletSum ⌊lam ^ gamma * y.1.2⌋.toNat u.2) *
            (f u : ℂ)).re := rfl

/-- Convergence of finite-dimensional distributions
($Y_\lambda \stackrel{\mathrm{fdd}}{\longrightarrow} V$). -/
def TendstoFDD {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'}
    (Y : ℝ → PosQuad → Ω → ℝ) (P : Measure Ω) [IsProbabilityMeasure P]
    (V : PosQuad → Ω' → ℝ) (P' : Measure Ω') [IsProbabilityMeasure P'] : Prop :=
  ∀ I : Finset PosQuad,
    TendstoInDistribution (fun lam (ω : Ω) ↦ I.restrict (Y lam · ω)) atTop
      (fun ω' : Ω' ↦ I.restrict (V · ω')) (fun _ ↦ P) P'

theorem tendstoFDD_def {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'}
    (Y : ℝ → PosQuad → Ω → ℝ) (P : Measure Ω) [IsProbabilityMeasure P]
    (V : PosQuad → Ω' → ℝ) (P' : Measure Ω') [IsProbabilityMeasure P'] :
    TendstoFDD Y P V P' =
      ∀ I : Finset PosQuad,
        TendstoInDistribution (fun lam (ω : Ω) ↦ I.restrict (Y lam · ω)) atTop
          (fun ω' : Ω' ↦ I.restrict (V · ω')) (fun _ ↦ P) P' := rfl

/-- Equality of finite-dimensional distributions ($V_1 \stackrel{\mathrm{fdd}}{=} V_2$). -/
def EqFDD {Ω₁ Ω₂ : Type*} {mΩ₁ : MeasurableSpace Ω₁} {mΩ₂ : MeasurableSpace Ω₂}
    (V₁ : PosQuad → Ω₁ → ℝ) (P₁ : Measure Ω₁)
    (V₂ : PosQuad → Ω₂ → ℝ) (P₂ : Measure Ω₂) : Prop :=
  ∀ I : Finset PosQuad,
    P₁.map (fun ω ↦ I.restrict (V₁ · ω)) = P₂.map (fun ω ↦ I.restrict (V₂ · ω))

theorem eqFDD_def {Ω₁ Ω₂ : Type*} {mΩ₁ : MeasurableSpace Ω₁} {mΩ₂ : MeasurableSpace Ω₂}
    (V₁ : PosQuad → Ω₁ → ℝ) (P₁ : Measure Ω₁)
    (V₂ : PosQuad → Ω₂ → ℝ) (P₂ : Measure Ω₂) :
    EqFDD V₁ P₁ V₂ P₂ =
      ∀ I : Finset PosQuad,
        P₁.map (fun ω ↦ I.restrict (V₁ · ω)) = P₂.map (fun ω ↦ I.restrict (V₂ · ω)) := rfl

/-- Non-triviality of a random field on $\mathbb{R}^2_+$ (not identically zero almost surely). -/
def IsNontrivialRF {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (V : PosQuad → Ω → ℝ) (P : Measure Ω) : Prop :=
  ∃ x : PosQuad, P.map (V x) ≠ Measure.dirac 0

theorem isNontrivialRF_def {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (V : PosQuad → Ω → ℝ) (P : Measure Ω) :
    IsNontrivialRF V P = ∃ x : PosQuad, P.map (V x) ≠ Measure.dirac 0 := rfl

/-- Definition 1 (`\label{deftrans}`): a stationary random field $X$ on $\mathbb{Z}^2$ exhibits
scaling transition at $\gamma_0 > 0$ if non-trivial scaling limits $V_\gamma$ exist for every
$\gamma > 0$, agree in fdd with $V_+$ for $\gamma > \gamma_0$ and with $V_-$ for
$0 < \gamma < \gamma_0$ (for suitable normalizations $d_{\lambda,\gamma}$), and
$V_+ \stackrel{\mathrm{fdd}}{\neq} a V_-$ for every $a > 0$. -/
def ExhibitsScalingTransition {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) [IsProbabilityMeasure P] (X : (ℤ × ℤ) → Ω → ℝ) : Prop :=
  (∀ gamma : ℝ, 0 < gamma →
    ∃ (d : ℝ → ℝ) (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω')
      (_ : IsProbabilityMeasure P') (V : PosQuad → Ω' → ℝ),
      IsNontrivialRF V P' ∧
      TendstoFDD (fun lam x ω ↦ (d lam)⁻¹ * partialSum X lam gamma x ω) P V P') ∧
  ∃ (gamma₀ : ℝ) (Ωp Ωm : Type) (_ : MeasurableSpace Ωp) (_ : MeasurableSpace Ωm)
    (Pp : Measure Ωp) (Pm : Measure Ωm) (_ : IsProbabilityMeasure Pp)
    (_ : IsProbabilityMeasure Pm) (Vp : PosQuad → Ωp → ℝ) (Vm : PosQuad → Ωm → ℝ),
    0 < gamma₀ ∧ IsNontrivialRF Vp Pp ∧ IsNontrivialRF Vm Pm ∧
    (∀ gamma : ℝ, gamma₀ < gamma →
      ∃ d : ℝ → ℝ,
        TendstoFDD (fun lam x ω ↦ (d lam)⁻¹ * partialSum X lam gamma x ω) P Vp Pp) ∧
    (∀ gamma : ℝ, 0 < gamma → gamma < gamma₀ →
      ∃ d : ℝ → ℝ,
        TendstoFDD (fun lam x ω ↦ (d lam)⁻¹ * partialSum X lam gamma x ω) P Vm Pm) ∧
    (∀ a : ℝ, 0 < a → ¬ EqFDD Vp Pp (fun x ω ↦ a * Vm x ω) Pm)

/-- Definition 2(i) (`\label{Vss}`): $(\gamma, H)$-self-similarity of a random field on
$\mathbb{R}^2_+$. -/
def IsGammaSelfSimilar {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (gamma H : ℝ) (V : PosQuad → Ω → ℝ) (P : Measure Ω) : Prop :=
  ∀ lam : ℝ, ∀ hlam : 0 < lam,
    EqFDD
      (fun x ω ↦ V (mkPosQuad (lam * x.1.1) (lam ^ gamma * x.1.2)
        (mul_pos hlam x.2.1) (mul_pos (Real.rpow_pos_of_pos hlam gamma) x.2.2)) ω)
      P
      (fun x ω ↦ lam ^ H * V x ω) P

/-- Definition 2(ii) (`\label{Vmss}`): $(H_1, H_2)$-multi-self-similarity of a random field on
$\mathbb{R}^2_+$. -/
def IsMultiSelfSimilar {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (H₁ H₂ : ℝ) (V : PosQuad → Ω → ℝ) (P : Measure Ω) : Prop :=
  ∀ lam₁ lam₂ : ℝ, ∀ hlam₁ : 0 < lam₁, ∀ hlam₂ : 0 < lam₂,
    EqFDD
      (fun x ω ↦ V (mkPosQuad (lam₁ * x.1.1) (lam₂ * x.1.2)
        (mul_pos hlam₁ x.2.1) (mul_pos hlam₂ x.2.2)) ω)
      P
      (fun x ω ↦ lam₁ ^ H₁ * lam₂ ^ H₂ * V x ω) P

/-- $(H_1, H_2)$-multi-self-similarity implies $(\gamma, H_1 + \gamma H_2)$-self-similarity for
every $\gamma > 0$. -/
theorem IsMultiSelfSimilar.isGammaSelfSimilar {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {H₁ H₂ gamma : ℝ} {V : PosQuad → Ω → ℝ} {P : Measure Ω}
    (hV : IsMultiSelfSimilar H₁ H₂ V P) (_ : 0 < gamma) :
    IsGammaSelfSimilar gamma (H₁ + gamma * H₂) V P := by
  intro lam hlam I
  have h1 := hV lam (lam ^ gamma) hlam (Real.rpow_pos_of_pos hlam gamma) I
  have hpow : lam ^ (H₁ + gamma * H₂) = lam ^ H₁ * (lam ^ gamma) ^ H₂ := by
    rw [Real.rpow_add hlam, Real.rpow_mul hlam.le]
  simpa only [hpow] using h1

/-- One-dimensional Fractional Brownian Motion covariance kernel $r_H(x, y)$ extended to $H = 0$
(`defFBS`, `\eqref{FBScov}`). -/
noncomputable def fbsKernel1D (H x y : ℝ) : ℝ :=
  if H = 0 then
    if x = y then 1 else 1 / 2
  else
    (1 / 2 : ℝ) * (|x| ^ (2 * H) + |y| ^ (2 * H) - |x - y| ^ (2 * H))

theorem fbsKernel1D_def (H x y : ℝ) :
    fbsKernel1D H x y =
      if H = 0 then
        if x = y then 1 else 1 / 2
      else
        (1 / 2 : ℝ) * (|x| ^ (2 * H) + |y| ^ (2 * H) - |x - y| ^ (2 * H)) := rfl

@[simp]
theorem fbsKernel1D_zero (x y : ℝ) :
    fbsKernel1D 0 x y = if x = y then 1 else 1 / 2 := by
  simp [fbsKernel1D_def]

theorem fbsKernel1D_of_ne_zero {H : ℝ} (hH : H ≠ 0) (x y : ℝ) :
    fbsKernel1D H x y = (1 / 2 : ℝ) * (|x| ^ (2 * H) + |y| ^ (2 * H) - |x - y| ^ (2 * H)) := by
  simp [fbsKernel1D_def, hH]

theorem fbsKernel1D_pos_eq_fbmCov {H : ℝ} (hH : 0 < H) (x y : ℝ≥0) :
    fbsKernel1D H (x : ℝ) (y : ℝ) = fbmCov H x y := by
  rw [fbsKernel1D_of_ne_zero hH.ne', fbmCov_apply,
    abs_of_nonneg x.coe_nonneg, abs_of_nonneg y.coe_nonneg, abs_sub_comm]

/-- Two-dimensional Fractional Brownian Sheet covariance kernel
$K_{H_1, H_2}(\mathbf{x}, \mathbf{y}) = r_{H_1}(x_1, y_1) r_{H_2}(x_2, y_2)$
(`defFBS`). -/
noncomputable def fbsKernel2D (H₁ H₂ : ℝ) (x y : PosQuad) : ℝ :=
  fbsKernel1D H₁ x.1.1 y.1.1 * fbsKernel1D H₂ x.1.2 y.1.2

theorem fbsKernel2D_def (H₁ H₂ : ℝ) (x y : PosQuad) :
    fbsKernel2D H₁ H₂ x y = fbsKernel1D H₁ x.1.1 y.1.1 * fbsKernel1D H₂ x.1.2 y.1.2 := rfl

/-- The 1D kernel $r_H$ on $(0, \infty)$ is positive semidefinite for all $H \in [0, 1]$. -/
theorem isCovarianceKernel_fbsKernel1D_pos {H : ℝ} (hH0 : 0 ≤ H) (hH1 : H ≤ 1) :
    IsCovarianceKernel (fun x y : {r : ℝ // 0 < r} ↦ fbsKernel1D H x.1 y.1) := by
  rcases eq_or_lt_of_le hH0 with rfl | hHpos
  · intro I
    have hsplit : (Matrix.of fun i j : I ↦ fbsKernel1D 0 i.1.1 j.1.1) =
        (Matrix.of fun _ _ : I ↦ (1 / 2 : ℝ)) +
        (1 / 2 : ℝ) • (1 : Matrix I I ℝ) := by
      ext i j
      simp only [fbsKernel1D_zero, Matrix.add_apply, Matrix.of_apply, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul]
      by_cases hij : i.1.1 = j.1.1
      · have hij' : i = j := Subtype.ext (Subtype.ext hij)
        simp only [hij', ↓reduceIte]
        norm_num
      · have hij' : i ≠ j := fun h ↦ hij (congrArg (fun z : I ↦ z.1.1) h)
        simp only [hij, hij', ↓reduceIte, mul_zero, add_zero]
    rw [hsplit]
    exact (isCovarianceKernel_const (by norm_num : (0 : ℝ) ≤ 1 / 2) I).add
      (Matrix.PosSemidef.one.smul (by norm_num : (0 : ℝ) ≤ 1 / 2))
  · have hK := (isCovarianceKernel_fbmCov hHpos hH1).comp
      (fun x : {r : ℝ // 0 < r} ↦ (⟨x.1, x.2.le⟩ : ℝ≥0))
    intro I
    have hMat : (Matrix.of fun i j : I ↦ fbsKernel1D H i.1.1 j.1.1) =
        Matrix.of fun i j : I ↦ fbmCov H ⟨i.1.1, i.1.2.le⟩ ⟨j.1.1, j.1.2.le⟩ := by
      ext i j
      exact fbsKernel1D_pos_eq_fbmCov hHpos ⟨i.1.1, i.1.2.le⟩ ⟨j.1.1, j.1.2.le⟩
    rw [hMat]
    exact hK I

/-- Definition 3 (`defFBS`): the Fractional Brownian Sheet covariance kernel $K_{H_1,H_2}$ is a
valid covariance kernel on $\mathbb{R}^2_+$ for every $(H_1, H_2) \in [0, 1]^2$. -/
theorem isCovarianceKernel_fbsKernel2D {H₁ H₂ : ℝ}
    (hH₁0 : 0 ≤ H₁) (hH₁1 : H₁ ≤ 1) (hH₂0 : 0 ≤ H₂) (hH₂1 : H₂ ≤ 1) :
    IsCovarianceKernel (fbsKernel2D H₁ H₂) := by
  intro I
  have hM₁ : (Matrix.of fun i j : I ↦ fbsKernel1D H₁ i.1.1.1 j.1.1.1).PosSemidef :=
    (isCovarianceKernel_fbsKernel1D_pos hH₁0 hH₁1).comp (fun x : PosQuad ↦ ⟨x.1.1, x.2.1⟩) I
  have hM₂ : (Matrix.of fun i j : I ↦ fbsKernel1D H₂ i.1.1.2 j.1.1.2).PosSemidef :=
    (isCovarianceKernel_fbsKernel1D_pos hH₂0 hH₂1).comp (fun x : PosQuad ↦ ⟨x.1.2, x.2.2⟩) I
  have hHad : (Matrix.of fun i j : I ↦ fbsKernel2D H₁ H₂ i.1 j.1) =
      (Matrix.of fun i j : I ↦ fbsKernel1D H₁ i.1.1.1 j.1.1.1) ⊙
      (Matrix.of fun i j : I ↦ fbsKernel1D H₂ i.1.1.2 j.1.1.2) := by
    ext i j
    rfl
  rw [hHad]
  exact Matrix.PosSemidef.hadamard hM₁ hM₂

/-- Canonical law of the standard Fractional Brownian Sheet $B_{H_1,H_2}$ on $\mathbb{R}^2_+$
for $(H_1, H_2) \in [0, 1]^2$ (`defFBS`). -/
noncomputable def fractionalBrownianSheetLaw {H₁ H₂ : ℝ}
    (hH₁0 : 0 ≤ H₁) (hH₁1 : H₁ ≤ 1) (hH₂0 : 0 ≤ H₂) (hH₂1 : H₂ ≤ 1) :
    Measure (PosQuad → ℝ) :=
  gaussianProcessLaw 0 (fbsKernel2D H₁ H₂)
    (isCovarianceKernel_fbsKernel2D hH₁0 hH₁1 hH₂0 hH₂1)

theorem fractionalBrownianSheetLaw_def {H₁ H₂ : ℝ}
    (hH₁0 : 0 ≤ H₁) (hH₁1 : H₁ ≤ 1) (hH₂0 : 0 ≤ H₂) (hH₂1 : H₂ ≤ 1) :
    fractionalBrownianSheetLaw hH₁0 hH₁1 hH₂0 hH₂1 =
      gaussianProcessLaw 0 (fbsKernel2D H₁ H₂)
        (isCovarianceKernel_fbsKernel2D hH₁0 hH₁1 hH₂0 hH₂1) := rfl

/-- The anisotropic radial function $\rho(\mathbf{x}) := |x_1|^{\upsilon_1} + |x_2|^{\upsilon_2}$
(`\eqref{rhosp}`). -/
noncomputable def anisoRadial (v₁ v₂ : ℝ) (x : ℝ × ℝ) : ℝ :=
  |x.1| ^ v₁ + |x.2| ^ v₂

theorem anisoRadial_def (v₁ v₂ : ℝ) (x : ℝ × ℝ) :
    anisoRadial v₁ v₂ x = |x.1| ^ v₁ + |x.2| ^ v₂ := rfl

@[simp]
theorem anisoRadial_apply (v₁ v₂ x₁ x₂ : ℝ) :
    anisoRadial v₁ v₂ (x₁, x₂) = |x₁| ^ v₁ + |x₂| ^ v₂ := rfl

/-- The anisotropic scaling order $\Upsilon := \frac{1}{\upsilon_1} + \frac{1}{\upsilon_2}$. -/
noncomputable def anisoOrder (v₁ v₂ : ℝ) : ℝ :=
  1 / v₁ + 1 / v₂

theorem anisoOrder_def (v₁ v₂ : ℝ) :
    anisoOrder v₁ v₂ = 1 / v₁ + 1 / v₂ := rfl

/-- Generalized invariance of $L : \mathbb{R}^2_0 \to \mathbb{R}$ under anisotropic dilations
$(\lambda^{1/\upsilon_1} x_1, \lambda^{1/\upsilon_2} x_2)$ (Section 2). -/
def IsGeneralizedInvariant (v₁ v₂ : ℝ) (L : ℝ × ℝ → ℝ) : Prop :=
  ∀ lam : ℝ, 0 < lam → ∀ x : ℝ × ℝ, x ≠ (0, 0) →
    L (lam ^ (1 / v₁) * x.1, lam ^ (1 / v₂) * x.2) = L x

/-- Reflection symmetry $L(-\mathbf{x}) = L(\mathbf{x})$. -/
def IsEven2D (L : ℝ × ℝ → ℝ) : Prop :=
  ∀ x : ℝ × ℝ, L (-x.1, -x.2) = L x

/-- Assumption $(\mathrm{F})_{\mathrm{LRD}}$: spectrum long-range dependence (`\eqref{Fsp1}`). -/
structure AssumptionFLRD (v₁ v₂ : ℝ) (L : ℝ × ℝ → ℝ) (f : ℝ × ℝ → ℝ) : Prop where
  v₁_pos : 0 < v₁
  v₂_pos : 0 < v₂
  upsilon_gt_one : 1 < anisoOrder v₁ v₂
  cont_L : ContinuousOn L {x : ℝ × ℝ | x ≠ (0, 0)}
  pos_L : ∀ x : ℝ × ℝ, x ≠ (0, 0) → 0 < L x
  even_L : IsEven2D L
  inv_L : IsGeneralizedInvariant v₁ v₂ L
  asymp_f : Tendsto (fun x : ℝ × ℝ ↦ f x * anisoRadial v₁ v₂ x / L x)
    (nhdsWithin (0, 0) {x : ℝ × ℝ | x ≠ (0, 0)}) (𝓝 1)
  bdd_away : ∀ delta : ℝ, 0 < delta → ∃ M : ℝ, ∀ x ∈ piBox, delta < l1Norm2 x → f x ≤ M

/-- Assumption $(\mathrm{F})_{\mathrm{ND}}$: spectrum negative dependence (`\eqref{Fsp2}`). -/
structure AssumptionFND (v₁ v₂ : ℝ) (L : ℝ × ℝ → ℝ) (f : ℝ × ℝ → ℝ) : Prop where
  v₁_pos : 0 < v₁
  v₂_pos : 0 < v₂
  cont_f : ContinuousOn f piBox
  cont_L : ContinuousOn L {x : ℝ × ℝ | x ≠ (0, 0)}
  pos_L : ∀ x : ℝ × ℝ, x ≠ (0, 0) → 0 < L x
  even_L : IsEven2D L
  inv_L : IsGeneralizedInvariant v₁ v₂ L
  asymp_f : Tendsto (fun x : ℝ × ℝ ↦ f x / (anisoRadial v₁ v₂ x * L x))
    (nhdsWithin (0, 0) {x : ℝ × ℝ | x ≠ (0, 0)}) (𝓝 1)

/-- Assumption $(\mathrm{F})_{\mathrm{LRND}, 2}$: spectrum long-range negative dependence along
$x_2 \to 0$ (`\eqref{Lmu}`, `\eqref{FLRND}`, `\eqref{LLRND}`). -/
structure AssumptionFLRND2 (v₁ v₂ mu ell : ℝ) (L : ℝ × ℝ → ℝ) (f : ℝ × ℝ → ℝ) : Prop where
  v₁_pos : 0 < v₁
  v₂_pos : 0 < v₂
  upsilon_gt_one : 1 < anisoOrder v₁ v₂
  mu_pos : 0 < mu
  mu_lt_one : mu < 1
  ell_pos : 0 < ell
  cont_L : ContinuousOn L {x : ℝ × ℝ | x ≠ (0, 0)}
  nonneg_L : ∀ x : ℝ × ℝ, x ≠ (0, 0) → 0 ≤ L x
  pos_L_off_axis : ∀ x : ℝ × ℝ, x.2 ≠ 0 → 0 < L x
  even_L : IsEven2D L
  inv_L : IsGeneralizedInvariant v₁ v₂ L
  asymp_L_axis : Tendsto
    (fun x : ℝ × ℝ ↦ L x / (ell * (|x.2| / anisoRadial v₁ v₂ x ^ (1 / v₂)) ^ mu))
    (nhdsWithin (1, 0) {x : ℝ × ℝ | x.2 ≠ 0}) (𝓝 1)
  asymp_f : Tendsto (fun x : ℝ × ℝ ↦ f x * anisoRadial v₁ v₂ x / L x)
    (nhdsWithin (0, 0) {x : ℝ × ℝ | x.2 ≠ 0}) (𝓝 1)
  bdd_away : ∀ delta : ℝ, 0 < delta → ∃ M : ℝ, ∀ x ∈ piBox, delta < l1Norm2 x → f x ≤ M

/-- Hyperbolic spectral density assumption (`\eqref{fhyp}`–`\eqref{Lhyp}`, Theorem 4). -/
structure AssumptionFHyp (v₁ v₂ : ℝ) (L : ℝ × ℝ → ℝ) (f : ℝ × ℝ → ℝ) : Prop where
  v₁_gt_neg_one : -1 < v₁
  v₁_lt_one : v₁ < 1
  v₁_ne_zero : v₁ ≠ 0
  v₂_gt_neg_one : -1 < v₂
  v₂_lt_one : v₂ < 1
  v₂_ne_zero : v₂ ≠ 0
  cont_L : ContinuousOn L {x : ℝ × ℝ | x ≠ (0, 0)}
  pos_L : ∀ x : ℝ × ℝ, x ≠ (0, 0) → 0 < L x
  even_L : IsEven2D L
  inv_L : IsGeneralizedInvariant |v₁| |v₂| L
  asymp_f : Tendsto
    (fun x : ℝ × ℝ ↦ f x / (L x * |x.1| ^ (-v₁) * |x.2| ^ (-v₂)))
    (nhdsWithin (0, 0) {x : ℝ × ℝ | x.1 ≠ 0 ∧ x.2 ≠ 0}) (𝓝 1)
  bdd_axes : ∀ delta : ℝ, 0 < delta →
    ∃ M : ℝ, ∀ x ∈ piBox, x.1 ≠ 0 → x.2 ≠ 0 → delta < l1Norm2 x →
      f x ≤ M * |x.1| ^ (-v₁) * |x.2| ^ (-v₂)

end Papers.arxiv_2301_02015
