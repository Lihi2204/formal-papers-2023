module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu Deng, Andrea R. Nahmod, Haitian Yue,
   "The probabilistic scaling paradigm", arXiv:2308.08411, https://arxiv.org/abs/2308.08411.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Probabilistic Scaling Exponents and Criticality Thresholds

Formalization of Section 2 (`\label{scaling}`, `\label{data}`, `\label{sec:criticality}`, and
Remark 2.1) of Yu Deng, Andrea R. Nahmod, and Haitian Yue, *The Probabilistic Scaling Paradigm*,
`arXiv:2308.08411`, covering spatial regularity levels, criticality regimes, second-iteration
scaling exponents, probabilistic criticality thresholds $s_{pr}$, and deterministic scaling
thresholds $s_{cr}$ for the stochastic heat equation, semilinear wave equation, and semilinear
Schrödinger equation on $\mathbb{T}^d$.

## Main declarations

* **Regularity levels and criticality regimes**:
  `Papers.«arxiv-2308.08411».regularityLevel`, `Papers.«arxiv-2308.08411».alphaOfRegularity`,
  `Papers.«arxiv-2308.08411».regularityEquiv`, `Papers.«arxiv-2308.08411».gibbsRegularity`,
  `Papers.«arxiv-2308.08411».IsSubcriticalExp`, `Papers.«arxiv-2308.08411».IsCriticalExp`,
  `Papers.«arxiv-2308.08411».IsSupercriticalExp`,
  `Papers.«arxiv-2308.08411».criticality_trichotomy`.
* **Parabolic second-iteration scaling**:
  `Papers.«arxiv-2308.08411».heatCountExp`, `Papers.«arxiv-2308.08411».heatModeAmplitudeExp`,
  `Papers.«arxiv-2308.08411».heatIterNormExp`, `Papers.«arxiv-2308.08411».heatProbCritical`,
  `Papers.«arxiv-2308.08411».heatProbCriticalAlpha`.
* **Hyperbolic second-iteration scaling**:
  `Papers.«arxiv-2308.08411».waveCountExp`, `Papers.«arxiv-2308.08411».waveModeAmplitudeExp`,
  `Papers.«arxiv-2308.08411».waveIterNormExp`, `Papers.«arxiv-2308.08411».waveProbCritical`,
  `Papers.«arxiv-2308.08411».waveProbCriticalAlpha`,
  `Papers.«arxiv-2308.08411».wave_two_two_display_offset_discrepancy`.
* **Dispersive second-iteration scaling and deterministic comparison**:
  `Papers.«arxiv-2308.08411».nlsCountExp`, `Papers.«arxiv-2308.08411».nlsModeAmplitudeExp`,
  `Papers.«arxiv-2308.08411».nlsIterNormExp`, `Papers.«arxiv-2308.08411».nlsProbCritical`,
  `Papers.«arxiv-2308.08411».nlsProbCriticalAlpha`,
  `Papers.«arxiv-2308.08411».nlsDetIterNormExp`, `Papers.«arxiv-2308.08411».waveDetIterNormExp`,
  `Papers.«arxiv-2308.08411».nlsDetCritical`, `Papers.«arxiv-2308.08411».waveDetCritical`.

## Source correspondence

* Sections 2.1–2.2 (`\label{scaling}`, `\label{data}`, `\label{sec:criticality}`):
  `regularityLevel`, `alphaOfRegularity`, `regularityEquiv`, `gibbsRegularity`, `IsSubcriticalExp`,
  `IsCriticalExp`, `IsSupercriticalExp`, `criticality_trichotomy`, `criticality_mutually_exclusive`.
* Section 2.2.1 (`\label{secpara}`, `\eqref{sqrt1}`): `heatCountExp`, `heatModeAmplitudeExp`,
  `heatIterNormExp`, `heatProbCritical`, `heatProbCriticalAlpha`,
  `isSubcriticalExp_heatIterNormExp_iff`, `isCriticalExp_heatIterNormExp_iff`,
  `isSupercriticalExp_heatIterNormExp_iff`.
* Section 2.2.2 (`\label{sec:hyperbolic-hhh}`, `\eqref{sqrt2}`): `waveCountExp`,
  `waveModeAmplitudeExp`, `waveIterNormExp`, `waveProbCritical`, `waveProbCriticalAlpha`,
  `wave_two_two_display_offset_discrepancy`, `isSubcriticalExp_waveIterNormExp_iff`,
  `isCriticalExp_waveIterNormExp_iff`, `isSupercriticalExp_waveIterNormExp_iff`.
* Section 2.2.3 (`\label{secdisper}`, `\eqref{sqrt3}`, `\eqref{est:nls}`) and Remark 2.1:
  `nlsCountExp`, `nlsModeAmplitudeExp`, `nlsIterNormExp`, `nlsProbCritical`, `nlsProbCriticalAlpha`,
  `isSubcriticalExp_nlsIterNormExp_iff`, `isCriticalExp_nlsIterNormExp_iff`,
  `isSupercriticalExp_nlsIterNormExp_iff`, `nlsDetIterNormExp`, `waveDetIterNormExp`,
  `nlsDetCritical`, `waveDetCritical`, `nlsProbCritical_lt_nlsDetCritical_iff`,
  `waveProbCritical_lt_waveDetCritical_iff`.
-/

@[expose] public section

namespace Papers.arxiv_2308_08411

private lemma neg_mul_sub_lt_zero_iff {c s s₀ : ℝ} (hc : 0 < c) : -c * (s - s₀) < 0 ↔ s₀ < s :=
  ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩

private lemma neg_mul_sub_eq_zero_iff {c s s₀ : ℝ} (hc : 0 < c) : -c * (s - s₀) = 0 ↔ s = s₀ :=
  ⟨fun h ↦ by nlinarith, fun h ↦ by rw [h, sub_self, mul_zero]⟩

private lemma zero_lt_neg_mul_sub_iff {c s s₀ : ℝ} (hc : 0 < c) : 0 < -c * (s - s₀) ↔ s < s₀ :=
  ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩

private lemma lt_iff_of_sub_eq_div {x y num den : ℝ} (hden : 0 < den)
    (hdiff : y - x = num / den) : x < y ↔ 0 < num := by
  rw [← sub_pos, hdiff, div_pos_iff_of_pos_right hden]

private lemma cast_sub_one_pos {p : ℕ} (hp : 2 ≤ p) : 0 < (p : ℝ) - 1 := by
  linarith [Nat.ofNat_le_cast (α := ℝ).mpr hp]

/-! ### Section 2.1–2.2: Regularity levels, Gibbs regularity, and criticality regimes -/

/-- Spatial regularity level $s = \alpha + 1 - d / 2$ of the linear evolution on $\mathbb{T}^d$
associated with Fourier decay exponent $\alpha \in \mathbb{R}$. -/
noncomputable def regularityLevel (d : ℕ) (α : ℝ) : ℝ := α + 1 - (d : ℝ) / 2
theorem regularityLevel_def (d : ℕ) (α : ℝ) : regularityLevel d α = α + 1 - (d : ℝ) / 2 := rfl

/-- Inverse map recovering the Fourier decay parameter $\alpha = s - 1 + d / 2$ from a target
spatial regularity level $s \in \mathbb{R}$ in dimension $d$. -/
noncomputable def alphaOfRegularity (d : ℕ) (s : ℝ) : ℝ := s - 1 + (d : ℝ) / 2
theorem alphaOfRegularity_def (d : ℕ) (s : ℝ) : alphaOfRegularity d s = s - 1 + (d : ℝ) / 2 := rfl

@[simp, grind =]
theorem regularityLevel_alphaOfRegularity (d : ℕ) (s : ℝ) :
    regularityLevel d (alphaOfRegularity d s) = s := by
  simp only [regularityLevel, alphaOfRegularity]; ring

@[simp, grind =]
theorem alphaOfRegularity_regularityLevel (d : ℕ) (α : ℝ) :
    alphaOfRegularity d (regularityLevel d α) = α := by
  simp only [regularityLevel, alphaOfRegularity]; ring

@[simp, grind =]
theorem regularityLevel_add_half_dim (d : ℕ) (α : ℝ) :
    regularityLevel d α + (d : ℝ) / 2 = α + 1 := by
  simp only [regularityLevel]; ring

theorem regularityLevel_sub_regularityLevel (d : ℕ) (α₁ α₂ : ℝ) :
    regularityLevel d α₁ - regularityLevel d α₂ = α₁ - α₂ := by
  simp only [regularityLevel]; ring

@[simp, grind =]
theorem regularityLevel_le_regularityLevel_iff {d : ℕ} {α₁ α₂ : ℝ} :
    regularityLevel d α₁ ≤ regularityLevel d α₂ ↔ α₁ ≤ α₂ := by
  simp only [regularityLevel]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

@[simp, grind =]
theorem regularityLevel_lt_regularityLevel_iff {d : ℕ} {α₁ α₂ : ℝ} :
    regularityLevel d α₁ < regularityLevel d α₂ ↔ α₁ < α₂ := by
  simp only [regularityLevel]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

@[simp, grind =]
theorem regularityLevel_inj {d : ℕ} {α₁ α₂ : ℝ} :
    regularityLevel d α₁ = regularityLevel d α₂ ↔ α₁ = α₂ := by
  simp only [regularityLevel]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Order isomorphism $\mathbb{R} \simeq_o \mathbb{R}$ between the Fourier decay parameter $\alpha$
and the spatial regularity level $s = \alpha + 1 - d / 2$ in dimension $d$. -/
noncomputable def regularityEquiv (d : ℕ) : ℝ ≃o ℝ where
  toFun := regularityLevel d
  invFun := alphaOfRegularity d
  left_inv := alphaOfRegularity_regularityLevel d
  right_inv := regularityLevel_alphaOfRegularity d
  map_rel_iff' := regularityLevel_le_regularityLevel_iff

@[simp, grind =]
theorem regularityEquiv_apply (d : ℕ) (α : ℝ) : regularityEquiv d α = regularityLevel d α := rfl

@[simp, grind =]
theorem regularityEquiv_symm_apply (d : ℕ) (s : ℝ) :
    (regularityEquiv d).symm s = alphaOfRegularity d s := rfl

/-- Critical Sobolev regularity $s_G = 1 - d / 2$ of the Gaussian free field ($\alpha = 0$) and
associated Gibbs measure on $\mathbb{T}^d$. -/
noncomputable def gibbsRegularity (d : ℕ) : ℝ := 1 - (d : ℝ) / 2
theorem gibbsRegularity_def (d : ℕ) : gibbsRegularity d = 1 - (d : ℝ) / 2 := rfl

@[simp, grind =]
theorem regularityLevel_zero (d : ℕ) : regularityLevel d 0 = gibbsRegularity d := by
  simp only [regularityLevel, gibbsRegularity]; ring

@[simp, grind =]
theorem alphaOfRegularity_gibbsRegularity (d : ℕ) :
    alphaOfRegularity d (gibbsRegularity d) = 0 := by
  rw [← regularityLevel_zero, alphaOfRegularity_regularityLevel]

/-- A dyadic frequency-$N$ second-iteration norm exponent $\gamma$ is probabilistically subcritical
when $\gamma < 0$ (the second iteration decays as $N^\gamma \to 0$ as $N \to \infty$). -/
def IsSubcriticalExp (γ : ℝ) : Prop := γ < 0
theorem isSubcriticalExp_def (γ : ℝ) : IsSubcriticalExp γ = (γ < 0) := rfl
@[simp, grind =] theorem isSubcriticalExp_iff {γ : ℝ} : IsSubcriticalExp γ ↔ γ < 0 := Iff.rfl

/-- A dyadic frequency-$N$ second-iteration norm exponent $\gamma$ is probabilistically critical
when $\gamma = 0$ (the second iteration has scale-invariant order $N^0 = 1$). -/
def IsCriticalExp (γ : ℝ) : Prop := γ = 0
theorem isCriticalExp_def (γ : ℝ) : IsCriticalExp γ = (γ = 0) := rfl
@[simp, grind =] theorem isCriticalExp_iff {γ : ℝ} : IsCriticalExp γ ↔ γ = 0 := Iff.rfl

/-- A dyadic frequency-$N$ second-iteration norm exponent $\gamma$ is probabilistically
supercritical when $0 < \gamma$ (the second iteration grows as $N^\gamma \to \infty$). -/
def IsSupercriticalExp (γ : ℝ) : Prop := 0 < γ
theorem isSupercriticalExp_def (γ : ℝ) : IsSupercriticalExp γ = (0 < γ) := rfl
@[simp, grind =] theorem isSupercriticalExp_iff {γ : ℝ} : IsSupercriticalExp γ ↔ 0 < γ := Iff.rfl

/-- Every real second-iteration exponent $\gamma$ is subcritical, critical, or supercritical. -/
theorem criticality_trichotomy (γ : ℝ) :
    IsSubcriticalExp γ ∨ IsCriticalExp γ ∨ IsSupercriticalExp γ :=
  lt_trichotomy γ 0

/-- The subcritical, critical, and supercritical regimes are pairwise mutually exclusive. -/
theorem criticality_mutually_exclusive (γ : ℝ) :
    ¬(IsSubcriticalExp γ ∧ IsCriticalExp γ) ∧
      ¬(IsSubcriticalExp γ ∧ IsSupercriticalExp γ) ∧
      ¬(IsCriticalExp γ ∧ IsSupercriticalExp γ) := by
  simp only [isSubcriticalExp_iff, isCriticalExp_iff, isSupercriticalExp_iff]
  refine ⟨?_, ?_, ?_⟩ <;> rintro ⟨h₁, h₂⟩ <;> linarith

/-! ### Section 2.2.1: Parabolic scaling (stochastic heat equation) -/

/-- Parabolic space-time lattice counting exponent $(d + 2)(p - 1)$ for $(p - 1)$ free space-time
frequencies $(k_q, \ell_q) \in \mathbb{Z}^{d + 1}$ with $|k_q| \sim N$ and $|\ell_q| \sim N^2$. -/
noncomputable def heatCountExp (d p : ℕ) : ℝ := ((d : ℝ) + 2) * ((p : ℝ) - 1)
theorem heatCountExp_def (d p : ℕ) : heatCountExp d p = ((d : ℝ) + 2) * ((p : ℝ) - 1) := rfl

/-- High-high-to-high Fourier mode amplitude exponent
$-p \alpha - 2 p - 2 + (d + 2)(p - 1) / 2$ of the second iteration $|X_{k, \ell}|$ for the
stochastic heat equation at $|k_q| \sim |k| \sim N$ and $|\ell_q| \sim |\ell| \sim N^2$. -/
noncomputable def heatModeAmplitudeExp (d p : ℕ) (α : ℝ) : ℝ :=
  -(p : ℝ) * α - 2 * (p : ℝ) - 2 + ((d : ℝ) + 2) * ((p : ℝ) - 1) / 2
theorem heatModeAmplitudeExp_def (d p : ℕ) (α : ℝ) :
    heatModeAmplitudeExp d p α =
      -(p : ℝ) * α - 2 * (p : ℝ) - 2 + ((d : ℝ) + 2) * ((p : ℝ) - 1) / 2 := rfl

/-- Derivation of `heatModeAmplitudeExp` from outer parabolic factor $(1 + |k|^2 + |\ell|)^{-1}
\sim N^{-2}$ and Gaussian square-root cancellation over `heatCountExp d p` terms of size
$N^{-2(\alpha + 2)}$. -/
theorem heatModeAmplitudeExp_eq_sqrt_cancel (d p : ℕ) (α : ℝ) :
    heatModeAmplitudeExp d p α = -2 + (heatCountExp d p - 2 * (p : ℝ) * (α + 2)) / 2 := by
  simp only [heatModeAmplitudeExp, heatCountExp]; ring

/-- High-high-to-high $C_t^0 C_x^s$ norm exponent of the second iteration $u_{\mathrm{iter}}$ for
the stochastic heat equation. -/
noncomputable def heatIterNormExp (d p : ℕ) (α : ℝ) : ℝ :=
  heatModeAmplitudeExp d p α + regularityLevel d α + (d : ℝ) / 2 + 1
theorem heatIterNormExp_def (d p : ℕ) (α : ℝ) :
    heatIterNormExp d p α =
      heatModeAmplitudeExp d p α + regularityLevel d α + (d : ℝ) / 2 + 1 := rfl

/-- Closed-form expression of `heatIterNormExp` in terms of $\alpha$:
$-(p - 1)\alpha - 2 + (d - 2)(p - 1) / 2$. -/
theorem heatIterNormExp_eq_alpha (d p : ℕ) (α : ℝ) :
    heatIterNormExp d p α =
      -((p : ℝ) - 1) * α - 2 + ((d : ℝ) - 2) * ((p : ℝ) - 1) / 2 := by
  simp only [heatIterNormExp, heatModeAmplitudeExp, regularityLevel]; ring

/-- Dimension-independent reformulation of `heatIterNormExp` in terms of $s = \alpha + 1 - d / 2$:
$-(p - 1) s - 2$. -/
theorem heatIterNormExp_eq_regularityLevel (d p : ℕ) (α : ℝ) :
    heatIterNormExp d p α = -((p : ℝ) - 1) * regularityLevel d α - 2 := by
  simp only [heatIterNormExp, heatModeAmplitudeExp, regularityLevel]; ring

/-- Probabilistic scaling critical regularity $s_{pr} = -2 / (p - 1)$ for the stochastic heat
equation with $p$-th order polynomial nonlinearity. -/
noncomputable def heatProbCritical (p : ℕ) : ℝ := -2 / ((p : ℝ) - 1)
theorem heatProbCritical_def (p : ℕ) : heatProbCritical p = -2 / ((p : ℝ) - 1) := rfl

/-- Probabilistic scaling critical noise decay parameter
$\alpha_{pr} = d / 2 - 1 - 2 / (p - 1)$ for the stochastic heat equation. -/
noncomputable def heatProbCriticalAlpha (d p : ℕ) : ℝ := (d : ℝ) / 2 - 1 - 2 / ((p : ℝ) - 1)
theorem heatProbCriticalAlpha_def (d p : ℕ) :
    heatProbCriticalAlpha d p = (d : ℝ) / 2 - 1 - 2 / ((p : ℝ) - 1) := rfl

@[simp, grind =]
theorem regularityLevel_heatProbCriticalAlpha (d p : ℕ) :
    regularityLevel d (heatProbCriticalAlpha d p) = heatProbCritical p := by
  simp only [regularityLevel, heatProbCriticalAlpha, heatProbCritical]; ring

@[simp, grind =]
theorem alphaOfRegularity_heatProbCritical (d p : ℕ) :
    alphaOfRegularity d (heatProbCritical p) = heatProbCriticalAlpha d p := by
  simp only [alphaOfRegularity, heatProbCritical, heatProbCriticalAlpha]; ring

/-- Factored form $-(p - 1)(s - s_{pr})$ of `heatIterNormExp` for $p \ge 2$. -/
theorem heatIterNormExp_eq_factored {d p : ℕ} (hp : 2 ≤ p) (α : ℝ) :
    heatIterNormExp d p α = -((p : ℝ) - 1) * (regularityLevel d α - heatProbCritical p) := by
  have hp1 : (p : ℝ) - 1 ≠ 0 := ne_of_gt (cast_sub_one_pos hp)
  rw [heatIterNormExp_eq_regularityLevel, heatProbCritical]; field_simp [hp1]; ring

/-- For $p \ge 2$, the stochastic heat equation is probabilistically subcritical iff
$s > -2 / (p - 1)$. -/
theorem isSubcriticalExp_heatIterNormExp_iff {d p : ℕ} (hp : 2 ≤ p) {α : ℝ} :
    IsSubcriticalExp (heatIterNormExp d p α) ↔ heatProbCritical p < regularityLevel d α := by
  rw [isSubcriticalExp_iff, heatIterNormExp_eq_factored hp]
  exact neg_mul_sub_lt_zero_iff (cast_sub_one_pos hp)

theorem isSubcriticalExp_heatIterNormExp_iff_alpha {d p : ℕ} (hp : 2 ≤ p) {α : ℝ} :
    IsSubcriticalExp (heatIterNormExp d p α) ↔ heatProbCriticalAlpha d p < α := by
  rw [isSubcriticalExp_heatIterNormExp_iff hp, ← regularityLevel_heatProbCriticalAlpha d p,
    regularityLevel_lt_regularityLevel_iff]

/-- For $p \ge 2$, the stochastic heat equation is probabilistically critical iff
$s = -2 / (p - 1)$. -/
theorem isCriticalExp_heatIterNormExp_iff {d p : ℕ} (hp : 2 ≤ p) {α : ℝ} :
    IsCriticalExp (heatIterNormExp d p α) ↔ regularityLevel d α = heatProbCritical p := by
  rw [isCriticalExp_iff, heatIterNormExp_eq_factored hp]
  exact neg_mul_sub_eq_zero_iff (cast_sub_one_pos hp)

theorem isCriticalExp_heatIterNormExp_iff_alpha {d p : ℕ} (hp : 2 ≤ p) {α : ℝ} :
    IsCriticalExp (heatIterNormExp d p α) ↔ α = heatProbCriticalAlpha d p := by
  rw [isCriticalExp_heatIterNormExp_iff hp, ← regularityLevel_heatProbCriticalAlpha d p,
    regularityLevel_inj]

/-- For $p \ge 2$, the stochastic heat equation is probabilistically supercritical iff
$s < -2 / (p - 1)$. -/
theorem isSupercriticalExp_heatIterNormExp_iff {d p : ℕ} (hp : 2 ≤ p) {α : ℝ} :
    IsSupercriticalExp (heatIterNormExp d p α) ↔ regularityLevel d α < heatProbCritical p := by
  rw [isSupercriticalExp_iff, heatIterNormExp_eq_factored hp]
  exact zero_lt_neg_mul_sub_iff (cast_sub_one_pos hp)

theorem isSupercriticalExp_heatIterNormExp_iff_alpha {d p : ℕ} (hp : 2 ≤ p) {α : ℝ} :
    IsSupercriticalExp (heatIterNormExp d p α) ↔ α < heatProbCriticalAlpha d p := by
  rw [isSupercriticalExp_heatIterNormExp_iff hp, ← regularityLevel_heatProbCriticalAlpha d p,
    regularityLevel_lt_regularityLevel_iff]

/-! ### Section 2.2.2: Hyperbolic scaling (nonlinear wave equation) -/

/-- Fixed-$\Omega$ high-high-to-high lattice counting exponent for $k_1 + \cdots + k_p = k$ with
$|k_q| \sim |k| \sim N$ in the nonlinear wave equation: $1$ when $(d, p) = (1, 2)$, $3 / 2$ when
$(d, p) = (2, 2)$, and $d(p - 1) - 1$ otherwise. -/
noncomputable def waveCountExp (d p : ℕ) : ℝ :=
  if p = 2 ∧ d = 1 then 1 else if p = 2 ∧ d = 2 then (3 / 2 : ℝ) else (d : ℝ) * ((p : ℝ) - 1) - 1
theorem waveCountExp_def (d p : ℕ) :
    waveCountExp d p =
      if p = 2 ∧ d = 1 then 1
      else if p = 2 ∧ d = 2 then (3 / 2 : ℝ)
      else (d : ℝ) * ((p : ℝ) - 1) - 1 := rfl

@[simp, grind =] theorem waveCountExp_one_two : waveCountExp 1 2 = 1 := by simp [waveCountExp]
@[simp, grind =] theorem waveCountExp_two_two : waveCountExp 2 2 = 3 / 2 := by simp [waveCountExp]

theorem waveCountExp_of_not_low_quad {d p : ℕ} (h1 : ¬(p = 2 ∧ d = 1)) (h2 : ¬(p = 2 ∧ d = 2)) :
    waveCountExp d p = (d : ℝ) * ((p : ℝ) - 1) - 1 := by simp [waveCountExp, h1, h2]

/-- High-high-to-high Fourier mode amplitude exponent of $|X_k|$ for the nonlinear wave equation,
derived from outer factor $\langle k \rangle^{-1} \sim N^{-1}$ times the square root of
`waveCountExp d p` resonant terms of size $\langle k_q \rangle^{-2\alpha - 2}$. -/
noncomputable def waveModeAmplitudeExp (d p : ℕ) (α : ℝ) : ℝ :=
  -1 + (waveCountExp d p - 2 * (p : ℝ) * (α + 1)) / 2
theorem waveModeAmplitudeExp_def (d p : ℕ) (α : ℝ) :
    waveModeAmplitudeExp d p α = -1 + (waveCountExp d p - 2 * (p : ℝ) * (α + 1)) / 2 := rfl

/-- For $(d, p) \notin \{(1, 2), (2, 2)\}$, `waveModeAmplitudeExp` equals
$-p(\alpha + 1) + d(p - 1) / 2 - 3 / 2$. -/
theorem waveModeAmplitudeExp_of_not_low_quad {d p : ℕ}
    (h1 : ¬(p = 2 ∧ d = 1)) (h2 : ¬(p = 2 ∧ d = 2)) (α : ℝ) :
    waveModeAmplitudeExp d p α =
      -(p : ℝ) * (α + 1) + (d : ℝ) * ((p : ℝ) - 1) / 2 - 3 / 2 := by
  rw [waveModeAmplitudeExp, waveCountExp_of_not_low_quad h1 h2]; ring

/-- For $d = 1, p = 2$, `waveModeAmplitudeExp 1 2 α` equals
$-2(\alpha + 1) + 1 \cdot (2 - 1) / 2 - 1$. -/
theorem waveModeAmplitudeExp_one_two (α : ℝ) :
    waveModeAmplitudeExp 1 2 α = -(2 : ℝ) * (α + 1) + (1 : ℝ) * ((2 : ℝ) - 1) / 2 - 1 := by
  rw [waveModeAmplitudeExp, waveCountExp_one_two]; norm_num; ring

/-- For $d = 2, p = 2$, the 2D wave counting exponent $3 / 2$ yields mode amplitude exponent
$-2(\alpha + 1) + 2 \cdot (2 - 1) / 2 - 5 / 4$. -/
theorem waveModeAmplitudeExp_two_two (α : ℝ) :
    waveModeAmplitudeExp 2 2 α = -(2 : ℝ) * (α + 1) + (2 : ℝ) * ((2 : ℝ) - 1) / 2 - 5 / 4 := by
  rw [waveModeAmplitudeExp, waveCountExp_two_two]; norm_num; ring

/-- High-high-to-high $C_t^0 H_x^s$ (and $C_t^0 C_x^s$) norm exponent of the second iteration
$u_{\mathrm{iter}}$ for the nonlinear wave equation. -/
noncomputable def waveIterNormExp (d p : ℕ) (α : ℝ) : ℝ :=
  waveModeAmplitudeExp d p α + regularityLevel d α + (d : ℝ) / 2
theorem waveIterNormExp_def (d p : ℕ) (α : ℝ) :
    waveIterNormExp d p α = waveModeAmplitudeExp d p α + regularityLevel d α + (d : ℝ) / 2 := rfl

/-- For $(d, p) \notin \{(1, 2), (2, 2)\}$, `waveIterNormExp` equals
$-(p - 1)\alpha + (d - 2)(p - 1) / 2 - 3 / 2 = -(p - 1)s - 3 / 2$. -/
theorem waveIterNormExp_of_not_low_quad {d p : ℕ}
    (h1 : ¬(p = 2 ∧ d = 1)) (h2 : ¬(p = 2 ∧ d = 2)) (α : ℝ) :
    waveIterNormExp d p α =
        -((p : ℝ) - 1) * α + ((d : ℝ) - 2) * ((p : ℝ) - 1) / 2 - 3 / 2 ∧
      waveIterNormExp d p α = -((p : ℝ) - 1) * regularityLevel d α - 3 / 2 := by
  rw [waveIterNormExp, waveModeAmplitudeExp_of_not_low_quad h1 h2, regularityLevel]
  exact ⟨by ring, by ring⟩

/-- Witness for the $d = 2, p = 2$ mode-amplitude constant: `waveIterNormExp 2 2 α` equals
$-s - 5 / 4$ (vanishing at $s = -5 / 4$), whereas replacing $-5 / 4$ by $-1$ in the mode amplitude
would give $-s - 1$ (vanishing at $s = -1 \ne -5 / 4$). -/
theorem wave_two_two_display_offset_discrepancy (α : ℝ) :
    waveIterNormExp 2 2 α = -regularityLevel 2 α - 5 / 4 ∧
      (-(2 : ℝ) * (α + 1) + (2 : ℝ) * ((2 : ℝ) - 1) / 2 - 1) +
        regularityLevel 2 α + (2 : ℝ) / 2 = -regularityLevel 2 α - 1 := by
  rw [waveIterNormExp, waveModeAmplitudeExp_two_two, regularityLevel]
  constructor <;> norm_num <;> ring

/-- Probabilistic scaling critical regularity $s_{pr}$ for the nonlinear wave equation: $-1$ for
$(d, p) = (1, 2)$, $-5 / 4$ for $(d, p) = (2, 2)$, and $-3 / (2(p - 1))$ otherwise. -/
noncomputable def waveProbCritical (d p : ℕ) : ℝ :=
  if p = 2 ∧ d = 1 then -1
  else if p = 2 ∧ d = 2 then -(5 / 4 : ℝ)
  else -(3 : ℝ) / (2 * ((p : ℝ) - 1))
theorem waveProbCritical_def (d p : ℕ) :
    waveProbCritical d p =
      if p = 2 ∧ d = 1 then -1
      else if p = 2 ∧ d = 2 then -(5 / 4 : ℝ)
      else -(3 : ℝ) / (2 * ((p : ℝ) - 1)) := rfl

@[simp, grind =] theorem waveProbCritical_one_two : waveProbCritical 1 2 = -1 := by
  simp [waveProbCritical]
@[simp, grind =] theorem waveProbCritical_two_two : waveProbCritical 2 2 = -(5 / 4 : ℝ) := by
  simp [waveProbCritical]

theorem waveProbCritical_of_not_low_quad {d p : ℕ}
    (h1 : ¬(p = 2 ∧ d = 1)) (h2 : ¬(p = 2 ∧ d = 2)) :
    waveProbCritical d p = -(3 : ℝ) / (2 * ((p : ℝ) - 1)) := by simp [waveProbCritical, h1, h2]

/-- Probabilistic scaling critical initial-data decay parameter $\alpha_{pr} = s_{pr} - 1 + d / 2$
for the nonlinear wave equation. -/
noncomputable def waveProbCriticalAlpha (d p : ℕ) : ℝ := alphaOfRegularity d (waveProbCritical d p)
theorem waveProbCriticalAlpha_def (d p : ℕ) :
    waveProbCriticalAlpha d p = alphaOfRegularity d (waveProbCritical d p) := rfl

@[simp, grind =]
theorem regularityLevel_waveProbCriticalAlpha (d p : ℕ) :
    regularityLevel d (waveProbCriticalAlpha d p) = waveProbCritical d p :=
  regularityLevel_alphaOfRegularity d (waveProbCritical d p)

/-- Unified factorization `waveIterNormExp d p α = -(p - 1)(s - waveProbCritical d p)` valid across
all dimensions $d$ (including $d = 1, 2$) whenever $p \ge 2$. -/
theorem waveIterNormExp_eq_factored {d p : ℕ} (hp : 2 ≤ p) (α : ℝ) :
    waveIterNormExp d p α = -((p : ℝ) - 1) * (regularityLevel d α - waveProbCritical d p) := by
  by_cases h1 : p = 2 ∧ d = 1
  · rcases h1 with ⟨rfl, rfl⟩
    simp only [waveIterNormExp, waveModeAmplitudeExp, waveCountExp_one_two,
      waveProbCritical_one_two, regularityLevel]; norm_num; ring
  · by_cases h2 : p = 2 ∧ d = 2
    · rcases h2 with ⟨rfl, rfl⟩
      simp only [waveIterNormExp, waveModeAmplitudeExp, waveCountExp_two_two,
        waveProbCritical_two_two, regularityLevel]; norm_num; ring
    · have hp1 : (p : ℝ) - 1 ≠ 0 := ne_of_gt (cast_sub_one_pos hp)
      rw [(waveIterNormExp_of_not_low_quad h1 h2 α).2, waveProbCritical_of_not_low_quad h1 h2]
      field_simp [hp1]; ring

/-- For $p \ge 2$, the nonlinear wave equation is probabilistically subcritical iff
$s > \mathrm{waveProbCritical}\ d\ p$. -/
theorem isSubcriticalExp_waveIterNormExp_iff {d p : ℕ} (hp : 2 ≤ p) {α : ℝ} :
    IsSubcriticalExp (waveIterNormExp d p α) ↔ waveProbCritical d p < regularityLevel d α := by
  rw [isSubcriticalExp_iff, waveIterNormExp_eq_factored hp]
  exact neg_mul_sub_lt_zero_iff (cast_sub_one_pos hp)

theorem isSubcriticalExp_waveIterNormExp_iff_alpha {d p : ℕ} (hp : 2 ≤ p) {α : ℝ} :
    IsSubcriticalExp (waveIterNormExp d p α) ↔ waveProbCriticalAlpha d p < α := by
  rw [isSubcriticalExp_waveIterNormExp_iff hp, ← regularityLevel_waveProbCriticalAlpha d p,
    regularityLevel_lt_regularityLevel_iff]

/-- For $p \ge 2$, the nonlinear wave equation is probabilistically critical iff
$s = \mathrm{waveProbCritical}\ d\ p$. -/
theorem isCriticalExp_waveIterNormExp_iff {d p : ℕ} (hp : 2 ≤ p) {α : ℝ} :
    IsCriticalExp (waveIterNormExp d p α) ↔ regularityLevel d α = waveProbCritical d p := by
  rw [isCriticalExp_iff, waveIterNormExp_eq_factored hp]
  exact neg_mul_sub_eq_zero_iff (cast_sub_one_pos hp)

theorem isCriticalExp_waveIterNormExp_iff_alpha {d p : ℕ} (hp : 2 ≤ p) {α : ℝ} :
    IsCriticalExp (waveIterNormExp d p α) ↔ α = waveProbCriticalAlpha d p := by
  rw [isCriticalExp_waveIterNormExp_iff hp, ← regularityLevel_waveProbCriticalAlpha d p,
    regularityLevel_inj]

/-- For $p \ge 2$, the nonlinear wave equation is probabilistically supercritical iff
$s < \mathrm{waveProbCritical}\ d\ p$. -/
theorem isSupercriticalExp_waveIterNormExp_iff {d p : ℕ} (hp : 2 ≤ p) {α : ℝ} :
    IsSupercriticalExp (waveIterNormExp d p α) ↔ regularityLevel d α < waveProbCritical d p := by
  rw [isSupercriticalExp_iff, waveIterNormExp_eq_factored hp]
  exact zero_lt_neg_mul_sub_iff (cast_sub_one_pos hp)

theorem isSupercriticalExp_waveIterNormExp_iff_alpha {d p : ℕ} (hp : 2 ≤ p) {α : ℝ} :
    IsSupercriticalExp (waveIterNormExp d p α) ↔ α < waveProbCriticalAlpha d p := by
  rw [isSupercriticalExp_waveIterNormExp_iff hp, ← regularityLevel_waveProbCriticalAlpha d p,
    regularityLevel_lt_regularityLevel_iff]

/-! ### Section 2.2.3 & Remark 2.1: Dispersive scaling (NLS) and deterministic comparison -/

/-- Joint fixed-$\Omega$ lattice counting exponent $d p - 2$ for tuples
$(k, k_1, \dots, k_p) \in (\mathbb{Z}^d)^{p + 1}$ with $|k| \sim |k_q| \sim N$,
$\pm_1 k_1 + \cdots \pm_p k_p = k$, and fixed quadratic resonance modulus $\Omega$. -/
noncomputable def nlsCountExp (d p : ℕ) : ℝ := (d : ℝ) * (p : ℝ) - 2
theorem nlsCountExp_def (d p : ℕ) : nlsCountExp d p = (d : ℝ) * (p : ℝ) - 2 := rfl

/-- High-high-to-high Fourier mode amplitude exponent of $|X_k|$ for the nonlinear Schrödinger
equation, obtained from Gaussian square-root cancellation over the per-output-mode count
`nlsCountExp d p - d = d(p - 1) - 2` with summands $\langle k_q \rangle^{-2\alpha - 2}$. -/
noncomputable def nlsModeAmplitudeExp (d p : ℕ) (α : ℝ) : ℝ :=
  ((nlsCountExp d p - (d : ℝ)) - 2 * (p : ℝ) * (α + 1)) / 2
theorem nlsModeAmplitudeExp_def (d p : ℕ) (α : ℝ) :
    nlsModeAmplitudeExp d p α = ((nlsCountExp d p - (d : ℝ)) - 2 * (p : ℝ) * (α + 1)) / 2 := rfl

/-- High-high-to-high $C_t^0 H_x^s$ (and $C_t^0 C_x^s$) norm exponent
$-(p - 1)(\alpha + 1) - d / 2 + \mathrm{nlsCountExp}(d, p) / 2$ of the second iteration
$u_{\mathrm{iter}}$ for the nonlinear Schrödinger equation. -/
noncomputable def nlsIterNormExp (d p : ℕ) (α : ℝ) : ℝ :=
  -((p : ℝ) - 1) * (α + 1) - (d : ℝ) / 2 + nlsCountExp d p / 2
theorem nlsIterNormExp_def (d p : ℕ) (α : ℝ) :
    nlsIterNormExp d p α = -((p : ℝ) - 1) * (α + 1) - (d : ℝ) / 2 + nlsCountExp d p / 2 := rfl

/-- Compatibility between `nlsModeAmplitudeExp` and `nlsIterNormExp`. -/
theorem nlsIterNormExp_eq_modeAmplitude (d p : ℕ) (α : ℝ) :
    nlsIterNormExp d p α = nlsModeAmplitudeExp d p α + regularityLevel d α + (d : ℝ) / 2 := by
  simp only [nlsIterNormExp, nlsModeAmplitudeExp, nlsCountExp, regularityLevel]; ring

/-- Closed-form expressions of `nlsIterNormExp` in terms of $\alpha$ and $s = \alpha + 1 - d / 2$:
$-(p - 1)\alpha + (d - 2)(p - 1) / 2 - 1 = -(p - 1)s - 1$. -/
theorem nlsIterNormExp_eq_regularityLevel (d p : ℕ) (α : ℝ) :
    nlsIterNormExp d p α =
        -((p : ℝ) - 1) * α + ((d : ℝ) - 2) * ((p : ℝ) - 1) / 2 - 1 ∧
      nlsIterNormExp d p α = -((p : ℝ) - 1) * regularityLevel d α - 1 := by
  simp only [nlsIterNormExp, nlsCountExp, regularityLevel]; exact ⟨by ring, by ring⟩

/-- Probabilistic scaling critical regularity $s_{pr} = -1 / (p - 1)$ for the nonlinear
Schrödinger equation with $p$-th order polynomial nonlinearity. -/
noncomputable def nlsProbCritical (p : ℕ) : ℝ := -1 / ((p : ℝ) - 1)
theorem nlsProbCritical_def (p : ℕ) : nlsProbCritical p = -1 / ((p : ℝ) - 1) := rfl

/-- Probabilistic scaling critical initial-data decay parameter
$\alpha_{pr} = d / 2 - 1 - 1 / (p - 1)$ for the nonlinear Schrödinger equation. -/
noncomputable def nlsProbCriticalAlpha (d p : ℕ) : ℝ := (d : ℝ) / 2 - 1 - 1 / ((p : ℝ) - 1)
theorem nlsProbCriticalAlpha_def (d p : ℕ) :
    nlsProbCriticalAlpha d p = (d : ℝ) / 2 - 1 - 1 / ((p : ℝ) - 1) := rfl

@[simp, grind =]
theorem regularityLevel_nlsProbCriticalAlpha (d p : ℕ) :
    regularityLevel d (nlsProbCriticalAlpha d p) = nlsProbCritical p := by
  simp only [regularityLevel, nlsProbCriticalAlpha, nlsProbCritical]; ring

@[simp, grind =]
theorem alphaOfRegularity_nlsProbCritical (d p : ℕ) :
    alphaOfRegularity d (nlsProbCritical p) = nlsProbCriticalAlpha d p := by
  simp only [alphaOfRegularity, nlsProbCritical, nlsProbCriticalAlpha]; ring

/-- Factored form $-(p - 1)(s - s_{pr})$ of `nlsIterNormExp` for $p \ge 2$. -/
theorem nlsIterNormExp_eq_factored {d p : ℕ} (hp : 2 ≤ p) (α : ℝ) :
    nlsIterNormExp d p α = -((p : ℝ) - 1) * (regularityLevel d α - nlsProbCritical p) := by
  have hp1 : (p : ℝ) - 1 ≠ 0 := ne_of_gt (cast_sub_one_pos hp)
  rw [(nlsIterNormExp_eq_regularityLevel d p α).2, nlsProbCritical]; field_simp [hp1]; ring

/-- For $p \ge 2$, the nonlinear Schrödinger equation is probabilistically subcritical iff
$s > -1 / (p - 1)$. -/
theorem isSubcriticalExp_nlsIterNormExp_iff {d p : ℕ} (hp : 2 ≤ p) {α : ℝ} :
    IsSubcriticalExp (nlsIterNormExp d p α) ↔ nlsProbCritical p < regularityLevel d α := by
  rw [isSubcriticalExp_iff, nlsIterNormExp_eq_factored hp]
  exact neg_mul_sub_lt_zero_iff (cast_sub_one_pos hp)

theorem isSubcriticalExp_nlsIterNormExp_iff_alpha {d p : ℕ} (hp : 2 ≤ p) {α : ℝ} :
    IsSubcriticalExp (nlsIterNormExp d p α) ↔ nlsProbCriticalAlpha d p < α := by
  rw [isSubcriticalExp_nlsIterNormExp_iff hp, ← regularityLevel_nlsProbCriticalAlpha d p,
    regularityLevel_lt_regularityLevel_iff]

/-- For $p \ge 2$, the nonlinear Schrödinger equation is probabilistically critical iff
$s = -1 / (p - 1)$. -/
theorem isCriticalExp_nlsIterNormExp_iff {d p : ℕ} (hp : 2 ≤ p) {α : ℝ} :
    IsCriticalExp (nlsIterNormExp d p α) ↔ regularityLevel d α = nlsProbCritical p := by
  rw [isCriticalExp_iff, nlsIterNormExp_eq_factored hp]
  exact neg_mul_sub_eq_zero_iff (cast_sub_one_pos hp)

theorem isCriticalExp_nlsIterNormExp_iff_alpha {d p : ℕ} (hp : 2 ≤ p) {α : ℝ} :
    IsCriticalExp (nlsIterNormExp d p α) ↔ α = nlsProbCriticalAlpha d p := by
  rw [isCriticalExp_nlsIterNormExp_iff hp, ← regularityLevel_nlsProbCriticalAlpha d p,
    regularityLevel_inj]

/-- For $p \ge 2$, the nonlinear Schrödinger equation is probabilistically supercritical iff
$s < -1 / (p - 1)$. -/
theorem isSupercriticalExp_nlsIterNormExp_iff {d p : ℕ} (hp : 2 ≤ p) {α : ℝ} :
    IsSupercriticalExp (nlsIterNormExp d p α) ↔ regularityLevel d α < nlsProbCritical p := by
  rw [isSupercriticalExp_iff, nlsIterNormExp_eq_factored hp]
  exact zero_lt_neg_mul_sub_iff (cast_sub_one_pos hp)

theorem isSupercriticalExp_nlsIterNormExp_iff_alpha {d p : ℕ} (hp : 2 ≤ p) {α : ℝ} :
    IsSupercriticalExp (nlsIterNormExp d p α) ↔ α < nlsProbCriticalAlpha d p := by
  rw [isSupercriticalExp_nlsIterNormExp_iff hp, ← regularityLevel_nlsProbCriticalAlpha d p,
    regularityLevel_lt_regularityLevel_iff]

/-- Smooth deterministic frequency-$N$ second-iteration $H^s$ norm exponent for NLS obtained by
replacing independent Gaussians $g_k$ by $1$ (dropping the $1 / 2$ square-root cancellation factor).
-/
noncomputable def nlsDetIterNormExp (d p : ℕ) (α : ℝ) : ℝ :=
  ((nlsCountExp d p - (d : ℝ)) - (p : ℝ) * (α + 1)) + regularityLevel d α + (d : ℝ) / 2
theorem nlsDetIterNormExp_def (d p : ℕ) (α : ℝ) :
    nlsDetIterNormExp d p α =
      ((nlsCountExp d p - (d : ℝ)) - (p : ℝ) * (α + 1)) + regularityLevel d α + (d : ℝ) / 2 := rfl

/-- Smooth deterministic frequency-$N$ second-iteration $H^s$ norm exponent for NLW obtained by
replacing independent Gaussians $g_k$ by $1$ (dropping the $1 / 2$ square-root cancellation factor
inside the sum while retaining outer $\langle k \rangle^{-1}$). -/
noncomputable def waveDetIterNormExp (d p : ℕ) (α : ℝ) : ℝ :=
  (-1 + waveCountExp d p - (p : ℝ) * (α + 1)) + regularityLevel d α + (d : ℝ) / 2
theorem waveDetIterNormExp_def (d p : ℕ) (α : ℝ) :
    waveDetIterNormExp d p α =
      (-1 + waveCountExp d p - (p : ℝ) * (α + 1)) + regularityLevel d α + (d : ℝ) / 2 := rfl

/-- Deterministic scaling critical Sobolev regularity $s_{cr} = d / 2 - 2 / (p - 1)$ for the
$p$-th order nonlinear Schrödinger equation. -/
noncomputable def nlsDetCritical (d p : ℕ) : ℝ := (d : ℝ) / 2 - 2 / ((p : ℝ) - 1)
theorem nlsDetCritical_def (d p : ℕ) : nlsDetCritical d p = (d : ℝ) / 2 - 2 / ((p : ℝ) - 1) := rfl

/-- Deterministic scaling critical Sobolev regularity $s_{cr} = d / 2 - 2 / (p - 1)$ for the
$p$-th order semilinear wave equation $(\partial_t^2 - \Delta)u + \mathcal{N}_p(u) = 0$. -/
noncomputable def waveDetCritical (d p : ℕ) : ℝ := (d : ℝ) / 2 - 2 / ((p : ℝ) - 1)
theorem waveDetCritical_def (d p : ℕ) : waveDetCritical d p = (d : ℝ) / 2 - 2 / ((p : ℝ) - 1) := rfl

/-- Losing Gaussian square-root cancellation in the NLS second iteration recovers
`nlsDetCritical d p`. -/
theorem nlsDetIterNormExp_eq_factored {d p : ℕ} (hp : 2 ≤ p) (α : ℝ) :
    nlsDetIterNormExp d p α =
      -((p : ℝ) - 1) * (regularityLevel d α - nlsDetCritical d p) := by
  have hp1 : (p : ℝ) - 1 ≠ 0 := ne_of_gt (cast_sub_one_pos hp)
  simp only [nlsDetIterNormExp, nlsCountExp, regularityLevel, nlsDetCritical]
  field_simp [hp1]; ring

/-- Losing Gaussian square-root cancellation in the NLW second iteration recovers
`waveDetCritical d p` outside $(d, p) \in \{(1, 2), (2, 2)\}$. -/
theorem waveDetIterNormExp_eq_factored {d p : ℕ}
    (h1 : ¬(p = 2 ∧ d = 1)) (h2 : ¬(p = 2 ∧ d = 2)) (hp : 2 ≤ p) (α : ℝ) :
    waveDetIterNormExp d p α =
      -((p : ℝ) - 1) * (regularityLevel d α - waveDetCritical d p) := by
  have hp1 : (p : ℝ) - 1 ≠ 0 := ne_of_gt (cast_sub_one_pos hp)
  rw [waveDetIterNormExp, waveCountExp_of_not_low_quad h1 h2, regularityLevel, waveDetCritical]
  field_simp [hp1]; ring

/-- Regularity gain `nlsDetCritical d p - nlsProbCritical p = d / 2 - 1 / (p - 1)` of probabilistic
scaling over deterministic scaling for NLS. -/
theorem nlsDetCritical_sub_nlsProbCritical (d p : ℕ) :
    nlsDetCritical d p - nlsProbCritical p = (d : ℝ) / 2 - 1 / ((p : ℝ) - 1) := by
  simp only [nlsDetCritical, nlsProbCritical]; ring

/-- For $p \ge 2$, `nlsProbCritical p < nlsDetCritical d p` holds iff $2 < d(p - 1)$. -/
theorem nlsProbCritical_lt_nlsDetCritical_iff {d p : ℕ} (hp : 2 ≤ p) :
    nlsProbCritical p < nlsDetCritical d p ↔ 2 < (d : ℝ) * ((p : ℝ) - 1) := by
  have hp1 : 0 < (p : ℝ) - 1 := cast_sub_one_pos hp
  have hsub : nlsDetCritical d p - nlsProbCritical p =
      ((d : ℝ) * ((p : ℝ) - 1) - 2) / (2 * ((p : ℝ) - 1)) := by
    rw [nlsDetCritical_sub_nlsProbCritical]; field_simp [ne_of_gt hp1]
  exact (lt_iff_of_sub_eq_div (by positivity) hsub).trans sub_pos

/-- Regularity gain `waveDetCritical d p - waveProbCritical d p = d / 2 - 1 / (2(p - 1))` of
probabilistic scaling over deterministic scaling for NLW outside $(d, p) \in \{(1, 2), (2, 2)\}$. -/
theorem waveDetCritical_sub_waveProbCritical {d p : ℕ}
    (h1 : ¬(p = 2 ∧ d = 1)) (h2 : ¬(p = 2 ∧ d = 2)) (hp : 2 ≤ p) :
    waveDetCritical d p - waveProbCritical d p = (d : ℝ) / 2 - 1 / (2 * ((p : ℝ) - 1)) := by
  have hp1 : (p : ℝ) - 1 ≠ 0 := ne_of_gt (cast_sub_one_pos hp)
  rw [waveDetCritical, waveProbCritical_of_not_low_quad h1 h2]; field_simp [hp1]; ring

/-- Outside $(d, p) \in \{(1, 2), (2, 2)\}$ with $p \ge 2$, `waveProbCritical d p <
waveDetCritical d p` holds iff $1 < d(p - 1)$. -/
theorem waveProbCritical_lt_waveDetCritical_iff {d p : ℕ}
    (h1 : ¬(p = 2 ∧ d = 1)) (h2 : ¬(p = 2 ∧ d = 2)) (hp : 2 ≤ p) :
    waveProbCritical d p < waveDetCritical d p ↔ 1 < (d : ℝ) * ((p : ℝ) - 1) := by
  have hp1 : 0 < (p : ℝ) - 1 := cast_sub_one_pos hp
  have hsub : waveDetCritical d p - waveProbCritical d p =
      ((d : ℝ) * ((p : ℝ) - 1) - 1) / (2 * ((p : ℝ) - 1)) := by
    rw [waveDetCritical_sub_waveProbCritical h1 h2 hp]; field_simp [ne_of_gt hp1]
  exact (lt_iff_of_sub_eq_div (by positivity) hsub).trans sub_pos

end Papers.arxiv_2308_08411

end
