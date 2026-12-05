module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. B. C. M. Rocha, P. Kerfriden, F. P. van
   der Meer, "Machine learning of evolving physics-based material models for multiscale solid
   mechanics", arXiv:2301.13547 (v1), https://arxiv.org/abs/2301.13547. Original paper copyright
   (c) 2023 I. B. C. M. Rocha, P. Kerfriden, F. P. van der Meer, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Elasticity.TensorInvariants
public import Papers.arxiv_2301_13547.ScaleBridging

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Hybrid Encoder–Decoder Constitutive Architecture, Invariant Features, and Frame Independence

Formalization of Section 3.1, Section 3.2,
and the history-aware invariant feature mechanism of Section 4.2 (Eq. (24)) of
Rocha, Kerfriden, and van der Meer (`arXiv:2301.13547v1`), built over
`PaperLib.Analysis.Elasticity.TensorInvariants` and
`Papers.arxiv_2301_13547.ScaleBridging`:

1. **Hybrid surrogate architecture (`Papers.arxiv_2301_13547.HybridSurrogate`)**:
   couples a non-recurrent feature extractor
   $\boldsymbol{\varphi}_t = \mathcal{F}(\boldsymbol{\varepsilon}^\Omega_t)$ (Eq. (8)), a learned
   parameter evolution map $\boldsymbol{\theta}_t = \mathcal{D}(\boldsymbol{\varphi}_t)$
   (Eq. (7)), and a physics-based constitutive decoder $\mathcal{M}^\Omega$
   (Eq. (6)):
   - $\boldsymbol{\alpha}^\Omega_t =
     \mathcal{A}(\boldsymbol{\varepsilon}^\Omega_t, \boldsymbol{\alpha}^\Omega_{t-1},
     \boldsymbol{\theta}^\Omega_t)$,
   - $\boldsymbol{\sigma}^\Omega_t =
     \mathcal{S}(\boldsymbol{\varepsilon}^\Omega_t, \boldsymbol{\alpha}^\Omega_t,
     \boldsymbol{\theta}^\Omega_t)$.
   We also formalize the recurrent physics-based feature extractor variant (Figure 5b,
   `HybridSurrogateWithPrecalibratedExtractor`), where a precalibrated constitutive model
   $\overline{\mathcal{M}}$ is subjected to the macroscopic strain path and its internal state
   $\overline{\boldsymbol{\alpha}}_t$ or stress invariants
   $\mathbf{I}_{\overline{\boldsymbol{\sigma}}}$ feed into $\mathcal{D}$.
2. **Small-strain invariant feature extractors (`featureI1`, `featureI1I2`, `featureJ2`,
   `featureI1J2`)**:
   Eqs. (9)–(12), together with the lossless algebraic equivalence
   `featureI1I2EquivI1J2` between $[I_1^\varepsilon, I_2^\varepsilon]$ and
   $[I_1^\varepsilon, J_2^\varepsilon]$ in 3D
   ($J_2^\varepsilon = \frac{1}{3}(I_1^\varepsilon)^2 - I_2^\varepsilon$), and strict
   dimensionality reduction ($1$ or $2$ features vs. $3$ independent 2D strain components or $6$
   independent 3D strain components).
3. **Frame-independence inheritance theorem (`unrollStress_conj_orthogonal`)**:
   if the feature extractor is orthogonal-similarity invariant
   ($\mathcal{F}(Q \varepsilon Q^\top) = \mathcal{F}(\varepsilon)$) and the physics-based decoder
   is orthogonally equivariant in strain and internal state, then for *arbitrary* regression /
   neural-network maps $\mathcal{D}$, the entire multi-step unrolled hybrid surrogate is
   orthogonally frame-equivariant under $Q \in O(d)$ (Section 3.2). In contrast, we prove
   that no invariant-only direct stress network
   $\widehat{\boldsymbol{\sigma}}(\mathbf{I}_\varepsilon)$
   can represent a non-spherical shear stress response across rotated frames (Section 4.2).
4. **History-aware argmax feature extractor (`argmaxStep`, `historyAwareI1I2`)**:
   Section 4.2, Eq. (24) (intended inclusive range $0 \le t \le T$):
   $\boldsymbol{\varphi}_T = [I_1^\varepsilon, I_2^\varepsilon]_{t^*}$ where
   $t^* = \mathrm{argmax}_{0 \le t \le T} ((I_1^\varepsilon)_t^2 + (J_2^\varepsilon)_t)$:
   - Exact reduction to the instantaneous feature
     $[I_1^\varepsilon(\varepsilon_T), I_2^\varepsilon(\varepsilon_T)]$ along any monotonic path
     (so no network retraining is needed),
   - Orthogonal frame invariance (`historyAwareI1I2_conj_orthogonal`) and exact freezing of the
     evolved material parameters $\boldsymbol{\theta}_t$ during unloading whenever
     $(I_1^\varepsilon)_t^2 + (J_2^\varepsilon)_t$ stays below its historical peak (secant
     damage-like persistence).

## Main declarations

- `Papers.arxiv_2301_13547.HybridSurrogate`,
  `Papers.arxiv_2301_13547.HybridSurrogate.evalParams`,
  `Papers.arxiv_2301_13547.HybridSurrogate.unrollState`,
  `Papers.arxiv_2301_13547.HybridSurrogate.unrollStress`,
  `Papers.arxiv_2301_13547.HybridSurrogateWithPrecalibratedExtractor`,
  `Papers.arxiv_2301_13547.HybridSurrogateWithPrecalibratedExtractor.unrollStress`.
- `Papers.arxiv_2301_13547.featureI1`, `Papers.arxiv_2301_13547.featureI1I2`,
  `Papers.arxiv_2301_13547.featureJ2`, `Papers.arxiv_2301_13547.featureI1J2`,
  `Papers.arxiv_2301_13547.featureI1I2EquivI1J2`,
  `Papers.arxiv_2301_13547.featureI1_conj_orthogonal`,
  `Papers.arxiv_2301_13547.featureI1I2_conj_orthogonal`,
  `Papers.arxiv_2301_13547.featureJ2_conj_orthogonal`,
  `Papers.arxiv_2301_13547.featureI1J2_conj_orthogonal`.
- `Papers.arxiv_2301_13547.IsOrthogonalInvariantExtractor`,
  `Papers.arxiv_2301_13547.IsOrthogonalEquivariantDecoder`,
  `Papers.arxiv_2301_13547.HybridSurrogate.unrollState_conj_orthogonal`,
  `Papers.arxiv_2301_13547.HybridSurrogate.unrollStress_conj_orthogonal`,
  `Papers.arxiv_2301_13547.HybridSurrogateWithPrecalibratedExtractor.unrollStress_conj_orthogonal`
  (witness: `Papers.arxiv_2301_13547.exists_precalibratedExtractor_conj_orthogonal_witness`),
  `Papers.arxiv_2301_13547.direct_invariant_surrogate_cannot_represent_shear_of_invariant`,
  `Papers.arxiv_2301_13547.direct_invariant_surrogate_cannot_represent_shear`.
- `Papers.arxiv_2301_13547.strainIntensity`, `Papers.arxiv_2301_13547.argmaxStep`,
  `Papers.arxiv_2301_13547.historyAwareI1I2`,
  `Papers.arxiv_2301_13547.strainIntensity_conj_orthogonal`,
  `Papers.arxiv_2301_13547.historyAwareI1I2_conj_orthogonal`,
  `Papers.arxiv_2301_13547.historyAwareI1I2_eq_featureI1I2_of_monotone`,
  `Papers.arxiv_2301_13547.historyAwareI1I2_frozen_on_unloading`.

## Source correspondence

- `paper.tex`:
  - Subsection 3.1: Eqs. (6)–(8).
  - Subsection 3.2: Eqs. (9)–(12), frame-invariance inheritance, precalibrated model features.
  - Subsection 4.2: invariant-only direct FNN limitation and history-aware argmax feature extractor
    (Eq. (24)).
-/

@[expose] public section

namespace Papers.arxiv_2301_13547

open Elasticity Matrix

/-! ### 1. Hybrid Encoder–Decoder Architecture -/

section HybridArchitecture

/-- Hybrid data-driven encoder / physics-based decoder surrogate
(`\label{FIapproach}`, Eqs. (338), (342)):
- `extractor` ($\mathcal{F}$): maps current macroscopic strain $\varepsilon_t$ to features
  $\varphi_t$,
- `encoder` ($\mathcal{D}$): maps features $\varphi_t$ to current material parameters $\theta_t$,
- `decoder` ($\mathcal{M}^\Omega$): updates internal state $\alpha_t$ and computes macroscopic
  stress $\sigma_t$ directly from $(\varepsilon_t, \alpha_{t-1}, \theta_t)$. -/
@[ext]
structure HybridSurrogate (Strain Stress State Feature Param : Type*) where
  /-- Feature extractor $\mathcal{F} : \mathrm{Strain} \to \mathrm{Feature}$. -/
  extractor : Strain → Feature
  /-- Non-recurrent data-driven evolution operator
  $\mathcal{D} : \mathrm{Feature} \to \mathrm{Param}$. -/
  encoder : Feature → Param
  /-- Physics-based constitutive material decoder $\mathcal{M}^\Omega$. -/
  decoder : ConstitutiveModel Strain Stress State Param

namespace HybridSurrogate

variable {Strain Stress State Feature Param : Type*}

/-- Composite instantaneous parameter map $\boldsymbol{\theta}(\boldsymbol{\varepsilon}) =
\mathcal{D}(\mathcal{F}(\boldsymbol{\varepsilon}))$ (Eqs. (338) and (342)). -/
def evalParams (H : HybridSurrogate Strain Stress State Feature Param) (ε : Strain) : Param :=
  H.encoder (H.extractor ε)

theorem evalParams_def (H : HybridSurrogate Strain Stress State Feature Param) (ε : Strain) :
    H.evalParams ε = H.encoder (H.extractor ε) := rfl

@[simp, grind =]
theorem evalParams_apply (H : HybridSurrogate Strain Stress State Feature Param) (ε : Strain) :
    H.evalParams ε = H.encoder (H.extractor ε) := rfl

/-- One-step hybrid state update $\boldsymbol{\alpha}_t = \mathcal{A}(\boldsymbol{\varepsilon}_t,
\boldsymbol{\alpha}_{t-1}, \mathcal{D}(\mathcal{F}(\boldsymbol{\varepsilon}_t)))$. -/
def stepState (H : HybridSurrogate Strain Stress State Feature Param)
    (ε : Strain) (αOld : State) : State :=
  H.decoder.updateState ε αOld (H.evalParams ε)

/-- One-step hybrid stress prediction
$\boldsymbol{\sigma}_t = \mathcal{S}(\boldsymbol{\varepsilon}_t, \boldsymbol{\alpha}_t,
\mathcal{D}(\mathcal{F}(\boldsymbol{\varepsilon}_t)))$. -/
def stepStress (H : HybridSurrogate Strain Stress State Feature Param)
    (ε : Strain) (αOld : State) : Stress :=
  H.decoder.evalStress ε (H.stepState ε αOld) (H.evalParams ε)

/-- Unrolled internal state $\boldsymbol{\alpha}_t$ of `H` along a macroscopic strain trajectory
`εPath : ℕ → Strain` from initial state `α₀`. -/
def unrollState (H : HybridSurrogate Strain Stress State Feature Param)
    (α₀ : State) (εPath : ℕ → Strain) (t : ℕ) : State :=
  H.decoder.unrollState α₀ εPath (fun s ↦ H.evalParams (εPath s)) t

@[simp, grind =]
theorem unrollState_zero (H : HybridSurrogate Strain Stress State Feature Param)
    (α₀ : State) (εPath : ℕ → Strain) :
    H.unrollState α₀ εPath 0 = α₀ := rfl

@[simp, grind =]
theorem unrollState_succ (H : HybridSurrogate Strain Stress State Feature Param)
    (α₀ : State) (εPath : ℕ → Strain) (t : ℕ) :
    H.unrollState α₀ εPath (t + 1) =
      H.decoder.updateState (εPath t) (H.unrollState α₀ εPath t) (H.evalParams (εPath t)) := rfl

/-- Unrolled macroscopic stress prediction $\widehat{\boldsymbol{\sigma}}_t$ of `H` along `εPath`
at step `t`. -/
def unrollStress (H : HybridSurrogate Strain Stress State Feature Param)
    (α₀ : State) (εPath : ℕ → Strain) (t : ℕ) : Stress :=
  H.decoder.unrollStress α₀ εPath (fun s ↦ H.evalParams (εPath s)) t

theorem unrollStress_def (H : HybridSurrogate Strain Stress State Feature Param)
    (α₀ : State) (εPath : ℕ → Strain) (t : ℕ) :
    H.unrollStress α₀ εPath t =
      H.decoder.evalStress (εPath t) (H.unrollState α₀ εPath (t + 1))
        (H.evalParams (εPath t)) := rfl

/-- Rest-step stationarity inherited automatically from the physics-based decoder: if `H.decoder`
is rest-invariant, then holding macroscopic strain constant on `[t₀, t₀ + k]` keeps both the
hybrid internal state and macroscopic stress constant (without learning rest behavior from data). -/
theorem unrollStress_const_of_decoder_restInvariant
    {H : HybridSurrogate Strain Stress State Feature Param}
    (hdec : H.decoder.IsRestInvariant)
    (α₀ : State) (εPath : ℕ → Strain) (t₀ k : ℕ)
    (hε : ∀ j ≤ k, εPath (t₀ + j) = εPath t₀) :
    H.unrollState α₀ εPath (t₀ + k + 1) = H.unrollState α₀ εPath (t₀ + 1) ∧
      H.unrollStress α₀ εPath (t₀ + k) = H.unrollStress α₀ εPath t₀ :=
  H.decoder.unrollStress_const_of_isRestInvariant hdec α₀ εPath
    (fun s ↦ H.evalParams (εPath s)) t₀ k hε (fun j hj ↦ congrArg H.evalParams (hε j hj))

end HybridSurrogate

/-- Second hybrid architecture (`\label{FIarch2}`, lines 400–403): features are extracted from the
outputs $(\overline{\boldsymbol{\alpha}}_t, \overline{\boldsymbol{\sigma}}_t)$ of a precalibrated
physics-based constitutive model $\overline{\mathcal{M}}$ with fixed material parameters
$\overline{\boldsymbol{\theta}}$ subjected to the macroscopic strain path. -/
@[ext]
structure HybridSurrogateWithPrecalibratedExtractor
    (Strain Stress PreStress PreState PreParam State Feature Param : Type*) where
  /-- Precalibrated reference constitutive model $\overline{\mathcal{M}}$. -/
  refModel : ConstitutiveModel Strain PreStress PreState PreParam
  /-- Fixed precalibrated material parameters $\overline{\boldsymbol{\theta}}$. -/
  refParam : PreParam
  /-- Output feature projection $(\overline{\alpha}_t, \overline{\sigma}_t) \mapsto \varphi_t$. -/
  projectFeature : PreState → PreStress → Feature
  /-- Data-driven parameter encoder $\mathcal{D} : \mathrm{Feature} \to \mathrm{Param}$. -/
  encoder : Feature → Param
  /-- Macroscopic constitutive material decoder $\mathcal{M}^\Omega$. -/
  decoder : ConstitutiveModel Strain Stress State Param

namespace HybridSurrogateWithPrecalibratedExtractor

variable {Strain Stress PreStress PreState PreParam State Feature Param : Type*}

/-- Unrolled feature sequence $\boldsymbol{\varphi}_t$ extracted from $\overline{\mathcal{M}}$
along `εPath` starting from reference state `αRef₀`. -/
def unrollFeature
    (H : HybridSurrogateWithPrecalibratedExtractor
      Strain Stress PreStress PreState PreParam State Feature Param)
    (αRef₀ : PreState) (εPath : ℕ → Strain) (t : ℕ) : Feature :=
  let αBar := H.refModel.unrollState αRef₀ εPath (fun _ ↦ H.refParam) (t + 1)
  let σBar := H.refModel.unrollStress αRef₀ εPath (fun _ ↦ H.refParam) t
  H.projectFeature αBar σBar

/-- Unrolled parameter sequence $\boldsymbol{\theta}_t = \mathcal{D}(\boldsymbol{\varphi}_t)$ of the
precalibrated-extractor hybrid model. -/
def unrollParams
    (H : HybridSurrogateWithPrecalibratedExtractor
      Strain Stress PreStress PreState PreParam State Feature Param)
    (αRef₀ : PreState) (εPath : ℕ → Strain) (t : ℕ) : Param :=
  H.encoder (H.unrollFeature αRef₀ εPath t)

/-- Unrolled decoder state $\boldsymbol{\alpha}^\Omega_t$ of the precalibrated-extractor hybrid
model. -/
def unrollState
    (H : HybridSurrogateWithPrecalibratedExtractor
      Strain Stress PreStress PreState PreParam State Feature Param)
    (αRef₀ : PreState) (α₀ : State) (εPath : ℕ → Strain) (t : ℕ) : State :=
  H.decoder.unrollState α₀ εPath (H.unrollParams αRef₀ εPath) t

/-- Unrolled macroscopic stress $\widehat{\boldsymbol{\sigma}}_t$ of the precalibrated-extractor
hybrid model. -/
def unrollStress
    (H : HybridSurrogateWithPrecalibratedExtractor
      Strain Stress PreStress PreState PreParam State Feature Param)
    (αRef₀ : PreState) (α₀ : State) (εPath : ℕ → Strain) (t : ℕ) : Stress :=
  H.decoder.unrollStress α₀ εPath (H.unrollParams αRef₀ εPath) t

end HybridSurrogateWithPrecalibratedExtractor

end HybridArchitecture

/-! ### 2. Small-Strain Invariant Feature Extractors -/

section InvariantFeaturesPrincipal

variable {ι : Type*} [Fintype ι]

/-- Single-invariant feature extractor $\mathbf{I}^\Omega_\varepsilon = [I_1^\varepsilon]$
(Eqs. (360) and (366)). -/
def featureI1 (ε : Matrix ι ι ℝ) : Fin 1 → ℝ :=
  ![tensorInvariant1 ε]

@[simp, grind =]
theorem featureI1_zero_apply (ε : Matrix ι ι ℝ) : featureI1 ε 0 = tensorInvariant1 ε := rfl

/-- Two-principal-invariant feature extractor
$\mathbf{I}^\Omega_\varepsilon = [I_1^\varepsilon, I_2^\varepsilon]$ (Eqs. (360) and (366)). -/
noncomputable def featureI1I2 (ε : Matrix ι ι ℝ) : Fin 2 → ℝ :=
  ![tensorInvariant1 ε, tensorInvariant2 ε]

@[simp, grind =]
theorem featureI1I2_zero_apply (ε : Matrix ι ι ℝ) : featureI1I2 ε 0 = tensorInvariant1 ε := rfl

@[simp, grind =]
theorem featureI1I2_one_apply (ε : Matrix ι ι ℝ) : featureI1I2 ε 1 = tensorInvariant2 ε := rfl

end InvariantFeaturesPrincipal

section InvariantFeatures

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Single-deviatoric-invariant feature extractor
$\mathbf{I}^\Omega_\varepsilon = [J_2^\varepsilon]$ (Eqs. (371) and (377)). -/
noncomputable def featureJ2 (ε : Matrix ι ι ℝ) : Fin 1 → ℝ :=
  ![deviatoricInvariant2 ε]

@[simp, grind =]
theorem featureJ2_zero_apply (ε : Matrix ι ι ℝ) : featureJ2 ε 0 = deviatoricInvariant2 ε := rfl

/-- Mixed volumetric–deviatoric invariant feature extractor
$\mathbf{I}^\Omega_\varepsilon = [I_1^\varepsilon, J_2^\varepsilon]$ (Eqs. (371) and (377)). -/
noncomputable def featureI1J2 (ε : Matrix ι ι ℝ) : Fin 2 → ℝ :=
  ![tensorInvariant1 ε, deviatoricInvariant2 ε]

@[simp, grind =]
theorem featureI1J2_zero_apply (ε : Matrix ι ι ℝ) : featureI1J2 ε 0 = tensorInvariant1 ε := rfl

@[simp, grind =]
theorem featureI1J2_one_apply (ε : Matrix ι ι ℝ) :
    featureI1J2 ε 1 = deviatoricInvariant2 ε := rfl

/-- Smooth polynomial bijection on `Fin 2 → ℝ` witnessing lossless equivalence between the feature
spaces $[I_1^\varepsilon, I_2^\varepsilon]$ and $[I_1^\varepsilon, J_2^\varepsilon]$ in 3D via
Eq. (377): $J_2^\varepsilon = \frac{1}{3} (I_1^\varepsilon)^2 - I_2^\varepsilon$. -/
noncomputable def featureI1I2EquivI1J2 : (Fin 2 → ℝ) ≃ (Fin 2 → ℝ) where
  toFun v := ![v 0, (1 / 3 : ℝ) * (v 0) ^ 2 - v 1]
  invFun w := ![w 0, (1 / 3 : ℝ) * (w 0) ^ 2 - w 1]
  left_inv v := by ext i; fin_cases i <;> simp
  right_inv w := by ext i; fin_cases i <;> simp

/-- Exact 3D identity `featureI1I2EquivI1J2 (featureI1I2 ε) = featureI1J2 ε` verifying Eq. (377) on
`Matrix (Fin 3) (Fin 3) ℝ`. -/
@[simp]
theorem featureI1I2EquivI1J2_featureI1I2 (ε : Matrix (Fin 3) (Fin 3) ℝ) :
    featureI1I2EquivI1J2 (featureI1I2 ε) = featureI1J2 ε := by
  ext i
  fin_cases i
  · rfl
  · simp [featureI1I2EquivI1J2, featureI1I2, featureI1J2, deviatoricInvariant2_fin_three_eq]

/-- Predicate that a feature extractor `F : Matrix ι ι ℝ → Feature` is invariant under orthogonal
frame changes $Q \in O(\iota)$. -/
def IsOrthogonalInvariantExtractor {Feature : Type*} (F : Matrix ι ι ℝ → Feature) : Prop :=
  ∀ ⦃Q : Matrix ι ι ℝ⦄, Q ∈ Matrix.orthogonalGroup ι ℝ →
    ∀ ε : Matrix ι ι ℝ, F (Q * ε * Qᵀ) = F ε

@[simp, grind =]
theorem isOrthogonalInvariantExtractor_iff {Feature : Type*} {F : Matrix ι ι ℝ → Feature} :
    IsOrthogonalInvariantExtractor F ↔
      ∀ ⦃Q : Matrix ι ι ℝ⦄, Q ∈ Matrix.orthogonalGroup ι ℝ →
        ∀ ε : Matrix ι ι ℝ, F (Q * ε * Qᵀ) = F ε := Iff.rfl

theorem featureI1_conj_orthogonal : IsOrthogonalInvariantExtractor (featureI1 (ι := ι)) :=
  fun _ hQ ε ↦ by ext i; fin_cases i; exact tensorInvariant1_conj_orthogonal hQ ε

theorem featureI1I2_conj_orthogonal : IsOrthogonalInvariantExtractor (featureI1I2 (ι := ι)) := by
  intro Q hQ ε
  ext i; fin_cases i
  · exact tensorInvariant1_conj_orthogonal hQ ε
  · exact tensorInvariant2_conj_orthogonal hQ ε

theorem featureJ2_conj_orthogonal : IsOrthogonalInvariantExtractor (featureJ2 (ι := ι)) :=
  fun _ hQ ε ↦ by ext i; fin_cases i; exact deviatoricInvariant2_conj_orthogonal hQ ε

theorem featureI1J2_conj_orthogonal : IsOrthogonalInvariantExtractor (featureI1J2 (ι := ι)) := by
  intro Q hQ ε
  ext i; fin_cases i
  · exact tensorInvariant1_conj_orthogonal hQ ε
  · exact deviatoricInvariant2_conj_orthogonal hQ ε

end InvariantFeatures

/-! ### 3. Frame-Independence Inheritance vs. Black-Box Invariant Surrogates -/

section FrameIndependence

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Orthogonal frame-equivariance predicate for a constitutive decoder whose strain, stress, and
internal state are second-order tensors `Matrix ι ι ℝ` (such as elastic, $J_2$, and Melro
decoders with plastic-strain internal variables), requiring symmetry preservation and commutation
with $A \mapsto Q A Q^\top$ for all $Q \in O(\iota)$. -/
structure IsOrthogonalEquivariantDecoder {Param : Type*}
    (M : ConstitutiveModel (Matrix ι ι ℝ) (Matrix ι ι ℝ) (Matrix ι ι ℝ) Param) : Prop where
  /-- Symmetry of updated internal state when inputs are symmetric. -/
  symm_state : ∀ {ε α : Matrix ι ι ℝ} (θ : Param),
    ε.IsSymm → α.IsSymm → (M.updateState ε α θ).IsSymm
  /-- Orthogonal equivariance of the internal-state update on symmetric tensors. -/
  conj_state : ∀ {Q ε α : Matrix ι ι ℝ} (θ : Param),
    Q ∈ Matrix.orthogonalGroup ι ℝ → ε.IsSymm → α.IsSymm →
      M.updateState (Q * ε * Qᵀ) (Q * α * Qᵀ) θ = Q * M.updateState ε α θ * Qᵀ
  /-- Orthogonal equivariance of the stress evaluation on symmetric tensors. -/
  conj_stress : ∀ {Q ε α : Matrix ι ι ℝ} (θ : Param),
    Q ∈ Matrix.orthogonalGroup ι ℝ → ε.IsSymm → α.IsSymm →
      M.evalStress (Q * ε * Qᵀ) (Q * α * Qᵀ) θ = Q * M.evalStress ε α θ * Qᵀ

private lemma unrollState_conj_orthogonal_aux {P : Type*}
    {M : ConstitutiveModel (Matrix ι ι ℝ) (Matrix ι ι ℝ) (Matrix ι ι ℝ) P}
    (hM : IsOrthogonalEquivariantDecoder M)
    {Q α₀ : Matrix ι ι ℝ} (hQ : Q ∈ Matrix.orthogonalGroup ι ℝ) (hα₀ : α₀.IsSymm)
    {εPath : ℕ → Matrix ι ι ℝ} (hε : ∀ s, (εPath s).IsSymm) (θPath : ℕ → P) (t : ℕ) :
    (M.unrollState α₀ εPath θPath t).IsSymm ∧
      M.unrollState (Q * α₀ * Qᵀ) (fun s ↦ Q * εPath s * Qᵀ) θPath t =
        Q * M.unrollState α₀ εPath θPath t * Qᵀ := by
  induction t with
  | zero => exact ⟨hα₀, rfl⟩
  | succ t ih =>
    rcases ih with ⟨hsym_t, hconj_t⟩
    refine ⟨hM.symm_state _ (hε t) hsym_t, ?_⟩
    rw [ConstitutiveModel.unrollState_succ, ConstitutiveModel.unrollState_succ, hconj_t]
    exact hM.conj_state (θPath t) hQ (hε t) hsym_t

private lemma unrollStress_conj_orthogonal_aux {P : Type*}
    {M : ConstitutiveModel (Matrix ι ι ℝ) (Matrix ι ι ℝ) (Matrix ι ι ℝ) P}
    (hM : IsOrthogonalEquivariantDecoder M)
    {Q α₀ : Matrix ι ι ℝ} (hQ : Q ∈ Matrix.orthogonalGroup ι ℝ) (hα₀ : α₀.IsSymm)
    {εPath : ℕ → Matrix ι ι ℝ} (hε : ∀ s, (εPath s).IsSymm) (θPath : ℕ → P) (t : ℕ) :
    M.unrollStress (Q * α₀ * Qᵀ) (fun s ↦ Q * εPath s * Qᵀ) θPath t =
      Q * M.unrollStress α₀ εPath θPath t * Qᵀ := by
  rcases unrollState_conj_orthogonal_aux hM hQ hα₀ hε θPath (t + 1) with ⟨hsym, hconj⟩
  rw [ConstitutiveModel.unrollStress_def, ConstitutiveModel.unrollStress_def, hconj]
  exact hM.conj_stress (θPath t) hQ (hε t) hsym

/-- **Multi-step state equivariance of the hybrid surrogate** (Section 3.2, line 380):
when features are invariant under $Q \in O(\iota)$ and the decoder is orthogonally equivariant,
for *any* learned encoder `H.encoder`, unrolling along a rotated symmetric strain path conjugates
every internal state by $Q$. -/
theorem HybridSurrogate.unrollState_conj_orthogonal {Feature Param : Type*}
    (H : HybridSurrogate (Matrix ι ι ℝ) (Matrix ι ι ℝ) (Matrix ι ι ℝ) Feature Param)
    (hF : IsOrthogonalInvariantExtractor H.extractor)
    (hM : IsOrthogonalEquivariantDecoder H.decoder)
    {Q α₀ : Matrix ι ι ℝ} (hQ : Q ∈ Matrix.orthogonalGroup ι ℝ) (hα₀ : α₀.IsSymm)
    {εPath : ℕ → Matrix ι ι ℝ} (hε : ∀ s, (εPath s).IsSymm) (t : ℕ) :
    (H.unrollState α₀ εPath t).IsSymm ∧
      H.unrollState (Q * α₀ * Qᵀ) (fun s ↦ Q * εPath s * Qᵀ) t =
        Q * H.unrollState α₀ εPath t * Qᵀ := by
  have hθ : (fun s ↦ H.evalParams (Q * εPath s * Qᵀ)) = fun s ↦ H.evalParams (εPath s) :=
    funext fun s ↦ congrArg H.encoder (hF hQ (εPath s))
  change (H.decoder.unrollState α₀ εPath _ t).IsSymm ∧
    H.decoder.unrollState (Q * α₀ * Qᵀ) (fun s ↦ Q * εPath s * Qᵀ) _ t = _
  rw [hθ]
  exact unrollState_conj_orthogonal_aux hM hQ hα₀ hε _ t

/-- **Headline frame-independence inheritance theorem** (Section 3.2, line 380):
combining any orthogonal-invariant feature extractor (such as `[I_1^ε]`, `[I_1^ε, I_2^ε]`,
`[J_2^ε]`, or `[I_1^ε, J_2^ε]`), *any* arbitrary neural-network / regression map `H.encoder`, and
any frame-equivariant constitutive decoder yields a multi-step macroscopic surrogate whose stress
predictions transform equivariantly under every orthogonal rotation $Q \in O(\iota)$:
$\widehat{\boldsymbol{\sigma}}_t(Q \boldsymbol{\varepsilon} Q^\top) =
Q \widehat{\boldsymbol{\sigma}}_t(\boldsymbol{\varepsilon}) Q^\top$. -/
theorem HybridSurrogate.unrollStress_conj_orthogonal {Feature Param : Type*}
    (H : HybridSurrogate (Matrix ι ι ℝ) (Matrix ι ι ℝ) (Matrix ι ι ℝ) Feature Param)
    (hF : IsOrthogonalInvariantExtractor H.extractor)
    (hM : IsOrthogonalEquivariantDecoder H.decoder)
    {Q α₀ : Matrix ι ι ℝ} (hQ : Q ∈ Matrix.orthogonalGroup ι ℝ) (hα₀ : α₀.IsSymm)
    {εPath : ℕ → Matrix ι ι ℝ} (hε : ∀ s, (εPath s).IsSymm) (t : ℕ) :
    H.unrollStress (Q * α₀ * Qᵀ) (fun s ↦ Q * εPath s * Qᵀ) t =
      Q * H.unrollStress α₀ εPath t * Qᵀ := by
  have hθ : (fun s ↦ H.evalParams (Q * εPath s * Qᵀ)) = fun s ↦ H.evalParams (εPath s) :=
    funext fun s ↦ congrArg H.encoder (hF hQ (εPath s))
  change H.decoder.unrollStress (Q * α₀ * Qᵀ) (fun s ↦ Q * εPath s * Qᵀ) _ t = _
  rw [hθ]
  exact unrollStress_conj_orthogonal_aux hM hQ hα₀ hε _ t

/-- Frame-independence inheritance for the second architecture (`\label{FIarch2}`,
`HybridSurrogateWithPrecalibratedExtractor`) when features are invariants of the precalibrated
model's stress output (`[I_1^{\bar{\sigma}}, J_2^{\bar{\sigma}}]`). -/
theorem HybridSurrogateWithPrecalibratedExtractor.unrollStress_conj_orthogonal
    {PreParam Feature Param : Type*}
    (H : HybridSurrogateWithPrecalibratedExtractor
      (Matrix ι ι ℝ) (Matrix ι ι ℝ) (Matrix ι ι ℝ) (Matrix ι ι ℝ)
      PreParam (Matrix ι ι ℝ) Feature Param)
    (hRef : IsOrthogonalEquivariantDecoder H.refModel)
    (hProj : ∀ ⦃Q : Matrix ι ι ℝ⦄, Q ∈ Matrix.orthogonalGroup ι ℝ →
      ∀ α σ : Matrix ι ι ℝ, H.projectFeature (Q * α * Qᵀ) (Q * σ * Qᵀ) = H.projectFeature α σ)
    (hDec : IsOrthogonalEquivariantDecoder H.decoder)
    {Q αRef₀ α₀ : Matrix ι ι ℝ} (hQ : Q ∈ Matrix.orthogonalGroup ι ℝ)
    (hαRef₀ : αRef₀.IsSymm) (hα₀ : α₀.IsSymm)
    {εPath : ℕ → Matrix ι ι ℝ} (hε : ∀ s, (εPath s).IsSymm) (t : ℕ) :
    H.unrollStress (Q * αRef₀ * Qᵀ) (Q * α₀ * Qᵀ) (fun s ↦ Q * εPath s * Qᵀ) t =
      Q * H.unrollStress αRef₀ α₀ εPath t * Qᵀ := by
  have hparams :
      H.unrollParams (Q * αRef₀ * Qᵀ) (fun k ↦ Q * εPath k * Qᵀ) =
        H.unrollParams αRef₀ εPath := by
    funext s
    have hα :=
      (unrollState_conj_orthogonal_aux hRef hQ hαRef₀ hε (fun _ ↦ H.refParam) (s + 1)).2
    have hσ := unrollStress_conj_orthogonal_aux hRef hQ hαRef₀ hε (fun _ ↦ H.refParam) s
    dsimp only [HybridSurrogateWithPrecalibratedExtractor.unrollParams,
      HybridSurrogateWithPrecalibratedExtractor.unrollFeature]
    rw [hα, hσ, hProj hQ]
  change H.decoder.unrollStress (Q * α₀ * Qᵀ) (fun s ↦ Q * εPath s * Qᵀ) _ t = _
  rw [hparams]
  exact unrollStress_conj_orthogonal_aux hDec hQ hα₀ hε _ t

private def unitShearFinThree : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 1 else 0

private lemma isSymm_unitShearFinThree : unitShearFinThree.IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [unitShearFinThree]

private lemma applyMatrix_isotropicElasticity_unitShear (K G : ℝ) :
    applyMatrix (isotropicElasticity K G) unitShearFinThree =
      (2 * G) • unitShearFinThree := by
  have htr : unitShearFinThree.trace = 0 := by
    rw [Matrix.trace, Fin.sum_univ_three]; simp [unitShearFinThree]
  rw [isotropicElasticity_apply_symm_eq K G isSymm_unitShearFinThree, htr, mul_zero,
    zero_smul, zero_add, deviatoric_eq_self_iff.mpr htr]

private lemma diagNegOneOneOne_mem_orthogonalGroup :
    (Matrix.diagonal ![-1, 1, 1] : Matrix (Fin 3) (Fin 3) ℝ) ∈
      Matrix.orthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]

/-- Concrete non-degenerate intended-domain witness on `Fin 3` instantiating
`HybridSurrogateWithPrecalibratedExtractor.unrollStress_conj_orthogonal` with an equivariant
elastic reference model at fixed parameters `(2, 1)`, stress-invariant projection
`fun _ σ ↦ featureI1J2 σ` (Section 4.4 `[I_1^{\bar{\sigma}}, J_2^{\bar{\sigma}}]`), a
non-constant encoder, an equivariant elastic decoder, a nontrivial orthogonal reflection
`Q ≠ 1`, and a nonzero symmetric pure-shear strain path. -/
theorem exists_precalibratedExtractor_conj_orthogonal_witness :
    ∃ (H : HybridSurrogateWithPrecalibratedExtractor
        (Matrix (Fin 3) (Fin 3) ℝ) (Matrix (Fin 3) (Fin 3) ℝ)
        (Matrix (Fin 3) (Fin 3) ℝ) (Matrix (Fin 3) (Fin 3) ℝ)
        (ℝ × ℝ) (Matrix (Fin 3) (Fin 3) ℝ) (Fin 2 → ℝ) (ℝ × ℝ))
      (Q : Matrix (Fin 3) (Fin 3) ℝ)
      (εPath : ℕ → Matrix (Fin 3) (Fin 3) ℝ),
      IsOrthogonalEquivariantDecoder H.refModel ∧
      H.projectFeature = (fun _ σ ↦ featureI1J2 σ) ∧
      (∃ φ₁ φ₂, H.encoder φ₁ ≠ H.encoder φ₂) ∧
      IsOrthogonalEquivariantDecoder H.decoder ∧
      Q ∈ Matrix.orthogonalGroup (Fin 3) ℝ ∧
      Q ≠ 1 ∧
      (∀ s, (εPath s).IsSymm) ∧
      εPath 1 ≠ 0 ∧
      H.unrollStress 0 0 (fun s ↦ Q * εPath s * Qᵀ) 1 =
        Q * H.unrollStress 0 0 εPath 1 * Qᵀ ∧
      H.unrollStress 0 0 εPath 1 ≠ 0 := by
  let elasticModel : ConstitutiveModel (Matrix (Fin 3) (Fin 3) ℝ) (Matrix (Fin 3) (Fin 3) ℝ)
      (Matrix (Fin 3) (Fin 3) ℝ) (ℝ × ℝ) :=
    { updateState := fun _ _ _ ↦ 0
      evalStress := fun ε _ θ ↦ applyMatrix (isotropicElasticity θ.1 θ.2) ε }
  have helastic : IsOrthogonalEquivariantDecoder elasticModel :=
    { symm_state := fun _ _ _ ↦ isSymm_zero
      conj_state := fun _ _ _ _ ↦ by simp [elasticModel]
      conj_stress := fun θ hQ hε _ ↦
        applyMatrix_isotropicElasticity_conj_orthogonal θ.1 θ.2 hQ hε }
  let H : HybridSurrogateWithPrecalibratedExtractor
      (Matrix (Fin 3) (Fin 3) ℝ) (Matrix (Fin 3) (Fin 3) ℝ)
      (Matrix (Fin 3) (Fin 3) ℝ) (Matrix (Fin 3) (Fin 3) ℝ)
      (ℝ × ℝ) (Matrix (Fin 3) (Fin 3) ℝ) (Fin 2 → ℝ) (ℝ × ℝ) :=
    { refModel := elasticModel, refParam := (2, 1)
      projectFeature := fun _ σ ↦ featureI1J2 σ
      encoder := fun φ ↦ (2 + φ 0 ^ 2, 1 + φ 1), decoder := elasticModel }
  let Q : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![-1, 1, 1]
  have hQ : Q ∈ Matrix.orthogonalGroup (Fin 3) ℝ := diagNegOneOneOne_mem_orthogonalGroup
  have hQ_ne : Q ≠ 1 := fun h ↦ by
    have h00 := congrFun (congrFun h 0) 0; simp [Q] at h00; linarith
  let εPath : ℕ → Matrix (Fin 3) (Fin 3) ℝ := fun s ↦ (s : ℝ) • unitShearFinThree
  have hε : ∀ s, (εPath s).IsSymm := fun s ↦ isSymm_unitShearFinThree.smul (s : ℝ)
  have hε1_eq : εPath 1 = unitShearFinThree := by simp [εPath]
  have hε1_ne : εPath 1 ≠ 0 := fun h ↦ by
    have h01 := congrFun (congrFun h 0) 1; simp [hε1_eq, unitShearFinThree] at h01
  have hunroll :
      H.unrollStress 0 0 (fun s ↦ Q * εPath s * Qᵀ) 1 =
        Q * H.unrollStress 0 0 εPath 1 * Qᵀ := by
    have h0 : Q * (0 : Matrix (Fin 3) (Fin 3) ℝ) * Qᵀ = 0 := by simp
    simpa only [h0] using H.unrollStress_conj_orthogonal helastic
      (fun _ hQ' _ σ ↦ featureI1J2_conj_orthogonal hQ' σ) helastic
      hQ isSymm_zero isSymm_zero hε 1
  have hstress_ne : H.unrollStress 0 0 εPath 1 ≠ 0 := by
    have hσBar : H.refModel.unrollStress 0 εPath (fun _ ↦ H.refParam) 1 =
        (2 : ℝ) • unitShearFinThree := by
      change applyMatrix (isotropicElasticity 2 1) (εPath 1) = _
      rw [hε1_eq, applyMatrix_isotropicElasticity_unitShear, mul_one]
    have hJ2 := deviatoricInvariant2_nonneg (isSymm_unitShearFinThree.smul (2 : ℝ))
    have hG_ge : 1 ≤ (H.unrollParams 0 εPath 1).2 := by
      change 1 + deviatoricInvariant2
        (H.refModel.unrollStress 0 εPath (fun _ ↦ H.refParam) 1) ≥ 1
      rw [hσBar]; linarith
    intro h
    have hstress : H.unrollStress 0 0 εPath 1 =
        (2 * (H.unrollParams 0 εPath 1).2) • unitShearFinThree := by
      change applyMatrix (isotropicElasticity _ _) (εPath 1) = _
      rw [hε1_eq, applyMatrix_isotropicElasticity_unitShear]
    rw [hstress] at h
    have h01 := congrFun (congrFun h 0) 1; simp [unitShearFinThree] at h01; linarith
  exact ⟨H, Q, εPath, helastic, rfl,
    ⟨![0, 0], ![1, 0], fun h ↦ by have h0 := congrArg Prod.fst h; simp [H] at h0⟩,
    helastic, hQ, hQ_ne, hε, hε1_ne, hunroll, hstress_ne⟩

/-- **Impossibility theorem for arbitrary orthogonal-invariant direct stress surrogates**
(Section 4.2, line 610): any direct black-box surrogate $f \circ \mathcal{F}$ mapping any
orthogonal-invariant feature space (`IsOrthogonalInvariantExtractor F`) alone to stress tensors
(`f (F ε)`) assigns *identical* stress matrices to $\varepsilon$ and $Q \varepsilon Q^\top$, so it
can never reproduce 3D linear isotropic elasticity $\mathcal{L}(K, G) : \varepsilon$ for any
nonzero shear modulus $G \ne 0$. -/
theorem direct_invariant_surrogate_cannot_represent_shear_of_invariant
    {Feature : Type*} {F : Matrix (Fin 3) (Fin 3) ℝ → Feature}
    (hF : IsOrthogonalInvariantExtractor F) {K G : ℝ} (hG : G ≠ 0)
    (f : Feature → Matrix (Fin 3) (Fin 3) ℝ) :
    ∃ ε : Matrix (Fin 3) (Fin 3) ℝ, ε.IsSymm ∧
      f (F ε) ≠ applyMatrix (isotropicElasticity K G) ε := by
  let Q : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![-1, 1, 1]
  have hQ : Q ∈ Matrix.orthogonalGroup (Fin 3) ℝ := diagNegOneOneOne_mem_orthogonalGroup
  by_contra hall
  push Not at hall
  have h1 := hall unitShearFinThree isSymm_unitShearFinThree
  have h2 := hall (Q * unitShearFinThree * Qᵀ) (isSymm_conj_orthogonal isSymm_unitShearFinThree)
  rw [hF hQ unitShearFinThree, h1, applyMatrix_isotropicElasticity_conj_orthogonal K G hQ
    isSymm_unitShearFinThree, applyMatrix_isotropicElasticity_unitShear] at h2
  have h01 := congrFun (congrFun h2 0) 1
  simp [Q, unitShearFinThree, Matrix.mul_apply, Fin.sum_univ_three] at h01
  exact hG (by linarith)

/-- Specialization of `direct_invariant_surrogate_cannot_represent_shear_of_invariant` to the
two-invariant feature extractor `featureI1I2` ($[I_1^\varepsilon, I_2^\varepsilon]$). -/
theorem direct_invariant_surrogate_cannot_represent_shear {K G : ℝ} (hG : G ≠ 0)
    (f : (Fin 2 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) :
    ∃ ε : Matrix (Fin 3) (Fin 3) ℝ, ε.IsSymm ∧
      f (featureI1I2 ε) ≠ applyMatrix (isotropicElasticity K G) ε :=
  direct_invariant_surrogate_cannot_represent_shear_of_invariant
    featureI1I2_conj_orthogonal hG f

end FrameIndependence

/-! ### 4. History-Aware Invariant Feature Extractor (Section 4.2, Eq. (633)) -/

section HistoryAwareFeatures

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Scalar invariant intensity $I_1(\varepsilon)^2 + J_2(\varepsilon)$ maximized over history in
`paper.tex` Eq. (634). -/
noncomputable def strainIntensity (ε : Matrix ι ι ℝ) : ℝ :=
  tensorInvariant1 ε ^ 2 + deviatoricInvariant2 ε

theorem strainIntensity_def (ε : Matrix ι ι ℝ) :
    strainIntensity ε = tensorInvariant1 ε ^ 2 + deviatoricInvariant2 ε := rfl

/-- Orthogonal frame invariance of `strainIntensity` under $Q \in O(\iota)$. -/
theorem strainIntensity_conj_orthogonal {Q : Matrix ι ι ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup ι ℝ) (ε : Matrix ι ι ℝ) :
    strainIntensity (Q * ε * Qᵀ) = strainIntensity ε := by
  rw [strainIntensity_def, strainIntensity_def, tensorInvariant1_conj_orthogonal hQ ε,
    deviatoricInvariant2_conj_orthogonal hQ ε]

/-- Historical peak step index $t^* \in \{0, \dots, T\}$ maximizing `val t` along `[0, T]`
(updating to the newer step when `val t* ≤ val (t + 1)` so monotone paths track $t^* = T$). -/
noncomputable def argmaxStep (val : ℕ → ℝ) : ℕ → ℕ
  | 0 => 0
  | T + 1 => by
      classical
      exact if val (argmaxStep val T) ≤ val (T + 1) then T + 1 else argmaxStep val T

@[simp]
theorem argmaxStep_zero (val : ℕ → ℝ) : argmaxStep val 0 = 0 := rfl

theorem argmaxStep_succ (val : ℕ → ℝ) (T : ℕ) :
    argmaxStep val (T + 1) = by
      classical
      exact if val (argmaxStep val T) ≤ val (T + 1) then T + 1 else argmaxStep val T := rfl

/-- `argmaxStep val T` always lies in `[0, T]`. -/
theorem argmaxStep_le (val : ℕ → ℝ) (T : ℕ) : argmaxStep val T ≤ T := by
  induction T with
  | zero => exact le_rfl
  | succ T ih =>
    classical
    rw [argmaxStep_succ]; split_ifs <;> [exact le_rfl; exact Nat.le_succ_of_le ih]

/-- `argmaxStep val T` maximizes `val` over all $t \le T$. -/
theorem le_val_argmaxStep (val : ℕ → ℝ) {T t : ℕ} (ht : t ≤ T) :
    val t ≤ val (argmaxStep val T) := by
  induction T with
  | zero => obtain rfl : t = 0 := Nat.eq_zero_of_le_zero ht; exact le_rfl
  | succ T ih =>
    classical
    rw [argmaxStep_succ]
    rcases Nat.of_le_succ ht with hle | rfl <;> split_ifs with hcmp
    · exact (ih hle).trans hcmp
    · exact ih hle
    · exact le_rfl
    · exact le_of_lt (lt_of_not_ge hcmp)

/-- History-aware invariant feature vector (Section 4.2, `paper.tex` Eq. (634)):
$\boldsymbol{\varphi}_T = [\overline{I}_1^\varepsilon, \overline{I}_2^\varepsilon]_T =
[I_1^\varepsilon(\varepsilon_{t^*}), I_2^\varepsilon(\varepsilon_{t^*})]$ where
$t^* = \mathrm{argmax}_{0 \le t \le T} ((I_1^\varepsilon)_t^2 + (J_2^\varepsilon)_t)$.
Note: `paper.tex` Eq. (634) prints strict bounds $0 < t < T$ and uses $\mathrm{argmax}$ as
shorthand for the feature vector evaluated at the maximizing step, whereas the intended meaning
(confirmed by line 636's reduction on monotonic paths) is evaluating
$[I_1^\varepsilon, I_2^\varepsilon]$ at
$t^* = \mathrm{argmax}_{0 \le t \le T} ((I_1^\varepsilon)_t^2 + (J_2^\varepsilon)_t)$. -/
noncomputable def historyAwareI1I2 (εPath : ℕ → Matrix ι ι ℝ) (T : ℕ) : Fin 2 → ℝ :=
  featureI1I2 (εPath (argmaxStep (fun t ↦ strainIntensity (εPath t)) T))

theorem historyAwareI1I2_def (εPath : ℕ → Matrix ι ι ℝ) (T : ℕ) :
    historyAwareI1I2 εPath T =
      featureI1I2 (εPath (argmaxStep (fun t ↦ strainIntensity (εPath t)) T)) := rfl

/-- Orthogonal frame invariance of `historyAwareI1I2` under $Q \in O(\iota)$. -/
theorem historyAwareI1I2_conj_orthogonal {Q : Matrix ι ι ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup ι ℝ) (εPath : ℕ → Matrix ι ι ℝ) (T : ℕ) :
    historyAwareI1I2 (fun t ↦ Q * εPath t * Qᵀ) T = historyAwareI1I2 εPath T := by
  have hval :
      (fun t ↦ strainIntensity (Q * εPath t * Qᵀ)) = fun t ↦ strainIntensity (εPath t) :=
    funext fun t ↦ strainIntensity_conj_orthogonal hQ (εPath t)
  rw [historyAwareI1I2_def, historyAwareI1I2_def, hval]
  exact featureI1I2_conj_orthogonal hQ _

/-- **Consistency on monotonic training paths** (Section 4.2, line 636):
whenever `strainIntensity ∘ εPath` is nondecreasing on `[0, T]` (such as every proportional
monotonic loading path $\varepsilon_t = c_t \bar{\varepsilon}$ with $0 \le c_0 \le \dots \le c_T$
for symmetric $\bar{\varepsilon}$), `argmaxStep` equals `T` and `historyAwareI1I2 εPath T`
coincides identically with the instantaneous feature `featureI1I2 (εPath T)`. -/
theorem argmaxStep_eq_self_of_monotoneOn {val : ℕ → ℝ} {T : ℕ}
    (hmono : ∀ ⦃s t⦄, s ≤ t → t ≤ T → val s ≤ val t) :
    argmaxStep val T = T := by
  induction T with
  | zero => rfl
  | succ T ih =>
    classical
    rw [argmaxStep_succ, ih (fun s t hst htT ↦ hmono hst (Nat.le_succ_of_le htT))]
    split_ifs with hle
    · rfl
    · exact absurd (hmono (Nat.le_succ T) le_rfl) hle

theorem historyAwareI1I2_eq_featureI1I2_of_monotone {εPath : ℕ → Matrix ι ι ℝ} {T : ℕ}
    (hmono : ∀ ⦃s t⦄, s ≤ t → t ≤ T →
      strainIntensity (εPath s) ≤ strainIntensity (εPath t)) :
    historyAwareI1I2 εPath T = featureI1I2 (εPath T) := by
  rw [historyAwareI1I2_def, argmaxStep_eq_self_of_monotoneOn hmono]

/-- Proportional monotonic rays $\varepsilon_t = c_t \cdot \bar{\varepsilon}$
($0 \le c_0 \le c_1 \le \dots$) of any symmetric strain direction $\bar{\varepsilon}$ automatically
have nondecreasing `strainIntensity`, hence `historyAwareI1I2` reduces identically to
`featureI1I2 (εPath T)`. -/
theorem strainIntensity_monotone_along_ray {εBar : Matrix ι ι ℝ} (hSymm : εBar.IsSymm)
    {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hle : c₁ ≤ c₂) :
    strainIntensity (c₁ • εBar) ≤ strainIntensity (c₂ • εBar) := by
  rw [strainIntensity_def, strainIntensity_def, tensorInvariant1_smul, tensorInvariant1_smul,
    deviatoricInvariant2_smul, deviatoricInvariant2_smul]
  have hsq : c₁ ^ 2 ≤ c₂ ^ 2 := by
    refine sq_le_sq.mpr ?_
    rw [abs_of_nonneg hc₁, abs_of_nonneg (hc₁.trans hle)]
    exact hle
  have hJ : 0 ≤ deviatoricInvariant2 εBar := deviatoricInvariant2_nonneg hSymm
  have hI : 0 ≤ tensorInvariant1 εBar ^ 2 := sq_nonneg _
  nlinarith

/-- **Parameter freezing on unloading** (Section 4.2, lines 635–650):
if the strain path enters an unloading branch after $T_0$ such that
`strainIntensity (εPath t) < strainIntensity (εPath T₀)` for all $T_0 < t \le T$, then both
`historyAwareI1I2 εPath T` and any encoder output `D (historyAwareI1I2 εPath T)` remain frozen at
their $T_0$ values (producing secant damage-like linear unloading to the origin). -/
theorem historyAwareI1I2_frozen_on_unloading {εPath : ℕ → Matrix ι ι ℝ} {T₀ k : ℕ}
    (hunload : ∀ j, 1 ≤ j → j ≤ k →
      strainIntensity (εPath (T₀ + j)) < strainIntensity (εPath T₀)) :
    historyAwareI1I2 εPath (T₀ + k) = historyAwareI1I2 εPath T₀ := by
  suffices hstep : argmaxStep (fun t ↦ strainIntensity (εPath t)) (T₀ + k) =
      argmaxStep (fun t ↦ strainIntensity (εPath t)) T₀ by
    rw [historyAwareI1I2_def, historyAwareI1I2_def, hstep]
  induction k with
  | zero => simp
  | succ k ih =>
    classical
    have hk := ih (fun j hj1 hjk ↦ hunload j hj1 (Nat.le_succ_of_le hjk))
    rw [show T₀ + (k + 1) = (T₀ + k) + 1 by omega, argmaxStep_succ, hk]
    have hpeak := le_val_argmaxStep (fun t ↦ strainIntensity (εPath t)) (T := T₀) le_rfl
    have hlt := hunload (k + 1) (by omega) le_rfl
    rw [show T₀ + (k + 1) = (T₀ + k) + 1 by omega] at hlt
    split_ifs with hle
    · exact absurd hle (not_le.mpr (lt_of_lt_of_le hlt hpeak))
    · rfl

end HistoryAwareFeatures

end Papers.arxiv_2301_13547
