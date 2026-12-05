module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. B. C. M. Rocha, P. Kerfriden, F. P. van
   der Meer, "Machine learning of evolving physics-based material models for multiscale solid
   mechanics", arXiv:2301.13547 (v1), https://arxiv.org/abs/2301.13547. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Elasticity.TensorInvariants
public import Papers.arxiv_2301_13547.MaterialDecoders
public import Papers.arxiv_2301_13547.MelroPlasticity
public import Papers.arxiv_2301_13547.NeuralEncoder

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Online Stabilization Wrapper, Acoustic-Tensor Localization Loss, and Step-Size Sensitivity

Formalization of Sections 3.5–3.6 (`\label{SEstabilization}`, lines 469–516) and Section 4.5
(explicit parameter-update step-size bound, lines 835–913) of Rocha, Kerfriden, and van der Meer
(`arXiv:2301.13547v1`), built over `PaperLib.Analysis.Elasticity.TensorInvariants`,
`PaperLib.Analysis.Elasticity.J2Plasticity`, `Papers.arxiv_2301_13547.MaterialDecoders`,
`Papers.arxiv_2301_13547.MelroPlasticity`, and `Papers.arxiv_2301_13547.NeuralEncoder`:

1. **Semi-explicit online predictor-corrector state wrapper
   (`Papers.arxiv_2301_13547.OnlineWrapperState`,
   `Papers.arxiv_2301_13547.wrapperStep`, lines 476–496)**:
   - Models the exact macroscopic Gauss-point wrapper state
     $(\boldsymbol{\varepsilon}_{\mathrm{old}}, \boldsymbol{\alpha}_{\mathrm{old}},
     \boldsymbol{\theta}, \mathcal{D})$,
   - Frozen-parameter Newton iteration (`wrapperIterate`): evaluates
     $(\boldsymbol{\sigma}^\Omega, \mathbf{D}^\Omega, \boldsymbol{\alpha}_{\mathrm{new}}) =
     \mathcal{M}(\boldsymbol{\varepsilon}_{\mathrm{new}}^\Omega,
     \boldsymbol{\alpha}_{\mathrm{old}}, \boldsymbol{\theta})$ with $\boldsymbol{\theta}$ held
     strictly fixed during global Newton–Raphson iterations (line 474),
   - Post-convergence commit (`wrapperCommit`): commits $(\boldsymbol{\varepsilon}_{\mathrm{old}},
     \boldsymbol{\alpha}_{\mathrm{old}})$ and updates $\boldsymbol{\theta} \leftarrow
     \mathcal{D}(\mathcal{F}(\boldsymbol{\varepsilon}_{\mathrm{new}}))$ for the upcoming step
     (lines 484–489),
   - Instability stabilization branch (`wrapperStabilize`, lines 490–494): on the first global
     iteration of an unstable step, updates $\mathcal{D} \leftarrow \mathrm{stabilizeNetwork}$ and
     recomputes $\boldsymbol{\theta} \leftarrow
     \mathcal{D}(\mathcal{F}(\boldsymbol{\varepsilon}_{\mathrm{old}}))$
     from the *previous* converged strain so $\boldsymbol{\theta}$ stays fixed for all subsequent
     Newton iterations,
   - Full step control flow (`wrapperStep`, lines 483–495) combining iteration, convergence commit,
     and first-iteration instability stabilization.
2. **Inherited stability vs. non-associative localization loss
   (`Papers.arxiv_2301_13547.IsStronglyElliptic`,
   `Papers.arxiv_2301_13547.HasPosAcousticDet`,
   `Papers.arxiv_2301_13547.IsEllipticSemidefinite`,
   `Papers.arxiv_2301_13547.stabilityLoss`, lines 500–516)**:
   - True Legendre–Hadamard strong ellipticity (`(acousticTensor D n).PosDef` for all $n \ne 0$)
     implying `HasPosAcousticDet` ($\det \mathbf{Q}(\mathbf{D}^\Omega, \mathbf{n}) > 0$ for all
     $\mathbf{n} \in \mathbb{R}^d \setminus \{0\}$, line 510), and positive semidefinite
     ellipticity (`(acousticTensor D n).PosSemidef`),
   - Proves **inherited unconditional stability** for elastic decoders (with $K > 0, G > 0$) and
     $J_2$ decoders (with $K > 0, G > 0, h > 0$ or $h \ge 0$ positive semidefiniteness) for *every*
     bounded neural encoder $\mathcal{D}$ (Section 3.5, line 500),
   - Formalizes the acoustic-tensor localization loss
     $L_{\mathrm{Q}}(\mathbf{D}^\Omega, \mathbf{Q}_0, \mathbf{n}_d) =
     -\frac{\langle \det \mathbf{Q} \rangle_-}{\det \mathbf{Q}_0}$ (`\label{EQstabilityloss}`,
     line 512) using the negative part $\langle x \rangle_- = \min(0, x)$: proves $L_{\mathrm{Q}}
     \ge 0$ when $\det \mathbf{Q}_0 > 0$, $L_{\mathrm{Q}} = 0 \iff \det \mathbf{Q} \ge 0$, strict
     positivity $L_{\mathrm{Q}} > 0$ iff $\det \mathbf{Q} < 0$, and triggers it constructively on
     the non-associative Melro tangent stiffness (`melroTangentTensor`).
3. **Explicit parameter-update step-size consistency (Section 4.5, line 912)**:
   - Quantifies the one-step lag error $\|\boldsymbol{\theta}_t^{\mathrm{explicit}} -
     \boldsymbol{\theta}_t^{\mathrm{implicit}}\| =
     \|\mathcal{D}(\mathcal{F}(\boldsymbol{\varepsilon}_{t-1})) -
     \mathcal{D}(\mathcal{F}(\boldsymbol{\varepsilon}_t))\| \le L_{\mathcal{D}\circ\mathcal{F}}
     \|\Delta \boldsymbol{\varepsilon}_t\|$,
     and specializes it directly to SELU feedforward encoders (`evalBoundedEncoder` with `selu`)
     composed with any Lipschitz feature extractor (`exists_explicitParamLagError_seluEncoder`).

## Main declarations

- `Papers.arxiv_2301_13547.OnlineWrapperState`, `Papers.arxiv_2301_13547.wrapperIterate`,
  `Papers.arxiv_2301_13547.wrapperIterate_fixed_param`,
  `Papers.arxiv_2301_13547.wrapperCommit`, `Papers.arxiv_2301_13547.wrapperCommit_paramCur`,
  `Papers.arxiv_2301_13547.wrapperStabilize`,
  `Papers.arxiv_2301_13547.wrapperStabilize_stateOld`,
  `Papers.arxiv_2301_13547.wrapperStabilize_paramCur`,
  `Papers.arxiv_2301_13547.wrapperStep`,
  `Papers.arxiv_2301_13547.wrapperStep_stress_tangent`,
  `Papers.arxiv_2301_13547.wrapperStep_state_not_converged_stable`,
  `Papers.arxiv_2301_13547.wrapperStep_state_converged_stable`,
  `Papers.arxiv_2301_13547.wrapperStep_state_firstIter_unstable`.
- `Papers.arxiv_2301_13547.IsStronglyElliptic`,
  `Papers.arxiv_2301_13547.isStronglyElliptic_iff`,
  `Papers.arxiv_2301_13547.HasPosAcousticDet`,
  `Papers.arxiv_2301_13547.hasPosAcousticDet_iff`,
  `Papers.arxiv_2301_13547.IsStronglyElliptic.hasPosAcousticDet`,
  `Papers.arxiv_2301_13547.IsEllipticSemidefinite`,
  `Papers.arxiv_2301_13547.isEllipticSemidefinite_iff`,
  `Papers.arxiv_2301_13547.IsEllipticSemidefinite.det_nonneg`,
  `Papers.arxiv_2301_13547.isStronglyElliptic_elasticDecoder`,
  `Papers.arxiv_2301_13547.isStronglyElliptic_j2Decoder_hardening`,
  `Papers.arxiv_2301_13547.isEllipticSemidefinite_j2Decoder_perfectPlastic`,
  `Papers.arxiv_2301_13547.negPart`, `Papers.arxiv_2301_13547.stabilityLoss`,
  `Papers.arxiv_2301_13547.stabilityLoss_nonneg`,
  `Papers.arxiv_2301_13547.stabilityLoss_eq_zero_iff`,
  `Papers.arxiv_2301_13547.stabilityLoss_pos_iff`,
  `Papers.arxiv_2301_13547.exists_stabilityLoss_trigger_witness`.
- `Papers.arxiv_2301_13547.explicitParamLagError_le`,
  `Papers.arxiv_2301_13547.exists_explicitParamLagError_seluEncoder`,
  `Papers.arxiv_2301_13547.exists_joint_hybrid_surrogate_fin_three`.

## Source correspondence

- `paper.tex`:
  - Subsections 3.5–3.6 (`\label{SEstabilization}`, lines 469–516): `\label{ALwrapper}`, inherited
    $J_2$ stability (line 500), non-associative Melro tangent instability (line 503), acoustic
    tensor $\mathbf{Q} = \mathbf{n}_d^\top \mathbf{D}^\Omega \mathbf{n}_d$ (line 507), positive
    determinant condition (line 510), and localization loss `\label{EQstabilityloss}` (line 512).
  - Subsection 4.5 (lines 835–913): explicit parameter-update step-size dependence (line 912).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2301_13547

open Elasticity Matrix
open scoped Matrix.Norms.Frobenius InnerProductSpace

/-! ### 1. Semi-Explicit Online Material Wrapper -/

section OnlineWrapper

/-- Internal state of the minimally intrusive macroscopic Gauss-point material wrapper
(`\label{ALwrapper}`, lines 476–496), combining a physics-based constitutive decoder that returns
`(stress, tangent, stateNew)` together with the currently committed strain, internal state, fixed
parameters, and encoder map $\mathcal{D}$. -/
structure OnlineWrapperState (Strain Stress State Tangent Feature Param : Type*) where
  /-- Feature extractor $\mathcal{F}$. -/
  extractor : Strain → Feature
  /-- Current (possibly online-stabilized) encoder $\mathcal{D}$. -/
  encoder : Feature → Param
  /-- Latest converged strain $\boldsymbol{\varepsilon}_{\mathrm{old}}$. -/
  strainOld : Strain
  /-- Latest committed internal state $\boldsymbol{\alpha}_{\mathrm{old}}$. -/
  stateOld : State
  /-- Frozen material parameters $\boldsymbol{\theta}$ for the current time step. -/
  paramCur : Param
  /-- Nested constitutive decoder evaluating $(\sigma^\Omega, D^\Omega, \alpha_{\mathrm{new}})$. -/
  evalDecoder : Strain → State → Param → Stress × Tangent × State

/-- Step 1 of `\label{ALwrapper}` (line 483): evaluate nested decoder at trial strain
$\boldsymbol{\varepsilon}_{\mathrm{new}}^\Omega$ using committed internal state
$\boldsymbol{\alpha}_{\mathrm{old}}$ and *frozen* current parameters $\boldsymbol{\theta}$. -/
def wrapperIterate {Strain Stress State Tangent Feature Param : Type*}
    (W : OnlineWrapperState Strain Stress State Tangent Feature Param) (εNew : Strain) :
    Stress × Tangent × State :=
  W.evalDecoder εNew W.stateOld W.paramCur

/-- During all non-stabilized global Newton–Raphson iterations of a time step, `wrapperIterate`
evaluates the decoder strictly at the fixed parameter vector `W.paramCur`, leaving the encoder
unmodified and ensuring the tangent stiffness comes exclusively from the decoder (line 474). -/
theorem wrapperIterate_fixed_param {Strain Stress State Tangent Feature Param : Type*}
    (W : OnlineWrapperState Strain Stress State Tangent Feature Param) (εNew : Strain) :
    (wrapperIterate W εNew).1 = (W.evalDecoder εNew W.stateOld W.paramCur).1 ∧
      (wrapperIterate W εNew).2.1 = (W.evalDecoder εNew W.stateOld W.paramCur).2.1 :=
  ⟨rfl, rfl⟩

/-- Convergence commit branch of `\label{ALwrapper}` (lines 484–489): commits `εNew` and
`αNew`, computes new features $\boldsymbol{\varphi}_{\mathrm{new}} =
\mathcal{F}(\boldsymbol{\varepsilon}_{\mathrm{new}})$,
and updates $\boldsymbol{\theta} \leftarrow \mathcal{D}(\boldsymbol{\varphi}_{\mathrm{new}})$
for the upcoming time step. -/
def wrapperCommit {Strain Stress State Tangent Feature Param : Type*}
    (W : OnlineWrapperState Strain Stress State Tangent Feature Param)
    (εNew : Strain) (αNew : State) :
    OnlineWrapperState Strain Stress State Tangent Feature Param :=
  { W with
    strainOld := εNew
    stateOld := αNew
    paramCur := W.encoder (W.extractor εNew) }

@[simp]
theorem wrapperCommit_paramCur {Strain Stress State Tangent Feature Param : Type*}
    (W : OnlineWrapperState Strain Stress State Tangent Feature Param)
    (εNew : Strain) (αNew : State) :
    (wrapperCommit W εNew αNew).paramCur = W.encoder (W.extractor εNew) := rfl

/-- Instability stabilization branch of `\label{ALwrapper}` (lines 490–494): updates the encoder
`encoder ← stabilizeNetwork W.encoder εNew`, recomputes features from the *previous* converged
strain $\boldsymbol{\varepsilon}_{\mathrm{old}}^\Omega$, and updates `paramCur` for the current
time step (without modifying committed `strainOld` or `stateOld`). -/
def wrapperStabilize {Strain Stress State Tangent Feature Param : Type*}
    (W : OnlineWrapperState Strain Stress State Tangent Feature Param)
    (stabilizeNetwork : (Feature → Param) → Strain → (Feature → Param))
    (εNew : Strain) :
    OnlineWrapperState Strain Stress State Tangent Feature Param :=
  let enc' := stabilizeNetwork W.encoder εNew
  { W with
    encoder := enc'
    paramCur := enc' (W.extractor W.strainOld) }

@[simp]
theorem wrapperStabilize_stateOld {Strain Stress State Tangent Feature Param : Type*}
    (W : OnlineWrapperState Strain Stress State Tangent Feature Param)
    (stabilizeNetwork : (Feature → Param) → Strain → (Feature → Param))
    (εNew : Strain) :
    (wrapperStabilize W stabilizeNetwork εNew).stateOld = W.stateOld := rfl

@[simp]
theorem wrapperStabilize_paramCur {Strain Stress State Tangent Feature Param : Type*}
    (W : OnlineWrapperState Strain Stress State Tangent Feature Param)
    (stabilizeNetwork : (Feature → Param) → Strain → (Feature → Param))
    (εNew : Strain) :
    (wrapperStabilize W stabilizeNetwork εNew).paramCur =
      stabilizeNetwork W.encoder εNew (W.extractor W.strainOld) := rfl

/-- Full semi-explicit wrapper call of `\label{ALwrapper}` (lines 483–495):
evaluates the nested decoder at `(εNew, W.stateOld, W.paramCur)` for the current global Newton
iteration, commits the step on convergence (`converged = true`), and triggers online network
retraining/stabilization from `W.strainOld` on the first iteration of an unstable step
(`firstIter = true`, `unstable = true`). -/
def wrapperStep {Strain Stress State Tangent Feature Param : Type*}
    (W : OnlineWrapperState Strain Stress State Tangent Feature Param)
    (stabilizeNetwork : (Feature → Param) → Strain → (Feature → Param))
    (εNew : Strain) (converged firstIter unstable : Bool) :
    Stress × Tangent × OnlineWrapperState Strain Stress State Tangent Feature Param :=
  let res := wrapperIterate W εNew
  let W₁ := if converged then wrapperCommit W εNew res.2.2 else W
  let W₂ := if firstIter && unstable then wrapperStabilize W₁ stabilizeNetwork εNew else W₁
  (res.1, res.2.1, W₂)

@[simp]
theorem wrapperStep_stress_tangent {Strain Stress State Tangent Feature Param : Type*}
    (W : OnlineWrapperState Strain Stress State Tangent Feature Param)
    (stab : (Feature → Param) → Strain → (Feature → Param))
    (εNew : Strain) (c f u : Bool) :
    (wrapperStep W stab εNew c f u).1 = (wrapperIterate W εNew).1 ∧
      (wrapperStep W stab εNew c f u).2.1 = (wrapperIterate W εNew).2.1 :=
  ⟨rfl, rfl⟩

@[simp]
theorem wrapperStep_state_not_converged_stable {Strain Stress State Tangent Feature Param : Type*}
    (W : OnlineWrapperState Strain Stress State Tangent Feature Param)
    (stab : (Feature → Param) → Strain → (Feature → Param))
    (εNew : Strain) (f : Bool) :
    (wrapperStep W stab εNew false f false).2.2 = W := by
  simp [wrapperStep]

@[simp]
theorem wrapperStep_state_converged_stable {Strain Stress State Tangent Feature Param : Type*}
    (W : OnlineWrapperState Strain Stress State Tangent Feature Param)
    (stab : (Feature → Param) → Strain → (Feature → Param))
    (εNew : Strain) (f : Bool) :
    (wrapperStep W stab εNew true f false).2.2 =
      wrapperCommit W εNew (wrapperIterate W εNew).2.2 := by
  simp [wrapperStep]

@[simp]
theorem wrapperStep_state_firstIter_unstable {Strain Stress State Tangent Feature Param : Type*}
    (W : OnlineWrapperState Strain Stress State Tangent Feature Param)
    (stab : (Feature → Param) → Strain → (Feature → Param))
    (εNew : Strain) :
    (wrapperStep W stab εNew false true true).2.2 = wrapperStabilize W stab εNew := by
  simp [wrapperStep]

end OnlineWrapper

/-! ### 2. Inherited Elliptic Stability and Acoustic-Tensor Loss -/

section EllipticStabilityAndLoss

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Strong ellipticity (Legendre–Hadamard stability) of a fourth-order tangent stiffness tensor
`D`: for every nonzero localization normal $\mathbf{n} \ne 0$, the acoustic tensor
$\mathbf{Q}(\mathbf{D}, \mathbf{n})_{ik} = \sum_{j,l} n_j D_{ijkl} n_l$ is strictly positive
definite. -/
def IsStronglyElliptic (D : FourthOrderTensor ι) : Prop :=
  ∀ n : ι → ℝ, n ≠ 0 → (acousticTensor D n).PosDef

omit [DecidableEq ι] in
@[simp]
theorem isStronglyElliptic_iff (D : FourthOrderTensor ι) :
    IsStronglyElliptic D ↔ ∀ n : ι → ℝ, n ≠ 0 → (acousticTensor D n).PosDef :=
  Iff.rfl

/-- Positive acoustic-tensor determinant condition (line 510):
$\det \mathbf{Q}(\mathbf{D}, \mathbf{n}) > 0$ for every nonzero localization normal
$\mathbf{n} \ne 0$. -/
def HasPosAcousticDet (D : FourthOrderTensor ι) : Prop :=
  ∀ n : ι → ℝ, n ≠ 0 → 0 < (acousticTensor D n).det

@[simp]
theorem hasPosAcousticDet_iff (D : FourthOrderTensor ι) :
    HasPosAcousticDet D ↔ ∀ n : ι → ℝ, n ≠ 0 → 0 < (acousticTensor D n).det :=
  Iff.rfl

/-- Strong ellipticity implies strict positivity of the acoustic-tensor determinant along every
nonzero direction $\mathbf{n} \ne 0$. -/
theorem IsStronglyElliptic.hasPosAcousticDet {D : FourthOrderTensor ι}
    (h : IsStronglyElliptic D) : HasPosAcousticDet D :=
  fun n hn ↦ (h n hn).det_pos

/-- Semidefinite ellipticity: for every localization normal $\mathbf{n}$, the acoustic tensor
$\mathbf{Q}(\mathbf{D}, \mathbf{n})$ is positive semidefinite. -/
def IsEllipticSemidefinite (D : FourthOrderTensor ι) : Prop :=
  ∀ n : ι → ℝ, (acousticTensor D n).PosSemidef

omit [DecidableEq ι] in
@[simp]
theorem isEllipticSemidefinite_iff (D : FourthOrderTensor ι) :
    IsEllipticSemidefinite D ↔ ∀ n : ι → ℝ, (acousticTensor D n).PosSemidef :=
  Iff.rfl

/-- Semidefinite ellipticity implies $\det \mathbf{Q}(\mathbf{D}, \mathbf{n}) \ge 0$ for every
localization normal $\mathbf{n}$. -/
theorem IsEllipticSemidefinite.det_nonneg {D : FourthOrderTensor ι}
    (h : IsEllipticSemidefinite D) (n : ι → ℝ) : 0 ≤ (acousticTensor D n).det :=
  (h n).det_nonneg

/-- **Inherited stability for linear-elastic hybrid surrogates**: for any bounded encoder
producing $(E, \nu) \in (E_{\mathrm{low}}, E_{\mathrm{upp}}) \times (0, 1/2)$ with
$E_{\mathrm{low}} > 0$ (e.g. Eq. (587)), the resulting isotropic stiffness tensor is unconditionally
strongly elliptic for every strain path and every network weights. -/
theorem isStronglyElliptic_elasticDecoder [Nonempty ι] {E ν : ℝ}
    (hE : 0 < E) (hν₀ : 0 < ν) (hν₁ : ν < 1 / 2) :
    IsStronglyElliptic (isotropicElasticity (ι := ι)
      (elasticParamOfENu E ν).bulk (elasticParamOfENu E ν).shear) := by
  intro n hn
  have ⟨hK, hG⟩ := elasticParamOfENu_pos hE (by linarith) hν₁
  have hd : (1 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos (α := ι)
  have hP : 0 < (elasticParamOfENu E ν).bulk +
      (2 - (2 : ℝ) / (Fintype.card ι : ℝ)) * (elasticParamOfENu E ν).shear := by
    have hcoeff : 0 ≤ 2 - (2 : ℝ) / (Fintype.card ι : ℝ) := by
      rw [sub_nonneg, div_le_iff₀ (by positivity)]
      linarith
    have hmul : 0 ≤ (2 - (2 : ℝ) / (Fintype.card ι : ℝ)) * (elasticParamOfENu E ν).shear :=
      mul_nonneg hcoeff hG.le
    linarith
  exact posDef_acousticTensor_isotropicElasticity hG hP hn

/-- **Inherited stability for $J_2$ decoders (Section 3.5, line 500)**:
for any bulk modulus $K > 0$, shear modulus $G > 0$, hardening modulus $h > 0$, and arbitrary
bounded encoder output $\sigma_{\mathrm{y}} \in (10, 10^3)$, the associative $J_2$ tangent
stiffness tensor is unconditionally strongly elliptic (`PosDef` for all $n \ne 0$). -/
theorem isStronglyElliptic_j2Decoder_hardening [Nonempty ι] {K G h : ℝ}
    (hK : 0 < K) (hG : 0 < G) (hh : 0 < h) {N : Matrix ι ι ℝ}
    (hNsymm : N.IsSymm) (hNtr : N.trace = 0) (hNnorm : ‖N‖ = 1) :
    IsStronglyElliptic (j2TangentTensor K G h N) := fun _ hn ↦
  posDef_acousticTensor_j2TangentTensor_of_pos hK hG hh hNsymm hNtr hNnorm hn

/-- **Inherited semidefinite stability for perfectly-plastic $J_2$ decoders ($h = 0$, line 500)**:
for all $K \ge 0, G > 0$ and any bounded encoder yield stress $\sigma_{\mathrm{y}}$, the
acoustic tensor is unconditionally positive semidefinite (`PosSemidef` for all $\mathbf{n}$). -/
theorem isEllipticSemidefinite_j2Decoder_perfectPlastic [Nonempty ι] {K G : ℝ}
    (hK : 0 ≤ K) (hG : 0 < G) {N : Matrix ι ι ℝ}
    (hNsymm : N.IsSymm) (hNtr : N.trace = 0) (hNnorm : ‖N‖ = 1) :
    IsEllipticSemidefinite (j2TangentTensor K G 0 N) := fun n ↦
  posSemidef_acousticTensor_j2TangentTensor hK hG le_rfl hNsymm hNtr hNnorm n

/-- Negative-part bracket $\langle x \rangle_- = \min(0, x)$ used in Eq. `\label{EQstabilityloss}`
(line 512) so that $-\langle x \rangle_- = \max(0, -x) \ge 0$. -/
def negPart (x : ℝ) : ℝ := min 0 x

theorem negPart_def (x : ℝ) : negPart x = min 0 x := rfl

theorem negPart_nonpos (x : ℝ) : negPart x ≤ 0 := min_le_left 0 x

theorem negPart_eq_zero_iff {x : ℝ} : negPart x = 0 ↔ 0 ≤ x := by
  simp [negPart_def]

theorem negPart_lt_zero_iff {x : ℝ} : negPart x < 0 ↔ x < 0 := by
  simp [negPart_def]

/-- Acoustic-tensor localization stabilization loss (`\label{EQstabilityloss}`, line 512):
$L_{\mathrm{Q}} = -\frac{\langle \det(\mathbf{Q}) \rangle_-}{\det(\mathbf{Q}_0)}$,
where $\mathbf{Q} = \mathbf{n}_d^\top \mathbf{D}^\Omega \mathbf{n}_d$ (line 508, i.e.,
`acousticTensor D nd`) and $\mathbf{Q}_0$ is a positive reference acoustic tensor. -/
noncomputable def stabilityLoss (D : FourthOrderTensor ι) (Q₀ : Matrix ι ι ℝ)
    (nd : ι → ℝ) : ℝ :=
  -negPart (acousticTensor D nd).det / Q₀.det

theorem stabilityLoss_def (D : FourthOrderTensor ι) (Q₀ : Matrix ι ι ℝ) (nd : ι → ℝ) :
    stabilityLoss D Q₀ nd = -negPart (acousticTensor D nd).det / Q₀.det := rfl

/-- Nonnegativity of `stabilityLoss` whenever the reference acoustic tensor satisfies
$\det(\mathbf{Q}_0) > 0$. -/
theorem stabilityLoss_nonneg {D : FourthOrderTensor ι} {Q₀ : Matrix ι ι ℝ}
    (hQ₀ : 0 < Q₀.det) (nd : ι → ℝ) :
    0 ≤ stabilityLoss D Q₀ nd := by
  rw [stabilityLoss_def]
  exact div_nonneg (neg_nonneg.mpr (negPart_nonpos _)) hQ₀.le

/-- Exact zero-loss characterization of `\label{EQstabilityloss}`:
for $\det(\mathbf{Q}_0) > 0$, $L_{\mathrm{Q}} = 0$ if and only if
$\det(\mathbf{Q}(\mathbf{D}^\Omega, \mathbf{n}_d)) \ge 0$. -/
theorem stabilityLoss_eq_zero_iff {D : FourthOrderTensor ι} {Q₀ : Matrix ι ι ℝ}
    (hQ₀ : 0 < Q₀.det) (nd : ι → ℝ) :
    stabilityLoss D Q₀ nd = 0 ↔ 0 ≤ (acousticTensor D nd).det := by
  rw [stabilityLoss_def, div_eq_zero_iff, or_iff_left hQ₀.ne', neg_eq_zero, negPart_eq_zero_iff]

/-- Strict positivity of `stabilityLoss` triggers stabilization iff
$\det(\mathbf{Q}(\mathbf{D}^\Omega, \mathbf{n}_d)) < 0$. -/
theorem stabilityLoss_pos_iff {D : FourthOrderTensor ι} {Q₀ : Matrix ι ι ℝ}
    (hQ₀ : 0 < Q₀.det) (nd : ι → ℝ) :
    0 < stabilityLoss D Q₀ nd ↔ (acousticTensor D nd).det < 0 := by
  rw [stabilityLoss_def, div_pos_iff_of_pos_right hQ₀, neg_pos, negPart_lt_zero_iff]

/-- **Positive stabilization loss witness on the non-associative Melro tangent stiffness**:
in the admissible Section 4.4 parameter regime ($10 < \sigma_{\mathrm{t}} < 10^4$,
$\sigma_{\mathrm{t}} < \sigma_{\mathrm{c}} < 100 \sigma_{\mathrm{t}}$, $0 < \nu_{\mathrm{p}} <
1/2$),
there exist a yielding symmetric stress $\sigma$ and localization direction $\mathbf{n}_d \ne 0$
where `melroTangentTensor K G σt σc νp σ` violates `HasPosAcousticDet` and triggers strictly
positive `stabilityLoss`, while the reference isotropic elastic tensor $\mathcal{L}(2, 1)$ has
zero loss. -/
theorem exists_stabilityLoss_trigger_witness :
    ∃ (K G σt σc νp : ℝ) (σ : Matrix (Fin 3) (Fin 3) ℝ) (Q₀ : Matrix (Fin 3) (Fin 3) ℝ)
      (nd : Fin 3 → ℝ),
      0 < K ∧ 0 < G ∧ 10 < σt ∧ σt < 10000 ∧ σt < σc ∧ σc < 100 * σt ∧
      0 < νp ∧ νp < 1 / 2 ∧
      σ.IsSymm ∧ melroYieldFunction σ σt σc = 0 ∧ nd ≠ 0 ∧ 0 < Q₀.det ∧
      stabilityLoss (isotropicElasticity 2 1) Q₀ nd = 0 ∧
      0 < stabilityLoss (melroTangentTensor K G σt σc νp σ) Q₀ nd ∧
      ¬ HasPosAcousticDet (melroTangentTensor K G σt σc νp σ) := by
  rcases exists_melroTangent_acousticTensor_det_neg with
    ⟨K, G, σt, σc, νp, σ, nd, hK, hG, hσt0, hσt1, hσtc, hσc, hν0, hν1, hσ, hϕ, _, hnd, hneg⟩
  let Q₀ := acousticTensor (isotropicElasticity 2 1) nd
  have hQ₀ : 0 < Q₀.det :=
    det_acousticTensor_isotropicElasticity_fin_three_pos (by norm_num) (by norm_num) hnd
  refine ⟨K, G, σt, σc, νp, σ, Q₀, nd, hK, hG, hσt0, hσt1, hσtc, hσc, hν0, hν1, hσ, hϕ, hnd,
    hQ₀, ?_, ?_, ?_⟩
  · exact (stabilityLoss_eq_zero_iff hQ₀ nd).mpr hQ₀.le
  · exact (stabilityLoss_pos_iff hQ₀ nd).mpr hneg
  · intro hdet
    exact absurd (hdet nd hnd) (not_lt.mpr hneg.le)

end EllipticStabilityAndLoss

/-! ### 3. Semi-Explicit Update Step-Size Sensitivity (Section 4.5, line 912) -/

section StepSizeSensitivity

open NeuralNetwork

/-- **Time-step sensitivity bound for the explicit parameter update** (Section 4.5, line 912 &
`\label{FIholedogtimesteps}`): if the composite encoder map
$\boldsymbol{\Theta} = \mathcal{D} \circ \mathcal{F}$ has Lipschitz constant $L_\Theta \ge 0$
between the strain norm and parameter norm, then the discrepancy between the explicit frozen
parameter
$\boldsymbol{\theta}_{\mathrm{old}} = \boldsymbol{\Theta}(\boldsymbol{\varepsilon}_{\mathrm{old}})$
used during Newton iterations and the implicit updated parameter
$\boldsymbol{\theta}_{\mathrm{new}} = \boldsymbol{\Theta}(\boldsymbol{\varepsilon}_{\mathrm{new}})$
is bounded linearly by $L_\Theta \|\boldsymbol{\varepsilon}_{\mathrm{new}} -
\boldsymbol{\varepsilon}_{\mathrm{old}}\|$,
hence tends to `0` as the strain increment $\Delta u \to 0$. -/
theorem explicitParamLagError_le {Strain Param : Type*}
    [SeminormedAddCommGroup Strain] [SeminormedAddCommGroup Param]
    (Θ : Strain → Param) {Lθ : ℝ}
    (hLip : ∀ ε₁ ε₂ : Strain, ‖Θ ε₁ - Θ ε₂‖ ≤ Lθ * ‖ε₁ - ε₂‖)
    (εOld εNew : Strain) :
    ‖Θ εOld - Θ εNew‖ ≤ Lθ * ‖εNew - εOld‖ := by
  simpa only [norm_sub_rev εOld εNew] using hLip εOld εNew

/-- **SELU bounded-encoder step-size sensitivity bound (Section 4.5, line 912)**:
composing any Lipschitz feature extractor `F : Strain → (Fin d → ℝ)` with any sigmoid-bounded
SELU feedforward encoder `evalBoundedEncoder Φ (selu lam α) hin hout low upp` (`0 ≤ lam`,
`0 ≤ α`, `∀ i, low i ≤ upp i`) yields a global Lipschitz constant `Lθ ≥ 0` bounding the
one-step parameter lag error linearly in `‖εNew - εOld‖`. -/
theorem exists_explicitParamLagError_seluEncoder {Strain : Type*}
    [SeminormedAddCommGroup Strain] {d p : ℕ}
    (Φ : ANN) {lam α : ℝ} (hlam : 0 ≤ lam) (hα : 0 ≤ α)
    (hin : Φ.inDim = d) (hout : Φ.outDim = p)
    {low upp : Fin p → ℝ} (hbounds : ∀ i, low i ≤ upp i)
    (F : Strain → (Fin d → ℝ)) {LF : ℝ} (hLF : 0 ≤ LF)
    (hFLip : ∀ ε₁ ε₂ : Strain, ‖F ε₁ - F ε₂‖ ≤ LF * ‖ε₁ - ε₂‖) :
    ∃ Lθ : ℝ, 0 ≤ Lθ ∧ ∀ εOld εNew : Strain,
      ‖evalBoundedEncoder Φ (selu lam α) hin hout low upp (F εOld) -
        evalBoundedEncoder Φ (selu lam α) hin hout low upp (F εNew)‖ ≤ Lθ * ‖εNew - εOld‖ := by
  rcases exists_lipschitz_evalBoundedEncoder Φ (le_max_of_le_left hlam)
      (abs_selu_sub_le hlam hα) hin hout hbounds with
    ⟨Lenc, hLenc_nn, hLenc⟩
  let Θ : Strain → (Fin p → ℝ) := fun ε ↦ evalBoundedEncoder Φ (selu lam α) hin hout low upp (F ε)
  refine ⟨Lenc * LF, mul_nonneg hLenc_nn hLF, fun εOld εNew ↦ ?_⟩
  refine explicitParamLagError_le Θ (fun ε₁ ε₂ ↦ ?_) εOld εNew
  calc ‖Θ ε₁ - Θ ε₂‖
      ≤ Lenc * ‖F ε₁ - F ε₂‖ := hLenc (F ε₁) (F ε₂)
    _ ≤ Lenc * (LF * ‖ε₁ - ε₂‖) := mul_le_mul_of_nonneg_left (hFLip ε₁ ε₂) hLenc_nn
    _ = (Lenc * LF) * ‖ε₁ - ε₂‖ := by ring

end StepSizeSensitivity

/-! ### 4. Joint Intended-Domain Instantiation on 3D Hybrid Melro Surrogates -/

section JointDomainWitness

open NeuralNetwork

private def rankOneLayer (m n : ℕ) : AffineLayer m n where
  weight := Matrix.of fun i j ↦ if i.val = 0 ∧ j.val = 0 then 1 else 0
  bias := 0

private lemma rankOneLayer_eval_zero {m n : ℕ} [NeZero m] [NeZero n] (x : Fin m → ℝ) :
    (rankOneLayer m n).eval x 0 = x 0 := by
  change ((rankOneLayer m n).weight *ᵥ x) 0 + (rankOneLayer m n).bias 0 = x 0
  rw [show (rankOneLayer m n).bias = 0 from rfl, Pi.zero_apply, add_zero,
    Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single (0 : Fin m)]
  · simp [rankOneLayer]
  · intro j _ hj
    simp [rankOneLayer, hj]
  · intro hmem
    exact absurd (Finset.mem_univ (0 : Fin m)) hmem

/-- **Joint intended-domain inhabitation (`Sections 3.3–3.6 & 4.1–4.5`)**:
constructs a non-degenerate, nonzero-weight 5-hidden-layer, 50-unit SELU feedforward encoder `Φ`
(`IsPaperFNNEncoderArch Φ 2 3`) coupled with `[I_1^ε, I_2^ε]` invariant extraction, Section 4.4
sigmoid bounds `10 < σ_t < 10^4`, `1 < σ_c / σ_t < 100`, `0 < ν_p < 1/2`, `melroParamOfRatio`,
the real `melroDecoder 2 1` step and `melroTangentTensor`, and `OnlineWrapperState` on 3D
`Matrix (Fin 3) (Fin 3) ℝ` tensors, together with symmetric strains producing distinct encoded
parameters. -/
theorem exists_joint_hybrid_surrogate_fin_three :
    ∃ (Φ : ANN)
      (W : OnlineWrapperState (Matrix (Fin 3) (Fin 3) ℝ) (Matrix (Fin 3) (Fin 3) ℝ)
        (Matrix (Fin 3) (Fin 3) ℝ) (FourthOrderTensor (Fin 3)) (Fin 2 → ℝ) MelroParam),
      IsPaperFNNEncoderArch Φ 2 3 ∧
      W.extractor = featureI1I2 ∧
      W.evalDecoder = (fun ε εp θ ↦
        let s := (melroDecoder 2 1).step ε εp θ
        (s.2, melroTangentTensor 2 1 θ.sigmaT θ.sigmaC θ.nuP s.2, s.1)) ∧
      (∀ ε : Matrix (Fin 3) (Fin 3) ℝ,
        10 < (W.encoder (W.extractor ε)).sigmaT ∧
        (W.encoder (W.extractor ε)).sigmaT < 10000 ∧
        (W.encoder (W.extractor ε)).sigmaT < (W.encoder (W.extractor ε)).sigmaC ∧
        0 < (W.encoder (W.extractor ε)).nuP ∧
        (W.encoder (W.extractor ε)).nuP < 1 / 2 ∧
        (W.encoder (W.extractor ε)).IsAdmissible) ∧
      (∃ ε₁ ε₂ : Matrix (Fin 3) (Fin 3) ℝ,
        ε₁.IsSymm ∧ ε₂.IsSymm ∧
        W.encoder (W.extractor ε₁) ≠ W.encoder (W.extractor ε₂)) := by
  let L0 : AffineLayer 2 50 := rankOneLayer 2 50
  let L1 : AffineLayer 50 50 := rankOneLayer 50 50
  let L2 : AffineLayer 50 3 := rankOneLayer 50 3
  let Φ : ANN :=
    { inDim := 2, outDim := 3
      chain := .cons L0 (.cons L1 (.cons L1 (.cons L1 (.cons L1 (.single L2))))) }
  have harch : IsPaperFNNEncoderArch Φ 2 3 := rfl
  let low : Fin 3 → ℝ := ![10, 1, 0]
  let upp : Fin 3 → ℝ := ![10000, 100, 1 / 2]
  have hbounds : ∀ i : Fin 3, low i < upp i := by
    intro i; fin_cases i <;> norm_num [low, upp]
  let act := selu (1.0507 : ℝ) 1.6733
  let enc : (Fin 2 → ℝ) → MelroParam := fun φ ↦
    let v := evalBoundedEncoder Φ act rfl rfl low upp φ
    melroParamOfRatio (v 0) (v 1) (v 2)
  let W : OnlineWrapperState (Matrix (Fin 3) (Fin 3) ℝ) (Matrix (Fin 3) (Fin 3) ℝ)
      (Matrix (Fin 3) (Fin 3) ℝ) (FourthOrderTensor (Fin 3)) (Fin 2 → ℝ) MelroParam :=
    { extractor := featureI1I2
      encoder := enc
      strainOld := 0
      stateOld := 0
      paramCur := enc (featureI1I2 (0 : Matrix (Fin 3) (Fin 3) ℝ))
      evalDecoder := fun ε εp θ ↦
        let s := (melroDecoder 2 1).step ε εp θ
        (s.2, melroTangentTensor 2 1 θ.sigmaT θ.sigmaC θ.nuP s.2, s.1) }
  refine ⟨Φ, W, harch, rfl, rfl, fun ε ↦ ?_, ?_⟩
  · have hv0 := evalBoundedEncoder_mem_Ioo Φ act rfl rfl hbounds (featureI1I2 ε) 0
    have hv1 := evalBoundedEncoder_mem_Ioo Φ act rfl rfl hbounds (featureI1I2 ε) 1
    have hv2 := evalBoundedEncoder_mem_Ioo Φ act rfl rfl hbounds (featureI1I2 ε) 2
    have h0 : (low : Fin 3 → ℝ) 0 = 10 := rfl
    have h0' : (upp : Fin 3 → ℝ) 0 = 10000 := rfl
    have h1 : (low : Fin 3 → ℝ) 1 = 1 := rfl
    have h1' : (upp : Fin 3 → ℝ) 1 = 100 := rfl
    have h2 : (low : Fin 3 → ℝ) 2 = 0 := rfl
    have h2' : (upp : Fin 3 → ℝ) 2 = 1 / 2 := rfl
    rw [Set.mem_Ioo, h0, h0'] at hv0
    rw [Set.mem_Ioo, h1, h1'] at hv1
    rw [Set.mem_Ioo, h2, h2'] at hv2
    have hσt : 0 < evalBoundedEncoder Φ act rfl rfl low upp (featureI1I2 ε) 0 := by
      linarith [hv0.1]
    have hadm := melroParamOfRatio_admissible hσt hv1.1 hv2.1 hv2.2
    have hisAdm := melroParamOfRatio_isAdmissible hσt hv1.1 hv2.1 hv2.2
    exact ⟨hv0.1, hv0.2, hadm.2.1, hv2.1, hv2.2, hisAdm⟩
  · refine ⟨0, 1, isSymm_zero, isSymm_one, ?_⟩
    have hreal : ∀ φ : Fin 2 → ℝ,
        Φ.realizeAt act rfl rfl φ 0 =
          act (act (act (act (act (φ 0))))) := fun φ ↦ by
      change (ANNChain.cons L0 (.cons L1 (.cons L1 (.cons L1 (.cons L1 (.single L2)))))).realize
        act φ 0 = _
      simp only [L0, L1, L2, ANNChain.realize_cons, ANNChain.realize_single,
        rankOneLayer_eval_zero, multidimAct_apply]
    have hz0 : Φ.realizeAt act rfl rfl (featureI1I2 (0 : Matrix (Fin 3) (Fin 3) ℝ)) 0 = 0 := by
      rw [hreal]
      have hf0 : featureI1I2 (0 : Matrix (Fin 3) (Fin 3) ℝ) 0 = 0 := by
        rw [featureI1I2_zero_apply, tensorInvariant1_zero]
      rw [hf0]
      simp [act]
    have hz1 : Φ.realizeAt act rfl rfl (featureI1I2 (1 : Matrix (Fin 3) (Fin 3) ℝ)) 0 =
        (1.0507 : ℝ) ^ 5 * 3 := by
      rw [hreal]
      have hf1 : featureI1I2 (1 : Matrix (Fin 3) (Fin 3) ℝ) 0 = 3 := by
        rw [featureI1I2_zero_apply, tensorInvariant1_one, Fintype.card_fin]
        norm_num
      have h1 : act 3 = 1.0507 * 3 := selu_of_pos (by norm_num)
      have h2 : act (1.0507 * 3) = 1.0507 * (1.0507 * 3) := selu_of_pos (by norm_num)
      have h3 : act (1.0507 * (1.0507 * 3)) = 1.0507 * (1.0507 * (1.0507 * 3)) :=
        selu_of_pos (by norm_num)
      have h4 : act (1.0507 * (1.0507 * (1.0507 * 3))) =
          1.0507 * (1.0507 * (1.0507 * (1.0507 * 3))) := selu_of_pos (by norm_num)
      have h5 : act (1.0507 * (1.0507 * (1.0507 * (1.0507 * 3)))) =
          1.0507 * (1.0507 * (1.0507 * (1.0507 * (1.0507 * 3)))) := selu_of_pos (by norm_num)
      rw [hf1, h1, h2, h3, h4, h5]
      ring
    have hlt : Φ.realizeAt act rfl rfl (featureI1I2 (0 : Matrix (Fin 3) (Fin 3) ℝ)) 0 <
        Φ.realizeAt act rfl rfl (featureI1I2 (1 : Matrix (Fin 3) (Fin 3) ℝ)) 0 := by
      rw [hz0, hz1]
      norm_num
    intro heq
    have hsig : (W.encoder (W.extractor (0 : Matrix (Fin 3) (Fin 3) ℝ))).sigmaT =
        (W.encoder (W.extractor (1 : Matrix (Fin 3) (Fin 3) ℝ))).sigmaT :=
      congrArg MelroParam.sigmaT heq
    have hstrict := strictMono_boundedParam (by norm_num : (10 : ℝ) < 10000) hlt
    exact hstrict.ne hsig

end JointDomainWitness

end Papers.arxiv_2301_13547
