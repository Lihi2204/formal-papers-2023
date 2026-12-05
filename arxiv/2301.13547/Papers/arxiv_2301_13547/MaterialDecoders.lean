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

public import PaperLib.Analysis.Elasticity.J2Plasticity
public import Papers.arxiv_2301_13547.HybridArchitecture

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Material Decoders: Linear Elasticity and Associative $J_2$ Plasticity

Formalization of Section 3.4 and the linear-elastic and associative $J_2$ decoder
parameterizations of Sections 4.2–4.3 (Eqs. (23), (25)) of Rocha, Kerfriden, and van der Meer
(`arXiv:2301.13547v1`), built over `PaperLib.Analysis.Elasticity.TensorInvariants`,
`PaperLib.Analysis.Elasticity.J2Plasticity`, and `Papers.arxiv_2301_13547.HybridArchitecture`
(see `Papers.arxiv_2301_13547.MelroPlasticity` for the non-associative pressure-dependent Melro
et al. plasticity decoder of Section 3.4 Eq. (20), Section 3.6, and Section 4.4):

1. **Linear-elastic isotropic decoder (`Papers.arxiv_2301_13547.elasticDecoder`, Eq. (17))**:
   - Standard 3D isotropic stiffness tensor $D_{ijkl} = G(\delta_{ik}\delta_{jl} +
     \delta_{il}\delta_{jk}) + (K - \frac{2}{3} G)\delta_{ij}\delta_{kl}$ from
     `Elasticity.isotropicElasticity K G`, with Young's modulus / Poisson's ratio parameterization
     $\boldsymbol{\theta} = [E, \nu]$ (Eq. (23), $10 < E < 10^5$, $0 < \nu < 1/2$, via
     `elasticParamOfENu`),
   - Proof of orthogonal frame equivariance (`isOrthogonalEquivariant_elasticDecoder`) and rest
     invariance (`elasticDecoder_isRestInvariant`),
   - **Formalization note (Section 3.4, Eq. (17))**: the source preprint prints
     $D_{ijkl}^{\mathrm{lit}} = G(\delta_{ij}\delta_{kl} + \delta_{il}\delta_{jk}) +
     (K - \frac{2}{3} G)\delta_{ij}\delta_{kl}$ (writing $\delta_{ij}\delta_{kl}$ in place of
     $\delta_{ik}\delta_{jl}$). We formalize `printedElasticTensor` and prove it gives the wrong
     shear/bulk response on symmetric pure shear and hydrostatic tensors
     (`erratum_printedElasticTensor_shear_discrepancy`,
     `erratum_printedElasticTensor_hydrostatic_discrepancy`).
2. **Associative perfectly-plastic $J_2$ decoder (`Papers.arxiv_2301_13547.j2Decoder`,
   Eqs. (18)–(19))**:
   - Wraps `Elasticity.j2PlasticStrainUpdate` and `Elasticity.j2StressUpdate` with evolving yield
     stress $\boldsymbol{\theta} = [\sigma_{\mathrm{y}}]$ (Eq. (25), $10 < \sigma_{\mathrm{y}} <
     10^3$),
   - Proves orthogonal frame equivariance (`isOrthogonalEquivariant_j2Decoder`), physical
     rest-invariance (`j2Decoder_updateState_idem`), and KKT complementarity plus non-negative
     plastic dissipation at every step (`j2Decoder_kkt_and_dissipation`),
   - **Formalization note (Section 3.4, Eq. (18))**: the source preprint prints
     $\sigma_{ij} = D_{ijkl}(\varepsilon_{ij} - \varepsilon^{\mathrm{p}}_{ij})$ with dummy
     contraction indices $i, j$ repeated in place of $k, l$. We formalize
     `printedPlasticStressUpdate` and exhibit a uniaxial-strain counterexample
     (`erratum_plasticStressUpdate_repeatedIndex_discrepancy`),
   - Connects directly to `HybridSurrogate.unrollStress_conj_orthogonal` to obtain a concrete,
     non-vacuous frame-invariant hybrid elastoplastic surrogate on `Matrix (Fin 3) (Fin 3) ℝ`
     (`j2HybridSurrogate_conj_orthogonal_fin_three`).

## Main declarations

- `Papers.arxiv_2301_13547.ElasticParam`, `Papers.arxiv_2301_13547.elasticParamOfENu`,
  `Papers.arxiv_2301_13547.elasticParamOfENu_pos`, `Papers.arxiv_2301_13547.elasticDecoder`,
  `Papers.arxiv_2301_13547.isOrthogonalEquivariant_elasticDecoder`,
  `Papers.arxiv_2301_13547.elasticDecoder_isRestInvariant`,
  `Papers.arxiv_2301_13547.printedElasticTensor`,
  `Papers.arxiv_2301_13547.erratum_printedElasticTensor_shear_discrepancy`,
  `Papers.arxiv_2301_13547.erratum_printedElasticTensor_hydrostatic_discrepancy`.
- `Papers.arxiv_2301_13547.j2Decoder`,
  `Papers.arxiv_2301_13547.isOrthogonalEquivariant_j2Decoder`,
  `Papers.arxiv_2301_13547.j2Decoder_updateState_idem`,
  `Papers.arxiv_2301_13547.j2Decoder_kkt_and_dissipation`,
  `Papers.arxiv_2301_13547.printedPlasticStressUpdate`,
  `Papers.arxiv_2301_13547.erratum_plasticStressUpdate_repeatedIndex_discrepancy`,
  `Papers.arxiv_2301_13547.j2HybridSurrogate_conj_orthogonal_fin_three`.

## Source correspondence

- `paper.tex`:
  - Subsection 3.4: Eqs. (17)–(19).
  - Subsections 4.2–4.3: Eqs. (23), (25), linear-elastic and $J_2$ decoder parameter vectors and
    physical bounds.

## Formalization notes

- Subsection 3.4, Eq. (17) (`arXiv:2301.13547v1`): the isotropic elasticity tensor is printed as
  $D_{ijkl} = G(\delta_{ij}\delta_{kl} + \delta_{il}\delta_{jk}) +
  (K - \frac{2}{3} G)\delta_{ij}\delta_{kl}$, with $\delta_{ij}\delta_{kl}$ in place of
  $\delta_{ik}\delta_{jl}$. On pure shear this halves the shear response ($G \varepsilon$ instead of
  $2 G \varepsilon$) and on hydrostatic strain it shifts the bulk modulus from $K$ to
  $K + \frac{2}{3} G$. Verified by `erratum_printedElasticTensor_shear_discrepancy` and
  `erratum_printedElasticTensor_hydrostatic_discrepancy`.
- Subsection 3.4, Eq. (18) (`arXiv:2301.13547v1`): prints
  $\sigma_{ij} = D_{ijkl}(\varepsilon_{ij} - \varepsilon^{\mathrm{p}}_{ij})$ with dummy contraction
  indices $i, j$ repeated in place of $k, l$; formalized with standard contraction
  $\sigma_{ij} = D_{ijkl}(\varepsilon_{kl} - \varepsilon^{\mathrm{p}}_{kl})$. Verified by
  `printedPlasticStressUpdate` and `erratum_plasticStressUpdate_repeatedIndex_discrepancy`.
-/

@[expose] public section

namespace Papers.arxiv_2301_13547

open Elasticity Matrix
open scoped Matrix.Norms.Frobenius InnerProductSpace

/-! ### 1. Isotropic Linear-Elastic Decoder -/

section ElasticDecoder

/-- Material parameters `(K, G)` (bulk and shear moduli) for the isotropic linear-elastic decoder
(`\label{EQlineardecoder}`, line 442). -/
@[ext]
structure ElasticParam where
  /-- Bulk modulus $K$. -/
  bulk : ℝ
  /-- Shear modulus $G$. -/
  shear : ℝ

/-- Constructs `(K, G)` from Young's modulus $E$ and Poisson's ratio $\nu$ (Section 3.4, line 442;
Section 4.2, Eq. (587)): $K = E / (3(1 - 2\nu))$, $G = E / (2(1 + \nu))$. -/
noncomputable def elasticParamOfENu (E ν : ℝ) : ElasticParam where
  bulk := Elasticity.bulkModulus E ν
  shear := E / (2 * (1 + ν))

/-- In the bounded encoder regime of Section 4.2 ($10 < E < 10^5$, $0 < \nu < 1/2$), both bulk
and shear moduli are strictly positive. -/
theorem elasticParamOfENu_pos {E ν : ℝ} (hE : 0 < E) (hν₀ : -1 < ν) (hν₁ : ν < 1 / 2) :
    0 < (elasticParamOfENu E ν).bulk ∧ 0 < (elasticParamOfENu E ν).shear := by
  refine ⟨Elasticity.bulkModulus_pos hE hν₁, ?_⟩
  dsimp only [elasticParamOfENu]
  exact div_pos hE (by linarith)

/-- Linear-elastic isotropic decoder (`\label{EQlineardecoder}`, lines 437–442) on symmetric
$d \times d$ tensors (with trivial internal state `0 : Matrix ι ι ℝ` so it plugs directly into the
same `IsOrthogonalEquivariantDecoder` interface as plasticity decoders). -/
noncomputable def elasticDecoder (ι : Type*) [Fintype ι] [DecidableEq ι] :
    ConstitutiveModel (Matrix ι ι ℝ) (Matrix ι ι ℝ) (Matrix ι ι ℝ) ElasticParam where
  updateState _ _ _ := 0
  evalStress ε _ θ := applyMatrix (isotropicElasticity θ.bulk θ.shear) ε

@[simp]
theorem elasticDecoder_updateState {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ε α : Matrix ι ι ℝ) (θ : ElasticParam) :
    (elasticDecoder ι).updateState ε α θ = 0 := rfl

@[simp]
theorem elasticDecoder_evalStress {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ε α : Matrix ι ι ℝ) (θ : ElasticParam) :
    (elasticDecoder ι).evalStress ε α θ = applyMatrix (isotropicElasticity θ.bulk θ.shear) ε := rfl

/-- The linear-elastic isotropic decoder is orthogonally frame-equivariant. -/
theorem isOrthogonalEquivariant_elasticDecoder (ι : Type*) [Fintype ι] [DecidableEq ι] :
    IsOrthogonalEquivariantDecoder (elasticDecoder ι) where
  symm_state _ _ _ := isSymm_zero
  conj_state _ _ _ _ := by simp [elasticDecoder]
  conj_stress θ hQ hε _ := applyMatrix_isotropicElasticity_conj_orthogonal θ.bulk θ.shear hQ hε

/-- The linear-elastic isotropic decoder is trivially rest-invariant. -/
theorem elasticDecoder_isRestInvariant (ι : Type*) [Fintype ι] [DecidableEq ι] :
    (elasticDecoder ι).IsRestInvariant := fun _ _ _ ↦ rfl

/-- Literal elasticity tensor printed in Eq. `\label{EQlineardecoder}` (line 439):
$D_{ijkl}^{\mathrm{lit}} = G(\delta_{ij}\delta_{kl} + \delta_{il}\delta_{jk}) +
(K - \frac{2}{3} G)\delta_{ij}\delta_{kl}$ (with $\delta_{ij}\delta_{kl}$ in place of
$\delta_{ik}\delta_{jl}$). -/
noncomputable def printedElasticTensor (K G : ℝ) : FourthOrderTensor (Fin 3) :=
  fun i j k l ↦
    G * ((1 : Matrix (Fin 3) (Fin 3) ℝ) i j * (1 : Matrix (Fin 3) (Fin 3) ℝ) k l +
        (1 : Matrix (Fin 3) (Fin 3) ℝ) i l * (1 : Matrix (Fin 3) (Fin 3) ℝ) j k) +
      (K - (2 / 3 : ℝ) * G) *
        ((1 : Matrix (Fin 3) (Fin 3) ℝ) i j * (1 : Matrix (Fin 3) (Fin 3) ℝ) k l)

/-- **Erratum counterexample (pure shear, line 439)**: on symmetric pure shear
$\varepsilon = e_0 \otimes e_1 + e_1 \otimes e_0$ with physical moduli $K = 2, G = 1$, the printed
tensor gives $\sigma_{01} = 1$ (shear modulus $G / 2$) instead of the true isotropic shear stress
$\sigma_{01} = 2 G = 2$. -/
theorem erratum_printedElasticTensor_shear_discrepancy :
    let ε : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of fun i j ↦ if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 1 else 0
    ε.IsSymm ∧
      applyMatrix (printedElasticTensor 2 1) ε 0 1 = 1 ∧
      applyMatrix (isotropicElasticity 2 1) ε 0 1 = 2 ∧
      applyMatrix (printedElasticTensor 2 1) ε ≠ applyMatrix (isotropicElasticity 2 1) ε := by
  let ε : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i j ↦ if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 1 else 0
  have hε : ε.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [ε]
  have hlit : applyMatrix (printedElasticTensor 2 1) ε 0 1 = 1 := by
    rw [applyMatrix_apply]
    simp [Fin.sum_univ_three, printedElasticTensor, ε]
  have htrue : applyMatrix (isotropicElasticity 2 1) ε 0 1 = 2 := by
    rw [applyMatrix_apply]
    simp [Fin.sum_univ_three, isotropicElasticity_fin_three_apply, ε]
    norm_num
  refine ⟨hε, hlit, htrue, fun heq ↦ ?_⟩
  have h01 := congrFun (congrFun heq 0) 1
  linarith

/-- **Erratum counterexample (hydrostatic tension, line 439)**: on isotropic hydrostatic strain
$\varepsilon = I_3$ with $K = 2, G = 1$, the printed tensor gives $\sigma_{00} = 3 K + 2 G = 8$
instead of the true hydrostatic stress $\sigma_{00} = 3 K = 6$. -/
theorem erratum_printedElasticTensor_hydrostatic_discrepancy :
    applyMatrix (printedElasticTensor 2 1) (1 : Matrix (Fin 3) (Fin 3) ℝ) 0 0 = 8 ∧
      applyMatrix (isotropicElasticity 2 1) (1 : Matrix (Fin 3) (Fin 3) ℝ) 0 0 = 6 := by
  constructor
  · rw [applyMatrix_apply]
    simp [Fin.sum_univ_three, printedElasticTensor]
    norm_num
  · rw [applyMatrix_apply]
    simp [Fin.sum_univ_three, isotropicElasticity_fin_three_apply]
    norm_num

end ElasticDecoder

/-! ### 2. Associative Perfectly-Plastic $J_2$ Decoder -/

section J2Decoder

/-- Associative perfectly-plastic $J_2$ material decoder (`\label{EQplasticstressupdate}`,
lines 444–456) with fixed elastic moduli `(K, G)` and evolving yield stress
$\sigma_{\mathrm{y}} \in \mathbb{R}$ (Section 4.3, Eq. (655)): internal state is the plastic
strain tensor $\boldsymbol{\varepsilon}^{\mathrm{p}}$. -/
noncomputable def j2Decoder (ι : Type*) [Fintype ι] [DecidableEq ι] (K G : ℝ) :
    ConstitutiveModel (Matrix ι ι ℝ) (Matrix ι ι ℝ) (Matrix ι ι ℝ) ℝ where
  updateState ε εpOld σy := j2PlasticStrainUpdate K G σy ε εpOld
  evalStress ε εpNew _ := applyMatrix (isotropicElasticity K G) (ε - εpNew)

@[simp]
theorem j2Decoder_updateState {ι : Type*} [Fintype ι] [DecidableEq ι] (K G : ℝ)
    (ε εpOld : Matrix ι ι ℝ) (σy : ℝ) :
    (j2Decoder ι K G).updateState ε εpOld σy = j2PlasticStrainUpdate K G σy ε εpOld := rfl

theorem j2Decoder_step_snd {ι : Type*} [Fintype ι] [DecidableEq ι] (K G : ℝ)
    (ε εpOld : Matrix ι ι ℝ) (σy : ℝ) :
    ((j2Decoder ι K G).step ε εpOld σy).2 = j2StressUpdate K G σy ε εpOld := rfl

@[simp, grind =]
theorem j2Decoder_evalStress {ι : Type*} [Fintype ι] [DecidableEq ι] (K G : ℝ)
    (ε εpNew : Matrix ι ι ℝ) (σy : ℝ) :
    (j2Decoder ι K G).evalStress ε εpNew σy =
      applyMatrix (isotropicElasticity K G) (ε - εpNew) := rfl

/-- The associative $J_2$ decoder is orthogonally frame-equivariant under $Q \in O(\iota)$. -/
theorem isOrthogonalEquivariant_j2Decoder (ι : Type*) [Fintype ι] [DecidableEq ι] (K G : ℝ) :
    IsOrthogonalEquivariantDecoder (j2Decoder ι K G) where
  symm_state σy _ hα := isSymm_j2PlasticStrainUpdate K G σy _ hα
  conj_state σy hQ hε hα := j2PlasticStrainUpdate_conj_orthogonal K G σy hQ hε hα
  conj_stress := fun {Q ε α} _ hQ hε hα ↦ by
    change applyMatrix (isotropicElasticity K G) (Q * ε * Qᵀ - Q * α * Qᵀ) =
      Q * applyMatrix (isotropicElasticity K G) (ε - α) * Qᵀ
    have hsub : Q * ε * Qᵀ - Q * α * Qᵀ = Q * (ε - α) * Qᵀ := by
      rw [← Matrix.sub_mul, ← Matrix.mul_sub]
    rw [hsub]
    exact applyMatrix_isotropicElasticity_conj_orthogonal K G hQ (hε.sub hα)

/-- Physical rest-invariance of the $J_2$ decoder for positive shear modulus $G > 0$ and yield
stress $\sigma_{\mathrm{y}} > 0$: repeating the same strain and yield stress leaves the plastic
strain unchanged. -/
theorem j2Decoder_updateState_idem {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {K G σy : ℝ} (hG : 0 < G) (hσy : 0 < σy) (ε εpOld : Matrix ι ι ℝ) :
    (j2Decoder ι K G).updateState ε ((j2Decoder ι K G).updateState ε εpOld σy) σy =
      (j2Decoder ι K G).updateState ε εpOld σy := by
  have hkkt := (isKuhnTuckerPlastic_iff _ _).mp
    (isKuhnTuckerPlastic_j2ReturnMap (K := K) hG hσy ε εpOld)
  have hadm : j2YieldFunction
      (j2TrialStress K G ε (j2PlasticStrainUpdate K G σy ε εpOld)) σy ≤ 0 := hkkt.2.1
  exact (j2ReturnMap_stationary_of_admissible hG hadm).1

/-- Karush–Kuhn–Tucker loading/unloading complementarity and non-negative plastic dissipation
$\langle \boldsymbol{\sigma}_t, \Delta \boldsymbol{\varepsilon}^{\mathrm{p}}_t \rangle_{\mathrm{F}}
\ge 0$ at every step of the associative $J_2$ decoder for $G > 0$ and $\sigma_{\mathrm{y}} > 0$. -/
theorem j2Decoder_kkt_and_dissipation {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {K G σy : ℝ} (hG : 0 < G) (hσy : 0 < σy) (ε εpOld : Matrix ι ι ℝ) :
    let step := (j2Decoder ι K G).step ε εpOld σy
    IsKuhnTuckerPlastic (j2PlasticMultiplier K G σy ε εpOld) (j2YieldFunction step.2 σy) ∧
      0 ≤ ⟪step.2, step.1 - εpOld⟫_ℝ := by
  dsimp only
  have hinc : ((j2Decoder ι K G).step ε εpOld σy).1 - εpOld =
      j2PlasticStrainInc K G σy ε εpOld := by
    change (εpOld + j2PlasticStrainInc K G σy ε εpOld) - εpOld = _
    exact add_sub_cancel_left εpOld _
  rw [j2Decoder_step_snd, hinc]
  exact ⟨isKuhnTuckerPlastic_j2ReturnMap hG hσy ε εpOld,
    j2PlasticDissipation_nonneg hG hσy ε εpOld⟩

/-- Literal stress-update formula printed in Eq. `\label{EQplasticstressupdate}` (line 446):
$\sigma_{ij}^{\mathrm{lit}} = D_{ijkl}(\varepsilon_{ij} - \varepsilon^{\mathrm{p}}_{ij})$
(summing over $k, l$ with $i, j$ repeated on the strain difference instead of $k, l$). -/
noncomputable def printedPlasticStressUpdate (K G : ℝ)
    (ε εp : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    (∑ k : Fin 3, ∑ l : Fin 3, isotropicElasticity K G i j k l) * (ε i j - εp i j)

/-- **Erratum 3 counterexample (Section 3.4, line 446)**: on symmetric uniaxial strain
$\varepsilon = \mathrm{diag}(1, 0, 0)$ with zero plastic strain $\varepsilon^{\mathrm{p}} = 0$ and
moduli $K = 2, G = 1$, the printed repeated-index formula gives $\sigma_{00} = 3 K = 6$ and zero
transverse Poisson stress $\sigma_{11} = 0$, whereas the true elastic trial stress is
$\sigma_{00} = K + \frac{4}{3} G = \frac{10}{3}$ and $\sigma_{11} = K - \frac{2}{3} G =
\frac{4}{3}$. -/
theorem erratum_plasticStressUpdate_repeatedIndex_discrepancy :
    let ε : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![(1 : ℝ), 0, 0]
    ε.IsSymm ∧
      printedPlasticStressUpdate 2 1 ε 0 0 0 = 6 ∧
      j2TrialStress 2 1 ε 0 0 0 = 10 / 3 ∧
      printedPlasticStressUpdate 2 1 ε 0 ≠ j2TrialStress 2 1 ε 0 := by
  let ε : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![(1 : ℝ), 0, 0]
  have hε : ε.IsSymm := Matrix.isSymm_diagonal _
  have hlit : printedPlasticStressUpdate 2 1 ε 0 0 0 = 6 := by
    simp [printedPlasticStressUpdate, Fin.sum_univ_three, isotropicElasticity_fin_three_apply, ε]
    norm_num
  have htrue : j2TrialStress 2 1 ε 0 0 0 = 10 / 3 := by
    rw [j2TrialStress_def, sub_zero, applyMatrix_apply]
    simp [Fin.sum_univ_three, isotropicElasticity_fin_three_apply, ε]
    norm_num
  refine ⟨hε, hlit, htrue, fun heq ↦ ?_⟩
  have h00 := congrFun (congrFun heq 0) 0
  linarith

/-- Concrete intended-domain frame-invariance specialization (Sections 3.2 & 4.3): any hybrid
surrogate combining `[I_1^ε, I_2^ε]` features, an arbitrary encoder `D : (Fin 2 → ℝ) → ℝ`
predicting $\sigma_{\mathrm{y}}$, and the 3D $J_2$ decoder is strictly $O(3)$-equivariant along
every symmetric strain path starting from zero plastic strain $\varepsilon^{\mathrm{p}}_0 = 0$. -/
theorem j2HybridSurrogate_conj_orthogonal_fin_three (K G : ℝ)
    (D : (Fin 2 → ℝ) → ℝ)
    {Q : Matrix (Fin 3) (Fin 3) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin 3) ℝ)
    {εPath : ℕ → Matrix (Fin 3) (Fin 3) ℝ} (hε : ∀ s, (εPath s).IsSymm) (t : ℕ) :
    let H : HybridSurrogate (Matrix (Fin 3) (Fin 3) ℝ) (Matrix (Fin 3) (Fin 3) ℝ)
        (Matrix (Fin 3) (Fin 3) ℝ) (Fin 2 → ℝ) ℝ :=
      { extractor := featureI1I2, encoder := D, decoder := j2Decoder (Fin 3) K G }
    H.unrollStress 0 (fun s ↦ Q * εPath s * Qᵀ) t = Q * H.unrollStress 0 εPath t * Qᵀ := by
  intro H
  have h0 : Q * (0 : Matrix (Fin 3) (Fin 3) ℝ) * Qᵀ = 0 := by simp
  have h := H.unrollStress_conj_orthogonal (featureI1I2_conj_orthogonal)
    (isOrthogonalEquivariant_j2Decoder (Fin 3) K G) hQ isSymm_zero hε t
  simpa only [h0] using h

end J2Decoder

end Papers.arxiv_2301_13547
