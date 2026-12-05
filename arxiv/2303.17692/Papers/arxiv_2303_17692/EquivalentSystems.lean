module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luke S. Baker, Saif R. Kazi, Anatoly
   Zlotnik, "Transitions from Monotonicity to Chaos in Gas Mixture Dynamics in Pipeline
   Networks", arXiv:2303.17692, https://arxiv.org/abs/2303.17692. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_17692.SpatialDiscretization

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Equivalent Total-Density/Pressure and Isolated Pressure ODE Systems

Formalization of Section 4 (`arXiv:2303.17692`, ): state
transformations between partial densities and total density/Dalton pressure, the total
density-pressure ODE system `(20)-(21)`, its equivalence with the partial-density ODE system
when $\sigma_1 \neq \sigma_2$, and decoupling to the isolated total-pressure ODE `(22)` under
constant mass fractions.

## Main declarations

- State & boundary maps: `totalDensityVec`, `totalPressureVec`, `volumetricConcVec`,
  `nodalEnergyVec`, `slackWaveSpeedSq`, `injWaveSpeedSq`, `netDemandVec`,
  `partialDensityOfTotal`, `partialDensities_of_totalDensityPressure`.
- Equivalent ODEs: `IsTotalDensityPressureODE`,
  `isTotalDensityPressureODE_of_isPartialDensityODE`,
  `isPartialDensityODE_of_isTotalDensityPressureODE`, `IsIsolatedPressureODE`,
  `isIsolatedPressureODE_of_const_massFraction`, `isIsolatedPressureODE_of_isPartialDensityODE`.

## Source correspondence

- `main.tex`:
  - Definitions of nodal total density, pressure, volumetric concentration, and energy.
  - , ,
    .

## Formalization Notes

- `main.tex` line 270 writes $\bm{a} = (\sigma_1^2 \bm{\alpha}^{(1)} + \alpha_2^2
  \bm{\alpha}^{(2)})^{1/2}$ with $\alpha_2^2$ instead of $\sigma_2^2$; we use $\sigma_2^2$ in
  `slackWaveSpeedSq` and prove the discrepancy on `threeNodeNetwork` in
  `line270_waveSpeed_typo_counterexample` (`EquivalentSystemsWitness.lean`).
-/

@[expose] public section

open Set PaperLib PaperLib.PipeFlow
open scoped Topology BigOperators Matrix

namespace Papers.arxiv_2303_17692

/-! ### 1. State Transformations, Wave-Speed Vectors, and Energy Flow -/

section StateTransforms

/-- Total density vector $\bm{\rho} = \bm{\rho}^{(0)} + \bm{\rho}^{(1)}$. -/
def totalDensityVec {ι : Type*} (ρ₀ ρ₁ : ι → ℝ) : ι → ℝ := fun j ↦ ρ₀ j + ρ₁ j

/-- Total Dalton pressure vector $\bm{p} = \sigma_1^2 \bm{\rho}^{(0)} + \sigma_2^2
\bm{\rho}^{(1)}$. -/
def totalPressureVec (w : GasMixtureWaveSpeeds) {ι : Type*} (ρ₀ ρ₁ : ι → ℝ) : ι → ℝ :=
  fun j ↦ daltonPressure w.sigma1 w.sigma2 (ρ₀ j) (ρ₁ j)

/-- Nodal volumetric concentration vector $\bm{\nu}^{(m)}_j$. -/
noncomputable def volumetricConcVec (w : GasMixtureWaveSpeeds) {ι : Type*}
    (ρ₀ ρ₁ : ι → ℝ) (m : Fin 2) : ι → ℝ :=
  fun j ↦ volumetricConcentration w.sigma1 w.sigma2 (ρ₀ j) (ρ₁ j) m

/-- Nodal energy flow vector $\bm{E} = (|\overline{Q}_d^T| X \underline{\varphi}) \odot
(44.2\,\bm{\eta}^{(0)} + 141.8\,\bm{\eta}^{(1)})$. -/
noncomputable def nodalEnergyVec (G : GasNetwork) (φUnder : Fin G.edgeCount → ℝ)
    (η₀ η₁ : Fin G.nonSlackCount → ℝ) : Fin G.nonSlackCount → ℝ :=
  fun j ↦ ((absMat (signedNonSlackPos G)ᵀ * areaDiag G) *ᵥ φUnder) j * (44.2 * η₀ j + 141.8 * η₁ j)

/-- Squared slack-node wave-speed vector $\bm{a}^2 = \sigma_1^2 \bm{\alpha}^{(0)} +
\sigma_2^2 \bm{\alpha}^{(1)}$. -/
def slackWaveSpeedSq (G : GasNetwork) (α₀ α₁ : Fin G.slackCount → ℝ) : Fin G.slackCount → ℝ :=
  fun i ↦ mixtureWaveSpeedSq G.waves.sigma1 G.waves.sigma2 (α₀ i) (α₁ i)

/-- Squared injection-node wave-speed vector $\bm{b}^2 = \sigma_1^2 \bm{\beta}^{(0)} +
\sigma_2^2 \bm{\beta}^{(1)}$. -/
def injWaveSpeedSq (G : GasNetwork) (β₀ β₁ : Fin G.injCount → ℝ) : Fin G.injCount → ℝ :=
  fun i ↦ mixtureWaveSpeedSq G.waves.sigma1 G.waves.sigma2 (β₀ i) (β₁ i)

/-- Signed nodal demand vector $\bm{d} \in \mathbb{R}^{V_d}$ ($-\bm{q}$ on $\mathcal{V}_q$,
$\bm{w}$ on $\mathcal{V}_w$). -/
def netDemandVec (G : GasNetwork) (q : Fin G.injCount → ℝ) (w : Fin G.withdrawCount → ℝ) :
    Fin G.nonSlackCount → ℝ :=
  fun j ↦ if h : j.val < G.injCount then -q ⟨j.val, h⟩
    else w ⟨j.val - G.injCount, by
      have hj : j.val < G.injCount + G.withdrawCount := GasNetwork.nonSlackCount_def G ▸ j.isLt
      omega⟩

@[simp, grind =] theorem totalDensityVec_apply {ι : Type*} (ρ₀ ρ₁ : ι → ℝ) (j : ι) :
    totalDensityVec ρ₀ ρ₁ j = ρ₀ j + ρ₁ j := rfl
@[simp, grind =] theorem totalPressureVec_apply (w : GasMixtureWaveSpeeds) {ι : Type*}
    (ρ₀ ρ₁ : ι → ℝ) (j : ι) :
    totalPressureVec w ρ₀ ρ₁ j = daltonPressure w.sigma1 w.sigma2 (ρ₀ j) (ρ₁ j) := rfl
@[simp, grind =] theorem volumetricConcVec_apply (w : GasMixtureWaveSpeeds) {ι : Type*}
    (ρ₀ ρ₁ : ι → ℝ) (m : Fin 2) (j : ι) :
    volumetricConcVec w ρ₀ ρ₁ m j = volumetricConcentration w.sigma1 w.sigma2 (ρ₀ j) (ρ₁ j) m := rfl
@[simp, grind =] theorem slackWaveSpeedSq_apply (G : GasNetwork)
    (α₀ α₁ : Fin G.slackCount → ℝ) (i : Fin G.slackCount) :
    slackWaveSpeedSq G α₀ α₁ i =
      mixtureWaveSpeedSq G.waves.sigma1 G.waves.sigma2 (α₀ i) (α₁ i) := rfl
@[simp, grind =] theorem injWaveSpeedSq_apply (G : GasNetwork)
    (β₀ β₁ : Fin G.injCount → ℝ) (i : Fin G.injCount) :
    injWaveSpeedSq G β₀ β₁ i =
      mixtureWaveSpeedSq G.waves.sigma1 G.waves.sigma2 (β₀ i) (β₁ i) := rfl
@[simp, grind =] theorem netDemandVec_inj (G : GasNetwork) (q : Fin G.injCount → ℝ)
    (w : Fin G.withdrawCount → ℝ) (i : Fin G.injCount) :
    netDemandVec G q w (G.injNonSlackNode i) = -q i := by
  change (if h : (G.injNonSlackNode i).val < G.injCount then _ else _) = _
  split_ifs with h
  · congr 2
  · exfalso; exact h (by rw [GasNetwork.injNonSlackNode_val]; exact i.isLt)
@[simp, grind =] theorem netDemandVec_withdraw (G : GasNetwork) (q : Fin G.injCount → ℝ)
    (w : Fin G.withdrawCount → ℝ) (i : Fin G.withdrawCount) :
    netDemandVec G q w (G.withdrawNonSlackNode i) = w i := by
  have hval := G.withdrawNonSlackNode_val i
  change (if h : (G.withdrawNonSlackNode i).val < G.injCount then _ else _) = _
  split_ifs with h
  · exfalso; omega
  · congr 1; exact Fin.ext (by dsimp only; omega)

/-- Componentwise evaluation of `nodalEnergyVec`. -/
theorem nodalEnergyVec_apply (G : GasNetwork) (φUnder : Fin G.edgeCount → ℝ)
    (η₀ η₁ : Fin G.nonSlackCount → ℝ) (j : Fin G.nonSlackCount) :
    nodalEnergyVec G φUnder η₀ η₁ j =
      (∑ k ∈ G.inEdges (G.nonSlackNode j), (G.pipe k).crossSectionArea * φUnder k) *
        (44.2 * η₀ j + 141.8 * η₁ j) := by
  rw [nodalEnergyVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_apply_eq_sum]
  have habs : ∀ k, absMat (signedNonSlackPos G)ᵀ j k =
      if G.tgt k = G.nonSlackNode j then (1 : ℝ) else 0 := fun k ↦ by
    rw [absMat_apply, Matrix.transpose_apply, signedNonSlackPos_apply]; split_ifs <;> norm_num
  simp_rw [areaDiag_mulVec_apply, habs]
  rw [show (∑ k : Fin G.edgeCount, (if G.tgt k = G.nonSlackNode j then (1 : ℝ) else 0) *
      ((G.pipe k).crossSectionArea * φUnder k)) =
      ∑ k ∈ G.inEdges (G.nonSlackNode j), (G.pipe k).crossSectionArea * φUnder k by
    simp [GasNetwork.inEdges_def, Finset.sum_filter]]

/-- Inverse linear map recovering partial densities from total density and pressure. -/
noncomputable def partialDensityOfTotal (w : GasMixtureWaveSpeeds) (ρ p : ℝ) (m : Fin 2) : ℝ :=
  if m = 0 then (w.sigma2 ^ 2 * ρ - p) / (w.sigma2 ^ 2 - w.sigma1 ^ 2)
  else (p - w.sigma1 ^ 2 * ρ) / (w.sigma2 ^ 2 - w.sigma1 ^ 2)

@[simp] theorem partialDensityOfTotal_zero (w : GasMixtureWaveSpeeds) (ρ p : ℝ) :
    partialDensityOfTotal w ρ p 0 = (w.sigma2 ^ 2 * ρ - p) / (w.sigma2 ^ 2 - w.sigma1 ^ 2) := rfl
@[simp] theorem partialDensityOfTotal_one (w : GasMixtureWaveSpeeds) (ρ p : ℝ) :
    partialDensityOfTotal w ρ p 1 = (p - w.sigma1 ^ 2 * ρ) / (w.sigma2 ^ 2 - w.sigma1 ^ 2) := rfl

private lemma waveSpeedSq_sub_ne_zero {w : GasMixtureWaveSpeeds} (hσ : w.sigma1 ≠ w.sigma2) :
    w.sigma2 ^ 2 - w.sigma1 ^ 2 ≠ 0 := by
  intro heq; have h1 := w.sigma1_pos; have h2 := w.sigma2_pos
  rcases mul_eq_zero.mp (show (w.sigma1 - w.sigma2) * (w.sigma1 + w.sigma2) = 0 by linarith)
    with h | h <;> [exact hσ (sub_eq_zero.mp h); linarith]

/-- Recovery of partial densities from $\rho = \rho_0 + \rho_1$ and
$p = \sigma_1^2 \rho_0 + \sigma_2^2 \rho_1$ when $\sigma_1 \neq \sigma_2$. -/
theorem partialDensities_of_totalDensityPressure (w : GasMixtureWaveSpeeds)
    (hσ : w.sigma1 ≠ w.sigma2) (ρ₀ ρ₁ ρ p : ℝ) :
    (ρ = ρ₀ + ρ₁ → p = daltonPressure w.sigma1 w.sigma2 ρ₀ ρ₁ →
      ρ₀ = partialDensityOfTotal w ρ p 0 ∧ ρ₁ = partialDensityOfTotal w ρ p 1) ∧
    (partialDensityOfTotal w ρ p 0 + partialDensityOfTotal w ρ p 1 = ρ ∧
      daltonPressure w.sigma1 w.sigma2 (partialDensityOfTotal w ρ p 0)
        (partialDensityOfTotal w ρ p 1) = p) := by
  have hne := waveSpeedSq_sub_ne_zero hσ
  refine ⟨fun hρ hp ↦ ?_, ?_⟩
  · rw [daltonPressure_def] at hp; simp only [partialDensityOfTotal_zero, partialDensityOfTotal_one]
    constructor <;> · field_simp [hne]; rw [hρ, hp]; ring
  · simp only [partialDensityOfTotal_zero, partialDensityOfTotal_one, daltonPressure_def]
    constructor <;> · field_simp [hne]; ring

end StateTransforms

/-! ### 2. Equivalent Total-Density/Pressure and Isolated Pressure ODE Systems -/

section EquivalentODEs

/-- Total density and total pressure ODE system `(20)-(21)` on $[0, T]$. -/
def IsTotalDensityPressureODE (G : GasNetwork) (T : ℝ) (ctrl : ℝ → NetworkControls G.edgeCount)
    (pSlack aSq : ℝ → Fin G.slackCount → ℝ) (bSq : ℝ → Fin G.injCount → ℝ)
    (d ρ p : ℝ → Fin G.nonSlackCount → ℝ) : Prop :=
  0 < T ∧ (∀ t ∈ Icc 0 T, ∀ j : Fin G.nonSlackCount, 0 < ρ t j) ∧
    ∀ t ∈ Icc 0 T,
      let F := fluxVec G (weightedNonSlackPos G (ctrl t) *ᵥ ρ t)
        (weightedSlackIncidence G (ctrl t) *ᵥ pSlack t +
          weightedNonSlackIncidence G (ctrl t) *ᵥ p t)
      ∃ ρDeriv pDeriv : Fin G.nonSlackCount → ℝ,
        (∀ j, HasDerivAt (fun τ ↦ ρ τ j) (ρDeriv j) t) ∧
        (∀ j, HasDerivAt (fun τ ↦ p τ j) (pDeriv j) t) ∧
        massMatrix G (ctrl t) *ᵥ ρDeriv = ((signedNonSlackIncidence G)ᵀ * areaDiag G) *ᵥ F - d t ∧
        massMatrix G (ctrl t) *ᵥ pDeriv = ((signedNonSlackIncidence G)ᵀ * areaDiag G) *ᵥ
            (fun k ↦ (absMat (signedSlackNeg G) *ᵥ aSq t +
                absMat (signedNonSlackNeg G) *ᵥ (fun j ↦ p t j / ρ t j)) k * F k) -
          fun j ↦ (injProjMat G *ᵥ bSq t +
              withdrawProjMat G *ᵥ (fun j' ↦ p t j' / ρ t j')) j * d t j

/-- Flux equivalence: `partialDensityFlux` equals `fluxVec` evaluated on total density and Dalton
pressure. -/
theorem partialDensityFlux_eq_pressureFlux (G : GasNetwork)
    (ctrl : NetworkControls G.edgeCount)
    (s : Fin 2 → Fin G.slackCount → ℝ) (ρNode : Fin 2 → Fin G.nonSlackCount → ℝ) :
    partialDensityFlux G ctrl s ρNode =
      fluxVec G (weightedNonSlackPos G ctrl *ᵥ totalDensityVec (ρNode 0) (ρNode 1))
        (weightedSlackIncidence G ctrl *ᵥ totalPressureVec G.waves (s 0) (s 1) +
          weightedNonSlackIncidence G ctrl *ᵥ totalPressureVec G.waves (ρNode 0) (ρNode 1)) := by
  have hden : ρNode 0 + ρNode 1 = totalDensityVec (ρNode 0) (ρNode 1) := rfl
  have hpress :
      G.waves.sigma1 ^ 2 • (weightedSlackIncidence G ctrl *ᵥ s 0 +
          weightedNonSlackIncidence G ctrl *ᵥ ρNode 0) +
        G.waves.sigma2 ^ 2 • (weightedSlackIncidence G ctrl *ᵥ s 1 +
          weightedNonSlackIncidence G ctrl *ᵥ ρNode 1) =
      weightedSlackIncidence G ctrl *ᵥ totalPressureVec G.waves (s 0) (s 1) +
        weightedNonSlackIncidence G ctrl *ᵥ totalPressureVec G.waves (ρNode 0) (ρNode 1) := by
    ext k; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_apply_eq_sum,
      totalPressureVec_apply, daltonPressure_def, mul_add, Finset.mul_sum]
    rw [add_add_add_comm, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [partialDensityFlux_def, hden, hpress]

private lemma linear_comb_ode_rhs (G : GasNetwork) (a b : ℝ)
    (α₀ α₁ : Fin G.slackCount → ℝ) (β₀ β₁ : Fin G.injCount → ℝ)
    (η₀ η₁ d : Fin G.nonSlackCount → ℝ) (F : Fin G.edgeCount → ℝ) :
    a • (((signedNonSlackIncidence G)ᵀ * areaDiag G) *ᵥ
          (fun k ↦ (absMat (signedSlackNeg G) *ᵥ α₀ + absMat (signedNonSlackNeg G) *ᵥ η₀) k *
            F k) - fun j ↦ (injProjMat G *ᵥ β₀ + withdrawProjMat G *ᵥ η₀) j * d j) +
      b • (((signedNonSlackIncidence G)ᵀ * areaDiag G) *ᵥ
          (fun k ↦ (absMat (signedSlackNeg G) *ᵥ α₁ + absMat (signedNonSlackNeg G) *ᵥ η₁) k *
            F k) - fun j ↦ (injProjMat G *ᵥ β₁ + withdrawProjMat G *ᵥ η₁) j * d j) =
      ((signedNonSlackIncidence G)ᵀ * areaDiag G) *ᵥ
        (fun k ↦ (absMat (signedSlackNeg G) *ᵥ (a • α₀ + b • α₁) +
            absMat (signedNonSlackNeg G) *ᵥ (a • η₀ + b • η₁)) k * F k) -
      fun j ↦ (injProjMat G *ᵥ (a • β₀ + b • β₁) +
          withdrawProjMat G *ᵥ (a • η₀ + b • η₁)) j * d j := by
  set Q := (signedNonSlackIncidence G)ᵀ * areaDiag G
  set u₀ := fun k ↦ (absMat (signedSlackNeg G) *ᵥ α₀ + absMat (signedNonSlackNeg G) *ᵥ η₀) k * F k
  set u₁ := fun k ↦ (absMat (signedSlackNeg G) *ᵥ α₁ + absMat (signedNonSlackNeg G) *ᵥ η₁) k * F k
  set v₀ := fun j ↦ (injProjMat G *ᵥ β₀ + withdrawProjMat G *ᵥ η₀) j * d j
  set v₁ := fun j ↦ (injProjMat G *ᵥ β₁ + withdrawProjMat G *ᵥ η₁) j * d j
  have h1 : a • u₀ + b • u₁ = fun k ↦ (absMat (signedSlackNeg G) *ᵥ (a • α₀ + b • α₁) +
      absMat (signedNonSlackNeg G) *ᵥ (a • η₀ + b • η₁)) k * F k := by
    ext k; simp only [u₀, u₁, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.mulVec_add, Matrix.mulVec_smul]; ring
  have h2 : a • v₀ + b • v₁ = fun j ↦ (injProjMat G *ᵥ (a • β₀ + b • β₁) +
      withdrawProjMat G *ᵥ (a • η₀ + b • η₁)) j * d j := by
    ext j; simp only [v₀, v₁, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.mulVec_add, Matrix.mulVec_smul]; ring
  calc a • (Q *ᵥ u₀ - v₀) + b • (Q *ᵥ u₁ - v₁)
      = (Q *ᵥ (a • u₀) + Q *ᵥ (b • u₁)) - (a • v₀ + b • v₁) := by
        ext j; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
          Matrix.mulVec_smul]; ring
    _ = Q *ᵥ (a • u₀ + b • u₁) - (a • v₀ + b • v₁) := by rw [← Matrix.mulVec_add]
    _ = _ := by rw [h1, h2]

/-- Transformation theorem: any solution of `IsPartialDensityODE` induces a solution of
`IsTotalDensityPressureODE`. -/
theorem isTotalDensityPressureODE_of_isPartialDensityODE {G : GasNetwork} {T : ℝ}
    {ctrl : ℝ → NetworkControls G.edgeCount}
    {s : ℝ → Fin 2 → Fin G.slackCount → ℝ} {β : ℝ → Fin 2 → Fin G.injCount → ℝ}
    {d : ℝ → Fin G.nonSlackCount → ℝ} {ρNode : ℝ → Fin 2 → Fin G.nonSlackCount → ℝ}
    (hode : IsPartialDensityODE G T ctrl s β d ρNode) :
    IsTotalDensityPressureODE G T ctrl
      (fun t ↦ totalPressureVec G.waves (s t 0) (s t 1))
      (fun t ↦ slackWaveSpeedSq G (vecMassFraction (s t) 0) (vecMassFraction (s t) 1))
      (fun t ↦ injWaveSpeedSq G (β t 0) (β t 1)) d
      (fun t ↦ totalDensityVec (ρNode t 0) (ρNode t 1))
      (fun t ↦ totalPressureVec G.waves (ρNode t 0) (ρNode t 1)) := by
  obtain ⟨hT, hsPos, hρPos, hβSum, hsys⟩ := hode
  refine ⟨hT, fun t ht j ↦ hρPos t ht j, fun t ht ↦ ?_⟩
  obtain ⟨ρD0, hd0, heq0⟩ := hsys t ht 0; obtain ⟨ρD1, hd1, heq1⟩ := hsys t ht 1
  set F := partialDensityFlux G (ctrl t) (s t) (ρNode t)
  have hF_eq := partialDensityFlux_eq_pressureFlux G (ctrl t) (s t) (ρNode t)
  have hα1 : vecMassFraction (s t) 0 + vecMassFraction (s t) 1 = fun _ ↦ 1 :=
    funext fun i ↦ massFraction_add_eq_one (hsPos t ht i).ne'
  have hη1 : vecMassFraction (ρNode t) 0 + vecMassFraction (ρNode t) 1 = fun _ ↦ 1 :=
    funext fun j ↦ massFraction_add_eq_one (hρPos t ht j).ne'
  have hβ1 : β t 0 + β t 1 = fun _ ↦ 1 := funext (hβSum t ht)
  refine ⟨ρD0 + ρD1, fun j ↦ G.waves.sigma1 ^ 2 * ρD0 j + G.waves.sigma2 ^ 2 * ρD1 j,
    fun j ↦ (hd0 j).fun_add (hd1 j), fun j ↦ ?_, ?_, ?_⟩
  · have hfun : (fun τ ↦ totalPressureVec G.waves (ρNode τ 0) (ρNode τ 1) j) =
        fun τ ↦ G.waves.sigma1 ^ 2 * ρNode τ 0 j + G.waves.sigma2 ^ 2 * ρNode τ 1 j :=
      funext fun τ ↦ by rw [totalPressureVec_apply, daltonPressure_def]
    rw [hfun]; exact ((hd0 j).const_mul _).fun_add ((hd1 j).const_mul _)
  · rw [← hF_eq, Matrix.mulVec_add, heq0, heq1]
    have hcomb := linear_comb_ode_rhs G 1 1 (vecMassFraction (s t) 0) (vecMassFraction (s t) 1)
      (β t 0) (β t 1) (vecMassFraction (ρNode t) 0) (vecMassFraction (ρNode t) 1) (d t) F
    simp only [one_smul] at hcomb ⊢
    rw [hcomb, hα1, hη1, hβ1]; simp_rw [inletVec_ones, demandCoeff_ones, one_mul]; rfl
  · rw [← hF_eq]
    have hsplit : (fun j ↦ G.waves.sigma1 ^ 2 * ρD0 j + G.waves.sigma2 ^ 2 * ρD1 j) =
        G.waves.sigma1 ^ 2 • ρD0 + G.waves.sigma2 ^ 2 • ρD1 := rfl
    rw [hsplit, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, heq0, heq1,
      linear_comb_ode_rhs]
    have hα2 : G.waves.sigma1 ^ 2 • vecMassFraction (s t) 0 +
        G.waves.sigma2 ^ 2 • vecMassFraction (s t) 1 =
        slackWaveSpeedSq G (vecMassFraction (s t) 0) (vecMassFraction (s t) 1) := by
      ext i; simp [slackWaveSpeedSq, mixtureWaveSpeedSq_def]
    have hβ2 : G.waves.sigma1 ^ 2 • β t 0 + G.waves.sigma2 ^ 2 • β t 1 =
        injWaveSpeedSq G (β t 0) (β t 1) := by ext i; simp [injWaveSpeedSq, mixtureWaveSpeedSq_def]
    have hη2 : G.waves.sigma1 ^ 2 • vecMassFraction (ρNode t) 0 +
        G.waves.sigma2 ^ 2 • vecMassFraction (ρNode t) 1 =
        fun j ↦ totalPressureVec G.waves (ρNode t 0) (ρNode t 1) j /
          totalDensityVec (ρNode t 0) (ρNode t 1) j := by
      ext j; have hne := (hρPos t ht j).ne'
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, vecMassFraction_apply, massFraction_zero,
        massFraction_one, totalPressureVec_apply, daltonPressure_def, totalDensityVec_apply]
      field_simp [hne]
    rw [hα2, hβ2, hη2]

private lemma recover_vec_eq {ι : Type*} {w : GasMixtureWaveSpeeds} {a b : ℝ} {u₀ u₁ : ι → ℝ}
    {m : Fin 2} (ha : a + b * w.sigma1 ^ 2 = if m = 0 then 1 else 0)
    (hb : a + b * w.sigma2 ^ 2 = if m = 0 then 0 else 1) (hsum : ∀ i, u₀ i + u₁ i = 1) :
    a • (fun _ : ι ↦ (1 : ℝ)) + b • (fun i ↦ mixtureWaveSpeedSq w.sigma1 w.sigma2 (u₀ i) (u₁ i)) =
      fun i ↦ if m = 0 then u₀ i else u₁ i := by
  ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mixtureWaveSpeedSq_def]
  calc a * 1 + b * (w.sigma1 ^ 2 * u₀ i + w.sigma2 ^ 2 * u₁ i)
      = (a + b * w.sigma1 ^ 2) * u₀ i + (a + b * w.sigma2 ^ 2) * u₁ i := by rw [← hsum i]; ring
    _ = if m = 0 then u₀ i else u₁ i := by rw [ha, hb]; fin_cases m <;> simp

private lemma recover_ode_step {G : GasNetwork} {ctrl : NetworkControls G.edgeCount}
    {s : Fin 2 → Fin G.slackCount → ℝ} {β : Fin 2 → Fin G.injCount → ℝ}
    {d ρ p ρD pD : Fin G.nonSlackCount → ℝ} (hσ : G.waves.sigma1 ≠ G.waves.sigma2)
    (hs1 : ∀ i, 0 < s 0 i + s 1 i) (hβ1 : ∀ i, β 0 i + β 1 i = 1) (hρ1 : ∀ j, ρ j ≠ 0)
    (heqρ : massMatrix G ctrl *ᵥ ρD = ((signedNonSlackIncidence G)ᵀ * areaDiag G) *ᵥ
      fluxVec G (weightedNonSlackPos G ctrl *ᵥ ρ)
        (weightedSlackIncidence G ctrl *ᵥ totalPressureVec G.waves (s 0) (s 1) +
          weightedNonSlackIncidence G ctrl *ᵥ p) - d)
    (heqp : massMatrix G ctrl *ᵥ pD = ((signedNonSlackIncidence G)ᵀ * areaDiag G) *ᵥ
        (fun k ↦ (absMat (signedSlackNeg G) *ᵥ
            slackWaveSpeedSq G (vecMassFraction s 0) (vecMassFraction s 1) +
            absMat (signedNonSlackNeg G) *ᵥ (fun j ↦ p j / ρ j)) k *
          fluxVec G (weightedNonSlackPos G ctrl *ᵥ ρ)
            (weightedSlackIncidence G ctrl *ᵥ totalPressureVec G.waves (s 0) (s 1) +
              weightedNonSlackIncidence G ctrl *ᵥ p) k) -
      fun j ↦ (injProjMat G *ᵥ injWaveSpeedSq G (β 0) (β 1) +
          withdrawProjMat G *ᵥ (fun j' ↦ p j' / ρ j')) j * d j)
    (a b : ℝ) (m : Fin 2)
    (ha : a + b * G.waves.sigma1 ^ 2 = if m = 0 then 1 else 0)
    (hb : a + b * G.waves.sigma2 ^ 2 = if m = 0 then 0 else 1) :
    let ρNode : Fin 2 → Fin G.nonSlackCount → ℝ :=
      fun n j ↦ partialDensityOfTotal G.waves (ρ j) (p j) n
    massMatrix G ctrl *ᵥ (a • ρD + b • pD) = ((signedNonSlackIncidence G)ᵀ * areaDiag G) *ᵥ
        (fun k ↦ (absMat (signedSlackNeg G) *ᵥ vecMassFraction s m +
            absMat (signedNonSlackNeg G) *ᵥ vecMassFraction ρNode m) k *
          partialDensityFlux G ctrl s ρNode k) -
      fun j ↦ (injProjMat G *ᵥ β m + withdrawProjMat G *ᵥ vecMassFraction ρNode m) j * d j := by
  intro ρNode
  have hsum_eq : ∀ j, ρNode 0 j + ρNode 1 j = ρ j := fun j ↦
    (partialDensities_of_totalDensityPressure G.waves hσ 0 0 (ρ j) (p j)).2.1
  have hpress_eq : ∀ j, totalPressureVec G.waves (ρNode 0) (ρNode 1) j = p j := fun j ↦
    (partialDensities_of_totalDensityPressure G.waves hσ 0 0 (ρ j) (p j)).2.2
  have hF_eq : partialDensityFlux G ctrl s ρNode = fluxVec G (weightedNonSlackPos G ctrl *ᵥ ρ)
      (weightedSlackIncidence G ctrl *ᵥ totalPressureVec G.waves (s 0) (s 1) +
        weightedNonSlackIncidence G ctrl *ᵥ p) := by
    rw [partialDensityFlux_eq_pressureFlux,
      show totalDensityVec (ρNode 0) (ρNode 1) = ρ from funext hsum_eq,
      show totalPressureVec G.waves (ρNode 0) (ρNode 1) = p from funext hpress_eq]
  have heqρ' : massMatrix G ctrl *ᵥ ρD = ((signedNonSlackIncidence G)ᵀ * areaDiag G) *ᵥ
        (fun k ↦ (absMat (signedSlackNeg G) *ᵥ (fun _ ↦ 1) +
            absMat (signedNonSlackNeg G) *ᵥ (fun _ ↦ 1)) k *
          fluxVec G (weightedNonSlackPos G ctrl *ᵥ ρ)
            (weightedSlackIncidence G ctrl *ᵥ totalPressureVec G.waves (s 0) (s 1) +
              weightedNonSlackIncidence G ctrl *ᵥ p) k) -
      fun j ↦ (injProjMat G *ᵥ (fun _ ↦ 1) + withdrawProjMat G *ᵥ (fun _ ↦ 1)) j * d j := by
    simp_rw [inletVec_ones, demandCoeff_ones, one_mul]; exact heqρ
  rw [hF_eq, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, heqρ', heqp,
    linear_comb_ode_rhs]
  have hα : a • (fun _ : Fin G.slackCount ↦ (1 : ℝ)) +
      b • slackWaveSpeedSq G (vecMassFraction s 0) (vecMassFraction s 1) = vecMassFraction s m := by
    change a • _ + b • (fun i ↦ mixtureWaveSpeedSq G.waves.sigma1 G.waves.sigma2
      (vecMassFraction s 0 i) (vecMassFraction s 1 i)) = _
    have hr := recover_vec_eq (u₀ := vecMassFraction s 0) (u₁ := vecMassFraction s 1)
      ha hb (fun i ↦ massFraction_add_eq_one (hs1 i).ne')
    rw [hr]; ext i; fin_cases m <;> rfl
  have hβ : a • (fun _ : Fin G.injCount ↦ (1 : ℝ)) + b • injWaveSpeedSq G (β 0) (β 1) = β m := by
    change a • _ +
      b • (fun i ↦ mixtureWaveSpeedSq G.waves.sigma1 G.waves.sigma2 (β 0 i) (β 1 i)) = _
    rw [recover_vec_eq ha hb hβ1]; ext i; fin_cases m <;> rfl
  have hη : a • (fun _ : Fin G.nonSlackCount ↦ (1 : ℝ)) + b • (fun j ↦ p j / ρ j) =
      vecMassFraction ρNode m := by
    ext j; have hρj := hρ1 j; have hnum := hsum_eq j
    have hpj : G.waves.sigma1 ^ 2 * ρNode 0 j + G.waves.sigma2 ^ 2 * ρNode 1 j = p j := by
      have hp := hpress_eq j; rw [totalPressureVec_apply, daltonPressure_def] at hp; exact hp
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one, vecMassFraction_apply]
    rw [massFraction_def, hnum]
    have hcomb : a + b * (p j / ρ j) =
        ((a + b * G.waves.sigma1 ^ 2) * ρNode 0 j +
          (a + b * G.waves.sigma2 ^ 2) * ρNode 1 j) / ρ j := by
      field_simp [hρj]; rw [← hpj, ← hnum]; ring
    rw [hcomb, ha, hb]; fin_cases m <;> simp [Fin.zero_eta, Fin.mk_one]
  rw [hα, hβ, hη]

/-- Converse transformation theorem: when $\sigma_1 \neq \sigma_2$, any solution `(ρ, p)` of
`IsTotalDensityPressureODE` recovers `partialDensityOfTotal` solving `IsPartialDensityODE`. -/
theorem isPartialDensityODE_of_isTotalDensityPressureODE {G : GasNetwork} {T : ℝ}
    {ctrl : ℝ → NetworkControls G.edgeCount}
    {s : ℝ → Fin 2 → Fin G.slackCount → ℝ} {β : ℝ → Fin 2 → Fin G.injCount → ℝ}
    {d ρ p : ℝ → Fin G.nonSlackCount → ℝ}
    (hσ : G.waves.sigma1 ≠ G.waves.sigma2)
    (hsPos : ∀ t ∈ Icc 0 T, ∀ i : Fin G.slackCount, 0 < s t 0 i + s t 1 i)
    (hβSum : ∀ t ∈ Icc 0 T, ∀ i : Fin G.injCount, β t 0 i + β t 1 i = 1)
    (hode : IsTotalDensityPressureODE G T ctrl
      (fun t ↦ totalPressureVec G.waves (s t 0) (s t 1))
      (fun t ↦ slackWaveSpeedSq G (vecMassFraction (s t) 0) (vecMassFraction (s t) 1))
      (fun t ↦ injWaveSpeedSq G (β t 0) (β t 1)) d ρ p) :
    IsPartialDensityODE G T ctrl s β d
      (fun t m j ↦ partialDensityOfTotal G.waves (ρ t j) (p t j) m) := by
  have hne := waveSpeedSq_sub_ne_zero hσ
  have hsum_eq : ∀ t j, partialDensityOfTotal G.waves (ρ t j) (p t j) 0 +
      partialDensityOfTotal G.waves (ρ t j) (p t j) 1 = ρ t j := fun t j ↦
    (partialDensities_of_totalDensityPressure G.waves hσ 0 0 (ρ t j) (p t j)).2.1
  obtain ⟨hT, hρPos, hsys⟩ := hode
  refine ⟨hT, hsPos, fun t ht j ↦ by rw [hsum_eq]; exact hρPos t ht j, hβSum, fun t ht m ↦ ?_⟩
  obtain ⟨ρD, pD, hdρ, hdp, heqρ, heqp⟩ := hsys t ht
  set Δ := G.waves.sigma2 ^ 2 - G.waves.sigma1 ^ 2
  fin_cases m
  · refine ⟨(G.waves.sigma2 ^ 2 / Δ) • ρD + (-1 / Δ) • pD, fun j ↦ ?_, ?_⟩
    · change HasDerivAt (fun τ ↦ partialDensityOfTotal G.waves (ρ τ j) (p τ j) 0) _ t
      have hfun : (fun τ ↦ partialDensityOfTotal G.waves (ρ τ j) (p τ j) 0) =
          fun τ ↦ (G.waves.sigma2 ^ 2 / Δ) * ρ τ j + (-1 / Δ) * p τ j :=
        funext fun τ ↦ by simp only [partialDensityOfTotal_zero]; ring
      rw [hfun]; exact ((hdρ j).const_mul _).fun_add ((hdp j).const_mul _)
    · exact recover_ode_step hσ (hsPos t ht) (hβSum t ht) (fun j ↦ (hρPos t ht j).ne')
        heqρ heqp (G.waves.sigma2 ^ 2 / Δ) (-1 / Δ) 0
        (by simp only [ite_true]; field_simp [hne]; ring)
        (by simp only [ite_true]; field_simp [hne]; ring)
  · refine ⟨(-G.waves.sigma1 ^ 2 / Δ) • ρD + (1 / Δ) • pD, fun j ↦ ?_, ?_⟩
    · change HasDerivAt (fun τ ↦ partialDensityOfTotal G.waves (ρ τ j) (p τ j) 1) _ t
      have hfun : (fun τ ↦ partialDensityOfTotal G.waves (ρ τ j) (p τ j) 1) =
          fun τ ↦ (-G.waves.sigma1 ^ 2 / Δ) * ρ τ j + (1 / Δ) * p τ j :=
        funext fun τ ↦ by simp only [partialDensityOfTotal_one]; ring
      rw [hfun]; exact ((hdρ j).const_mul _).fun_add ((hdp j).const_mul _)
    · exact recover_ode_step hσ (hsPos t ht) (hβSum t ht) (fun j ↦ (hρPos t ht j).ne')
        heqρ heqp (-G.waves.sigma1 ^ 2 / Δ) (1 / Δ) 1
        (by simp only [one_ne_zero, ite_false]; field_simp [hne]; ring)
        (by simp only [one_ne_zero, ite_false]; field_simp [hne]; ring)

/-- Isolated total-pressure ODE system `(22)` for constant $\bm{c}^2 > 0$ on $[0, T]$. -/
def IsIsolatedPressureODE (G : GasNetwork) (T : ℝ)
    (ctrl : ℝ → NetworkControls G.edgeCount)
    (pSlack aSq : ℝ → Fin G.slackCount → ℝ) (bSq : ℝ → Fin G.injCount → ℝ)
    (cSq : Fin G.nonSlackCount → ℝ) (d p : ℝ → Fin G.nonSlackCount → ℝ) : Prop :=
  0 < T ∧ (∀ j : Fin G.nonSlackCount, 0 < cSq j) ∧
    ∀ t ∈ Icc 0 T,
      let F := fluxVec G (weightedNonSlackPos G (ctrl t) *ᵥ (fun j ↦ p t j / cSq j))
        (weightedSlackIncidence G (ctrl t) *ᵥ pSlack t +
          weightedNonSlackIncidence G (ctrl t) *ᵥ p t)
      ∃ pDeriv : Fin G.nonSlackCount → ℝ,
        (∀ j, HasDerivAt (fun τ ↦ p τ j) (pDeriv j) t) ∧
        massMatrix G (ctrl t) *ᵥ pDeriv =
          ((signedNonSlackIncidence G)ᵀ * areaDiag G) *ᵥ
            (fun k ↦ (absMat (signedSlackNeg G) *ᵥ aSq t +
                absMat (signedNonSlackNeg G) *ᵥ cSq) k * F k) -
          fun j ↦ (injProjMat G *ᵥ bSq t + withdrawProjMat G *ᵥ cSq) j * d t j

/-- Constant-concentration decoupling theorem: `(20)-(21)` with constant mass fractions `η`
implies `p t j = cSq j * ρ t j` and `IsIsolatedPressureODE`. -/
theorem isIsolatedPressureODE_of_const_massFraction {G : GasNetwork} {T : ℝ}
    {ctrl : ℝ → NetworkControls G.edgeCount}
    {pSlack aSq : ℝ → Fin G.slackCount → ℝ} {bSq : ℝ → Fin G.injCount → ℝ}
    {d ρ p : ℝ → Fin G.nonSlackCount → ℝ}
    {η : Fin 2 → Fin G.nonSlackCount → ℝ} {ρNode : ℝ → Fin 2 → Fin G.nonSlackCount → ℝ}
    (hode : IsTotalDensityPressureODE G T ctrl pSlack aSq bSq d ρ p)
    (hconst : ∀ t ∈ Icc 0 T, ∀ m : Fin 2, ∀ j : Fin G.nonSlackCount,
      ρNode t m j = η m j * ρ t j)
    (hpEq : ∀ t ∈ Icc 0 T, p t = totalPressureVec G.waves (ρNode t 0) (ρNode t 1))
    (hcPos : ∀ j : Fin G.nonSlackCount,
      0 < G.waves.sigma1 ^ 2 * η 0 j + G.waves.sigma2 ^ 2 * η 1 j) :
    let cSq : Fin G.nonSlackCount → ℝ :=
      fun j ↦ G.waves.sigma1 ^ 2 * η 0 j + G.waves.sigma2 ^ 2 * η 1 j
    (∀ t ∈ Icc 0 T, ∀ j : Fin G.nonSlackCount, p t j = cSq j * ρ t j) ∧
      IsIsolatedPressureODE G T ctrl pSlack aSq bSq cSq d p := by
  intro cSq
  have hp_rel : ∀ t ∈ Icc 0 T, ∀ j : Fin G.nonSlackCount, p t j = cSq j * ρ t j := fun t ht j ↦ by
    rw [congrFun (hpEq t ht) j, totalPressureVec_apply, daltonPressure_def,
      hconst t ht 0 j, hconst t ht 1 j]; dsimp only [cSq]; ring
  obtain ⟨hT, hρPos, hsys⟩ := hode
  refine ⟨hp_rel, hT, hcPos, fun t ht ↦ ?_⟩
  obtain ⟨_, pD, _, hdp, _, heqp⟩ := hsys t ht
  have hp_div : (fun j ↦ p t j / cSq j) = ρ t := funext fun j ↦ by
    rw [hp_rel t ht j, mul_div_cancel_left₀ _ (hcPos j).ne']
  have hratio : (fun j ↦ p t j / ρ t j) = cSq := funext fun j ↦ by
    rw [hp_rel t ht j, mul_div_cancel_right₀ _ (hρPos t ht j).ne']
  refine ⟨pD, hdp, ?_⟩; simpa only [hp_div, hratio] using heqp

/-- Direct decoupling from `IsPartialDensityODE` under constant nodal mass fractions. -/
theorem isIsolatedPressureODE_of_isPartialDensityODE {G : GasNetwork} {T : ℝ}
    {ctrl : ℝ → NetworkControls G.edgeCount}
    {s : ℝ → Fin 2 → Fin G.slackCount → ℝ} {β : ℝ → Fin 2 → Fin G.injCount → ℝ}
    {d : ℝ → Fin G.nonSlackCount → ℝ} {ρNode : ℝ → Fin 2 → Fin G.nonSlackCount → ℝ}
    {η : Fin 2 → Fin G.nonSlackCount → ℝ}
    (hode : IsPartialDensityODE G T ctrl s β d ρNode)
    (hconst : ∀ t ∈ Icc 0 T, ∀ m : Fin 2, ∀ j : Fin G.nonSlackCount,
      ρNode t m j = η m j * (ρNode t 0 j + ρNode t 1 j))
    (hcPos : ∀ j : Fin G.nonSlackCount,
      0 < G.waves.sigma1 ^ 2 * η 0 j + G.waves.sigma2 ^ 2 * η 1 j) :
    let cSq : Fin G.nonSlackCount → ℝ :=
      fun j ↦ G.waves.sigma1 ^ 2 * η 0 j + G.waves.sigma2 ^ 2 * η 1 j
    IsIsolatedPressureODE G T ctrl
      (fun t ↦ totalPressureVec G.waves (s t 0) (s t 1))
      (fun t ↦ slackWaveSpeedSq G (vecMassFraction (s t) 0) (vecMassFraction (s t) 1))
      (fun t ↦ injWaveSpeedSq G (β t 0) (β t 1))
      cSq d (fun t ↦ totalPressureVec G.waves (ρNode t 0) (ρNode t 1)) :=
  (isIsolatedPressureODE_of_const_massFraction
    (isTotalDensityPressureODE_of_isPartialDensityODE hode)
    hconst (fun _ _ ↦ rfl) hcPos).2

end EquivalentODEs

end Papers.arxiv_2303_17692
