module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sovit Bhandari, Thang X. Vu, Symeon
   Chatzinotas, "User-centric Flexible Resource Management Framework for LEO Satellites with
   Fully Regenerative Payload", arXiv:2312.11127 (v1), https://arxiv.org/abs/2312.11127.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Diagonal
public import Papers.arxiv_2312_11127.SystemModel

import Mathlib.Probability.Independence.Integration

/-!
# Joint Handover Transmission, CNN-CSI Prediction Model, and Centralized Collaboration

Formalization of the joint two-satellite handover (HO) downlink model, coherent combining gain,
complex-to-real channel representation operator $\xi$, mini-batch pixel-wise MSE loss for CNN-CSI
prediction, Jakes temporal channel correlation second-moment invariance, and centralized
collaboration (CC-HO) compound-array optimization for LEO satellites with fully regenerative
payloads.

## Main declarations

- `hoIntraBeamInterferenceSignal`, `hoIntraBeamInterferencePower`, `hoAggInterferenceDensity`,
  `hoReceivedSignal`, `hoUserSinr`, `hoUserSinrTypo`, `exists_hoUserSinrTypo_ne`,
  `hoGroupMinSinr`, `hoGroupEffectiveRate`, `norm_sq_add_complex_inner`,
  `coherent_combining_gain`: joint two-satellite HO received signal, repaired SINR, effective
  multicast rate, coherent combining gain, and counterexample to the numerator subscript typo.
- `complexToRealChannels`, `cnnCsiBatchLoss`, `cnnCsiBatchLoss_nonneg`,
  `cnnCsiBatchLoss_eq_sum_norm_sq`, `cnnCsiBatchLoss_eq_zero_iff`, `jakesTemporalChannel`,
  `jakesTemporalChannel_secondMoment`: $\mathbb{R}$-linear complex-to-real channel equivalence
  $\xi$, pixel-wise MSE loss, and second-moment preservation under Jakes temporal correlation.
- `compoundVector`, `inner_compoundVector_eq`, `userSinr_compoundVector_eq_hoUserSinr`,
  `groupEffectiveRate_compoundVector_eq_hoGroupEffectiveRate`, `selectionMatrix1`,
  `selectionMatrix2`, `selectionMatrix1_mul_self`, `selectionMatrix2_mul_self`,
  `selectionMatrix1_mul_selectionMatrix2`, `selectionMatrix1_add_selectionMatrix2`,
  `norm_sq_selectionMatrix1_compoundVector`, `norm_sq_selectionMatrix2_compoundVector`,
  `norm_sq_selectionMatrix_add`, `CcHoAllocation`, `IsCcHoFeasible`, `ccHoWorstCaseLatency`,
  `IsCcHoFeasible.sat1Power_le`, `IsCcHoFeasible.sat2Power_le`, `exists_nontrivial_ccHoFeasible`:
  compound $2N$-dimensional array geometry, binary selection matrices $\boldsymbol{J}_1,
  \boldsymbol{J}_2$, CC-HO feasibility and worst-case latency, per-satellite power bounds, and a
  concrete 2-beam non-vacuity witness.

## Source correspondence

Corresponds to `Final_version_Dec17.tex` (arXiv:2312.11127v1):
- Section IV-A (Eqs. 20–24): `hoReceivedSignal`, `hoIntraBeamInterferenceSignal`,
  `hoAggInterferenceDensity`, `hoUserSinr`, `hoGroupMinSinr`, `hoGroupEffectiveRate`,
  `coherent_combining_gain`.
- Section IV-B (Eq. 25) & Section VI-D: `complexToRealChannels`, `cnnCsiBatchLoss`,
  `jakesTemporalChannel`, `jakesTemporalChannel_secondMoment`.
- Section V-A (Eq. 27): `compoundVector`, `selectionMatrix1`, `selectionMatrix2`,
  `CcHoAllocation`, `IsCcHoFeasible`, `ccHoWorstCaseLatency`.

## Formalization Notes

- Section IV-A (Eq. 23, line 512 of `Final_version_Dec17.tex`): the numerator writes
  $|\boldsymbol{h}_{1,u,\mathtt{X}}^{H}\boldsymbol{w}_{2,\mathtt{X}} +
  \boldsymbol{h}_{2,u,\mathtt{X}}^{H}\boldsymbol{w}_{2,\mathtt{X}}|^2$ instead of
  $|\boldsymbol{h}_{1,u,\mathtt{X}}^{H}\boldsymbol{w}_{1,\mathtt{X}} +
  \boldsymbol{h}_{2,u,\mathtt{X}}^{H}\boldsymbol{w}_{2,\mathtt{X}}|^2$ from Eq. 20 (`hoUserSinr` vs.
  `hoUserSinrTypo`, `exists_hoUserSinrTypo_ne`).
-/

@[expose] public section

open scoped InnerProductSpace NNReal ENNReal
open MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2312_11127

/-! ### Section IV-A: Joint Handover Signal, Interference, SINR, and Effective Rate -/

section JointHandoverSinrAndRate

/-- Joint handover intra-spot-beam interference signal $\check{I}_m^{HO}$ experienced by a user in
group $k$ during synchronized two-satellite transmission. -/
noncomputable def hoIntraBeamInterferenceSignal {κ : Type*} [DecidableEq κ] {N : ℕ}
    (groups : Finset κ) (k : κ) (h₁ h₂ : EuclideanSpace ℂ (Fin N))
    (w₁ w₂ : κ → EuclideanSpace ℂ (Fin N)) (s : κ → ℂ) : ℂ :=
  ∑ k' ∈ groups.erase k, (⟪h₁, w₁ k'⟫_ℂ + ⟪h₂, w₂ k'⟫_ℂ) * s k'

/-- Definitional unfolding of `hoIntraBeamInterferenceSignal`. -/
@[simp, grind =] lemma hoIntraBeamInterferenceSignal_def {κ : Type*} [DecidableEq κ] {N : ℕ}
    (groups : Finset κ) (k : κ) (h₁ h₂ : EuclideanSpace ℂ (Fin N))
    (w₁ w₂ : κ → EuclideanSpace ℂ (Fin N)) (s : κ → ℂ) :
    hoIntraBeamInterferenceSignal groups k h₁ h₂ w₁ w₂ s =
      ∑ k' ∈ groups.erase k, (⟪h₁, w₁ k'⟫_ℂ + ⟪h₂, w₂ k'⟫_ℂ) * s k' := rfl

/-- Joint handover intra-beam interference signal equals the sum of the two satellites'
individual intra-beam interference signals. -/
theorem hoIntraBeamInterferenceSignal_eq_add {κ : Type*} [DecidableEq κ] {N : ℕ}
    (groups : Finset κ) (k : κ) (h₁ h₂ : EuclideanSpace ℂ (Fin N))
    (w₁ w₂ : κ → EuclideanSpace ℂ (Fin N)) (s : κ → ℂ) :
    hoIntraBeamInterferenceSignal groups k h₁ h₂ w₁ w₂ s =
      intraBeamInterferenceSignal groups k h₁ w₁ s +
        intraBeamInterferenceSignal groups k h₂ w₂ s := by
  rw [hoIntraBeamInterferenceSignal_def, intraBeamInterferenceSignal_def,
    intraBeamInterferenceSignal_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k' _ ↦ by ring

/-- Joint handover intra-beam interference power
$\sum_{k' \in \mathcal{K}_{a,m} \setminus \{k\}} |\boldsymbol{h}_{1,u,\mathtt{X}}^H
\boldsymbol{w}_{1,\mathtt{X}'} + \boldsymbol{h}_{2,u,\mathtt{X}}^H
\boldsymbol{w}_{2,\mathtt{X}'}|^2$. -/
noncomputable def hoIntraBeamInterferencePower {κ : Type*} [DecidableEq κ] {N : ℕ}
    (groups : Finset κ) (k : κ) (h₁ h₂ : EuclideanSpace ℂ (Fin N))
    (w₁ w₂ : κ → EuclideanSpace ℂ (Fin N)) : ℝ :=
  ∑ k' ∈ groups.erase k, ‖⟪h₁, w₁ k'⟫_ℂ + ⟪h₂, w₂ k'⟫_ℂ‖ ^ 2

/-- Definitional unfolding of `hoIntraBeamInterferencePower`. -/
@[simp, grind =] lemma hoIntraBeamInterferencePower_def {κ : Type*} [DecidableEq κ] {N : ℕ}
    (groups : Finset κ) (k : κ) (h₁ h₂ : EuclideanSpace ℂ (Fin N))
    (w₁ w₂ : κ → EuclideanSpace ℂ (Fin N)) :
    hoIntraBeamInterferencePower groups k h₁ h₂ w₁ w₂ =
      ∑ k' ∈ groups.erase k, ‖⟪h₁, w₁ k'⟫_ℂ + ⟪h₂, w₂ k'⟫_ℂ‖ ^ 2 := rfl

/-- Nonnegativity of `hoIntraBeamInterferencePower`. -/
lemma hoIntraBeamInterferencePower_nonneg {κ : Type*} [DecidableEq κ] {N : ℕ}
    (groups : Finset κ) (k : κ) (h₁ h₂ : EuclideanSpace ℂ (Fin N))
    (w₁ w₂ : κ → EuclideanSpace ℂ (Fin N)) :
    0 ≤ hoIntraBeamInterferencePower groups k h₁ h₂ w₁ w₂ :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Single-group AUGs experience zero joint handover intra-beam interference power. -/
lemma hoIntraBeamInterferencePower_singleton {κ : Type*} [DecidableEq κ] {N : ℕ}
    (k : κ) (h₁ h₂ : EuclideanSpace ℂ (Fin N)) (w₁ w₂ : κ → EuclideanSpace ℂ (Fin N)) :
    hoIntraBeamInterferencePower {k} k h₁ h₂ w₁ w₂ = 0 := by
  simp [hoIntraBeamInterferencePower_def]

/-- Joint handover aggregated inter-spot-beam interference plus noise spectral density
$\hat{I}_{agg}^{HO} = \eta_{1,m}(P_{1,\sum_{m'}} / B) + \eta_{2,m}(P_{2,\sum_{m'}} / B) + N_0$. -/
noncomputable def hoAggInterferenceDensity (eta1 pAdj1 eta2 pAdj2 B N0 : ℝ) : ℝ :=
  eta1 * (pAdj1 / B) + eta2 * (pAdj2 / B) + N0

/-- Definitional unfolding of `hoAggInterferenceDensity`. -/
@[simp, grind =] lemma hoAggInterferenceDensity_def (eta1 pAdj1 eta2 pAdj2 B N0 : ℝ) :
    hoAggInterferenceDensity eta1 pAdj1 eta2 pAdj2 B N0 =
      eta1 * (pAdj1 / B) + eta2 * (pAdj2 / B) + N0 := rfl

/-- Nonnegativity of `hoAggInterferenceDensity` under nonnegative physical parameters. -/
lemma hoAggInterferenceDensity_nonneg {eta1 pAdj1 eta2 pAdj2 B N0 : ℝ}
    (he1 : 0 ≤ eta1) (hp1 : 0 ≤ pAdj1) (he2 : 0 ≤ eta2) (hp2 : 0 ≤ pAdj2)
    (hB : 0 ≤ B) (hN : 0 ≤ N0) :
    0 ≤ hoAggInterferenceDensity eta1 pAdj1 eta2 pAdj2 B N0 := by
  rw [hoAggInterferenceDensity_def]; positivity

/-- Baseband signal $y_{u,\mathtt{X}}^{HO}$ received by UE $u$ during synchronized joint
handover transmission from LEO satellites 1 and 2. -/
noncomputable def hoReceivedSignal {κ : Type*} [DecidableEq κ] {N : ℕ}
    (groups : Finset κ) (k : κ) (h₁ h₂ : EuclideanSpace ℂ (Fin N))
    (w₁ w₂ : κ → EuclideanSpace ℂ (Fin N)) (s : κ → ℂ) (iInter noise : ℂ) : ℂ :=
  (⟪h₁, w₁ k⟫_ℂ + ⟪h₂, w₂ k⟫_ℂ) * s k +
    hoIntraBeamInterferenceSignal groups k h₁ h₂ w₁ w₂ s + iInter + noise

/-- Definitional unfolding of `hoReceivedSignal`. -/
@[simp, grind =] lemma hoReceivedSignal_def {κ : Type*} [DecidableEq κ] {N : ℕ}
    (groups : Finset κ) (k : κ) (h₁ h₂ : EuclideanSpace ℂ (Fin N))
    (w₁ w₂ : κ → EuclideanSpace ℂ (Fin N)) (s : κ → ℂ) (iInter noise : ℂ) :
    hoReceivedSignal groups k h₁ h₂ w₁ w₂ s iInter noise =
      (⟪h₁, w₁ k⟫_ℂ + ⟪h₂, w₂ k⟫_ℂ) * s k +
        hoIntraBeamInterferenceSignal groups k h₁ h₂ w₁ w₂ s + iInter + noise := rfl

/-- Repaired joint handover SINR $\gamma_{u,k,a,m}^{HO}$ matching the desired signal term
$(\boldsymbol{h}_{1,u,\mathtt{X}}^H \boldsymbol{w}_{1,\mathtt{X}} +
\boldsymbol{h}_{2,u,\mathtt{X}}^H \boldsymbol{w}_{2,\mathtt{X}}) s_{\mathtt{X}}$. -/
noncomputable def hoUserSinr {κ : Type*} [DecidableEq κ] {N : ℕ}
    (groups : Finset κ) (k : κ) (h₁ h₂ : EuclideanSpace ℂ (Fin N))
    (w₁ w₂ : κ → EuclideanSpace ℂ (Fin N)) (iAggHo b : ℝ) : ℝ :=
  ‖⟪h₁, w₁ k⟫_ℂ + ⟪h₂, w₂ k⟫_ℂ‖ ^ 2 /
    (hoIntraBeamInterferencePower groups k h₁ h₂ w₁ w₂ + iAggHo * b)

/-- Definitional unfolding of `hoUserSinr`. -/
@[simp, grind =] lemma hoUserSinr_def {κ : Type*} [DecidableEq κ] {N : ℕ}
    (groups : Finset κ) (k : κ) (h₁ h₂ : EuclideanSpace ℂ (Fin N))
    (w₁ w₂ : κ → EuclideanSpace ℂ (Fin N)) (iAggHo b : ℝ) :
    hoUserSinr groups k h₁ h₂ w₁ w₂ iAggHo b =
      ‖⟪h₁, w₁ k⟫_ℂ + ⟪h₂, w₂ k⟫_ℂ‖ ^ 2 /
        (hoIntraBeamInterferencePower groups k h₁ h₂ w₁ w₂ + iAggHo * b) := rfl

/-- Nonnegativity of `hoUserSinr` whenever `0 ≤ iAggHo` and `0 ≤ b`. -/
lemma hoUserSinr_nonneg {κ : Type*} [DecidableEq κ] {N : ℕ}
    (groups : Finset κ) (k : κ) (h₁ h₂ : EuclideanSpace ℂ (Fin N))
    (w₁ w₂ : κ → EuclideanSpace ℂ (Fin N)) {iAggHo b : ℝ} (hi : 0 ≤ iAggHo) (hb : 0 ≤ b) :
    0 ≤ hoUserSinr groups k h₁ h₂ w₁ w₂ iAggHo b := by
  rw [hoUserSinr_def]
  have hintra := hoIntraBeamInterferencePower_nonneg groups k h₁ h₂ w₁ w₂
  positivity

/-- For a single-group AUG, joint handover intra-beam interference vanishes. -/
theorem hoUserSinr_singleton {κ : Type*} [DecidableEq κ] {N : ℕ}
    (k : κ) (h₁ h₂ : EuclideanSpace ℂ (Fin N)) (w₁ w₂ : κ → EuclideanSpace ℂ (Fin N))
    (iAggHo b : ℝ) :
    hoUserSinr {k} k h₁ h₂ w₁ w₂ iAggHo b =
      ‖⟪h₁, w₁ k⟫_ℂ + ⟪h₂, w₂ k⟫_ℂ‖ ^ 2 / (iAggHo * b) := by
  simp [hoUserSinr_def]

/-- Literal handover SINR formula with numerator
$|\boldsymbol{h}_{1,u,\mathtt{X}}^H \boldsymbol{w}_{2,\mathtt{X}} +
\boldsymbol{h}_{2,u,\mathtt{X}}^H \boldsymbol{w}_{2,\mathtt{X}}|^2$ using $\boldsymbol{w}_2$
in both terms. -/
noncomputable def hoUserSinrTypo {κ : Type*} [DecidableEq κ] {N : ℕ}
    (groups : Finset κ) (k : κ) (h₁ h₂ : EuclideanSpace ℂ (Fin N))
    (w₁ w₂ : κ → EuclideanSpace ℂ (Fin N)) (iAggHo b : ℝ) : ℝ :=
  ‖⟪h₁, w₂ k⟫_ℂ + ⟪h₂, w₂ k⟫_ℂ‖ ^ 2 /
    (hoIntraBeamInterferencePower groups k h₁ h₂ w₁ w₂ + iAggHo * b)

/-- Definitional unfolding of `hoUserSinrTypo`. -/
@[simp, grind =] lemma hoUserSinrTypo_def {κ : Type*} [DecidableEq κ] {N : ℕ}
    (groups : Finset κ) (k : κ) (h₁ h₂ : EuclideanSpace ℂ (Fin N))
    (w₁ w₂ : κ → EuclideanSpace ℂ (Fin N)) (iAggHo b : ℝ) :
    hoUserSinrTypo groups k h₁ h₂ w₁ w₂ iAggHo b =
      ‖⟪h₁, w₂ k⟫_ℂ + ⟪h₂, w₂ k⟫_ℂ‖ ^ 2 /
        (hoIntraBeamInterferencePower groups k h₁ h₂ w₁ w₂ + iAggHo * b) := rfl

/-- When both satellites apply the same precoding vector (`w₁ k = w₂ k`), `hoUserSinrTypo` and
`hoUserSinr` coincide. -/
theorem hoUserSinrTypo_eq_hoUserSinr_of_eq {κ : Type*} [DecidableEq κ] {N : ℕ}
    (groups : Finset κ) (k : κ) (h₁ h₂ : EuclideanSpace ℂ (Fin N))
    {w₁ w₂ : κ → EuclideanSpace ℂ (Fin N)} (hw : w₁ k = w₂ k) (iAggHo b : ℝ) :
    hoUserSinrTypo groups k h₁ h₂ w₁ w₂ iAggHo b =
      hoUserSinr groups k h₁ h₂ w₁ w₂ iAggHo b := by
  rw [hoUserSinrTypo_def, hoUserSinr_def, hw]

/-- Counterexample showing that `hoUserSinrTypo` disagrees with `hoUserSinr` when
$\boldsymbol{w}_1 \neq \boldsymbol{w}_2$: with orthogonal precoders aligned to each satellite's
own channel, `hoUserSinr` equals $4$ while `hoUserSinrTypo` equals $1 \neq 4$. -/
theorem exists_hoUserSinrTypo_ne :
    ∃ (h₁ h₂ : EuclideanSpace ℂ (Fin 2)) (w₁ w₂ : Fin 1 → EuclideanSpace ℂ (Fin 2)),
      w₁ ≠ w₂ ∧
      hoUserSinr {0} 0 h₁ h₂ w₁ w₂ 1 1 = 4 ∧
      hoUserSinrTypo {0} 0 h₁ h₂ w₁ w₂ 1 1 = 1 ∧
      hoUserSinrTypo {0} 0 h₁ h₂ w₁ w₂ 1 1 ≠ hoUserSinr {0} 0 h₁ h₂ w₁ w₂ 1 1 := by
  let b := EuclideanSpace.basisFun (Fin 2) ℂ
  let w₁ : Fin 1 → EuclideanSpace ℂ (Fin 2) := fun _ ↦ b 0
  let w₂ : Fin 1 → EuclideanSpace ℂ (Fin 2) := fun _ ↦ b 1
  have hw_ne : w₁ ≠ w₂ := by
    intro heq
    have h01 : b 0 = b 1 := congrFun heq 0
    have hinner : ⟪b 0, b 1⟫_ℂ = 1 := by rw [← h01]; simp
    have horth : ⟪b 0, b 1⟫_ℂ = 0 := by simp
    rw [hinner] at horth
    exact one_ne_zero horth
  have hHo : hoUserSinr {0} 0 (b 0) (b 1) w₁ w₂ 1 1 = 4 := by
    rw [hoUserSinr_singleton]
    have h00 : ⟪b 0, b 0⟫_ℂ = 1 := by simp
    have h11 : ⟪b 1, b 1⟫_ℂ = 1 := by simp
    simp only [w₁, w₂, h00, h11]
    norm_num
  have hTypo : hoUserSinrTypo {0} 0 (b 0) (b 1) w₁ w₂ 1 1 = 1 := by
    rw [hoUserSinrTypo_def, hoIntraBeamInterferencePower_singleton]
    have h01 : ⟪b 0, b 1⟫_ℂ = 0 := by simp
    have h11 : ⟪b 1, b 1⟫_ℂ = 1 := by simp
    simp only [w₂, h01, h11]
    norm_num
  refine ⟨b 0, b 1, w₁, w₂, hw_ne, hHo, hTypo, ?_⟩
  rw [hHo, hTypo]
  norm_num

/-- Bottleneck joint handover SINR $\min_{u \in \mathcal{U}_{k,a,m}} \gamma_{u,k,a,m}^{HO}$ of
multicast group $k$ via `Finset.inf'`. -/
noncomputable def hoGroupMinSinr {ι κ : Type*} [DecidableEq κ] {N : ℕ}
    (users : Finset ι) (hu : users.Nonempty) (groups : Finset κ) (k : κ)
    (h₁ h₂ : ι → EuclideanSpace ℂ (Fin N))
    (w₁ w₂ : κ → EuclideanSpace ℂ (Fin N)) (iAggHo b : ℝ) : ℝ :=
  users.inf' hu fun u ↦ hoUserSinr groups k (h₁ u) (h₂ u) w₁ w₂ iAggHo b

/-- Definitional unfolding of `hoGroupMinSinr`. -/
lemma hoGroupMinSinr_def {ι κ : Type*} [DecidableEq κ] {N : ℕ}
    (users : Finset ι) (hu : users.Nonempty) (groups : Finset κ) (k : κ)
    (h₁ h₂ : ι → EuclideanSpace ℂ (Fin N))
    (w₁ w₂ : κ → EuclideanSpace ℂ (Fin N)) (iAggHo b : ℝ) :
    hoGroupMinSinr users hu groups k h₁ h₂ w₁ w₂ iAggHo b =
      users.inf' hu (fun u ↦ hoUserSinr groups k (h₁ u) (h₂ u) w₁ w₂ iAggHo b) := rfl

/-- Every user's handover SINR bounds `hoGroupMinSinr` from above. -/
lemma hoGroupMinSinr_le {ι κ : Type*} [DecidableEq κ] {N : ℕ}
    {users : Finset ι} (hu : users.Nonempty) (groups : Finset κ) (k : κ)
    (h₁ h₂ : ι → EuclideanSpace ℂ (Fin N))
    (w₁ w₂ : κ → EuclideanSpace ℂ (Fin N)) (iAggHo b : ℝ) {u : ι} (hmem : u ∈ users) :
    hoGroupMinSinr users hu groups k h₁ h₂ w₁ w₂ iAggHo b ≤
      hoUserSinr groups k (h₁ u) (h₂ u) w₁ w₂ iAggHo b :=
  Finset.inf'_le (fun v ↦ hoUserSinr groups k (h₁ v) (h₂ v) w₁ w₂ iAggHo b) hmem

/-- Universal lower bound characterization for `hoGroupMinSinr`. -/
theorem le_hoGroupMinSinr_iff {ι κ : Type*} [DecidableEq κ] {N : ℕ}
    {users : Finset ι} (hu : users.Nonempty) (groups : Finset κ) (k : κ)
    (h₁ h₂ : ι → EuclideanSpace ℂ (Fin N))
    (w₁ w₂ : κ → EuclideanSpace ℂ (Fin N)) (iAggHo b γ : ℝ) :
    γ ≤ hoGroupMinSinr users hu groups k h₁ h₂ w₁ w₂ iAggHo b ↔
      ∀ u ∈ users, γ ≤ hoUserSinr groups k (h₁ u) (h₂ u) w₁ w₂ iAggHo b :=
  Finset.le_inf'_iff hu (fun u ↦ hoUserSinr groups k (h₁ u) (h₂ u) w₁ w₂ iAggHo b)

/-- Nonnegativity of `hoGroupMinSinr` whenever `0 ≤ iAggHo` and `0 ≤ b`. -/
lemma hoGroupMinSinr_nonneg {ι κ : Type*} [DecidableEq κ] {N : ℕ}
    (users : Finset ι) (hu : users.Nonempty) (groups : Finset κ) (k : κ)
    (h₁ h₂ : ι → EuclideanSpace ℂ (Fin N))
    (w₁ w₂ : κ → EuclideanSpace ℂ (Fin N)) {iAggHo b : ℝ} (hi : 0 ≤ iAggHo) (hb : 0 ≤ b) :
    0 ≤ hoGroupMinSinr users hu groups k h₁ h₂ w₁ w₂ iAggHo b :=
  (le_hoGroupMinSinr_iff hu groups k h₁ h₂ w₁ w₂ iAggHo b 0).mpr fun u _ ↦
    hoUserSinr_nonneg groups k (h₁ u) (h₂ u) w₁ w₂ hi hb

/-- Minimum effective multicast transmission rate
$R_{\mathtt{X}}^{HO} = b_{a,m}^{HO} \Phi \log_2(1 + \min_u \{\gamma_{u,\mathtt{X}}^{HO}\})$
during the handover period. -/
noncomputable def hoGroupEffectiveRate {ι κ : Type*} [DecidableEq κ] {N : ℕ}
    (users : Finset ι) (hu : users.Nonempty) (groups : Finset κ) (k : κ)
    (h₁ h₂ : ι → EuclideanSpace ℂ (Fin N))
    (w₁ w₂ : κ → EuclideanSpace ℂ (Fin N)) (phi iAggHo b : ℝ) : ℝ :=
  phi * b * Real.logb 2 (1 + hoGroupMinSinr users hu groups k h₁ h₂ w₁ w₂ iAggHo b)

/-- Definitional unfolding of `hoGroupEffectiveRate`. -/
lemma hoGroupEffectiveRate_def {ι κ : Type*} [DecidableEq κ] {N : ℕ}
    (users : Finset ι) (hu : users.Nonempty) (groups : Finset κ) (k : κ)
    (h₁ h₂ : ι → EuclideanSpace ℂ (Fin N))
    (w₁ w₂ : κ → EuclideanSpace ℂ (Fin N)) (phi iAggHo b : ℝ) :
    hoGroupEffectiveRate users hu groups k h₁ h₂ w₁ w₂ phi iAggHo b =
      phi * b * Real.logb 2 (1 + hoGroupMinSinr users hu groups k h₁ h₂ w₁ w₂ iAggHo b) := rfl

/-- Nonnegativity of `hoGroupEffectiveRate` under nonnegative parameters. -/
lemma hoGroupEffectiveRate_nonneg {ι κ : Type*} [DecidableEq κ] {N : ℕ}
    (users : Finset ι) (hu : users.Nonempty) (groups : Finset κ) (k : κ)
    (h₁ h₂ : ι → EuclideanSpace ℂ (Fin N))
    (w₁ w₂ : κ → EuclideanSpace ℂ (Fin N)) {phi iAggHo b : ℝ}
    (hphi : 0 ≤ phi) (hi : 0 ≤ iAggHo) (hb : 0 ≤ b) :
    0 ≤ hoGroupEffectiveRate users hu groups k h₁ h₂ w₁ w₂ phi iAggHo b := by
  rw [hoGroupEffectiveRate_def]
  have hmin := hoGroupMinSinr_nonneg users hu groups k h₁ h₂ w₁ w₂ hi hb
  exact mul_nonneg (mul_nonneg hphi hb) (Real.logb_nonneg one_lt_two (by linarith))

/-- Positivity of `hoGroupEffectiveRate` when `0 < phi`, `0 < b`, and `0 < hoGroupMinSinr`. -/
theorem hoGroupEffectiveRate_pos {ι κ : Type*} [DecidableEq κ] {N : ℕ}
    (users : Finset ι) (hu : users.Nonempty) (groups : Finset κ) (k : κ)
    (h₁ h₂ : ι → EuclideanSpace ℂ (Fin N))
    (w₁ w₂ : κ → EuclideanSpace ℂ (Fin N)) {phi iAggHo b : ℝ}
    (hphi : 0 < phi) (hb : 0 < b)
    (hmin : 0 < hoGroupMinSinr users hu groups k h₁ h₂ w₁ w₂ iAggHo b) :
    0 < hoGroupEffectiveRate users hu groups k h₁ h₂ w₁ w₂ phi iAggHo b := by
  rw [hoGroupEffectiveRate_def]
  exact mul_pos (mul_pos hphi hb) (Real.logb_pos one_lt_two (by linarith))

/-- Exact expansion of the combined signal power
$\|\langle \boldsymbol{h}_1, \boldsymbol{w}_1 \rangle +
\langle \boldsymbol{h}_2, \boldsymbol{w}_2 \rangle\|^2$. -/
theorem norm_sq_add_complex_inner {N : ℕ} (h₁ w₁ h₂ w₂ : EuclideanSpace ℂ (Fin N)) :
    ‖⟪h₁, w₁⟫_ℂ + ⟪h₂, w₂⟫_ℂ‖ ^ 2 =
      ‖⟪h₁, w₁⟫_ℂ‖ ^ 2 + ‖⟪h₂, w₂⟫_ℂ‖ ^ 2 + 2 * (star ⟪h₁, w₁⟫_ℂ * ⟪h₂, w₂⟫_ℂ).re := by
  have hnorm : ∀ z : ℂ, ‖z‖ ^ 2 = (star z * z).re := fun z ↦ by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp
  set z₁ : ℂ := ⟪h₁, w₁⟫_ℂ
  set z₂ : ℂ := ⟪h₂, w₂⟫_ℂ
  have hconj : (star z₂ * z₁).re = (star z₁ * z₂).re := by simp [mul_comm]
  rw [hnorm (z₁ + z₂), hnorm z₁, hnorm z₂, star_add, add_mul, mul_add, mul_add,
    Complex.add_re, Complex.add_re, Complex.add_re, hconj]
  ring

/-- Coherent combining gain: when the two satellites' effective channels are phase-aligned
(`0 ≤ (star ⟪h₁, w₁⟫_ℂ * ⟪h₂, w₂⟫_ℂ).re`), the combined desired signal power is at least the sum
of the individual desired signal powers. -/
theorem coherent_combining_gain {N : ℕ} {h₁ w₁ h₂ w₂ : EuclideanSpace ℂ (Fin N)}
    (hAlign : 0 ≤ (star ⟪h₁, w₁⟫_ℂ * ⟪h₂, w₂⟫_ℂ).re) :
    ‖⟪h₁, w₁⟫_ℂ‖ ^ 2 + ‖⟪h₂, w₂⟫_ℂ‖ ^ 2 ≤ ‖⟪h₁, w₁⟫_ℂ + ⟪h₂, w₂⟫_ℂ‖ ^ 2 := by
  rw [norm_sq_add_complex_inner]
  linarith

end JointHandoverSinrAndRate

/-! ### Section IV-B & VI-D: Complex-to-Real Channel Operator $\xi$, MSE Loss & Temporal Model -/

section CnnCsiAndTemporalCorrelation

/-- Complex-to-real channel representation operator $\xi : \mathbb{C}^U \simeq_{\mathbb{R}}
(\mathbb{R} \times \mathbb{R})^U$ mapping $\boldsymbol{G}$ to its real and imaginary feature
channels $\{\mathfrak{R}(\boldsymbol{G}), \mathfrak{I}(\boldsymbol{G})\}$, with inverse
$\xi^{-1}$. -/
def complexToRealChannels (U : ℕ) : (Fin U → ℂ) ≃ₗ[ℝ] (Fin U → ℝ × ℝ) where
  toFun G u := ((G u).re, (G u).im)
  invFun P u := ⟨(P u).1, (P u).2⟩
  left_inv G := by ext u; rfl
  right_inv P := by ext u <;> rfl
  map_add' G₁ G₂ := by ext u <;> simp
  map_smul' c G := by ext u <;> simp

/-- Componentwise evaluation of `complexToRealChannels`. -/
@[simp, grind =] lemma complexToRealChannels_apply (U : ℕ) (G : Fin U → ℂ) (u : Fin U) :
    complexToRealChannels U G u = ((G u).re, (G u).im) := rfl

/-- Componentwise evaluation of the inverse operator `(complexToRealChannels U).symm`. -/
@[simp, grind =] lemma complexToRealChannels_symm_apply (U : ℕ) (P : Fin U → ℝ × ℝ) (u : Fin U) :
    (complexToRealChannels U).symm P u = ⟨(P u).1, (P u).2⟩ := rfl

/-- Data-point (pixel) mean square error loss $\mathcal{L}_{\mathpzc{d}}(\Theta)$ over a mini-batch
of size $d$ and $U$ single-antenna UEs across real and imaginary channels. -/
noncomputable def cnnCsiBatchLoss {d U : ℕ} (G G_hat : Fin d → Fin U → ℂ) : ℝ :=
  (∑ j : Fin d, ∑ u : Fin U,
    (((G j u).re - (G_hat j u).re) ^ 2 + ((G j u).im - (G_hat j u).im) ^ 2)) /
      ((d : ℝ) * (U : ℝ) * 2)

/-- Definitional unfolding of `cnnCsiBatchLoss`. -/
@[simp, grind =] lemma cnnCsiBatchLoss_def {d U : ℕ} (G G_hat : Fin d → Fin U → ℂ) :
    cnnCsiBatchLoss G G_hat =
      (∑ j : Fin d, ∑ u : Fin U,
        (((G j u).re - (G_hat j u).re) ^ 2 + ((G j u).im - (G_hat j u).im) ^ 2)) /
          ((d : ℝ) * (U : ℝ) * 2) := rfl

/-- Nonnegativity of `cnnCsiBatchLoss`. -/
lemma cnnCsiBatchLoss_nonneg {d U : ℕ} (G G_hat : Fin d → Fin U → ℂ) :
    0 ≤ cnnCsiBatchLoss G G_hat := by
  rw [cnnCsiBatchLoss_def]
  refine div_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ ?_) (by positivity)
  positivity

/-- Equivalence of `cnnCsiBatchLoss` with the normalized squared complex Frobenius error
$\frac{1}{2 d U} \sum_{j,u} \|G_{j,u} - \hat{G}_{j,u}\|^2$. -/
theorem cnnCsiBatchLoss_eq_sum_norm_sq {d U : ℕ} (G G_hat : Fin d → Fin U → ℂ) :
    cnnCsiBatchLoss G G_hat =
      (∑ j : Fin d, ∑ u : Fin U, ‖G j u - G_hat j u‖ ^ 2) / ((d : ℝ) * (U : ℝ) * 2) := by
  rw [cnnCsiBatchLoss_def]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
  ring

/-- For positive batch size `d` and UE count `U`, `cnnCsiBatchLoss` vanishes if and only if the
predicted channel tensor equals the ground-truth channel tensor (`G = G_hat`). -/
theorem cnnCsiBatchLoss_eq_zero_iff {d U : ℕ} (hd : 0 < d) (hU : 0 < U)
    (G G_hat : Fin d → Fin U → ℂ) :
    cnnCsiBatchLoss G G_hat = 0 ↔ G = G_hat := by
  rw [cnnCsiBatchLoss_eq_sum_norm_sq, div_eq_zero_iff]
  have hdPos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hUPos : (0 : ℝ) < U := Nat.cast_pos.mpr hU
  have hden : (d : ℝ) * (U : ℝ) * 2 ≠ 0 := by positivity
  simp only [hden, or_false]
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  simp only [Finset.mem_univ, forall_true_left,
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _), sq_eq_zero_iff, norm_eq_zero,
    sub_eq_zero]
  exact ⟨fun h ↦ funext fun j ↦ funext fun u ↦ h j u, fun h j u ↦ congrFun (congrFun h j) u⟩

/-- Jakes first-order autoregressive temporal correlation channel update
$G_t = \sqrt{\rho} G_{t-1} + \sqrt{1 - \rho} E_t$. -/
noncomputable def jakesTemporalChannel (ρ : ℝ) (gPrev e : ℂ) : ℂ :=
  (Real.sqrt ρ : ℂ) * gPrev + (Real.sqrt (1 - ρ) : ℂ) * e

/-- Definitional unfolding of `jakesTemporalChannel`. -/
@[simp, grind =] lemma jakesTemporalChannel_def (ρ : ℝ) (gPrev e : ℂ) :
    jakesTemporalChannel ρ gPrev e =
      (Real.sqrt ρ : ℂ) * gPrev + (Real.sqrt (1 - ρ) : ℂ) * e := rfl

private lemma norm_sq_jakes_pointwise {ρ : ℝ} (hρ : ρ ∈ Set.Icc 0 1) (g e : ℂ) :
    ‖jakesTemporalChannel ρ g e‖ ^ 2 =
      ρ * ‖g‖ ^ 2 + (1 - ρ) * ‖e‖ ^ 2 +
        2 * Real.sqrt ρ * Real.sqrt (1 - ρ) * (star g * e).re := by
  set c₁ : ℝ := Real.sqrt ρ
  set c₂ : ℝ := Real.sqrt (1 - ρ)
  have hc₁sq : c₁ ^ 2 = ρ := Real.sq_sqrt hρ.1
  have hc₂sq : c₂ ^ 2 = 1 - ρ := Real.sq_sqrt (sub_nonneg.mpr hρ.2)
  have hre : ((c₁ : ℂ) * g + (c₂ : ℂ) * e).re = c₁ * g.re + c₂ * e.re := by simp
  have him : ((c₁ : ℂ) * g + (c₂ : ℂ) * e).im = c₁ * g.im + c₂ * e.im := by simp
  have hcross : (star g * e).re = g.re * e.re + g.im * e.im := by simp
  rw [jakesTemporalChannel_def, Complex.sq_norm, Complex.normSq_apply, hre, him,
    Complex.sq_norm, Complex.normSq_apply, Complex.sq_norm, Complex.normSq_apply, hcross]
  calc
    (c₁ * g.re + c₂ * e.re) * (c₁ * g.re + c₂ * e.re) +
        (c₁ * g.im + c₂ * e.im) * (c₁ * g.im + c₂ * e.im)
      = c₁ ^ 2 * (g.re * g.re + g.im * g.im) + c₂ ^ 2 * (e.re * e.re + e.im * e.im) +
          2 * c₁ * c₂ * (g.re * e.re + g.im * e.im) := by ring
    _ = ρ * (g.re * g.re + g.im * g.im) + (1 - ρ) * (e.re * e.re + e.im * e.im) +
          2 * c₁ * c₂ * (g.re * e.re + g.im * e.im) := by rw [hc₁sq, hc₂sq]

/-- Second-moment invariance of `jakesTemporalChannel`: for $\rho \in [0, 1]$, if $G_{t-1}$ and
$E_t$ are independent square-integrable zero-mean channel variables with common second moment $P$,
then $\mathbb{E}[\|G_t\|^2] = P$. -/
theorem jakesTemporalChannel_secondMoment {Ω : Type*} {_mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ρ P : ℝ} (hρ : ρ ∈ Set.Icc 0 1)
    {G_prev E : Ω → ℂ} (hG : MemLp G_prev 2 μ) (hE : MemLp E 2 μ)
    (hIndep : IndepFun G_prev E μ) (hMeanG : ∫ ω, G_prev ω ∂μ = 0)
    (hMeanE : ∫ ω, E ω ∂μ = 0) (hPowG : ∫ ω, ‖G_prev ω‖ ^ 2 ∂μ = P)
    (hPowE : ∫ ω, ‖E ω‖ ^ 2 ∂μ = P) :
    ∫ ω, ‖jakesTemporalChannel ρ (G_prev ω) (E ω)‖ ^ 2 ∂μ = P := by
  have _ := hMeanG
  have hStarMem := Complex.conjCLE.toContinuousLinearMap.comp_memLp' hG
  have hProdInd : IndepFun (fun ω ↦ star (G_prev ω)) E μ :=
    hIndep.comp continuous_star.measurable measurable_id
  have hProdInt : Integrable (fun ω ↦ star (G_prev ω) * E ω) μ :=
    IndepFun.integrable_mul hProdInd (hStarMem.integrable one_le_two) (hE.integrable one_le_two)
  have hProdZero : ∫ ω, star (G_prev ω) * E ω ∂μ = 0 := by
    have hmul : μ[(fun ω ↦ star (G_prev ω)) * E] = μ[fun ω ↦ star (G_prev ω)] * μ[E] :=
      IndepFun.integral_mul_eq_mul_integral hProdInd hStarMem.aestronglyMeasurable
        hE.aestronglyMeasurable
    simpa [Pi.mul_apply, hMeanE] using hmul
  have hCrossInt : Integrable (fun ω ↦
      2 * Real.sqrt ρ * Real.sqrt (1 - ρ) * (star (G_prev ω) * E ω).re) μ :=
    (Complex.reCLM.integrable_comp hProdInt).const_mul _
  have hCrossZero : ∫ ω,
      2 * Real.sqrt ρ * Real.sqrt (1 - ρ) * (star (G_prev ω) * E ω).re ∂μ = 0 := by
    have hre := Complex.reCLM.integral_comp_comm hProdInt
    change ∫ ω, (star (G_prev ω) * E ω).re ∂μ = (∫ ω, star (G_prev ω) * E ω ∂μ).re at hre
    rw [integral_const_mul, hre, hProdZero, Complex.zero_re, mul_zero]
  have hGInt : Integrable (fun ω ↦ ρ * ‖G_prev ω‖ ^ 2) μ := hG.norm.integrable_sq.const_mul ρ
  have hEInt : Integrable (fun ω ↦ (1 - ρ) * ‖E ω‖ ^ 2) μ :=
    hE.norm.integrable_sq.const_mul (1 - ρ)
  have hGEInt : Integrable (fun ω ↦ ρ * ‖G_prev ω‖ ^ 2 + (1 - ρ) * ‖E ω‖ ^ 2) μ := hGInt.add hEInt
  have hPt : (fun ω ↦ ‖jakesTemporalChannel ρ (G_prev ω) (E ω)‖ ^ 2) =
      fun ω ↦ ρ * ‖G_prev ω‖ ^ 2 + (1 - ρ) * ‖E ω‖ ^ 2 +
        2 * Real.sqrt ρ * Real.sqrt (1 - ρ) * (star (G_prev ω) * E ω).re := by
    ext ω; exact norm_sq_jakes_pointwise hρ (G_prev ω) (E ω)
  rw [hPt, integral_add hGEInt hCrossInt, integral_add hGInt hEInt,
    integral_const_mul, integral_const_mul, hPowG, hPowE, hCrossZero]
  ring

end CnnCsiAndTemporalCorrelation

/-! ### Section V-A: Centralized Collaboration (CC-HO, Eq. 27) -/

section CentralizedCollaboration

private lemma fin_sum_univ_two_mul {M : Type*} [AddCommMonoid M] {N : ℕ} (f : Fin (2 * N) → M) :
    ∑ i : Fin (2 * N), f i =
      (∑ j : Fin N, f ⟨j.val, by omega⟩) + (∑ j : Fin N, f ⟨N + j.val, by omega⟩) := by
  let e : Fin (N + N) ≃ Fin (2 * N) := finCongr (by omega)
  rw [← Equiv.sum_comp e f, Fin.sum_univ_add]
  congr 1

/-- Compound $2N$-dimensional vector stacking two $N$-dimensional vectors (`v₁` in indices `< N`
and `v₂` in indices `N + j`), modeling the joint antenna array $[\boldsymbol{v}_1^H,
\boldsymbol{v}_2^H]^H \in \mathbb{C}^{2N}$. -/
noncomputable def compoundVector {N : ℕ} (v₁ v₂ : EuclideanSpace ℂ (Fin N)) :
    EuclideanSpace ℂ (Fin (2 * N)) :=
  WithLp.toLp 2 fun i : Fin (2 * N) ↦
    if h : i.val < N then v₁ ⟨i.val, h⟩ else v₂ ⟨i.val - N, by omega⟩

/-- Left-block evaluation of `compoundVector` on indices `< N`. -/
@[simp, grind =] lemma compoundVector_apply_left {N : ℕ} (v₁ v₂ : EuclideanSpace ℂ (Fin N))
    (j : Fin N) :
    compoundVector v₁ v₂ ⟨j.val, by omega⟩ = v₁ j := by
  simp [compoundVector, j.isLt]

/-- Right-block evaluation of `compoundVector` on indices `N + j`. -/
@[simp, grind =] lemma compoundVector_apply_right {N : ℕ} (v₁ v₂ : EuclideanSpace ℂ (Fin N))
    (j : Fin N) :
    compoundVector v₁ v₂ ⟨N + j.val, by omega⟩ = v₂ j := by
  have hnot : ¬(N + j.val < N) := by omega
  simp [compoundVector, hnot]

/-- Complex inner product on `EuclideanSpace ℂ (Fin (2 * N))` splits across stacked blocks:
$\langle [\boldsymbol{h}_1; \boldsymbol{h}_2], [\boldsymbol{w}_1; \boldsymbol{w}_2] \rangle =
\langle \boldsymbol{h}_1, \boldsymbol{w}_1 \rangle +
\langle \boldsymbol{h}_2, \boldsymbol{w}_2 \rangle$. -/
theorem inner_compoundVector_eq {N : ℕ} (h₁ h₂ w₁ w₂ : EuclideanSpace ℂ (Fin N)) :
    ⟪compoundVector h₁ h₂, compoundVector w₁ w₂⟫_ℂ = ⟪h₁, w₁⟫_ℂ + ⟪h₂, w₂⟫_ℂ := by
  rw [PiLp.inner_apply, PiLp.inner_apply, PiLp.inner_apply, fin_sum_univ_two_mul]
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [compoundVector, j.isLt]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hnot : ¬(N + j.val < N) := by omega
    simp [compoundVector, hnot]

/-- Compound-array `userSinr` on $\mathbb{C}^{2N}$ agrees identically with `hoUserSinr` on the
per-satellite channels and precoders. -/
theorem userSinr_compoundVector_eq_hoUserSinr {κ : Type*} [DecidableEq κ] {N : ℕ}
    (groups : Finset κ) (k : κ) (h₁ h₂ : EuclideanSpace ℂ (Fin N))
    (w₁ w₂ : κ → EuclideanSpace ℂ (Fin N)) (iAggHo b : ℝ) :
    userSinr groups k (compoundVector h₁ h₂) (fun k' ↦ compoundVector (w₁ k') (w₂ k')) iAggHo b =
      hoUserSinr groups k h₁ h₂ w₁ w₂ iAggHo b := by
  rw [userSinr_def, hoUserSinr_def, inner_compoundVector_eq]
  congr 2
  rw [intraBeamInterferencePower_def, hoIntraBeamInterferencePower_def]
  refine Finset.sum_congr rfl fun k' _ ↦ ?_
  rw [inner_compoundVector_eq]

/-- Compound-array `groupEffectiveRate` on $\mathbb{C}^{2N}$ agrees identically with
`hoGroupEffectiveRate`. -/
theorem groupEffectiveRate_compoundVector_eq_hoGroupEffectiveRate {ι κ : Type*} [DecidableEq κ]
    {N : ℕ} (users : Finset ι) (hu : users.Nonempty) (groups : Finset κ) (k : κ)
    (h₁ h₂ : ι → EuclideanSpace ℂ (Fin N)) (w₁ w₂ : κ → EuclideanSpace ℂ (Fin N))
    (phi iAggHo b : ℝ) :
    groupEffectiveRate users hu groups k (fun u ↦ compoundVector (h₁ u) (h₂ u))
        (fun k' ↦ compoundVector (w₁ k') (w₂ k')) phi iAggHo b =
      hoGroupEffectiveRate users hu groups k h₁ h₂ w₁ w₂ phi iAggHo b := by
  rw [groupEffectiveRate_def, hoGroupEffectiveRate_def, groupMinSinr_def, hoGroupMinSinr_def]
  simp_rw [userSinr_compoundVector_eq_hoUserSinr]

/-- Binary diagonal selection matrix $\boldsymbol{J}_1 = \mathrm{diag}(\mathbf{1}_N,
\mathbf{0}_N) \in \{0,1\}^{2N \times 2N}$ extracting the first $N$ rows for LEO satellite 1. -/
def selectionMatrix1 (N : ℕ) : Matrix (Fin (2 * N)) (Fin (2 * N)) ℂ :=
  Matrix.diagonal fun i : Fin (2 * N) ↦ if i.val < N then (1 : ℂ) else 0

/-- Binary diagonal selection matrix $\boldsymbol{J}_2 = \mathrm{diag}(\mathbf{0}_N,
\mathbf{1}_N) \in \{0,1\}^{2N \times 2N}$ extracting the last $N$ rows for LEO satellite 2. -/
def selectionMatrix2 (N : ℕ) : Matrix (Fin (2 * N)) (Fin (2 * N)) ℂ :=
  Matrix.diagonal fun i : Fin (2 * N) ↦ if i.val < N then (0 : ℂ) else 1

/-- Definitional unfolding of `selectionMatrix1`. -/
lemma selectionMatrix1_def (N : ℕ) :
    selectionMatrix1 N =
      Matrix.diagonal (fun i : Fin (2 * N) ↦ if i.val < N then (1 : ℂ) else 0) := rfl

/-- Definitional unfolding of `selectionMatrix2`. -/
lemma selectionMatrix2_def (N : ℕ) :
    selectionMatrix2 N =
      Matrix.diagonal (fun i : Fin (2 * N) ↦ if i.val < N then (0 : ℂ) else 1) := rfl

/-- Idempotence $\boldsymbol{J}_1^2 = \boldsymbol{J}_1$. -/
@[simp, grind =] theorem selectionMatrix1_mul_self (N : ℕ) :
    selectionMatrix1 N * selectionMatrix1 N = selectionMatrix1 N := by
  rw [selectionMatrix1_def, Matrix.diagonal_mul_diagonal]
  congr 1; ext i; split_ifs <;> simp

/-- Idempotence $\boldsymbol{J}_2^2 = \boldsymbol{J}_2$. -/
@[simp, grind =] theorem selectionMatrix2_mul_self (N : ℕ) :
    selectionMatrix2 N * selectionMatrix2 N = selectionMatrix2 N := by
  rw [selectionMatrix2_def, Matrix.diagonal_mul_diagonal]
  congr 1; ext i; split_ifs <;> simp

/-- Orthogonality $\boldsymbol{J}_1 \boldsymbol{J}_2 = \mathbf{0}_{2N}$. -/
@[simp, grind =] theorem selectionMatrix1_mul_selectionMatrix2 (N : ℕ) :
    selectionMatrix1 N * selectionMatrix2 N = 0 := by
  rw [selectionMatrix1_def, selectionMatrix2_def, Matrix.diagonal_mul_diagonal,
    ← Matrix.diagonal_zero]
  congr 1; ext i; split_ifs <;> simp

/-- Orthogonality $\boldsymbol{J}_2 \boldsymbol{J}_1 = \mathbf{0}_{2N}$. -/
@[simp, grind =] theorem selectionMatrix2_mul_selectionMatrix1 (N : ℕ) :
    selectionMatrix2 N * selectionMatrix1 N = 0 := by
  rw [selectionMatrix1_def, selectionMatrix2_def, Matrix.diagonal_mul_diagonal,
    ← Matrix.diagonal_zero]
  congr 1; ext i; split_ifs <;> simp

/-- Partition of unity $\boldsymbol{J}_1 + \boldsymbol{J}_2 = \boldsymbol{I}_{2N}$. -/
@[simp, grind =] theorem selectionMatrix1_add_selectionMatrix2 (N : ℕ) :
    selectionMatrix1 N + selectionMatrix2 N = 1 := by
  ext i j
  simp only [Matrix.add_apply, selectionMatrix1_def, selectionMatrix2_def, Matrix.diagonal_apply,
    Matrix.one_apply]
  split_ifs <;> simp

/-- Applying $\boldsymbol{J}_1$ to a compound precoder $[\boldsymbol{w}_1; \boldsymbol{w}_2]$
isolates the transmit power $\|\boldsymbol{w}_1\|^2$ of LEO satellite 1. -/
theorem norm_sq_selectionMatrix1_compoundVector {N : ℕ} (w₁ w₂ : EuclideanSpace ℂ (Fin N)) :
    ‖Matrix.toEuclideanLin (selectionMatrix1 N) (compoundVector w₁ w₂)‖ ^ 2 = ‖w₁‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, fin_sum_univ_two_mul]
  have hLeft : ∑ j : Fin N,
      ‖(Matrix.toEuclideanLin (selectionMatrix1 N) (compoundVector w₁ w₂)).ofLp
        ⟨j.val, by omega⟩‖ ^ 2 = ∑ j : Fin N, ‖w₁.ofLp j‖ ^ 2 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [selectionMatrix1_def, Matrix.mulVec_diagonal, j.isLt]
  have hRight : ∑ j : Fin N,
      ‖(Matrix.toEuclideanLin (selectionMatrix1 N) (compoundVector w₁ w₂)).ofLp
        ⟨N + j.val, by omega⟩‖ ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hnot : ¬(N + j.val < N) := by omega
    simp [selectionMatrix1_def, Matrix.mulVec_diagonal, hnot]
  rw [hLeft, hRight, add_zero]

/-- Applying $\boldsymbol{J}_2$ to a compound precoder $[\boldsymbol{w}_1; \boldsymbol{w}_2]$
isolates the transmit power $\|\boldsymbol{w}_2\|^2$ of LEO satellite 2. -/
theorem norm_sq_selectionMatrix2_compoundVector {N : ℕ} (w₁ w₂ : EuclideanSpace ℂ (Fin N)) :
    ‖Matrix.toEuclideanLin (selectionMatrix2 N) (compoundVector w₁ w₂)‖ ^ 2 = ‖w₂‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, fin_sum_univ_two_mul]
  have hLeft : ∑ j : Fin N,
      ‖(Matrix.toEuclideanLin (selectionMatrix2 N) (compoundVector w₁ w₂)).ofLp
        ⟨j.val, by omega⟩‖ ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    simp [selectionMatrix2_def, Matrix.mulVec_diagonal, j.isLt]
  have hRight : ∑ j : Fin N,
      ‖(Matrix.toEuclideanLin (selectionMatrix2 N) (compoundVector w₁ w₂)).ofLp
        ⟨N + j.val, by omega⟩‖ ^ 2 = ∑ j : Fin N, ‖w₂.ofLp j‖ ^ 2 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hnot : ¬(N + j.val < N) := by omega
    simp [selectionMatrix2_def, Matrix.mulVec_diagonal, hnot]
  rw [hLeft, hRight, zero_add]

/-- Total power splitting $\|\boldsymbol{J}_1 \boldsymbol{w}\|^2 + \|\boldsymbol{J}_2
\boldsymbol{w}\|^2 = \|\boldsymbol{w}\|^2$ for any compound precoder $\boldsymbol{w} \in
\mathbb{C}^{2N}$. -/
theorem norm_sq_selectionMatrix_add {N : ℕ} (w : EuclideanSpace ℂ (Fin (2 * N))) :
    ‖Matrix.toEuclideanLin (selectionMatrix1 N) w‖ ^ 2 +
      ‖Matrix.toEuclideanLin (selectionMatrix2 N) w‖ ^ 2 = ‖w‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : i.val < N <;>
    simp [selectionMatrix1_def, selectionMatrix2_def, Matrix.mulVec_diagonal, hi]

/-- Decision variables $(\boldsymbol{w}, \boldsymbol{b})$ of the Centralized Collaboration
handover problem $\mathcal{P}^{CC,opt}$ (Eq. 27): joint compound precoders $\boldsymbol{w}_{jnt,
k,a,m} \in \mathbb{C}^{2N}$ and AUG bandwidth allocations $b_{a,m}^{opt}$. -/
structure CcHoAllocation (β α κ : Type*) (N : ℕ) where
  /-- Joint compound precoding vector $\boldsymbol{w}_{jnt,k,a,m} \in \mathbb{C}^{2N}$. -/
  precoder : β → α → κ → EuclideanSpace ℂ (Fin (2 * N))
  /-- Frequency bandwidth $b_{a,m}^{opt}$ allocated to AUG $a$ in spot beam $m$. -/
  bandwidth : β → α → ℝ

/-- Feasibility predicate for the centralized collaboration handover problem
$\mathcal{P}^{CC,opt}$ (Eqs. 27b–27e): positive AUG bandwidths, per-group QoS rate requirement
$R_{\mathtt{X}}^{CC,opt} \ge R_{req}$, per-satellite per-beam power budgets under
$\boldsymbol{J}_1$ and $\boldsymbol{J}_2$, and per-beam bandwidth budgets. -/
def IsCcHoFeasible {β α κ ι : Type*} [DecidableEq κ] {N : ℕ}
    (cfg : AugAssignment β α κ ι) (link : LinkConfig β α κ ι (2 * N))
    (alloc : CcHoAllocation β α κ N) : Prop :=
  (∀ m ∈ cfg.beams, ∀ a ∈ cfg.augs m, 0 < alloc.bandwidth m a) ∧
    (∀ m ∈ cfg.beams, ∀ a ∈ cfg.augs m, ∀ k ∈ cfg.augGroups m a,
      ∃ hu : (cfg.groupUsers m a k).Nonempty,
        link.minRateReq ≤ groupEffectiveRate (cfg.groupUsers m a k) hu (cfg.augGroups m a) k
          (link.channel m a k) (alloc.precoder m a) link.phi (link.iAgg m)
          (alloc.bandwidth m a)) ∧
    (∀ m ∈ cfg.beams,
      (∑ a ∈ cfg.augs m, ∑ k ∈ cfg.augGroups m a,
        ‖Matrix.toEuclideanLin (selectionMatrix1 N) (alloc.precoder m a k)‖ ^ 2) ≤
          link.totalPower * ((cfg.beamGroups m).card : ℝ) / (totalBeamGroupCount cfg : ℝ)) ∧
    (∀ m ∈ cfg.beams,
      (∑ a ∈ cfg.augs m, ∑ k ∈ cfg.augGroups m a,
        ‖Matrix.toEuclideanLin (selectionMatrix2 N) (alloc.precoder m a k)‖ ^ 2) ≤
          link.totalPower * ((cfg.beamGroups m).card : ℝ) / (totalBeamGroupCount cfg : ℝ)) ∧
    (∀ m ∈ cfg.beams, (∑ a ∈ cfg.augs m, alloc.bandwidth m a) ≤ link.totalBandwidth)

/-- Characterization of `IsCcHoFeasible`. -/
@[simp, grind =] lemma isCcHoFeasible_iff {β α κ ι : Type*} [DecidableEq κ] {N : ℕ}
    (cfg : AugAssignment β α κ ι) (link : LinkConfig β α κ ι (2 * N))
    (alloc : CcHoAllocation β α κ N) :
    IsCcHoFeasible cfg link alloc ↔
      (∀ m ∈ cfg.beams, ∀ a ∈ cfg.augs m, 0 < alloc.bandwidth m a) ∧
      (∀ m ∈ cfg.beams, ∀ a ∈ cfg.augs m, ∀ k ∈ cfg.augGroups m a,
        ∃ hu : (cfg.groupUsers m a k).Nonempty,
          link.minRateReq ≤ groupEffectiveRate (cfg.groupUsers m a k) hu (cfg.augGroups m a) k
            (link.channel m a k) (alloc.precoder m a) link.phi (link.iAgg m)
            (alloc.bandwidth m a)) ∧
      (∀ m ∈ cfg.beams,
        (∑ a ∈ cfg.augs m, ∑ k ∈ cfg.augGroups m a,
          ‖Matrix.toEuclideanLin (selectionMatrix1 N) (alloc.precoder m a k)‖ ^ 2) ≤
            link.totalPower * ((cfg.beamGroups m).card : ℝ) / (totalBeamGroupCount cfg : ℝ)) ∧
      (∀ m ∈ cfg.beams,
        (∑ a ∈ cfg.augs m, ∑ k ∈ cfg.augGroups m a,
          ‖Matrix.toEuclideanLin (selectionMatrix2 N) (alloc.precoder m a k)‖ ^ 2) ≤
            link.totalPower * ((cfg.beamGroups m).card : ℝ) / (totalBeamGroupCount cfg : ℝ)) ∧
      (∀ m ∈ cfg.beams, (∑ a ∈ cfg.augs m, alloc.bandwidth m a) ≤ link.totalBandwidth) := Iff.rfl

/-- Total transmit power of LEO satellite 1 summed across all active beams, AUGs, and groups
never exceeds $P_{\sum}$ under any feasible CC-HO allocation. -/
theorem IsCcHoFeasible.sat1Power_le {β α κ ι : Type*} [DecidableEq κ] {N : ℕ}
    {cfg : AugAssignment β α κ ι} (hAssign : IsAugAssignment N cfg)
    {link : LinkConfig β α κ ι (2 * N)} {alloc : CcHoAllocation β α κ N}
    (hFeas : IsCcHoFeasible cfg link alloc) :
    (∑ m ∈ cfg.beams, ∑ a ∈ cfg.augs m, ∑ k ∈ cfg.augGroups m a,
      ‖Matrix.toEuclideanLin (selectionMatrix1 N) (alloc.precoder m a k)‖ ^ 2) ≤
        link.totalPower := by
  have hKpos : (0 : ℝ) < totalBeamGroupCount cfg :=
    Nat.cast_pos.mpr hAssign.totalBeamGroupCount_pos
  calc ∑ m ∈ cfg.beams, ∑ a ∈ cfg.augs m, ∑ k ∈ cfg.augGroups m a,
        ‖Matrix.toEuclideanLin (selectionMatrix1 N) (alloc.precoder m a k)‖ ^ 2
      ≤ ∑ m ∈ cfg.beams, link.totalPower * ((cfg.beamGroups m).card : ℝ) /
          (totalBeamGroupCount cfg : ℝ) := Finset.sum_le_sum fun m hm ↦ hFeas.2.2.1 m hm
    _ = link.totalPower * (∑ m ∈ cfg.beams, ((cfg.beamGroups m).card : ℝ)) /
          (totalBeamGroupCount cfg : ℝ) := by
        simp_rw [mul_div_assoc, ← Finset.mul_sum, Finset.sum_div]
    _ = link.totalPower := by
        rw [← Nat.cast_sum, ← totalBeamGroupCount_def, mul_div_cancel_right₀ _ hKpos.ne']

/-- Total transmit power of LEO satellite 2 summed across all active beams, AUGs, and groups
never exceeds $P_{\sum}$ under any feasible CC-HO allocation. -/
theorem IsCcHoFeasible.sat2Power_le {β α κ ι : Type*} [DecidableEq κ] {N : ℕ}
    {cfg : AugAssignment β α κ ι} (hAssign : IsAugAssignment N cfg)
    {link : LinkConfig β α κ ι (2 * N)} {alloc : CcHoAllocation β α κ N}
    (hFeas : IsCcHoFeasible cfg link alloc) :
    (∑ m ∈ cfg.beams, ∑ a ∈ cfg.augs m, ∑ k ∈ cfg.augGroups m a,
      ‖Matrix.toEuclideanLin (selectionMatrix2 N) (alloc.precoder m a k)‖ ^ 2) ≤
        link.totalPower := by
  have hKpos : (0 : ℝ) < totalBeamGroupCount cfg :=
    Nat.cast_pos.mpr hAssign.totalBeamGroupCount_pos
  calc ∑ m ∈ cfg.beams, ∑ a ∈ cfg.augs m, ∑ k ∈ cfg.augGroups m a,
        ‖Matrix.toEuclideanLin (selectionMatrix2 N) (alloc.precoder m a k)‖ ^ 2
      ≤ ∑ m ∈ cfg.beams, link.totalPower * ((cfg.beamGroups m).card : ℝ) /
          (totalBeamGroupCount cfg : ℝ) := Finset.sum_le_sum fun m hm ↦ hFeas.2.2.2.1 m hm
    _ = link.totalPower * (∑ m ∈ cfg.beams, ((cfg.beamGroups m).card : ℝ)) /
          (totalBeamGroupCount cfg : ℝ) := by
        simp_rw [mul_div_assoc, ← Finset.mul_sum, Finset.sum_div]
    _ = link.totalPower := by
        rw [← Nat.cast_sum, ← totalBeamGroupCount_def, mul_div_cancel_right₀ _ hKpos.ne']

/-- Delivery latency of an active `(m, a, k)` triple under a CC-HO allocation. -/
noncomputable def ccHoActiveTripleLatency {β α κ ι : Type*} [DecidableEq κ] {N : ℕ}
    (cfg : AugAssignment β α κ ι) (link : LinkConfig β α κ ι (2 * N))
    (bh : BackhaulConfig κ ι) (alloc : CcHoAllocation β α κ N) (m : β) (a : α) (k : κ)
    (hu : (cfg.groupUsers m a k).Nonempty) : ℝ :=
  groupDeliveryLatency (bh.fileSize k)
    (groupEffectiveRate (cfg.groupUsers m a k) hu (cfg.augGroups m a) k
      (link.channel m a k) (alloc.precoder m a) link.phi (link.iAgg m) (alloc.bandwidth m a))
    (groupSlantDistance (cfg.groupUsers m a k) hu bh.userSlantDist) bh.speedOfLight
    (backhaulDelay (bh.cacheFraction k) (bh.fileSize k)
      bh.backhaulRate bh.gwSlantDist bh.speedOfLight)

/-- Worst-case end-to-end delivery latency objective (Eq. 27a) of $\mathcal{P}^{CC,opt}$ over
all active `(m, a, k)` triples via `Finset.sup'`. -/
noncomputable def ccHoWorstCaseLatency {β α κ ι : Type*} [DecidableEq β] [DecidableEq α]
    [DecidableEq κ] {N : ℕ} (cfg : AugAssignment β α κ ι) (link : LinkConfig β α κ ι (2 * N))
    (bh : BackhaulConfig κ ι) (alloc : CcHoAllocation β α κ N)
    (hActive : (activeGroupTriples cfg).Nonempty)
    (hUsers : ∀ m ∈ cfg.beams, ∀ a ∈ cfg.augs m,
      ∀ k ∈ cfg.augGroups m a, (cfg.groupUsers m a k).Nonempty) : ℝ :=
  (activeGroupTriples cfg).sup' hActive fun x ↦
    if hmem : x.1 ∈ cfg.beams ∧ x.2.1 ∈ cfg.augs x.1 ∧ x.2.2 ∈ cfg.augGroups x.1 x.2.1 then
      ccHoActiveTripleLatency cfg link bh alloc x.1 x.2.1 x.2.2
        (hUsers x.1 hmem.1 x.2.1 hmem.2.1 x.2.2 hmem.2.2) else 0

/-- Every active group's CC-HO delivery latency is bounded above by `ccHoWorstCaseLatency`. -/
theorem ccHoGroupDeliveryLatency_le_worstCaseLatency {β α κ ι : Type*} [DecidableEq β]
    [DecidableEq α] [DecidableEq κ] {N : ℕ} (cfg : AugAssignment β α κ ι)
    (link : LinkConfig β α κ ι (2 * N)) (bh : BackhaulConfig κ ι)
    (alloc : CcHoAllocation β α κ N) (hActive : (activeGroupTriples cfg).Nonempty)
    (hUsers : ∀ m ∈ cfg.beams, ∀ a ∈ cfg.augs m,
      ∀ k ∈ cfg.augGroups m a, (cfg.groupUsers m a k).Nonempty)
    {m : β} (hm : m ∈ cfg.beams) {a : α} (ha : a ∈ cfg.augs m)
    {k : κ} (hk : k ∈ cfg.augGroups m a) :
    ccHoActiveTripleLatency cfg link bh alloc m a k (hUsers m hm a ha k hk) ≤
      ccHoWorstCaseLatency cfg link bh alloc hActive hUsers := by
  rw [ccHoWorstCaseLatency]
  have hle := Finset.le_sup' (f := fun x ↦
    if hmem : x.1 ∈ cfg.beams ∧ x.2.1 ∈ cfg.augs x.1 ∧ x.2.2 ∈ cfg.augGroups x.1 x.2.1 then
      ccHoActiveTripleLatency cfg link bh alloc x.1 x.2.1 x.2.2
        (hUsers x.1 hmem.1 x.2.1 hmem.2.1 x.2.2 hmem.2.2) else 0)
    ((mem_activeGroupTriples_iff cfg (m, a, k)).mpr ⟨hm, ha, hk⟩)
  dsimp only at hle; split_ifs at hle with hmem'
  · exact hle
  · exact absurd ⟨hm, ha, hk⟩ hmem'

/-- Non-vacuity witness: a concrete 2-beam, 2-antenna-per-satellite (`N = 2`, compound dimension
`4`), 3-AUG, 4-group handover configuration jointly satisfying `IsAugAssignment`,
`IsRegularLinkConfig`, `IsRegularBackhaulConfig`, and `IsCcHoFeasible` with coherent combining
across both LEO satellites. -/
theorem exists_nontrivial_ccHoFeasible :
    ∃ (cfg : AugAssignment (Fin 2) (Fin 2) (Fin 4) (Fin 4))
      (link : LinkConfig (Fin 2) (Fin 2) (Fin 4) (Fin 4) 4)
      (bh : BackhaulConfig (Fin 4) (Fin 4)) (alloc : CcHoAllocation (Fin 2) (Fin 2) (Fin 4) 2),
      IsAugAssignment 2 cfg ∧ IsRegularLinkConfig cfg link ∧
      IsRegularBackhaulConfig cfg bh ∧ IsCcHoFeasible cfg link alloc := by
  let cfg : AugAssignment (Fin 2) (Fin 2) (Fin 4) (Fin 4) :=
    { beams := Finset.univ, beamGroups := fun m ↦ if m = 0 then {0, 1} else {2, 3},
      augs := fun m ↦ if m = 0 then {0} else Finset.univ,
      augGroups := fun m a ↦ if m = 0 then {0, 1} else if a = 0 then {2} else {3},
      groupUsers := fun _ _ k ↦ if k = 0 then {0, 1} else {k} }
  let e := EuclideanSpace.basisFun (Fin 2) ℂ
  let v₁ : Fin 4 → EuclideanSpace ℂ (Fin 2) := fun k ↦ if k.val % 2 = 0 then e 0 else e 1
  let v₂ : Fin 4 → EuclideanSpace ℂ (Fin 2) := fun k ↦ if k.val % 2 = 0 then e 1 else e 0
  let link : LinkConfig (Fin 2) (Fin 2) (Fin 4) (Fin 4) 4 :=
    { channel := fun _ _ k _ ↦ compoundVector (v₁ k) (v₂ k), iAgg := fun _ ↦ 1, phi := 1,
      totalBandwidth := 2, totalPower := 4, totalArea := 100, minRateReq := 2 }
  let bh : BackhaulConfig (Fin 4) (Fin 4) :=
    { fileSize := fun _ ↦ 10, cacheFraction := fun k ↦ if k = 0 then 1 else 1 / 2,
      userSlantDist := fun _ ↦ 600, gwSlantDist := 700, backhaulRate := 5, speedOfLight := 300 }
  let alloc : CcHoAllocation (Fin 2) (Fin 2) (Fin 4) 2 :=
    { precoder := fun _ _ k ↦ compoundVector (v₁ k) (v₂ k), bandwidth := fun _ _ ↦ 1 }
  have hAssign : IsAugAssignment 2 cfg := by
    refine ⟨by decide, Finset.univ_nonempty, ⟨0, Finset.mem_univ 0, ⟨0, by decide⟩⟩, ?_, ?_⟩
    · intro m _; fin_cases m
      · refine ⟨by ext k; simp [cfg], ?_, fun a ha ↦ ?_⟩
        · intro a₁ ha₁ a₂ ha₂ hne
          have h1 : a₁ = 0 := by simpa [cfg] using ha₁
          have h2 : a₂ = 0 := by simpa [cfg] using ha₂
          exact absurd (h1.trans h2.symm) hne
        · have ha0 : a = 0 := by simpa [cfg] using ha
          subst ha0; simp [cfg]
      · refine ⟨by ext k; fin_cases k <;> simp [cfg], ?_, fun a _ ↦ ?_⟩
        · intro a₁ _ a₂ _ hne; fin_cases a₁ <;> fin_cases a₂ <;>
            first | exact absurd rfl hne | (dsimp only [cfg]; decide)
        · fin_cases a <;> simp [cfg]
    · intro m _ a _ k _; fin_cases k <;> simp [cfg]
  have hRegLink : IsRegularLinkConfig cfg link := by
    refine ⟨fun _ _ ↦ by norm_num [link], by norm_num [link], by norm_num [link],
      by norm_num [link], by norm_num [link], by norm_num [link], by norm_num [link]⟩
  have hRegBh : IsRegularBackhaulConfig cfg bh := by
    refine ⟨fun _ _ _ _ _ _ ↦ by norm_num [bh], fun _ _ _ _ k _ ↦ ?_,
      fun _ _ _ _ _ _ _ _ ↦ by norm_num [bh], by norm_num [bh], by norm_num [bh],
      by norm_num [bh]⟩
    fin_cases k <;> simp [bh] <;> norm_num
  have he_orth := orthonormal_iff_ite.mp e.orthonormal
  have hv_self : ∀ k : Fin 4, ⟪compoundVector (v₁ k) (v₂ k), compoundVector (v₁ k) (v₂ k)⟫_ℂ = 2 :=
    fun k ↦ by
      rw [inner_compoundVector_eq]
      by_cases hk : k.val % 2 = 0 <;> simp [v₁, v₂, hk] <;> norm_num
  have hv_orth : ∀ k₁ k₂ : Fin 4, k₁.val % 2 ≠ k₂.val % 2 →
      ⟪compoundVector (v₁ k₁) (v₂ k₁), compoundVector (v₁ k₂) (v₂ k₂)⟫_ℂ = 0 := by
    intro k₁ k₂ hmod
    rw [inner_compoundVector_eq]
    by_cases h1 : k₁.val % 2 = 0 <;> by_cases h2 : k₂.val % 2 = 0
    · exact absurd (h1.trans h2.symm) hmod
    · simp [v₁, v₂, h1, h2, he_orth]
    · simp [v₁, v₂, h1, h2, he_orth]
    · omega
  have hAugMod : ∀ m a k k', k ∈ cfg.augGroups m a → k' ∈ cfg.augGroups m a → k' ≠ k →
      k.val % 2 ≠ k'.val % 2 := by dsimp only [cfg]; decide
  have hv1_norm : ∀ k : Fin 4, ‖v₁ k‖ ^ 2 = 1 := fun k ↦ by
    by_cases hk : k.val % 2 = 0 <;> simp [v₁, hk, e.orthonormal.1]
  have hv2_norm : ∀ k : Fin 4, ‖v₂ k‖ ^ 2 = 1 := fun k ↦ by
    by_cases hk : k.val % 2 = 0 <;> simp [v₂, hk, e.orthonormal.1]
  have hSat1 : ∀ k : Fin 4,
      ‖Matrix.toEuclideanLin (selectionMatrix1 2) (compoundVector (v₁ k) (v₂ k))‖ ^ 2 = 1 :=
    fun k ↦ by rw [norm_sq_selectionMatrix1_compoundVector, hv1_norm]
  have hSat2 : ∀ k : Fin 4,
      ‖Matrix.toEuclideanLin (selectionMatrix2 2) (compoundVector (v₁ k) (v₂ k))‖ ^ 2 = 1 :=
    fun k ↦ by rw [norm_sq_selectionMatrix2_compoundVector, hv2_norm]
  have hKtot : totalBeamGroupCount cfg = 4 := by
    rw [totalBeamGroupCount_def]; simp [cfg]
  have hFeas : IsCcHoFeasible cfg link alloc := by
    refine ⟨fun _ _ _ _ ↦ by norm_num [alloc], ?_, ?_, ?_, ?_⟩
    · intro m hm a ha k hk
      refine ⟨hAssign.2.2.2.2 m hm a ha k hk, ?_⟩
      have hsinr : ∀ u, userSinr (cfg.augGroups m a) k (link.channel m a k u)
          (alloc.precoder m a) (link.iAgg m) (alloc.bandwidth m a) = 4 := by
        intro u; rw [userSinr_def]
        have hintra : intraBeamInterferencePower (cfg.augGroups m a) k
            (link.channel m a k u) (alloc.precoder m a) = 0 := by
          rw [intraBeamInterferencePower_def]
          refine Finset.sum_eq_zero fun k' hk' ↦ ?_
          have horth := hv_orth k k'
            (hAugMod m a k k' hk (Finset.mem_of_mem_erase hk') (Finset.ne_of_mem_erase hk'))
          dsimp only [link, alloc]; rw [horth]; simp
        dsimp only [link, alloc]; rw [hv_self k, hintra]; norm_num
      have hmin : groupMinSinr (cfg.groupUsers m a k) (hAssign.2.2.2.2 m hm a ha k hk)
          (cfg.augGroups m a) k (link.channel m a k) (alloc.precoder m a)
          (link.iAgg m) (alloc.bandwidth m a) = 4 := by
        rw [groupMinSinr_def]
        have hfn : (fun u ↦ userSinr (cfg.augGroups m a) k (link.channel m a k u)
            (alloc.precoder m a) (link.iAgg m) (alloc.bandwidth m a)) = fun _ ↦ 4 := by
          ext u; exact hsinr u
        rw [hfn]; exact Finset.inf'_const _ _
      rw [groupEffectiveRate_def, hmin]
      have hlog : Real.logb 2 (1 + 4) ≥ 2 := by
        have h4 : (2 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (2 : ℕ)) := by
          rw [Real.logb_pow]; norm_num
        nth_rw 2 [h4]
        exact Real.logb_le_logb_of_le one_lt_two
          (by norm_num : (0 : ℝ) < (2 : ℝ) ^ (2 : ℕ))
          (by norm_num : (2 : ℝ) ^ (2 : ℕ) ≤ 1 + 4)
      dsimp only [link, alloc]; linarith
    · intro m _; fin_cases m
      · simp [alloc, cfg, hKtot, hSat1]; norm_num
      · simp [alloc, cfg, hKtot, hSat1]; norm_num
    · intro m _; fin_cases m
      · simp [alloc, cfg, hKtot, hSat2]; norm_num
      · simp [alloc, cfg, hKtot, hSat2]; norm_num
    · intro m _; fin_cases m <;> simp [alloc, cfg, link]
  exact ⟨cfg, link, bh, alloc, hAssign, hRegLink, hRegBh, hFeas⟩

end CentralizedCollaboration

end Papers.arxiv_2312_11127
