module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Subrata Dey, S Ghorai, Malay Banerjee,
   "Analytical detection of stationary and dynamic patterns in a prey-predator model with
   reproductive Allee effect in prey growth", arXiv:2302.02582v1,
   https://arxiv.org/abs/2302.02582, DOI: https://doi.org/10.1007/s00285-023-01957-x. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2302_02582/README.md.
-/

public import PaperLib.Analysis.Bifurcation.CrandallRabinowitz
public import PaperLib.Analysis.Bifurcation.ScalarNormalForm
public import Papers.arxiv_2302_02582.TemporalEquilibria

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Local Bifurcation Analysis of the Dimensionless Temporal Prey–Predator Model (§2.2.1–§2.2.2)

This module formalizes §2.2.1–§2.2.2 of Subrata Dey, S Ghorai, and Malay Banerjee, *Analytical
detection of stationary and dynamic patterns in a prey-predator model with reproductive Allee
effect in prey growth* (`arXiv:2302.02582v1`; §2.2.3 Hopf bifurcation lives in `TemporalHopf.lean`):
1. **§2.2.1 Saddle-node bifurcation (Theorem 1)**: double-root characterization of `axialPoly` at
   `σ = saddleNodeThreshold η = 4 η` and `u_s = 1 / 2`, exact Jacobian and left/right zero
   eigenvectors at `saddleNodeEquilibrium`, Sotomayor transversality conditions, canonical scalar
   turning-point unfolding via `Bifurcation.exists_saddleNode_supercritical`, and full planar
   equilibrium-branch merging and stability classification.
2. **§2.2.2 Transcritical bifurcation (Theorem 2)**: exact identity `transcriticalPreyCoord =
   α / (γ - 1)` and `saddleNodeThreshold η < transcriticalThreshold α γ η` for `2 α + 1 < γ`,
   Jacobian and nullvectors at `transcriticalEquilibrium`, fixed-point Sotomayor evaluations,
   unconditional Banach-space `Bifurcation.IsCrandallRabinowitzAt` and
   `Bifurcation.IsBifurcationPointAlong` along the moving axial branch `axialEquilibrium₂`, and
   `Bifurcation.exists_transcritical_branch` on the predator-nullcline reduction when `β` avoids the
   single quadratic degeneracy value.

Compiled-source discrepancies in §2.2.1–§2.2.2 of `arXiv:2302.02582v1` captured with exact
repairs and
witnesses:
1. In the proof of Theorem 1 (`main.tex`, lines 241–253), `(1/2) γ / (α + 1/2) - 1` in entry
   `(1, 1)` of `J(E_SN)` is simplified to `2 γ / (2 α + 1) - 1` instead of `γ / (2 α + 1) - 1`
   (`equilibriumJacobian_saddleNode`), leading to `[2(γ - α) - 1, 1]ᵀ` instead of the true left
   zero eigenvector `ψ = [γ - 2 α - 1, 1]ᵀ`, while the right zero eigenvector is printed as
   `φ = [0, 1]ᵀ` instead of `φ = [1, 0]ᵀ` (`saddleNode_nullvectors`). With `φ = [1, 0]ᵀ` and
   `ψ = [γ - 2 α - 1, 1]ᵀ`, `ψᵀ F_σ(E_SN; σ_SN) = (γ - 2 α - 1) / 8 > 0` and
   `ψᵀ D²F(E_SN; σ_SN)(φ, φ) = -4 η (γ - 2 α - 1) < 0` (`saddleNode_sotomayor_transversality`);
   plugging the printed pair reproduces `-4 β (-γ + 2 α + 1) / (2 α + 1)²`
   (`saddleNode_printed_quadratic_term`).
2. In the proof of Theorem 2 (`main.tex`, lines 281–285), `D F_σ` is evaluated at the fixed point
   `E_TC` instead of along the moving axial equilibrium curve `E₂(σ) = axialEquilibrium₂ σ η`,
   leading to `0` on line 281, while line 282 misprints `ψᵀ D²F(E_TC; σ_TC)(φ, φ)` as strictly
   positive; the true quadratic coefficient is
   `(2 γ u_TC / (α + u_TC)²) (α / ((α + u_TC) σ_TC u_TC (1 - 2 u_TC)) - β)`, which vanishes at
   positive rational parameters `α = 1/4, β = 3/4, γ = 2, η = 1`
   (`transcritical_fixedPoint_sotomayor`, `transcritical_quadratic_vanishes_counterexample`), while
   translating along `E₂(σ)` satisfies `Bifurcation.IsCrandallRabinowitzAt` unconditionally for all
   `β : ℝ` (`isCrandallRabinowitzAt_transcritical`).

## Main declarations

* Saddle-node bifurcation:
  `deriv_axialPoly`, `axialPoly_double_root_iff`, `exists_double_root_axialPoly_iff`,
  `isTemporalEquilibrium_saddleNode`, `equilibriumJacobian_saddleNode`, `saddleNode_nullvectors`,
  `saddleNode_sotomayor_transversality`, `saddleNode_printed_quadratic_term`,
  `exists_axial_saddleNode_supercritical`, `saddleNodeThreshold_lt_transcriticalThreshold`,
  `axialRoot₂_cmp_transcritical`, `saddleNode_dynamical_unfolding`.
* Transcritical bifurcation:
  `transcriticalPreyCoord_eq`, `isTemporalEquilibrium_transcritical`,
  `equilibriumJacobian_transcritical`, `transcritical_nullvectors`,
  `transcritical_fixedPoint_sotomayor`, `transcritical_quadratic_vanishes_counterexample`,
  `isCrandallRabinowitzAt_transcritical`, `isBifurcationPointAlong_transcritical`,
  `exists_transcritical_coexistence_branch`.
-/

public section

open Filter Matrix Metric Polynomial Set Topology
open scoped ContDiff

noncomputable section

namespace Papers.arxiv_2302_02582

/-! ### Private Smoothness & Second-Derivative Helpers -/

private lemma fderiv_fderiv_temporalField_eq_deriv {σ η α β γ u₀ v₀ : ℝ}
    (hden : 0 < α + u₀ + β * v₀) (v w : ℝ × ℝ) :
    HasDerivAt
      (fun s : ℝ ↦ ODE.prodMatrixCLM
        (equilibriumJacobian σ η α β γ (u₀ + s * v.1) (v₀ + s * v.2)) w)
      (fderiv ℝ (fderiv ℝ (temporalField σ η α β γ)) (u₀, v₀) v w) 0 := by
  have hc2 : ContDiffAt ℝ 2 (temporalField σ η α β γ) (u₀, v₀) :=
    (contDiffAt_temporalField hden.ne').of_le le_top
  let γLine : ℝ → ℝ × ℝ := fun s ↦ (u₀ + s * v.1, v₀ + s * v.2)
  have hg0 : γLine 0 = (u₀, v₀) := by ext <;> simp [γLine]
  have hline : HasDerivAt γLine v 0 :=
    ((((hasDerivAt_id (0 : ℝ)).mul_const v.1).const_add u₀).prodMk
      (((hasDerivAt_id (0 : ℝ)).mul_const v.2).const_add v₀)).congr_deriv (by ext <;> simp)
  have hdiff0 : DifferentiableAt ℝ (fderiv ℝ (temporalField σ η α β γ)) (γLine 0) :=
    hg0.symm ▸ (hc2.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hcomp : HasDerivAt (fun s : ℝ ↦ fderiv ℝ (temporalField σ η α β γ) (γLine s) w)
      (fderiv ℝ (fderiv ℝ (temporalField σ η α β γ)) (u₀, v₀) v w) 0 := by
    have hc := (((ContinuousLinearMap.apply ℝ (ℝ × ℝ) w).hasFDerivAt.comp (γLine 0)
      hdiff0.hasFDerivAt).comp_hasDerivAt 0 hline)
    rw [hg0] at hc; exact hc
  have hopen : IsOpen {z : ℝ × ℝ | 0 < α + z.1 + β * z.2} :=
    isOpen_lt continuous_const ((continuous_const.add continuous_fst).add
      (continuous_const.mul continuous_snd))
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [hline.continuousAt.eventually (hopen.mem_nhds (hg0.symm ▸ hden))] with s hs
  exact (congrArg (fun L ↦ L w)
    (hasFDerivAt_temporalField (σ := σ) (η := η) (γ := γ) hs.ne').fderiv).symm

private lemma contDiffAt_axialRoot₂ {σ η : ℝ} (hη : 0 < η) (h4 : 4 * η < σ) :
    ContDiffAt ℝ (⊤ : ℕ∞ω) (fun s ↦ axialRoot₂ s η) σ := by
  have hσ_pos : 0 < σ := by linarith
  have hdisc : 0 < σ ^ 2 - 4 * σ * η := by nlinarith
  have h2σ : 2 * σ ≠ 0 := by positivity
  have : ContDiffAt ℝ (⊤ : ℕ∞ω) (fun s ↦ (s - Real.sqrt (s ^ 2 - 4 * s * η)) / (2 * s)) σ := by
    fun_prop (disch := first | exact hdisc.ne' | exact h2σ)
  simpa only [axialRoot₂_def] using this

private lemma coker_transcritical_aux {S : Submodule ℝ (ℝ × ℝ)}
    (hS : S = LinearMap.ker (LinearMap.snd ℝ ℝ ℝ)) :
    IsClosed (S : Set (ℝ × ℝ)) ∧ Module.rank ℝ ((ℝ × ℝ) ⧸ S) = 1 ∧
      ∀ v : ℝ × ℝ, v.2 ≠ 0 → v ∉ S := by
  subst hS
  refine ⟨?_, ?_, fun _ hv ↦ hv⟩
  · change IsClosed (Prod.snd ⁻¹' ({0} : Set ℝ))
    exact isClosed_singleton.preimage continuous_snd
  · rw [(LinearMap.quotKerEquivOfSurjective (LinearMap.snd ℝ ℝ ℝ)
      fun r ↦ ⟨(0, r), rfl⟩).rank_eq]
    exact rank_eq_one (1 : ℝ) one_ne_zero fun r ↦ ⟨r, by simp⟩

/-! ### 1. Saddle-Node Bifurcation -/

/-- Derivative of `axialPoly σ η` with respect to `u`. -/
theorem deriv_axialPoly (σ η u : ℝ) : deriv (axialPoly σ η) u = σ * (1 - 2 * u) := by
  rw [axialPoly_def]
  exact (((((hasDerivAt_id u).const_mul σ).fun_mul
    ((hasDerivAt_id u).const_sub 1)).fun_sub (hasDerivAt_const u η)).congr_deriv
    (by dsimp only [id_eq]; ring)).deriv

/-- When `η ≠ 0`, `u_s` is a double root of `axialPoly σ η` if and only if
`σ = saddleNodeThreshold η` and `u_s = 1 / 2`. -/
theorem axialPoly_double_root_iff {σ η u_s : ℝ} (hη : η ≠ 0) :
    (axialPoly σ η u_s = 0 ∧ deriv (axialPoly σ η) u_s = 0) ↔
      σ = saddleNodeThreshold η ∧ u_s = 1 / 2 := by
  rw [deriv_axialPoly, axialPoly_apply, saddleNodeThreshold_apply]
  constructor
  · rintro ⟨hp, hd⟩
    have hσ0 : σ ≠ 0 := by rintro rfl; simp [hη] at hp
    have hu : u_s = 1 / 2 := by linarith [(mul_eq_zero.mp hd).resolve_left hσ0]
    subst hu; exact ⟨by linarith, rfl⟩
  · rintro ⟨rfl, rfl⟩; constructor <;> ring

/-- Existential double-root characterization for `axialPoly σ η` (`η ≠ 0`). -/
theorem exists_double_root_axialPoly_iff {σ η : ℝ} (hη : η ≠ 0) :
    (∃ u_s, axialPoly σ η u_s = 0 ∧ deriv (axialPoly σ η) u_s = 0) ↔
      σ = saddleNodeThreshold η := by
  simp_rw [axialPoly_double_root_iff hη]; exact ⟨fun ⟨_, h, _⟩ ↦ h, fun h ↦ ⟨1 / 2, h, rfl⟩⟩

/-- At `σ = saddleNodeThreshold η` (`0 < η`), `saddleNodeEquilibrium` is a temporal equilibrium. -/
theorem isTemporalEquilibrium_saddleNode {η α β γ : ℝ} (hη : 0 < η) :
    IsTemporalEquilibrium (saddleNodeThreshold η) η α β γ saddleNodeEquilibrium := by
  rw [saddleNodeEquilibrium_eq]
  exact (isTemporalEquilibrium_axial_iff_of_eq_four_mul hη (saddleNodeThreshold_apply η)
    (by norm_num)).mpr rfl

/-- Exact Jacobian at `saddleNodeEquilibrium = (1 / 2, 0)` and `σ = saddleNodeThreshold η`. -/
theorem equilibriumJacobian_saddleNode {η α β γ : ℝ} (hα : 2 * α + 1 ≠ 0) :
    equilibriumJacobian (saddleNodeThreshold η) η α β γ (1 / 2) 0 =
      !![0, -1 / (2 * α + 1); 0, γ / (2 * α + 1) - 1] := by
  have hax : axialPoly (saddleNodeThreshold η) η (1 / 2) = 0 := by
    rw [axialPoly_apply, saddleNodeThreshold_apply]; ring
  have hα' : α + 1 / 2 ≠ 0 := fun h0 ↦ hα (by linarith)
  rw [equilibriumJacobian_axial hax]
  ext i j; fin_cases i <;> fin_cases j
  · simp only [Fin.zero_eta, Matrix.of_apply, Matrix.cons_val_zero]; ring
  · simp only [Fin.zero_eta, Fin.mk_one, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]; field_simp [hα, hα']
  · simp
  · simp only [Fin.mk_one, Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
    field_simp [hα, hα']

/-- Right and left zero eigenvectors of `J(E_SN)`, together with non-vanishing on the printed
vectors `[0, 1]ᵀ` and `[2(γ - α) - 1, 1]ᵀ`. -/
theorem saddleNode_nullvectors {η α β γ : ℝ} (hα : 2 * α + 1 ≠ 0) :
    let J := equilibriumJacobian (saddleNodeThreshold η) η α β γ (1 / 2) 0
    J *ᵥ ![1, 0] = 0 ∧ Jᵀ *ᵥ ![γ - 2 * α - 1, 1] = 0 ∧ J *ᵥ ![0, 1] ≠ 0 ∧
      (γ ≠ 0 → Jᵀ *ᵥ ![2 * (γ - α) - 1, 1] ≠ 0) := by
  intro J; dsimp only [J]; rw [equilibriumJacobian_saddleNode hα]
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct]
  · ext i; fin_cases i
    · simp [Matrix.mulVec, dotProduct]
    · simp only [Fin.mk_one, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.transpose_apply,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply, Fin.isValue]
      field_simp [hα]; ring
  · intro h0
    have h1 := congrFun h0 0
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Pi.zero_apply, mul_zero, mul_one, zero_add] at h1
    exact div_ne_zero (by norm_num) hα h1
  · intro hγ h0
    have h1 := congrFun h0 1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.transpose_apply,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply, mul_one,
      Fin.isValue] at h1
    have hmul : ((-1 / (2 * α + 1)) * (2 * (γ - α) - 1) + (γ / (2 * α + 1) - 1)) * (2 * α + 1) =
        0 := by rw [h1, zero_mul]
    have hγ0 : -γ = 0 := by field_simp [hα] at hmul; linarith
    exact hγ (neg_eq_zero.mp hγ0)

/-- Exact Sotomayor transversality conditions at `(saddleNodeEquilibrium, saddleNodeThreshold η)`
with the true right nullvector `φ = (1, 0)` and left nullvector `ψ = [γ - 2 α - 1, 1]ᵀ`. -/
theorem saddleNode_sotomayor_transversality {η α β γ : ℝ} (hα : 0 < α) (hη : 0 < η)
    (hγ : 2 * α + 1 < γ) :
    let ψ : Fin 2 → ℝ := ![γ - 2 * α - 1, 1]
    let dFσ := deriv (fun σ ↦ temporalField σ η α β γ saddleNodeEquilibrium) (saddleNodeThreshold η)
    let d2F := fderiv ℝ (fderiv ℝ (temporalField (saddleNodeThreshold η) η α β γ))
      saddleNodeEquilibrium (1, 0) (1, 0)
    ψ ⬝ᵥ ![dFσ.1, dFσ.2] = (γ - 2 * α - 1) / 8 ∧ 0 < ψ ⬝ᵥ ![dFσ.1, dFσ.2] ∧
      ψ ⬝ᵥ ![d2F.1, d2F.2] = -4 * η * (γ - 2 * α - 1) ∧ ψ ⬝ᵥ ![d2F.1, d2F.2] < 0 := by
  intro ψ dFσ d2F
  have hdσ : dFσ = (1 / 8, 0) := by
    dsimp [dFσ]
    have h1 : HasDerivAt (fun σ ↦ reactionF₁ σ η α β (1 / 2) 0) (1 / 8)
        (saddleNodeThreshold η) := by
      have hlin := (((hasDerivAt_id (saddleNodeThreshold η)).mul_const
        ((1 / 2 : ℝ) ^ 2 * (1 - 1 / 2))).fun_sub (hasDerivAt_const _ (η * (1 / 2)))).fun_sub
        (hasDerivAt_const _ (0 : ℝ))
      refine (hlin.congr_of_eventuallyEq (f₁ := fun σ ↦ reactionF₁ σ η α β (1 / 2) 0)
        (Eventually.of_forall fun σ ↦ ?_)).congr_deriv (by ring)
      simp only [reactionF₁_apply, id_eq]; ring
    have h2 : HasDerivAt (fun _ : ℝ ↦ reactionF₂ α β γ (1 / 2) 0) 0 (saddleNodeThreshold η) :=
      hasDerivAt_const _ _
    rw [saddleNodeEquilibrium_eq, show (fun σ ↦ temporalField σ η α β γ (1 / 2, 0)) =
      fun σ ↦ (reactionF₁ σ η α β (1 / 2) 0, reactionF₂ α β γ (1 / 2) 0) by
        ext σ <;> simp [temporalField_apply]]
    exact (h1.prodMk h2).deriv
  have hd2 : d2F = (-4 * η, 0) := by
    dsimp [d2F]; rw [saddleNodeEquilibrium_eq]
    have h1 := fderiv_fderiv_temporalField_eq_deriv (σ := saddleNodeThreshold η) (η := η)
      (α := α) (β := β) (γ := γ) (u₀ := 1 / 2) (v₀ := 0) (by linarith) (1, 0) (1, 0)
    have hp : HasDerivAt (fun s : ℝ ↦ (4 * η) * (1 / 2 + s) * (2 - 3 * (1 / 2 + s)) - η)
        (-4 * η) 0 := by
      have hs1 : HasDerivAt (fun s : ℝ ↦ (4 * η) * (1 / 2 + s)) (4 * η) 0 :=
        (((hasDerivAt_id (0 : ℝ)).const_add (1 / 2)).const_mul (4 * η)).congr_deriv (by ring)
      have hs2 : HasDerivAt (fun s : ℝ ↦ 2 - 3 * (1 / 2 + s)) (-3) 0 :=
        ((((hasDerivAt_id (0 : ℝ)).const_add (1 / 2)).const_mul 3).const_sub 2).congr_deriv
          (by ring)
      exact ((hs1.fun_mul hs2).fun_sub (hasDerivAt_const 0 η)).congr_deriv (by ring)
    have h2 : HasDerivAt (fun s : ℝ ↦ ((saddleNodeThreshold η) * (1 / 2 + s) *
        (2 - 3 * (1 / 2 + s)) - η, (0 : ℝ))) (-4 * η, 0) 0 := by
      rw [saddleNodeThreshold_apply]; exact hp.prodMk (hasDerivAt_const 0 0)
    refine h1.unique (h2.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_))
    ext <;> simp [ODE.prodMatrixCLM_apply, equilibriumJacobian_def]
  have h1 : ψ ⬝ᵥ ![dFσ.1, dFσ.2] = (γ - 2 * α - 1) / 8 := by rw [hdσ]; simp [ψ, dotProduct]; ring
  have h2 : ψ ⬝ᵥ ![d2F.1, d2F.2] = -4 * η * (γ - 2 * α - 1) := by
    rw [hd2]; simp [ψ, dotProduct]; ring
  exact ⟨h1, by rw [h1]; linarith, h2, by rw [h2]; nlinarith⟩

/-- Evaluating `D²F(E_SN; σ_SN)` on the printed pair `φ_printed = (0, 1)` and
`ψ_printed = [2(γ - α) - 1, 1]ᵀ` reproduces `-4 β (-γ + 2 α + 1) / (2 α + 1)²`. -/
theorem saddleNode_printed_quadratic_term {η α β γ : ℝ} (hα : 0 < α) :
    let ψ : Fin 2 → ℝ := ![2 * (γ - α) - 1, 1]
    let d2F := fderiv ℝ (fderiv ℝ (temporalField (saddleNodeThreshold η) η α β γ))
      saddleNodeEquilibrium (0, 1) (0, 1)
    ψ ⬝ᵥ ![d2F.1, d2F.2] = -4 * β * (-γ + 2 * α + 1) / (2 * α + 1) ^ 2 := by
  intro ψ d2F
  have hden0 : 0 < α + 1 / 2 := by linarith
  have h2α : 2 * α + 1 ≠ 0 := by linarith
  have h1 := fderiv_fderiv_temporalField_eq_deriv (σ := saddleNodeThreshold η) (η := η)
    (α := α) (β := β) (γ := γ) (u₀ := 1 / 2) (v₀ := 0) (by linarith) (0, 1) (0, 1)
  let g₁ : ℝ → ℝ := fun s ↦ -((1 / 2) * (α + 1 / 2) * ((α + 1 / 2 + β * s) ^ 2)⁻¹)
  let g₂ : ℝ → ℝ := fun s ↦ γ * (1 / 2) * (α + 1 / 2 + β * s)⁻¹ -
    γ * (1 / 2) * s * β * ((α + 1 / 2 + β * s) ^ 2)⁻¹ - 1
  have hD : HasDerivAt (fun s : ℝ ↦ α + 1 / 2 + β * s) β 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul β).const_add (α + 1 / 2)
  have hD2 : HasDerivAt (fun s : ℝ ↦ (α + 1 / 2 + β * s) ^ 2) (2 * (α + 1 / 2) * β) 0 :=
    (hD.fun_pow 2).congr_deriv (by push_cast; ring)
  have hg1 : HasDerivAt g₁ (4 * β / (2 * α + 1) ^ 2) 0 :=
    (((hD2.inv (by simpa using (sq_pos_of_pos hden0).ne')).const_mul
      ((1 / 2) * (α + 1 / 2))).fun_neg).congr_deriv (by field_simp [hden0.ne', h2α]; ring)
  have hg2 : HasDerivAt g₂ (-4 * γ * β / (2 * α + 1) ^ 2) 0 := by
    have p1 := (hD.inv (by simpa using hden0.ne')).const_mul (γ * (1 / 2))
    have p2 := (((hasDerivAt_id (0 : ℝ)).const_mul (γ * (1 / 2))).mul_const β).fun_mul
      (hD2.inv (by simpa using (sq_pos_of_pos hden0).ne'))
    refine ((p1.fun_sub p2).fun_sub (hasDerivAt_const 0 1)).congr_deriv ?_
    simp; field_simp [hden0.ne', h2α]; ring
  have hd2 : d2F = (4 * β / (2 * α + 1) ^ 2, -4 * γ * β / (2 * α + 1) ^ 2) := by
    dsimp [d2F]; rw [saddleNodeEquilibrium_eq]
    refine h1.unique ((hg1.prodMk hg2).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_))
    ext <;> simp [g₁, g₂, ODE.prodMatrixCLM_apply, equilibriumJacobian_def, div_eq_mul_inv]
  rw [hd2]; simp only [ψ, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Fin.isValue]
  field_simp [h2α]; ring

/-- Canonical supercritical turning-point unfolding of the axial equilibrium equation
`reactionF₁ σ η α β u 0 = 0` at `(saddleNodeThreshold η, 1 / 2)`. -/
theorem exists_axial_saddleNode_supercritical {η α β : ℝ} (hη : 0 < η) :
    let f : ℝ × ℝ → ℝ := fun p ↦ reactionF₁ p.1 η α β p.2 0
    ∃ ε > (0 : ℝ), ∃ δ > (0 : ℝ),
      ∃ σCurve : ℝ → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) σCurve (Ioo (1 / 2 - ε) (1 / 2 + ε)) ∧
        σCurve (1 / 2) = saddleNodeThreshold η ∧ deriv σCurve (1 / 2) = 0 ∧
        0 < deriv (deriv σCurve) (1 / 2) ∧
        (∀ u ∈ Ioo (1 / 2 - ε) (1 / 2 + ε), u ≠ 1 / 2 → saddleNodeThreshold η < σCurve u) ∧
        (∀ σ ∈ Ioo (saddleNodeThreshold η - δ) (saddleNodeThreshold η),
          ∀ u ∈ Ioo (1 / 2 - ε) (1 / 2 + ε), f (σ, u) ≠ 0) ∧
        {u ∈ Ioo (1 / 2 - ε) (1 / 2 + ε) | f (saddleNodeThreshold η, u) = 0} = {1 / 2} ∧
        (∃ δ₀ ∈ Ioo 0 δ, ∀ σ ∈ Ioo (saddleNodeThreshold η) (saddleNodeThreshold η + δ₀),
          ∃ u₁ ∈ Ioo (1 / 2 - ε) (1 / 2), ∃ u₂ ∈ Ioo (1 / 2) (1 / 2 + ε),
            {u ∈ Ioo (1 / 2 - ε) (1 / 2 + ε) | f (σ, u) = 0} = {u₁, u₂}) ∧
        (∀ u₁ ∈ Ioo (1 / 2 - ε) (1 / 2), ∀ u₂ ∈ Ioo (1 / 2) (1 / 2 + ε),
          deriv (fun y ↦ f (σCurve u₁, y)) u₁ * deriv (fun y ↦ f (σCurve u₂, y)) u₂ < 0) := by
  intro f
  have hf_eq : f = fun p : ℝ × ℝ ↦ p.1 * p.2 ^ 2 * (1 - p.2) - η * p.2 := by
    ext p; simp [f, reactionF₁_apply]
  have hf_smooth : ContDiffOn ℝ (⊤ : ℕ∞) f univ := by
    rw [hf_eq]; exact (by fun_prop : ContDiff ℝ (⊤ : ℕ∞ω) _).contDiffOn.of_le le_top
  have hf0 : f (saddleNodeThreshold η, 1 / 2) = 0 := by
    rw [hf_eq, saddleNodeThreshold_apply]; ring
  have hdu : ∀ u, HasDerivAt (fun x ↦ f (saddleNodeThreshold η, x))
      ((4 * η) * u * (2 - 3 * u) - η) u := fun u ↦ by
    rw [hf_eq, saddleNodeThreshold_apply]
    refine ((((hasDerivAt_pow 2 u).const_mul (4 * η)).fun_mul
      ((hasDerivAt_id u).const_sub 1)).fun_sub ((hasDerivAt_id u).const_mul η)).congr_deriv ?_
    dsimp only [id_eq]; ring
  have hx0 : deriv (fun x ↦ f (saddleNodeThreshold η, x)) (1 / 2) = 0 := by
    rw [(hdu (1 / 2)).deriv]; ring
  have hxx : deriv (deriv (fun x ↦ f (saddleNodeThreshold η, x))) (1 / 2) = -4 * η := by
    rw [funext fun u ↦ (hdu u).deriv]
    have hd2 : HasDerivAt (fun u : ℝ ↦ (4 * η) * u * (2 - 3 * u) - η) (-4 * η) (1 / 2) := by
      refine (((((hasDerivAt_id (1 / 2 : ℝ)).const_mul (4 * η)).fun_mul
        (((hasDerivAt_id (1 / 2 : ℝ)).const_mul 3).const_sub 2))).fun_sub
        (hasDerivAt_const _ η)).congr_deriv ?_
      dsimp only [id_eq]; ring
    exact hd2.deriv
  have hdμ : deriv (fun σ ↦ f (σ, 1 / 2)) (saddleNodeThreshold η) = 1 / 8 := by
    rw [hf_eq]
    have hd : HasDerivAt (fun σ : ℝ ↦ σ * (1 / 2) ^ 2 * (1 - 1 / 2) - η * (1 / 2)) (1 / 8)
        (saddleNodeThreshold η) :=
      (((hasDerivAt_id (saddleNodeThreshold η)).mul_const ((1 / 2 : ℝ) ^ 2 * (1 - 1 / 2))).fun_sub
        (hasDerivAt_const _ (η * (1 / 2)))).congr_of_eventuallyEq
        (Eventually.of_forall fun σ ↦ by simp only [id_eq]; ring) |>.congr_deriv (by ring)
    exact hd.deriv
  obtain ⟨ε, hε, δ, hδ, -, σCurve, hσC, hσC0, hd1, hd2, hgt, hno, huniq, htwo, hstab⟩ :=
    Bifurcation.exists_saddleNode_supercritical (k := ⊤) isOpen_univ (mem_univ _) (by simp)
      hf_smooth hf0 hx0 (by rw [hdμ]; norm_num) (by rw [hxx, hdμ]; linarith)
  exact ⟨ε, hε, δ, hδ, σCurve, hσC, hσC0, hd1, hd2, hgt, hno, huniq, htwo, hstab⟩

/-- Threshold ordering `saddleNodeThreshold η < transcriticalThreshold α γ η` for `2 α + 1 < γ`. -/
theorem saddleNodeThreshold_lt_transcriticalThreshold {α γ η : ℝ} (hα : 0 < α) (hη : 0 < η)
    (hγ : 2 * α + 1 < γ) :
    transcriticalThreshold α γ η - saddleNodeThreshold η =
      η * (γ - 2 * α - 1) ^ 2 / (α * (γ - α - 1)) ∧
      saddleNodeThreshold η < transcriticalThreshold α γ η := by
  have hga : 0 < γ - α - 1 := by linarith
  have hden : 0 < α * (γ - α - 1) := mul_pos hα hga
  have hdiff : transcriticalThreshold α γ η - saddleNodeThreshold η =
      η * (γ - 2 * α - 1) ^ 2 / (α * (γ - α - 1)) := by
    rw [transcriticalThreshold_apply, saddleNodeThreshold_apply]
    field_simp [hα.ne', hga.ne']; ring
  exact ⟨hdiff, sub_pos.mp (hdiff ▸ div_pos (mul_pos hη (sq_pos_of_pos (by linarith))) hden)⟩

/-- Exact comparison between `axialRoot₂ σ η` and `α / (γ - 1)` above the fold threshold. -/
theorem axialRoot₂_cmp_transcritical {σ η α γ : ℝ} (hα : 0 < α) (hη : 0 < η)
    (hγ : 2 * α + 1 < γ) (hσ : saddleNodeThreshold η < σ) :
    (σ < transcriticalThreshold α γ η ↔ α / (γ - 1) < axialRoot₂ σ η) ∧
      (transcriticalThreshold α γ η < σ ↔ axialRoot₂ σ η < α / (γ - 1)) := by
  rw [saddleNodeThreshold_apply] at hσ
  have hσ_pos : 0 < σ := by linarith
  have hγ1 : 0 < γ - 1 := by linarith
  have hga : 0 < γ - α - 1 := by linarith
  have hden : 0 < α * (γ - α - 1) := mul_pos hα hga
  have hu_half : α / (γ - 1) < 1 / 2 := (div_lt_div_iff₀ hγ1 (by norm_num)).mpr (by linarith)
  obtain ⟨_, hu2_half, hu1_half, _, _, _⟩ := axialRoots_bounds_and_vieta hσ_pos hη hσ
  have hu_lt_u1 : α / (γ - 1) < axialRoot₁ σ η := hu_half.trans hu1_half
  have hpoly_eq : axialPoly σ η (α / (γ - 1)) =
      α * (γ - α - 1) / (γ - 1) ^ 2 * (σ - transcriticalThreshold α γ η) := by
    rw [axialPoly_apply, transcriticalThreshold_apply]
    field_simp [hγ1.ne', hα.ne', hga.ne']; ring
  have hc_pos : 0 < α * (γ - α - 1) / (γ - 1) ^ 2 := div_pos hden (sq_pos_of_pos hγ1)
  refine ⟨?_, ?_⟩
  · constructor
    · intro hlt
      have hneg : axialPoly σ η (α / (γ - 1)) < 0 := by
        rw [hpoly_eq]; exact mul_neg_of_pos_of_neg hc_pos (sub_neg.mpr hlt)
      rw [axialPoly_eq_mul_roots hσ_pos hσ.le] at hneg
      have hprod : 0 < (α / (γ - 1) - axialRoot₁ σ η) * (α / (γ - 1) - axialRoot₂ σ η) := by
        nlinarith
      rcases mul_pos_iff.mp hprod with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith
    · intro hgt
      have hneg : axialPoly σ η (α / (γ - 1)) < 0 := by
        rw [axialPoly_eq_mul_roots hσ_pos hσ.le]
        have := mul_pos_of_neg_of_neg (sub_neg.mpr hu_lt_u1) (sub_neg.mpr hgt); nlinarith
      rw [hpoly_eq] at hneg
      by_contra hge; push Not at hge; nlinarith [mul_nonneg hc_pos.le (sub_nonneg.mpr hge)]
  · rw [← sub_pos (a := σ), ← mul_pos_iff_of_pos_left hc_pos, ← hpoly_eq,
      axialPoly_pos_iff_of_gt_four_mul hσ_pos hσ]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hu_lt_u1⟩⟩

/-- Complete planar saddle-node dynamical unfolding for `2 α + 1 < γ`: disappearance of positive
equilibria for `σ < σ_SN`, uniqueness at `σ_SN`, right-hand convergence of `E₁(σ), E₂(σ)` to `E_SN`,
global saddle instability of `E₁(σ)`, and unstable-source/saddle instability of `E₂(σ)`. -/
theorem saddleNode_dynamical_unfolding {η α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hη : 0 < η)
    (hγ : 2 * α + 1 < γ) :
    (∀ σ ∈ Ioo 0 (saddleNodeThreshold η), ∀ E,
      IsTemporalEquilibrium σ η α β γ E ↔ E = trivialEquilibrium) ∧
    (∀ E, (IsTemporalEquilibrium (saddleNodeThreshold η) η α β γ E ∧ E ≠ trivialEquilibrium) ↔
      E = saddleNodeEquilibrium) ∧
    Tendsto (fun σ ↦ axialEquilibrium₁ σ η) (𝓝[≥] (saddleNodeThreshold η))
      (𝓝 saddleNodeEquilibrium) ∧
    Tendsto (fun σ ↦ axialEquilibrium₂ σ η) (𝓝[≥] (saddleNodeThreshold η))
      (𝓝 saddleNodeEquilibrium) ∧
    (∀ σ > saddleNodeThreshold η,
      ¬ ODE.IsLyapunovStable (temporalField σ η α β γ) (axialEquilibrium₁ σ η)) ∧
    (∀ σ ∈ Ioo (saddleNodeThreshold η) (transcriticalThreshold α γ η),
      ¬ ODE.IsLyapunovStable (temporalField σ η α β γ) (axialEquilibrium₂ σ η)) ∧
    (∀ σ > transcriticalThreshold α γ η,
      ¬ ODE.IsLyapunovStable (temporalField σ η α β γ) (axialEquilibrium₂ σ η)) := by
  have hγ1 : 1 < γ := by linarith
  have hu_tc_half : α / (γ - 1) < 1 / 2 :=
    (div_lt_div_iff₀ (by linarith) (by norm_num)).mpr (by linarith)
  refine ⟨fun σ hσ E ↦ isTemporalEquilibrium_iff_eq_trivial_of_lt_four_mul hα hβ hσ.1
    (by simpa using hσ.2) E, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro E; constructor
    · rintro ⟨hE, hne⟩
      have hv0 : E.2 = 0 := by
        by_contra hv_ne
        have hv_pos : 0 < E.2 := lt_of_le_of_ne ((isTemporalEquilibrium_iff _ _ _ _ _ _).mp hE).2.1
          (Ne.symm hv_ne)
        have hu_pos : 0 < E.1 := by
          rcases ((isTemporalEquilibrium_iff _ _ _ _ _ _).mp hE).1.eq_or_lt with h0 | hp
          · exfalso
            have hF2 : reactionF₂ α β γ E.1 E.2 = 0 := by
              simpa using congrArg Prod.snd ((isTemporalEquilibrium_iff _ _ _ _ _ _).mp hE).2.2
            rw [← h0] at hF2; simp [reactionF₂_apply, hv_ne] at hF2
          · exact hp
        exact not_isInteriorEquilibrium_of_le_four_mul hα hβ
          (by rw [saddleNodeThreshold_apply]; positivity) (saddleNodeThreshold_apply η).le E
          ((isInteriorEquilibrium_iff _ _ _ _ _ _).mpr
            ⟨hu_pos, hv_pos, ((isTemporalEquilibrium_iff _ _ _ _ _ _).mp hE).2.2⟩)
      have hu_pos : 0 < E.1 := lt_of_le_of_ne ((isTemporalEquilibrium_iff _ _ _ _ _ _).mp hE).1
        fun h0 ↦ hne (by rw [trivialEquilibrium_eq]; exact Prod.ext h0.symm hv0)
      have hpair : (E.1, (0 : ℝ)) = E := Prod.ext rfl hv0.symm
      have hu_eq := (isTemporalEquilibrium_axial_iff_of_eq_four_mul (α := α) (β := β) (γ := γ)
        hη (saddleNodeThreshold_apply η) hu_pos).mp (hpair.symm ▸ hE)
      rw [saddleNodeEquilibrium_eq]; exact Prod.ext hu_eq hv0
    · rintro rfl; refine ⟨isTemporalEquilibrium_saddleNode hη, ?_⟩
      rw [saddleNodeEquilibrium_eq, trivialEquilibrium_eq]; simp
  · have hc : ContinuousAt (fun σ ↦ axialEquilibrium₁ σ η) (saddleNodeThreshold η) := by
      have hne : 2 * saddleNodeThreshold η ≠ 0 := by rw [saddleNodeThreshold_apply]; positivity
      have : ContinuousAt (fun σ ↦ ((σ + Real.sqrt (σ ^ 2 - 4 * σ * η)) / (2 * σ), (0 : ℝ)))
          (saddleNodeThreshold η) := by fun_prop (disch := exact hne)
      simpa only [axialEquilibrium₁_eq, axialRoot₁_def] using this
    rw [show saddleNodeEquilibrium = axialEquilibrium₁ (saddleNodeThreshold η) η by
      rw [saddleNodeEquilibrium_eq, axialEquilibrium₁_eq,
        axialRoot₁_eq_half_of_eq_four_mul hη.ne' (saddleNodeThreshold_apply η)]]
    exact hc.continuousWithinAt
  · have hc : ContinuousAt (fun σ ↦ axialEquilibrium₂ σ η) (saddleNodeThreshold η) := by
      have hne : 2 * saddleNodeThreshold η ≠ 0 := by rw [saddleNodeThreshold_apply]; positivity
      have : ContinuousAt (fun σ ↦ ((σ - Real.sqrt (σ ^ 2 - 4 * σ * η)) / (2 * σ), (0 : ℝ)))
          (saddleNodeThreshold η) := by fun_prop (disch := exact hne)
      simpa only [axialEquilibrium₂_eq, axialRoot₂_def] using this
    rw [show saddleNodeEquilibrium = axialEquilibrium₂ (saddleNodeThreshold η) η by
      rw [saddleNodeEquilibrium_eq, axialEquilibrium₂_eq,
        axialRoot₂_eq_half_of_eq_four_mul hη.ne' (saddleNodeThreshold_apply η)]]
    exact hc.continuousWithinAt
  · intro σ hσ
    rw [saddleNodeThreshold_apply] at hσ
    have hσ_pos : 0 < σ := by linarith
    obtain ⟨_, _, hu1_half, _, _, _⟩ := axialRoots_bounds_and_vieta hσ_pos hη hσ
    rw [axialEquilibrium₁_eq]
    exact not_isLyapunovStable_axial_saddle hα hσ_pos hγ1 (by linarith)
      ((axialPoly_eq_zero_iff_of_gt_four_mul hσ_pos hσ _).mpr (Or.inl rfl))
      (Or.inl (max_lt (hu_tc_half.trans hu1_half) hu1_half))
  · intro σ hσ
    have h4 : 4 * η < σ := by simpa using hσ.1
    have hσ_pos : 0 < σ := by linarith
    obtain ⟨_, hu2_half, _, _, _, _⟩ := axialRoots_bounds_and_vieta hσ_pos hη h4
    have hu2_gt := (axialRoot₂_cmp_transcritical hα hη hγ hσ.1).1.mp hσ.2
    rw [axialEquilibrium₂_eq]
    exact not_isLyapunovStable_axial_source hα hσ_pos hγ1
      ((axialPoly_eq_zero_iff_of_gt_four_mul hσ_pos h4 _).mpr (Or.inr rfl)) hu2_gt hu2_half
  · intro σ hσ
    have hsn_lt := (saddleNodeThreshold_lt_transcriticalThreshold hα hη hγ).2.trans hσ
    have h4 : 4 * η < σ := by simpa using hsn_lt
    have hσ_pos : 0 < σ := by linarith
    obtain ⟨hu2_pos, hu2_half, _, _, _, _⟩ := axialRoots_bounds_and_vieta hσ_pos hη h4
    have hu2_lt := (axialRoot₂_cmp_transcritical hα hη hγ hsn_lt).2.mp hσ
    rw [axialEquilibrium₂_eq]
    exact not_isLyapunovStable_axial_saddle hα hσ_pos hγ1 hu2_pos
      ((axialPoly_eq_zero_iff_of_gt_four_mul hσ_pos h4 _).mpr (Or.inr rfl))
      (Or.inr (lt_min hu2_lt hu2_half))

/-! ### 2. Transcritical Bifurcation -/

/-- Exact rational formula `transcriticalPreyCoord α γ η = α / (γ - 1)` for `2 α + 1 < γ`. -/
theorem transcriticalPreyCoord_eq {α γ η : ℝ} (hα : 0 < α) (hη : 0 < η) (hγ : 2 * α + 1 < γ) :
    transcriticalPreyCoord α γ η = α / (γ - 1) ∧
      0 < transcriticalPreyCoord α γ η ∧ transcriticalPreyCoord α γ η < 1 / 2 := by
  have hγ1 : 0 < γ - 1 := by linarith
  have hga : 0 < γ - α - 1 := by linarith
  have hden : 0 < α * (γ - α - 1) := mul_pos hα hga
  set σ₀ := transcriticalThreshold α γ η
  have hrad_pos : 0 ≤ η * (γ - 1) * (γ - 2 * α - 1) / (α * (γ - α - 1)) :=
    div_nonneg (mul_nonneg (mul_nonneg hη.le hγ1.le) (by linarith)) hden.le
  have hsq : σ₀ ^ 2 - 4 * σ₀ * η =
      (η * (γ - 1) * (γ - 2 * α - 1) / (α * (γ - α - 1))) ^ 2 := by
    dsimp [σ₀]; rw [transcriticalThreshold_apply]; field_simp [hα.ne', hga.ne']; ring
  have heq : transcriticalPreyCoord α γ η = α / (γ - 1) := by
    rw [transcriticalPreyCoord_def, axialRoot₂_def]
    change (σ₀ - Real.sqrt (σ₀ ^ 2 - 4 * σ₀ * η)) / (2 * σ₀) = α / (γ - 1)
    rw [hsq, Real.sqrt_sq hrad_pos]
    dsimp [σ₀]; rw [transcriticalThreshold_apply]
    field_simp [hη.ne', hγ1.ne', hα.ne', hga.ne']; ring
  exact ⟨heq, heq ▸ div_pos hα hγ1,
    heq ▸ (div_lt_div_iff₀ hγ1 (by norm_num)).mpr (by linarith)⟩

/-- At `σ = transcriticalThreshold α γ η` (`0 < α`, `0 < η`, `2 α + 1 < γ`),
`transcriticalEquilibrium α γ η` is a nonnegative temporal equilibrium. -/
theorem isTemporalEquilibrium_transcritical {α β γ η : ℝ} (hα : 0 < α) (hη : 0 < η)
    (hγ : 2 * α + 1 < γ) :
    IsTemporalEquilibrium (transcriticalThreshold α γ η) η α β γ
      (transcriticalEquilibrium α γ η) := by
  have hlt := (saddleNodeThreshold_lt_transcriticalThreshold hα hη hγ).2
  rw [saddleNodeThreshold_apply] at hlt
  rw [transcriticalEquilibrium_eq, transcriticalPreyCoord_def, ← axialEquilibrium₂_eq]
  exact isTemporalEquilibrium_axialEquilibrium₂ (by linarith) hη hlt.le

/-- Exact Jacobian at `transcriticalEquilibrium` for `σ = transcriticalThreshold α γ η`. -/
theorem equilibriumJacobian_transcritical {α β γ η : ℝ} (hα : 0 < α) (hη : 0 < η)
    (hγ : 2 * α + 1 < γ) :
    let σ_TC := transcriticalThreshold α γ η
    let u_TC := transcriticalPreyCoord α γ η
    equilibriumJacobian σ_TC η α β γ u_TC 0 =
      !![σ_TC * (2 * u_TC - 3 * u_TC ^ 2) - η, -u_TC / (α + u_TC); 0, 0] ∧
      σ_TC * (2 * u_TC - 3 * u_TC ^ 2) - η = σ_TC * u_TC * (1 - 2 * u_TC) ∧
      0 < σ_TC * u_TC * (1 - 2 * u_TC) := by
  intro σ_TC u_TC
  have hlt := (saddleNodeThreshold_lt_transcriticalThreshold hα hη hγ).2
  rw [saddleNodeThreshold_apply] at hlt
  have hσ_pos : 0 < σ_TC := by dsimp [σ_TC]; linarith
  have hax : axialPoly σ_TC η u_TC = 0 := by
    dsimp [u_TC]; rw [transcriticalPreyCoord_def]
    exact (axialPoly_eq_zero_iff_of_gt_four_mul hσ_pos hlt _).mpr (Or.inr rfl)
  obtain ⟨hu_eq, hu_pos, hu_half⟩ := transcriticalPreyCoord_eq hα hη hγ
  have hγ1 : 0 < γ - 1 := by linarith
  have hden : α + u_TC ≠ 0 := by dsimp [u_TC]; linarith
  have h11 : γ * u_TC / (α + u_TC) - 1 = 0 := by
    dsimp [u_TC]; rw [hu_eq]; field_simp [hγ1.ne', show α * (γ - 1) + α ≠ 0 by nlinarith]; ring
  have h00 : σ_TC * (2 * u_TC - 3 * u_TC ^ 2) - η = σ_TC * u_TC * (1 - 2 * u_TC) := by
    rw [axialPoly_apply] at hax; linarith
  refine ⟨?_, h00, mul_pos (mul_pos hσ_pos hu_pos) (by linarith)⟩
  rw [equilibriumJacobian_axial hax]
  ext i j; fin_cases i <;> fin_cases j
  · simp only [Fin.zero_eta, Matrix.of_apply, Matrix.cons_val_zero]; exact h00.symm
  · simp only [Fin.zero_eta, Fin.mk_one, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]; field_simp [hden]
  · simp
  · simp [h11]

/-- Right and left zero eigenvectors of `J(E_TC)`. -/
theorem transcritical_nullvectors {α β γ η : ℝ} (hα : 0 < α) (hη : 0 < η) (hγ : 2 * α + 1 < γ) :
    let σ_TC := transcriticalThreshold α γ η
    let u_TC := transcriticalPreyCoord α γ η
    let p_TC := u_TC / ((α + u_TC) * (σ_TC * (2 * u_TC - 3 * u_TC ^ 2) - η))
    let J := equilibriumJacobian σ_TC η α β γ u_TC 0
    J *ᵥ ![p_TC, 1] = 0 ∧ Jᵀ *ᵥ ![0, 1] = 0 := by
  dsimp only
  obtain ⟨hJ, h00, hpos⟩ := equilibriumJacobian_transcritical (β := β) hα hη hγ
  obtain ⟨_, hu_pos, _⟩ := transcriticalPreyCoord_eq hα hη hγ
  generalize transcriticalThreshold α γ η = σ_TC, transcriticalPreyCoord α γ η = u_TC at *
  set a₀ : ℝ := σ_TC * (2 * u_TC - 3 * u_TC ^ 2) - η
  have hden : α + u_TC ≠ 0 := by linarith
  have ha0 : a₀ ≠ 0 := h00 ▸ hpos.ne'
  rw [hJ]; constructor
  · ext i; fin_cases i
    · simp only [Fin.zero_eta, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply, mul_one, Fin.isValue]
      field_simp [hden, ha0]; ring
    · simp [Matrix.mulVec, dotProduct]
  · ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct]

/-- Evaluation of all three Sotomayor expressions at the fixed state `E_TC = (u_TC, 0)` with
`ψ = [0, 1]ᵀ` and `φ = [p_TC, 1]ᵀ`. -/
theorem transcritical_fixedPoint_sotomayor {α β γ η : ℝ} (hα : 0 < α) (hη : 0 < η)
    (hγ : 2 * α + 1 < γ) :
    let σ_TC := transcriticalThreshold α γ η
    let u_TC := transcriticalPreyCoord α γ η
    let p_TC := u_TC / ((α + u_TC) * (σ_TC * (2 * u_TC - 3 * u_TC ^ 2) - η))
    (deriv (fun σ ↦ temporalField σ η α β γ (transcriticalEquilibrium α γ η)) σ_TC).2 = 0 ∧
      (deriv (fun σ ↦ ODE.prodMatrixCLM (equilibriumJacobian σ η α β γ u_TC 0) (p_TC, 1))
        σ_TC).2 = 0 ∧
      (fderiv ℝ (fderiv ℝ (temporalField σ_TC η α β γ))
        (transcriticalEquilibrium α γ η) (p_TC, 1) (p_TC, 1)).2 =
        2 * γ * u_TC / (α + u_TC) ^ 2 *
          (α / ((α + u_TC) * σ_TC * u_TC * (1 - 2 * u_TC)) - β) := by
  dsimp only
  rw [transcriticalEquilibrium_eq]
  obtain ⟨_, h00, hpos⟩ := equilibriumJacobian_transcritical (β := β) hα hη hγ
  obtain ⟨hu_eq, hu_pos, _⟩ := transcriticalPreyCoord_eq hα hη hγ
  generalize transcriticalThreshold α γ η = σ_TC, transcriticalPreyCoord α γ η = u_TC at *
  set p_TC : ℝ := u_TC / ((α + u_TC) * (σ_TC * (2 * u_TC - 3 * u_TC ^ 2) - η))
  have hγ1 : 0 < γ - 1 := by linarith
  have hden : 0 < α + u_TC := by linarith
  have hgu : γ * u_TC = α + u_TC := by rw [hu_eq]; field_simp [hγ1.ne']; ring
  have hd1 : (deriv (fun σ ↦ temporalField σ η α β γ (u_TC, 0)) σ_TC).2 = 0 := by
    have h1 : DifferentiableAt ℝ (fun σ ↦ reactionF₁ σ η α β u_TC 0) σ_TC := by
      simp only [reactionF₁_apply]; fun_prop
    have hp := (h1.hasDerivAt.prodMk (hasDerivAt_const σ_TC (reactionF₂ α β γ u_TC 0))).deriv
    rw [show (fun σ ↦ temporalField σ η α β γ (u_TC, 0)) =
      fun σ ↦ (reactionF₁ σ η α β u_TC 0, reactionF₂ α β γ u_TC 0) by
        ext σ <;> simp [temporalField_apply], hp]
  have hd2 : (deriv (fun σ ↦ ODE.prodMatrixCLM (equilibriumJacobian σ η α β γ u_TC 0) (p_TC, 1))
      σ_TC).2 = 0 := by
    have hfst : DifferentiableAt ℝ
        (fun σ ↦ (ODE.prodMatrixCLM (equilibriumJacobian σ η α β γ u_TC 0) (p_TC, 1)).1) σ_TC := by
      simp only [ODE.prodMatrixCLM_apply, equilibriumJacobian_def, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]; fun_prop
    have hsnd : HasDerivAt (fun _ : ℝ ↦ γ * u_TC / (α + u_TC) - 1) 0 σ_TC := hasDerivAt_const _ _
    have heq : (fun σ ↦ ODE.prodMatrixCLM (equilibriumJacobian σ η α β γ u_TC 0) (p_TC, 1)) =
        fun σ ↦ ((ODE.prodMatrixCLM (equilibriumJacobian σ η α β γ u_TC 0) (p_TC, 1)).1,
          γ * u_TC / (α + u_TC) - 1) := by
      ext σ <;> simp [ODE.prodMatrixCLM_apply, equilibriumJacobian_def]
    rw [heq]; exact congrArg Prod.snd (hfst.hasDerivAt.prodMk hsnd).deriv
  refine ⟨hd1, hd2, ?_⟩
  have hf2 := ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0
    (fderiv_fderiv_temporalField_eq_deriv (σ := σ_TC) (η := η) (α := α) (β := β) (γ := γ)
      (u₀ := u_TC) (v₀ := 0) (by linarith) (p_TC, 1) (p_TC, 1)))
  dsimp only [Function.comp_def, ContinuousLinearMap.coe_snd'] at hf2
  set D₀ : ℝ := α + u_TC
  have hD : HasDerivAt (fun s : ℝ ↦ D₀ + s * (p_TC + β)) (p_TC + β) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (p_TC + β)).const_add D₀
  have hD2 : HasDerivAt (fun s : ℝ ↦ (D₀ + s * (p_TC + β)) ^ 2) (2 * D₀ * (p_TC + β)) 0 :=
    (hD.fun_pow 2).congr_deriv (by push_cast; ring)
  let q : ℝ → ℝ := fun s ↦ (γ * s * (α + β * s) * ((D₀ + s * (p_TC + β)) ^ 2)⁻¹) * p_TC +
    (γ * (u_TC + s * p_TC) * (D₀ + s * (p_TC + β))⁻¹ -
      γ * (u_TC + s * p_TC) * s * β * ((D₀ + s * (p_TC + β)) ^ 2)⁻¹ - 1)
  have hq1 : HasDerivAt (fun s : ℝ ↦ (γ * s * (α + β * s) * ((D₀ + s * (p_TC + β)) ^ 2)⁻¹) * p_TC)
      (γ * α * (D₀ ^ 2)⁻¹ * p_TC) 0 := by
    have ha : HasDerivAt (fun s : ℝ ↦ γ * s * (α + β * s)) (γ * α) 0 :=
      (((hasDerivAt_id (0 : ℝ)).const_mul γ).fun_mul
        (((hasDerivAt_id (0 : ℝ)).const_mul β).const_add α)).congr_deriv (by simp)
    exact ((ha.fun_mul (hD2.inv (by simpa using (sq_pos_of_pos hden).ne'))).mul_const
      p_TC).congr_deriv (by simp)
  have hq2 : HasDerivAt (fun s : ℝ ↦ γ * (u_TC + s * p_TC) * (D₀ + s * (p_TC + β))⁻¹)
      (γ * p_TC * D₀⁻¹ - γ * u_TC * (p_TC + β) * (D₀ ^ 2)⁻¹) 0 := by
    have hu_s : HasDerivAt (fun s : ℝ ↦ γ * (u_TC + s * p_TC)) (γ * p_TC) 0 := by
      simpa [mul_assoc] using (((hasDerivAt_id (0 : ℝ)).mul_const p_TC).const_add u_TC).const_mul γ
    exact (hu_s.fun_mul (hD.inv (by simpa using hden.ne'))).congr_deriv
      (by simp [div_eq_mul_inv]; ring)
  have hq3 : HasDerivAt
      (fun s : ℝ ↦ γ * (u_TC + s * p_TC) * s * β * ((D₀ + s * (p_TC + β)) ^ 2)⁻¹)
      (γ * u_TC * β * (D₀ ^ 2)⁻¹) 0 := by
    have hb : HasDerivAt (fun s : ℝ ↦ γ * (u_TC + s * p_TC) * s * β) (γ * u_TC * β) 0 :=
      ((((((hasDerivAt_id (0 : ℝ)).mul_const p_TC).const_add u_TC).const_mul γ).fun_mul
        (hasDerivAt_id (0 : ℝ))).mul_const β).congr_deriv (by simp)
    exact (hb.fun_mul (hD2.inv (by simpa using (sq_pos_of_pos hden).ne'))).congr_deriv (by simp)
  have hq : HasDerivAt q
      (2 * γ * u_TC / D₀ ^ 2 * (α / (D₀ * σ_TC * u_TC * (1 - 2 * u_TC)) - β)) 0 := by
    refine (hq1.fun_add ((hq2.fun_sub hq3).fun_sub (hasDerivAt_const 0 1))).congr_deriv ?_
    have hp_eq : p_TC = u_TC / (D₀ * (σ_TC * u_TC * (1 - 2 * u_TC))) := by
      dsimp [p_TC, D₀]; rw [h00]
    have hα_eq : α = (γ - 1) * u_TC := by linarith
    rw [hp_eq]; field_simp [hden.ne', hpos.ne']; rw [hgu.symm, hα_eq]; ring
  refine hf2.unique (hq.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_))
  simp only [q, D₀, ODE.prodMatrixCLM_apply, equilibriumJacobian_def, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, div_eq_mul_inv]; ring

/-- Counterexample on positive rational parameters (`α = 1/4, β = 3/4, γ = 2, η = 1`) where
`2 α + 1 < γ` holds and `ψᵀ D²F(E_TC; σ_TC)(φ, φ) = 0`. -/
theorem transcritical_quadratic_vanishes_counterexample :
    ∃ α β γ η : ℝ, 0 < α ∧ 0 < β ∧ 0 < η ∧ 2 * α + 1 < γ ∧
      let σ_TC := transcriticalThreshold α γ η
      let u_TC := transcriticalPreyCoord α γ η
      let p_TC := u_TC / ((α + u_TC) * (σ_TC * (2 * u_TC - 3 * u_TC ^ 2) - η))
      (fderiv ℝ (fderiv ℝ (temporalField σ_TC η α β γ))
        (transcriticalEquilibrium α γ η) (p_TC, 1) (p_TC, 1)).2 = 0 := by
  refine ⟨1 / 4, 3 / 4, 2, 1, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  have h := (transcritical_fixedPoint_sotomayor (α := 1 / 4) (β := 3 / 4) (γ := 2) (η := 1)
    (by norm_num) (by norm_num) (by norm_num)).2.2
  have hu := (transcriticalPreyCoord_eq (α := 1 / 4) (γ := 2) (η := 1)
    (by norm_num) (by norm_num) (by norm_num)).1
  dsimp only at h ⊢; rw [h, hu, transcriticalThreshold_apply]; norm_num

private def crShiftMap (η α β γ : ℝ) : ℝ × (ℝ × ℝ) → ℝ × ℝ :=
  fun q ↦ temporalField q.1 η α β γ (axialEquilibrium₂ q.1 η + q.2)

private lemma crShiftMap_c2 {α β γ η σ₀ u₀ : ℝ} (hη : 0 < η) (hsn : 4 * η < σ₀)
    (hu2 : axialRoot₂ σ₀ η = u₀) (hden : 0 < α + u₀) :
    ContDiffAt ℝ 2 (crShiftMap η α β γ) (σ₀, 0) := by
  have hu2_c : ContDiffAt ℝ (⊤ : ℕ∞ω) (fun σ ↦ axialRoot₂ σ η) σ₀ :=
    contDiffAt_axialRoot₂ hη hsn
  have hu_fst : ContDiffAt ℝ (⊤ : ℕ∞ω) (fun q : ℝ × (ℝ × ℝ) ↦ axialRoot₂ q.1 η) (σ₀, 0) :=
    hu2_c.comp (σ₀, 0) contDiffAt_fst
  have hq21 : ContDiffAt ℝ (⊤ : ℕ∞ω) (fun q : ℝ × (ℝ × ℝ) ↦ q.2.1) (σ₀, 0) :=
    contDiffAt_fst.comp (σ₀, 0) contDiffAt_snd
  have hq22 : ContDiffAt ℝ (⊤ : ℕ∞ω) (fun q : ℝ × (ℝ × ℝ) ↦ q.2.2) (σ₀, 0) :=
    contDiffAt_snd.comp (σ₀, 0) contDiffAt_snd
  have hu : ContDiffAt ℝ (⊤ : ℕ∞ω) (fun q : ℝ × (ℝ × ℝ) ↦ axialRoot₂ q.1 η + q.2.1) (σ₀, 0) :=
    hu_fst.add hq21
  have hden_c : ContDiffAt ℝ (⊤ : ℕ∞ω)
      (fun q : ℝ × (ℝ × ℝ) ↦ α + (axialRoot₂ q.1 η + q.2.1) + β * q.2.2) (σ₀, 0) :=
    (contDiffAt_const.add hu).add (contDiffAt_const.mul hq22)
  have hden_at : α + (axialRoot₂ σ₀ η + (0 : ℝ × ℝ).1) + β * (0 : ℝ × ℝ).2 ≠ 0 := by
    rw [hu2]; simpa using hden.ne'
  have hF1 : ContDiffAt ℝ (⊤ : ℕ∞ω)
      (fun q : ℝ × (ℝ × ℝ) ↦
        (q.1 * (axialRoot₂ q.1 η + q.2.1) ^ 2 * (1 - (axialRoot₂ q.1 η + q.2.1)) -
          η * (axialRoot₂ q.1 η + q.2.1)) -
        (axialRoot₂ q.1 η + q.2.1) * q.2.2 /
          (α + (axialRoot₂ q.1 η + q.2.1) + β * q.2.2)) (σ₀, 0) :=
    ((((contDiffAt_fst.mul (hu.pow 2)).mul (contDiffAt_const.sub hu)).sub
      (contDiffAt_const.mul hu)).sub ((hu.mul hq22).div hden_c hden_at))
  have hF2 : ContDiffAt ℝ (⊤ : ℕ∞ω)
      (fun q : ℝ × (ℝ × ℝ) ↦
        γ * (axialRoot₂ q.1 η + q.2.1) * q.2.2 /
          (α + (axialRoot₂ q.1 η + q.2.1) + β * q.2.2) - q.2.2) (σ₀, 0) :=
    ((((contDiffAt_const.mul hu).mul hq22).div hden_c hden_at).sub hq22)
  refine ((hF1.prodMk hF2).congr_of_eventuallyEq (Eventually.of_forall fun q ↦ ?_)).of_le (by simp)
  simp [crShiftMap, temporalField_apply, axialEquilibrium₂_eq, reactionF₁_apply, reactionF₂_apply]

private lemma crShiftMap_spatialFDeriv_ev {α β γ η σ_TC : ℝ} (hα : 0 < α) (hη : 0 < η)
    (hsn : 4 * η < σ_TC) (hG_c2 : ContDiffAt ℝ 2 (crShiftMap η α β γ) (σ_TC, 0)) :
    ∀ᶠ σ in 𝓝 σ_TC, spatialFDeriv (𝕜 := ℝ) (crShiftMap η α β γ) 0 σ =
      ODE.prodMatrixCLM (equilibriumJacobian σ η α β γ (axialRoot₂ σ η) 0) := by
  have h4_ev : ∀ᶠ σ in 𝓝 σ_TC, 4 * η < σ :=
    (isOpen_lt continuous_const continuous_id).mem_nhds hsn
  have hG_diff_ev : ∀ᶠ σ in 𝓝 σ_TC, DifferentiableAt ℝ (crShiftMap η α β γ) (σ, 0) :=
    (continuous_id.prodMk continuous_const).continuousAt.eventually
      (((hG_c2.of_le (by norm_num)).eventually (by simp)).mono fun _ hp ↦
        hp.differentiableAt one_ne_zero)
  filter_upwards [h4_ev, hG_diff_ev] with σ h4 hGd
  obtain ⟨hu2_pos, _⟩ := axialRoots_bounds_and_vieta (by linarith) hη h4
  have hpt : axialEquilibrium₂ σ η + (0 : ℝ × ℝ) = (axialRoot₂ σ η, 0) := by simp
  have houter : HasFDerivAt (temporalField σ η α β γ)
      (ODE.prodMatrixCLM (equilibriumJacobian σ η α β γ (axialRoot₂ σ η) 0))
      (axialEquilibrium₂ σ η + (0 : ℝ × ℝ)) :=
    hpt.symm ▸ hasFDerivAt_temporalField (σ := σ) (η := η) (α := α) (β := β) (γ := γ)
      (u := axialRoot₂ σ η) (v := 0) (by linarith)
  have hd : HasFDerivAt (fun z : ℝ × ℝ ↦ crShiftMap η α β γ (σ, z))
      (ODE.prodMatrixCLM (equilibriumJacobian σ η α β γ (axialRoot₂ σ η) 0)) 0 := by
    simpa [crShiftMap, Function.comp_def] using
      houter.comp (0 : ℝ × ℝ) ((hasFDerivAt_id (0 : ℝ × ℝ)).const_add (axialEquilibrium₂ σ η))
  rw [← fderiv_timeSlice hGd, hd.fderiv]

private lemma prodMatrixCLM_rank_one_data {a₀ b₀ p_TC : ℝ} (ha0 : a₀ ≠ 0)
    (hp : a₀ * p_TC + b₀ = 0) {L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)}
    (hL : L = ODE.prodMatrixCLM !![a₀, b₀; 0, 0]) :
    L.ker = Submodule.span ℝ {(p_TC, 1)} ∧
      IsClosed (L.range : Set (ℝ × ℝ)) ∧
      Module.rank ℝ ((ℝ × ℝ) ⧸ L.range) = 1 ∧
      ∀ v : ℝ × ℝ, v.2 ≠ 0 → v ∉ L.range := by
  subst hL
  have hL_apply : ∀ w : ℝ × ℝ, ODE.prodMatrixCLM !![a₀, b₀; 0, 0] w = (a₀ * w.1 + b₀ * w.2, 0) := by
    intro w; simp [ODE.prodMatrixCLM_apply]
  have hker : (ODE.prodMatrixCLM !![a₀, b₀; 0, 0]).ker = Submodule.span ℝ {(p_TC, 1)} := by
    ext w
    simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, hL_apply, Prod.mk_eq_zero,
      and_true, Submodule.mem_span_singleton]
    constructor
    · intro hw
      refine ⟨w.2, Prod.ext ?_ (by simp)⟩
      change w.2 * p_TC = w.1
      exact mul_left_cancel₀ ha0 (by linear_combination w.2 * hp - hw)
    · rintro ⟨c, rfl⟩
      simp only [Prod.smul_mk, smul_eq_mul, mul_one]
      linear_combination c * hp
  have hrange : (ODE.prodMatrixCLM !![a₀, b₀; 0, 0]).range =
      LinearMap.ker (LinearMap.snd ℝ ℝ ℝ) := by
    ext y
    simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe, hL_apply, LinearMap.mem_ker,
      LinearMap.snd_apply]
    exact ⟨fun ⟨_, hw⟩ ↦ by rw [← hw], fun hy2 ↦
      ⟨(y.1 / a₀, 0), Prod.ext (by field_simp [ha0]; ring) hy2.symm⟩⟩
  obtain ⟨hclosed, hcoker, hnot_mem⟩ := coker_transcritical_aux hrange
  exact ⟨hker, hclosed, hcoker, hnot_mem⟩

private lemma crShiftMap_transversal {α β γ η σ_TC u_TC p_TC : ℝ} (hα : 0 < α) (hη : 0 < η)
    (hγ : 2 * α + 1 < γ) (hsn : 4 * η < σ_TC) (hu2_eq : axialRoot₂ σ_TC η = u_TC)
    (hu_pos : 0 < u_TC) (hu_lt : u_TC < 1) (hden : 0 < α + u_TC)
    (hsp_ev : ∀ᶠ σ in 𝓝 σ_TC, spatialFDeriv (𝕜 := ℝ) (crShiftMap η α β γ) 0 σ =
      ODE.prodMatrixCLM (equilibriumJacobian σ η α β γ (axialRoot₂ σ η) 0)) :
    ((deriv (spatialFDeriv (𝕜 := ℝ) (crShiftMap η α β γ) 0) σ_TC) (p_TC, 1)).2 ≠ 0 := by
  have hu2_c : ContDiffAt ℝ (⊤ : ℕ∞ω) (fun σ ↦ axialRoot₂ σ η) σ_TC :=
    contDiffAt_axialRoot₂ hη hsn
  have h4_ev : ∀ᶠ σ in 𝓝 σ_TC, 4 * η < σ :=
    (isOpen_lt continuous_const continuous_id).mem_nhds hsn
  have hdu₂_at :
      HasDerivAt (fun σ ↦ axialRoot₂ σ η) (deriv (fun σ ↦ axialRoot₂ σ η) σ_TC) σ_TC :=
    (hu2_c.differentiableAt (by simp)).hasDerivAt
  have hdu₂_ne : deriv (fun σ ↦ axialRoot₂ σ η) σ_TC ≠ 0 := by
    have hp_ev : (fun σ ↦ σ * axialRoot₂ σ η * (1 - axialRoot₂ σ η) - η) =ᶠ[𝓝 σ_TC]
        fun _ ↦ (0 : ℝ) := by
      filter_upwards [h4_ev] with σ h4
      simpa only [axialPoly_apply] using
        (axialPoly_eq_zero_iff_of_gt_four_mul (by linarith) h4 _).mpr (Or.inr rfl)
    have hp_d : HasDerivAt (fun σ ↦ σ * axialRoot₂ σ η * (1 - axialRoot₂ σ η) - η)
        (u_TC * (1 - u_TC) +
          σ_TC * (1 - 2 * u_TC) * deriv (fun σ ↦ axialRoot₂ σ η) σ_TC) σ_TC :=
      ((((hasDerivAt_id σ_TC).fun_mul hdu₂_at).fun_mul (hdu₂_at.const_sub 1)).fun_sub
        (hasDerivAt_const σ_TC η)).congr_deriv (by simp only [id_eq]; rw [hu2_eq]; ring)
    have h0 := hp_d.unique ((hasDerivAt_const σ_TC (0 : ℝ)).congr_of_eventuallyEq hp_ev)
    intro hd0; rw [hd0, mul_zero, add_zero] at h0
    linarith [mul_pos hu_pos (by linarith : 0 < 1 - u_TC)]
  have ha11_diff :
      DifferentiableAt ℝ (fun σ ↦ σ * axialRoot₂ σ η * (1 - 2 * axialRoot₂ σ η)) σ_TC :=
    (differentiableAt_id.mul hdu₂_at.differentiableAt).mul
      ((differentiableAt_const 1).sub (hdu₂_at.differentiableAt.const_mul 2))
  have ha12_diff : DifferentiableAt ℝ
      (fun σ ↦ -(axialRoot₂ σ η * (α + axialRoot₂ σ η) / (α + axialRoot₂ σ η) ^ 2)) σ_TC :=
    ((hdu₂_at.differentiableAt.mul
        ((differentiableAt_const α).add hdu₂_at.differentiableAt)).div
      (((differentiableAt_const α).add hdu₂_at.differentiableAt).pow 2)
      (by simpa [hu2_eq] using (sq_pos_of_pos hden).ne')).neg
  have ha22_at : HasDerivAt (fun σ ↦ γ * axialRoot₂ σ η / (α + axialRoot₂ σ η) - 1)
      (γ * α / (α + u_TC) ^ 2 * deriv (fun σ ↦ axialRoot₂ σ η) σ_TC) σ_TC :=
    (((hdu₂_at.const_mul γ).fun_div (hdu₂_at.const_add α)
      (by rw [hu2_eq]; exact hden.ne')).fun_sub (hasDerivAt_const σ_TC 1)).congr_deriv
      (by rw [hu2_eq]; field_simp [hden.ne']; ring)
  let E₁₁ : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := (ContinuousLinearMap.fst ℝ ℝ ℝ).prod 0
  let E₁₂ : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := (ContinuousLinearMap.snd ℝ ℝ ℝ).prod 0
  let E₂₂ : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    (0 : (ℝ × ℝ) →L[ℝ] ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hL_eq : spatialFDeriv (𝕜 := ℝ) (crShiftMap η α β γ) 0 =ᶠ[𝓝 σ_TC]
      fun σ ↦ (σ * axialRoot₂ σ η * (1 - 2 * axialRoot₂ σ η)) • E₁₁ +
        (-(axialRoot₂ σ η * (α + axialRoot₂ σ η) / (α + axialRoot₂ σ η) ^ 2)) • E₁₂ +
        (γ * axialRoot₂ σ η / (α + axialRoot₂ σ η) - 1) • E₂₂ := by
    filter_upwards [h4_ev, hsp_ev] with σ h4 hsp
    rw [hsp, equilibriumJacobian_axial
      ((axialPoly_eq_zero_iff_of_gt_four_mul (by linarith) h4 _).mpr (Or.inr rfl))]
    refine ContinuousLinearMap.ext fun p ↦ Prod.ext ?_ ?_ <;>
      simp [E₁₁, E₁₂, E₂₂, ODE.prodMatrixCLM_apply]
  have hL_deriv : HasDerivAt (spatialFDeriv (𝕜 := ℝ) (crShiftMap η α β γ) 0)
      (deriv (fun σ ↦ σ * axialRoot₂ σ η * (1 - 2 * axialRoot₂ σ η)) σ_TC • E₁₁ +
        deriv (fun σ ↦ -(axialRoot₂ σ η * (α + axialRoot₂ σ η) /
          (α + axialRoot₂ σ η) ^ 2)) σ_TC • E₁₂ +
        (γ * α / (α + u_TC) ^ 2 * deriv (fun σ ↦ axialRoot₂ σ η) σ_TC) • E₂₂) σ_TC :=
    (((ha11_diff.hasDerivAt.smul_const E₁₁).add
      (ha12_diff.hasDerivAt.smul_const E₁₂)).add
      (ha22_at.smul_const E₂₂)).congr_of_eventuallyEq hL_eq
  rw [hL_deriv.deriv]
  simp only [add_apply, smul_apply, smul_eq_mul, Prod.snd_add, Prod.smul_snd, E₁₁, E₁₂, E₂₂,
    ContinuousLinearMap.prod_apply, zero_apply, ContinuousLinearMap.coe_snd', mul_zero, zero_add,
    mul_one]
  exact mul_ne_zero (div_ne_zero (mul_ne_zero (by linarith) hα.ne') (sq_pos_of_pos hden).ne')
    hdu₂_ne

private lemma isCrandallRabinowitzAt_transcritical_aux {α β γ η σ_TC u_TC p_TC a₀ b₀ : ℝ}
    (hα : 0 < α) (hη : 0 < η) (hγ : 2 * α + 1 < γ) (hsn : 4 * η < σ_TC)
    (hu2_eq : axialRoot₂ σ_TC η = u_TC) (hu_pos : 0 < u_TC) (hu_lt : u_TC < 1)
    (hden : 0 < α + u_TC) (ha0_pos : 0 < a₀) (hb₀ : b₀ = -u_TC / (α + u_TC))
    (hp_TC : p_TC = u_TC / ((α + u_TC) * a₀))
    (hJ : equilibriumJacobian σ_TC η α β γ u_TC 0 = !![a₀, b₀; 0, 0]) :
    Bifurcation.IsCrandallRabinowitzAt (crShiftMap η α β γ) σ_TC (p_TC, 1) := by
  have hG_c2 : ContDiffAt ℝ 2 (crShiftMap η α β γ) (σ_TC, 0) :=
    crShiftMap_c2 hη hsn hu2_eq hden
  have h4_ev : ∀ᶠ σ in 𝓝 σ_TC, 4 * η < σ :=
    (isOpen_lt continuous_const continuous_id).mem_nhds hsn
  have hG0 : ∀ᶠ σ in 𝓝 σ_TC, crShiftMap η α β γ (σ, 0) = 0 := by
    filter_upwards [h4_ev] with σ h4
    have hE := isTemporalEquilibrium_axialEquilibrium₂ (α := α) (β := β) (γ := γ)
      (by linarith) hη h4.le
    simpa [crShiftMap] using ((isTemporalEquilibrium_iff _ _ _ _ _ _).mp hE).2.2
  have hsp_ev := crShiftMap_spatialFDeriv_ev hα hη hsn hG_c2
  have hsp0 : spatialFDeriv (𝕜 := ℝ) (crShiftMap η α β γ) 0 σ_TC =
      ODE.prodMatrixCLM !![a₀, b₀; 0, 0] := by
    rw [hsp_ev.self_of_nhds, hu2_eq, hJ]
  have hp_eq : a₀ * p_TC + b₀ = 0 := by
    rw [hp_TC, hb₀]; field_simp [ha0_pos.ne', hden.ne']; ring
  obtain ⟨hker, hclosed, hcoker, hnot_mem⟩ :=
    prodMatrixCLM_rank_one_data ha0_pos.ne' hp_eq hsp0
  have htrans_snd := crShiftMap_transversal (p_TC := p_TC) hα hη hγ hsn hu2_eq hu_pos hu_lt
    hden hsp_ev
  exact ⟨hG_c2, hG0, fun h ↦ one_ne_zero (congrArg Prod.snd h),
    hker, hclosed, hcoker, hnot_mem _ htrans_snd⟩

/-- Translating `temporalField` along the moving axial branch `axialEquilibrium₂ σ η` satisfies
`Bifurcation.IsCrandallRabinowitzAt` unconditionally at `transcriticalThreshold α γ η` for all
`α, η > 0`, `β : ℝ`, and `2 α + 1 < γ`. -/
theorem isCrandallRabinowitzAt_transcritical {α β γ η : ℝ} (hα : 0 < α) (hη : 0 < η)
    (hγ : 2 * α + 1 < γ) :
    let σ_TC := transcriticalThreshold α γ η
    let u_TC := transcriticalPreyCoord α γ η
    let p_TC := u_TC / ((α + u_TC) * (σ_TC * (2 * u_TC - 3 * u_TC ^ 2) - η))
    Bifurcation.IsCrandallRabinowitzAt
      (fun q : ℝ × (ℝ × ℝ) ↦ temporalField q.1 η α β γ (axialEquilibrium₂ q.1 η + q.2))
      σ_TC (p_TC, 1) := by
  have hsn : 4 * η < transcriticalThreshold α γ η := by
    simpa [saddleNodeThreshold_apply] using
      (saddleNodeThreshold_lt_transcriticalThreshold hα hη hγ).2
  have hu2_eq : axialRoot₂ (transcriticalThreshold α γ η) η = transcriticalPreyCoord α γ η :=
    (transcriticalPreyCoord_def α γ η).symm
  obtain ⟨_, hu_pos, hu_half⟩ := transcriticalPreyCoord_eq hα hη hγ
  obtain ⟨hJ, h00, ha0_pos⟩ := equilibriumJacobian_transcritical (β := β) hα hη hγ
  change Bifurcation.IsCrandallRabinowitzAt (crShiftMap η α β γ) _ _
  exact isCrandallRabinowitzAt_transcritical_aux hα hη hγ hsn hu2_eq hu_pos (by linarith)
    (by linarith) (h00 ▸ ha0_pos) rfl rfl hJ

/-- `transcriticalThreshold α γ η` is a canonical `Bifurcation.IsBifurcationPointAlong` of
`temporalField` along the lower axial branch `axialEquilibrium₂` for all `α, η > 0`, `β : ℝ`, and
`2 α + 1 < γ`. -/
theorem isBifurcationPointAlong_transcritical {α β γ η : ℝ} (hα : 0 < α) (hη : 0 < η)
    (hγ : 2 * α + 1 < γ) :
    Bifurcation.IsBifurcationPointAlong (fun q : ℝ × (ℝ × ℝ) ↦ temporalField q.1 η α β γ q.2)
      (fun σ ↦ axialEquilibrium₂ σ η) (transcriticalThreshold α γ η) := by
  have hsn_lt : 4 * η < transcriticalThreshold α γ η := by
    simpa [saddleNodeThreshold_apply] using
      (saddleNodeThreshold_lt_transcriticalThreshold hα hη hγ).2
  have hc : ContinuousAt (fun σ ↦ axialEquilibrium₂ σ η) (transcriticalThreshold α γ η) := by
    simpa only [axialEquilibrium₂_eq] using
      (contDiffAt_axialRoot₂ hη hsn_lt).continuousAt.prodMk continuousAt_const
  rw [Bifurcation.isBifurcationPointAlong_iff_isBifurcationPoint_translate hc]
  exact (isCrandallRabinowitzAt_transcritical hα hη hγ).isBifurcationPoint

/-- Smooth non-degenerate transcritical coexistence curve via
`Bifurcation.exists_transcritical_branch` whenever `β` avoids the single quadratic degeneracy
value `α / ((α + u_TC) σ_TC u_TC (1 - 2 u_TC))`. -/
theorem exists_transcritical_coexistence_branch {α β γ η : ℝ} (hα : 0 < α) (hη : 0 < η)
    (hγ : 2 * α + 1 < γ)
    (hβ_nd : β ≠ α / ((α + transcriticalPreyCoord α γ η) * transcriticalThreshold α γ η *
      transcriticalPreyCoord α γ η * (1 - 2 * transcriticalPreyCoord α γ η))) :
    let σ_TC := transcriticalThreshold α γ η
    ∃ δ > (0 : ℝ), ∃ vBranch : ℝ → ℝ,
      ContDiffOn ℝ (⊤ : ℕ∞) vBranch (Ioo (σ_TC - δ) (σ_TC + δ)) ∧
      vBranch σ_TC = 0 ∧ deriv vBranch σ_TC ≠ 0 ∧
      (∀ σ ∈ Ioo (σ_TC - δ) (σ_TC + δ), σ ≠ σ_TC → vBranch σ ≠ 0) ∧
      (∀ σ ∈ Ioo (σ_TC - δ) (σ_TC + δ), 0 < vBranch σ →
        IsInteriorEquilibrium σ η α β γ ((α + β * vBranch σ) / (γ - 1), vBranch σ)) := by
  dsimp only
  have hsn : 4 * η < transcriticalThreshold α γ η := by
    simpa [saddleNodeThreshold_apply] using
      (saddleNodeThreshold_lt_transcriticalThreshold hα hη hγ).2
  have hu2_eq : transcriticalPreyCoord α γ η = axialRoot₂ (transcriticalThreshold α γ η) η :=
    transcriticalPreyCoord_def α γ η
  obtain ⟨hu_eq, hu_pos, _⟩ := transcriticalPreyCoord_eq hα hη hγ
  obtain ⟨_, _, ha0_pos⟩ := equilibriumJacobian_transcritical (β := β) hα hη hγ
  generalize transcriticalThreshold α γ η = σ_TC, transcriticalPreyCoord α γ η = u_TC at *
  have hγ1 : 0 < γ - 1 := by linarith
  have hγ_pos : 0 < γ := by linarith
  have hden : 0 < α + u_TC := by linarith
  have hgu : γ * u_TC = α + u_TC := by rw [hu_eq]; field_simp [hγ1.ne']; ring
  let uOfV : ℝ → ℝ := fun v ↦ (α + β * v) / (γ - 1)
  have huOfV0 : uOfV 0 = u_TC := by simp [uOfV, hu_eq]
  let Ω : Set (ℝ × ℝ) := {p | 0 < α + β * p.2}
  have hΩ : IsOpen Ω :=
    isOpen_lt continuous_const (continuous_const.add (continuous_const.mul continuous_snd))
  have hmem : (σ_TC, (0 : ℝ)) ∈ Ω := by simp [Ω, hα]
  let g : ℝ × ℝ → ℝ := fun p ↦ axialPoly p.1 η (uOfV p.2) - p.2 / (γ * uOfV p.2)
  let f : ℝ × ℝ → ℝ := fun p ↦ p.2 * g p
  have hg_eq : g = fun p : ℝ × ℝ ↦ p.1 * uOfV p.2 * (1 - uOfV p.2) - η - p.2 / (γ * uOfV p.2) := by
    ext p; simp [g]
  have hu_c : ContDiffOn ℝ (⊤ : ℕ∞ω) (fun p : ℝ × ℝ ↦ uOfV p.2) Ω :=
    ((contDiff_const.add (contDiff_const.mul contDiff_snd)).div_const (γ - 1)).contDiffOn
  have hgu_ne_on : ∀ p ∈ Ω, γ * uOfV p.2 ≠ 0 := fun p hp ↦
    mul_ne_zero hγ_pos.ne' (div_pos hp hγ1).ne'
  have hg_c : ContDiffOn ℝ (⊤ : ℕ∞ω) g Ω := by
    rw [hg_eq]
    exact (((contDiffOn_fst.mul hu_c).mul (contDiffOn_const.sub hu_c)).sub contDiffOn_const).sub
      (contDiffOn_snd.div (contDiffOn_const.mul hu_c) hgu_ne_on)
  have hf_c : ContDiffOn ℝ (⊤ : ℕ∞) f Ω := (contDiffOn_snd.mul hg_c).of_le le_top
  have hg0_TC : g (σ_TC, 0) = 0 := by
    have hax : axialPoly σ_TC η u_TC = 0 := by
      rw [hu2_eq]
      exact (axialPoly_eq_zero_iff_of_gt_four_mul (by linarith) hsn _).mpr (Or.inr rfl)
    simp only [g, huOfV0, hax, zero_div, sub_self]
  have hdv_at : ∀ σ, HasDerivAt (fun v ↦ f (σ, v)) (axialPoly σ η u_TC) 0 := fun σ ↦ by
    have hmem_σ : (σ, (0 : ℝ)) ∈ Ω := by simp [Ω, hα]
    have hg_diff : DifferentiableAt ℝ (fun v ↦ g (σ, v)) 0 :=
      ((hg_c.contDiffAt (hΩ.mem_nhds hmem_σ)).differentiableAt (by simp)).comp 0
        ((differentiableAt_const σ).prodMk differentiableAt_id)
    exact ((hasDerivAt_id (0 : ℝ)).fun_mul hg_diff.hasDerivAt).congr_deriv (by simp [g, huOfV0])
  have hdu0 : deriv (fun v ↦ f (σ_TC, v)) 0 = 0 := by
    rw [(hdv_at σ_TC).deriv]; simpa only [g, huOfV0, zero_div, sub_zero] using hg0_TC
  have htrans : deriv (fun σ ↦ deriv (fun v ↦ f (σ, v)) 0) σ_TC ≠ 0 := by
    rw [funext fun σ ↦ (hdv_at σ).deriv]
    have hd : HasDerivAt (fun σ ↦ axialPoly σ η u_TC) (u_TC * (1 - u_TC)) σ_TC :=
      (((hasDerivAt_id σ_TC).mul_const (u_TC * (1 - u_TC))).fun_sub
        (hasDerivAt_const σ_TC η)).congr_of_eventuallyEq
        (f₁ := fun σ ↦ axialPoly σ η u_TC) (Eventually.of_forall fun σ ↦ by
          simp [axialPoly_apply, mul_assoc]) |>.congr_deriv (by ring)
    rw [hd.deriv]; exact (mul_pos hu_pos (by linarith)).ne'
  have huu : deriv (deriv (fun v ↦ f (σ_TC, v))) 0 ≠ 0 := by
    have hdg0 : HasDerivAt (fun v ↦ g (σ_TC, v))
        (σ_TC * (1 - 2 * u_TC) * (β / (γ - 1)) - 1 / (α + u_TC)) 0 := by
      have hu_d : HasDerivAt uOfV (β / (γ - 1)) 0 := by
        simpa [uOfV] using (((hasDerivAt_id (0 : ℝ)).const_mul β).const_add α).div_const (γ - 1)
      have hp_d : HasDerivAt (fun v ↦ axialPoly σ_TC η (uOfV v))
          (σ_TC * (1 - 2 * u_TC) * (β / (γ - 1))) 0 := by
        have h1 : HasDerivAt (axialPoly σ_TC η) (σ_TC * (1 - 2 * u_TC)) (uOfV 0) := by
          rw [huOfV0, ← deriv_axialPoly σ_TC η u_TC, axialPoly_def]
          exact (((differentiableAt_id.const_mul σ_TC).mul
            ((differentiableAt_const 1).sub differentiableAt_id)).sub
            (differentiableAt_const η)).hasDerivAt
        simpa [Function.comp_def] using h1.comp 0 hu_d
      have hq_d : HasDerivAt (fun v ↦ v / (γ * uOfV v)) (1 / (α + u_TC)) 0 :=
        ((hasDerivAt_id (0 : ℝ)).fun_div (hu_d.const_mul γ)
          (by rw [huOfV0, hgu]; exact hden.ne')).congr_deriv
          (by simp only [id_eq]; rw [huOfV0, hgu]; field_simp [hden.ne']; ring)
      exact hp_d.fun_sub hq_d
    have h2 : deriv (deriv (fun v ↦ f (σ_TC, v))) 0 =
        2 * (σ_TC * (1 - 2 * u_TC) * (β / (γ - 1)) - 1 / (α + u_TC)) := by
      have hg_c2 : ContDiffAt ℝ 2 (fun v ↦ g (σ_TC, v)) 0 :=
        ((hg_c.contDiffAt (hΩ.mem_nhds hmem)).of_le (by simp)).comp 0
          (contDiffAt_const.prodMk contDiffAt_id)
      have hfd_ev : (fun v ↦ deriv (fun w ↦ f (σ_TC, w)) v) =ᶠ[𝓝 (0 : ℝ)]
          fun v ↦ g (σ_TC, v) + v * deriv (fun w ↦ g (σ_TC, w)) v := by
        filter_upwards [(hg_c2.of_le one_le_two).eventually (by simp)] with v hv
        have hdv : DifferentiableAt ℝ (fun w ↦ g (σ_TC, w)) v := hv.differentiableAt one_ne_zero
        simpa [f] using ((hasDerivAt_id v).fun_mul hdv.hasDerivAt).deriv
      rw [hfd_ev.deriv_eq]
      have hgd_diff : DifferentiableAt ℝ (deriv fun w ↦ g (σ_TC, w)) 0 :=
        (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).differentiableAt.comp 0
          ((hg_c2.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero)
      exact ((hdg0.fun_add ((hasDerivAt_id (0 : ℝ)).fun_mul hgd_diff.hasDerivAt)).congr_deriv
        (by simp [hdg0.deriv]; ring)).deriv
    rw [h2]; intro h0; apply hβ_nd
    have hrel : σ_TC * (1 - 2 * u_TC) * (β / (γ - 1)) = 1 / (α + u_TC) := by linarith
    rw [show γ - 1 = α / u_TC by rw [hu_eq]; field_simp [hα.ne', hγ1.ne']] at hrel
    have eq1 : β * ((α + u_TC) * (σ_TC * u_TC * (1 - 2 * u_TC))) = α := by
      field_simp [hα.ne', hu_pos.ne', hden.ne'] at hrel; linarith
    rw [show (α + u_TC) * σ_TC * u_TC * (1 - 2 * u_TC) =
      (α + u_TC) * (σ_TC * u_TC * (1 - 2 * u_TC)) by ring,
      eq_div_iff (mul_ne_zero hden.ne' ha0_pos.ne'), eq1]
  obtain ⟨_, _, δ, hδ, hsub, vBranch, hvC, hv0, hv_mem, hv_ne, hv_sol, -, -, hd_ne, -, -, -⟩ :=
    Bifurcation.exists_transcritical_branch (k := ⊤) hΩ hmem (by simp) hf_c
      (fun σ _ ↦ by simp [f]) hdu0 htrans huu
  refine ⟨δ, hδ, vBranch, hvC, hv0, hd_ne, hv_ne, fun σ hσ hv_pos ↦ ?_⟩
  have hmem_Ω : (σ, vBranch σ) ∈ Ω := hsub ⟨hσ, hv_mem σ hσ⟩
  have hu_pos' : 0 < uOfV (vBranch σ) := div_pos (by simpa [Ω] using hmem_Ω) hγ1
  have hg_zero : g (σ, vBranch σ) = 0 := (mul_eq_zero.mp (hv_sol σ hσ)).resolve_left hv_pos.ne'
  have hden_eq : α + uOfV (vBranch σ) + β * vBranch σ = γ * uOfV (vBranch σ) := by
    dsimp [uOfV]; field_simp [hγ1.ne']; ring
  rw [isInteriorEquilibrium_iff]
  refine ⟨hu_pos', hv_pos, Prod.ext ?_ ?_⟩
  · rw [temporalField_apply, reactionF₁_eq_mul_preyNullcline, preyNullcline_apply, hden_eq,
      ← axialPoly_apply]
    change uOfV (vBranch σ) * g (σ, vBranch σ) = 0; rw [hg_zero, mul_zero]
  · rw [temporalField_apply, reactionF₂_eq_mul_predatorNullcline, predatorNullcline_apply,
      hden_eq, div_self (mul_ne_zero hγ_pos.ne' hu_pos'.ne'), sub_self, mul_zero]

end Papers.arxiv_2302_02582
