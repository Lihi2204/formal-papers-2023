module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shigeru Takata, Aoto Takahashi, "Note on
   the summational invariant and corresponding local Maxwellian for the Enskog equation",
   arXiv:2312.03183, https://arxiv.org/abs/2312.03183, DOI: https://doi.org/10.3934/krm.2023040.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Pi
public import Papers.arxiv_2312_03183.EnskogEquation

import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.Normed.Affine.MazurUlam
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Symmetry Properties of the Modified Enskog Pair Correlation Function

This module formalizes Appendix B and the pair-correlation symmetry reductions of Section 4 of
Shigeru Takata and Aoto Takahashi, *Note on the summational invariant and corresponding local
Maxwellian for the Enskog equation* (`arXiv:2312.03183`, `Note20231128.tex`), establishing the
hard-sphere configuration factorization,
the factorized velocity distribution and density recovery, Euclidean isometry propagation across
$Y$, $\rho$, and $g_2$, the azimuthal and axial reflection symmetries, bounded-domain positivity
witnesses, and finite-volume / thermodynamic-limit pair-correlation reductions for uniform,
transverse-uniform ($z$-only), and $O(3)$-spherically symmetric states.

## Main declarations

* `hardSphereIndicator`: $N$-particle hard-core exclusion indicator
  $\Theta(\bm{X}_1, \dots, \bm{X}_N)$ (`\eqref{eq:A.4}`).
* `pairOmittedIndicator`: pair-omitted exclusion indicator
  $\Theta_{(1,2)}(\bm{X}_1, \dots, \bm{X}_N)$ (`\eqref{eq:Theta12}`).
* `hardSphereIndicator_eq_mul_pairOmittedIndicator`: exact factorization
  $\Theta = \theta(\lVert\bm{X}_1 - \bm{X}_2\rVert - \sigma) \Theta_{(1,2)}$ for $N \ge 2$
  (`\eqref{eq:A.7}`).
* `configY`, `partitionPhi`, `densityFromW`, `factorizedDist`, `modifiedPairCorr`: configuration
  integrals $Y(\bm{X}_1)$ (`\eqref{eq:A.1}`), $\Phi$ (`\eqref{eq:A.2}`), macroscopic density
  $\rho(\bm{X}_1)$ (`\eqref{eq:Y}`), factorized distribution $f(\bm{X}_1, \bm{\xi}_1)$
  (`\eqref{eq:factorize}`), and pair correlation function $g_2(\bm{X}_1, \bm{X}_2)$
  (`\eqref{eq:g2}`).
* `massDensity_factorizedDist`: velocity integration of `factorizedDist` recovering
  `densityFromW` (`\eqref{eq:Y}`).
* `modifiedPairCorr_symm`: symmetry $g_2(\bm{X}_1, \bm{X}_2) = g_2(\bm{X}_2, \bm{X}_1)$.
* `configY_isometry`, `densityFromW_isometry`, `partitionPhi_isometry_map`,
  `modifiedPairCorr_isometry_map`, `modifiedPairCorr_isometry`,
  `modifiedPairCorr_densityFromW_isometry`: propagation of Euclidean isometry invariance from $D$
  and $w$ to $Y$, $\Phi$, $\rho$, and $g_2$.
* `meridianReflect`, `modifiedPairCorr_meridianReflect`: azimuthal reflection across the meridian
  plane spanned by $\bm{X}_1$ and $\bm{e}_z$ (`\eqref{eq:g2even}`).
* `axialReflect`, `modifiedPairCorr_axialReflect`: axial reflection across the plane $z = (X_1)_z$
  normal to $\bm{e}_z$ (`\eqref{eq:g2zeven}`).
* `centeredCylinder`, `partitionPhi_closedBall_pos`, `modifiedPairCorr_closedBall_pos`,
  `partitionPhi_centeredCylinder_pos`, `modifiedPairCorr_centeredCylinder_pos`: bounded-domain
  positivity and non-vacuity witnesses for $\Phi$ and $g_2$.
* `modifiedPairCorr_closedBall_of_const`, `modifiedPairCorr_tendsto_of_const`,
  `modifiedPairCorr_closedBall_ideal_tendsto_one`, `modifiedPairCorr_closedBall_of_z_only`,
  `modifiedPairCorr_centeredCylinder_of_z_only`, `modifiedPairCorr_tendsto_of_z_only`,
  `modifiedPairCorr_of_linearIsometry_fixing`: finite-volume, thermodynamic-limit, and
  $O(3)$-spherical pair-correlation invariance reductions.

## Source correspondence

* `Note20231128.tex` (`arXiv:2312.03183`):
  - `\label{eq:factorize}`, `\label{eq:A.1}`–`\label{eq:A.4}`,
    `\label{eq:Y}` (lines 1076–1092): `factorizedDist`, `configY`, `partitionPhi`,
    `hardSphereIndicator`, `densityFromW`, `massDensity_factorizedDist`.
  - `\label{eq:PairFunc}`, `\label{eq:A.7}`
    (lines 1094–1108): `modifiedPairCorr`, `pairOmittedIndicator`,
    `hardSphereIndicator_eq_mul_pairOmittedIndicator`, `modifiedPairCorr_symm`.
  - `\label{sec:appB}` (lines 1116–1121, 1145–1148): `configY_isometry`,
    `densityFromW_isometry`, `partitionPhi_isometry_map`, `modifiedPairCorr_isometry_map`,
    `modifiedPairCorr_isometry`, `modifiedPairCorr_densityFromW_isometry`.
  - `\label{sec:appB}` Case I, `\label{eq:g2even}` (lines 1114–1143): `meridianReflect`,
    `modifiedPairCorr_meridianReflect`, `modifiedPairCorr_densityFromW_meridianReflect`.
  - `\label{sec:appB}` Case II, `\label{eq:g2zeven}` (lines 1144–1155): `axialReflect`,
    `modifiedPairCorr_axialReflect`, `modifiedPairCorr_densityFromW_axialReflect`.
  - `\label{sec:ubd}` Case 1 & Case 2a, `\label{sec:bdd}` Case 2b (lines 606–611, 655–661,
    928–936): `modifiedPairCorr_closedBall_of_const`, `modifiedPairCorr_tendsto_of_const`,
    `modifiedPairCorr_closedBall_ideal_tendsto_one`, `modifiedPairCorr_closedBall_of_z_only`,
    `modifiedPairCorr_centeredCylinder_of_z_only`, `modifiedPairCorr_tendsto_of_z_only`,
    `modifiedPairCorr_of_linearIsometry_fixing`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Set Finset
open scoped RealInnerProductSpace

namespace Papers.arxiv_2312_03183

/-! ### Hard-sphere exclusion indicators (`\eqref{eq:A.4}`–`\eqref{eq:A.7}`) -/

/-- $N$-particle hard-sphere exclusion indicator
$\Theta(\bm{X}_1, \dots, \bm{X}_N) =
\prod_{1 \le i < j \le N} \theta(\lVert\bm{X}_i - \bm{X}_j\rVert - \sigma)$
(`\eqref{eq:A.4}`). -/
def hardSphereIndicator (σ : ℝ) {N : ℕ} (X : Fin N → Vec3) : ℝ :=
  ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, heaviside (‖X i - X j‖ - σ)

/-- Pair-omitted hard-sphere exclusion indicator
$\Theta_{(1,2)}(\bm{X}_1, \dots, \bm{X}_N) =
\prod_{1 \le i < j \le N,\, j > 2} \theta(\lVert\bm{X}_i - \bm{X}_j\rVert - \sigma)$
(`\eqref{eq:Theta12}`). -/
def pairOmittedIndicator (σ : ℝ) {N : ℕ} (X : Fin N → Vec3) : ℝ :=
  ∏ i : Fin N, ∏ j ∈ (Finset.Ioi i).filter (fun k : Fin N ↦ 1 < k.1),
    heaviside (‖X i - X j‖ - σ)

/-- Definitional unfolding of `hardSphereIndicator`. -/
theorem hardSphereIndicator_def (σ : ℝ) {N : ℕ} (X : Fin N → Vec3) :
    hardSphereIndicator σ X =
      ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, heaviside (‖X i - X j‖ - σ) := by rfl

/-- Definitional unfolding of `pairOmittedIndicator`. -/
theorem pairOmittedIndicator_def (σ : ℝ) {N : ℕ} (X : Fin N → Vec3) :
    pairOmittedIndicator σ X =
      ∏ i : Fin N, ∏ j ∈ (Finset.Ioi i).filter (fun k : Fin N ↦ 1 < k.1),
        heaviside (‖X i - X j‖ - σ) := by rfl

/-- Exact factorization `\eqref{eq:A.7}` for $N \ge 2$:
$\Theta(\bm{X}_1, \dots, \bm{X}_N) =
\theta(\lVert\bm{X}_1 - \bm{X}_2\rVert - \sigma)\,\Theta_{(1,2)}(\bm{X}_1, \dots, \bm{X}_N)$. -/
theorem hardSphereIndicator_eq_mul_pairOmittedIndicator (σ : ℝ) {N : ℕ} (hN : 2 ≤ N)
    (X : Fin N → Vec3) :
    hardSphereIndicator σ X =
      heaviside (‖X ⟨0, by omega⟩ - X ⟨1, by omega⟩‖ - σ) * pairOmittedIndicator σ X := by
  rw [hardSphereIndicator_def, pairOmittedIndicator_def]
  let i₀ : Fin N := ⟨0, by omega⟩
  let i₁ : Fin N := ⟨1, by omega⟩
  have hsplit : ∀ i : Fin N,
      (∏ j ∈ Finset.Ioi i, heaviside (‖X i - X j‖ - σ)) =
        (∏ j ∈ (Finset.Ioi i).filter (fun k : Fin N ↦ ¬ 1 < k.1),
          heaviside (‖X i - X j‖ - σ)) *
        (∏ j ∈ (Finset.Ioi i).filter (fun k : Fin N ↦ 1 < k.1),
          heaviside (‖X i - X j‖ - σ)) := by
    intro i
    rw [← Finset.prod_filter_mul_prod_filter_not (Finset.Ioi i) (fun k : Fin N ↦ 1 < k.1),
      mul_comm]
  simp_rw [hsplit]
  rw [Finset.prod_mul_distrib]
  congr 1
  have h0 : (Finset.Ioi i₀).filter (fun k : Fin N ↦ ¬ 1 < k.1) = {i₁} := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Ioi, Fin.lt_def, Finset.mem_singleton,
      Fin.ext_iff, i₀, i₁]
    omega
  have hother : ∀ i ∈ (Finset.univ : Finset (Fin N)), i ≠ i₀ →
      (∏ j ∈ (Finset.Ioi i).filter (fun k : Fin N ↦ ¬ 1 < k.1),
        heaviside (‖X i - X j‖ - σ)) = 1 := by
    intro i _ hi
    have hi0 : i.1 ≠ 0 := fun h ↦ hi (Fin.ext h)
    have hemp : (Finset.Ioi i).filter (fun k : Fin N ↦ ¬ 1 < k.1) = ∅ := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_Ioi, Fin.lt_def, Finset.notMem_empty,
        iff_false, not_and, not_not]
      omega
    rw [hemp, Finset.prod_empty]
  rw [Finset.prod_eq_single i₀ (fun i hi hne ↦ hother i hi hne)
      (fun h ↦ (h (Finset.mem_univ _)).elim),
    h0, Finset.prod_singleton]

/-- Isometry invariance of `hardSphereIndicator`. -/
theorem hardSphereIndicator_isometry (σ : ℝ) {N : ℕ} (T : Vec3 ≃ᵢ Vec3) (X : Fin N → Vec3) :
    hardSphereIndicator σ (fun i ↦ T (X i)) = hardSphereIndicator σ X := by
  simp only [hardSphereIndicator_def, ← dist_eq_norm, T.dist_eq]

/-- Isometry invariance of `pairOmittedIndicator`. -/
theorem pairOmittedIndicator_isometry (σ : ℝ) {N : ℕ} (T : Vec3 ≃ᵢ Vec3) (X : Fin N → Vec3) :
    pairOmittedIndicator σ (fun i ↦ T (X i)) = pairOmittedIndicator σ X := by
  simp only [pairOmittedIndicator_def, ← dist_eq_norm, T.dist_eq]

/-! ### Configuration integrals, factorized distribution, and pair correlation -/

/-- Configuration integral $Y(\bm{X}_1)$ over $D^{N-1}$ for $N = M + 1$ particles
(`\eqref{eq:A.1}`). -/
def configY (D : Set Vec3) (σ : ℝ) (w : Vec3 → ℝ) (M : ℕ) (X₁ : Vec3) : ℝ :=
  ∫ Y : Fin M → Vec3,
    (∏ i : Fin M, D.indicator w (Y i)) * hardSphereIndicator σ (Fin.cons X₁ Y)

/-- Definitional unfolding of `configY`. -/
theorem configY_def (D : Set Vec3) (σ : ℝ) (w : Vec3 → ℝ) (M : ℕ) (X₁ : Vec3) :
    configY D σ w M X₁ =
      ∫ Y : Fin M → Vec3,
        (∏ i : Fin M, D.indicator w (Y i)) * hardSphereIndicator σ (Fin.cons X₁ Y) := by rfl

/-- Partition function $\Phi$ over $D^N$ (`\eqref{eq:A.2}`). -/
def partitionPhi (D : Set Vec3) (σ : ℝ) (w : Vec3 → ℝ) (N : ℕ) : ℝ :=
  ∫ X : Fin N → Vec3,
    (∏ i : Fin N, D.indicator w (X i)) * hardSphereIndicator σ X

/-- Definitional unfolding of `partitionPhi`. -/
theorem partitionPhi_def (D : Set Vec3) (σ : ℝ) (w : Vec3 → ℝ) (N : ℕ) :
    partitionPhi D σ w N =
      ∫ X : Fin N → Vec3,
        (∏ i : Fin N, D.indicator w (X i)) * hardSphereIndicator σ X := by rfl

/-- Macroscopic density $\rho(\bm{X}_1) = \frac{m N}{\Phi} w(\bm{X}_1) Y(\bm{X}_1)$ for
$N = M + 1$ particles (`\eqref{eq:Y}`). -/
def densityFromW (D : Set Vec3) (σ m : ℝ) (w : Vec3 → ℝ) (M : ℕ) (X₁ : Vec3) : ℝ :=
  (m * ((M + 1 : ℕ) : ℝ) / partitionPhi D σ w (M + 1)) * w X₁ * configY D σ w M X₁

/-- Definitional unfolding of `densityFromW`. -/
theorem densityFromW_def (D : Set Vec3) (σ m : ℝ) (w : Vec3 → ℝ) (M : ℕ) (X₁ : Vec3) :
    densityFromW D σ m w M X₁ =
      (m * ((M + 1 : ℕ) : ℝ) / partitionPhi D σ w (M + 1)) * w X₁ * configY D σ w M X₁ := by rfl

/-- Factorized one-particle velocity distribution function
$f(\bm{X}_1, \bm{\xi}_1) = \frac{m N}{\Phi} W(\bm{X}_1, \bm{\xi}_1) Y(\bm{X}_1)$ for $N = M + 1$
particles with $w(\bm{X}) = \int_{\mathbb{R}^3} W(\bm{X}, \bm{\xi})\,d\bm{\xi}$
(`\eqref{eq:factorize}`, `\eqref{eq:A.3}`). -/
def factorizedDist (D : Set Vec3) (σ m : ℝ) (W : Vec3 → Vec3 → ℝ) (M : ℕ) (X₁ ξ₁ : Vec3) : ℝ :=
  (m * ((M + 1 : ℕ) : ℝ) / partitionPhi D σ (fun X ↦ ∫ ξ : Vec3, W X ξ) (M + 1)) *
    W X₁ ξ₁ * configY D σ (fun X ↦ ∫ ξ : Vec3, W X ξ) M X₁

/-- Definitional unfolding of `factorizedDist`. -/
theorem factorizedDist_def (D : Set Vec3) (σ m : ℝ) (W : Vec3 → Vec3 → ℝ) (M : ℕ)
    (X₁ ξ₁ : Vec3) :
    factorizedDist D σ m W M X₁ ξ₁ =
      (m * ((M + 1 : ℕ) : ℝ) / partitionPhi D σ (fun X ↦ ∫ ξ : Vec3, W X ξ) (M + 1)) *
        W X₁ ξ₁ * configY D σ (fun X ↦ ∫ ξ : Vec3, W X ξ) M X₁ := by rfl

/-- Velocity integration of the factorized distribution `\eqref{eq:factorize}` recovers the
macroscopic density formula `\eqref{eq:Y}` via `\eqref{eq:A.3}`:
$\int_{\mathbb{R}^3} f(\bm{X}_1, \bm{\xi}_1)\,d\bm{\xi}_1 = \rho(\bm{X}_1)$. -/
theorem massDensity_factorizedDist (D : Set Vec3) (σ m : ℝ) (W : Vec3 → Vec3 → ℝ) (M : ℕ)
    (X₁ : Vec3) :
    massDensity (factorizedDist D σ m W M) X₁ =
      densityFromW D σ m (fun X ↦ ∫ ξ : Vec3, W X ξ) M X₁ := by
  simp only [massDensity_def, factorizedDist_def, densityFromW_def]
  rw [integral_mul_const, integral_const_mul]

/-- Modified Enskog pair correlation function $g_2(\bm{X}_1, \bm{X}_2)$ for $N = M + 2$ particles
(`\eqref{eq:g2}`). -/
def modifiedPairCorr (D : Set Vec3) (σ m : ℝ) (w ρ : Vec3 → ℝ) (M : ℕ) (X₁ X₂ : Vec3) : ℝ :=
  (m ^ 2 * ((M + 2 : ℕ) : ℝ) * ((M + 1 : ℕ) : ℝ) / partitionPhi D σ w (M + 2)) *
    ((w X₁ * w X₂) / (ρ X₁ * ρ X₂)) *
    ∫ Y : Fin M → Vec3,
      (∏ i : Fin M, D.indicator w (Y i)) *
        pairOmittedIndicator σ (Fin.cons X₁ (Fin.cons X₂ Y))

/-- Definitional unfolding of `modifiedPairCorr`. -/
theorem modifiedPairCorr_def (D : Set Vec3) (σ m : ℝ) (w ρ : Vec3 → ℝ) (M : ℕ)
    (X₁ X₂ : Vec3) :
    modifiedPairCorr D σ m w ρ M X₁ X₂ =
      (m ^ 2 * ((M + 2 : ℕ) : ℝ) * ((M + 1 : ℕ) : ℝ) / partitionPhi D σ w (M + 2)) *
        ((w X₁ * w X₂) / (ρ X₁ * ρ X₂)) *
        ∫ Y : Fin M → Vec3,
          (∏ i : Fin M, D.indicator w (Y i)) *
            pairOmittedIndicator σ (Fin.cons X₁ (Fin.cons X₂ Y)) := by rfl

/-- Symmetry $g_2(\bm{X}_1, \bm{X}_2) = g_2(\bm{X}_2, \bm{X}_1)$ of the modified Enskog pair
correlation function (`\eqref{eq:g2}`). -/
theorem modifiedPairCorr_symm (D : Set Vec3) (σ m : ℝ) (w ρ : Vec3 → ℝ) (M : ℕ)
    (X₁ X₂ : Vec3) :
    modifiedPairCorr D σ m w ρ M X₁ X₂ = modifiedPairCorr D σ m w ρ M X₂ X₁ := by
  rw [modifiedPairCorr_def, modifiedPairCorr_def]
  have hpre : (m ^ 2 * ((M + 2 : ℕ) : ℝ) * ((M + 1 : ℕ) : ℝ) / partitionPhi D σ w (M + 2)) *
      ((w X₁ * w X₂) / (ρ X₁ * ρ X₂)) =
      (m ^ 2 * ((M + 2 : ℕ) : ℝ) * ((M + 1 : ℕ) : ℝ) / partitionPhi D σ w (M + 2)) *
      ((w X₂ * w X₁) / (ρ X₂ * ρ X₁)) := by
    ring
  rw [hpre]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun Y ↦ ?_)
  dsimp only
  congr 1
  simp only [pairOmittedIndicator_def]
  set Z₁₂ : Fin (M + 2) → Vec3 := Fin.cons X₁ (Fin.cons X₂ Y)
  set Z₂₁ : Fin (M + 2) → Vec3 := Fin.cons X₂ (Fin.cons X₁ Y)
  have h0 : (∏ j ∈ (Finset.Ioi (0 : Fin (M + 2))).filter (fun k : Fin (M + 2) ↦ 1 < k.1),
      heaviside (‖Z₁₂ 0 - Z₁₂ j‖ - σ)) *
      (∏ j ∈ (Finset.Ioi (1 : Fin (M + 2))).filter (fun k : Fin (M + 2) ↦ 1 < k.1),
        heaviside (‖Z₁₂ 1 - Z₁₂ j‖ - σ)) =
      (∏ j ∈ (Finset.Ioi (0 : Fin (M + 2))).filter (fun k : Fin (M + 2) ↦ 1 < k.1),
        heaviside (‖Z₂₁ 0 - Z₂₁ j‖ - σ)) *
      (∏ j ∈ (Finset.Ioi (1 : Fin (M + 2))).filter (fun k : Fin (M + 2) ↦ 1 < k.1),
        heaviside (‖Z₂₁ 1 - Z₂₁ j‖ - σ)) := by
    have hf0 : (Finset.Ioi (0 : Fin (M + 2))).filter (fun k : Fin (M + 2) ↦ 1 < k.1) =
        (Finset.Ioi (1 : Fin (M + 2))).filter (fun k : Fin (M + 2) ↦ 1 < k.1) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_Ioi, Fin.lt_def, Fin.val_zero, Fin.val_one]
      omega
    rw [hf0, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_Ioi, Fin.lt_def] at hj
    revert hj
    refine Fin.cases ?_ (fun k ↦ Fin.cases ?_ (fun l ↦ ?_) k) j
    · simp
    · simp
    · intro _
      dsimp only [Z₁₂, Z₂₁, Fin.cons_zero, Fin.cons_succ]
      change heaviside (‖X₁ - Y l‖ - σ) * heaviside (‖X₂ - Y l‖ - σ) =
        heaviside (‖X₂ - Y l‖ - σ) * heaviside (‖X₁ - Y l‖ - σ)
      exact mul_comm _ _
  conv_lhs => rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
  conv_rhs => rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
  simp only [Fin.succ_zero_eq_one]
  rw [← mul_assoc, ← mul_assoc, h0]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j hj ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_Ioi, Fin.lt_def] at hj
  revert hj
  refine Fin.cases ?_ (fun k ↦ Fin.cases ?_ (fun l ↦ ?_) k) j
  · simp
  · simp
  · intro _
    dsimp only [Z₁₂, Z₂₁, Fin.cons_succ]
    rfl

/-! ### General Euclidean isometry invariance propagation -/

private lemma isometryEquiv_measurePreserving (T : Vec3 ≃ᵢ Vec3) :
    MeasurePreserving T volume volume := by
  rw [← T.coeFn_toRealAffineIsometryEquiv]
  exact T.toRealAffineIsometryEquiv.measurePreserving

/-- Any Euclidean isometry preserving $D$ and $w$ leaves the configuration integral $Y(\bm{X}_1)$
invariant (`Note20231128.tex`, lines 1116–1121, 1145–1148). -/
theorem configY_isometry {D : Set Vec3} {w : Vec3 → ℝ} (T : Vec3 ≃ᵢ Vec3)
    (hD : ∀ Y : Vec3, Y ∈ D ↔ T Y ∈ D) (hw : ∀ Y : Vec3, w (T Y) = w Y)
    (σ : ℝ) (M : ℕ) (X₁ : Vec3) :
    configY D σ w M (T X₁) = configY D σ w M X₁ := by
  rw [configY_def, configY_def]
  let Φ : (Fin M → Vec3) ≃ᵐ (Fin M → Vec3) :=
    MeasurableEquiv.piCongrRight (fun _ ↦ T.toHomeomorph.toMeasurableEquiv)
  have hΦ_eq : (Φ : (Fin M → Vec3) → Fin M → Vec3) = fun Y i ↦ T (Y i) := rfl
  have hΦ_mp : MeasurePreserving Φ volume volume := by
    rw [hΦ_eq]
    exact volume_preserving_pi (fun _ ↦ isometryEquiv_measurePreserving T)
  rw [← hΦ_mp.integral_comp' (fun Y : Fin M → Vec3 ↦
    (∏ i : Fin M, D.indicator w (Y i)) * hardSphereIndicator σ (Fin.cons (T X₁) Y))]
  refine integral_congr_ae (ae_of_all _ fun Y ↦ ?_)
  dsimp only
  rw [hΦ_eq]
  congr 1
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    by_cases hi : Y i ∈ D
    · rw [indicator_of_mem ((hD (Y i)).mp hi), indicator_of_mem hi, hw (Y i)]
    · rw [indicator_of_notMem (fun h ↦ hi ((hD (Y i)).mpr h)), indicator_of_notMem hi]
  · have hvec : Fin.cons (α := fun _ ↦ Vec3) (T X₁) (fun i ↦ T (Y i)) =
        fun j ↦ T (Fin.cons (α := fun _ ↦ Vec3) X₁ Y j) := by
      ext j
      exact Fin.cases rfl (fun _ ↦ rfl) j
    rw [hvec]
    exact hardSphereIndicator_isometry σ T (Fin.cons X₁ Y)

/-- Any Euclidean isometry preserving $D$ and $w$ leaves the macroscopic density $\rho(\bm{X}_1)$
defined by `\eqref{eq:Y}` invariant (`Note20231128.tex`, lines 1120–1121, 1147). -/
theorem densityFromW_isometry {D : Set Vec3} {w : Vec3 → ℝ} (T : Vec3 ≃ᵢ Vec3)
    (hD : ∀ Y : Vec3, Y ∈ D ↔ T Y ∈ D) (hw : ∀ Y : Vec3, w (T Y) = w Y)
    (σ m : ℝ) (M : ℕ) (X₁ : Vec3) :
    densityFromW D σ m w M (T X₁) = densityFromW D σ m w M X₁ := by
  rw [densityFromW_def, densityFromW_def, hw X₁, configY_isometry T hD hw σ M X₁]

/-- Any Euclidean isometry mapping $D_1$ onto $D_2$ and preserving $w$ leaves the partition
function $\Phi$ invariant (`\eqref{eq:A.2}`). -/
theorem partitionPhi_isometry_map {D₁ D₂ : Set Vec3} {w : Vec3 → ℝ} (T : Vec3 ≃ᵢ Vec3)
    (hD : ∀ Y : Vec3, Y ∈ D₁ ↔ T Y ∈ D₂) (hw : ∀ Y : Vec3, w (T Y) = w Y) (σ : ℝ) (N : ℕ) :
    partitionPhi D₂ σ w N = partitionPhi D₁ σ w N := by
  rw [partitionPhi_def, partitionPhi_def]
  let Φ : (Fin N → Vec3) ≃ᵐ (Fin N → Vec3) :=
    MeasurableEquiv.piCongrRight (fun _ ↦ T.toHomeomorph.toMeasurableEquiv)
  have hΦ_eq : (Φ : (Fin N → Vec3) → Fin N → Vec3) = fun Y i ↦ T (Y i) := rfl
  have hΦ_mp : MeasurePreserving Φ volume volume := by
    rw [hΦ_eq]
    exact volume_preserving_pi (fun _ ↦ isometryEquiv_measurePreserving T)
  rw [← hΦ_mp.integral_comp' (fun X : Fin N → Vec3 ↦
    (∏ i : Fin N, D₂.indicator w (X i)) * hardSphereIndicator σ X)]
  refine integral_congr_ae (ae_of_all _ fun X ↦ ?_)
  dsimp only
  rw [hΦ_eq]
  congr 1
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    by_cases hi : X i ∈ D₁
    · rw [indicator_of_mem ((hD (X i)).mp hi), indicator_of_mem hi, hw (X i)]
    · rw [indicator_of_notMem (fun h ↦ hi ((hD (X i)).mpr h)), indicator_of_notMem hi]
  · exact hardSphereIndicator_isometry σ T X

/-- Any Euclidean isometry mapping $D_1$ onto $D_2$ and preserving $w$ and $\rho$ identifies
$g_2$ on $D_2$ at $(T\bm{X}_1, T\bm{X}_2)$ with $g_2$ on $D_1$ at $(\bm{X}_1, \bm{X}_2)$
(`\eqref{eq:g2}`). -/
theorem modifiedPairCorr_isometry_map {D₁ D₂ : Set Vec3} {w ρ : Vec3 → ℝ} (T : Vec3 ≃ᵢ Vec3)
    (hD : ∀ Y : Vec3, Y ∈ D₁ ↔ T Y ∈ D₂) (hw : ∀ Y : Vec3, w (T Y) = w Y)
    (hρ : ∀ Y : Vec3, ρ (T Y) = ρ Y) (σ m : ℝ) (M : ℕ) (X₁ X₂ : Vec3) :
    modifiedPairCorr D₂ σ m w ρ M (T X₁) (T X₂) = modifiedPairCorr D₁ σ m w ρ M X₁ X₂ := by
  rw [modifiedPairCorr_def, modifiedPairCorr_def, partitionPhi_isometry_map T hD hw σ (M + 2),
    hw X₁, hw X₂, hρ X₁, hρ X₂]
  congr 1
  let Φ : (Fin M → Vec3) ≃ᵐ (Fin M → Vec3) :=
    MeasurableEquiv.piCongrRight (fun _ ↦ T.toHomeomorph.toMeasurableEquiv)
  have hΦ_eq : (Φ : (Fin M → Vec3) → Fin M → Vec3) = fun Y i ↦ T (Y i) := rfl
  have hΦ_mp : MeasurePreserving Φ volume volume := by
    rw [hΦ_eq]
    exact volume_preserving_pi (fun _ ↦ isometryEquiv_measurePreserving T)
  rw [← hΦ_mp.integral_comp' (fun Y : Fin M → Vec3 ↦
    (∏ i : Fin M, D₂.indicator w (Y i)) *
      pairOmittedIndicator σ (Fin.cons (T X₁) (Fin.cons (T X₂) Y)))]
  refine integral_congr_ae (ae_of_all _ fun Y ↦ ?_)
  dsimp only
  rw [hΦ_eq]
  congr 1
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    by_cases hi : Y i ∈ D₁
    · rw [indicator_of_mem ((hD (Y i)).mp hi), indicator_of_mem hi, hw (Y i)]
    · rw [indicator_of_notMem (fun h ↦ hi ((hD (Y i)).mpr h)), indicator_of_notMem hi]
  · have hvec : Fin.cons (α := fun _ ↦ Vec3) (T X₁)
        (Fin.cons (α := fun _ ↦ Vec3) (T X₂) (fun i ↦ T (Y i))) =
        fun j ↦ T (Fin.cons (α := fun _ ↦ Vec3) X₁ (Fin.cons (α := fun _ ↦ Vec3) X₂ Y) j) := by
      ext j
      exact Fin.cases rfl (fun k ↦ Fin.cases rfl (fun _ ↦ rfl) k) j
    rw [hvec]
    exact pairOmittedIndicator_isometry σ T (Fin.cons X₁ (Fin.cons X₂ Y))

/-- Any Euclidean isometry preserving $D$, $w$, and $\rho$ leaves the modified Enskog pair
correlation function $g_2(\bm{X}_1, \bm{X}_2)$ invariant (`\eqref{eq:g2}`). -/
theorem modifiedPairCorr_isometry {D : Set Vec3} {w ρ : Vec3 → ℝ} (T : Vec3 ≃ᵢ Vec3)
    (hD : ∀ Y : Vec3, Y ∈ D ↔ T Y ∈ D) (hw : ∀ Y : Vec3, w (T Y) = w Y)
    (hρ : ∀ Y : Vec3, ρ (T Y) = ρ Y) (σ m : ℝ) (M : ℕ) (X₁ X₂ : Vec3) :
    modifiedPairCorr D σ m w ρ M (T X₁) (T X₂) = modifiedPairCorr D σ m w ρ M X₁ X₂ :=
  modifiedPairCorr_isometry_map T hD hw hρ σ m M X₁ X₂

/-- Specialization of `modifiedPairCorr_isometry` to $\rho = \mathrm{densityFromW}$, deriving
invariance of $\rho$ directly from invariance of $D$ and $w$. -/
theorem modifiedPairCorr_densityFromW_isometry {D : Set Vec3} {w : Vec3 → ℝ} {K : ℕ}
    (T : Vec3 ≃ᵢ Vec3) (hD : ∀ Y : Vec3, Y ∈ D ↔ T Y ∈ D)
    (hw : ∀ Y : Vec3, w (T Y) = w Y) (σ m : ℝ) (M : ℕ) (X₁ X₂ : Vec3) :
    modifiedPairCorr D σ m w (densityFromW D σ m w K) M (T X₁) (T X₂) =
      modifiedPairCorr D σ m w (densityFromW D σ m w K) M X₁ X₂ :=
  modifiedPairCorr_isometry T hD hw (densityFromW_isometry T hD hw σ m K) σ m M X₁ X₂

/-! ### Householder reflection helper and Case I: Meridian plane reflection (`\eqref{eq:g2even}`) -/

private def householderUnit (v : Vec3) (hv : ‖v‖ = 1) : Vec3 ≃ₗᵢ[ℝ] Vec3 where
  toLinearEquiv :=
    { toFun := fun Y ↦ Y - (2 * ⟪Y, v⟫) • v
      map_add' := fun Y Z ↦ by
        rw [inner_add_left, mul_add, add_smul]
        abel
      map_smul' := fun r Y ↦ by
        rw [inner_smul_left, conj_trivial, RingHom.id_apply, smul_sub, smul_smul]
        ring_nf
      invFun := fun Y ↦ Y - (2 * ⟪Y, v⟫) • v
      left_inv := fun Y ↦ by
        dsimp only
        have hv2 : ⟪v, v⟫ = 1 := by
          rw [real_inner_self_eq_norm_sq, hv, one_pow]
        rw [inner_sub_left, inner_smul_left, conj_trivial, hv2]
        have hc : 2 * (⟪Y, v⟫ - 2 * ⟪Y, v⟫ * 1) = -(2 * ⟪Y, v⟫) := by ring
        rw [hc, neg_smul, sub_neg_eq_add, sub_add_cancel]
      right_inv := fun Y ↦ by
        dsimp only
        have hv2 : ⟪v, v⟫ = 1 := by
          rw [real_inner_self_eq_norm_sq, hv, one_pow]
        rw [inner_sub_left, inner_smul_left, conj_trivial, hv2]
        have hc : 2 * (⟪Y, v⟫ - 2 * ⟪Y, v⟫ * 1) = -(2 * ⟪Y, v⟫) := by ring
        rw [hc, neg_smul, sub_neg_eq_add, sub_add_cancel] }
  norm_map' := fun Y ↦ by
    change ‖Y - (2 * ⟪Y, v⟫) • v‖ = ‖Y‖
    have hv2 : ⟪v, v⟫ = 1 := by
      rw [real_inner_self_eq_norm_sq, hv, one_pow]
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right, hv2,
      real_inner_comm v Y]
    simp only [conj_trivial]
    ring

private lemma householderUnit_apply (v : Vec3) (hv : ‖v‖ = 1) (Y : Vec3) :
    householderUnit v hv Y = Y - (2 * ⟪Y, v⟫) • v := rfl

private def meridianNormal (X₁ : Vec3) : Vec3 :=
  let r : ℝ := Real.sqrt (X₁ 0 ^ 2 + X₁ 1 ^ 2)
  if r = 0 then eY else WithLp.toLp 2 ![-(X₁ 1) / r, X₁ 0 / r, 0]

private lemma norm_meridianNormal (X₁ : Vec3) : ‖meridianNormal X₁‖ = 1 := by
  dsimp [meridianNormal]
  split_ifs with hr
  · exact norm_eY
  · rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, norm_sq_vec3_eq]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, zero_pow (by decide : 2 ≠ 0), add_zero]
    have hsq : Real.sqrt (X₁ 0 ^ 2 + X₁ 1 ^ 2) ^ 2 = X₁ 0 ^ 2 + X₁ 1 ^ 2 :=
      Real.sq_sqrt (by positivity)
    have hsum_ne : X₁ 0 ^ 2 + X₁ 1 ^ 2 ≠ 0 := by
      rw [← hsq]
      exact pow_ne_zero 2 hr
    calc (-(X₁ 1) / Real.sqrt (X₁ 0 ^ 2 + X₁ 1 ^ 2)) ^ 2 +
          (X₁ 0 / Real.sqrt (X₁ 0 ^ 2 + X₁ 1 ^ 2)) ^ 2
        = (X₁ 0 ^ 2 + X₁ 1 ^ 2) / Real.sqrt (X₁ 0 ^ 2 + X₁ 1 ^ 2) ^ 2 := by ring
      _ = 1 := by rw [hsq, div_self hsum_ne]

private lemma inner_self_meridianNormal (X₁ : Vec3) : ⟪X₁, meridianNormal X₁⟫ = 0 := by
  dsimp [meridianNormal]
  split_ifs with hr
  · have hsum : X₁ 0 ^ 2 + X₁ 1 ^ 2 = 0 :=
      (Real.sqrt_eq_zero (by positivity)).mp hr
    have h0 : X₁ 0 = 0 := sq_eq_zero_iff.mp (by linarith [sq_nonneg (X₁ 0), sq_nonneg (X₁ 1)])
    have h1 : X₁ 1 = 0 := sq_eq_zero_iff.mp (by linarith [sq_nonneg (X₁ 0), sq_nonneg (X₁ 1)])
    simp [inner_vec3_eq, h0, h1]
  · simp only [inner_vec3_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, mul_zero, add_zero]
    ring

private lemma inner_eZ_meridianNormal (X₁ : Vec3) : ⟪eZ, meridianNormal X₁⟫ = 0 := by
  dsimp [meridianNormal]
  split_ifs <;>
    simp [inner_vec3_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]

/-- Isometric reflection across the meridian plane spanned by $\bm{X}_1$ and $\bm{e}_z$
(mapping cylindrical coordinates $(P, \phi, z) \mapsto (P, 2\phi_1 - \phi, z)$). -/
def meridianReflect (X₁ : Vec3) : Vec3 ≃ₗᵢ[ℝ] Vec3 :=
  householderUnit (meridianNormal X₁) (norm_meridianNormal X₁)

@[simp] theorem meridianReflect_self (X₁ : Vec3) :
    meridianReflect X₁ X₁ = X₁ := by
  rw [meridianReflect, householderUnit_apply, inner_self_meridianNormal]
  simp

/-- Meridian reflection preserves both the squared cylindrical radius $x^2 + y^2$ and the axial
coordinate $z$. -/
theorem meridianReflect_preserves_cylindrical (X₁ Y : Vec3) :
    (meridianReflect X₁ Y) 0 ^ 2 + (meridianReflect X₁ Y) 1 ^ 2 = Y 0 ^ 2 + Y 1 ^ 2 ∧
    (meridianReflect X₁ Y) 2 = Y 2 := by
  have hz : (meridianReflect X₁ Y) 2 = Y 2 := by
    have h2 : ⟪eZ, meridianReflect X₁ Y⟫ = ⟪eZ, Y⟫ := by
      rw [meridianReflect, householderUnit_apply, inner_sub_right, inner_smul_right,
        inner_eZ_meridianNormal, mul_zero, sub_zero]
    simpa [inner_vec3_eq] using h2
  refine ⟨?_, hz⟩
  have hnorm : ‖meridianReflect X₁ Y‖ ^ 2 = ‖Y‖ ^ 2 := by
    rw [(meridianReflect X₁).norm_map]
  rw [norm_sq_vec3_eq, norm_sq_vec3_eq, hz] at hnorm
  linarith

/-- Explicit Householder action of `meridianReflect X₁` when `(X₁ 0, X₁ 1) = (P c, P s)` with
`P > 0` and `c^2 + s^2 = 1`. -/
theorem meridianReflect_of_xy {X₁ : Vec3} {P c s : ℝ} (hP : 0 < P) (hcs : c ^ 2 + s ^ 2 = 1)
    (h0 : X₁ 0 = P * c) (h1 : X₁ 1 = P * s) (Y : Vec3) :
    meridianReflect X₁ Y =
      Y - (2 * ⟪Y, WithLp.toLp 2 ![-s, c, 0]⟫) • (WithLp.toLp 2 ![-s, c, 0] : Vec3) := by
  rw [meridianReflect, householderUnit_apply]
  have hr : Real.sqrt (X₁ 0 ^ 2 + X₁ 1 ^ 2) = P := by
    have hsum : X₁ 0 ^ 2 + X₁ 1 ^ 2 = P ^ 2 := by
      rw [h0, h1]
      calc (P * c) ^ 2 + (P * s) ^ 2 = P ^ 2 * (c ^ 2 + s ^ 2) := by ring
        _ = P ^ 2 := by rw [hcs, mul_one]
    rw [hsum, Real.sqrt_sq hP.le]
  have hnorm_eq : meridianNormal X₁ = WithLp.toLp 2 ![-s, c, 0] := by
    dsimp [meridianNormal]
    split_ifs with hzero
    · exfalso; linarith
    · rw [hr, h0, h1]
      apply vec3_ext <;>
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.tail_cons, Matrix.head_cons] <;>
        field_simp [hP.ne']
  rw [hnorm_eq]

/-- Azimuthal reflection symmetry of the modified Enskog pair correlation function
(`\eqref{eq:g2even}`): when $D$, $w$, and $\rho$ are invariant under meridian reflections,
$g_2(\bm{X}_1, \bm{X}_2) = g_2(\bm{X}_1, \mathrm{meridianReflect}\,\bm{X}_1\,\bm{X}_2)$. -/
theorem modifiedPairCorr_meridianReflect {D : Set Vec3} {w ρ : Vec3 → ℝ}
    (hD : ∀ X₁ Y : Vec3, Y ∈ D ↔ meridianReflect X₁ Y ∈ D)
    (hw : ∀ X₁ Y : Vec3, w (meridianReflect X₁ Y) = w Y)
    (hρ : ∀ X₁ Y : Vec3, ρ (meridianReflect X₁ Y) = ρ Y)
    (σ m : ℝ) (M : ℕ) (X₁ X₂ : Vec3) :
    modifiedPairCorr D σ m w ρ M X₁ (meridianReflect X₁ X₂) =
      modifiedPairCorr D σ m w ρ M X₁ X₂ := by
  have h := modifiedPairCorr_isometry (meridianReflect X₁).toIsometryEquiv
    (hD X₁) (hw X₁) (hρ X₁) σ m M X₁ X₂
  simpa [meridianReflect_self] using h

/-- Specialization of `modifiedPairCorr_meridianReflect` to $\rho = \mathrm{densityFromW}$,
deriving meridian invariance of $\rho$ directly from invariance of $D$ and $w$. -/
theorem modifiedPairCorr_densityFromW_meridianReflect {D : Set Vec3} {w : Vec3 → ℝ} {K : ℕ}
    (hD : ∀ X₁ Y : Vec3, Y ∈ D ↔ meridianReflect X₁ Y ∈ D)
    (hw : ∀ X₁ Y : Vec3, w (meridianReflect X₁ Y) = w Y)
    (σ m : ℝ) (M : ℕ) (X₁ X₂ : Vec3) :
    modifiedPairCorr D σ m w (densityFromW D σ m w K) M X₁ (meridianReflect X₁ X₂) =
      modifiedPairCorr D σ m w (densityFromW D σ m w K) M X₁ X₂ :=
  modifiedPairCorr_meridianReflect hD hw
    (fun X₁ ↦ densityFromW_isometry (meridianReflect X₁).toIsometryEquiv (hD X₁) (hw X₁) σ m K)
    σ m M X₁ X₂

/-! ### Case II: Axial reflection symmetry (`\eqref{eq:g2zeven}`) -/

/-- Isometric reflection across the plane $z = z_1$ normal to the $z$-axis:
$(x, y, z) \mapsto (x, y, 2 z_1 - z)$. -/
def axialReflect (z₁ : ℝ) : Vec3 ≃ᵢ Vec3 where
  toEquiv :=
    { toFun := fun Y ↦ WithLp.toLp 2 ![Y 0, Y 1, 2 * z₁ - Y 2]
      invFun := fun Y ↦ WithLp.toLp 2 ![Y 0, Y 1, 2 * z₁ - Y 2]
      left_inv := fun Y ↦ by
        apply vec3_ext <;>
          simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.tail_cons, Matrix.head_cons]
      right_inv := fun Y ↦ by
        apply vec3_ext <;>
          simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.tail_cons, Matrix.head_cons] }
  isometry_toFun := Isometry.of_dist_eq fun Y Z ↦ by
    rw [dist_eq_norm, dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      norm_sq_vec3_eq, norm_sq_vec3_eq]
    simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]
    ring

/-- Definitional evaluation of `axialReflect`. -/
theorem axialReflect_apply (z₁ : ℝ) (Y : Vec3) :
    axialReflect z₁ Y = WithLp.toLp 2 ![Y 0, Y 1, 2 * z₁ - Y 2] := by rfl

@[simp] theorem axialReflect_self (X₁ : Vec3) :
    axialReflect (X₁ 2) X₁ = X₁ := by
  rw [axialReflect_apply]
  apply vec3_ext
  · rfl
  · rfl
  · simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    ring

/-- Axial reflection symmetry of the modified Enskog pair correlation function
(`\eqref{eq:g2zeven}`): when $D$, $w$, and $\rho$ are invariant under reflection across the plane
$z = (X_1)_z$,
$g_2(\bm{X}_1, \bm{X}_2) = g_2(\bm{X}_1, \mathrm{axialReflect}\,(X_1)_z\,\bm{X}_2)$. -/
theorem modifiedPairCorr_axialReflect {D : Set Vec3} {w ρ : Vec3 → ℝ}
    (σ m : ℝ) (M : ℕ) (X₁ X₂ : Vec3)
    (hD : ∀ Y : Vec3, Y ∈ D ↔ axialReflect (X₁ 2) Y ∈ D)
    (hw : ∀ Y : Vec3, w (axialReflect (X₁ 2) Y) = w Y)
    (hρ : ∀ Y : Vec3, ρ (axialReflect (X₁ 2) Y) = ρ Y) :
    modifiedPairCorr D σ m w ρ M X₁ (axialReflect (X₁ 2) X₂) =
      modifiedPairCorr D σ m w ρ M X₁ X₂ := by
  have h := modifiedPairCorr_isometry (axialReflect (X₁ 2)) hD hw hρ σ m M X₁ X₂
  simpa [axialReflect_self] using h

/-- Specialization of `modifiedPairCorr_axialReflect` to $\rho = \mathrm{densityFromW}$,
deriving invariance of $\rho$ across $z = (X_1)_z$ directly from $D$ and $w$. -/
theorem modifiedPairCorr_densityFromW_axialReflect {D : Set Vec3} {w : Vec3 → ℝ} {K : ℕ}
    (σ m : ℝ) (M : ℕ) (X₁ X₂ : Vec3)
    (hD : ∀ Y : Vec3, Y ∈ D ↔ axialReflect (X₁ 2) Y ∈ D)
    (hw : ∀ Y : Vec3, w (axialReflect (X₁ 2) Y) = w Y) :
    modifiedPairCorr D σ m w (densityFromW D σ m w K) M X₁ (axialReflect (X₁ 2) X₂) =
      modifiedPairCorr D σ m w (densityFromW D σ m w K) M X₁ X₂ :=
  modifiedPairCorr_axialReflect σ m M X₁ X₂ hD hw
    (densityFromW_isometry (axialReflect (X₁ 2)) hD hw σ m K)

/-! ### Symmetry reductions for Section 4 domain configurations -/

private lemma norm_inv_smul_sub_eq_one {a b : Vec3} (h : a ≠ b) :
    ‖(‖a - b‖⁻¹) • (a - b)‖ = 1 := by
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr h))]

private def unitVecSwap (a b : Vec3) : Vec3 ≃ₗᵢ[ℝ] Vec3 :=
  if h : a = b then
    LinearIsometryEquiv.refl ℝ Vec3
  else
    householderUnit ((‖a - b‖⁻¹) • (a - b)) (norm_inv_smul_sub_eq_one h)

private lemma unitVecSwap_apply_left {a b : Vec3} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    unitVecSwap a b a = b := by
  dsimp [unitVecSwap]
  split_ifs with h
  · exact h
  · rw [householderUnit_apply]
    set u : Vec3 := a - b
    have hu : u ≠ 0 := sub_ne_zero.mpr h
    have hnorm_ne : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu
    have ha2 : ⟪a, a⟫ = 1 := by rw [real_inner_self_eq_norm_sq, ha, one_pow]
    have hb2 : ⟪b, b⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hb, one_pow]
    have hu2 : ‖u‖ ^ 2 = 2 * ⟪a, u⟫ := by
      rw [← real_inner_self_eq_norm_sq]
      dsimp only [u]
      rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_comm a b]
      linarith [ha2, hb2]
    have hcoeff : 2 * ⟪a, (‖u‖⁻¹) • u⟫ * ‖u‖⁻¹ = 1 := by
      rw [inner_smul_right]
      have h1 : 2 * (‖u‖⁻¹ * ⟪a, u⟫) * ‖u‖⁻¹ = (2 * ⟪a, u⟫) / ‖u‖ ^ 2 := by ring
      rw [h1, ← hu2, div_self (pow_ne_zero 2 hnorm_ne)]
    rw [smul_smul, hcoeff, one_smul]
    dsimp only [u]
    abel

/-- Compact finite vertical cylinder centered at $\bm{X}$ with radius $R_{\mathrm{cyl}}$ and
axial half-height $L$. -/
def centeredCylinder (X : Vec3) (R_cyl L : ℝ) : Set Vec3 :=
  {Y : Vec3 | (Y 0 - X 0) ^ 2 + (Y 1 - X 1) ^ 2 ≤ R_cyl ^ 2 ∧ |Y 2 - X 2| ≤ L}

theorem centeredCylinder_def (X : Vec3) (R_cyl L : ℝ) :
    centeredCylinder X R_cyl L =
      {Y : Vec3 | (Y 0 - X 0) ^ 2 + (Y 1 - X 1) ^ 2 ≤ R_cyl ^ 2 ∧ |Y 2 - X 2| ≤ L} := by rfl

@[simp] theorem mem_centeredCylinder_iff {X Y : Vec3} {R_cyl L : ℝ} :
    Y ∈ centeredCylinder X R_cyl L ↔
      (Y 0 - X 0) ^ 2 + (Y 1 - X 1) ^ 2 ≤ R_cyl ^ 2 ∧ |Y 2 - X 2| ≤ L := Iff.rfl

theorem isCompact_centeredCylinder (X : Vec3) (R_cyl L : ℝ) :
    IsCompact (centeredCylinder X R_cyl L) := by
  refine Metric.isCompact_iff_isClosed_bounded.mpr ⟨?_, ?_⟩
  · have hcoord : ∀ i : Fin 3, Continuous fun Y : Vec3 ↦ Y i :=
      fun i ↦ PiLp.continuous_apply 2 (fun _ ↦ ℝ) i
    have hc1 : Continuous fun Y : Vec3 ↦ (Y 0 - X 0) ^ 2 + (Y 1 - X 1) ^ 2 :=
      ((hcoord 0).sub continuous_const |>.pow 2).add ((hcoord 1).sub continuous_const |>.pow 2)
    have hc2 : Continuous fun Y : Vec3 ↦ |Y 2 - X 2| :=
      ((hcoord 2).sub continuous_const).abs
    exact (isClosed_Iic.preimage hc1).inter (isClosed_Iic.preimage hc2)
  · refine (Metric.isBounded_closedBall (x := X) (r := |R_cyl| + |L|)).subset fun Y hY ↦ ?_
    obtain ⟨hr, hz⟩ := mem_centeredCylinder_iff.mp hY
    rw [Metric.mem_closedBall, dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) (by positivity),
      norm_sq_vec3_eq]
    have hzsq : (Y 2 - X 2) ^ 2 ≤ L ^ 2 := by
      rw [← sq_abs (Y 2 - X 2)]; exact sq_le_sq' (by linarith [abs_nonneg (Y 2 - X 2)]) hz
    have hxy : (Y 0 - X 0) ^ 2 + (Y 1 - X 1) ^ 2 + (Y 2 - X 2) ^ 2 ≤
        R_cyl ^ 2 + L ^ 2 := add_le_add hr hzsq
    have hRL : R_cyl ^ 2 + L ^ 2 ≤ (|R_cyl| + |L|) ^ 2 := by
      rw [← sq_abs R_cyl, ← sq_abs L]
      nlinarith [abs_nonneg R_cyl, abs_nonneg L]
    exact hxy.trans hRL

theorem centeredCylinder_axialReflect (X₁ : Vec3) (R_cyl L : ℝ) (Y : Vec3) :
    Y ∈ centeredCylinder X₁ R_cyl L ↔ axialReflect (X₁ 2) Y ∈ centeredCylinder X₁ R_cyl L := by
  simp only [mem_centeredCylinder_iff, axialReflect_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  have h2 : |2 * X₁ 2 - Y 2 - X₁ 2| = |Y 2 - X₁ 2| := by
    rw [show 2 * X₁ 2 - Y 2 - X₁ 2 = -(Y 2 - X₁ 2) by ring, abs_neg]
  rw [h2]

private lemma measurable_heaviside : Measurable heaviside := by
  rw [show heaviside = fun x : ℝ ↦ if 0 ≤ x then (1 : ℝ) else 0 from
    funext fun x ↦ heaviside_def x]
  exact Measurable.ite measurableSet_Ici measurable_const measurable_const

private lemma hardSphereIndicator_nonneg (σ : ℝ) {N : ℕ} (X : Fin N → Vec3) :
    0 ≤ hardSphereIndicator σ X :=
  Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ heaviside_nonneg _

private lemma hardSphereIndicator_le_one (σ : ℝ) {N : ℕ} (X : Fin N → Vec3) :
    hardSphereIndicator σ X ≤ 1 :=
  Finset.prod_le_one₀ (fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ heaviside_nonneg _)
    fun _ _ ↦ Finset.prod_le_one₀ (fun _ _ ↦ heaviside_nonneg _) fun _ _ ↦ heaviside_le_one _

private lemma pairOmittedIndicator_nonneg (σ : ℝ) {N : ℕ} (X : Fin N → Vec3) :
    0 ≤ pairOmittedIndicator σ X :=
  Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ heaviside_nonneg _

private lemma pairOmittedIndicator_le_one (σ : ℝ) {N : ℕ} (X : Fin N → Vec3) :
    pairOmittedIndicator σ X ≤ 1 :=
  Finset.prod_le_one₀ (fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ heaviside_nonneg _)
    fun _ _ ↦ Finset.prod_le_one₀ (fun _ _ ↦ heaviside_nonneg _) fun _ _ ↦ heaviside_le_one _

private lemma measurable_hardSphereIndicator (σ : ℝ) (N : ℕ) :
    Measurable (hardSphereIndicator σ (N := N)) := by
  refine Finset.measurable_prod _ fun i _ ↦ Finset.measurable_prod _ fun j _ ↦ ?_
  exact measurable_heaviside.comp
    (((continuous_apply i).sub (continuous_apply j)).norm.sub continuous_const).measurable

private lemma measurable_pairOmittedIndicator (σ : ℝ) (N : ℕ) :
    Measurable (pairOmittedIndicator σ (N := N)) := by
  refine Finset.measurable_prod _ fun i _ ↦ Finset.measurable_prod _ fun j _ ↦ ?_
  exact measurable_heaviside.comp
    (((continuous_apply i).sub (continuous_apply j)).norm.sub continuous_const).measurable

private lemma heaviside_sub_of_balls {σ r : ℝ} {x y px py : Vec3}
    (hx : x ∈ Metric.ball px r) (hy : y ∈ Metric.ball py r) (hsep : σ + 2 * r ≤ ‖px - py‖) :
    heaviside (‖x - y‖ - σ) = 1 := by
  have hxp : ‖px - x‖ < r := by
    rw [norm_sub_rev]; simpa [Metric.mem_ball, dist_eq_norm] using hx
  have hyp : ‖y - py‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hy
  have htri : ‖px - py‖ ≤ ‖px - x‖ + ‖x - y‖ + ‖y - py‖ := by
    calc ‖px - py‖ = ‖(px - x) + ((x - y) + (y - py))‖ := by abel_nf
      _ ≤ ‖px - x‖ + ‖(x - y) + (y - py)‖ := norm_add_le _ _
      _ ≤ ‖px - x‖ + (‖x - y‖ + ‖y - py‖) :=
        (add_le_add_right (norm_add_le _ _) _).trans_eq' (by ring)
      _ = ‖px - x‖ + ‖x - y‖ + ‖y - py‖ := by ring
  exact heaviside_of_nonneg (by linarith)

private lemma heaviside_point_ball {σ r : ℝ} {x y py : Vec3}
    (hy : y ∈ Metric.ball py r) (hsep : σ + r ≤ ‖x - py‖) :
    heaviside (‖x - y‖ - σ) = 1 := by
  have hyp : ‖py - y‖ < r := by
    rw [norm_sub_rev]; simpa [Metric.mem_ball, dist_eq_norm] using hy
  have htri : ‖x - py‖ ≤ ‖x - y‖ + ‖py - y‖ := by
    calc ‖x - py‖ = ‖(x - y) + (y - py)‖ := by abel_nf
      _ ≤ ‖x - y‖ + ‖y - py‖ := norm_add_le _ _
      _ = ‖x - y‖ + ‖py - y‖ := by rw [norm_sub_rev y py]
  exact heaviside_of_nonneg (by linarith)

private lemma pi_indicator_mul_pos_of_balls {N : ℕ} {D : Set Vec3} {w : Vec3 → ℝ}
    {Ψ : (Fin N → Vec3) → ℝ} {w_min w_max r : ℝ}
    (hD_comp : IsCompact D) (hw_meas : Measurable w)
    (hw_lo : ∀ x ∈ D, w_min ≤ w x) (hw_hi : ∀ x ∈ D, w x ≤ w_max) (hw_min : 0 < w_min)
    (hΨ_meas : Measurable Ψ) (hΨ_nn : ∀ X, 0 ≤ Ψ X) (hΨ_le : ∀ X, Ψ X ≤ 1)
    (hr : 0 < r) (p : Fin N → Vec3) (hpD : ∀ i, Metric.ball (p i) r ⊆ D)
    (hΨ_one : ∀ X ∈ Set.univ.pi (fun i ↦ Metric.ball (p i) r), Ψ X = 1) :
    0 < ∫ X : Fin N → Vec3, (∏ i : Fin N, D.indicator w (X i)) * Ψ X := by
  set F : (Fin N → Vec3) → ℝ := fun X ↦ (∏ i : Fin N, D.indicator w (X i)) * Ψ X
  have hD_meas : MeasurableSet D := hD_comp.isClosed.measurableSet
  have hF_meas : Measurable F :=
    (Finset.measurable_prod _ fun i _ ↦
      (hw_meas.indicator hD_meas).comp (continuous_apply i).measurable).mul hΨ_meas
  have hF_nn : ∀ X, 0 ≤ F X := fun X ↦ mul_nonneg
    (Finset.prod_nonneg fun i _ ↦ indicator_nonneg (fun x hx ↦ (hw_min.trans_le (hw_lo x hx)).le) _)
    (hΨ_nn X)
  let S_D : Set (Fin N → Vec3) := Set.univ.pi fun _ ↦ D
  have hSD_comp : IsCompact S_D := isCompact_univ_pi fun _ ↦ hD_comp
  have hF_intOn : IntegrableOn F S_D volume := by
    refine IntegrableOn.of_bound hSD_comp.measure_lt_top hF_meas.aestronglyMeasurable
      ((max w_max 0) ^ N) (ae_restrict_of_forall_mem hSD_comp.isClosed.measurableSet fun X hX ↦ ?_)
    have hX_mem : ∀ i, X i ∈ D := fun i ↦ hX i (Set.mem_univ i)
    rw [Real.norm_of_nonneg (hF_nn X)]
    have hprod_nn : 0 ≤ ∏ i : Fin N, D.indicator w (X i) :=
      Finset.prod_nonneg fun i _ ↦ indicator_nonneg (fun x hx ↦ (hw_min.trans_le (hw_lo x hx)).le) _
    have hprod_le : (∏ i : Fin N, D.indicator w (X i)) ≤ (max w_max 0) ^ N := by
      calc ∏ i : Fin N, D.indicator w (X i)
          ≤ ∏ _i : Fin N, max w_max 0 := Finset.prod_le_prod₀
            (fun i _ ↦ indicator_nonneg (fun x hx ↦ (hw_min.trans_le (hw_lo x hx)).le) _)
            fun i _ ↦ by
              rw [indicator_of_mem (hX_mem i)]
              exact (hw_hi (X i) (hX_mem i)).trans (le_max_left _ _)
        _ = (max w_max 0) ^ N := by simp
    calc F X = (∏ i : Fin N, D.indicator w (X i)) * Ψ X := rfl
      _ ≤ (∏ i : Fin N, D.indicator w (X i)) * 1 := mul_le_mul_of_nonneg_left (hΨ_le X) hprod_nn
      _ = ∏ i : Fin N, D.indicator w (X i) := mul_one _
      _ ≤ (max w_max 0) ^ N := hprod_le
  have hF_int : Integrable F volume := by
    refine hF_intOn.integrable_of_ae_notMem_eq_zero (ae_of_all _ fun X hX ↦ ?_)
    simp only [S_D, Set.mem_pi, Set.mem_univ, forall_const, not_forall] at hX
    obtain ⟨i, hi⟩ := hX
    have hprod0 : (∏ j : Fin N, D.indicator w (X j)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi _)
    simp [F, hprod0]
  let U : Set (Fin N → Vec3) := Set.univ.pi fun i ↦ Metric.ball (p i) r
  have hU_meas : MeasurableSet U := MeasurableSet.univ_pi fun _ ↦ measurableSet_ball
  have hU_vol : volume U = ∏ i : Fin N, volume (Metric.ball (p i) r) := by
    rw [volume_pi, Measure.pi_pi]
  have hU_ne0 : volume U ≠ 0 := by
    rw [hU_vol, Finset.prod_ne_zero_iff]
    intro i _
    exact (Metric.isOpen_ball.measure_pos volume ⟨p i, Metric.mem_ball_self hr⟩).ne'
  have hU_ne_top : volume U ≠ ⊤ := by
    rw [hU_vol]
    exact ENNReal.prod_ne_top fun i _ ↦ Metric.isBounded_ball.measure_lt_top.ne
  have hU_pos : 0 < volume.real U := ENNReal.toReal_pos hU_ne0 hU_ne_top
  have hF_ge : ∀ X ∈ U, w_min ^ N ≤ F X := by
    intro X hX
    have hX_ball : ∀ i, X i ∈ Metric.ball (p i) r := fun i ↦ hX i (Set.mem_univ i)
    have hprod_ge : w_min ^ N ≤ ∏ i : Fin N, D.indicator w (X i) := by
      calc w_min ^ N = ∏ _i : Fin N, w_min := by simp
        _ ≤ ∏ i : Fin N, D.indicator w (X i) := Finset.prod_le_prod₀
          (fun _ _ ↦ hw_min.le) fun i _ ↦ by
            rw [indicator_of_mem (hpD i (hX_ball i))]
            exact hw_lo (X i) (hpD i (hX_ball i))
    rw [show F X = (∏ i : Fin N, D.indicator w (X i)) * Ψ X from rfl, hΨ_one X hX, mul_one]
    exact hprod_ge
  have hconst_intOn : IntegrableOn (fun _ : Fin N → Vec3 ↦ w_min ^ N) U volume :=
    integrableOn_const (C := w_min ^ N) (hs := hU_ne_top)
  have hconst_pos : 0 < ∫ _ in U, (w_min ^ N : ℝ) := by
    rw [setIntegral_const, smul_eq_mul]
    exact mul_pos hU_pos (pow_pos hw_min N)
  calc 0 < ∫ _ in U, (w_min ^ N : ℝ) := hconst_pos
    _ ≤ ∫ X in U, F X := setIntegral_mono_on hconst_intOn hF_int.integrableOn hU_meas hF_ge
    _ ≤ ∫ X, F X := setIntegral_le_integral hF_int (ae_of_all _ hF_nn)

private lemma partitionPhi_pos_of_balls {D : Set Vec3} {w : Vec3 → ℝ} {σ w_min w_max r : ℝ}
    {N : ℕ} (hD_comp : IsCompact D) (hw_meas : Measurable w)
    (hw_lo : ∀ x ∈ D, w_min ≤ w x) (hw_hi : ∀ x ∈ D, w x ≤ w_max) (hw_min : 0 < w_min)
    (hr : 0 < r) (p : Fin N → Vec3) (hpD : ∀ i, Metric.ball (p i) r ⊆ D)
    (hp_sep : ∀ i j, i ≠ j → σ + 2 * r ≤ ‖p i - p j‖) :
    0 < partitionPhi D σ w N := by
  rw [partitionPhi_def]
  refine pi_indicator_mul_pos_of_balls hD_comp hw_meas hw_lo hw_hi hw_min
    (measurable_hardSphereIndicator σ N) (hardSphereIndicator_nonneg σ)
    (hardSphereIndicator_le_one σ) hr p hpD fun X hX ↦ ?_
  rw [hardSphereIndicator_def]
  exact Finset.prod_eq_one fun i _ ↦ Finset.prod_eq_one fun j hj ↦
    heaviside_sub_of_balls (hX i (Set.mem_univ i)) (hX j (Set.mem_univ j))
      (hp_sep i j (Fin.ne_of_lt (Finset.mem_Ioi.mp hj)))

private lemma axisLine_balls_sep (X₀ : Vec3) (shift : ℝ) {σ : ℝ} (hσ : 0 ≤ σ)
    (N : ℕ) (i j : Fin N) (hij : i ≠ j) :
    σ + 2 * (1 / 4 : ℝ) ≤
      ‖(X₀ + (shift + (i : ℝ) * (σ + 1)) • eZ) -
        (X₀ + (shift + (j : ℝ) * (σ + 1)) • eZ)‖ := by
  have hdiff : (X₀ + (shift + (i : ℝ) * (σ + 1)) • eZ) -
      (X₀ + (shift + (j : ℝ) * (σ + 1)) • eZ) = (((i : ℝ) - (j : ℝ)) * (σ + 1)) • eZ := by
    rw [add_sub_add_left_eq_sub, ← sub_smul]; ring_nf
  have hijZ : (i : ℤ) ≠ (j : ℤ) := by exact_mod_cast Fin.val_ne_of_ne hij
  have habs1 : (1 : ℝ) ≤ |(i : ℝ) - (j : ℝ)| := by
    exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hijZ)
  rw [hdiff, norm_smul, norm_eZ, mul_one, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (by linarith : 0 ≤ σ + 1)]
  nlinarith

private lemma axisPoint_norm_le {X₀ : Vec3} {s : ℝ} (hs : 0 ≤ s) {Y : Vec3}
    (hY : Y ∈ Metric.ball (X₀ + s • eZ) (1 / 4 : ℝ)) :
    ‖Y - X₀‖ ≤ s + 1 / 4 := by
  have h1 : ‖Y - (X₀ + s • eZ)‖ < 1 / 4 := by simpa [Metric.mem_ball, dist_eq_norm] using hY
  have h2 : ‖(X₀ + s • eZ) - X₀‖ = s := by
    rw [add_sub_cancel_left, norm_smul, norm_eZ, mul_one, Real.norm_eq_abs, abs_of_nonneg hs]
  calc ‖Y - X₀‖ = ‖(Y - (X₀ + s • eZ)) + ((X₀ + s • eZ) - X₀)‖ := by abel_nf
    _ ≤ ‖Y - (X₀ + s • eZ)‖ + ‖(X₀ + s • eZ) - X₀‖ := norm_add_le _ _
    _ ≤ 1 / 4 + s := add_le_add h1.le h2.le
    _ = s + 1 / 4 := add_comm _ _

private lemma axisPoint_mem_centeredCylinder {X₀ : Vec3} {s R_cyl L : ℝ}
    (hs : 0 ≤ s) (hR : 1 / 2 ≤ R_cyl) (hL : s + 1 / 4 ≤ L) {Y : Vec3}
    (hY : Y ∈ Metric.ball (X₀ + s • eZ) (1 / 4 : ℝ)) :
    Y ∈ centeredCylinder X₀ R_cyl L := by
  have h1 : ‖Y - (X₀ + s • eZ)‖ < 1 / 4 := by simpa [Metric.mem_ball, dist_eq_norm] using hY
  have hsq : ‖Y - (X₀ + s • eZ)‖ ^ 2 < (1 / 4 : ℝ) ^ 2 :=
    sq_lt_sq' (by linarith [norm_nonneg (Y - (X₀ + s • eZ))]) h1
  rw [norm_sq_vec3_eq] at hsq
  have hnsq : (Y 0 - X₀ 0) ^ 2 + (Y 1 - X₀ 1) ^ 2 + (Y 2 - (X₀ 2 + s)) ^ 2 < (1 / 4 : ℝ) ^ 2 := by
    simpa only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, eZ_zero, eZ_one,
      eZ_two, mul_zero, mul_one, add_zero, sub_zero, sub_add_eq_sub_sub] using hsq
  have hz_diff : |Y 2 - (X₀ 2 + s)| ≤ 1 / 4 := by
    have hzsq : (Y 2 - (X₀ 2 + s)) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
      linarith [sq_nonneg (Y 0 - X₀ 0), sq_nonneg (Y 1 - X₀ 1)]
    rw [← sq_abs (Y 2 - (X₀ 2 + s))] at hzsq
    exact (abs_le_of_sq_le_sq' hzsq (by norm_num)).2
  refine ⟨?_, ?_⟩
  · have hxy : (Y 0 - X₀ 0) ^ 2 + (Y 1 - X₀ 1) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
      linarith [sq_nonneg (Y 2 - (X₀ 2 + s))]
    have hR2 : (1 / 4 : ℝ) ^ 2 ≤ R_cyl ^ 2 := sq_le_sq' (by linarith) (by linarith)
    exact hxy.trans hR2
  · have htri : |Y 2 - X₀ 2| ≤ |Y 2 - (X₀ 2 + s)| + |s| := by
      simpa [sub_eq_add_neg, add_assoc] using abs_add_le (Y 2 - (X₀ 2 + s)) s
    rw [abs_of_nonneg hs] at htri
    linarith

private lemma measurable_cons2 (M : ℕ) (X₁ X₂ : Vec3) :
    Measurable fun Y : Fin M → Vec3 ↦
      (Fin.cons X₁ (Fin.cons X₂ Y) : Fin (M + 2) → Vec3) := by
  rw [measurable_pi_iff]
  refine Fin.cases ?_ (fun j ↦ Fin.cases ?_ (fun l ↦ ?_) j)
  · simp only [Fin.cons_zero]; exact measurable_const
  · simp only [Fin.cons_succ, Fin.cons_zero]; exact measurable_const
  · simp only [Fin.cons_succ]; exact (continuous_apply l).measurable

private lemma pairOmittedIndicator_cons_one_of_balls {σ r : ℝ} {M : ℕ} {X₁ X₂ : Vec3}
    {p : Fin M → Vec3} {Y : Fin M → Vec3}
    (hY : Y ∈ Set.univ.pi (fun j ↦ Metric.ball (p j) r))
    (hX₁ : ∀ j, σ + r ≤ ‖X₁ - p j‖) (hX₂ : ∀ j, σ + r ≤ ‖X₂ - p j‖)
    (hp : ∀ j k, j ≠ k → σ + 2 * r ≤ ‖p j - p k‖) :
    pairOmittedIndicator σ (Fin.cons X₁ (Fin.cons X₂ Y)) = 1 := by
  rw [pairOmittedIndicator_def]
  refine Finset.prod_eq_one fun i _ ↦ Finset.prod_eq_one fun k hk ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_Ioi, Fin.lt_def] at hk
  rcases hk with ⟨hlt, h1⟩
  rcases i with ⟨_ | _ | j₁, hi⟩ <;> rcases k with ⟨_ | _ | j₂, hk_lt⟩ <;> dsimp only at hlt h1
  · omega
  · omega
  · exact heaviside_point_ball (hY ⟨j₂, by omega⟩ (Set.mem_univ _)) (hX₁ ⟨j₂, by omega⟩)
  · omega
  · omega
  · exact heaviside_point_ball (hY ⟨j₂, by omega⟩ (Set.mem_univ _)) (hX₂ ⟨j₂, by omega⟩)
  · omega
  · omega
  · have hne : (⟨j₁, by omega⟩ : Fin M) ≠ ⟨j₂, by omega⟩ := by
      intro h; apply Fin.ext_iff.mp at h; dsimp at h; omega
    exact heaviside_sub_of_balls (hY ⟨j₁, by omega⟩ (Set.mem_univ _))
      (hY ⟨j₂, by omega⟩ (Set.mem_univ _)) (hp ⟨j₁, by omega⟩ ⟨j₂, by omega⟩ hne)

/-- Non-vacuous positivity of `partitionPhi` on any closed ball `Metric.closedBall X₀ R_box`
with radius `R_box ≥ N * (σ + 1) + 1` and bounded positive measurable weight `w`. -/
theorem partitionPhi_closedBall_pos {w : Vec3 → ℝ} {σ w_min w_max : ℝ} (hσ : 0 ≤ σ)
    (hw_meas : Measurable w) {X₀ : Vec3} {R_box : ℝ}
    (hw_lo : ∀ x ∈ Metric.closedBall X₀ R_box, w_min ≤ w x)
    (hw_hi : ∀ x ∈ Metric.closedBall X₀ R_box, w x ≤ w_max) (hw_min : 0 < w_min)
    (N : ℕ) (hR : (N : ℝ) * (σ + 1) + 1 ≤ R_box) :
    0 < partitionPhi (Metric.closedBall X₀ R_box) σ w N := by
  let p : Fin N → Vec3 := fun i ↦ X₀ + ((i : ℝ) * (σ + 1)) • eZ
  refine partitionPhi_pos_of_balls (isCompact_closedBall X₀ R_box) hw_meas hw_lo hw_hi hw_min
    (by norm_num : (0 : ℝ) < 1 / 4) p (fun i Y hY ↦ ?_) fun i j hij ↦ by
      simpa only [zero_add] using axisLine_balls_sep X₀ 0 hσ N i j hij
  have hs : 0 ≤ (i : ℝ) * (σ + 1) := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have hle := axisPoint_norm_le hs hY
  have hiN : (i : ℝ) ≤ (N : ℝ) := by exact_mod_cast i.isLt.le
  rw [Metric.mem_closedBall, dist_eq_norm]
  exact hle.trans (by nlinarith)

/-- Non-vacuous positivity of `modifiedPairCorr` on `Metric.closedBall X₀ R_box` for
sufficiently large radius `R_box` and positive parameters. -/
theorem modifiedPairCorr_closedBall_pos {w ρ : Vec3 → ℝ} {σ m w_min w_max R_box : ℝ}
    (hσ : 0 ≤ σ) (hm : 0 < m) (hw_meas : Measurable w) {X₀ : Vec3}
    (hw_lo : ∀ x ∈ Metric.closedBall X₀ R_box, w_min ≤ w x)
    (hw_hi : ∀ x ∈ Metric.closedBall X₀ R_box, w x ≤ w_max) (hw_min : 0 < w_min)
    (M : ℕ) (X₁ X₂ : Vec3)
    (hw₁ : 0 < w X₁) (hw₂ : 0 < w X₂) (hρ₁ : 0 < ρ X₁) (hρ₂ : 0 < ρ X₂)
    (hR : max ‖X₁ - X₀‖ ‖X₂ - X₀‖ + ((M + 2 : ℕ) : ℝ) * (σ + 1) + 1 ≤ R_box) :
    0 < modifiedPairCorr (Metric.closedBall X₀ R_box) σ m w ρ M X₁ X₂ := by
  have hR_phi : ((M + 2 : ℕ) : ℝ) * (σ + 1) + 1 ≤ R_box := by
    linarith [le_max_left ‖X₁ - X₀‖ ‖X₂ - X₀‖, norm_nonneg (X₁ - X₀)]
  have hPhi : 0 < partitionPhi (Metric.closedBall X₀ R_box) σ w (M + 2) :=
    partitionPhi_closedBall_pos hσ hw_meas hw_lo hw_hi hw_min (M + 2) hR_phi
  let Z_shift : ℝ := max ‖X₁ - X₀‖ ‖X₂ - X₀‖ + (σ + 1)
  let p : Fin M → Vec3 := fun j ↦ X₀ + (Z_shift + (j : ℝ) * (σ + 1)) • eZ
  have hnum : 0 < ∫ Y : Fin M → Vec3,
      (∏ i : Fin M, (Metric.closedBall X₀ R_box).indicator w (Y i)) *
        pairOmittedIndicator σ (Fin.cons X₁ (Fin.cons X₂ Y)) := by
    refine pi_indicator_mul_pos_of_balls (isCompact_closedBall X₀ R_box) hw_meas hw_lo hw_hi hw_min
      ((measurable_pairOmittedIndicator σ (M + 2)).comp (measurable_cons2 M X₁ X₂))
      (fun _ ↦ pairOmittedIndicator_nonneg _ _) (fun _ ↦ pairOmittedIndicator_le_one _ _)
      (by norm_num : (0 : ℝ) < 1 / 4) p (fun j Y hY ↦ ?_) fun Y hY ↦ ?_
    · have hs : 0 ≤ Z_shift + (j : ℝ) * (σ + 1) := by
        dsimp [Z_shift]
        have := norm_nonneg (X₁ - X₀)
        positivity
      have hle := axisPoint_norm_le hs hY
      have hjM : (j : ℝ) ≤ (M : ℝ) := by exact_mod_cast j.isLt.le
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hM2 : ((M + 2 : ℕ) : ℝ) = (M : ℝ) + 2 := by push_cast; ring
      dsimp [Z_shift] at hle
      nlinarith
    · refine pairOmittedIndicator_cons_one_of_balls hY (fun j ↦ ?_) (fun j ↦ ?_)
        (fun j k hjk ↦ axisLine_balls_sep X₀ Z_shift hσ M j k hjk)
      · have htri : ‖p j - X₀‖ ≤ ‖p j - X₁‖ + ‖X₁ - X₀‖ := by
          calc ‖p j - X₀‖ = ‖(p j - X₁) + (X₁ - X₀)‖ := by abel_nf
            _ ≤ ‖p j - X₁‖ + ‖X₁ - X₀‖ := norm_add_le _ _
        have hpj : ‖p j - X₀‖ = Z_shift + (j : ℝ) * (σ + 1) := by
          dsimp [p]
          rw [add_sub_cancel_left, norm_smul, norm_eZ, mul_one, Real.norm_eq_abs, abs_of_nonneg]
          dsimp [Z_shift]
          have := norm_nonneg (X₁ - X₀)
          positivity
        rw [norm_sub_rev]
        have hjnn : 0 ≤ (j : ℝ) * (σ + 1) := mul_nonneg (Nat.cast_nonneg _) (by linarith)
        have hmax1 : ‖X₁ - X₀‖ ≤ max ‖X₁ - X₀‖ ‖X₂ - X₀‖ := le_max_left _ _
        dsimp [Z_shift] at hpj
        linarith
      · have htri : ‖p j - X₀‖ ≤ ‖p j - X₂‖ + ‖X₂ - X₀‖ := by
          calc ‖p j - X₀‖ = ‖(p j - X₂) + (X₂ - X₀)‖ := by abel_nf
            _ ≤ ‖p j - X₂‖ + ‖X₂ - X₀‖ := norm_add_le _ _
        have hpj : ‖p j - X₀‖ = Z_shift + (j : ℝ) * (σ + 1) := by
          dsimp [p]
          rw [add_sub_cancel_left, norm_smul, norm_eZ, mul_one, Real.norm_eq_abs, abs_of_nonneg]
          dsimp [Z_shift]
          have := norm_nonneg (X₁ - X₀)
          positivity
        rw [norm_sub_rev]
        have hjnn : 0 ≤ (j : ℝ) * (σ + 1) := mul_nonneg (Nat.cast_nonneg _) (by linarith)
        have hmax2 : ‖X₂ - X₀‖ ≤ max ‖X₁ - X₀‖ ‖X₂ - X₀‖ := le_max_right _ _
        dsimp [Z_shift] at hpj
        linarith
  rw [modifiedPairCorr_def]
  exact mul_pos
    (mul_pos (div_pos (by positivity) hPhi) (div_pos (mul_pos hw₁ hw₂) (mul_pos hρ₁ hρ₂))) hnum

/-- Non-vacuous positivity of `partitionPhi` on any `centeredCylinder X₀ R_cyl L` with
`R_cyl ≥ 1/2` and `L ≥ N * (σ + 1) + 1`. -/
theorem partitionPhi_centeredCylinder_pos {w : Vec3 → ℝ} {σ w_min w_max : ℝ} (hσ : 0 ≤ σ)
    (hw_meas : Measurable w) {X₀ : Vec3} {R_cyl L : ℝ}
    (hw_lo : ∀ x ∈ centeredCylinder X₀ R_cyl L, w_min ≤ w x)
    (hw_hi : ∀ x ∈ centeredCylinder X₀ R_cyl L, w x ≤ w_max) (hw_min : 0 < w_min)
    (N : ℕ) (hR : 1 / 2 ≤ R_cyl) (hL : (N : ℝ) * (σ + 1) + 1 ≤ L) :
    0 < partitionPhi (centeredCylinder X₀ R_cyl L) σ w N := by
  let p : Fin N → Vec3 := fun i ↦ X₀ + ((i : ℝ) * (σ + 1)) • eZ
  refine partitionPhi_pos_of_balls (isCompact_centeredCylinder X₀ R_cyl L) hw_meas
    hw_lo hw_hi hw_min (by norm_num : (0 : ℝ) < 1 / 4) p (fun i Y hY ↦ ?_)
    fun i j hij ↦ by simpa only [zero_add] using axisLine_balls_sep X₀ 0 hσ N i j hij
  have hs : 0 ≤ (i : ℝ) * (σ + 1) := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have hiN : (i : ℝ) ≤ (N : ℝ) := by exact_mod_cast i.isLt.le
  exact axisPoint_mem_centeredCylinder hs hR (by nlinarith) hY

/-- Non-vacuous positivity of `modifiedPairCorr` on `centeredCylinder X₀ R_cyl L` for
`R_cyl ≥ 1/2` and `L ≥ max |X₁ 2 - X₀ 2| |X₂ 2 - X₀ 2| + (M + 2) * (σ + 1) + 1`. -/
theorem modifiedPairCorr_centeredCylinder_pos {w ρ : Vec3 → ℝ} {σ m w_min w_max R_cyl L : ℝ}
    (hσ : 0 ≤ σ) (hm : 0 < m) (hw_meas : Measurable w) {X₀ : Vec3}
    (hw_lo : ∀ x ∈ centeredCylinder X₀ R_cyl L, w_min ≤ w x)
    (hw_hi : ∀ x ∈ centeredCylinder X₀ R_cyl L, w x ≤ w_max) (hw_min : 0 < w_min)
    (M : ℕ) (X₁ X₂ : Vec3)
    (hw₁ : 0 < w X₁) (hw₂ : 0 < w X₂) (hρ₁ : 0 < ρ X₁) (hρ₂ : 0 < ρ X₂)
    (hR : 1 / 2 ≤ R_cyl)
    (hL : max |X₁ 2 - X₀ 2| |X₂ 2 - X₀ 2| + ((M + 2 : ℕ) : ℝ) * (σ + 1) + 1 ≤ L) :
    0 < modifiedPairCorr (centeredCylinder X₀ R_cyl L) σ m w ρ M X₁ X₂ := by
  have hL_phi : ((M + 2 : ℕ) : ℝ) * (σ + 1) + 1 ≤ L := by
    linarith [le_max_left |X₁ 2 - X₀ 2| |X₂ 2 - X₀ 2|, abs_nonneg (X₁ 2 - X₀ 2)]
  have hPhi : 0 < partitionPhi (centeredCylinder X₀ R_cyl L) σ w (M + 2) :=
    partitionPhi_centeredCylinder_pos hσ hw_meas hw_lo hw_hi hw_min (M + 2) hR hL_phi
  let Z_shift : ℝ := max |X₁ 2 - X₀ 2| |X₂ 2 - X₀ 2| + (σ + 1)
  let p : Fin M → Vec3 := fun j ↦ X₀ + (Z_shift + (j : ℝ) * (σ + 1)) • eZ
  have hnum : 0 < ∫ Y : Fin M → Vec3,
      (∏ i : Fin M, (centeredCylinder X₀ R_cyl L).indicator w (Y i)) *
        pairOmittedIndicator σ (Fin.cons X₁ (Fin.cons X₂ Y)) := by
    refine pi_indicator_mul_pos_of_balls (isCompact_centeredCylinder X₀ R_cyl L) hw_meas
      hw_lo hw_hi hw_min
      ((measurable_pairOmittedIndicator σ (M + 2)).comp (measurable_cons2 M X₁ X₂))
      (fun _ ↦ pairOmittedIndicator_nonneg _ _) (fun _ ↦ pairOmittedIndicator_le_one _ _)
      (by norm_num : (0 : ℝ) < 1 / 4) p (fun j Y hY ↦ ?_) fun Y hY ↦ ?_
    · have hs : 0 ≤ Z_shift + (j : ℝ) * (σ + 1) := by
        dsimp [Z_shift]
        have := abs_nonneg (X₁ 2 - X₀ 2)
        positivity
      have hjM : (j : ℝ) ≤ (M : ℝ) := by exact_mod_cast j.isLt.le
      have hM2 : ((M + 2 : ℕ) : ℝ) = (M : ℝ) + 2 := by push_cast; ring
      exact axisPoint_mem_centeredCylinder hs hR (by dsimp [Z_shift]; nlinarith) hY
    · refine pairOmittedIndicator_cons_one_of_balls hY (fun j ↦ ?_) (fun j ↦ ?_)
        (fun j k hjk ↦ axisLine_balls_sep X₀ Z_shift hσ M j k hjk)
      · have hcomp : |(X₁ - p j) 2| ≤ ‖X₁ - p j‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (X₁ - p j) 2
        have h2eq : (X₁ - p j) 2 = X₁ 2 - X₀ 2 - (Z_shift + (j : ℝ) * (σ + 1)) := by
          dsimp [p]; simp only [eZ_two, mul_one]; ring
        have hmax1 : |X₁ 2 - X₀ 2| ≤ max |X₁ 2 - X₀ 2| |X₂ 2 - X₀ 2| := le_max_left _ _
        have hjnn : 0 ≤ (j : ℝ) * (σ + 1) := mul_nonneg (Nat.cast_nonneg _) (by linarith)
        have hle1 : X₁ 2 - X₀ 2 ≤ |X₁ 2 - X₀ 2| := le_abs_self _
        have hpos : σ + 1 / 4 ≤ -(X₁ - p j) 2 := by
          rw [h2eq]; dsimp [Z_shift]; linarith
        exact hpos.trans ((neg_le_abs _).trans hcomp)
      · have hcomp : |(X₂ - p j) 2| ≤ ‖X₂ - p j‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (X₂ - p j) 2
        have h2eq : (X₂ - p j) 2 = X₂ 2 - X₀ 2 - (Z_shift + (j : ℝ) * (σ + 1)) := by
          dsimp [p]; simp only [eZ_two, mul_one]; ring
        have hmax2 : |X₂ 2 - X₀ 2| ≤ max |X₁ 2 - X₀ 2| |X₂ 2 - X₀ 2| := le_max_right _ _
        have hjnn : 0 ≤ (j : ℝ) * (σ + 1) := mul_nonneg (Nat.cast_nonneg _) (by linarith)
        have hle2 : X₂ 2 - X₀ 2 ≤ |X₂ 2 - X₀ 2| := le_abs_self _
        have hpos : σ + 1 / 4 ≤ -(X₂ - p j) 2 := by
          rw [h2eq]; dsimp [Z_shift]; linarith
        exact hpos.trans ((neg_le_abs _).trans hcomp)
  rw [modifiedPairCorr_def]
  exact mul_pos
    (mul_pos (div_pos (by positivity) hPhi) (div_pos (mul_pos hw₁ hw₂) (mul_pos hρ₁ hρ₂))) hnum

/-- Section 4.1 Case 1 (`Note20231128.tex`, line 609), finite-volume formulation: on centered
balls `Metric.closedBall X R_box`, if $w$ and $\rho$ are spatially constant, then
$g_2(\bm{X}, \bm{X} + \sigma \bm{\alpha})$ equals the centered value at $(\bm{0}, \sigma\bm{e}_z)$
and is independent of $\bm{X}$ and $\bm{\alpha} \in S^2$. -/
theorem modifiedPairCorr_closedBall_of_const {w ρ : Vec3 → ℝ} {w₀ ρ₀ : ℝ}
    (hw : ∀ Y : Vec3, w Y = w₀) (hρ : ∀ Y : Vec3, ρ Y = ρ₀)
    (R_box σ m : ℝ) (M : ℕ) (X : Vec3) (α : Metric.sphere (0 : Vec3) 1) :
    modifiedPairCorr (Metric.closedBall X R_box) σ m w ρ M X (X + σ • α.1) =
      modifiedPairCorr (Metric.closedBall 0 R_box) σ m w ρ M 0 (σ • eZ) := by
  let T₁ : Vec3 ≃ᵢ Vec3 := IsometryEquiv.vaddConst (-X)
  have hD₁ : ∀ Y : Vec3,
      Y ∈ Metric.closedBall X R_box ↔ T₁ Y ∈ Metric.closedBall (0 : Vec3) R_box := fun Y ↦ by
    simp only [Metric.mem_closedBall, dist_eq_norm, T₁, IsometryEquiv.vaddConst_apply,
      vadd_eq_add, sub_zero, ← sub_eq_add_neg]
  have h1 := modifiedPairCorr_isometry_map (w := w) (ρ := ρ) T₁ hD₁
    (fun Y ↦ (hw (T₁ Y)).trans (hw Y).symm) (fun Y ↦ (hρ (T₁ Y)).trans (hρ Y).symm)
    σ m M X (X + σ • α.1)
  have hT₁_X : T₁ X = 0 := by simp [T₁, vadd_eq_add]
  have hT₁_Xα : T₁ (X + σ • α.1) = σ • α.1 := by
    simp only [T₁, IsometryEquiv.vaddConst_apply, vadd_eq_add]; abel
  rw [hT₁_X, hT₁_Xα] at h1
  let R : Vec3 ≃ₗᵢ[ℝ] Vec3 := unitVecSwap α.1 eZ
  have hDR : ∀ Y : Vec3, Y ∈ Metric.closedBall (0 : Vec3) R_box ↔
      R.toIsometryEquiv Y ∈ Metric.closedBall (0 : Vec3) R_box := fun Y ↦ by
    simp [Metric.mem_closedBall, dist_zero_right]
  have h2 := modifiedPairCorr_isometry (w := w) (ρ := ρ) R.toIsometryEquiv hDR
    (fun Y ↦ (hw _).trans (hw Y).symm) (fun Y ↦ (hρ _).trans (hρ Y).symm) σ m M 0 (σ • α.1)
  have hR0 : R.toIsometryEquiv 0 = 0 := map_zero R
  have hRα : R.toIsometryEquiv (σ • α.1) = σ • eZ := by
    change R (σ • α.1) = σ • eZ
    rw [map_smul, unitVecSwap_apply_left (mem_sphere_zero_iff_norm.mp α.2) norm_eZ]
  rw [hR0, hRα] at h2
  exact h1.symm.trans h2.symm

/-- Thermodynamic-limit transfer of `modifiedPairCorr_closedBall_of_const`: any pair correlation
function `g₂` obtained as the `R_box k → ∞` limit of centered-ball `modifiedPairCorr`s for
spatially constant $w$ and $\rho$ is independent of $\bm{X}$ and $\bm{\alpha} \in S^2$. -/
theorem modifiedPairCorr_tendsto_of_const {w ρ : Vec3 → ℝ} {w₀ ρ₀ : ℝ}
    (hw : ∀ Y : Vec3, w Y = w₀) (hρ : ∀ Y : Vec3, ρ Y = ρ₀)
    {σ m : ℝ} {R_box : ℕ → ℝ} {M : ℕ → ℕ} {g₂ : Vec3 → Vec3 → ℝ} {g₀ : ℝ}
    (hg₂ : ∀ (X : Vec3) (α : Metric.sphere (0 : Vec3) 1),
      Filter.Tendsto (fun k ↦ modifiedPairCorr (Metric.closedBall X (R_box k))
        σ m w ρ (M k) X (X + σ • α.1)) Filter.atTop (nhds (g₂ X (X + σ • α.1))))
    (hg₀ : Filter.Tendsto (fun k ↦ modifiedPairCorr (Metric.closedBall 0 (R_box k))
        σ m w ρ (M k) 0 (σ • eZ)) Filter.atTop (nhds g₀))
    (X : Vec3) (α : Metric.sphere (0 : Vec3) 1) :
    g₂ X (X + σ • α.1) = g₀ := by
  have heq : (fun k ↦ modifiedPairCorr (Metric.closedBall X (R_box k))
      σ m w ρ (M k) X (X + σ • α.1)) =
      fun k ↦ modifiedPairCorr (Metric.closedBall 0 (R_box k)) σ m w ρ (M k) 0 (σ • eZ) :=
    funext fun k ↦ modifiedPairCorr_closedBall_of_const hw hρ (R_box k) σ m (M k) X α
  exact tendsto_nhds_unique (heq ▸ hg₂ X α) hg₀

/-- Explicit ideal-gas ($\sigma = 0$) thermodynamic-limit witness: for $w_0, \rho_0, m > 0$ and
radii $R_k = \bigl(\frac{3 m (k+2)}{4\pi \rho_0}\bigr)^{1/3}$, every finite-volume partition
function is strictly positive and `modifiedPairCorr` converges to $1$ as $k \to \infty$. -/
theorem modifiedPairCorr_closedBall_ideal_tendsto_one {w₀ ρ₀ m : ℝ}
    (hw₀ : 0 < w₀) (hρ₀ : 0 < ρ₀) (hm : 0 < m) (X X₁ X₂ : Vec3) :
    let R_box : ℕ → ℝ := fun k ↦
      ((3 * m * ((k + 2 : ℕ) : ℝ)) / (4 * Real.pi * ρ₀)) ^ ((1 : ℝ) / 3)
    (∀ k : ℕ, 0 < partitionPhi (Metric.closedBall X (R_box k)) 0 (fun _ ↦ w₀) (k + 2)) ∧
    Filter.Tendsto (fun k ↦ modifiedPairCorr (Metric.closedBall X (R_box k)) 0 m
      (fun _ ↦ w₀) (fun _ ↦ ρ₀) k X₁ X₂) Filter.atTop (nhds 1) := by
  intro R_box
  have hhs0 : ∀ (N : ℕ) (Z : Fin N → Vec3), hardSphereIndicator 0 Z = 1 := fun N Z ↦ by
    rw [hardSphereIndicator_def]
    exact Finset.prod_eq_one fun i _ ↦ Finset.prod_eq_one fun j _ ↦
      heaviside_of_nonneg (by rw [sub_zero]; exact norm_nonneg _)
  have hpo0 : ∀ (N : ℕ) (Z : Fin N → Vec3), pairOmittedIndicator 0 Z = 1 := fun N Z ↦ by
    rw [pairOmittedIndicator_def]
    exact Finset.prod_eq_one fun i _ ↦ Finset.prod_eq_one fun j _ ↦
      heaviside_of_nonneg (by rw [sub_zero]; exact norm_nonneg _)
  have hvol : ∀ k : ℕ, volume.real (Metric.closedBall X (R_box k)) =
      m * ((k + 2 : ℕ) : ℝ) / ρ₀ := fun k ↦ by
    have harg_pos : 0 < (3 * m * ((k + 2 : ℕ) : ℝ)) / (4 * Real.pi * ρ₀) := by positivity
    have hRk_pos : 0 < R_box k := Real.rpow_pos_of_pos harg_pos _
    have hRk_pow : (R_box k) ^ (3 : ℕ) =
        (3 * m * ((k + 2 : ℕ) : ℝ)) / (4 * Real.pi * ρ₀) := by
      dsimp [R_box]
      rw [← Real.rpow_natCast, ← Real.rpow_mul harg_pos.le]
      norm_num
    rw [measureReal_def, Measure.addHaar_closedBall_eq_addHaar_ball,
      EuclideanSpace.volume_ball_fin_three, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal hRk_pos.le, ENNReal.toReal_ofReal (by positivity), hRk_pow]
    field_simp [hρ₀.ne', Real.pi_ne_zero]
  have hphi_eq : ∀ (k N : ℕ), partitionPhi (Metric.closedBall X (R_box k)) 0 (fun _ ↦ w₀) N =
      (w₀ * volume.real (Metric.closedBall X (R_box k))) ^ N := fun k N ↦ by
    rw [partitionPhi_def]
    simp_rw [hhs0 N, mul_one]
    rw [integral_fintype_prod_volume_eq_pow
      (f := (Metric.closedBall X (R_box k)).indicator (fun _ ↦ w₀)),
      Fintype.card_fin, integral_indicator Metric.isClosed_closedBall.measurableSet,
      setIntegral_const, smul_eq_mul, mul_comm (volume.real _)]
  have hphi_pos : ∀ k : ℕ,
      0 < partitionPhi (Metric.closedBall X (R_box k)) 0 (fun _ ↦ w₀) (k + 2) := fun k ↦ by
    rw [hphi_eq, hvol k]
    positivity
  refine ⟨hphi_pos, ?_⟩
  have hmpc_eq : (fun k ↦ modifiedPairCorr (Metric.closedBall X (R_box k)) 0 m
      (fun _ ↦ w₀) (fun _ ↦ ρ₀) k X₁ X₂) =
      fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ) := by
    ext k
    rw [modifiedPairCorr_def]
    simp_rw [hpo0 (k + 2)]
    simp only [mul_one]
    have hnum_eq : ∫ Y : Fin k → Vec3,
        (∏ i : Fin k, (Metric.closedBall X (R_box k)).indicator (fun _ ↦ w₀) (Y i)) =
        (w₀ * volume.real (Metric.closedBall X (R_box k))) ^ k := by
      rw [integral_fintype_prod_volume_eq_pow
        (f := (Metric.closedBall X (R_box k)).indicator (fun _ ↦ w₀)),
        Fintype.card_fin, integral_indicator Metric.isClosed_closedBall.measurableSet,
        setIntegral_const, smul_eq_mul, mul_comm (volume.real _)]
    rw [hnum_eq, hphi_eq k (k + 2), hvol k]
    have hk2 : ((k + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    have hV_ne : w₀ * (m * ((k + 2 : ℕ) : ℝ) / ρ₀) ≠ 0 := by positivity
    rw [pow_add, pow_two]
    field_simp [hw₀.ne', hρ₀.ne', hm.ne', hk2, hV_ne]
  rw [hmpc_eq]
  have hdiv : (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ)) =
      fun k : ℕ ↦ 1 - 1 / ((k : ℝ) + 2) := by
    ext k
    have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
    push_cast
    field_simp [hk2]
    ring
  rw [hdiv]
  have hinv : Filter.Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 2)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  simpa only [sub_zero] using tendsto_const_nhds.sub hinv

/-- Section 4.1 Case 2a (`Note20231128.tex`, lines 656–660), centered-ball formulation: on
`Metric.closedBall X R_box`, if $w$ and $\rho$ depend only on the axial coordinate $z$, then any
linear isometry $R$ preserving $z$ leaves $g_2(\bm{X}, \bm{X} + \bm{V})$ invariant under
$\bm{V} \mapsto R\bm{V}$. -/
theorem modifiedPairCorr_closedBall_of_z_only {w ρ : Vec3 → ℝ}
    (hw : ∀ Y₁ Y₂ : Vec3, Y₁ 2 = Y₂ 2 → w Y₁ = w Y₂)
    (hρ : ∀ Y₁ Y₂ : Vec3, Y₁ 2 = Y₂ 2 → ρ Y₁ = ρ Y₂)
    (R : Vec3 ≃ₗᵢ[ℝ] Vec3) (hRz : ∀ Y : Vec3, (R Y) 2 = Y 2)
    (R_box σ m : ℝ) (M : ℕ) (X V : Vec3) :
    modifiedPairCorr (Metric.closedBall X R_box) σ m w ρ M X (X + R V) =
      modifiedPairCorr (Metric.closedBall X R_box) σ m w ρ M X (X + V) := by
  let T : Vec3 ≃ᵢ Vec3 :=
    (IsometryEquiv.vaddConst (-X)).trans (R.toIsometryEquiv.trans (IsometryEquiv.vaddConst X))
  have hT_apply : ∀ Y : Vec3, T Y = R (Y - X) + X := fun Y ↦ by
    simp only [T, IsometryEquiv.trans_apply, IsometryEquiv.vaddConst_apply,
      LinearIsometryEquiv.coe_toIsometryEquiv, vadd_eq_add, sub_eq_add_neg]
  have hD : ∀ Y : Vec3, Y ∈ Metric.closedBall X R_box ↔ T Y ∈ Metric.closedBall X R_box :=
    fun Y ↦ by
      rw [Metric.mem_closedBall, Metric.mem_closedBall, dist_eq_norm, dist_eq_norm,
        hT_apply, add_sub_cancel_right, R.norm_map]
  have hTz : ∀ Y : Vec3, (T Y) 2 = Y 2 := fun Y ↦ by
    rw [hT_apply, PiLp.add_apply, hRz, PiLp.sub_apply, sub_add_cancel]
  have h := modifiedPairCorr_isometry T hD
    (fun Y ↦ hw (T Y) Y (hTz Y)) (fun Y ↦ hρ (T Y) Y (hTz Y)) σ m M X (X + V)
  have hTX : T X = X := by rw [hT_apply, sub_self, map_zero, zero_add]
  have hTXV : T (X + V) = X + R V := by rw [hT_apply, add_sub_cancel_left, add_comm]
  rwa [hTX, hTXV] at h

/-- Section 4.1 Case 2a (`Note20231128.tex`, lines 656–660), centered-cylinder formulation: on
`centeredCylinder X R_cyl L`, if $w$ and $\rho$ depend only on $z$, then any linear isometry $R$
preserving $z$ leaves $g_2(\bm{X}, \bm{X} + \bm{V})$ invariant under $\bm{V} \mapsto R\bm{V}$. -/
theorem modifiedPairCorr_centeredCylinder_of_z_only {w ρ : Vec3 → ℝ}
    (hw : ∀ Y₁ Y₂ : Vec3, Y₁ 2 = Y₂ 2 → w Y₁ = w Y₂)
    (hρ : ∀ Y₁ Y₂ : Vec3, Y₁ 2 = Y₂ 2 → ρ Y₁ = ρ Y₂)
    (R : Vec3 ≃ₗᵢ[ℝ] Vec3) (hRz : ∀ Y : Vec3, (R Y) 2 = Y 2)
    (R_cyl L σ m : ℝ) (M : ℕ) (X V : Vec3) :
    modifiedPairCorr (centeredCylinder X R_cyl L) σ m w ρ M X (X + R V) =
      modifiedPairCorr (centeredCylinder X R_cyl L) σ m w ρ M X (X + V) := by
  let T : Vec3 ≃ᵢ Vec3 :=
    (IsometryEquiv.vaddConst (-X)).trans (R.toIsometryEquiv.trans (IsometryEquiv.vaddConst X))
  have hT_apply : ∀ Y : Vec3, T Y = R (Y - X) + X := fun Y ↦ by
    simp only [T, IsometryEquiv.trans_apply, IsometryEquiv.vaddConst_apply,
      LinearIsometryEquiv.coe_toIsometryEquiv, vadd_eq_add, sub_eq_add_neg]
  have hD : ∀ Y : Vec3, Y ∈ centeredCylinder X R_cyl L ↔
      T Y ∈ centeredCylinder X R_cyl L := fun Y ↦ by
    simp only [mem_centeredCylinder_iff, hT_apply, PiLp.add_apply, add_sub_cancel_right]
    have hnorm := congrArg (· ^ 2) (R.norm_map (Y - X))
    rw [norm_sq_vec3_eq, norm_sq_vec3_eq, hRz] at hnorm
    have hxy : (R (Y - X)) 0 ^ 2 + (R (Y - X)) 1 ^ 2 = (Y 0 - X 0) ^ 2 + (Y 1 - X 1) ^ 2 := by
      simp only [PiLp.sub_apply] at hnorm; linarith
    have hz : (R (Y - X)) 2 = Y 2 - X 2 := by rw [hRz, PiLp.sub_apply]
    rw [hxy, hz]
  have hTz : ∀ Y : Vec3, (T Y) 2 = Y 2 := fun Y ↦ by
    rw [hT_apply, PiLp.add_apply, hRz, PiLp.sub_apply, sub_add_cancel]
  have h := modifiedPairCorr_isometry T hD
    (fun Y ↦ hw (T Y) Y (hTz Y)) (fun Y ↦ hρ (T Y) Y (hTz Y)) σ m M X (X + V)
  have hTX : T X = X := by rw [hT_apply, sub_self, map_zero, zero_add]
  have hTXV : T (X + V) = X + R V := by rw [hT_apply, add_sub_cancel_left, add_comm]
  rwa [hTX, hTXV] at h

/-- Thermodynamic-limit transfer of `modifiedPairCorr_closedBall_of_z_only`: if `g₂` is obtained
as the limit of centered-ball `modifiedPairCorr`s for $z$-only $w$ and $\rho$, then any linear
isometry $R$ preserving $z$ leaves $g_2(\bm{X}, \bm{X} + \bm{V})$ invariant under
$\bm{V} \mapsto R\bm{V}$. -/
theorem modifiedPairCorr_tendsto_of_z_only {w ρ : Vec3 → ℝ}
    (hw : ∀ Y₁ Y₂ : Vec3, Y₁ 2 = Y₂ 2 → w Y₁ = w Y₂)
    (hρ : ∀ Y₁ Y₂ : Vec3, Y₁ 2 = Y₂ 2 → ρ Y₁ = ρ Y₂)
    (R : Vec3 ≃ₗᵢ[ℝ] Vec3) (hRz : ∀ Y : Vec3, (R Y) 2 = Y 2)
    {σ m : ℝ} {R_box : ℕ → ℝ} {M : ℕ → ℕ} {g₂ : Vec3 → Vec3 → ℝ} (X V : Vec3)
    (hg₁ : Filter.Tendsto (fun k ↦ modifiedPairCorr (Metric.closedBall X (R_box k))
      σ m w ρ (M k) X (X + R V)) Filter.atTop (nhds (g₂ X (X + R V))))
    (hg₂ : Filter.Tendsto (fun k ↦ modifiedPairCorr (Metric.closedBall X (R_box k))
      σ m w ρ (M k) X (X + V)) Filter.atTop (nhds (g₂ X (X + V)))) :
    g₂ X (X + R V) = g₂ X (X + V) := by
  have heq : (fun k ↦ modifiedPairCorr (Metric.closedBall X (R_box k))
      σ m w ρ (M k) X (X + R V)) =
      fun k ↦ modifiedPairCorr (Metric.closedBall X (R_box k)) σ m w ρ (M k) X (X + V) :=
    funext fun k ↦ modifiedPairCorr_closedBall_of_z_only hw hρ R hRz (R_box k) σ m (M k) X V
  exact tendsto_nhds_unique (heq ▸ hg₁) hg₂


/-- Section 4.2 Case 2b (`Note20231128.tex`, lines 929–934): if a linear isometry $R$ preserves
$D$, $w$, and $\rho$ and fixes $\bm{X}$, then $g_2(\bm{X}, \bm{X} + R\bm{V}) =
g_2(\bm{X}, \bm{X} + \bm{V})$ for every $\bm{V} \in \mathbb{R}^3$. -/
theorem modifiedPairCorr_of_linearIsometry_fixing {D : Set Vec3} {w ρ : Vec3 → ℝ}
    (R : Vec3 ≃ₗᵢ[ℝ] Vec3)
    (hD : ∀ Y : Vec3, Y ∈ D ↔ R Y ∈ D)
    (hw : ∀ Y : Vec3, w (R Y) = w Y)
    (hρ : ∀ Y : Vec3, ρ (R Y) = ρ Y)
    {X : Vec3} (hRX : R X = X) (σ m : ℝ) (M : ℕ) (V : Vec3) :
    modifiedPairCorr D σ m w ρ M X (X + R V) =
      modifiedPairCorr D σ m w ρ M X (X + V) := by
  have h := modifiedPairCorr_isometry R.toIsometryEquiv hD hw hρ σ m M X (X + V)
  have hRX' : R.toIsometryEquiv X = X := hRX
  have hRXV : R.toIsometryEquiv (X + V) = X + R V := by
    change R (X + V) = X + R V
    rw [map_add, hRX]
  rwa [hRX', hRXV] at h

end Papers.arxiv_2312_03183
