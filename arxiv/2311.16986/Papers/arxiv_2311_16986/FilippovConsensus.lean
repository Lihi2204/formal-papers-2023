module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tigran Bakaryan, Yuliang Gu, Naira
   Hovakimyan, Tarek Abdelzaher, Christian Lebiere, "Multi-population opinion dynamics model",
   arXiv:2311.16986 (v1), https://arxiv.org/abs/2311.16986v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_16986.OpinionExtrema

import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Filippov Consensus-Averaging ODE Engine

This module proves global Filippov well-posedness and universal $\Omega^N$ invariance for
autonomous and non-autonomous consensus-averaging differential inclusions on $[-1, 1]^N$ for
Bakaryan, Gu, Hovakimyan, Abdelzaher, and Lebiere, *Multi-population opinion dynamics model*
(`arXiv:2311.16986v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2311_16986.clampOmega`, `Papers.arxiv_2311_16986.reflectOmega`,
  `Papers.arxiv_2311_16986.reflectOmegaVec`.
- `Papers.arxiv_2311_16986.nonautConsensusNorm`,
  `Papers.arxiv_2311_16986.nonautConsensusField`,
  `Papers.arxiv_2311_16986.consensusNorm`, `Papers.arxiv_2311_16986.consensusField`.
- `Papers.arxiv_2311_16986.opinionCube_invariant_of_nonautFilippovSolution_consensusField`,
  `Papers.arxiv_2311_16986.opinionCube_invariant_of_filippovSolution_consensusField`.
- `Papers.arxiv_2311_16986.exists_global_nonautFilippovSolution_consensusField`,
  `Papers.arxiv_2311_16986.exists_global_filippovSolution_consensusField`.

## Source correspondence

- `Multi-population-v2.tex`, Section 2:
  - `\eqref{general_dyn}`, `\eqref{general_dyn-2}`, `\eqref{def-Fi}`:
    `nonautConsensusNorm`, `nonautConsensusField`, `consensusNorm`, `consensusField`,
    `consensusField_eq_sum_sub`.
  - Proposition 2.2 (`\label{pro-well-pose-ODE}`, citing Filippov `\cite{Fillipov}` and Khalil
    `\cite{khalil2013nonlinear}`): `exists_global_filippovSolution_consensusField`,
    `opinionCube_invariant_of_filippovSolution_consensusField`, and their non-autonomous
    counterparts `exists_global_nonautFilippovSolution_consensusField` and
    `opinionCube_invariant_of_nonautFilippovSolution_consensusField`.

## Formalization Notes

None for Section 2.
-/

public section

open Filter Function intervalIntegral MeasureTheory Metric Set
open scoped NNReal Topology

namespace Papers.arxiv_2311_16986

/-! ## 5. Mirror Reflection and General Consensus-Averaging ODE Engine -/

section ConsensusEngine

/-- Clamping projection $\max(-1, \min(1, u))$ onto $\Omega = [-1, 1]$. -/
def clampOmega (u : ℝ) : ℝ := max (-1) (min 1 u)

/-- Piecewise-linear mirror reflection folding $\mathbb{R}$ into $\Omega = [-1, 1]$. -/
def reflectOmega (u : ℝ) : ℝ :=
  min 1 (max (-2 - u) (min u (max (-1) (2 - u))))

theorem reflectOmega_def (u : ℝ) :
    reflectOmega u = min 1 (max (-2 - u) (min u (max (-1) (2 - u)))) := by rfl

/-- `clampOmega` maps every real number into `opinionSpace = [-1, 1]`. -/
theorem clampOmega_mem_opinionSpace (u : ℝ) : clampOmega u ∈ opinionSpace :=
  ⟨le_max_left (-1) (min 1 u), max_le (by norm_num) (min_le_left 1 u)⟩

/-- `clampOmega` fixes every element of `opinionSpace`. -/
theorem clampOmega_of_mem_opinionSpace {u : ℝ} (hu : u ∈ opinionSpace) : clampOmega u = u := by
  simp only [clampOmega, min_eq_right hu.2, max_eq_right hu.1]

/-- `clampOmega` is `1`-Lipschitz on `ℝ`. -/
theorem lipschitzWith_clampOmega : LipschitzWith 1 clampOmega :=
  (LipschitzWith.id.const_min 1).const_max (-1)

/-- `reflectOmega` maps every real number into `opinionSpace = [-1, 1]`. -/
theorem reflectOmega_mem_opinionSpace (u : ℝ) : reflectOmega u ∈ opinionSpace := by
  refine ⟨le_min (by norm_num) ?_, min_le_left 1 _⟩
  rcases lt_or_ge u (-1) with hu | hu
  · exact (by linarith : -1 ≤ -2 - u).trans (le_max_left _ _)
  · exact (le_min hu (le_max_left (-1) (2 - u))).trans (le_max_right _ _)

/-- `reflectOmega` fixes every element of `opinionSpace`. -/
theorem reflectOmega_of_mem_opinionSpace {u : ℝ} (hu : u ∈ opinionSpace) :
    reflectOmega u = u := by
  rcases hu with ⟨h1, h2⟩
  rw [reflectOmega, max_eq_right (by linarith : -1 ≤ 2 - u), min_eq_left (by linarith : u ≤ 2 - u),
    max_eq_right (by linarith : -2 - u ≤ u), min_eq_right h2]

/-- `reflectOmega` is `1`-Lipschitz on `ℝ`. -/
theorem lipschitzWith_reflectOmega : LipschitzWith 1 reflectOmega := by
  have h1 : LipschitzWith 1 (fun u : ℝ ↦ -2 - u) :=
    LipschitzWith.of_dist_le_mul fun a b ↦ by
      rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq,
        show -2 - a - (-2 - b) = -(a - b) by ring, abs_neg]
  have h2 : LipschitzWith 1 (fun u : ℝ ↦ 2 - u) :=
    LipschitzWith.of_dist_le_mul fun a b ↦ by
      rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq,
        show 2 - a - (2 - b) = -(a - b) by ring, abs_neg]
  rw [show reflectOmega = fun x ↦ min 1 (max (-2 - x) (min x (max (-1) (2 - x)))) from rfl]
  simpa using (h1.max (LipschitzWith.id.min (h2.const_max (-1)))).const_min 1

/-- Coordinatewise mirror reflection into `opinionCube N`. -/
def reflectOmegaVec {N : ℕ} (Z : Fin N → ℝ) : Fin N → ℝ := fun i ↦ reflectOmega (Z i)

/-- `reflectOmegaVec` maps every vector in `Fin N → ℝ` into `opinionCube N`. -/
theorem reflectOmegaVec_mem_opinionCube {N : ℕ} (Z : Fin N → ℝ) :
    reflectOmegaVec Z ∈ opinionCube N := fun i ↦ reflectOmega_mem_opinionSpace (Z i)

/-- `reflectOmegaVec` fixes every profile in `opinionCube N`. -/
theorem reflectOmegaVec_of_mem_opinionCube {N : ℕ} {X : Fin N → ℝ} (hX : X ∈ opinionCube N) :
    reflectOmegaVec X = X := funext fun i ↦ reflectOmega_of_mem_opinionSpace (hX i)

/-- `reflectOmegaVec` is `1`-Lipschitz on `Fin N → ℝ`. -/
theorem lipschitzWith_reflectOmegaVec {N : ℕ} : LipschitzWith 1 (reflectOmegaVec (N := N)) := by
  refine LipschitzWith.of_dist_le_mul fun X Y ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_pi_le_iff dist_nonneg]
  intro i
  have hi := lipschitzWith_reflectOmega.dist_le_mul (X i) (Y i)
  rw [NNReal.coe_one, one_mul] at hi
  exact hi.trans (dist_le_pi_dist X Y i)

private def coordBranch (c : Fin 3) (z : ℝ) : ℝ :=
  match c with | 0 => -2 - z | 1 => z | 2 => 2 - z

private lemma measurePreserving_coordBranch (c : Fin 3) :
    MeasurePreserving (coordBranch c) volume volume := by
  fin_cases c
  · exact (measurePreserving_add_left volume (-2 : ℝ)).comp (Measure.measurePreserving_neg volume)
  · exact MeasurePreserving.id volume
  · exact (measurePreserving_add_left volume (2 : ℝ)).comp (Measure.measurePreserving_neg volume)

private lemma reflectOmega_eq_coordBranch_of_mem_Ioo {z : ℝ} (hz : z ∈ Set.Ioo (-2) 2) :
    reflectOmega z = coordBranch (if z < -1 then 0 else if 1 < z then 2 else 1) z := by
  rcases hz with ⟨hz1, hz2⟩
  split_ifs with hlt hgt
  · have ha : max (-1) (2 - z) = 2 - z := max_eq_right (by linarith)
    have hb : min z (2 - z) = z := min_eq_left (by linarith)
    have hc : max (-2 - z) z = -2 - z := max_eq_left (by linarith)
    change min 1 (max (-2 - z) (min z (max (-1) (2 - z)))) = -2 - z
    rw [ha, hb, hc, min_eq_right (by linarith)]
  · have hge := not_lt.mp hlt
    have ha : max (-1) (2 - z) = 2 - z := max_eq_right (by linarith)
    have hb : min z (2 - z) = 2 - z := min_eq_right (by linarith)
    have hc : max (-2 - z) (2 - z) = 2 - z := max_eq_right (by linarith)
    change min 1 (max (-2 - z) (min z (max (-1) (2 - z)))) = 2 - z
    rw [ha, hb, hc, min_eq_right (by linarith)]
  · exact reflectOmega_of_mem_opinionSpace ⟨not_lt.mp hlt, not_lt.mp hgt⟩

private lemma volume_preimage_reflectOmegaVec_Ioo_eq_zero {N : ℕ} {S : Set (Fin N → ℝ)}
    (hS : volume S = 0) :
    volume {Z : Fin N → ℝ | (∀ i, Z i ∈ Set.Ioo (-2) 2) ∧ reflectOmegaVec Z ∈ S} = 0 := by
  let branch (σ : Fin N → Fin 3) (Z : Fin N → ℝ) : Fin N → ℝ := fun i ↦ coordBranch (σ i) (Z i)
  have hsub : {Z : Fin N → ℝ | (∀ i, Z i ∈ Set.Ioo (-2) 2) ∧ reflectOmegaVec Z ∈ S} ⊆
      ⋃ σ : Fin N → Fin 3, branch σ ⁻¹' S := fun Z ⟨hZ_Ioo, hZ_mem⟩ ↦ by
    let σ : Fin N → Fin 3 := fun i ↦ if Z i < -1 then 0 else if 1 < Z i then 2 else 1
    refine Set.mem_iUnion.mpr ⟨σ, ?_⟩
    have heq : branch σ Z = reflectOmegaVec Z :=
      funext fun i ↦ (reflectOmega_eq_coordBranch_of_mem_Ioo (hZ_Ioo i)).symm
    change branch σ Z ∈ S
    rwa [heq]
  exact measure_mono_null hsub <| measure_iUnion_null fun σ ↦
    (volume_preserving_pi fun i ↦ measurePreserving_coordBranch (σ i))
      |>.quasiMeasurePreserving.preimage_null hS

private lemma volume_preimage_prod_reflectOmegaVec_Ioo_eq_zero {N : ℕ}
    {S : Set (ℝ × (Fin N → ℝ))} (hS : volume S = 0) :
    volume {p : ℝ × (Fin N → ℝ) | (∀ i, p.2 i ∈ Set.Ioo (-2) 2) ∧
      (p.1, reflectOmegaVec p.2) ∈ S} = 0 := by
  let branchProd (σ : Fin N → Fin 3) (p : ℝ × (Fin N → ℝ)) : ℝ × (Fin N → ℝ) :=
    (p.1, fun i ↦ coordBranch (σ i) (p.2 i))
  have hmp : ∀ σ : Fin N → Fin 3, MeasurePreserving (branchProd σ) volume volume := fun σ ↦ by
    rw [Measure.volume_eq_prod ℝ (Fin N → ℝ)]
    exact (MeasurePreserving.id volume).prod
      (volume_preserving_pi fun i ↦ measurePreserving_coordBranch (σ i))
  have hsub : {p : ℝ × (Fin N → ℝ) | (∀ i, p.2 i ∈ Set.Ioo (-2) 2) ∧
      (p.1, reflectOmegaVec p.2) ∈ S} ⊆ ⋃ σ : Fin N → Fin 3, branchProd σ ⁻¹' S := by
    rintro ⟨t, Z⟩ ⟨hZ_Ioo, hZ_mem⟩
    let σ : Fin N → Fin 3 := fun i ↦ if Z i < -1 then 0 else if 1 < Z i then 2 else 1
    refine Set.mem_iUnion.mpr ⟨σ, ?_⟩
    have heq : (fun i ↦ coordBranch (σ i) (Z i)) = reflectOmegaVec Z :=
      funext fun i ↦ (reflectOmega_eq_coordBranch_of_mem_Ioo (hZ_Ioo i)).symm
    change (t, fun i ↦ coordBranch (σ i) (Z i)) ∈ S
    rwa [heq]
  exact measure_mono_null hsub <| measure_iUnion_null fun σ ↦
    (hmp σ).quasiMeasurePreserving.preimage_null hS

/-- Mirror-folding `G` across `∂(opinionCube N)` cannot enlarge `filippovConvexification` at points
in `opinionCube N`. -/
theorem filippovConvexification_comp_reflectOmegaVec_subset {N : ℕ}
    (G : (Fin N → ℝ) → (Fin N → ℝ)) {X : Fin N → ℝ} (hX : X ∈ opinionCube N) :
    filippovConvexification (G ∘ reflectOmegaVec) X ⊆ filippovConvexification G X := by
  intro v hv
  rw [mem_filippovConvexification_iff]
  intro δ hδ S hS
  have hv_mem := mem_filippovConvexification_iff.mp hv (min δ 1) (lt_min hδ zero_lt_one) _
    (volume_preimage_reflectOmegaVec_Ioo_eq_zero hS)
  refine closure_mono (convexHull_mono ?_) hv_mem
  rintro _ ⟨Z, ⟨hZ_ball, hZ_notM⟩, rfl⟩
  have hZ_Ioo : ∀ i, Z i ∈ Set.Ioo (-2) 2 := fun i ↦ by
    have hd : |Z i - X i| < 1 := by
      rw [← Real.dist_eq]
      exact (dist_le_pi_dist Z X i).trans_lt
        ((Metric.mem_ball.mp hZ_ball).trans_le (min_le_right δ 1))
    exact ⟨by linarith [(abs_lt.mp hd).1, (hX i).1], by linarith [(abs_lt.mp hd).2, (hX i).2]⟩
  have hZ_refl_ball : reflectOmegaVec Z ∈ Metric.ball X δ := by
    rw [Metric.mem_ball, ← reflectOmegaVec_of_mem_opinionCube hX]
    have hlip := lipschitzWith_reflectOmegaVec.dist_le_mul Z X
    rw [NNReal.coe_one, one_mul] at hlip
    exact hlip.trans_lt ((Metric.mem_ball.mp hZ_ball).trans_le (min_le_left δ 1))
  exact ⟨reflectOmegaVec Z, ⟨hZ_refl_ball, fun hmem ↦ hZ_notM ⟨hZ_Ioo, hmem⟩⟩, rfl⟩

/-- Time-augmented mirror-folding across `∂(opinionCube N)` cannot enlarge `filippovConvexification`
at points `(t, X)` with `X ∈ opinionCube N`. -/
theorem filippovConvexification_timeAugmented_reflectOmegaVec_subset {N : ℕ}
    (H : ℝ → (Fin N → ℝ) → (Fin N → ℝ)) (t : ℝ) {X : Fin N → ℝ} (hX : X ∈ opinionCube N) :
    filippovConvexification (timeAugmentedField fun s Z ↦ H s (reflectOmegaVec Z)) (t, X) ⊆
      filippovConvexification (timeAugmentedField H) (t, X) := by
  intro w hw
  rw [mem_filippovConvexification_iff]
  intro δ hδ S hS
  have hw_mem := mem_filippovConvexification_iff.mp hw (min δ 1) (lt_min hδ zero_lt_one) _
    (volume_preimage_prod_reflectOmegaVec_Ioo_eq_zero hS)
  refine closure_mono (convexHull_mono ?_) hw_mem
  rintro _ ⟨⟨s, Z⟩, ⟨hball, hnotM⟩, rfl⟩
  have hZ_Ioo : ∀ i, Z i ∈ Set.Ioo (-2) 2 := fun i ↦ by
    have hdZ : dist Z X < 1 :=
      ((le_max_right _ _).trans_lt (Metric.mem_ball.mp hball)).trans_le (min_le_right δ 1)
    have hd : |Z i - X i| < 1 := by rw [← Real.dist_eq]; exact (dist_le_pi_dist Z X i).trans_lt hdZ
    exact ⟨by linarith [(abs_lt.mp hd).1, (hX i).1], by linarith [(abs_lt.mp hd).2, (hX i).2]⟩
  have hrefl_ball : (s, reflectOmegaVec Z) ∈ Metric.ball (t, X) δ := by
    rw [Metric.mem_ball, Prod.dist_eq]
    have hd1 : dist s t < δ :=
      ((le_max_left _ _).trans_lt (Metric.mem_ball.mp hball)).trans_le (min_le_left δ 1)
    have hd2 : dist (reflectOmegaVec Z) X < δ := by
      rw [← reflectOmegaVec_of_mem_opinionCube hX]
      have hlip := lipschitzWith_reflectOmegaVec.dist_le_mul Z X
      rw [NNReal.coe_one, one_mul] at hlip
      exact hlip.trans_lt
        (((le_max_right _ _).trans_lt (Metric.mem_ball.mp hball)).trans_le (min_le_left δ 1))
    exact max_lt hd1 hd2
  exact ⟨(s, reflectOmegaVec Z), ⟨hrefl_ball, fun hmem ↦ hnotM ⟨hZ_Ioo, hmem⟩⟩, by
    simp [timeAugmentedField_def]⟩

/-- Non-autonomous consensus weight normalization $Z(t, X, i) = \sum_{j=1}^N W(t, X)_{ij}$. -/
def nonautConsensusNorm {N : ℕ} (W : ℝ → (Fin N → ℝ) → Fin N → Fin N → ℝ)
    (t : ℝ) (X : Fin N → ℝ) (i : Fin N) : ℝ := ∑ j : Fin N, W t X i j

/-- Non-autonomous consensus-averaging vector field. -/
noncomputable def nonautConsensusField {N : ℕ} (α : Fin N → ℝ) (β : ℝ → Fin N → ℝ)
    (W : ℝ → (Fin N → ℝ) → Fin N → Fin N → ℝ) (t : ℝ) (X : Fin N → ℝ) (i : Fin N) : ℝ :=
  -α i * X i + β t i * (α i / nonautConsensusNorm W t X i) * ∑ j : Fin N, W t X i j * X j

/-- Autonomous consensus weight normalization $Z(X, i) = \sum_{j=1}^N W_0(X)_{ij}$. -/
def consensusNorm {N : ℕ} (W₀ : (Fin N → ℝ) → Fin N → Fin N → ℝ)
    (X : Fin N → ℝ) (i : Fin N) : ℝ := ∑ j : Fin N, W₀ X i j

/-- Autonomous consensus-averaging vector field. -/
noncomputable def consensusField {N : ℕ} (α : Fin N → ℝ)
    (W₀ : (Fin N → ℝ) → Fin N → Fin N → ℝ) (X : Fin N → ℝ) (i : Fin N) : ℝ :=
  -α i * X i + (α i / consensusNorm W₀ X i) * ∑ j : Fin N, W₀ X i j * X j

theorem nonautConsensusNorm_def {N : ℕ} (W : ℝ → (Fin N → ℝ) → Fin N → Fin N → ℝ)
    (t : ℝ) (X : Fin N → ℝ) (i : Fin N) :
    nonautConsensusNorm W t X i = ∑ j : Fin N, W t X i j := by rfl

theorem nonautConsensusField_def {N : ℕ} (α : Fin N → ℝ) (β : ℝ → Fin N → ℝ)
    (W : ℝ → (Fin N → ℝ) → Fin N → Fin N → ℝ) (t : ℝ) (X : Fin N → ℝ) (i : Fin N) :
    nonautConsensusField α β W t X i =
      -α i * X i + β t i * (α i / nonautConsensusNorm W t X i) * ∑ j : Fin N, W t X i j * X j := by
  rfl

theorem consensusNorm_def {N : ℕ} (W₀ : (Fin N → ℝ) → Fin N → Fin N → ℝ)
    (X : Fin N → ℝ) (i : Fin N) : consensusNorm W₀ X i = ∑ j : Fin N, W₀ X i j := by rfl

theorem consensusField_def {N : ℕ} (α : Fin N → ℝ) (W₀ : (Fin N → ℝ) → Fin N → Fin N → ℝ)
    (X : Fin N → ℝ) (i : Fin N) :
    consensusField α W₀ X i =
      -α i * X i + (α i / consensusNorm W₀ X i) * ∑ j : Fin N, W₀ X i j * X j := by rfl

/-- Difference-averaging representation of `consensusField` when `consensusNorm W₀ X i ≠ 0`. -/
theorem consensusField_eq_sum_sub {N : ℕ} (α : Fin N → ℝ)
    (W₀ : (Fin N → ℝ) → Fin N → Fin N → ℝ) (X : Fin N → ℝ) (i : Fin N)
    (hZ : consensusNorm W₀ X i ≠ 0) :
    consensusField α W₀ X i =
      α i * ∑ j : Fin N, (W₀ X i j / consensusNorm W₀ X i) * (X j - X i) := by
  have hsum_one : ∑ j : Fin N, W₀ X i j / consensusNorm W₀ X i = 1 := by
    rw [← Finset.sum_div, ← consensusNorm_def, div_self hZ]
  have hexpand : ∑ j : Fin N, (W₀ X i j / consensusNorm W₀ X i) * (X j - X i) =
      (∑ j : Fin N, W₀ X i j * X j) / consensusNorm W₀ X i - X i := by
    calc ∑ j : Fin N, (W₀ X i j / consensusNorm W₀ X i) * (X j - X i)
        = (∑ j : Fin N, (W₀ X i j * X j) / consensusNorm W₀ X i) -
            ∑ j : Fin N, (W₀ X i j / consensusNorm W₀ X i) * X i := by
          rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = (∑ j : Fin N, W₀ X i j * X j) / consensusNorm W₀ X i - X i := by
          rw [← Finset.sum_div, ← Finset.sum_mul, hsum_one, one_mul]
  rw [hexpand, consensusField_def]; ring

/-- Linear supremum-norm growth bound `‖nonautConsensusField α β W t Z‖ ≤ 2 * ‖α‖ * ‖Z‖` valid
even at states where `nonautConsensusNorm W t Z i = 0`. -/
theorem norm_nonautConsensusField_le {N : ℕ} {α : Fin N → ℝ} {β : ℝ → Fin N → ℝ}
    {W : ℝ → (Fin N → ℝ) → Fin N → Fin N → ℝ} (hα : ∀ i, 0 ≤ α i)
    (hβ : ∀ t i, β t i ∈ Set.Icc 0 1) (hW : ∀ t Z i j, 0 ≤ W t Z i j)
    (t : ℝ) (Z : Fin N → ℝ) :
    ‖nonautConsensusField α β W t Z‖ ≤ 2 * ‖α‖ * ‖Z‖ := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  have hαi : 0 ≤ α i := hα i
  have hαi_le : α i ≤ ‖α‖ := by
    simpa [Real.norm_eq_abs, abs_of_nonneg hαi] using norm_le_pi_norm α i
  have hZi_le : |Z i| ≤ ‖Z‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm Z i
  have hsum_abs : |∑ j : Fin N, W t Z i j * Z j| ≤ nonautConsensusNorm W t Z i * ‖Z‖ := by
    calc |∑ j : Fin N, W t Z i j * Z j|
        ≤ ∑ j : Fin N, |W t Z i j * Z j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin N, W t Z i j * ‖Z‖ := Finset.sum_le_sum fun j _ ↦ by
          rw [abs_mul, abs_of_nonneg (hW t Z i j)]
          exact mul_le_mul_of_nonneg_left
            (by simpa [Real.norm_eq_abs] using norm_le_pi_norm Z j) (hW t Z i j)
      _ = nonautConsensusNorm W t Z i * ‖Z‖ := by rw [← Finset.sum_mul, nonautConsensusNorm_def]
  have hZ_nonneg : 0 ≤ nonautConsensusNorm W t Z i := Finset.sum_nonneg fun j _ ↦ hW t Z i j
  rw [Real.norm_eq_abs, nonautConsensusField_def]
  rcases hZ_nonneg.eq_or_lt with hZ0 | hZpos
  · rw [← hZ0, div_zero, mul_zero, zero_mul, add_zero, abs_mul, abs_neg, abs_of_nonneg hαi]
    have hmul : α i * |Z i| ≤ ‖α‖ * ‖Z‖ :=
      mul_le_mul hαi_le hZi_le (abs_nonneg _) (norm_nonneg α)
    linarith [mul_nonneg (norm_nonneg α) (norm_nonneg Z)]
  · have hβ_abs : |β t i| ≤ 1 := abs_le.mpr ⟨by linarith [(hβ t i).1], (hβ t i).2⟩
    have hdiv_nn : 0 ≤ α i / nonautConsensusNorm W t Z i := div_nonneg hαi hZpos.le
    have hterm2 : |β t i * (α i / nonautConsensusNorm W t Z i) * ∑ j, W t Z i j * Z j| ≤
        α i * ‖Z‖ := by
      rw [abs_mul, abs_mul, abs_div, abs_of_nonneg hαi, abs_of_pos hZpos]
      calc |β t i| * (α i / nonautConsensusNorm W t Z i) * |∑ j, W t Z i j * Z j|
          ≤ 1 * (α i / nonautConsensusNorm W t Z i) * (nonautConsensusNorm W t Z i * ‖Z‖) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hβ_abs hdiv_nn) hsum_abs
              (abs_nonneg _) (mul_nonneg zero_le_one hdiv_nn)
        _ = α i * ‖Z‖ := by field_simp [hZpos.ne']
    have hmul : α i * ‖Z‖ ≤ ‖α‖ * ‖Z‖ := mul_le_mul_of_nonneg_right hαi_le (norm_nonneg Z)
    have hterm1 : |-α i * Z i| ≤ α i * ‖Z‖ := by
      rw [abs_mul, abs_neg, abs_of_nonneg hαi]; exact mul_le_mul_of_nonneg_left hZi_le hαi
    linarith [abs_add_le (-α i * Z i)
      (β t i * (α i / nonautConsensusNorm W t Z i) * ∑ j, W t Z i j * Z j)]

private lemma nonautConsensusField_le_sMax_sub {N : ℕ} [NeZero N] {α : Fin N → ℝ}
    {β : ℝ → Fin N → ℝ} {W : ℝ → (Fin N → ℝ) → Fin N → Fin N → ℝ}
    (hα : ∀ i, 0 ≤ α i) (hβ : ∀ t i, β t i ∈ Set.Icc 0 1) (hW : ∀ t Z i j, 0 ≤ W t Z i j)
    (t : ℝ) {Z : Fin N → ℝ} (hmax : 0 ≤ sMax Z) (i : Fin N) :
    nonautConsensusField α β W t Z i ≤ α i * (sMax Z - Z i) := by
  have hZ_nonneg : 0 ≤ nonautConsensusNorm W t Z i := Finset.sum_nonneg fun j _ ↦ hW t Z i j
  rw [nonautConsensusField_def]
  rcases hZ_nonneg.eq_or_lt with hZ0 | hZpos
  · rw [← hZ0, div_zero, mul_zero, zero_mul, add_zero]; nlinarith [hα i]
  · have hsum_le : ∑ j : Fin N, W t Z i j * Z j ≤ nonautConsensusNorm W t Z i * sMax Z := by
      calc ∑ j : Fin N, W t Z i j * Z j
          ≤ ∑ j : Fin N, W t Z i j * sMax Z :=
            Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (le_sMax Z j) (hW t Z i j)
        _ = nonautConsensusNorm W t Z i * sMax Z := by
            rw [← Finset.sum_mul, nonautConsensusNorm_def]
    have havg_le : (∑ j, W t Z i j * Z j) / nonautConsensusNorm W t Z i ≤ sMax Z :=
      (div_le_iff₀ hZpos).mpr (by linarith)
    have hβavg : β t i * ((∑ j, W t Z i j * Z j) / nonautConsensusNorm W t Z i) ≤ sMax Z := by
      rcases le_or_gt 0 ((∑ j, W t Z i j * Z j) / nonautConsensusNorm W t Z i) with hnn | hneg
      · exact (mul_le_mul (hβ t i).2 havg_le hnn zero_le_one).trans_eq (one_mul _)
      · exact (mul_nonpos_of_nonneg_of_nonpos (hβ t i).1 hneg.le).trans hmax
    have hrew : β t i * (α i / nonautConsensusNorm W t Z i) * ∑ j, W t Z i j * Z j =
        α i * (β t i * ((∑ j, W t Z i j * Z j) / nonautConsensusNorm W t Z i)) := by ring
    rw [hrew]; linarith [mul_le_mul_of_nonneg_left hβavg (hα i)]

private lemma deriv_sMax_nonpos_of_active_nonpos {N : ℕ} [NeZero N] {Y : ℝ → Fin N → ℝ}
    {w : Fin N → ℝ} {t d : ℝ} (hdY : HasDerivAt Y w t)
    (hdMax : HasDerivAt (fun s ↦ sMax (Y s)) d t)
    (hact : ∀ i : Fin N, Y t i = sMax (Y t) → w i ≤ 0) : d ≤ 0 := by
  classical
  let A : Finset (Fin N) := Finset.univ.filter fun i ↦ Y t i = sMax (Y t)
  obtain ⟨i₀, hi₀⟩ := exists_eq_sMax (Y t)
  have hA_ne : A.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀⟩⟩
  have hshift_cont : ContinuousAt (fun h : ℝ ↦ Y (t + h)) 0 := by
    have h1 : ContinuousAt (fun h : ℝ ↦ t + h) 0 :=
      (continuous_const.add continuous_id).continuousAt
    exact ContinuousAt.comp (by simpa only [add_zero] using hdY.continuousAt) h1
  have hev_act : ∀ᶠ h in 𝓝[>] (0 : ℝ), ∃ i ∈ A, sMax (Y (t + h)) = Y (t + h) i := by
    have hall : ∀ j : Fin N, ∀ᶠ h in 𝓝[>] (0 : ℝ), j ∉ A → Y (t + h) j < Y (t + h) i₀ := by
      intro j
      by_cases hj : j ∈ A
      · exact Eventually.of_forall fun _ hnot ↦ absurd hj hnot
      · have hne : Y t j ≠ sMax (Y t) := fun heq ↦
          hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, heq⟩)
        have hlt : Y t j < Y t i₀ := hi₀ ▸ (le_sMax (Y t) j).lt_of_ne hne
        have h1 : Tendsto (fun h : ℝ ↦ Y (t + h) j) (𝓝[>] 0) (𝓝 (Y t j)) := by
          have hc : ContinuousAt (fun h : ℝ ↦ Y (t + h) j) 0 :=
            (continuous_apply j).continuousAt.comp hshift_cont
          simpa only [add_zero] using hc.tendsto.mono_left nhdsWithin_le_nhds
        have h2 : Tendsto (fun h : ℝ ↦ Y (t + h) i₀) (𝓝[>] 0) (𝓝 (Y t i₀)) := by
          have hc : ContinuousAt (fun h : ℝ ↦ Y (t + h) i₀) 0 :=
            (continuous_apply i₀).continuousAt.comp hshift_cont
          simpa only [add_zero] using hc.tendsto.mono_left nhdsWithin_le_nhds
        exact ((tendsto_order.mp (h2.sub h1)).1 0 (sub_pos.mpr hlt)).mono
          fun _ hh _ ↦ sub_pos.mp hh
    filter_upwards [Filter.eventually_all.mpr hall] with h hh
    obtain ⟨m, hm⟩ := exists_eq_sMax (Y (t + h))
    refine ⟨m, ?_, hm.symm⟩
    by_contra hm_not
    linarith [hh m hm_not, le_sMax (Y (t + h)) i₀]
  have hslope_le : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      h⁻¹ * (sMax (Y (t + h)) - sMax (Y t)) ≤
        A.sup' hA_ne (fun i ↦ h⁻¹ * (Y (t + h) i - Y t i)) := by
    filter_upwards [hev_act] with h ⟨i, hiA, hmax_eq⟩
    rw [hmax_eq, ← (Finset.mem_filter.mp hiA).2]
    exact Finset.le_sup' (fun k ↦ h⁻¹ * (Y (t + h) k - Y t k)) hiA
  have hlim_lhs : Tendsto (fun h : ℝ ↦ h⁻¹ * (sMax (Y (t + h)) - sMax (Y t))) (𝓝[>] 0) (𝓝 d) := by
    simpa [smul_eq_mul] using HasDerivAt.tendsto_slope_zero_right hdMax
  have hlim_i : ∀ i : Fin N,
      Tendsto (fun h : ℝ ↦ h⁻¹ * (Y (t + h) i - Y t i)) (𝓝[>] 0) (𝓝 (w i)) := fun i ↦ by
    have hdi : HasDerivAt (fun s ↦ Y s i) (w i) t :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) i).hasFDerivAt.comp_hasDerivAt
        t hdY
    simpa [smul_eq_mul] using HasDerivAt.tendsto_slope_zero_right hdi
  have hcont_sup : Continuous (fun u : Fin N → ℝ ↦ A.sup' hA_ne u) := by
    refine (LipschitzWith.of_le_add fun X Z ↦ ?_).continuous
    obtain ⟨i, hiA, hi⟩ := Finset.exists_mem_eq_sup' hA_ne X
    have hd := dist_le_pi_dist X Z i; rw [Real.dist_eq] at hd
    linarith [Finset.le_sup' Z hiA, (abs_le.mp hd).2, hi]
  have hlim_rhs : Tendsto (fun h : ℝ ↦ A.sup' hA_ne (fun i ↦ h⁻¹ * (Y (t + h) i - Y t i)))
      (𝓝[>] 0) (𝓝 (A.sup' hA_ne w)) :=
    (hcont_sup.tendsto w).comp (tendsto_pi_nhds.mpr hlim_i)
  exact (le_of_tendsto_of_tendsto hlim_lhs hlim_rhs hslope_le).trans
    ((Finset.sup'_le_iff hA_ne w).mpr fun i hiA ↦ hact i (Finset.mem_filter.mp hiA).2)

private lemma hasDerivAt_eq_zero_of_nonneg_of_eq_zero {φ : ℝ → ℝ} {t d : ℝ}
    (hnn : ∀ s, 0 ≤ φ s) (h0 : φ t = 0) (hd : HasDerivAt φ d t) : d = 0 := by
  have hright : 0 ≤ d := by
    refine ge_of_tendsto
      (by simpa [smul_eq_mul, h0] using HasDerivAt.tendsto_slope_zero_right hd) ?_
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    exact mul_nonneg (inv_nonneg.mpr hh.le) (hnn (t + h))
  have hleft : d ≤ 0 := by
    have h0_lim : Tendsto (fun h : ℝ ↦ h) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun h : ℝ ↦ t - h) (𝓝[>] 0) (𝓝[≠] t) :=
      tendsto_nhdsWithin_iff.mpr ⟨by simpa only [sub_zero] using
        (tendsto_const_nhds (x := t)).sub h0_lim,
        Filter.eventually_of_mem self_mem_nhdsWithin fun h (hh : 0 < h) ↦
          ne_of_lt (sub_lt_self t hh)⟩
    have hlim : Tendsto (fun h : ℝ ↦ (-h)⁻¹ * (φ (t - h) - φ t)) (𝓝[>] 0) (𝓝 d) :=
      ((hasDerivAt_iff_tendsto_slope.mp hd).comp h2).congr
        fun h ↦ by simp [slope, vsub_eq_sub, sub_sub_cancel_left]
    refine le_of_tendsto hlim ?_
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    rw [h0, sub_zero, inv_neg]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (inv_nonneg.mpr hh.le)) (hnn (t - h))
  exact le_antisymm hleft hright

/-- Upper barrier lemma: if `sMax (Y 0) ≤ 1` and active maximizers above `1` have nonpositive
velocity, then `sMax (Y t) ≤ 1` for all `t ≥ 0`. -/
private lemma sMax_le_one_of_active_nonpos {N : ℕ} [NeZero N]
    {F : ℝ → (Fin N → ℝ) → Set (Fin N → ℝ)} {Y : ℝ → Fin N → ℝ}
    (hY0 : sMax (Y 0) ≤ 1) (hsol : ODE.IsNonautDiffInclusionSolFrom F 0 Y)
    (hlip : ∀ T > 0, ∃ M : ℝ≥0, LipschitzOnWith M Y (Set.Icc 0 T))
    (hupper : ∀ t ≥ 0, 1 < sMax (Y t) → ∀ w ∈ F t (Y t), ∀ i, Y t i = sMax (Y t) → w i ≤ 0) :
    ∀ t ≥ 0, sMax (Y t) ≤ 1 := by
  intro T hT
  rcases hT.eq_or_lt with rfl | hT_pos
  · exact hY0
  obtain ⟨M, hY_lip⟩ := hlip T hT_pos
  let g : (Fin N → ℝ) → ℝ := fun Z ↦ max 0 (sMax Z - 1)
  have hg_lip : LipschitzWith 1 g :=
    (LipschitzWith.of_dist_le_mul fun a b ↦ by
      simpa [Real.dist_eq] using lipschitzWith_sMax.dist_le_mul a b).const_max 0
  have hφ_lip : LipschitzOnWith M (g ∘ Y) (Set.Icc 0 T) := by
    simpa using hg_lip.comp_lipschitzOnWith hY_lip
  obtain ⟨vMax, hvMax_int, hrepMax, haeMax⟩ :=
    ODE.lipschitzOnWith_isAbsolutelyContinuousOn hT_pos.le hφ_lip
  have hderiv_le : ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)), deriv (g ∘ Y) t ≤ 0 := by
    filter_upwards [hsol.ae_hasDerivAt_mem hT_pos.le, haeMax, ae_restrict_mem measurableSet_Icc]
      with t ⟨hdY, hw_mem⟩ ⟨hdφ, _⟩ htmem
    rw [hdφ.deriv]
    rcases le_or_gt (sMax (Y t)) 1 with hle1 | hgt1
    · exact (hasDerivAt_eq_zero_of_nonneg_of_eq_zero (fun _ ↦ le_max_left 0 _)
        (max_eq_left (by linarith)) hdφ).le
    · have hcont : ContinuousAt (fun s ↦ sMax (Y s)) t :=
        lipschitzWith_sMax.continuous.continuousAt.comp hdY.continuousAt
      have hev : (g ∘ Y) =ᶠ[𝓝 t] fun s ↦ sMax (Y s) - 1 := by
        filter_upwards [(tendsto_order.mp hcont).1 1 hgt1] with s hs
        exact max_eq_right (by linarith)
      have hdsMax : HasDerivAt (fun s ↦ sMax (Y s)) (vMax t) t := by
        simpa using (hdφ.congr_of_eventuallyEq hev.symm).add_const (1 : ℝ)
      exact deriv_sMax_nonpos_of_active_nonpos hdY hdsMax
        (hupper t htmem.1 hgt1 (deriv Y t) hw_mem)
  have hle0 : (g ∘ Y) T ≤ (g ∘ Y) 0 :=
    ODE.antitone_of_isAbsolutelyContinuousOn_ae_deriv_nonpos hT_pos.le
      ⟨vMax, hvMax_int, hrepMax⟩ hderiv_le
  have hg0 : (g ∘ Y) 0 = 0 := max_eq_left (by linarith)
  have hsub : sMax (Y T) - 1 ≤ 0 := (le_max_right 0 _).trans (hle0.trans_eq hg0)
  linarith

/-- Negation symmetry on `ℝ × (Fin N → ℝ)` for `filippovConvexification (timeAugmentedField H)`. -/
private lemma neg_mem_filippovConvexification_timeAugmented {N : ℕ}
    (H : ℝ → (Fin N → ℝ) → (Fin N → ℝ)) (t : ℝ) (Z : Fin N → ℝ) {w : ℝ × (Fin N → ℝ)}
    (hw : w ∈ filippovConvexification (timeAugmentedField H) (t, Z)) :
    (w.1, -w.2) ∈ filippovConvexification
      (timeAugmentedField fun s U ↦ -H s (-U)) (t, -Z) := by
  rw [mem_filippovConvexification_iff]
  intro δ hδ S hS
  let e : ℝ × (Fin N → ℝ) →L[ℝ] ℝ × (Fin N → ℝ) :=
    (ContinuousLinearMap.fst ℝ ℝ (Fin N → ℝ)).prod (-(ContinuousLinearMap.snd ℝ ℝ (Fin N → ℝ)))
  have he_mp : MeasurePreserving e volume volume := by
    rw [Measure.volume_eq_prod ℝ (Fin N → ℝ)]
    exact (MeasurePreserving.id volume).prod (Measure.measurePreserving_neg volume)
  have hw_mem := mem_filippovConvexification_iff.mp hw δ hδ (e ⁻¹' S)
    (he_mp.quasiMeasurePreserving.preimage_null hS)
  have h1 : e '' closure (convexHull ℝ
      (timeAugmentedField H '' (Metric.ball (t, Z) δ \ (e ⁻¹' S)))) ⊆
      closure (e.toLinearMap '' convexHull ℝ
        (timeAugmentedField H '' (Metric.ball (t, Z) δ \ (e ⁻¹' S)))) :=
    image_closure_subset_closure_image e.continuous
  have h2 : closure (e.toLinearMap '' convexHull ℝ
      (timeAugmentedField H '' (Metric.ball (t, Z) δ \ (e ⁻¹' S)))) ⊆
      closure (convexHull ℝ
        (timeAugmentedField (fun s U ↦ -H s (-U)) '' (Metric.ball (t, -Z) δ \ S))) := by
    rw [e.toLinearMap.image_convexHull]
    refine closure_mono (convexHull_mono ?_)
    rintro _ ⟨_, ⟨⟨s, U⟩, ⟨hball, hnotS⟩, rfl⟩, rfl⟩
    refine ⟨(s, -U), ⟨?_, hnotS⟩, ?_⟩
    · rw [Metric.mem_ball, Prod.dist_eq, dist_neg_neg]
      exact Metric.mem_ball.mp hball
    · simp [e, timeAugmentedField_def]
  exact h2 (h1 ⟨w, hw_mem, rfl⟩)

private lemma sol_neg_of_timeAugmented_sol {N : ℕ}
    {H : ℝ → (Fin N → ℝ) → (Fin N → ℝ)} {t₀ : ℝ} {Y : ℝ → Fin N → ℝ}
    (hsol : ODE.IsNonautDiffInclusionSolFrom
      (fun t x ↦ Prod.snd '' filippovConvexification (timeAugmentedField H) (t, x)) t₀ Y) :
    ODE.IsNonautDiffInclusionSolFrom
      (fun t x ↦ Prod.snd '' filippovConvexification
        (timeAugmentedField fun s U ↦ -H s (-U)) (t, x)) t₀ (-Y) := by
  have hsol_iff := ODE.isNonautDiffInclusionSolFrom_iff.mp hsol
  refine ODE.isNonautDiffInclusionSolFrom_iff.mpr ⟨hsol_iff.1.neg, fun T hT ↦ ?_⟩
  obtain ⟨v, hv_int, hrep, hae⟩ := ODE.isNonautDiffInclusionSolOn_iff.mp (hsol_iff.2 T hT)
  refine ODE.isNonautDiffInclusionSolOn_iff.mpr ⟨-v, hv_int.neg, fun t ht ↦ ?_, ?_⟩
  · change -Y t = -Y t₀ + ∫ s in t₀..t, -v s
    rw [intervalIntegral.integral_neg, hrep t ht, neg_add]
  · filter_upwards [hae] with s ⟨w, hw_mem, hw2⟩
    refine ⟨(w.1, -w.2), neg_mem_filippovConvexification_timeAugmented H s (Y s) hw_mem, ?_⟩
    change -w.2 = -v s
    rw [hw2]

/-- **Universal $\Omega^N$ invariance for non-autonomous consensus Filippov solutions.** -/
theorem opinionCube_invariant_of_nonautFilippovSolution_consensusField {N : ℕ} [NeZero N]
    {α : Fin N → ℝ} {β : ℝ → Fin N → ℝ} {W : ℝ → (Fin N → ℝ) → Fin N → Fin N → ℝ}
    (hα : ∀ i, 0 ≤ α i) (hβ : ∀ t i, β t i ∈ Set.Icc 0 1) (hW : ∀ t Z i j, 0 ≤ W t Z i j)
    {Y : ℝ → Fin N → ℝ} (hY0 : Y 0 ∈ opinionCube N)
    (hsol : IsNonautFilippovSolution (nonautConsensusField α β W) 0 Y) :
    ∀ t ≥ 0, Y t ∈ opinionCube N := by
  have hmax_gen : ∀ {W' : ℝ → (Fin N → ℝ) → Fin N → Fin N → ℝ} {Z_sol : ℝ → Fin N → ℝ},
      (∀ t Z i j, 0 ≤ W' t Z i j) → sMax (Z_sol 0) ≤ 1 →
      ODE.IsNonautDiffInclusionSolFrom
        (fun t x ↦ Prod.snd '' filippovConvexification
          (timeAugmentedField (nonautConsensusField α β W')) (t, x)) 0 Z_sol →
      ∀ t ≥ 0, sMax (Z_sol t) ≤ 1 := by
    intro W' Z_sol hW' hZ0 hZsol
    have hZ_iff := ODE.isNonautDiffInclusionSolFrom_iff.mp hZsol
    have hlip : ∀ T > 0, ∃ M : ℝ≥0, LipschitzOnWith M Z_sol (Set.Icc 0 T) := fun T hT ↦ by
      obtain ⟨v, hv_int, hrep, hae⟩ := ODE.isNonautDiffInclusionSolOn_iff.mp (hZ_iff.2 T hT)
      obtain ⟨R, hR⟩ := (isCompact_Icc.image_of_continuousOn
        (hZ_iff.1.mono Set.Icc_subset_Ici_self)).exists_bound_of_continuousOn continuousOn_id
      let B : ℝ := max 1 (2 * ‖α‖ * (max R 0 + 1))
      refine ⟨⟨B, le_trans zero_le_one (le_max_left _ _)⟩,
        ODE.IsAbsolutelyContinuousOn.lipschitzOnWith_of_ae_norm_le hv_int hrep ?_⟩
      filter_upwards [hae, ae_restrict_mem measurableSet_Icc] with t ⟨w, hw_mem, hw_eq⟩ htmem
      have hZt : ‖Z_sol t‖ ≤ max R 0 := (hR (Z_sol t) ⟨t, htmem, rfl⟩).trans (le_max_left R 0)
      have hw_ball : w ∈ Metric.closedBall (0 : ℝ × (Fin N → ℝ)) B := by
        refine filippovConvexification_subset_of_ball_diff_null
          (convex_closedBall 0 B) Metric.isClosed_closedBall zero_lt_one measure_empty
          (fun p hp ↦ ?_) hw_mem
        have hp2 : ‖p.2‖ ≤ max R 0 + 1 := by
          have hd : ‖p.2 - Z_sol t‖ < 1 := by
            rw [← dist_eq_norm]; exact (le_max_right _ _).trans_lt (Metric.mem_ball.mp hp.1)
          linarith [norm_sub_norm_le p.2 (Z_sol t)]
        rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, timeAugmentedField_def]
        exact max_le (by rw [Real.norm_eq_abs, abs_one]; exact le_max_left 1 _)
          ((norm_nonautConsensusField_le hα hβ hW' p.1 p.2).trans
            ((mul_le_mul_of_nonneg_left hp2 (by positivity)).trans (le_max_right 1 _)))
      have hw_norm : ‖w‖ ≤ B := by simpa [Metric.mem_closedBall, dist_zero_right] using hw_ball
      rw [← hw_eq]
      exact (norm_snd_le w).trans hw_norm
    refine sMax_le_one_of_active_nonpos hZ0 hZsol hlip ?_
    rintro t _ hgt1 _ ⟨w, hw_mem, rfl⟩ i hi_eq
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add]
    have hαi : 0 ≤ α i := hα i
    let δ : ℝ := min ((sMax (Z_sol t) - 1) / 2) (ε / (2 * (α i + 1)))
    have hδ : 0 < δ := lt_min (by linarith) (by positivity)
    let L : ℝ × (Fin N → ℝ) →ₗ[ℝ] ℝ :=
      (LinearMap.proj i).comp (LinearMap.snd ℝ ℝ (Fin N → ℝ))
    exact filippovConvexification_subset_of_ball_diff_null
      ((convex_Iic ε).linear_preimage L)
      (isClosed_le ((continuous_apply i).comp continuous_snd) continuous_const) hδ measure_empty
      (fun p hp ↦ by
        have hdZ : dist p.2 (Z_sol t) < δ :=
          (le_max_right _ _).trans_lt (Metric.mem_ball.mp hp.1)
        have hdMax : |sMax p.2 - sMax (Z_sol t)| < δ := by
          rw [← Real.dist_eq]
          have hlip_s := lipschitzWith_sMax.dist_le_mul p.2 (Z_sol t)
          rw [NNReal.coe_one, one_mul] at hlip_s
          exact hlip_s.trans_lt hdZ
        have hd_i : |p.2 i - Z_sol t i| < δ := by
          rw [← Real.dist_eq]; exact (dist_le_pi_dist p.2 (Z_sol t) i).trans_lt hdZ
        have hsMax_nn : 0 ≤ sMax p.2 := by
          have h1 : δ ≤ (sMax (Z_sol t) - 1) / 2 := min_le_left _ _
          linarith [(abs_lt.mp hdMax).1]
        have hdiff_le : sMax p.2 - p.2 i ≤ 2 * δ := by
          linarith [(abs_lt.mp hdMax).2, (abs_lt.mp hd_i).1, hi_eq]
        have hδ_ε : δ ≤ ε / (2 * (α i + 1)) := min_le_right _ _
        have hpos1 : 0 < α i + 1 := by linarith
        have hmul_ε : (α i + 1) * (2 * δ) ≤ ε := by
          calc (α i + 1) * (2 * δ)
              ≤ (α i + 1) * (2 * (ε / (2 * (α i + 1)))) :=
                mul_le_mul_of_nonneg_left (by linarith) hpos1.le
            _ = ε := by field_simp [hpos1.ne']
        simp only [Set.mem_preimage, Set.mem_Iic, L, LinearMap.coe_comp, Function.comp_apply,
          LinearMap.snd_apply, LinearMap.proj_apply, timeAugmentedField_def]
        calc nonautConsensusField α β W' p.1 p.2 i
            ≤ α i * (sMax p.2 - p.2 i) :=
              nonautConsensusField_le_sMax_sub hα hβ hW' p.1 hsMax_nn i
          _ ≤ α i * (2 * δ) := mul_le_mul_of_nonneg_left hdiff_le hαi
          _ ≤ (α i + 1) * (2 * δ) := by nlinarith [hδ.le]
          _ ≤ ε := hmul_ε) hw_mem
  rw [mem_opinionCube_iff_sMin_sMax] at hY0
  intro t ht
  rw [mem_opinionCube_iff_sMin_sMax]
  have h1 : sMax (Y t) ≤ 1 := hmax_gen hW hY0.2 hsol.isSol t ht
  have hneg_eq : (fun s U ↦ -nonautConsensusField α β W s (-U)) =
      nonautConsensusField α β (fun s U ↦ W s (-U)) := by
    ext s U i
    simp [nonautConsensusField_def, nonautConsensusNorm_def, mul_neg, Finset.sum_neg_distrib]
    ring
  have hneg_sol : ODE.IsNonautDiffInclusionSolFrom
      (fun s x ↦ Prod.snd '' filippovConvexification
        (timeAugmentedField (nonautConsensusField α β fun s U ↦ W s (-U))) (s, x)) 0 (-Y) := by
    rw [← hneg_eq]; exact sol_neg_of_timeAugmented_sol hsol.isSol
  have h2 : sMax ((-Y) t) ≤ 1 :=
    hmax_gen (fun s U i j ↦ hW s (-U) i j) (by change sMax (-Y 0) ≤ 1; rw [sMax_neg]; linarith)
      hneg_sol t ht
  change -1 ≤ sMin (Y t) ∧ sMax (Y t) ≤ 1
  have h2' : -sMin (Y t) ≤ 1 := by simpa [sMax_neg] using h2
  exact ⟨by linarith, h1⟩

/-- **Universal $\Omega^N$ invariance for autonomous consensus Filippov solutions.** -/
theorem opinionCube_invariant_of_filippovSolution_consensusField {N : ℕ} [NeZero N]
    {α : Fin N → ℝ} {W₀ : (Fin N → ℝ) → Fin N → Fin N → ℝ}
    (hα : ∀ i, 0 ≤ α i) (hW₀ : ∀ Z i j, 0 ≤ W₀ Z i j)
    {Y : ℝ → Fin N → ℝ} (hY0 : Y 0 ∈ opinionCube N)
    (hsol : IsFilippovSolution (consensusField α W₀) 0 Y) :
    ∀ t ≥ 0, Y t ∈ opinionCube N := by
  have heq : (fun _ : ℝ ↦ consensusField α W₀) =
      nonautConsensusField α (fun _ _ ↦ 1) (fun _ ↦ W₀) := by
    ext t Z i
    simp [consensusField_def, nonautConsensusField_def, consensusNorm_def, nonautConsensusNorm_def]
  exact opinionCube_invariant_of_nonautFilippovSolution_consensusField hα
    (fun _ _ ↦ ⟨zero_le_one, le_rfl⟩) (fun _ Z i j ↦ hW₀ Z i j) hY0
    (heq ▸ isNonautFilippovSolution_const_iff.mpr hsol)

/-- Bounded restoring drift outside $\Omega^N$ used in mirror-reflected Filippov existence. -/
private def penaltyVec {N : ℕ} (α : Fin N → ℝ) (Z : Fin N → ℝ) (i : Fin N) : ℝ :=
  -(2 * α i + 1) * clampOmega (Z i - clampOmega (Z i))

private lemma continuous_penaltyVec {N : ℕ} (α : Fin N → ℝ) : Continuous (penaltyVec α) :=
  continuous_pi fun i ↦ continuous_const.mul <|
    lipschitzWith_clampOmega.continuous.comp
      ((continuous_apply i).sub (lipschitzWith_clampOmega.continuous.comp (continuous_apply i)))

private lemma penaltyVec_of_mem_opinionCube {N : ℕ} (α : Fin N → ℝ) {X : Fin N → ℝ}
    (hX : X ∈ opinionCube N) : penaltyVec α X = 0 := by
  ext i
  rw [penaltyVec, clampOmega_of_mem_opinionSpace (hX i), sub_self]
  simp [clampOmega]

private lemma norm_penaltyVec_le {N : ℕ} {α : Fin N → ℝ} (hα : ∀ i, 0 ≤ α i) (Z : Fin N → ℝ) :
    ‖penaltyVec α Z‖ ≤ 2 * ‖α‖ + 1 := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  have hαi := hα i
  have hα_le : α i ≤ ‖α‖ := by simpa [Real.norm_eq_abs, abs_of_nonneg hαi] using norm_le_pi_norm α i
  have hc := clampOmega_mem_opinionSpace (Z i - clampOmega (Z i))
  have hc_abs : |clampOmega (Z i - clampOmega (Z i))| ≤ 1 := abs_le.mpr hc
  rw [Real.norm_eq_abs, penaltyVec, abs_mul, abs_neg, abs_of_nonneg (by positivity)]
  calc (2 * α i + 1) * |clampOmega (Z i - clampOmega (Z i))|
      ≤ (2 * α i + 1) * 1 := mul_le_mul_of_nonneg_left hc_abs (by positivity)
    _ ≤ 2 * ‖α‖ + 1 := by linarith

private lemma reflected_plus_penalty_nonpos_of_gt_one {N : ℕ} {α : Fin N → ℝ}
    {β : ℝ → Fin N → ℝ} {W : ℝ → (Fin N → ℝ) → Fin N → Fin N → ℝ}
    (hα : ∀ i, 0 ≤ α i) (hβ : ∀ t i, β t i ∈ Set.Icc 0 1) (hW : ∀ t Z i j, 0 ≤ W t Z i j)
    (s : ℝ) {Z : Fin N → ℝ} {i : Fin N} (hZi : 1 < Z i) :
    nonautConsensusField α β W s (reflectOmegaVec Z) i + penaltyVec α Z i ≤ 0 := by
  let Z' := reflectOmegaVec Z
  have hαi := hα i
  have hclamp : clampOmega (Z i) = 1 := by
    simp [clampOmega, min_eq_left hZi.le]
  have hrefl_lip : |reflectOmega (Z i) - 1| ≤ Z i - 1 := by
    have h1 := lipschitzWith_reflectOmega.dist_le_mul (Z i) 1
    have hr1 : reflectOmega 1 = 1 := reflectOmega_of_mem_opinionSpace ⟨by norm_num, le_rfl⟩
    rw [NNReal.coe_one, one_mul, hr1, Real.dist_eq, Real.dist_eq,
      abs_of_pos (sub_pos.mpr hZi)] at h1
    exact h1
  have hZ'i_eq : Z' i = reflectOmega (Z i) := rfl
  have hG_le1 : nonautConsensusField α β W s Z' i ≤ α i * (Z i - 1) := by
    have hZ_nn : 0 ≤ nonautConsensusNorm W s Z' i := Finset.sum_nonneg fun j _ ↦ hW s Z' i j
    rw [nonautConsensusField_def]
    have hrefl_lb : 2 - Z i ≤ reflectOmega (Z i) := by linarith [(abs_le.mp hrefl_lip).1]
    rcases hZ_nn.eq_or_lt with hZ0 | hZpos
    · rw [← hZ0, div_zero, mul_zero, zero_mul, add_zero, hZ'i_eq]
      nlinarith
    · have hsum_le : ∑ j, W s Z' i j * Z' j ≤ nonautConsensusNorm W s Z' i := by
        calc ∑ j, W s Z' i j * Z' j
            ≤ ∑ j, W s Z' i j * 1 := Finset.sum_le_sum fun j _ ↦
              mul_le_mul_of_nonneg_left (reflectOmega_mem_opinionSpace (Z j)).2 (hW s Z' i j)
          _ = nonautConsensusNorm W s Z' i := by simp [nonautConsensusNorm_def]
      have havg_le : (∑ j, W s Z' i j * Z' j) / nonautConsensusNorm W s Z' i ≤ 1 :=
        (div_le_one hZpos).mpr hsum_le
      have hβavg : β s i * ((∑ j, W s Z' i j * Z' j) / nonautConsensusNorm W s Z' i) ≤ 1 := by
        rcases le_or_gt 0 ((∑ j, W s Z' i j * Z' j) / nonautConsensusNorm W s Z' i) with hnn | hneg
        · exact (mul_le_mul (hβ s i).2 havg_le hnn zero_le_one).trans_eq (one_mul 1)
        · exact (mul_nonpos_of_nonneg_of_nonpos (hβ s i).1 hneg.le).trans zero_le_one
      have hrew : β s i * (α i / nonautConsensusNorm W s Z' i) * ∑ j, W s Z' i j * Z' j =
          α i * (β s i * ((∑ j, W s Z' i j * Z' j) / nonautConsensusNorm W s Z' i)) := by ring
      rw [hrew, hZ'i_eq]
      nlinarith [mul_le_mul_of_nonneg_left hβavg hαi]
  have hG_le2 : nonautConsensusField α β W s Z' i ≤ 2 * α i := by
    have hZ_nn : 0 ≤ nonautConsensusNorm W s Z' i := Finset.sum_nonneg fun j _ ↦ hW s Z' i j
    rw [nonautConsensusField_def]
    have hZ'i := reflectOmega_mem_opinionSpace (Z i)
    rcases hZ_nn.eq_or_lt with hZ0 | hZpos
    · rw [← hZ0, div_zero, mul_zero, zero_mul, add_zero, hZ'i_eq]
      nlinarith [hZ'i.1]
    · have hsum_le : ∑ j, W s Z' i j * Z' j ≤ nonautConsensusNorm W s Z' i := by
        calc ∑ j, W s Z' i j * Z' j
            ≤ ∑ j, W s Z' i j * 1 := Finset.sum_le_sum fun j _ ↦
              mul_le_mul_of_nonneg_left (reflectOmega_mem_opinionSpace (Z j)).2 (hW s Z' i j)
          _ = nonautConsensusNorm W s Z' i := by simp [nonautConsensusNorm_def]
      have havg_le : (∑ j, W s Z' i j * Z' j) / nonautConsensusNorm W s Z' i ≤ 1 :=
        (div_le_one hZpos).mpr hsum_le
      have hβavg : β s i * ((∑ j, W s Z' i j * Z' j) / nonautConsensusNorm W s Z' i) ≤ 1 := by
        rcases le_or_gt 0 ((∑ j, W s Z' i j * Z' j) / nonautConsensusNorm W s Z' i) with hnn | hneg
        · exact (mul_le_mul (hβ s i).2 havg_le hnn zero_le_one).trans_eq (one_mul 1)
        · exact (mul_nonpos_of_nonneg_of_nonpos (hβ s i).1 hneg.le).trans zero_le_one
      have hrew : β s i * (α i / nonautConsensusNorm W s Z' i) * ∑ j, W s Z' i j * Z' j =
          α i * (β s i * ((∑ j, W s Z' i j * Z' j) / nonautConsensusNorm W s Z' i)) := by ring
      rw [hrew, hZ'i_eq]
      nlinarith [hZ'i.1, mul_le_mul_of_nonneg_left hβavg hαi]
  dsimp only [penaltyVec]
  rw [hclamp]
  rcases le_or_gt (Z i) 2 with hle2 | hgt2
  · have hc : clampOmega (Z i - 1) = Z i - 1 :=
      clampOmega_of_mem_opinionSpace ⟨by linarith, by linarith⟩
    rw [hc]; nlinarith
  · have hc : clampOmega (Z i - 1) = 1 := by
      simp [clampOmega, min_eq_left (by linarith : 1 ≤ Z i - 1)]
    rw [hc]; linarith

private lemma reflectOmega_piecewise (u : ℝ) :
    reflectOmega u =
      if u < -3 then 1
      else if u < -1 then -2 - u
      else if u ≤ 1 then u
      else if u ≤ 3 then 2 - u
      else -1 := by
  rcases lt_or_ge u (-3) with h1 | h1
  · rw [ite_eq_left h1]
    have ha : max (-1) (2 - u) = 2 - u := max_eq_right (by linarith)
    have hb : min u (2 - u) = u := min_eq_left (by linarith)
    have hc : max (-2 - u) u = -2 - u := max_eq_left (by linarith)
    change min 1 (max (-2 - u) (min u (max (-1) (2 - u)))) = 1
    rw [ha, hb, hc, min_eq_left (by linarith)]
  · rw [ite_eq_right (not_lt.mpr h1)]
    rcases lt_or_ge u (-1) with h2 | h2
    · rw [ite_eq_left h2]
      have ha : max (-1) (2 - u) = 2 - u := max_eq_right (by linarith)
      have hb : min u (2 - u) = u := min_eq_left (by linarith)
      have hc : max (-2 - u) u = -2 - u := max_eq_left (by linarith)
      change min 1 (max (-2 - u) (min u (max (-1) (2 - u)))) = -2 - u
      rw [ha, hb, hc, min_eq_right (by linarith)]
    · rw [ite_eq_right (not_lt.mpr h2)]
      rcases le_or_gt u 1 with h3 | h3
      · rw [ite_eq_left h3]
        exact reflectOmega_of_mem_opinionSpace ⟨h2, h3⟩
      · rw [ite_eq_right (not_le.mpr h3)]
        rcases le_or_gt u 3 with h4 | h4
        · rw [ite_eq_left h4]
          have ha : max (-1) (2 - u) = 2 - u := max_eq_right (by linarith)
          have hb : min u (2 - u) = 2 - u := min_eq_right (by linarith)
          have hc : max (-2 - u) (2 - u) = 2 - u := max_eq_right (by linarith)
          change min 1 (max (-2 - u) (min u (max (-1) (2 - u)))) = 2 - u
          rw [ha, hb, hc, min_eq_right (by linarith)]
        · rw [ite_eq_right (not_le.mpr h4)]
          have ha : max (-1) (2 - u) = -1 := max_eq_left (by linarith)
          have hb : min u (-1) = -1 := min_eq_right (by linarith)
          have hc : max (-2 - u) (-1) = -1 := max_eq_right (by linarith)
          change min 1 (max (-2 - u) (min u (max (-1) (2 - u)))) = -1
          rw [ha, hb, hc, min_eq_right (by norm_num)]

private lemma reflectOmega_neg (u : ℝ) : reflectOmega (-u) = -reflectOmega u := by
  rw [reflectOmega_piecewise (-u), reflectOmega_piecewise u]
  split_ifs <;> linarith

private lemma clampOmega_neg (u : ℝ) : clampOmega (-u) = -clampOmega u := by
  rcases lt_or_ge u (-1) with h1 | h1
  · have ha : min 1 (-u) = 1 := min_eq_left (by linarith)
    have hb : min 1 u = u := min_eq_right (by linarith)
    simp only [clampOmega, ha, hb, max_eq_right (by norm_num : (-1 : ℝ) ≤ 1),
      max_eq_left h1.le, neg_neg]
  · rcases le_or_gt u 1 with h2 | h2
    · rw [clampOmega_of_mem_opinionSpace ⟨by linarith, by linarith⟩,
        clampOmega_of_mem_opinionSpace ⟨h1, h2⟩]
    · have ha : min 1 (-u) = -u := min_eq_right (by linarith)
      have hb : min 1 u = 1 := min_eq_left h2.le
      simp only [clampOmega, ha, hb, max_eq_left (by linarith : -u ≤ -1),
        max_eq_right (by norm_num : (-1 : ℝ) ≤ 1)]

/-- **Global non-autonomous Filippov well-posedness for consensus-averaging systems.** -/
theorem exists_global_nonautFilippovSolution_consensusField {N : ℕ} [NeZero N]
    {α : Fin N → ℝ} {β : ℝ → Fin N → ℝ} {W : ℝ → (Fin N → ℝ) → Fin N → Fin N → ℝ}
    (hα : ∀ i, 0 ≤ α i)
    (hβ_meas : ∀ i, Measurable (fun t ↦ β t i))
    (hβ_mem : ∀ t i, β t i ∈ Set.Icc 0 1)
    (hW_meas : ∀ i j, Measurable (Function.uncurry fun t X ↦ W t X i j))
    (hW_nonneg : ∀ t X i j, 0 ≤ W t X i j)
    (hW_diag : ∀ T > 0, ∃ δ > 0, ∀ t ∈ Set.Icc 0 T, ∀ X ∈ opinionCube N, ∀ i, δ ≤ W t X i i)
    {X₀ : Fin N → ℝ} (hX₀ : X₀ ∈ opinionCube N) :
    ∃ X : ℝ → Fin N → ℝ, X 0 = X₀ ∧
      IsNonautFilippovSolution (nonautConsensusField α β W) 0 X ∧
      (∀ t ≥ 0, X t ∈ opinionCube N) ∧
      ∀ t ≥ 0, ∀ i, 0 < nonautConsensusNorm W t (X t) i := by
  have hF_meas : Measurable (Function.uncurry (nonautConsensusField α β W)) := by
    refine measurable_pi_iff.mpr fun i ↦ ?_
    have hZ_meas : Measurable (fun p : ℝ × (Fin N → ℝ) ↦ nonautConsensusNorm W p.1 p.2 i) :=
      Finset.measurable_sum Finset.univ fun j _ ↦ hW_meas i j
    have hsum_meas : Measurable (fun p : ℝ × (Fin N → ℝ) ↦ ∑ j : Fin N, W p.1 p.2 i j * p.2 j) :=
      Finset.measurable_sum Finset.univ fun j _ ↦
        (hW_meas i j).mul ((measurable_pi_apply j).comp measurable_snd)
    exact ((measurable_const.mul ((measurable_pi_apply i).comp measurable_snd)).add
      ((((hβ_meas i).comp measurable_fst).mul (measurable_const.div hZ_meas)).mul hsum_meas))
  let H_mod : ℝ → (Fin N → ℝ) → (Fin N → ℝ) :=
    fun s Z ↦ nonautConsensusField α β W s (reflectOmegaVec Z) + penaltyVec α Z
  let R : ℝ := max 1 (4 * ‖α‖ + 1)
  have hAug_bdd : ∀ p : ℝ × (Fin N → ℝ), ‖timeAugmentedField H_mod p‖ ≤ R := fun p ↦ by
    have hZ'_norm : ‖reflectOmegaVec p.2‖ ≤ 1 := by
      rw [pi_norm_le_iff_of_nonneg zero_le_one]
      exact fun j ↦ by
        simpa [reflectOmegaVec, Real.norm_eq_abs, abs_le] using
          reflectOmega_mem_opinionSpace (p.2 j)
    have h1 := norm_nonautConsensusField_le hα hβ_mem hW_nonneg p.1 (reflectOmegaVec p.2)
    have h2 := norm_penaltyVec_le hα p.2
    rw [Prod.norm_def, timeAugmentedField_def]
    refine max_le (by rw [Real.norm_eq_abs, abs_one]; exact le_max_left 1 _)
      ((norm_add_le _ _).trans ?_)
    have hmul : 2 * ‖α‖ * ‖reflectOmegaVec p.2‖ ≤ 2 * ‖α‖ := by
      nlinarith [norm_nonneg α]
    exact (by linarith : ‖nonautConsensusField α β W p.1 (reflectOmegaVec p.2)‖ +
      ‖penaltyVec α p.2‖ ≤ 4 * ‖α‖ + 1).trans (le_max_right 1 _)
  have hMarchaud := isMarchaudMap_filippovConvexification hAug_bdd
  obtain ⟨γ, hγ0, hγ_sol⟩ := ODE.exists_isNonautDiffInclusionSolFrom_affine_marchaud
    (0 : (ℝ × (Fin N → ℝ)) →L[ℝ] (ℝ × (Fin N → ℝ))) hMarchaud.1
    (le_max_right R 0) hMarchaud.2 (t₀ := 0) (g := fun _ ↦ 0)
    (fun _ _ ↦ aestronglyMeasurable_const)
    (fun _ _ ↦ ⟨0, le_rfl, Eventually.of_forall fun _ ↦ by simp⟩) (0, X₀)
  have hγ_aug : ODE.IsNonautDiffInclusionSolFrom
      (fun _ p ↦ filippovConvexification (timeAugmentedField H_mod) p) 0 γ :=
    hγ_sol.mono_field fun _ _ _ y ⟨w, hw, hy⟩ ↦ by
      rwa [hy, zero_apply, add_zero, zero_add]
  obtain ⟨hτ, hX_mod_sol⟩ :=
    time_eq_and_snd_sol_of_timeAugmented_sol (by simp [hγ0]) hγ_aug
  let X : ℝ → Fin N → ℝ := fun t ↦ (γ t).2
  have hX0 : X 0 = X₀ := by simp [X, hγ0]
  have hX_cube : ∀ t ≥ 0, X t ∈ opinionCube N := by
    have hmax_gen : ∀ {W' : ℝ → (Fin N → ℝ) → Fin N → Fin N → ℝ} {Z_sol : ℝ → Fin N → ℝ},
        (∀ t Z i j, 0 ≤ W' t Z i j) → sMax (Z_sol 0) ≤ 1 →
        ODE.IsNonautDiffInclusionSolFrom
          (fun t x ↦ Prod.snd '' filippovConvexification
            (timeAugmentedField fun s Z ↦
              nonautConsensusField α β W' s (reflectOmegaVec Z) + penaltyVec α Z) (t, x)) 0 Z_sol →
        ∀ t ≥ 0, sMax (Z_sol t) ≤ 1 := by
      intro W' Z_sol hW' hZ0 hZsol
      have hlip : ∀ T > 0, ∃ M : ℝ≥0, LipschitzOnWith M Z_sol (Set.Icc 0 T) := fun T hT ↦ by
        obtain ⟨v, hv_int, hrep, hae⟩ := ODE.isNonautDiffInclusionSolOn_iff.mp
          ((ODE.isNonautDiffInclusionSolFrom_iff.mp hZsol).2 T hT)
        refine ⟨⟨R, le_trans zero_le_one (le_max_left _ _)⟩,
          ODE.IsAbsolutelyContinuousOn.lipschitzOnWith_of_ae_norm_le hv_int hrep ?_⟩
        filter_upwards [hae] with t ⟨w, hw_mem, hw_eq⟩
        have hb : ∀ p : ℝ × (Fin N → ℝ), ‖timeAugmentedField
            (fun s Z ↦ nonautConsensusField α β W' s (reflectOmegaVec Z) +
              penaltyVec α Z) p‖ ≤ R := by
          intro p
          have hZ'_norm : ‖reflectOmegaVec p.2‖ ≤ 1 := by
            rw [pi_norm_le_iff_of_nonneg zero_le_one]
            exact fun j ↦ by
              simpa [reflectOmegaVec, Real.norm_eq_abs, abs_le] using
                reflectOmega_mem_opinionSpace (p.2 j)
          have h1 := norm_nonautConsensusField_le hα hβ_mem hW' p.1 (reflectOmegaVec p.2)
          have h2 := norm_penaltyVec_le hα p.2
          rw [Prod.norm_def, timeAugmentedField_def]
          refine max_le (by rw [Real.norm_eq_abs, abs_one]; exact le_max_left 1 _)
            ((norm_add_le _ _).trans ?_)
          exact (by nlinarith [norm_nonneg α] :
            ‖nonautConsensusField α β W' p.1 (reflectOmegaVec p.2)‖ + ‖penaltyVec α p.2‖ ≤
              4 * ‖α‖ + 1).trans (le_max_right 1 _)
        have hw_le := norm_le_of_mem_filippovConvexification hb (t, Z_sol t) hw_mem
        rw [max_eq_left (le_trans zero_le_one (le_max_left 1 _))] at hw_le
        rw [← hw_eq]; exact (norm_snd_le w).trans hw_le
      refine sMax_le_one_of_active_nonpos hZ0 hZsol hlip ?_
      rintro t _ hgt1 _ ⟨w, hw_mem, rfl⟩ i hi_eq
      let δ : ℝ := (sMax (Z_sol t) - 1) / 2
      have hδ : 0 < δ := div_pos (sub_pos.mpr hgt1) zero_lt_two
      let L : ℝ × (Fin N → ℝ) →ₗ[ℝ] ℝ := (LinearMap.proj i).comp (LinearMap.snd ℝ ℝ (Fin N → ℝ))
      exact filippovConvexification_subset_of_ball_diff_null
        ((convex_Iic (0 : ℝ)).linear_preimage L)
        (isClosed_le ((continuous_apply i).comp continuous_snd) continuous_const) hδ measure_empty
        (fun p hp ↦ by
          have hdZ : |p.2 i - Z_sol t i| < δ := by
            rw [← Real.dist_eq]
            exact (dist_le_pi_dist p.2 (Z_sol t) i).trans_lt
              ((le_max_right _ _).trans_lt (Metric.mem_ball.mp hp.1))
          have hdZ' := (abs_lt.mp hdZ).1
          dsimp only [δ] at hdZ'
          have hp2i : 1 < p.2 i := by linarith
          simp only [Set.mem_preimage, Set.mem_Iic, L, LinearMap.coe_comp, Function.comp_apply,
            LinearMap.snd_apply, LinearMap.proj_apply, timeAugmentedField_def]
          exact reflected_plus_penalty_nonpos_of_gt_one hα hβ_mem hW' p.1 hp2i) hw_mem
    have hX0_mm := mem_opinionCube_iff_sMin_sMax.mp (hX0 ▸ hX₀)
    intro t ht
    rw [mem_opinionCube_iff_sMin_sMax]
    have h1 : sMax (X t) ≤ 1 := hmax_gen hW_nonneg hX0_mm.2 hX_mod_sol t ht
    have hrefl_neg : ∀ U : Fin N → ℝ, reflectOmegaVec (-U) = -reflectOmegaVec U := fun U ↦ by
      ext i; exact reflectOmega_neg (U i)
    have hpen_neg : ∀ U : Fin N → ℝ, -penaltyVec α (-U) = penaltyVec α U := fun U ↦ by
      ext i; simp only [Pi.neg_apply, penaltyVec, clampOmega_neg]
      have : -U i - -clampOmega (U i) = -(U i - clampOmega (U i)) := by ring
      rw [this, clampOmega_neg]; ring
    have hneg_mod_eq : (fun s U ↦ -H_mod s (-U)) =
        fun s U ↦ nonautConsensusField α β (fun s V ↦ W s (-V)) s (reflectOmegaVec U) +
          penaltyVec α U := by
      ext s U i
      have hpen_i : -penaltyVec α (-U) i = penaltyVec α U i := congrFun (hpen_neg U) i
      simp only [H_mod, Pi.add_apply, Pi.neg_apply, neg_add, hrefl_neg, hpen_i]
      simp [nonautConsensusField_def, nonautConsensusNorm_def, mul_neg, Finset.sum_neg_distrib]
      ring
    have hneg_sol : ODE.IsNonautDiffInclusionSolFrom
        (fun s x ↦ Prod.snd '' filippovConvexification
          (timeAugmentedField fun s U ↦ nonautConsensusField α β (fun s V ↦ W s (-V)) s
            (reflectOmegaVec U) + penaltyVec α U) (s, x)) 0 (-X) := by
      rw [← hneg_mod_eq]; exact sol_neg_of_timeAugmented_sol hX_mod_sol
    have h2 : sMax ((-X) t) ≤ 1 :=
      hmax_gen (fun s V i j ↦ hW_nonneg s (-V) i j)
        (by change sMax (-X 0) ≤ 1; rw [sMax_neg]; linarith [hX0_mm.1]) hneg_sol t ht
    have h2' : -sMin (X t) ≤ 1 := by simpa [sMax_neg] using h2
    exact ⟨by linarith, h1⟩
  have hX_sol : ODE.IsNonautDiffInclusionSolFrom
      (fun t x ↦ Prod.snd '' filippovConvexification
        (timeAugmentedField (nonautConsensusField α β W)) (t, x)) 0 X := by
    have hmod_iff := ODE.isNonautDiffInclusionSolFrom_iff.mp hX_mod_sol
    refine ODE.isNonautDiffInclusionSolFrom_iff.mpr ⟨hmod_iff.1, fun T hT ↦ ?_⟩
    obtain ⟨v, hv_int, hrep, hae⟩ := ODE.isNonautDiffInclusionSolOn_iff.mp (hmod_iff.2 T hT)
    refine ODE.isNonautDiffInclusionSolOn_iff.mpr ⟨v, hv_int, hrep, ?_⟩
    filter_upwards [hae, ae_restrict_mem measurableSet_Icc] with t ⟨w, hw_mem, hw2⟩ htmem
    have hX_mem := hX_cube t htmem.1
    have hsub1 := filippovConvexification_add_zero_subset
      (G := timeAugmentedField fun s Z ↦ nonautConsensusField α β W s (reflectOmegaVec Z))
      (p := fun q : ℝ × (Fin N → ℝ) ↦ ((0 : ℝ), penaltyVec α q.2))
      (x := (t, X t))
      (continuousAt_const.prodMk ((continuous_penaltyVec α).continuousAt.comp
        continuous_snd.continuousAt))
      (Prod.ext rfl (penaltyVec_of_mem_opinionCube α hX_mem))
    have heq_f : (fun q : ℝ × (Fin N → ℝ) ↦
        timeAugmentedField (fun s Z ↦ nonautConsensusField α β W s (reflectOmegaVec Z)) q +
          ((0 : ℝ), penaltyVec α q.2)) = timeAugmentedField H_mod := by
      ext q <;> simp [timeAugmentedField_def, H_mod]
    have hw_refl : w ∈ filippovConvexification
        (timeAugmentedField fun s Z ↦ nonautConsensusField α β W s (reflectOmegaVec Z)) (t, X t) :=
      hsub1 (heq_f ▸ hw_mem)
    exact ⟨w, filippovConvexification_timeAugmented_reflectOmegaVec_subset
      (nonautConsensusField α β W) t hX_mem hw_refl, hw2⟩
  refine ⟨X, hX0, ⟨hF_meas, hX_sol⟩, hX_cube, fun t ht i ↦ ?_⟩
  obtain ⟨δ, hδ, hδ_le⟩ := hW_diag (max t 1) (lt_of_lt_of_le zero_lt_one (le_max_right t 1))
  have hdiag_le : δ ≤ W t (X t) i i := hδ_le t ⟨ht, le_max_left t 1⟩ (X t) (hX_cube t ht) i
  have hself_le : W t (X t) i i ≤ nonautConsensusNorm W t (X t) i :=
    Finset.single_le_sum (fun j _ ↦ hW_nonneg t (X t) i j) (Finset.mem_univ i)
  exact hδ.trans_le (hdiag_le.trans hself_le)

/-- **Global autonomous Filippov well-posedness and hull monotonicity for consensus systems.** -/
theorem exists_global_filippovSolution_consensusField {N : ℕ} [NeZero N]
    {α : Fin N → ℝ} {W₀ : (Fin N → ℝ) → Fin N → Fin N → ℝ}
    (hα : ∀ i, 0 ≤ α i)
    (hW_meas : ∀ i j, Measurable (fun X ↦ W₀ X i j))
    (hW_nonneg : ∀ X i j, 0 ≤ W₀ X i j)
    {δ : ℝ} (hδ : 0 < δ) (hW_diag : ∀ X ∈ opinionCube N, ∀ i, δ ≤ W₀ X i i)
    {X₀ : Fin N → ℝ} (hX₀ : X₀ ∈ opinionCube N) :
    ∃ X : ℝ → Fin N → ℝ, X 0 = X₀ ∧
      IsFilippovSolution (consensusField α W₀) 0 X ∧
      (∀ t ≥ 0, X t ∈ opinionCube N) ∧
      (∀ t ≥ 0, ∀ i, δ ≤ consensusNorm W₀ (X t) i) ∧
      MonotoneOn (sMin ∘ X) (Set.Ici 0) ∧
      AntitoneOn (sMax ∘ X) (Set.Ici 0) := by
  let W₀_refl : (Fin N → ℝ) → Fin N → Fin N → ℝ := fun Z ↦ W₀ (reflectOmegaVec Z)
  have hW_refl_meas : ∀ i j, Measurable (fun Z ↦ W₀_refl Z i j) := fun i j ↦
    (hW_meas i j).comp lipschitzWith_reflectOmegaVec.continuous.measurable
  have hW_refl_nn : ∀ Z i j, 0 ≤ W₀_refl Z i j := fun Z i j ↦
    hW_nonneg (reflectOmegaVec Z) i j
  have heq_refl : (fun _ : ℝ ↦ consensusField α W₀_refl) =
      nonautConsensusField α (fun _ _ ↦ 1) (fun _ ↦ W₀_refl) := by
    ext t Z i
    simp [consensusField_def, nonautConsensusField_def, consensusNorm_def, nonautConsensusNorm_def]
  have hW_refl_diag : ∀ X ∈ opinionCube N, ∀ i, δ ≤ W₀_refl X i i := fun X _ i ↦
    hW_diag (reflectOmegaVec X) (reflectOmegaVec_mem_opinionCube X) i
  obtain ⟨X, hX0, hX_nonaut_refl, hX_cube, _⟩ :=
    exists_global_nonautFilippovSolution_consensusField (W := fun _ ↦ W₀_refl)
      hα (fun _ ↦ measurable_const) (fun _ _ ↦ ⟨zero_le_one, le_rfl⟩)
      (fun i j ↦ (hW_refl_meas i j).comp measurable_snd) (fun _ Z i j ↦ hW_refl_nn Z i j)
      (fun _ _ ↦ ⟨δ, hδ, fun _ _ Z hZ i ↦ hW_refl_diag Z hZ i⟩) hX₀
  have hX_aut_refl : IsFilippovSolution (consensusField α W₀_refl) 0 X :=
    isNonautFilippovSolution_const_iff.mp (heq_refl ▸ hX_nonaut_refl)
  have hnorm_refl_pos : ∀ Z i, 0 < consensusNorm W₀_refl Z i := fun Z i ↦ by
    have hdiag : δ ≤ W₀_refl Z i i :=
      hW_diag (reflectOmegaVec Z) (reflectOmegaVec_mem_opinionCube Z) i
    exact hδ.trans_le (hdiag.trans (Finset.single_le_sum (fun j _ ↦ hW_refl_nn Z i j)
      (Finset.mem_univ i)))
  have hF_meas : Measurable (consensusField α W₀) := by
    refine measurable_pi_iff.mpr fun i ↦ ?_
    have hZ_meas : Measurable (fun Z : Fin N → ℝ ↦ consensusNorm W₀ Z i) :=
      Finset.measurable_sum Finset.univ fun j _ ↦ hW_meas i j
    have hsum_meas : Measurable (fun Z : Fin N → ℝ ↦ ∑ j : Fin N, W₀ Z i j * Z j) :=
      Finset.measurable_sum Finset.univ fun j _ ↦ (hW_meas i j).mul (measurable_pi_apply j)
    exact (measurable_const.mul (measurable_pi_apply i)).add
      ((measurable_const.div hZ_meas).mul hsum_meas)
  have hsub_cube : ∀ {Y : Fin N → ℝ}, Y ∈ opinionCube N →
      filippovConvexification (consensusField α W₀_refl) Y ⊆
        filippovConvexification (consensusField α W₀) Y := by
    intro Y hY
    let p : (Fin N → ℝ) → (Fin N → ℝ) :=
      fun Z ↦ consensusField α W₀_refl Z - consensusField α W₀ (reflectOmegaVec Z)
    have hp0 : p Y = 0 := by
      ext i
      simp [p, consensusField_def, consensusNorm_def, W₀_refl,
        reflectOmegaVec_of_mem_opinionCube hY]
    have hp_cont : ContinuousAt p Y := by
      rw [Metric.continuousAt_iff]
      intro ε hε
      refine ⟨ε / (4 * (‖α‖ + 1)), by positivity, fun Z hZ ↦ ?_⟩
      rw [hp0, dist_zero_right, pi_norm_lt_iff hε]
      intro i
      have hαi := hα i
      have hα_le : α i ≤ ‖α‖ := by
        simpa [Real.norm_eq_abs, abs_of_nonneg hαi] using norm_le_pi_norm α i
      have hZn : consensusNorm W₀_refl Z i = consensusNorm W₀ (reflectOmegaVec Z) i := rfl
      have hZp : 0 < consensusNorm W₀ (reflectOmegaVec Z) i := by
        rw [← hZn]; exact hnorm_refl_pos Z i
      have hdiff_coord : ∀ j : Fin N, |Z j - reflectOmega (Z j)| ≤ 2 * dist Z Y := fun j ↦ by
        have h1 : |Z j - Y j| ≤ dist Z Y := by
          rw [← Real.dist_eq]; exact dist_le_pi_dist Z Y j
        have h2 : |reflectOmega (Z j) - Y j| ≤ dist Z Y := by
          rw [← reflectOmega_of_mem_opinionSpace (hY j), ← Real.dist_eq]
          have hlip_j := lipschitzWith_reflectOmega.dist_le_mul (Z j) (Y j)
          rw [NNReal.coe_one, one_mul] at hlip_j
          exact hlip_j.trans (dist_le_pi_dist Z Y j)
        have htri := abs_sub_le (Z j) (Y j) (reflectOmega (Z j))
        rw [abs_sub_comm (Y j) (reflectOmega (Z j))] at htri
        linarith
      have hpi : p Z i = -α i * (Z i - reflectOmega (Z i)) +
          (α i / consensusNorm W₀ (reflectOmegaVec Z) i) *
            ∑ j : Fin N, W₀ (reflectOmegaVec Z) i j * (Z j - reflectOmega (Z j)) := by
        have hsub_sum : ∑ j : Fin N, W₀_refl Z i j * Z j -
            ∑ j : Fin N, W₀ (reflectOmegaVec Z) i j * reflectOmegaVec Z j =
            ∑ j : Fin N, W₀ (reflectOmegaVec Z) i j * (Z j - reflectOmega (Z j)) := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun j _ ↦ by simp only [W₀_refl, reflectOmegaVec]; ring
        have href_i : reflectOmegaVec Z i = reflectOmega (Z i) := rfl
        simp only [p, Pi.sub_apply, consensusField_def, hZn, href_i]
        calc -α i * Z i + α i / consensusNorm W₀ (reflectOmegaVec Z) i *
              ∑ j, W₀_refl Z i j * Z j -
            (-α i * reflectOmega (Z i) + α i / consensusNorm W₀ (reflectOmegaVec Z) i *
              ∑ j, W₀ (reflectOmegaVec Z) i j * reflectOmegaVec Z j)
            = -α i * (Z i - reflectOmega (Z i)) +
              (α i / consensusNorm W₀ (reflectOmegaVec Z) i) *
                (∑ j, W₀_refl Z i j * Z j -
                  ∑ j, W₀ (reflectOmegaVec Z) i j * reflectOmegaVec Z j) := by ring
          _ = -α i * (Z i - reflectOmega (Z i)) +
              (α i / consensusNorm W₀ (reflectOmegaVec Z) i) *
                ∑ j, W₀ (reflectOmegaVec Z) i j * (Z j - reflectOmega (Z j)) := by rw [hsub_sum]
      have hsum_abs : |∑ j : Fin N, W₀ (reflectOmegaVec Z) i j * (Z j - reflectOmega (Z j))| ≤
          consensusNorm W₀ (reflectOmegaVec Z) i * (2 * dist Z Y) := by
        calc |∑ j : Fin N, W₀ (reflectOmegaVec Z) i j * (Z j - reflectOmega (Z j))|
            ≤ ∑ j : Fin N, |W₀ (reflectOmegaVec Z) i j * (Z j - reflectOmega (Z j))| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ j : Fin N, W₀ (reflectOmegaVec Z) i j * (2 * dist Z Y) := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              rw [abs_mul, abs_of_nonneg (hW_nonneg (reflectOmegaVec Z) i j)]
              exact mul_le_mul_of_nonneg_left (hdiff_coord j)
                (hW_nonneg (reflectOmegaVec Z) i j)
          _ = consensusNorm W₀ (reflectOmegaVec Z) i * (2 * dist Z Y) := by
              rw [← Finset.sum_mul, consensusNorm_def]
      have hterm2 : |(α i / consensusNorm W₀ (reflectOmegaVec Z) i) *
          ∑ j : Fin N, W₀ (reflectOmegaVec Z) i j * (Z j - reflectOmega (Z j))| ≤
          α i * (2 * dist Z Y) := by
        rw [abs_mul, abs_div, abs_of_nonneg hαi, abs_of_pos hZp]
        calc (α i / consensusNorm W₀ (reflectOmegaVec Z) i) *
              |∑ j, W₀ (reflectOmegaVec Z) i j * (Z j - reflectOmega (Z j))|
            ≤ (α i / consensusNorm W₀ (reflectOmegaVec Z) i) *
                (consensusNorm W₀ (reflectOmegaVec Z) i * (2 * dist Z Y)) :=
              mul_le_mul_of_nonneg_left hsum_abs (div_nonneg hαi hZp.le)
          _ = α i * (2 * dist Z Y) := by field_simp [hZp.ne']
      have hterm1 : |-α i * (Z i - reflectOmega (Z i))| ≤ α i * (2 * dist Z Y) := by
        rw [abs_mul, abs_neg, abs_of_nonneg hαi]
        exact mul_le_mul_of_nonneg_left (hdiff_coord i) hαi
      have hnorm_lt : 4 * (‖α‖ + 1) * dist Z Y < ε := by
        have hpos : 0 < 4 * (‖α‖ + 1) := by positivity
        calc 4 * (‖α‖ + 1) * dist Z Y
            < 4 * (‖α‖ + 1) * (ε / (4 * (‖α‖ + 1))) := mul_lt_mul_of_pos_left hZ hpos
          _ = ε := by field_simp [hpos.ne']
      rw [Real.norm_eq_abs, hpi]
      calc |-α i * (Z i - reflectOmega (Z i)) + (α i / consensusNorm W₀ (reflectOmegaVec Z) i) *
            ∑ j, W₀ (reflectOmegaVec Z) i j * (Z j - reflectOmega (Z j))|
          ≤ |-α i * (Z i - reflectOmega (Z i))| + |(α i / consensusNorm W₀ (reflectOmegaVec Z) i) *
              ∑ j, W₀ (reflectOmegaVec Z) i j * (Z j - reflectOmega (Z j))| := abs_add_le _ _
        _ ≤ α i * (2 * dist Z Y) + α i * (2 * dist Z Y) := add_le_add hterm1 hterm2
        _ = 4 * α i * dist Z Y := by ring
        _ ≤ 4 * (‖α‖ + 1) * dist Z Y := by nlinarith [dist_nonneg (x := Z) (y := Y)]
        _ < ε := hnorm_lt
    have hcomp_eq : (fun Z ↦ consensusField α W₀ (reflectOmegaVec Z) + p Z) =
        consensusField α W₀_refl := by ext Z i; simp [p]
    have hstep1 := filippovConvexification_add_zero_subset
      (G := fun Z ↦ consensusField α W₀ (reflectOmegaVec Z)) hp_cont hp0
    rw [hcomp_eq] at hstep1
    exact hstep1.trans
      (filippovConvexification_comp_reflectOmegaVec_subset (consensusField α W₀) hY)
  have hX_aut : IsFilippovSolution (consensusField α W₀) 0 X := by
    refine ⟨hF_meas, ODE.isNonautDiffInclusionSolFrom_iff.mpr
      ⟨(ODE.isNonautDiffInclusionSolFrom_iff.mp hX_aut_refl.isSol).1, fun T hT ↦ ?_⟩⟩
    obtain ⟨v, hv_int, hrep, hae⟩ := ODE.isNonautDiffInclusionSolOn_iff.mp
      ((ODE.isNonautDiffInclusionSolFrom_iff.mp hX_aut_refl.isSol).2 T hT)
    refine ODE.isNonautDiffInclusionSolOn_iff.mpr ⟨v, hv_int, hrep, ?_⟩
    filter_upwards [hae, ae_restrict_mem measurableSet_Icc] with t ht htmem
    exact hsub_cube (hX_cube t htmem.1) ht
  have hnorm_ge : ∀ t ≥ 0, ∀ i, δ ≤ consensusNorm W₀ (X t) i := fun t ht i ↦
    (hW_diag (X t) (hX_cube t ht) i).trans
      (Finset.single_le_sum (fun j _ ↦ hW_nonneg (X t) i j) (Finset.mem_univ i))
  have hsol_iff := ODE.isNonautDiffInclusionSolFrom_iff.mp hX_aut_refl.isSol
  have hlip : ∀ T > 0, ∃ M : ℝ≥0, LipschitzOnWith M X (Set.Icc 0 T) := fun T hT ↦ by
    obtain ⟨v, hv_int, hrep, hae⟩ := ODE.isNonautDiffInclusionSolOn_iff.mp (hsol_iff.2 T hT)
    refine ⟨⟨4 * ‖α‖, by positivity⟩,
      ODE.IsAbsolutelyContinuousOn.lipschitzOnWith_of_ae_norm_le hv_int hrep ?_⟩
    filter_upwards [hae, ae_restrict_mem measurableSet_Icc] with t ht htmem
    have hXt_norm : ‖X t‖ ≤ 1 := by
      rw [pi_norm_le_iff_of_nonneg zero_le_one]
      exact fun j ↦ by simpa [Real.norm_eq_abs, abs_le] using hX_cube t htmem.1 j
    have hbd := filippovConvexification_subset_of_ball_diff_null
      (convex_closedBall (0 : Fin N → ℝ) (4 * ‖α‖)) Metric.isClosed_closedBall zero_lt_one
      measure_empty (fun Z hZ ↦ ?_) ht
    · have hbd' : ‖v t‖ ≤ 4 * ‖α‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hbd
      exact hbd'
    · rw [Metric.mem_closedBall, dist_zero_right]
      have hZ_norm : ‖Z‖ ≤ 2 := by
        have hdist : ‖Z - X t‖ < 1 := by simpa [dist_eq_norm] using Metric.mem_ball.mp hZ.1
        linarith [norm_sub_norm_le Z (X t)]
      have h1 := norm_nonautConsensusField_le hα (fun _ _ ↦ ⟨zero_le_one, le_rfl⟩)
        (fun _ U i j ↦ hW_refl_nn U i j) 0 Z
      have heq0 : nonautConsensusField α (fun _ _ ↦ 1) (fun _ ↦ W₀_refl) 0 Z =
          consensusField α W₀_refl Z := by
        ext i; simp [nonautConsensusField_def, consensusField_def, nonautConsensusNorm_def,
          consensusNorm_def]
      rw [heq0] at h1
      exact h1.trans (by nlinarith [norm_nonneg α])
  have hsMax_anti_gen : ∀ {W' : (Fin N → ℝ) → Fin N → Fin N → ℝ} {Z_sol : ℝ → Fin N → ℝ},
      (∀ Z i j, 0 ≤ W' Z i j) → (∀ Z i, 0 < consensusNorm W' Z i) →
      (∀ T > 0, ∃ M : ℝ≥0, LipschitzOnWith M Z_sol (Set.Icc 0 T)) →
      ODE.IsNonautDiffInclusionSolFrom (fun _ x ↦ filippovConvexification (consensusField α W') x)
        0 Z_sol →
      AntitoneOn (sMax ∘ Z_sol) (Set.Ici 0) := by
    intro W' Z_sol hW' hZnorm hZlip hZsol a ha b hb hab
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    obtain ⟨M, hZ_lip⟩ := hZlip (b + 1) (by linarith [mem_Ici.mp hb])
    have hsMax_lip : LipschitzOnWith M (sMax ∘ Z_sol) (Set.Icc a b) := by
      simpa using lipschitzWith_sMax.comp_lipschitzOnWith
        (hZ_lip.mono (Set.Icc_subset_Icc (mem_Ici.mp ha) (by linarith)))
    obtain ⟨vMax, hvMax_int, hrepMax, haeMax⟩ :=
      ODE.lipschitzOnWith_isAbsolutelyContinuousOn hab hsMax_lip
    have hsub : Set.Icc a b ⊆ Set.Icc 0 (b + 1) :=
      Set.Icc_subset_Icc (mem_Ici.mp ha) (by linarith)
    have haeZ := ae_restrict_of_ae_restrict_of_subset hsub
      (hZsol.ae_hasDerivAt_mem (by linarith [mem_Ici.mp hb] : (0 : ℝ) ≤ b + 1))
    have hderiv_le : ∀ᵐ t ∂(volume.restrict (Set.Icc a b)), deriv (sMax ∘ Z_sol) t ≤ 0 := by
      filter_upwards [haeZ, haeMax] with t ⟨hdZ, hw_mem⟩ ⟨hdMax, _⟩
      rw [hdMax.deriv]
      refine deriv_sMax_nonpos_of_active_nonpos hdZ hdMax fun i hi_eq ↦ ?_
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      rw [zero_add]
      have hpos1 : 0 < α i + 1 := by linarith [hα i]
      let δ₁ : ℝ := ε / (2 * (α i + 1))
      have hδ₁ : 0 < δ₁ := by positivity
      let L : (Fin N → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj i
      exact filippovConvexification_subset_of_ball_diff_null
        ((convex_Iic ε).linear_preimage L) (isClosed_le (continuous_apply i) continuous_const)
        hδ₁ measure_empty (fun Z hZ ↦ by
          have hdZ_ball : dist Z (Z_sol t) < δ₁ := Metric.mem_ball.mp hZ.1
          have hdMax : |sMax Z - sMax (Z_sol t)| < δ₁ := by
            rw [← Real.dist_eq]
            have hlip_s := lipschitzWith_sMax.dist_le_mul Z (Z_sol t)
            rw [NNReal.coe_one, one_mul] at hlip_s
            exact hlip_s.trans_lt hdZ_ball
          have hdi : |Z i - Z_sol t i| < δ₁ := by
            rw [← Real.dist_eq]; exact (dist_le_pi_dist Z (Z_sol t) i).trans_lt hdZ_ball
          have hdiff : sMax Z - Z i ≤ 2 * δ₁ := by
            linarith [(abs_lt.mp hdMax).2, (abs_lt.mp hdi).1, hi_eq]
          have hZp := hZnorm Z i
          have hmul_ε : (α i + 1) * (2 * δ₁) ≤ ε := by
            have heq_ε : (α i + 1) * (2 * δ₁) = ε := by
              change (α i + 1) * (2 * (ε / (2 * (α i + 1)))) = ε
              field_simp [hpos1.ne']
            exact heq_ε.le
          change consensusField α W' Z i ≤ ε
          rw [consensusField_eq_sum_sub α W' Z i hZp.ne']
          have hsum_nonpos : ∑ j : Fin N, (W' Z i j / consensusNorm W' Z i) * (Z j - Z i) ≤
              sMax Z - Z i := by
            calc ∑ j : Fin N, (W' Z i j / consensusNorm W' Z i) * (Z j - Z i)
                ≤ ∑ j : Fin N, (W' Z i j / consensusNorm W' Z i) * (sMax Z - Z i) :=
                  Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
                    (sub_le_sub_right (le_sMax Z j) _) (div_nonneg (hW' Z i j) hZp.le)
              _ = (∑ j : Fin N, W' Z i j / consensusNorm W' Z i) * (sMax Z - Z i) := by
                  rw [← Finset.sum_mul]
              _ = 1 * (sMax Z - Z i) := by
                  rw [← Finset.sum_div, ← consensusNorm_def, div_self hZp.ne']
              _ = sMax Z - Z i := one_mul _
          calc α i * ∑ j, (W' Z i j / consensusNorm W' Z i) * (Z j - Z i)
              ≤ α i * (sMax Z - Z i) := mul_le_mul_of_nonneg_left hsum_nonpos (hα i)
            _ ≤ α i * (2 * δ₁) := mul_le_mul_of_nonneg_left hdiff (hα i)
            _ ≤ (α i + 1) * (2 * δ₁) := by nlinarith [hδ₁.le]
            _ ≤ ε := hmul_ε) hw_mem
    exact ODE.antitone_of_isAbsolutelyContinuousOn_ae_deriv_nonpos hab
      ⟨vMax, hvMax_int, hrepMax⟩ hderiv_le
  have hsMax_anti : AntitoneOn (sMax ∘ X) (Set.Ici 0) :=
    hsMax_anti_gen hW_refl_nn hnorm_refl_pos hlip hX_aut_refl.isSol
  have hsMin_mono : MonotoneOn (sMin ∘ X) (Set.Ici 0) := by
    have hneg_sol : ODE.IsNonautDiffInclusionSolFrom
        (fun _ x ↦ filippovConvexification (consensusField α fun Z ↦ W₀_refl (-Z)) x) 0 (-X) := by
      have hnonaut1 : ODE.IsNonautDiffInclusionSolFrom
          (fun t x ↦ Prod.snd '' filippovConvexification
            (timeAugmentedField fun _ U ↦ -consensusField α W₀_refl (-U)) (t, x)) 0 (-X) :=
        sol_neg_of_timeAugmented_sol (isNonautFilippovSolution_const_iff.mpr hX_aut_refl).isSol
      have hneg_eq : (fun (_ : ℝ) U ↦ -consensusField α W₀_refl (-U)) =
          fun _ U ↦ consensusField α (fun Z ↦ W₀_refl (-Z)) U := by
        ext _ U i
        simp [consensusField_def, consensusNorm_def, mul_neg, Finset.sum_neg_distrib]
        ring
      rw [hneg_eq] at hnonaut1
      have hiff := ODE.isNonautDiffInclusionSolFrom_iff.mp hnonaut1
      refine ODE.isNonautDiffInclusionSolFrom_iff.mpr ⟨hiff.1, fun T hT ↦ ?_⟩
      obtain ⟨v, hv_int, hrep, hae⟩ := ODE.isNonautDiffInclusionSolOn_iff.mp (hiff.2 T hT)
      refine ODE.isNonautDiffInclusionSolOn_iff.mpr ⟨v, hv_int, hrep, ?_⟩
      filter_upwards [hae] with s hs
      rwa [snd_image_filippovConvexification_const] at hs
    have hanti_neg : AntitoneOn (sMax ∘ (-X)) (Set.Ici 0) :=
      hsMax_anti_gen (fun Z i j ↦ hW_refl_nn (-Z) i j) (fun Z i ↦ hnorm_refl_pos (-Z) i)
        (fun T hT ↦ by
          obtain ⟨M, hM⟩ := hlip T hT
          exact ⟨M, one_mul M ▸ LipschitzWith.id.neg.comp_lipschitzOnWith hM⟩) hneg_sol
    intro a ha b hb hab
    have hle := hanti_neg ha hb hab
    change sMax ((-X) b) ≤ sMax ((-X) a) at hle
    have hsb : sMax ((-X) b) = -sMin (X b) := sMax_neg (X b)
    have hsa : sMax ((-X) a) = -sMin (X a) := sMax_neg (X a)
    change sMin (X a) ≤ sMin (X b)
    linarith
  exact ⟨X, hX0, hX_aut, hX_cube, hnorm_ge, hsMin_mono, hsMax_anti⟩

end ConsensusEngine

end Papers.arxiv_2311_16986
