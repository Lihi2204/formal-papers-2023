module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. H. Haydarov, "Kolmogorov extension
   theorem for non-probability measures on Cayley trees", arXiv:2305.15443,
   https://arxiv.org/abs/2305.15443. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Count
public import Papers.arxiv_2305_15443.ProbabilityExtension

import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Probability.ProductMeasure

/-!
# Kolmogorov's Extension Theorem for Non-Probability Measures on Cayley Trees

This module formalizes the finite-measure and infinite (`σ`-finite and cylinder-covered)
Kolmogorov extension theory on Cayley tree spin configuration spaces under standard Lean axioms,
developing:

1. Positive-radius ball consistency (`IsConsistentPosBallFamily`, `extendPosBallFamily`) and the
   finite-measure extension theorem (`existsUnique_measure_of_finite_ballConsistent`).
2. The finitely additive cylinder content `ballCylinderContent` ($\mu$ on $\mathcal{C}$) for
   arbitrary ball-consistent families of possibly infinite measures.
3. Truncated ball families `truncatedBallFamily` ($\mu_k^{(A)}$) and finite extensions
   `truncatedCylinderMeasure` ($\mu^{(A)}$) for finite-content cylinders $A \in \mathcal{C}$.
4. The covered Borel class `sigmaFiniteCylinderCovered` ($\mathcal{B}_0$) and canonical
   $\sigma$-finite measures `coveredMeasure` ($\mu^{(B)}$), cover-independence, and restriction
   consistency.
5. Uniqueness under $\Omega \in \mathcal{B}_0$ (`extension_unique_of_univ_mem_covered`),
   necessary and sufficient extension criteria
   (`existsUnique_extension_iff_coveredMeasure_eq_content`,
   `existsUnique_extension_iff_tsum_eq_content`), and the main `σ`-finite extension theorem
   (`existsUnique_measure_of_exists_sigmaFinite`).
6. Infinite `σ`-finite Cayley-tree witness and non-uniqueness sharpness counterexample via
   `MeasureTheory.Measure.count`.

## Main declarations

* `Papers.arxiv_2305_15443.IsConsistentPosBallFamily`,
  `Papers.arxiv_2305_15443.extendPosBallFamily`,
  `Papers.arxiv_2305_15443.isConsistentBallFamily_extendPosBallFamily`,
  `Papers.arxiv_2305_15443.forall_projectConfig_posBall_iff`.
* `Papers.arxiv_2305_15443.existsUnique_measure_of_finite_ballConsistent`,
  `Papers.arxiv_2305_15443.existsUnique_measure_of_finite_posBallConsistent`,
  `Papers.arxiv_2305_15443.existsUnique_measure_of_finite_ballConsistent_isTree`.
* `Papers.arxiv_2305_15443.ballCylinderContent`,
  `Papers.arxiv_2305_15443.ballCylinderContent_finsetCylinder`.
* `Papers.arxiv_2305_15443.truncatedBallFamily`,
  `Papers.arxiv_2305_15443.truncatedBallFamily_apply_of_max_le`,
  `Papers.arxiv_2305_15443.truncatedCylinderMeasure`,
  `Papers.arxiv_2305_15443.truncatedCylinderMeasure_eq_inter_of_subset`,
  `Papers.arxiv_2305_15443.truncatedCylinderMeasure_inter_eq_content`.
* `Papers.arxiv_2305_15443.sigmaFiniteCylinderCovered`,
  `Papers.arxiv_2305_15443.mem_sigmaFiniteCylinderCovered_iff_disjoint`,
  `Papers.arxiv_2305_15443.coveredMeasure`,
  `Papers.arxiv_2305_15443.coveredMeasure_apply_of_disjoint_cover`,
  `Papers.arxiv_2305_15443.coveredMeasure_eq_inter_of_subset`.
* `Papers.arxiv_2305_15443.extension_inter_eq_coveredMeasure`,
  `Papers.arxiv_2305_15443.extension_eq_coveredMeasure_univ`,
  `Papers.arxiv_2305_15443.extension_unique_of_univ_mem_covered`,
  `Papers.arxiv_2305_15443.existsUnique_extension_iff_coveredMeasure_eq_content`,
  `Papers.arxiv_2305_15443.existsUnique_extension_iff_tsum_eq_content`,
  `Papers.arxiv_2305_15443.existsUnique_measure_of_exists_sigmaFinite`,
  `Papers.arxiv_2305_15443.sigmaFinite_extension_of_exists_sigmaFinite`,
  `Papers.arxiv_2305_15443.existsUnique_measure_of_exists_sigmaFinite_posBall`,
  `Papers.arxiv_2305_15443.existsUnique_measure_of_exists_sigmaFinite_isTree`.
* `Papers.arxiv_2305_15443.exists_infinite_sigmaFinite_consistent_family_cayleyTree`,
  `Papers.arxiv_2305_15443.exists_nonUnique_extension_of_not_sigmaFinite_cayleyTree`.

## Source correspondence

Corresponds to Section 4 ("Kolmogorov's extension theorem for non-probability measures",
lines 334–404) of `main.tex` (`arXiv:2305.15443v1`):
* Lines 338–340: `IsConsistentPosBallFamily`, `extendPosBallFamily`,
  `isConsistentBallFamily_extendPosBallFamily`, `forall_projectConfig_posBall_iff`.
* Proposition 3 (`\label{3.1.}`, lines 341–345): `existsUnique_measure_of_finite_ballConsistent`,
  `existsUnique_measure_of_finite_posBallConsistent`,
  `existsUnique_measure_of_finite_ballConsistent_isTree`.
* Line 347: `ballCylinderContent`, `ballCylinderContent_finsetCylinder`.
* Lines 349–351 and `\label{e2.1}`: `truncatedBallFamily`, `truncatedBallFamily_apply_of_max_le`,
  `truncatedBallFamily_apply_eq_content`, `truncatedCylinderMeasure`,
  `projectConfig_truncatedCylinderMeasure`, `truncatedCylinderMeasure_cylinder`.
* Lines 353–356 and `\label{e2.2}`: `truncatedCylinderMeasure_eq_inter_of_subset`,
  `truncatedCylinderMeasure_inter_eq_content`.
* Lines 357–359: `sigmaFiniteCylinderCovered`, `mem_sigmaFiniteCylinderCovered_iff_disjoint`.
* Lines 360–377 and `\label{e2.3}`: `coveredMeasure`, `coveredMeasure_apply_of_disjoint_cover`.
* Lines 379–380 and `\label{e2.4}`: `coveredMeasure_eq_inter_of_subset`.
* Lines 383–391 and `\label{e3.5}`–`\label{e3.6}`: `extension_inter_eq_truncatedCylinderMeasure`,
  `extension_inter_eq_coveredMeasure`, `extension_eq_coveredMeasure_univ`.
* Proposition 4 (`\label{Prop 2.2.}`, line 392): `extension_unique_of_univ_mem_covered`,
  `extension_unique_of_univ_mem_covered_posBall`.
* Lines 394–398 and `\label{e2.7}`–`\label{e2.7.}`:
  `existsUnique_extension_iff_coveredMeasure_eq_content`,
  `existsUnique_extension_iff_tsum_eq_content`.
* Lines 400–403 and Theorem 4:
  `existsUnique_measure_of_exists_sigmaFinite`, `sigmaFinite_extension_of_exists_sigmaFinite`,
  `existsUnique_measure_of_exists_sigmaFinite_posBall`,
  `existsUnique_measure_of_exists_sigmaFinite_isTree`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2305_15443

open scoped ENNReal Function Topology

/-! ### 1. Positive-radius ball consistency bridge and finite-measure extension -/

section PosBallAndFiniteExtension

/-- Positive-radius ball consistency of a sequence $\{\mu_n\}_{n \ge 1}$ indexed by `n : ℕ`
(radius `n + 1`): $\pi_{V_{i+1}}(\mu_{j+1}) = \mu_{i+1}$ for all $i < j$. -/
def IsConsistentPosBallFamily {V Φ : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    (hConn : G.Connected) (x₀ : V)
    (μ : ∀ n : ℕ, MeasureTheory.Measure (LocalConfig (cayleyBall G hConn x₀ (n + 1)) Φ)) :
    Prop :=
  ∀ ⦃i j : ℕ⦄ (hij : i < j),
    projectLocal (cayleyBall_mono (Nat.add_le_add_right hij.le 1)) (μ j) = μ i

/-- Definitional unfolding of `IsConsistentPosBallFamily`. -/
theorem isConsistentPosBallFamily_def {V Φ : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    (hConn : G.Connected) (x₀ : V)
    (μ : ∀ n : ℕ, MeasureTheory.Measure (LocalConfig (cayleyBall G hConn x₀ (n + 1)) Φ)) :
    IsConsistentPosBallFamily G hConn x₀ μ =
      (∀ ⦃i j : ℕ⦄ (hij : i < j),
        projectLocal (cayleyBall_mono (Nat.add_le_add_right hij.le 1)) (μ j) = μ i) := rfl

/-- Characterization of `IsConsistentPosBallFamily`. -/
@[simp, grind =] theorem isConsistentPosBallFamily_iff {V Φ : Type*} (G : SimpleGraph V)
    [G.LocallyFinite] (hConn : G.Connected) (x₀ : V)
    (μ : ∀ n : ℕ, MeasureTheory.Measure (LocalConfig (cayleyBall G hConn x₀ (n + 1)) Φ)) :
    IsConsistentPosBallFamily G hConn x₀ μ ↔
      ∀ ⦃i j : ℕ⦄ (hij : i < j),
        projectLocal (cayleyBall_mono (Nat.add_le_add_right hij.le 1)) (μ j) = μ i := Iff.rfl

/-- Strict-inequality positive-radius ball consistency ($i < j$) is equivalent to non-strict
positive-radius consistency ($i \le j$). -/
theorem isConsistentPosBallFamily_iff_le {V Φ : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    (hConn : G.Connected) (x₀ : V)
    (μ : ∀ n : ℕ, MeasureTheory.Measure (LocalConfig (cayleyBall G hConn x₀ (n + 1)) Φ)) :
    IsConsistentPosBallFamily G hConn x₀ μ ↔
      ∀ ⦃i j : ℕ⦄ (hij : i ≤ j),
        projectLocal (cayleyBall_mono (Nat.add_le_add_right hij 1)) (μ j) = μ i := by
  refine ⟨fun hcons i j hij ↦ ?_, fun hle _ _ hij ↦ hle hij.le⟩
  rcases hij.eq_or_lt with rfl | hlt
  · exact projectLocal_self (cayleyBall_mono (Nat.add_le_add_right hij 1)) (μ i)
  · exact hcons hlt

/-- Any `IsConsistentBallFamily` indexed by `n ≥ 0` restricts to an `IsConsistentPosBallFamily`
indexed by positive radii `n + 1`. -/
theorem IsConsistentBallFamily.posBallFamily {V Φ : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    {hConn : G.Connected} {x₀ : V}
    {μ : ∀ n : ℕ, MeasureTheory.Measure (LocalConfig (cayleyBall G hConn x₀ n) Φ)}
    (hcompat : IsConsistentBallFamily G hConn x₀ μ) :
    IsConsistentPosBallFamily G hConn x₀ (fun n ↦ μ (n + 1)) :=
  fun _ _ hij ↦ hcompat (Nat.add_lt_add_right hij 1)

/-- Canonical extension of a positive-radius ball family $\{\mu_{n+1}\}_{n \ge 0}$ to all radii
$n \ge 0$, setting radius $0$ to $\pi_{V_0}(\mu_1)$. -/
noncomputable def extendPosBallFamily {V Φ : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    (hConn : G.Connected) (x₀ : V)
    (μ : ∀ n : ℕ, MeasureTheory.Measure (LocalConfig (cayleyBall G hConn x₀ (n + 1)) Φ)) :
    ∀ n : ℕ, MeasureTheory.Measure (LocalConfig (cayleyBall G hConn x₀ n) Φ)
  | 0 => projectLocal (cayleyBall_mono (Nat.zero_le 1)) (μ 0)
  | n + 1 => μ n

/-- Value of `extendPosBallFamily` at radius `0`. -/
@[simp] theorem extendPosBallFamily_zero {V Φ : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    (hConn : G.Connected) (x₀ : V)
    (μ : ∀ n : ℕ, MeasureTheory.Measure (LocalConfig (cayleyBall G hConn x₀ (n + 1)) Φ)) :
    extendPosBallFamily G hConn x₀ μ 0 =
      projectLocal (cayleyBall_mono (Nat.zero_le 1)) (μ 0) := rfl

/-- Value of `extendPosBallFamily` at positive radius `n + 1`. -/
@[simp] theorem extendPosBallFamily_succ {V Φ : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    (hConn : G.Connected) (x₀ : V)
    (μ : ∀ n : ℕ, MeasureTheory.Measure (LocalConfig (cayleyBall G hConn x₀ (n + 1)) Φ))
    (n : ℕ) :
    extendPosBallFamily G hConn x₀ μ (n + 1) = μ n := rfl

instance instIsFiniteMeasureExtendPosBallFamily {V Φ : Type*} (G : SimpleGraph V)
    [G.LocallyFinite] (hConn : G.Connected) (x₀ : V)
    (μ : ∀ n : ℕ, MeasureTheory.Measure (LocalConfig (cayleyBall G hConn x₀ (n + 1)) Φ))
    [∀ n, MeasureTheory.IsFiniteMeasure (μ n)] (n : ℕ) :
    MeasureTheory.IsFiniteMeasure (extendPosBallFamily G hConn x₀ μ n) := by
  cases n with
  | zero => rw [extendPosBallFamily_zero]; infer_instance
  | succ k => rw [extendPosBallFamily_succ]; infer_instance

/-- Extending a positive-radius consistent ball family to radius $0$ yields a ball-consistent
family over all $n \in \mathbb{N}$. -/
theorem isConsistentBallFamily_extendPosBallFamily {V Φ : Type*} (G : SimpleGraph V)
    [G.LocallyFinite] (hConn : G.Connected) (x₀ : V)
    {μ : ∀ n : ℕ, MeasureTheory.Measure (LocalConfig (cayleyBall G hConn x₀ (n + 1)) Φ)}
    (hcompat : IsConsistentPosBallFamily G hConn x₀ μ) :
    IsConsistentBallFamily G hConn x₀ (extendPosBallFamily G hConn x₀ μ) := by
  intro i j hij
  cases j with
  | zero => exact (Nat.not_lt_zero i hij).elim
  | succ k =>
    cases i with
    | zero =>
      rw [extendPosBallFamily_zero, extendPosBallFamily_succ,
        ← (isConsistentPosBallFamily_iff_le G hConn x₀ μ).mp hcompat (Nat.zero_le k),
        projectLocal_trans]
    | succ m =>
      rw [extendPosBallFamily_succ, extendPosBallFamily_succ]
      exact hcompat (Nat.lt_of_succ_lt_succ hij)

/-- Extending a positive-radius family along all balls $V_{n+1}$ ($n \ge 0$) is equivalent to
extending `extendPosBallFamily` along all balls $V_n$ ($n \ge 0$). -/
theorem forall_projectConfig_posBall_iff {V Φ : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    (hConn : G.Connected) (x₀ : V) (enum : ℕ ≃ V)
    (μ : ∀ n : ℕ, MeasureTheory.Measure (LocalConfig (cayleyBall G hConn x₀ (n + 1)) Φ))
    (P : MeasureTheory.Measure (ConfigSpace enum Φ)) :
    (∀ n : ℕ, projectConfig (cayleyBall G hConn x₀ (n + 1)) P = μ n) ↔
      (∀ n : ℕ, projectConfig (cayleyBall G hConn x₀ n) P =
        extendPosBallFamily G hConn x₀ μ n) := by
  refine ⟨fun h n ↦ ?_, fun h n ↦ by simpa only [extendPosBallFamily_succ] using h (n + 1)⟩
  cases n with
  | zero =>
    rw [extendPosBallFamily_zero, ← h 0,
      projectLocal_projectConfig (cayleyBall_mono (Nat.zero_le 1)) P]
  | succ k => exact h k

/-- In any ball-consistent family $\{\mu_n\}_{n \ge 0}$, every marginal has the same total mass
$\mu_n(\Omega_{V_n}) = \mu_0(\Omega_{V_0})$. -/
theorem ballFamily_measure_univ_eq {V Φ : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    (hConn : G.Connected) (x₀ : V)
    {μ : ∀ n : ℕ, MeasureTheory.Measure (LocalConfig (cayleyBall G hConn x₀ n) Φ)}
    (hcompat : IsConsistentBallFamily G hConn x₀ μ) (n : ℕ) :
    μ n Set.univ = μ 0 Set.univ := by
  rw [← (isConsistentBallFamily_iff_le G hConn x₀ μ).mp hcompat (Nat.zero_le n),
    projectLocal_def, MeasureTheory.Measure.map_apply (measurable_subfinsetRestrict _)
      MeasurableSet.univ,
    Set.preimage_univ]

/-- Any global Borel measure whose projection onto $V_0$ is finite is itself a finite measure. -/
theorem isFiniteMeasure_of_projectConfig_ball_eq {V Φ : Type*} (G : SimpleGraph V)
    [G.LocallyFinite] (hConn : G.Connected) (x₀ : V) (enum : ℕ ≃ V)
    {μ : ∀ n : ℕ, MeasureTheory.Measure (LocalConfig (cayleyBall G hConn x₀ n) Φ)}
    [MeasureTheory.IsFiniteMeasure (μ 0)]
    {P : MeasureTheory.Measure (ConfigSpace enum Φ)}
    (hP : ∀ n : ℕ, projectConfig (cayleyBall G hConn x₀ n) P = μ n) :
    MeasureTheory.IsFiniteMeasure P :=
  ⟨by
    rw [← projectConfig_univ (cayleyBall G hConn x₀ 0) P, hP 0]
    exact MeasureTheory.measure_lt_top (μ 0) Set.univ⟩

/-- **Finite-measure Kolmogorov extension on Cayley trees**: every ball-consistent sequence
$\{\mu_n\}_{n \ge 0}$ of finite Borel measures on $\Omega_{V_n}$ (for countable $\Phi$) extends to
a unique Borel measure $P$ on `ConfigSpace enum Φ` satisfying $\pi_{V_n}(P) = \mu_n$ for all
$n \in \mathbb{N}$. -/
theorem existsUnique_measure_of_finite_ballConsistent
    {V : Type*} (G : SimpleGraph V) [G.LocallyFinite] (hConn : G.Connected)
    (x₀ : V) (enum : ℕ ≃ V) {Φ : Type*} [Countable Φ]
    (μ : ∀ n : ℕ, MeasureTheory.Measure (LocalConfig (cayleyBall G hConn x₀ n) Φ))
    [∀ n, MeasureTheory.IsFiniteMeasure (μ n)]
    (hcompat : IsConsistentBallFamily G hConn x₀ μ) :
    ∃! P : MeasureTheory.Measure (ConfigSpace enum Φ),
      ∀ n : ℕ, projectConfig (cayleyBall G hConn x₀ n) P = μ n := by
  by_cases hc : μ 0 Set.univ = 0
  · refine ⟨0, fun n ↦ ?_, fun P' hP' ↦ ?_⟩
    · have hμn0 : μ n = 0 := MeasureTheory.Measure.measure_univ_eq_zero.mp
        ((ballFamily_measure_univ_eq G hConn x₀ hcompat n).trans hc)
      rw [hμn0, projectConfig_def, MeasureTheory.Measure.map_zero]
    · exact MeasureTheory.Measure.measure_univ_eq_zero.mp
        (by rw [← projectConfig_univ (cayleyBall G hConn x₀ 0) P', hP' 0, hc])
  · let c : ℝ≥0∞ := μ 0 Set.univ
    have hc_top : c ≠ ⊤ := MeasureTheory.measure_ne_top (μ 0) Set.univ
    let ν : ∀ n : ℕ, MeasureTheory.Measure (LocalConfig (cayleyBall G hConn x₀ n) Φ) :=
      fun n ↦ c⁻¹ • μ n
    have _ : ∀ n, MeasureTheory.IsProbabilityMeasure (ν n) := fun n ↦
      ⟨by
        simp only [ν, smul_apply, smul_eq_mul, ballFamily_measure_univ_eq G hConn x₀ hcompat n]
        exact ENNReal.inv_mul_cancel hc hc_top⟩
    have hν_compat : IsConsistentBallFamily G hConn x₀ ν := fun i j hij ↦ by
      simp only [ν, projectLocal_smul, hcompat hij]
    obtain ⟨Q, hQ_proj, _⟩ :=
      existsUnique_measure_of_ballConsistent_prob G hConn x₀ enum ν hν_compat
    let P : MeasureTheory.Measure (ConfigSpace enum Φ) := c • Q
    have hP_proj : ∀ n : ℕ, projectConfig (cayleyBall G hConn x₀ n) P = μ n := fun n ↦ by
      dsimp only [P, ν]
      rw [projectConfig_smul, hQ_proj n, smul_smul, ENNReal.mul_inv_cancel hc hc_top, one_smul]
    have _ : MeasureTheory.IsFiniteMeasure P :=
      isFiniteMeasure_of_projectConfig_ball_eq G hConn x₀ enum hP_proj
    exact ⟨P, hP_proj, fun P' hP'_proj ↦
      (ext_of_projectConfig_cayleyBall_eq G hConn x₀ enum fun n ↦
        (hP_proj n).trans (hP'_proj n).symm).symm⟩

/-- Finite-measure Kolmogorov extension stating both `IsFiniteMeasure P` and marginal recovery. -/
theorem existsUnique_finiteMeasure_of_finite_ballConsistent
    {V : Type*} (G : SimpleGraph V) [G.LocallyFinite] (hConn : G.Connected)
    (x₀ : V) (enum : ℕ ≃ V) {Φ : Type*} [Countable Φ]
    (μ : ∀ n : ℕ, MeasureTheory.Measure (LocalConfig (cayleyBall G hConn x₀ n) Φ))
    [∀ n, MeasureTheory.IsFiniteMeasure (μ n)]
    (hcompat : IsConsistentBallFamily G hConn x₀ μ) :
    ∃! P : MeasureTheory.Measure (ConfigSpace enum Φ),
      MeasureTheory.IsFiniteMeasure P ∧
      ∀ n : ℕ, projectConfig (cayleyBall G hConn x₀ n) P = μ n := by
  obtain ⟨P, hP_proj, hP_uniq⟩ :=
    existsUnique_measure_of_finite_ballConsistent G hConn x₀ enum μ hcompat
  exact ⟨P, ⟨isFiniteMeasure_of_projectConfig_ball_eq G hConn x₀ enum hP_proj, hP_proj⟩,
    fun P' ⟨_, hP'_proj⟩ ↦ hP_uniq P' hP'_proj⟩

/-- Positive-radius version ($n \ge 1$) of the finite-measure Kolmogorov extension on Cayley
trees. -/
theorem existsUnique_measure_of_finite_posBallConsistent
    {V : Type*} (G : SimpleGraph V) [G.LocallyFinite] (hConn : G.Connected)
    (x₀ : V) (enum : ℕ ≃ V) {Φ : Type*} [Countable Φ]
    (μ : ∀ n : ℕ, MeasureTheory.Measure (LocalConfig (cayleyBall G hConn x₀ (n + 1)) Φ))
    [∀ n, MeasureTheory.IsFiniteMeasure (μ n)]
    (hcompat : IsConsistentPosBallFamily G hConn x₀ μ) :
    ∃! P : MeasureTheory.Measure (ConfigSpace enum Φ),
      ∀ n : ℕ, projectConfig (cayleyBall G hConn x₀ (n + 1)) P = μ n := by
  obtain ⟨P, hP_ext, hP_uniq⟩ :=
    existsUnique_measure_of_finite_ballConsistent G hConn x₀ enum
      (extendPosBallFamily G hConn x₀ μ)
      (isConsistentBallFamily_extendPosBallFamily G hConn x₀ hcompat)
  exact ⟨P, (forall_projectConfig_posBall_iff G hConn x₀ enum μ P).mpr hP_ext,
    fun P' hP' ↦ hP_uniq P' ((forall_projectConfig_posBall_iff G hConn x₀ enum μ P').mp hP')⟩

/-- Tree specialization of `existsUnique_measure_of_finite_ballConsistent` for any locally finite
combinatorial tree `G`. -/
theorem existsUnique_measure_of_finite_ballConsistent_isTree
    {V : Type*} (G : SimpleGraph V) [G.LocallyFinite] (hTree : G.IsTree)
    (x₀ : V) (enum : ℕ ≃ V) {Φ : Type*} [Countable Φ]
    (μ : ∀ n : ℕ, MeasureTheory.Measure (LocalConfig (cayleyBall G hTree.connected x₀ n) Φ))
    [∀ n, MeasureTheory.IsFiniteMeasure (μ n)]
    (hcompat : IsConsistentBallFamily G hTree.connected x₀ μ) :
    ∃! P : MeasureTheory.Measure (ConfigSpace enum Φ),
      ∀ n : ℕ, projectConfig (cayleyBall G hTree.connected x₀ n) P = μ n :=
  existsUnique_measure_of_finite_ballConsistent G hTree.connected x₀ enum μ hcompat

end PosBallAndFiniteExtension

/-! ### 2. Finitely additive cylinder content $\mu$ on $\mathcal{C}$ -/

section CylinderContent

variable {V : Type*} (G : SimpleGraph V) [G.LocallyFinite] (hConn : G.Connected)
  (x₀ : V) (enum : ℕ ≃ V) {Φ : Type*}

private lemma localConfig_isEmpty_of_isEmpty_spin (n : ℕ) [IsEmpty Φ] :
    IsEmpty (LocalConfig (cayleyBall G hConn x₀ n) Φ) :=
  ⟨fun σ ↦ isEmptyElim (σ ⟨x₀, center_mem_cayleyBall G hConn x₀ n⟩)⟩

private noncomputable def ballCylinderFun
    (μ : ∀ n : ℕ, MeasureTheory.Measure (LocalConfig (cayleyBall G hConn x₀ n) Φ))
    (S : Set (ConfigSpace enum Φ)) : ℝ≥0∞ := by
  classical
  exact if hS : S ∈ cylinderField enum Φ then
    let h := (mem_cylinderField_iff_exists_cayleyBall G hConn x₀ enum).mp hS
    μ h.choose h.choose_spec.choose
  else 0

private lemma ballCylinderFun_finsetCylinder
    {μ : ∀ n : ℕ, MeasureTheory.Measure (LocalConfig (cayleyBall G hConn x₀ n) Φ)}
    (hcompat : IsConsistentBallFamily G hConn x₀ μ)
    (n : ℕ) (S : Set (LocalConfig (cayleyBall G hConn x₀ n) Φ)) :
    ballCylinderFun G hConn x₀ enum μ (finsetCylinder enum (cayleyBall G hConn x₀ n) S) =
      μ n S := by
  have hmem := finsetCylinder_mem_cylinderField enum (cayleyBall G hConn x₀ n) S
  have hex := (mem_cylinderField_iff_exists_cayleyBall G hConn x₀ enum).mp hmem
  let n' := hex.choose
  let S' := hex.choose_spec.choose
  have hS' : finsetCylinder enum (cayleyBall G hConn x₀ n) S =
      finsetCylinder enum (cayleyBall G hConn x₀ n') S' := hex.choose_spec.choose_spec
  rw [show ballCylinderFun G hConn x₀ enum μ
      (finsetCylinder enum (cayleyBall G hConn x₀ n) S) = μ n' S' from dite_eq_left hmem]
  cases isEmpty_or_nonempty Φ with
  | inl hΦ =>
    have _ : IsEmpty (LocalConfig (cayleyBall G hConn x₀ n) Φ) :=
      localConfig_isEmpty_of_isEmpty_spin G hConn x₀ n
    have _ : IsEmpty (LocalConfig (cayleyBall G hConn x₀ n') Φ) :=
      localConfig_isEmpty_of_isEmpty_spin G hConn x₀ n'
    rw [Set.eq_empty_of_isEmpty S, Set.eq_empty_of_isEmpty S',
      MeasureTheory.measure_empty, MeasureTheory.measure_empty]
  | inr _ =>
    let m : ℕ := max n n'
    have hnm := cayleyBall_mono (G := G) (hConn := hConn) (x₀ := x₀) (le_max_left n n')
    have hn'm := cayleyBall_mono (G := G) (hConn := hConn) (x₀ := x₀) (le_max_right n n')
    have hpre :
        LocalConfig.subfinsetRestrict hnm ⁻¹' S = LocalConfig.subfinsetRestrict hn'm ⁻¹' S' :=
      finsetCylinder_injective enum (cayleyBall G hConn x₀ m) (by
        rw [finsetCylinder_subfinsetRestrict enum hnm S,
          finsetCylinder_subfinsetRestrict enum hn'm S', hS'])
    have hle := (isConsistentBallFamily_iff_le G hConn x₀ μ).mp hcompat
    calc
      μ n' S' = projectLocal hn'm (μ m) S' := by rw [hle (le_max_right n n')]
      _ = μ m (LocalConfig.subfinsetRestrict hn'm ⁻¹' S') := projectLocal_apply hn'm (μ m) S'
      _ = μ m (LocalConfig.subfinsetRestrict hnm ⁻¹' S) := by rw [hpre]
      _ = projectLocal hnm (μ m) S := (projectLocal_apply hnm (μ m) S).symm
      _ = μ n S := by rw [hle (le_max_left n n')]

private lemma ballCylinderFun_union
    {μ : ∀ n : ℕ, MeasureTheory.Measure (LocalConfig (cayleyBall G hConn x₀ n) Φ)}
    (hcompat : IsConsistentBallFamily G hConn x₀ μ) {s t : Set (ConfigSpace enum Φ)}
    (hs : s ∈ cylinderField enum Φ) (ht : t ∈ cylinderField enum Φ) (hst : Disjoint s t) :
    ballCylinderFun G hConn x₀ enum μ (s ∪ t) =
      ballCylinderFun G hConn x₀ enum μ s + ballCylinderFun G hConn x₀ enum μ t := by
  obtain ⟨n₁, S₁, rfl⟩ := (mem_cylinderField_iff_exists_cayleyBall G hConn x₀ enum).mp hs
  obtain ⟨n₂, S₂, rfl⟩ := (mem_cylinderField_iff_exists_cayleyBall G hConn x₀ enum).mp ht
  let m : ℕ := max n₁ n₂
  have h1m := cayleyBall_mono (G := G) (hConn := hConn) (x₀ := x₀) (le_max_left n₁ n₂)
  have h2m := cayleyBall_mono (G := G) (hConn := hConn) (x₀ := x₀) (le_max_right n₁ n₂)
  let T₁ := LocalConfig.subfinsetRestrict h1m ⁻¹' S₁
  let T₂ := LocalConfig.subfinsetRestrict h2m ⁻¹' S₂
  have hs_m : finsetCylinder enum (cayleyBall G hConn x₀ n₁) S₁ =
      finsetCylinder enum (cayleyBall G hConn x₀ m) T₁ :=
    (finsetCylinder_subfinsetRestrict enum h1m S₁).symm
  have ht_m : finsetCylinder enum (cayleyBall G hConn x₀ n₂) S₂ =
      finsetCylinder enum (cayleyBall G hConn x₀ m) T₂ :=
    (finsetCylinder_subfinsetRestrict enum h2m S₂).symm
  rw [hs_m, ht_m, ← finsetCylinder_union,
    ballCylinderFun_finsetCylinder G hConn x₀ enum hcompat m (T₁ ∪ T₂),
    ballCylinderFun_finsetCylinder G hConn x₀ enum hcompat m T₁,
    ballCylinderFun_finsetCylinder G hConn x₀ enum hcompat m T₂]
  cases isEmpty_or_nonempty Φ with
  | inl hΦ =>
    have _ : IsEmpty (LocalConfig (cayleyBall G hConn x₀ m) Φ) :=
      localConfig_isEmpty_of_isEmpty_spin G hConn x₀ m
    rw [Set.eq_empty_of_isEmpty T₁, Set.eq_empty_of_isEmpty T₂, Set.empty_union,
      MeasureTheory.measure_empty, zero_add]
  | inr _ =>
    have hdisjT : Disjoint T₁ T₂ := by
      rw [Set.disjoint_iff_inter_eq_empty] at hst ⊢
      exact finsetCylinder_injective enum (cayleyBall G hConn x₀ m) (by
        rw [finsetCylinder_inter, ← hs_m, ← ht_m, hst, finsetCylinder_empty])
    exact MeasureTheory.measure_union hdisjT (measurableSet_localConfig T₂)

/-- Finitely additive cylinder content $\mu$ on the field $\mathcal{C}$ of cylinder sets
induced by a ball-consistent sequence $\{\mu_n\}_{n \ge 0}$ of possibly infinite measures on
$\Omega_{V_n}$. -/
@[no_expose] noncomputable def ballCylinderContent
    {μ : ∀ n : ℕ, MeasureTheory.Measure (LocalConfig (cayleyBall G hConn x₀ n) Φ)}
    (hcompat : IsConsistentBallFamily G hConn x₀ μ) :
    MeasureTheory.AddContent ℝ≥0∞ (cylinderField enum Φ) :=
  (isSetAlgebra_cylinderField enum Φ).isSetRing.addContent_of_union
    (ballCylinderFun G hConn x₀ enum μ)
    (by
      rw [← finsetCylinder_empty enum (cayleyBall G hConn x₀ 0),
        ballCylinderFun_finsetCylinder G hConn x₀ enum hcompat 0 ∅, MeasureTheory.measure_empty])
    (fun hs ht hst ↦ ballCylinderFun_union G hConn x₀ enum hcompat hs ht hst)

/-- Evaluation of `ballCylinderContent` on any ball cylinder $\pi_{V_n}^{-1}(S)$ equals
$\mu_n(S)$. -/
theorem ballCylinderContent_finsetCylinder
    {μ : ∀ n : ℕ, MeasureTheory.Measure (LocalConfig (cayleyBall G hConn x₀ n) Φ)}
    (hcompat : IsConsistentBallFamily G hConn x₀ μ)
    (n : ℕ) (S : Set (LocalConfig (cayleyBall G hConn x₀ n) Φ)) :
    ballCylinderContent G hConn x₀ enum hcompat
      (finsetCylinder enum (cayleyBall G hConn x₀ n) S) = μ n S :=
  ballCylinderFun_finsetCylinder G hConn x₀ enum hcompat n S

/-- Monotonicity of `ballCylinderContent` on `cylinderField enum Φ`. -/
theorem ballCylinderContent_mono
    {μ : ∀ n : ℕ, MeasureTheory.Measure (LocalConfig (cayleyBall G hConn x₀ n) Φ)}
    (hcompat : IsConsistentBallFamily G hConn x₀ μ)
    {s t : Set (ConfigSpace enum Φ)} (hs : s ∈ cylinderField enum Φ)
    (ht : t ∈ cylinderField enum Φ) (hst : s ⊆ t) :
    ballCylinderContent G hConn x₀ enum hcompat s ≤
      ballCylinderContent G hConn x₀ enum hcompat t :=
  MeasureTheory.addContent_mono (isSetAlgebra_cylinderField enum Φ).isSetRing.isSetSemiring
    hs ht hst

/-- Any Borel extension `P` of $\{\mu_n\}_{n \ge 0}$ agrees with `ballCylinderContent` on every
cylinder set in $\mathcal{C}$. -/
theorem ballCylinderContent_eq_of_extension
    {μ : ∀ n : ℕ, MeasureTheory.Measure (LocalConfig (cayleyBall G hConn x₀ n) Φ)}
    (hcompat : IsConsistentBallFamily G hConn x₀ μ)
    {P : MeasureTheory.Measure (ConfigSpace enum Φ)}
    (hP : ∀ n : ℕ, projectConfig (cayleyBall G hConn x₀ n) P = μ n)
    {E : Set (ConfigSpace enum Φ)} (hE : E ∈ cylinderField enum Φ) :
    P E = ballCylinderContent G hConn x₀ enum hcompat E := by
  obtain ⟨n, B, rfl⟩ := (mem_cylinderField_iff_exists_cayleyBall G hConn x₀ enum).mp hE
  rw [← projectConfig_apply (cayleyBall G hConn x₀ n) P B, hP n,
    ballCylinderContent_finsetCylinder]

end CylinderContent

/-! ### 3. Truncated ball families $\mu_k^{(A)}$ and finite measures $\mu^{(A)}$ -/

section TruncatedCylinderMeasures

variable {V : Type*} (G : SimpleGraph V) [G.LocallyFinite] (hConn : G.Connected)
  (x₀ : V) (enum : ℕ ≃ V) {Φ : Type*}

/-- Truncated marginal measure $\mu_k^{(A)}$ on $\Omega_{V_k}$ associated with a cylinder set
$A \in \mathcal{C}$ via restriction to $A$ inside a common ball $V_{\max(n, k)}$. -/
noncomputable def truncatedBallFamily
    {μ : ∀ n : ℕ, MeasureTheory.Measure (LocalConfig (cayleyBall G hConn x₀ n) Φ)}
    (_hcompat : IsConsistentBallFamily G hConn x₀ μ)
    {A : Set (ConfigSpace enum Φ)} (hA : A ∈ cylinderField enum Φ) (k : ℕ) :
    MeasureTheory.Measure (LocalConfig (cayleyBall G hConn x₀ k) Φ) :=
  let h := (mem_cylinderField_iff_exists_cayleyBall G hConn x₀ enum).mp hA
  ((μ (max h.choose k)).restrict
      (LocalConfig.subfinsetRestrict (cayleyBall_mono (le_max_left h.choose k)) ⁻¹'
        h.choose_spec.choose)).map
    (LocalConfig.subfinsetRestrict (cayleyBall_mono (le_max_right h.choose k)))

variable {μ : ∀ n : ℕ, MeasureTheory.Measure (LocalConfig (cayleyBall G hConn x₀ n) Φ)}
  (hcompat : IsConsistentBallFamily G hConn x₀ μ)

/-- Evaluation of `truncatedBallFamily` at $E_k \subseteq \Omega_{V_k}$ equals the cylinder
content of $\pi_{V_k}^{-1}(E_k) \cap A$. -/
theorem truncatedBallFamily_apply_eq_content {A : Set (ConfigSpace enum Φ)}
    (hA : A ∈ cylinderField enum Φ) (k : ℕ)
    (E_k : Set (LocalConfig (cayleyBall G hConn x₀ k) Φ)) :
    truncatedBallFamily G hConn x₀ enum hcompat hA k E_k =
      ballCylinderContent G hConn x₀ enum hcompat
        (finsetCylinder enum (cayleyBall G hConn x₀ k) E_k ∩ A) := by
  let h := (mem_cylinderField_iff_exists_cayleyBall G hConn x₀ enum).mp hA
  let n := h.choose
  let A_n := h.choose_spec.choose
  let m := max n k
  have hnm := cayleyBall_mono (G := G) (hConn := hConn) (x₀ := x₀) (le_max_left n k)
  have hkm := cayleyBall_mono (G := G) (hConn := hConn) (x₀ := x₀) (le_max_right n k)
  change (((μ m).restrict (LocalConfig.subfinsetRestrict hnm ⁻¹' A_n)).map
      (LocalConfig.subfinsetRestrict hkm)) E_k = _
  rw [MeasureTheory.Measure.map_apply (measurable_subfinsetRestrict hkm)
      (measurableSet_localConfig E_k),
    MeasureTheory.Measure.restrict_apply (measurableSet_localConfig _),
    ← ballCylinderContent_finsetCylinder G hConn x₀ enum hcompat m,
    finsetCylinder_inter, finsetCylinder_subfinsetRestrict enum hkm E_k,
    finsetCylinder_subfinsetRestrict enum hnm A_n, ← h.choose_spec.choose_spec]

/-- Explicit formula for `truncatedBallFamily` for any representation $A = \pi_{V_n}^{-1}(A_n)$
and any $m \ge \max(n, k)$:
$\mu_k^{(A)}(E_k) = \mu_m(\pi_{V_k, V_m}^{-1}(E_k) \cap \pi_{V_n, V_m}^{-1}(A_n))$. -/
theorem truncatedBallFamily_apply_of_max_le {A : Set (ConfigSpace enum Φ)}
    (hA : A ∈ cylinderField enum Φ) {n k m : ℕ} (hm : max n k ≤ m)
    {A_n : Set (LocalConfig (cayleyBall G hConn x₀ n) Φ)}
    (hA_eq : A = finsetCylinder enum (cayleyBall G hConn x₀ n) A_n)
    (E_k : Set (LocalConfig (cayleyBall G hConn x₀ k) Φ)) :
    truncatedBallFamily G hConn x₀ enum hcompat hA k E_k =
      μ m
        ((LocalConfig.subfinsetRestrict
            (cayleyBall_mono (le_trans (le_max_right n k) hm)) ⁻¹' E_k) ∩
          (LocalConfig.subfinsetRestrict
            (cayleyBall_mono (le_trans (le_max_left n k) hm)) ⁻¹' A_n)) := by
  rw [truncatedBallFamily_apply_eq_content G hConn x₀ enum hcompat hA k E_k,
    ← ballCylinderContent_finsetCylinder G hConn x₀ enum hcompat m,
    finsetCylinder_inter,
    finsetCylinder_subfinsetRestrict enum
      (cayleyBall_mono (le_trans (le_max_right n k) hm)) E_k,
    finsetCylinder_subfinsetRestrict enum
      (cayleyBall_mono (le_trans (le_max_left n k) hm)) A_n,
    ← hA_eq]

/-- Total mass of each truncated marginal $\mu_k^{(A)}$ equals $\mu(A)$. -/
theorem truncatedBallFamily_univ {A : Set (ConfigSpace enum Φ)}
    (hA : A ∈ cylinderField enum Φ) (k : ℕ) :
    truncatedBallFamily G hConn x₀ enum hcompat hA k Set.univ =
      ballCylinderContent G hConn x₀ enum hcompat A := by
  rw [truncatedBallFamily_apply_eq_content, finsetCylinder_univ, Set.univ_inter]

/-- The truncated ball family $\{\mu_k^{(A)}\}_{k \ge 0}$ is ball-consistent. -/
theorem isConsistentBallFamily_truncatedBallFamily {A : Set (ConfigSpace enum Φ)}
    (hA : A ∈ cylinderField enum Φ) :
    IsConsistentBallFamily G hConn x₀ (truncatedBallFamily G hConn x₀ enum hcompat hA) := by
  intro i j hij
  ext E_i _
  rw [projectLocal_def,
    MeasureTheory.Measure.map_apply (measurable_subfinsetRestrict (cayleyBall_mono hij.le))
      (measurableSet_localConfig E_i),
    truncatedBallFamily_apply_eq_content G hConn x₀ enum hcompat hA j,
    truncatedBallFamily_apply_eq_content G hConn x₀ enum hcompat hA i,
    finsetCylinder_subfinsetRestrict enum (cayleyBall_mono hij.le) E_i]

/-- When $A \in \mathcal{C}$ has finite content $\mu(A) < \infty$, every truncated marginal
$\mu_k^{(A)}$ is a finite measure. -/
theorem isFiniteMeasure_truncatedBallFamily {A : Set (ConfigSpace enum Φ)}
    (hA : A ∈ cylinderField enum Φ)
    (hA_fin : ballCylinderContent G hConn x₀ enum hcompat A < ⊤) (k : ℕ) :
    MeasureTheory.IsFiniteMeasure (truncatedBallFamily G hConn x₀ enum hcompat hA k) :=
  ⟨by rw [truncatedBallFamily_univ]; exact hA_fin⟩

section TruncatedWithCountable

variable [Countable Φ]

/-- Canonical finite Borel measure $\mu^{(A)}$ on `ConfigSpace enum Φ` uniquely extending the
truncated ball family $\{\mu_k^{(A)}\}_{k \ge 0}$ for a cylinder $A \in \mathcal{C}$ with
$\mu(A) < \infty$. -/
noncomputable def truncatedCylinderMeasure {A : Set (ConfigSpace enum Φ)}
    (hA : A ∈ cylinderField enum Φ)
    (hA_fin : ballCylinderContent G hConn x₀ enum hcompat A < ⊤) :
    MeasureTheory.Measure (ConfigSpace enum Φ) :=
  let _ := fun k ↦ isFiniteMeasure_truncatedBallFamily G hConn x₀ enum hcompat hA hA_fin k
  (existsUnique_measure_of_finite_ballConsistent G hConn x₀ enum
    (truncatedBallFamily G hConn x₀ enum hcompat hA)
    (isConsistentBallFamily_truncatedBallFamily G hConn x₀ enum hcompat hA)).choose

/-- Marginal projections of $\mu^{(A)}$ recover the truncated family $\mu_k^{(A)}$ for all
$k \in \mathbb{N}$. -/
theorem projectConfig_truncatedCylinderMeasure {A : Set (ConfigSpace enum Φ)}
    (hA : A ∈ cylinderField enum Φ)
    (hA_fin : ballCylinderContent G hConn x₀ enum hcompat A < ⊤) (k : ℕ) :
    projectConfig (cayleyBall G hConn x₀ k)
        (truncatedCylinderMeasure G hConn x₀ enum hcompat hA hA_fin) =
      truncatedBallFamily G hConn x₀ enum hcompat hA k := by
  let _ := fun k ↦ isFiniteMeasure_truncatedBallFamily G hConn x₀ enum hcompat hA hA_fin k
  exact (existsUnique_measure_of_finite_ballConsistent G hConn x₀ enum
    (truncatedBallFamily G hConn x₀ enum hcompat hA)
    (isConsistentBallFamily_truncatedBallFamily G hConn x₀ enum hcompat hA)).choose_spec.1 k

/-- Uniqueness characterization of `truncatedCylinderMeasure`. -/
theorem eq_truncatedCylinderMeasure_of_forall_projectConfig {A : Set (ConfigSpace enum Φ)}
    (hA : A ∈ cylinderField enum Φ)
    (hA_fin : ballCylinderContent G hConn x₀ enum hcompat A < ⊤)
    {P : MeasureTheory.Measure (ConfigSpace enum Φ)}
    (hP : ∀ k : ℕ, projectConfig (cayleyBall G hConn x₀ k) P =
      truncatedBallFamily G hConn x₀ enum hcompat hA k) :
    P = truncatedCylinderMeasure G hConn x₀ enum hcompat hA hA_fin := by
  let _ := fun k ↦ isFiniteMeasure_truncatedBallFamily G hConn x₀ enum hcompat hA hA_fin k
  exact (existsUnique_measure_of_finite_ballConsistent G hConn x₀ enum
    (truncatedBallFamily G hConn x₀ enum hcompat hA)
    (isConsistentBallFamily_truncatedBallFamily G hConn x₀ enum hcompat hA)).choose_spec.2 P hP

instance instIsFiniteMeasureTruncatedCylinderMeasure {A : Set (ConfigSpace enum Φ)}
    (hA : A ∈ cylinderField enum Φ)
    (hA_fin : ballCylinderContent G hConn x₀ enum hcompat A < ⊤) :
    MeasureTheory.IsFiniteMeasure (truncatedCylinderMeasure G hConn x₀ enum hcompat hA hA_fin) :=
  let _ := isFiniteMeasure_truncatedBallFamily G hConn x₀ enum hcompat hA hA_fin 0
  isFiniteMeasure_of_projectConfig_ball_eq G hConn x₀ enum
    (projectConfig_truncatedCylinderMeasure G hConn x₀ enum hcompat hA hA_fin)

/-- Total mass of $\mu^{(A)}$ equals $\mu(A)$. -/
theorem truncatedCylinderMeasure_univ {A : Set (ConfigSpace enum Φ)}
    (hA : A ∈ cylinderField enum Φ)
    (hA_fin : ballCylinderContent G hConn x₀ enum hcompat A < ⊤) :
    truncatedCylinderMeasure G hConn x₀ enum hcompat hA hA_fin Set.univ =
      ballCylinderContent G hConn x₀ enum hcompat A := by
  rw [← projectConfig_univ (cayleyBall G hConn x₀ 0),
    projectConfig_truncatedCylinderMeasure, truncatedBallFamily_univ]

/-- Evaluation of $\mu^{(A)}$ on any cylinder set $E \in \mathcal{C}$ equals $\mu(E \cap A)$. -/
theorem truncatedCylinderMeasure_cylinder {A : Set (ConfigSpace enum Φ)}
    (hA : A ∈ cylinderField enum Φ)
    (hA_fin : ballCylinderContent G hConn x₀ enum hcompat A < ⊤)
    {E : Set (ConfigSpace enum Φ)} (hE : E ∈ cylinderField enum Φ) :
    truncatedCylinderMeasure G hConn x₀ enum hcompat hA hA_fin E =
      ballCylinderContent G hConn x₀ enum hcompat (E ∩ A) := by
  obtain ⟨k, E_k, rfl⟩ := (mem_cylinderField_iff_exists_cayleyBall G hConn x₀ enum).mp hE
  rw [← projectConfig_apply (cayleyBall G hConn x₀ k) _ E_k,
    projectConfig_truncatedCylinderMeasure, truncatedBallFamily_apply_eq_content]

/-- The truncated measure $\mu^{(A)}$ assigns zero mass to $A^c$. -/
theorem truncatedCylinderMeasure_compl_self {A : Set (ConfigSpace enum Φ)}
    (hA : A ∈ cylinderField enum Φ)
    (hA_fin : ballCylinderContent G hConn x₀ enum hcompat A < ⊤) :
    truncatedCylinderMeasure G hConn x₀ enum hcompat hA hA_fin Aᶜ = 0 := by
  rw [truncatedCylinderMeasure_cylinder G hConn x₀ enum hcompat hA hA_fin
      ((isSetAlgebra_cylinderField enum Φ).compl_mem hA),
    Set.compl_inter_self, MeasureTheory.addContent_empty]

/-- For every subset $E \subseteq \Omega$, $\mu^{(A)}(E) = \mu^{(A)}(E \cap A)$. -/
theorem truncatedCylinderMeasure_inter_self {A : Set (ConfigSpace enum Φ)}
    (hA : A ∈ cylinderField enum Φ)
    (hA_fin : ballCylinderContent G hConn x₀ enum hcompat A < ⊤)
    (E : Set (ConfigSpace enum Φ)) :
    truncatedCylinderMeasure G hConn x₀ enum hcompat hA hA_fin E =
      truncatedCylinderMeasure G hConn x₀ enum hcompat hA hA_fin (E ∩ A) := by
  classical
  let ν := truncatedCylinderMeasure G hConn x₀ enum hcompat hA hA_fin
  apply le_antisymm _ (MeasureTheory.measure_mono Set.inter_subset_left)
  have hdiff0 : ν (E \ A) = 0 := MeasureTheory.measure_mono_null (Set.sdiff_subset_compl E A)
    (truncatedCylinderMeasure_compl_self G hConn x₀ enum hcompat hA hA_fin)
  calc
    ν E ≤ ν ((E ∩ A) ∪ (E \ A)) := MeasureTheory.measure_mono fun x hx ↦
      if hxA : x ∈ A then Or.inl ⟨hx, hxA⟩ else Or.inr ⟨hx, hxA⟩
    _ ≤ ν (E ∩ A) + ν (E \ A) := MeasureTheory.measure_union_le _ _
    _ = ν (E ∩ A) := by rw [hdiff0, add_zero]

/-- Measure-level restriction identity for nested finite-content cylinders $A \subseteq A'$:
$\mu^{(A)} = \mu^{(A')}|_A$. -/
theorem truncatedCylinderMeasure_eq_restrict_of_subset {A A' : Set (ConfigSpace enum Φ)}
    (hA : A ∈ cylinderField enum Φ) (hA' : A' ∈ cylinderField enum Φ) (hAA' : A ⊆ A')
    (hA_fin : ballCylinderContent G hConn x₀ enum hcompat A < ⊤)
    (hA'_fin : ballCylinderContent G hConn x₀ enum hcompat A' < ⊤) :
    truncatedCylinderMeasure G hConn x₀ enum hcompat hA hA_fin =
      (truncatedCylinderMeasure G hConn x₀ enum hcompat hA' hA'_fin).restrict A := by
  refine ext_of_projectConfig_cayleyBall_eq G hConn x₀ enum fun k ↦ ?_
  ext E_k _
  have hEk := finsetCylinder_mem_cylinderField enum (cayleyBall G hConn x₀ k) E_k
  have hEkA := (isSetAlgebra_cylinderField enum Φ).inter_mem hEk hA
  rw [projectConfig_apply, projectConfig_apply,
    truncatedCylinderMeasure_cylinder G hConn x₀ enum hcompat hA hA_fin hEk,
    MeasureTheory.Measure.restrict_apply (measurableSet_finsetCylinder enum _ E_k),
    truncatedCylinderMeasure_cylinder G hConn x₀ enum hcompat hA' hA'_fin hEkA,
    Set.inter_assoc, Set.inter_eq_left.mpr hAA']

/-- Nested truncated measures agree via intersection: for $A, A' \in \mathcal{C}$ with
$A \subseteq A'$ and $\mu(A') < \infty$, every Borel set $E$ satisfies
$\mu^{(A)}(E) = \mu^{(A')}(E \cap A)$. -/
theorem truncatedCylinderMeasure_eq_inter_of_subset {A A' : Set (ConfigSpace enum Φ)}
    (hA : A ∈ cylinderField enum Φ) (hA' : A' ∈ cylinderField enum Φ)
    (hAA' : A ⊆ A') (hA'_fin : ballCylinderContent G hConn x₀ enum hcompat A' < ⊤)
    {E : Set (ConfigSpace enum Φ)} (hE : MeasurableSet E) :
    truncatedCylinderMeasure G hConn x₀ enum hcompat hA
        ((ballCylinderContent_mono G hConn x₀ enum hcompat hA hA' hAA').trans_lt hA'_fin) E =
      truncatedCylinderMeasure G hConn x₀ enum hcompat hA' hA'_fin (E ∩ A) := by
  rw [truncatedCylinderMeasure_eq_restrict_of_subset G hConn x₀ enum hcompat hA hA' hAA' _ hA'_fin,
    MeasureTheory.Measure.restrict_apply hE]

/-- For $A, A' \in \mathcal{C}$ with $A \subseteq A'$ and $\mu(A') < \infty$, and any cylinder set
$E \in \mathcal{C}$, $\mu^{(A')}(E \cap A) = \mu(E \cap A)$. -/
theorem truncatedCylinderMeasure_inter_eq_content {A A' : Set (ConfigSpace enum Φ)}
    (hA : A ∈ cylinderField enum Φ) (hA' : A' ∈ cylinderField enum Φ)
    (hAA' : A ⊆ A') (hA'_fin : ballCylinderContent G hConn x₀ enum hcompat A' < ⊤)
    {E : Set (ConfigSpace enum Φ)} (hE : E ∈ cylinderField enum Φ) :
    truncatedCylinderMeasure G hConn x₀ enum hcompat hA' hA'_fin (E ∩ A) =
      ballCylinderContent G hConn x₀ enum hcompat (E ∩ A) := by
  rw [truncatedCylinderMeasure_cylinder G hConn x₀ enum hcompat hA' hA'_fin
      ((isSetAlgebra_cylinderField enum Φ).inter_mem hE hA),
    Set.inter_assoc, Set.inter_eq_left.mpr hAA']

end TruncatedWithCountable

end TruncatedCylinderMeasures

/-! ### 4. The class $\mathcal{B}_0$ and $\sigma$-finite measures $\mu^{(B)}$ -/

section CoveredMeasures

variable {V : Type*} (G : SimpleGraph V) [G.LocallyFinite] (hConn : G.Connected)
  (x₀ : V) (enum : ℕ ≃ V) {Φ : Type*}
  {μ : ∀ n : ℕ, MeasureTheory.Measure (LocalConfig (cayleyBall G hConn x₀ n) Φ)}
  (hcompat : IsConsistentBallFamily G hConn x₀ μ)

/-- The class $\mathcal{B}_0$ of Borel subsets $B \subseteq \Omega$ covered by countably many
cylinder sets $A_n \in \mathcal{C}$ of finite content $\mu(A_n) < \infty$. -/
def sigmaFiniteCylinderCovered : Set (Set (ConfigSpace enum Φ)) :=
  {B : Set (ConfigSpace enum Φ) |
    MeasurableSet B ∧
    ∃ A : ℕ → Set (ConfigSpace enum Φ),
      (∀ n, A n ∈ cylinderField enum Φ) ∧
      (∀ n, ballCylinderContent G hConn x₀ enum hcompat (A n) < ⊤) ∧
      B ⊆ ⋃ n, A n}

/-- Definitional unfolding of `sigmaFiniteCylinderCovered`. -/
theorem sigmaFiniteCylinderCovered_def :
    sigmaFiniteCylinderCovered G hConn x₀ enum hcompat =
      {B : Set (ConfigSpace enum Φ) |
        MeasurableSet B ∧
        ∃ A : ℕ → Set (ConfigSpace enum Φ),
          (∀ n, A n ∈ cylinderField enum Φ) ∧
          (∀ n, ballCylinderContent G hConn x₀ enum hcompat (A n) < ⊤) ∧
          B ⊆ ⋃ n, A n} := rfl

/-- Membership characterization for `sigmaFiniteCylinderCovered`. -/
@[simp, grind =] theorem mem_sigmaFiniteCylinderCovered_iff {B : Set (ConfigSpace enum Φ)} :
    B ∈ sigmaFiniteCylinderCovered G hConn x₀ enum hcompat ↔
      MeasurableSet B ∧
      ∃ A : ℕ → Set (ConfigSpace enum Φ),
        (∀ n, A n ∈ cylinderField enum Φ) ∧
        (∀ n, ballCylinderContent G hConn x₀ enum hcompat (A n) < ⊤) ∧
        B ⊆ ⋃ n, A n := Iff.rfl

/-- Equivalence between membership in $\mathcal{B}_0$ and admitting a pairwise disjoint sequence
of finite-content cylinders covering $B$. -/
theorem mem_sigmaFiniteCylinderCovered_iff_disjoint {B : Set (ConfigSpace enum Φ)} :
    B ∈ sigmaFiniteCylinderCovered G hConn x₀ enum hcompat ↔
      MeasurableSet B ∧
      ∃ A : ℕ → Set (ConfigSpace enum Φ),
        Pairwise (Disjoint on A) ∧
        (∀ n, A n ∈ cylinderField enum Φ) ∧
        (∀ n, ballCylinderContent G hConn x₀ enum hcompat (A n) < ⊤) ∧
        B ⊆ ⋃ n, A n := by
  constructor
  · rintro ⟨hB_meas, A, hA_mem, hA_fin, hB_sub⟩
    refine ⟨hB_meas, disjointed A, disjoint_disjointed A,
      fun n ↦ (isSetAlgebra_cylinderField enum Φ).isSetRing.disjointed_mem hA_mem n, ?_, ?_⟩
    · exact fun n ↦ (ballCylinderContent_mono G hConn x₀ enum hcompat
        ((isSetAlgebra_cylinderField enum Φ).isSetRing.disjointed_mem hA_mem n)
        (hA_mem n) (disjointed_subset A n)).trans_lt (hA_fin n)
    · rwa [iUnion_disjointed]
  · rintro ⟨hB_meas, A, _, hA_mem, hA_fin, hB_sub⟩
    exact ⟨hB_meas, A, hA_mem, hA_fin, hB_sub⟩

/-- Every finite-content cylinder $A \in \mathcal{C}$ belongs to $\mathcal{B}_0$. -/
theorem mem_sigmaFiniteCylinderCovered_of_cylinder {A : Set (ConfigSpace enum Φ)}
    (hA : A ∈ cylinderField enum Φ)
    (hA_fin : ballCylinderContent G hConn x₀ enum hcompat A < ⊤) :
    A ∈ sigmaFiniteCylinderCovered G hConn x₀ enum hcompat :=
  ⟨measurableSet_of_mem_cylinderField hA, fun _ ↦ A, fun _ ↦ hA, fun _ ↦ hA_fin,
    Set.subset_iUnion (fun _ : ℕ ↦ A) 0⟩

section CoveredWithCountable

variable [Countable Φ]

private lemma tsum_truncatedCylinderMeasure_eq_of_disjoint_covers {B : Set (ConfigSpace enum Φ)}
    (hB_meas : MeasurableSet B) {A A' : ℕ → Set (ConfigSpace enum Φ)}
    (hA_disj : Pairwise (Disjoint on A)) (hA'_disj : Pairwise (Disjoint on A'))
    (hA_mem : ∀ n, A n ∈ cylinderField enum Φ)
    (hA'_mem : ∀ k, A' k ∈ cylinderField enum Φ)
    (hA_fin : ∀ n, ballCylinderContent G hConn x₀ enum hcompat (A n) < ⊤)
    (hA'_fin : ∀ k, ballCylinderContent G hConn x₀ enum hcompat (A' k) < ⊤)
    (hB_sub : B ⊆ ⋃ n, A n) (hB_sub' : B ⊆ ⋃ k, A' k)
    {E : Set (ConfigSpace enum Φ)} (hE : MeasurableSet E) :
    (∑' n : ℕ,
      truncatedCylinderMeasure G hConn x₀ enum hcompat (hA_mem n) (hA_fin n) (E ∩ B)) =
      ∑' k : ℕ,
        truncatedCylinderMeasure G hConn x₀ enum hcompat (hA'_mem k) (hA'_fin k) (E ∩ B) := by
  let ν : ∀ n k : ℕ, MeasureTheory.Measure (ConfigSpace enum Φ) := fun n k ↦
    truncatedCylinderMeasure G hConn x₀ enum hcompat
      ((isSetAlgebra_cylinderField enum Φ).inter_mem (hA'_mem k) (hA_mem n))
      ((ballCylinderContent_mono G hConn x₀ enum hcompat
        ((isSetAlgebra_cylinderField enum Φ).inter_mem (hA'_mem k) (hA_mem n))
        (hA_mem n) Set.inter_subset_right).trans_lt (hA_fin n))
  have hrow : ∀ n : ℕ,
      truncatedCylinderMeasure G hConn x₀ enum hcompat (hA_mem n) (hA_fin n) (E ∩ B) =
        ∑' k : ℕ, ν n k (E ∩ B) := fun n ↦ by
    have hEB_eq : E ∩ B = ⋃ k, E ∩ B ∩ A' k := by
      rw [← Set.inter_iUnion]
      exact (Set.inter_eq_left.mpr (Set.inter_subset_right.trans hB_sub')).symm
    conv_lhs => rw [hEB_eq]
    rw [MeasureTheory.measure_iUnion
      (fun _ _ hk ↦ (hA'_disj hk).mono Set.inter_subset_right Set.inter_subset_right)
      (fun k ↦ (hE.inter hB_meas).inter (measurableSet_of_mem_cylinderField (hA'_mem k)))]
    refine tsum_congr fun k ↦ ?_
    rw [truncatedCylinderMeasure_inter_self G hConn x₀ enum hcompat (hA_mem n) (hA_fin n),
      Set.inter_assoc (E ∩ B) (A' k) (A n)]
    exact (truncatedCylinderMeasure_eq_inter_of_subset G hConn x₀ enum hcompat
      ((isSetAlgebra_cylinderField enum Φ).inter_mem (hA'_mem k) (hA_mem n))
      (hA_mem n) Set.inter_subset_right (hA_fin n) (hE.inter hB_meas)).symm
  have hcol : ∀ k : ℕ,
      truncatedCylinderMeasure G hConn x₀ enum hcompat (hA'_mem k) (hA'_fin k) (E ∩ B) =
        ∑' n : ℕ, ν n k (E ∩ B) := fun k ↦ by
    have hEB_eq : E ∩ B = ⋃ n, E ∩ B ∩ A n := by
      rw [← Set.inter_iUnion]
      exact (Set.inter_eq_left.mpr (Set.inter_subset_right.trans hB_sub)).symm
    conv_lhs => rw [hEB_eq]
    rw [MeasureTheory.measure_iUnion
      (fun _ _ hn ↦ (hA_disj hn).mono Set.inter_subset_right Set.inter_subset_right)
      (fun n ↦ (hE.inter hB_meas).inter (measurableSet_of_mem_cylinderField (hA_mem n)))]
    refine tsum_congr fun n ↦ ?_
    rw [truncatedCylinderMeasure_inter_self G hConn x₀ enum hcompat (hA'_mem k) (hA'_fin k),
      show E ∩ B ∩ A n ∩ A' k = E ∩ B ∩ (A' k ∩ A n) by ext x; simp only [Set.mem_inter_iff]; tauto]
    exact (truncatedCylinderMeasure_eq_inter_of_subset G hConn x₀ enum hcompat
      ((isSetAlgebra_cylinderField enum Φ).inter_mem (hA'_mem k) (hA_mem n))
      (hA'_mem k) Set.inter_subset_left (hA'_fin k) (hE.inter hB_meas)).symm
  calc
    (∑' n : ℕ, truncatedCylinderMeasure G hConn x₀ enum hcompat (hA_mem n) (hA_fin n) (E ∩ B))
        = ∑' n : ℕ, ∑' k : ℕ, ν n k (E ∩ B) := tsum_congr hrow
    _ = ∑' k : ℕ, ∑' n : ℕ, ν n k (E ∩ B) := tsum_comm
    _ = ∑' k : ℕ,
          truncatedCylinderMeasure G hConn x₀ enum hcompat (hA'_mem k) (hA'_fin k) (E ∩ B) :=
      (tsum_congr hcol).symm

/-- Canonical Borel measure $\mu^{(B)}$ on `ConfigSpace enum Φ` associated with any set
$B \in \mathcal{B}_0$, obtained as the countable sum of restrictions of $\mu^{(A_n)}$ to $B$
over a pairwise disjoint finite-content cylinder cover $\{A_n\}_{n \ge 0}$. -/
noncomputable def coveredMeasure {B : Set (ConfigSpace enum Φ)}
    (hB : B ∈ sigmaFiniteCylinderCovered G hConn x₀ enum hcompat) :
    MeasureTheory.Measure (ConfigSpace enum Φ) :=
  let h := (mem_sigmaFiniteCylinderCovered_iff_disjoint G hConn x₀ enum hcompat).mp hB
  MeasureTheory.Measure.sum fun n : ℕ ↦
    (truncatedCylinderMeasure G hConn x₀ enum hcompat
      (h.2.choose_spec.2.1 n) (h.2.choose_spec.2.2.1 n)).restrict B

/-- Cover-independence at the measure level: for any pairwise disjoint sequence $\{A_n\}$ of
finite-content cylinders covering $B \in \mathcal{B}_0$, $\mu^{(B)}$ equals
`Measure.sum (fun n ↦ (μ^{(A_n)}).restrict B)`. -/
theorem coveredMeasure_eq_sum_of_disjoint_cover {B : Set (ConfigSpace enum Φ)}
    (hB : B ∈ sigmaFiniteCylinderCovered G hConn x₀ enum hcompat)
    {A : ℕ → Set (ConfigSpace enum Φ)} (hA_disj : Pairwise (Disjoint on A))
    (hA_mem : ∀ n, A n ∈ cylinderField enum Φ)
    (hA_fin : ∀ n, ballCylinderContent G hConn x₀ enum hcompat (A n) < ⊤)
    (hB_sub : B ⊆ ⋃ n, A n) :
    coveredMeasure G hConn x₀ enum hcompat hB =
      MeasureTheory.Measure.sum fun n : ℕ ↦
        (truncatedCylinderMeasure G hConn x₀ enum hcompat (hA_mem n) (hA_fin n)).restrict B := by
  let h := (mem_sigmaFiniteCylinderCovered_iff_disjoint G hConn x₀ enum hcompat).mp hB
  ext E hE
  change MeasureTheory.Measure.sum (fun n ↦ (truncatedCylinderMeasure G hConn x₀ enum hcompat
      (h.2.choose_spec.2.1 n) (h.2.choose_spec.2.2.1 n)).restrict B) E =
    MeasureTheory.Measure.sum (fun n ↦ (truncatedCylinderMeasure G hConn x₀ enum hcompat
      (hA_mem n) (hA_fin n)).restrict B) E
  simp only [MeasureTheory.Measure.sum_apply _ hE, MeasureTheory.Measure.restrict_apply hE]
  exact tsum_truncatedCylinderMeasure_eq_of_disjoint_covers G hConn x₀ enum hcompat
    hB.1 h.2.choose_spec.1 hA_disj h.2.choose_spec.2.1 hA_mem h.2.choose_spec.2.2.1 hA_fin
    h.2.choose_spec.2.2.2 hB_sub hE

/-- Cover-independence and evaluation of $\mu^{(B)}$ on Borel sets $E$:
for any pairwise disjoint finite-content cylinder cover $\{A_n\}$ of $B \in \mathcal{B}_0$,
$\mu^{(B)}(E) = \sum_{n=0}^\infty \mu^{(A_n)}(E \cap B)$. -/
theorem coveredMeasure_apply_of_disjoint_cover {B : Set (ConfigSpace enum Φ)}
    (hB : B ∈ sigmaFiniteCylinderCovered G hConn x₀ enum hcompat)
    {A : ℕ → Set (ConfigSpace enum Φ)} (hA_disj : Pairwise (Disjoint on A))
    (hA_mem : ∀ n, A n ∈ cylinderField enum Φ)
    (hA_fin : ∀ n, ballCylinderContent G hConn x₀ enum hcompat (A n) < ⊤)
    (hB_sub : B ⊆ ⋃ n, A n) {E : Set (ConfigSpace enum Φ)} (hE : MeasurableSet E) :
    coveredMeasure G hConn x₀ enum hcompat hB E =
      ∑' n : ℕ,
        truncatedCylinderMeasure G hConn x₀ enum hcompat (hA_mem n) (hA_fin n) (E ∩ B) := by
  rw [coveredMeasure_eq_sum_of_disjoint_cover G hConn x₀ enum hcompat hB hA_disj hA_mem hA_fin
      hB_sub,
    MeasureTheory.Measure.sum_apply _ hE]
  simp_rw [MeasureTheory.Measure.restrict_apply hE]

/-- Every covered measure $\mu^{(B)}$ ($B \in \mathcal{B}_0$) is `σ`-finite. -/
instance instSigmaFiniteCoveredMeasure {B : Set (ConfigSpace enum Φ)}
    (hB : B ∈ sigmaFiniteCylinderCovered G hConn x₀ enum hcompat) :
    MeasureTheory.SigmaFinite (coveredMeasure G hConn x₀ enum hcompat hB) := by
  obtain ⟨hB_meas, A, hA_disj, hA_mem, hA_fin, hB_sub⟩ :=
    (mem_sigmaFiniteCylinderCovered_iff_disjoint G hConn x₀ enum hcompat).mp hB
  let S : ℕ → Set (ConfigSpace enum Φ)
    | 0 => Bᶜ
    | n + 1 => B ∩ A n
  have hS_fin : ∀ m, coveredMeasure G hConn x₀ enum hcompat hB (S m) < ⊤ := fun m ↦ by
    cases m with
    | zero =>
      rw [coveredMeasure_apply_of_disjoint_cover G hConn x₀ enum hcompat hB hA_disj hA_mem
        hA_fin hB_sub hB_meas.compl]
      simp [ENNReal.zero_lt_top]
    | succ n =>
      rw [coveredMeasure_apply_of_disjoint_cover G hConn x₀ enum hcompat hB hA_disj hA_mem
        hA_fin hB_sub (hB_meas.inter (measurableSet_of_mem_cylinderField (hA_mem n)))]
      rw [tsum_eq_single n fun k hk ↦ by
        rw [truncatedCylinderMeasure_inter_self G hConn x₀ enum hcompat (hA_mem k) (hA_fin k)]
        have hempty : (B ∩ A n) ∩ B ∩ A k = ∅ := by
          ext x; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
          rintro ⟨⟨_, hxn⟩, _⟩ hxk
          exact (hA_disj hk.symm).le_bot ⟨hxn, hxk⟩
        rw [hempty, MeasureTheory.measure_empty]]
      exact (MeasureTheory.measure_mono (Set.subset_univ _)).trans_lt
        (MeasureTheory.measure_lt_top _ Set.univ)
  have hS_univ : (⋃ m : ℕ, S m) = Set.univ := by
    ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    by_cases hxB : x ∈ B
    · obtain ⟨n, hxn⟩ := Set.mem_iUnion.mp (hB_sub hxB); exact ⟨n + 1, hxB, hxn⟩
    · exact ⟨0, hxB⟩
  exact ⟨⟨⟨S, fun _ ↦ trivial, hS_fin, hS_univ⟩⟩⟩

/-- For $B, B' \in \mathcal{B}_0$ with $B \subseteq B'$ and any Borel set $E$,
$\mu^{(B)}(E) = \mu^{(B')}(E \cap B)$. -/
theorem coveredMeasure_eq_inter_of_subset {B B' : Set (ConfigSpace enum Φ)}
    (hB : B ∈ sigmaFiniteCylinderCovered G hConn x₀ enum hcompat)
    (hB' : B' ∈ sigmaFiniteCylinderCovered G hConn x₀ enum hcompat)
    (hBB' : B ⊆ B') {E : Set (ConfigSpace enum Φ)} (hE : MeasurableSet E) :
    coveredMeasure G hConn x₀ enum hcompat hB E =
      coveredMeasure G hConn x₀ enum hcompat hB' (E ∩ B) := by
  obtain ⟨_, A, hA_disj, hA_mem, hA_fin, hB'_sub⟩ :=
    (mem_sigmaFiniteCylinderCovered_iff_disjoint G hConn x₀ enum hcompat).mp hB'
  rw [coveredMeasure_apply_of_disjoint_cover G hConn x₀ enum hcompat hB hA_disj hA_mem hA_fin
      (hBB'.trans hB'_sub) hE,
    coveredMeasure_apply_of_disjoint_cover G hConn x₀ enum hcompat hB' hA_disj hA_mem hA_fin
      hB'_sub (hE.inter hB.1),
    Set.inter_assoc, Set.inter_eq_left.mpr hBB']

end CoveredWithCountable

end CoveredMeasures

/-! ### 5. Uniqueness, extension criteria, and $\sigma$-finite Kolmogorov extension -/

section NonProbabilityExtensionMain

variable {V : Type*} (G : SimpleGraph V) [G.LocallyFinite] (hConn : G.Connected)
  (x₀ : V) (enum : ℕ ≃ V) {Φ : Type*}

section CriteriaAndUniqueness

variable [Countable Φ]
  {μ : ∀ n : ℕ, MeasureTheory.Measure (LocalConfig (cayleyBall G hConn x₀ n) Φ)}
  (hcompat : IsConsistentBallFamily G hConn x₀ μ)

/-- If a Borel measure $P$ extends $\{\mu_n\}_{n \ge 0}$, then for every finite-content cylinder
$A \in \mathcal{C}$ and every Borel set $E$, $P(E \cap A) = \mu^{(A)}(E)$. -/
theorem extension_inter_eq_truncatedCylinderMeasure
    {P : MeasureTheory.Measure (ConfigSpace enum Φ)}
    (hP : ∀ n : ℕ, projectConfig (cayleyBall G hConn x₀ n) P = μ n)
    {A : Set (ConfigSpace enum Φ)} (hA : A ∈ cylinderField enum Φ)
    (hA_fin : ballCylinderContent G hConn x₀ enum hcompat A < ⊤)
    {E : Set (ConfigSpace enum Φ)} (hE : MeasurableSet E) :
    P (E ∩ A) = truncatedCylinderMeasure G hConn x₀ enum hcompat hA hA_fin E := by
  have _ : MeasureTheory.IsFiniteMeasure (P.restrict A) :=
    ⟨by
      rw [MeasureTheory.Measure.restrict_apply_univ,
        ballCylinderContent_eq_of_extension G hConn x₀ enum hcompat hP hA]
      exact hA_fin⟩
  have hrestrict : P.restrict A = truncatedCylinderMeasure G hConn x₀ enum hcompat hA hA_fin := by
    refine ext_of_projectConfig_cayleyBall_eq G hConn x₀ enum fun k ↦ ?_
    ext E_k _
    have hEk := finsetCylinder_mem_cylinderField enum (cayleyBall G hConn x₀ k) E_k
    have hEkA := (isSetAlgebra_cylinderField enum Φ).inter_mem hEk hA
    rw [projectConfig_apply, projectConfig_apply,
      MeasureTheory.Measure.restrict_apply (measurableSet_finsetCylinder enum _ E_k),
      ballCylinderContent_eq_of_extension G hConn x₀ enum hcompat hP hEkA,
      truncatedCylinderMeasure_cylinder G hConn x₀ enum hcompat hA hA_fin hEk]
  rw [← MeasureTheory.Measure.restrict_apply hE, hrestrict]

/-- If a Borel measure $P$ extends $\{\mu_n\}_{n \ge 0}$, then for every $B \in \mathcal{B}_0$
and every Borel set $E$, $P(E \cap B) = \mu^{(B)}(E)$. -/
theorem extension_inter_eq_coveredMeasure
    {P : MeasureTheory.Measure (ConfigSpace enum Φ)}
    (hP : ∀ n : ℕ, projectConfig (cayleyBall G hConn x₀ n) P = μ n)
    {B : Set (ConfigSpace enum Φ)}
    (hB : B ∈ sigmaFiniteCylinderCovered G hConn x₀ enum hcompat)
    {E : Set (ConfigSpace enum Φ)} (hE : MeasurableSet E) :
    P (E ∩ B) = coveredMeasure G hConn x₀ enum hcompat hB E := by
  obtain ⟨hB_meas, A, hA_disj, hA_mem, hA_fin, hB_sub⟩ :=
    (mem_sigmaFiniteCylinderCovered_iff_disjoint G hConn x₀ enum hcompat).mp hB
  have hEB : E ∩ B = ⋃ n, E ∩ B ∩ A n := by
    rw [← Set.inter_iUnion]
    exact (Set.inter_eq_left.mpr (Set.inter_subset_right.trans hB_sub)).symm
  calc
    P (E ∩ B) = P (⋃ n, E ∩ B ∩ A n) := by rw [← hEB]
    _ = ∑' n : ℕ, P (E ∩ B ∩ A n) := MeasureTheory.measure_iUnion
      (fun _ _ hij ↦ (hA_disj hij).mono Set.inter_subset_right Set.inter_subset_right)
      (fun n ↦ (hE.inter hB_meas).inter (measurableSet_of_mem_cylinderField (hA_mem n)))
    _ = ∑' n : ℕ,
          truncatedCylinderMeasure G hConn x₀ enum hcompat (hA_mem n) (hA_fin n) (E ∩ B) :=
      tsum_congr fun n ↦ extension_inter_eq_truncatedCylinderMeasure G hConn x₀ enum hcompat hP
        (hA_mem n) (hA_fin n) (hE.inter hB_meas)
    _ = coveredMeasure G hConn x₀ enum hcompat hB E :=
      (coveredMeasure_apply_of_disjoint_cover G hConn x₀ enum hcompat hB hA_disj hA_mem
        hA_fin hB_sub hE).symm

/-- When $\Omega \in \mathcal{B}_0$, any Borel measure $P$ extending $\{\mu_n\}_{n \ge 0}$
must equal $\mu^{(\Omega)}$. -/
theorem extension_eq_coveredMeasure_univ
    (hΩ : Set.univ ∈ sigmaFiniteCylinderCovered G hConn x₀ enum hcompat)
    {P : MeasureTheory.Measure (ConfigSpace enum Φ)}
    (hP : ∀ n : ℕ, projectConfig (cayleyBall G hConn x₀ n) P = μ n) :
    P = coveredMeasure G hConn x₀ enum hcompat hΩ := by
  ext E hE
  simpa only [Set.inter_univ] using
    extension_inter_eq_coveredMeasure G hConn x₀ enum hcompat hP hΩ hE

/-- Uniqueness of extension under the covering condition $\Omega \in \mathcal{B}_0$: if two
Borel measures extend the same consistent family, they are equal. -/
theorem extension_unique_of_univ_mem_covered
    (hΩ : Set.univ ∈ sigmaFiniteCylinderCovered G hConn x₀ enum hcompat)
    {P₁ P₂ : MeasureTheory.Measure (ConfigSpace enum Φ)}
    (hP₁ : ∀ n : ℕ, projectConfig (cayleyBall G hConn x₀ n) P₁ = μ n)
    (hP₂ : ∀ n : ℕ, projectConfig (cayleyBall G hConn x₀ n) P₂ = μ n) :
    P₁ = P₂ :=
  (extension_eq_coveredMeasure_univ G hConn x₀ enum hcompat hΩ hP₁).trans
    (extension_eq_coveredMeasure_univ G hConn x₀ enum hcompat hΩ hP₂).symm

/-- Necessary and sufficient condition for unique extendability under $\Omega \in \mathcal{B}_0$:
$\mu^{(\Omega)}(E) = \mu(E)$ for all $E \in \mathcal{C}$. -/
theorem existsUnique_extension_iff_coveredMeasure_eq_content
    (hΩ : Set.univ ∈ sigmaFiniteCylinderCovered G hConn x₀ enum hcompat) :
    (∃! P : MeasureTheory.Measure (ConfigSpace enum Φ),
        ∀ n : ℕ, projectConfig (cayleyBall G hConn x₀ n) P = μ n) ↔
      ∀ E ∈ cylinderField enum Φ,
        coveredMeasure G hConn x₀ enum hcompat hΩ E =
          ballCylinderContent G hConn x₀ enum hcompat E := by
  constructor
  · rintro ⟨P, hP, _⟩ E hE
    rw [← extension_eq_coveredMeasure_univ G hConn x₀ enum hcompat hΩ hP]
    exact ballCylinderContent_eq_of_extension G hConn x₀ enum hcompat hP hE
  · intro heq
    refine ⟨coveredMeasure G hConn x₀ enum hcompat hΩ, fun n ↦ ?_, fun P' hP' ↦
      extension_eq_coveredMeasure_univ G hConn x₀ enum hcompat hΩ hP'⟩
    ext S _
    rw [projectConfig_apply,
      heq _ (finsetCylinder_mem_cylinderField enum (cayleyBall G hConn x₀ n) S),
      ballCylinderContent_finsetCylinder]

/-- Under $\Omega \in \mathcal{B}_0$, unique extendability is equivalent to existence of an
extension. -/
theorem existsUnique_extension_iff_exists_extension_of_univ_mem_covered
    (hΩ : Set.univ ∈ sigmaFiniteCylinderCovered G hConn x₀ enum hcompat) :
    (∃! P : MeasureTheory.Measure (ConfigSpace enum Φ),
        ∀ n : ℕ, projectConfig (cayleyBall G hConn x₀ n) P = μ n) ↔
      ∃ P : MeasureTheory.Measure (ConfigSpace enum Φ),
        ∀ n : ℕ, projectConfig (cayleyBall G hConn x₀ n) P = μ n :=
  ⟨fun ⟨P, hP, _⟩ ↦ ⟨P, hP⟩, fun ⟨P, hP⟩ ↦ ⟨P, hP, fun _ hP' ↦
    extension_unique_of_univ_mem_covered G hConn x₀ enum hcompat hΩ hP' hP⟩⟩

/-- Series-form necessary and sufficient condition for unique extendability given a pairwise
disjoint partition $\{A_n\}$ of $\Omega$ into finite-content cylinders:
$\mu(E) = \sum_{n=0}^\infty \mu(E \cap A_n)$ for all $E \in \mathcal{C}$. -/
theorem existsUnique_extension_iff_tsum_eq_content
    {A : ℕ → Set (ConfigSpace enum Φ)} (hA_disj : Pairwise (Disjoint on A))
    (hA_mem : ∀ n, A n ∈ cylinderField enum Φ)
    (hA_fin : ∀ n, ballCylinderContent G hConn x₀ enum hcompat (A n) < ⊤)
    (hA_univ : (⋃ n, A n) = Set.univ) :
    (∃! P : MeasureTheory.Measure (ConfigSpace enum Φ),
        ∀ n : ℕ, projectConfig (cayleyBall G hConn x₀ n) P = μ n) ↔
      ∀ E ∈ cylinderField enum Φ,
        ballCylinderContent G hConn x₀ enum hcompat E =
          ∑' n : ℕ, ballCylinderContent G hConn x₀ enum hcompat (E ∩ A n) := by
  have hΩ : Set.univ ∈ sigmaFiniteCylinderCovered G hConn x₀ enum hcompat :=
    ⟨MeasurableSet.univ, A, hA_mem, hA_fin, hA_univ.symm.subset⟩
  rw [existsUnique_extension_iff_coveredMeasure_eq_content G hConn x₀ enum hcompat hΩ]
  refine forall₂_congr fun E hE ↦ ?_
  rw [coveredMeasure_apply_of_disjoint_cover G hConn x₀ enum hcompat hΩ hA_disj hA_mem hA_fin
      hA_univ.symm.subset (measurableSet_of_mem_cylinderField hE), eq_comm]
  have htsum :
      (∑' n : ℕ, truncatedCylinderMeasure G hConn x₀ enum hcompat
          (hA_mem n) (hA_fin n) (E ∩ Set.univ)) =
        ∑' n : ℕ, ballCylinderContent G hConn x₀ enum hcompat (E ∩ A n) :=
    tsum_congr fun n ↦ by
      rw [Set.inter_univ]
      exact truncatedCylinderMeasure_cylinder G hConn x₀ enum hcompat (hA_mem n) (hA_fin n) hE
  rw [htsum]

end CriteriaAndUniqueness

/-- Positive-radius companion ($n \ge 1$) of `extension_unique_of_univ_mem_covered`. -/
theorem extension_unique_of_univ_mem_covered_posBall [Countable Φ]
    {μ : ∀ n : ℕ, MeasureTheory.Measure (LocalConfig (cayleyBall G hConn x₀ (n + 1)) Φ)}
    (hcompat : IsConsistentPosBallFamily G hConn x₀ μ)
    (hΩ : Set.univ ∈ sigmaFiniteCylinderCovered G hConn x₀ enum
      (isConsistentBallFamily_extendPosBallFamily G hConn x₀ hcompat))
    {P₁ P₂ : MeasureTheory.Measure (ConfigSpace enum Φ)}
    (hP₁ : ∀ n : ℕ, projectConfig (cayleyBall G hConn x₀ (n + 1)) P₁ = μ n)
    (hP₂ : ∀ n : ℕ, projectConfig (cayleyBall G hConn x₀ (n + 1)) P₂ = μ n) :
    P₁ = P₂ :=
  extension_unique_of_univ_mem_covered G hConn x₀ enum
    (isConsistentBallFamily_extendPosBallFamily G hConn x₀ hcompat) hΩ
    ((forall_projectConfig_posBall_iff G hConn x₀ enum μ P₁).mp hP₁)
    ((forall_projectConfig_posBall_iff G hConn x₀ enum μ P₂).mp hP₂)

/-- If some marginal $\mu_{n_0}$ is `σ`-finite, then any Borel measure $P$ extending
$\{\mu_n\}_{n \ge 0}$ is itself `σ`-finite. -/
theorem sigmaFinite_extension_of_exists_sigmaFinite
    {μ : ∀ n : ℕ, MeasureTheory.Measure (LocalConfig (cayleyBall G hConn x₀ n) Φ)}
    (hsigma : ∃ n₀ : ℕ, MeasureTheory.SigmaFinite (μ n₀))
    {P : MeasureTheory.Measure (ConfigSpace enum Φ)}
    (hP : ∀ n : ℕ, projectConfig (cayleyBall G hConn x₀ n) P = μ n) :
    MeasureTheory.SigmaFinite P := by
  obtain ⟨n₀, hσ⟩ := hsigma
  exact MeasureTheory.SigmaFinite.of_map P (measurable_restrictFinset enum _).aemeasurable
    (by rwa [← projectConfig_def, hP n₀])

/-- **Kolmogorov's extension theorem for `σ`-finite measures on Cayley trees**: if $\{\mu_n\}_{n
\ge 0}$ is a ball-consistent family of Borel measures on $\Omega_{V_n}$ (for countable $\Phi$)
and at least one marginal $\mu_{n_0}$ is `σ`-finite, then there is a unique Borel measure $P$ on
`ConfigSpace enum Φ` satisfying $\pi_{V_n}(P) = \mu_n$ for all $n \in \mathbb{N}$. -/
theorem existsUnique_measure_of_exists_sigmaFinite
    {V : Type*} (G : SimpleGraph V) [G.LocallyFinite] (hConn : G.Connected)
    (x₀ : V) (enum : ℕ ≃ V) {Φ : Type*} [Countable Φ]
    (μ : ∀ n : ℕ, MeasureTheory.Measure (LocalConfig (cayleyBall G hConn x₀ n) Φ))
    (hcompat : IsConsistentBallFamily G hConn x₀ μ)
    (hsigma : ∃ n₀ : ℕ, MeasureTheory.SigmaFinite (μ n₀)) :
    ∃! P : MeasureTheory.Measure (ConfigSpace enum Φ),
      ∀ n : ℕ, projectConfig (cayleyBall G hConn x₀ n) P = μ n := by
  obtain ⟨n₀, _⟩ := hsigma
  let S := (μ n₀).toFiniteSpanningSetsIn.disjointed
  let A : ℕ → Set (ConfigSpace enum Φ) :=
    fun n ↦ finsetCylinder enum (cayleyBall G hConn x₀ n₀) (S.set n)
  have hS_disj : Pairwise (Disjoint on S.set) := disjoint_disjointed _
  have hA_disj : Pairwise (Disjoint on A) := fun _ _ hij ↦
    (hS_disj hij).preimage (ConfigSpace.restrictFinset (cayleyBall G hConn x₀ n₀))
  have hA_mem : ∀ n, A n ∈ cylinderField enum Φ := fun n ↦
    finsetCylinder_mem_cylinderField enum (cayleyBall G hConn x₀ n₀) (S.set n)
  have hA_fin : ∀ n, ballCylinderContent G hConn x₀ enum hcompat (A n) < ⊤ := fun n ↦ by
    dsimp only [A]; rw [ballCylinderContent_finsetCylinder]; exact S.finite n
  have hA_univ : (⋃ n, A n) = Set.univ := by
    dsimp only [A]; rw [← finsetCylinder_iUnion, S.spanning, finsetCylinder_univ]
  rw [existsUnique_extension_iff_tsum_eq_content G hConn x₀ enum hcompat hA_disj hA_mem hA_fin
    hA_univ]
  intro E hE
  obtain ⟨k, E_k, rfl⟩ := (mem_cylinderField_iff_exists_cayleyBall G hConn x₀ enum).mp hE
  let m : ℕ := max n₀ k
  have hn₀m := cayleyBall_mono (G := G) (hConn := hConn) (x₀ := x₀) (le_max_left n₀ k)
  have hkm := cayleyBall_mono (G := G) (hConn := hConn) (x₀ := x₀) (le_max_right n₀ k)
  let E_m := LocalConfig.subfinsetRestrict hkm ⁻¹' E_k
  let S_m := fun n ↦ LocalConfig.subfinsetRestrict hn₀m ⁻¹' S.set n
  have hE_eq := (finsetCylinder_subfinsetRestrict enum hkm E_k).symm
  have hA_eq : ∀ n, A n = finsetCylinder enum (cayleyBall G hConn x₀ m) (S_m n) := fun n ↦
    (finsetCylinder_subfinsetRestrict enum hn₀m (S.set n)).symm
  have hSm_disj : Pairwise (Disjoint on S_m) := fun _ _ hij ↦
    (hS_disj hij).preimage (LocalConfig.subfinsetRestrict hn₀m)
  have hEm_eq : E_m = ⋃ n, E_m ∩ S_m n := by
    rw [← Set.inter_iUnion]
    have hSm_univ : (⋃ n, S_m n) = Set.univ := by
      dsimp only [S_m]; rw [← Set.preimage_iUnion, S.spanning, Set.preimage_univ]
    rw [hSm_univ, Set.inter_univ]
  calc
    ballCylinderContent G hConn x₀ enum hcompat
        (finsetCylinder enum (cayleyBall G hConn x₀ k) E_k) = μ m E_m := by
      rw [hE_eq, ballCylinderContent_finsetCylinder]
    _ = μ m (⋃ n, E_m ∩ S_m n) := by rw [← hEm_eq]
    _ = ∑' n : ℕ, μ m (E_m ∩ S_m n) := MeasureTheory.measure_iUnion
      (fun _ _ hij ↦ (hSm_disj hij).mono Set.inter_subset_right Set.inter_subset_right)
      (fun _ ↦ measurableSet_localConfig _)
    _ = ∑' n : ℕ, ballCylinderContent G hConn x₀ enum hcompat
          (finsetCylinder enum (cayleyBall G hConn x₀ k) E_k ∩ A n) :=
      tsum_congr fun n ↦ by
        rw [hE_eq, hA_eq n, ← finsetCylinder_inter, ballCylinderContent_finsetCylinder]

/-- Positive-radius version ($n \ge 1$) of Kolmogorov's extension theorem for `σ`-finite measures
on Cayley trees. -/
theorem existsUnique_measure_of_exists_sigmaFinite_posBall
    {V : Type*} (G : SimpleGraph V) [G.LocallyFinite] (hConn : G.Connected)
    (x₀ : V) (enum : ℕ ≃ V) {Φ : Type*} [Countable Φ]
    (μ : ∀ n : ℕ, MeasureTheory.Measure (LocalConfig (cayleyBall G hConn x₀ (n + 1)) Φ))
    (hcompat : IsConsistentPosBallFamily G hConn x₀ μ)
    (hsigma : ∃ n₀ : ℕ, MeasureTheory.SigmaFinite (μ n₀)) :
    ∃! P : MeasureTheory.Measure (ConfigSpace enum Φ),
      ∀ n : ℕ, projectConfig (cayleyBall G hConn x₀ (n + 1)) P = μ n := by
  obtain ⟨n₀, hσ⟩ := hsigma
  obtain ⟨P, hP_ext, hP_uniq⟩ :=
    existsUnique_measure_of_exists_sigmaFinite G hConn x₀ enum
      (extendPosBallFamily G hConn x₀ μ)
      (isConsistentBallFamily_extendPosBallFamily G hConn x₀ hcompat)
      ⟨n₀ + 1, by simpa only [extendPosBallFamily_succ] using hσ⟩
  exact ⟨P, (forall_projectConfig_posBall_iff G hConn x₀ enum μ P).mpr hP_ext,
    fun P' hP' ↦ hP_uniq P' ((forall_projectConfig_posBall_iff G hConn x₀ enum μ P').mp hP')⟩

/-- Tree specialization of `existsUnique_measure_of_exists_sigmaFinite` for any locally finite
combinatorial tree `G`. -/
theorem existsUnique_measure_of_exists_sigmaFinite_isTree
    {V : Type*} (G : SimpleGraph V) [G.LocallyFinite] (hTree : G.IsTree)
    (x₀ : V) (enum : ℕ ≃ V) {Φ : Type*} [Countable Φ]
    (μ : ∀ n : ℕ, MeasureTheory.Measure (LocalConfig (cayleyBall G hTree.connected x₀ n) Φ))
    (hcompat : IsConsistentBallFamily G hTree.connected x₀ μ)
    (hsigma : ∃ n₀ : ℕ, MeasureTheory.SigmaFinite (μ n₀)) :
    ∃! P : MeasureTheory.Measure (ConfigSpace enum Φ),
      ∀ n : ℕ, projectConfig (cayleyBall G hTree.connected x₀ n) P = μ n :=
  existsUnique_measure_of_exists_sigmaFinite G hTree.connected x₀ enum μ hcompat hsigma

end NonProbabilityExtensionMain

/-! ### 6. Intended-domain infinite `σ`-finite witness and non-uniqueness sharpness -/

section CayleyTreeNonProbabilityExamples

/-- Intended-domain witness on `cayleyTreeGraph k` ($k \ge 1$) with root `1` and countably
infinite spin alphabet `ℕ`: summing the probability laws $P_m$ that pin spin $m \in \mathbb{N}$ at
the root `1` and place independent fair `{0, 1}` Bernoulli spins at all other vertices produces a
ball-consistent family of genuinely infinite ($\mu_n(\Omega_{V_n}) = \infty$) yet `σ`-finite
measures, which extends uniquely to a `σ`-finite infinite Borel measure on `ConfigSpace enum ℕ`.
-/
theorem exists_infinite_sigmaFinite_consistent_family_cayleyTree
    {k : ℕ} (hk : 1 ≤ k) :
    let hConn := connected_cayleyTreeGraph k
    ∃ (enum : ℕ ≃ CayleyTreeVertex k)
      (μ : ∀ n : ℕ, MeasureTheory.Measure
        (LocalConfig (cayleyBall (cayleyTreeGraph k) hConn 1 n) ℕ)),
      (∀ n, μ n Set.univ = ⊤) ∧
      MeasureTheory.SigmaFinite (μ 0) ∧
      IsConsistentBallFamily (cayleyTreeGraph k) hConn 1 μ ∧
      (∃! P : MeasureTheory.Measure (ConfigSpace enum ℕ),
        MeasureTheory.SigmaFinite P ∧ P Set.univ = ⊤ ∧
        ∀ n : ℕ, projectConfig (cayleyBall (cayleyTreeGraph k) hConn 1 n) P = μ n) := by
  classical
  intro hConn
  obtain ⟨enum⟩ := nonempty_equiv_nat_cayleyTreeVertex hk
  let coin : MeasureTheory.Measure (DiscreteSpin ℕ) :=
    (2 : ℝ≥0∞)⁻¹ • (MeasureTheory.Measure.dirac (DiscreteSpin.ofSpin 0) +
      MeasureTheory.Measure.dirac (DiscreteSpin.ofSpin 1))
  have _ : MeasureTheory.IsProbabilityMeasure coin := ⟨by
    simp only [coin, FunLike.coe_smul, FunLike.coe_add,
      Pi.smul_apply, Pi.add_apply, MeasureTheory.measure_univ, smul_eq_mul]
    rw [show (1 : ℝ≥0∞) + 1 = 2 by norm_num,
      ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]⟩
  let stepMeasure : ℕ → CayleyTreeVertex k → MeasureTheory.Measure (DiscreteSpin ℕ) :=
    fun m v ↦ if v = 1 then MeasureTheory.Measure.dirac (DiscreteSpin.ofSpin m) else coin
  have _ : ∀ m v, MeasureTheory.IsProbabilityMeasure (stepMeasure m v) := fun m v ↦ by
    dsimp only [stepMeasure]; split_ifs <;> infer_instance
  let P_m : ℕ → MeasureTheory.Measure (ConfigSpace enum ℕ) := fun m ↦
    (MeasureTheory.Measure.infinitePi (stepMeasure m)).map (configMeasurableEquivPi enum ℕ).symm
  have _ : ∀ m, MeasureTheory.IsProbabilityMeasure (P_m m) := fun m ↦ inferInstance
  let P_inf : MeasureTheory.Measure (ConfigSpace enum ℕ) := MeasureTheory.Measure.sum P_m
  let μ : ∀ n : ℕ, MeasureTheory.Measure
      (LocalConfig (cayleyBall (cayleyTreeGraph k) hConn 1 n) ℕ) :=
    fun n ↦ projectConfig (cayleyBall (cayleyTreeGraph k) hConn 1 n) P_inf
  have huniv : ∀ n, μ n Set.univ = ⊤ := fun n ↦ by
    dsimp only [μ, P_inf]
    rw [projectConfig_univ, MeasureTheory.Measure.sum_apply _ MeasurableSet.univ]
    simp only [MeasureTheory.measure_univ]
    exact ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero
  have hcompat : IsConsistentBallFamily (cayleyTreeGraph k) hConn 1 μ :=
    fun _ _ hij ↦ projectLocal_projectConfig (cayleyBall_mono hij.le) P_inf
  have hPm_root : ∀ m q : ℕ,
      P_m m (singleCoordCylinder enum (enum.symm 1) q) = if q = m then 1 else 0 := by
    intro m q
    let sq := DiscreteSpin.ofSpin q
    let E1 : Set (∀ _ : ({(1 : CayleyTreeVertex k)} : Finset (CayleyTreeVertex k)),
        DiscreteSpin ℕ) :=
      {f | f ⟨1, Finset.mem_singleton_self 1⟩ = sq}
    have hE1_meas : MeasurableSet E1 :=
      (isOpen_discrete ({sq} : Set (DiscreteSpin ℕ))).measurableSet.preimage
        (measurable_pi_apply _)
    have hpre :
        (configMeasurableEquivPi enum ℕ).symm ⁻¹'
            singleCoordCylinder enum (enum.symm (1 : CayleyTreeVertex k)) q =
          MeasureTheory.cylinder {(1 : CayleyTreeVertex k)} E1 := by
      ext τ
      simp only [Set.mem_preimage, mem_singleCoordCylinder_iff, Equiv.apply_symm_apply,
        configMeasurableEquivPi_symm_apply, MeasureTheory.mem_cylinder, Finset.restrict_def,
        E1, Set.mem_ofPred_eq, sq]
      exact ⟨fun h ↦ by rw [← h, DiscreteSpin.ofSpin_toSpin],
        fun h ↦ by rw [h, DiscreteSpin.toSpin_ofSpin]⟩
    have hpi_eq : E1 = Set.univ.pi fun _ ↦ ({sq} : Set (DiscreteSpin ℕ)) := by
      ext f
      simp only [E1, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, Set.mem_singleton_iff,
        forall_true_left, Subtype.forall, Finset.mem_singleton]
      exact ⟨fun h a ha ↦ by subst ha; exact h, fun h ↦ h 1 rfl⟩
    dsimp only [P_m]
    rw [MeasureTheory.Measure.map_apply (configMeasurableEquivPi enum ℕ).symm.measurable
        (measurableSet_singleCoordCylinder _ _ _),
      hpre, (MeasureTheory.Measure.isProjectiveLimit_infinitePi (stepMeasure m)).measure_cylinder
        {(1 : CayleyTreeVertex k)} hE1_meas,
      hpi_eq, MeasureTheory.Measure.pi_pi, Finset.univ_unique, Finset.prod_singleton]
    have hdef : (default : ↥({(1 : CayleyTreeVertex k)} : Finset (CayleyTreeVertex k))).1 = 1 :=
      Finset.mem_singleton.mp (default : ↥({(1 : CayleyTreeVertex k)} : Finset _)).2
    dsimp only [stepMeasure]
    rw [hdef, ite_eq_left rfl,
      MeasureTheory.Measure.dirac_apply' _ (isOpen_discrete _).measurableSet]
    by_cases hqm : q = m
    · rw [ite_eq_left hqm, Set.indicator_of_mem (by simp [sq, hqm]), Pi.one_apply]
    · have hnot : DiscreteSpin.ofSpin m ∉ ({sq} : Set (DiscreteSpin ℕ)) := fun hmem ↦
        hqm (congrArg DiscreteSpin.toSpin (Set.mem_singleton_iff.mp hmem)).symm
      rw [ite_eq_right hqm, Set.indicator_of_notMem hnot]
  have hsigma0 : MeasureTheory.SigmaFinite (μ 0) := by
    refine MeasureTheory.Measure.sigmaFinite_iff_measure_singleton_lt_top.mpr fun τ ↦ ?_
    have h1 := center_mem_cayleyBall (cayleyTreeGraph k) hConn 1 0
    let q : ℕ := τ ⟨1, h1⟩
    have hsub :
        thinFinsetCylinder enum (cayleyBall (cayleyTreeGraph k) hConn 1 0) τ ⊆
          singleCoordCylinder enum (enum.symm 1) q := by
      intro σ hσ; rw [mem_singleCoordCylinder_iff, Equiv.apply_symm_apply]; exact hσ ⟨1, h1⟩
    dsimp only [μ, P_inf]
    rw [projectConfig_apply_singleton,
      MeasureTheory.Measure.sum_apply _ (measurableSet_thinFinsetCylinder enum _ τ),
      tsum_eq_single q fun m hmq ↦ MeasureTheory.measure_mono_null hsub (by
        rw [hPm_root m q, ite_eq_right hmq.symm])]
    exact (MeasureTheory.measure_mono (Set.subset_univ _)).trans_lt
      (MeasureTheory.measure_lt_top (P_m q) Set.univ)
  obtain ⟨P, hP_proj, hP_uniq⟩ :=
    existsUnique_measure_of_exists_sigmaFinite (cayleyTreeGraph k) hConn 1 enum μ hcompat
      ⟨0, hsigma0⟩
  exact ⟨enum, μ, huniv, hsigma0, hcompat, P,
    ⟨sigmaFinite_extension_of_exists_sigmaFinite (cayleyTreeGraph k) hConn 1 enum ⟨0, hsigma0⟩
        hP_proj,
      by rw [← projectConfig_univ (cayleyBall (cayleyTreeGraph k) hConn 1 0) P, hP_proj 0, huniv 0],
      hP_proj⟩,
    fun P' ⟨_, _, hP'_proj⟩ ↦ hP_uniq P' hP'_proj⟩

/-- Sharpness of the `σ`-finiteness hypothesis on `cayleyTreeGraph 2` with binary spins `Fin 2`:
`MeasureTheory.Measure.count` and `(2 : ℝ≥0∞) • MeasureTheory.Measure.count` are distinct Borel
measures on `ConfigSpace enum (Fin 2)` whose finite-ball projections coincide on every $V_n$, while
every ball marginal fails to be `σ`-finite and $\Omega \notin \mathcal{B}_0$. -/
theorem exists_nonUnique_extension_of_not_sigmaFinite_cayleyTree
    (enum : ℕ ≃ CayleyTreeVertex 2) :
    let hConn := connected_cayleyTreeGraph 2
    let P₁ : MeasureTheory.Measure (ConfigSpace enum (Fin 2)) := MeasureTheory.Measure.count
    let P₂ : MeasureTheory.Measure (ConfigSpace enum (Fin 2)) := (2 : ℝ≥0∞) • P₁
    let μ : ∀ n : ℕ, MeasureTheory.Measure
        (LocalConfig (cayleyBall (cayleyTreeGraph 2) hConn 1 n) (Fin 2)) :=
      fun n ↦ projectConfig (cayleyBall (cayleyTreeGraph 2) hConn 1 n) P₁
    have hcompat : IsConsistentBallFamily (cayleyTreeGraph 2) hConn 1 μ :=
      fun _ _ hij ↦ projectLocal_projectConfig (cayleyBall_mono hij.le) P₁
    P₁ ≠ P₂ ∧
    (∀ n : ℕ, projectConfig (cayleyBall (cayleyTreeGraph 2) hConn 1 n) P₁ = μ n) ∧
    (∀ n : ℕ, projectConfig (cayleyBall (cayleyTreeGraph 2) hConn 1 n) P₂ = μ n) ∧
    (∀ n : ℕ, ¬ MeasureTheory.SigmaFinite (μ n)) ∧
    Set.univ ∉ sigmaFiniteCylinderCovered (cayleyTreeGraph 2) hConn 1 enum hcompat := by
  classical
  intro hConn P₁ P₂ μ hcompat
  have hne : P₁ ≠ P₂ := by
    intro heq
    let σ₀ : ConfigSpace enum (Fin 2) := ConfigSpace.ofFn enum fun _ ↦ 0
    have h1 : P₁ {σ₀} = 1 :=
      MeasureTheory.Measure.count_singleton' isClosed_singleton.measurableSet
    have h2 : P₂ {σ₀} = 2 := by
      dsimp only [P₂]; rw [smul_apply, smul_eq_mul, h1, mul_one]
    have h12 : (1 : ℝ≥0∞) = 2 := by rw [← h1, ← h2, heq]
    norm_num at h12
  have hInfOutside : ∀ n : ℕ,
      Set.Infinite
        ((cayleyBall (cayleyTreeGraph 2) hConn 1 n : Set (CayleyTreeVertex 2))ᶜ) := fun n ↦ by
    have _ : Infinite (CayleyTreeVertex 2) := infinite_cayleyTreeVertex (by decide : 1 ≤ 2)
    rw [Set.compl_eq_univ_sdiff]
    exact Set.infinite_univ.sdiff (cayleyBall (cayleyTreeGraph 2) hConn 1 n).finite_toSet
  have hThinInf : ∀ (n : ℕ)
      (σn : LocalConfig (cayleyBall (cayleyTreeGraph 2) hConn 1 n) (Fin 2)),
      Set.Infinite (thinFinsetCylinder enum (cayleyBall (cayleyTreeGraph 2) hConn 1 n) σn) := by
    intro n σn
    have _ := (hInfOutside n).to_subtype
    let emb := Infinite.natEmbedding
      {v : CayleyTreeVertex 2 // v ∉ cayleyBall (cayleyTreeGraph 2) hConn 1 n}
    let f : ℕ → CayleyTreeVertex 2 := fun i ↦ (emb i).1
    have hf_inj : Function.Injective f := fun _ _ hij ↦ emb.injective (Subtype.ext hij)
    let ξ : ℕ → ConfigSpace enum (Fin 2) := fun i ↦
      ConfigSpace.ofFn enum fun v ↦
        if hv : v ∈ cayleyBall (cayleyTreeGraph 2) hConn 1 n then σn ⟨v, hv⟩
        else if v = f i then 1 else 0
    have hξ_mem : ∀ i,
        ξ i ∈ thinFinsetCylinder enum (cayleyBall (cayleyTreeGraph 2) hConn 1 n) σn := by
      intro i x
      change ConfigSpace.ofFn enum (fun v ↦
          if hv : v ∈ cayleyBall (cayleyTreeGraph 2) hConn 1 n then σn ⟨v, hv⟩
          else if v = f i then 1 else 0) x.1 = σn x
      rw [ConfigSpace.ofFn_apply, dite_eq_left x.2]
    have hξ_inj : Function.Injective ξ := by
      intro i j hij
      by_contra hne_ij
      have hval := congrArg (fun σ : ConfigSpace enum (Fin 2) ↦ σ (f i)) hij
      change ConfigSpace.ofFn enum _ (f i) = ConfigSpace.ofFn enum _ (f i) at hval
      rw [ConfigSpace.ofFn_apply, ConfigSpace.ofFn_apply,
        dite_eq_right (emb i).2, dite_eq_right (emb i).2, ite_eq_left rfl,
        ite_eq_right (fun heq ↦ hne_ij (hf_inj heq))] at hval
      exact absurd hval (by decide)
    exact Set.infinite_of_injective_forall_mem hξ_inj hξ_mem
  have hP1_cyl : ∀ (n : ℕ) (B : Set (LocalConfig (cayleyBall (cayleyTreeGraph 2) hConn 1 n)
      (Fin 2))),
      P₁ (finsetCylinder enum (cayleyBall (cayleyTreeGraph 2) hConn 1 n) B) =
        if B.Nonempty then ⊤ else 0 := by
    intro n B
    by_cases hB : B.Nonempty
    · obtain ⟨σn, hσn⟩ := hB
      have hsub :
          thinFinsetCylinder enum (cayleyBall (cayleyTreeGraph 2) hConn 1 n) σn ⊆
            finsetCylinder enum (cayleyBall (cayleyTreeGraph 2) hConn 1 n) B := by
        intro σ hσ
        rw [mem_finsetCylinder_iff, show ConfigSpace.restrictFinset _ σ = σn from
          LocalConfig.ext fun x ↦ hσ x]
        exact hσn
      rw [ite_eq_left ⟨σn, hσn⟩]
      exact MeasureTheory.Measure.count_apply_infinite ((hThinInf n σn).mono hsub)
    · rw [ite_eq_right hB, Set.not_nonempty_iff_eq_empty.mp hB, finsetCylinder_empty,
        MeasureTheory.measure_empty]
  have hP2_eq : ∀ n : ℕ, projectConfig (cayleyBall (cayleyTreeGraph 2) hConn 1 n) P₂ = μ n := by
    intro n; ext B _; dsimp only [μ, P₂]
    rw [projectConfig_apply, projectConfig_apply, smul_apply, smul_eq_mul, hP1_cyl n B]
    split_ifs
    · exact ENNReal.mul_top (by norm_num)
    · rw [mul_zero]
  have hnot_sigma : ∀ n : ℕ, ¬ MeasureTheory.SigmaFinite (μ n) := by
    intro n _
    let σn : LocalConfig (cayleyBall (cayleyTreeGraph 2) hConn 1 n) (Fin 2) :=
      LocalConfig.ofFn _ fun _ ↦ 0
    have hlt : μ n {σn} < ⊤ := MeasureTheory.measure_singleton_lt_top
    have heq_top : μ n {σn} = ⊤ := by
      dsimp only [μ]
      rw [projectConfig_apply, hP1_cyl n {σn}, ite_eq_left (Set.singleton_nonempty _)]
    exact hlt.ne heq_top
  have hnot_cov :
      Set.univ ∉ sigmaFiniteCylinderCovered (cayleyTreeGraph 2) hConn 1 enum hcompat := by
    rintro ⟨_, A, hA_mem, hA_fin, h_univ⟩
    have hA_empty : ∀ m : ℕ, A m = ∅ := by
      intro m
      obtain ⟨n, B, hAm⟩ := (mem_cylinderField_iff_exists_cayleyBall _ hConn 1 enum).mp (hA_mem m)
      have hfin := hA_fin m
      rw [hAm, ballCylinderContent_finsetCylinder] at hfin
      dsimp only [μ] at hfin
      rw [projectConfig_apply, hP1_cyl n B] at hfin
      by_cases hB : B.Nonempty
      · rw [ite_eq_left hB] at hfin; exact (lt_irrefl (⊤ : ℝ≥0∞) hfin).elim
      · rw [hAm, Set.not_nonempty_iff_eq_empty.mp hB, finsetCylinder_empty]
    obtain ⟨m, hm⟩ := Set.mem_iUnion.mp
      (h_univ (Set.mem_univ (ConfigSpace.ofFn enum fun _ ↦ (0 : Fin 2))))
    rw [hA_empty m] at hm
    exact hm
  exact ⟨hne, fun _ ↦ rfl, hP2_eq, hnot_sigma, hnot_cov⟩

end CayleyTreeNonProbabilityExamples

end Papers.arxiv_2305_15443
