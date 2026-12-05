module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manh Tuan Hoang, "A generalized nonstandard
   finite difference method for a class of autonomous dynamical systems and its applications",
   arXiv:2311.15641 (v1), https://arxiv.org/abs/2311.15641v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_15641.Positivity

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Set.Finite.Lemmas

/-!
# Equilibrium Preservation and Local Asymptotic Stability of the Generalized NSFD Scheme

This module formalizes equilibrium preservation, linearized spectral relations, unconditional
local asymptotic stability (LAS) preservation above the threshold `m_S`, and the `m = 0`
nonstandard Euler step-size threshold `φ_S` for autonomous dynamical systems from
`arXiv:2311.15641v1` (`Hoang-BookChapter_Finalform.tex`, Subsections 3.2 and 3.5) on
`EuclideanSpace ℝ (Fin n)` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2311_15641.isNSFDStep_self_iff`,
  `Papers.arxiv_2311_15641.nsfdStep_eq_self_iff`,
  `Papers.arxiv_2311_15641.discreteEquilibriumSet_nsfdStep`,
  `Papers.arxiv_2311_15641.discreteEquilibriumSetOn_nsfdStep`.
* `Papers.arxiv_2311_15641.lasSpectrumOn`, `Papers.arxiv_2311_15641.lasSpectrum`,
  `Papers.arxiv_2311_15641.finite_lasSpectrumOn`,
  `Papers.arxiv_2311_15641.re_neg_of_mem_lasSpectrumOn`.
* `Papers.arxiv_2311_15641.mSOn`, `Papers.arxiv_2311_15641.mS`,
  `Papers.arxiv_2311_15641.mSOn_nonneg`, `Papers.arxiv_2311_15641.mSOn_pos_of_nonempty`.
* `Papers.arxiv_2311_15641.hasFDerivAt_nsfdStep`,
  `Papers.arxiv_2311_15641.jacobianMatrix_nsfdStep`,
  `Papers.arxiv_2311_15641.det_char_nsfd`,
  `Papers.arxiv_2311_15641.mem_eigenvalueSet_nsfd_iff`,
  `Papers.arxiv_2311_15641.norm_sq_one_add_mul_eigenvalue`.
* `Papers.arxiv_2311_15641.PreservesLASOn`, `Papers.arxiv_2311_15641.PreservesLAS`,
  `Papers.arxiv_2311_15641.nsfd_preservesLASOn`, `Papers.arxiv_2311_15641.nsfd_preservesLAS`.
* `Papers.arxiv_2311_15641.phiSOn`, `Papers.arxiv_2311_15641.phiS`,
  `Papers.arxiv_2311_15641.phiSOn_eq_ofReal_inv_mSOn`,
  `Papers.arxiv_2311_15641.nonstandardEuler_preservesLASOn`,
  `Papers.arxiv_2311_15641.nonstandardEuler_preservesLAS`.

## Source correspondence

* `Hoang-BookChapter_Finalform.tex` (`arXiv:2311.15641v1`):
  - `\label{lemma4.3}` (lines 498–500): `isNSFDStep_self_iff`, `nsfdStep_eq_self_iff`,
    `discreteEquilibriumSet_nsfdStep`, `discreteEquilibriumSetOn_nsfdStep`.
  - `\label{eq:16a}` (lines 504–512): `lasSpectrumOn`, `lasSpectrum`, `finite_lasSpectrumOn`,
    `finite_lasSpectrum`, `re_neg_of_mem_lasSpectrumOn`, `re_neg_of_mem_lasSpectrum`, `mSOn`,
    `mS`, `mSOn_nonneg`, `mS_nonneg`, `le_mSOn_of_mem`, `le_mS_of_mem`, `mSOn_pos_of_nonempty`.
  - `\label{eq:20}`, characteristic determinant relation, and `\label{eq:22}` (lines 522–541):
    `hasFDerivAt_nsfdStep`, `jacobianMatrix_nsfdStep`, `det_char_nsfd`,
    `mem_eigenvalueSet_iff_one_add_mul_mem`, `mem_eigenvalueSet_nsfd_iff`,
    `norm_sq_one_add_mul_eigenvalue`.
  - `\label{theorem4.1}`, `\label{eq:16c}` (lines 513–562): `PreservesLASOn`, `PreservesLAS`,
    `isDiscreteHyperbolicFixedPt_nsfdStep_of_mem_stable`,
    `isDiscreteHyperbolicFixedPt_nsfdStep_of_neg_re_bound`, `nsfd_preservesLASOn`,
    `nsfd_preservesLAS`.
  - `\label{lemma4.12}`, `\label{eq:NE2}` (lines 740–746): `phiSOn`, `phiS`,
    `phiSOn_eq_ofReal_inv_mSOn`, `ofReal_lt_phiSOn_iff`, `nonstandardEuler_preservesLASOn`,
    `nonstandardEuler_preservesLAS`.

## Formalization Notes

None in this module; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2311_15641

open Filter Matrix Metric Polynomial Set Topology
open scoped ENNReal

/-! ### 1. Preservation of Equilibrium Points -/

section EquilibriumPreservation

variable {n : ℕ}

/-- Fixed points of the implicit NSFD relation
`(y_{k+1} - y_k) / φ(Δt) = f(y_k) + m y_k - m y_{k+1}` coincide with `equilibriumSet f`. -/
theorem isNSFDStep_self_iff {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {m : ℝ} {phi : ℝ → ℝ} {dt : ℝ} {ystar : EuclideanSpace ℝ (Fin n)} :
    IsNSFDStep f m phi dt ystar ystar ↔ ystar ∈ equilibriumSet f := by
  rw [isNSFDStep_iff, sub_self, smul_zero, add_sub_cancel_right, mem_equilibriumSet_iff, eq_comm]

/-- When `φ(Δt) ≠ 0` and `1 + m φ(Δt) ≠ 0`, `y` is a fixed point of `nsfdStep f m φ Δt` iff
`f(y) = 0`. -/
theorem nsfdStep_eq_self_iff {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {m : ℝ} {phi : ℝ → ℝ} {dt : ℝ} (hphi : phi dt ≠ 0) (hden : 1 + m * phi dt ≠ 0)
    {y : EuclideanSpace ℝ (Fin n)} :
    nsfdStep f m phi dt y = y ↔ f y = 0 := by
  rw [nsfdStep_apply, add_eq_left, smul_eq_zero]
  exact or_iff_right (div_ne_zero hphi hden)

/-- **Equilibrium preservation of the explicit NSFD scheme**: whenever `φ(Δt) ≠ 0` and
`1 + m φ(Δt) ≠ 0`, `discreteEquilibriumSet (nsfdStep f m φ Δt) = equilibriumSet f`. -/
theorem discreteEquilibriumSet_nsfdStep {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {m : ℝ} {phi : ℝ → ℝ} {dt : ℝ} (hphi : phi dt ≠ 0) (hden : 1 + m * phi dt ≠ 0) :
    discreteEquilibriumSet (nsfdStep f m phi dt) = equilibriumSet f := by
  ext y
  rw [mem_discreteEquilibriumSet_iff, mem_equilibriumSet_iff, nsfdStep_eq_self_iff hphi hden]

/-- Region-relativized equilibrium preservation for `nsfdStep`. -/
theorem discreteEquilibriumSetOn_nsfdStep
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {m : ℝ} {phi : ℝ → ℝ} {dt : ℝ}
    (hphi : phi dt ≠ 0) (hden : 1 + m * phi dt ≠ 0) :
    {y ∈ Ω | nsfdStep f m phi dt y = y} = equilibriumSetOn f Ω := by
  ext y
  simp only [mem_ofPred_eq, mem_equilibriumSetOn_iff, nsfdStep_eq_self_iff hphi hden]

/-- When `φ(Δt) ≠ 0`, `y` is a fixed point of `nonstandardEulerStep f φ Δt` iff `f(y) = 0`. -/
theorem nonstandardEulerStep_eq_self_iff
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {phi : ℝ → ℝ} {dt : ℝ} (hphi : phi dt ≠ 0) {y : EuclideanSpace ℝ (Fin n)} :
    nonstandardEulerStep f phi dt y = y ↔ f y = 0 := by
  rw [nonstandardEulerStep_apply, add_eq_left, smul_eq_zero]
  exact or_iff_right hphi

/-- Equilibrium preservation for `nonstandardEulerStep` when `φ(Δt) ≠ 0`. -/
theorem discreteEquilibriumSet_nonstandardEulerStep
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {phi : ℝ → ℝ} {dt : ℝ} (hphi : phi dt ≠ 0) :
    discreteEquilibriumSet (nonstandardEulerStep f phi dt) = equilibriumSet f := by
  ext y
  rw [mem_discreteEquilibriumSet_iff, mem_equilibriumSet_iff,
    nonstandardEulerStep_eq_self_iff hphi]

/-- Region-relativized equilibrium preservation for `nonstandardEulerStep`. -/
theorem discreteEquilibriumSetOn_nonstandardEulerStep
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {phi : ℝ → ℝ} {dt : ℝ} (hphi : phi dt ≠ 0) :
    {y ∈ Ω | nonstandardEulerStep f phi dt y = y} = equilibriumSetOn f Ω := by
  ext y
  simp only [mem_ofPred_eq, mem_equilibriumSetOn_iff, nonstandardEulerStep_eq_self_iff hphi]

end EquilibriumPreservation

/-! ### 2. Asymptotically Stable Eigenvalue Union `lasSpectrum` and Threshold `mS` -/

section SpectralThreshold

variable {n : ℕ}

/-- Union `ℱ(Ω) = ⋃_{y* ∈ ℰ_C^S(Ω)} σ(J_C(y*))` of Jacobian eigenvalues across all locally
asymptotically stable equilibria of `f` in `Ω`. -/
noncomputable def lasSpectrumOn (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Ω : Set (EuclideanSpace ℝ (Fin n))) : Set ℂ :=
  ⋃ y ∈ stableEquilibriumSetOn f Ω, eigenvalueSet (jacobianMatrix f y)

theorem lasSpectrumOn_def (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    lasSpectrumOn f Ω =
      ⋃ y ∈ stableEquilibriumSetOn f Ω, eigenvalueSet (jacobianMatrix f y) := by rfl

@[simp, grind =]
theorem mem_lasSpectrumOn_iff {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {z : ℂ} :
    z ∈ lasSpectrumOn f Ω ↔
      ∃ y ∈ stableEquilibriumSetOn f Ω, z ∈ eigenvalueSet (jacobianMatrix f y) := by
  simp [lasSpectrumOn_def]

/-- Union `ℱ = ⋃_{y* ∈ ℰ_C^S} σ(J_C(y*))` of Jacobian eigenvalues across all locally
asymptotically stable equilibria of `f` on `ℝⁿ`. -/
noncomputable def lasSpectrum (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : Set ℂ :=
  lasSpectrumOn f univ

theorem lasSpectrum_def (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    lasSpectrum f = lasSpectrumOn f univ := by rfl

theorem lasSpectrumOn_univ (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    lasSpectrumOn f univ = lasSpectrum f := by rfl

@[simp, grind =]
theorem mem_lasSpectrum_iff {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {z : ℂ} :
    z ∈ lasSpectrum f ↔ ∃ y ∈ stableEquilibriumSet f, z ∈ eigenvalueSet (jacobianMatrix f y) := by
  rw [lasSpectrum_def, mem_lasSpectrumOn_iff, stableEquilibriumSetOn_univ]

/-- Under `SatisfiesConditionC2On f Ω`, `lasSpectrumOn f Ω` is finite. -/
theorem finite_lasSpectrumOn {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hc2 : SatisfiesConditionC2On f Ω) :
    (lasSpectrumOn f Ω).Finite := by
  rw [lasSpectrumOn_def]
  have hfin : (stableEquilibriumSetOn f Ω).Finite :=
    (satisfiesConditionC2On_iff.mp hc2).1.subset fun y hy ↦
      mem_equilibriumSetOn_iff.mpr (mem_stableEquilibriumSetOn_iff.mp hy).1
  exact hfin.biUnion fun y _ ↦ finite_eigenvalueSet (jacobianMatrix f y)

/-- Under `SatisfiesConditionC2 f`, `lasSpectrum f` is finite. -/
theorem finite_lasSpectrum {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hc2 : SatisfiesConditionC2 f) : (lasSpectrum f).Finite :=
  finite_lasSpectrumOn (satisfiesConditionC2On_univ_iff.mpr hc2)

/-- Under `SatisfiesConditionC2On f Ω` and `C¹` regularity at equilibria in `Ω`, every
`z ∈ lasSpectrumOn f Ω` satisfies `z.re < 0` and `z ≠ 0`. -/
theorem re_neg_of_mem_lasSpectrumOn {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hc2 : SatisfiesConditionC2On f Ω)
    (hf_c1 : ∀ y ∈ equilibriumSetOn f Ω, ContDiffAt ℝ 1 f y)
    {z : ℂ} (hz : z ∈ lasSpectrumOn f Ω) :
    z.re < 0 ∧ z ≠ 0 := by
  rcases mem_lasSpectrumOn_iff.mp hz with ⟨y, hy_stab, hzeig⟩
  rcases mem_stableEquilibriumSetOn_iff.mp hy_stab with ⟨hy_pair, hy_las⟩
  have hy_eq : y ∈ equilibriumSetOn f Ω := mem_equilibriumSetOn_iff.mpr hy_pair
  rcases hyperbolicEquilibrium_dichotomy ((satisfiesConditionC2On_iff.mp hc2).2 y hy_eq)
      (hf_c1 y hy_eq) with ⟨hall, _⟩ | ⟨_, hunst⟩
  · have hre : z.re < 0 := hall z hzeig
    exact ⟨hre, fun h0 ↦ by simp [h0] at hre⟩
  · exact False.elim (hunst hy_las.isLyapunovStable)

/-- Under `SatisfiesConditionC2 f` and `C¹` regularity at equilibria, every `z ∈ lasSpectrum f`
satisfies `z.re < 0` and `z ≠ 0`. -/
theorem re_neg_of_mem_lasSpectrum {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hc2 : SatisfiesConditionC2 f) (hf_c1 : ∀ y ∈ equilibriumSet f, ContDiffAt ℝ 1 f y)
    {z : ℂ} (hz : z ∈ lasSpectrum f) :
    z.re < 0 ∧ z ≠ 0 := by
  refine re_neg_of_mem_lasSpectrumOn (satisfiesConditionC2On_univ_iff.mpr hc2) ?_ hz
  simpa only [equilibriumSetOn_univ] using hf_c1

/-- Stability threshold `m_S(Ω) := sup_{λ ∈ ℱ(Ω)} (-|λ|² / (2 Re λ))` for equilibria in `Ω`. -/
noncomputable def mSOn (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Ω : Set (EuclideanSpace ℝ (Fin n))) : ℝ :=
  sSup ((fun z : ℂ ↦ -‖z‖ ^ 2 / (2 * z.re)) '' lasSpectrumOn f Ω)

theorem mSOn_def (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    mSOn f Ω = sSup ((fun z : ℂ ↦ -‖z‖ ^ 2 / (2 * z.re)) '' lasSpectrumOn f Ω) := by rfl

/-- Stability threshold `m_S := sup_{λ ∈ ℱ} (-|λ|² / (2 Re λ))` on `ℝⁿ`. -/
noncomputable def mS (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : ℝ :=
  mSOn f univ

theorem mS_def (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    mS f = mSOn f univ := by rfl

theorem mSOn_univ (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    mSOn f univ = mS f := by rfl

/-- When `lasSpectrumOn f Ω = ∅`, `mSOn f Ω = 0`. -/
theorem mSOn_eq_zero_of_empty {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (h : lasSpectrumOn f Ω = ∅) :
    mSOn f Ω = 0 := by
  rw [mSOn_def, h, image_empty, Real.sSup_empty]

/-- When `lasSpectrum f = ∅`, `mS f = 0`. -/
theorem mS_eq_zero_of_empty {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (h : lasSpectrum f = ∅) : mS f = 0 :=
  mSOn_eq_zero_of_empty h

/-- Under `SatisfiesConditionC2On f Ω`, every `z ∈ lasSpectrumOn f Ω` satisfies
`-‖z‖² / (2 z.re) ≤ mSOn f Ω`. -/
theorem le_mSOn_of_mem {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hc2 : SatisfiesConditionC2On f Ω)
    {z : ℂ} (hz : z ∈ lasSpectrumOn f Ω) :
    -‖z‖ ^ 2 / (2 * z.re) ≤ mSOn f Ω := by
  rw [mSOn_def]
  exact le_csSup ((finite_lasSpectrumOn hc2).image _).bddAbove (mem_image_of_mem _ hz)

/-- Under `SatisfiesConditionC2 f`, every `z ∈ lasSpectrum f` satisfies
`-‖z‖² / (2 z.re) ≤ mS f`. -/
theorem le_mS_of_mem {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hc2 : SatisfiesConditionC2 f) {z : ℂ} (hz : z ∈ lasSpectrum f) :
    -‖z‖ ^ 2 / (2 * z.re) ≤ mS f :=
  le_mSOn_of_mem (satisfiesConditionC2On_univ_iff.mpr hc2) hz

private lemma spectralRatio_pos {z : ℂ} (hre : z.re < 0) (hne : z ≠ 0) :
    0 < -‖z‖ ^ 2 / (2 * z.re) := by
  have heq : -‖z‖ ^ 2 / (2 * z.re) = ‖z‖ ^ 2 / (-2 * z.re) := by ring
  rw [heq]
  exact div_pos (sq_pos_of_pos (norm_pos_iff.mpr hne)) (by linarith)

/-- Under `SatisfiesConditionC2On f Ω` and `C¹` regularity at equilibria in `Ω`,
`0 ≤ mSOn f Ω`. -/
theorem mSOn_nonneg {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hc2 : SatisfiesConditionC2On f Ω)
    (hf_c1 : ∀ y ∈ equilibriumSetOn f Ω, ContDiffAt ℝ 1 f y) :
    0 ≤ mSOn f Ω := by
  rw [mSOn_def]
  refine Real.sSup_nonneg ?_
  rintro _ ⟨z, hz, rfl⟩
  rcases re_neg_of_mem_lasSpectrumOn hc2 hf_c1 hz with ⟨hre, hne⟩
  exact (spectralRatio_pos hre hne).le

/-- Under `SatisfiesConditionC2 f` and `C¹` regularity at equilibria, `0 ≤ mS f`. -/
theorem mS_nonneg {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hc2 : SatisfiesConditionC2 f) (hf_c1 : ∀ y ∈ equilibriumSet f, ContDiffAt ℝ 1 f y) :
    0 ≤ mS f := by
  refine mSOn_nonneg (satisfiesConditionC2On_univ_iff.mpr hc2) ?_
  simpa only [equilibriumSetOn_univ] using hf_c1

/-- Pointwise upper-bound characterization of `mSOn f Ω ≤ m` for `0 ≤ m`. -/
theorem mSOn_le_iff {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hc2 : SatisfiesConditionC2On f Ω)
    {m : ℝ} (hm : 0 ≤ m) :
    mSOn f Ω ≤ m ↔ ∀ z ∈ lasSpectrumOn f Ω, -‖z‖ ^ 2 / (2 * z.re) ≤ m := by
  refine ⟨fun h z hz ↦ (le_mSOn_of_mem hc2 hz).trans h, fun h ↦ ?_⟩
  rcases (lasSpectrumOn f Ω).eq_empty_or_nonempty with hemp | hne
  · rwa [mSOn_eq_zero_of_empty hemp]
  · rw [mSOn_def]
    refine csSup_le (hne.image _) ?_
    rintro _ ⟨z, hz, rfl⟩
    exact h z hz

/-- Pointwise upper-bound characterization of `mS f ≤ m` for `0 ≤ m`. -/
theorem mS_le_iff {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hc2 : SatisfiesConditionC2 f) {m : ℝ} (hm : 0 ≤ m) :
    mS f ≤ m ↔ ∀ z ∈ lasSpectrum f, -‖z‖ ^ 2 / (2 * z.re) ≤ m :=
  mSOn_le_iff (satisfiesConditionC2On_univ_iff.mpr hc2) hm

/-- In positive dimension `0 < n`, every real `n × n` matrix has at least one complex
eigenvalue. -/
theorem nonempty_eigenvalueSet_of_pos (hn : 0 < n) (M : Matrix (Fin n) (Fin n) ℝ) :
    (eigenvalueSet M).Nonempty := by
  let pℂ : ℂ[X] := M.charpoly.map (algebraMap ℝ ℂ)
  have hdeg : pℂ.degree ≠ 0 := by
    rw [Polynomial.degree_map_eq_of_injective (RingHom.injective (algebraMap ℝ ℂ)),
      Matrix.charpoly_degree_eq_dim, Fintype.card_fin]
    exact Nat.cast_ne_zero.mpr hn.ne'
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root pℂ hdeg
  rw [Polynomial.IsRoot.def, Polynomial.eval_map_algebraMap] at hz
  exact ⟨z, mem_eigenvalueSet_iff.mpr hz⟩

/-- When `0 < n` and `(stableEquilibriumSetOn f Ω).Nonempty`, `0 < mSOn f Ω`. -/
theorem mSOn_pos_of_nonempty {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hn : 0 < n) (hc2 : SatisfiesConditionC2On f Ω)
    (hf_c1 : ∀ y ∈ equilibriumSetOn f Ω, ContDiffAt ℝ 1 f y)
    (hne : (stableEquilibriumSetOn f Ω).Nonempty) :
    0 < mSOn f Ω := by
  rcases hne with ⟨y, hy⟩
  obtain ⟨z, hzeig⟩ := nonempty_eigenvalueSet_of_pos hn (jacobianMatrix f y)
  have hz_las : z ∈ lasSpectrumOn f Ω := mem_lasSpectrumOn_iff.mpr ⟨y, hy, hzeig⟩
  rcases re_neg_of_mem_lasSpectrumOn hc2 hf_c1 hz_las with ⟨hre, hne_z⟩
  exact (spectralRatio_pos hre hne_z).trans_le (le_mSOn_of_mem hc2 hz_las)

/-- When `0 < n` and `(stableEquilibriumSet f).Nonempty`, `0 < mS f`. -/
theorem mS_pos_of_nonempty {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hn : 0 < n) (hc2 : SatisfiesConditionC2 f)
    (hf_c1 : ∀ y ∈ equilibriumSet f, ContDiffAt ℝ 1 f y)
    (hne : (stableEquilibriumSet f).Nonempty) :
    0 < mS f := by
  refine mSOn_pos_of_nonempty hn (satisfiesConditionC2On_univ_iff.mpr hc2) ?_ ?_
  · simpa only [equilibriumSetOn_univ] using hf_c1
  · rwa [stableEquilibriumSetOn_univ]

end SpectralThreshold

/-! ### 3. Linearization, Characteristic Determinant, and Eigenvalue Modulus Identity -/

section LinearizationAndSpectrum

variable {n : ℕ}

/-- Fréchet derivative of `nsfdStep`: if `f` has Jacobian matrix `J` at `y`, then
`nsfdStep f m φ Δt` has Jacobian matrix `I + Φ(Δt) J` at `y`, where
`Φ(Δt) = renormDenominator m φ Δt`. -/
theorem hasFDerivAt_nsfdStep {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {y : EuclideanSpace ℝ (Fin n)} {J : Matrix (Fin n) (Fin n) ℝ}
    (m : ℝ) (phi : ℝ → ℝ) (dt : ℝ)
    (hf : HasFDerivAt f (Matrix.toEuclideanCLM (𝕜 := ℝ) J) y) :
    HasFDerivAt (nsfdStep f m phi dt)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (1 + renormDenominator m phi dt • J)) y := by
  have hderiv : HasFDerivAt (fun z ↦ z + renormDenominator m phi dt • f z)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) +
        renormDenominator m phi dt • Matrix.toEuclideanCLM (𝕜 := ℝ) J) y :=
    (hasFDerivAt_id y).add (hf.const_smul (renormDenominator m phi dt))
  have hfun : nsfdStep f m phi dt = fun z ↦ z + renormDenominator m phi dt • f z :=
    funext fun z ↦ by rw [nsfdStep_apply, renormDenominator_apply]
  have hclm : Matrix.toEuclideanCLM (𝕜 := ℝ) (1 + renormDenominator m phi dt • J) =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) +
        renormDenominator m phi dt • Matrix.toEuclideanCLM (𝕜 := ℝ) J := by
    rw [map_add, map_one, map_smul]; rfl
  rwa [hfun, hclm]

/-- Matrix Jacobian identity `J_D(y) = I + Φ(Δt) J_C(y)` for `nsfdStep`. -/
theorem jacobianMatrix_nsfdStep {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {y : EuclideanSpace ℝ (Fin n)} (m : ℝ) (phi : ℝ → ℝ) (dt : ℝ)
    (hdiff : DifferentiableAt ℝ f y) :
    jacobianMatrix (nsfdStep f m phi dt) y =
      1 + renormDenominator m phi dt • jacobianMatrix f y :=
  jacobianMatrix_of_hasFDerivAt (hasFDerivAt_nsfdStep m phi dt
    (by rw [toEuclideanCLM_jacobianMatrix]; exact hdiff.hasFDerivAt))

/-- Fréchet derivative of `nonstandardEulerStep`. -/
theorem hasFDerivAt_nonstandardEulerStep
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {y : EuclideanSpace ℝ (Fin n)} {J : Matrix (Fin n) (Fin n) ℝ}
    (phi : ℝ → ℝ) (dt : ℝ)
    (hf : HasFDerivAt f (Matrix.toEuclideanCLM (𝕜 := ℝ) J) y) :
    HasFDerivAt (nonstandardEulerStep f phi dt)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (1 + phi dt • J)) y := by
  have h := hasFDerivAt_nsfdStep 0 phi dt hf
  have hfun : nsfdStep f 0 phi dt = nonstandardEulerStep f phi dt :=
    funext (nsfdStep_zero f phi dt)
  have hren : renormDenominator 0 phi dt = phi dt := by simp [renormDenominator_apply]
  rwa [hfun, hren] at h

/-- Matrix Jacobian identity for `nonstandardEulerStep`. -/
theorem jacobianMatrix_nonstandardEulerStep
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {y : EuclideanSpace ℝ (Fin n)} (phi : ℝ → ℝ) (dt : ℝ)
    (hdiff : DifferentiableAt ℝ f y) :
    jacobianMatrix (nonstandardEulerStep f phi dt) y =
      1 + phi dt • jacobianMatrix f y :=
  jacobianMatrix_of_hasFDerivAt (hasFDerivAt_nonstandardEulerStep phi dt
    (by rw [toEuclideanCLM_jacobianMatrix]; exact hdiff.hasFDerivAt))

private lemma mem_eigenvalueSet_iff_det_eq_zero {M : Matrix (Fin n) (Fin n) ℝ} {z : ℂ} :
    z ∈ eigenvalueSet M ↔
      (z • (1 : Matrix (Fin n) (Fin n) ℂ) - M.map Complex.ofRealHom).det = 0 := by
  rw [mem_eigenvalueSet_iff]
  have haeval : Polynomial.aeval z M.charpoly =
      (M.map (algebraMap ℝ ℂ)).charpoly.eval z := by
    rw [Matrix.charpoly_map, Polynomial.eval_map_algebraMap]
  rw [haeval, Matrix.eval_charpoly]
  have hmat : Matrix.scalar (Fin n) z - M.map (algebraMap ℝ ℂ) =
      z • (1 : Matrix (Fin n) (Fin n) ℂ) - M.map Complex.ofRealHom := by
    ext i j
    rcases eq_or_ne i j with rfl | hij
    · simp
    · simp [hij]
  rw [hmat]

/-- Characteristic determinant relation between `J` and `1 + Φ • J` for `Φ ≠ 0`:
`det(x I - J) = Φ⁻ⁿ det((1 + Φ x) I - (I + Φ J))`. -/
theorem det_char_nsfd {Φ : ℝ} (hΦ : Φ ≠ 0) (J : Matrix (Fin n) (Fin n) ℝ) (x : ℂ) :
    (x • (1 : Matrix (Fin n) (Fin n) ℂ) - J.map Complex.ofRealHom).det =
      (Φ : ℂ)⁻¹ ^ n *
        (((1 + (Φ : ℂ) * x) • (1 : Matrix (Fin n) (Fin n) ℂ) -
          (1 + Φ • J).map Complex.ofRealHom)).det := by
  have hΦc : (Φ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΦ
  have hmat :
      (Φ : ℂ) • (x • (1 : Matrix (Fin n) (Fin n) ℂ) - J.map Complex.ofRealHom) =
        (1 + (Φ : ℂ) * x) • (1 : Matrix (Fin n) (Fin n) ℂ) -
          (1 + Φ • J).map Complex.ofRealHom := by
    ext i j
    rcases eq_or_ne i j with rfl | hij
    · simp [sub_eq_add_neg, mul_add]; ring
    · simp [hij]
  have hdet := congrArg Matrix.det hmat
  rw [Matrix.det_smul, Fintype.card_fin] at hdet
  rw [← hdet, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hΦc, one_pow, one_mul]

/-- Spectral shift equivalence: for `Φ ≠ 0`, `z ∈ eigenvalueSet J` iff
`1 + Φ z ∈ eigenvalueSet (1 + Φ • J)`. -/
theorem mem_eigenvalueSet_iff_one_add_mul_mem {Φ : ℝ} (hΦ : Φ ≠ 0)
    {J : Matrix (Fin n) (Fin n) ℝ} {z : ℂ} :
    z ∈ eigenvalueSet J ↔ 1 + (Φ : ℂ) * z ∈ eigenvalueSet (1 + Φ • J) := by
  rw [mem_eigenvalueSet_iff_det_eq_zero, mem_eigenvalueSet_iff_det_eq_zero,
    det_char_nsfd hΦ J z, mul_eq_zero]
  exact or_iff_right (pow_ne_zero n (inv_ne_zero (Complex.ofReal_ne_zero.mpr hΦ)))

/-- Eigenvalue bijection for `1 + Φ • J` when `Φ ≠ 0`. -/
theorem mem_eigenvalueSet_nsfd_iff {Φ : ℝ} (hΦ : Φ ≠ 0)
    {J : Matrix (Fin n) (Fin n) ℝ} {μ : ℂ} :
    μ ∈ eigenvalueSet (1 + Φ • J) ↔ ∃ z ∈ eigenvalueSet J, μ = 1 + (Φ : ℂ) * z := by
  have hΦc : (Φ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΦ
  refine ⟨fun hμ ↦ ⟨(μ - 1) / (Φ : ℂ), ?_, by rw [mul_div_cancel₀ _ hΦc, add_sub_cancel]⟩, ?_⟩
  · rw [mem_eigenvalueSet_iff_one_add_mul_mem hΦ, mul_div_cancel₀ _ hΦc, add_sub_cancel]
    exact hμ
  · rintro ⟨z, hz, rfl⟩
    exact (mem_eigenvalueSet_iff_one_add_mul_mem hΦ).mp hz

/-- Squared modulus identity for shifted eigenvalues:
`‖1 + Φ z‖² = 1 + 2 Φ Re z + Φ² ‖z‖²`. -/
theorem norm_sq_one_add_mul_eigenvalue (Φ : ℝ) (z : ℂ) :
    ‖1 + (Φ : ℂ) * z‖ ^ 2 = 1 + 2 * Φ * z.re + Φ ^ 2 * ‖z‖ ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    Complex.normSq_apply]
  simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, Complex.add_im, Complex.one_im, zero_add,
    Complex.mul_im, add_zero]
  ring

end LinearizationAndSpectrum

/-! ### 4. Preservation of Local Asymptotic Stability — Generalized NSFD Scheme -/

section StabilityPreservation

variable {n : ℕ}

/-- Region-relativized preservation of equilibria, local asymptotic stability, and instability for
all step sizes `Δt > 0`. -/
def PreservesLASOn (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (scheme : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ dt > 0, (∀ y ∈ Ω, scheme dt y = y ↔ f y = 0) ∧
    ∀ y ∈ equilibriumSetOn f Ω,
      (Dynamics.IsDiscreteLocallyAsymptoticallyStable (scheme dt) y ↔
        ODE.IsLocallyAsymptoticallyStable f y) ∧
      (¬ Dynamics.IsDiscreteLyapunovStable (scheme dt) y ↔ ¬ ODE.IsLyapunovStable f y)

theorem preservesLASOn_def (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (scheme : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    PreservesLASOn f Ω scheme =
      (∀ dt > 0, (∀ y ∈ Ω, scheme dt y = y ↔ f y = 0) ∧
        ∀ y ∈ equilibriumSetOn f Ω,
          (Dynamics.IsDiscreteLocallyAsymptoticallyStable (scheme dt) y ↔
            ODE.IsLocallyAsymptoticallyStable f y) ∧
          (¬ Dynamics.IsDiscreteLyapunovStable (scheme dt) y ↔
            ¬ ODE.IsLyapunovStable f y)) := by rfl

@[simp, grind =]
theorem preservesLASOn_iff {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {scheme : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} :
    PreservesLASOn f Ω scheme ↔
      ∀ dt > 0, (∀ y ∈ Ω, scheme dt y = y ↔ f y = 0) ∧
        ∀ y ∈ equilibriumSetOn f Ω,
          (Dynamics.IsDiscreteLocallyAsymptoticallyStable (scheme dt) y ↔
            ODE.IsLocallyAsymptoticallyStable f y) ∧
          (¬ Dynamics.IsDiscreteLyapunovStable (scheme dt) y ↔
            ¬ ODE.IsLyapunovStable f y) := by exact Iff.rfl

/-- Global preservation of equilibria and local asymptotic stability on `ℝⁿ`. -/
def PreservesLAS (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (scheme : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : Prop :=
  PreservesLASOn f univ scheme

theorem preservesLAS_def (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (scheme : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    PreservesLAS f scheme = PreservesLASOn f univ scheme := by rfl

theorem preservesLASOn_univ_iff {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {scheme : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} :
    PreservesLASOn f univ scheme ↔ PreservesLAS f scheme := by exact Iff.rfl

@[simp, grind =]
theorem preservesLAS_iff {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {scheme : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} :
    PreservesLAS f scheme ↔
      ∀ dt > 0, (∀ y : EuclideanSpace ℝ (Fin n), scheme dt y = y ↔ f y = 0) ∧
        ∀ y ∈ equilibriumSet f,
          (Dynamics.IsDiscreteLocallyAsymptoticallyStable (scheme dt) y ↔
            ODE.IsLocallyAsymptoticallyStable f y) ∧
          (¬ Dynamics.IsDiscreteLyapunovStable (scheme dt) y ↔
            ¬ ODE.IsLyapunovStable f y) := by
  simp [preservesLAS_def]

private lemma norm_one_add_mul_lt_one_of_quad_neg {Φ : ℝ} {z : ℂ}
    (hΦ : 0 < Φ) (hq : 2 * z.re + Φ * ‖z‖ ^ 2 < 0) :
    ‖1 + (Φ : ℂ) * z‖ < 1 := by
  have hsq : ‖1 + (Φ : ℂ) * z‖ ^ 2 < 1 ^ 2 := by
    rw [norm_sq_one_add_mul_eigenvalue Φ z, one_pow]
    have hneg : Φ * (2 * z.re + Φ * ‖z‖ ^ 2) < 0 := mul_neg_of_pos_of_neg hΦ hq
    linarith
  exact lt_of_pow_lt_pow_left₀ 2 zero_le_one hsq

private lemma quad_neg_of_m_ge {m p : ℝ} {z : ℂ}
    (hp : 0 < p) (hm_nonneg : 0 ≤ m) (hre : z.re < 0)
    (hmz : -‖z‖ ^ 2 / (2 * z.re) ≤ m) :
    2 * z.re + (p / (1 + m * p)) * ‖z‖ ^ 2 < 0 := by
  have hden : 0 < 1 + m * p := by positivity
  have h2re_neg : 2 * z.re < 0 := by linarith
  have hmul : m * (2 * z.re) ≤ -‖z‖ ^ 2 := (div_le_iff_of_neg h2re_neg).mp hmz
  have hnum_neg : 2 * z.re + (2 * m * z.re + ‖z‖ ^ 2) * p < 0 := by
    have hnp : (2 * m * z.re + ‖z‖ ^ 2) * p ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) hp.le
    linarith
  have hsum : 2 * z.re + (p / (1 + m * p)) * ‖z‖ ^ 2 =
      (2 * z.re + (2 * m * z.re + ‖z‖ ^ 2) * p) / (1 + m * p) := by
    field_simp [hden.ne']; ring
  rw [hsum]
  exact div_neg_of_neg_of_pos hnum_neg hden

private lemma one_lt_norm_one_add_mul_of_re_pos {Φ : ℝ} {z : ℂ}
    (hΦ : 0 < Φ) (hre : 0 < z.re) :
    1 < ‖1 + (Φ : ℂ) * z‖ := by
  have hsq : 1 ^ 2 < ‖1 + (Φ : ℂ) * z‖ ^ 2 := by
    rw [norm_sq_one_add_mul_eigenvalue Φ z, one_pow]
    have h1 : 0 < 2 * Φ * z.re := by positivity
    have h2 : 0 ≤ Φ ^ 2 * ‖z‖ ^ 2 := by positivity
    linarith
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) hsq

private lemma preservesLASOn_nonstandardEuler_of_quad_neg
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {Φ : ℝ → ℝ}
    (hc2 : SatisfiesConditionC2On f Ω)
    (hf_c1 : ∀ y ∈ equilibriumSetOn f Ω, ContDiffAt ℝ 1 f y)
    (hΦ_pos : ∀ dt > 0, 0 < Φ dt)
    (hquad : ∀ dt > 0, ∀ z ∈ lasSpectrumOn f Ω, 2 * z.re + Φ dt * ‖z‖ ^ 2 < 0) :
    PreservesLASOn f Ω (nonstandardEulerStep f Φ) := by
  rw [preservesLASOn_iff]
  intro dt hdt
  have hΦ : 0 < Φ dt := hΦ_pos dt hdt
  refine ⟨fun y _ ↦ nonstandardEulerStep_eq_self_iff hΦ.ne', fun y hy ↦ ?_⟩
  have hf0 : f y = 0 := (mem_equilibriumSetOn_iff.mp hy).2
  have hg0 : nonstandardEulerStep f Φ dt y = y :=
    (nonstandardEulerStep_eq_self_iff hΦ.ne').mpr hf0
  have hy_c1 : ContDiffAt ℝ 1 f y := hf_c1 y hy
  set J : Matrix (Fin n) (Fin n) ℝ := jacobianMatrix f y
  have hfJ : HasFDerivAt f (Matrix.toEuclideanCLM (𝕜 := ℝ) J) y := by
    rw [toEuclideanCLM_jacobianMatrix]
    exact (hy_c1.differentiableAt one_ne_zero).hasFDerivAt
  have hgJ : HasFDerivAt (nonstandardEulerStep f Φ dt)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (1 + Φ dt • J)) y :=
    hasFDerivAt_nonstandardEulerStep Φ dt hfJ
  rcases hyperbolicEquilibrium_dichotomy ((satisfiesConditionC2On_iff.mp hc2).2 y hy) hy_c1 with
      ⟨_, hcont_las⟩ | ⟨⟨z₀, hz₀, hz₀_pos⟩, hcont_unst⟩
  · have hy_stab : y ∈ stableEquilibriumSetOn f Ω :=
      mem_stableEquilibriumSetOn_iff.mpr ⟨mem_equilibriumSetOn_iff.mp hy, hcont_las⟩
    have hdisc_las :
        Dynamics.IsDiscreteLocallyAsymptoticallyStable (nonstandardEulerStep f Φ dt) y := by
      refine discreteIndirectLyapunov_las hg0 hgJ fun μ hμ ↦ ?_
      rcases (mem_eigenvalueSet_nsfd_iff hΦ.ne').mp hμ with ⟨z, hz, rfl⟩
      exact norm_one_add_mul_lt_one_of_quad_neg hΦ
        (hquad dt hdt z (mem_lasSpectrumOn_iff.mpr ⟨y, hy_stab, hz⟩))
    exact ⟨⟨fun _ ↦ hcont_las, fun _ ↦ hdisc_las⟩,
      ⟨fun hnot ↦ False.elim (hnot hdisc_las.isDiscreteLyapunovStable),
       fun hnot ↦ False.elim (hnot hcont_las.isLyapunovStable)⟩⟩
  · have hμ₀_mem : 1 + (Φ dt : ℂ) * z₀ ∈ eigenvalueSet (1 + Φ dt • J) :=
      (mem_eigenvalueSet_iff_one_add_mul_mem hΦ.ne').mp hz₀
    have hdisc_unst : ¬ Dynamics.IsDiscreteLyapunovStable (nonstandardEulerStep f Φ dt) y :=
      discreteIndirectLyapunov_unstable hg0 hgJ
        ⟨1 + (Φ dt : ℂ) * z₀, hμ₀_mem, one_lt_norm_one_add_mul_of_re_pos hΦ hz₀_pos⟩
    exact ⟨⟨fun hdlas ↦ False.elim (hdisc_unst hdlas.isDiscreteLyapunovStable),
      fun hclas ↦ False.elim (hcont_unst hclas.isLyapunovStable)⟩,
      ⟨fun _ ↦ hcont_unst, fun _ ↦ hdisc_unst⟩⟩

/-- Every hyperbolic equilibrium `y*` of `f` whose negative-real-part Jacobian eigenvalues satisfy
`-‖z‖² / (2 Re z) ≤ m` is a discrete hyperbolic fixed point of `nsfdStep f m φ Δt` (`Δt > 0`). -/
theorem isDiscreteHyperbolicFixedPt_nsfdStep_of_neg_re_bound
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {y : EuclideanSpace ℝ (Fin n)} {m : ℝ} {phi : ℝ → ℝ} {dt : ℝ}
    (hhyp : ODE.IsHyperbolicEquilibrium f y) (hdiff : DifferentiableAt ℝ f y)
    (hphi : IsPositiveDenominator phi) (hm_nonneg : 0 ≤ m) (hdt : 0 < dt)
    (hbound : ∀ z ∈ eigenvalueSet (jacobianMatrix f y), z.re < 0 → -‖z‖ ^ 2 / (2 * z.re) ≤ m) :
    Dynamics.IsDiscreteHyperbolicFixedPt (nsfdStep f m phi dt) y := by
  rcases ODE.isHyperbolicEquilibrium_iff.mp hhyp with ⟨hf0, A, hfA, hAhyp⟩
  have hp : 0 < phi dt := isPositiveDenominator_iff.mp hphi dt hdt
  have hden : 0 < 1 + m * phi dt := by positivity
  have hΦ : 0 < renormDenominator m phi dt := by
    rw [renormDenominator_apply]; exact div_pos hp hden
  have hfJ : HasFDerivAt f (Matrix.toEuclideanCLM (𝕜 := ℝ) (jacobianMatrix f y)) y := by
    rw [toEuclideanCLM_jacobianMatrix]; exact hdiff.hasFDerivAt
  have hJhyp : (jacobianMatrix f y).IsSpectrallyHyperbolic :=
    (Matrix.isSpectrallyHyperbolic_toEuclideanCLM_iff _).mp ((hfA.unique hfJ) ▸ hAhyp)
  rw [Dynamics.isDiscreteHyperbolicFixedPt_iff]
  refine ⟨(nsfdStep_eq_self_iff hp.ne' hden.ne').mpr hf0,
    Matrix.toEuclideanCLM (𝕜 := ℝ) (1 + renormDenominator m phi dt • jacobianMatrix f y),
    hasFDerivAt_nsfdStep m phi dt hfJ, ?_⟩
  rw [Matrix.isDiscreteHyperbolic_toEuclideanCLM_iff, Matrix.isDiscreteHyperbolic_iff]
  intro μ hμ
  rcases (mem_eigenvalueSet_nsfd_iff hΦ.ne').mp (mem_eigenvalueSet_iff.mpr hμ) with ⟨z, hz, rfl⟩
  have hz_ne : z.re ≠ 0 :=
    Matrix.isSpectrallyHyperbolic_iff.mp hJhyp z (mem_eigenvalueSet_iff.mp hz)
  rcases lt_or_gt_of_ne hz_ne with hre_neg | hre_pos
  · refine (norm_one_add_mul_lt_one_of_quad_neg hΦ ?_).ne
    rw [renormDenominator_apply]
    exact quad_neg_of_m_ge hp hm_nonneg hre_neg (hbound z hz hre_neg)
  · exact (one_lt_norm_one_add_mul_of_re_pos hΦ hre_pos).ne'

/-- Under `SatisfiesConditionC2On f Ω` and `m ≥ mSOn f Ω`, every `y ∈ stableEquilibriumSetOn f Ω`
is a discrete hyperbolic fixed point of `nsfdStep f m φ Δt` for all `Δt > 0`. -/
theorem isDiscreteHyperbolicFixedPt_nsfdStep_of_mem_stable
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {m : ℝ} {phi : ℝ → ℝ} {dt : ℝ}
    (hc2 : SatisfiesConditionC2On f Ω)
    (hf_c1 : ∀ y ∈ equilibriumSetOn f Ω, ContDiffAt ℝ 1 f y)
    (hphi : IsPositiveDenominator phi) (hm : mSOn f Ω ≤ m) (hdt : 0 < dt)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ stableEquilibriumSetOn f Ω) :
    Dynamics.IsDiscreteHyperbolicFixedPt (nsfdStep f m phi dt) y := by
  have hy_eq : y ∈ equilibriumSetOn f Ω :=
    mem_equilibriumSetOn_iff.mpr (mem_stableEquilibriumSetOn_iff.mp hy).1
  refine isDiscreteHyperbolicFixedPt_nsfdStep_of_neg_re_bound
    ((satisfiesConditionC2On_iff.mp hc2).2 y hy_eq)
    ((hf_c1 y hy_eq).differentiableAt one_ne_zero) hphi
    ((mSOn_nonneg hc2 hf_c1).trans hm) hdt fun z hz _ ↦ ?_
  exact (le_mSOn_of_mem hc2 (mem_lasSpectrumOn_iff.mpr ⟨y, hy, hz⟩)).trans hm

/-- **LAS preservation of the generalized NSFD scheme on `Ω`**: under
`SatisfiesConditionC2On f Ω`, `C¹` regularity at equilibria in `Ω`, `IsPositiveDenominator φ`,
and `m ≥ mSOn f Ω`, `nsfdStep f m φ` preserves equilibria, LAS, and instability across `Ω`. -/
theorem nsfd_preservesLASOn {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {m : ℝ} {phi : ℝ → ℝ}
    (hc2 : SatisfiesConditionC2On f Ω)
    (hf_c1 : ∀ y ∈ equilibriumSetOn f Ω, ContDiffAt ℝ 1 f y)
    (hphi : IsPositiveDenominator phi) (hm : mSOn f Ω ≤ m) :
    PreservesLASOn f Ω (nsfdStep f m phi) := by
  have hm_nonneg : 0 ≤ m := (mSOn_nonneg hc2 hf_c1).trans hm
  have heq : nsfdStep f m phi = nonstandardEulerStep f (renormDenominator m phi) :=
    funext₂ (nsfdStep_eq_euler_renormDenominator f m phi)
  rw [heq]
  refine preservesLASOn_nonstandardEuler_of_quad_neg hc2 hf_c1 (fun dt hdt ↦ ?_)
    fun dt hdt z hz ↦ ?_
  · have hp : 0 < phi dt := isPositiveDenominator_iff.mp hphi dt hdt
    rw [renormDenominator_apply]
    exact div_pos hp (by positivity)
  · have hp : 0 < phi dt := isPositiveDenominator_iff.mp hphi dt hdt
    rw [renormDenominator_apply]
    exact quad_neg_of_m_ge hp hm_nonneg (re_neg_of_mem_lasSpectrumOn hc2 hf_c1 hz).1
      ((le_mSOn_of_mem hc2 hz).trans hm)

/-- **Global LAS preservation of the generalized NSFD scheme on `ℝⁿ`**: under
`SatisfiesConditionC2 f`, `C¹` regularity at equilibria, `IsPositiveDenominator φ`, and
`m ≥ mS f`, `nsfdStep f m φ` preserves equilibria and LAS of `y' = f(y)` for all `Δt > 0`. -/
theorem nsfd_preservesLAS {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {m : ℝ} {phi : ℝ → ℝ} (hc2 : SatisfiesConditionC2 f)
    (hf_c1 : ∀ y ∈ equilibriumSet f, ContDiffAt ℝ 1 f y)
    (hphi : IsPositiveDenominator phi) (hm : mS f ≤ m) :
    PreservesLAS f (nsfdStep f m phi) := by
  rw [preservesLAS_def]
  refine nsfd_preservesLASOn (satisfiesConditionC2On_univ_iff.mpr hc2) ?_ hphi hm
  simpa only [equilibriumSetOn_univ] using hf_c1

end StabilityPreservation

/-! ### 5. Nonstandard Euler LAS Preservation and Step-Size Threshold `φ_S` -/

section NonstandardEulerStability

variable {n : ℕ}

/-- Extended-nonnegative-real stability step-size threshold
`φ_S(Ω) := ⨅_{λ ∈ ℱ(Ω)} (-2 Re λ / |λ|²)` for the `m = 0` nonstandard Euler scheme on `Ω`. -/
noncomputable def phiSOn (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Ω : Set (EuclideanSpace ℝ (Fin n))) : ℝ≥0∞ :=
  ⨅ z ∈ lasSpectrumOn f Ω, ENNReal.ofReal (-2 * z.re / ‖z‖ ^ 2)

theorem phiSOn_def (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    phiSOn f Ω = ⨅ z ∈ lasSpectrumOn f Ω, ENNReal.ofReal (-2 * z.re / ‖z‖ ^ 2) := by rfl

/-- Extended-nonnegative-real stability step-size threshold
`φ_S := ⨅_{λ ∈ ℱ} (-2 Re λ / |λ|²)` for the nonstandard Euler scheme on `ℝⁿ`. -/
noncomputable def phiS (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : ℝ≥0∞ :=
  phiSOn f univ

theorem phiS_def (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    phiS f = phiSOn f univ := by rfl

theorem phiSOn_univ (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    phiSOn f univ = phiS f := by rfl

/-- When `lasSpectrumOn f Ω = ∅`, `phiSOn f Ω = ⊤`. -/
theorem phiSOn_eq_top_of_empty {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (h : lasSpectrumOn f Ω = ∅) :
    phiSOn f Ω = ⊤ := by
  simp [phiSOn_def, h]

/-- When `lasSpectrum f = ∅`, `phiS f = ⊤`. -/
theorem phiS_eq_top_of_empty {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (h : lasSpectrum f = ∅) : phiS f = ⊤ :=
  phiSOn_eq_top_of_empty h

/-- Reciprocal relation `phiSOn f Ω = ENNReal.ofReal (mSOn f Ω)⁻¹` when
`(lasSpectrumOn f Ω).Nonempty`. -/
theorem phiSOn_eq_ofReal_inv_mSOn {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hc2 : SatisfiesConditionC2On f Ω)
    (hf_c1 : ∀ y ∈ equilibriumSetOn f Ω, ContDiffAt ℝ 1 f y)
    (hne : (lasSpectrumOn f Ω).Nonempty) :
    phiSOn f Ω = ENNReal.ofReal (mSOn f Ω)⁻¹ := by
  let g : ℂ → ℝ := fun z ↦ -‖z‖ ^ 2 / (2 * z.re)
  obtain ⟨z₀, hz₀_mem, hz₀_min⟩ :=
    Set.exists_min_image (lasSpectrumOn f Ω) (fun z ↦ -g z) (finite_lasSpectrumOn hc2) hne
  have hz₀_max : ∀ z ∈ lasSpectrumOn f Ω, g z ≤ g z₀ := fun z hz ↦
    neg_le_neg_iff.mp (hz₀_min z hz)
  have hmS_eq : mSOn f Ω = g z₀ := by
    rw [mSOn_def]
    refine le_antisymm ?_ (le_csSup ((finite_lasSpectrumOn hc2).image g).bddAbove
      (mem_image_of_mem g hz₀_mem))
    refine csSup_le (hne.image g) ?_
    rintro _ ⟨z, hz, rfl⟩
    exact hz₀_max z hz
  have hinv_eq : ∀ z : ℂ, (g z)⁻¹ = -2 * z.re / ‖z‖ ^ 2 := fun z ↦ by
    dsimp [g]; rw [inv_div]; ring
  rw [phiSOn_def, hmS_eq]
  refine le_antisymm (iInf₂_le_of_le z₀ hz₀_mem (by rw [hinv_eq z₀])) (le_iInf₂ fun z hz ↦ ?_)
  rcases re_neg_of_mem_lasSpectrumOn hc2 hf_c1 hz with ⟨hre, hne_z⟩
  rw [← hinv_eq z]
  exact ENNReal.ofReal_le_ofReal (inv_anti₀ (spectralRatio_pos hre hne_z) (hz₀_max z hz))

/-- Reciprocal relation `phiS f = ENNReal.ofReal (mS f)⁻¹` when `(lasSpectrum f).Nonempty`. -/
theorem phiS_eq_ofReal_inv_mS {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hc2 : SatisfiesConditionC2 f) (hf_c1 : ∀ y ∈ equilibriumSet f, ContDiffAt ℝ 1 f y)
    (hne : (lasSpectrum f).Nonempty) :
    phiS f = ENNReal.ofReal (mS f)⁻¹ := by
  refine phiSOn_eq_ofReal_inv_mSOn (satisfiesConditionC2On_univ_iff.mpr hc2) ?_ hne
  simpa only [equilibriumSetOn_univ] using hf_c1

/-- Pointwise characterization of `ENNReal.ofReal x < phiSOn f Ω`. -/
theorem ofReal_lt_phiSOn_iff {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hc2 : SatisfiesConditionC2On f Ω)
    (hf_c1 : ∀ y ∈ equilibriumSetOn f Ω, ContDiffAt ℝ 1 f y) {x : ℝ} :
    ENNReal.ofReal x < phiSOn f Ω ↔ ∀ z ∈ lasSpectrumOn f Ω, x < -2 * z.re / ‖z‖ ^ 2 := by
  refine ⟨fun hlt z hz ↦ ?_, fun hall ↦ ?_⟩
  · have hle : phiSOn f Ω ≤ ENNReal.ofReal (-2 * z.re / ‖z‖ ^ 2) := by
      rw [phiSOn_def]; exact iInf₂_le z hz
    rcases re_neg_of_mem_lasSpectrumOn hc2 hf_c1 hz with ⟨hre, hne_z⟩
    have hpos : 0 < -2 * z.re / ‖z‖ ^ 2 :=
      div_pos (by linarith) (sq_pos_of_pos (norm_pos_iff.mpr hne_z))
    exact (ENNReal.ofReal_lt_ofReal_iff hpos).mp (hlt.trans_le hle)
  · rcases (lasSpectrumOn f Ω).eq_empty_or_nonempty with hemp | hne
    · rw [phiSOn_eq_top_of_empty hemp]; exact ENNReal.ofReal_lt_top
    · let h : ℂ → ℝ := fun z ↦ -2 * z.re / ‖z‖ ^ 2
      obtain ⟨z₀, hz₀_mem, hz₀_min⟩ :=
        Set.exists_min_image (lasSpectrumOn f Ω) h (finite_lasSpectrumOn hc2) hne
      have hphi_eq : phiSOn f Ω = ENNReal.ofReal (h z₀) := by
        rw [phiSOn_def]
        refine le_antisymm (iInf₂_le z₀ hz₀_mem) (le_iInf₂ fun z hz ↦ ?_)
        exact ENNReal.ofReal_le_ofReal (hz₀_min z hz)
      rcases re_neg_of_mem_lasSpectrumOn hc2 hf_c1 hz₀_mem with ⟨hre, hne_z⟩
      have hpos : 0 < h z₀ := div_pos (by linarith) (sq_pos_of_pos (norm_pos_iff.mpr hne_z))
      rw [hphi_eq, ENNReal.ofReal_lt_ofReal_iff hpos]
      exact hall z₀ hz₀_mem

/-- Pointwise characterization of `ENNReal.ofReal x < phiS f`. -/
theorem ofReal_lt_phiS_iff {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hc2 : SatisfiesConditionC2 f) (hf_c1 : ∀ y ∈ equilibriumSet f, ContDiffAt ℝ 1 f y) {x : ℝ} :
    ENNReal.ofReal x < phiS f ↔ ∀ z ∈ lasSpectrum f, x < -2 * z.re / ‖z‖ ^ 2 := by
  refine ofReal_lt_phiSOn_iff (satisfiesConditionC2On_univ_iff.mpr hc2) ?_
  simpa only [equilibriumSetOn_univ] using hf_c1

/-- **LAS preservation of the nonstandard Euler scheme on `Ω`**: under
`SatisfiesConditionC2On f Ω`, `C¹` regularity at equilibria in `Ω`, `IsPositiveDenominator φ`,
and `φ(Δt) < φ_S(Ω)` for all `Δt > 0`, `nonstandardEulerStep f φ` preserves equilibria, LAS, and
instability across `Ω`. -/
theorem nonstandardEuler_preservesLASOn
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {phi : ℝ → ℝ}
    (hc2 : SatisfiesConditionC2On f Ω)
    (hf_c1 : ∀ y ∈ equilibriumSetOn f Ω, ContDiffAt ℝ 1 f y)
    (hphi : IsPositiveDenominator phi)
    (hbound : ∀ dt > 0, ENNReal.ofReal (phi dt) < phiSOn f Ω) :
    PreservesLASOn f Ω (nonstandardEulerStep f phi) := by
  refine preservesLASOn_nonstandardEuler_of_quad_neg hc2 hf_c1 (isPositiveDenominator_iff.mp hphi)
    fun dt hdt z hz ↦ ?_
  rcases re_neg_of_mem_lasSpectrumOn hc2 hf_c1 hz with ⟨_, hne_z⟩
  have hlt := ((ofReal_lt_phiSOn_iff hc2 hf_c1).mp (hbound dt hdt)) z hz
  have hp_lt : phi dt * ‖z‖ ^ 2 < -2 * z.re :=
    (lt_div_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hne_z))).mp hlt
  linarith

/-- **Global LAS preservation of the nonstandard Euler scheme on `ℝⁿ`**: under
`SatisfiesConditionC2 f`, `C¹` regularity at equilibria, `IsPositiveDenominator φ`, and
`φ(Δt) < φ_S` for all `Δt > 0`, `nonstandardEulerStep f φ` preserves equilibria and LAS. -/
theorem nonstandardEuler_preservesLAS
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {phi : ℝ → ℝ}
    (hc2 : SatisfiesConditionC2 f) (hf_c1 : ∀ y ∈ equilibriumSet f, ContDiffAt ℝ 1 f y)
    (hphi : IsPositiveDenominator phi)
    (hbound : ∀ dt > 0, ENNReal.ofReal (phi dt) < phiS f) :
    PreservesLAS f (nonstandardEulerStep f phi) := by
  rw [preservesLAS_def]
  refine nonstandardEuler_preservesLASOn (satisfiesConditionC2On_univ_iff.mpr hc2) ?_ hphi hbound
  simpa only [equilibriumSetOn_univ] using hf_c1

end NonstandardEulerStability

end Papers.arxiv_2311_15641
