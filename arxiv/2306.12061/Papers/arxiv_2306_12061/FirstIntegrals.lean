module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Linero Bas, Víctor Mañosa, Daniel
   Nieves Roldán, "On the accumulation points of non-periodic orbits of a difference equation of
   fourth order", arXiv:2306.12061, https://arxiv.org/abs/2306.12061v1, DOI:
   https://doi.org/10.1016/j.jmaa.2023.127895. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Flow.AutonomousIntegrability.Defs
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Papers.arxiv_2306_12061.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# First Integrals and Functional Independence for Fourth-Order Max-Type Equations

This module formalizes first integrals, functional dependence, functional independence, and
complete integrability for discrete dynamical systems on `EuclideanSpace ℝ (Fin n)`, together with
the Barbeau–Tanny first integral `maxDiff4V1` and the second piecewise-linear first integral
`maxDiff4V2` for the fourth-order max-type evolution homeomorphism `maxDiff4Homeomorph`
$$F(x, y, z, w) = (y, z, w, \max\{w, z, y, 0\} - x)$$
from Antonio Linero Bas, Víctor Mañosa, and Daniel Nieves Roldán, *On the accumulation points of
non-periodic orbits of a difference equation of fourth order*
(`LinManNiev-2023.tex`, Section 5).

All declarations live in `Papers.arxiv_2306_12061` under standard Lean axioms.

## Main declarations

- **First integrals and complete integrability on `EuclideanSpace ℝ (Fin n)`**:
  `IsFirstIntegralOn`, `isFirstIntegralOn_def`, `isFirstIntegralOn_iff`,
  `IsFirstIntegral`, `isFirstIntegral_def`, `isFirstIntegral_iff`, `isFirstIntegral_iff_exists_ne`,
  `IsFunctionallyDependentOn`, `isFunctionallyDependentOn_def`, `isFunctionallyDependentOn_iff`,
  `isFunctionallyDependentOn_iff_exists_mem_tsupport`,
  `IsFunctionallyIndependentOn`, `isFunctionallyIndependentOn_def`,
  `isFunctionallyIndependentOn_iff`,
  `IsCompletelyIntegrableOn`, `isCompletelyIntegrableOn_def`, `isCompletelyIntegrableOn_iff`.
- **Soundness and non-vacuity benchmarks**:
  `isFunctionallyIndependentOn_of_isOpen_image`, `isFunctionallyDependentOn_pair_affine`,
  `isFunctionallyDependentOn_pair_self`, `isCompletelyIntegrableOn_id`.
- **Second invariant `V_2` and functional independence with `V_1`**:
  `isFirstIntegralOn_maxDiff4V1`, `isFirstIntegral_maxDiff4V1`,
  `maxDiff4V2`, `maxDiff4V2_def`, `continuous_maxDiff4V2`, `maxDiff4V2_map`, `maxDiff4V2_symm`,
  `maxDiff4V2_iterate`, `maxDiff4V2_zpow`, `MaxDiff4Equiv.maxDiff4V2_eq`, `maxDiff4V2_eq_of_c4`,
  `strictCaseC4Open`, `strictCaseC4Open_def`, `mem_strictCaseC4Open_iff`,
  `isOpen_strictCaseC4Open`, `strictCaseC4Open_nonempty`,
  `maxDiff4V1_eq_on_strictCaseC4Open`, `maxDiff4V2_eq_on_strictCaseC4Open`,
  `image_V1_V2_strictCaseC4Open`, `isOpen_image_V1_V2_strictCaseC4Open`,
  `isFirstIntegral_maxDiff4V2`, `isFirstIntegralOn_maxDiff4V1_strictCaseC4Open`,
  `isFirstIntegralOn_maxDiff4V2_strictCaseC4Open`,
  `isFunctionallyIndependentOn_V1_V2_strictCaseC4Open`,
  `eq_zero_on_open_of_relation_V1_V2_strictCaseC4Open`,
  `not_exists_relation_V1_V2_strictCaseC4Open`,
  `not_exists_relation_on_nhds_V1_V2_strictCaseC4Open`,
  `contDiffOn_maxDiff4V1_strictCaseC4Open`, `contDiffOn_maxDiff4V2_strictCaseC4Open`,
  `hasFDerivAt_maxDiff4V1_of_mem_strictCaseC4Open`,
  `hasFDerivAt_maxDiff4V2_of_mem_strictCaseC4Open`,
  `fderiv_maxDiff4V1_of_mem_strictCaseC4Open`, `fderiv_maxDiff4V2_of_mem_strictCaseC4Open`,
  `linearIndependent_fderiv_V1_V2_of_mem_strictCaseC4Open`,
  `dynamics_isFunctionallyIndependentOn_V1_V2_strictCaseC4Open`,
  `exists_open_nonempty_isFunctionallyIndependentOn_V1_V2`.

## Source correspondence

Corresponds to `LinManNiev-2023.tex`:
- Section 5, `\label{Sec_conclusions}` (`lines 575–582`, definitions of first integral, functional
  dependence, functional independence following Olver, and complete integrability):
  `IsFirstIntegralOn`, `IsFirstIntegral`, `IsFunctionallyDependentOn`,
  `isFunctionallyDependentOn_iff_exists_mem_tsupport`, `IsFunctionallyIndependentOn`,
  `IsCompletelyIntegrableOn`.
- Section 5, Barbeau–Tanny first integral `V_1` (`lines 584–589`) and `\label{p:V2}` (`lines 594–
  631`, invariance of `V_2` under `F` and functional independence of `V_1` and `V_2` on the strict
  Case `C_4` open cone `x > w > y > z > 0`): `isFirstIntegralOn_maxDiff4V1`,
  `isFirstIntegral_maxDiff4V1`, `maxDiff4V2`, `maxDiff4V2_map`, `MaxDiff4Equiv.maxDiff4V2_eq`,
  `maxDiff4V2_eq_of_c4`, `strictCaseC4Open`, `maxDiff4V1_eq_on_strictCaseC4Open`,
  `maxDiff4V2_eq_on_strictCaseC4Open`, `image_V1_V2_strictCaseC4Open`,
  `isOpen_image_V1_V2_strictCaseC4Open`, `isFirstIntegral_maxDiff4V2`,
  `isFirstIntegralOn_maxDiff4V1_strictCaseC4Open`,
  `isFirstIntegralOn_maxDiff4V2_strictCaseC4Open`,
  `isFunctionallyIndependentOn_V1_V2_strictCaseC4Open`,
  `eq_zero_on_open_of_relation_V1_V2_strictCaseC4Open`,
  `not_exists_relation_V1_V2_strictCaseC4Open`,
  `not_exists_relation_on_nhds_V1_V2_strictCaseC4Open`,
  `contDiffOn_maxDiff4V1_strictCaseC4Open`, `contDiffOn_maxDiff4V2_strictCaseC4Open`,
  `hasFDerivAt_maxDiff4V1_of_mem_strictCaseC4Open`,
  `hasFDerivAt_maxDiff4V2_of_mem_strictCaseC4Open`,
  `fderiv_maxDiff4V1_of_mem_strictCaseC4Open`, `fderiv_maxDiff4V2_of_mem_strictCaseC4Open`,
  `linearIndependent_fderiv_V1_V2_of_mem_strictCaseC4Open`,
  `dynamics_isFunctionallyIndependentOn_V1_V2_strictCaseC4Open`,
  `exists_open_nonempty_isFunctionallyIndependentOn_V1_V2`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2306_12061

open PaperLib

/-! ### First integrals, functional dependence, and complete integrability -/

section GeneralDefinitions

/-- A real-valued function `V` on `EuclideanSpace ℝ (Fin n)` is a first integral of a discrete map
`G` on `U` if `U` is nonempty and open, `V` is non-constant on `U`, and `V (G x) = V x` holds for
all `x ∈ U`. -/
def IsFirstIntegralOn {n : ℕ}
    (G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (V : EuclideanSpace ℝ (Fin n) → ℝ) (U : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  IsOpen U ∧ U.Nonempty ∧ (∃ x ∈ U, ∃ y ∈ U, V x ≠ V y) ∧ ∀ x ∈ U, V (G x) = V x

lemma isFirstIntegralOn_def {n : ℕ}
    (G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (V : EuclideanSpace ℝ (Fin n) → ℝ) (U : Set (EuclideanSpace ℝ (Fin n))) :
    IsFirstIntegralOn G V U =
      (IsOpen U ∧ U.Nonempty ∧ (∃ x ∈ U, ∃ y ∈ U, V x ≠ V y) ∧ ∀ x ∈ U, V (G x) = V x) := rfl

@[simp, grind =] lemma isFirstIntegralOn_iff {n : ℕ}
    {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {V : EuclideanSpace ℝ (Fin n) → ℝ} {U : Set (EuclideanSpace ℝ (Fin n))} :
    IsFirstIntegralOn G V U ↔
      IsOpen U ∧ U.Nonempty ∧ (∃ x ∈ U, ∃ y ∈ U, V x ≠ V y) ∧ ∀ x ∈ U, V (G x) = V x :=
  Iff.rfl

/-- A global first integral of `G` on `EuclideanSpace ℝ (Fin n)`, defined as a first integral on
`Set.univ`. -/
def IsFirstIntegral {n : ℕ}
    (G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (V : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  IsFirstIntegralOn G V Set.univ

lemma isFirstIntegral_def {n : ℕ}
    (G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (V : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsFirstIntegral G V = IsFirstIntegralOn G V Set.univ := rfl

@[simp, grind =] lemma isFirstIntegral_iff {n : ℕ}
    {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {V : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsFirstIntegral G V ↔ IsFirstIntegralOn G V Set.univ :=
  Iff.rfl

/-- Characterization of a global first integral via non-constancy and global `G`-invariance. -/
theorem isFirstIntegral_iff_exists_ne {n : ℕ}
    {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {V : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsFirstIntegral G V ↔ (∃ x y, V x ≠ V y) ∧ ∀ x, V (G x) = V x := by
  simp [isOpen_univ, Set.univ_nonempty]

/-- A tuple `V : Fin k → EuclideanSpace ℝ (Fin n) → ℝ` of real-valued functions is functionally
dependent on `U` if there exists a continuous relation `R : (Fin k → ℝ) → ℝ` that vanishes on the
joint image `(fun x i ↦ V i x) '' U` while remaining not identically zero on every open
neighborhood `W` containing `(fun x i ↦ V i x) '' U`. -/
def IsFunctionallyDependentOn {n k : ℕ}
    (V : Fin k → EuclideanSpace ℝ (Fin n) → ℝ) (U : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∃ R : (Fin k → ℝ) → ℝ, Continuous R ∧
    (∀ W : Set (Fin k → ℝ), IsOpen W → Set.MapsTo (fun x i ↦ V i x) U W → ∃ z ∈ W, R z ≠ 0) ∧
    ∀ x ∈ U, R (fun i ↦ V i x) = 0

lemma isFunctionallyDependentOn_def {n k : ℕ}
    (V : Fin k → EuclideanSpace ℝ (Fin n) → ℝ) (U : Set (EuclideanSpace ℝ (Fin n))) :
    IsFunctionallyDependentOn V U =
      ∃ R : (Fin k → ℝ) → ℝ, Continuous R ∧
        (∀ W : Set (Fin k → ℝ), IsOpen W → Set.MapsTo (fun x i ↦ V i x) U W → ∃ z ∈ W, R z ≠ 0) ∧
        ∀ x ∈ U, R (fun i ↦ V i x) = 0 := rfl

@[simp, grind =] lemma isFunctionallyDependentOn_iff {n k : ℕ}
    {V : Fin k → EuclideanSpace ℝ (Fin n) → ℝ} {U : Set (EuclideanSpace ℝ (Fin n))} :
    IsFunctionallyDependentOn V U ↔
      ∃ R : (Fin k → ℝ) → ℝ, Continuous R ∧
        (∀ W : Set (Fin k → ℝ), IsOpen W → Set.MapsTo (fun x i ↦ V i x) U W → ∃ z ∈ W, R z ≠ 0) ∧
        ∀ x ∈ U, R (fun i ↦ V i x) = 0 :=
  Iff.rfl

/-- Topological-support characterization of functional dependence: `V` is functionally dependent on
`U` if and only if some continuous relation `R : (Fin k → ℝ) → ℝ` vanishes on the joint image of
`U` while its topological support `tsupport R` meets `(fun x i ↦ V i x) '' U`. -/
theorem isFunctionallyDependentOn_iff_exists_mem_tsupport {n k : ℕ}
    {V : Fin k → EuclideanSpace ℝ (Fin n) → ℝ} {U : Set (EuclideanSpace ℝ (Fin n))} :
    IsFunctionallyDependentOn V U ↔
      ∃ R : (Fin k → ℝ) → ℝ, Continuous R ∧
        (∃ x ∈ U, (fun i ↦ V i x) ∈ tsupport R) ∧ ∀ x ∈ U, R (fun i ↦ V i x) = 0 := by
  rw [isFunctionallyDependentOn_iff]
  refine ⟨fun ⟨R, hcont, hW, hzero⟩ ↦ ⟨R, hcont, ?_, hzero⟩,
    fun ⟨R, hcont, ⟨x, hx, hmem⟩, hzero⟩ ↦ ⟨R, hcont, fun W hW hmaps ↦ ?_, hzero⟩⟩
  · by_contra! hnot
    obtain ⟨z, hz_compl, hRz⟩ :=
      hW (tsupport R)ᶜ (isClosed_tsupport R).isOpen_compl fun x hx ↦ hnot x hx
    exact hz_compl (subset_tsupport R hRz)
  · obtain ⟨z, hzW, hz_supp⟩ := mem_closure_iff.mp hmem W hW (hmaps hx)
    exact ⟨z, hzW, hz_supp⟩

/-- A tuple `V : Fin k → EuclideanSpace ℝ (Fin n) → ℝ` is functionally independent on `U` when it
is not functionally dependent on `U`. -/
def IsFunctionallyIndependentOn {n k : ℕ}
    (V : Fin k → EuclideanSpace ℝ (Fin n) → ℝ) (U : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ¬ IsFunctionallyDependentOn V U

lemma isFunctionallyIndependentOn_def {n k : ℕ}
    (V : Fin k → EuclideanSpace ℝ (Fin n) → ℝ) (U : Set (EuclideanSpace ℝ (Fin n))) :
    IsFunctionallyIndependentOn V U = ¬ IsFunctionallyDependentOn V U := rfl

@[simp, grind =] lemma isFunctionallyIndependentOn_iff {n k : ℕ}
    {V : Fin k → EuclideanSpace ℝ (Fin n) → ℝ} {U : Set (EuclideanSpace ℝ (Fin n))} :
    IsFunctionallyIndependentOn V U ↔ ¬ IsFunctionallyDependentOn V U :=
  Iff.rfl

/-- A discrete dynamical system `G` on `EuclideanSpace ℝ (Fin n)` is completely integrable on `U`
if it admits `n` functionally independent first integrals on `U`. -/
def IsCompletelyIntegrableOn {n : ℕ}
    (G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (U : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∃ V : Fin n → EuclideanSpace ℝ (Fin n) → ℝ,
    (∀ i, IsFirstIntegralOn G (V i) U) ∧ IsFunctionallyIndependentOn V U

lemma isCompletelyIntegrableOn_def {n : ℕ}
    (G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (U : Set (EuclideanSpace ℝ (Fin n))) :
    IsCompletelyIntegrableOn G U =
      ∃ V : Fin n → EuclideanSpace ℝ (Fin n) → ℝ,
        (∀ i, IsFirstIntegralOn G (V i) U) ∧ IsFunctionallyIndependentOn V U := rfl

@[simp, grind =] lemma isCompletelyIntegrableOn_iff {n : ℕ}
    {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {U : Set (EuclideanSpace ℝ (Fin n))} :
    IsCompletelyIntegrableOn G U ↔
      ∃ V : Fin n → EuclideanSpace ℝ (Fin n) → ℝ,
        (∀ i, IsFirstIntegralOn G (V i) U) ∧ IsFunctionallyIndependentOn V U :=
  Iff.rfl

end GeneralDefinitions

/-! ### Open-image criterion and non-vacuity benchmarks -/

section Benchmarks

/-- If the joint map `x ↦ (V_1(x), ..., V_k(x))` sends `U` onto an open subset of `Fin k → ℝ`,
then `V` is functionally independent on `U`. -/
theorem isFunctionallyIndependentOn_of_isOpen_image {n k : ℕ}
    {V : Fin k → EuclideanSpace ℝ (Fin n) → ℝ} {U : Set (EuclideanSpace ℝ (Fin n))}
    (hopen : IsOpen ((fun x i ↦ V i x) '' U)) :
    IsFunctionallyIndependentOn V U := by
  rw [isFunctionallyIndependentOn_iff, isFunctionallyDependentOn_iff]
  rintro ⟨R, -, hW, hzero⟩
  obtain ⟨_, ⟨x, hx, rfl⟩, hRz⟩ := hW _ hopen (Set.mapsTo_image _ _)
  exact hRz (hzero x hx)

/-- Any pair `(f, a f + b)` of affinely related scalar functions is functionally dependent on every
nonempty subset `U` of `EuclideanSpace ℝ (Fin n)`. -/
theorem isFunctionallyDependentOn_pair_affine {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (a b : ℝ) {U : Set (EuclideanSpace ℝ (Fin n))} (hne : U.Nonempty) :
    IsFunctionallyDependentOn ![f, fun x ↦ a * f x + b] U := by
  rcases hne with ⟨x₀, hx₀⟩
  rw [isFunctionallyDependentOn_iff]
  refine ⟨fun z ↦ z 1 - (a * z 0 + b),
    (continuous_apply 1).sub ((continuous_const.mul (continuous_apply 0)).add continuous_const),
    fun W hW hmaps ↦ ?_, fun x _ ↦ ?_⟩
  · set z₀ : Fin 2 → ℝ := fun i ↦ (![f, fun y ↦ a * f y + b] : Fin 2 → _) i x₀
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hW z₀ (hmaps hx₀)
    refine ⟨![z₀ 0, z₀ 1 + ε / 2], hball ?_, ?_⟩
    · rw [Metric.mem_ball, dist_pi_lt_iff hε]
      intro i
      fin_cases i
      · simp [hε]
      · change dist (z₀ 1 + ε / 2) (z₀ 1) < ε
        rw [dist_eq_norm, add_sub_cancel_left, Real.norm_eq_abs, abs_of_pos (half_pos hε)]
        exact half_lt_self hε
    · have hz₀ : z₀ 1 = a * z₀ 0 + b := rfl
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hz₀]
      linarith
  · simp

/-- Any repeated pair `(f, f)` is functionally dependent on every nonempty subset `U` of
`EuclideanSpace ℝ (Fin n)`. -/
theorem isFunctionallyDependentOn_pair_self {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hne : U.Nonempty) :
    IsFunctionallyDependentOn ![f, f] U := by
  simpa using isFunctionallyDependentOn_pair_affine f 1 0 hne

/-- The identity map on `EuclideanSpace ℝ (Fin n)` is completely integrable on every nonempty open
subset `U`, witnessed by the `n` coordinate projections. -/
theorem isCompletelyIntegrableOn_id {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    (hopen : IsOpen U) (hne : U.Nonempty) :
    IsCompletelyIntegrableOn id U := by
  refine ⟨fun i x ↦ x i, fun i ↦ ?_, ?_⟩
  · rcases hne with ⟨x₀, hx₀⟩
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen x₀ hx₀
    refine ⟨hopen, ⟨x₀, hx₀⟩, ⟨x₀, hx₀, x₀ + EuclideanSpace.single i (ε / 2), hball ?_, ?_⟩,
      fun _ _ ↦ rfl⟩
    · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, PiLp.norm_single,
        Real.norm_eq_abs, abs_of_pos (half_pos hε)]
      exact half_lt_self hε
    · simp [PiLp.add_apply, ne_of_gt (half_pos hε)]
  · exact isFunctionallyIndependentOn_of_isOpen_image
      ((EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph.isOpenMap U hopen)

end Benchmarks

/-! ### Barbeau–Tanny invariant `V_1` and new invariant `V_2` -/

section FourthOrderFirstIntegrals

private lemma exists_coord_eq_max4 (p : EuclideanSpace ℝ (Fin 4)) :
    ∃ i : Fin 4, p i = max (max (max (p 0) (p 1)) (p 2)) (p 3) := by
  rcases max_choice (max (max (p 0) (p 1)) (p 2)) (p 3) with h012 | h3
  · rw [h012]
    rcases max_choice (max (p 0) (p 1)) (p 2) with h01 | h2
    · rw [h01]
      rcases max_choice (p 0) (p 1) with h0 | h1
      · exact ⟨0, h0.symm⟩
      · exact ⟨1, h1.symm⟩
    · exact ⟨2, h2.symm⟩
  · exact ⟨3, h3.symm⟩

private lemma maxDiff4V1_add_single_pos {p : EuclideanSpace ℝ (Fin 4)} {i : Fin 4} {δ : ℝ}
    (hM : p i = max (max (max (p 0) (p 1)) (p 2)) (p 3)) (hpi : 0 < p i) (hδ : 0 < δ) :
    maxDiff4V1 (p + EuclideanSpace.single i δ) = maxDiff4V1 p + δ := by
  set q := p + EuclideanSpace.single i δ
  have hM_pos : 0 ≤ max (max (max (p 0) (p 1)) (p 2)) (p 3) := hM ▸ hpi.le
  have hMp : max (max (max (max 0 (p 0)) (p 1)) (p 2)) (p 3) = p i := by
    have hle : max (max (max (max 0 (p 0)) (p 1)) (p 2)) (p 3) ≤ p i := by
      rw [hM]
      exact max_le (max_le (max_le (max_le hM_pos
        (le_max_of_le_left (le_max_of_le_left (le_max_left _ _))))
        (le_max_of_le_left (le_max_of_le_left (le_max_right _ _))))
        (le_max_of_le_left (le_max_right _ _))) (le_max_right _ _)
    have hge : p i ≤ max (max (max (max 0 (p 0)) (p 1)) (p 2)) (p 3) := by
      fin_cases i
      · exact le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_right _ _)))
      · exact le_max_of_le_left (le_max_of_le_left (le_max_right _ _))
      · exact le_max_of_le_left (le_max_right _ _)
      · exact le_max_right _ _
    exact le_antisymm hle hge
  have hqj_le : ∀ j : Fin 4, q j ≤ p i + δ := fun j ↦ by
    have hpj : p j ≤ p i := by
      rw [hM]
      fin_cases j
      · exact le_max_of_le_left (le_max_of_le_left (le_max_left _ _))
      · exact le_max_of_le_left (le_max_of_le_left (le_max_right _ _))
      · exact le_max_of_le_left (le_max_right _ _)
      · exact le_max_right _ _
    by_cases hji : j = i
    · subst hji; simp [q, PiLp.add_apply]
    · simp only [q, PiLp.add_apply, PiLp.single_apply, hji, ↓reduceIte, add_zero]
      linarith
  have hqi : q i = p i + δ := by simp [q, PiLp.add_apply]
  have hMq : max (max (max (max 0 (q 0)) (q 1)) (q 2)) (q 3) = p i + δ := by
    refine le_antisymm
      (max_le (max_le (max_le (max_le (by linarith) (hqj_le 0)) (hqj_le 1)) (hqj_le 2)) (hqj_le 3))
      (?_)
    rw [← hqi]
    fin_cases i
    · exact le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_right _ _)))
    · exact le_max_of_le_left (le_max_of_le_left (le_max_right _ _))
    · exact le_max_of_le_left (le_max_right _ _)
    · exact le_max_right _ _
  have hneg : ∀ j : Fin 4, max 0 (-q j) = max 0 (-p j) := fun j ↦ by
    by_cases hji : j = i
    · subst hji
      rw [hqi, max_eq_left (by linarith), max_eq_left (by linarith)]
    · simp [q, PiLp.add_apply, hji]
  rw [maxDiff4V1_def, maxDiff4V1_def, hMq, hMp, hneg 0, hneg 1, hneg 2, hneg 3]
  ring

/-- The Barbeau–Tanny invariant `maxDiff4V1` is a first integral of `maxDiff4Homeomorph` on every
nonempty open subset `U` of `EuclideanSpace ℝ (Fin 4)`. -/
theorem isFirstIntegralOn_maxDiff4V1 {U : Set (EuclideanSpace ℝ (Fin 4))}
    (hopen : IsOpen U) (hne : U.Nonempty) :
    IsFirstIntegralOn maxDiff4Homeomorph maxDiff4V1 U := by
  refine ⟨hopen, hne, ?_, fun x _ ↦ maxDiff4V1_map x⟩
  rcases hne with ⟨p, hp⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen p hp
  have hδ : 0 < ε / 2 := half_pos hε
  rcases le_or_gt (p 0) 0 with hp0 | hp0
  · set q := p + EuclideanSpace.single 0 (-(ε / 2))
    have hqU : q ∈ U := hball (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, PiLp.norm_single,
        Real.norm_eq_abs, abs_neg, abs_of_pos hδ]
      exact half_lt_self hε)
    refine ⟨p, hp, q, hqU, ?_⟩
    have hq0 : q 0 = p 0 - ε / 2 := by
      simp [q, PiLp.add_apply, sub_eq_add_neg]
    have hq1 : q 1 = p 1 := by simp [q, PiLp.add_apply]
    have hq2 : q 2 = p 2 := by simp [q, PiLp.add_apply]
    have hq3 : q 3 = p 3 := by simp [q, PiLp.add_apply]
    have hv : maxDiff4V1 q = maxDiff4V1 p + ε / 2 := by
      rw [maxDiff4V1_def, maxDiff4V1_def, hq0, hq1, hq2, hq3,
        max_eq_left (by linarith : p 0 - ε / 2 ≤ 0), max_eq_left hp0,
        max_eq_right (by linarith : 0 ≤ -(p 0 - ε / 2)),
        max_eq_right (neg_nonneg.mpr hp0)]
      ring
    linarith
  · obtain ⟨i, hi⟩ := exists_coord_eq_max4 p
    have hpi : 0 < p i := lt_of_lt_of_le hp0 (by
      rw [hi]; exact le_max_of_le_left (le_max_of_le_left (le_max_left _ _)))
    set q := p + EuclideanSpace.single i (ε / 2)
    have hqU : q ∈ U := hball (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, PiLp.norm_single,
        Real.norm_eq_abs, abs_of_pos hδ]
      exact half_lt_self hε)
    refine ⟨p, hp, q, hqU, ?_⟩
    have hv := maxDiff4V1_add_single_pos hi hpi hδ
    linarith

/-- Global first-integral property of the Barbeau–Tanny invariant `maxDiff4V1` for
`maxDiff4Homeomorph`. -/
theorem isFirstIntegral_maxDiff4V1 : IsFirstIntegral maxDiff4Homeomorph maxDiff4V1 :=
  isFirstIntegralOn_maxDiff4V1 isOpen_univ Set.univ_nonempty

/-- Second piecewise-linear first integral
`V_2(x, y, z, w) = max(0, x, y, z, w, x + w) + max(0, x, y) + max(0, y, z) + max(0, z, w)`
`- x - y - z - w` of `maxDiff4Homeomorph` on `EuclideanSpace ℝ (Fin 4)`. -/
def maxDiff4V2 (p : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  max (max (max (max (max 0 (p 0)) (p 1)) (p 2)) (p 3)) (p 0 + p 3) +
    max (max 0 (p 0)) (p 1) + max (max 0 (p 1)) (p 2) + max (max 0 (p 2)) (p 3) -
    p 0 - p 1 - p 2 - p 3

lemma maxDiff4V2_def (p : EuclideanSpace ℝ (Fin 4)) :
    maxDiff4V2 p =
      max (max (max (max (max 0 (p 0)) (p 1)) (p 2)) (p 3)) (p 0 + p 3) +
        max (max 0 (p 0)) (p 1) + max (max 0 (p 1)) (p 2) + max (max 0 (p 2)) (p 3) -
        p 0 - p 1 - p 2 - p 3 := rfl

/-- Continuity of the second first integral `maxDiff4V2` on `EuclideanSpace ℝ (Fin 4)`. -/
theorem continuous_maxDiff4V2 : Continuous maxDiff4V2 := by
  have c := PiLp.continuous_apply 2 (fun _ : Fin 4 ↦ ℝ)
  exact (((((((((continuous_const.max (c 0)).max (c 1)).max (c 2)).max (c 3)).max
    ((c 0).add (c 3))).add ((continuous_const.max (c 0)).max (c 1))).add
    ((continuous_const.max (c 1)).max (c 2))).add
    ((continuous_const.max (c 2)).max (c 3))).sub (c 0)).sub (c 1) |>.sub (c 2) |>.sub (c 3)

/-- Exact one-step invariance of `maxDiff4V2` under `maxDiff4Homeomorph`. -/
@[simp] theorem maxDiff4V2_map (p : EuclideanSpace ℝ (Fin 4)) :
    maxDiff4V2 (maxDiff4Homeomorph p) = maxDiff4V2 p := by
  rw [maxDiff4V2_def, maxDiff4V2_def]
  simp only [maxDiff4Homeomorph_apply_zero, maxDiff4Homeomorph_apply_one,
    maxDiff4Homeomorph_apply_two, maxDiff4Homeomorph_apply_three]
  set M := max (max (max 0 (p 1)) (p 2)) (p 3)
  rw [show max (max (max (p 3) (p 2)) (p 1)) 0 = M by dsimp [M]; ac_rfl,
    show max (max (max (max 0 (p 0)) (p 1)) (p 2)) (p 3) = max M (p 0) by dsimp [M]; ac_rfl]
  have h₁ : max (max M (M - p 0)) (p 1 + (M - p 0)) + p 0 = M + max (max 0 (p 0)) (p 1) := by
    rw [← max_add_add_right, ← max_add_add_right, sub_add_cancel,
      show p 1 + (M - p 0) + p 0 = M + p 1 by ring, add_max, add_max, add_zero]
    ac_rfl
  have h₂ : max (max 0 (p 3)) (M - p 0) + p 0 = max (max M (p 0)) (p 0 + p 3) := by
    rw [← max_add_add_right, ← max_add_add_right, zero_add, sub_add_cancel, add_comm (p 3) (p 0)]
    ac_rfl
  linarith

/-- Invariance of `maxDiff4V2` under the inverse map `maxDiff4Homeomorph.symm`. -/
@[simp] theorem maxDiff4V2_symm (p : EuclideanSpace ℝ (Fin 4)) :
    maxDiff4V2 (maxDiff4Homeomorph.symm p) = maxDiff4V2 p := by
  rw [← maxDiff4V2_map (maxDiff4Homeomorph.symm p), Homeomorph.apply_symm_apply]

/-- Invariance of `maxDiff4V2` under forward iterates `maxDiff4Homeomorph^[n]`. -/
@[simp] theorem maxDiff4V2_iterate (p : EuclideanSpace ℝ (Fin 4)) (n : ℕ) :
    maxDiff4V2 (maxDiff4Homeomorph^[n] p) = maxDiff4V2 p := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', maxDiff4V2_map, ih]

/-- Invariance of `maxDiff4V2` under bilateral integer powers `maxDiff4Homeomorph.toEquiv ^ n`. -/
@[simp] theorem maxDiff4V2_zpow (p : EuclideanSpace ℝ (Fin 4)) (n : ℤ) :
    maxDiff4V2 ((maxDiff4Homeomorph.toEquiv ^ n) p) = maxDiff4V2 p := by
  induction n using Int.induction_on with
  | zero => rfl
  | succ k ih =>
    rw [show (maxDiff4Homeomorph.toEquiv ^ ((k : ℤ) + 1)) p =
      maxDiff4Homeomorph ((maxDiff4Homeomorph.toEquiv ^ (k : ℤ)) p) by
      rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply]; rfl, maxDiff4V2_map, ih]
  | pred k ih =>
    rw [show (maxDiff4Homeomorph.toEquiv ^ (-(k : ℤ) - 1)) p =
      maxDiff4Homeomorph.symm ((maxDiff4Homeomorph.toEquiv ^ (-(k : ℤ))) p) by
      rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply]; rfl,
      maxDiff4V2_symm, ih]

/-- Shift-equivalent initial vectors have identical `maxDiff4V2` invariant values. -/
theorem MaxDiff4Equiv.maxDiff4V2_eq {p q : EuclideanSpace ℝ (Fin 4)} (h : MaxDiff4Equiv p q) :
    maxDiff4V2 p = maxDiff4V2 q := by
  rcases maxDiff4Equiv_iff_exists_zpow_eq.mp h with ⟨k, rfl⟩
  exact (maxDiff4V2_zpow p k).symm

/-- On non-negative tuples satisfying the Case `C_4` ordering `p 0 ≥ p 3 ≥ p 1 ≥ p 2 ≥ 0`, the
invariant `maxDiff4V2 p` simplifies to `p 0 + p 3 - p 2`. -/
theorem maxDiff4V2_eq_of_c4 {p : EuclideanSpace ℝ (Fin 4)}
    (h03 : p 0 ≥ p 3) (h31 : p 3 ≥ p 1) (h12 : p 1 ≥ p 2) (h20 : p 2 ≥ 0) :
    maxDiff4V2 p = p 0 + p 3 - p 2 := by
  have h10 : 0 ≤ p 1 := h20.trans h12
  have h30 : 0 ≤ p 3 := h10.trans h31
  have h00 : 0 ≤ p 0 := h30.trans h03
  have h01 : p 1 ≤ p 0 := h31.trans h03
  have h02 : p 2 ≤ p 0 := h12.trans h01
  have h23 : p 2 ≤ p 3 := h12.trans h31
  rw [maxDiff4V2_def, max_eq_right h00, max_eq_left h01, max_eq_left h02, max_eq_left h03,
    max_eq_right (le_add_of_nonneg_right h30), max_eq_right h10, max_eq_left h12,
    max_eq_right h20, max_eq_right h23]
  ring

/-- The strict Case `C_4` open cone `{p | p 0 > p 3 ∧ p 3 > p 1 ∧ p 1 > p 2 ∧ p 2 > 0}` in
`EuclideanSpace ℝ (Fin 4)`. -/
def strictCaseC4Open : Set (EuclideanSpace ℝ (Fin 4)) :=
  {p | p 0 > p 3 ∧ p 3 > p 1 ∧ p 1 > p 2 ∧ p 2 > 0}

lemma strictCaseC4Open_def :
    strictCaseC4Open = {p | p 0 > p 3 ∧ p 3 > p 1 ∧ p 1 > p 2 ∧ p 2 > 0} := rfl

@[simp, grind =] lemma mem_strictCaseC4Open_iff {p : EuclideanSpace ℝ (Fin 4)} :
    p ∈ strictCaseC4Open ↔ p 0 > p 3 ∧ p 3 > p 1 ∧ p 1 > p 2 ∧ p 2 > 0 :=
  Iff.rfl

/-- Openness of `strictCaseC4Open` in `EuclideanSpace ℝ (Fin 4)`. -/
theorem isOpen_strictCaseC4Open : IsOpen strictCaseC4Open := by
  have c := PiLp.continuous_apply 2 (fun _ : Fin 4 ↦ ℝ)
  exact (isOpen_lt (c 3) (c 0)).inter ((isOpen_lt (c 1) (c 3)).inter
    ((isOpen_lt (c 2) (c 1)).inter (isOpen_lt continuous_const (c 2))))

/-- Nonemptiness of `strictCaseC4Open`, witnessed by `!₂[4, 2, 1, 3]`. -/
theorem strictCaseC4Open_nonempty : strictCaseC4Open.Nonempty :=
  ⟨!₂[(4 : ℝ), 2, 1, 3], by
    rw [mem_strictCaseC4Open_iff]
    change (4 : ℝ) > 3 ∧ (3 : ℝ) > 2 ∧ (2 : ℝ) > 1 ∧ (1 : ℝ) > 0
    norm_num⟩

/-- On `strictCaseC4Open`, the Barbeau–Tanny invariant `maxDiff4V1 p` simplifies to `p 0`. -/
theorem maxDiff4V1_eq_on_strictCaseC4Open {p : EuclideanSpace ℝ (Fin 4)}
    (hp : p ∈ strictCaseC4Open) : maxDiff4V1 p = p 0 := by
  rcases mem_strictCaseC4Open_iff.mp hp with ⟨h03, h31, h12, h20⟩
  exact maxDiff4V1_eq_first_of_nonneg (by linarith) (by linarith) h03.le
    (by linarith) h20.le (by linarith)

/-- On `strictCaseC4Open`, the second invariant `maxDiff4V2 p` simplifies to `p 0 + p 3 - p 2`. -/
theorem maxDiff4V2_eq_on_strictCaseC4Open {p : EuclideanSpace ℝ (Fin 4)}
    (hp : p ∈ strictCaseC4Open) : maxDiff4V2 p = p 0 + p 3 - p 2 := by
  rcases mem_strictCaseC4Open_iff.mp hp with ⟨h03, h31, h12, h20⟩
  exact maxDiff4V2_eq_of_c4 h03.le h31.le h12.le h20.le

/-- Exact image of `strictCaseC4Open` under the joint invariant map `x ↦ ![V_1(x), V_2(x)]`,
equal to the open planar sector `{z : Fin 2 → ℝ | 0 < z 0 ∧ z 0 < z 1 ∧ z 1 < 2 * z 0}`. -/
theorem image_V1_V2_strictCaseC4Open :
    (fun x ↦ ![maxDiff4V1 x, maxDiff4V2 x]) '' strictCaseC4Open =
      {z : Fin 2 → ℝ | 0 < z 0 ∧ z 0 < z 1 ∧ z 1 < 2 * z 0} := by
  ext z
  constructor
  · rintro ⟨p, hp, rfl⟩
    rcases mem_strictCaseC4Open_iff.mp hp with ⟨h03, h31, h12, h20⟩
    have hv1 : maxDiff4V1 p = p 0 := maxDiff4V1_eq_on_strictCaseC4Open hp
    have hv2 : maxDiff4V2 p = p 0 + p 3 - p 2 := maxDiff4V2_eq_on_strictCaseC4Open hp
    simp only [Set.mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one, hv1, hv2]
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨hz0, hz01, hz10⟩
    set u := z 0
    set v := z 1
    set d := v - u
    set p : EuclideanSpace ℝ (Fin 4) :=
      !₂[u, (u + d) / 4, (u - d) / 4, (u + 3 * d) / 4]
    have hp0 : p 0 = u := rfl
    have hp1 : p 1 = (u + d) / 4 := rfl
    have hp2 : p 2 = (u - d) / 4 := rfl
    have hp3 : p 3 = (u + 3 * d) / 4 := rfl
    have hp : p ∈ strictCaseC4Open := by
      rw [mem_strictCaseC4Open_iff, hp0, hp1, hp2, hp3]
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    refine ⟨p, hp, ?_⟩
    have hv1 : maxDiff4V1 p = u := by
      rw [maxDiff4V1_eq_on_strictCaseC4Open hp, hp0]
    have hv2 : maxDiff4V2 p = v := by
      rw [maxDiff4V2_eq_on_strictCaseC4Open hp, hp0, hp2, hp3]
      dsimp only [d]
      ring
    ext i
    fin_cases i
    · simp [hv1, u]
    · simp [hv2, v]

/-- Openness of the joint image `(fun x ↦ ![maxDiff4V1 x, maxDiff4V2 x]) '' strictCaseC4Open` in
`Fin 2 → ℝ`. -/
theorem isOpen_image_V1_V2_strictCaseC4Open :
    IsOpen ((fun x ↦ ![maxDiff4V1 x, maxDiff4V2 x]) '' strictCaseC4Open) := by
  rw [image_V1_V2_strictCaseC4Open]
  exact (isOpen_lt continuous_const (continuous_apply 0)).inter
    ((isOpen_lt (continuous_apply 0) (continuous_apply 1)).inter
      (isOpen_lt (continuous_apply 1) (continuous_const.mul (continuous_apply 0))))

/-- `maxDiff4V1` is a first integral of `maxDiff4Homeomorph` on `strictCaseC4Open`. -/
theorem isFirstIntegralOn_maxDiff4V1_strictCaseC4Open :
    IsFirstIntegralOn maxDiff4Homeomorph maxDiff4V1 strictCaseC4Open :=
  isFirstIntegralOn_maxDiff4V1 isOpen_strictCaseC4Open strictCaseC4Open_nonempty

/-- `maxDiff4V2` is a first integral of `maxDiff4Homeomorph` on `strictCaseC4Open`. -/
theorem isFirstIntegralOn_maxDiff4V2_strictCaseC4Open :
    IsFirstIntegralOn maxDiff4Homeomorph maxDiff4V2 strictCaseC4Open := by
  refine ⟨isOpen_strictCaseC4Open, strictCaseC4Open_nonempty, ?_, fun x _ ↦ maxDiff4V2_map x⟩
  refine ⟨!₂[(4 : ℝ), 2, 1, 3], ?_, !₂[(5 : ℝ), 2, 1, 3], ?_, ?_⟩
  · rw [mem_strictCaseC4Open_iff]
    change (4 : ℝ) > 3 ∧ (3 : ℝ) > 2 ∧ (2 : ℝ) > 1 ∧ (1 : ℝ) > 0
    norm_num
  · rw [mem_strictCaseC4Open_iff]
    change (5 : ℝ) > 3 ∧ (3 : ℝ) > 2 ∧ (2 : ℝ) > 1 ∧ (1 : ℝ) > 0
    norm_num
  · rw [maxDiff4V2_eq_of_c4 (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      maxDiff4V2_eq_of_c4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num

/-- `maxDiff4V2` is a global first integral of `maxDiff4Homeomorph` on
`EuclideanSpace ℝ (Fin 4)`. -/
theorem isFirstIntegral_maxDiff4V2 : IsFirstIntegral maxDiff4Homeomorph maxDiff4V2 := by
  rcases isFirstIntegralOn_maxDiff4V2_strictCaseC4Open with ⟨_, _, ⟨x, _, y, _, hne⟩, _⟩
  exact isFirstIntegral_iff_exists_ne.mpr ⟨⟨x, y, hne⟩, maxDiff4V2_map⟩

/-- The invariants `maxDiff4V1` and `maxDiff4V2` are functionally independent on
`strictCaseC4Open`. -/
theorem isFunctionallyIndependentOn_V1_V2_strictCaseC4Open :
    IsFunctionallyIndependentOn ![maxDiff4V1, maxDiff4V2] strictCaseC4Open := by
  apply isFunctionallyIndependentOn_of_isOpen_image
  have heq : (fun (x : EuclideanSpace ℝ (Fin 4)) (i : Fin 2) ↦
      (![maxDiff4V1, maxDiff4V2] : Fin 2 → _) i x) = fun x ↦ ![maxDiff4V1 x, maxDiff4V2 x] := by
    ext x i; fin_cases i <;> rfl
  rw [heq]
  exact isOpen_image_V1_V2_strictCaseC4Open

/-- Any function `R : (Fin 2 → ℝ) → ℝ` (not assumed continuous) that vanishes on the joint image
`(fun p ↦ ![maxDiff4V1 p, maxDiff4V2 p]) '' strictCaseC4Open` must vanish identically on a nonempty
open subset of `Fin 2 → ℝ` containing that image. -/
theorem eq_zero_on_open_of_relation_V1_V2_strictCaseC4Open (R : (Fin 2 → ℝ) → ℝ)
    (hzero : ∀ p ∈ strictCaseC4Open, R ![maxDiff4V1 p, maxDiff4V2 p] = 0) :
    ∃ W : Set (Fin 2 → ℝ), IsOpen W ∧ W.Nonempty ∧
      Set.MapsTo (fun p ↦ ![maxDiff4V1 p, maxDiff4V2 p]) strictCaseC4Open W ∧
      ∀ z ∈ W, R z = 0 :=
  ⟨(fun p ↦ ![maxDiff4V1 p, maxDiff4V2 p]) '' strictCaseC4Open,
    isOpen_image_V1_V2_strictCaseC4Open,
    strictCaseC4Open_nonempty.image _,
    Set.mapsTo_image _ _,
    by rintro _ ⟨p, hp, rfl⟩; exact hzero p hp⟩

/-- Arbitrary (not-necessarily-continuous) relation non-existence on `strictCaseC4Open`: no
function `R : (Fin 2 → ℝ) → ℝ` vanishes on `(fun p ↦ ![maxDiff4V1 p, maxDiff4V2 p])` over
`strictCaseC4Open` while remaining not identically zero on every nonempty open subset of
`Fin 2 → ℝ`. -/
theorem not_exists_relation_V1_V2_strictCaseC4Open :
    ¬ ∃ R : (Fin 2 → ℝ) → ℝ,
      (∀ W : Set (Fin 2 → ℝ), IsOpen W → W.Nonempty → ∃ z ∈ W, R z ≠ 0) ∧
      ∀ p ∈ strictCaseC4Open, R ![maxDiff4V1 p, maxDiff4V2 p] = 0 := by
  rintro ⟨R, hne, hzero⟩
  obtain ⟨W, hW_open, hW_ne, -, hW_zero⟩ :=
    eq_zero_on_open_of_relation_V1_V2_strictCaseC4Open R hzero
  obtain ⟨z, hzW, hRz⟩ := hne W hW_open hW_ne
  exact hRz (hW_zero z hzW)

/-- Neighborhood form of arbitrary-relation independence: no function `R : (Fin 2 → ℝ) → ℝ` (even
discontinuous) vanishes on the joint image of `strictCaseC4Open` under `![maxDiff4V1, maxDiff4V2]`
while remaining not identically zero on every open set containing that image. -/
theorem not_exists_relation_on_nhds_V1_V2_strictCaseC4Open :
    ¬ ∃ R : (Fin 2 → ℝ) → ℝ,
      (∀ W : Set (Fin 2 → ℝ), IsOpen W →
        Set.MapsTo (fun p ↦ ![maxDiff4V1 p, maxDiff4V2 p]) strictCaseC4Open W →
        ∃ z ∈ W, R z ≠ 0) ∧
      ∀ p ∈ strictCaseC4Open, R ![maxDiff4V1 p, maxDiff4V2 p] = 0 := by
  rintro ⟨R, hne, hzero⟩
  obtain ⟨W, hW_open, -, hmaps, hW_zero⟩ :=
    eq_zero_on_open_of_relation_V1_V2_strictCaseC4Open R hzero
  obtain ⟨z, hzW, hRz⟩ := hne W hW_open hmaps
  exact hRz (hW_zero z hzW)

private noncomputable def strictCaseC4V1Linear : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ :=
  EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)

private noncomputable def strictCaseC4V2Linear : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ :=
  EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4) + EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4) -
    EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)

private lemma maxDiff4V1_eq_linear_on_strictCaseC4Open {p : EuclideanSpace ℝ (Fin 4)}
    (hp : p ∈ strictCaseC4Open) : maxDiff4V1 p = strictCaseC4V1Linear p :=
  maxDiff4V1_eq_on_strictCaseC4Open hp

private lemma maxDiff4V2_eq_linear_on_strictCaseC4Open {p : EuclideanSpace ℝ (Fin 4)}
    (hp : p ∈ strictCaseC4Open) : maxDiff4V2 p = strictCaseC4V2Linear p :=
  maxDiff4V2_eq_on_strictCaseC4Open hp

/-- `maxDiff4V1` is analytic (`ContDiffOn ℝ ⊤`) on the open cone `strictCaseC4Open`, where it
coincides with the first coordinate projection. -/
theorem contDiffOn_maxDiff4V1_strictCaseC4Open :
    ContDiffOn ℝ ⊤ maxDiff4V1 strictCaseC4Open :=
  strictCaseC4V1Linear.contDiff.contDiffOn.congr fun _ hp ↦
    maxDiff4V1_eq_linear_on_strictCaseC4Open hp

/-- `maxDiff4V2` is analytic (`ContDiffOn ℝ ⊤`) on the open cone `strictCaseC4Open`, where it
coincides with the continuous linear functional `p ↦ p 0 + p 3 - p 2`. -/
theorem contDiffOn_maxDiff4V2_strictCaseC4Open :
    ContDiffOn ℝ ⊤ maxDiff4V2 strictCaseC4Open :=
  strictCaseC4V2Linear.contDiff.contDiffOn.congr fun _ hp ↦
    maxDiff4V2_eq_linear_on_strictCaseC4Open hp

/-- Explicit Fréchet derivative of `maxDiff4V1` at every point `p ∈ strictCaseC4Open`. -/
theorem hasFDerivAt_maxDiff4V1_of_mem_strictCaseC4Open {p : EuclideanSpace ℝ (Fin 4)}
    (hp : p ∈ strictCaseC4Open) :
    HasFDerivAt maxDiff4V1 (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)) p := by
  refine strictCaseC4V1Linear.hasFDerivAt.congr_of_eventuallyEq ?_
  exact Filter.eventuallyEq_iff_exists_mem.mpr
    ⟨strictCaseC4Open, isOpen_strictCaseC4Open.mem_nhds hp,
      fun _ hq ↦ maxDiff4V1_eq_linear_on_strictCaseC4Open hq⟩

/-- Explicit Fréchet derivative of `maxDiff4V2` at every point `p ∈ strictCaseC4Open`. -/
theorem hasFDerivAt_maxDiff4V2_of_mem_strictCaseC4Open {p : EuclideanSpace ℝ (Fin 4)}
    (hp : p ∈ strictCaseC4Open) :
    HasFDerivAt maxDiff4V2
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4) + EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4) -
        EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)) p := by
  refine strictCaseC4V2Linear.hasFDerivAt.congr_of_eventuallyEq ?_
  exact Filter.eventuallyEq_iff_exists_mem.mpr
    ⟨strictCaseC4Open, isOpen_strictCaseC4Open.mem_nhds hp,
      fun _ hq ↦ maxDiff4V2_eq_linear_on_strictCaseC4Open hq⟩

/-- Value of `fderiv ℝ maxDiff4V1 p` for every `p ∈ strictCaseC4Open`. -/
theorem fderiv_maxDiff4V1_of_mem_strictCaseC4Open {p : EuclideanSpace ℝ (Fin 4)}
    (hp : p ∈ strictCaseC4Open) :
    fderiv ℝ maxDiff4V1 p = EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4) :=
  (hasFDerivAt_maxDiff4V1_of_mem_strictCaseC4Open hp).fderiv

/-- Value of `fderiv ℝ maxDiff4V2 p` for every `p ∈ strictCaseC4Open`. -/
theorem fderiv_maxDiff4V2_of_mem_strictCaseC4Open {p : EuclideanSpace ℝ (Fin 4)}
    (hp : p ∈ strictCaseC4Open) :
    fderiv ℝ maxDiff4V2 p =
      EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4) + EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4) -
        EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4) :=
  (hasFDerivAt_maxDiff4V2_of_mem_strictCaseC4Open hp).fderiv

/-- The differentials `fderiv ℝ maxDiff4V1 p` and `fderiv ℝ maxDiff4V2 p` are linearly independent
over `ℝ` at every point `p ∈ strictCaseC4Open` (Jacobian rank `2`). -/
theorem linearIndependent_fderiv_V1_V2_of_mem_strictCaseC4Open {p : EuclideanSpace ℝ (Fin 4)}
    (hp : p ∈ strictCaseC4Open) :
    LinearIndependent ℝ (fun j : Fin 2 ↦ fderiv ℝ (![maxDiff4V1, maxDiff4V2] j) p) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hsum : c 0 • fderiv ℝ maxDiff4V1 p + c 1 • fderiv ℝ maxDiff4V2 p = 0 := by
    simpa [Fin.sum_univ_two] using hc
  have h1 : c 1 = 0 := by
    have hev := congrArg (fun L : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ ↦
      L (EuclideanSpace.single (3 : Fin 4) (1 : ℝ))) hsum
    simp only [fderiv_maxDiff4V1_of_mem_strictCaseC4Open hp,
      fderiv_maxDiff4V2_of_mem_strictCaseC4Open hp, add_apply, sub_apply, smul_apply, zero_apply,
      smul_eq_mul, PiLp.proj_apply, PiLp.single_apply] at hev
    norm_num at hev
    exact hev
  have h0 : c 0 = 0 := by
    have hev := congrArg (fun L : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ ↦
      L (EuclideanSpace.single (0 : Fin 4) (1 : ℝ))) hsum
    simp only [fderiv_maxDiff4V1_of_mem_strictCaseC4Open hp,
      fderiv_maxDiff4V2_of_mem_strictCaseC4Open hp, add_apply, sub_apply, smul_apply, zero_apply,
      smul_eq_mul, PiLp.proj_apply, PiLp.single_apply, h1] at hev
    norm_num at hev
    exact hev
  intro i
  fin_cases i
  · exact h0
  · exact h1

/-- Canonical differential functional independence of `![maxDiff4V1, maxDiff4V2]` on
`strictCaseC4Open` in the sense of `Dynamics.IsFunctionallyIndependentOn`. -/
theorem dynamics_isFunctionallyIndependentOn_V1_V2_strictCaseC4Open :
    Dynamics.IsFunctionallyIndependentOn ![maxDiff4V1, maxDiff4V2] strictCaseC4Open :=
  ⟨strictCaseC4Open, Dynamics.isFullMeasureOpenOn_self isOpen_strictCaseC4Open,
    fun _ hp ↦ linearIndependent_fderiv_V1_V2_of_mem_strictCaseC4Open hp⟩

/-- Existence of a nonempty open subset `U` of `EuclideanSpace ℝ (Fin 4)` on which `maxDiff4V1`
and `maxDiff4V2` are functionally independent first integrals of `maxDiff4Homeomorph`. -/
theorem exists_open_nonempty_isFunctionallyIndependentOn_V1_V2 :
    ∃ U : Set (EuclideanSpace ℝ (Fin 4)),
      IsOpen U ∧ U.Nonempty ∧
        IsFirstIntegralOn maxDiff4Homeomorph maxDiff4V1 U ∧
        IsFirstIntegralOn maxDiff4Homeomorph maxDiff4V2 U ∧
        IsFunctionallyIndependentOn ![maxDiff4V1, maxDiff4V2] U :=
  ⟨strictCaseC4Open, isOpen_strictCaseC4Open, strictCaseC4Open_nonempty,
    isFirstIntegralOn_maxDiff4V1_strictCaseC4Open,
    isFirstIntegralOn_maxDiff4V2_strictCaseC4Open,
    isFunctionallyIndependentOn_V1_V2_strictCaseC4Open⟩

end FourthOrderFirstIntegrals

end Papers.arxiv_2306_12061
