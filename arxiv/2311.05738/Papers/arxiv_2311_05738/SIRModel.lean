module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandra Smirnova, Xiaojing Ye, "On
   Optimal Control at the Onset of a New Viral Outbreak", arXiv:2311.05738,
   https://arxiv.org/abs/2311.05738. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Caratheodory
public import PaperLib.Analysis.ODE.Compartmental
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Controlled SIR Epidemic Dynamics, Simplex Well-Posedness, and Objective Functionals

This module formalizes the controlled SIR (Susceptible–Infectious–Removed) compartmental model,
probability-simplex invariance, Carathéodory and classical global well-posedness,
reproduction-number containment, and cumulative-incidence and cumulative-prevalence optimal control
objectives from Alexandra Smirnova and Xiaojing Ye, *On Optimal Control at the Onset of a New
Viral Outbreak* (`arXiv:2311.05738`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2311_05738.sirVec`, `Papers.arxiv_2311_05738.probSimplex`,
  `Papers.arxiv_2311_05738.euclideanThree_ext_iff`,
  `Papers.arxiv_2311_05738.inner_euclideanThree`: three-compartment state carrier in
  `EuclideanSpace ℝ (Fin 3)` and probability simplex `Δ²`, identified with
  `ODE.massSimplex (Fin 3) 1`.
* `Papers.arxiv_2311_05738.unnormalizedSIRField`, `Papers.arxiv_2311_05738.sirField`,
  `Papers.arxiv_2311_05738.sirControlDeriv`, `Papers.arxiv_2311_05738.sirStateJacobian`,
  `Papers.arxiv_2311_05738.sirJointFDeriv`: population-scale and normalized controlled SIR
  dynamics, `C^∞` smoothness, Fréchet derivatives, Hilbert-space adjoint `(∂_x f(x, u))* p`, and
  control pairing `⟪p, ∂_u f(x, u)⟫`.
* `Papers.arxiv_2311_05738.IsAdmissibleControl`,
  `Papers.arxiv_2311_05738.IsClassicalAdmissibleControl`,
  `Papers.arxiv_2311_05738.IsClassicalSIRSolution`,
  `Papers.arxiv_2311_05738.IsCaratheodorySIRSolution`,
  `Papers.arxiv_2311_05738.IsHalfLineSIRSolution`: admissible controls, SIR solution notions,
  exponential/integral representation formulas, forward invariance of `Δ²`, and global `[0, T]` and
  `[0, ∞)` existence and uniqueness (`sirTraj`, `sirHalfLineTraj`).
* `Papers.arxiv_2311_05738.basicReprodNum`,
  `Papers.arxiv_2311_05738.antitoneOn_infectious_of_reprod_lt_one`,
  `Papers.arxiv_2311_05738.sirObjectiveRunning`, `Papers.arxiv_2311_05738.sirObjective`,
  `Papers.arxiv_2311_05738.sirPrevalenceObjectiveRunning`,
  `Papers.arxiv_2311_05738.sirPrevalenceObjective`,
  `Papers.arxiv_2311_05738.exists_quadratic_control_gt_one_strictly_better`: reproduction
  containment, Bolza objective identities, and super-unit quadratic-cost phenomenon (`u > 1`,
  `S' > 0`, `J < 0`).

## Source correspondence

* Source file: `control_revised.tex` (`arXiv:2311.05738`).
* Eq. (2.1) (lines 95–99) and Eq. (2.2) (, lines 102–106): `unnormalizedSIRField`,
  `sirField`, `unnormalizedSIRField_eq_smul_sirField`, `hasDerivWithinAt_unnormalizedSIRField_iff`.
* Control set `𝒰` (line 109): `IsAdmissibleControl`, `IsClassicalAdmissibleControl`.
* Lemma 2.1 and Eqs. (2.3)–(2.5) (, , ,
  lines 113–122): `susceptible_eq_mul_exp_neg_integral`, `infectious_eq_mul_exp_integral`,
  `recovered_eq_add_integral`, `mem_probSimplex_of_isCaratheodorySIRSolution`,
  `mem_probSimplex_of_isHalfLineSIRSolution`, `sirTraj`, `sirHalfLineTraj`.
* Eq. (2.6) (, lines 125–129): `basicReprodNum`, `sirField_infectious_eq_reprod`,
  `antitoneOn_infectious_of_reprod_lt_one`.
* Eq. (2.7) (, lines 133–138) and quadratic discussion (lines 141–143, 434):
  `sirObjectiveRunning_eq_sirObjective`, `exists_quadratic_control_gt_one_strictly_better`.
* Eq. (3.10) (, lines 215–217):
  `sirPrevalenceObjectiveRunning_eq_sirPrevalenceObjective`.

## Formalization Notes

None.
-/

public section

open Filter Function intervalIntegral MeasureTheory Metric Real Set
open scoped ContDiff NNReal Topology

namespace Papers.arxiv_2311_05738

private noncomputable def coordCLM (i : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
  EuclideanSpace.proj (𝕜 := ℝ) i

/-! ### Three-compartment Euclidean state carrier and probability simplex -/

section CarrierAndSimplex

/-- Three-compartment state vector `[S, I, R]ᵀ` in `EuclideanSpace ℝ (Fin 3)`. -/
@[expose] noncomputable def sirVec (S I R : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![S, I, R]

theorem sirVec_def (S I R : ℝ) : sirVec S I R = WithLp.toLp 2 ![S, I, R] := rfl
@[simp, grind =] theorem sirVec_apply_zero (S I R : ℝ) : sirVec S I R 0 = S := rfl
@[simp, grind =] theorem sirVec_apply_one (S I R : ℝ) : sirVec S I R 1 = I := rfl
@[simp, grind =] theorem sirVec_apply_two (S I R : ℝ) : sirVec S I R 2 = R := rfl

@[simp] theorem sirVec_eta (x : EuclideanSpace ℝ (Fin 3)) : sirVec (x 0) (x 1) (x 2) = x := by
  ext i; fin_cases i <;> rfl

/-- Coordinatewise equality characterization in `EuclideanSpace ℝ (Fin 3)`. -/
theorem euclideanThree_ext_iff {x y : EuclideanSpace ℝ (Fin 3)} :
    x = y ↔ x 0 = y 0 ∧ x 1 = y 1 ∧ x 2 = y 2 :=
  ⟨fun h ↦ by subst h; exact ⟨rfl, rfl, rfl⟩,
    fun ⟨h0, h1, h2⟩ ↦ by rw [← sirVec_eta x, ← sirVec_eta y, h0, h1, h2]⟩

@[simp, grind =] theorem sirVec_eq_iff {S₁ I₁ R₁ S₂ I₂ R₂ : ℝ} :
    sirVec S₁ I₁ R₁ = sirVec S₂ I₂ R₂ ↔ S₁ = S₂ ∧ I₁ = I₂ ∧ R₁ = R₂ := by
  rw [euclideanThree_ext_iff]; simp

@[simp] theorem sirVec_zero : sirVec 0 0 0 = 0 := by ext i; fin_cases i <;> rfl
theorem sirVec_add (S₁ I₁ R₁ S₂ I₂ R₂ : ℝ) :
    sirVec (S₁ + S₂) (I₁ + I₂) (R₁ + R₂) = sirVec S₁ I₁ R₁ + sirVec S₂ I₂ R₂ := by
  ext i; fin_cases i <;> rfl
theorem sirVec_sub (S₁ I₁ R₁ S₂ I₂ R₂ : ℝ) :
    sirVec (S₁ - S₂) (I₁ - I₂) (R₁ - R₂) = sirVec S₁ I₁ R₁ - sirVec S₂ I₂ R₂ := by
  ext i; fin_cases i <;> rfl
theorem sirVec_neg (S I R : ℝ) : sirVec (-S) (-I) (-R) = -sirVec S I R := by
  ext i; fin_cases i <;> rfl
theorem sirVec_smul (c S I R : ℝ) : sirVec (c * S) (c * I) (c * R) = c • sirVec S I R := by
  ext i; fin_cases i <;> rfl
theorem sirVec_eq_smul_add (S I R : ℝ) :
    sirVec S I R = S • sirVec 1 0 0 + I • sirVec 0 1 0 + R • sirVec 0 0 1 := by
  ext i; fin_cases i <;> simp

/-- Euclidean inner product in `EuclideanSpace ℝ (Fin 3)` expanded in coordinates. -/
theorem inner_euclideanThree (x y : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ x y = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [mul_comm]
@[simp] theorem inner_sirVec (S₁ I₁ R₁ S₂ I₂ R₂ : ℝ) :
    inner ℝ (sirVec S₁ I₁ R₁) (sirVec S₂ I₂ R₂) = S₁ * S₂ + I₁ * I₂ + R₁ * R₂ := by
  rw [inner_euclideanThree]; simp
theorem norm_sq_sirVec (S I R : ℝ) : ‖sirVec S I R‖ ^ 2 = S ^ 2 + I ^ 2 + R ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]; simp
theorem norm_sirVec_le_add_abs (S I R : ℝ) : ‖sirVec S I R‖ ≤ |S| + |I| + |R| := by
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), norm_sq_sirVec]
  nlinarith [abs_nonneg S, abs_nonneg I, abs_nonneg R, sq_abs S, sq_abs I, sq_abs R]

/-- Coordinatewise characterization of `HasDerivAt` for a `sirVec` curve. -/
theorem hasDerivAt_sirVec_iff {S I R : ℝ → ℝ} {S' I' R' t : ℝ} :
    HasDerivAt (fun s ↦ sirVec (S s) (I s) (R s)) (sirVec S' I' R') t ↔
      HasDerivAt S S' t ∧ HasDerivAt I I' t ∧ HasDerivAt R R' t := by
  refine ⟨fun h ↦ ⟨(coordCLM 0).hasFDerivAt.comp_hasDerivAt t h,
      (coordCLM 1).hasFDerivAt.comp_hasDerivAt t h,
      (coordCLM 2).hasFDerivAt.comp_hasDerivAt t h⟩, ?_⟩
  rintro ⟨hS, hI, hR⟩; rw [sirVec_eq_smul_add S' I' R']
  exact (((hS.smul_const (sirVec 1 0 0)).add (hI.smul_const (sirVec 0 1 0))).add
    (hR.smul_const (sirVec 0 0 1))).congr_of_eventuallyEq
    (Eventually.of_forall fun s ↦ sirVec_eq_smul_add (S s) (I s) (R s))

/-- Coordinatewise characterization of `HasDerivWithinAt` for a `sirVec` curve. -/
theorem hasDerivWithinAt_sirVec_iff {S I R : ℝ → ℝ} {S' I' R' : ℝ} {s : Set ℝ} {t : ℝ} :
    HasDerivWithinAt (fun r ↦ sirVec (S r) (I r) (R r)) (sirVec S' I' R') s t ↔
      HasDerivWithinAt S S' s t ∧ HasDerivWithinAt I I' s t ∧ HasDerivWithinAt R R' s t := by
  refine ⟨fun h ↦ ⟨(coordCLM 0).hasFDerivAt.comp_hasDerivWithinAt t h,
      (coordCLM 1).hasFDerivAt.comp_hasDerivWithinAt t h,
      (coordCLM 2).hasFDerivAt.comp_hasDerivWithinAt t h⟩, ?_⟩
  rintro ⟨hS, hI, hR⟩; rw [sirVec_eq_smul_add S' I' R']
  exact (((hS.smul_const (sirVec 1 0 0)).add (hI.smul_const (sirVec 0 1 0))).add
    (hR.smul_const (sirVec 0 0 1))).congr
    (fun r _ ↦ sirVec_eq_smul_add (S r) (I r) (R r)) (sirVec_eq_smul_add (S t) (I t) (R t))

/-- Coordinatewise characterization of `ContinuousOn` for a `sirVec` curve. -/
theorem continuousOn_sirVec_iff {S I R : ℝ → ℝ} {s : Set ℝ} :
    ContinuousOn (fun t ↦ sirVec (S t) (I t) (R t)) s ↔
      ContinuousOn S s ∧ ContinuousOn I s ∧ ContinuousOn R s := by
  refine ⟨fun h ↦ ⟨(coordCLM 0).continuous.comp_continuousOn h,
      (coordCLM 1).continuous.comp_continuousOn h,
      (coordCLM 2).continuous.comp_continuousOn h⟩, ?_⟩
  rintro ⟨hS, hI, hR⟩
  exact (((hS.smul (continuousOn_const : ContinuousOn (fun _ ↦ sirVec 1 0 0) s)).add
    (hI.smul (continuousOn_const : ContinuousOn (fun _ ↦ sirVec 0 1 0) s))).add
    (hR.smul (continuousOn_const : ContinuousOn (fun _ ↦ sirVec 0 0 1) s))).congr
    fun r _ ↦ sirVec_eq_smul_add (S r) (I r) (R r)

/-- The two-dimensional probability simplex `Δ²` in `EuclideanSpace ℝ (Fin 3)`. -/
@[expose] def probSimplex : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ 0 ≤ x 2 ∧ x 0 + x 1 + x 2 = 1}

theorem probSimplex_def :
    probSimplex = {x : EuclideanSpace ℝ (Fin 3) |
      0 ≤ x 0 ∧ 0 ≤ x 1 ∧ 0 ≤ x 2 ∧ x 0 + x 1 + x 2 = 1} := rfl

@[simp, grind =] theorem mem_probSimplex_iff {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ probSimplex ↔ 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ 0 ≤ x 2 ∧ x 0 + x 1 + x 2 = 1 := Iff.rfl

/-- Identification of `probSimplex` with `ODE.massSimplex (Fin 3) 1`. -/
theorem probSimplex_eq_massSimplex : probSimplex = ODE.massSimplex (Fin 3) 1 := by
  ext x
  simp only [mem_probSimplex_iff, ODE.mem_massSimplex_iff, Fin.sum_univ_three]
  exact ⟨fun ⟨h0, h1, h2, hs⟩ ↦ ⟨fun i ↦ by fin_cases i <;> assumption, hs⟩,
    fun ⟨h, hs⟩ ↦ ⟨h 0, h 1, h 2, hs⟩⟩

theorem isCompact_probSimplex : IsCompact probSimplex :=
  probSimplex_eq_massSimplex ▸ ODE.isCompact_massSimplex (Fin 3) 1

theorem isClosed_probSimplex : IsClosed probSimplex :=
  probSimplex_eq_massSimplex ▸ ODE.isClosed_massSimplex (Fin 3) 1

theorem convex_probSimplex : Convex ℝ probSimplex :=
  probSimplex_eq_massSimplex ▸ ODE.convex_massSimplex (Fin 3) 1

theorem sirVec_one_zero_zero_mem_probSimplex : sirVec 1 0 0 ∈ probSimplex := by simp
theorem probSimplex_nonempty : probSimplex.Nonempty := ⟨sirVec 1 0 0, by simp⟩

theorem probSimplex_subset_boxCube : probSimplex ⊆ ODE.boxCube (Fin 3) 0 1 :=
  probSimplex_eq_massSimplex ▸ ODE.massSimplex_subset_boxCube (Fin 3) 1

theorem coord_nonneg_of_mem_probSimplex {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ probSimplex)
    (i : Fin 3) : 0 ≤ x i := (probSimplex_eq_massSimplex ▸ hx).1 i

theorem coord_le_one_of_mem_probSimplex {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ probSimplex)
    (i : Fin 3) : x i ≤ 1 := ODE.coord_le_of_mem_massSimplex (probSimplex_eq_massSimplex ▸ hx) i

theorem norm_le_one_of_mem_probSimplex {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ probSimplex) :
    ‖x‖ ≤ 1 := ODE.norm_le_of_mem_massSimplex zero_le_one (probSimplex_eq_massSimplex ▸ hx)

end CarrierAndSimplex

/-! ### Unnormalized and controlled normalized SIR vector fields and derivatives -/

section VectorFieldAndDerivatives

/-- Unnormalized population-scale SIR vector field for total population size `N`. -/
@[expose] noncomputable def unnormalizedSIRField (β γ N : ℝ)
    (X : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  sirVec (-β * (X 0 * X 1 / N)) (β * (X 0 * X 1 / N) - γ * X 1) (γ * X 1)

theorem unnormalizedSIRField_def (β γ N : ℝ) (X : EuclideanSpace ℝ (Fin 3)) :
    unnormalizedSIRField β γ N X =
      sirVec (-β * (X 0 * X 1 / N)) (β * (X 0 * X 1 / N) - γ * X 1) (γ * X 1) := rfl
@[simp, grind =] theorem unnormalizedSIRField_apply_zero (β γ N : ℝ)
    (X : EuclideanSpace ℝ (Fin 3)) : unnormalizedSIRField β γ N X 0 = -β * (X 0 * X 1 / N) := rfl
@[simp, grind =] theorem unnormalizedSIRField_apply_one (β γ N : ℝ)
    (X : EuclideanSpace ℝ (Fin 3)) :
    unnormalizedSIRField β γ N X 1 = β * (X 0 * X 1 / N) - γ * X 1 := rfl
@[simp, grind =] theorem unnormalizedSIRField_apply_two (β γ N : ℝ)
    (X : EuclideanSpace ℝ (Fin 3)) : unnormalizedSIRField β γ N X 2 = γ * X 1 := rfl

theorem sum_coords_unnormalizedSIRField (β γ N : ℝ) (X : EuclideanSpace ℝ (Fin 3)) :
    unnormalizedSIRField β γ N X 0 + unnormalizedSIRField β γ N X 1 +
      unnormalizedSIRField β γ N X 2 = 0 := by
  simp only [unnormalizedSIRField_apply_zero, unnormalizedSIRField_apply_one,
    unnormalizedSIRField_apply_two]; ring

/-- Controlled normalized SIR vector field `f(x, u)` with transmission rate `β (1 - u)` and
removal rate `γ`. -/
@[expose] noncomputable def sirField (β γ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) (u : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  sirVec (-β * (1 - u) * x 0 * x 1) (β * (1 - u) * x 0 * x 1 - γ * x 1) (γ * x 1)

theorem sirField_def (β γ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) (u : ℝ) :
    sirField β γ x u =
      sirVec (-β * (1 - u) * x 0 * x 1) (β * (1 - u) * x 0 * x 1 - γ * x 1) (γ * x 1) := rfl
@[simp, grind =] theorem sirField_apply_zero (β γ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) (u : ℝ) :
    sirField β γ x u 0 = -β * (1 - u) * x 0 * x 1 := rfl
@[simp, grind =] theorem sirField_apply_one (β γ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) (u : ℝ) :
    sirField β γ x u 1 = β * (1 - u) * x 0 * x 1 - γ * x 1 := rfl
@[simp, grind =] theorem sirField_apply_two (β γ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) (u : ℝ) :
    sirField β γ x u 2 = γ * x 1 := rfl
@[simp] theorem sirField_zero_state (β γ u : ℝ) : sirField β γ 0 u = 0 := by
  ext i; fin_cases i <;> simp

/-- Mass-conservation identity `f₁(x, u) + f₂(x, u) + f₃(x, u) = 0` for all `(x, u)`. -/
theorem sum_coords_sirField (β γ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) (u : ℝ) :
    sirField β γ x u 0 + sirField β γ x u 1 + sirField β γ x u 2 = 0 := by
  simp only [sirField_apply_zero, sirField_apply_one, sirField_apply_two]; ring

theorem sum_sirField (β γ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) (u : ℝ) :
    ∑ i : Fin 3, sirField β γ x u i = 0 := by
  rw [Fin.sum_univ_three]; exact sum_coords_sirField β γ x u

/-- Population-normalization identity relating `unnormalizedSIRField` to `sirField` at `u = 0`. -/
theorem unnormalizedSIRField_eq_smul_sirField {β γ N : ℝ} (hN : N ≠ 0)
    (X : EuclideanSpace ℝ (Fin 3)) :
    unnormalizedSIRField β γ N X = N • sirField β γ (N⁻¹ • X) 0 := by
  ext i; fin_cases i <;> simp <;> field_simp [hN]

/-- Rescaling equivalence between unnormalized SIR trajectories `(𝒮, ℐ, ℛ)` and normalized
uncontrolled SIR trajectories `(S, I, R) = N⁻¹ • (𝒮, ℐ, ℛ)` for `N ≠ 0`. -/
theorem hasDerivWithinAt_unnormalizedSIRField_iff {β γ N : ℝ} (hN : N ≠ 0)
    {X : ℝ → EuclideanSpace ℝ (Fin 3)} {s : Set ℝ} {t : ℝ} :
    HasDerivWithinAt X (unnormalizedSIRField β γ N (X t)) s t ↔
      HasDerivWithinAt (fun r ↦ N⁻¹ • X r) (sirField β γ (N⁻¹ • X t) 0) s t := by
  constructor
  · intro hX; rw [unnormalizedSIRField_eq_smul_sirField hN] at hX
    exact ((hX.const_smul N⁻¹).congr (fun _ _ ↦ rfl) rfl).congr_deriv
      (by rw [smul_smul, inv_mul_cancel₀ hN, one_smul])
  · intro hx
    exact ((hx.const_smul N).congr (fun _ _ ↦ by simp [smul_smul, mul_inv_cancel₀ hN])
      (by simp [smul_smul, mul_inv_cancel₀ hN])).congr_deriv
      (unnormalizedSIRField_eq_smul_sirField hN (X t)).symm

/-- Rescaling a state of total population `N > 0` by `N⁻¹` maps `ODE.massSimplex (Fin 3) N` onto
`probSimplex`. -/
theorem mem_probSimplex_inv_smul_iff {N : ℝ} (hN : 0 < N) {X : EuclideanSpace ℝ (Fin 3)} :
    N⁻¹ • X ∈ probSimplex ↔ X ∈ ODE.massSimplex (Fin 3) N := by
  rw [probSimplex_eq_massSimplex, ODE.mem_massSimplex_iff, ODE.mem_massSimplex_iff]
  have hN0 : N ≠ 0 := hN.ne'
  refine ⟨fun ⟨hnn, hsum⟩ ↦ ⟨fun i ↦ ?_, ?_⟩, fun ⟨hnn, hsum⟩ ↦ ⟨fun i ↦ ?_, ?_⟩⟩
  · simpa only [PiLp.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ hN0] using
      mul_nonneg hN.le (hnn i)
  · simp only [PiLp.smul_apply, smul_eq_mul, ← Finset.mul_sum] at hsum
    exact ((inv_mul_eq_one₀ hN0).mp hsum).symm
  · exact mul_nonneg (inv_nonneg.mpr hN.le) (hnn i)
  · simp only [PiLp.smul_apply, smul_eq_mul, ← Finset.mul_sum, hsum, inv_mul_cancel₀ hN0]

/-- Partial derivative `∂_u f(x, u) = [β S I, -β S I, 0]ᵀ` of `sirField` with respect to `u`. -/
@[expose] noncomputable def sirControlDeriv (β : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  sirVec (β * x 0 * x 1) (-β * x 0 * x 1) 0

theorem sirControlDeriv_def (β : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    sirControlDeriv β x = sirVec (β * x 0 * x 1) (-β * x 0 * x 1) 0 := rfl
@[simp, grind =] theorem sirControlDeriv_apply_zero (β : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    sirControlDeriv β x 0 = β * x 0 * x 1 := rfl
@[simp, grind =] theorem sirControlDeriv_apply_one (β : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    sirControlDeriv β x 1 = -β * x 0 * x 1 := rfl
@[simp, grind =] theorem sirControlDeriv_apply_two (β : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    sirControlDeriv β x 2 = 0 := rfl

/-- State Jacobian `∂_x f(x, u)` of `sirField` as a continuous linear operator on
`EuclideanSpace ℝ (Fin 3)`. -/
@[expose] noncomputable def sirStateJacobian (β γ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) (u : ℝ) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  ContinuousLinearMap.smulRight
      ((-β * (1 - u) * x 1) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) +
        (-β * (1 - u) * x 0) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)) (sirVec 1 0 0) +
    ContinuousLinearMap.smulRight
      ((β * (1 - u) * x 1) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) +
        (β * (1 - u) * x 0 - γ) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)) (sirVec 0 1 0) +
    ContinuousLinearMap.smulRight
      (γ • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)) (sirVec 0 0 1)

theorem sirStateJacobian_def (β γ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) (u : ℝ) :
    sirStateJacobian β γ x u =
      ContinuousLinearMap.smulRight
          ((-β * (1 - u) * x 1) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) +
            (-β * (1 - u) * x 0) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)) (sirVec 1 0 0) +
        ContinuousLinearMap.smulRight
          ((β * (1 - u) * x 1) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) +
            (β * (1 - u) * x 0 - γ) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)) (sirVec 0 1 0) +
        ContinuousLinearMap.smulRight
          (γ • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)) (sirVec 0 0 1) := rfl

/-- Explicit `sirVec` action of `sirStateJacobian β γ x u` on a tangent vector `dx`. -/
theorem sirStateJacobian_apply (β γ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) (u : ℝ)
    (dx : EuclideanSpace ℝ (Fin 3)) :
    sirStateJacobian β γ x u dx =
      sirVec (-β * (1 - u) * (x 1 * dx 0 + x 0 * dx 1))
        (β * (1 - u) * (x 1 * dx 0 + x 0 * dx 1) - γ * dx 1) (γ * dx 1) := by
  ext i; fin_cases i <;> simp [sirStateJacobian] <;> ring

@[simp, grind =] theorem sirStateJacobian_apply_zero (β γ : ℝ) (x : EuclideanSpace ℝ (Fin 3))
    (u : ℝ) (dx : EuclideanSpace ℝ (Fin 3)) :
    sirStateJacobian β γ x u dx 0 = -β * (1 - u) * (x 1 * dx 0 + x 0 * dx 1) := by
  rw [sirStateJacobian_apply]; rfl
@[simp, grind =] theorem sirStateJacobian_apply_one (β γ : ℝ) (x : EuclideanSpace ℝ (Fin 3))
    (u : ℝ) (dx : EuclideanSpace ℝ (Fin 3)) :
    sirStateJacobian β γ x u dx 1 = β * (1 - u) * (x 1 * dx 0 + x 0 * dx 1) - γ * dx 1 := by
  rw [sirStateJacobian_apply]; rfl
@[simp, grind =] theorem sirStateJacobian_apply_two (β γ : ℝ) (x : EuclideanSpace ℝ (Fin 3))
    (u : ℝ) (dx : EuclideanSpace ℝ (Fin 3)) :
    sirStateJacobian β γ x u dx 2 = γ * dx 1 := by
  rw [sirStateJacobian_apply]; rfl

/-- Joint Fréchet derivative `D f(x, u)` on `EuclideanSpace ℝ (Fin 3) × ℝ`. -/
@[expose] noncomputable def sirJointFDeriv (β γ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) (u : ℝ) :
    (EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (sirStateJacobian β γ x u).comp (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3)) ℝ) +
    (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3)) ℝ).smulRight (sirControlDeriv β x)

theorem sirJointFDeriv_def (β γ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) (u : ℝ) :
    sirJointFDeriv β γ x u =
      (sirStateJacobian β γ x u).comp (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3)) ℝ) +
        (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3)) ℝ).smulRight
          (sirControlDeriv β x) := rfl
@[simp, grind =] theorem sirJointFDeriv_apply (β γ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) (u : ℝ)
    (v : EuclideanSpace ℝ (Fin 3) × ℝ) :
    sirJointFDeriv β γ x u v = sirStateJacobian β γ x u v.1 + v.2 • sirControlDeriv β x := rfl

/-- Smoothness (`C^∞`) of the controlled SIR vector field `(x, u) ↦ sirField β γ x u`. -/
theorem contDiff_sirField (β γ : ℝ) :
    ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦ sirField β γ p.1 p.2) := by
  have hp0 : ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦ p.1 0) :=
    (coordCLM 0).contDiff.comp contDiff_fst
  have hp1 : ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦ p.1 1) :=
    (coordCLM 1).contDiff.comp contDiff_fst
  have hp2 : ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦ p.2) := contDiff_snd
  have h0 : ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦
      -β * (1 - p.2) * p.1 0 * p.1 1) := by fun_prop
  have h1 : ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦
      β * (1 - p.2) * p.1 0 * p.1 1 - γ * p.1 1) := by fun_prop
  have h2 : ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦ γ * p.1 1) := by fun_prop
  have hsum := ((h0.smul (contDiff_const (c := sirVec 1 0 0))).add
    (h1.smul (contDiff_const (c := sirVec 0 1 0)))).add
    (h2.smul (contDiff_const (c := sirVec 0 0 1)))
  have hfeq : (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦
      (-β * (1 - p.2) * p.1 0 * p.1 1) • sirVec 1 0 0 +
        (β * (1 - p.2) * p.1 0 * p.1 1 - γ * p.1 1) • sirVec 0 1 0 +
        (γ * p.1 1) • sirVec 0 0 1) =
      (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦ sirField β γ p.1 p.2) := by
    funext p; exact (sirVec_eq_smul_add _ _ _).symm
  exact hfeq ▸ hsum

/-- Joint continuity of `(x, u) ↦ sirField β γ x u`. -/
theorem continuous_sirField (β γ : ℝ) :
    Continuous (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦ sirField β γ p.1 p.2) :=
  (contDiff_sirField β γ).continuous

/-- Joint Fréchet derivative of `(x, u) ↦ sirField β γ x u` at `(x, u)`. -/
theorem hasFDerivAt_sirField (β γ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) (u : ℝ) :
    HasFDerivAt (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦ sirField β γ p.1 p.2)
      (sirJointFDeriv β γ x u) (x, u) := by
  let π₀ : (EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℝ :=
    (coordCLM 0).comp (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3)) ℝ)
  let π₁ : (EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℝ :=
    (coordCLM 1).comp (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3)) ℝ)
  let πᵤ : (EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3)) ℝ
  have hπ₀ : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦ p.1 0) π₀ (x, u) := π₀.hasFDerivAt
  have hπ₁ : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦ p.1 1) π₁ (x, u) := π₁.hasFDerivAt
  have h1u : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦ 1 - p.2) (-πᵤ) (x, u) :=
    (((hasFDerivAt_const (1 : ℝ) (x, u)).sub πᵤ.hasFDerivAt).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).congr_fderiv (zero_sub πᵤ)
  have hprod := (h1u.mul hπ₀).mul hπ₁
  have hsum := (((hprod.const_mul (-β)).smul_const (sirVec 1 0 0)).add
    (((hprod.const_mul β).sub (hπ₁.const_mul γ)).smul_const (sirVec 0 1 0))).add
    ((hπ₁.const_mul γ).smul_const (sirVec 0 0 1))
  refine (hsum.congr_of_eventuallyEq (Eventually.of_forall fun p ↦ ?_)).congr_fderiv ?_
  · ext i; fin_cases i <;> simp <;> ring
  · refine ContinuousLinearMap.ext fun ⟨dx, du⟩ ↦ ?_
    ext i
    fin_cases i <;> simp [π₀, π₁, πᵤ, coordCLM, sirJointFDeriv, sirStateJacobian, sirControlDeriv]
      <;> ring

/-- State Fréchet derivative of `y ↦ sirField β γ y u` at `x`. -/
theorem hasFDerivAt_sirField_state (β γ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) (u : ℝ) :
    HasFDerivAt (fun y ↦ sirField β γ y u) (sirStateJacobian β γ x u) x := by
  have hin : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ (y, u))
      ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))).prod 0) x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const u x)
  refine ((hasFDerivAt_sirField β γ x u).comp x hin).congr_fderiv
    (ContinuousLinearMap.ext fun dx ↦ ?_)
  ext i; fin_cases i <;> simp [sirJointFDeriv]

@[simp] theorem fderiv_sirField_state (β γ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) (u : ℝ) :
    fderiv ℝ (fun y ↦ sirField β γ y u) x = sirStateJacobian β γ x u :=
  (hasFDerivAt_sirField_state β γ x u).fderiv

/-- Control derivative `HasDerivAt (sirField β γ x) (sirControlDeriv β x) u`. -/
theorem hasDerivAt_sirField_control (β γ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) (u : ℝ) :
    HasDerivAt (sirField β γ x) (sirControlDeriv β x) u := by
  have hp : HasDerivAt (fun v : ℝ ↦ (x, v)) (0, 1) u :=
    (hasDerivAt_const u x).prodMk (hasDerivAt_id u)
  simpa only [Function.comp_def, sirJointFDeriv_apply, map_zero, one_smul, zero_add] using
    (hasFDerivAt_sirField β γ x u).comp_hasDerivAt u hp

@[simp] theorem deriv_sirField_control (β γ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) (u : ℝ) :
    deriv (sirField β γ x) u = sirControlDeriv β x :=
  (hasDerivAt_sirField_control β γ x u).deriv

/-- Explicit Hilbert-space adjoint `(∂_x f(x, u))* p` on `EuclideanSpace ℝ (Fin 3)`. -/
theorem adjoint_sirStateJacobian_apply (β γ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) (u : ℝ)
    (p : EuclideanSpace ℝ (Fin 3)) :
    (sirStateJacobian β γ x u).adjoint p =
      sirVec (β * (p 1 - p 0) * (1 - u) * x 1)
        (β * (p 1 - p 0) * (1 - u) * x 0 - γ * p 1 + γ * p 2) 0 := by
  refine ext_inner_right ℝ fun dx ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, inner_euclideanThree, inner_euclideanThree]
  simp only [sirStateJacobian_apply_zero, sirStateJacobian_apply_one, sirStateJacobian_apply_two,
    sirVec_apply_zero, sirVec_apply_one, sirVec_apply_two]; ring

theorem neg_adjoint_sirStateJacobian_apply (β γ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) (u : ℝ)
    (p : EuclideanSpace ℝ (Fin 3)) :
    -(sirStateJacobian β γ x u).adjoint p =
      sirVec (-β * (p 1 - p 0) * (1 - u) * x 1)
        (-β * (p 1 - p 0) * (1 - u) * x 0 + γ * p 1 - γ * p 2) 0 := by
  rw [adjoint_sirStateJacobian_apply]; ext i; fin_cases i <;> simp; ring

/-- Inner product `⟪p, ∂_u f(x, u)⟫ = β S I (p₁ - p₂)` for Pontryagin/KKT stationarity. -/
theorem inner_sirControlDeriv (β : ℝ) (x p : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ p (sirControlDeriv β x) = β * x 0 * x 1 * (p 0 - p 1) := by
  rw [inner_euclideanThree]
  simp only [sirControlDeriv_apply_zero, sirControlDeriv_apply_one, sirControlDeriv_apply_two]; ring

end VectorFieldAndDerivatives

/-! ### Admissible controls, SIR trajectories, integral formulas, and global well-posedness -/

section TrajectoriesAndWellPosedness

/-- Admissible control set `𝒰 = {u ∈ L¹[0, T] | ∀ t ∈ [0, T], 0 ≤ u(t) < 1}`. -/
@[expose] def IsAdmissibleControl (T : ℝ) (u : ℝ → ℝ) : Prop :=
  IntegrableOn u (Icc 0 T) ∧ ∀ t ∈ Icc 0 T, 0 ≤ u t ∧ u t < 1

theorem isAdmissibleControl_def (T : ℝ) (u : ℝ → ℝ) :
    IsAdmissibleControl T u =
      (IntegrableOn u (Icc 0 T) ∧ ∀ t ∈ Icc 0 T, 0 ≤ u t ∧ u t < 1) := rfl
@[simp, grind =] theorem isAdmissibleControl_iff {T : ℝ} {u : ℝ → ℝ} :
    IsAdmissibleControl T u ↔ IntegrableOn u (Icc 0 T) ∧ ∀ t ∈ Icc 0 T, 0 ≤ u t ∧ u t < 1 :=
  Iff.rfl
theorem IsAdmissibleControl.integrableOn {T : ℝ} {u : ℝ → ℝ} (hu : IsAdmissibleControl T u) :
    IntegrableOn u (Icc 0 T) := hu.1
theorem IsAdmissibleControl.nonneg {T : ℝ} {u : ℝ → ℝ} (hu : IsAdmissibleControl T u)
    {t : ℝ} (ht : t ∈ Icc 0 T) : 0 ≤ u t := (hu.2 t ht).1
theorem IsAdmissibleControl.lt_one {T : ℝ} {u : ℝ → ℝ} (hu : IsAdmissibleControl T u)
    {t : ℝ} (ht : t ∈ Icc 0 T) : u t < 1 := (hu.2 t ht).2
theorem IsAdmissibleControl.one_sub_pos {T : ℝ} {u : ℝ → ℝ} (hu : IsAdmissibleControl T u)
    {t : ℝ} (ht : t ∈ Icc 0 T) : 0 < 1 - u t := sub_pos.mpr (hu.lt_one ht)

/-- Every a.e. strongly measurable control on `[0, T]` with values in `[0, 1)` is admissible. -/
theorem isAdmissibleControl_of_aestronglyMeasurable {T : ℝ} {u : ℝ → ℝ}
    (hmeas : AEStronglyMeasurable u (volume.restrict (Icc 0 T)))
    (hbnd : ∀ t ∈ Icc 0 T, 0 ≤ u t ∧ u t < 1) : IsAdmissibleControl T u := by
  refine ⟨(continuousOn_const (c := (1 : ℝ)).integrableOn_Icc).mono' hmeas ?_, hbnd⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  rw [Real.norm_of_nonneg (hbnd t ht).1]; exact (hbnd t ht).2.le

/-- Continuous admissible control on `[0, T]`: continuous on `[0, T]` with `0 ≤ u(t) < 1`. -/
@[expose] def IsClassicalAdmissibleControl (T : ℝ) (u : ℝ → ℝ) : Prop :=
  ContinuousOn u (Icc 0 T) ∧ ∀ t ∈ Icc 0 T, 0 ≤ u t ∧ u t < 1

theorem isClassicalAdmissibleControl_def (T : ℝ) (u : ℝ → ℝ) :
    IsClassicalAdmissibleControl T u =
      (ContinuousOn u (Icc 0 T) ∧ ∀ t ∈ Icc 0 T, 0 ≤ u t ∧ u t < 1) := rfl
@[simp, grind =] theorem isClassicalAdmissibleControl_iff {T : ℝ} {u : ℝ → ℝ} :
    IsClassicalAdmissibleControl T u ↔
      ContinuousOn u (Icc 0 T) ∧ ∀ t ∈ Icc 0 T, 0 ≤ u t ∧ u t < 1 := Iff.rfl
theorem IsClassicalAdmissibleControl.continuousOn {T : ℝ} {u : ℝ → ℝ}
    (hu : IsClassicalAdmissibleControl T u) : ContinuousOn u (Icc 0 T) := hu.1
theorem IsClassicalAdmissibleControl.isAdmissibleControl {T : ℝ} {u : ℝ → ℝ}
    (hu : IsClassicalAdmissibleControl T u) : IsAdmissibleControl T u :=
  ⟨hu.1.integrableOn_Icc, hu.2⟩

/-- Every continuous admissible control on `[0, T]` is uniformly bounded away from `1`. -/
theorem IsClassicalAdmissibleControl.exists_upper_bound_lt_one {T : ℝ} {u : ℝ → ℝ}
    (hu : IsClassicalAdmissibleControl T u) :
    ∃ M : ℝ, 0 ≤ M ∧ M < 1 ∧ ∀ t ∈ Icc 0 T, u t ≤ M := by
  by_cases hT : 0 ≤ T
  · obtain ⟨t_max, ht_mem, ht_max⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hT) hu.1
    exact ⟨u t_max, (hu.2 t_max ht_mem).1, (hu.2 t_max ht_mem).2, fun t ht ↦ ht_max ht⟩
  · exact ⟨0, le_rfl, zero_lt_one, fun _ ht ↦ False.elim (hT (ht.1.trans ht.2))⟩

theorem isClassicalAdmissibleControl_const (T : ℝ) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) :
    IsClassicalAdmissibleControl T (fun _ ↦ c) := ⟨continuousOn_const, fun _ _ ↦ ⟨hc0, hc1⟩⟩

/-- Classical SIR trajectory on `[0, T]` with initial state `x₀` and control `u`. -/
@[expose] def IsClassicalSIRSolution (β γ T : ℝ) (u : ℝ → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 3)) (x : ℝ → EuclideanSpace ℝ (Fin 3)) : Prop :=
  x 0 = x₀ ∧ ContinuousOn x (Icc 0 T) ∧
    ∀ t ∈ Icc 0 T, HasDerivWithinAt x (sirField β γ (x t) (u t)) (Icc 0 T) t

theorem isClassicalSIRSolution_def (β γ T : ℝ) (u : ℝ → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 3)) (x : ℝ → EuclideanSpace ℝ (Fin 3)) :
    IsClassicalSIRSolution β γ T u x₀ x =
      (x 0 = x₀ ∧ ContinuousOn x (Icc 0 T) ∧
        ∀ t ∈ Icc 0 T, HasDerivWithinAt x (sirField β γ (x t) (u t)) (Icc 0 T) t) := rfl
@[simp, grind =] theorem isClassicalSIRSolution_iff {β γ T : ℝ} {u : ℝ → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 3)} {x : ℝ → EuclideanSpace ℝ (Fin 3)} :
    IsClassicalSIRSolution β γ T u x₀ x ↔
      x 0 = x₀ ∧ ContinuousOn x (Icc 0 T) ∧
        ∀ t ∈ Icc 0 T, HasDerivWithinAt x (sirField β γ (x t) (u t)) (Icc 0 T) t := Iff.rfl

/-- Carathéodory (absolutely continuous) SIR trajectory on `[0, T]`. -/
@[expose] def IsCaratheodorySIRSolution (β γ T : ℝ) (u : ℝ → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 3)) (x : ℝ → EuclideanSpace ℝ (Fin 3)) : Prop :=
  x 0 = x₀ ∧ AbsolutelyContinuousOnInterval x 0 T ∧
    ∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt x (sirField β γ (x t) (u t)) t

theorem isCaratheodorySIRSolution_def (β γ T : ℝ) (u : ℝ → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 3)) (x : ℝ → EuclideanSpace ℝ (Fin 3)) :
    IsCaratheodorySIRSolution β γ T u x₀ x =
      (x 0 = x₀ ∧ AbsolutelyContinuousOnInterval x 0 T ∧
        ∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt x (sirField β γ (x t) (u t)) t) := rfl
@[simp, grind =] theorem isCaratheodorySIRSolution_iff {β γ T : ℝ} {u : ℝ → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 3)} {x : ℝ → EuclideanSpace ℝ (Fin 3)} :
    IsCaratheodorySIRSolution β γ T u x₀ x ↔
      x 0 = x₀ ∧ AbsolutelyContinuousOnInterval x 0 T ∧
        ∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt x (sirField β γ (x t) (u t)) t := Iff.rfl

/-- Classical SIR trajectory on the global half-line `[0, ∞)`. -/
@[expose] def IsHalfLineSIRSolution (β γ : ℝ) (u : ℝ → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 3)) (x : ℝ → EuclideanSpace ℝ (Fin 3)) : Prop :=
  x 0 = x₀ ∧ ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt x (sirField β γ (x t) (u t)) (Ici 0) t

theorem isHalfLineSIRSolution_def (β γ : ℝ) (u : ℝ → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 3)) (x : ℝ → EuclideanSpace ℝ (Fin 3)) :
    IsHalfLineSIRSolution β γ u x₀ x =
      (x 0 = x₀ ∧
        ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt x (sirField β γ (x t) (u t)) (Ici 0) t) := rfl
@[simp, grind =] theorem isHalfLineSIRSolution_iff {β γ : ℝ} {u : ℝ → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 3)} {x : ℝ → EuclideanSpace ℝ (Fin 3)} :
    IsHalfLineSIRSolution β γ u x₀ x ↔
      x 0 = x₀ ∧ ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt x (sirField β γ (x t) (u t)) (Ici 0) t :=
  Iff.rfl

theorem IsCaratheodorySIRSolution.continuousOn {β γ T : ℝ} {u : ℝ → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 3)} {x : ℝ → EuclideanSpace ℝ (Fin 3)} (hT : 0 ≤ T)
    (hx : IsCaratheodorySIRSolution β γ T u x₀ x) : ContinuousOn x (Icc 0 T) := by
  simpa only [uIcc_of_le hT] using hx.2.1.continuousOn

theorem IsCaratheodorySIRSolution.mono {β γ T₁ T₂ : ℝ} {u : ℝ → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 3)} {x : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hT₁ : 0 ≤ T₁) (h12 : T₁ ≤ T₂) (hx : IsCaratheodorySIRSolution β γ T₂ u x₀ x) :
    IsCaratheodorySIRSolution β γ T₁ u x₀ x := by
  have hsub : Icc 0 T₁ ⊆ Icc 0 T₂ := Icc_subset_Icc_right h12
  refine ⟨hx.1, hx.2.1.mono ?_, ae_restrict_of_ae_restrict_of_subset hsub hx.2.2⟩
  rw [uIcc_of_le hT₁, uIcc_of_le (hT₁.trans h12)]; exact hsub

theorem IsHalfLineSIRSolution.continuousOn {β γ : ℝ} {u : ℝ → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 3)} {x : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hx : IsHalfLineSIRSolution β γ u x₀ x) : ContinuousOn x (Ici 0) :=
  fun t ht ↦ (hx.2 t ht).continuousWithinAt

theorem IsHalfLineSIRSolution.isClassicalSIRSolution {β γ : ℝ} {u : ℝ → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 3)} {x : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hx : IsHalfLineSIRSolution β γ u x₀ x) (T : ℝ) : IsClassicalSIRSolution β γ T u x₀ x :=
  ⟨hx.1, hx.continuousOn.mono Icc_subset_Ici_self,
    fun t ht ↦ (hx.2 t (Icc_subset_Ici_self ht)).mono Icc_subset_Ici_self⟩

private lemma integrableOn_sirField_of_continuousOn (β γ : ℝ) {T : ℝ} {u : ℝ → ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin 3)} (hu : IntegrableOn u (Icc 0 T))
    (hx : ContinuousOn x (Icc 0 T)) :
    IntegrableOn (fun t ↦ sirField β γ (x t) (u t)) (Icc 0 T) := by
  have h1u : IntegrableOn (fun t ↦ 1 - u t) (Icc 0 T) :=
    (continuousOn_const (c := (1 : ℝ)).integrableOn_Icc).sub hu
  have hx0 : ContinuousOn (fun t ↦ x t 0) (Icc 0 T) := (coordCLM 0).continuous.comp_continuousOn hx
  have hx1 : ContinuousOn (fun t ↦ x t 1) (Icc 0 T) := (coordCLM 1).continuous.comp_continuousOn hx
  have hprod : IntegrableOn (fun t ↦ (1 - u t) * (x t 0 * x t 1)) (Icc 0 T) :=
    h1u.mul_continuousOn (hx0.mul hx1) isCompact_Icc
  have hf0 : IntegrableOn (fun t ↦ (-β * ((1 - u t) * (x t 0 * x t 1))) • sirVec 1 0 0)
      (Icc 0 T) := (hprod.const_mul (-β)).smul_const (sirVec 1 0 0)
  have hf1 : IntegrableOn (fun t ↦ (β * ((1 - u t) * (x t 0 * x t 1)) - γ * x t 1) • sirVec 0 1 0)
      (Icc 0 T) :=
    ((hprod.const_mul β).sub ((hx1.const_mul γ).integrableOn_Icc)).smul_const (sirVec 0 1 0)
  have hf2 : IntegrableOn (fun t ↦ (γ * x t 1) • sirVec 0 0 1) (Icc 0 T) :=
    ((hx1.const_mul γ).integrableOn_Icc).smul_const (sirVec 0 0 1)
  refine ((hf0.add hf1).add hf2).congr (ae_restrict_of_forall_mem measurableSet_Icc fun t _ ↦ ?_)
  ext i; fin_cases i <;> simp <;> ring

/-- Integral equation satisfied by any Carathéodory SIR trajectory on `[0, T]` (`0 ≤ T`). -/
theorem IsCaratheodorySIRSolution.eq_add_intervalIntegral {β γ T : ℝ} {u : ℝ → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 3)} {x : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hT : 0 ≤ T) (hu : IntegrableOn u (Icc 0 T))
    (hx : IsCaratheodorySIRSolution β γ T u x₀ x) :
    ∀ t ∈ Icc 0 T, x t = x₀ + ∫ s in 0..t, sirField β γ (x s) (u s) := by
  have hiff := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral hT
    (integrableOn_sirField_of_continuousOn β γ hu (hx.continuousOn hT))).mp ⟨hx.2.1, hx.2.2⟩
  intro t ht; rw [← hx.1]; exact hiff t ht

/-- Every classical SIR trajectory on `[0, T]` (`0 ≤ T`) with `u ∈ L¹[0, T]` is Carathéodory. -/
theorem IsClassicalSIRSolution.isCaratheodorySIRSolution {β γ T : ℝ} {u : ℝ → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 3)} {x : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hT : 0 ≤ T) (hu : IntegrableOn u (Icc 0 T))
    (hx : IsClassicalSIRSolution β γ T u x₀ x) :
    IsCaratheodorySIRSolution β γ T u x₀ x := by
  have hg := integrableOn_sirField_of_continuousOn β γ hu hx.2.1
  have hint_eq : ∀ t ∈ Icc 0 T, x t = x 0 + ∫ s in 0..t, sirField β γ (x s) (u s) := by
    intro t ht
    have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 (hx.2.1.mono hsub)
      (fun s hs ↦ (hx.2.2 s ⟨hs.1.le, (hs.2.trans_le ht.2).le⟩).hasDerivAt
        (Icc_mem_nhds hs.1 (hs.2.trans_le ht.2)))
      ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr (hg.mono_set hsub))
    rw [hFTC]; abel
  have hac := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral hT
    hg).mpr hint_eq
  exact ⟨hx.1, hac.1, hac.2⟩

/-- When `u` is continuous on `[0, T]` (`0 ≤ T`), every Carathéodory SIR trajectory is classical. -/
theorem IsCaratheodorySIRSolution.isClassicalSIRSolution {β γ T : ℝ} {u : ℝ → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 3)} {x : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hT : 0 ≤ T) (hu : ContinuousOn u (Icc 0 T))
    (hx : IsCaratheodorySIRSolution β γ T u x₀ x) :
    IsClassicalSIRSolution β γ T u x₀ x := by
  have hx_cont := hx.continuousOn hT
  have hx_int := hx.eq_add_intervalIntegral hT hu.integrableOn_Icc
  let v : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun t y ↦ sirField β γ y (u t)
  let dom : Set (ℝ × EuclideanSpace ℝ (Fin 3)) := Icc 0 T ×ˢ univ
  have hv_uc : ContinuousOn (uncurry v) dom :=
    (continuous_sirField β γ).comp_continuousOn
      ((continuousOn_snd (s := dom)).prodMk
        (hu.comp (continuousOn_fst (s := dom)) fun _ hp ↦ hp.1))
  have hx_pic : ∀ t ∈ Icc 0 T, x t = ODE.picard v 0 x₀ x t := fun t ht ↦ by
    simpa only [ODE.picard_apply, v] using hx_int t ht
  exact ⟨hx.1, hx_cont, fun t ht ↦ (ODE.hasDerivWithinAt_picard_Icc ⟨le_rfl, hT⟩ hv_uc hx_cont
    (fun _ _ ↦ mem_univ _) x₀ ht).congr hx_pic (hx_pic t ht)⟩

private lemma eq_mul_exp_integral_of_ae_hasDerivAt_mul {y a : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hy_ac : AbsolutelyContinuousOnInterval y 0 T) (ha : IntegrableOn a (Icc 0 T))
    (hderiv : ∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt y (a t * y t) t) :
    ∀ t ∈ Icc 0 T, y t = y 0 * Real.exp (∫ s in 0..t, a s) := by
  have ha_i : IntervalIntegrable a volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr ha
  let A : ℝ → ℝ := fun r ↦ ∫ s in 0..r, a s
  let E : ℝ → ℝ := fun r ↦ Real.exp (-A r)
  have hE_ac : AbsolutelyContinuousOnInterval E 0 T :=
    (ha_i.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc).neg.comp_of_contDiffAt
      fun _ _ ↦ Real.contDiff_exp.contDiffAt
  have hprod_d : ∀ᵐ t, t ∈ uIcc 0 T → HasDerivAt (fun r ↦ y r * E r) 0 t := by
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hderiv, ha_i.ae_hasDerivAt_integral]
      with t hdy hdA ht
    have ht' : t ∈ Icc 0 T := by simpa only [uIcc_of_le hT] using ht
    exact ((hdy ht').mul ((hdA ht 0 left_mem_uIcc).neg.exp)).congr_deriv (by ring)
  obtain ⟨C, hC⟩ := (hy_ac.mul hE_ac).const_of_ae_hasDerivAt_zero hprod_d
  have hC0 : C = y 0 := by
    have h0 := hC 0 left_mem_uIcc
    simp only [Pi.mul_apply, E, A, intervalIntegral.integral_same, neg_zero, Real.exp_zero,
      mul_one] at h0; exact h0.symm
  intro t ht
  have ht_eq := hC t (by rwa [uIcc_of_le hT])
  simp only [Pi.mul_apply, hC0] at ht_eq
  calc y t = (y t * E t) * Real.exp (A t) := by
        simp only [E, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    _ = y 0 * Real.exp (∫ s in 0..t, a s) := by rw [ht_eq]

private lemma ac_coord_of_caratheodory {β γ T : ℝ} {u : ℝ → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 3)} {x : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hx : IsCaratheodorySIRSolution β γ T u x₀ x) (i : Fin 3) :
    AbsolutelyContinuousOnInterval (fun t ↦ x t i) 0 T :=
  (coordCLM i).lipschitzWith.comp_absolutelyContinuousOnInterval hx.2.1

private lemma ae_hasDerivAt_coord_of_caratheodory {β γ T : ℝ} {u : ℝ → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 3)} {x : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hx : IsCaratheodorySIRSolution β γ T u x₀ x) (i : Fin 3) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T),
      HasDerivAt (fun s ↦ x s i) (sirField β γ (x t) (u t) i) t :=
  hx.2.2.mono fun t ht ↦ (coordCLM i).hasFDerivAt.comp_hasDerivAt t ht

/-- Exponential integral formula for `S(t)` along a Carathéodory SIR trajectory on `[0, T]`. -/
theorem susceptible_eq_mul_exp_neg_integral {β γ T : ℝ} {u : ℝ → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 3)} {x : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hT : 0 ≤ T) (hu : IntegrableOn u (Icc 0 T))
    (hx : IsCaratheodorySIRSolution β γ T u x₀ x) :
    ∀ t ∈ Icc 0 T, x t 0 = x₀ 0 * Real.exp (-∫ s in 0..t, β * (1 - u s) * x s 1) := by
  have hx1_cont : ContinuousOn (fun t ↦ x t 1) (Icc 0 T) :=
    (coordCLM 1).continuous.comp_continuousOn (hx.continuousOn hT)
  have h1u : IntegrableOn (fun t ↦ 1 - u t) (Icc 0 T) :=
    (continuousOn_const (c := (1 : ℝ)).integrableOn_Icc).sub hu
  have ha : IntegrableOn (fun t ↦ -(β * (1 - u t) * x t 1)) (Icc 0 T) :=
    ((h1u.mul_continuousOn hx1_cont isCompact_Icc).const_mul (-β)).congr
      (ae_restrict_of_forall_mem measurableSet_Icc fun _ _ ↦ by ring)
  have hsol := eq_mul_exp_integral_of_ae_hasDerivAt_mul hT (ac_coord_of_caratheodory hx 0) ha
    ((ae_hasDerivAt_coord_of_caratheodory hx 0).mono fun t ht ↦
      ht.congr_deriv (by simp only [sirField_apply_zero]; ring))
  intro t ht; simpa only [hx.1, intervalIntegral.integral_neg] using hsol t ht

/-- Exponential integral formula for `I(t)` along a Carathéodory SIR trajectory on `[0, T]`. -/
theorem infectious_eq_mul_exp_integral {β γ T : ℝ} {u : ℝ → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 3)} {x : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hT : 0 ≤ T) (hu : IntegrableOn u (Icc 0 T))
    (hx : IsCaratheodorySIRSolution β γ T u x₀ x) :
    ∀ t ∈ Icc 0 T, x t 1 = x₀ 1 * Real.exp (∫ s in 0..t, (β * (1 - u s) * x s 0 - γ)) := by
  have hx0_cont : ContinuousOn (fun t ↦ x t 0) (Icc 0 T) :=
    (coordCLM 0).continuous.comp_continuousOn (hx.continuousOn hT)
  have h1u : IntegrableOn (fun t ↦ 1 - u t) (Icc 0 T) :=
    (continuousOn_const (c := (1 : ℝ)).integrableOn_Icc).sub hu
  have ha : IntegrableOn (fun t ↦ β * (1 - u t) * x t 0 - γ) (Icc 0 T) :=
    (((h1u.mul_continuousOn hx0_cont isCompact_Icc).const_mul β).sub
      (continuousOn_const (c := γ).integrableOn_Icc)).congr
      (ae_restrict_of_forall_mem measurableSet_Icc fun _ _ ↦ by simp only [Pi.sub_apply]; ring)
  have hsol := eq_mul_exp_integral_of_ae_hasDerivAt_mul hT (ac_coord_of_caratheodory hx 1) ha
    ((ae_hasDerivAt_coord_of_caratheodory hx 1).mono fun t ht ↦
      ht.congr_deriv (by simp only [sirField_apply_one]; ring))
  intro t ht; simpa only [hx.1] using hsol t ht

/-- Integral representation `R(t) = R(0) + γ ∫₀ᵗ I(s) ds` along a Carathéodory SIR trajectory. -/
theorem recovered_eq_add_integral {β γ T : ℝ} {u : ℝ → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 3)} {x : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hT : 0 ≤ T) (hx : IsCaratheodorySIRSolution β γ T u x₀ x) :
    ∀ t ∈ Icc 0 T, x t 2 = x₀ 2 + γ * ∫ s in 0..t, x s 1 := by
  have hg : IntegrableOn (fun t ↦ γ * x t 1) (Icc 0 T) :=
    (((coordCLM 1).continuous.comp_continuousOn (hx.continuousOn hT)).const_mul γ).integrableOn_Icc
  have hiff := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral hT
    hg).mp ⟨ac_coord_of_caratheodory hx 2, ae_hasDerivAt_coord_of_caratheodory hx 2⟩
  intro t ht; rw [hiff t ht, hx.1, intervalIntegral.integral_const_mul]

/-- Total-mass conservation `S(t) + I(t) + R(t) = S(0) + I(0) + R(0)` on `[0, T]`. -/
theorem sum_coords_eq_initial {β γ T : ℝ} {u : ℝ → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 3)} {x : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hT : 0 ≤ T) (hx : IsCaratheodorySIRSolution β γ T u x₀ x) :
    ∀ t ∈ Icc 0 T, x t 0 + x t 1 + x t 2 = x₀ 0 + x₀ 1 + x₀ 2 := by
  let m : ℝ → ℝ := fun t ↦ x t 0 + x t 1 + x t 2
  have hm_ac : AbsolutelyContinuousOnInterval m 0 T :=
    (((ac_coord_of_caratheodory hx 0).add (ac_coord_of_caratheodory hx 1)).add
      (ac_coord_of_caratheodory hx 2)).congr fun _ _ ↦ rfl
  have hm_d : ∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt m 0 t := by
    filter_upwards [ae_hasDerivAt_coord_of_caratheodory hx 0,
      ae_hasDerivAt_coord_of_caratheodory hx 1,
      ae_hasDerivAt_coord_of_caratheodory hx 2] with t h0 h1 h2
    exact ((h0.add h1).add h2).congr_deriv (sum_coords_sirField β γ (x t) (u t))
  have hiff := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral hT
    (integrableOn_zero (μ := volume))).mp ⟨hm_ac, hm_d⟩
  intro t ht; simpa only [m, hx.1, intervalIntegral.integral_zero, add_zero] using hiff t ht

theorem susceptible_pos_iff {β γ T : ℝ} {u : ℝ → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 3)} {x : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hT : 0 ≤ T) (hu : IntegrableOn u (Icc 0 T))
    (hx : IsCaratheodorySIRSolution β γ T u x₀ x) {t : ℝ} (ht : t ∈ Icc 0 T) :
    0 < x₀ 0 ↔ 0 < x t 0 := by
  rw [susceptible_eq_mul_exp_neg_integral hT hu hx t ht, mul_pos_iff_of_pos_right (Real.exp_pos _)]

theorem infectious_pos_iff {β γ T : ℝ} {u : ℝ → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 3)} {x : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hT : 0 ≤ T) (hu : IntegrableOn u (Icc 0 T))
    (hx : IsCaratheodorySIRSolution β γ T u x₀ x) {t : ℝ} (ht : t ∈ Icc 0 T) :
    0 < x₀ 1 ↔ 0 < x t 1 := by
  rw [infectious_eq_mul_exp_integral hT hu hx t ht, mul_pos_iff_of_pos_right (Real.exp_pos _)]

theorem susceptible_eq_mul_exp_neg_integral_of_isClassical {β γ T : ℝ} {u : ℝ → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 3)} {x : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hT : 0 ≤ T) (hu : IntegrableOn u (Icc 0 T)) (hx : IsClassicalSIRSolution β γ T u x₀ x) :
    ∀ t ∈ Icc 0 T, x t 0 = x₀ 0 * Real.exp (-∫ s in 0..t, β * (1 - u s) * x s 1) :=
  susceptible_eq_mul_exp_neg_integral hT hu (hx.isCaratheodorySIRSolution hT hu)

theorem infectious_eq_mul_exp_integral_of_isClassical {β γ T : ℝ} {u : ℝ → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 3)} {x : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hT : 0 ≤ T) (hu : IntegrableOn u (Icc 0 T)) (hx : IsClassicalSIRSolution β γ T u x₀ x) :
    ∀ t ∈ Icc 0 T, x t 1 = x₀ 1 * Real.exp (∫ s in 0..t, (β * (1 - u s) * x s 0 - γ)) :=
  infectious_eq_mul_exp_integral hT hu (hx.isCaratheodorySIRSolution hT hu)

theorem recovered_eq_add_integral_of_isClassical {β γ T : ℝ} {u : ℝ → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 3)} {x : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hx : IsClassicalSIRSolution β γ T u x₀ x) :
    ∀ t ∈ Icc 0 T, x t 2 = x₀ 2 + γ * ∫ s in 0..t, x s 1 := by
  intro t ht
  have hx1_cont : ContinuousOn (fun s ↦ x s 1) (Icc 0 t) :=
    (coordCLM 1).continuous.comp_continuousOn (hx.2.1.mono (Icc_subset_Icc_right ht.2))
  have hFTC : ∫ s in 0..t, γ * x s 1 = x t 2 - x 0 2 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
      ((coordCLM 2).continuous.comp_continuousOn (hx.2.1.mono (Icc_subset_Icc_right ht.2)))
      (fun s hs ↦ (coordCLM 2).hasFDerivAt.comp_hasDerivAt s
        ((hx.2.2 s ⟨hs.1.le, (hs.2.trans_le ht.2).le⟩).hasDerivAt
          (Icc_mem_nhds hs.1 (hs.2.trans_le ht.2))))
      ((hx1_cont.const_mul γ).intervalIntegrable_of_Icc ht.1)
  rw [← hx.1, ← intervalIntegral.integral_const_mul]; linarith

theorem sum_coords_eq_initial_of_isClassical {β γ T : ℝ} {u : ℝ → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 3)} {x : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hx : IsClassicalSIRSolution β γ T u x₀ x) :
    ∀ t ∈ Icc 0 T, x t 0 + x t 1 + x t 2 = x₀ 0 + x₀ 1 + x₀ 2 := fun t ht ↦ by
  simpa only [Fin.sum_univ_three, hx.1] using ODE.sum_eq_const_of_sum_deriv_eq_zero hx.2.1
    (fun s hs ↦ (hx.2.2 s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2))
    (fun s _ ↦ sum_sirField β γ (x s) (u s)) t ht

theorem susceptible_eq_mul_exp_neg_integral_of_isHalfLine {β γ : ℝ} {u : ℝ → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 3)} {x : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hu : LocallyIntegrableOn u (Ici 0)) (hx : IsHalfLineSIRSolution β γ u x₀ x) :
    ∀ t ≥ 0, x t 0 = x₀ 0 * Real.exp (-∫ s in 0..t, β * (1 - u s) * x s 1) := fun t ht ↦
  susceptible_eq_mul_exp_neg_integral_of_isClassical ht
    ((hu.mono_set Icc_subset_Ici_self).integrableOn_isCompact isCompact_Icc)
    (hx.isClassicalSIRSolution t) t ⟨ht, le_rfl⟩

theorem infectious_eq_mul_exp_integral_of_isHalfLine {β γ : ℝ} {u : ℝ → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 3)} {x : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hu : LocallyIntegrableOn u (Ici 0)) (hx : IsHalfLineSIRSolution β γ u x₀ x) :
    ∀ t ≥ 0, x t 1 = x₀ 1 * Real.exp (∫ s in 0..t, (β * (1 - u s) * x s 0 - γ)) := fun t ht ↦
  infectious_eq_mul_exp_integral_of_isClassical ht
    ((hu.mono_set Icc_subset_Ici_self).integrableOn_isCompact isCompact_Icc)
    (hx.isClassicalSIRSolution t) t ⟨ht, le_rfl⟩

theorem recovered_eq_add_integral_of_isHalfLine {β γ : ℝ} {u : ℝ → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 3)} {x : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hx : IsHalfLineSIRSolution β γ u x₀ x) :
    ∀ t ≥ 0, x t 2 = x₀ 2 + γ * ∫ s in 0..t, x s 1 := fun t ht ↦
  recovered_eq_add_integral_of_isClassical (hx.isClassicalSIRSolution t) t ⟨ht, le_rfl⟩

theorem sum_coords_eq_initial_of_isHalfLine {β γ : ℝ} {u : ℝ → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 3)} {x : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hx : IsHalfLineSIRSolution β γ u x₀ x) :
    ∀ t ≥ 0, x t 0 + x t 1 + x t 2 = x₀ 0 + x₀ 1 + x₀ 2 := fun t ht ↦
  sum_coords_eq_initial_of_isClassical (hx.isClassicalSIRSolution t) t ⟨ht, le_rfl⟩

/-- **Forward invariance of the probability simplex `Δ²`** for Carathéodory SIR trajectories under
arbitrary `L¹` controls (`0 ≤ γ`). -/
theorem mem_probSimplex_of_isCaratheodorySIRSolution {β γ T : ℝ} {u : ℝ → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 3)} {x : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hT : 0 ≤ T) (hγ : 0 ≤ γ) (hu : IntegrableOn u (Icc 0 T)) (hx₀ : x₀ ∈ probSimplex)
    (hx : IsCaratheodorySIRSolution β γ T u x₀ x) :
    ∀ t ∈ Icc 0 T, x t ∈ probSimplex := by
  have hS : ∀ s ∈ Icc 0 T, 0 ≤ x s 0 := fun s hs ↦ by
    rw [susceptible_eq_mul_exp_neg_integral hT hu hx s hs]
    exact mul_nonneg hx₀.1 (Real.exp_nonneg _)
  have hI : ∀ s ∈ Icc 0 T, 0 ≤ x s 1 := fun s hs ↦ by
    rw [infectious_eq_mul_exp_integral hT hu hx s hs]
    exact mul_nonneg hx₀.2.1 (Real.exp_nonneg _)
  intro t ht
  refine ⟨hS t ht, hI t ht, ?_, by rw [sum_coords_eq_initial hT hx t ht, hx₀.2.2.2]⟩
  rw [recovered_eq_add_integral hT hx t ht]
  exact add_nonneg hx₀.2.2.1 (mul_nonneg hγ
    (intervalIntegral.integral_nonneg ht.1 fun s hs ↦ hI s ⟨hs.1, hs.2.trans ht.2⟩))

theorem mem_probSimplex_of_isAdmissibleControl_caratheodory {β γ T : ℝ} {u : ℝ → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 3)} {x : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hT : 0 ≤ T) (hγ : 0 ≤ γ) (hu : IsAdmissibleControl T u) (hx₀ : x₀ ∈ probSimplex)
    (hx : IsCaratheodorySIRSolution β γ T u x₀ x) : ∀ t ∈ Icc 0 T, x t ∈ probSimplex :=
  mem_probSimplex_of_isCaratheodorySIRSolution hT hγ hu.integrableOn hx₀ hx

theorem mem_probSimplex_of_isClassicalSIRSolution {β γ T : ℝ} {u : ℝ → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 3)} {x : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hT : 0 ≤ T) (hγ : 0 ≤ γ) (hu : IntegrableOn u (Icc 0 T)) (hx₀ : x₀ ∈ probSimplex)
    (hx : IsClassicalSIRSolution β γ T u x₀ x) : ∀ t ∈ Icc 0 T, x t ∈ probSimplex :=
  mem_probSimplex_of_isCaratheodorySIRSolution hT hγ hu hx₀ (hx.isCaratheodorySIRSolution hT hu)

/-- **Forward invariance of `probSimplex` on `[0, ∞)`** for half-line SIR trajectories. -/
theorem mem_probSimplex_of_isHalfLineSIRSolution {β γ : ℝ} {u : ℝ → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 3)} {x : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hγ : 0 ≤ γ) (hu : LocallyIntegrableOn u (Ici 0)) (hx₀ : x₀ ∈ probSimplex)
    (hx : IsHalfLineSIRSolution β γ u x₀ x) : ∀ t ≥ 0, x t ∈ probSimplex := fun t ht ↦
  mem_probSimplex_of_isClassicalSIRSolution ht hγ
    ((hu.mono_set Icc_subset_Ici_self).integrableOn_isCompact isCompact_Icc)
    hx₀ (hx.isClassicalSIRSolution t) t ⟨ht, le_rfl⟩

private noncomputable def clampedSIRField (β γ : ℝ) (u : ℝ → ℝ) (t : ℝ)
    (y : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  sirField β γ (ODE.clampCube (zero_le_one : (0 : ℝ) ≤ 1) y) (u t)

private lemma isCaratheodoryLipschitzOn_clampedSIRField (β γ : ℝ) {T : ℝ} {u : ℝ → ℝ}
    (hT : 0 ≤ T) (hu : IntegrableOn u (Icc 0 T)) :
    ODE.IsCaratheodoryLipschitzOn (clampedSIRField β γ u) 0 T
      (fun t ↦ 4 * |β| * |1 - u t| + 2 * |γ|) := by
  have h1u : IntegrableOn (fun t ↦ 1 - u t) (Icc 0 T) :=
    (continuousOn_const (c := (1 : ℝ)).integrableOn_Icc).sub hu
  have hk_int : IntegrableOn (fun t ↦ 4 * |β| * |1 - u t| + 2 * |γ|) (Icc 0 T) :=
    (h1u.norm.const_mul (4 * |β|)).add (continuousOn_const.integrableOn_Icc)
  have hmeas : ∀ y : EuclideanSpace ℝ (Fin 3),
      AEStronglyMeasurable (fun t ↦ clampedSIRField β γ u t y) (volume.restrict (Icc 0 T)) :=
    fun _ ↦ ((continuous_sirField β γ).comp (continuous_const.prodMk continuous_id)
      |>.comp_aestronglyMeasurable hu.aestronglyMeasurable)
  have hzero : IntegrableOn (fun t ↦ clampedSIRField β γ u t 0) (Icc 0 T) := by
    have hc0 : ODE.clampCube (zero_le_one : (0 : ℝ) ≤ 1) (0 : EuclideanSpace ℝ (Fin 3)) = 0 :=
      ODE.clampCube_eq_self zero_le_one fun _ ↦ ⟨le_rfl, zero_le_one⟩
    simpa only [clampedSIRField, hc0, sirField_zero_state] using
      (integrableOn_zero (μ := volume) (s := Icc 0 T))
  refine ⟨hT, hk_int, Eventually.of_forall fun _ ↦ by positivity, hmeas, hzero,
    Eventually.of_forall fun t y z ↦ ?_⟩
  set Y := ODE.clampCube (zero_le_one : (0 : ℝ) ≤ 1) y
  set Z := ODE.clampCube (zero_le_one : (0 : ℝ) ≤ 1) z
  have hY := ODE.clampCube_mem_boxCube (zero_le_one : (0 : ℝ) ≤ 1) y
  have hZ := ODE.clampCube_mem_boxCube (zero_le_one : (0 : ℝ) ≤ 1) z
  have hYZ : ‖Y - Z‖ ≤ ‖y - z‖ := by
    simpa only [NNReal.coe_one, one_mul, dist_eq_norm] using
      (ODE.lipschitzWith_one_clampCube (ι := Fin 3) (zero_le_one : (0 : ℝ) ≤ 1)).dist_le_mul y z
  have hcoord (i : Fin 3) : |Y i - Z i| ≤ ‖y - z‖ :=
    (by simpa only [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (Y - Z) i :
      |Y i - Z i| ≤ ‖Y - Z‖).trans hYZ
  have hY1 : |Y 1| ≤ 1 := abs_le.mpr ⟨by linarith [(hY 1).1], (hY 1).2⟩
  have hZ0 : |Z 0| ≤ 1 := abs_le.mpr ⟨by linarith [(hZ 0).1], (hZ 0).2⟩
  have hprod : |Y 0 * Y 1 - Z 0 * Z 1| ≤ 2 * ‖y - z‖ := by
    calc |Y 0 * Y 1 - Z 0 * Z 1|
      _ ≤ |(Y 0 - Z 0) * Y 1| + |Z 0 * (Y 1 - Z 1)| := by
          rw [show Y 0 * Y 1 - Z 0 * Z 1 = (Y 0 - Z 0) * Y 1 + Z 0 * (Y 1 - Z 1) by ring]
          exact abs_add_le _ _
      _ ≤ ‖y - z‖ * 1 + 1 * ‖y - z‖ := by
          rw [abs_mul, abs_mul]
          exact add_le_add (mul_le_mul (hcoord 0) hY1 (abs_nonneg _) (norm_nonneg _))
            (mul_le_mul hZ0 (hcoord 1) (abs_nonneg _) zero_le_one)
      _ = 2 * ‖y - z‖ := by ring
  have hdiff : clampedSIRField β γ u t y - clampedSIRField β γ u t z =
      sirVec (-β * (1 - u t) * (Y 0 * Y 1 - Z 0 * Z 1))
        (β * (1 - u t) * (Y 0 * Y 1 - Z 0 * Z 1) - γ * (Y 1 - Z 1)) (γ * (Y 1 - Z 1)) := by
    ext i; fin_cases i <;> simp [clampedSIRField, Y, Z] <;> ring
  rw [hdiff]; refine (norm_sirVec_le_add_abs _ _ _).trans ?_
  have h0 : |-β * (1 - u t) * (Y 0 * Y 1 - Z 0 * Z 1)| ≤ 2 * |β| * |1 - u t| * ‖y - z‖ := by
    rw [abs_mul, abs_mul, abs_neg]
    linarith [mul_le_mul_of_nonneg_left hprod (mul_nonneg (abs_nonneg β) (abs_nonneg (1 - u t)))]
  have h1 : |β * (1 - u t) * (Y 0 * Y 1 - Z 0 * Z 1) - γ * (Y 1 - Z 1)| ≤
      (2 * |β| * |1 - u t| + |γ|) * ‖y - z‖ := by
    have htri := abs_sub (β * (1 - u t) * (Y 0 * Y 1 - Z 0 * Z 1)) (γ * (Y 1 - Z 1))
    rw [abs_mul, abs_mul, abs_mul] at htri
    linarith [mul_le_mul_of_nonneg_left hprod (mul_nonneg (abs_nonneg β) (abs_nonneg (1 - u t))),
      mul_le_mul_of_nonneg_left (hcoord 1) (abs_nonneg γ)]
  have h2 : |γ * (Y 1 - Z 1)| ≤ |γ| * ‖y - z‖ := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hcoord 1) (abs_nonneg _)
  linarith

private lemma hasDerivAt_sq_min_zero (r : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (min s 0) ^ 2) (2 * min r 0) r := by
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · rw [min_eq_left hr.le]
    exact (by convert hasDerivAt_pow 2 r using 1; ring :
      HasDerivAt (fun s ↦ s ^ 2) (2 * r) r).congr_of_eventuallyEq (by
        filter_upwards [Iio_mem_nhds hr] with s hs; simp [min_eq_left hs.le])
  · rw [min_self, mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    have habs0 : Tendsto (fun h : ℝ ↦ |h|) (𝓝[≠] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
      (by simpa only [abs_zero] using (continuous_abs.tendsto (0 : ℝ)) :
        Tendsto (fun h : ℝ ↦ |h|) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ))).mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' (a := fun h : ℝ ↦ |h|) ?_ habs0
    filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
    simp only [zero_add, min_self, sq, mul_zero, sub_zero, smul_eq_mul, norm_mul, norm_inv,
      Real.norm_eq_abs]
    have hmin : |min h 0| ≤ |h| := by
      rcases le_total h 0 with h0 | h0 <;> [rw [min_eq_left h0]; simp [min_eq_right h0]]
    calc |h|⁻¹ * (|min h 0| * |min h 0|)
      _ ≤ |h|⁻¹ * (|h| * |h|) := mul_le_mul_of_nonneg_left
          (mul_le_mul hmin hmin (abs_nonneg _) (abs_nonneg _)) (inv_nonneg.mpr (abs_nonneg h))
      _ = |h| := by rw [← mul_assoc, inv_mul_cancel₀ (abs_ne_zero.mpr hh), one_mul]
  · rw [min_eq_right hr.le, mul_zero]
    exact (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq (by
      filter_upwards [Ioi_mem_nhds hr] with s hs; simp [min_eq_right hs.le])

private lemma nonneg_of_ac_ae_deriv_mul_projIcc {y c : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hy0 : 0 ≤ y 0) (hy_ac : AbsolutelyContinuousOnInterval y 0 T)
    (hd : ∀ᵐ t ∂volume.restrict (Icc 0 T),
      HasDerivAt y (c t * (Set.projIcc 0 1 zero_le_one (y t) : ℝ)) t) :
    ∀ t ∈ Icc 0 T, 0 ≤ y t := by
  have hmin_ac : AbsolutelyContinuousOnInterval (fun t ↦ min (y t) 0) 0 T :=
    (LipschitzWith.id.min (LipschitzWith.const 0)).comp_absolutelyContinuousOnInterval hy_ac
  have hsq_ac : AbsolutelyContinuousOnInterval (fun t ↦ (min (y t) 0) ^ 2) 0 T :=
    (hmin_ac.mul hmin_ac).congr fun _ _ ↦ (sq _).symm
  have hsq_d : ∀ᵐ t, t ∈ uIcc 0 T → HasDerivAt (fun s ↦ (min (y s) 0) ^ 2) 0 t := by
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hd] with t hdt ht
    have ht' : t ∈ Icc 0 T := by simpa only [uIcc_of_le hT] using ht
    have hzero : min (y t) 0 * (Set.projIcc 0 1 zero_le_one (y t) : ℝ) = 0 := by
      rcases le_total (y t) 0 with hr | hr
      · rw [Set.projIcc_of_le_left zero_le_one hr, mul_zero]
      · rw [min_eq_right hr, zero_mul]
    exact ((hasDerivAt_sq_min_zero (y t)).comp t (hdt ht')).congr_deriv
      (by linear_combination 2 * c t * hzero)
  obtain ⟨C, hC⟩ := hsq_ac.const_of_ae_hasDerivAt_zero hsq_d
  have hC0 : C = 0 := by
    simpa only [min_eq_right hy0, zero_pow two_ne_zero] using (hC 0 left_mem_uIcc).symm
  intro t ht
  have ht_eq := hC t (by rwa [uIcc_of_le hT])
  rw [hC0] at ht_eq
  exact min_eq_right_iff.mp (sq_eq_zero_iff.mp ht_eq)

/-- Canonical global SIR trajectory on `[0, T]` starting at `x₀` under control `u`. -/
noncomputable def sirTraj (β γ T : ℝ) (x₀ : EuclideanSpace ℝ (Fin 3)) (u : ℝ → ℝ) :
    ℝ → EuclideanSpace ℝ (Fin 3) := by
  classical
  exact if h : 0 ≤ T ∧ IntegrableOn u (Icc 0 T) then
    (isCaratheodoryLipschitzOn_clampedSIRField β γ h.1 h.2).forwardSol x₀
  else fun _ ↦ x₀

@[simp, grind =] theorem sirTraj_zero (β γ T : ℝ) (x₀ : EuclideanSpace ℝ (Fin 3)) (u : ℝ → ℝ) :
    sirTraj β γ T x₀ u 0 = x₀ := by
  classical simp only [sirTraj]; split_ifs with h
  · exact (isCaratheodoryLipschitzOn_clampedSIRField β γ h.1 h.2).forwardSol_initial x₀
  · rfl

private lemma sirTraj_mem_probSimplex_and_unclamped {β γ T : ℝ} {x₀ : EuclideanSpace ℝ (Fin 3)}
    {u : ℝ → ℝ} (hT : 0 ≤ T) (hγ : 0 ≤ γ) (hx₀ : x₀ ∈ probSimplex)
    (hu : IntegrableOn u (Icc 0 T)) :
    (∀ t ∈ Icc 0 T, sirTraj β γ T x₀ u t ∈ probSimplex) ∧
      IsCaratheodorySIRSolution β γ T u x₀ (sirTraj β γ T x₀ u) := by
  have hc := isCaratheodoryLipschitzOn_clampedSIRField β γ hT hu
  have htraj_eq : sirTraj β γ T x₀ u = hc.forwardSol x₀ := by classical simp [sirTraj, hT, hu]
  let x := hc.forwardSol x₀
  have hx0 : x 0 = x₀ := hc.forwardSol_initial x₀
  have hx_ac : AbsolutelyContinuousOnInterval x 0 T :=
    hc.absolutelyContinuousOnInterval_forwardSol x₀
  have hx_ae : ∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt x (clampedSIRField β γ u t (x t)) t :=
    hc.ae_hasDerivAt_forwardSol x₀
  have hcoord_ac (i : Fin 3) : AbsolutelyContinuousOnInterval (fun t ↦ x t i) 0 T :=
    (coordCLM i).lipschitzWith.comp_absolutelyContinuousOnInterval hx_ac
  have hcoord_ae (i : Fin 3) : ∀ᵐ t ∂volume.restrict (Icc 0 T),
      HasDerivAt (fun s ↦ x s i) (clampedSIRField β γ u t (x t) i) t :=
    hx_ae.mono fun t ht ↦ (coordCLM i).hasFDerivAt.comp_hasDerivAt t ht
  have hx0_nn := nonneg_of_ac_ae_deriv_mul_projIcc
    (c := fun t ↦ -β * (1 - u t) * (Set.projIcc 0 1 zero_le_one (x t 1) : ℝ))
    hT (hx0.symm ▸ hx₀.1) (hcoord_ac 0) ((hcoord_ae 0).mono fun t ht ↦ ht.congr_deriv (by
      simp only [clampedSIRField, sirField_apply_zero, ODE.clampCube_apply]; ring))
  have hx1_nn := nonneg_of_ac_ae_deriv_mul_projIcc
    (c := fun t ↦ β * (1 - u t) * (Set.projIcc 0 1 zero_le_one (x t 0) : ℝ) - γ)
    hT (hx0.symm ▸ hx₀.2.1) (hcoord_ac 1) ((hcoord_ae 1).mono fun t ht ↦ ht.congr_deriv (by
      simp only [clampedSIRField, sirField_apply_one, ODE.clampCube_apply]; ring))
  have hx2_nn : ∀ t ∈ Icc 0 T, 0 ≤ x t 2 := by
    have hg_cont : ContinuousOn
        (fun s ↦ γ * (ODE.clampCube (zero_le_one : (0 : ℝ) ≤ 1) (x s)) 1) (Icc 0 T) :=
      continuousOn_const.mul ((coordCLM 1).continuous.comp_continuousOn
        ((ODE.continuous_clampCube zero_le_one).comp_continuousOn (hc.continuousOn_forwardSol x₀)))
    have hiff := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      hT hg_cont.integrableOn_Icc).mp ⟨hcoord_ac 2, hcoord_ae 2⟩
    intro t ht; rw [hiff t ht, hx0]
    exact add_nonneg hx₀.2.2.1 (intervalIntegral.integral_nonneg ht.1 fun s _ ↦
      mul_nonneg hγ ((ODE.clampCube_mem_boxCube zero_le_one (x s) 1).1))
  have hsum_one : ∀ t ∈ Icc 0 T, x t 0 + x t 1 + x t 2 = 1 := by
    let m : ℝ → ℝ := fun t ↦ x t 0 + x t 1 + x t 2
    have hm_ac : AbsolutelyContinuousOnInterval m 0 T :=
      (((hcoord_ac 0).add (hcoord_ac 1)).add (hcoord_ac 2)).congr fun _ _ ↦ rfl
    have hm_ae : ∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt m 0 t := by
      filter_upwards [hcoord_ae 0, hcoord_ae 1, hcoord_ae 2] with t h0 h1 h2
      exact ((h0.add h1).add h2).congr_deriv (sum_coords_sirField β γ _ (u t))
    have hiff := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      hT (integrableOn_zero (μ := volume))).mp ⟨hm_ac, hm_ae⟩
    intro t ht; simpa only [m, hx0, hx₀.2.2.2, intervalIntegral.integral_zero, add_zero] using
      hiff t ht
  have hmem : ∀ t ∈ Icc 0 T, x t ∈ probSimplex :=
    fun t ht ↦ ⟨hx0_nn t ht, hx1_nn t ht, hx2_nn t ht, hsum_one t ht⟩
  rw [htraj_eq]; refine ⟨hmem, hx0, hx_ac, ?_⟩
  filter_upwards [hx_ae, ae_restrict_mem measurableSet_Icc] with t hd ht
  have hunclamp : clampedSIRField β γ u t (x t) = sirField β γ (x t) (u t) := by
    simp only [clampedSIRField,
      ODE.clampCube_eq_self zero_le_one (probSimplex_subset_boxCube (hmem t ht))]
  exact hd.congr_deriv hunclamp

/-- **Global Carathéodory existence on `[0, T]`** for `0 ≤ T`, `0 ≤ γ`, `x₀ ∈ probSimplex`, and
`u ∈ L¹[0, T]`. -/
theorem isCaratheodorySIRSolution_sirTraj {β γ T : ℝ} {x₀ : EuclideanSpace ℝ (Fin 3)}
    {u : ℝ → ℝ} (hT : 0 ≤ T) (hγ : 0 ≤ γ) (hx₀ : x₀ ∈ probSimplex)
    (hu : IntegrableOn u (Icc 0 T)) :
    IsCaratheodorySIRSolution β γ T u x₀ (sirTraj β γ T x₀ u) :=
  (sirTraj_mem_probSimplex_and_unclamped hT hγ hx₀ hu).2

theorem sirTraj_mem_probSimplex {β γ T : ℝ} {x₀ : EuclideanSpace ℝ (Fin 3)}
    {u : ℝ → ℝ} (hT : 0 ≤ T) (hγ : 0 ≤ γ) (hx₀ : x₀ ∈ probSimplex)
    (hu : IntegrableOn u (Icc 0 T)) :
    ∀ t ∈ Icc 0 T, sirTraj β γ T x₀ u t ∈ probSimplex :=
  (sirTraj_mem_probSimplex_and_unclamped hT hγ hx₀ hu).1

/-- **Global Carathéodory uniqueness on `[0, T]`** for trajectories starting in `probSimplex`. -/
theorem eqOn_sirTraj_of_isCaratheodorySIRSolution {β γ T : ℝ} {x₀ : EuclideanSpace ℝ (Fin 3)}
    {u : ℝ → ℝ} {y : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hT : 0 ≤ T) (hγ : 0 ≤ γ) (hx₀ : x₀ ∈ probSimplex) (hu : IntegrableOn u (Icc 0 T))
    (hy : IsCaratheodorySIRSolution β γ T u x₀ y) :
    EqOn y (sirTraj β γ T x₀ u) (Icc 0 T) := by
  have hc := isCaratheodoryLipschitzOn_clampedSIRField β γ hT hu
  have htraj_eq : sirTraj β γ T x₀ u = hc.forwardSol x₀ := by classical simp [sirTraj, hT, hu]
  rw [htraj_eq]
  have hy_mem := mem_probSimplex_of_isCaratheodorySIRSolution hT hγ hu hx₀ hy
  have hy_int := hy.eq_add_intervalIntegral hT hu
  refine hc.eqOn_forwardSol_of_eq_add_intervalIntegral (hy.continuousOn hT) fun t ht ↦ ?_
  rw [hy_int t ht]; congr 1
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  have hs' : s ∈ Icc 0 T := ⟨(uIcc_of_le ht.1 ▸ hs).1, (uIcc_of_le ht.1 ▸ hs).2.trans ht.2⟩
  simp only [clampedSIRField,
    ODE.clampCube_eq_self zero_le_one (probSimplex_subset_boxCube (hy_mem s hs'))]

/-- **Global classical existence on `[0, T]`** when `u` is continuous on `[0, T]`. -/
theorem isClassicalSIRSolution_sirTraj {β γ T : ℝ} {x₀ : EuclideanSpace ℝ (Fin 3)}
    {u : ℝ → ℝ} (hT : 0 ≤ T) (hγ : 0 ≤ γ) (hx₀ : x₀ ∈ probSimplex)
    (hu : ContinuousOn u (Icc 0 T)) :
    IsClassicalSIRSolution β γ T u x₀ (sirTraj β γ T x₀ u) :=
  (isCaratheodorySIRSolution_sirTraj hT hγ hx₀ hu.integrableOn_Icc).isClassicalSIRSolution hT hu

/-- **Global classical uniqueness on `[0, T]`** when `u` is continuous on `[0, T]`. -/
theorem eqOn_sirTraj_of_isClassicalSIRSolution {β γ T : ℝ} {x₀ : EuclideanSpace ℝ (Fin 3)}
    {u : ℝ → ℝ} {y : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hT : 0 ≤ T) (hγ : 0 ≤ γ) (hx₀ : x₀ ∈ probSimplex) (hu : ContinuousOn u (Icc 0 T))
    (hy : IsClassicalSIRSolution β γ T u x₀ y) :
    EqOn y (sirTraj β γ T x₀ u) (Icc 0 T) :=
  eqOn_sirTraj_of_isCaratheodorySIRSolution hT hγ hx₀ hu.integrableOn_Icc
    (hy.isCaratheodorySIRSolution hT hu.integrableOn_Icc)

/-- Canonical global half-line SIR trajectory on `[0, ∞)` glued coherently from `sirTraj`. -/
noncomputable def sirHalfLineTraj (β γ : ℝ) (x₀ : EuclideanSpace ℝ (Fin 3)) (u : ℝ → ℝ)
    (t : ℝ) : EuclideanSpace ℝ (Fin 3) := sirTraj β γ (max t 0 + 1) x₀ u t

private lemma sirTraj_congr_horizon (β γ : ℝ) {T₁ T₂ : ℝ} {x₀ : EuclideanSpace ℝ (Fin 3)}
    {u : ℝ → ℝ} (hγ : 0 ≤ γ) (hx₀ : x₀ ∈ probSimplex) (hu : LocallyIntegrableOn u (Ici 0))
    (hT₁ : 0 ≤ T₁) (hT₂ : 0 ≤ T₂) {s : ℝ} (hs1 : s ∈ Icc 0 T₁) (hs2 : s ∈ Icc 0 T₂) :
    sirTraj β γ T₁ x₀ u s = sirTraj β γ T₂ x₀ u s := by
  let T := max T₁ T₂
  have hT : 0 ≤ T := hT₁.trans (le_max_left T₁ T₂)
  have hu_int (R : ℝ) : IntegrableOn u (Icc 0 R) :=
    (hu.mono_set Icc_subset_Ici_self).integrableOn_isCompact isCompact_Icc
  have hsolT := isCaratheodorySIRSolution_sirTraj (β := β) hT hγ hx₀ (hu_int T)
  exact (eqOn_sirTraj_of_isCaratheodorySIRSolution hT₁ hγ hx₀ (hu_int T₁)
    (hsolT.mono hT₁ (le_max_left T₁ T₂)) hs1).symm.trans
    (eqOn_sirTraj_of_isCaratheodorySIRSolution hT₂ hγ hx₀ (hu_int T₂)
      (hsolT.mono hT₂ (le_max_right T₁ T₂)) hs2)

/-- **Global half-line classical existence** for continuous controls on `[0, ∞)`. -/
theorem isHalfLineSIRSolution_sirHalfLineTraj {β γ : ℝ} {x₀ : EuclideanSpace ℝ (Fin 3)}
    {u : ℝ → ℝ} (hγ : 0 ≤ γ) (hx₀ : x₀ ∈ probSimplex) (hu : ContinuousOn u (Ici 0)) :
    IsHalfLineSIRSolution β γ u x₀ (sirHalfLineTraj β γ x₀ u) := by
  have hu_loc : LocallyIntegrableOn u (Ici 0) := hu.locallyIntegrableOn measurableSet_Ici
  refine ⟨by simp [sirHalfLineTraj], fun t ht ↦ ?_⟩
  have ht0 : 0 ≤ t := ht
  have hT : 0 ≤ t + 1 := by linarith
  have hsol := isClassicalSIRSolution_sirTraj (β := β) (γ := γ) (T := t + 1) hT hγ hx₀
    (hu.mono Icc_subset_Ici_self)
  have heqOn : EqOn (sirHalfLineTraj β γ x₀ u) (sirTraj β γ (t + 1) x₀ u) (Icc 0 (t + 1)) :=
    fun s hs ↦ sirTraj_congr_horizon β γ hγ hx₀ hu_loc (by positivity) hT
      ⟨hs.1, by linarith [le_max_left s 0]⟩ hs
  have hd_icc : HasDerivWithinAt (sirHalfLineTraj β γ x₀ u)
      (sirField β γ (sirHalfLineTraj β γ x₀ u t) (u t)) (Icc 0 (t + 1)) t := by
    have hd := (hsol.2.2 t ⟨ht0, by linarith⟩).congr heqOn (heqOn ⟨ht0, by linarith⟩)
    rwa [← heqOn ⟨ht0, by linarith⟩] at hd
  refine hd_icc.mono_of_mem_nhdsWithin ?_
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Iio_mem_nhds (lt_add_one t))] with s hs1 hs2
  exact ⟨hs1, le_of_lt hs2⟩

/-- Existence of a global `[0, ∞)` classical SIR trajectory staying in `probSimplex`. -/
theorem exists_isHalfLineSIRSolution {β γ : ℝ} {x₀ : EuclideanSpace ℝ (Fin 3)}
    {u : ℝ → ℝ} (hγ : 0 ≤ γ) (hx₀ : x₀ ∈ probSimplex) (hu : ContinuousOn u (Ici 0)) :
    ∃ x : ℝ → EuclideanSpace ℝ (Fin 3),
      IsHalfLineSIRSolution β γ u x₀ x ∧ ∀ t ≥ 0, x t ∈ probSimplex :=
  ⟨sirHalfLineTraj β γ x₀ u, isHalfLineSIRSolution_sirHalfLineTraj hγ hx₀ hu,
    mem_probSimplex_of_isHalfLineSIRSolution hγ (hu.locallyIntegrableOn measurableSet_Ici) hx₀
      (isHalfLineSIRSolution_sirHalfLineTraj hγ hx₀ hu)⟩

/-- **Global half-line uniqueness** for continuous controls on `[0, ∞)`. -/
theorem eqOn_of_isHalfLineSIRSolution {β γ : ℝ} {x₀ : EuclideanSpace ℝ (Fin 3)}
    {u : ℝ → ℝ} {x y : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hγ : 0 ≤ γ) (hx₀ : x₀ ∈ probSimplex) (hu : ContinuousOn u (Ici 0))
    (hx : IsHalfLineSIRSolution β γ u x₀ x) (hy : IsHalfLineSIRSolution β γ u x₀ y) :
    EqOn x y (Ici 0) := fun t ht ↦
  (eqOn_sirTraj_of_isClassicalSIRSolution ht hγ hx₀ (hu.mono Icc_subset_Ici_self)
    (hx.isClassicalSIRSolution t) ⟨ht, le_rfl⟩).trans
  (eqOn_sirTraj_of_isClassicalSIRSolution ht hγ hx₀ (hu.mono Icc_subset_Ici_self)
    (hy.isClassicalSIRSolution t) ⟨ht, le_rfl⟩).symm

end TrajectoriesAndWellPosedness

/-! ### Reproduction number, objective functionals, and quadratic exceeding-one phenomenon -/

section ObjectivesAndContainment

/-- Basic reproduction number `ℜ₀ = β / γ`. -/
@[expose] noncomputable def basicReprodNum (β γ : ℝ) : ℝ := β / γ
theorem basicReprodNum_def (β γ : ℝ) : basicReprodNum β γ = β / γ := rfl

/-- Factored infectious growth rate `f₂(x, u) = ((β / γ) (1 - u) S - 1) γ I` when `γ ≠ 0`. -/
theorem sirField_infectious_eq_reprod {β γ : ℝ} (hγ : γ ≠ 0)
    (x : EuclideanSpace ℝ (Fin 3)) (u : ℝ) :
    sirField β γ x u 1 = (basicReprodNum β γ * (1 - u) * x 0 - 1) * γ * x 1 := by
  simp only [sirField_apply_one, basicReprodNum_def]; field_simp [hγ]

private lemma coord_sub_eq_intervalIntegral {β γ T : ℝ} {u : ℝ → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 3)} {x : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hu : IntegrableOn u (Icc 0 T)) (hx : IsCaratheodorySIRSolution β γ T u x₀ x)
    (i : Fin 3) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc 0 T) (ht₂ : t₂ ∈ Icc 0 T) (h12 : t₁ ≤ t₂) :
    x t₂ i - x t₁ i = ∫ s in t₁..t₂, sirField β γ (x s) (u s) i := by
  have hT : 0 ≤ T := ht₁.1.trans ht₁.2
  have hf_int := integrableOn_sirField_of_continuousOn β γ hu (hx.continuousOn hT)
  have hfi_int : IntegrableOn (fun s ↦ sirField β γ (x s) (u s) i) (Icc 0 T) :=
    (coordCLM i).integrable_comp hf_int
  have hsol := hx.eq_add_intervalIntegral hT hu
  have hcomm (r : ℝ) (hr : r ∈ Icc 0 T) :
      (∫ s in 0..r, sirField β γ (x s) (u s)) i = ∫ s in 0..r, sirField β γ (x s) (u s) i :=
    ((coordCLM i).intervalIntegral_comp_comm
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
        (hf_int.mono_set (Icc_subset_Icc_right hr.2)))).symm
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    ((intervalIntegrable_iff_integrableOn_Icc_of_le ht₁.1).mpr
      (hfi_int.mono_set (Icc_subset_Icc_right ht₁.2)))
    ((intervalIntegrable_iff_integrableOn_Icc_of_le h12).mpr
      (hfi_int.mono_set (Icc_subset_Icc ht₁.1 ht₂.2)))
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v i) (hsol t₁ ht₁)
  have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v i) (hsol t₂ ht₂)
  simp only [PiLp.add_apply] at h1 h2
  rw [hcomm t₁ ht₁] at h1; rw [hcomm t₂ ht₂, ← hsplit] at h2; linarith

/-- Under any `L¹` control `u(t) ≤ 1` with `0 ≤ β` and `0 ≤ γ`, `t ↦ S(t)` is antitone on
`[0, T]`. -/
theorem antitoneOn_susceptible_of_le_one {β γ T : ℝ} {u : ℝ → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 3)} {x : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hu_int : IntegrableOn u (Icc 0 T))
    (hu_le : ∀ t ∈ Icc 0 T, u t ≤ 1) (hx₀ : x₀ ∈ probSimplex)
    (hx : IsCaratheodorySIRSolution β γ T u x₀ x) :
    AntitoneOn (fun t ↦ x t 0) (Icc 0 T) := by
  intro t₁ ht₁ t₂ ht₂ h12
  have hT : 0 ≤ T := ht₁.1.trans ht₁.2
  have hmem := mem_probSimplex_of_isCaratheodorySIRSolution hT hγ hu_int hx₀ hx
  have hf0_int : IntegrableOn (fun s ↦ sirField β γ (x s) (u s) 0) (Icc 0 T) :=
    (coordCLM 0).integrable_comp (integrableOn_sirField_of_continuousOn β γ hu_int
      (hx.continuousOn hT))
  have hdiff := coord_sub_eq_intervalIntegral hu_int hx 0 ht₁ ht₂ h12
  have hint : (∫ s in t₁..t₂, sirField β γ (x s) (u s) 0) ≤ 0 := by
    rw [← intervalIntegral.integral_zero (a := t₁) (b := t₂)]
    refine intervalIntegral.integral_mono_on h12
      ((intervalIntegrable_iff_integrableOn_Icc_of_le h12).mpr
        (hf0_int.mono_set (Icc_subset_Icc ht₁.1 ht₂.2))) intervalIntegrable_const fun s hs ↦ ?_
    have hsT : s ∈ Icc 0 T := ⟨ht₁.1.trans hs.1, hs.2.trans ht₂.2⟩
    have hnn : 0 ≤ β * (1 - u s) * x s 0 * x s 1 :=
      mul_nonneg (mul_nonneg (mul_nonneg hβ (sub_nonneg.mpr (hu_le s hsT))) (hmem s hsT).1)
        (hmem s hsT).2.1
    simp only [sirField_apply_zero]; linarith
  linarith

/-- **Containment when `β S(0) / γ < 1`**: for `0 < β`, `0 < γ`, `u ∈ 𝒰`, and `x₀ ∈ probSimplex`,
the infectious fraction `t ↦ I(t)` is antitone on `[0, T]`. -/
theorem antitoneOn_infectious_of_reprod_lt_one {β γ T : ℝ} {u : ℝ → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 3)} {x : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hβ : 0 < β) (hγ : 0 < γ) (hu : IsAdmissibleControl T u) (hx₀ : x₀ ∈ probSimplex)
    (hR₀ : β * x₀ 0 / γ < 1) (hx : IsCaratheodorySIRSolution β γ T u x₀ x) :
    AntitoneOn (fun t ↦ x t 1) (Icc 0 T) := by
  intro t₁ ht₁ t₂ ht₂ h12
  have hT : 0 ≤ T := ht₁.1.trans ht₁.2
  have hmem := mem_probSimplex_of_isAdmissibleControl_caratheodory hT hγ.le hu hx₀ hx
  have hS_anti := antitoneOn_susceptible_of_le_one hβ.le hγ.le hu.integrableOn
    (fun s hs ↦ (hu.lt_one hs).le) hx₀ hx
  have hf1_int : IntegrableOn (fun s ↦ sirField β γ (x s) (u s) 1) (Icc 0 T) :=
    (coordCLM 1).integrable_comp (integrableOn_sirField_of_continuousOn β γ hu.integrableOn
      (hx.continuousOn hT))
  have hdiff := coord_sub_eq_intervalIntegral hu.integrableOn hx 1 ht₁ ht₂ h12
  have hβS₀ : β * x₀ 0 < γ := (div_lt_one hγ).mp hR₀
  have hint : (∫ s in t₁..t₂, sirField β γ (x s) (u s) 1) ≤ 0 := by
    rw [← intervalIntegral.integral_zero (a := t₁) (b := t₂)]
    refine intervalIntegral.integral_mono_on h12
      ((intervalIntegrable_iff_integrableOn_Icc_of_le h12).mpr
        (hf1_int.mono_set (Icc_subset_Icc ht₁.1 ht₂.2))) intervalIntegrable_const fun s hs ↦ ?_
    have hsT : s ∈ Icc 0 T := ⟨ht₁.1.trans hs.1, hs.2.trans ht₂.2⟩
    have hSs_le : x s 0 ≤ x₀ 0 := by rw [← hx.1]; exact hS_anti ⟨le_rfl, hT⟩ hsT hsT.1
    have hrate_le : β * (1 - u s) * x s 0 ≤ β * x₀ 0 := calc
      β * (1 - u s) * x s 0 ≤ β * 1 * x s 0 := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by linarith [hu.nonneg hsT]) hβ.le) (hmem s hsT).1
      _ ≤ β * x₀ 0 := by linarith [mul_le_mul_of_nonneg_left hSs_le hβ.le]
    simpa only [sirField_apply_one, sub_mul] using
      mul_nonpos_of_nonpos_of_nonneg (by linarith : β * (1 - u s) * x s 0 - γ ≤ 0) (hmem s hsT).2.1
  linarith

/-- Running-incidence objective `J_run(x, u) = ∫₀ᵀ (β (1 - u(t)) S(t) I(t) + λ c(u(t))) dt`. -/
@[expose] noncomputable def sirObjectiveRunning (β lam T : ℝ) (c : ℝ → ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin 3)) (u : ℝ → ℝ) : ℝ :=
  ∫ t in 0..T, (β * (1 - u t) * x t 0 * x t 1 + lam * c (u t))

theorem sirObjectiveRunning_def (β lam T : ℝ) (c : ℝ → ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin 3)) (u : ℝ → ℝ) :
    sirObjectiveRunning β lam T c x u =
      ∫ t in 0..T, (β * (1 - u t) * x t 0 * x t 1 + lam * c (u t)) := rfl

/-- Bolza cumulative-incidence objective `J(x, u) = S(0) - S(T) + λ ∫₀ᵀ c(u(t)) dt`. -/
@[expose] noncomputable def sirObjective (lam T : ℝ) (c : ℝ → ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin 3)) (u : ℝ → ℝ) : ℝ :=
  x 0 0 - x T 0 + lam * ∫ t in 0..T, c (u t)

theorem sirObjective_def (lam T : ℝ) (c : ℝ → ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin 3)) (u : ℝ → ℝ) :
    sirObjective lam T c x u = x 0 0 - x T 0 + lam * ∫ t in 0..T, c (u t) := rfl

/-- **Equivalence of running-incidence and Bolza cumulative-incidence objectives** on `[0, T]`. -/
theorem sirObjectiveRunning_eq_sirObjective {β γ lam T : ℝ} {c : ℝ → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 3)} {x : ℝ → EuclideanSpace ℝ (Fin 3)} {u : ℝ → ℝ}
    (hT : 0 ≤ T) (hu : IntegrableOn u (Icc 0 T))
    (hcu : IntegrableOn (fun t ↦ c (u t)) (Icc 0 T))
    (hx : IsCaratheodorySIRSolution β γ T u x₀ x) :
    sirObjectiveRunning β lam T c x u = sirObjective lam T c x u := by
  have hf0_int : IntegrableOn (fun t ↦ sirField β γ (x t) (u t) 0) (Icc 0 T) :=
    (coordCLM 0).integrable_comp (integrableOn_sirField_of_continuousOn β γ hu
      (hx.continuousOn hT))
  have hinc_int : IntervalIntegrable (fun t ↦ β * (1 - u t) * x t 0 * x t 1) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr
      (hf0_int.neg.congr (ae_restrict_of_forall_mem measurableSet_Icc fun _ _ ↦ by
        simp only [Pi.neg_apply, sirField_apply_zero]; ring))
  have hcost_int : IntervalIntegrable (fun t ↦ lam * c (u t)) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr (hcu.const_mul lam)
  have hdiff := coord_sub_eq_intervalIntegral hu hx 0 ⟨le_rfl, hT⟩ ⟨hT, le_rfl⟩ hT
  have hinc_eq : (∫ t in 0..T, β * (1 - u t) * x t 0 * x t 1) = x 0 0 - x T 0 := by
    have hneg : (fun t ↦ β * (1 - u t) * x t 0 * x t 1) =
        fun t ↦ -sirField β γ (x t) (u t) 0 := by ext t; simp only [sirField_apply_zero]; ring
    rw [hneg, intervalIntegral.integral_neg]; linarith
  rw [sirObjectiveRunning_def, intervalIntegral.integral_add hinc_int hcost_int, hinc_eq,
    intervalIntegral.integral_const_mul, sirObjective_def]

theorem sirObjectiveRunning_eq_sirObjective_of_isClassical {β γ lam T : ℝ} {c : ℝ → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 3)} {x : ℝ → EuclideanSpace ℝ (Fin 3)} {u : ℝ → ℝ}
    (hT : 0 ≤ T) (hu : IntegrableOn u (Icc 0 T))
    (hcu : IntegrableOn (fun t ↦ c (u t)) (Icc 0 T))
    (hx : IsClassicalSIRSolution β γ T u x₀ x) :
    sirObjectiveRunning β lam T c x u = sirObjective lam T c x u :=
  sirObjectiveRunning_eq_sirObjective hT hu hcu (hx.isCaratheodorySIRSolution hT hu)

/-- Running-prevalence objective `J̃_run(x, u) = ∫₀ᵀ (I(t) + λ c(u(t))) dt`. -/
@[expose] noncomputable def sirPrevalenceObjectiveRunning (lam T : ℝ) (c : ℝ → ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin 3)) (u : ℝ → ℝ) : ℝ :=
  ∫ t in 0..T, (x t 1 + lam * c (u t))

theorem sirPrevalenceObjectiveRunning_def (lam T : ℝ) (c : ℝ → ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin 3)) (u : ℝ → ℝ) :
    sirPrevalenceObjectiveRunning lam T c x u = ∫ t in 0..T, (x t 1 + lam * c (u t)) := rfl

/-- Bolza cumulative-prevalence objective `J̃(x, u) = (R(T) - R(0)) / γ + λ ∫₀ᵀ c(u(t)) dt`. -/
@[expose] noncomputable def sirPrevalenceObjective (γ lam T : ℝ) (c : ℝ → ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin 3)) (u : ℝ → ℝ) : ℝ :=
  (x T 2 - x 0 2) / γ + lam * ∫ t in 0..T, c (u t)

theorem sirPrevalenceObjective_def (γ lam T : ℝ) (c : ℝ → ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin 3)) (u : ℝ → ℝ) :
    sirPrevalenceObjective γ lam T c x u = (x T 2 - x 0 2) / γ + lam * ∫ t in 0..T, c (u t) := rfl

/-- **Equivalence of running-prevalence and terminal-removed Bolza objectives** when `γ ≠ 0`. -/
theorem sirPrevalenceObjectiveRunning_eq_sirPrevalenceObjective {β γ lam T : ℝ} {c : ℝ → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 3)} {x : ℝ → EuclideanSpace ℝ (Fin 3)} {u : ℝ → ℝ}
    (hγ : γ ≠ 0) (hT : 0 ≤ T) (hcu : IntegrableOn (fun t ↦ c (u t)) (Icc 0 T))
    (hx : IsCaratheodorySIRSolution β γ T u x₀ x) :
    sirPrevalenceObjectiveRunning lam T c x u = sirPrevalenceObjective γ lam T c x u := by
  have hx1_int : IntervalIntegrable (fun t ↦ x t 1) volume 0 T :=
    ((coordCLM 1).continuous.comp_continuousOn (hx.continuousOn hT)).intervalIntegrable_of_Icc hT
  have hcost_int : IntervalIntegrable (fun t ↦ lam * c (u t)) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr (hcu.const_mul lam)
  have hrec := recovered_eq_add_integral hT hx T ⟨hT, le_rfl⟩; rw [← hx.1] at hrec
  have hint_I : (∫ t in 0..T, x t 1) = (x T 2 - x 0 2) / γ := by rw [eq_div_iff hγ]; linarith
  rw [sirPrevalenceObjectiveRunning_def, intervalIntegral.integral_add hx1_int hcost_int,
    hint_I, intervalIntegral.integral_const_mul, sirPrevalenceObjective_def]

theorem sirPrevalenceObjectiveRunning_eq_sirPrevalenceObjective_of_isClassical {β γ lam T : ℝ}
    {c : ℝ → ℝ} {x₀ : EuclideanSpace ℝ (Fin 3)} {x : ℝ → EuclideanSpace ℝ (Fin 3)} {u : ℝ → ℝ}
    (hγ : γ ≠ 0) (hT : 0 ≤ T) (hcu : IntegrableOn (fun t ↦ c (u t)) (Icc 0 T))
    (hx : IsClassicalSIRSolution β γ T u x₀ x) :
    sirPrevalenceObjectiveRunning lam T c x u = sirPrevalenceObjective γ lam T c x u := by
  have hx1_int : IntervalIntegrable (fun t ↦ x t 1) volume 0 T :=
    ((coordCLM 1).continuous.comp_continuousOn hx.2.1).intervalIntegrable_of_Icc hT
  have hcost_int : IntervalIntegrable (fun t ↦ lam * c (u t)) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr (hcu.const_mul lam)
  have hrec := recovered_eq_add_integral_of_isClassical hx T ⟨hT, le_rfl⟩; rw [← hx.1] at hrec
  have hint_I : (∫ t in 0..T, x t 1) = (x T 2 - x 0 2) / γ := by rw [eq_div_iff hγ]; linarith
  rw [sirPrevalenceObjectiveRunning_def, intervalIntegral.integral_add hx1_int hcost_int,
    hint_I, intervalIntegral.integral_const_mul, sirPrevalenceObjective_def]

/-- Under any `L¹` control satisfying `v(t) ≤ 1` on `[0, T]`, the quadratic-cost objective with
`c(u) = α u²` (`α, λ ≥ 0`) is nonnegative. -/
theorem sirObjective_quadratic_nonneg_of_le_one {α β γ lam T : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 3)} {y : ℝ → EuclideanSpace ℝ (Fin 3)} {v : ℝ → ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hlam : 0 ≤ lam) (hT : 0 ≤ T)
    (hx₀ : x₀ ∈ probSimplex) (hv_int : IntegrableOn v (Icc 0 T))
    (hv_le : ∀ t ∈ Icc 0 T, v t ≤ 1) (hy : IsCaratheodorySIRSolution β γ T v x₀ y) :
    0 ≤ sirObjective lam T (fun u ↦ α * u ^ 2) y v := by
  have hS_le :=
    antitoneOn_susceptible_of_le_one hβ hγ hv_int hv_le hx₀ hy ⟨le_rfl, hT⟩ ⟨hT, le_rfl⟩ hT
  rw [sirObjective_def]
  exact add_nonneg (sub_nonneg.mpr hS_le) (mul_nonneg hlam
    (intervalIntegral.integral_nonneg hT fun _ _ ↦ mul_nonneg hα (sq_nonneg _)))

/-- **Unconstrained quadratic-cost phenomenon (`u(t) > 1` and `S'(t) > 0`)**: for `c(u) = α u²`
(`α > 0`), `β > 0`, `γ ≥ 0`, `T > 0`, and `x₀ ∈ probSimplex` with `S(0) > 0` and `I(0) > 0`, the
constant super-unit control `u ≡ 2 > 1` yields a classical simplex trajectory `x` on `[0, T]` with
`S'(t) > 0` on `[0, T]` (`S(T) > S(0)`), and for all `0 < λ < Λ₀` (`Λ₀ > 0`),
`J(x, 2) < 0 ≤ J(y, v)` for every `L¹` trajectory `(y, v)` satisfying `v(t) ≤ 1` on `[0, T]`. -/
theorem exists_quadratic_control_gt_one_strictly_better {α β γ T : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 3)}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 ≤ γ) (hT : 0 < T)
    (hx₀ : x₀ ∈ probSimplex) (hS₀ : 0 < x₀ 0) (hI₀ : 0 < x₀ 1) :
    ∃ (u_gt : ℝ → ℝ) (x : ℝ → EuclideanSpace ℝ (Fin 3)) (Λ₀ : ℝ),
      (∀ t ∈ Icc 0 T, 1 < u_gt t) ∧ IsClassicalSIRSolution β γ T u_gt x₀ x ∧
      (∀ t ∈ Icc 0 T, x t ∈ probSimplex) ∧
      (∀ t ∈ Icc 0 T, 0 < sirField β γ (x t) (u_gt t) 0) ∧ x 0 0 < x T 0 ∧ 0 < Λ₀ ∧
      ∀ lam ∈ Ioo 0 Λ₀,
        sirObjectiveRunning β lam T (fun u ↦ α * u ^ 2) x u_gt =
          sirObjective lam T (fun u ↦ α * u ^ 2) x u_gt ∧
        sirObjective lam T (fun u ↦ α * u ^ 2) x u_gt < 0 ∧
        ∀ (y : ℝ → EuclideanSpace ℝ (Fin 3)) (v : ℝ → ℝ),
          IntegrableOn v (Icc 0 T) → (∀ t ∈ Icc 0 T, v t ≤ 1) →
          IsCaratheodorySIRSolution β γ T v x₀ y →
          sirObjective lam T (fun u ↦ α * u ^ 2) x u_gt <
            sirObjective lam T (fun u ↦ α * u ^ 2) y v := by
  let u_gt : ℝ → ℝ := fun _ ↦ 2
  let x : ℝ → EuclideanSpace ℝ (Fin 3) := sirTraj β γ T x₀ u_gt
  have hu_int : IntegrableOn u_gt (Icc 0 T) := continuousOn_const.integrableOn_Icc
  have hx_class := isClassicalSIRSolution_sirTraj (β := β) (u := u_gt) hT.le hγ hx₀
    continuousOn_const
  have hx_car := isCaratheodorySIRSolution_sirTraj (β := β) hT.le hγ hx₀ hu_int
  have hderiv_pos : ∀ t ∈ Icc 0 T, 0 < sirField β γ (x t) (u_gt t) 0 := fun t ht ↦ by
    rw [show sirField β γ (x t) (u_gt t) 0 = β * x t 0 * x t 1 by
      simp only [u_gt, sirField_apply_zero]; ring]
    exact mul_pos (mul_pos hβ ((susceptible_pos_iff hT.le hu_int hx_car ht).mp hS₀))
      ((infectious_pos_iff hT.le hu_int hx_car ht).mp hI₀)
  have hS0_lt_ST : x 0 0 < x T 0 := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 T)
      ((coordCLM 0).continuous.comp_continuousOn hx_class.2.1) (fun t ht ↦ ?_)
      (fun t ht ↦ hderiv_pos t (interior_subset ht)) ⟨le_rfl, hT.le⟩ ⟨hT.le, le_rfl⟩ hT
    rw [interior_Icc] at ht
    exact ((coordCLM 0).hasFDerivAt.comp_hasDerivAt t
      ((hx_class.2.2 t (Ioo_subset_Icc_self ht)).hasDerivAt
        (Icc_mem_nhds ht.1 ht.2))).hasDerivWithinAt
  let Λ₀ : ℝ := (x T 0 - x 0 0) / (4 * α * T)
  have hden_pos : 0 < 4 * α * T := by positivity
  refine ⟨u_gt, x, Λ₀, fun _ _ ↦ by norm_num [u_gt], hx_class,
    sirTraj_mem_probSimplex (β := β) hT.le hγ hx₀ hu_int, hderiv_pos, hS0_lt_ST,
    div_pos (sub_pos.mpr hS0_lt_ST) hden_pos, fun lam hlam ↦ ?_⟩
  have hrun_eq := sirObjectiveRunning_eq_sirObjective (lam := lam) (c := fun u ↦ α * u ^ 2)
    hT.le hu_int ((continuousOn_const (c := α * (2 : ℝ) ^ 2)).integrableOn_Icc) hx_car
  have hobj_lt_zero : sirObjective lam T (fun u ↦ α * u ^ 2) x u_gt < 0 := by
    have hlam_mul : lam * (4 * α * T) < x T 0 - x 0 0 := (lt_div_iff₀ hden_pos).mp hlam.2
    rw [sirObjective_def]; dsimp only [u_gt]
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; linarith
  exact ⟨hrun_eq, hobj_lt_zero, fun y v hv_int hv_le hy ↦ hobj_lt_zero.trans_le
    (sirObjective_quadratic_nonneg_of_le_one hα.le hβ.le hγ hlam.1.le hT.le hx₀ hv_int hv_le hy)⟩

end ObjectivesAndContainment
end Papers.arxiv_2311_05738
end
