module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julien Walden Huang, Stephen Roberts,
   Jan-Peter Calliess, "Lipschitz Interpolation: Non-parametric Convergence under Bounded
   Stochastic Noise", arXiv:2310.07039, https://arxiv.org/abs/2310.07039. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Julien Walden Huang, Stephen Roberts, and Jan-Peter Calliess, "Lipschitz Interpolation:
Non-parametric Convergence under Bounded Stochastic Noise", arXiv:2310.07039 (v1),
https://arxiv.org/abs/2310.07039. Original paper copyright (c) 2023 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See Papers/arxiv_2310_07039/README.md.
-/

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Core Definitions, Noise/Sampling Assumptions, and Envelope Bounds

Core mathematical objects, assumptions, predictors, deterministic envelope inequalities, and
concrete distribution examples for Lipschitz interpolation under bounded stochastic noise.

## Main declarations

- `Papers.arxiv_2310_07039.bestLipschitzOn`,
  `Papers.arxiv_2310_07039.lipschitzOnWith_bestLipschitzOn`: best Lipschitz constant $L^*$ on
  a subset $\mathcal{X}$.
- `Papers.arxiv_2310_07039.lipschitzCeiling`, `Papers.arxiv_2310_07039.lipschitzFloor`,
  `Papers.arxiv_2310_07039.lipschitzInterp`: Lipschitz interpolation predictors
  $\mathfrak{u}_n, \mathfrak{l}_n, \hat{f}_n$.
- `Papers.arxiv_2310_07039.altLipschitzCeiling`, `Papers.arxiv_2310_07039.altLipschitzFloor`,
  `Papers.arxiv_2310_07039.asymLipschitzCeiling`,
  `Papers.arxiv_2310_07039.asymLipschitzFloor`: worst-case feasible systems set bounds
  $\tilde{\mathfrak{u}}_n, \tilde{\mathfrak{l}}_n$ and asymmetric-noise counterparts.
- `Papers.arxiv_2310_07039.lackiLipConst`: LACKI data-driven Lipschitz constant estimator $L(n)$.
- `Papers.arxiv_2310_07039.multiLipschitzCeiling`,
  `Papers.arxiv_2310_07039.multiLipschitzFloor`,
  `Papers.arxiv_2310_07039.multiLipschitzInterp`: component-wise multi-dimensional predictors.
- `Papers.arxiv_2310_07039.IsGeneralNoise`, `Papers.arxiv_2310_07039.IsBoundaryNoise`,
  `Papers.arxiv_2310_07039.IsMultiNoise`, `Papers.arxiv_2310_07039.IsUniformlyDense`,
  `Papers.arxiv_2310_07039.haarPiLp`, `Papers.arxiv_2310_07039.HasRegularBallGeom`,
  `Papers.arxiv_2310_07039.HasBoundedBelowDensity`: noise, Haar measure, and sampling
  assumptions.
- `Papers.arxiv_2310_07039.abs_lipschitzInterp_sub_le`,
  `Papers.arxiv_2310_07039.lipschitzInterp_lipschitzOnWith`,
  `Papers.arxiv_2310_07039.lackiLipConst_le_bestLipschitzOn`: deterministic envelope and
  Lipschitz-regularity inequalities.
- `Papers.arxiv_2310_07039.isBoundaryNoise_of_uniform`,
  `Papers.arxiv_2310_07039.isBoundaryNoise_of_truncatedGaussian`: concrete noise verification
  for uniform, truncated Gaussian, and bounded-away-from-zero densities with $\eta = 1$.

## Source correspondence

- `\label{def:KILsimplified}` (`autosam.tex`): `lipschitzCeiling`, `lipschitzFloor`,
  `lipschitzInterp`.
- `\label{rem:alt}` (`autosam.tex`): `altLipschitzCeiling`, `altLipschitzFloor`,
  `asymLipschitzCeiling`, `asymLipschitzFloor`.
- `\label{ass:noise lip simple}` (`autosam.tex`): `IsGeneralNoise`.
- `\label{ass:noise lip}` (`autosam.tex`): `IsBoundaryNoise`.
- `\label{example:noise}` (`autosam.tex`): `isBoundaryNoise_of_uniform`,
  `isBoundaryNoise_of_truncatedGaussian`, `isBoundaryNoise_of_density_bounded_below`.
- `\label{def: unif dense}` (`autosam.tex`): `IsUniformlyDense`.
- `\label{ass: input space2}` (`autosam.tex`): `HasRegularBallGeom`,
  `hasRegularBallGeom_unitCube`.
- `\label{ass:sampling}` (`autosam.tex`): `HasBoundedBelowDensity`.
- `\label{def:LACKI rule}` (`autosam.tex`): `lackiLipConst`.
- `\label{def:KILmulti}` (`autosam.tex`): `multiLipschitzCeiling`, `multiLipschitzFloor`,
  `multiLipschitzInterp`.
- `\label{ass:noise lip2}` (`autosam.tex`): `IsMultiNoise`.

## Formalization Notes

None in this module.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2310_07039

/-! ### Best Lipschitz Constant on a Subset -/

section BestLipschitz

variable {X : Type*} [PseudoMetricSpace X]

/-- The best (minimal) nonnegative Lipschitz constant `L*` of `f : X → ℝ` on `𝓧 : Set X`. -/
noncomputable def bestLipschitzOn (f : X → ℝ) (𝓧 : Set X) : ℝ :=
  sInf {L : ℝ | 0 ≤ L ∧ ∀ x ∈ 𝓧, ∀ y ∈ 𝓧, |f x - f y| ≤ L * dist x y}

/-- Definitional unfolding of `bestLipschitzOn`. -/
theorem bestLipschitzOn_def (f : X → ℝ) (𝓧 : Set X) :
    bestLipschitzOn f 𝓧 =
      sInf {L : ℝ | 0 ≤ L ∧ ∀ x ∈ 𝓧, ∀ y ∈ 𝓧, |f x - f y| ≤ L * dist x y} := rfl

/-- `bestLipschitzOn f 𝓧` is always nonnegative. -/
theorem bestLipschitzOn_nonneg (f : X → ℝ) (𝓧 : Set X) : 0 ≤ bestLipschitzOn f 𝓧 := by
  rw [bestLipschitzOn_def]
  exact Real.sInf_nonneg fun _ hL ↦ hL.1

/-- `bestLipschitzOn f 𝓧` is at most `L` for any nonnegative `L` witnessing Lipschitzness of `f` on
`𝓧`. -/
theorem bestLipschitzOn_le {f : X → ℝ} {𝓧 : Set X} {L : ℝ} (hL₀ : 0 ≤ L)
    (hL : ∀ x ∈ 𝓧, ∀ y ∈ 𝓧, |f x - f y| ≤ L * dist x y) :
    bestLipschitzOn f 𝓧 ≤ L :=
  csInf_le ⟨0, fun _ h ↦ h.1⟩ ⟨hL₀, hL⟩

/-- Whenever `f` is Lipschitz on `𝓧` with some constant `L₀ : ℝ≥0`, the infimum
`bestLipschitzOn f 𝓧` is attained as a Lipschitz constant of `f` on `𝓧`. -/
theorem abs_sub_le_bestLipschitzOn_mul {f : X → ℝ} {𝓧 : Set X} {L₀ : ℝ≥0}
    (hf : LipschitzOnWith L₀ f 𝓧) {x y : X} (hx : x ∈ 𝓧) (hy : y ∈ 𝓧) :
    |f x - f y| ≤ bestLipschitzOn f 𝓧 * dist x y := by
  rcases eq_or_lt_of_le (dist_nonneg (x := x) (y := y)) with hd0 | hdpos
  · have hxy : |f x - f y| ≤ (L₀ : ℝ) * dist x y := by
      simpa only [Real.dist_eq] using hf.dist_le_mul x hx y hy
    rw [← hd0, mul_zero] at hxy ⊢
    exact hxy
  · have hmem : (L₀ : ℝ) ∈
        {L : ℝ | 0 ≤ L ∧ ∀ u ∈ 𝓧, ∀ v ∈ 𝓧, |f u - f v| ≤ L * dist u v} :=
      ⟨L₀.coe_nonneg, fun u hu v hv ↦ by
        simpa only [Real.dist_eq] using hf.dist_le_mul u hu v hv⟩
    have hdiv : |f x - f y| / dist x y ≤ bestLipschitzOn f 𝓧 := by
      rw [bestLipschitzOn_def]
      refine le_csInf ⟨(L₀ : ℝ), hmem⟩ fun L hL ↦ ?_
      exact (div_le_iff₀ hdpos).mpr (hL.2 x hx y hy)
    exact (div_le_iff₀ hdpos).mp hdiv

/-- `LipschitzOnWith` form of `abs_sub_le_bestLipschitzOn_mul`. -/
theorem lipschitzOnWith_bestLipschitzOn {f : X → ℝ} {𝓧 : Set X} {L₀ : ℝ≥0}
    (hf : LipschitzOnWith L₀ f 𝓧) :
    LipschitzOnWith (Real.toNNReal (bestLipschitzOn f 𝓧)) f 𝓧 := by
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro x hx y hy
  rw [Real.coe_toNNReal _ (bestLipschitzOn_nonneg f 𝓧), Real.dist_eq]
  exact abs_sub_le_bestLipschitzOn_mul hf hx hy

/-- If `𝓧` contains two points at positive distance and `f` is Lipschitz on `𝓧`, then
`bestLipschitzOn f 𝓧` equals the supremum of difference quotients `|f x - f y| / dist x y` over
pairs in `𝓧` with `0 < dist x y`. -/
theorem bestLipschitzOn_eq_sSup {f : X → ℝ} {𝓧 : Set X} {L₀ : ℝ≥0}
    (hf : LipschitzOnWith L₀ f 𝓧) (hpair : ∃ x ∈ 𝓧, ∃ y ∈ 𝓧, 0 < dist x y) :
    bestLipschitzOn f 𝓧 =
      sSup {q : ℝ | ∃ x ∈ 𝓧, ∃ y ∈ 𝓧, 0 < dist x y ∧ q = |f x - f y| / dist x y} := by
  let S : Set ℝ := {q : ℝ | ∃ x ∈ 𝓧, ∃ y ∈ 𝓧, 0 < dist x y ∧ q = |f x - f y| / dist x y}
  obtain ⟨x₀, hx₀, y₀, hy₀, hd₀⟩ := hpair
  have hS_ne : S.Nonempty := ⟨|f x₀ - f y₀| / dist x₀ y₀, x₀, hx₀, y₀, hy₀, hd₀, rfl⟩
  have hS_bdd : BddAbove S := ⟨(L₀ : ℝ), by
    rintro _ ⟨x, hx, y, hy, hd, rfl⟩
    refine (div_le_iff₀ hd).mpr ?_
    simpa only [Real.dist_eq] using hf.dist_le_mul x hx y hy⟩
  refine le_antisymm ?_ ?_
  · refine bestLipschitzOn_le (le_trans (div_nonneg (abs_nonneg _) hd₀.le)
        (le_csSup hS_bdd ⟨x₀, hx₀, y₀, hy₀, hd₀, rfl⟩)) fun x hx y hy ↦ ?_
    rcases eq_or_lt_of_le (dist_nonneg (x := x) (y := y)) with hd | hd
    · have h0 : |f x - f y| ≤ (L₀ : ℝ) * dist x y := by
        simpa only [Real.dist_eq] using hf.dist_le_mul x hx y hy
      rw [← hd, mul_zero] at h0 ⊢
      exact h0
    · exact (div_le_iff₀ hd).mp (le_csSup hS_bdd ⟨x, hx, y, hy, hd, rfl⟩)
  · refine csSup_le hS_ne ?_
    rintro _ ⟨x, hx, y, hy, hd, rfl⟩
    exact (div_le_iff₀ hd).mpr (abs_sub_le_bestLipschitzOn_mul hf hx hy)

end BestLipschitz

/-! ### Lipschitz Interpolation Predictors, Worst-Case Bounds, and LACKI Estimator -/

section Predictors

variable {X ι : Type*} [PseudoMetricSpace X]

/-- The upper (ceiling) Lipschitz interpolation predictor
`u_I(x) = min_{i ∈ I} (y_i + L * dist x (s_i))`. -/
def lipschitzCeiling (I : Finset ι) (hI : I.Nonempty) (s : ι → X) (y : ι → ℝ)
    (L : ℝ) (x : X) : ℝ :=
  I.inf' hI fun i ↦ y i + L * dist x (s i)

/-- The lower (floor) Lipschitz interpolation predictor
`l_I(x) = max_{i ∈ I} (y_i - L * dist x (s_i))`. -/
def lipschitzFloor (I : Finset ι) (hI : I.Nonempty) (s : ι → X) (y : ι → ℝ)
    (L : ℝ) (x : X) : ℝ :=
  I.sup' hI fun i ↦ y i - L * dist x (s i)

/-- The Lipschitz interpolation midpoint predictor
`f̂_I(x) = (u_I(x) + l_I(x)) / 2`. -/
noncomputable def lipschitzInterp (I : Finset ι) (hI : I.Nonempty) (s : ι → X) (y : ι → ℝ)
    (L : ℝ) (x : X) : ℝ :=
  (lipschitzCeiling I hI s y L x + lipschitzFloor I hI s y L x) / 2

/-- Definitional unfolding of `lipschitzCeiling`. -/
theorem lipschitzCeiling_def (I : Finset ι) (hI : I.Nonempty) (s : ι → X) (y : ι → ℝ)
    (L : ℝ) (x : X) :
    lipschitzCeiling I hI s y L x = I.inf' hI fun i ↦ y i + L * dist x (s i) := rfl

/-- Definitional unfolding of `lipschitzFloor`. -/
theorem lipschitzFloor_def (I : Finset ι) (hI : I.Nonempty) (s : ι → X) (y : ι → ℝ)
    (L : ℝ) (x : X) :
    lipschitzFloor I hI s y L x = I.sup' hI fun i ↦ y i - L * dist x (s i) := rfl

/-- Definitional unfolding of `lipschitzInterp`. -/
theorem lipschitzInterp_def (I : Finset ι) (hI : I.Nonempty) (s : ι → X) (y : ι → ℝ)
    (L : ℝ) (x : X) :
    lipschitzInterp I hI s y L x =
      (lipschitzCeiling I hI s y L x + lipschitzFloor I hI s y L x) / 2 := rfl

/-- Alternative (feasible systems set) upper envelope
`ũ_I(x) = min_{i ∈ I} (y_i + L * d(x, s_i) + ebar)`. -/
def altLipschitzCeiling (I : Finset ι) (hI : I.Nonempty) (s : ι → X) (y : ι → ℝ)
    (L ebar : ℝ) (x : X) : ℝ :=
  I.inf' hI fun i ↦ y i + L * dist x (s i) + ebar

/-- Alternative (feasible systems set) lower envelope
`l̃_I(x) = max_{i ∈ I} (y_i - L * d(x, s_i) - ebar)`. -/
def altLipschitzFloor (I : Finset ι) (hI : I.Nonempty) (s : ι → X) (y : ι → ℝ)
    (L ebar : ℝ) (x : X) : ℝ :=
  I.sup' hI fun i ↦ y i - L * dist x (s i) - ebar

@[simp, grind =]
theorem altLipschitzCeiling_eq (I : Finset ι) (hI : I.Nonempty) (s : ι → X) (y : ι → ℝ)
    (L ebar : ℝ) (x : X) :
    altLipschitzCeiling I hI s y L ebar x = lipschitzCeiling I hI s y L x + ebar := by
  rw [altLipschitzCeiling, lipschitzCeiling_def]
  refine le_antisymm ?_ ?_
  · obtain ⟨j, hj, hjeq⟩ := Finset.exists_mem_eq_inf' hI fun i ↦ y i + L * dist x (s i)
    rw [hjeq]
    exact Finset.inf'_le (fun i ↦ y i + L * dist x (s i) + ebar) hj
  · rw [Finset.le_inf'_iff]
    intro i hi
    exact add_le_add (Finset.inf'_le (fun j ↦ y j + L * dist x (s j)) hi) le_rfl

@[simp, grind =]
theorem altLipschitzFloor_eq (I : Finset ι) (hI : I.Nonempty) (s : ι → X) (y : ι → ℝ)
    (L ebar : ℝ) (x : X) :
    altLipschitzFloor I hI s y L ebar x = lipschitzFloor I hI s y L x - ebar := by
  rw [altLipschitzFloor, lipschitzFloor_def]
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le hI _ fun i hi ↦ ?_
    exact sub_le_sub_right (Finset.le_sup' (fun j ↦ y j - L * dist x (s j)) hi) ebar
  · obtain ⟨j, hj, hjeq⟩ := Finset.exists_mem_eq_sup' hI fun i ↦ y i - L * dist x (s i)
    rw [hjeq]
    exact Finset.le_sup' (fun i ↦ y i - L * dist x (s i) - ebar) hj

/-- Asymmetric-noise upper envelope for noise in `[e₁, e₂]` (`e₁ < 0 < e₂`): `u_I(x) - e₁`. -/
def asymLipschitzCeiling (I : Finset ι) (hI : I.Nonempty) (s : ι → X) (y : ι → ℝ)
    (L e₁ : ℝ) (x : X) : ℝ :=
  lipschitzCeiling I hI s y L x - e₁

/-- Asymmetric-noise lower envelope for noise in `[e₁, e₂]` (`e₁ < 0 < e₂`): `l_I(x) - e₂`. -/
def asymLipschitzFloor (I : Finset ι) (hI : I.Nonempty) (s : ι → X) (y : ι → ℝ)
    (L e₂ : ℝ) (x : X) : ℝ :=
  lipschitzFloor I hI s y L x - e₂

@[simp, grind =]
theorem asymLipschitzCeiling_eq (I : Finset ι) (hI : I.Nonempty) (s : ι → X) (y : ι → ℝ)
    (L e₁ : ℝ) (x : X) :
    asymLipschitzCeiling I hI s y L e₁ x = lipschitzCeiling I hI s y L x - e₁ := rfl

@[simp, grind =]
theorem asymLipschitzFloor_eq (I : Finset ι) (hI : I.Nonempty) (s : ι → X) (y : ι → ℝ)
    (L e₂ : ℝ) (x : X) :
    asymLipschitzFloor I hI s y L e₂ x = lipschitzFloor I hI s y L x - e₂ := rfl

/-- The data-driven LACKI Lipschitz constant estimator
`L_I(λ) = max 0 (max_{(i, j) ∈ I × I, d(s_i, s_j) > 0} (|y_i - y_j| - λ) / d(s_i, s_j))`. -/
noncomputable def lackiLipConst (I : Finset ι) (s : ι → X) (y : ι → ℝ) (lam : ℝ) : ℝ :=
  let U := (I ×ˢ I).filter fun p ↦ 0 < dist (s p.1) (s p.2)
  if hU : U.Nonempty then
    max 0 (U.sup' hU fun p ↦ (|y p.1 - y p.2| - lam) / dist (s p.1) (s p.2))
  else 0

/-- Definitional unfolding of `lackiLipConst`. -/
theorem lackiLipConst_def (I : Finset ι) (s : ι → X) (y : ι → ℝ) (lam : ℝ) :
    lackiLipConst I s y lam =
      let U := (I ×ˢ I).filter fun p ↦ 0 < dist (s p.1) (s p.2)
      if hU : U.Nonempty then
        max 0 (U.sup' hU fun p ↦ (|y p.1 - y p.2| - lam) / dist (s p.1) (s p.2))
      else 0 := rfl

/-- Any sample pair `(i, j) ∈ I × I` with `0 < dist (s i) (s j)` lower-bounds
`lackiLipConst I s y lam`. -/
theorem sub_div_le_lackiLipConst {I : Finset ι} {s : ι → X} {y : ι → ℝ} {lam : ℝ} {i j : ι}
    (hi : i ∈ I) (hj : j ∈ I) (hd : 0 < dist (s i) (s j)) :
    (|y i - y j| - lam) / dist (s i) (s j) ≤ lackiLipConst I s y lam := by
  rw [lackiLipConst_def]
  set U := (I ×ˢ I).filter fun p ↦ 0 < dist (s p.1) (s p.2)
  have hp : (i, j) ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hi, hj⟩, hd⟩
  have hU : U.Nonempty := ⟨(i, j), hp⟩
  dsimp only
  split_ifs
  exact (Finset.le_sup' (fun p ↦ (|y p.1 - y p.2| - lam) / dist (s p.1) (s p.2)) hp).trans
    (le_max_right _ _)

/-- `lackiLipConst` is always nonnegative. -/
theorem lackiLipConst_nonneg (I : Finset ι) (s : ι → X) (y : ι → ℝ) (lam : ℝ) :
    0 ≤ lackiLipConst I s y lam := by
  dsimp [lackiLipConst]
  split_ifs
  · exact le_max_left _ _
  · exact le_rfl

/-- Componentwise multi-dimensional upper Lipschitz interpolation predictor. -/
def multiLipschitzCeiling {l : ℕ} (I : Finset ι) (hI : I.Nonempty) (s : ι → X)
    (y : ι → Fin l → ℝ) (L : ℝ) (x : X) : Fin l → ℝ :=
  fun j ↦ lipschitzCeiling I hI s (fun i ↦ y i j) L x

/-- Componentwise multi-dimensional lower Lipschitz interpolation predictor. -/
def multiLipschitzFloor {l : ℕ} (I : Finset ι) (hI : I.Nonempty) (s : ι → X)
    (y : ι → Fin l → ℝ) (L : ℝ) (x : X) : Fin l → ℝ :=
  fun j ↦ lipschitzFloor I hI s (fun i ↦ y i j) L x

/-- Componentwise multi-dimensional Lipschitz interpolation midpoint predictor. -/
noncomputable def multiLipschitzInterp {l : ℕ} (I : Finset ι) (hI : I.Nonempty) (s : ι → X)
    (y : ι → Fin l → ℝ) (L : ℝ) (x : X) : Fin l → ℝ :=
  fun j ↦ lipschitzInterp I hI s (fun i ↦ y i j) L x

@[simp, grind =]
theorem multiLipschitzCeiling_apply {l : ℕ} (I : Finset ι) (hI : I.Nonempty) (s : ι → X)
    (y : ι → Fin l → ℝ) (L : ℝ) (x : X) (j : Fin l) :
    multiLipschitzCeiling I hI s y L x j = lipschitzCeiling I hI s (fun i ↦ y i j) L x := rfl

@[simp, grind =]
theorem multiLipschitzFloor_apply {l : ℕ} (I : Finset ι) (hI : I.Nonempty) (s : ι → X)
    (y : ι → Fin l → ℝ) (L : ℝ) (x : X) (j : Fin l) :
    multiLipschitzFloor I hI s y L x j = lipschitzFloor I hI s (fun i ↦ y i j) L x := rfl

@[simp, grind =]
theorem multiLipschitzInterp_apply {l : ℕ} (I : Finset ι) (hI : I.Nonempty) (s : ι → X)
    (y : ι → Fin l → ℝ) (L : ℝ) (x : X) (j : Fin l) :
    multiLipschitzInterp I hI s y L x j = lipschitzInterp I hI s (fun i ↦ y i j) L x := rfl

end Predictors

/-! ### Deterministic Lipschitz Regularity and Envelope Error Bounds -/

section EnvelopeBounds

variable {X ι : Type*} [PseudoMetricSpace X]

/-- `lipschitzCeiling` is `L`-Lipschitz when `0 ≤ L`. -/
theorem lipschitzCeiling_lipschitzWith (I : Finset ι) (hI : I.Nonempty) (s : ι → X)
    (y : ι → ℝ) {L : ℝ} (hL : 0 ≤ L) :
    LipschitzWith (Real.toNNReal L) (lipschitzCeiling I hI s y L) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x x'
  rw [Real.coe_toNNReal L hL, Real.dist_eq, lipschitzCeiling_def, lipschitzCeiling_def]
  rw [abs_sub_le_iff]
  constructor
  · rw [sub_le_iff_le_add, Finset.inf'_le_iff]
    obtain ⟨j, hjI, hj⟩ := Finset.exists_mem_eq_inf' hI fun i ↦ y i + L * dist x' (s i)
    refine ⟨j, hjI, ?_⟩
    rw [hj]
    have htri := dist_triangle x x' (s j)
    linarith [mul_le_mul_of_nonneg_left htri hL]
  · rw [sub_le_iff_le_add, Finset.inf'_le_iff]
    obtain ⟨j, hjI, hj⟩ := Finset.exists_mem_eq_inf' hI fun i ↦ y i + L * dist x (s i)
    refine ⟨j, hjI, ?_⟩
    rw [hj]
    have htri := dist_triangle x' x (s j)
    rw [dist_comm x' x] at htri
    linarith [mul_le_mul_of_nonneg_left htri hL]

/-- `lipschitzFloor` is `L`-Lipschitz when `0 ≤ L`. -/
theorem lipschitzFloor_lipschitzWith (I : Finset ι) (hI : I.Nonempty) (s : ι → X)
    (y : ι → ℝ) {L : ℝ} (hL : 0 ≤ L) :
    LipschitzWith (Real.toNNReal L) (lipschitzFloor I hI s y L) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x x'
  rw [Real.coe_toNNReal L hL, Real.dist_eq, lipschitzFloor_def, lipschitzFloor_def]
  rw [abs_sub_le_iff]
  constructor
  · rw [sub_le_iff_le_add, Finset.sup'_le_iff]
    intro i hi
    have hle : y i - L * dist x' (s i) ≤ I.sup' hI fun j ↦ y j - L * dist x' (s j) :=
      Finset.le_sup' (fun j ↦ y j - L * dist x' (s j)) hi
    have htri := dist_triangle x' x (s i)
    rw [dist_comm x' x] at htri
    linarith [mul_le_mul_of_nonneg_left htri hL]
  · rw [sub_le_iff_le_add, Finset.sup'_le_iff]
    intro i hi
    have hle : y i - L * dist x (s i) ≤ I.sup' hI fun j ↦ y j - L * dist x (s j) :=
      Finset.le_sup' (fun j ↦ y j - L * dist x (s j)) hi
    have htri := dist_triangle x x' (s i)
    linarith [mul_le_mul_of_nonneg_left htri hL]

/-- `lipschitzInterp` is `L`-Lipschitz when `0 ≤ L`. -/
theorem lipschitzInterp_lipschitzWith (I : Finset ι) (hI : I.Nonempty) (s : ι → X)
    (y : ι → ℝ) {L : ℝ} (hL : 0 ≤ L) :
    LipschitzWith (Real.toNNReal L) (lipschitzInterp I hI s y L) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x x'
  rw [Real.coe_toNNReal L hL, Real.dist_eq, lipschitzInterp_def, lipschitzInterp_def]
  have h1 := (lipschitzCeiling_lipschitzWith I hI s y hL).dist_le_mul x x'
  have h2 := (lipschitzFloor_lipschitzWith I hI s y hL).dist_le_mul x x'
  rw [Real.coe_toNNReal L hL, Real.dist_eq] at h1 h2
  have heq : (lipschitzCeiling I hI s y L x + lipschitzFloor I hI s y L x) / 2 -
      (lipschitzCeiling I hI s y L x' + lipschitzFloor I hI s y L x') / 2 =
      ((lipschitzCeiling I hI s y L x - lipschitzCeiling I hI s y L x') +
        (lipschitzFloor I hI s y L x - lipschitzFloor I hI s y L x')) / 2 := by ring
  rw [heq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hadd := abs_add_le (lipschitzCeiling I hI s y L x - lipschitzCeiling I hI s y L x')
    (lipschitzFloor I hI s y L x - lipschitzFloor I hI s y L x')
  linarith

/-- `lipschitzInterp` is `L`-Lipschitz on any subset `𝓧`. -/
theorem lipschitzInterp_lipschitzOnWith (I : Finset ι) (hI : I.Nonempty) (s : ι → X)
    (y : ι → ℝ) {L : ℝ} (hL : 0 ≤ L) (𝓧 : Set X) :
    LipschitzOnWith (Real.toNNReal L) (lipschitzInterp I hI s y L) 𝓧 :=
  (lipschitzInterp_lipschitzWith I hI s y hL).lipschitzOnWith

/-- Lower bound `(1)` on `u_I(x) - f(x)`: `min_{i ∈ I} e_i ≤ u_I(x) - f(x)` when `L* ≤ L`. -/
theorem min_noise_le_lipschitzCeiling_sub (I : Finset ι) (hI : I.Nonempty) {s : ι → X}
    {f : X → ℝ} (e : ι → ℝ) {𝓧 : Set X} {Lstar L : ℝ}
    (hLip : ∀ x ∈ 𝓧, ∀ y ∈ 𝓧, |f x - f y| ≤ Lstar * dist x y) (hL : Lstar ≤ L)
    (hs : ∀ i ∈ I, s i ∈ 𝓧) {x : X} (hx : x ∈ 𝓧) :
    I.inf' hI e ≤ lipschitzCeiling I hI s (fun i ↦ f (s i) + e i) L x - f x := by
  rw [lipschitzCeiling_def, le_sub_iff_add_le, Finset.le_inf'_iff]
  intro i hi
  have h1 : f x - f (s i) ≤ Lstar * dist x (s i) := (abs_le.mp (hLip x hx (s i) (hs i hi))).2
  have h2 : Lstar * dist x (s i) ≤ L * dist x (s i) :=
    mul_le_mul_of_nonneg_right hL dist_nonneg
  have h3 : I.inf' hI e ≤ e i := Finset.inf'_le e hi
  linarith

/-- Upper bound `(1)` on `u_I(x) - f(x)` restricted to any nonempty subset `J ⊆ I`:
`u_I(x) - f(x) ≤ min_{i ∈ J} (e_i + (L* + L) * dist x (s_i))`. -/
theorem lipschitzCeiling_sub_le_min_subset {I J : Finset ι} (hJ : J.Nonempty) (hJI : J ⊆ I)
    {s : ι → X} {f : X → ℝ} (e : ι → ℝ) {𝓧 : Set X} {Lstar : ℝ} (L : ℝ)
    (hLip : ∀ x ∈ 𝓧, ∀ y ∈ 𝓧, |f x - f y| ≤ Lstar * dist x y)
    (hs : ∀ i ∈ J, s i ∈ 𝓧) {x : X} (hx : x ∈ 𝓧) :
    lipschitzCeiling I (hJ.mono hJI) s (fun i ↦ f (s i) + e i) L x - f x ≤
      J.inf' hJ fun i ↦ e i + (Lstar + L) * dist x (s i) := by
  rw [lipschitzCeiling_def, Finset.le_inf'_iff]
  intro i hi
  have h1 : f (s i) - f x ≤ Lstar * dist (s i) x := (abs_le.mp (hLip (s i) (hs i hi) x hx)).2
  rw [dist_comm] at h1
  have hle : I.inf' (hJ.mono hJI) (fun j ↦ f (s j) + e j + L * dist x (s j)) ≤
      f (s i) + e i + L * dist x (s i) :=
    Finset.inf'_le _ (hJI hi)
  linarith

/-- Upper bound `(2)` on `l_I(x) - f(x)`: `l_I(x) - f(x) ≤ max_{i ∈ I} e_i` when `L* ≤ L`. -/
theorem lipschitzFloor_sub_le_max_noise (I : Finset ι) (hI : I.Nonempty) {s : ι → X}
    {f : X → ℝ} (e : ι → ℝ) {𝓧 : Set X} {Lstar L : ℝ}
    (hLip : ∀ x ∈ 𝓧, ∀ y ∈ 𝓧, |f x - f y| ≤ Lstar * dist x y) (hL : Lstar ≤ L)
    (hs : ∀ i ∈ I, s i ∈ 𝓧) {x : X} (hx : x ∈ 𝓧) :
    lipschitzFloor I hI s (fun i ↦ f (s i) + e i) L x - f x ≤ I.sup' hI e := by
  rw [lipschitzFloor_def, sub_le_iff_le_add, Finset.sup'_le_iff]
  intro i hi
  have h1 : f (s i) - f x ≤ Lstar * dist (s i) x := (abs_le.mp (hLip (s i) (hs i hi) x hx)).2
  rw [dist_comm] at h1
  have h2 : Lstar * dist x (s i) ≤ L * dist x (s i) :=
    mul_le_mul_of_nonneg_right hL dist_nonneg
  have h3 : e i ≤ I.sup' hI e := Finset.le_sup' e hi
  linarith

/-- Lower bound `(2)` on `l_I(x) - f(x)` restricted to any nonempty subset `J ⊆ I`:
`max_{i ∈ J} (e_i - (L* + L) * dist x (s_i)) ≤ l_I(x) - f(x)`. -/
theorem max_subset_le_lipschitzFloor_sub {I J : Finset ι} (hJ : J.Nonempty) (hJI : J ⊆ I)
    {s : ι → X} {f : X → ℝ} (e : ι → ℝ) {𝓧 : Set X} {Lstar : ℝ} (L : ℝ)
    (hLip : ∀ x ∈ 𝓧, ∀ y ∈ 𝓧, |f x - f y| ≤ Lstar * dist x y)
    (hs : ∀ i ∈ J, s i ∈ 𝓧) {x : X} (hx : x ∈ 𝓧) :
    J.sup' hJ (fun i ↦ e i - (Lstar + L) * dist x (s i)) ≤
      lipschitzFloor I (hJ.mono hJI) s (fun i ↦ f (s i) + e i) L x - f x := by
  rw [lipschitzFloor_def, Finset.sup'_le_iff]
  intro i hi
  have h1 : f x - f (s i) ≤ Lstar * dist x (s i) := (abs_le.mp (hLip x hx (s i) (hs i hi))).2
  have hle : f (s i) + e i - L * dist x (s i) ≤
      I.sup' (hJ.mono hJI) fun j ↦ f (s j) + e j - L * dist x (s j) :=
    Finset.le_sup' (fun j ↦ f (s j) + e j - L * dist x (s j)) (hJI hi)
  linarith

/-- Fundamental deterministic error bound on `|f̂_I(x) - f(x)|` using any nonempty local subset
`J ⊆ I`:
`|f̂_I(x) - f(x)| ≤ (1 / 2) * max (max_{i ∈ I} e_i + min_{i ∈ J} (e_i + (L* + L) d(x, s_i)),
  - min_{i ∈ I} e_i - max_{i ∈ J} (e_i - (L* + L) d(x, s_i)))`. -/
theorem abs_lipschitzInterp_sub_le {I J : Finset ι} (hJ : J.Nonempty) (hJI : J ⊆ I)
    {s : ι → X} {f : X → ℝ} (e : ι → ℝ) {𝓧 : Set X} {Lstar L : ℝ}
    (hLip : ∀ x ∈ 𝓧, ∀ y ∈ 𝓧, |f x - f y| ≤ Lstar * dist x y) (hL : Lstar ≤ L)
    (hs : ∀ i ∈ I, s i ∈ 𝓧) {x : X} (hx : x ∈ 𝓧) :
    |lipschitzInterp I (hJ.mono hJI) s (fun i ↦ f (s i) + e i) L x - f x| ≤
      max (I.sup' (hJ.mono hJI) e + J.inf' hJ (fun i ↦ e i + (Lstar + L) * dist x (s i)))
        (-(I.inf' (hJ.mono hJI) e) - J.sup' hJ (fun i ↦ e i - (Lstar + L) * dist x (s i))) /
          2 := by
  have hI := hJ.mono hJI
  have hsJ : ∀ i ∈ J, s i ∈ 𝓧 := fun i hi ↦ hs i (hJI hi)
  have hu1 := min_noise_le_lipschitzCeiling_sub I hI e hLip hL hs hx
  have hu2 := lipschitzCeiling_sub_le_min_subset hJ hJI e L hLip hsJ hx
  have hl1 := lipschitzFloor_sub_le_max_noise I hI e hLip hL hs hx
  have hl2 := max_subset_le_lipschitzFloor_sub hJ hJI e L hLip hsJ hx
  rw [lipschitzInterp_def, abs_le]
  have hmid : (lipschitzCeiling I hI s (fun i ↦ f (s i) + e i) L x +
      lipschitzFloor I hI s (fun i ↦ f (s i) + e i) L x) / 2 - f x =
      ((lipschitzCeiling I hI s (fun i ↦ f (s i) + e i) L x - f x) +
        (lipschitzFloor I hI s (fun i ↦ f (s i) + e i) L x - f x)) / 2 := by ring
  rw [hmid]
  constructor
  · have hsum : -(max (I.sup' hI e + J.inf' hJ (fun i ↦ e i + (Lstar + L) * dist x (s i)))
        (-(I.inf' hI e) - J.sup' hJ (fun i ↦ e i - (Lstar + L) * dist x (s i)))) ≤
        (lipschitzCeiling I hI s (fun i ↦ f (s i) + e i) L x - f x) +
        (lipschitzFloor I hI s (fun i ↦ f (s i) + e i) L x - f x) := by
      have hmax := le_max_right
        (I.sup' hI e + J.inf' hJ (fun i ↦ e i + (Lstar + L) * dist x (s i)))
        (-(I.inf' hI e) - J.sup' hJ (fun i ↦ e i - (Lstar + L) * dist x (s i)))
      linarith
    linarith
  · have hmax := le_max_left
      (I.sup' hI e + J.inf' hJ (fun i ↦ e i + (Lstar + L) * dist x (s i)))
      (-(I.inf' hI e) - J.sup' hJ (fun i ↦ e i - (Lstar + L) * dist x (s i)))
    linarith

/-- Uniform deterministic bound on `|f̂_I(x) - f(x)|` over any bounded set `𝓧` of diameter at
most `D` when all noises satisfy `|e_i| ≤ ebar`. -/
theorem abs_lipschitzInterp_sub_le_const (I : Finset ι) (hI : I.Nonempty) {s : ι → X}
    {f : X → ℝ} {e : ι → ℝ} {𝓧 : Set X} {Lstar L ebar D : ℝ}
    (hLip : ∀ x ∈ 𝓧, ∀ y ∈ 𝓧, |f x - f y| ≤ Lstar * dist x y)
    (hLstar : 0 ≤ Lstar) (hL : Lstar ≤ L)
    (he : ∀ i ∈ I, |e i| ≤ ebar) (hs : ∀ i ∈ I, s i ∈ 𝓧)
    (hD : ∀ x ∈ 𝓧, ∀ y ∈ 𝓧, dist x y ≤ D) {x : X} (hx : x ∈ 𝓧) :
    |lipschitzInterp I hI s (fun i ↦ f (s i) + e i) L x - f x| ≤
      ebar + ((Lstar + L) / 2) * D := by
  have hbase := abs_lipschitzInterp_sub_le (I := I) (J := I) hI Finset.Subset.rfl e hLip hL hs hx
  have h1 : I.sup' hI e ≤ ebar :=
    Finset.sup'_le hI _ fun i hi ↦ (abs_le.mp (he i hi)).2
  have h2 : -ebar ≤ I.inf' hI e :=
    Finset.le_inf' hI _ fun i hi ↦ (abs_le.mp (he i hi)).1
  have hL_nonneg : 0 ≤ Lstar + L := by linarith
  have ⟨i₀, hi₀⟩ := hI
  have hinf : I.inf' hI (fun i ↦ e i + (Lstar + L) * dist x (s i)) ≤
      ebar + (Lstar + L) * D := by
    refine (Finset.inf'_le (fun i ↦ e i + (Lstar + L) * dist x (s i)) hi₀).trans ?_
    have he₀ : e i₀ ≤ ebar := (abs_le.mp (he i₀ hi₀)).2
    have hd₀ : (Lstar + L) * dist x (s i₀) ≤ (Lstar + L) * D :=
      mul_le_mul_of_nonneg_left (hD x hx (s i₀) (hs i₀ hi₀)) hL_nonneg
    linarith
  have hsup : -ebar - (Lstar + L) * D ≤
      I.sup' hI (fun i ↦ e i - (Lstar + L) * dist x (s i)) := by
    refine le_trans ?_ (Finset.le_sup' (fun i ↦ e i - (Lstar + L) * dist x (s i)) hi₀)
    have he₀ : -ebar ≤ e i₀ := (abs_le.mp (he i₀ hi₀)).1
    have hd₀ : (Lstar + L) * dist x (s i₀) ≤ (Lstar + L) * D :=
      mul_le_mul_of_nonneg_left (hD x hx (s i₀) (hs i₀ hi₀)) hL_nonneg
    linarith
  have hmax : max (I.sup' hI e + I.inf' hI (fun i ↦ e i + (Lstar + L) * dist x (s i)))
      (-(I.inf' hI e) - I.sup' hI (fun i ↦ e i - (Lstar + L) * dist x (s i))) ≤
      2 * ebar + (Lstar + L) * D :=
    max_le (by linarith) (by linarith)
  linarith

/-- Uniform deterministic bound `|f̂_I(x) - f(x)| ≤ ebar + L * D` on a set of diameter `≤ D`. -/
theorem abs_lipschitzInterp_sub_le_const' (I : Finset ι) (hI : I.Nonempty) {s : ι → X}
    {f : X → ℝ} {e : ι → ℝ} {𝓧 : Set X} {Lstar L ebar D : ℝ}
    (hLip : ∀ x ∈ 𝓧, ∀ y ∈ 𝓧, |f x - f y| ≤ Lstar * dist x y)
    (hLstar : 0 ≤ Lstar) (hL : Lstar ≤ L)
    (he : ∀ i ∈ I, |e i| ≤ ebar) (hs : ∀ i ∈ I, s i ∈ 𝓧)
    (hD : ∀ x ∈ 𝓧, ∀ y ∈ 𝓧, dist x y ≤ D) {x : X} (hx : x ∈ 𝓧) :
    |lipschitzInterp I hI s (fun i ↦ f (s i) + e i) L x - f x| ≤ ebar + L * D := by
  have h0D : 0 ≤ D := dist_nonneg.trans (hD x hx x hx)
  have h1 := abs_lipschitzInterp_sub_le_const I hI hLip hLstar hL he hs hD hx
  have h2 : (Lstar + L) / 2 ≤ L := by linarith
  exact h1.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right h2 h0D))

/-- Feasible systems set upper containment: `f x ≤ ũ_I(x)` when `|e_i| ≤ ebar` and `L* ≤ L`. -/
theorem f_le_altLipschitzCeiling (I : Finset ι) (hI : I.Nonempty) {s : ι → X}
    {f : X → ℝ} {e : ι → ℝ} {𝓧 : Set X} {Lstar L ebar : ℝ}
    (hLip : ∀ x ∈ 𝓧, ∀ y ∈ 𝓧, |f x - f y| ≤ Lstar * dist x y) (hL : Lstar ≤ L)
    (he : ∀ i ∈ I, |e i| ≤ ebar) (hs : ∀ i ∈ I, s i ∈ 𝓧) {x : X} (hx : x ∈ 𝓧) :
    f x ≤ altLipschitzCeiling I hI s (fun i ↦ f (s i) + e i) L ebar x := by
  rw [altLipschitzCeiling_eq]
  have hmin := min_noise_le_lipschitzCeiling_sub I hI e hLip hL hs hx
  have hinf : -ebar ≤ I.inf' hI e := Finset.le_inf' hI e fun i hi ↦ (abs_le.mp (he i hi)).1
  linarith

/-- Feasible systems set lower containment: `l̃_I(x) ≤ f x` when `|e_i| ≤ ebar` and `L* ≤ L`. -/
theorem altLipschitzFloor_le_f (I : Finset ι) (hI : I.Nonempty) {s : ι → X}
    {f : X → ℝ} {e : ι → ℝ} {𝓧 : Set X} {Lstar L ebar : ℝ}
    (hLip : ∀ x ∈ 𝓧, ∀ y ∈ 𝓧, |f x - f y| ≤ Lstar * dist x y) (hL : Lstar ≤ L)
    (he : ∀ i ∈ I, |e i| ≤ ebar) (hs : ∀ i ∈ I, s i ∈ 𝓧) {x : X} (hx : x ∈ 𝓧) :
    altLipschitzFloor I hI s (fun i ↦ f (s i) + e i) L ebar x ≤ f x := by
  rw [altLipschitzFloor_eq]
  have hmax := lipschitzFloor_sub_le_max_noise I hI e hLip hL hs hx
  have hsup : I.sup' hI e ≤ ebar := Finset.sup'_le hI e fun i hi ↦ (abs_le.mp (he i hi)).2
  linarith

/-- Local error bound for the feasible systems set upper envelope `ũ_I(x)` over `J ⊆ I`. -/
theorem abs_altLipschitzCeiling_sub_le {I J : Finset ι} (hJ : J.Nonempty) (hJI : J ⊆ I)
    {s : ι → X} {f : X → ℝ} {e : ι → ℝ} {𝓧 : Set X} {Lstar L ebar : ℝ}
    (hLip : ∀ x ∈ 𝓧, ∀ y ∈ 𝓧, |f x - f y| ≤ Lstar * dist x y) (hL : Lstar ≤ L)
    (he : ∀ i ∈ I, |e i| ≤ ebar) (hs : ∀ i ∈ I, s i ∈ 𝓧) {x : X} (hx : x ∈ 𝓧) :
    |altLipschitzCeiling I (hJ.mono hJI) s (fun i ↦ f (s i) + e i) L ebar x - f x| ≤
      ebar + J.inf' hJ (fun i ↦ e i + (Lstar + L) * dist x (s i)) := by
  have hI := hJ.mono hJI
  have hlo := f_le_altLipschitzCeiling I hI hLip hL he hs hx
  have hhi := lipschitzCeiling_sub_le_min_subset hJ hJI e L hLip (fun i hi ↦ hs i (hJI hi)) hx
  rw [abs_of_nonneg (sub_nonneg.mpr hlo), altLipschitzCeiling_eq]
  linarith

/-- Local error bound for the feasible systems set lower envelope `l̃_I(x)` over `J ⊆ I`. -/
theorem abs_altLipschitzFloor_sub_le {I J : Finset ι} (hJ : J.Nonempty) (hJI : J ⊆ I)
    {s : ι → X} {f : X → ℝ} {e : ι → ℝ} {𝓧 : Set X} {Lstar L ebar : ℝ}
    (hLip : ∀ x ∈ 𝓧, ∀ y ∈ 𝓧, |f x - f y| ≤ Lstar * dist x y) (hL : Lstar ≤ L)
    (he : ∀ i ∈ I, |e i| ≤ ebar) (hs : ∀ i ∈ I, s i ∈ 𝓧) {x : X} (hx : x ∈ 𝓧) :
    |altLipschitzFloor I (hJ.mono hJI) s (fun i ↦ f (s i) + e i) L ebar x - f x| ≤
      ebar - J.sup' hJ (fun i ↦ e i - (Lstar + L) * dist x (s i)) := by
  have hI := hJ.mono hJI
  have hhi := altLipschitzFloor_le_f I hI hLip hL he hs hx
  have hlo := max_subset_le_lipschitzFloor_sub hJ hJI e L hLip (fun i hi ↦ hs i (hJI hi)) hx
  rw [abs_of_nonpos (sub_nonpos.mpr hhi), neg_sub, altLipschitzFloor_eq]
  linarith

/-- Uniform deterministic bound on `|ũ_I(x) - f(x)|` over a set of diameter at most `D`. -/
theorem abs_altLipschitzCeiling_sub_le_const (I : Finset ι) (hI : I.Nonempty) {s : ι → X}
    {f : X → ℝ} {e : ι → ℝ} {𝓧 : Set X} {Lstar L ebar D : ℝ}
    (hLip : ∀ x ∈ 𝓧, ∀ y ∈ 𝓧, |f x - f y| ≤ Lstar * dist x y)
    (hLstar : 0 ≤ Lstar) (hL : Lstar ≤ L)
    (he : ∀ i ∈ I, |e i| ≤ ebar) (hs : ∀ i ∈ I, s i ∈ 𝓧)
    (hD : ∀ x ∈ 𝓧, ∀ y ∈ 𝓧, dist x y ≤ D) {x : X} (hx : x ∈ 𝓧) :
    |altLipschitzCeiling I hI s (fun i ↦ f (s i) + e i) L ebar x - f x| ≤
      2 * ebar + (Lstar + L) * D := by
  have hbase := abs_altLipschitzCeiling_sub_le (I := I) (J := I) hI Finset.Subset.rfl
    hLip hL he hs hx
  have ⟨i₀, hi₀⟩ := hI
  have hinf : I.inf' hI (fun i ↦ e i + (Lstar + L) * dist x (s i)) ≤
      ebar + (Lstar + L) * D := by
    refine (Finset.inf'_le (fun i ↦ e i + (Lstar + L) * dist x (s i)) hi₀).trans ?_
    have he₀ : e i₀ ≤ ebar := (abs_le.mp (he i₀ hi₀)).2
    have hLn : 0 ≤ Lstar + L := by linarith
    have hd₀ : (Lstar + L) * dist x (s i₀) ≤ (Lstar + L) * D :=
      mul_le_mul_of_nonneg_left (hD x hx (s i₀) (hs i₀ hi₀)) hLn
    linarith
  linarith

/-- Uniform deterministic bound on `|l̃_I(x) - f(x)|` over a set of diameter at most `D`. -/
theorem abs_altLipschitzFloor_sub_le_const (I : Finset ι) (hI : I.Nonempty) {s : ι → X}
    {f : X → ℝ} {e : ι → ℝ} {𝓧 : Set X} {Lstar L ebar D : ℝ}
    (hLip : ∀ x ∈ 𝓧, ∀ y ∈ 𝓧, |f x - f y| ≤ Lstar * dist x y)
    (hLstar : 0 ≤ Lstar) (hL : Lstar ≤ L)
    (he : ∀ i ∈ I, |e i| ≤ ebar) (hs : ∀ i ∈ I, s i ∈ 𝓧)
    (hD : ∀ x ∈ 𝓧, ∀ y ∈ 𝓧, dist x y ≤ D) {x : X} (hx : x ∈ 𝓧) :
    |altLipschitzFloor I hI s (fun i ↦ f (s i) + e i) L ebar x - f x| ≤
      2 * ebar + (Lstar + L) * D := by
  have hbase := abs_altLipschitzFloor_sub_le (I := I) (J := I) hI Finset.Subset.rfl
    hLip hL he hs hx
  have ⟨i₀, hi₀⟩ := hI
  have hsup : -ebar - (Lstar + L) * D ≤
      I.sup' hI (fun i ↦ e i - (Lstar + L) * dist x (s i)) := by
    refine le_trans ?_ (Finset.le_sup' (fun i ↦ e i - (Lstar + L) * dist x (s i)) hi₀)
    have he₀ : -ebar ≤ e i₀ := (abs_le.mp (he i₀ hi₀)).1
    have hLn : 0 ≤ Lstar + L := by linarith
    have hd₀ : (Lstar + L) * dist x (s i₀) ≤ (Lstar + L) * D :=
      mul_le_mul_of_nonneg_left (hD x hx (s i₀) (hs i₀ hi₀)) hLn
    linarith
  linarith

/-- Asymmetric feasible systems set upper containment for `e_i ∈ [e₁, e₂]`. -/
theorem f_le_asymLipschitzCeiling (I : Finset ι) (hI : I.Nonempty) {s : ι → X}
    {f : X → ℝ} {e : ι → ℝ} {𝓧 : Set X} {Lstar L e₁ e₂ : ℝ}
    (hLip : ∀ x ∈ 𝓧, ∀ y ∈ 𝓧, |f x - f y| ≤ Lstar * dist x y) (hL : Lstar ≤ L)
    (he : ∀ i ∈ I, e i ∈ Set.Icc e₁ e₂) (hs : ∀ i ∈ I, s i ∈ 𝓧) {x : X} (hx : x ∈ 𝓧) :
    f x ≤ asymLipschitzCeiling I hI s (fun i ↦ f (s i) + e i) L e₁ x := by
  rw [asymLipschitzCeiling_eq]
  have hmin := min_noise_le_lipschitzCeiling_sub I hI e hLip hL hs hx
  have hinf : e₁ ≤ I.inf' hI e := Finset.le_inf' hI e fun i hi ↦ (he i hi).1
  linarith

/-- Asymmetric feasible systems set lower containment for `e_i ∈ [e₁, e₂]`. -/
theorem asymLipschitzFloor_le_f (I : Finset ι) (hI : I.Nonempty) {s : ι → X}
    {f : X → ℝ} {e : ι → ℝ} {𝓧 : Set X} {Lstar L e₁ e₂ : ℝ}
    (hLip : ∀ x ∈ 𝓧, ∀ y ∈ 𝓧, |f x - f y| ≤ Lstar * dist x y) (hL : Lstar ≤ L)
    (he : ∀ i ∈ I, e i ∈ Set.Icc e₁ e₂) (hs : ∀ i ∈ I, s i ∈ 𝓧) {x : X} (hx : x ∈ 𝓧) :
    asymLipschitzFloor I hI s (fun i ↦ f (s i) + e i) L e₂ x ≤ f x := by
  rw [asymLipschitzFloor_eq]
  have hmax := lipschitzFloor_sub_le_max_noise I hI e hLip hL hs hx
  have hsup : I.sup' hI e ≤ e₂ := Finset.sup'_le hI e fun i hi ↦ (he i hi).2
  linarith

/-- Asymmetric upper envelope local error bound over `J ⊆ I`. -/
theorem abs_asymLipschitzCeiling_sub_le {I J : Finset ι} (hJ : J.Nonempty) (hJI : J ⊆ I)
    {s : ι → X} {f : X → ℝ} {e : ι → ℝ} {𝓧 : Set X} {Lstar L e₁ e₂ : ℝ}
    (hLip : ∀ x ∈ 𝓧, ∀ y ∈ 𝓧, |f x - f y| ≤ Lstar * dist x y) (hL : Lstar ≤ L)
    (he : ∀ i ∈ I, e i ∈ Set.Icc e₁ e₂) (hs : ∀ i ∈ I, s i ∈ 𝓧) {x : X} (hx : x ∈ 𝓧) :
    |asymLipschitzCeiling I (hJ.mono hJI) s (fun i ↦ f (s i) + e i) L e₁ x - f x| ≤
      -e₁ + J.inf' hJ (fun i ↦ e i + (Lstar + L) * dist x (s i)) := by
  have hI := hJ.mono hJI
  have hlo := f_le_asymLipschitzCeiling I hI hLip hL he hs hx
  have hhi := lipschitzCeiling_sub_le_min_subset hJ hJI e L hLip (fun i hi ↦ hs i (hJI hi)) hx
  rw [abs_of_nonneg (sub_nonneg.mpr hlo), asymLipschitzCeiling_eq]
  linarith

/-- Asymmetric lower envelope local error bound over `J ⊆ I`. -/
theorem abs_asymLipschitzFloor_sub_le {I J : Finset ι} (hJ : J.Nonempty) (hJI : J ⊆ I)
    {s : ι → X} {f : X → ℝ} {e : ι → ℝ} {𝓧 : Set X} {Lstar L e₁ e₂ : ℝ}
    (hLip : ∀ x ∈ 𝓧, ∀ y ∈ 𝓧, |f x - f y| ≤ Lstar * dist x y) (hL : Lstar ≤ L)
    (he : ∀ i ∈ I, e i ∈ Set.Icc e₁ e₂) (hs : ∀ i ∈ I, s i ∈ 𝓧) {x : X} (hx : x ∈ 𝓧) :
    |asymLipschitzFloor I (hJ.mono hJI) s (fun i ↦ f (s i) + e i) L e₂ x - f x| ≤
      e₂ - J.sup' hJ (fun i ↦ e i - (Lstar + L) * dist x (s i)) := by
  have hI := hJ.mono hJI
  have hhi := asymLipschitzFloor_le_f I hI hLip hL he hs hx
  have hlo := max_subset_le_lipschitzFloor_sub hJ hJI e L hLip (fun i hi ↦ hs i (hJI hi)) hx
  rw [abs_of_nonpos (sub_nonpos.mpr hhi), neg_sub, asymLipschitzFloor_eq]
  linarith

/-- Sensitivity of `lipschitzCeiling` with respect to the Lipschitz constant hyperparameter. -/
theorem abs_lipschitzCeiling_param_sub_le (I : Finset ι) (hI : I.Nonempty) {s : ι → X}
    (y : ι → ℝ) (L₁ L₂ : ℝ) {𝓧 : Set X} {D : ℝ}
    (hs : ∀ i ∈ I, s i ∈ 𝓧) (hD : ∀ x ∈ 𝓧, ∀ x' ∈ 𝓧, dist x x' ≤ D)
    {x : X} (hx : x ∈ 𝓧) :
    |lipschitzCeiling I hI s y L₁ x - lipschitzCeiling I hI s y L₂ x| ≤ |L₁ - L₂| * D := by
  have hpt : ∀ (a b : ℝ) (i : ι), i ∈ I →
      y i + a * dist x (s i) ≤ y i + b * dist x (s i) + |a - b| * D := by
    intro a b i hi
    have h1 : (a - b) * dist x (s i) ≤ |a - b| * dist x (s i) :=
      mul_le_mul_of_nonneg_right (le_abs_self _) dist_nonneg
    have h2 : |a - b| * dist x (s i) ≤ |a - b| * D :=
      mul_le_mul_of_nonneg_left (hD x hx (s i) (hs i hi)) (abs_nonneg _)
    linarith
  rw [lipschitzCeiling_def, lipschitzCeiling_def, abs_sub_le_iff]
  constructor
  · obtain ⟨j, hj, hjeq⟩ := Finset.exists_mem_eq_inf' hI fun i ↦ y i + L₂ * dist x (s i)
    rw [hjeq]
    have h1 := Finset.inf'_le (fun i ↦ y i + L₁ * dist x (s i)) hj
    linarith [hpt L₁ L₂ j hj]
  · obtain ⟨j, hj, hjeq⟩ := Finset.exists_mem_eq_inf' hI fun i ↦ y i + L₁ * dist x (s i)
    rw [hjeq]
    have h1 := Finset.inf'_le (fun i ↦ y i + L₂ * dist x (s i)) hj
    have hsym := hpt L₂ L₁ j hj
    rw [abs_sub_comm] at hsym
    linarith

/-- Sensitivity of `lipschitzFloor` with respect to the Lipschitz constant hyperparameter. -/
theorem abs_lipschitzFloor_param_sub_le (I : Finset ι) (hI : I.Nonempty) {s : ι → X}
    (y : ι → ℝ) (L₁ L₂ : ℝ) {𝓧 : Set X} {D : ℝ}
    (hs : ∀ i ∈ I, s i ∈ 𝓧) (hD : ∀ x ∈ 𝓧, ∀ x' ∈ 𝓧, dist x x' ≤ D)
    {x : X} (hx : x ∈ 𝓧) :
    |lipschitzFloor I hI s y L₁ x - lipschitzFloor I hI s y L₂ x| ≤ |L₁ - L₂| * D := by
  have hpt : ∀ (a b : ℝ) (i : ι), i ∈ I →
      y i - a * dist x (s i) ≤ y i - b * dist x (s i) + |a - b| * D := by
    intro a b i hi
    have h1 : (b - a) * dist x (s i) ≤ |a - b| * dist x (s i) := by
      rw [abs_sub_comm]
      exact mul_le_mul_of_nonneg_right (le_abs_self _) dist_nonneg
    have h2 : |a - b| * dist x (s i) ≤ |a - b| * D :=
      mul_le_mul_of_nonneg_left (hD x hx (s i) (hs i hi)) (abs_nonneg _)
    linarith
  rw [lipschitzFloor_def, lipschitzFloor_def, abs_sub_le_iff]
  constructor
  · obtain ⟨j, hj, hjeq⟩ := Finset.exists_mem_eq_sup' hI fun i ↦ y i - L₁ * dist x (s i)
    rw [hjeq]
    have h1 := Finset.le_sup' (fun i ↦ y i - L₂ * dist x (s i)) hj
    linarith [hpt L₁ L₂ j hj]
  · obtain ⟨j, hj, hjeq⟩ := Finset.exists_mem_eq_sup' hI fun i ↦ y i - L₂ * dist x (s i)
    rw [hjeq]
    have h1 := Finset.le_sup' (fun i ↦ y i - L₁ * dist x (s i)) hj
    have hsym := hpt L₂ L₁ j hj
    rw [abs_sub_comm] at hsym
    linarith

/-- Sensitivity of `lipschitzInterp` with respect to the Lipschitz constant hyperparameter. -/
theorem abs_lipschitzInterp_param_sub_le (I : Finset ι) (hI : I.Nonempty) {s : ι → X}
    (y : ι → ℝ) (L₁ L₂ : ℝ) {𝓧 : Set X} {D : ℝ}
    (hs : ∀ i ∈ I, s i ∈ 𝓧) (hD : ∀ x ∈ 𝓧, ∀ x' ∈ 𝓧, dist x x' ≤ D)
    {x : X} (hx : x ∈ 𝓧) :
    |lipschitzInterp I hI s y L₁ x - lipschitzInterp I hI s y L₂ x| ≤ |L₁ - L₂| * D := by
  rw [lipschitzInterp_def, lipschitzInterp_def]
  have hsplit : (lipschitzCeiling I hI s y L₁ x + lipschitzFloor I hI s y L₁ x) / 2 -
      (lipschitzCeiling I hI s y L₂ x + lipschitzFloor I hI s y L₂ x) / 2 =
      ((lipschitzCeiling I hI s y L₁ x - lipschitzCeiling I hI s y L₂ x) +
        (lipschitzFloor I hI s y L₁ x - lipschitzFloor I hI s y L₂ x)) / 2 := by ring
  rw [hsplit, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hc := abs_lipschitzCeiling_param_sub_le I hI y L₁ L₂ hs hD hx
  have hf := abs_lipschitzFloor_param_sub_le I hI y L₁ L₂ hs hD hx
  have hadd := abs_add_le (lipschitzCeiling I hI s y L₁ x - lipschitzCeiling I hI s y L₂ x)
    (lipschitzFloor I hI s y L₁ x - lipschitzFloor I hI s y L₂ x)
  linarith

/-- The LACKI estimator with `lam = 2 * ebar` never exceeds any nonnegative Lipschitz constant
`Lstar` of `f` on `𝓧` when `|e_i| ≤ ebar`. -/
theorem lackiLipConst_le (I : Finset ι) {s : ι → X} {f : X → ℝ} {e : ι → ℝ} {𝓧 : Set X}
    {Lstar ebar : ℝ}
    (hLip : ∀ x ∈ 𝓧, ∀ y ∈ 𝓧, |f x - f y| ≤ Lstar * dist x y) (hLstar : 0 ≤ Lstar)
    (he : ∀ i ∈ I, |e i| ≤ ebar) (hs : ∀ i ∈ I, s i ∈ 𝓧) :
    lackiLipConst I s (fun i ↦ f (s i) + e i) (2 * ebar) ≤ Lstar := by
  dsimp [lackiLipConst]
  split_ifs with hU
  · refine max_le hLstar (Finset.sup'_le hU _ fun p hp ↦ ?_)
    have hp' := Finset.mem_filter.mp hp
    have hp1 : p.1 ∈ I := (Finset.mem_product.mp hp'.1).1
    have hp2 : p.2 ∈ I := (Finset.mem_product.mp hp'.1).2
    have hdist : 0 < dist (s p.1) (s p.2) := hp'.2
    refine (div_le_iff₀ hdist).mpr ?_
    have hdiff : |(f (s p.1) + e p.1) - (f (s p.2) + e p.2)| - 2 * ebar ≤
        |f (s p.1) - f (s p.2)| := by
      have htri : |(f (s p.1) + e p.1) - (f (s p.2) + e p.2)| ≤
          |f (s p.1) - f (s p.2)| + (|e p.1| + |e p.2|) := by
        have heq : (f (s p.1) + e p.1) - (f (s p.2) + e p.2) =
            (f (s p.1) - f (s p.2)) + (e p.1 - e p.2) := by ring
        rw [heq]
        exact (abs_add_le _ _).trans (add_le_add le_rfl (abs_sub _ _))
      linarith [he p.1 hp1, he p.2 hp2]
    exact hdiff.trans (hLip (s p.1) (hs p.1 hp1) (s p.2) (hs p.2 hp2))
  · exact hLstar

/-- Specialization of `lackiLipConst_le` to `bestLipschitzOn f 𝓧`. -/
theorem lackiLipConst_le_bestLipschitzOn (I : Finset ι) {s : ι → X} {f : X → ℝ} {e : ι → ℝ}
    {𝓧 : Set X} {L₀ : ℝ≥0} {ebar : ℝ} (hf : LipschitzOnWith L₀ f 𝓧)
    (he : ∀ i ∈ I, |e i| ≤ ebar) (hs : ∀ i ∈ I, s i ∈ 𝓧) :
    lackiLipConst I s (fun i ↦ f (s i) + e i) (2 * ebar) ≤ bestLipschitzOn f 𝓧 :=
  lackiLipConst_le I (fun _ hx _ hy ↦ abs_sub_le_bestLipschitzOn_mul hf hx hy)
    (bestLipschitzOn_nonneg f 𝓧) he hs

/-- Each coordinate of an `Lstar`-Lipschitz function `(X → Fin l → ℝ)` (under the $\ell^1$ output
norm) is `Lstar`-Lipschitz. -/
theorem abs_coord_sub_le_of_l1_lipschitz {l : ℕ} {f : X → Fin l → ℝ} {𝓧 : Set X} {Lstar : ℝ}
    (hLip : ∀ x ∈ 𝓧, ∀ y ∈ 𝓧, ∑ j : Fin l, |f x j - f y j| ≤ Lstar * dist x y)
    (j : Fin l) {x y : X} (hx : x ∈ 𝓧) (hy : y ∈ 𝓧) :
    |f x j - f y j| ≤ Lstar * dist x y :=
  (Finset.single_le_sum (fun k _ ↦ abs_nonneg (f x k - f y k)) (Finset.mem_univ j)).trans
    (hLip x hx y hy)

/-- Uniform deterministic $\ell^1$ bound on `multiLipschitzInterp`. -/
theorem sum_abs_multiLipschitzInterp_sub_le_const {l : ℕ} (I : Finset ι) (hI : I.Nonempty)
    {s : ι → X} {f : X → Fin l → ℝ} {e : ι → Fin l → ℝ} {𝓧 : Set X} {Lstar L : ℝ}
    {ebar : Fin l → ℝ} {D : ℝ}
    (hLip : ∀ x ∈ 𝓧, ∀ y ∈ 𝓧, ∑ j : Fin l, |f x j - f y j| ≤ Lstar * dist x y)
    (hLstar : 0 ≤ Lstar) (hL : Lstar ≤ L)
    (he : ∀ i ∈ I, ∀ j : Fin l, |e i j| ≤ ebar j) (hs : ∀ i ∈ I, s i ∈ 𝓧)
    (hD : ∀ x ∈ 𝓧, ∀ y ∈ 𝓧, dist x y ≤ D) {x : X} (hx : x ∈ 𝓧) :
    ∑ j : Fin l, |multiLipschitzInterp I hI s (fun i j ↦ f (s i) j + e i j) L x j - f x j| ≤
      ∑ j : Fin l, (ebar j + ((Lstar + L) / 2) * D) :=
  Finset.sum_le_sum fun j _ ↦ by
    simpa only [multiLipschitzInterp_apply] using abs_lipschitzInterp_sub_le_const I hI
      (fun u hu v hv ↦ abs_coord_sub_le_of_l1_lipschitz hLip j hu hv) hLstar hL
      (fun i hi ↦ he i hi j) hs hD hx

end EnvelopeBounds

/-! ### Noise, Sampling, and Input-Space Geometry Assumptions -/

section Assumptions

/-- General bounded tight-support i.i.d. noise assumption:
`(e_k)` are independent and identically distributed random variables bounded a.s. in
`[-ebar, ebar]` (`ebar > 0`), with positive probability of visiting every nondegenerate boundary
neighborhood `(ebar - ε, ebar]` and `[-ebar, -ebar + ε)`. -/
def IsGeneralNoise {Ω ι : Type*} [MeasurableSpace Ω] (e : ι → Ω → ℝ) (P : Measure Ω)
    (ebar : ℝ) : Prop :=
  0 < ebar ∧ iIndepFun e P ∧ (∀ k₁ k₂, IdentDistrib (e k₁) (e k₂) P P) ∧
    (∀ k, ∀ᵐ ω ∂P, e k ω ∈ Set.Icc (-ebar) ebar) ∧
    ∃ epsbar > 0, ∀ k, ∀ ε ∈ Set.Ioo 0 epsbar,
      0 < P.real {ω | ebar - ε < e k ω} ∧ 0 < P.real {ω | e k ω < -ebar + ε}

/-- Definitional unfolding of `IsGeneralNoise`. -/
theorem isGeneralNoise_def {Ω ι : Type*} [MeasurableSpace Ω] (e : ι → Ω → ℝ) (P : Measure Ω)
    (ebar : ℝ) :
    IsGeneralNoise e P ebar =
      (0 < ebar ∧ iIndepFun e P ∧ (∀ k₁ k₂, IdentDistrib (e k₁) (e k₂) P P) ∧
        (∀ k, ∀ᵐ ω ∂P, e k ω ∈ Set.Icc (-ebar) ebar) ∧
        ∃ epsbar > 0, ∀ k, ∀ ε ∈ Set.Ioo 0 epsbar,
          0 < P.real {ω | ebar - ε < e k ω} ∧ 0 < P.real {ω | e k ω < -ebar + ε}) := rfl

/-- Logical equivalence for `IsGeneralNoise`. -/
@[simp, grind =]
theorem isGeneralNoise_iff {Ω ι : Type*} [MeasurableSpace Ω] (e : ι → Ω → ℝ) (P : Measure Ω)
    (ebar : ℝ) :
    IsGeneralNoise e P ebar ↔
      (0 < ebar ∧ iIndepFun e P ∧ (∀ k₁ k₂, IdentDistrib (e k₁) (e k₂) P P) ∧
        (∀ k, ∀ᵐ ω ∂P, e k ω ∈ Set.Icc (-ebar) ebar) ∧
        ∃ epsbar > 0, ∀ k, ∀ ε ∈ Set.Ioo 0 epsbar,
          0 < P.real {ω | ebar - ε < e k ω} ∧ 0 < P.real {ω | e k ω < -ebar + ε}) :=
  Iff.rfl

/-- Every `IsGeneralNoise` process sits on a probability space. -/
theorem IsGeneralNoise.isProbabilityMeasure {Ω ι : Type*} [MeasurableSpace Ω] {e : ι → Ω → ℝ}
    {P : Measure Ω} {ebar : ℝ} (h : IsGeneralNoise e P ebar) : IsProbabilityMeasure P :=
  h.2.1.isProbabilityMeasure

/-- Boundary tail noise assumption: `IsGeneralNoise` together with an
$\eta$-power-law lower bound `γ * ε ^ η < P(e_k > ebar - ε)` and
`γ * ε ^ η < P(e_k < -ebar + ε)` near the support endpoints (`η > 0`). -/
def IsBoundaryNoise {Ω ι : Type*} [MeasurableSpace Ω] (e : ι → Ω → ℝ) (P : Measure Ω)
    (ebar η : ℝ) : Prop :=
  IsGeneralNoise e P ebar ∧ 0 < η ∧
    ∃ epsbar > 0, ∃ γ > 0, ∀ k, ∀ ε ∈ Set.Ioo 0 epsbar,
      γ * ε ^ η < P.real {ω | ebar - ε < e k ω} ∧
      γ * ε ^ η < P.real {ω | e k ω < -ebar + ε}

/-- Definitional unfolding of `IsBoundaryNoise`. -/
theorem isBoundaryNoise_def {Ω ι : Type*} [MeasurableSpace Ω] (e : ι → Ω → ℝ) (P : Measure Ω)
    (ebar η : ℝ) :
    IsBoundaryNoise e P ebar η =
      (IsGeneralNoise e P ebar ∧ 0 < η ∧
        ∃ epsbar > 0, ∃ γ > 0, ∀ k, ∀ ε ∈ Set.Ioo 0 epsbar,
          γ * ε ^ η < P.real {ω | ebar - ε < e k ω} ∧
          γ * ε ^ η < P.real {ω | e k ω < -ebar + ε}) := rfl

/-- Logical equivalence for `IsBoundaryNoise`. -/
@[simp, grind =]
theorem isBoundaryNoise_iff {Ω ι : Type*} [MeasurableSpace Ω] (e : ι → Ω → ℝ) (P : Measure Ω)
    (ebar η : ℝ) :
    IsBoundaryNoise e P ebar η ↔
      (IsGeneralNoise e P ebar ∧ 0 < η ∧
        ∃ epsbar > 0, ∃ γ > 0, ∀ k, ∀ ε ∈ Set.Ioo 0 epsbar,
          γ * ε ^ η < P.real {ω | ebar - ε < e k ω} ∧
          γ * ε ^ η < P.real {ω | e k ω < -ebar + ε}) :=
  Iff.rfl

/-- `IsBoundaryNoise` implies `IsGeneralNoise`. -/
theorem IsBoundaryNoise.isGeneralNoise {Ω ι : Type*} [MeasurableSpace Ω] {e : ι → Ω → ℝ}
    {P : Measure Ω} {ebar η : ℝ} (h : IsBoundaryNoise e P ebar η) : IsGeneralNoise e P ebar :=
  h.1

/-- Multi-dimensional noise assumption: a sequence of vector-valued noise random
variables `e : ι → Ω → Fin l → ℝ` is bounded and tight componentwise, with i.i.d. vector laws
across `k`. -/
def IsMultiNoise {Ω ι : Type*} [MeasurableSpace Ω] {l : ℕ} (e : ι → Ω → Fin l → ℝ)
    (P : Measure Ω) (ebar : Fin l → ℝ) : Prop :=
  (∀ j, 0 < ebar j) ∧ iIndepFun e P ∧ (∀ k₁ k₂, IdentDistrib (e k₁) (e k₂) P P) ∧
    (∀ k j, ∀ᵐ ω ∂P, e k ω j ∈ Set.Icc (-ebar j) (ebar j)) ∧
    ∀ j, ∃ epsbar > 0, ∀ k, ∀ ε ∈ Set.Ioo 0 epsbar,
      0 < P.real {ω | ebar j - ε < e k ω j} ∧ 0 < P.real {ω | e k ω j < -ebar j + ε}

/-- Definitional unfolding of `IsMultiNoise`. -/
theorem isMultiNoise_def {Ω ι : Type*} [MeasurableSpace Ω] {l : ℕ} (e : ι → Ω → Fin l → ℝ)
    (P : Measure Ω) (ebar : Fin l → ℝ) :
    IsMultiNoise e P ebar =
      ((∀ j, 0 < ebar j) ∧ iIndepFun e P ∧ (∀ k₁ k₂, IdentDistrib (e k₁) (e k₂) P P) ∧
        (∀ k j, ∀ᵐ ω ∂P, e k ω j ∈ Set.Icc (-ebar j) (ebar j)) ∧
        ∀ j, ∃ epsbar > 0, ∀ k, ∀ ε ∈ Set.Ioo 0 epsbar,
          0 < P.real {ω | ebar j - ε < e k ω j} ∧ 0 < P.real {ω | e k ω j < -ebar j + ε}) :=
  rfl

/-- Logical equivalence for `IsMultiNoise`. -/
@[simp, grind =]
theorem isMultiNoise_iff {Ω ι : Type*} [MeasurableSpace Ω] {l : ℕ} (e : ι → Ω → Fin l → ℝ)
    (P : Measure Ω) (ebar : Fin l → ℝ) :
    IsMultiNoise e P ebar ↔
      ((∀ j, 0 < ebar j) ∧ iIndepFun e P ∧ (∀ k₁ k₂, IdentDistrib (e k₁) (e k₂) P P) ∧
        (∀ k j, ∀ᵐ ω ∂P, e k ω j ∈ Set.Icc (-ebar j) (ebar j)) ∧
        ∀ j, ∃ epsbar > 0, ∀ k, ∀ ε ∈ Set.Ioo 0 epsbar,
          0 < P.real {ω | ebar j - ε < e k ω j} ∧ 0 < P.real {ω | e k ω j < -ebar j + ε}) :=
  Iff.rfl

/-- Each coordinate process `k ↦ fun ω ↦ e k ω j` of `IsMultiNoise` satisfies
`IsGeneralNoise`. -/
theorem IsMultiNoise.coord {Ω ι : Type*} [MeasurableSpace Ω] {l : ℕ} {e : ι → Ω → Fin l → ℝ}
    {P : Measure Ω} {ebar : Fin l → ℝ} (h : IsMultiNoise e P ebar) (j : Fin l) :
    IsGeneralNoise (fun k ω ↦ e k ω j) P (ebar j) := by
  refine ⟨h.1 j, h.2.1.comp (fun _ v ↦ v j) (fun _ ↦ measurable_pi_apply j), ?_,
    (fun k ↦ h.2.2.2.1 k j), h.2.2.2.2 j⟩
  intro k₁ k₂
  exact (h.2.2.1 k₁ k₂).comp (measurable_pi_apply j)

/-- A sequence of sets `(G n)` becomes uniformly dense in `𝓧` at rate `r : ℕ → ℝ`:
each `G n` is nonempty, `0 ≤ r n`, `r n → 0`, and `inf_{s ∈ G n} dist s x ≤ r n` for every
`x ∈ 𝓧`. -/
def IsUniformlyDenseAtRate {X : Type*} [PseudoMetricSpace X] (G : ℕ → Set X) (𝓧 : Set X)
    (r : ℕ → ℝ) : Prop :=
  (∀ n, (G n).Nonempty) ∧ (∀ n, 0 ≤ r n) ∧ Tendsto r atTop (𝓝 0) ∧
    ∀ n, ∀ x ∈ 𝓧, sInf ((fun s ↦ dist s x) '' G n) ≤ r n

/-- Definitional unfolding of `IsUniformlyDenseAtRate`. -/
theorem isUniformlyDenseAtRate_def {X : Type*} [PseudoMetricSpace X] (G : ℕ → Set X) (𝓧 : Set X)
    (r : ℕ → ℝ) :
    IsUniformlyDenseAtRate G 𝓧 r =
      ((∀ n, (G n).Nonempty) ∧ (∀ n, 0 ≤ r n) ∧ Tendsto r atTop (𝓝 0) ∧
        ∀ n, ∀ x ∈ 𝓧, sInf ((fun s ↦ dist s x) '' G n) ≤ r n) := rfl

/-- Logical equivalence for `IsUniformlyDenseAtRate`. -/
@[simp, grind =]
theorem isUniformlyDenseAtRate_iff {X : Type*} [PseudoMetricSpace X] (G : ℕ → Set X) (𝓧 : Set X)
    (r : ℕ → ℝ) :
    IsUniformlyDenseAtRate G 𝓧 r ↔
      ((∀ n, (G n).Nonempty) ∧ (∀ n, 0 ≤ r n) ∧ Tendsto r atTop (𝓝 0) ∧
        ∀ n, ∀ x ∈ 𝓧, sInf ((fun s ↦ dist s x) '' G n) ≤ r n) := Iff.rfl

/-- Existential uniform-density predicate: there exists a vanishing rate `r` witnessing
`IsUniformlyDenseAtRate G 𝓧 r`. -/
def IsUniformlyDense {X : Type*} [PseudoMetricSpace X] (G : ℕ → Set X) (𝓧 : Set X) : Prop :=
  ∃ r : ℕ → ℝ, IsUniformlyDenseAtRate G 𝓧 r

/-- Definitional unfolding of `IsUniformlyDense`. -/
theorem isUniformlyDense_def {X : Type*} [PseudoMetricSpace X] (G : ℕ → Set X) (𝓧 : Set X) :
    IsUniformlyDense G 𝓧 = ∃ r : ℕ → ℝ, IsUniformlyDenseAtRate G 𝓧 r := rfl

/-- Logical equivalence for `IsUniformlyDense`. -/
@[simp, grind =]
theorem isUniformlyDense_iff {X : Type*} [PseudoMetricSpace X] (G : ℕ → Set X) (𝓧 : Set X) :
    IsUniformlyDense G 𝓧 ↔ ∃ r : ℕ → ℝ, IsUniformlyDenseAtRate G 𝓧 r := Iff.rfl

/-- Given `IsUniformlyDenseAtRate G 𝓧 r` and any `δ > 0`, every `x ∈ 𝓧` lies within distance
`< r n + δ` of some point in `G n`. -/
theorem IsUniformlyDenseAtRate.exists_dist_lt {X : Type*} [PseudoMetricSpace X]
    {G : ℕ → Set X} {𝓧 : Set X} {r : ℕ → ℝ} (hG : IsUniformlyDenseAtRate G 𝓧 r)
    (n : ℕ) {x : X} (hx : x ∈ 𝓧) {δ : ℝ} (hδ : 0 < δ) :
    ∃ s ∈ G n, dist x s < r n + δ := by
  have hne : ((fun s ↦ dist s x) '' G n).Nonempty := (hG.1 n).image _
  have hlt : sInf ((fun s ↦ dist s x) '' G n) < r n + δ :=
    (hG.2.2.2 n x hx).trans_lt (lt_add_of_pos_right _ hδ)
  obtain ⟨d, hmem, hds⟩ :=
    (csInf_lt_iff ⟨0, fun _ h ↦ by rcases h with ⟨_, _, rfl⟩; exact dist_nonneg⟩ hne).mp hlt
  obtain ⟨s, hs, rfl⟩ := hmem
  exact ⟨s, hs, by rwa [dist_comm]⟩

/-- Canonical Lebesgue Haar measure on `PiLp p (fun _ : Fin d ↦ ℝ)` pushed forward from
`MeasureTheory.volume` on `Fin d → ℝ`. -/
noncomputable def haarPiLp (p : ℝ≥0∞) (d : ℕ) :
    Measure (PiLp p (fun _ : Fin d ↦ ℝ)) :=
  Measure.map (WithLp.toLp p) (volume : Measure (Fin d → ℝ))

/-- Definitional unfolding of `haarPiLp`. -/
theorem haarPiLp_def (p : ℝ≥0∞) (d : ℕ) :
    haarPiLp p d = Measure.map (WithLp.toLp p) (volume : Measure (Fin d → ℝ)) := rfl

/-- `haarPiLp p d` is an additive Haar measure on `PiLp p (fun _ : Fin d ↦ ℝ)`. -/
theorem isAddHaarMeasure_haarPiLp (p : ℝ≥0∞) (d : ℕ) [Fact (1 ≤ p)] :
    (haarPiLp p d).IsAddHaarMeasure := by
  let e : (Fin d → ℝ) ≃L[ℝ] PiLp p (fun _ : Fin d ↦ ℝ) :=
    (PiLp.continuousLinearEquiv p ℝ (fun _ : Fin d ↦ ℝ)).symm
  change (Measure.map e volume).IsAddHaarMeasure
  exact ContinuousLinearEquiv.isAddHaarMeasure_map e volume

/-- Exact scaling formula for the `haarPiLp` measure of an open ball of positive radius `0 < r`. -/
theorem haarPiLp_ball_of_pos {p : ℝ≥0∞} {d : ℕ} [Fact (1 ≤ p)]
    (x : PiLp p (fun _ : Fin d ↦ ℝ)) {r : ℝ} (hr : 0 < r) :
    haarPiLp p d (Metric.ball x r) =
      ENNReal.ofReal (r ^ d) * haarPiLp p d (Metric.ball 0 1) := by
  have : (haarPiLp p d).IsAddHaarMeasure := isAddHaarMeasure_haarPiLp p d
  have hfin : Module.finrank ℝ (PiLp p (fun _ : Fin d ↦ ℝ)) = d := by
    rw [(PiLp.continuousLinearEquiv p ℝ (fun _ : Fin d ↦ ℝ)).toLinearEquiv.finrank_eq,
      Module.finrank_fin_fun]
  simpa only [hfin] using Measure.addHaar_ball_of_pos (haarPiLp p d) x hr

/-- `haarPiLp p d (Metric.ball 0 1)` is strictly positive and finite. -/
theorem haarPiLp_ball_zero_pos_and_ne_top (p : ℝ≥0∞) (d : ℕ) [Fact (1 ≤ p)] :
    0 < haarPiLp p d (Metric.ball 0 1) ∧ haarPiLp p d (Metric.ball 0 1) ≠ ⊤ := by
  have : (haarPiLp p d).IsAddHaarMeasure := isAddHaarMeasure_haarPiLp p d
  exact ⟨Metric.isOpen_ball.measure_pos _ (Metric.nonempty_ball.mpr zero_lt_one),
    (Metric.isBounded_ball.measure_lt_top).ne⟩

/-- Geometric regularity assumption: `𝓧` is compact and convex in
`PiLp p (fun _ : Fin d ↦ ℝ)`, and there exist `r₀ > 0` and `θ ∈ (0, 1]` such that for all
`x ∈ 𝓧` and `r ∈ (0, r₀)`, `θ * vol(B_r(x)) ≤ vol(B_r(x) ∩ 𝓧)`. -/
def HasRegularBallGeom {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (𝓧 : Set (PiLp p (fun _ : Fin d ↦ ℝ))) : Prop :=
  IsCompact 𝓧 ∧ Convex ℝ 𝓧 ∧
    ∃ r₀ > 0, ∃ θ ∈ Set.Ioc (0 : ℝ) 1, ∀ x ∈ 𝓧, ∀ r ∈ Set.Ioo 0 r₀,
      θ * (haarPiLp p d (Metric.ball x r)).toReal ≤
        (haarPiLp p d (Metric.ball x r ∩ 𝓧)).toReal

/-- Definitional unfolding of `HasRegularBallGeom`. -/
theorem hasRegularBallGeom_def {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (𝓧 : Set (PiLp p (fun _ : Fin d ↦ ℝ))) :
    HasRegularBallGeom 𝓧 =
      (IsCompact 𝓧 ∧ Convex ℝ 𝓧 ∧
        ∃ r₀ > 0, ∃ θ ∈ Set.Ioc (0 : ℝ) 1, ∀ x ∈ 𝓧, ∀ r ∈ Set.Ioo 0 r₀,
          θ * (haarPiLp p d (Metric.ball x r)).toReal ≤
            (haarPiLp p d (Metric.ball x r ∩ 𝓧)).toReal) := rfl

/-- Logical equivalence for `HasRegularBallGeom`. -/
@[simp, grind =]
theorem hasRegularBallGeom_iff {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (𝓧 : Set (PiLp p (fun _ : Fin d ↦ ℝ))) :
    HasRegularBallGeom 𝓧 ↔
      (IsCompact 𝓧 ∧ Convex ℝ 𝓧 ∧
        ∃ r₀ > 0, ∃ θ ∈ Set.Ioc (0 : ℝ) 1, ∀ x ∈ 𝓧, ∀ r ∈ Set.Ioo 0 r₀,
          θ * (haarPiLp p d (Metric.ball x r)).toReal ≤
            (haarPiLp p d (Metric.ball x r ∩ 𝓧)).toReal) := Iff.rfl

private lemma volume_pi_map_signFlip (d : ℕ) (ε : Fin d → Bool) :
    Measure.map (fun (x : Fin d → ℝ) i ↦ if ε i then x i else -x i)
      (volume : Measure (Fin d → ℝ)) = volume := by
  let g : (i : Fin d) → ℝ → ℝ := fun i t ↦ if ε i then t else -t
  have hg : ∀ i, MeasurePreserving (g i) volume volume := fun i ↦ by
    cases hε : ε i
    · simpa [g, hε] using Measure.measurePreserving_neg (volume : Measure ℝ)
    · have hgid : g i = id := funext fun t ↦ by simp [g, hε]
      rw [hgid]
      exact MeasurePreserving.id (volume : Measure ℝ)
  exact (volume_preserving_pi hg).map_eq

/-- The unit hypercube `[0, 1]^d` in `PiLp p (fun _ : Fin d ↦ ℝ)` satisfies `HasRegularBallGeom`
with `r₀ = 1 / 2` and `θ = (2 : ℝ)⁻¹ ^ d`. -/
theorem hasRegularBallGeom_unitCube (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    HasRegularBallGeom {x : PiLp p (fun _ : Fin d ↦ ℝ) | ∀ i : Fin d, x i ∈ Set.Icc (0 : ℝ) 1} := by
  let 𝓧 : Set (PiLp p (fun _ : Fin d ↦ ℝ)) :=
    {x | ∀ i : Fin d, x i ∈ Set.Icc (0 : ℝ) 1}
  have h𝓧_eq : 𝓧 = WithLp.toLp p '' Set.pi Set.univ fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1 := by
    ext x
    simp only [𝓧, Set.mem_ofPred_eq, Set.mem_image, Set.mem_pi, Set.mem_univ, forall_true_left]
    exact ⟨fun hx ↦ ⟨WithLp.ofLp x, hx, rfl⟩, fun ⟨y, hy, hyx⟩ ↦ by subst hyx; exact hy⟩
  have hcomp : IsCompact 𝓧 := by
    rw [h𝓧_eq]
    exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image
      (PiLp.continuousLinearEquiv p ℝ (fun _ : Fin d ↦ ℝ)).symm.continuous
  have hconv : Convex ℝ 𝓧 := by
    intro x hx y hy a b ha hb hab i
    exact (convex_Icc (0 : ℝ) 1) (hx i) (hy i) ha hb hab
  refine ⟨hcomp, hconv, 1 / 2, by norm_num, (2 : ℝ)⁻¹ ^ d,
    ⟨pow_pos (by norm_num) d, pow_le_one₀ (by norm_num) (by norm_num)⟩, ?_⟩
  intro x hx r hr
  have : (haarPiLp p d).IsAddHaarMeasure := isAddHaarMeasure_haarPiLp p d
  let σ : Fin d → ℝ := fun i ↦ if x i ≤ 1 / 2 then 1 else -1
  let V : Set (PiLp p (fun _ : Fin d ↦ ℝ)) :=
    {v | ‖v‖ < r ∧ ∀ i : Fin d, 0 < σ i * v i}
  have hV_sub_ball : V ⊆ Metric.ball (0 : PiLp p (fun _ : Fin d ↦ ℝ)) r := fun v hv ↦ by
    simpa [Metric.mem_ball, dist_zero_right] using hv.1
  have hV_open : IsOpen V := by
    have h1 : IsOpen {v : PiLp p (fun _ : Fin d ↦ ℝ) | ‖v‖ < r} := by
      simpa only [Metric.ball, dist_zero_right] using
        (Metric.isOpen_ball (x := (0 : PiLp p (fun _ : Fin d ↦ ℝ))) (ε := r))
    have h2 : IsOpen {v : PiLp p (fun _ : Fin d ↦ ℝ) | ∀ i : Fin d, 0 < σ i * v i} := by
      have heq : {v : PiLp p (fun _ : Fin d ↦ ℝ) | ∀ i : Fin d, 0 < σ i * v i} =
          ⋂ i : Fin d, {v : PiLp p (fun _ : Fin d ↦ ℝ) | 0 < σ i * v i} := by
        ext v; simp
      rw [heq]
      refine isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const ?_
      exact continuous_const.mul (PiLp.continuous_apply p _ i)
    exact h1.inter h2
  have hV_sub : (x + ·) '' V ⊆ Metric.ball x r ∩ 𝓧 := by
    rintro _ ⟨v, hv, rfl⟩
    refine ⟨?_, ?_⟩
    · dsimp only
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
      exact hv.1
    · intro i
      dsimp only
      rw [PiLp.add_apply]
      have hvi_abs : |v i| ≤ ‖v‖ := by
        simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v i
      have hvi_lt : |v i| < 1 / 2 := hvi_abs.trans_lt (hv.1.trans hr.2)
      have hσv := hv.2 i
      dsimp only [σ] at hσv
      split_ifs at hσv with hxi
      · have hlt : v i < 1 / 2 := (abs_lt.mp hvi_lt).2
        exact ⟨by linarith [(hx i).1], by linarith⟩
      · have hgt : -(1 / 2 : ℝ) < v i := (abs_lt.mp hvi_lt).1
        exact ⟨by linarith, by linarith [(hx i).2]⟩
  have hV_meas : haarPiLp p d V ≤ haarPiLp p d (Metric.ball x r ∩ 𝓧) := by
    calc
      haarPiLp p d V = haarPiLp p d ((x + ·) '' V) := by
        have himg : (x + ·) '' V = (-x + ·) ⁻¹' V := by
          ext y
          simp only [Set.mem_image, Set.mem_preimage]
          exact ⟨fun ⟨v, hv, hy⟩ ↦ by simpa [← hy] using hv,
            fun hy ↦ ⟨-x + y, hy, by simp⟩⟩
        rw [himg, measure_preimage_add]
      _ ≤ haarPiLp p d (Metric.ball x r ∩ 𝓧) := measure_mono hV_sub
  let flip : (Fin d → Bool) → (PiLp p (fun _ : Fin d ↦ ℝ) → PiLp p (fun _ : Fin d ↦ ℝ)) :=
    fun ε v ↦ WithLp.toLp p fun i ↦ if ε i then v i else -v i
  have hflip_meas : ∀ ε, Measurable (flip ε) := fun ε ↦
    (WithLp.measurable_toLp p _).comp
      (measurable_pi_iff.mpr fun i ↦ by
        cases ε i
        · exact (PiLp.continuous_apply p _ i).measurable.neg
        · exact (PiLp.continuous_apply p _ i).measurable)
  have hflip_pres : ∀ ε, MeasurePreserving (flip ε) (haarPiLp p d) (haarPiLp p d) := fun ε ↦ by
    refine ⟨hflip_meas ε, ?_⟩
    rw [haarPiLp_def, Measure.map_map (hflip_meas ε) (WithLp.measurable_toLp p _)]
    have hcomp_eq : (flip ε ∘ WithLp.toLp p) =
        WithLp.toLp p ∘ (fun (x : Fin d → ℝ) i ↦ if ε i then x i else -x i) := rfl
    have hsign_meas : Measurable (fun (x : Fin d → ℝ) i ↦ if ε i then x i else -x i) :=
      measurable_pi_iff.mpr fun i ↦ by
        cases ε i
        · exact (measurable_pi_apply i).neg
        · exact measurable_pi_apply i
    rw [hcomp_eq, ← Measure.map_map (WithLp.measurable_toLp p _) hsign_meas,
      volume_pi_map_signFlip d ε]
  let Z : Set (PiLp p (fun _ : Fin d ↦ ℝ)) := ⋃ i : Fin d, {v | v i = 0}
  have hZ_null : haarPiLp p d Z = 0 := by
    refine measure_iUnion_null fun i ↦ ?_
    let proj : PiLp p (fun _ : Fin d ↦ ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun v ↦ v i
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hker : {v : PiLp p (fun _ : Fin d ↦ ℝ) | v i = 0} =
        (LinearMap.ker proj : Set (PiLp p (fun _ : Fin d ↦ ℝ))) := rfl
    have hne_top : LinearMap.ker proj ≠ ⊤ := by
      intro htop
      let eᵢ : PiLp p (fun _ : Fin d ↦ ℝ) := WithLp.toLp p fun j ↦ if j = i then (1 : ℝ) else 0
      have hmem : eᵢ ∈ LinearMap.ker proj := htop ▸ Submodule.mem_top
      have h0 : (eᵢ i) = 0 := hmem
      simp [eᵢ] at h0
    rw [hker]
    exact Measure.addHaar_submodule (haarPiLp p d) (LinearMap.ker proj) hne_top
  have hcover : Metric.ball (0 : PiLp p (fun _ : Fin d ↦ ℝ)) r \ Z ⊆
      ⋃ ε : Fin d → Bool, (flip ε) ⁻¹' V := by
    rintro v ⟨hv_ball, hv_nz⟩
    have hv_nz' : ∀ i : Fin d, v i ≠ 0 := fun i hi ↦ hv_nz (Set.mem_iUnion.mpr ⟨i, hi⟩)
    let ε : Fin d → Bool := fun i ↦ decide (0 < σ i * v i)
    refine Set.mem_iUnion.mpr ⟨ε, ?_⟩
    have hnorm_flip : ‖flip ε v‖ = ‖v‖ := by
      have hpt : ∀ i, ‖(flip ε v) i‖ = ‖v i‖ := fun i ↦ by
        dsimp [flip]
        cases ε i <;> simp
      by_cases hp : p = ∞
      · subst hp
        simp only [PiLp.norm_eq_ciSup, hpt]
      · have hp_pos : 0 < p.toReal :=
          ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
        simp only [PiLp.norm_eq_sum hp_pos, hpt]
    refine ⟨by simpa [Metric.mem_ball, dist_zero_right, hnorm_flip] using hv_ball, fun i ↦ ?_⟩
    dsimp [flip]
    by_cases hpos : 0 < σ i * v i
    · have hεi : ε i = true := decide_eq_true hpos
      simpa [hεi] using hpos
    · have hεi : ε i = false := decide_eq_false hpos
      have hneg : σ i * v i < 0 := lt_of_le_of_ne (not_lt.mp hpos) (by
        intro h0
        have hσ0 : σ i ≠ 0 := by dsimp [σ]; split_ifs <;> norm_num
        exact hv_nz' i ((mul_eq_zero.mp h0).resolve_left hσ0))
      have hmul : 0 < σ i * (-v i) := by linarith
      simpa [hεi] using hmul
  have hball_le : haarPiLp p d (Metric.ball (0 : PiLp p (fun _ : Fin d ↦ ℝ)) r) ≤
      (2 : ℝ≥0∞) ^ d * haarPiLp p d V := by
    calc
      haarPiLp p d (Metric.ball 0 r)
          = haarPiLp p d (Metric.ball 0 r \ Z) := (measure_sdiff_null hZ_null).symm
      _ ≤ haarPiLp p d (⋃ ε : Fin d → Bool, (flip ε) ⁻¹' V) := measure_mono hcover
      _ ≤ ∑ ε : Fin d → Bool, haarPiLp p d ((flip ε) ⁻¹' V) := measure_iUnion_fintype_le _ _
      _ = ∑ _ε : Fin d → Bool, haarPiLp p d V :=
          Finset.sum_congr rfl fun ε _ ↦
            (hflip_pres ε).measure_preimage hV_open.measurableSet.nullMeasurableSet
      _ = (2 : ℝ≥0∞) ^ d * haarPiLp p d V := by
          simp [Finset.sum_const, Fintype.card_bool]
  have hball_x_le : haarPiLp p d (Metric.ball x r) ≤
      (2 : ℝ≥0∞) ^ d * haarPiLp p d (Metric.ball x r ∩ 𝓧) := by
    rw [Measure.addHaar_ball_center (haarPiLp p d) x r]
    exact hball_le.trans (mul_le_mul_right hV_meas _)
  have hfin_inter : haarPiLp p d (Metric.ball x r ∩ 𝓧) ≠ ⊤ :=
    ((measure_mono Set.inter_subset_left).trans_lt Metric.isBounded_ball.measure_lt_top).ne
  have hreal_le : (haarPiLp p d (Metric.ball x r)).toReal ≤
      (2 : ℝ) ^ d * (haarPiLp p d (Metric.ball x r ∩ 𝓧)).toReal := by
    have hne : (2 : ℝ≥0∞) ^ d * haarPiLp p d (Metric.ball x r ∩ 𝓧) ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.pow_ne_top (by norm_num)) hfin_inter
    have hto := ENNReal.toReal_mono hne hball_x_le
    simpa [ENNReal.toReal_mul, ENNReal.toReal_pow] using hto
  calc
    (2 : ℝ)⁻¹ ^ d * (haarPiLp p d (Metric.ball x r)).toReal
        ≤ (2 : ℝ)⁻¹ ^ d * ((2 : ℝ) ^ d * (haarPiLp p d (Metric.ball x r ∩ 𝓧)).toReal) :=
          mul_le_mul_of_nonneg_left hreal_le (pow_nonneg (by norm_num) d)
    _ = ((2 : ℝ)⁻¹ * 2) ^ d * (haarPiLp p d (Metric.ball x r ∩ 𝓧)).toReal := by
          rw [← mul_assoc, mul_pow]
    _ = (haarPiLp p d (Metric.ball x r ∩ 𝓧)).toReal := by simp

/-- Bounded-below density sampling assumption: `(s_k)` are i.i.d. random points
a.s. inside `𝓧`, whose common law has a measurable Radon-Nikodym density `ρ` with respect to
`haarPiLp p d` bounded below by `c > 0` on `𝓧`. -/
def HasBoundedBelowDensity {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {p : ℝ≥0∞}
    (s : ℕ → Ω → PiLp p (fun _ : Fin d ↦ ℝ)) (P : Measure Ω)
    (𝓧 : Set (PiLp p (fun _ : Fin d ↦ ℝ))) : Prop :=
  IsProbabilityMeasure P ∧ iIndepFun s P ∧ (∀ k₁ k₂, IdentDistrib (s k₁) (s k₂) P P) ∧
    (∀ k, ∀ᵐ ω ∂P, s k ω ∈ 𝓧) ∧
    ∃ c > 0, ∃ ρ : PiLp p (fun _ : Fin d ↦ ℝ) → ℝ≥0∞,
      Measurable ρ ∧ (∀ x ∈ 𝓧, ENNReal.ofReal c ≤ ρ x) ∧
      ∀ k, Measure.map (s k) P = (haarPiLp p d).withDensity ρ

/-- Definitional unfolding of `HasBoundedBelowDensity`. -/
theorem hasBoundedBelowDensity_def {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {p : ℝ≥0∞}
    (s : ℕ → Ω → PiLp p (fun _ : Fin d ↦ ℝ)) (P : Measure Ω)
    (𝓧 : Set (PiLp p (fun _ : Fin d ↦ ℝ))) :
    HasBoundedBelowDensity s P 𝓧 =
      (IsProbabilityMeasure P ∧ iIndepFun s P ∧ (∀ k₁ k₂, IdentDistrib (s k₁) (s k₂) P P) ∧
        (∀ k, ∀ᵐ ω ∂P, s k ω ∈ 𝓧) ∧
        ∃ c > 0, ∃ ρ : PiLp p (fun _ : Fin d ↦ ℝ) → ℝ≥0∞,
          Measurable ρ ∧ (∀ x ∈ 𝓧, ENNReal.ofReal c ≤ ρ x) ∧
          ∀ k, Measure.map (s k) P = (haarPiLp p d).withDensity ρ) := rfl

/-- Logical equivalence for `HasBoundedBelowDensity`. -/
@[simp, grind =]
theorem hasBoundedBelowDensity_iff {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {p : ℝ≥0∞}
    (s : ℕ → Ω → PiLp p (fun _ : Fin d ↦ ℝ)) (P : Measure Ω)
    (𝓧 : Set (PiLp p (fun _ : Fin d ↦ ℝ))) :
    HasBoundedBelowDensity s P 𝓧 ↔
      (IsProbabilityMeasure P ∧ iIndepFun s P ∧ (∀ k₁ k₂, IdentDistrib (s k₁) (s k₂) P P) ∧
        (∀ k, ∀ᵐ ω ∂P, s k ω ∈ 𝓧) ∧
        ∃ c > 0, ∃ ρ : PiLp p (fun _ : Fin d ↦ ℝ) → ℝ≥0∞,
          Measurable ρ ∧ (∀ x ∈ 𝓧, ENNReal.ofReal c ≤ ρ x) ∧
          ∀ k, Measure.map (s k) P = (haarPiLp p d).withDensity ρ) := Iff.rfl

/-- Lower bound on ball hit probability `P.real {ω | s k ω ∈ Metric.ball x r}` under
`HasBoundedBelowDensity` and `HasRegularBallGeom` (`0 < r < r₀`). -/
theorem HasBoundedBelowDensity.measureReal_ball_ge {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {s : ℕ → Ω → PiLp p (fun _ : Fin d ↦ ℝ)} {P : Measure Ω}
    {𝓧 : Set (PiLp p (fun _ : Fin d ↦ ℝ))}
    (hs : HasBoundedBelowDensity s P 𝓧) (h𝓧 : HasRegularBallGeom 𝓧) :
    ∃ C_hit > 0, ∃ r₀ > 0, ∀ k, ∀ x ∈ 𝓧, ∀ r ∈ Set.Ioo 0 r₀,
      C_hit * r ^ d ≤ P.real {ω | s k ω ∈ Metric.ball x r} := by
  have : IsProbabilityMeasure P := hs.1
  have : (haarPiLp p d).IsAddHaarMeasure := isAddHaarMeasure_haarPiLp p d
  obtain ⟨hcomp, -, r₀, hr₀, θ, ⟨hθ₀, _⟩, hreg⟩ := h𝓧
  obtain ⟨c, hc₀, ρ, _, hρ_lb, hmap⟩ := hs.2.2.2.2
  obtain ⟨hv₀, hv_top⟩ := haarPiLp_ball_zero_pos_and_ne_top p d
  refine ⟨c * θ * (haarPiLp p d (Metric.ball 0 1)).toReal,
    mul_pos (mul_pos hc₀ hθ₀) (ENNReal.toReal_pos hv₀.ne' hv_top), r₀, hr₀, ?_⟩
  intro k x hx r hr
  have hmeas_ball : MeasurableSet (Metric.ball x r) := Metric.isOpen_ball.measurableSet
  have hmeas_inter : MeasurableSet (Metric.ball x r ∩ 𝓧) :=
    hmeas_ball.inter hcomp.isClosed.measurableSet
  have hae : AEMeasurable (s k) P := (hs.2.2.1 k k).aemeasurable_fst
  have hP_ge : ENNReal.ofReal c * haarPiLp p d (Metric.ball x r ∩ 𝓧) ≤
      P {ω | s k ω ∈ Metric.ball x r} := by
    have hmap_eq : P {ω | s k ω ∈ Metric.ball x r} =
        Measure.map (s k) P (Metric.ball x r) :=
      (Measure.map_apply_of_aemeasurable hae hmeas_ball).symm
    rw [hmap_eq, hmap k, withDensity_apply ρ hmeas_ball]
    calc
      ENNReal.ofReal c * haarPiLp p d (Metric.ball x r ∩ 𝓧)
          = ∫⁻ _ in Metric.ball x r ∩ 𝓧, ENNReal.ofReal c ∂haarPiLp p d := by
            rw [setLIntegral_const, mul_comm]
      _ ≤ ∫⁻ y in Metric.ball x r ∩ 𝓧, ρ y ∂haarPiLp p d :=
          setLIntegral_mono' hmeas_inter fun y hy ↦ hρ_lb y hy.2
      _ ≤ ∫⁻ y in Metric.ball x r, ρ y ∂haarPiLp p d :=
          lintegral_mono_set Set.inter_subset_left
  have hP_real_ge : c * (haarPiLp p d (Metric.ball x r ∩ 𝓧)).toReal ≤
      P.real {ω | s k ω ∈ Metric.ball x r} := by
    have hto := ENNReal.toReal_mono (measure_ne_top P _) hP_ge
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc₀.le] at hto
  have hball_vol : (haarPiLp p d (Metric.ball x r)).toReal =
      r ^ d * (haarPiLp p d (Metric.ball 0 1)).toReal := by
    rw [haarPiLp_ball_of_pos x hr.1, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg hr.1.le d)]
  have hreg' := hreg x hx r hr
  calc
    c * θ * (haarPiLp p d (Metric.ball 0 1)).toReal * r ^ d
        = c * (θ * (r ^ d * (haarPiLp p d (Metric.ball 0 1)).toReal)) := by ring
    _ = c * (θ * (haarPiLp p d (Metric.ball x r)).toReal) := by rw [hball_vol]
    _ ≤ c * (haarPiLp p d (Metric.ball x r ∩ 𝓧)).toReal :=
          mul_le_mul_of_nonneg_left hreg' hc₀.le
    _ ≤ P.real {ω | s k ω ∈ Metric.ball x r} := hP_real_ge

end Assumptions

/-! ### Concrete Noise Distribution Examples (`Example \ref{example:noise}`) -/

section NoiseExamples

/-- Any i.i.d. real noise sequence whose common law has a measurable Lebesgue density bounded below
by `c > 0` on `[-ebar, ebar]` and vanishing outside `[-ebar, ebar]` satisfies `IsBoundaryNoise` with
exponent `η = 1`. -/
theorem isBoundaryNoise_of_density_bounded_below {Ω ι : Type*} [MeasurableSpace Ω]
    {e : ι → Ω → ℝ} {P : Measure Ω} {ebar c : ℝ} (hebar : 0 < ebar) (hc : 0 < c)
    (hindep : iIndepFun e P) (hmeas : ∀ k, Measurable (e k)) {ρ : ℝ → ℝ≥0∞}
    (hρ_supp : ∀ x, x ∉ Set.Icc (-ebar) ebar → ρ x = 0)
    (hρ_lb : ∀ x ∈ Set.Icc (-ebar) ebar, ENNReal.ofReal c ≤ ρ x)
    (hmap : ∀ k, Measure.map (e k) P = volume.withDensity ρ) :
    IsBoundaryNoise e P ebar 1 := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hidist : ∀ k₁ k₂, IdentDistrib (e k₁) (e k₂) P P := fun k₁ k₂ ↦
    ⟨(hmeas k₁).aemeasurable, (hmeas k₂).aemeasurable, (hmap k₁).trans (hmap k₂).symm⟩
  have hae : ∀ k, ∀ᵐ ω ∂P, e k ω ∈ Set.Icc (-ebar) ebar := fun k ↦ by
    rw [ae_iff]
    have hpre : {ω | ¬ e k ω ∈ Set.Icc (-ebar) ebar} = e k ⁻¹' (Set.Icc (-ebar) ebar)ᶜ := rfl
    rw [hpre, ← Measure.map_apply (hmeas k) isClosed_Icc.measurableSet.compl, hmap k,
      withDensity_apply _ isClosed_Icc.measurableSet.compl]
    exact le_antisymm
      ((setLIntegral_mono' isClosed_Icc.measurableSet.compl fun x hx ↦
        (hρ_supp x hx).le).trans (by simp))
      bot_le
  have hbound : ∀ k, ∀ ε ∈ Set.Ioo 0 ebar,
      (c / 2) * ε ^ (1 : ℝ) < P.real {ω | ebar - ε < e k ω} ∧
      (c / 2) * ε ^ (1 : ℝ) < P.real {ω | e k ω < -ebar + ε} := by
    intro k ε hε
    have hhi_sub : Set.Ioo (ebar - ε) ebar ⊆ {x | ebar - ε < x} := fun _ hx ↦ hx.1
    have hhi_icc : Set.Ioo (ebar - ε) ebar ⊆ Set.Icc (-ebar) ebar := fun _ hx ↦
      ⟨by linarith [hx.1, hε.2], hx.2.le⟩
    have hhi_le : ENNReal.ofReal (c * ε) ≤ P {ω | ebar - ε < e k ω} := by
      have h1 : P {ω | ebar - ε < e k ω} =
          Measure.map (e k) P {x | ebar - ε < x} :=
        (Measure.map_apply (hmeas k) measurableSet_Ioi).symm
      rw [h1, hmap k]
      calc
        ENNReal.ofReal (c * ε)
            = ENNReal.ofReal c * ENNReal.ofReal (ebar - (ebar - ε)) := by
              rw [← ENNReal.ofReal_mul hc.le]
              congr 1
              ring
        _ = ∫⁻ _ in Set.Ioo (ebar - ε) ebar, ENNReal.ofReal c ∂volume := by
            rw [setLIntegral_const, Real.volume_Ioo, mul_comm]
        _ ≤ ∫⁻ x in Set.Ioo (ebar - ε) ebar, ρ x ∂volume :=
            setLIntegral_mono' measurableSet_Ioo fun x hx ↦ hρ_lb x (hhi_icc hx)
        _ = volume.withDensity ρ (Set.Ioo (ebar - ε) ebar) :=
            (withDensity_apply ρ measurableSet_Ioo).symm
        _ ≤ volume.withDensity ρ {x | ebar - ε < x} := measure_mono hhi_sub
    have hhi_real : c * ε ≤ P.real {ω | ebar - ε < e k ω} := by
      have := ENNReal.toReal_mono (measure_ne_top P _) hhi_le
      rwa [ENNReal.toReal_ofReal (mul_nonneg hc.le hε.1.le)] at this
    have hlo_sub : Set.Ioo (-ebar) (-ebar + ε) ⊆ {x | x < -ebar + ε} := fun _ hx ↦ hx.2
    have hlo_icc : Set.Ioo (-ebar) (-ebar + ε) ⊆ Set.Icc (-ebar) ebar := fun _ hx ↦
      ⟨hx.1.le, by linarith [hx.2, hε.2]⟩
    have hlo_le : ENNReal.ofReal (c * ε) ≤ P {ω | e k ω < -ebar + ε} := by
      have h1 : P {ω | e k ω < -ebar + ε} =
          Measure.map (e k) P {x | x < -ebar + ε} :=
        (Measure.map_apply (hmeas k) measurableSet_Iio).symm
      rw [h1, hmap k]
      calc
        ENNReal.ofReal (c * ε)
            = ENNReal.ofReal c * ENNReal.ofReal (-ebar + ε - -ebar) := by
              rw [← ENNReal.ofReal_mul hc.le]
              congr 1
              ring
        _ = ∫⁻ _ in Set.Ioo (-ebar) (-ebar + ε), ENNReal.ofReal c ∂volume := by
            rw [setLIntegral_const, Real.volume_Ioo, mul_comm]
        _ ≤ ∫⁻ x in Set.Ioo (-ebar) (-ebar + ε), ρ x ∂volume :=
            setLIntegral_mono' measurableSet_Ioo fun x hx ↦ hρ_lb x (hlo_icc hx)
        _ = volume.withDensity ρ (Set.Ioo (-ebar) (-ebar + ε)) :=
            (withDensity_apply ρ measurableSet_Ioo).symm
        _ ≤ volume.withDensity ρ {x | x < -ebar + ε} := measure_mono hlo_sub
    have hlo_real : c * ε ≤ P.real {ω | e k ω < -ebar + ε} := by
      have := ENNReal.toReal_mono (measure_ne_top P _) hlo_le
      rwa [ENNReal.toReal_ofReal (mul_nonneg hc.le hε.1.le)] at this
    have hlt : (c / 2) * ε ^ (1 : ℝ) < c * ε := by
      rw [Real.rpow_one]
      have hce : 0 < c * ε := mul_pos hc hε.1
      linarith
    exact ⟨hlt.trans_le hhi_real, hlt.trans_le hlo_real⟩
  have hgen : IsGeneralNoise e P ebar :=
    ⟨hebar, hindep, hidist, hae, ebar, hebar, fun k ε hε ↦ by
      have h := hbound k ε hε
      have hpos : 0 < (c / 2) * ε ^ (1 : ℝ) := by
        rw [Real.rpow_one]
        exact mul_pos (half_pos hc) hε.1
      exact ⟨hpos.trans h.1, hpos.trans h.2⟩⟩
  exact ⟨hgen, zero_lt_one, ebar, hebar, c / 2, half_pos hc, hbound⟩

/-- Uniform noise on `[-ebar, ebar]` satisfies `IsBoundaryNoise` with `η = 1`. -/
theorem isBoundaryNoise_of_uniform {Ω ι : Type*} [MeasurableSpace Ω]
    {e : ι → Ω → ℝ} {P : Measure Ω} {ebar : ℝ} (hebar : 0 < ebar)
    (hindep : iIndepFun e P) (hmeas : ∀ k, Measurable (e k))
    (hmap : ∀ k, Measure.map (e k) P =
      volume.withDensity ((Set.Icc (-ebar) ebar).indicator (fun _ ↦ ENNReal.ofReal (2 * ebar)⁻¹))) :
    IsBoundaryNoise e P ebar 1 := by
  refine isBoundaryNoise_of_density_bounded_below hebar
    (inv_pos.mpr (mul_pos (by norm_num : (0 : ℝ) < 2) hebar)) hindep hmeas
    (fun x hx ↦ Set.indicator_of_notMem hx _)
    (fun x hx ↦ by rw [Set.indicator_of_mem hx]) hmap

/-- Any truncated Gaussian density on `[-ebar, ebar]` satisfies `IsBoundaryNoise` with `η = 1`. -/
theorem isBoundaryNoise_of_truncatedGaussian {Ω ι : Type*} [MeasurableSpace Ω]
    {e : ι → Ω → ℝ} {P : Measure Ω} {ebar normConst mean std : ℝ}
    (hebar : 0 < ebar) (hC : 0 < normConst)
    (hindep : iIndepFun e P) (hmeas : ∀ k, Measurable (e k))
    (hmap : ∀ k, Measure.map (e k) P =
      volume.withDensity ((Set.Icc (-ebar) ebar).indicator fun x ↦
        ENNReal.ofReal (normConst * Real.exp (-((x - mean) ^ 2 / (2 * std ^ 2)))))) :
    IsBoundaryNoise e P ebar 1 := by
  let g : ℝ → ℝ := fun x ↦ normConst * Real.exp (-((x - mean) ^ 2 / (2 * std ^ 2)))
  have hg_cont : Continuous g := by fun_prop
  have hne : (Set.Icc (-ebar) ebar).Nonempty := ⟨0, by linarith, by linarith⟩
  obtain ⟨x₀, hx₀, hx₀_min⟩ := isCompact_Icc.exists_isMinOn hne hg_cont.continuousOn
  have hc : 0 < g x₀ := mul_pos hC (Real.exp_pos _)
  refine isBoundaryNoise_of_density_bounded_below hebar hc hindep hmeas
    (fun x hx ↦ Set.indicator_of_notMem hx _) ?_ hmap
  intro x hx
  rw [Set.indicator_of_mem hx]
  exact ENNReal.ofReal_le_ofReal (hx₀_min hx)

end NoiseExamples

end Papers.arxiv_2310_07039
