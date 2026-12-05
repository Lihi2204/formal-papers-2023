module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Morteza Maleknia, Majid Soleimani-damaneh,
   "A descent subgradient method using Mifflin line search for nonsmooth nonconvex
   optimization", arXiv:2304.04028, https://arxiv.org/abs/2304.04028. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_04028.Defs
public import PaperLib.NumericalAnalysis.Approximation.Equioscillation.Alternation
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Hadamard

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-! # Numerical Experiment Models, Alternation Theorem, and Witness (`arXiv:2304.04028`)

This module formalizes the mathematical models and theorems from Section 6 of
Morteza Maleknia and Majid Soleimani-damaneh, *A descent subgradient method using Mifflin's line
search for nonsmooth nonconvex optimization* (`arXiv:2304.04028`), together with a concrete
non-degenerate nonsmooth nonconvex test objective satisfying all convergence assumptions of the
paper:

1. **Algorithmic parameter choices**: line search and outer-loop constants
   `sec6Beta1`, `sec6Beta2`, `sec6P`, `sec6TBar`, `sec6T0`, `sec6Midpoint`, `sec6Delta`, and
   `sec6Eps`, along with verification of all parameter inequalities and monotone convergence to `0`.
2. **Hard clustering problem** (`\eqref{Clustering_problem}`): `hardClusteringObj`, its
   nonnegativity, local Lipschitz continuity, and nonconvexity/nondifferentiability for `κ > 1`.
3. **Chebyshev polynomial approximation** (`\eqref{Uniform-P}`, ):
   `polyFromCoeffs`, `chebyshevApproxObj`, convexity, global Lipschitz continuity, equivalence with
   `Polynomial.bestUniformError`, and Theorem 6.1 (`chebyshev_alternation`).
4. **Minimization of eigenvalue products** (`\eqref{Prod}`, `\eqref{Prod1}`, `\eqref{Eigen-P}`):
   injective/bijective upper-triangular parameterization `unitDiagSymMat`, `eigenProdObj`,
   `eigenProdPenaltyObj`, exact penalty agreement on positive semidefinite matrices, and local
   Lipschitz continuity via Weyl's eigenvalue perturbation bound.
5. **Non-degenerate nonsmooth nonconvex witness**: `absDoubleWell`, proved to be locally
   Lipschitz, nonconvex, nondifferentiable at `0`, coercive with bounded sublevel sets, and weakly
   upper semismooth via a convex plus `C¹` decomposition.

## Main declarations

- `Papers.arxiv_2304_04028.sec6Beta1`, `sec6Beta2`, `sec6P`, `sec6TBar`, `sec6T0`,
  `sec6Midpoint`, `sec6Delta`, `sec6Eps`: Section 6 parameter sequences and constants.
- `Papers.arxiv_2304_04028.hardClusteringObj`: hard clustering objective.
- `Papers.arxiv_2304_04028.polyFromCoeffs`, `chebyshevApproxObj`, `chebyshev_alternation`:
  uniform polynomial approximation objective `\eqref{Uniform-P}` and Theorem .
- `Papers.arxiv_2304_04028.unitDiagSymMat`, `eigenProdObj`, `eigenProdPenaltyObj`:
  unit-diagonal symmetric parameterization and eigenvalue product penalty `\eqref{Eigen-P}`.
- `Papers.arxiv_2304_04028.absDoubleWell`: concrete non-degenerate nonsmooth nonconvex coercive
  weakly upper semismooth objective.

## Source correspondence

- `interactnlmsample.tex` (`arXiv:2304.04028`):
  Section 6, Section 6.2 (`\eqref{Clustering_problem}`), Section 6.3
  (`\eqref{Uniform-P}`, ), and Section 6.4 (`\eqref{Prod}`, `\eqref{Prod1}`,
  `\eqref{Eigen-P}`).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2304_04028

open Filter Topology
open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator NNReal Polynomial

public section

private lemma locallyLipschitz_add {α : Type*} [PseudoEMetricSpace α] {f g : α → ℝ}
    (hf : LocallyLipschitz f) (hg : LocallyLipschitz g) :
    LocallyLipschitz (fun x ↦ f x + g x) := by
  intro x
  obtain ⟨Kf, sf, hsf, hLip_f⟩ := hf x
  obtain ⟨Kg, sg, hsg, hLip_g⟩ := hg x
  refine ⟨Kf + Kg, sf ∩ sg, inter_mem hsf hsg, fun y hy z hz ↦ ?_⟩
  calc edist (f y + g y) (f z + g z)
      ≤ edist (f y) (f z) + edist (g y) (g z) := edist_add_add_le _ _ _ _
    _ ≤ Kf * edist y z + Kg * edist y z := add_le_add (hLip_f hy.1 hz.1) (hLip_g hy.2 hz.2)
    _ = (Kf + Kg : ℝ≥0) * edist y z := by push_cast; ring

private lemma lipschitzOnWith_finset_prod {α ι : Type*} [PseudoMetricSpace α]
    {s : Finset ι} {f : ι → α → ℝ} {U : Set α}
    (hf : ∀ i ∈ s, ∃ (K B : ℝ≥0), LipschitzOnWith K (f i) U ∧ ∀ x ∈ U, |f i x| ≤ B) :
    ∃ K : ℝ≥0, LipschitzOnWith K (fun x ↦ ∏ i ∈ s, f i x) U := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, fun x _ y _ ↦ by simp⟩
  | @insert a s ha ih =>
    obtain ⟨Ka, Ba, hLipa, hBda⟩ := hf a (Finset.mem_insert_self a s)
    obtain ⟨Ks, hLips⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hBds_ex : ∃ Bs : ℝ≥0, ∀ x ∈ U, |∏ i ∈ s, f i x| ≤ Bs := by
      choose Kf Bf _ hBdf using fun i : s ↦ hf i.1 (Finset.mem_insert_of_mem i.2)
      refine ⟨∏ i : s, Bf i, fun x hx ↦ ?_⟩
      have hnn : (∏ i : s, Real.toNNReal |f i.1 x|) ≤ ∏ i : s, Bf i :=
        Finset.prod_le_prod fun i _ ↦ NNReal.coe_le_coe.1 <| by
          rw [Real.coe_toNNReal _ (abs_nonneg _)]
          exact hBdf i x hx
      have hcoe := NNReal.coe_le_coe.2 hnn
      rw [NNReal.coe_prod, NNReal.coe_prod] at hcoe
      simp_rw [Real.coe_toNNReal _ (abs_nonneg _)] at hcoe
      rw [Finset.abs_prod, ← Finset.prod_coe_sort s (fun i ↦ |f i x|), NNReal.coe_prod]
      exact hcoe
    obtain ⟨Bs, hBds⟩ := hBds_ex
    refine ⟨Ka * Bs + Ba * Ks, ?_⟩
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro x hx y hy
    simp only [Finset.prod_insert ha, Real.dist_eq]
    have hsplit : f a x * (∏ i ∈ s, f i x) - f a y * (∏ i ∈ s, f i y) =
        (f a x - f a y) * (∏ i ∈ s, f i x) +
          f a y * ((∏ i ∈ s, f i x) - (∏ i ∈ s, f i y)) := by ring
    have h1 : |f a x - f a y| ≤ (Ka : ℝ) * dist x y := by
      simpa [Real.dist_eq] using hLipa.dist_le_mul x hx y hy
    have h2 : |∏ i ∈ s, f i x - ∏ i ∈ s, f i y| ≤ (Ks : ℝ) * dist x y := by
      simpa [Real.dist_eq] using hLips.dist_le_mul x hx y hy
    have hax : |∏ i ∈ s, f i x| ≤ Bs := hBds x hx
    have hay : |f a y| ≤ Ba := hBda y hy
    calc |f a x * (∏ i ∈ s, f i x) - f a y * (∏ i ∈ s, f i y)|
        ≤ |(f a x - f a y) * (∏ i ∈ s, f i x)| +
            |f a y * ((∏ i ∈ s, f i x) - (∏ i ∈ s, f i y))| := by
          rw [hsplit]; exact abs_add_le _ _
      _ = |f a x - f a y| * |∏ i ∈ s, f i x| +
            |f a y| * |∏ i ∈ s, f i x - ∏ i ∈ s, f i y| := by rw [abs_mul, abs_mul]
      _ ≤ ((Ka : ℝ) * dist x y) * Bs + (Ba : ℝ) * ((Ks : ℝ) * dist x y) := by gcongr
      _ = ((Ka * Bs + Ba * Ks : ℝ≥0) : ℝ) * dist x y := by push_cast; ring

section ParamChoices

/-- Line search sufficient decrease parameter `β₁ = 10⁻⁶`. -/
noncomputable def sec6Beta1 : ℝ := (10 : ℝ) ^ (-6 : ℤ)

/-- Definitional unfolding of `sec6Beta1`. -/
theorem sec6Beta1_def : sec6Beta1 = (10 : ℝ) ^ (-6 : ℤ) := by rfl

/-- Line search curvature threshold parameter `β₂ = 0.1`. -/
noncomputable def sec6Beta2 : ℝ := 1 / 10

/-- Definitional unfolding of `sec6Beta2`. -/
theorem sec6Beta2_def : sec6Beta2 = 1 / 10 := by rfl

/-- Line search step exponent parameter `p = 25`. -/
def sec6P : ℕ := 25

/-- Definitional unfolding of `sec6P`. -/
theorem sec6P_def : sec6P = 25 := by rfl

/-- Lower step-length threshold `t̄ = ε / 2` for line search. -/
noncomputable def sec6TBar (ε : ℝ) : ℝ := ε / 2

/-- Definitional unfolding of `sec6TBar`. -/
theorem sec6TBar_def : sec6TBar = fun ε ↦ ε / 2 := by rfl

/-- Pointwise evaluation of `sec6TBar`. -/
@[simp]
theorem sec6TBar_apply (ε : ℝ) : sec6TBar ε = ε / 2 := by rfl

/-- Initial trial step length `t₀ = (t̄ + ε) / 2`. -/
noncomputable def sec6T0 (ε : ℝ) : ℝ := (sec6TBar ε + ε) / 2

/-- Definitional unfolding of `sec6T0`. -/
theorem sec6T0_def : sec6T0 = fun ε ↦ (sec6TBar ε + ε) / 2 := by rfl

/-- Pointwise evaluation of `sec6T0`. -/
@[simp]
theorem sec6T0_apply (ε : ℝ) : sec6T0 ε = (sec6TBar ε + ε) / 2 := by rfl

/-- Midpoint bracket update `(a + b) / 2` for the two-point line search. -/
noncomputable def sec6Midpoint (a b : ℝ) : ℝ := (a + b) / 2

/-- Definitional unfolding of `sec6Midpoint`. -/
theorem sec6Midpoint_def : sec6Midpoint = fun a b ↦ (a + b) / 2 := by rfl

/-- Pointwise evaluation of `sec6Midpoint`. -/
@[simp]
theorem sec6Midpoint_apply (a b : ℝ) : sec6Midpoint a b = (a + b) / 2 := by rfl

/-- Outer stationarity tolerance sequence `δ_ν = (1 / 2)^ν`. -/
noncomputable def sec6Delta (ν : ℕ) : ℝ := (1 / 2 : ℝ) ^ ν

/-- Definitional unfolding of `sec6Delta`. -/
theorem sec6Delta_def : sec6Delta = fun ν ↦ (1 / 2 : ℝ) ^ ν := by rfl

/-- Pointwise evaluation of `sec6Delta`. -/
@[simp]
theorem sec6Delta_apply (ν : ℕ) : sec6Delta ν = (1 / 2 : ℝ) ^ ν := by rfl

/-- Outer Goldstein radius sequence `ε_ν = (1 / 2)^ν / 10`. -/
noncomputable def sec6Eps (ν : ℕ) : ℝ := (1 / 2 : ℝ) ^ ν / 10

/-- Definitional unfolding of `sec6Eps`. -/
theorem sec6Eps_def : sec6Eps = fun ν ↦ (1 / 2 : ℝ) ^ ν / 10 := by rfl

/-- Pointwise evaluation of `sec6Eps`. -/
@[simp]
theorem sec6Eps_apply (ν : ℕ) : sec6Eps ν = (1 / 2 : ℝ) ^ ν / 10 := by rfl

/-- `0 < sec6Beta1`. -/
theorem sec6Beta1_pos : 0 < sec6Beta1 := by rw [sec6Beta1_def]; norm_num

/-- `sec6Beta1 < sec6Beta2`. -/
theorem sec6Beta1_lt_sec6Beta2 : sec6Beta1 < sec6Beta2 := by
  rw [sec6Beta1_def, sec6Beta2_def]; norm_num

/-- `sec6Beta2 < 1`. -/
theorem sec6Beta2_lt_one : sec6Beta2 < 1 := by rw [sec6Beta2_def]; norm_num

/-- `1 ≤ sec6P`. -/
theorem one_le_sec6P : 1 ≤ sec6P := by rw [sec6P_def]; norm_num

/-- `0 < sec6P`. -/
theorem sec6P_pos : 0 < sec6P := Nat.lt_of_lt_of_le Nat.zero_lt_one one_le_sec6P

/-- For `0 < ε`, `0 < sec6TBar ε`. -/
theorem sec6TBar_pos {ε : ℝ} (hε : 0 < ε) : 0 < sec6TBar ε := by rw [sec6TBar_apply]; linarith

/-- For `0 < ε`, `sec6TBar ε < ε`. -/
theorem sec6TBar_lt {ε : ℝ} (hε : 0 < ε) : sec6TBar ε < ε := by rw [sec6TBar_apply]; linarith

/-- For `0 < ε`, `sec6TBar ε < sec6T0 ε`. -/
theorem sec6TBar_lt_sec6T0 {ε : ℝ} (hε : 0 < ε) : sec6TBar ε < sec6T0 ε := by
  rw [sec6T0_apply, sec6TBar_apply]; linarith

/-- For `0 < ε`, `sec6T0 ε < ε`. -/
theorem sec6T0_lt {ε : ℝ} (hε : 0 < ε) : sec6T0 ε < ε := by
  rw [sec6T0_apply, sec6TBar_apply]; linarith

/-- For `ζ ∈ (0, 1 / 2)` and `a < b`, the midpoint `(a + b) / 2` lies in the shrunk bracket
`[a + ζ * (b - a), b - ζ * (b - a)]`. -/
theorem sec6Midpoint_mem_Icc {ζ a b : ℝ} (hζ0 : 0 < ζ) (hζ1 : ζ < 1 / 2) (hab : a < b) :
    sec6Midpoint a b ∈ Set.Icc (a + ζ * (b - a)) (b - ζ * (b - a)) := by
  rw [sec6Midpoint_apply, Set.mem_Icc]
  have hmul : ζ * (b - a) < (1 / 2) * (b - a) := mul_lt_mul_of_pos_right hζ1 (sub_pos.mpr hab)
  have _ := hζ0
  constructor <;> linarith

/-- Initial outer stationarity tolerance `sec6Delta 0 = 1`. -/
theorem sec6Delta_zero : sec6Delta 0 = 1 := by simp [sec6Delta_apply]

/-- Recurrence relation `sec6Delta (ν + 1) = (1 / 2) * sec6Delta ν`. -/
theorem sec6Delta_succ (ν : ℕ) : sec6Delta (ν + 1) = (1 / 2 : ℝ) * sec6Delta ν := by
  simp [sec6Delta_apply, pow_succ']

/-- Positivity of `sec6Delta ν`. -/
theorem sec6Delta_pos (ν : ℕ) : 0 < sec6Delta ν := by rw [sec6Delta_apply]; positivity

/-- Convergence `sec6Delta ν → 0` as `ν → ∞`. -/
theorem tendsto_sec6Delta : Tendsto sec6Delta atTop (𝓝 0) := by
  simpa [sec6Delta_def] using
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)

/-- Strict antitone decay of `sec6Delta`. -/
theorem strictAnti_sec6Delta : StrictAnti sec6Delta :=
  strictAnti_nat_of_succ_lt fun ν ↦ by rw [sec6Delta_succ]; linarith [sec6Delta_pos ν]

/-- Initial outer Goldstein radius `sec6Eps 0 = 1 / 10`. -/
theorem sec6Eps_zero : sec6Eps 0 = 1 / 10 := by simp [sec6Eps_apply]

/-- Recurrence relation `sec6Eps (ν + 1) = (1 / 2) * sec6Eps ν`. -/
theorem sec6Eps_succ (ν : ℕ) : sec6Eps (ν + 1) = (1 / 2 : ℝ) * sec6Eps ν := by
  simp only [sec6Eps_apply, pow_succ']; ring

/-- Positivity of `sec6Eps ν`. -/
theorem sec6Eps_pos (ν : ℕ) : 0 < sec6Eps ν := by rw [sec6Eps_apply]; positivity

/-- Every outer radius `sec6Eps ν` belongs to `(0, 1)`. -/
theorem sec6Eps_lt_one (ν : ℕ) : sec6Eps ν < 1 := by
  rw [sec6Eps_apply]
  have hle : (1 / 2 : ℝ) ^ ν ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  linarith

/-- Convergence `sec6Eps ν → 0` as `ν → ∞`. -/
theorem tendsto_sec6Eps : Tendsto sec6Eps atTop (𝓝 0) := by
  simpa [sec6Eps_def, sec6Delta_def, zero_div] using tendsto_sec6Delta.div_const (10 : ℝ)

/-- Strict antitone decay of `sec6Eps`. -/
theorem strictAnti_sec6Eps : StrictAnti sec6Eps :=
  strictAnti_nat_of_succ_lt fun ν ↦ by rw [sec6Eps_succ]; linarith [sec6Eps_pos ν]

end ParamChoices

section HardClustering

/-- Unconstrained nonsmooth hard clustering objective with squared Euclidean distances:
`f_κ(X) = (1 / m) * ∑ i, min_{j : Fin κ} ‖a_i - x_j‖²`. -/
noncomputable def hardClusteringObj {m n κ : ℕ} [NeZero κ]
    (A : Fin m → EuclideanSpace ℝ (Fin n)) (X : Fin κ → EuclideanSpace ℝ (Fin n)) : ℝ :=
  (m : ℝ)⁻¹ * ∑ i : Fin m, Finset.univ.inf' Finset.univ_nonempty (fun j : Fin κ ↦ ‖A i - X j‖ ^ 2)

/-- Definitional unfolding of `hardClusteringObj`. -/
theorem hardClusteringObj_def {m n κ : ℕ} [NeZero κ]
    (A : Fin m → EuclideanSpace ℝ (Fin n)) :
    hardClusteringObj A = fun X : Fin κ → EuclideanSpace ℝ (Fin n) ↦
      (m : ℝ)⁻¹ *
        ∑ i : Fin m, Finset.univ.inf' Finset.univ_nonempty (fun j : Fin κ ↦ ‖A i - X j‖ ^ 2) := by
  rfl

/-- Pointwise evaluation of `hardClusteringObj`. -/
theorem hardClusteringObj_apply {m n κ : ℕ} [NeZero κ]
    (A : Fin m → EuclideanSpace ℝ (Fin n)) (X : Fin κ → EuclideanSpace ℝ (Fin n)) :
    hardClusteringObj A X =
      (m : ℝ)⁻¹ *
        ∑ i : Fin m, Finset.univ.inf' Finset.univ_nonempty (fun j : Fin κ ↦ ‖A i - X j‖ ^ 2) := by
  rfl

/-- Nonnegativity of `hardClusteringObj`. -/
theorem hardClusteringObj_nonneg {m n κ : ℕ} [NeZero κ]
    (A : Fin m → EuclideanSpace ℝ (Fin n)) (X : Fin κ → EuclideanSpace ℝ (Fin n)) :
    0 ≤ hardClusteringObj A X := by
  rw [hardClusteringObj_apply]
  refine mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg m)) (Finset.sum_nonneg fun _ _ ↦ ?_)
  exact (Finset.le_inf'_iff Finset.univ_nonempty _).2 fun _ _ ↦ sq_nonneg _

private lemma lipschitzOnWith_finset_inf' {α ι : Type*} [PseudoMetricSpace α]
    {s : Finset ι} (hs : s.Nonempty) {f : ι → α → ℝ} {U : Set α} {K : ℝ≥0}
    (hf : ∀ j ∈ s, LipschitzOnWith K (f j) U) :
    LipschitzOnWith K (fun x ↦ s.inf' hs (fun j ↦ f j x)) U := by
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro x hx y hy
  rw [Real.dist_eq, abs_sub_le_iff]
  have hle : ∀ u ∈ U, ∀ v ∈ U,
      s.inf' hs (fun j ↦ f j u) - s.inf' hs (fun j ↦ f j v) ≤ (K : ℝ) * dist u v := by
    intro u hu v hv
    obtain ⟨j₀, hj₀, hmin⟩ := Finset.exists_mem_eq_inf' hs (fun j ↦ f j v)
    have h1 : s.inf' hs (fun j ↦ f j u) ≤ f j₀ u := Finset.inf'_le _ hj₀
    have h2 : |f j₀ u - f j₀ v| ≤ (K : ℝ) * dist u v := by
      simpa [Real.dist_eq] using (hf j₀ hj₀).dist_le_mul u hu v hv
    linarith [(abs_le.1 h2).2, hmin]
  exact ⟨hle x hx y hy, by simpa [dist_comm] using hle y hy x hx⟩

/-- `hardClusteringObj A` is locally Lipschitz on `Fin κ → EuclideanSpace ℝ (Fin n)`. -/
theorem locallyLipschitz_hardClusteringObj {m n κ : ℕ} [NeZero κ]
    (A : Fin m → EuclideanSpace ℝ (Fin n)) :
    LocallyLipschitz (hardClusteringObj (κ := κ) A) := by
  intro X₀
  let S : ℝ≥0 := (Finset.univ : Finset (Fin m)).sup fun i ↦ ⟨‖A i‖, norm_nonneg _⟩
  let R : ℝ≥0 := S + ⟨‖X₀‖, norm_nonneg _⟩ + 1
  let K : ℝ≥0 := (2 : ℝ≥0) * R
  refine ⟨K, Metric.ball X₀ 1, Metric.ball_mem_nhds X₀ zero_lt_one, ?_⟩
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro X hX Y hY
  have hterm : ∀ i : Fin m,
      LipschitzOnWith K (fun Z : Fin κ → EuclideanSpace ℝ (Fin n) ↦
        Finset.univ.inf' Finset.univ_nonempty (fun j : Fin κ ↦ ‖A i - Z j‖ ^ 2))
        (Metric.ball X₀ 1) := by
    intro i
    refine lipschitzOnWith_finset_inf' Finset.univ_nonempty fun j _ ↦ ?_
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro U hU V hV
    have hbd : ∀ Z ∈ Metric.ball X₀ 1, ‖A i - Z j‖ ≤ R := fun Z hZ ↦ by
      have hZj : ‖Z j - X₀ j‖ < 1 :=
        (norm_le_pi_norm (Z - X₀) j).trans_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hZ)
      have hAi : ‖A i‖ ≤ (S : ℝ) :=
        Finset.le_sup (f := fun i : Fin m ↦ (⟨‖A i‖, norm_nonneg _⟩ : ℝ≥0)) (Finset.mem_univ i)
      calc ‖A i - Z j‖
          = ‖A i - X₀ j - (Z j - X₀ j)‖ := by congr 1; abel
        _ ≤ ‖A i - X₀ j‖ + ‖Z j - X₀ j‖ := norm_sub_le _ _
        _ ≤ ‖A i‖ + ‖X₀ j‖ + ‖Z j - X₀ j‖ := by gcongr; exact norm_sub_le _ _
        _ ≤ (S : ℝ) + ‖X₀‖ + 1 := by gcongr; exact norm_le_pi_norm X₀ j
        _ = (R : ℝ) := by push_cast [R]; rfl
    have hnorm : |‖A i - U j‖ - ‖A i - V j‖| ≤ dist U V := by
      calc |‖A i - U j‖ - ‖A i - V j‖|
          ≤ ‖(A i - U j) - (A i - V j)‖ := abs_norm_sub_norm_le _ _
        _ = ‖V j - U j‖ := by congr 1; abel
        _ ≤ ‖V - U‖ := norm_le_pi_norm (V - U) j
        _ = dist U V := by rw [dist_comm, dist_eq_norm]
    have hsq : ‖A i - U j‖ ^ 2 - ‖A i - V j‖ ^ 2 =
        (‖A i - U j‖ - ‖A i - V j‖) * (‖A i - U j‖ + ‖A i - V j‖) := by ring
    have hsum_bd : ‖A i - U j‖ + ‖A i - V j‖ ≤ (K : ℝ) := by
      have hKR : (K : ℝ) = 2 * (R : ℝ) := by push_cast [K]; rfl
      linarith [hbd U hU, hbd V hV]
    rw [Real.dist_eq, hsq, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    calc |‖A i - U j‖ - ‖A i - V j‖| * (‖A i - U j‖ + ‖A i - V j‖)
        ≤ dist U V * (K : ℝ) :=
          mul_le_mul hnorm hsum_bd (add_nonneg (norm_nonneg _) (norm_nonneg _)) dist_nonneg
      _ = (K : ℝ) * dist U V := mul_comm _ _
  rw [hardClusteringObj_apply, hardClusteringObj_apply, Real.dist_eq, ← mul_sub, abs_mul,
    abs_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg m)), ← Finset.sum_sub_distrib]
  rcases eq_or_ne m 0 with rfl | hm0
  · simp only [Finset.univ_eq_empty, Finset.sum_empty, abs_zero, mul_zero]
    exact mul_nonneg K.2 dist_nonneg
  · have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 (Nat.pos_of_ne_zero hm0)
    have hsum : |∑ i : Fin m,
        (Finset.univ.inf' Finset.univ_nonempty (fun j : Fin κ ↦ ‖A i - X j‖ ^ 2) -
          Finset.univ.inf' Finset.univ_nonempty (fun j : Fin κ ↦ ‖A i - Y j‖ ^ 2))| ≤
        (m : ℝ) * ((K : ℝ) * dist X Y) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ i : Fin m, |Finset.univ.inf' Finset.univ_nonempty (fun j : Fin κ ↦ ‖A i - X j‖ ^ 2) -
              Finset.univ.inf' Finset.univ_nonempty (fun j : Fin κ ↦ ‖A i - Y j‖ ^ 2)|
          ≤ ∑ _i : Fin m, (K : ℝ) * dist X Y :=
            Finset.sum_le_sum fun i _ ↦ by
              simpa [Real.dist_eq] using (hterm i).dist_le_mul X hX Y hY
        _ = (m : ℝ) * ((K : ℝ) * dist X Y) := by simp [Finset.sum_const, nsmul_eq_mul]
    calc (m : ℝ)⁻¹ * |∑ i : Fin m,
            (Finset.univ.inf' Finset.univ_nonempty (fun j : Fin κ ↦ ‖A i - X j‖ ^ 2) -
              Finset.univ.inf' Finset.univ_nonempty (fun j : Fin κ ↦ ‖A i - Y j‖ ^ 2))|
        ≤ (m : ℝ)⁻¹ * ((m : ℝ) * ((K : ℝ) * dist X Y)) :=
          mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hm_pos.le)
      _ = (K : ℝ) * dist X Y := by rw [← mul_assoc, inv_mul_cancel₀ hm_pos.ne', one_mul]

/-- `hardClusteringObj A` is locally Lipschitz on `WithLp 2 (Fin κ → EuclideanSpace ℝ (Fin n))`. -/
theorem locallyLipschitz_hardClusteringObj_withLp2 {m n κ : ℕ} [NeZero κ]
    (A : Fin m → EuclideanSpace ℝ (Fin n)) :
    LocallyLipschitz (fun X : WithLp 2 (Fin κ → EuclideanSpace ℝ (Fin n)) ↦
      hardClusteringObj A (WithLp.equiv 2 _ X)) := by
  refine (locallyLipschitz_hardClusteringObj A).comp ?_
  refine LipschitzWith.locallyLipschitz (K := 1) fun X Y ↦ ?_
  rw [ENNReal.coe_one, one_mul, edist_pi_le_iff]
  exact fun j ↦ PiLp.edist_apply_le X Y j

private lemma hardClustering_inner_le_sup {m n : ℕ} [NeZero m] [NeZero n]
    (A : Fin m → EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    ⟪A i, EuclideanSpace.single (0 : Fin n) 1⟫_ℝ ≤
      (Finset.univ : Finset (Fin m)).sup' Finset.univ_nonempty (fun k ↦ ‖A k‖) := by
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single (0 : Fin n) 1
  calc ⟪A i, e₀⟫_ℝ ≤ |⟪A i, e₀⟫_ℝ| := le_abs_self _
    _ ≤ ‖A i‖ * ‖e₀‖ := abs_real_inner_le_norm _ _
    _ = ‖A i‖ := by simp [e₀]
    _ ≤ _ := Finset.le_sup' (fun k ↦ ‖A k‖) (Finset.mem_univ i)

/-- For any nonempty dataset `A` in `ℝ^n` (`n ≥ 1`) and `κ > 1`, `hardClusteringObj A` is
nonconvex. -/
theorem not_convexOn_hardClusteringObj {m n κ : ℕ} [NeZero κ]
    (hm : 0 < m) (hn : 0 < n) (hκ : 1 < κ)
    (A : Fin m → EuclideanSpace ℝ (Fin n)) :
    ¬ ConvexOn ℝ Set.univ (hardClusteringObj (κ := κ) A) := by
  intro hconv
  have : NeZero m := ⟨hm.ne'⟩
  have : NeZero n := ⟨hn.ne'⟩
  let M : ℝ := (Finset.univ : Finset (Fin m)).sup' Finset.univ_nonempty (fun i ↦ ‖A i‖)
  have hM : 0 ≤ M := (norm_nonneg (A 0)).trans (Finset.le_sup' (fun i ↦ ‖A i‖) (Finset.mem_univ 0))
  let R : ℝ := 4 * (M + 1)
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single (0 : Fin n) 1
  let u : EuclideanSpace ℝ (Fin n) := R • e₀
  have hu_norm : ‖u‖ = R := by
    rw [norm_smul, show ‖e₀‖ = 1 by simp [e₀], Real.norm_of_nonneg (by linarith), mul_one]
  let X₁ : Fin κ → EuclideanSpace ℝ (Fin n) := fun j ↦ if (j : ℕ) = 0 then 0 else u
  let X₂ : Fin κ → EuclideanSpace ℝ (Fin n) := fun j ↦ if (j : ℕ) = 0 then u else 0
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hval_le : ∀ (X : Fin κ → EuclideanSpace ℝ (Fin n)) (j₀ : Fin κ),
      X j₀ = 0 → hardClusteringObj A X ≤ M ^ 2 := fun X j₀ hj₀ ↦ by
    rw [hardClusteringObj_apply]
    have hsum : ∑ i : Fin m, Finset.univ.inf' Finset.univ_nonempty (fun j : Fin κ ↦ ‖A i - X j‖ ^ 2)
        ≤ (m : ℝ) * M ^ 2 := by
      calc ∑ i : Fin m, Finset.univ.inf' Finset.univ_nonempty (fun j : Fin κ ↦ ‖A i - X j‖ ^ 2)
          ≤ ∑ i : Fin m, ‖A i - X j₀‖ ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ Finset.inf'_le _ (Finset.mem_univ j₀)
        _ ≤ ∑ _i : Fin m, M ^ 2 := Finset.sum_le_sum fun i _ ↦ by
            simpa [hj₀] using pow_le_pow_left₀ (norm_nonneg _)
              (Finset.le_sup' (fun k ↦ ‖A k‖) (Finset.mem_univ i)) 2
        _ = (m : ℝ) * M ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
    calc (m : ℝ)⁻¹ * ∑ i : Fin m,
            Finset.univ.inf' Finset.univ_nonempty (fun j : Fin κ ↦ ‖A i - X j‖ ^ 2)
        ≤ (m : ℝ)⁻¹ * ((m : ℝ) * M ^ 2) := mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hm_pos.le)
      _ = M ^ 2 := by rw [← mul_assoc, inv_mul_cancel₀ hm_pos.ne', one_mul]
  have hX₁_le : hardClusteringObj A X₁ ≤ M ^ 2 := hval_le X₁ 0 rfl
  have hX₂_le : hardClusteringObj A X₂ ≤ M ^ 2 :=
    hval_le X₂ ⟨1, hκ⟩ (by simp [X₂])
  have hmid_eq : (1 / 2 : ℝ) • X₁ + (1 / 2 : ℝ) • X₂ = fun _ : Fin κ ↦ (1 / 2 : ℝ) • u := by
    ext j
    simp only [Pi.add_apply, Pi.smul_apply, X₁, X₂]
    split_ifs <;> simp
  have hmid_ge : (M + 2) ^ 2 ≤ hardClusteringObj A ((1 / 2 : ℝ) • X₁ + (1 / 2 : ℝ) • X₂) := by
    rw [hmid_eq, hardClusteringObj_apply]
    have hterm : ∀ i : Fin m, (M + 2) ^ 2 ≤ ‖A i - (1 / 2 : ℝ) • u‖ ^ 2 := fun i ↦ by
      have hi : ‖A i‖ ≤ M := Finset.le_sup' (fun k ↦ ‖A k‖) (Finset.mem_univ i)
      have hhalf : ‖(1 / 2 : ℝ) • u‖ = 2 * (M + 1) := by
        rw [norm_smul, hu_norm, Real.norm_of_nonneg (by norm_num)]; dsimp [R]; ring
      have htri := norm_sub_le (A i - (1 / 2 : ℝ) • u) (A i)
      have hsub : (A i - (1 / 2 : ℝ) • u) - A i = -((1 / 2 : ℝ) • u) := by abel
      rw [hsub, norm_neg, hhalf] at htri
      exact pow_le_pow_left₀ (by linarith) (by linarith) 2
    have hsum : (m : ℝ) * (M + 2) ^ 2 ≤ ∑ i : Fin m,
        Finset.univ.inf' Finset.univ_nonempty (fun _j : Fin κ ↦ ‖A i - (1 / 2 : ℝ) • u‖ ^ 2) := by
      calc (m : ℝ) * (M + 2) ^ 2
          = ∑ _i : Fin m, (M + 2) ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ i : Fin m, ‖A i - (1 / 2 : ℝ) • u‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ hterm i
        _ = _ := Finset.sum_congr rfl fun i _ ↦ (Finset.inf'_const Finset.univ_nonempty _).symm
    calc (M + 2) ^ 2
        = (m : ℝ)⁻¹ * ((m : ℝ) * (M + 2) ^ 2) := by
          rw [← mul_assoc, inv_mul_cancel₀ hm_pos.ne', one_mul]
      _ ≤ (m : ℝ)⁻¹ * ∑ i : Fin m,
            Finset.univ.inf' Finset.univ_nonempty (fun _j : Fin κ ↦ ‖A i - (1 / 2 : ℝ) • u‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hm_pos.le)
  have hineq := hconv.2 (Set.mem_univ X₁) (Set.mem_univ X₂)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hineq
  have hcontra : (M + 2) ^ 2 ≤ M ^ 2 := by linarith
  nlinarith [hM]

/-- For any nonempty dataset `A` in `ℝ^n` (`n ≥ 1`) and `κ > 1`, `hardClusteringObj A` fails to
be differentiable everywhere. -/
theorem not_differentiableAt_hardClusteringObj {m n κ : ℕ} [NeZero κ]
    (hm : 0 < m) (hn : 0 < n) (hκ : 1 < κ)
    (A : Fin m → EuclideanSpace ℝ (Fin n)) :
    ∃ X : Fin κ → EuclideanSpace ℝ (Fin n), ¬ DifferentiableAt ℝ (hardClusteringObj A) X := by
  have : NeZero m := ⟨hm.ne'⟩
  have : NeZero n := ⟨hn.ne'⟩
  let M : ℝ := (Finset.univ : Finset (Fin m)).sup' Finset.univ_nonempty (fun i ↦ ‖A i‖)
  let R : ℝ := M + 1
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single (0 : Fin n) 1
  let p : EuclideanSpace ℝ (Fin n) := R • e₀
  let X : Fin κ → EuclideanSpace ℝ (Fin n) := fun _ ↦ p
  let d : Fin κ → EuclideanSpace ℝ (Fin n) := fun j ↦ if (j : ℕ) = 0 then e₀ else 0
  have hdot : ∀ i : Fin m, 1 ≤ ⟪p - A i, e₀⟫_ℝ := fun i ↦ by
    have h1 : ⟪p, e₀⟫_ℝ = R := by simp [p, e₀, inner_smul_left]
    rw [inner_sub_left, h1]
    linarith [hardClustering_inner_le_sup A i]
  have hnorm_sq_id : ∀ (i : Fin m) (t : ℝ),
      ‖A i - (p + t • e₀)‖ ^ 2 = ‖A i - p‖ ^ 2 + t * (2 * ⟪p - A i, e₀⟫_ℝ + t) := fun i t ↦ by
    have hsub : A i - (p + t • e₀) = (A i - p) - t • e₀ := by abel
    rw [hsub, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      show ‖e₀‖ = 1 by simp [e₀], one_pow, mul_one, inner_smul_right,
      show ⟪A i - p, e₀⟫_ℝ = -⟪p - A i, e₀⟫_ℝ by rw [← inner_neg_left, neg_sub]]
    ring
  refine ⟨X, fun hdiff ↦ ?_⟩
  have hX0 : X + (0 : ℝ) • d = X := by simp
  have hpath : DifferentiableAt ℝ (fun t : ℝ ↦ X + t • d) 0 :=
    ((differentiableAt_id (𝕜 := ℝ) (x := (0 : ℝ))).smul_const d).const_add X
  have hcomp : DifferentiableAt ℝ (fun t : ℝ ↦ hardClusteringObj A (X + t • d)) 0 := by
    change DifferentiableAt ℝ (hardClusteringObj A ∘ fun t : ℝ ↦ X + t • d) 0
    exact (hX0 ▸ hdiff).comp (0 : ℝ) hpath
  have hline_pos : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      hardClusteringObj A (X + t • d) = hardClusteringObj A X := by
    intro t ht
    rw [hardClusteringObj_apply, hardClusteringObj_apply]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hX_eq : Finset.univ.inf' Finset.univ_nonempty (fun j : Fin κ ↦ ‖A i - X j‖ ^ 2) =
        ‖A i - p‖ ^ 2 := Finset.inf'_const Finset.univ_nonempty (‖A i - p‖ ^ 2)
    rw [hX_eq]
    refine le_antisymm ?_ ?_
    · have hmin := Finset.inf'_le (fun j : Fin κ ↦ ‖A i - (X + t • d) j‖ ^ 2)
        (Finset.mem_univ (⟨1, hκ⟩ : Fin κ))
      have h1_eq : (X + t • d) ⟨1, hκ⟩ = p := by
        ext k; simp [X, d, Pi.add_apply, Pi.smul_apply]
      rw [h1_eq] at hmin
      exact hmin
    · refine (Finset.le_inf'_iff Finset.univ_nonempty _).2 fun j _ ↦ ?_
      by_cases hj : j = 0
      · have heq : (X + t • d) j = p + t • e₀ := by
          ext k; simp [X, d, hj, Pi.add_apply, Pi.smul_apply]
        rw [heq, hnorm_sq_id]
        have hpos : 0 ≤ 2 * ⟪p - A i, e₀⟫_ℝ + t := by linarith [hdot i, ht.1]
        linarith [mul_nonneg ht.1.le hpos]
      · have heq : (X + t • d) j = p := by
          ext k; simp [X, d, hj, Pi.add_apply, Pi.smul_apply]
        rw [heq]
  have hderiv_right : HasDerivWithinAt (fun t : ℝ ↦ hardClusteringObj A (X + t • d)) 0
      (Set.Ioi (0 : ℝ)) 0 := by
    have hev : (fun t : ℝ ↦ hardClusteringObj A (X + t • d)) =ᶠ[𝓝[>] (0 : ℝ)]
        fun _ ↦ hardClusteringObj A X := by
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with t ht
      exact hline_pos t ht
    exact (hasDerivWithinAt_const 0 (Set.Ioi 0) (hardClusteringObj A X)).congr_of_eventuallyEq
      hev (congr_arg (hardClusteringObj A) hX0)
  have hderiv_val : deriv (fun t : ℝ ↦ hardClusteringObj A (X + t • d)) 0 = 0 :=
    UniqueDiffWithinAt.eq_deriv (Set.Ioi (0 : ℝ)) (uniqueDiffWithinAt_Ioi (0 : ℝ))
      hcomp.hasDerivAt.hasDerivWithinAt hderiv_right
  have hline_neg : ∀ t ∈ Set.Ioo (-1 : ℝ) 0,
      hardClusteringObj A (X + t • d) ≤ hardClusteringObj A X + 2 * t + t ^ 2 := by
    intro t ht
    rw [hardClusteringObj_apply, hardClusteringObj_apply]
    have hsum : ∑ i : Fin m, Finset.univ.inf' Finset.univ_nonempty
          (fun j : Fin κ ↦ ‖A i - (X + t • d) j‖ ^ 2) ≤
        ∑ i : Fin m, (‖A i - p‖ ^ 2 + 2 * t + t ^ 2) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have h0 := Finset.inf'_le (fun j : Fin κ ↦ ‖A i - (X + t • d) j‖ ^ 2)
        (Finset.mem_univ (0 : Fin κ))
      have heq0 : (X + t • d) 0 = p + t • e₀ := by
        ext k; simp [X, d, Pi.add_apply, Pi.smul_apply]
      rw [heq0, hnorm_sq_id] at h0
      have hle : 2 * t * ⟪p - A i, e₀⟫_ℝ ≤ 2 * t := by
        have h2t : 2 * t ≤ 0 := by linarith [ht.2]
        simpa [mul_one] using mul_le_mul_of_nonpos_left (hdot i) h2t
      linarith
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 hm
    have hsum_rhs : ∑ i : Fin m, (‖A i - p‖ ^ 2 + 2 * t + t ^ 2) =
        (∑ i : Fin m, Finset.univ.inf' Finset.univ_nonempty (fun j : Fin κ ↦ ‖A i - X j‖ ^ 2)) +
          (m : ℝ) * (2 * t + t ^ 2) := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, X]
      have hinf_eq : ∀ i : Fin m,
          Finset.univ.inf' Finset.univ_nonempty (fun _j : Fin κ ↦ ‖A i - p‖ ^ 2) = ‖A i - p‖ ^ 2 :=
        fun i ↦ Finset.inf'_const Finset.univ_nonempty _
      simp_rw [hinf_eq]
      ring
    rw [hsum_rhs] at hsum
    calc (m : ℝ)⁻¹ * ∑ i : Fin m,
            Finset.univ.inf' Finset.univ_nonempty (fun j : Fin κ ↦ ‖A i - (X + t • d) j‖ ^ 2)
        ≤ (m : ℝ)⁻¹ * ((∑ i : Fin m,
            Finset.univ.inf' Finset.univ_nonempty (fun j : Fin κ ↦ ‖A i - X j‖ ^ 2)) +
              (m : ℝ) * (2 * t + t ^ 2)) :=
          mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hm_pos.le)
      _ = (m : ℝ)⁻¹ * ∑ i : Fin m,
            Finset.univ.inf' Finset.univ_nonempty (fun j : Fin κ ↦ ‖A i - X j‖ ^ 2) +
            2 * t + t ^ 2 := by
          rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hm_pos.ne', one_mul]; ring
  have hslope : Tendsto (fun t : ℝ ↦ (hardClusteringObj A (X + t • d) -
      hardClusteringObj A X) / t) (𝓝[<] (0 : ℝ)) (𝓝 0) := by
    have hd := (hcomp.hasDerivAt.tendsto_slope_zero).mono_left
      (nhdsWithin_mono 0 (s := Set.Iio (0 : ℝ)) fun _ (hx : _ < 0) ↦ ne_of_lt hx)
    simpa [hderiv_val, div_eq_inv_mul, hX0] using hd
  have hge2 : ∀ᶠ t in 𝓝[<] (0 : ℝ), (2 : ℝ) + t ≤
      (hardClusteringObj A (X + t • d) - hardClusteringObj A X) / t := by
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (-1 : ℝ) < 0)] with t ht
    have hdiff_le : hardClusteringObj A (X + t • d) - hardClusteringObj A X ≤ 2 * t + t ^ 2 := by
      linarith [hline_neg t ht]
    have hdiv := div_le_div_of_nonpos_of_le ht.2.le hdiff_le
    have hqt : (2 * t + t ^ 2) / t = 2 + t := by field_simp [ht.2.ne]
    linarith
  have hlim_ge : (2 : ℝ) ≤ 0 := by
    have ht_add : Tendsto (fun t : ℝ ↦ (2 : ℝ) + t) (𝓝[<] (0 : ℝ)) (𝓝 2) := by
      simpa using tendsto_const_nhds.add
        ((continuous_id : Continuous (id : ℝ → ℝ)).tendsto 0 |>.mono_left nhdsWithin_le_nhds)
    exact le_of_tendsto_of_tendsto ht_add hslope hge2
  linarith

end HardClustering

section ChebyshevApproximation

/-- Degree-at-most-`n` polynomial `c₀ x^n + c₁ x^(n-1) + ... + cₙ` represented by a coefficient
vector `c : EuclideanSpace ℝ (Fin (n + 1))`. -/
noncomputable def polyFromCoeffs {n : ℕ} (c : EuclideanSpace ℝ (Fin (n + 1))) : ℝ[X] :=
  ∑ k : Fin (n + 1), Polynomial.C (c k) * Polynomial.X ^ (n - (k : ℕ))

/-- Definitional unfolding of `polyFromCoeffs`. -/
theorem polyFromCoeffs_def {n : ℕ} (c : EuclideanSpace ℝ (Fin (n + 1))) :
    polyFromCoeffs c = ∑ k : Fin (n + 1), Polynomial.C (c k) * Polynomial.X ^ (n - (k : ℕ)) := by
  rfl

/-- Pointwise evaluation of `polyFromCoeffs`. -/
@[simp]
theorem eval_polyFromCoeffs {n : ℕ} (c : EuclideanSpace ℝ (Fin (n + 1))) (x : ℝ) :
    (polyFromCoeffs c).eval x = ∑ k : Fin (n + 1), c k * x ^ (n - (k : ℕ)) := by
  rw [polyFromCoeffs_def]
  change (Polynomial.evalRingHom x) _ = _
  rw [map_sum]
  simp

/-- Every `polyFromCoeffs c` lies in `Polynomial.degreeLE ℝ n`. -/
theorem polyFromCoeffs_mem_degreeLE {n : ℕ} (c : EuclideanSpace ℝ (Fin (n + 1))) :
    polyFromCoeffs c ∈ Polynomial.degreeLE ℝ n := by
  rw [polyFromCoeffs_def, Polynomial.mem_degreeLE]
  refine (Polynomial.degree_sum_le _ _).trans (Finset.sup_le fun k _ ↦ ?_)
  calc (Polynomial.C (c k) * Polynomial.X ^ (n - (k : ℕ))).degree
      ≤ (Polynomial.C (c k)).degree + (Polynomial.X ^ (n - (k : ℕ))).degree :=
        Polynomial.degree_mul_le _ _
    _ ≤ (0 : WithBot ℕ) + ((n - (k : ℕ) : ℕ) : WithBot ℕ) :=
        add_le_add Polynomial.degree_C_le (Polynomial.degree_X_pow_le _)
    _ = ((n - (k : ℕ) : ℕ) : WithBot ℕ) := zero_add _
    _ ≤ (n : WithBot ℕ) := Nat.cast_le.2 (Nat.sub_le n k)

/-- Every polynomial in `Polynomial.degreeLE ℝ n` is realized by `polyFromCoeffs`. -/
theorem exists_polyFromCoeffs_eq_of_mem_degreeLE {n : ℕ} {p : ℝ[X]}
    (hp : p ∈ Polynomial.degreeLE ℝ n) :
    ∃ c : EuclideanSpace ℝ (Fin (n + 1)), polyFromCoeffs c = p := by
  let c : EuclideanSpace ℝ (Fin (n + 1)) :=
    (WithLp.equiv 2 (Fin (n + 1) → ℝ)).symm fun k ↦ p.coeff (n - (k : ℕ))
  refine ⟨c, ?_⟩
  rw [polyFromCoeffs_def]
  ext d
  change (Polynomial.lcoeff ℝ d) _ = p.coeff d
  rw [map_sum]
  by_cases hd : d ≤ n
  · have hk_eq : ∀ k : Fin (n + 1),
        (Polynomial.lcoeff ℝ d) (Polynomial.C (c k) * Polynomial.X ^ (n - (k : ℕ))) =
          if d = n - (k : ℕ) then p.coeff d else 0 := fun k ↦ by
      simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
      split_ifs with h
      · have hc : c k = p.coeff (n - (k : ℕ)) := rfl
        rw [hc, h]
      · rfl
    simp_rw [hk_eq]
    let k₀ : Fin (n + 1) := ⟨n - d, Nat.lt_succ_of_le (Nat.sub_le n d)⟩
    rw [Finset.sum_eq_single k₀]
    · have hk₀ : n - (k₀ : ℕ) = d := by dsimp [k₀]; omega
      simp [hk₀]
    · intro k _ hk
      have hne : d ≠ n - (k : ℕ) := fun h ↦ hk (Fin.ext (by simp only [k₀]; omega))
      simp [hne]
    · intro hmem; exact absurd (Finset.mem_univ k₀) hmem
  · have hp_deg : p.degree ≤ n := Polynomial.mem_degreeLE.1 hp
    have hp_zero : p.coeff d = 0 := Polynomial.coeff_eq_zero_of_degree_lt
      (lt_of_le_of_lt hp_deg (by exact_mod_cast Nat.lt_of_not_ge hd))
    rw [hp_zero]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
    split_ifs with h
    · exact absurd (h ▸ Nat.sub_le n k) hd
    · rfl

/-- Chebyshev uniform polynomial approximation objective on `[a, b]`:
`h(c) = ‖p_c|_{[a,b]} - f‖_∞`. -/
noncomputable def chebyshevApproxObj (a b : ℝ) (f : C(Set.Icc a b, ℝ)) (n : ℕ)
    (c : EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
  ‖(polyFromCoeffs c).toContinuousMapOn (Set.Icc a b) - f‖

/-- Definitional unfolding of `chebyshevApproxObj`. -/
theorem chebyshevApproxObj_def (a b : ℝ) (f : C(Set.Icc a b, ℝ)) (n : ℕ) :
    chebyshevApproxObj a b f n = fun c : EuclideanSpace ℝ (Fin (n + 1)) ↦
      ‖(polyFromCoeffs c).toContinuousMapOn (Set.Icc a b) - f‖ := by
  rfl

/-- Nonnegativity of `chebyshevApproxObj`. -/
theorem chebyshevApproxObj_nonneg (a b : ℝ) (f : C(Set.Icc a b, ℝ)) (n : ℕ)
    (c : EuclideanSpace ℝ (Fin (n + 1))) :
    0 ≤ chebyshevApproxObj a b f n c :=
  norm_nonneg _

private noncomputable def polyFromCoeffsLin (a b : ℝ) (n : ℕ) :
    EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ] C(Set.Icc a b, ℝ) where
  toFun c := (polyFromCoeffs c).toContinuousMapOn (Set.Icc a b)
  map_add' c₁ c₂ := by
    have hpoly : polyFromCoeffs (c₁ + c₂) = polyFromCoeffs c₁ + polyFromCoeffs c₂ := by
      simp only [polyFromCoeffs_def, PiLp.add_apply, map_add, add_mul, Finset.sum_add_distrib]
    change Polynomial.toContinuousMapOnAlgHom (Set.Icc a b) (polyFromCoeffs (c₁ + c₂)) =
      Polynomial.toContinuousMapOnAlgHom (Set.Icc a b) (polyFromCoeffs c₁) +
        Polynomial.toContinuousMapOnAlgHom (Set.Icc a b) (polyFromCoeffs c₂)
    rw [hpoly, map_add]
  map_smul' r c := by
    have hpoly : polyFromCoeffs (r • c) = r • polyFromCoeffs c := by
      simp only [polyFromCoeffs_def, PiLp.smul_apply, smul_eq_mul, map_mul, Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Polynomial.smul_eq_C_mul, mul_assoc]
    change Polynomial.toContinuousMapOnAlgHom (Set.Icc a b) (polyFromCoeffs (r • c)) =
      r • Polynomial.toContinuousMapOnAlgHom (Set.Icc a b) (polyFromCoeffs c)
    rw [hpoly, map_smul]

/-- `chebyshevApproxObj a b f n` is convex on `EuclideanSpace ℝ (Fin (n + 1))`. -/
theorem convexOn_chebyshevApproxObj (a b : ℝ) (f : C(Set.Icc a b, ℝ)) (n : ℕ) :
    ConvexOn ℝ Set.univ (chebyshevApproxObj a b f n) := by
  refine ⟨convex_univ, fun c₁ _ c₂ _ u v hu hv huv ↦ ?_⟩
  simp only [chebyshevApproxObj, smul_eq_mul]
  have hlin : (polyFromCoeffs (u • c₁ + v • c₂)).toContinuousMapOn (Set.Icc a b) - f =
      u • ((polyFromCoeffs c₁).toContinuousMapOn (Set.Icc a b) - f) +
        v • ((polyFromCoeffs c₂).toContinuousMapOn (Set.Icc a b) - f) := by
    change polyFromCoeffsLin a b n (u • c₁ + v • c₂) - f =
      u • (polyFromCoeffsLin a b n c₁ - f) + v • (polyFromCoeffsLin a b n c₂ - f)
    rw [map_add, map_smul, map_smul, smul_sub, smul_sub]
    have hf : u • f + v • f = f := by rw [← add_smul, huv, one_smul]
    calc u • polyFromCoeffsLin a b n c₁ + v • polyFromCoeffsLin a b n c₂ - f
        = (u • polyFromCoeffsLin a b n c₁ + v • polyFromCoeffsLin a b n c₂) -
            (u • f + v • f) := by rw [hf]
      _ = (u • polyFromCoeffsLin a b n c₁ - u • f) +
            (v • polyFromCoeffsLin a b n c₂ - v • f) := by abel
  rw [hlin]
  calc ‖u • ((polyFromCoeffs c₁).toContinuousMapOn (Set.Icc a b) - f) +
          v • ((polyFromCoeffs c₂).toContinuousMapOn (Set.Icc a b) - f)‖
      ≤ ‖u • ((polyFromCoeffs c₁).toContinuousMapOn (Set.Icc a b) - f)‖ +
          ‖v • ((polyFromCoeffs c₂).toContinuousMapOn (Set.Icc a b) - f)‖ := norm_add_le _ _
    _ = u * ‖(polyFromCoeffs c₁).toContinuousMapOn (Set.Icc a b) - f‖ +
          v * ‖(polyFromCoeffs c₂).toContinuousMapOn (Set.Icc a b) - f‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg hu, Real.norm_of_nonneg hv]

/-- `chebyshevApproxObj a b f n` is globally Lipschitz on `EuclideanSpace ℝ (Fin (n + 1))`. -/
theorem lipschitz_chebyshevApproxObj (a b : ℝ) (f : C(Set.Icc a b, ℝ)) (n : ℕ) :
    ∃ K : ℝ≥0, LipschitzWith K (chebyshevApproxObj a b f n) := by
  let L : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] C(Set.Icc a b, ℝ) :=
    ⟨polyFromCoeffsLin a b n, (polyFromCoeffsLin a b n).continuous_of_finiteDimensional⟩
  refine ⟨‖L‖₊, ?_⟩
  rw [lipschitzWith_iff_dist_le_mul]
  intro c₁ c₂
  rw [Real.dist_eq]
  have h1 : |chebyshevApproxObj a b f n c₁ - chebyshevApproxObj a b f n c₂| ≤
      ‖L c₁ - L c₂‖ := by
    calc |‖L c₁ - f‖ - ‖L c₂ - f‖|
        ≤ ‖(L c₁ - f) - (L c₂ - f)‖ := abs_norm_sub_norm_le _ _
      _ = ‖L c₁ - L c₂‖ := by congr 1; abel
  have h2 : ‖L c₁ - L c₂‖ ≤ ‖L‖ * dist c₁ c₂ := by
    simpa [← map_sub, dist_eq_norm] using L.le_opNorm (c₁ - c₂)
  exact h1.trans h2

/-- `chebyshevApproxObj a b f n` is locally Lipschitz on `EuclideanSpace ℝ (Fin (n + 1))`. -/
theorem locallyLipschitz_chebyshevApproxObj (a b : ℝ) (f : C(Set.Icc a b, ℝ)) (n : ℕ) :
    LocallyLipschitz (chebyshevApproxObj a b f n) :=
  let ⟨_, hK⟩ := lipschitz_chebyshevApproxObj a b f n
  hK.locallyLipschitz

/-- Equivalence of the finite-dimensional minimization objective with best uniform polynomial
approximation error `Polynomial.bestUniformError a b n f`. -/
theorem sInf_range_chebyshevApproxObj_eq_bestUniformError (a b : ℝ) (f : C(Set.Icc a b, ℝ))
    (n : ℕ) :
    sInf (Set.range (chebyshevApproxObj a b f n)) = Polynomial.bestUniformError a b n f := by
  rw [Polynomial.bestUniformError_def]
  congr 1
  ext r
  constructor
  · rintro ⟨c, rfl⟩
    refine ⟨⟨polyFromCoeffs c, polyFromCoeffs_mem_degreeLE c⟩, ?_⟩
    simpa [chebyshevApproxObj] using
      norm_sub_rev f ((polyFromCoeffs c).toContinuousMapOn (Set.Icc a b))
  · rintro ⟨⟨p, hp⟩, rfl⟩
    obtain ⟨c, rfl⟩ := exists_polyFromCoeffs_eq_of_mem_degreeLE hp
    refine ⟨c, ?_⟩
    simpa [chebyshevApproxObj] using
      norm_sub_rev ((polyFromCoeffs c).toContinuousMapOn (Set.Icc a b)) f

/-- Chebyshev's alternation theorem: a polynomial `pStar ∈ Polynomial.degreeLE ℝ n` is a best
uniform approximation to `f ∈ C(Set.Icc a b, ℝ)` (`a < b`) if and only if `pStar - f` attains its
uniform norm `‖pStar|_{[a,b]} - f‖` with alternating signs at `n + 2` strictly increasing points of
`Set.Icc a b`. -/
theorem chebyshev_alternation {a b : ℝ} (hab : a < b) (n : ℕ)
    (f : C(Set.Icc a b, ℝ)) {pStar : ℝ[X]} (hpStar : pStar ∈ Polynomial.degreeLE ℝ n) :
    (∀ p ∈ Polynomial.degreeLE ℝ n,
      ‖pStar.toContinuousMapOn (Set.Icc a b) - f‖ ≤
        ‖p.toContinuousMapOn (Set.Icc a b) - f‖) ↔
      ∃ (x : Fin (n + 2) → ℝ) (hx : ∀ k, x k ∈ Set.Icc a b) (σ : ℝ),
        StrictMono x ∧ (σ = 1 ∨ σ = -1) ∧
          ∀ k : Fin (n + 2),
            pStar.eval (x k) - f ⟨x k, hx k⟩ =
              σ * (-1) ^ (k : ℕ) * ‖pStar.toContinuousMapOn (Set.Icc a b) - f‖ := by
  have hopt_iff : (∀ p ∈ Polynomial.degreeLE ℝ n,
      ‖pStar.toContinuousMapOn (Set.Icc a b) - f‖ ≤
        ‖p.toContinuousMapOn (Set.Icc a b) - f‖) ↔
      ‖f - pStar.toContinuousMapOn (Set.Icc a b)‖ = Polynomial.bestUniformError a b n f := by
    constructor
    · intro hmin
      refine le_antisymm ?_ (Polynomial.bestUniformError_le_of_mem_degreeLE f hpStar)
      rw [Polynomial.bestUniformError_def]
      refine le_csInf (Set.range_nonempty _) ?_
      rintro _ ⟨⟨p, hp⟩, rfl⟩
      simpa [norm_sub_rev] using hmin p hp
    · intro heq p hp
      rw [norm_sub_rev (pStar.toContinuousMapOn (Set.Icc a b)) f, heq,
        norm_sub_rev (p.toContinuousMapOn (Set.Icc a b)) f]
      exact Polynomial.bestUniformError_le_of_mem_degreeLE f hp
  rw [hopt_iff, Polynomial.bestUniformError_eq_norm_iff_isEquioscillatingOn hab n f hpStar,
    Polynomial.isEquioscillatingOn_iff]
  constructor
  · rintro ⟨_, x, hx, σ, hx_mono, hσ, halt⟩
    refine ⟨x, hx, -σ, hx_mono, by rcases hσ with rfl | rfl <;> simp, fun k ↦ ?_⟩
    have hk := halt k
    rw [norm_sub_rev f] at hk
    linarith
  · rintro ⟨x, hx, σ, hx_mono, hσ, halt⟩
    refine ⟨hpStar, x, hx, -σ, hx_mono, by rcases hσ with rfl | rfl <;> simp, fun k ↦ ?_⟩
    have hk := halt k
    rw [norm_sub_rev (pStar.toContinuousMapOn (Set.Icc a b)) f] at hk
    linarith

end ChebyshevApproximation

section EigenvalueProducts

private lemma nat_add_tri_eq {j : ℕ} (hj : 1 ≤ j) :
    j + j * (j - 1) / 2 = j * (j + 1) / 2 := by
  have hid : j * (j - 1) + 2 * j = j * (j + 1) := by
    have : j - 1 + 2 = j + 1 := by omega
    calc j * (j - 1) + 2 * j = j * (j - 1 + 2) := by ring
      _ = j * (j + 1) := by rw [this]
  rw [add_comm, ← Nat.add_mul_div_left (j * (j - 1)) j zero_lt_two, hid]

/-- Strictly upper-triangular coordinate index `i + j * (j - 1) / 2` for `i < j`. -/
def offDiagIdx (i j : ℕ) : ℕ := i + j * (j - 1) / 2

/-- Definitional unfolding of `offDiagIdx`. -/
theorem offDiagIdx_def (i j : ℕ) : offDiagIdx i j = i + j * (j - 1) / 2 := by rfl

/-- Arithmetic bound placing upper-triangular coordinates `(i, j)` (`i < j < N`) inside
`Fin (N * (N - 1) / 2)`. -/
theorem offDiagIdx_lt {i j N : ℕ} (hij : i < j) (hjN : j < N) :
    offDiagIdx i j < N * (N - 1) / 2 := by
  rw [offDiagIdx_def]
  have h1 : i + j * (j - 1) / 2 < j + j * (j - 1) / 2 := Nat.add_lt_add_right hij _
  have h2 := nat_add_tri_eq (Nat.one_le_of_lt hij)
  have h3 : j * (j + 1) ≤ N * (N - 1) := by
    calc j * (j + 1) ≤ (N - 1) * N := Nat.mul_le_mul (Nat.le_sub_one_of_lt hjN) hjN
      _ = N * (N - 1) := Nat.mul_comm _ _
  exact lt_of_lt_of_le (h2 ▸ h1) (Nat.div_le_div_right h3)

/-- Injectivity of `offDiagIdx` on strictly upper-triangular pairs `i < j`. -/
theorem offDiagIdx_inj {i₁ j₁ i₂ j₂ : ℕ} (h₁ : i₁ < j₁) (h₂ : i₂ < j₂)
    (heq : offDiagIdx i₁ j₁ = offDiagIdx i₂ j₂) :
    i₁ = i₂ ∧ j₁ = j₂ := by
  rw [offDiagIdx_def, offDiagIdx_def] at heq
  have hstep : ∀ {a₁ b₁ a₂ b₂ : ℕ}, a₁ < b₁ → b₁ < b₂ →
      a₁ + b₁ * (b₁ - 1) / 2 < a₂ + b₂ * (b₂ - 1) / 2 := by
    intro a₁ b₁ a₂ b₂ ha₁ hb₁₂
    have hlt : a₁ + b₁ * (b₁ - 1) / 2 < b₁ * (b₁ + 1) / 2 :=
      (Nat.add_lt_add_right ha₁ _).trans_eq (nat_add_tri_eq (Nat.one_le_of_lt ha₁))
    have hle : b₁ * (b₁ + 1) ≤ b₂ * (b₂ - 1) := by
      calc b₁ * (b₁ + 1) ≤ (b₂ - 1) * b₂ := Nat.mul_le_mul (Nat.le_sub_one_of_lt hb₁₂) hb₁₂
        _ = b₂ * (b₂ - 1) := Nat.mul_comm _ _
    have hdiv : b₁ * (b₁ + 1) / 2 ≤ b₂ * (b₂ - 1) / 2 := Nat.div_le_div_right hle
    omega
  rcases lt_trichotomy j₁ j₂ with hj | rfl | hj
  · exact absurd heq (hstep h₁ hj).ne
  · exact ⟨by omega, rfl⟩
  · exact absurd heq.symm (hstep h₂ hj).ne

/-- Surjectivity of `offDiagIdx` on `{(i, j) | i < j < N} → Fin (N * (N - 1) / 2)`. -/
theorem exists_lt_offDiagIdx_eq {N k : ℕ} (hk : k < N * (N - 1) / 2) :
    ∃ i j : ℕ, i < j ∧ j < N ∧ offDiagIdx i j = k := by
  classical
  have hN_pos : 0 < N := Nat.pos_of_ne_zero fun hN0 ↦ by simp [hN0] at hk
  have hex : ∃ j : ℕ, k < j * (j + 1) / 2 := ⟨N - 1, by
    rwa [Nat.sub_add_cancel hN_pos, Nat.mul_comm]⟩
  let j : ℕ := Nat.find hex
  have hj_prop : k < j * (j + 1) / 2 := Nat.find_spec hex
  have hj_le : j ≤ N - 1 := Nat.find_min' hex (by rwa [Nat.sub_add_cancel hN_pos, Nat.mul_comm])
  have hj_pos : 0 < j := Nat.pos_of_ne_zero fun hj0 ↦ by simp [hj0] at hj_prop
  have hj_prev : ¬ (k < (j - 1) * ((j - 1) + 1) / 2) :=
    Nat.find_min hex (Nat.sub_lt hj_pos zero_lt_one)
  rw [Nat.sub_add_cancel hj_pos, Nat.mul_comm] at hj_prev
  have hj_prev' : j * (j - 1) / 2 ≤ k := Nat.le_of_not_lt hj_prev
  have hj_sum := nat_add_tri_eq hj_pos
  refine ⟨k - j * (j - 1) / 2, j, by omega, by omega, ?_⟩
  rw [offDiagIdx_def]; omega

/-- Symmetric `N × N` matrix with unit diagonal entries parameterized by `x ∈ ℝ^{N(N-1)/2}`. -/
noncomputable def unitDiagSymMat (N : ℕ)
    (x : EuclideanSpace ℝ (Fin (N * (N - 1) / 2))) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦
    if hij : (i : ℕ) < (j : ℕ) then x ⟨offDiagIdx i j, offDiagIdx_lt hij j.isLt⟩
    else if hji : (j : ℕ) < (i : ℕ) then x ⟨offDiagIdx j i, offDiagIdx_lt hji i.isLt⟩
    else 1

/-- Definitional unfolding of `unitDiagSymMat`. -/
theorem unitDiagSymMat_def (N : ℕ)
    (x : EuclideanSpace ℝ (Fin (N * (N - 1) / 2))) (i j : Fin N) :
    unitDiagSymMat N x i j =
      if hij : (i : ℕ) < (j : ℕ) then x ⟨offDiagIdx i j, offDiagIdx_lt hij j.isLt⟩
      else if hji : (j : ℕ) < (i : ℕ) then x ⟨offDiagIdx j i, offDiagIdx_lt hji i.isLt⟩
      else 1 := by
  rfl

/-- Diagonal entries of `unitDiagSymMat N x` equal `1`. -/
@[simp]
theorem unitDiagSymMat_diag (N : ℕ)
    (x : EuclideanSpace ℝ (Fin (N * (N - 1) / 2))) (i : Fin N) :
    unitDiagSymMat N x i i = 1 := by
  simp [unitDiagSymMat_def]

/-- Strictly upper-triangular entries of `unitDiagSymMat N x`. -/
theorem unitDiagSymMat_apply_lt {N : ℕ}
    (x : EuclideanSpace ℝ (Fin (N * (N - 1) / 2))) {i j : Fin N} (hij : (i : ℕ) < j) :
    unitDiagSymMat N x i j = x ⟨offDiagIdx i j, offDiagIdx_lt hij j.isLt⟩ := by
  simp [unitDiagSymMat_def, hij]

/-- `unitDiagSymMat N x` is symmetric. -/
@[simp]
theorem unitDiagSymMat_transpose (N : ℕ)
    (x : EuclideanSpace ℝ (Fin (N * (N - 1) / 2))) :
    (unitDiagSymMat N x)ᵀ = unitDiagSymMat N x := by
  ext i j
  rw [Matrix.transpose_apply, unitDiagSymMat_def, unitDiagSymMat_def]
  split_ifs with h1 h2 h3 <;> first | omega | rfl

/-- `unitDiagSymMat N x` is Hermitian (`IsHermitian`). -/
theorem isHermitian_unitDiagSymMat (N : ℕ)
    (x : EuclideanSpace ℝ (Fin (N * (N - 1) / 2))) :
    (unitDiagSymMat N x).IsHermitian := by
  change (unitDiagSymMat N x)ᴴ = unitDiagSymMat N x
  ext i j
  have h := congr_fun (congr_fun (unitDiagSymMat_transpose N x) i) j
  simpa [Matrix.conjTranspose_apply, Matrix.transpose_apply] using h

/-- `unitDiagSymMat N` is injective on `EuclideanSpace ℝ (Fin (N * (N - 1) / 2))`. -/
theorem unitDiagSymMat_injective (N : ℕ) :
    Function.Injective (unitDiagSymMat N) := by
  intro x y hxy
  ext k
  obtain ⟨i, j, hij, hjN, hidx⟩ := exists_lt_offDiagIdx_eq k.isLt
  have hmat := congr_fun (congr_fun hxy ⟨i, hij.trans hjN⟩) ⟨j, hjN⟩
  rw [unitDiagSymMat_apply_lt x hij, unitDiagSymMat_apply_lt y hij] at hmat
  have hk_eq : (⟨offDiagIdx i j, offDiagIdx_lt hij hjN⟩ : Fin (N * (N - 1) / 2)) = k := Fin.ext hidx
  simpa [hk_eq] using hmat

/-- Every real Hermitian `N × N` matrix with unit diagonal is realized as `unitDiagSymMat N x`. -/
theorem exists_unitDiagSymMat_eq {N : ℕ} {X : Matrix (Fin N) (Fin N) ℝ}
    (hX : X.IsHermitian) (hdiag : ∀ i, X i i = 1) :
    ∃ x : EuclideanSpace ℝ (Fin (N * (N - 1) / 2)), unitDiagSymMat N x = X := by
  classical
  let f : Fin (N * (N - 1) / 2) → ℝ := fun k ↦
    let p := Classical.choose (exists_lt_offDiagIdx_eq k.isLt)
    let q := Classical.choose (Classical.choose_spec (exists_lt_offDiagIdx_eq k.isLt))
    let hspec := Classical.choose_spec (Classical.choose_spec (exists_lt_offDiagIdx_eq k.isLt))
    X ⟨p, hspec.1.trans hspec.2.1⟩ ⟨q, hspec.2.1⟩
  let x : EuclideanSpace ℝ (Fin (N * (N - 1) / 2)) :=
    (WithLp.equiv 2 (Fin (N * (N - 1) / 2) → ℝ)).symm f
  have hx_eq : ∀ {i j : Fin N} (hij : (i : ℕ) < j),
      x ⟨offDiagIdx i j, offDiagIdx_lt hij j.isLt⟩ = X i j := by
    intro i j hij
    let k₀ : Fin (N * (N - 1) / 2) := ⟨offDiagIdx i j, offDiagIdx_lt hij j.isLt⟩
    change f k₀ = X i j
    dsimp [f]
    set p := Classical.choose (exists_lt_offDiagIdx_eq k₀.isLt)
    set q := Classical.choose (Classical.choose_spec (exists_lt_offDiagIdx_eq k₀.isLt))
    have hspec := Classical.choose_spec (Classical.choose_spec (exists_lt_offDiagIdx_eq k₀.isLt))
    obtain ⟨hp, hq⟩ := offDiagIdx_inj hspec.1 hij hspec.2.2
    rw [show (⟨p, hspec.1.trans hspec.2.1⟩ : Fin N) = i from Fin.ext hp,
      show (⟨q, hspec.2.1⟩ : Fin N) = j from Fin.ext hq]
  refine ⟨x, ?_⟩
  ext i j
  rw [unitDiagSymMat_def]
  split_ifs with h1 h2
  · exact hx_eq h1
  · rw [hx_eq h2]
    simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun hX.eq i) j
  · have hij : i = j := Fin.ext (by omega)
    subst hij; exact (hdiag i).symm

/-- Product of the `s` largest eigenvalues of the Hadamard product `A ⊙ X`:
`∏_{j=1}^s λ_j(A ⊙ X)`. -/
noncomputable def eigenProdObj {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (hA : A.IsHermitian)
    (s : ℕ) (hs : s ≤ N) (X : Matrix (Fin N) (Fin N) ℝ) (hX : X.IsHermitian) : ℝ :=
  ∏ j : Fin s, (hA.hadamard hX).eigenvalues₀
    ⟨j.1, by simp only [Fintype.card_fin]; exact j.2.trans_le hs⟩

/-- Definitional unfolding of `eigenProdObj`. -/
theorem eigenProdObj_def {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (hA : A.IsHermitian)
    (s : ℕ) (hs : s ≤ N) (X : Matrix (Fin N) (Fin N) ℝ) (hX : X.IsHermitian) :
    eigenProdObj A hA s hs X hX =
      ∏ j : Fin s, (hA.hadamard hX).eigenvalues₀
        ⟨j.1, by simp only [Fintype.card_fin]; exact j.2.trans_le hs⟩ := by
  rfl

/-- When `A` and `X` are positive semidefinite, `eigenProdObj` is nonnegative. -/
theorem eigenProdObj_nonneg {N : ℕ} {A X : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.PosSemidef) (s : ℕ) (hs : s ≤ N) (hX : X.PosSemidef) :
    0 ≤ eigenProdObj A hA.isHermitian s hs X hX.isHermitian := by
  rw [eigenProdObj_def]
  exact Finset.prod_nonneg fun _ _ ↦ (hA.hadamard hX).eigenvalues₀_nonneg _

/-- Exact penalty unconstrained objective `∏_{j=1}^s λ_j(A ⊙ Mat(x)) - μ * min(0, λ_N(Mat(x)))`.
-/
noncomputable def eigenProdPenaltyObj {N : ℕ} (hN : 0 < N)
    (A : Matrix (Fin N) (Fin N) ℝ) (hA : A.IsHermitian) (s : ℕ) (hs : s ≤ N) (μ : ℝ)
    (x : EuclideanSpace ℝ (Fin (N * (N - 1) / 2))) : ℝ :=
  eigenProdObj A hA s hs (unitDiagSymMat N x) (isHermitian_unitDiagSymMat N x) -
    μ * min 0 ((isHermitian_unitDiagSymMat N x).eigenvalues₀
      ⟨N - 1, by simp only [Fintype.card_fin]; exact Nat.sub_lt hN zero_lt_one⟩)

/-- Definitional unfolding of `eigenProdPenaltyObj`. -/
theorem eigenProdPenaltyObj_def {N : ℕ} (hN : 0 < N)
    (A : Matrix (Fin N) (Fin N) ℝ) (hA : A.IsHermitian) (s : ℕ) (hs : s ≤ N) (μ : ℝ)
    (x : EuclideanSpace ℝ (Fin (N * (N - 1) / 2))) :
    eigenProdPenaltyObj hN A hA s hs μ x =
      eigenProdObj A hA s hs (unitDiagSymMat N x) (isHermitian_unitDiagSymMat N x) -
        μ * min 0 ((isHermitian_unitDiagSymMat N x).eigenvalues₀
          ⟨N - 1, by simp only [Fintype.card_fin]; exact Nat.sub_lt hN zero_lt_one⟩) := by
  rfl

/-- Characterization of positive semidefiniteness of `unitDiagSymMat N x` by nonnegativity of its
smallest eigenvalue `λ_N(Mat(x))`. -/
theorem posSemidef_unitDiagSymMat_iff {N : ℕ} (hN : 0 < N)
    (x : EuclideanSpace ℝ (Fin (N * (N - 1) / 2))) :
    (unitDiagSymMat N x).PosSemidef ↔
      0 ≤ (isHermitian_unitDiagSymMat N x).eigenvalues₀
        ⟨N - 1, by simp only [Fintype.card_fin]; exact Nat.sub_lt hN zero_lt_one⟩ := by
  let hX := isHermitian_unitDiagSymMat N x
  refine ⟨fun hpsd ↦ hpsd.eigenvalues₀_nonneg _, fun hmin ↦ ?_⟩
  rw [Matrix.posSemidef_iff_isHermitian_and_spectrum_nonneg]
  refine ⟨hX, ?_⟩
  rw [hX.spectrum_real_eq_range_eigenvalues]
  rintro _ ⟨i, rfl⟩
  let j : Fin (Fintype.card (Fin N)) :=
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin N)))).symm i
  have hi_eq : hX.eigenvalues i = hX.eigenvalues₀ j := by
    simpa [j] using hX.eigenvalues_apply_equivOfCardEq j
  rw [hi_eq]
  refine hmin.trans (hX.eigenvalues₀_antitone ?_)
  change (j : ℕ) ≤ N - 1
  exact Nat.le_sub_one_of_lt (by simpa only [Fintype.card_fin] using j.isLt)

/-- On feasible positive semidefinite points `Mat(x) succeq 0`, `eigenProdPenaltyObj` coincides
with `eigenProdObj`. -/
theorem eigenProdPenaltyObj_eq_of_posSemidef {N : ℕ} (hN : 0 < N)
    (A : Matrix (Fin N) (Fin N) ℝ) (hA : A.IsHermitian) (s : ℕ) (hs : s ≤ N) (μ : ℝ)
    {x : EuclideanSpace ℝ (Fin (N * (N - 1) / 2))} (hx : (unitDiagSymMat N x).PosSemidef) :
    eigenProdPenaltyObj hN A hA s hs μ x =
      eigenProdObj A hA s hs (unitDiagSymMat N x) (isHermitian_unitDiagSymMat N x) := by
  rw [eigenProdPenaltyObj_def, min_eq_left ((posSemidef_unitDiagSymMat_iff hN x).1 hx),
    mul_zero, sub_zero]

private lemma abs_unitDiagSymMat_sub_le (N : ℕ)
    (x y : EuclideanSpace ℝ (Fin (N * (N - 1) / 2))) (i j : Fin N) :
    |unitDiagSymMat N x i j - unitDiagSymMat N y i j| ≤ ‖x - y‖ := by
  rw [unitDiagSymMat_def, unitDiagSymMat_def]
  split_ifs with h1 h2
  · simpa [PiLp.sub_apply] using
      PiLp.norm_apply_le (x - y) ⟨offDiagIdx i j, offDiagIdx_lt h1 j.isLt⟩
  · simpa [PiLp.sub_apply] using
      PiLp.norm_apply_le (x - y) ⟨offDiagIdx j i, offDiagIdx_lt h2 i.isLt⟩
  · simp

private lemma abs_min_zero_sub_min_zero_le (a b : ℝ) : |min 0 a - min 0 b| ≤ |a - b| := by
  simp only [min_def]
  split_ifs <;> rw [abs_le] <;> constructor <;> linarith [le_abs_self (a - b), neg_abs_le (a - b)]

/-- `eigenProdPenaltyObj` is locally Lipschitz on `EuclideanSpace ℝ (Fin (N * (N - 1) / 2))`
(via Weyl's eigenvalue perturbation inequality). -/
theorem locallyLipschitz_eigenProdPenaltyObj {N : ℕ} (hN : 0 < N)
    (A : Matrix (Fin N) (Fin N) ℝ) (hA : A.IsHermitian) (s : ℕ) (hs : s ≤ N) (μ : ℝ) :
    LocallyLipschitz (eigenProdPenaltyObj hN A hA s hs μ) := by
  let M : ℝ≥0 := Finset.univ.sup fun p : Fin N × Fin N ↦ ⟨|A p.1 p.2|, abs_nonneg _⟩
  let L_eig : ℝ≥0 := (N : ℝ≥0) * M
  have hweyl_had : ∀ (x y : EuclideanSpace ℝ (Fin (N * (N - 1) / 2)))
      (k : Fin (Fintype.card (Fin N))),
      |(hA.hadamard (isHermitian_unitDiagSymMat N x)).eigenvalues₀ k -
        (hA.hadamard (isHermitian_unitDiagSymMat N y)).eigenvalues₀ k| ≤
        (L_eig : ℝ) * ‖x - y‖ := fun x y k ↦ by
    have hweyl := (hA.hadamard (isHermitian_unitDiagSymMat N x)).abs_eigenvalues₀_sub_le_of_entry_le
      (hA.hadamard (isHermitian_unitDiagSymMat N y)) (ε := (M : ℝ) * ‖x - y‖) (fun p q ↦ by
        simp only [Matrix.hadamard_apply, Real.norm_eq_abs, ← mul_sub, abs_mul]
        have hA_le : |A p q| ≤ (M : ℝ) :=
          Finset.le_sup (f := fun r : Fin N × Fin N ↦ (⟨|A r.1 r.2|, abs_nonneg _⟩ : ℝ≥0))
            (Finset.mem_univ (p, q))
        exact mul_le_mul hA_le (abs_unitDiagSymMat_sub_le N x y p q) (abs_nonneg _) M.2) k
    simpa [Fintype.card_fin, L_eig, mul_assoc] using hweyl
  have heig_prod_lip : LocallyLipschitz (fun x : EuclideanSpace ℝ (Fin (N * (N - 1) / 2)) ↦
      eigenProdObj A hA s hs (unitDiagSymMat N x) (isHermitian_unitDiagSymMat N x)) := by
    intro x₀
    have hfac : ∀ j ∈ (Finset.univ : Finset (Fin s)),
        ∃ (K B : ℝ≥0),
          LipschitzOnWith K (fun x : EuclideanSpace ℝ (Fin (N * (N - 1) / 2)) ↦
            (hA.hadamard (isHermitian_unitDiagSymMat N x)).eigenvalues₀
              ⟨j.1, by simp only [Fintype.card_fin]; exact j.2.trans_le hs⟩)
            (Metric.ball x₀ 1) ∧
          ∀ x ∈ Metric.ball x₀ 1,
            |(hA.hadamard (isHermitian_unitDiagSymMat N x)).eigenvalues₀
              ⟨j.1, by simp only [Fintype.card_fin]; exact j.2.trans_le hs⟩| ≤ B := by
      intro j _
      let k : Fin (Fintype.card (Fin N)) :=
        ⟨j.1, by simp only [Fintype.card_fin]; exact j.2.trans_le hs⟩
      let B : ℝ≥0 :=
        ⟨|(hA.hadamard (isHermitian_unitDiagSymMat N x₀)).eigenvalues₀ k|, abs_nonneg _⟩ + L_eig
      refine ⟨L_eig, B, ?_, fun x hx ↦ ?_⟩
      · rw [lipschitzOnWith_iff_dist_le_mul]
        intro x _ y _
        simpa [Real.dist_eq, dist_eq_norm] using hweyl_had x y k
      · have hdist : ‖x - x₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hx
        have htri := abs_sub_abs_le_abs_sub
          ((hA.hadamard (isHermitian_unitDiagSymMat N x)).eigenvalues₀ k)
          ((hA.hadamard (isHermitian_unitDiagSymMat N x₀)).eigenvalues₀ k)
        have hbd1 : (L_eig : ℝ) * ‖x - x₀‖ ≤ (L_eig : ℝ) :=
          mul_le_of_le_one_right L_eig.2 hdist.le
        have hB : (B : ℝ) =
            |(hA.hadamard (isHermitian_unitDiagSymMat N x₀)).eigenvalues₀ k| + (L_eig : ℝ) := by
          push_cast [B]; rfl
        linarith [hweyl_had x x₀ k]
    obtain ⟨K, hLip⟩ := lipschitzOnWith_finset_prod hfac
    refine ⟨K, Metric.ball x₀ 1, Metric.ball_mem_nhds x₀ zero_lt_one, ?_⟩
    simpa [eigenProdObj_def] using hLip
  have hpen_lip : LocallyLipschitz (fun x : EuclideanSpace ℝ (Fin (N * (N - 1) / 2)) ↦
      -(μ * min 0 ((isHermitian_unitDiagSymMat N x).eigenvalues₀
        ⟨N - 1, by simp only [Fintype.card_fin]; exact Nat.sub_lt hN zero_lt_one⟩))) := by
    let kN : Fin (Fintype.card (Fin N)) :=
      ⟨N - 1, by simp only [Fintype.card_fin]; exact Nat.sub_lt hN zero_lt_one⟩
    refine LipschitzWith.locallyLipschitz (K := Real.toNNReal |μ| * (N : ℝ≥0)) ?_
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    have hweyl := (isHermitian_unitDiagSymMat N x).abs_eigenvalues₀_sub_le_of_entry_le
      (isHermitian_unitDiagSymMat N y) (ε := ‖x - y‖) (fun p q ↦ by
        simpa [Real.norm_eq_abs] using abs_unitDiagSymMat_sub_le N x y p q) kN
    rw [Real.dist_eq, neg_sub_neg, ← mul_sub, abs_mul, abs_sub_comm]
    have h1 : |μ| * |min 0 ((isHermitian_unitDiagSymMat N x).eigenvalues₀ kN) -
        min 0 ((isHermitian_unitDiagSymMat N y).eigenvalues₀ kN)| ≤ |μ| * ((N : ℝ) * ‖x - y‖) := by
      have hcard := mul_le_mul_of_nonneg_left
        ((abs_min_zero_sub_min_zero_le _ _).trans hweyl) (abs_nonneg μ)
      simpa only [Fintype.card_fin] using hcard
    dsimp only [kN] at h1
    rw [dist_eq_norm, NNReal.coe_mul, Real.coe_toNNReal _ (abs_nonneg _), NNReal.coe_natCast,
      mul_assoc]
    exact h1
  convert locallyLipschitz_add heig_prod_lip hpen_lip using 1
  ext x
  rw [eigenProdPenaltyObj_def, sub_eq_add_neg]

end EigenvalueProducts

section AbsDoubleWell

/-- Non-degenerate nonsmooth nonconvex coercive test objective on `ℝ²`:
`f(x₀, x₁) = |x₀| + 2 (x₀² - 1)² + x₁²`. -/
def absDoubleWell (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  |x 0| + 2 * (x 0 ^ 2 - 1) ^ 2 + x 1 ^ 2

/-- Definitional unfolding of `absDoubleWell`. -/
theorem absDoubleWell_def (x : EuclideanSpace ℝ (Fin 2)) :
    absDoubleWell x = |x 0| + 2 * (x 0 ^ 2 - 1) ^ 2 + x 1 ^ 2 := by rfl

private def absDoubleWellSmoothPart (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  2 * (x 0 ^ 2 - 1) ^ 2 + x 1 ^ 2

private def absDoubleWellSmoothGrad (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![8 * x 0 * (x 0 ^ 2 - 1), 2 * x 1]

private lemma absDoubleWell_eq_add (x : EuclideanSpace ℝ (Fin 2)) :
    absDoubleWell x = |x 0| + absDoubleWellSmoothPart x := by
  simp [absDoubleWell_def, absDoubleWellSmoothPart, add_assoc]

private lemma contDiff_absDoubleWellSmoothPart :
    ContDiff ℝ 1 absDoubleWellSmoothPart := by
  have h0 : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) := by
    change ContDiff ℝ 1 (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))
    exact ContinuousLinearMap.contDiff _
  have h1 : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) := by
    change ContDiff ℝ 1 (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))
    exact ContinuousLinearMap.contDiff _
  exact ((contDiff_const.mul (((h0.pow 2).sub contDiff_const).pow 2))).add (h1.pow 2)

private lemma hasFDerivAt_absDoubleWellSmoothPart (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt absDoubleWellSmoothPart (innerSL ℝ (absDoubleWellSmoothGrad x)) x := by
  have hx0 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0)
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
  have hx1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1)
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
  have hd0 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ 2 * (z 0 ^ 2 - 1) ^ 2)
      ((8 * x 0 * (x 0 ^ 2 - 1)) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) x := by
    refine ((((hx0.pow 2).sub_const (1 : ℝ)).pow 2).const_mul (2 : ℝ)).congr_fderiv ?_
    ext v; simp [smul_eq_mul]; ring
  have hd1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1 ^ 2)
      ((2 * x 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) x := by
    refine (hx1.pow 2).congr_fderiv ?_
    ext v; simp [smul_eq_mul]
  refine (hd0.add hd1).congr_fderiv ?_
  ext v
  simp only [innerSL_apply_apply, add_apply, smul_apply, PiLp.proj_apply, smul_eq_mul,
    absDoubleWellSmoothGrad, PiLp.inner_apply, Fin.sum_univ_two, WithLp.equiv_symm_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply, conj_trivial]
  ring

private lemma continuous_absDoubleWellSmoothGrad :
    Continuous absDoubleWellSmoothGrad := by
  have hc0 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
  have hc1 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
  have h0 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ 8 * x 0 * (x 0 ^ 2 - 1)) :=
    (continuous_const.mul hc0).mul ((hc0.pow 2).sub continuous_const)
  have h1 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ 2 * x 1) :=
    continuous_const.mul hc1
  have hpi : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦
      ![8 * x 0 * (x 0 ^ 2 - 1), 2 * x 1]) := by
    rw [continuous_pi_iff]
    intro i; fin_cases i <;> simpa using ‹_›
  exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp hpi

private lemma hasStrictFDerivAt_absDoubleWellSmoothPart (x : EuclideanSpace ℝ (Fin 2)) :
    HasStrictFDerivAt absDoubleWellSmoothPart (innerSL ℝ (absDoubleWellSmoothGrad x)) x :=
  hasStrictFDerivAt_of_hasFDerivAt_of_continuousAt
    (Eventually.of_forall hasFDerivAt_absDoubleWellSmoothPart)
    ((innerSL ℝ).continuous.continuousAt.comp continuous_absDoubleWellSmoothGrad.continuousAt)

/-- `absDoubleWell` is locally Lipschitz on `EuclideanSpace ℝ (Fin 2)`. -/
theorem locallyLipschitz_absDoubleWell : LocallyLipschitz absDoubleWell := by
  have h1 : LocallyLipschitz (fun x : EuclideanSpace ℝ (Fin 2) ↦ |x 0|) := by
    refine LipschitzWith.locallyLipschitz (K := 1) ?_
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    simpa [Real.dist_eq, dist_eq_norm, PiLp.sub_apply] using
      (abs_abs_sub_abs_le_abs_sub (x 0) (y 0)).trans (PiLp.norm_apply_le (x - y) (0 : Fin 2))
  have hadd := locallyLipschitz_add h1 contDiff_absDoubleWellSmoothPart.locallyLipschitz
  convert hadd using 1
  ext x; exact absDoubleWell_eq_add x

/-- `absDoubleWell` is nonconvex on `ℝ²` (witnessed by `(-1, 0)`, `(1, 0)`, and `(0, 0)`). -/
theorem not_convexOn_absDoubleWell : ¬ ConvexOn ℝ Set.univ absDoubleWell := by
  intro hconv
  let x₁ : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![(-1 : ℝ), 0]
  let x₂ : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![(1 : ℝ), 0]
  have hx₁ : absDoubleWell x₁ = 1 := by simp [absDoubleWell_def, x₁]
  have hx₂ : absDoubleWell x₂ = 1 := by simp [absDoubleWell_def, x₂]
  have hmid_eq : (1 / 2 : ℝ) • x₁ + (1 / 2 : ℝ) • x₂ = 0 := by
    ext i; fin_cases i <;> simp [x₁, x₂]
  have hmid_val : absDoubleWell ((1 / 2 : ℝ) • x₁ + (1 / 2 : ℝ) • x₂) = 2 := by
    rw [hmid_eq]; simp [absDoubleWell_def]
  have hineq := hconv.2 (Set.mem_univ x₁) (Set.mem_univ x₂)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  rw [hmid_val, hx₁, hx₂] at hineq
  norm_num at hineq

/-- `absDoubleWell` is not differentiable at `0`. -/
theorem not_differentiableAt_absDoubleWell_zero : ¬ DifferentiableAt ℝ absDoubleWell 0 := by
  intro hdiff
  let e₀ : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![(1 : ℝ), 0]
  have h0eq : (0 : ℝ) • e₀ = 0 := zero_smul ℝ e₀
  have hcomp : DifferentiableAt ℝ (fun t : ℝ ↦ absDoubleWell (t • e₀)) 0 :=
    (h0eq ▸ hdiff).comp (0 : ℝ) ((differentiableAt_id (𝕜 := ℝ)).smul_const e₀)
  have hsmooth : DifferentiableAt ℝ (fun t : ℝ ↦ absDoubleWellSmoothPart (t • e₀)) 0 :=
    (h0eq ▸ (hasStrictFDerivAt_absDoubleWellSmoothPart 0).hasFDerivAt.differentiableAt).comp
      (0 : ℝ) ((differentiableAt_id (𝕜 := ℝ)).smul_const e₀)
  have habs : DifferentiableAt ℝ (abs : ℝ → ℝ) 0 := by
    have heq : (abs : ℝ → ℝ) = fun t : ℝ ↦
        absDoubleWell (t • e₀) - absDoubleWellSmoothPart (t • e₀) := by
      ext t; rw [absDoubleWell_eq_add]; simp [e₀]
    rw [heq]; exact hcomp.sub hsmooth
  exact not_differentiableAt_abs_zero habs

/-- Every sublevel set `{x | absDoubleWell x ≤ absDoubleWell x₀}` is bounded. -/
theorem isBounded_sublevel_absDoubleWell (x₀ : EuclideanSpace ℝ (Fin 2)) :
    Bornology.IsBounded {x : EuclideanSpace ℝ (Fin 2) | absDoubleWell x ≤ absDoubleWell x₀} := by
  rw [Metric.isBounded_iff]
  let C : ℝ := absDoubleWell x₀
  let B : ℝ := max 1 C
  have hC : 0 ≤ C := by
    dsimp [C, absDoubleWell]; positivity
  have hB : 0 ≤ B := le_trans zero_le_one (le_max_left 1 C)
  refine ⟨2 * (C + B), fun x hx y hy ↦ ?_⟩
  have hbd : ∀ z ∈ {z : EuclideanSpace ℝ (Fin 2) | absDoubleWell z ≤ absDoubleWell x₀},
      ‖z‖ ≤ C + B := fun z hz ↦ by
    have hval : |z 0| + 2 * (z 0 ^ 2 - 1) ^ 2 + z 1 ^ 2 ≤ C := hz
    have hz0 : |z 0| ≤ C := by linarith [sq_nonneg (z 0 ^ 2 - 1), sq_nonneg (z 1)]
    have hz1_sq : z 1 ^ 2 ≤ C := by linarith [abs_nonneg (z 0), sq_nonneg (z 0 ^ 2 - 1)]
    have hz1 : |z 1| ≤ B := by
      rcases le_total |z 1| 1 with hle | hgt
      · exact hle.trans (le_max_left 1 C)
      · have hsq : |z 1| ≤ |z 1| ^ 2 := by nlinarith
        rw [sq_abs] at hsq
        exact (hsq.trans hz1_sq).trans (le_max_right 1 C)
    have hnorm_sq : ‖z‖ ^ 2 = z 0 ^ 2 + z 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [Real.norm_eq_abs, sq_abs]
    have hz0_sq : z 0 ^ 2 ≤ C ^ 2 := by
      rw [← sq_abs (z 0)]
      exact pow_le_pow_left₀ (abs_nonneg _) hz0 2
    have hz1_sq' : z 1 ^ 2 ≤ B ^ 2 := by
      rw [← sq_abs (z 1)]
      exact pow_le_pow_left₀ (abs_nonneg _) hz1 2
    have hsq_le : ‖z‖ ^ 2 ≤ (C + B) ^ 2 := by nlinarith
    nlinarith [norm_nonneg z]
  calc dist x y ≤ ‖x‖ + ‖y‖ := dist_le_norm_add_norm x y
    _ ≤ (C + B) + (C + B) := add_le_add (hbd x hx) (hbd y hy)
    _ = 2 * (C + B) := by ring

private lemma isWeaklyUpperSemismooth_of_convex_add_strictFDeriv {n : ℕ}
    {f₁ f₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    {g₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf₁_conv : ConvexOn ℝ Set.univ f₁) (hf₁_cont : Continuous f₁)
    (hf₂_deriv : ∀ x, HasStrictFDerivAt f₂ (innerSL ℝ (g₂ x)) x)
    (hg₂_cont : Continuous g₂)
    (hf_lip : LocallyLipschitz (fun x ↦ f₁ x + f₂ x)) :
    IsWeaklyUpperSemismooth (fun x ↦ f₁ x + f₂ x) := by
  rw [isWeaklyUpperSemismooth_def]
  intro z d h ξ hh_pos _hh_anti hh_tendsto hξ
  let f : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ f₁ x + f₂ x
  let a : ℕ → ℝ := fun i ↦ (f (z + h i • d) - f z) / h i
  let b : ℕ → ℝ := fun i ↦ ⟪ξ i, d⟫_ℝ
  change Filter.liminf a atTop ≤ Filter.limsup b atTop
  obtain ⟨K, s, hs, hLip_s⟩ := hf_lip z
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.1 hs
  have hz_tendsto : Tendsto (fun i ↦ z + h i • d) atTop (𝓝 z) := by
    simpa using (tendsto_const_nhds (x := z)).add (hh_tendsto.smul_const d)
  have h_in_ball : ∀ᶠ i in atTop, z + h i • d ∈ Metric.ball z (r / 2) :=
    hz_tendsto.eventually (Metric.ball_mem_nhds z (half_pos hr_pos))
  have hLip_ball : LipschitzOnWith K f (Metric.ball z r) := hLip_s.mono hr_sub
  have ha_abs_bdd : ∀ᶠ i in atTop, |a i| ≤ (K : ℝ) * ‖d‖ := by
    filter_upwards [h_in_ball] with i hi
    have hdiff := hLip_ball.dist_le_mul (z + h i • d)
      (Metric.ball_subset_ball (half_le_self hr_pos.le) hi) z (Metric.mem_ball_self hr_pos)
    have hdist : dist (z + h i • d) z = h i * ‖d‖ := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (hh_pos i).le]
    rw [Real.dist_eq, hdist] at hdiff
    rw [show a i = (f (z + h i • d) - f z) / h i by rfl, abs_div,
      abs_of_pos (hh_pos i), div_le_iff₀ (hh_pos i)]
    linarith
  have hb_abs_bdd : ∀ᶠ i in atTop, |b i| ≤ (K : ℝ) * ‖d‖ := by
    filter_upwards [h_in_ball] with i hi
    have hLip_at : VariationalAnalysis.IsLocallyLipschitzWithAt (K : ℝ) f (z + h i • d) :=
      ⟨K.2, Metric.ball z r, IsOpen.mem_nhds Metric.isOpen_ball
        (Metric.ball_subset_ball (half_le_self hr_pos.le) hi), fun u hu v hv ↦ by
        simpa [Real.dist_eq, dist_eq_norm] using hLip_ball.dist_le_mul u hu v hv⟩
    have hnorm := hLip_at.norm_le_of_mem_clarkeGradSubdiff (hξ i)
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hnorm (norm_nonneg d))
  have ha_bdd_below : IsBoundedUnder (· ≥ ·) atTop a :=
    ⟨-((K : ℝ) * ‖d‖), ha_abs_bdd.mono fun _ hi ↦ (abs_le.1 hi).1⟩
  have ha_bdd_above : IsBoundedUnder (· ≤ ·) atTop a :=
    ⟨(K : ℝ) * ‖d‖, ha_abs_bdd.mono fun _ hi ↦ (abs_le.1 hi).2⟩
  have hb_bdd_above : IsBoundedUnder (· ≤ ·) atTop b :=
    ⟨(K : ℝ) * ‖d‖, hb_abs_bdd.mono fun _ hi ↦ (abs_le.1 hi).2⟩
  let err : ℕ → ℝ := fun i ↦ (f₂ (z + h i • d) - f₂ z) / h i - ⟪g₂ (z + h i • d), d⟫_ℝ
  have hpointwise : ∀ i : ℕ, a i ≤ b i + err i := fun i ↦ by
    have hsubdiff := VariationalAnalysis.clarkeGradSubdiff_add_eq_of_hasStrictFDerivAt
      (f := f₁) (hf₂_deriv (z + h i • d))
    have hmem : ξ i ∈ VariationalAnalysis.clarkeGradSubdiff (f₁ + f₂) (z + h i • d) := hξ i
    rw [hsubdiff] at hmem
    rcases Set.mem_add.1 hmem with ⟨η, hη, _, rfl, hξ_eq⟩
    rw [VariationalAnalysis.clarkeGradSubdiff_eq_convexGradSubdiff_of_convexOn
      hf₁_conv hf₁_cont.continuousAt] at hη
    have hineq := hη z
    rw [show z - (z + h i • d) = -(h i • d) by abel, inner_neg_right, inner_smul_right] at hineq
    have hf₁_le : (f₁ (z + h i • d) - f₁ z) / h i ≤ ⟪η, d⟫_ℝ := by
      rw [div_le_iff₀ (hh_pos i)]; linarith
    have ha_eq : a i = (f₁ (z + h i • d) - f₁ z) / h i + (f₂ (z + h i • d) - f₂ z) / h i := by
      dsimp [a, f]; ring
    have hb_eq : b i = ⟪η, d⟫_ℝ + ⟪g₂ (z + h i • d), d⟫_ℝ := by
      dsimp [b]; rw [← hξ_eq, inner_add_left]
    dsimp [err]; linarith
  have herr_tendsto : Tendsto err atTop (𝓝 0) := by
    have hslope : Tendsto (fun i ↦ (f₂ (z + h i • d) - f₂ z) / h i) atTop (𝓝 ⟪g₂ z, d⟫_ℝ) := by
      have hpath : HasDerivAt (fun t : ℝ ↦ z + t • d) d 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add z
      have hder : HasFDerivAt f₂ (innerSL ℝ (g₂ z)) (z + (0 : ℝ) • d) := by
        simpa using (hf₂_deriv z).hasFDerivAt
      have hline := hder.comp_hasDerivAt 0 hpath
      have hs := hline.tendsto_slope_zero.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hh_tendsto
          (Eventually.of_forall fun i ↦ (hh_pos i).ne'))
      dsimp only [Function.comp_def] at hs
      simpa only [zero_add, zero_smul, add_zero, smul_eq_mul, div_eq_inv_mul,
        innerSL_apply_apply] using hs
    have hgrad : Tendsto (fun i ↦ ⟪g₂ (z + h i • d), d⟫_ℝ) atTop (𝓝 ⟪g₂ z, d⟫_ℝ) :=
      (continuous_id.inner continuous_const).continuousAt.tendsto.comp
        (hg₂_cont.continuousAt.tendsto.comp hz_tendsto)
    simpa [err, sub_self] using hslope.sub hgrad
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hb_lt : ∀ᶠ i in atTop, b i < Filter.limsup b atTop + ε / 2 :=
    Filter.eventually_lt_add_pos_of_limsup_le hb_bdd_above le_rfl (half_pos hε)
  have herr_lt : ∀ᶠ i in atTop, err i < ε / 2 :=
    herr_tendsto.eventually (gt_mem_nhds (half_pos hε))
  have ha_le : ∀ᶠ i in atTop, a i ≤ Filter.limsup b atTop + ε := by
    filter_upwards [hb_lt, herr_lt] with i hi1 hi2
    linarith [hpointwise i]
  exact (Filter.liminf_le_limsup ha_bdd_above ha_bdd_below).trans
    (Filter.limsup_le_of_le ha_bdd_below.isCoboundedUnder_le ha_le)

/-- `absDoubleWell` is weakly upper semismooth (`IsWeaklyUpperSemismooth`). -/
theorem isWeaklyUpperSemismooth_absDoubleWell : IsWeaklyUpperSemismooth absDoubleWell := by
  have hf₁_conv : ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin 2) ↦ |x 0|) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    calc |a * x 0 + b * y 0| ≤ |a * x 0| + |b * y 0| := abs_add_le _ _
      _ = a * |x 0| + b * |y 0| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  have hf₁_cont : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ |x 0|) :=
    continuous_abs.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
  have hlip : LocallyLipschitz (fun x : EuclideanSpace ℝ (Fin 2) ↦
      |x 0| + absDoubleWellSmoothPart x) := by
    convert locallyLipschitz_absDoubleWell using 1
    ext x; exact (absDoubleWell_eq_add x).symm
  have hweak := isWeaklyUpperSemismooth_of_convex_add_strictFDeriv hf₁_conv hf₁_cont
    hasStrictFDerivAt_absDoubleWellSmoothPart continuous_absDoubleWellSmoothGrad hlip
  convert hweak using 1
  ext x; exact absDoubleWell_eq_add x

/-- Joint non-vacuity witness showing `absDoubleWell` simultaneously satisfies every standing
assumption (`LocallyLipschitz`, `IsWeaklyUpperSemismooth`, and bounded sublevel sets) while being
nonconvex and nonsmooth at `0`. -/
theorem exists_nondegenerate_weaklyUpperSemismooth_sublevel_bounded :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ),
      LocallyLipschitz f ∧
      IsWeaklyUpperSemismooth f ∧
      (∀ x₀, Bornology.IsBounded {x | f x ≤ f x₀}) ∧
      ¬ ConvexOn ℝ Set.univ f ∧
      ¬ DifferentiableAt ℝ f 0 :=
  ⟨absDoubleWell,
    locallyLipschitz_absDoubleWell,
    isWeaklyUpperSemismooth_absDoubleWell,
    isBounded_sublevel_absDoubleWell,
    not_convexOn_absDoubleWell,
    not_differentiableAt_absDoubleWell_zero⟩

end AbsDoubleWell

end

end Papers.arxiv_2304_04028
