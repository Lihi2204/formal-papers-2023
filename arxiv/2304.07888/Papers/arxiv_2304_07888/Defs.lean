module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenxiong Chen, Lingwei Ma, "Gibbons'
   conjecture for entire solutions of master equations", arXiv:2304.07888,
   https://arxiv.org/abs/2304.07888, DOI: https://doi.org/10.1142/s0219199724500305. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.FractionalHeatKernel
public import PaperLib.Analysis.PDE.ParabolicHolder
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Papers.arxiv_2304_07888.ExteriorDensity

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.MetricSpace.Pseudo.Basic

/-!
# Core Definitions, Sliding Operators, and Exterior Parabolic Cone Normalization

This module establishes the shared definitions, symmetry-preservation lemmas, asymptotic and
nonlinearity predicates, rescaled parabolic cutoff operators, and exterior parabolic cone
normalization constant underlying the weighted average inequality, maximum principle on unbounded
domains, and direct sliding proof of Gibbons' conjecture in `arXiv:2304.07888`, formalized under
standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2304.07888».slideShift`, `Papers.«arxiv-2304.07888».slideFun`,
  `Papers.«arxiv-2304.07888».slideDiff`, `Papers.«arxiv-2304.07888».vertSlideFun`,
  `Papers.«arxiv-2304.07888».vertSlideDiff`: directional and vertical spatial sliding operators
  and difference functions, with preservation of `ParabolicHolder.IsLocalParabolicHolder`,
  `FractionalHeat.MemSlowlyIncreasing`, and `FractionalHeat.masterOperator`.
* `Papers.«arxiv-2304.07888».TendstoUniformlyLastCoord`,
  `Papers.«arxiv-2304.07888».tendstoUniformlyLastCoord_iff_eps`,
  `Papers.«arxiv-2304.07888».TendstoUniformlyLastCoord.exists_threshold`,
  `Papers.«arxiv-2304.07888».IsTailNonincreasing`: uniform asymptotic convergence `u(x', x_n, t)
  → ±1` as `x_n → ±∞` and tail monotonicity of `f(t, ·)` near `±1`.
* `Papers.«arxiv-2304.07888».parabolicCyl`, `Papers.«arxiv-2304.07888».rescaleCutoff`,
  `Papers.«arxiv-2304.07888».masterOperator_rescaleCutoff`: open parabolic cylinders `Q_r(x₀, t₀)`
  and parabolically rescaled cutoff functions with exact `(∂_t - Δ)^s` scaling of order `r^{-2s}`.
* `Papers.«arxiv-2304.07888».exteriorConeIntegral`,
  `Papers.«arxiv-2304.07888».exteriorConeConst`,
  `Papers.«arxiv-2304.07888».exteriorConeIntegral_pos`,
  `Papers.«arxiv-2304.07888».exteriorConeConst_pos`,
  `Papers.«arxiv-2304.07888».exteriorConeConst_mul_integral_eq_one`: exterior parabolic cone
  normalization constant `C_0 > 0` and unit-mass identity on `B_r^c(x₀) × (-∞, t₀ - r²)`.

## Source correspondence

* Directional and vertical sliding operators `x^λ`, `u_λ`, `w_λ`: `main.tex:944-948`, `1001`,
  `1371-1376` (`\label{Application}`, `\label{Mainresult}`).
* Uniform asymptotic convergence as `x_n → ±∞` and tail monotonicity of `f(t, u)`:
  `main.tex:457-465`, `1030-1033` (`\label{Mainresult}`, `\eqref{Main2}`).
* Parabolic cylinders `Q_r(x^k, t_k)` and rescaled cutoffs `η_r`: `main.tex:786-791`, `850-859`,
  `872`, `1130` (`\label{coro1}`).
* Exterior parabolic cone constant `C_0` and unit-mass identity: `main.tex:480-486`, `810-825`
  (`\label{weightAveIneq}`, `\eqref{measure}`).
-/

public section

namespace Papers.arxiv_2304_07888

open Filter MeasureTheory Metric Set
open scoped Topology

noncomputable section

/-! ### 1. Directional and Vertical Sliding Operators -/

/-- Spatial translation `x ↦ x + λ ν` along a direction vector `ν ∈ ℝ^n`. -/
def slideShift {n : ℕ} (ν : EuclideanSpace ℝ (Fin n)) (lam : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  x + lam • ν

theorem slideShift_def {n : ℕ} (ν : EuclideanSpace ℝ (Fin n)) (lam : ℝ) :
    slideShift ν lam = fun x ↦ x + lam • ν := by rfl

@[simp]
theorem slideShift_apply {n : ℕ} (ν : EuclideanSpace ℝ (Fin n)) (lam : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    slideShift ν lam x = x + lam • ν := by rfl

@[simp]
theorem slideShift_zero {n : ℕ} (ν : EuclideanSpace ℝ (Fin n)) :
    slideShift ν 0 = id := by
  ext x
  simp

/-- Additivity of directional spatial shifts in the shift parameter. -/
theorem slideShift_add {n : ℕ} (ν : EuclideanSpace ℝ (Fin n)) (lam₁ lam₂ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    slideShift ν (lam₁ + lam₂) x = slideShift ν lam₂ (slideShift ν lam₁ x) := by
  simp [add_smul, add_assoc]

@[simp]
theorem slideShift_basisLast {n : ℕ} [NeZero n] (lam : ℝ) :
    slideShift (basisLast n) lam = shiftLast lam := by
  ext x
  simp [shiftLast_apply]

theorem slideShift_basisLast_apply {n : ℕ} [NeZero n] (lam : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    slideShift (basisLast n) lam x = shiftLast lam x := by
  rw [slideShift_basisLast]

theorem lastCoord_slideShift {n : ℕ} [NeZero n] (ν : EuclideanSpace ℝ (Fin n)) (lam : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    lastCoord (slideShift ν lam x) = lastCoord x + lam * lastCoord ν := by
  simp

/-- Directional spatial sliding `(x, t) ↦ u(x + λ ν, t)` of a space-time function `u`. -/
def slideFun {n : ℕ} (u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ)
    (ν : EuclideanSpace ℝ (Fin n)) (lam : ℝ)
    (p : EuclideanSpace ℝ (Fin n) × ℝ) : ℝ :=
  u (p.1 + lam • ν, p.2)

theorem slideFun_def {n : ℕ} (u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ)
    (ν : EuclideanSpace ℝ (Fin n)) (lam : ℝ) :
    slideFun u ν lam = fun p ↦ u (p.1 + lam • ν, p.2) := by rfl

@[simp]
theorem slideFun_apply {n : ℕ} (u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ)
    (ν : EuclideanSpace ℝ (Fin n)) (lam : ℝ) (p : EuclideanSpace ℝ (Fin n) × ℝ) :
    slideFun u ν lam p = u (p.1 + lam • ν, p.2) := by rfl

@[simp]
theorem slideFun_zero {n : ℕ} (u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ)
    (ν : EuclideanSpace ℝ (Fin n)) :
    slideFun u ν 0 = u := by
  ext ⟨x, t⟩
  simp

/-- Directional sliding preserves `ParabolicHolder.IsLocalParabolicHolder` on shifted domains. -/
theorem isLocalParabolicHolder_slideFun {n : ℕ} {α : ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n) × ℝ)} {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (ν : EuclideanSpace ℝ (Fin n)) (lam : ℝ)
    (hu : ParabolicHolder.IsLocalParabolicHolder α U u) :
    ParabolicHolder.IsLocalParabolicHolder α {p | (p.1 + lam • ν, p.2) ∈ U}
      (slideFun u ν lam) := by
  simpa [slideFun_def] using hu.comp_add_right (lam • ν) 0

/-- Directional sliding preserves `ParabolicHolder.IsLocalParabolicHolder` on `Set.univ`. -/
theorem isLocalParabolicHolder_slideFun_univ {n : ℕ} {α : ℝ}
    {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} (ν : EuclideanSpace ℝ (Fin n)) (lam : ℝ)
    (hu : ParabolicHolder.IsLocalParabolicHolder α Set.univ u) :
    ParabolicHolder.IsLocalParabolicHolder α Set.univ (slideFun u ν lam) :=
  isLocalParabolicHolder_slideFun ν lam hu

/-- Directional sliding preserves `FractionalHeat.MemSlowlyIncreasing` for `s > 0`. -/
theorem memSlowlyIncreasing_slideFun {n : ℕ} {s : ℝ} (hs : 0 < s)
    {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} (ν : EuclideanSpace ℝ (Fin n)) (lam : ℝ)
    (hu : FractionalHeat.MemSlowlyIncreasing s u) :
    FractionalHeat.MemSlowlyIncreasing s (slideFun u ν lam) := by
  simpa [slideFun_def] using hu.comp_add_right hs (lam • ν) 0

/-- Spatial translation equivariance of `FractionalHeat.masterOperator` under `slideFun`. -/
theorem masterOperator_slideFun {n : ℕ} (s : ℝ)
    (u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ) (ν : EuclideanSpace ℝ (Fin n)) (lam : ℝ)
    (p : EuclideanSpace ℝ (Fin n) × ℝ) :
    FractionalHeat.masterOperator s (slideFun u ν lam) p =
      FractionalHeat.masterOperator s u (p.1 + lam • ν, p.2) := by
  simpa [slideFun_def] using
    FractionalHeat.masterOperator_comp_add_right s (lam • ν) 0 u p

/-- Directional sliding difference `w_{λ, ν}(x, t) = u(x, t) - u(x + λ ν, t)`. -/
def slideDiff {n : ℕ} (u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ)
    (ν : EuclideanSpace ℝ (Fin n)) (lam : ℝ)
    (p : EuclideanSpace ℝ (Fin n) × ℝ) : ℝ :=
  u p - u (p.1 + lam • ν, p.2)

theorem slideDiff_def {n : ℕ} (u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ)
    (ν : EuclideanSpace ℝ (Fin n)) (lam : ℝ) :
    slideDiff u ν lam = fun p ↦ u p - u (p.1 + lam • ν, p.2) := by rfl

@[simp]
theorem slideDiff_apply {n : ℕ} (u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ)
    (ν : EuclideanSpace ℝ (Fin n)) (lam : ℝ) (p : EuclideanSpace ℝ (Fin n) × ℝ) :
    slideDiff u ν lam p = u p - u (p.1 + lam • ν, p.2) := by rfl

theorem slideDiff_eq_sub_slideFun {n : ℕ} (u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ)
    (ν : EuclideanSpace ℝ (Fin n)) (lam : ℝ) :
    slideDiff u ν lam = u - slideFun u ν lam := by rfl

@[simp]
theorem slideDiff_zero {n : ℕ} (u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ)
    (ν : EuclideanSpace ℝ (Fin n)) :
    slideDiff u ν 0 = 0 := by
  ext ⟨x, t⟩
  simp

/-- Local parabolic Hölder regularity of `slideDiff u ν lam` on any domain `U` invariant under
the forward spatial shift `x ↦ x + λ ν`. -/
theorem isLocalParabolicHolder_slideDiff_of_mapsTo {n : ℕ} {α : ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n) × ℝ)} {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (ν : EuclideanSpace ℝ (Fin n)) (lam : ℝ)
    (hU : ∀ p ∈ U, (p.1 + lam • ν, p.2) ∈ U)
    (hu : ParabolicHolder.IsLocalParabolicHolder α U u) :
    ParabolicHolder.IsLocalParabolicHolder α U (slideDiff u ν lam) := by
  rw [ParabolicHolder.isLocalParabolicHolder_iff] at hu ⊢
  have hv := (ParabolicHolder.isLocalParabolicHolder_iff.mp
    (isLocalParabolicHolder_slideFun ν lam (ParabolicHolder.isLocalParabolicHolder_iff.mpr hu))).2
  refine ⟨hu.1, fun p hp ↦ ?_⟩
  obtain ⟨r₁, hr₁, a₁, ha₁, b₁, hb₁, hsub₁, hnhds₁, hu₁⟩ := hu.2 p hp
  obtain ⟨r₂, hr₂, a₂, ha₂, b₂, hb₂, _, hnhds₂, hv₂⟩ := hv p (hU p hp)
  have hnhds₂' : Metric.ball p.1 r₂ ×ˢ Set.Icc a₂ b₂ ∈ nhdsWithin p U :=
    nhdsWithin_mono p (fun q hq ↦ hU q hq) hnhds₂
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, max a₁ a₂, max_lt ha₁ ha₂, min b₁ b₂, le_min hb₁ hb₂,
    ?_, ?_, ?_⟩
  · exact (Set.prod_mono (Metric.ball_subset_ball (min_le_left _ _))
      (Icc_subset_Icc (le_max_left _ _) (min_le_left _ _))).trans hsub₁
  · refine Filter.mem_of_superset (Filter.inter_mem hnhds₁ hnhds₂') ?_
    rintro ⟨y, t⟩ ⟨⟨hy₁, ht₁⟩, ⟨hy₂, ht₂⟩⟩
    exact ⟨Metric.mem_ball.mpr (lt_min (Metric.mem_ball.mp hy₁) (Metric.mem_ball.mp hy₂)),
      max_le ht₁.1 ht₂.1, le_min ht₁.2 ht₂.2⟩
  · rw [slideDiff_eq_sub_slideFun]
    exact (hu₁.mono (Metric.ball_subset_ball (min_le_left _ _))
        (Icc_subset_Icc (le_max_left _ _) (min_le_left _ _))).sub Metric.isOpen_ball
      (hv₂.mono (Metric.ball_subset_ball (min_le_right _ _))
        (Icc_subset_Icc (le_max_right _ _) (min_le_right _ _)))

/-- Global `ParabolicHolder.IsLocalParabolicHolder` preservation for `slideDiff` on `Set.univ`. -/
theorem isLocalParabolicHolder_slideDiff {n : ℕ} {α : ℝ}
    {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} (ν : EuclideanSpace ℝ (Fin n)) (lam : ℝ)
    (hu : ParabolicHolder.IsLocalParabolicHolder α Set.univ u) :
    ParabolicHolder.IsLocalParabolicHolder α Set.univ (slideDiff u ν lam) :=
  hu.sub (isLocalParabolicHolder_slideFun_univ ν lam hu)

/-- `FractionalHeat.MemSlowlyIncreasing` preservation for `slideDiff` when `s > 0`. -/
theorem memSlowlyIncreasing_slideDiff {n : ℕ} {s : ℝ} (hs : 0 < s)
    {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} (ν : EuclideanSpace ℝ (Fin n)) (lam : ℝ)
    (hu : FractionalHeat.MemSlowlyIncreasing s u) :
    FractionalHeat.MemSlowlyIncreasing s (slideDiff u ν lam) := by
  rw [slideDiff_eq_sub_slideFun]
  exact hu.sub (memSlowlyIncreasing_slideFun hs ν lam hu)

/-- Vertical spatial sliding `u_λ(x, t) = u(x + λ e_n, t)` along `e_n = basisLast n`. -/
def vertSlideFun {n : ℕ} [NeZero n] (u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ)
    (lam : ℝ) (p : EuclideanSpace ℝ (Fin n) × ℝ) : ℝ :=
  slideFun u (basisLast n) lam p

theorem vertSlideFun_def {n : ℕ} [NeZero n] (u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ)
    (lam : ℝ) :
    vertSlideFun u lam = fun p ↦ slideFun u (basisLast n) lam p := by rfl

@[simp]
theorem vertSlideFun_apply {n : ℕ} [NeZero n] (u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ)
    (lam : ℝ) (p : EuclideanSpace ℝ (Fin n) × ℝ) :
    vertSlideFun u lam p = u (p.1 + lam • basisLast n, p.2) := by rfl

theorem vertSlideFun_eq_slideFun {n : ℕ} [NeZero n]
    (u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ) (lam : ℝ) :
    vertSlideFun u lam = slideFun u (basisLast n) lam := by rfl

theorem vertSlideFun_eq_shiftLast {n : ℕ} [NeZero n]
    (u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ) (lam : ℝ)
    (p : EuclideanSpace ℝ (Fin n) × ℝ) :
    vertSlideFun u lam p = u (shiftLast lam p.1, p.2) := by
  simp [shiftLast_apply]

/-- Vertical sliding difference `w_λ(x, t) = u(x, t) - u(x + λ e_n, t)`. -/
def vertSlideDiff {n : ℕ} [NeZero n] (u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ)
    (lam : ℝ) (p : EuclideanSpace ℝ (Fin n) × ℝ) : ℝ :=
  slideDiff u (basisLast n) lam p

theorem vertSlideDiff_def {n : ℕ} [NeZero n] (u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ)
    (lam : ℝ) :
    vertSlideDiff u lam = fun p ↦ slideDiff u (basisLast n) lam p := by rfl

@[simp]
theorem vertSlideDiff_apply {n : ℕ} [NeZero n] (u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ)
    (lam : ℝ) (p : EuclideanSpace ℝ (Fin n) × ℝ) :
    vertSlideDiff u lam p = u p - u (p.1 + lam • basisLast n, p.2) := by rfl

theorem vertSlideDiff_eq_slideDiff {n : ℕ} [NeZero n]
    (u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ) (lam : ℝ) :
    vertSlideDiff u lam = slideDiff u (basisLast n) lam := by rfl

theorem vertSlideDiff_eq_shiftLast {n : ℕ} [NeZero n]
    (u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ) (lam : ℝ)
    (p : EuclideanSpace ℝ (Fin n) × ℝ) :
    vertSlideDiff u lam p = u p - u (shiftLast lam p.1, p.2) := by
  simp [shiftLast_apply]

/-! ### 2. Uniform Asymptotic Convergence and Tail Monotonicity Predicates -/

/-- Uniform asymptotic limits `lim_{x_n → +∞} u(x', x_n, t) = 1` and
`lim_{x_n → -∞} u(x', x_n, t) = -1` uniformly in `(x', t) ∈ ℝ^{n-1} × ℝ`. -/
def TendstoUniformlyLastCoord {n : ℕ}
    (u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ) : Prop :=
  TendstoUniformly
    (fun (xn : ℝ) (q : EuclideanSpace ℝ (Fin (n - 1)) × ℝ) ↦ u (splitCoords q.1 xn, q.2))
    (fun _ ↦ (1 : ℝ)) atTop ∧
  TendstoUniformly
    (fun (xn : ℝ) (q : EuclideanSpace ℝ (Fin (n - 1)) × ℝ) ↦ u (splitCoords q.1 xn, q.2))
    (fun _ ↦ (-1 : ℝ)) atBot

theorem tendstoUniformlyLastCoord_def {n : ℕ} :
    TendstoUniformlyLastCoord (n := n) = fun u ↦
      TendstoUniformly
        (fun (xn : ℝ) (q : EuclideanSpace ℝ (Fin (n - 1)) × ℝ) ↦ u (splitCoords q.1 xn, q.2))
        (fun _ ↦ (1 : ℝ)) atTop ∧
      TendstoUniformly
        (fun (xn : ℝ) (q : EuclideanSpace ℝ (Fin (n - 1)) × ℝ) ↦ u (splitCoords q.1 xn, q.2))
        (fun _ ↦ (-1 : ℝ)) atBot := by rfl

@[simp]
theorem tendstoUniformlyLastCoord_iff {n : ℕ}
    (u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ) :
    TendstoUniformlyLastCoord u ↔
      TendstoUniformly
        (fun (xn : ℝ) (q : EuclideanSpace ℝ (Fin (n - 1)) × ℝ) ↦ u (splitCoords q.1 xn, q.2))
        (fun _ ↦ (1 : ℝ)) atTop ∧
      TendstoUniformly
        (fun (xn : ℝ) (q : EuclideanSpace ℝ (Fin (n - 1)) × ℝ) ↦ u (splitCoords q.1 xn, q.2))
        (fun _ ↦ (-1 : ℝ)) atBot := by rfl

/-- Quantitative `ε`-`M` characterization of `TendstoUniformlyLastCoord` directly in terms of
`lastCoord x` for `(x, t) ∈ ℝ^n × ℝ`. -/
theorem tendstoUniformlyLastCoord_iff_eps {n : ℕ} [NeZero n]
    (u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ) :
    TendstoUniformlyLastCoord u ↔
      ∀ ε > 0, ∃ M > 0,
        (∀ x : EuclideanSpace ℝ (Fin n), ∀ t : ℝ, M ≤ lastCoord x → |u (x, t) - 1| < ε) ∧
        (∀ x : EuclideanSpace ℝ (Fin n), ∀ t : ℝ, lastCoord x ≤ -M → |u (x, t) + 1| < ε) := by
  rw [tendstoUniformlyLastCoord_iff, Metric.tendstoUniformly_iff, Metric.tendstoUniformly_iff]
  constructor
  · rintro ⟨htop, hbot⟩ ε hε
    rcases eventually_atTop.mp (htop ε hε) with ⟨M₁, hM₁⟩
    rcases eventually_atBot.mp (hbot ε hε) with ⟨M₂, hM₂⟩
    refine ⟨max (max M₁ (-M₂)) 1, by positivity, ?_, ?_⟩
    · intro x t hx
      have hx₁ : M₁ ≤ lastCoord x :=
        ((le_max_left M₁ (-M₂)).trans (le_max_left _ 1)).trans hx
      have hdist := hM₁ (lastCoord x) hx₁ (initCoords x, t)
      rw [splitCoords_initCoords_lastCoord, dist_comm, Real.dist_eq] at hdist
      exact hdist
    · intro x t hx
      have hx₂ : lastCoord x ≤ M₂ := by
        have hle : -M₂ ≤ max (max M₁ (-M₂)) 1 :=
          (le_max_right M₁ (-M₂)).trans (le_max_left _ 1)
        linarith
      have hdist := hM₂ (lastCoord x) hx₂ (initCoords x, t)
      rw [splitCoords_initCoords_lastCoord, dist_comm, Real.dist_eq, sub_neg_eq_add] at hdist
      exact hdist
  · intro h
    refine ⟨fun ε hε ↦ ?_, fun ε hε ↦ ?_⟩
    · rcases h ε hε with ⟨M, _, htop, _⟩
      refine eventually_atTop.mpr ⟨M, fun xn hxn q ↦ ?_⟩
      have hlt := htop (splitCoords q.1 xn) q.2 (by simpa using hxn)
      rwa [dist_comm, Real.dist_eq]
    · rcases h ε hε with ⟨M, _, _, hbot⟩
      refine eventually_atBot.mpr ⟨-M, fun xn hxn q ↦ ?_⟩
      have hlt := hbot (splitCoords q.1 xn) q.2 (by simpa using hxn)
      rwa [dist_comm, Real.dist_eq, sub_neg_eq_add]

/-- Threshold extraction from `TendstoUniformlyLastCoord`: for every `δ > 0`, there exists `a > 0`
such that `u(x, t) ≥ 1 - δ` whenever `x_n ≥ a` and `u(x, t) ≤ -1 + δ` whenever `x_n ≤ -a`. -/
theorem TendstoUniformlyLastCoord.exists_threshold {n : ℕ} [NeZero n]
    {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} (hu : TendstoUniformlyLastCoord u)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ a > 0,
      (∀ x : EuclideanSpace ℝ (Fin n), ∀ t : ℝ, a ≤ lastCoord x → 1 - δ ≤ u (x, t)) ∧
      (∀ x : EuclideanSpace ℝ (Fin n), ∀ t : ℝ, lastCoord x ≤ -a → u (x, t) ≤ -1 + δ) := by
  rcases (tendstoUniformlyLastCoord_iff_eps u).mp hu δ hδ with ⟨a, ha, htop, hbot⟩
  refine ⟨a, ha, fun x t hx ↦ ?_, fun x t hx ↦ ?_⟩
  · linarith [(abs_lt.mp (htop x t hx)).1]
  · linarith [(abs_lt.mp (hbot x t hx)).2]

/-- Tail non-increasing condition on the nonlinearity `f : ℝ → ℝ → ℝ`: `δ > 0` and for every
`t ∈ ℝ`, `f t` is non-increasing on `[-1, -1 + δ]` and on `[1 - δ, 1]`. -/
def IsTailNonincreasing (f : ℝ → ℝ → ℝ) (δ : ℝ) : Prop :=
  0 < δ ∧ ∀ t : ℝ, AntitoneOn (f t) (Set.Icc (-1) (-1 + δ)) ∧
    AntitoneOn (f t) (Set.Icc (1 - δ) 1)

theorem isTailNonincreasing_def :
    IsTailNonincreasing = fun (f : ℝ → ℝ → ℝ) (δ : ℝ) ↦
      0 < δ ∧ ∀ t : ℝ, AntitoneOn (f t) (Set.Icc (-1) (-1 + δ)) ∧
        AntitoneOn (f t) (Set.Icc (1 - δ) 1) := by rfl

@[simp]
theorem isTailNonincreasing_iff (f : ℝ → ℝ → ℝ) (δ : ℝ) :
    IsTailNonincreasing f δ ↔
      0 < δ ∧ ∀ t : ℝ, AntitoneOn (f t) (Set.Icc (-1) (-1 + δ)) ∧
        AntitoneOn (f t) (Set.Icc (1 - δ) 1) := by rfl

/-- Positivity of the tail width `δ` under `IsTailNonincreasing f δ`. -/
theorem IsTailNonincreasing.pos {f : ℝ → ℝ → ℝ} {δ : ℝ} (hf : IsTailNonincreasing f δ) :
    0 < δ :=
  hf.1

/-- Shrinking the positive tail width `0 < δ₁ ≤ δ₂` preserves `IsTailNonincreasing`. -/
theorem IsTailNonincreasing.mono {f : ℝ → ℝ → ℝ} {δ₁ δ₂ : ℝ} (h₀ : 0 < δ₁) (hle : δ₁ ≤ δ₂)
    (hf : IsTailNonincreasing f δ₂) :
    IsTailNonincreasing f δ₁ :=
  ⟨h₀, fun t ↦
    ⟨(hf.2 t).1.mono (Set.Icc_subset_Icc_right (by linarith)),
      (hf.2 t).2.mono (Set.Icc_subset_Icc_left (by linarith))⟩⟩

/-! ### 3. Rescaled Parabolic Cutoff Helper -/

/-- The open two-sided parabolic cylinder `Q_r(x₀, t₀) = B_r(x₀) × (t₀ - r², t₀ + r²)`. -/
def parabolicCyl {n : ℕ} (x₀ : EuclideanSpace ℝ (Fin n)) (t₀ r : ℝ) :
    Set (EuclideanSpace ℝ (Fin n) × ℝ) :=
  Metric.ball x₀ r ×ˢ Set.Ioo (t₀ - r ^ 2) (t₀ + r ^ 2)

theorem parabolicCyl_def {n : ℕ} :
    parabolicCyl (n := n) = fun x₀ t₀ r ↦
      Metric.ball x₀ r ×ˢ Set.Ioo (t₀ - r ^ 2) (t₀ + r ^ 2) := by rfl

@[simp]
theorem mem_parabolicCyl {n : ℕ} {x₀ : EuclideanSpace ℝ (Fin n)} {t₀ r : ℝ}
    {p : EuclideanSpace ℝ (Fin n) × ℝ} :
    p ∈ parabolicCyl x₀ t₀ r ↔
      p.1 ∈ Metric.ball x₀ r ∧ p.2 ∈ Set.Ioo (t₀ - r ^ 2) (t₀ + r ^ 2) := by rfl

/-- Every parabolic cylinder `parabolicCyl x₀ t₀ r` is open in `ℝ^n × ℝ`. -/
theorem isOpen_parabolicCyl {n : ℕ} (x₀ : EuclideanSpace ℝ (Fin n)) (t₀ r : ℝ) :
    IsOpen (parabolicCyl x₀ t₀ r) :=
  Metric.isOpen_ball.prod isOpen_Ioo

/-- Parabolic rescaling and translation `η_{x₀, t₀, r}(x, t) = η((x - x₀) / r, (t - t₀) / r²)`
of a cutoff function `η : ℝ^n × ℝ → ℝ`. -/
def rescaleCutoff {n : ℕ} (η : EuclideanSpace ℝ (Fin n) × ℝ → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (t₀ r : ℝ)
    (p : EuclideanSpace ℝ (Fin n) × ℝ) : ℝ :=
  η (r⁻¹ • (p.1 - x₀), (r ^ 2)⁻¹ * (p.2 - t₀))

theorem rescaleCutoff_def {n : ℕ} (η : EuclideanSpace ℝ (Fin n) × ℝ → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (t₀ r : ℝ) :
    rescaleCutoff η x₀ t₀ r =
      fun p ↦ η (r⁻¹ • (p.1 - x₀), (r ^ 2)⁻¹ * (p.2 - t₀)) := by rfl

@[simp]
theorem rescaleCutoff_apply {n : ℕ} (η : EuclideanSpace ℝ (Fin n) × ℝ → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (t₀ r : ℝ)
    (p : EuclideanSpace ℝ (Fin n) × ℝ) :
    rescaleCutoff η x₀ t₀ r p = η (r⁻¹ • (p.1 - x₀), (r ^ 2)⁻¹ * (p.2 - t₀)) := by rfl

/-- Value of `rescaleCutoff η x₀ t₀ r` at the center `(x₀, t₀)`. -/
theorem rescaleCutoff_center {n : ℕ} (η : EuclideanSpace ℝ (Fin n) × ℝ → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (t₀ r : ℝ) :
    rescaleCutoff η x₀ t₀ r (x₀, t₀) = η (0, 0) := by
  simp

/-- If `η` is supported in the unit cylinder `parabolicCyl 0 0 1` and `r > 0`, then
`rescaleCutoff η x₀ t₀ r` vanishes outside `parabolicCyl x₀ t₀ r`. -/
theorem rescaleCutoff_eq_zero_of_notMem_parabolicCyl {n : ℕ}
    {η : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hsupp : Function.support η ⊆ parabolicCyl 0 0 1)
    (x₀ : EuclideanSpace ℝ (Fin n)) (t₀ : ℝ) {r : ℝ} (hr : 0 < r)
    {p : EuclideanSpace ℝ (Fin n) × ℝ} (hp : p ∉ parabolicCyl x₀ t₀ r) :
    rescaleCutoff η x₀ t₀ r p = 0 := by
  rw [rescaleCutoff_apply]
  by_contra hne
  have hmem : (r⁻¹ • (p.1 - x₀), (r ^ 2)⁻¹ * (p.2 - t₀)) ∈ parabolicCyl 0 0 1 :=
    hsupp (Function.mem_support.mpr hne)
  rw [mem_parabolicCyl, Metric.mem_ball, dist_zero_right, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hr.le), inv_mul_lt_iff₀ hr, mul_one,
    mem_Ioo, zero_sub, zero_add, one_pow] at hmem
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  have ht1 : -r ^ 2 < p.2 - t₀ := by
    have := mul_lt_mul_of_pos_left hmem.2.1 hr2
    rwa [mul_neg, mul_one, mul_inv_cancel_left₀ hr2.ne'] at this
  have ht2 : p.2 - t₀ < r ^ 2 := by
    have := mul_lt_mul_of_pos_left hmem.2.2 hr2
    rwa [mul_one, mul_inv_cancel_left₀ hr2.ne'] at this
  exact hp ⟨Metric.mem_ball.mpr (by rw [dist_eq_norm]; exact hmem.1), ⟨by linarith, by linarith⟩⟩

/-- Exact parabolic scaling law for `FractionalHeat.masterOperator s` applied to
`rescaleCutoff η x₀ t₀ r` for `r > 0`. -/
theorem masterOperator_rescaleCutoff {n : ℕ} (s : ℝ)
    (η : EuclideanSpace ℝ (Fin n) × ℝ → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (t₀ : ℝ) {r : ℝ} (hr : 0 < r)
    (p : EuclideanSpace ℝ (Fin n) × ℝ) :
    FractionalHeat.masterOperator s (rescaleCutoff η x₀ t₀ r) p =
      r ^ (-2 * s) * FractionalHeat.masterOperator s η
        (r⁻¹ • (p.1 - x₀), (r ^ 2)⁻¹ * (p.2 - t₀)) := by
  let η₁ : EuclideanSpace ℝ (Fin n) × ℝ → ℝ :=
    fun q ↦ η (r⁻¹ • q.1, (r⁻¹) ^ 2 * q.2)
  have hrew : rescaleCutoff η x₀ t₀ r = fun q ↦ η₁ (q.1 + -x₀, q.2 + -t₀) := by
    ext q
    simp [η₁, rescaleCutoff_apply, inv_pow, sub_eq_add_neg]
  rw [hrew, FractionalHeat.masterOperator_comp_add_right,
    FractionalHeat.masterOperator_parabolicScale s (inv_pos.mpr hr) η]
  have hrpow : (r⁻¹) ^ (2 * s) = r ^ (-2 * s) := by
    rw [Real.inv_rpow hr.le, ← Real.rpow_neg hr.le]
    congr 1
    ring
  simp [hrpow, inv_pow, sub_eq_add_neg]

/-! ### 4. Exterior Parabolic Cone Constant and Unit-Mass Identity -/

/-- Reference exterior parabolic cone integral
`∫_{-∞}^{-1} ∫_{B_1(0)ᶜ} exp(‖y‖² / (4τ)) / (-τ)^{n/2 + 1 + s} dy dτ`. -/
def exteriorConeIntegral (n : ℕ) (s : ℝ) : ℝ :=
  ∫ τ in Set.Iio (-1 : ℝ), ∫ y in (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)ᶜ,
    Real.exp (‖y‖ ^ 2 / (4 * τ)) / (-τ) ^ ((n : ℝ) / 2 + 1 + s)

theorem exteriorConeIntegral_def :
    exteriorConeIntegral = fun (n : ℕ) (s : ℝ) ↦
      ∫ τ in Set.Iio (-1 : ℝ), ∫ y in (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)ᶜ,
        Real.exp (‖y‖ ^ 2 / (4 * τ)) / (-τ) ^ ((n : ℝ) / 2 + 1 + s) := by rfl

theorem exteriorConeIntegral_apply (n : ℕ) (s : ℝ) :
    exteriorConeIntegral n s =
      ∫ τ in Set.Iio (-1 : ℝ), ∫ y in (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)ᶜ,
        Real.exp (‖y‖ ^ 2 / (4 * τ)) / (-τ) ^ ((n : ℝ) / 2 + 1 + s) := by rfl

/-- Pointwise identification of the exterior cone integrand with
`FractionalHeat.masterKernel s (-τ) y`. -/
theorem exteriorConeIntegrand_eq_masterKernel {n : ℕ} (s τ : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    Real.exp (‖y‖ ^ 2 / (4 * τ)) / (-τ) ^ ((n : ℝ) / 2 + 1 + s) =
      FractionalHeat.masterKernel s (-τ) y := by
  rw [FractionalHeat.masterKernel_apply, finrank_euclideanSpace_fin]
  congr 2
  rw [mul_neg, neg_div_neg_eq]

/-- Representation of `exteriorConeIntegral n s` in terms of `FractionalHeat.masterKernel`. -/
theorem exteriorConeIntegral_eq_masterKernel (n : ℕ) (s : ℝ) :
    exteriorConeIntegral n s =
      ∫ τ in Set.Iio (-1 : ℝ), ∫ y in (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)ᶜ,
        FractionalHeat.masterKernel s (-τ) y := by
  rw [exteriorConeIntegral_apply]
  refine setIntegral_congr_fun measurableSet_Iio fun τ _ ↦
    setIntegral_congr_fun measurableSet_ball.compl fun y _ ↦ ?_
  exact exteriorConeIntegrand_eq_masterKernel s τ y

/-- Exterior parabolic cone normalization constant `C_0 = 1 / exteriorConeIntegral n s`. -/
def exteriorConeConst (n : ℕ) (s : ℝ) : ℝ :=
  1 / exteriorConeIntegral n s

theorem exteriorConeConst_def :
    exteriorConeConst = fun (n : ℕ) (s : ℝ) ↦ 1 / exteriorConeIntegral n s := by rfl

@[simp]
theorem exteriorConeConst_apply (n : ℕ) (s : ℝ) :
    exteriorConeConst n s = 1 / exteriorConeIntegral n s := by rfl

/-- Joint Lebesgue integrability of the exterior cone kernel on
`(Metric.ball x₀ r)ᶜ ×ˢ Set.Iio (t₀ - r²)` for `s > 0` and `r > 0`. -/
theorem integrableOn_exteriorCone {n : ℕ} {s : ℝ} (hs : 0 < s)
    (x₀ : EuclideanSpace ℝ (Fin n)) (t₀ : ℝ) {r : ℝ} (hr : 0 < r) :
    IntegrableOn
      (fun q : EuclideanSpace ℝ (Fin n) × ℝ ↦
        Real.exp (-‖x₀ - q.1‖ ^ 2 / (4 * (t₀ - q.2))) /
          (t₀ - q.2) ^ ((n : ℝ) / 2 + 1 + s))
      ((Metric.ball x₀ r)ᶜ ×ˢ Set.Iio (t₀ - r ^ 2)) volume := by
  have h1 := (FractionalHeat.MemSlowlyIncreasing.const
    (E := EuclideanSpace ℝ (Fin n)) hs 1).integrableOn_Iio_sub_sq hs (x₀, t₀) hr
  have hsub : ((Metric.ball x₀ r)ᶜ ×ˢ Set.Iio (t₀ - r ^ 2) :
      Set (EuclideanSpace ℝ (Fin n) × ℝ)) ⊆ Set.univ ×ˢ Set.Iio (t₀ - r ^ 2) :=
    prod_mono (subset_univ _) Subset.rfl
  refine (h1.mono_set hsub).congr_fun (fun q _ ↦ ?_)
    (measurableSet_ball.compl.prod measurableSet_Iio)
  simp [FractionalHeat.masterKernel_apply]

/-- Closed-time-endpoint joint Lebesgue integrability of the exterior cone kernel on
`(Metric.ball x₀ r)ᶜ ×ˢ Set.Iic (t₀ - r²)` for `s > 0` and `r > 0`. -/
theorem integrableOn_exteriorCone_Iic {n : ℕ} {s : ℝ} (hs : 0 < s)
    (x₀ : EuclideanSpace ℝ (Fin n)) (t₀ : ℝ) {r : ℝ} (hr : 0 < r) :
    IntegrableOn
      (fun q : EuclideanSpace ℝ (Fin n) × ℝ ↦
        Real.exp (-‖x₀ - q.1‖ ^ 2 / (4 * (t₀ - q.2))) /
          (t₀ - q.2) ^ ((n : ℝ) / 2 + 1 + s))
      ((Metric.ball x₀ r)ᶜ ×ˢ Set.Iic (t₀ - r ^ 2)) volume := by
  have h1 := (FractionalHeat.MemSlowlyIncreasing.const
    (E := EuclideanSpace ℝ (Fin n)) hs 1).integrableOn_Iic_sub_sq hs (x₀, t₀) hr
  have hsub : ((Metric.ball x₀ r)ᶜ ×ˢ Set.Iic (t₀ - r ^ 2) :
      Set (EuclideanSpace ℝ (Fin n) × ℝ)) ⊆ Set.univ ×ˢ Set.Iic (t₀ - r ^ 2) :=
    Set.prod_mono (subset_univ _) Subset.rfl
  refine (h1.mono_set hsub).congr_fun (fun q _ ↦ ?_)
    (measurableSet_ball.compl.prod measurableSet_Iic)
  simp [FractionalHeat.masterKernel_apply]

/-- Strict positivity of `exteriorConeIntegral n s` in nonzero dimension `n` for `s > 0`. -/
theorem exteriorConeIntegral_pos {n : ℕ} [NeZero n] {s : ℝ} (hs : 0 < s) :
    0 < exteriorConeIntegral n s := by
  rw [exteriorConeIntegral_eq_masterKernel]
  let A : Set (EuclideanSpace ℝ (Fin n) × ℝ) :=
    (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)ᶜ ×ˢ Set.Iio (-1 : ℝ)
  let B : Set (EuclideanSpace ℝ (Fin n) × ℝ) :=
    Metric.ball ((2 : ℝ) • basisLast n) (1 / 2) ×ˢ Set.Ioo (-2 : ℝ) (-1 : ℝ)
  let f : EuclideanSpace ℝ (Fin n) × ℝ → ℝ :=
    fun q ↦ FractionalHeat.masterKernel s (-q.2) q.1
  have hmA : MeasurableSet A := measurableSet_ball.compl.prod measurableSet_Iio
  have hf_int : IntegrableOn f A volume := by
    have h0 := integrableOn_exteriorCone (n := n) hs 0 0 zero_lt_one
    have hA : ((Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)ᶜ ×ˢ
        Set.Iio ((0 : ℝ) - 1 ^ 2)) = A := by
      simp [A]
    rw [hA] at h0
    refine h0.congr_fun (fun q _ ↦ ?_) hmA
    simp only [f, FractionalHeat.masterKernel_apply, finrank_euclideanSpace_fin, zero_sub,
      norm_neg]
  have hf_prod : Integrable f
      ((volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)ᶜ).prod
        (volume.restrict (Set.Iio (-1 : ℝ)))) := by
    rwa [Measure.prod_restrict]
  have hfub : (∫ τ in Set.Iio (-1 : ℝ),
        ∫ y in (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)ᶜ, f (y, τ)) =
      ∫ q in A, f q := by
    rw [← integral_prod_symm f hf_prod, Measure.prod_restrict]
    rfl
  rw [hfub]
  have hBA : B ⊆ A := by
    rintro ⟨y, τ⟩ ⟨hy, hτ⟩
    refine ⟨?_, hτ.2⟩
    rw [mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt]
    have hy' : ‖y - (2 : ℝ) • basisLast n‖ < 1 / 2 := by
      rwa [Metric.mem_ball, dist_eq_norm] at hy
    have hnorm2 : ‖(2 : ℝ) • basisLast n‖ = 2 := by
      rw [norm_smul, norm_basisLast]
      norm_num
    have htri : ‖(2 : ℝ) • basisLast n‖ ≤ ‖y‖ + ‖(2 : ℝ) • basisLast n - y‖ :=
      norm_le_insert' ((2 : ℝ) • basisLast n) y
    rw [hnorm2, norm_sub_rev] at htri
    linarith
  have hf_nn : 0 ≤ᵐ[volume.restrict A] f :=
    (ae_restrict_iff' hmA).mpr (Filter.Eventually.of_forall fun q hq ↦
      FractionalHeat.masterKernel_nonneg (by have := mem_Iio.mp hq.2; linarith) q.1)
  have hmono_set : ∫ q in B, f q ≤ ∫ q in A, f q :=
    setIntegral_mono_set hf_int hf_nn hBA.eventuallySubset
  set α : ℝ := (n : ℝ) / 2 + 1 + s
  have hα : 0 ≤ α := by positivity
  set c : ℝ := Real.exp (-25 / 16) / (2 : ℝ) ^ α
  have hc_pos : 0 < c := div_pos (Real.exp_pos _) (Real.rpow_pos_of_pos two_pos _)
  have hmB : MeasurableSet B := measurableSet_ball.prod measurableSet_Ioo
  have hvolB_eq : volume B =
      volume (Metric.ball ((2 : ℝ) • basisLast n) (1 / 2)) *
        volume (Set.Ioo (-2 : ℝ) (-1 : ℝ)) :=
    Measure.prod_prod _ _
  have hvolB_pos : 0 < volume B := by
    rw [hvolB_eq]
    refine ENNReal.mul_pos (measure_ball_pos volume _ (by norm_num)).ne' ?_
    rw [Real.volume_Ioo]
    norm_num
  have hvolB_lt_top : volume B < ⊤ := by
    rw [hvolB_eq]
    refine ENNReal.mul_lt_top measure_ball_lt_top ?_
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_lt_top
  have hlow : ∀ q ∈ B, c ≤ f q := by
    rintro ⟨y, τ⟩ ⟨hy, hτ⟩
    have hδ_gt : 1 < -τ := by linarith [hτ.2]
    have hδ_lt : -τ < 2 := by linarith [hτ.1]
    have hδ_pos : 0 < -τ := by linarith
    have hy_lt : ‖y‖ < 5 / 2 := by
      have hy' : ‖y - (2 : ℝ) • basisLast n‖ < 1 / 2 := by
        rwa [Metric.mem_ball, dist_eq_norm] at hy
      calc
        ‖y‖ = ‖(y - (2 : ℝ) • basisLast n) + (2 : ℝ) • basisLast n‖ := by abel_nf
        _ ≤ ‖y - (2 : ℝ) • basisLast n‖ + ‖(2 : ℝ) • basisLast n‖ := norm_add_le _ _
        _ < 1 / 2 + 2 := by
          rw [norm_smul, norm_basisLast, Real.norm_of_nonneg zero_le_two]
          linarith
        _ = 5 / 2 := by norm_num
    have hsq_le : ‖y‖ ^ 2 ≤ 25 / 4 := by
      nlinarith [norm_nonneg y]
    have hexp_ge : Real.exp (-25 / 16) ≤ Real.exp (-‖y‖ ^ 2 / (4 * (-τ))) := by
      refine Real.exp_le_exp.mpr ?_
      rw [neg_div, neg_div, neg_le_neg_iff]
      calc
        ‖y‖ ^ 2 / (4 * (-τ)) ≤ (25 / 4) / (4 * 1) := by
          refine div_le_div₀ (by norm_num) hsq_le (by norm_num) (by linarith)
        _ = 25 / 16 := by norm_num
    have hpow_le : (-τ) ^ α ≤ (2 : ℝ) ^ α :=
      Real.rpow_le_rpow hδ_pos.le hδ_lt.le hα
    simp only [f, c, FractionalHeat.masterKernel_apply, finrank_euclideanSpace_fin]
    exact div_le_div₀ (Real.exp_nonneg _) hexp_ge (Real.rpow_pos_of_pos hδ_pos α) hpow_le
  have hconst_le : ∫ _ in B, c ≤ ∫ q in B, f q :=
    setIntegral_mono_on (integrableOn_const hvolB_lt_top.ne) (hf_int.mono_set hBA) hmB hlow
  have hconst_pos : 0 < ∫ _ in B, c := by
    rw [setIntegral_const, smul_eq_mul, measureReal_def]
    exact mul_pos (ENNReal.toReal_pos hvolB_pos.ne' hvolB_lt_top.ne) hc_pos
  linarith

/-- Strict positivity of the normalization constant `exteriorConeConst n s` for `[NeZero n]` and
`s > 0`. -/
theorem exteriorConeConst_pos {n : ℕ} [NeZero n] {s : ℝ} (hs : 0 < s) :
    0 < exteriorConeConst n s := by
  rw [exteriorConeConst_apply]
  exact one_div_pos.mpr (exteriorConeIntegral_pos hs)

/-- Parabolic translation and scaling identity reducing the exterior cone integral on
`B_r(x₀)ᶜ × (-∞, t₀ - r²)` to `r^{-2s} * exteriorConeIntegral n s` for `r > 0`. -/
theorem rpow_mul_integral_exteriorCone_eq {n : ℕ} (s : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (t₀ : ℝ) {r : ℝ} (hr : 0 < r) :
    r ^ (2 * s) *
      (∫ τ in Set.Iio (t₀ - r ^ 2), ∫ y in (Metric.ball x₀ r)ᶜ,
        Real.exp (-‖x₀ - y‖ ^ 2 / (4 * (t₀ - τ))) /
          (t₀ - τ) ^ ((n : ℝ) / 2 + 1 + s)) =
      exteriorConeIntegral n s := by
  let E := EuclideanSpace ℝ (Fin n)
  set α : ℝ := (n : ℝ) / 2 + 1 + s
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  have hinner : ∀ τ ∈ Set.Iio (t₀ - r ^ 2),
      (∫ y in (Metric.ball x₀ r)ᶜ,
        Real.exp (-‖x₀ - y‖ ^ 2 / (4 * (t₀ - τ))) / (t₀ - τ) ^ α) =
      r ^ n * ∫ z in (Metric.ball (0 : E) 1)ᶜ,
        Real.exp (-‖r • z‖ ^ 2 / (4 * (t₀ - τ))) / (t₀ - τ) ^ α := by
    intro τ _
    set g : E → ℝ := fun y ↦ Real.exp (-‖x₀ - y‖ ^ 2 / (4 * (t₀ - τ))) / (t₀ - τ) ^ α
    rw [← integral_indicator measurableSet_ball.compl,
      ← integral_add_right_eq_self (fun y ↦ ((Metric.ball x₀ r)ᶜ).indicator g y) x₀]
    have hind1 : (fun w : E ↦ ((Metric.ball x₀ r)ᶜ).indicator g (w + x₀)) =
        ((Metric.ball (0 : E) r)ᶜ).indicator
          (fun w : E ↦ Real.exp (-‖w‖ ^ 2 / (4 * (t₀ - τ))) / (t₀ - τ) ^ α) := by
      ext w
      have hmem : w + x₀ ∈ (Metric.ball x₀ r)ᶜ ↔ w ∈ (Metric.ball (0 : E) r)ᶜ := by
        simp [Metric.mem_ball, dist_eq_norm]
      by_cases hw : w ∈ (Metric.ball (0 : E) r)ᶜ
      · have hw' : w + x₀ ∈ (Metric.ball x₀ r)ᶜ := hmem.mpr hw
        simp only [Set.indicator_of_mem hw, Set.indicator_of_mem hw', g]
        have hnorm : ‖x₀ - (w + x₀)‖ = ‖w‖ := by
          have : x₀ - (w + x₀) = -w := by abel
          rw [this, norm_neg]
        rw [hnorm]
      · have hw' : w + x₀ ∉ (Metric.ball x₀ r)ᶜ := fun h ↦ hw (hmem.mp h)
        simp [Set.indicator_of_notMem hw, Set.indicator_of_notMem hw']
    rw [hind1]
    set h : E → ℝ := ((Metric.ball (0 : E) r)ᶜ).indicator
      (fun w : E ↦ Real.exp (-‖w‖ ^ 2 / (4 * (t₀ - τ))) / (t₀ - τ) ^ α)
    have hsmul :=
      Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure E)) h r (hR := hr.le)
    rw [finrank_euclideanSpace_fin, smul_eq_mul] at hsmul
    have hsmul' : ∫ w : E, h w = r ^ n * ∫ z : E, h (r • z) := by
      have hrn : r ^ n ≠ 0 := (pow_pos hr n).ne'
      rw [hsmul, ← mul_assoc, mul_inv_cancel₀ hrn, one_mul]
    rw [hsmul', ← integral_indicator measurableSet_ball.compl]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    have hmem : r • z ∈ (Metric.ball (0 : E) r)ᶜ ↔ z ∈ (Metric.ball (0 : E) 1)ᶜ := by
      simp [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hr.le,
        mul_lt_iff_lt_one_right hr]
    by_cases hz : z ∈ (Metric.ball (0 : E) 1)ᶜ
    · simp [h, Set.indicator_of_mem hz, Set.indicator_of_mem (hmem.mpr hz)]
    · have hz' : r • z ∉ (Metric.ball (0 : E) r)ᶜ := fun hrz ↦ hz (hmem.mp hrz)
      simp [h, Set.indicator_of_notMem hz, Set.indicator_of_notMem hz']
  rw [setIntegral_congr_fun measurableSet_Iio hinner, integral_const_mul]
  set H : ℝ → ℝ := fun τ ↦ ∫ z in (Metric.ball (0 : E) 1)ᶜ,
    Real.exp (-‖r • z‖ ^ 2 / (4 * (t₀ - τ))) / (t₀ - τ) ^ α
  have htime : (∫ τ in Set.Iio (t₀ - r ^ 2), H τ) =
      r ^ 2 * ∫ σ in Set.Iio (-1 : ℝ), H (r ^ 2 * σ + t₀) := by
    rw [← integral_indicator measurableSet_Iio,
      ← integral_add_right_eq_self (fun τ ↦ (Set.Iio (t₀ - r ^ 2)).indicator H τ) t₀]
    set k : ℝ → ℝ := fun u ↦ (Set.Iio (t₀ - r ^ 2)).indicator H (u + t₀)
    have hsmul := Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure ℝ)) k (r ^ 2)
      (hR := hr2.le)
    simp only [Module.finrank_self, pow_one, smul_eq_mul] at hsmul
    have hsmul' : ∫ u : ℝ, k u = r ^ 2 * ∫ σ : ℝ, k (r ^ 2 * σ) := by
      rw [hsmul, ← mul_assoc, mul_inv_cancel₀ hr2.ne', one_mul]
    rw [hsmul', ← integral_indicator measurableSet_Iio]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun σ ↦ ?_)
    have hmem : r ^ 2 * σ + t₀ ∈ Set.Iio (t₀ - r ^ 2) ↔ σ ∈ Set.Iio (-1 : ℝ) := by
      simp only [mem_Iio]
      constructor <;> intro h
      · nlinarith
      · nlinarith
    by_cases hσ : σ ∈ Set.Iio (-1 : ℝ)
    · simp [k, Set.indicator_of_mem hσ, Set.indicator_of_mem (hmem.mpr hσ)]
    · have hσ' : r ^ 2 * σ + t₀ ∉ Set.Iio (t₀ - r ^ 2) := fun h' ↦ hσ (hmem.mp h')
      simp [k, Set.indicator_of_notMem hσ, Set.indicator_of_notMem hσ']
  rw [htime]
  have hscale_σ : ∀ σ ∈ Set.Iio (-1 : ℝ),
      H (r ^ 2 * σ + t₀) =
        r ^ (-((n : ℝ) + 2 + 2 * s)) *
          ∫ z in (Metric.ball (0 : E) 1)ᶜ, Real.exp (‖z‖ ^ 2 / (4 * σ)) / (-σ) ^ α := by
    intro σ hσ
    have hσ_neg : σ < -1 := hσ
    have hneg_σ : 0 < -σ := by linarith
    have hsub : t₀ - (r ^ 2 * σ + t₀) = r ^ 2 * (-σ) := by ring
    have hpt : ∀ z : E,
        Real.exp (-‖r • z‖ ^ 2 / (4 * (t₀ - (r ^ 2 * σ + t₀)))) /
            (t₀ - (r ^ 2 * σ + t₀)) ^ α =
          r ^ (-((n : ℝ) + 2 + 2 * s)) *
            (Real.exp (‖z‖ ^ 2 / (4 * σ)) / (-σ) ^ α) := by
      intro z
      rw [hsub]
      have hexp : -‖r • z‖ ^ 2 / (4 * (r ^ 2 * (-σ))) = ‖z‖ ^ 2 / (4 * σ) := by
        rw [norm_smul, Real.norm_of_nonneg hr.le, mul_pow]
        field_simp [hr2.ne']
      have hden : (r ^ 2 * (-σ)) ^ α = r ^ ((n : ℝ) + 2 + 2 * s) * (-σ) ^ α := by
        rw [Real.mul_rpow hr2.le hneg_σ.le,
          show (r ^ 2) ^ α = r ^ ((n : ℝ) + 2 + 2 * s) by
            rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr.le]
            congr 1
            simp only [α]
            ring]
      rw [hexp, hden, Real.rpow_neg hr.le]
      have hr_ne : r ^ ((n : ℝ) + 2 + 2 * s) ≠ 0 := (Real.rpow_pos_of_pos hr _).ne'
      field_simp [hr_ne]
    simp only [H]
    rw [setIntegral_congr_fun measurableSet_ball.compl fun z _ ↦ hpt z, integral_const_mul]
  rw [setIntegral_congr_fun measurableSet_Iio hscale_σ, integral_const_mul,
    exteriorConeIntegral_apply]
  have hcancel : r ^ (2 * s) * (r ^ n * (r ^ 2 * r ^ (-((n : ℝ) + 2 + 2 * s)))) = 1 := by
    have hn_pow : (r ^ n : ℝ) = r ^ (n : ℝ) := (Real.rpow_natCast r n).symm
    have h2_pow : (r ^ 2 : ℝ) = r ^ (2 : ℝ) := by norm_num
    rw [hn_pow, h2_pow, ← Real.rpow_add hr, ← Real.rpow_add hr, ← Real.rpow_add hr]
    have hexp0 : 2 * s + ((n : ℝ) + (2 + -((n : ℝ) + 2 + 2 * s))) = 0 := by ring
    rw [hexp0, Real.rpow_zero]
  calc
    r ^ (2 * s) * (r ^ n * (r ^ 2 * (r ^ (-((n : ℝ) + 2 + 2 * s)) *
        ∫ σ in Set.Iio (-1 : ℝ), ∫ z in (Metric.ball (0 : E) 1)ᶜ,
          Real.exp (‖z‖ ^ 2 / (4 * σ)) / (-σ) ^ α)))
      = (r ^ (2 * s) * (r ^ n * (r ^ 2 * r ^ (-((n : ℝ) + 2 + 2 * s))))) *
          ∫ σ in Set.Iio (-1 : ℝ), ∫ z in (Metric.ball (0 : E) 1)ᶜ,
            Real.exp (‖z‖ ^ 2 / (4 * σ)) / (-σ) ^ α := by ring
    _ = ∫ σ in Set.Iio (-1 : ℝ), ∫ z in (Metric.ball (0 : E) 1)ᶜ,
          Real.exp (‖z‖ ^ 2 / (4 * σ)) / (-σ) ^ α := by rw [hcancel, one_mul]

/-- Unit-mass normalization identity for the exterior parabolic cone measure on
`B_r(x₀)ᶜ × (-∞, t₀ - r²)` for `[NeZero n]`, `s > 0`, and `r > 0`. -/
theorem exteriorConeConst_mul_integral_eq_one {n : ℕ} [NeZero n] {s : ℝ} (hs : 0 < s)
    (x₀ : EuclideanSpace ℝ (Fin n)) (t₀ : ℝ) {r : ℝ} (hr : 0 < r) :
    exteriorConeConst n s * r ^ (2 * s) *
      ∫ τ in Set.Iio (t₀ - r ^ 2), ∫ y in (Metric.ball x₀ r)ᶜ,
        Real.exp (-‖x₀ - y‖ ^ 2 / (4 * (t₀ - τ))) /
          (t₀ - τ) ^ ((n : ℝ) / 2 + 1 + s) = 1 := by
  rw [mul_assoc, rpow_mul_integral_exteriorCone_eq s x₀ t₀ hr, exteriorConeConst_apply,
    one_div_mul_cancel (exteriorConeIntegral_pos hs).ne']

/-- Closed-time-endpoint counterpart of `exteriorConeConst_mul_integral_eq_one` on
`Set.Iic (t₀ - r²)`. -/
theorem exteriorConeConst_mul_integral_Iic_eq_one {n : ℕ} [NeZero n] {s : ℝ} (hs : 0 < s)
    (x₀ : EuclideanSpace ℝ (Fin n)) (t₀ : ℝ) {r : ℝ} (hr : 0 < r) :
    exteriorConeConst n s * r ^ (2 * s) *
      ∫ τ in Set.Iic (t₀ - r ^ 2), ∫ y in (Metric.ball x₀ r)ᶜ,
        Real.exp (-‖x₀ - y‖ ^ 2 / (4 * (t₀ - τ))) /
          (t₀ - τ) ^ ((n : ℝ) / 2 + 1 + s) = 1 := by
  rw [← setIntegral_congr_set Iio_ae_eq_Iic]
  exact exteriorConeConst_mul_integral_eq_one hs x₀ t₀ hr

end

end Papers.arxiv_2304_07888
