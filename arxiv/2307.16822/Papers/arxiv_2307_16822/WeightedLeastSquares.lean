module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. G. De la Varga, S. Pineda,
   J. M. Morales, and Á. Porras, "Learning-based State Estimation in Distribution Systems with
   Limited Real-Time Measurements", arXiv:2307.16822 (2023-07-31),
   https://arxiv.org/abs/2307.16822. Original paper copyright (c) 2023 the authors, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Order.Filter.Extr

import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Weighted Least Squares State Estimation and Unobservable Pseudo-Measurements

Formalization of static weighted least squares (WLS) state estimation, available/delayed
measurement partitioning, physical consistency and solution non-uniqueness of unobservable WLS
pseudo-measurements, range-obstruction counterexamples for underdetermined nonlinear measurement
maps, and closed-form normal equations for linear weighted least squares.

## Main declarations

- **Diagonal precision weight matrices**:
  - `Papers.arxiv_2307_16822.diagWeightMatrix`: inverse-variance diagonal weight matrix
    $W = \mathrm{diag}(\sigma_1^{-2}, \ldots, \sigma_m^{-2})$.
  - `Papers.arxiv_2307_16822.diagWeightMatrix_isSymm`,
    `Papers.arxiv_2307_16822.diagWeightMatrix_posSemidef`,
    `Papers.arxiv_2307_16822.diagWeightMatrix_posDef`.
- **Weighted least squares objective and global minimizers**:
  - `Papers.arxiv_2307_16822.wlsObjective`,
    `Papers.arxiv_2307_16822.wlsObjective_eq_quadForm`,
    `Papers.arxiv_2307_16822.wlsObjective_nonneg`,
    `Papers.arxiv_2307_16822.wlsObjective_eq_zero_iff`,
    `Papers.arxiv_2307_16822.wlsObjective_pos_of_not_mem_range`.
  - `Papers.arxiv_2307_16822.IsWLSMinimizer`,
    `Papers.arxiv_2307_16822.isWLSMinimizer_of_eq`,
    `Papers.arxiv_2307_16822.isWLSMinimizer_iff_eq_of_mem_range`,
    `Papers.arxiv_2307_16822.isWLSMinimizer_unique_of_injective_of_mem_range`.
- **Available/delayed measurement split and unobservable WLS consistency**:
  - `Papers.arxiv_2307_16822.wlsObjective_sum_elim`.
  - `Papers.arxiv_2307_16822.IsMeasurementConsistent`,
    `Papers.arxiv_2307_16822.isMeasurementConsistent_of_unobservableWLS`.
  - `Papers.arxiv_2307_16822.unobservableWLS_multiple_solutions_linear`: rank-nullity proof
    that any realizable linear measurement system with $m_a < n$ admits distinct zero-residual WLS
    minimizers.
  - `Papers.arxiv_2307_16822.exists_underdetermined_strictly_positive_wls`: concrete nonlinear
    underdetermined example ($m_a = 1 < n = 2$) with strictly positive global minimum $\ge 1$.
  - `Papers.arxiv_2307_16822.exists_physics_agnostic_inconsistent`: concrete non-degenerate
    example where a physics-agnostic linear pseudo-measurement map violates joint consistency with
    $h$, whereas `hd (un za)` preserves joint consistency.
- **Weighted linear least squares and normal equations**:
  - `Papers.arxiv_2307_16822.weightedGramMatrix`,
    `Papers.arxiv_2307_16822.weightedGramMatrix_isSymm`,
    `Papers.arxiv_2307_16822.dotProduct_weightedGramMatrix_mulVec`,
    `Papers.arxiv_2307_16822.weightedGramMatrix_posSemidef`,
    `Papers.arxiv_2307_16822.posDef_weightedGramMatrix_iff_injective`,
    `Papers.arxiv_2307_16822.isUnit_det_weightedGramMatrix_iff_injective`.
  - `Papers.arxiv_2307_16822.isWLSMinimizer_mulVec_iff_normalEq`,
    `Papers.arxiv_2307_16822.linearWLSEstimate`,
    `Papers.arxiv_2307_16822.isWLSMinimizer_mulVec_iff_eq_linearWLSEstimate`,
    `Papers.arxiv_2307_16822.not_injective_mulVec_of_lt`,
    `Papers.arxiv_2307_16822.not_isUnit_det_weightedGramMatrix_of_lt`.

## Source correspondence

- `\label{sec:methodology}`, `\label{eq:wls-se}` (lines 151–166):
  `diagWeightMatrix`, `wlsObjective`, `wlsObjective_eq_quadForm`, `IsWLSMinimizer`,
  `weightedGramMatrix`, `isWLSMinimizer_mulVec_iff_normalEq`, `linearWLSEstimate`.
- `\label{eq:za_zd_x_relation}`, `\label{eq:wls_no_observable}` (lines 167–176, 206–214):
  `wlsObjective_sum_elim`, `IsMeasurementConsistent`,
  `isMeasurementConsistent_of_unobservableWLS`, `unobservableWLS_multiple_solutions_linear`,
  `exists_physics_agnostic_inconsistent`.

## Formalization Notes

- For general nonlinear measurement maps $h^a : \mathbb{R}^n \to \mathbb{R}^{m_a}$, the dimension
  condition $m_a < n$ alone guarantees multiple zero-residual solutions only when
  $z^a \in \mathrm{range}(h^a)$ (which holds automatically for surjective linear maps, formalized in
  `unobservableWLS_multiple_solutions_linear`); when $z^a \notin \mathrm{range}(h^a)$, the WLS
  objective is strictly positive everywhere (`wlsObjective_pos_of_not_mem_range` and
  `exists_underdetermined_strictly_positive_wls`).
-/

@[expose] public section

namespace Papers.arxiv_2307_16822

open Matrix

section DiagonalWeights

variable {ι : Type*} [DecidableEq ι]

/-- Diagonal inverse-variance weight matrix
$W = \mathrm{diag}(\sigma_1^{-2}, \ldots, \sigma_m^{-2})$ associated with measurement standard
deviations $\sigma : \iota \to \mathbb{R}$. -/
noncomputable def diagWeightMatrix (σ : ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.diagonal fun i ↦ (σ i ^ 2)⁻¹

lemma diagWeightMatrix_def (σ : ι → ℝ) :
    diagWeightMatrix σ = Matrix.diagonal fun i ↦ (σ i ^ 2)⁻¹ := rfl

@[simp, grind =]
lemma diagWeightMatrix_apply (σ : ι → ℝ) (i j : ι) :
    diagWeightMatrix σ i j = if i = j then (σ i ^ 2)⁻¹ else 0 :=
  Matrix.diagonal_apply _ i j

lemma diagWeightMatrix_apply_same (σ : ι → ℝ) (i : ι) :
    diagWeightMatrix σ i i = (σ i ^ 2)⁻¹ :=
  Matrix.diagonal_apply_eq _ i

/-- Every diagonal inverse-variance weight matrix is symmetric. -/
theorem diagWeightMatrix_isSymm (σ : ι → ℝ) : (diagWeightMatrix σ).IsSymm :=
  Matrix.isSymm_diagonal _

/-- Every diagonal inverse-variance weight matrix is positive semidefinite. -/
theorem diagWeightMatrix_posSemidef (σ : ι → ℝ) : (diagWeightMatrix σ).PosSemidef :=
  Matrix.PosSemidef.diagonal fun i ↦ inv_nonneg.mpr (sq_nonneg (σ i))

/-- A diagonal inverse-variance weight matrix is positive definite whenever all standard
deviations are nonzero. -/
theorem diagWeightMatrix_posDef {σ : ι → ℝ} (hσ : ∀ i, σ i ≠ 0) :
    (diagWeightMatrix σ).PosDef :=
  Matrix.PosDef.diagonal fun i ↦ inv_pos.mpr (sq_pos_of_ne_zero (hσ i))

end DiagonalWeights

section WLSObjective

variable {X ι : Type*} [Fintype ι]

/-- Weighted least squares objective $\sum_i w_i (z_i - h_i(x))^2$ for measurement map
$h : X \to \iota \to \mathbb{R}$, weights $w : \iota \to \mathbb{R}$, and observation vector
$z : \iota \to \mathbb{R}$. -/
def wlsObjective (h : X → ι → ℝ) (w : ι → ℝ) (z : ι → ℝ) (x : X) : ℝ :=
  ∑ i : ι, w i * (z i - h x i) ^ 2

lemma wlsObjective_def (h : X → ι → ℝ) (w : ι → ℝ) (z : ι → ℝ) (x : X) :
    wlsObjective h w z x = ∑ i : ι, w i * (z i - h x i) ^ 2 := rfl

@[simp, grind =]
lemma wlsObjective_apply (h : X → ι → ℝ) (w : ι → ℝ) (z : ι → ℝ) (x : X) :
    wlsObjective h w z x = ∑ i : ι, w i * (z i - h x i) ^ 2 := rfl

/-- The scalar weighted sum `wlsObjective h w z x` equals the matrix quadratic form
$(z - h(x))^\top \mathrm{diag}(w) (z - h(x))$. -/
theorem wlsObjective_eq_quadForm [DecidableEq ι] (h : X → ι → ℝ) (w : ι → ℝ) (z : ι → ℝ)
    (x : X) :
    wlsObjective h w z x = (z - h x) ⬝ᵥ (Matrix.diagonal w *ᵥ (z - h x)) := by
  simp only [wlsObjective, dotProduct, mulVec_diagonal, Pi.sub_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- For nonnegative weights $w_i \ge 0$, the WLS objective is everywhere nonnegative. -/
theorem wlsObjective_nonneg (h : X → ι → ℝ) {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (z : ι → ℝ)
    (x : X) :
    0 ≤ wlsObjective h w z x :=
  Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) (sq_nonneg _)

/-- The WLS objective vanishes at any state `x` when the observations equal `h x`. -/
lemma wlsObjective_self (h : X → ι → ℝ) (w : ι → ℝ) (x : X) :
    wlsObjective h w (h x) x = 0 := by
  simp [wlsObjective]

/-- Under strictly positive weights $w_i > 0$, the WLS objective vanishes at $x$ if and only if
$h(x) = z$. -/
theorem wlsObjective_eq_zero_iff {h : X → ι → ℝ} {w : ι → ℝ} (hw : ∀ i, 0 < w i)
    {z : ι → ℝ} {x : X} :
    wlsObjective h w z x = 0 ↔ h x = z := by
  constructor
  · intro hzero
    have hall : ∀ i ∈ Finset.univ, w i * (z i - h x i) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ mul_nonneg (hw i).le (sq_nonneg _)).mp hzero
    ext i
    have hi := mul_eq_zero.mp (hall i (Finset.mem_univ i))
    rcases hi with hwi | hsq
    · exact False.elim ((hw i).ne' hwi)
    · linarith [sq_eq_zero_iff.mp hsq]
  · rintro rfl
    exact wlsObjective_self h w x

/-- Under strictly positive weights $w_i > 0$, if $z$ does not lie in the range of $h$, then the
WLS objective is strictly positive at every state $x \in X$. -/
theorem wlsObjective_pos_of_not_mem_range {h : X → ι → ℝ} {w : ι → ℝ} (hw : ∀ i, 0 < w i)
    {z : ι → ℝ} (hz : z ∉ Set.range h) (x : X) :
    0 < wlsObjective h w z x := by
  refine lt_of_le_of_ne (wlsObjective_nonneg h (fun i ↦ (hw i).le) z x) ?_
  intro hzero
  exact hz ⟨x, (wlsObjective_eq_zero_iff hw).mp hzero.symm⟩

/-- Global minimizer predicate for the weighted least squares problem
$\hat{x} \in \arg\min_{x \in X} \sum_i w_i (z_i - h_i(x))^2$. -/
def IsWLSMinimizer (h : X → ι → ℝ) (w : ι → ℝ) (z : ι → ℝ) (x : X) : Prop :=
  IsMinOn (wlsObjective h w z) Set.univ x

lemma isWLSMinimizer_def (h : X → ι → ℝ) (w : ι → ℝ) (z : ι → ℝ) (x : X) :
    IsWLSMinimizer h w z x ↔ IsMinOn (wlsObjective h w z) Set.univ x :=
  Iff.rfl

@[simp, grind =]
lemma isWLSMinimizer_iff (h : X → ι → ℝ) (w : ι → ℝ) (z : ι → ℝ) (x : X) :
    IsWLSMinimizer h w z x ↔ ∀ y : X, wlsObjective h w z x ≤ wlsObjective h w z y := by
  simp [IsWLSMinimizer, IsMinOn, IsMinFilter]

/-- Any exact preimage $h(x) = z$ is a global WLS minimizer with zero objective value whenever
weights are nonnegative. -/
theorem isWLSMinimizer_of_eq {h : X → ι → ℝ} {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) {z : ι → ℝ}
    {x : X} (hx : h x = z) :
    IsWLSMinimizer h w z x ∧ wlsObjective h w z x = 0 := by
  subst hx
  refine ⟨?_, wlsObjective_self h w x⟩
  rw [isWLSMinimizer_iff, wlsObjective_self]
  exact wlsObjective_nonneg h hw (h x)

/-- Under strictly positive weights and realizable measurements $z \in \mathrm{range}(h)$, a state
$x$ is a WLS minimizer if and only if $h(x) = z$ (equivalently, its objective value is $0$). -/
theorem isWLSMinimizer_iff_eq_of_mem_range {h : X → ι → ℝ} {w : ι → ℝ} (hw : ∀ i, 0 < w i)
    {z : ι → ℝ} (hz : z ∈ Set.range h) {x : X} :
    IsWLSMinimizer h w z x ↔ h x = z := by
  obtain ⟨x₀, rfl⟩ := hz
  constructor
  · intro hmin
    have hle : wlsObjective h w (h x₀) x ≤ 0 := by
      simpa [wlsObjective_self] using (isWLSMinimizer_iff h w (h x₀) x).mp hmin x₀
    have hge := wlsObjective_nonneg h (fun i ↦ (hw i).le) (h x₀) x
    exact (wlsObjective_eq_zero_iff hw).mp (le_antisymm hle hge)
  · intro hx
    exact (isWLSMinimizer_of_eq (fun i ↦ (hw i).le) hx).1

/-- When $h$ is injective (globally observable), weights are strictly positive, and
$z \in \mathrm{range}(h)$, the global WLS minimizer is unique. -/
theorem isWLSMinimizer_unique_of_injective_of_mem_range {h : X → ι → ℝ} {w : ι → ℝ}
    (hw : ∀ i, 0 < w i) (hinj : Function.Injective h) {z : ι → ℝ} (hz : z ∈ Set.range h)
    {x₁ x₂ : X} (hx₁ : IsWLSMinimizer h w z x₁) (hx₂ : IsWLSMinimizer h w z x₂) :
    x₁ = x₂ := by
  have h₁ := (isWLSMinimizer_iff_eq_of_mem_range hw hz).mp hx₁
  have h₂ := (isWLSMinimizer_iff_eq_of_mem_range hw hz).mp hx₂
  exact hinj (h₁.trans h₂.symm)

end WLSObjective

section AvailableDelayedSplit

variable {X ιa ιd : Type*}

/-- Partitioning measurements into available ($z^a \in \mathbb{R}^{m_a}$) and delayed
($z^d \in \mathbb{R}^{m_d}$) blocks decomposes the full WLS objective additively. -/
theorem wlsObjective_sum_elim [Fintype ιa] [Fintype ιd]
    (ha : X → ιa → ℝ) (hd : X → ιd → ℝ) (wa : ιa → ℝ) (wd : ιd → ℝ)
    (za : ιa → ℝ) (zd : ιd → ℝ) (x : X) :
    wlsObjective (fun y ↦ Sum.elim (ha y) (hd y)) (Sum.elim wa wd) (Sum.elim za zd) x =
      wlsObjective ha wa za x + wlsObjective hd wd zd x := by
  simp [wlsObjective, Fintype.sum_sum_type]

/-- Physical consistency of a combined measurement pair $(z^a, z^d)$ with the measurement maps
$(h^a, h^d)$: existence of a single state $x \in X$ satisfying both $h^a(x) = z^a$ and
$h^d(x) = z^d$. -/
def IsMeasurementConsistent (ha : X → ιa → ℝ) (hd : X → ιd → ℝ)
    (za : ιa → ℝ) (zd : ιd → ℝ) : Prop :=
  ∃ x : X, ha x = za ∧ hd x = zd

lemma isMeasurementConsistent_def (ha : X → ιa → ℝ) (hd : X → ιd → ℝ)
    (za : ιa → ℝ) (zd : ιd → ℝ) :
    IsMeasurementConsistent ha hd za zd ↔ ∃ x : X, ha x = za ∧ hd x = zd :=
  Iff.rfl

@[simp, grind =]
lemma isMeasurementConsistent_iff (ha : X → ιa → ℝ) (hd : X → ιd → ℝ)
    (za : ιa → ℝ) (zd : ιd → ℝ) :
    IsMeasurementConsistent ha hd za zd ↔ ∃ x : X, ha x = za ∧ hd x = zd :=
  Iff.rfl

/-- Evaluating $h^d$ at any unobservable WLS solution `xEst` for realizable available
measurements $z^a \in \mathrm{range}(h^a)$ yields pseudo-measurements
$\tilde{z}^d = h^d(\tilde{x})$ that are jointly consistent with $h$ and achieve zero full WLS
objective at `xEst`. -/
theorem isMeasurementConsistent_of_unobservableWLS [Fintype ιa] [Fintype ιd]
    {ha : X → ιa → ℝ} (hd : X → ιd → ℝ) {wa : ιa → ℝ} {wd : ιd → ℝ}
    (hwa : ∀ i, 0 < wa i) (hwd : ∀ j, 0 ≤ wd j) {za : ιa → ℝ} (hza : za ∈ Set.range ha)
    {xEst : X} (hxEst : IsWLSMinimizer ha wa za xEst) :
    ha xEst = za ∧
      IsMeasurementConsistent ha hd za (hd xEst) ∧
      IsWLSMinimizer (fun x ↦ Sum.elim (ha x) (hd x)) (Sum.elim wa wd)
        (Sum.elim za (hd xEst)) xEst ∧
      wlsObjective (fun x ↦ Sum.elim (ha x) (hd x)) (Sum.elim wa wd)
        (Sum.elim za (hd xEst)) xEst = 0 := by
  have hax : ha xEst = za := (isWLSMinimizer_iff_eq_of_mem_range hwa hza).mp hxEst
  have hsum_eq : Sum.elim (ha xEst) (hd xEst) = Sum.elim za (hd xEst) := by
    rw [hax]
  have hsum_w : ∀ k : ιa ⊕ ιd, 0 ≤ Sum.elim wa wd k := fun k ↦ by
    cases k with
    | inl i => exact (hwa i).le
    | inr j => exact hwd j
  obtain ⟨hmin_full, hobj_full⟩ :=
    isWLSMinimizer_of_eq (h := fun x ↦ Sum.elim (ha x) (hd x)) hsum_w hsum_eq
  exact ⟨hax, ⟨xEst, hax, rfl⟩, hmin_full, hobj_full⟩

/-- For any linear real-time measurement map $x \mapsto A x$ from $\mathbb{R}^n$ to
$\mathbb{R}^{m_a}$ with $m_a < n$ and strictly positive weights, every realizable measurement
vector $z^a \in \mathrm{range}(A)$ admits at least two distinct zero-residual global WLS
minimizers. -/
theorem unobservableWLS_multiple_solutions_linear {n ma : ℕ} (hma : ma < n)
    (A : Matrix (Fin ma) (Fin n) ℝ) {wa : Fin ma → ℝ} (hwa : ∀ i, 0 < wa i)
    {za : Fin ma → ℝ} (hza : za ∈ Set.range A.mulVec) :
    ∃ x₁ x₂ : Fin n → ℝ, x₁ ≠ x₂ ∧
      IsWLSMinimizer A.mulVec wa za x₁ ∧
      IsWLSMinimizer A.mulVec wa za x₂ ∧
      wlsObjective A.mulVec wa za x₁ = 0 ∧
      wlsObjective A.mulVec wa za x₂ = 0 := by
  obtain ⟨x₁, hx₁⟩ := hza
  let L : (Fin n → ℝ) →ₗ[ℝ] (Fin ma → ℝ) := Matrix.mulVecLin A
  have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker L) := by
    have hrn := (LinearMap.ker L).finrank_quotient_add_finrank
    have hquot : Module.finrank ℝ ((Fin n → ℝ) ⧸ LinearMap.ker L) =
        Module.finrank ℝ (LinearMap.range L) :=
      L.quotKerEquivRange.finrank_eq
    have hrange_le : Module.finrank ℝ (LinearMap.range L) ≤ ma := by
      simpa [Module.finrank_fin_fun] using Submodule.finrank_le (LinearMap.range L)
    have hdom : Module.finrank ℝ (Fin n → ℝ) = n := Module.finrank_fin_fun ℝ
    omega
  have hker_ne_bot : LinearMap.ker L ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hker_pos
    exact Nat.lt_irrefl 0 hker_pos
  obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne_bot
  have hAv : A *ᵥ v = 0 := LinearMap.mem_ker.mp hv_mem
  let x₂ : Fin n → ℝ := x₁ + v
  have hx₁₂ : x₁ ≠ x₂ := by
    intro heq
    apply hv_ne
    have hsub : x₁ + v - x₁ = x₁ - x₁ := congrArg (fun u ↦ u - x₁) heq.symm
    simpa using hsub
  have hx₂_eq : A *ᵥ x₂ = za := by
    rw [Matrix.mulVec_add, hx₁, hAv, add_zero]
  obtain ⟨hmin₁, hobj₁⟩ := isWLSMinimizer_of_eq (h := A.mulVec) (fun i ↦ (hwa i).le) hx₁
  obtain ⟨hmin₂, hobj₂⟩ := isWLSMinimizer_of_eq (h := A.mulVec) (fun i ↦ (hwa i).le) hx₂_eq
  exact ⟨x₁, x₂, hx₁₂, hmin₁, hmin₂, hobj₁, hobj₂⟩

/-- Concrete nonlinear underdetermined counterexample ($m_a = 1 < n = 2$, unit positive weight):
for $h^a(x_0, x_1) = x_0^2 + x_1^2$ and $z^a = -1$, the WLS objective satisfies
$1 \le \text{wlsObjective}(x)$ for every $x \in \mathbb{R}^2$, showing that $m_a < n$ alone does
not guarantee optimal value $0$ when $z^a \notin \mathrm{range}(h^a)$. -/
theorem exists_underdetermined_strictly_positive_wls :
    ∃ (ha : (Fin 2 → ℝ) → Fin 1 → ℝ) (wa : Fin 1 → ℝ) (za : Fin 1 → ℝ),
      (∀ i, 0 < wa i) ∧
      (∀ x : Fin 2 → ℝ, 1 ≤ wlsObjective ha wa za x) ∧
      ¬ ∃ x : Fin 2 → ℝ, wlsObjective ha wa za x = 0 := by
  refine ⟨fun x _ ↦ x 0 ^ 2 + x 1 ^ 2, fun _ ↦ 1, fun _ ↦ -1, fun _ ↦ zero_lt_one, ?_, ?_⟩
  · intro x
    simp only [wlsObjective, Fin.sum_univ_one, one_mul]
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  · rintro ⟨x, hx⟩
    simp only [wlsObjective, Fin.sum_univ_one, one_mul] at hx
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]

/-- Concrete non-degenerate example comparing physics-agnostic linear pseudo-measurement prediction
against unobservable-WLS pseudo-measurements: for $h^a(x_0, x_1) = x_0$ and
$h^d(x_0, x_1) = x_0^2 + x_1^2$, a linear predictor $g(z^a) = z^a - 1$ produces physically
inconsistent pseudo-measurements at $z^a = 0$, whereas $h^d(\tilde{x})$ is consistent for every
unobservable WLS minimizer $\tilde{x}$. -/
theorem exists_physics_agnostic_inconsistent :
    ∃ (ha hd : (Fin 2 → ℝ) → Fin 1 → ℝ) (wa za : Fin 1 → ℝ)
      (gMap : (Fin 1 → ℝ) → (Fin 1 → ℝ)),
      (∀ i, 0 < wa i) ∧
      za ∈ Set.range ha ∧
      (∃ a b : ℝ, ∀ z : Fin 1 → ℝ, gMap z = fun _ ↦ a * z 0 + b) ∧
      ¬ IsMeasurementConsistent ha hd za (gMap za) ∧
      ∀ xEst : Fin 2 → ℝ, IsWLSMinimizer ha wa za xEst →
        IsMeasurementConsistent ha hd za (hd xEst) := by
  refine ⟨fun x _ ↦ x 0, fun x _ ↦ x 0 ^ 2 + x 1 ^ 2, fun _ ↦ 1, fun _ ↦ 0,
    fun z _ ↦ z 0 - 1, fun _ ↦ zero_lt_one, ⟨0, by ext; simp⟩,
    ⟨1, -1, fun z ↦ by ext; ring⟩, ?_, ?_⟩
  · rintro ⟨x, hx_a, hx_d⟩
    have hx0 : x 0 = 0 := congr_fun hx_a 0
    have hxd : x 0 ^ 2 + x 1 ^ 2 = -1 := by
      simpa using congr_fun hx_d 0
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  · intro xEst hxEst
    exact (isMeasurementConsistent_of_unobservableWLS
      (fun x : Fin 2 → ℝ ↦ fun _ : Fin 1 ↦ x 0 ^ 2 + x 1 ^ 2)
      (wd := fun _ : Fin 1 ↦ (1 : ℝ))
      (fun _ ↦ zero_lt_one) (fun _ ↦ zero_le_one) ⟨0, by ext; simp⟩ hxEst).2.1

end AvailableDelayedSplit

section LinearWLS

section GramDefs

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]

/-- Weighted Gram (gain) matrix $G = H^\top \mathrm{diag}(w) H$ of the linear measurement model
$h(x) = H x$. -/
def weightedGramMatrix (H : Matrix ι κ ℝ) (w : ι → ℝ) : Matrix κ κ ℝ :=
  Hᵀ * Matrix.diagonal w * H

lemma weightedGramMatrix_def (H : Matrix ι κ ℝ) (w : ι → ℝ) :
    weightedGramMatrix H w = Hᵀ * Matrix.diagonal w * H := rfl

/-- The weighted Gram matrix $H^\top \mathrm{diag}(w) H$ is always symmetric. -/
theorem weightedGramMatrix_isSymm (H : Matrix ι κ ℝ) (w : ι → ℝ) :
    (weightedGramMatrix H w).IsSymm := by
  rw [Matrix.IsSymm, weightedGramMatrix, transpose_mul, transpose_mul, transpose_transpose,
    diagonal_transpose, Matrix.mul_assoc]

/-- For nonnegative weights $w_i \ge 0$, the weighted Gram matrix $H^\top \mathrm{diag}(w) H$ is
positive semidefinite. -/
theorem weightedGramMatrix_posSemidef [Finite κ] (H : Matrix ι κ ℝ) {w : ι → ℝ}
    (hw : ∀ i, 0 ≤ w i) :
    (weightedGramMatrix H w).PosSemidef := by
  have hdiag : (Matrix.diagonal w).PosSemidef := Matrix.PosSemidef.diagonal hw
  simpa [weightedGramMatrix, conjTranspose_eq_transpose_of_trivial] using
    hdiag.conjTranspose_mul_mul_same H

end GramDefs

section NormalEquations

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]

/-- Bilinear identity $u^\top (H^\top \mathrm{diag}(w) H v) = \sum_i w_i (H u)_i (H v)_i$,
specializing at $u = v$ to the weighted squared residual norm of $H v$. -/
theorem dotProduct_weightedGramMatrix_mulVec (H : Matrix ι κ ℝ) (w : ι → ℝ)
    (u v : κ → ℝ) :
    u ⬝ᵥ (weightedGramMatrix H w *ᵥ v) = ∑ i : ι, w i * (H *ᵥ u) i * (H *ᵥ v) i := by
  rw [weightedGramMatrix, Matrix.mul_assoc, ← mulVec_mulVec, dotProduct_mulVec,
    vecMul_transpose, ← mulVec_mulVec, dotProduct]
  simp only [mulVec_diagonal]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Under strictly positive weights $w_i > 0$, the weighted Gram matrix
$H^\top \mathrm{diag}(w) H$ is positive definite if and only if $H$ has injective `mulVec`
(full column rank). -/
theorem posDef_weightedGramMatrix_iff_injective (H : Matrix ι κ ℝ) {w : ι → ℝ}
    (hw : ∀ i, 0 < w i) :
    (weightedGramMatrix H w).PosDef ↔ Function.Injective H.mulVec := by
  constructor
  · intro hpd u v huv
    by_contra hne
    have hsub : u - v ≠ 0 := sub_ne_zero.mpr hne
    have hpos : 0 < (u - v) ⬝ᵥ (weightedGramMatrix H w *ᵥ (u - v)) := by
      simpa using hpd.dotProduct_mulVec_pos hsub
    rw [dotProduct_weightedGramMatrix_mulVec, mulVec_sub, huv, sub_self] at hpos
    simp at hpos
  · intro hinj
    have hdiag : (Matrix.diagonal w).PosDef := Matrix.PosDef.diagonal hw
    simpa [weightedGramMatrix, conjTranspose_eq_transpose_of_trivial] using
      hdiag.conjTranspose_mul_mul_same hinj

/-- Under strictly positive weights $w_i > 0$, the weighted Gram matrix
$H^\top \mathrm{diag}(w) H$ is nonsingular ($\det G \ne 0$) if and only if $H$ has injective
`mulVec`. -/
theorem isUnit_det_weightedGramMatrix_iff_injective [DecidableEq κ] (H : Matrix ι κ ℝ)
    {w : ι → ℝ} (hw : ∀ i, 0 < w i) :
    IsUnit (weightedGramMatrix H w).det ↔ Function.Injective H.mulVec := by
  rw [← isUnit_iff_isUnit_det,
    ← (weightedGramMatrix_posSemidef H fun i ↦ (hw i).le).posDef_iff_isUnit,
    posDef_weightedGramMatrix_iff_injective H hw]

private lemma wlsObjective_mulVec_add (H : Matrix ι κ ℝ) (w : ι → ℝ) (z : ι → ℝ)
    (x d : κ → ℝ) :
    wlsObjective H.mulVec w z (x + d) =
      wlsObjective H.mulVec w z x -
        2 * (d ⬝ᵥ (Hᵀ *ᵥ (Matrix.diagonal w *ᵥ z) - weightedGramMatrix H w *ᵥ x)) +
        d ⬝ᵥ (weightedGramMatrix H w *ᵥ d) := by
  have hrhs : d ⬝ᵥ (Hᵀ *ᵥ (Matrix.diagonal w *ᵥ z) - weightedGramMatrix H w *ᵥ x) =
      ∑ i : ι, w i * (H *ᵥ d) i * (z i - (H *ᵥ x) i) := by
    rw [dotProduct_sub, dotProduct_weightedGramMatrix_mulVec, dotProduct_mulVec,
      vecMul_transpose, dotProduct, ← Finset.sum_sub_distrib]
    simp only [mulVec_diagonal]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hrhs, dotProduct_weightedGramMatrix_mulVec, wlsObjective_def, wlsObjective_def]
  simp only [mulVec_add, Pi.add_apply, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Normal-equation characterization of linear WLS minimizers: for nonnegative weights $w_i \ge 0$,
a state $x$ globally minimizes $\sum_i w_i (z_i - (H x)_i)^2$ if and only if
$(H^\top W H) x = H^\top W z$. -/
theorem isWLSMinimizer_mulVec_iff_normalEq (H : Matrix ι κ ℝ) {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (z : ι → ℝ) (x : κ → ℝ) :
    IsWLSMinimizer H.mulVec w z x ↔
      weightedGramMatrix H w *ᵥ x = Hᵀ *ᵥ (Matrix.diagonal w *ᵥ z) := by
  constructor
  · intro hmin
    rw [isWLSMinimizer_iff] at hmin
    set g := Hᵀ *ᵥ (Matrix.diagonal w *ᵥ z) - weightedGramMatrix H w *ᵥ x
    suffices hg : g = 0 by exact (sub_eq_zero.mp hg).symm
    by_contra hg_ne
    have hgg_pos : 0 < g ⬝ᵥ g := by
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hg_ne
      have hj_pos : 0 < g j * g j := mul_self_pos.mpr hj
      have hj_le : g j * g j ≤ ∑ k : κ, g k * g k :=
        Finset.single_le_sum (fun k _ ↦ mul_self_nonneg (g k)) (Finset.mem_univ j)
      simpa [dotProduct] using lt_of_lt_of_le hj_pos hj_le
    let q : ℝ := g ⬝ᵥ (weightedGramMatrix H w *ᵥ g)
    have hq_nonneg : 0 ≤ q := by
      change 0 ≤ g ⬝ᵥ (weightedGramMatrix H w *ᵥ g)
      rw [dotProduct_weightedGramMatrix_mulVec]
      exact Finset.sum_nonneg fun i _ ↦ by
        have hsq : 0 ≤ ((H *ᵥ g) i) ^ 2 := sq_nonneg _
        nlinarith [hw i]
    let t : ℝ := (g ⬝ᵥ g) / (q + 1)
    have ht_pos : 0 < t := div_pos hgg_pos (by linarith)
    have hstep := hmin (x + t • g)
    rw [wlsObjective_mulVec_add] at hstep
    have hlin : (t • g) ⬝ᵥ g = t * (g ⬝ᵥ g) := smul_dotProduct t g g
    have hquad : (t • g) ⬝ᵥ (weightedGramMatrix H w *ᵥ (t • g)) = t ^ 2 * q := by
      change (t • g) ⬝ᵥ (weightedGramMatrix H w *ᵥ (t • g)) =
        t ^ 2 * (g ⬝ᵥ (weightedGramMatrix H w *ᵥ g))
      rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      ring
    rw [hlin, hquad] at hstep
    have hstrict : -2 * (t * (g ⬝ᵥ g)) + t ^ 2 * q < 0 := by
      have hqt : t * q < g ⬝ᵥ g := by
        dsimp [t]
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
        nlinarith
      nlinarith
    linarith
  · intro hnorm
    rw [isWLSMinimizer_iff]
    intro y
    have hy : y = x + (y - x) := (add_sub_cancel x y).symm
    rw [hy, wlsObjective_mulVec_add, hnorm, sub_self, dotProduct_zero, mul_zero, sub_zero]
    have hquad_nonneg : 0 ≤ (y - x) ⬝ᵥ (weightedGramMatrix H w *ᵥ (y - x)) := by
      rw [dotProduct_weightedGramMatrix_mulVec]
      exact Finset.sum_nonneg fun i _ ↦ by
        have hsq : 0 ≤ ((H *ᵥ (y - x)) i) ^ 2 := sq_nonneg _
        nlinarith [hw i]
    linarith

/-- Closed-form weighted linear least squares estimator
$\hat{x} = (H^\top \mathrm{diag}(w) H)^{-1} H^\top \mathrm{diag}(w) z$. -/
noncomputable def linearWLSEstimate [DecidableEq κ] (H : Matrix ι κ ℝ) (w : ι → ℝ)
    (z : ι → ℝ) : κ → ℝ :=
  (weightedGramMatrix H w)⁻¹ *ᵥ (Hᵀ *ᵥ (Matrix.diagonal w *ᵥ z))

lemma linearWLSEstimate_def [DecidableEq κ] (H : Matrix ι κ ℝ) (w : ι → ℝ) (z : ι → ℝ) :
    linearWLSEstimate H w z =
      (weightedGramMatrix H w)⁻¹ *ᵥ (Hᵀ *ᵥ (Matrix.diagonal w *ᵥ z)) := rfl

/-- When weights are strictly positive and $H$ has full column rank (`Injective H.mulVec`),
`linearWLSEstimate H w z` is the unique global minimizer of the linear WLS problem. -/
theorem isWLSMinimizer_mulVec_iff_eq_linearWLSEstimate [DecidableEq κ] {H : Matrix ι κ ℝ}
    {w : ι → ℝ} (hw : ∀ i, 0 < w i) (hinj : Function.Injective H.mulVec)
    (z : ι → ℝ) (x : κ → ℝ) :
    IsWLSMinimizer H.mulVec w z x ↔ x = linearWLSEstimate H w z := by
  rw [isWLSMinimizer_mulVec_iff_normalEq H (fun i ↦ (hw i).le) z x]
  have hunit : IsUnit (weightedGramMatrix H w).det :=
    (isUnit_det_weightedGramMatrix_iff_injective H hw).mpr hinj
  constructor
  · intro hnorm
    rw [linearWLSEstimate, ← hnorm, mulVec_mulVec, nonsing_inv_mul _ hunit, one_mulVec]
  · rintro rfl
    rw [linearWLSEstimate, mulVec_mulVec, mul_nonsing_inv _ hunit, one_mulVec]

end NormalEquations

section DimensionObstruction

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- When fewer scalar measurements are available than state variables ($|\iota| < |\kappa|$), no
linear measurement matrix $H : \text{Matrix } \iota\ \kappa\ \mathbb{R}$ can have injective
`mulVec` (real-time linear unobservability). -/
theorem not_injective_mulVec_of_lt (hlt : Fintype.card ι < Fintype.card κ)
    (H : Matrix ι κ ℝ) :
    ¬ Function.Injective H.mulVec := by
  intro hinj
  let L : (κ → ℝ) →ₗ[ℝ] (ι → ℝ) := Matrix.mulVecLin H
  have hLinj : Function.Injective L := hinj
  have hrange : Module.finrank ℝ (LinearMap.range L) = Fintype.card κ := by
    rw [LinearMap.finrank_range_of_inj hLinj, Module.finrank_fintype_fun_eq_card]
  have hle : Module.finrank ℝ (LinearMap.range L) ≤ Fintype.card ι := by
    simpa [Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le (LinearMap.range L)
  omega

/-- When $|\iota| < |\kappa|$ and weights are strictly positive, the weighted Gram matrix
$H^\top \mathrm{diag}(w) H$ is singular. -/
theorem not_isUnit_det_weightedGramMatrix_of_lt [DecidableEq ι] [DecidableEq κ]
    (hlt : Fintype.card ι < Fintype.card κ) (H : Matrix ι κ ℝ) {w : ι → ℝ} (hw : ∀ i, 0 < w i) :
    ¬ IsUnit (weightedGramMatrix H w).det := by
  rw [isUnit_det_weightedGramMatrix_iff_injective H hw]
  exact not_injective_mulVec_of_lt hlt H

end DimensionObstruction

end LinearWLS

end Papers.arxiv_2307_16822
