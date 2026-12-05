module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Banert, Manu Upadhyaya, Pontus
   Giselsson, "The Chambolle--Pock method converges weakly with $\theta>1/2$ and
   $\tau\sigma\|L\|^2<4/(1+2\theta)$", arXiv:2309.03998, https://arxiv.org/abs/2309.03998, DOI:
   https://doi.org/10.1007/s11590-025-02250-0. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Variational.MoreauDecomposition
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Chambolle–Pock Primal–Dual Method: Problem Setup, Iteration, and Gap Identities

This module formalizes the standing primal–dual composite convex optimization setup, Karush–Kuhn–
Tucker (KKT) optimality conditions, Lagrangian and primal–dual gap functions, the extrapolated
Chambolle–Pock iteration, and the basic gap and subdifferential interpolation inequalities from
Banert, Upadhyaya, and Giselsson (`arXiv:2309.03998`).

## Main declarations

* `Papers.«arxiv-2309.03998».IsKKTPoint`: KKT saddle-point condition `-L^* y_* ∈ ∂f(x_*)` and
  `L x_* ∈ ∂g^*(y_*)`.
* `Papers.«arxiv-2309.03998».IsChambollePockProblem`: standing problem hypotheses (proper, convex,
  lower semicontinuous `f` and `g`, nonzero bounded linear `L`, and existence of a KKT point).
* `Papers.«arxiv-2309.03998».lagrangian` and `Papers.«arxiv-2309.03998».primalDualGap`: the
  primal–dual Lagrangian `ℒ(x, y)` and primal–dual gap `𝒟_{x_*, y_*}(x, y)`.
* `Papers.«arxiv-2309.03998».chambollePockStep` and `Papers.«arxiv-2309.03998».chambollePockIter`:
  the three-parameter extrapolated Chambolle–Pock step and iterate sequence.
* `Papers.«arxiv-2309.03998».primalGapSeq`, `Papers.«arxiv-2309.03998».dualGapSeq`, and
  `Papers.«arxiv-2309.03998».lyapunovEnergy`: the iterate primal/dual gap sequences `F_k`, `G_k`
  and the Lyapunov functional `V_k`.
* `Papers.«arxiv-2309.03998».primalGapSeq_nonneg`, `Papers.«arxiv-2309.03998».dualGapSeq_nonneg`,
  `Papers.«arxiv-2309.03998».primalGapSeq_add_dualGapSeq_eq_primalDualGap`, and
  `Papers.«arxiv-2309.03998».dualGapSeq_le_of_chambollePockIter` (with the three `F`-interpolation
  bounds): nonnegativity, finiteness, gap identity, and subdifferential interpolation bounds.

## Source correspondence

Read against `main.tex` (`arXiv:2309.03998`):

* `\label{eq:kkt}` (lines 83–88): `Papers.«arxiv-2309.03998».IsKKTPoint`.
* `\label{eq:CP-iteration}` (lines 90–95): `Papers.«arxiv-2309.03998».chambollePockStep`,
  `Papers.«arxiv-2309.03998».chambollePockIter`.
* `\label{eq:prox-subdifferential}`, `\label{eq:f_of_prox_finite}` (lines 125–131):
  `Papers.«arxiv-2309.03998».proximalMap_eq_iff_mem_subdifferential`,
  `Papers.«arxiv-2309.03998».apply_proximalMap_ne_top_real`.
* `\label{ass:prob}` (lines 137–146): `Papers.«arxiv-2309.03998».IsChambollePockProblem`.
* `\label{eq:pd_gap_fcn}` (lines 148–156): `Papers.«arxiv-2309.03998».lagrangian`,
  `Papers.«arxiv-2309.03998».primalDualGap`, `Papers.«arxiv-2309.03998».primalDualGap_nonneg`.
* `\label{def:FkGk}` (lines 179–189): `Papers.«arxiv-2309.03998».primalGapSeq`,
  `Papers.«arxiv-2309.03998».dualGapSeq`.
* `\label{lem:FkGk_properties}` (lines 193–200): `Papers.«arxiv-2309.03998».primalGapSeq_nonneg`,
  `Papers.«arxiv-2309.03998».dualGapSeq_nonneg`,
  `Papers.«arxiv-2309.03998».primalGapSeq_add_dualGapSeq_eq_primalDualGap`.
* `\label{eq:CP-inclusion:f}`, `\label{eq:CP-inclusion:g}` (lines 225–228):
  `Papers.«arxiv-2309.03998».chambollePockIter_primal_mem_subdifferential`,
  `Papers.«arxiv-2309.03998».chambollePockIter_dual_mem_subdifferential`.
* `\label{lem:interpolations}` (lines 230–238):
  `Papers.«arxiv-2309.03998».dualGapSeq_le_of_chambollePockIter`,
  `Papers.«arxiv-2309.03998».primalGapSeq_succ_le_of_chambollePockIter`,
  `Papers.«arxiv-2309.03998».primalGapSeq_succ_sub_le_of_chambollePockIter`,
  `Papers.«arxiv-2309.03998».primalGapSeq_sub_succ_le_of_chambollePockIter`.
* `\label{lem:lyapunov-inequality}` (lines 285–291): `Papers.«arxiv-2309.03998».lyapunovEnergy`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2309_03998

section ProblemDefinitions

variable {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]

/-- Karush–Kuhn–Tucker (KKT) optimality condition for the primal–dual saddle-point problem
`min_x max_y f(x) + ⟪L x, y⟫ - g^*(y)`: `-L^* y_* ∈ ∂f(x_*)` and `L x_* ∈ ∂g^*(y_*)`. -/
def IsKKTPoint (f : H → EReal) (g : G → EReal) (L : H →L[ℝ] G)
    (xStar : H) (yStar : G) : Prop :=
  -L.adjoint yStar ∈ TauCeti.subdifferential (innerₗ H) f xStar ∧
    L xStar ∈ TauCeti.subdifferential (innerₗ G) (TauCeti.fenchelConjugate (innerₗ G) g) yStar

/-- Defining formula for `IsKKTPoint`. -/
theorem isKKTPoint_def (f : H → EReal) (g : G → EReal) (L : H →L[ℝ] G)
    (xStar : H) (yStar : G) :
    IsKKTPoint f g L xStar yStar ↔
      -L.adjoint yStar ∈ TauCeti.subdifferential (innerₗ H) f xStar ∧
        L xStar ∈
          TauCeti.subdifferential (innerₗ G) (TauCeti.fenchelConjugate (innerₗ G) g) yStar :=
  Iff.rfl

/-- `simp`-normal unfolding of `IsKKTPoint`. -/
@[simp, grind =]
theorem isKKTPoint_iff {f : H → EReal} {g : G → EReal} {L : H →L[ℝ] G}
    {xStar : H} {yStar : G} :
    IsKKTPoint f g L xStar yStar ↔
      -L.adjoint yStar ∈ TauCeti.subdifferential (innerₗ H) f xStar ∧
        L xStar ∈
          TauCeti.subdifferential (innerₗ G) (TauCeti.fenchelConjugate (innerₗ G) g) yStar :=
  Iff.rfl

/-- Standing problem hypotheses for the Chambolle–Pock method: `f` and `g` are proper, convex, and
lower semicontinuous, `L` is a nonzero bounded linear operator, and the KKT set is nonempty. -/
def IsChambollePockProblem (f : H → EReal) (g : G → EReal) (L : H →L[ℝ] G) : Prop :=
  TauCeti.IsProper f ∧ Convex ℝ {p : H × ℝ | f p.1 ≤ p.2} ∧ LowerSemicontinuous f ∧
    TauCeti.IsProper g ∧ Convex ℝ {p : G × ℝ | g p.1 ≤ p.2} ∧ LowerSemicontinuous g ∧
    L ≠ 0 ∧ ∃ xStar yStar, IsKKTPoint f g L xStar yStar

/-- Defining formula for `IsChambollePockProblem`. -/
theorem isChambollePockProblem_def (f : H → EReal) (g : G → EReal) (L : H →L[ℝ] G) :
    IsChambollePockProblem f g L ↔
      TauCeti.IsProper f ∧ Convex ℝ {p : H × ℝ | f p.1 ≤ p.2} ∧ LowerSemicontinuous f ∧
        TauCeti.IsProper g ∧ Convex ℝ {p : G × ℝ | g p.1 ≤ p.2} ∧ LowerSemicontinuous g ∧
        L ≠ 0 ∧ ∃ xStar yStar, IsKKTPoint f g L xStar yStar :=
  Iff.rfl

/-- `simp`-normal unfolding of `IsChambollePockProblem`. -/
@[simp, grind =]
theorem isChambollePockProblem_iff {f : H → EReal} {g : G → EReal} {L : H →L[ℝ] G} :
    IsChambollePockProblem f g L ↔
      TauCeti.IsProper f ∧ Convex ℝ {p : H × ℝ | f p.1 ≤ p.2} ∧ LowerSemicontinuous f ∧
        TauCeti.IsProper g ∧ Convex ℝ {p : G × ℝ | g p.1 ≤ p.2} ∧ LowerSemicontinuous g ∧
        L ≠ 0 ∧ ∃ xStar yStar, IsKKTPoint f g L xStar yStar :=
  Iff.rfl

/-- Primal–dual Lagrangian `ℒ(x, y) = f(x) + ⟪y, L x⟫ - g^*(y)`. -/
def lagrangian (f : H → EReal) (g : G → EReal) (L : H →L[ℝ] G) (x : H) (y : G) : EReal :=
  f x + (inner ℝ y (L x) : EReal) - TauCeti.fenchelConjugate (innerₗ G) g y

omit [CompleteSpace H] [CompleteSpace G] in
/-- Defining formula for `lagrangian`. -/
theorem lagrangian_def (f : H → EReal) (g : G → EReal) (L : H →L[ℝ] G) (x : H) (y : G) :
    lagrangian f g L x y =
      f x + (inner ℝ y (L x) : EReal) - TauCeti.fenchelConjugate (innerₗ G) g y :=
  rfl

/-- Primal–dual gap function `𝒟_{x_*, y_*}(x, y) = ℒ(x, y_*) - ℒ(x_*, y)` relative to `(x_*, y_*)`.
-/
def primalDualGap (f : H → EReal) (g : G → EReal) (L : H →L[ℝ] G)
    (xStar : H) (yStar : G) (x : H) (y : G) : EReal :=
  lagrangian f g L x yStar - lagrangian f g L xStar y

omit [CompleteSpace H] [CompleteSpace G] in
/-- Defining formula for `primalDualGap`. -/
theorem primalDualGap_def (f : H → EReal) (g : G → EReal) (L : H →L[ℝ] G)
    (xStar : H) (yStar : G) (x : H) (y : G) :
    primalDualGap f g L xStar yStar x y = lagrangian f g L x yStar - lagrangian f g L xStar y :=
  rfl

/-- Single extrapolated Chambolle–Pock iteration step with primal step `τ`, dual step `σ`, and
extrapolation parameter `θ`. -/
def chambollePockStep (f : H → EReal) (g : G → EReal) (L : H →L[ℝ] G)
    (τ σ θ : ℝ) (p : H × G) : H × G :=
  let xNext := TauCeti.proximalMap f (Real.toNNReal τ) (p.1 - τ • L.adjoint p.2)
  let xBar := xNext + θ • (xNext - p.1)
  (xNext,
    TauCeti.proximalMap (TauCeti.fenchelConjugate (innerₗ G) g) (Real.toNNReal σ)
      (p.2 + σ • L xBar))

/-- Defining formula for `chambollePockStep`. -/
theorem chambollePockStep_def (f : H → EReal) (g : G → EReal) (L : H →L[ℝ] G)
    (τ σ θ : ℝ) (p : H × G) :
    chambollePockStep f g L τ σ θ p =
      (TauCeti.proximalMap f (Real.toNNReal τ) (p.1 - τ • L.adjoint p.2),
        TauCeti.proximalMap (TauCeti.fenchelConjugate (innerₗ G) g) (Real.toNNReal σ)
          (p.2 + σ • L (TauCeti.proximalMap f (Real.toNNReal τ) (p.1 - τ • L.adjoint p.2) +
            θ • (TauCeti.proximalMap f (Real.toNNReal τ) (p.1 - τ • L.adjoint p.2) - p.1)))) :=
  rfl

/-- Primal component of a single Chambolle–Pock step. -/
@[simp, grind =]
theorem chambollePockStep_fst (f : H → EReal) (g : G → EReal) (L : H →L[ℝ] G)
    (τ σ θ : ℝ) (p : H × G) :
    (chambollePockStep f g L τ σ θ p).1 =
      TauCeti.proximalMap f (Real.toNNReal τ) (p.1 - τ • L.adjoint p.2) :=
  rfl

/-- Dual component of a single Chambolle–Pock step expressed via the updated primal iterate. -/
theorem chambollePockStep_snd (f : H → EReal) (g : G → EReal) (L : H →L[ℝ] G)
    (τ σ θ : ℝ) (p : H × G) :
    (chambollePockStep f g L τ σ θ p).2 =
      TauCeti.proximalMap (TauCeti.fenchelConjugate (innerₗ G) g) (Real.toNNReal σ)
        (p.2 + σ • L ((chambollePockStep f g L τ σ θ p).1 +
          θ • ((chambollePockStep f g L τ σ θ p).1 - p.1))) :=
  rfl

/-- Sequence of iterates `(x_k, y_k)_{k=0}^∞` generated by the Chambolle–Pock method from
`(x₀, y₀)`. -/
def chambollePockIter (f : H → EReal) (g : G → EReal) (L : H →L[ℝ] G)
    (τ σ θ : ℝ) (x₀ : H) (y₀ : G) : ℕ → H × G
  | 0 => (x₀, y₀)
  | k + 1 => chambollePockStep f g L τ σ θ (chambollePockIter f g L τ σ θ x₀ y₀ k)

/-- Initial iterate of `chambollePockIter`. -/
@[simp, grind =]
theorem chambollePockIter_zero (f : H → EReal) (g : G → EReal) (L : H →L[ℝ] G)
    (τ σ θ : ℝ) (x₀ : H) (y₀ : G) :
    chambollePockIter f g L τ σ θ x₀ y₀ 0 = (x₀, y₀) :=
  rfl

/-- Recursive step of `chambollePockIter`. -/
@[simp, grind =]
theorem chambollePockIter_succ (f : H → EReal) (g : G → EReal) (L : H →L[ℝ] G)
    (τ σ θ : ℝ) (x₀ : H) (y₀ : G) (k : ℕ) :
    chambollePockIter f g L τ σ θ x₀ y₀ (k + 1) =
      chambollePockStep f g L τ σ θ (chambollePockIter f g L τ σ θ x₀ y₀ k) :=
  rfl

omit [CompleteSpace H] [CompleteSpace G] in
/-- Ergodic primal average `x̄_K = (∑_{k=1}^K x_k) / K`. -/
def ergodicPrimal (x : ℕ → H) (K : ℕ) : H :=
  (K : ℝ)⁻¹ • ∑ k ∈ Finset.Icc 1 K, x k

omit [CompleteSpace H] [CompleteSpace G] in
/-- Ergodic dual average `ȳ_K = (∑_{k=1}^K y_k) / K`. -/
def ergodicDual (y : ℕ → G) (K : ℕ) : G :=
  (K : ℝ)⁻¹ • ∑ k ∈ Finset.Icc 1 K, y k

omit [CompleteSpace H] [CompleteSpace G] in
/-- Rewrite `ergodicPrimal` as an average over `k ∈ Finset.range K` of `x (k + 1)`. -/
theorem ergodicPrimal_eq_sum_range (x : ℕ → H) (K : ℕ) :
    ergodicPrimal x K = (K : ℝ)⁻¹ • ∑ k ∈ Finset.range K, x (k + 1) := by
  unfold ergodicPrimal
  congr 1
  refine Finset.sum_nbij' (fun k ↦ k - 1) (fun k ↦ k + 1) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_Icc] at hk
    rw [Finset.mem_range]
    omega
  · intro k hk
    rw [Finset.mem_range] at hk
    rw [Finset.mem_Icc]
    omega
  · intro k hk
    rw [Finset.mem_Icc] at hk
    omega
  · intro k _
    omega
  · intro k hk
    rw [Finset.mem_Icc] at hk
    congr 1
    omega

omit [CompleteSpace H] [CompleteSpace G] in
/-- Rewrite `ergodicDual` as an average over `k ∈ Finset.range K` of `y (k + 1)`. -/
theorem ergodicDual_eq_sum_range (y : ℕ → G) (K : ℕ) :
    ergodicDual y K = (K : ℝ)⁻¹ • ∑ k ∈ Finset.range K, y (k + 1) := by
  unfold ergodicDual
  congr 1
  refine Finset.sum_nbij' (fun k ↦ k - 1) (fun k ↦ k + 1) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_Icc] at hk
    rw [Finset.mem_range]
    omega
  · intro k hk
    rw [Finset.mem_range] at hk
    rw [Finset.mem_Icc]
    omega
  · intro k hk
    rw [Finset.mem_Icc] at hk
    omega
  · intro k _
    omega
  · intro k hk
    rw [Finset.mem_Icc] at hk
    congr 1
    omega

/-- Primal gap sequence `F_k = f(x_{k+1}) - f(x_*) + ⟪L^* y_*, x_{k+1} - x_*⟫`. -/
def primalGapSeq (f : H → EReal) (L : H →L[ℝ] G) (xStar : H) (yStar : G)
    (x : ℕ → H) (k : ℕ) : ℝ :=
  (f (x (k + 1))).toReal - (f xStar).toReal + inner ℝ (L.adjoint yStar) (x (k + 1) - xStar)

/-- Defining formula for `primalGapSeq`. -/
theorem primalGapSeq_def (f : H → EReal) (L : H →L[ℝ] G) (xStar : H) (yStar : G)
    (x : ℕ → H) (k : ℕ) :
    primalGapSeq f L xStar yStar x k =
      (f (x (k + 1))).toReal - (f xStar).toReal + inner ℝ (L.adjoint yStar) (x (k + 1) - xStar) :=
  rfl

omit [CompleteSpace H] [CompleteSpace G] in
/-- Dual gap sequence `G_k = g^*(y_{k+1}) - g^*(y_*) - ⟪L x_*, y_{k+1} - y_*⟫`. -/
def dualGapSeq (g : G → EReal) (L : H →L[ℝ] G) (xStar : H) (yStar : G)
    (y : ℕ → G) (k : ℕ) : ℝ :=
  (TauCeti.fenchelConjugate (innerₗ G) g (y (k + 1))).toReal -
    (TauCeti.fenchelConjugate (innerₗ G) g yStar).toReal -
    inner ℝ (L xStar) (y (k + 1) - yStar)

omit [CompleteSpace H] [CompleteSpace G] in
/-- Defining formula for `dualGapSeq`. -/
theorem dualGapSeq_def (g : G → EReal) (L : H →L[ℝ] G) (xStar : H) (yStar : G)
    (y : ℕ → G) (k : ℕ) :
    dualGapSeq g L xStar yStar y k =
      (TauCeti.fenchelConjugate (innerₗ G) g (y (k + 1))).toReal -
        (TauCeti.fenchelConjugate (innerₗ G) g yStar).toReal -
        inner ℝ (L xStar) (y (k + 1) - yStar) :=
  rfl

/-- Lyapunov functional `V_k` associated with the extrapolated Chambolle–Pock iteration. -/
def lyapunovEnergy (f : H → EReal) (L : H →L[ℝ] G) (τ σ θ : ℝ)
    (xStar : H) (yStar : G) (x : ℕ → H) (y : ℕ → G) (k : ℕ) : ℝ :=
  θ * primalGapSeq f L xStar yStar x k +
    (1 / (2 * τ)) * ‖x (k + 1) - xStar‖ ^ 2 +
    (1 / (2 * σ)) * ‖y k - yStar + (σ * θ) • (L (x (k + 1)) - L (x k))‖ ^ 2 +
    (θ / (2 * τ)) * ‖x (k + 1) - x k‖ ^ 2 -
    (σ * (4 * θ ^ 2 + 1) / 16) * ‖L (x (k + 1)) - L (x k)‖ ^ 2

/-- Defining formula for `lyapunovEnergy`. -/
theorem lyapunovEnergy_def (f : H → EReal) (L : H →L[ℝ] G) (τ σ θ : ℝ)
    (xStar : H) (yStar : G) (x : ℕ → H) (y : ℕ → G) (k : ℕ) :
    lyapunovEnergy f L τ σ θ xStar yStar x y k =
      θ * primalGapSeq f L xStar yStar x k +
        (1 / (2 * τ)) * ‖x (k + 1) - xStar‖ ^ 2 +
        (1 / (2 * σ)) * ‖y k - yStar + (σ * θ) • (L (x (k + 1)) - L (x k))‖ ^ 2 +
        (θ / (2 * τ)) * ‖x (k + 1) - x k‖ ^ 2 -
        (σ * (4 * θ ^ 2 + 1) / 16) * ‖L (x (k + 1)) - L (x k)‖ ^ 2 :=
  rfl

end ProblemDefinitions

section ProxAndGapLemmas

variable {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]

omit [CompleteSpace G] in
/-- Subdifferential characterization of `TauCeti.proximalMap` for a real step size `τ > 0`:
`p = prox_{τ φ}(x) ↔ τ⁻¹ • (x - p) ∈ ∂φ(p)`. -/
theorem proximalMap_eq_iff_mem_subdifferential {φ : H → EReal} (hφ : TauCeti.IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ)
    {τ : ℝ} (hτ : 0 < τ) {x p : H} :
    p = TauCeti.proximalMap φ (Real.toNNReal τ) x ↔
      (τ⁻¹ • (x - p)) ∈ TauCeti.subdifferential (innerₗ H) φ p := by
  have hτ_nn : 0 < Real.toNNReal τ := Real.toNNReal_pos.2 hτ
  rw [TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent hφ hconv hlsc hτ_nn,
    TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential hφ hconv hτ_nn,
    Real.coe_toNNReal τ hτ.le]

omit [CompleteSpace G] in
/-- Finiteness of `φ(prox_{τ φ}(x))` for proper convex lower semicontinuous `φ` and `τ > 0`. -/
theorem apply_proximalMap_ne_top_real {φ : H → EReal} (hφ : TauCeti.IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ)
    {τ : ℝ} (hτ : 0 < τ) (x : H) :
    φ (TauCeti.proximalMap φ (Real.toNNReal τ) x) ≠ ⊤ :=
  TauCeti.apply_proximalMap_ne_top hφ hconv hlsc (Real.toNNReal_pos.2 hτ) x

/-- Primal subdifferential inclusion at iteration `k` of `chambollePockIter`:
`τ⁻¹ • (x_k - x_{k+1}) - L^* y_k ∈ ∂f(x_{k+1})`. -/
theorem chambollePockIter_primal_mem_subdifferential {f : H → EReal} {g : G → EReal}
    {L : H →L[ℝ] G} (hf : TauCeti.IsProper f) (hf_conv : Convex ℝ {p : H × ℝ | f p.1 ≤ p.2})
    (hf_lsc : LowerSemicontinuous f) {τ σ θ : ℝ} (hτ : 0 < τ) (x₀ : H) (y₀ : G) (k : ℕ) :
    let x := fun n ↦ (chambollePockIter f g L τ σ θ x₀ y₀ n).1
    let y := fun n ↦ (chambollePockIter f g L τ σ θ x₀ y₀ n).2
    (τ⁻¹ • (x k - x (k + 1)) - L.adjoint (y k)) ∈
      TauCeti.subdifferential (innerₗ H) f (x (k + 1)) := by
  dsimp only
  have hx_eq : (chambollePockIter f g L τ σ θ x₀ y₀ (k + 1)).1 =
      TauCeti.proximalMap f (Real.toNNReal τ)
        ((chambollePockIter f g L τ σ θ x₀ y₀ k).1 -
          τ • L.adjoint (chambollePockIter f g L τ σ θ x₀ y₀ k).2) := by
    rw [chambollePockIter_succ, chambollePockStep_fst]
  have hsub := (proximalMap_eq_iff_mem_subdifferential hf hf_conv hf_lsc hτ).1 hx_eq
  have h1 : τ⁻¹ •
      ((chambollePockIter f g L τ σ θ x₀ y₀ k).1 -
        τ • L.adjoint (chambollePockIter f g L τ σ θ x₀ y₀ k).2 -
        (chambollePockIter f g L τ σ θ x₀ y₀ (k + 1)).1) =
      τ⁻¹ • ((chambollePockIter f g L τ σ θ x₀ y₀ k).1 -
        (chambollePockIter f g L τ σ θ x₀ y₀ (k + 1)).1) -
        L.adjoint (chambollePockIter f g L τ σ θ x₀ y₀ k).2 := by
    rw [sub_right_comm, smul_sub, smul_smul, inv_mul_cancel₀ hτ.ne', one_smul]
  exact h1 ▸ hsub

/-- Dual subdifferential inclusion at iteration `k` of `chambollePockIter`:
`σ⁻¹ • (y_k - y_{k+1}) + L(x_{k+1} + θ • (x_{k+1} - x_k)) ∈ ∂g^*(y_{k+1})`. -/
theorem chambollePockIter_dual_mem_subdifferential {f : H → EReal} {g : G → EReal}
    {L : H →L[ℝ] G} (hg : TauCeti.IsProper g) (hg_conv : Convex ℝ {p : G × ℝ | g p.1 ≤ p.2})
    (hg_lsc : LowerSemicontinuous g) {τ σ θ : ℝ} (hσ : 0 < σ) (x₀ : H) (y₀ : G) (k : ℕ) :
    let x := fun n ↦ (chambollePockIter f g L τ σ θ x₀ y₀ n).1
    let y := fun n ↦ (chambollePockIter f g L τ σ θ x₀ y₀ n).2
    (σ⁻¹ • (y k - y (k + 1)) + L (x (k + 1) + θ • (x (k + 1) - x k))) ∈
      TauCeti.subdifferential (innerₗ G) (TauCeti.fenchelConjugate (innerₗ G) g) (y (k + 1)) := by
  dsimp only
  have hgstar_prop := TauCeti.isProper_fenchelConjugate_innerₗ hg hg_conv hg_lsc
  have hgstar_conv := TauCeti.convex_epigraph_fenchelConjugate (innerₗ G) g
  have hgstar_lsc := TauCeti.lowerSemicontinuous_fenchelConjugate_innerₗ g
  have hy_eq : (chambollePockIter f g L τ σ θ x₀ y₀ (k + 1)).2 =
      TauCeti.proximalMap (TauCeti.fenchelConjugate (innerₗ G) g) (Real.toNNReal σ)
        ((chambollePockIter f g L τ σ θ x₀ y₀ k).2 +
          σ • L ((chambollePockIter f g L τ σ θ x₀ y₀ (k + 1)).1 +
            θ • ((chambollePockIter f g L τ σ θ x₀ y₀ (k + 1)).1 -
              (chambollePockIter f g L τ σ θ x₀ y₀ k).1))) := by
    rw [chambollePockIter_succ, chambollePockStep_snd]
  have hsub :=
    (proximalMap_eq_iff_mem_subdifferential hgstar_prop hgstar_conv hgstar_lsc hσ).1 hy_eq
  convert hsub using 1
  rw [add_sub_right_comm, smul_add, smul_smul, inv_mul_cancel₀ hσ.ne', one_smul]

/-- Nonnegativity of `primalGapSeq` (`F_k ≥ 0`) along Chambolle–Pock iterates. -/
theorem primalGapSeq_nonneg {f : H → EReal} {g : G → EReal} {L : H →L[ℝ] G}
    (hf : TauCeti.IsProper f) (hf_conv : Convex ℝ {p : H × ℝ | f p.1 ≤ p.2})
    (hf_lsc : LowerSemicontinuous f) {xStar : H} {yStar : G}
    (hkkt : IsKKTPoint f g L xStar yStar) {τ σ θ : ℝ} (hτ : 0 < τ) (x₀ : H) (y₀ : G) (k : ℕ) :
    0 ≤ primalGapSeq f L xStar yStar (fun n ↦ (chambollePockIter f g L τ σ θ x₀ y₀ n).1) k := by
  have hfin : f (chambollePockIter f g L τ σ θ x₀ y₀ (k + 1)).1 ≠ ⊤ := by
    rw [chambollePockIter_succ, chambollePockStep_fst]
    exact apply_proximalMap_ne_top_real hf hf_conv hf_lsc hτ _
  have hsub := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H) hkkt.1 hfin
  rw [innerₗ_apply_apply, real_inner_comm, inner_neg_left] at hsub
  rw [primalGapSeq_def]
  linarith

/-- Nonnegativity of `dualGapSeq` (`G_k ≥ 0`) along Chambolle–Pock iterates. -/
theorem dualGapSeq_nonneg {f : H → EReal} {g : G → EReal} {L : H →L[ℝ] G}
    (hg : TauCeti.IsProper g) (hg_conv : Convex ℝ {p : G × ℝ | g p.1 ≤ p.2})
    (hg_lsc : LowerSemicontinuous g) {xStar : H} {yStar : G}
    (hkkt : IsKKTPoint f g L xStar yStar) {τ σ θ : ℝ} (hσ : 0 < σ) (x₀ : H) (y₀ : G) (k : ℕ) :
    0 ≤ dualGapSeq g L xStar yStar (fun n ↦ (chambollePockIter f g L τ σ θ x₀ y₀ n).2) k := by
  have hgstar_prop := TauCeti.isProper_fenchelConjugate_innerₗ hg hg_conv hg_lsc
  have hgstar_conv := TauCeti.convex_epigraph_fenchelConjugate (innerₗ G) g
  have hgstar_lsc := TauCeti.lowerSemicontinuous_fenchelConjugate_innerₗ g
  have hfin : TauCeti.fenchelConjugate (innerₗ G) g
      (chambollePockIter f g L τ σ θ x₀ y₀ (k + 1)).2 ≠ ⊤ := by
    rw [chambollePockIter_succ, chambollePockStep_snd]
    exact apply_proximalMap_ne_top_real hgstar_prop hgstar_conv hgstar_lsc hσ _
  have hsub := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ G) hkkt.2 hfin
  rw [innerₗ_apply_apply, real_inner_comm] at hsub
  rw [dualGapSeq_def]
  linarith

/-- Finite primal–dual gap identity: for any `(x, y)` with `f(x) ≠ ⊤` and `g^*(y) ≠ ⊤` and any KKT
point `(x_*, y_*)`, `𝒟_{x_*, y_*}(x, y)` equals the finite real sum
`(f(x).toReal - f(x_*).toReal + ⟪L^* y_*, x - x_*⟫) +`
`(g^*(y).toReal - g^*(y_*).toReal - ⟪L x_*, y - y_*⟫)`.
-/
theorem primalDualGap_eq_coe_of_ne_top {f : H → EReal} {g : G → EReal} {L : H →L[ℝ] G}
    (hf_bot : ∀ x, f x ≠ ⊥) (hgstar_bot : ∀ y, TauCeti.fenchelConjugate (innerₗ G) g y ≠ ⊥)
    {xStar : H} {yStar : G} (hkkt : IsKKTPoint f g L xStar yStar)
    {x : H} (hx : f x ≠ ⊤) {y : G} (hy : TauCeti.fenchelConjugate (innerₗ G) g y ≠ ⊤) :
    primalDualGap f g L xStar yStar x y =
      (((f x).toReal - (f xStar).toReal + inner ℝ (L.adjoint yStar) (x - xStar) +
        ((TauCeti.fenchelConjugate (innerₗ G) g y).toReal -
          (TauCeti.fenchelConjugate (innerₗ G) g yStar).toReal -
          inner ℝ (L xStar) (y - yStar)) : ℝ) : EReal) := by
  have hxStar_top := TauCeti.ne_top_of_mem_subdifferential (innerₗ H) hkkt.1
  have hyStar_top := TauCeti.ne_top_of_mem_subdifferential (innerₗ G) hkkt.2
  rw [primalDualGap_def, lagrangian_def, lagrangian_def,
    ← EReal.coe_toReal hx (hf_bot x),
    ← EReal.coe_toReal hxStar_top (hf_bot xStar),
    ← EReal.coe_toReal hy (hgstar_bot y),
    ← EReal.coe_toReal hyStar_top (hgstar_bot yStar),
    ← EReal.coe_add, ← EReal.coe_sub, ← EReal.coe_add, ← EReal.coe_sub, ← EReal.coe_sub,
    EReal.coe_eq_coe_iff, EReal.toReal_coe, EReal.toReal_coe, EReal.toReal_coe, EReal.toReal_coe]
  have hadj₁ : inner ℝ yStar (L x) = inner ℝ (L.adjoint yStar) x :=
    (ContinuousLinearMap.adjoint_inner_left L x yStar).symm
  have hadj₂ : inner ℝ (L.adjoint yStar) xStar = inner ℝ (L xStar) yStar := by
    rw [ContinuousLinearMap.adjoint_inner_left, real_inner_comm]
  rw [hadj₁, inner_sub_right, inner_sub_right, hadj₂, real_inner_comm (L xStar) y]
  ring

/-- Nonnegativity of the primal–dual gap `𝒟_{x_*, y_*}(x, y) ≥ 0` for any KKT point `(x_*, y_*)`
and any `(x, y) ∈ H × G`. -/
theorem primalDualGap_nonneg {f : H → EReal} {g : G → EReal} {L : H →L[ℝ] G}
    (hf : TauCeti.IsProper f) (hg : TauCeti.IsProper g)
    (hg_conv : Convex ℝ {p : G × ℝ | g p.1 ≤ p.2}) (hg_lsc : LowerSemicontinuous g)
    {xStar : H} {yStar : G} (hkkt : IsKKTPoint f g L xStar yStar) (x : H) (y : G) :
    0 ≤ primalDualGap f g L xStar yStar x y := by
  have hgstar_prop := TauCeti.isProper_fenchelConjugate_innerₗ hg hg_conv hg_lsc
  have hxStar_top := TauCeti.ne_top_of_mem_subdifferential (innerₗ H) hkkt.1
  have hyStar_top := TauCeti.ne_top_of_mem_subdifferential (innerₗ G) hkkt.2
  by_cases hx : f x = ⊤
  · have hL1 : lagrangian f g L x yStar = ⊤ := by
      rw [lagrangian_def, hx, EReal.top_add_coe,
        ← EReal.coe_toReal hyStar_top (hgstar_prop.ne_bot yStar), EReal.top_sub_coe]
    have hL2 : lagrangian f g L xStar y ≠ ⊤ := by
      rw [lagrangian_def, ← EReal.coe_toReal hxStar_top (hf.ne_bot xStar), ← EReal.coe_add]
      by_cases hy : TauCeti.fenchelConjugate (innerₗ G) g y = ⊤
      · simp [hy, EReal.sub_top]
      · rw [← EReal.coe_toReal hy (hgstar_prop.ne_bot y), ← EReal.coe_sub]
        exact EReal.coe_ne_top _
    rw [primalDualGap_def, hL1, EReal.top_sub hL2]
    exact le_top
  · by_cases hy : TauCeti.fenchelConjugate (innerₗ G) g y = ⊤
    · have hL1 : lagrangian f g L x yStar ≠ ⊥ := by
        rw [lagrangian_def, ← EReal.coe_toReal hx (hf.ne_bot x),
          ← EReal.coe_toReal hyStar_top (hgstar_prop.ne_bot yStar),
          ← EReal.coe_add, ← EReal.coe_sub]
        exact EReal.coe_ne_bot _
      have hL2 : lagrangian f g L xStar y = ⊥ := by
        rw [lagrangian_def, hy, ← EReal.coe_toReal hxStar_top (hf.ne_bot xStar),
          ← EReal.coe_add, EReal.sub_top]
      rw [primalDualGap_def, hL2, EReal.sub_bot hL1]
      exact le_top
    · rw [primalDualGap_eq_coe_of_ne_top hf.ne_bot hgstar_prop.ne_bot hkkt hx hy,
        ← EReal.coe_zero, EReal.coe_le_coe_iff]
      have hsub₁ := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H) hkkt.1 hx
      have hsub₂ := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ G) hkkt.2 hy
      rw [innerₗ_apply_apply, real_inner_comm, inner_neg_left] at hsub₁
      rw [innerₗ_apply_apply, real_inner_comm] at hsub₂
      linarith

/-- Equality `((F_k + G_k : ℝ) : EReal) = 𝒟_{x_*, y_*}(x_{k+1}, y_{k+1})` and finiteness
`𝒟_{x_*, y_*}(x_{k+1}, y_{k+1}) < ⊤` along Chambolle–Pock iterates. -/
theorem primalGapSeq_add_dualGapSeq_eq_primalDualGap {f : H → EReal} {g : G → EReal}
    {L : H →L[ℝ] G} (hf : TauCeti.IsProper f) (hf_conv : Convex ℝ {p : H × ℝ | f p.1 ≤ p.2})
    (hf_lsc : LowerSemicontinuous f) (hg : TauCeti.IsProper g)
    (hg_conv : Convex ℝ {p : G × ℝ | g p.1 ≤ p.2}) (hg_lsc : LowerSemicontinuous g)
    {xStar : H} {yStar : G} (hkkt : IsKKTPoint f g L xStar yStar)
    {τ σ θ : ℝ} (hτ : 0 < τ) (hσ : 0 < σ) (x₀ : H) (y₀ : G) (k : ℕ) :
    let x := fun n ↦ (chambollePockIter f g L τ σ θ x₀ y₀ n).1
    let y := fun n ↦ (chambollePockIter f g L τ σ θ x₀ y₀ n).2
    ((primalGapSeq f L xStar yStar x k + dualGapSeq g L xStar yStar y k : ℝ) : EReal) =
      primalDualGap f g L xStar yStar (x (k + 1)) (y (k + 1)) ∧
    primalDualGap f g L xStar yStar (x (k + 1)) (y (k + 1)) < ⊤ := by
  dsimp only
  have hgstar_prop := TauCeti.isProper_fenchelConjugate_innerₗ hg hg_conv hg_lsc
  have hgstar_conv := TauCeti.convex_epigraph_fenchelConjugate (innerₗ G) g
  have hgstar_lsc := TauCeti.lowerSemicontinuous_fenchelConjugate_innerₗ g
  have hfx : f (chambollePockIter f g L τ σ θ x₀ y₀ (k + 1)).1 ≠ ⊤ := by
    rw [chambollePockIter_succ, chambollePockStep_fst]
    exact apply_proximalMap_ne_top_real hf hf_conv hf_lsc hτ _
  have hgy : TauCeti.fenchelConjugate (innerₗ G) g
      (chambollePockIter f g L τ σ θ x₀ y₀ (k + 1)).2 ≠ ⊤ := by
    rw [chambollePockIter_succ, chambollePockStep_snd]
    exact apply_proximalMap_ne_top_real hgstar_prop hgstar_conv hgstar_lsc hσ _
  have heq := primalDualGap_eq_coe_of_ne_top hf.ne_bot hgstar_prop.ne_bot hkkt hfx hgy
  rw [primalGapSeq_def, dualGapSeq_def]
  exact ⟨heq.symm, heq ▸ EReal.coe_lt_top _⟩

/-- First interpolation inequality: upper bound on `G_k`. -/
theorem dualGapSeq_le_of_chambollePockIter {f : H → EReal} {g : G → EReal} {L : H →L[ℝ] G}
    (hg : TauCeti.IsProper g) (hg_conv : Convex ℝ {p : G × ℝ | g p.1 ≤ p.2})
    (hg_lsc : LowerSemicontinuous g) {xStar : H} {yStar : G}
    (hkkt : IsKKTPoint f g L xStar yStar) {τ σ θ : ℝ} (hσ : 0 < σ) (x₀ : H) (y₀ : G) (k : ℕ) :
    let x := fun n ↦ (chambollePockIter f g L τ σ θ x₀ y₀ n).1
    let y := fun n ↦ (chambollePockIter f g L τ σ θ x₀ y₀ n).2
    dualGapSeq g L xStar yStar y k ≤
      (1 / σ) * inner ℝ (y k - y (k + 1)) (y (k + 1) - yStar) +
        inner ℝ (L (x (k + 1)) - L xStar) (y (k + 1) - yStar) +
        θ * inner ℝ (L (x (k + 1)) - L (x k)) (y (k + 1) - yStar) := by
  dsimp only
  set x := fun n ↦ (chambollePockIter f g L τ σ θ x₀ y₀ n).1
  set y := fun n ↦ (chambollePockIter f g L τ σ θ x₀ y₀ n).2
  have hsub := chambollePockIter_dual_mem_subdifferential (f := f) (L := L) (τ := τ) (θ := θ)
    hg hg_conv hg_lsc hσ x₀ y₀ k
  have hyStar_top := TauCeti.ne_top_of_mem_subdifferential (innerₗ G) hkkt.2
  have hineq := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ G) hsub hyStar_top
  rw [innerₗ_apply_apply, real_inner_comm] at hineq
  have hneg : yStar - y (k + 1) = -(y (k + 1) - yStar) := by abel
  rw [hneg] at hineq
  simp only [inner_neg_right, inner_add_left, inner_smul_left, inner_sub_left, map_add, map_smul,
    map_sub, conj_trivial] at hineq
  rw [dualGapSeq_def, one_div]
  simp only [inner_sub_left]
  dsimp only [x, y] at hineq ⊢
  linarith

/-- Second interpolation inequality: upper bound on `F_{k+1}` relative to `(x_*, y_*)`. -/
theorem primalGapSeq_succ_le_of_chambollePockIter {f : H → EReal} {g : G → EReal} {L : H →L[ℝ] G}
    (hf : TauCeti.IsProper f) (hf_conv : Convex ℝ {p : H × ℝ | f p.1 ≤ p.2})
    (hf_lsc : LowerSemicontinuous f) {xStar : H} {yStar : G}
    (hkkt : IsKKTPoint f g L xStar yStar) {τ σ θ : ℝ} (hτ : 0 < τ) (x₀ : H) (y₀ : G) (k : ℕ) :
    let x := fun n ↦ (chambollePockIter f g L τ σ θ x₀ y₀ n).1
    let y := fun n ↦ (chambollePockIter f g L τ σ θ x₀ y₀ n).2
    primalGapSeq f L xStar yStar x (k + 1) ≤
      (1 / τ) * inner ℝ (x (k + 1) - x (k + 2)) (x (k + 2) - xStar) +
        inner ℝ (yStar - y (k + 1)) (L (x (k + 2)) - L xStar) := by
  dsimp only
  set x := fun n ↦ (chambollePockIter f g L τ σ θ x₀ y₀ n).1
  set y := fun n ↦ (chambollePockIter f g L τ σ θ x₀ y₀ n).2
  have hsub := chambollePockIter_primal_mem_subdifferential (g := g) (L := L) (σ := σ) (θ := θ)
    hf hf_conv hf_lsc hτ x₀ y₀ (k + 1)
  have hxStar_top := TauCeti.ne_top_of_mem_subdifferential (innerₗ H) hkkt.1
  have hineq := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H) hsub hxStar_top
  rw [innerₗ_apply_apply, real_inner_comm] at hineq
  have hneg : xStar - x (k + 2) = -(x (k + 2) - xStar) := by abel
  rw [hneg] at hineq
  simp only [inner_neg_right, inner_sub_left, inner_smul_left, conj_trivial] at hineq
  have hadj₁ : inner ℝ (L.adjoint (y (k + 1))) (x (k + 2) - xStar) =
      inner ℝ (y (k + 1)) (L (x (k + 2) - xStar)) :=
    ContinuousLinearMap.adjoint_inner_left L (x (k + 2) - xStar) (y (k + 1))
  have hadj₂ : inner ℝ (L.adjoint yStar) (x (k + 2) - xStar) =
      inner ℝ yStar (L (x (k + 2) - xStar)) :=
    ContinuousLinearMap.adjoint_inner_left L (x (k + 2) - xStar) yStar
  rw [primalGapSeq_def, hadj₂, one_div]
  simp only [inner_sub_left, map_sub]
  rw [hadj₁, map_sub] at hineq
  dsimp only [x, y] at hineq ⊢
  linarith

/-- Third interpolation inequality: upper bound on `F_{k+1} - F_k`. -/
theorem primalGapSeq_succ_sub_le_of_chambollePockIter {f : H → EReal} {g : G → EReal}
    {L : H →L[ℝ] G} (hf : TauCeti.IsProper f) (hf_conv : Convex ℝ {p : H × ℝ | f p.1 ≤ p.2})
    (hf_lsc : LowerSemicontinuous f) (xStar : H) (yStar : G)
    {τ σ θ : ℝ} (hτ : 0 < τ) (x₀ : H) (y₀ : G) (k : ℕ) :
    let x := fun n ↦ (chambollePockIter f g L τ σ θ x₀ y₀ n).1
    let y := fun n ↦ (chambollePockIter f g L τ σ θ x₀ y₀ n).2
    primalGapSeq f L xStar yStar x (k + 1) - primalGapSeq f L xStar yStar x k ≤
      -(1 / τ) * ‖x (k + 2) - x (k + 1)‖ ^ 2 +
        inner ℝ (yStar - y (k + 1)) (L (x (k + 2)) - L (x (k + 1))) := by
  dsimp only
  set x := fun n ↦ (chambollePockIter f g L τ σ θ x₀ y₀ n).1
  set y := fun n ↦ (chambollePockIter f g L τ σ θ x₀ y₀ n).2
  have hsub := chambollePockIter_primal_mem_subdifferential (g := g) (L := L) (σ := σ) (θ := θ)
    hf hf_conv hf_lsc hτ x₀ y₀ (k + 1)
  have hfx1 : f (x (k + 1)) ≠ ⊤ := by
    change f (chambollePockIter f g L τ σ θ x₀ y₀ (k + 1)).1 ≠ ⊤
    rw [chambollePockIter_succ, chambollePockStep_fst]
    exact apply_proximalMap_ne_top_real hf hf_conv hf_lsc hτ _
  have hineq := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H) hsub hfx1
  rw [innerₗ_apply_apply, real_inner_comm] at hineq
  have hneg : x (k + 1) - x (k + 2) = -(x (k + 2) - x (k + 1)) := by abel
  rw [hneg] at hineq
  simp only [inner_sub_left, inner_smul_left, inner_neg_left, inner_neg_right, conj_trivial]
    at hineq
  rw [← inner_sub_left, real_inner_self_eq_norm_sq] at hineq
  have hadj₁ : inner ℝ (L.adjoint (y (k + 1))) (x (k + 2) - x (k + 1)) =
      inner ℝ (y (k + 1)) (L (x (k + 2) - x (k + 1))) :=
    ContinuousLinearMap.adjoint_inner_left L (x (k + 2) - x (k + 1)) (y (k + 1))
  have hadj₂ : inner ℝ (L.adjoint yStar) (x (k + 2) - x (k + 1)) =
      inner ℝ yStar (L (x (k + 2) - x (k + 1))) :=
    ContinuousLinearMap.adjoint_inner_left L (x (k + 2) - x (k + 1)) yStar
  rw [primalGapSeq_def, primalGapSeq_def, one_div]
  simp only [inner_sub_left]
  have hFdiff : (f (x (k + 2))).toReal - (f xStar).toReal +
      inner ℝ (L.adjoint yStar) (x (k + 2) - xStar) -
      ((f (x (k + 1))).toReal - (f xStar).toReal +
        inner ℝ (L.adjoint yStar) (x (k + 1) - xStar)) =
      (f (x (k + 2))).toReal - (f (x (k + 1))).toReal +
        inner ℝ yStar (L (x (k + 2)) - L (x (k + 1))) := by
    rw [← map_sub, ← hadj₂]
    have hinner : inner ℝ (L.adjoint yStar) (x (k + 2) - xStar) -
        inner ℝ (L.adjoint yStar) (x (k + 1) - xStar) =
        inner ℝ (L.adjoint yStar) (x (k + 2) - x (k + 1)) := by
      rw [← inner_sub_right]
      congr 1
      abel
    linarith
  rw [hFdiff]
  rw [hadj₁, map_sub] at hineq
  dsimp only [x, y] at hineq ⊢
  linarith

/-- Fourth interpolation inequality: upper bound on `F_k - F_{k+1}`. -/
theorem primalGapSeq_sub_succ_le_of_chambollePockIter {f : H → EReal} {g : G → EReal}
    {L : H →L[ℝ] G} (hf : TauCeti.IsProper f) (hf_conv : Convex ℝ {p : H × ℝ | f p.1 ≤ p.2})
    (hf_lsc : LowerSemicontinuous f) (xStar : H) (yStar : G)
    {τ σ θ : ℝ} (hτ : 0 < τ) (x₀ : H) (y₀ : G) (k : ℕ) :
    let x := fun n ↦ (chambollePockIter f g L τ σ θ x₀ y₀ n).1
    let y := fun n ↦ (chambollePockIter f g L τ σ θ x₀ y₀ n).2
    primalGapSeq f L xStar yStar x k - primalGapSeq f L xStar yStar x (k + 1) ≤
      (1 / τ) * inner ℝ (x k - x (k + 1)) (x (k + 1) - x (k + 2)) +
        inner ℝ (yStar - y k) (L (x (k + 1)) - L (x (k + 2))) := by
  dsimp only
  set x := fun n ↦ (chambollePockIter f g L τ σ θ x₀ y₀ n).1
  set y := fun n ↦ (chambollePockIter f g L τ σ θ x₀ y₀ n).2
  have hsub := chambollePockIter_primal_mem_subdifferential (g := g) (L := L) (σ := σ) (θ := θ)
    hf hf_conv hf_lsc hτ x₀ y₀ k
  have hfx2 : f (x (k + 2)) ≠ ⊤ := by
    change f (chambollePockIter f g L τ σ θ x₀ y₀ (k + 2)).1 ≠ ⊤
    rw [chambollePockIter_succ, chambollePockStep_fst]
    exact apply_proximalMap_ne_top_real hf hf_conv hf_lsc hτ _
  have hineq := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H) hsub hfx2
  rw [innerₗ_apply_apply, real_inner_comm] at hineq
  have hneg : x (k + 2) - x (k + 1) = -(x (k + 1) - x (k + 2)) := by abel
  rw [hneg] at hineq
  simp only [inner_sub_left, inner_smul_left, inner_neg_right, conj_trivial] at hineq
  have hadj₁ : inner ℝ (L.adjoint (y k)) (x (k + 1) - x (k + 2)) =
      inner ℝ (y k) (L (x (k + 1) - x (k + 2))) :=
    ContinuousLinearMap.adjoint_inner_left L (x (k + 1) - x (k + 2)) (y k)
  have hadj₂ : inner ℝ (L.adjoint yStar) (x (k + 1) - x (k + 2)) =
      inner ℝ yStar (L (x (k + 1) - x (k + 2))) :=
    ContinuousLinearMap.adjoint_inner_left L (x (k + 1) - x (k + 2)) yStar
  rw [primalGapSeq_def, primalGapSeq_def, one_div]
  simp only [inner_sub_left]
  have hFdiff : (f (x (k + 1))).toReal - (f xStar).toReal +
      inner ℝ (L.adjoint yStar) (x (k + 1) - xStar) -
      ((f (x (k + 2))).toReal - (f xStar).toReal +
        inner ℝ (L.adjoint yStar) (x (k + 2) - xStar)) =
      (f (x (k + 1))).toReal - (f (x (k + 2))).toReal +
        inner ℝ yStar (L (x (k + 1) - x (k + 2))) := by
    rw [← hadj₂]
    have hinner : inner ℝ (L.adjoint yStar) (x (k + 1) - xStar) -
        inner ℝ (L.adjoint yStar) (x (k + 2) - xStar) =
        inner ℝ (L.adjoint yStar) (x (k + 1) - x (k + 2)) := by
      rw [← inner_sub_right]
      congr 1
      abel
    linarith
  rw [map_sub] at hFdiff
  rw [hFdiff]
  rw [hadj₁, map_sub] at hineq
  dsimp only [x, y] at hineq ⊢
  linarith

end ProxAndGapLemmas

end Papers.arxiv_2309_03998
