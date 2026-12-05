module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Christof Schötz, "Quadruple Inequalities:
Between Cauchy--Schwarz and Triangle", arXiv:2307.01361, https://arxiv.org/abs/2307.01361.
Original paper copyright (c) 2023-2026 Christof Schötz, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.Geometry.Metric.Hadamard
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Papers.arxiv_2307_01361.Parametrization

/-!
# Quadruple Inequalities and Quadruple Transformations

This module formalizes the foundational definitions, metric characterizations, elementary
properties, zero-extension, lower bounds, and stability results for quadruple inequalities and
quadruple transformations from Sections 1 and 2 of Christof Schötz,
*Quadruple Inequalities: Between Cauchy--Schwarz and Triangle* (`arXiv:2307.01361`).
For 3- and 4-point Euclidean cosine parametrizations, see
`Papers.arxiv_2307_01361.Parametrization`.

## Main declarations

- **Triangle equivalence and four-point cosq condition**:
  `dist_sub_dist_sub_dist_add_dist_le_two_mul`,
  `dist_triangle_of_quadruple_one`, `IsCosqQuadruple`,
  `dist_sq_sub_dist_sq_sub_dist_sq_add_dist_sq_eq_two_mul_inner`,
  `isCosqQuadruple_of_innerProductSpace`, `isCosqQuadruple_of_isCATZeroSpace`.
- **Quadruple transformations and constants**:
  `IsQuadrupleTransformationWith`, `IsQuadrupleTransformationWith.apply`,
  `IsQuadrupleTransformationWith.mono`, `isQuadrupleTransformationWith_iff_forall`,
  `IsQuadrupleTransformation`, `quadrupleTransformationSet`,
  `quadrupleConstant`.
- **Properties, zero extension, lower bounds, and stability**:
  `isQuadrupleTransformationWith_const`,
  `exists_eqOn_const_of_isQuadrupleTransformationWith_zero`,
  `deriv_nonneg_of_isQuadrupleTransformation`,
  `monotoneOn_of_isQuadrupleTransformation`, `bddBelow_of_isQuadrupleTransformation`,
  `isLeast_quadrupleConstant`, `isQuadrupleTransformationWith_quadrupleConstant`,
  `quadrupleConstant_id`, `quadrupleConstant_sq`,
  `quadrupleExtendZero`, `quadrupleDerivExtendZero`,
  `IsQuadrupleTransformationWith.apply_extendZero`,
  `quadrupleConstant_ge_two_mul_sub_div`, `quadrupleConstant_ge_sub_div_two_mul`,
  `quadrupleConstant_ge_deriv_sub_div_extendZero`,
  `quadrupleConstant_ge_deriv_sub_div_abs`, `quadrupleConstant_ge_deriv_add_div`,
  `one_le_quadrupleConstant`, `isQuadrupleTransformationWith_of_limsup`,
  `isQuadrupleTransformationWith_of_tendsto`,
  `isQuadrupleTransformationWith_const_mul`, `quadrupleConstant_const_mul_of_pos`,
  `not_isQuadrupleTransformationWith_half_sq`,
  `isQuadrupleTransformationWith_add_max`, `isQuadrupleTransformationWith_add`.

## Source correspondence

In `arXiv:2307.01361`:
- `intro.tex` (lines 7–103): triangle-vs-$\tau_1$, `\eqref{eq:quad2}`, Definition 2,
  `L^*_{\tau_2} = 1`.
- `quadruple.tex` (Section 2, excluding `\ref{prp:powerinequ}`): `\label{lmm:quadconst}`,
  unlabelled extension-to-$0$ (`quadruple.tex:175`),
  unlabelled well-definedness (`quadruple.tex:195`), `\label{lmm:quadstablin}`.

## Formalization Notes

- `quadruple.tex:464` (`\label{lmm:quadstablin}` part `\ref{lmm:quadstablin:factor}`): The source
  states that if $\tau \in \mathcal{T}$ with constant $L$ and $a \in [0, \infty)$, then
  $(x \mapsto a\tau(x)) \in \mathcal{T}$ with constant $a L$. This fails for $0 < a < 1$ when
  $a L < L^*_\tau$ (for example $\tau(x) = x^2$, $L = 1$, $a = 1/2$, where $a L = 1/2 < 1$ fails
  on $(2, -1, 0, 1)$ in $\mathbb{R}$; see `not_isQuadrupleTransformationWith_half_sq` and
  `not_isQuadrupleTransformationWith_const_mul_of_lt`), because the derivative on the
  right-hand side also scales by $a$. The sharp repaired constant for $x \mapsto a\tau(x)$ is $L$
  (and $0$ when $a = 0$; see `isQuadrupleTransformationWith_const_mul` and
  `quadrupleConstant_const_mul_of_pos`).
-/

@[expose] public section

namespace Papers.arxiv_2307_01361

open Filter Set
open scoped Topology RealInnerProductSpace

/-! ### Private Euclidean Geometry Helpers -/

private lemma dist_euclidean_fin2 (a₁ a₂ b₁ b₂ : ℝ) :
    dist (!₂[a₁, a₂] : EuclideanSpace ℝ (Fin 2)) !₂[b₁, b₂] =
      Real.sqrt ((a₁ - b₁) ^ 2 + (a₂ - b₂) ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp [Real.dist_eq, sq_abs]

private lemma fin2_ne_of_zero {a₁ a₂ b₁ b₂ : ℝ} (h : a₁ ≠ b₁) :
    (!₂[a₁, a₂] : EuclideanSpace ℝ (Fin 2)) ≠ !₂[b₁, b₂] :=
  fun heq ↦ h (congr_arg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) heq)

private lemma fin2_ne_of_one {a₁ a₂ b₁ b₂ : ℝ} (h : a₂ ≠ b₂) :
    (!₂[a₁, a₂] : EuclideanSpace ℝ (Fin 2)) ≠ !₂[b₁, b₂] :=
  fun heq ↦ h (congr_arg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) heq)

/-! ### Triangle Equivalence and Four-Point Cosq Condition -/

section Cosq

/-- In any pseudometric space, every quadruple $y, z, q, p$ satisfies the $\tau_1$-quadruple
inequality $d(y, q) - d(y, p) - d(z, q) + d(z, p) \le 2\, d(q, p)$. -/
theorem dist_sub_dist_sub_dist_add_dist_le_two_mul {Q : Type*} [PseudoMetricSpace Q]
    (y z q p : Q) :
    dist y q - dist y p - dist z q + dist z p ≤ 2 * dist q p := by
  have h1 : dist y q ≤ dist y p + dist p q := dist_triangle y p q
  have h2 : dist z p ≤ dist z q + dist q p := dist_triangle z q p
  rw [dist_comm p q] at h1
  linarith

/-- Conversely, for any symmetric distance function $d : Q \times Q \to \mathbb{R}$ satisfying the
$\tau_1$-quadruple inequality $d(y, q) - d(y, p) - d(z, q) + d(z, p) \le 2\, d(q, p)$, setting
$z = q$ yields the triangle inequality $d(y, q) \le d(y, p) + d(p, q)$ (assuming $d(q, q) = 0$). -/
theorem dist_triangle_of_quadruple_one {Q : Type*} (d : Q → Q → ℝ)
    (hd_self : ∀ x : Q, d x x = 0) (hd_symm : ∀ x y : Q, d x y = d y x)
    (hquad : ∀ y z q p : Q, d y q - d y p - d z q + d z p ≤ 2 * d q p)
    (y p q : Q) : d y q ≤ d y p + d p q := by
  have h := hquad y q q p
  rw [hd_self q, hd_symm q p] at h
  linarith

/-- The four-point cosq (Reshetnyak quadruple comparison) condition for four points
$y, z, q, p$ in a pseudometric space:
$d(y, q)^2 - d(y, p)^2 - d(z, q)^2 + d(z, p)^2 \le 2\, d(q, p)\, d(y, z)$. -/
def IsCosqQuadruple {Q : Type*} [PseudoMetricSpace Q] (y z q p : Q) : Prop :=
  dist y q ^ 2 - dist y p ^ 2 - dist z q ^ 2 + dist z p ^ 2 ≤ 2 * dist q p * dist y z

/-- Definitional equality for `IsCosqQuadruple`. -/
theorem isCosqQuadruple_def {Q : Type*} [PseudoMetricSpace Q] (y z q p : Q) :
    IsCosqQuadruple y z q p =
      (dist y q ^ 2 - dist y p ^ 2 - dist z q ^ 2 + dist z p ^ 2 ≤
        2 * dist q p * dist y z) :=
  rfl

/-- Unfolding characterization of `IsCosqQuadruple`. -/
@[simp, grind =]
theorem isCosqQuadruple_iff {Q : Type*} [PseudoMetricSpace Q] {y z q p : Q} :
    IsCosqQuadruple y z q p ↔
      dist y q ^ 2 - dist y p ^ 2 - dist z q ^ 2 + dist z p ^ 2 ≤ 2 * dist q p * dist y z :=
  Iff.rfl

/-- In a real inner product space, the alternating sum of squared distances satisfies
$d(y, q)^2 - d(y, p)^2 - d(z, q)^2 + d(z, p)^2 = 2 \langle q - p, z - y \rangle$. -/
theorem dist_sq_sub_dist_sq_sub_dist_sq_add_dist_sq_eq_two_mul_inner {V : Type*}
    [SeminormedAddCommGroup V] [InnerProductSpace ℝ V] (y z q p : V) :
    dist y q ^ 2 - dist y p ^ 2 - dist z q ^ 2 + dist z p ^ 2 = 2 * ⟪q - p, z - y⟫ := by
  simp only [dist_eq_norm, norm_sub_sq_real]
  rw [inner_sub_left, inner_sub_right, inner_sub_right]
  rw [real_inner_comm q z, real_inner_comm q y, real_inner_comm p z, real_inner_comm p y]
  ring

/-- Every quadruple in a real inner product space satisfies the four-point cosq condition. -/
theorem isCosqQuadruple_of_innerProductSpace {V : Type*} [SeminormedAddCommGroup V]
    [InnerProductSpace ℝ V] (y z q p : V) : IsCosqQuadruple y z q p := by
  rw [isCosqQuadruple_iff, dist_sq_sub_dist_sq_sub_dist_sq_add_dist_sq_eq_two_mul_inner]
  have hcs : ⟪q - p, z - y⟫ ≤ ‖q - p‖ * ‖z - y‖ := real_inner_le_norm (q - p) (z - y)
  rw [← dist_eq_norm q p, norm_sub_rev z y, ← dist_eq_norm y z] at hcs
  linarith

/-- Every quadruple in a $\mathrm{CAT}(0)$ pseudometric space satisfies the four-point cosq
condition (Reshetnyak's quadruple comparison). -/
theorem isCosqQuadruple_of_isCATZeroSpace {Q : Type*} [PseudoMetricSpace Q]
    [TauCeti.IsCATZeroSpace Q] (y z q p : Q) : IsCosqQuadruple y z q p := by
  rw [isCosqQuadruple_iff]
  have h := TauCeti.IsCATZeroSpace.dist_sq_add_dist_sq_le y p z q
  rw [dist_comm p z, dist_comm p q] at h
  linarith

end Cosq

/-! ### Quadruple Transformations and Quadruple Constants -/

section QuadrupleDef

/-- A function $\tau : \mathbb{R} \to \mathbb{R}$ is a quadruple transformation with constant
$L \ge 0$ if $\tau$ is differentiable on $(0, \infty)$ and for every metric space $(Q, d)$ and
pairwise distinct points $y, z, q, p \in Q$ satisfying the four-point cosq condition,
$\tau(d(y, q)) - \tau(d(y, p)) - \tau(d(z, q)) + \tau(d(z, p)) \le L\, d(q, p)\, \tau'(d(y, z))$. -/
def IsQuadrupleTransformationWith (τ : ℝ → ℝ) (L : ℝ) : Prop :=
  DifferentiableOn ℝ τ (Set.Ioi 0) ∧ 0 ≤ L ∧
    ∀ (Q : Type) [MetricSpace Q] (y z q p : Q),
      Function.Injective ![y, z, q, p] →
      dist y q ^ 2 - dist y p ^ 2 - dist z q ^ 2 + dist z p ^ 2 ≤
        2 * dist q p * dist y z →
      τ (dist y q) - τ (dist y p) - τ (dist z q) + τ (dist z p) ≤
        L * dist q p * deriv τ (dist y z)

/-- Definitional equality for `IsQuadrupleTransformationWith`. -/
theorem isQuadrupleTransformationWith_def (τ : ℝ → ℝ) (L : ℝ) :
    IsQuadrupleTransformationWith τ L =
      (DifferentiableOn ℝ τ (Set.Ioi 0) ∧ 0 ≤ L ∧
        ∀ (Q : Type) [MetricSpace Q] (y z q p : Q),
          Function.Injective ![y, z, q, p] →
          dist y q ^ 2 - dist y p ^ 2 - dist z q ^ 2 + dist z p ^ 2 ≤
            2 * dist q p * dist y z →
          τ (dist y q) - τ (dist y p) - τ (dist z q) + τ (dist z p) ≤
            L * dist q p * deriv τ (dist y z)) :=
  rfl

/-- Unfolding characterization of `IsQuadrupleTransformationWith`. -/
@[simp, grind =]
theorem isQuadrupleTransformationWith_iff {τ : ℝ → ℝ} {L : ℝ} :
    IsQuadrupleTransformationWith τ L ↔
      DifferentiableOn ℝ τ (Set.Ioi 0) ∧ 0 ≤ L ∧
        ∀ (Q : Type) [MetricSpace Q] (y z q p : Q),
          Function.Injective ![y, z, q, p] →
          dist y q ^ 2 - dist y p ^ 2 - dist z q ^ 2 + dist z p ^ 2 ≤
            2 * dist q p * dist y z →
          τ (dist y q) - τ (dist y p) - τ (dist z q) + τ (dist z p) ≤
            L * dist q p * deriv τ (dist y z) :=
  Iff.rfl

private lemma injective_vec4_iff {Q : Type*} {y z q p : Q} :
    Function.Injective ![y, z, q, p] ↔ y ≠ z ∧ y ≠ q ∧ y ≠ p ∧ z ≠ q ∧ z ≠ p ∧ q ≠ p := by
  constructor
  · intro hinj
    refine ⟨fun h ↦ absurd (hinj (a₁ := (0 : Fin 4)) (a₂ := (1 : Fin 4)) (by simp [h])) (by decide),
      fun h ↦ absurd (hinj (a₁ := (0 : Fin 4)) (a₂ := (2 : Fin 4)) (by simp [h])) (by decide),
      fun h ↦ absurd (hinj (a₁ := (0 : Fin 4)) (a₂ := (3 : Fin 4)) (by simp [h])) (by decide),
      fun h ↦ absurd (hinj (a₁ := (1 : Fin 4)) (a₂ := (2 : Fin 4)) (by simp [h])) (by decide),
      fun h ↦ absurd (hinj (a₁ := (1 : Fin 4)) (a₂ := (3 : Fin 4)) (by simp [h])) (by decide),
      fun h ↦ absurd (hinj (a₁ := (2 : Fin 4)) (a₂ := (3 : Fin 4)) (by simp [h])) (by decide)⟩
  · rintro ⟨hyz, hyq, hyp, hzq, hzp, hqp⟩ i j hij
    fin_cases i <;> fin_cases j <;>
      first | rfl | exact absurd hij (by assumption) | exact absurd hij.symm (by assumption)

/-- Universe-polymorphic application of `IsQuadrupleTransformationWith` to pairwise distinct
points in an arbitrary metric space. -/
theorem IsQuadrupleTransformationWith.apply {τ : ℝ → ℝ} {L : ℝ}
    (h : IsQuadrupleTransformationWith τ L) {Q : Type*} [MetricSpace Q] {y z q p : Q}
    (hyz : y ≠ z) (hyq : y ≠ q) (hyp : y ≠ p) (hzq : z ≠ q) (hzp : z ≠ p) (hqp : q ≠ p)
    (hcosq : dist y q ^ 2 - dist y p ^ 2 - dist z q ^ 2 + dist z p ^ 2 ≤
      2 * dist q p * dist y z) :
    τ (dist y q) - τ (dist y p) - τ (dist z q) + τ (dist z p) ≤
      L * dist q p * deriv τ (dist y z) := by
  let f : Fin 4 → Q := ![y, z, q, p]
  have hinj : Function.Injective f := injective_vec4_iff.2 ⟨hyz, hyq, hyp, hzq, hzp, hqp⟩
  let ms : MetricSpace (Fin 4) := MetricSpace.induced f hinj inferInstance
  have hinj4 : @Function.Injective (Fin 4) (Fin 4) ![0, 1, 2, 3] := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  have hdist (i j : Fin 4) : @dist (Fin 4) ms.toDist i j = dist (f i) (f j) := rfl
  have hcosq4 :
      @dist (Fin 4) ms.toDist 0 2 ^ 2 - @dist (Fin 4) ms.toDist 0 3 ^ 2 -
        @dist (Fin 4) ms.toDist 1 2 ^ 2 + @dist (Fin 4) ms.toDist 1 3 ^ 2 ≤
        2 * @dist (Fin 4) ms.toDist 2 3 * @dist (Fin 4) ms.toDist 0 1 := by
    rw [hdist 0 2, hdist 0 3, hdist 1 2, hdist 1 3, hdist 2 3, hdist 0 1]
    exact hcosq
  have happ := @h.2.2 (Fin 4) ms 0 1 2 3 hinj4 hcosq4
  rw [hdist 0 2, hdist 0 3, hdist 1 2, hdist 1 3, hdist 2 3, hdist 0 1] at happ
  exact happ

/-- Characterization of `IsQuadrupleTransformationWith` over metric spaces in an arbitrary
universe, phrased with explicit pairwise distinctness hypotheses. -/
theorem isQuadrupleTransformationWith_iff_forall {τ : ℝ → ℝ} {L : ℝ} :
    IsQuadrupleTransformationWith τ L ↔
      DifferentiableOn ℝ τ (Set.Ioi 0) ∧ 0 ≤ L ∧
        ∀ (Q : Type*) [MetricSpace Q] (y z q p : Q),
          y ≠ z → y ≠ q → y ≠ p → z ≠ q → z ≠ p → q ≠ p →
          dist y q ^ 2 - dist y p ^ 2 - dist z q ^ 2 + dist z p ^ 2 ≤
            2 * dist q p * dist y z →
          τ (dist y q) - τ (dist y p) - τ (dist z q) + τ (dist z p) ≤
            L * dist q p * deriv τ (dist y z) := by
  constructor
  · intro h
    refine ⟨h.1, h.2.1, fun Q _ y z q p hyz hyq hyp hzq hzp hqp hcosq ↦
      h.apply hyz hyq hyp hzq hzp hqp hcosq⟩
  · rintro ⟨hdiff, hL, hall⟩
    refine ⟨hdiff, hL, fun Q _ y z q p hinj hcosq ↦ ?_⟩
    obtain ⟨hyz, hyq, hyp, hzq, hzp, hqp⟩ := injective_vec4_iff.1 hinj
    exact hall (ULift.{_, 0} Q) (ULift.up y) (ULift.up z) (ULift.up q) (ULift.up p)
      (fun h ↦ hyz (ULift.up.inj h)) (fun h ↦ hyq (ULift.up.inj h))
      (fun h ↦ hyp (ULift.up.inj h)) (fun h ↦ hzq (ULift.up.inj h))
      (fun h ↦ hzp (ULift.up.inj h)) (fun h ↦ hqp (ULift.up.inj h)) hcosq

/-- A function $\tau : \mathbb{R} \to \mathbb{R}$ is a quadruple transformation if there exists
$L \ge 0$ witnessing `IsQuadrupleTransformationWith τ L`. -/
def IsQuadrupleTransformation (τ : ℝ → ℝ) : Prop :=
  ∃ L : ℝ, IsQuadrupleTransformationWith τ L

/-- Definitional equality for `IsQuadrupleTransformation`. -/
theorem isQuadrupleTransformation_def (τ : ℝ → ℝ) :
    IsQuadrupleTransformation τ = (∃ L : ℝ, IsQuadrupleTransformationWith τ L) :=
  rfl

/-- Unfolding characterization of `IsQuadrupleTransformation`. -/
@[simp, grind =]
theorem isQuadrupleTransformation_iff {τ : ℝ → ℝ} :
    IsQuadrupleTransformation τ ↔ ∃ L : ℝ, IsQuadrupleTransformationWith τ L :=
  Iff.rfl

/-- The set $\mathcal{T}$ of all quadruple transformations. -/
def quadrupleTransformationSet : Set (ℝ → ℝ) :=
  {τ | IsQuadrupleTransformation τ}

/-- Definitional equality for `quadrupleTransformationSet`. -/
theorem quadrupleTransformationSet_def :
    quadrupleTransformationSet = {τ | IsQuadrupleTransformation τ} :=
  rfl

/-- Membership characterization for `quadrupleTransformationSet`. -/
@[simp, grind =]
theorem mem_quadrupleTransformationSet_iff {τ : ℝ → ℝ} :
    τ ∈ quadrupleTransformationSet ↔ IsQuadrupleTransformation τ :=
  Iff.rfl

/-- The quadruple constant $L^*_\tau$ of $\tau$, defined as the infimum of all constants $L \ge 0$
witnessing `IsQuadrupleTransformationWith τ L`. -/
noncomputable def quadrupleConstant (τ : ℝ → ℝ) : ℝ :=
  sInf {L : ℝ | IsQuadrupleTransformationWith τ L}

/-- Definitional equality for `quadrupleConstant`. -/
theorem quadrupleConstant_def (τ : ℝ → ℝ) :
    quadrupleConstant τ = sInf {L : ℝ | IsQuadrupleTransformationWith τ L} :=
  rfl

end QuadrupleDef

/-! ### Constant Functions (`lmm:quadconst`) -/

section ConstantFunctions

/-- Every constant function is a quadruple transformation with constant $L = 0$. -/
theorem isQuadrupleTransformationWith_const (c : ℝ) :
    IsQuadrupleTransformationWith (Function.const ℝ c) 0 := by
  refine ⟨differentiableOn_const c, le_rfl, fun Q _ y z q p _ _ ↦ ?_⟩
  simp

/-- Every constant function is a quadruple transformation. -/
theorem isQuadrupleTransformation_const (c : ℝ) :
    IsQuadrupleTransformation (Function.const ℝ c) :=
  ⟨0, isQuadrupleTransformationWith_const c⟩

/-- The quadruple constant of any constant function is $0$. -/
@[simp]
theorem quadrupleConstant_const (c : ℝ) :
    quadrupleConstant (Function.const ℝ c) = 0 := by
  rw [quadrupleConstant_def]
  exact le_antisymm (csInf_le ⟨0, fun _ hL ↦ hL.2.1⟩ (isQuadrupleTransformationWith_const c))
    (le_csInf ⟨0, isQuadrupleTransformationWith_const c⟩ fun _ hL ↦ hL.2.1)

private lemma eq_of_isQuadrupleTransformationWith_zero_lt_two_mul {τ : ℝ → ℝ}
    (h : IsQuadrupleTransformationWith τ 0) {u v : ℝ} (hu : 0 < u) (hv0 : 0 < v)
    (hv2u : v < 2 * u) : τ v = τ u := by
  set α : ℝ := Real.arccos (1 - v ^ 2 / (2 * u ^ 2))
  have harg_le : 1 - v ^ 2 / (2 * u ^ 2) ≤ 1 := by
    have : 0 ≤ v ^ 2 / (2 * u ^ 2) := by positivity
    linarith
  have harg_ge : -1 < 1 - v ^ 2 / (2 * u ^ 2) := by
    have hlt : v ^ 2 < 4 * u ^ 2 := by nlinarith
    have hdiv : v ^ 2 / (2 * u ^ 2) < 2 := (div_lt_iff₀ (by positivity)).2 (by linarith)
    linarith
  have hcosα : Real.cos α = 1 - v ^ 2 / (2 * u ^ 2) := Real.cos_arccos harg_ge.le harg_le
  let hp : EuclideanSpace ℝ (Fin 2) := !₂[0, 0]
  let hy : EuclideanSpace ℝ (Fin 2) := !₂[u, 0]
  let hq : EuclideanSpace ℝ (Fin 2) := !₂[u / 2, Real.sqrt 3 / 2 * u]
  let hθ_pos : EuclideanSpace ℝ (Fin 2) :=
    !₂[u * Real.cos (Real.pi / 3 + α), u * Real.sin (Real.pi / 3 + α)]
  let hθ_neg : EuclideanSpace ℝ (Fin 2) :=
    !₂[u * Real.cos (Real.pi / 3 - α), u * Real.sin (Real.pi / 3 - α)]
  have hdp_y : dist hy hp = u := by
    change dist (!₂[u, 0] : EuclideanSpace ℝ (Fin 2)) !₂[0, 0] = u
    rw [dist_euclidean_fin2]; simp [hu.le]
  have hyq_dist : dist hy hq = u := by
    change dist (!₂[u, 0] : EuclideanSpace ℝ (Fin 2)) !₂[u / 2, Real.sqrt 3 / 2 * u] = u
    rw [dist_euclidean_fin2, show (u - u / 2) ^ 2 + (0 - Real.sqrt 3 / 2 * u) ^ 2 = u ^ 2 by
      calc _ = (1 + Real.sqrt 3 ^ 2) / 4 * u ^ 2 := by ring
        _ = (1 + 3) / 4 * u ^ 2 := by rw [Real.sq_sqrt (by norm_num)]
        _ = u ^ 2 := by ring, Real.sqrt_sq hu.le]
  have hsinα_ne : Real.sin α ≠ 0 := by
    intro h0
    have hcs1 : Real.cos α ^ 2 = 1 := by
      calc Real.cos α ^ 2 = Real.sin α ^ 2 + Real.cos α ^ 2 - Real.sin α ^ 2 := by ring
        _ = 1 - 0 ^ 2 := by rw [Real.sin_sq_add_cos_sq α, h0]
        _ = 1 := by ring
    rcases sq_eq_one_iff.1 hcs1 with hc | hc
    · have hdiv0 : v ^ 2 / (2 * u ^ 2) = 0 := by linarith [hcosα]
      exact hv0.ne' (sq_eq_zero_iff.1 ((div_eq_zero_iff.1 hdiv0).resolve_right (by positivity)))
    · linarith [hcosα]
  have hdist_circ (φ : ℝ) :
      dist (!₂[u * Real.cos φ, u * Real.sin φ] : EuclideanSpace ℝ (Fin 2)) hp = u := by
    change dist (!₂[u * Real.cos φ, u * Real.sin φ] : EuclideanSpace ℝ (Fin 2)) !₂[0, 0] = u
    rw [dist_euclidean_fin2, show (u * Real.cos φ - 0) ^ 2 + (u * Real.sin φ - 0) ^ 2 = u ^ 2 by
      linear_combination u ^ 2 * Real.cos_sq_add_sin_sq φ, Real.sqrt_sq hu.le]
  have hdist_q_circ (φ : ℝ) :
      dist (!₂[u * Real.cos φ, u * Real.sin φ] : EuclideanSpace ℝ (Fin 2)) hq ^ 2 =
        2 * u ^ 2 * (1 - Real.cos (φ - Real.pi / 3)) := by
    change dist (!₂[u * Real.cos φ, u * Real.sin φ] : EuclideanSpace ℝ (Fin 2))
      !₂[u / 2, Real.sqrt 3 / 2 * u] ^ 2 = 2 * u ^ 2 * (1 - Real.cos (φ - Real.pi / 3))
    rw [dist_euclidean_fin2, Real.sq_sqrt (by positivity),
      show Real.sqrt 3 / 2 * u = u * Real.sin (Real.pi / 3) by rw [Real.sin_pi_div_three]; ring,
      show u / 2 = u * Real.cos (Real.pi / 3) by rw [Real.cos_pi_div_three]; ring]
    have hsc := Real.cos_sub φ (Real.pi / 3)
    linear_combination u ^ 2 * Real.cos_sq_add_sin_sq φ +
      u ^ 2 * Real.cos_sq_add_sin_sq (Real.pi / 3) + 2 * u ^ 2 * hsc
  have hdist_pos : dist hθ_pos hq = v := by
    refine (sq_eq_sq₀ dist_nonneg hv0.le).1 ?_
    change dist (!₂[u * Real.cos (Real.pi / 3 + α),
        u * Real.sin (Real.pi / 3 + α)] : EuclideanSpace ℝ (Fin 2)) hq ^ 2 = v ^ 2
    rw [hdist_q_circ, show Real.pi / 3 + α - Real.pi / 3 = α by ring, hcosα]
    have hu2 : u ^ 2 ≠ 0 := pow_ne_zero 2 hu.ne'
    field_simp; ring
  have hdist_neg : dist hθ_neg hq = v := by
    refine (sq_eq_sq₀ dist_nonneg hv0.le).1 ?_
    change dist (!₂[u * Real.cos (Real.pi / 3 - α),
        u * Real.sin (Real.pi / 3 - α)] : EuclideanSpace ℝ (Fin 2)) hq ^ 2 = v ^ 2
    rw [hdist_q_circ, show Real.pi / 3 - α - Real.pi / 3 = -α by ring, Real.cos_neg, hcosα]
    have hu2 : u ^ 2 ≠ 0 := pow_ne_zero 2 hu.ne'
    field_simp; ring
  have hy_ne_p : hy ≠ hp := fin2_ne_of_zero (by linarith)
  have hy_ne_q : hy ≠ hq := fin2_ne_of_zero (by linarith)
  have hq_ne_p : hq ≠ hp := fin2_ne_of_zero (by linarith)
  have h_apply_for (z : EuclideanSpace ℝ (Fin 2)) (hzp : dist z hp = u) (hzq : dist z hq = v)
      (hyz : hy ≠ z) : τ v = τ u := by
    have hz_ne_p : z ≠ hp := fun heq ↦ hu.ne (by rwa [heq, dist_self] at hzp)
    have hz_ne_q : z ≠ hq := fun heq ↦ hv0.ne (by rwa [heq, dist_self] at hzq)
    have h1 := h.apply hyz hy_ne_q hy_ne_p hz_ne_q hz_ne_p hq_ne_p
      (isCosqQuadruple_of_innerProductSpace hy z hq hp)
    rw [hyq_dist, hdp_y, hzq, hzp] at h1
    have h2 := h.apply hq_ne_p hz_ne_q.symm hy_ne_q.symm hz_ne_p.symm hy_ne_p.symm hyz.symm
      (isCosqQuadruple_of_innerProductSpace hq hp z hy)
    rw [dist_comm hq z, dist_comm hq hy, dist_comm hp z, dist_comm hp hy,
      hzq, hyq_dist, hzp, hdp_y] at h2
    linarith
  by_cases hy_pos : hy = hθ_pos
  · refine h_apply_for hθ_neg (hdist_circ _) hdist_neg fun hy_neg ↦ ?_
    have h1 : Real.sin (Real.pi / 3 + α) = 0 := by
      have heq := congr_arg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) hy_pos
      change 0 = u * Real.sin (Real.pi / 3 + α) at heq
      exact (mul_eq_zero.1 heq.symm).resolve_left hu.ne'
    have h2 : Real.sin (Real.pi / 3 - α) = 0 := by
      have heq := congr_arg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) hy_neg
      change 0 = u * Real.sin (Real.pi / 3 - α) at heq
      exact (mul_eq_zero.1 heq.symm).resolve_left hu.ne'
    have hsum : Real.sin (Real.pi / 3 + α) - Real.sin (Real.pi / 3 - α) =
        2 * Real.cos (Real.pi / 3) * Real.sin α := by rw [Real.sin_add, Real.sin_sub]; ring
    rw [h1, h2, sub_self, Real.cos_pi_div_three] at hsum
    exact hsinα_ne (by linarith)
  · exact h_apply_for hθ_pos (hdist_circ _) hdist_pos hy_pos

/-- Any quadruple transformation with constant $L = 0$ is constant on $(0, \infty)$. -/
theorem exists_eqOn_const_of_isQuadrupleTransformationWith_zero {τ : ℝ → ℝ}
    (h : IsQuadrupleTransformationWith τ 0) :
    ∃ c : ℝ, Set.EqOn τ (Function.const ℝ c) (Set.Ioi 0) := by
  refine ⟨τ 1, fun x hx ↦ ?_⟩
  rw [Set.mem_Ioi] at hx; dsimp only [Function.const_apply]
  exact (eq_of_isQuadrupleTransformationWith_zero_lt_two_mul h (u := x + 1)
    (by linarith) hx (by linarith)).trans (eq_of_isQuadrupleTransformationWith_zero_lt_two_mul h
      (u := x + 1) (by linarith) one_pos (by linarith)).symm

end ConstantFunctions

/-! ### Monotonicity and Boundedness Below (`lmm:nondecreasing`) -/

section Nondecreasing

/-- For every quadruple transformation $\tau$ and every $x > 0$, $\tau'(x) \ge 0$. -/
theorem deriv_nonneg_of_isQuadrupleTransformation {τ : ℝ → ℝ}
    (hτ : IsQuadrupleTransformation τ) {x : ℝ} (hx : 0 < x) : 0 ≤ deriv τ x := by
  obtain ⟨L, hL⟩ := hτ
  rcases hL.2.1.eq_or_lt with rfl | hLpos
  · obtain ⟨c, hc⟩ := exists_eqOn_const_of_isQuadrupleTransformationWith_zero hL
    have hev : τ =ᶠ[𝓝 x] (fun _ ↦ c) :=
      Filter.eventually_of_mem (Ioi_mem_nhds hx) fun t ht ↦ hc ht
    rw [hev.deriv_eq, deriv_const]
  · set s : ℝ := x / Real.sqrt 2
    have hs : 0 < s := div_pos hx (Real.sqrt_pos.2 (by norm_num))
    let y : EuclideanSpace ℝ (Fin 2) := !₂[0, 0]
    let q : EuclideanSpace ℝ (Fin 2) := !₂[s, 0]
    let z : EuclideanSpace ℝ (Fin 2) := !₂[s, s]
    let p : EuclideanSpace ℝ (Fin 2) := !₂[0, s]
    have dyq : dist y q = s := by
      change dist (!₂[0, 0] : EuclideanSpace ℝ (Fin 2)) !₂[s, 0] = s
      rw [dist_euclidean_fin2]; simp [hs.le]
    have dyp : dist y p = s := by
      change dist (!₂[0, 0] : EuclideanSpace ℝ (Fin 2)) !₂[0, s] = s
      rw [dist_euclidean_fin2]; simp [hs.le]
    have dzq : dist z q = s := by
      change dist (!₂[s, s] : EuclideanSpace ℝ (Fin 2)) !₂[s, 0] = s
      rw [dist_euclidean_fin2]; simp [hs.le]
    have dzp : dist z p = s := by
      change dist (!₂[s, s] : EuclideanSpace ℝ (Fin 2)) !₂[0, s] = s
      rw [dist_euclidean_fin2]; simp [hs.le]
    have hdiag (a b : ℝ) (ha : a = 0 ∨ a = s) (hb : b = 0 ∨ b = s) :
        (a - (s - a)) ^ 2 + (b - (s - b)) ^ 2 = x ^ 2 := by
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
        · calc _ = 2 * (x / Real.sqrt 2) ^ 2 := by ring
            _ = 2 * (x ^ 2 / Real.sqrt 2 ^ 2) := by ring
            _ = 2 * (x ^ 2 / 2) := by rw [Real.sq_sqrt (by norm_num)]
            _ = x ^ 2 := by ring
    have dyz : dist y z = x := by
      change dist (!₂[0, 0] : EuclideanSpace ℝ (Fin 2)) !₂[s, s] = x
      rw [dist_euclidean_fin2]
      simpa using (congrArg Real.sqrt (hdiag 0 0 (Or.inl rfl) (Or.inl rfl))).trans
        (Real.sqrt_sq hx.le)
    have dqp : dist q p = x := by
      change dist (!₂[s, 0] : EuclideanSpace ℝ (Fin 2)) !₂[0, s] = x
      rw [dist_euclidean_fin2]
      simpa using (congrArg Real.sqrt (hdiag s 0 (Or.inr rfl) (Or.inl rfl))).trans
        (Real.sqrt_sq hx.le)
    have hineq := hL.apply (fin2_ne_of_zero hs.ne) (fin2_ne_of_zero hs.ne)
      (fin2_ne_of_one hs.ne) (fin2_ne_of_one hs.ne') (fin2_ne_of_zero hs.ne')
      (fin2_ne_of_zero hs.ne') (isCosqQuadruple_of_innerProductSpace y z q p)
    rw [dyq, dyp, dzq, dzp, dyz, dqp] at hineq
    exact nonneg_of_mul_nonneg_right (by linarith) (mul_pos hLpos hx)

/-- Every quadruple transformation is nondecreasing on $(0, \infty)$. -/
theorem monotoneOn_of_isQuadrupleTransformation {τ : ℝ → ℝ}
    (hτ : IsQuadrupleTransformation τ) : MonotoneOn τ (Set.Ioi 0) := by
  obtain ⟨L, hL⟩ := hτ
  refine monotoneOn_of_deriv_nonneg (convex_Ioi 0) hL.1.continuousOn ?_ ?_
  · rw [interior_Ioi]; exact hL.1
  · rw [interior_Ioi]; exact fun x hx ↦ deriv_nonneg_of_isQuadrupleTransformation ⟨L, hL⟩ hx

/-- Every quadruple transformation is bounded below on $(0, \infty)$. -/
theorem bddBelow_of_isQuadrupleTransformation {τ : ℝ → ℝ}
    (hτ : IsQuadrupleTransformation τ) : BddBelow (τ '' Set.Ioi 0) := by
  obtain ⟨L, hL⟩ := hτ
  have hmono : MonotoneOn τ (Set.Ioi 0) := monotoneOn_of_isQuadrupleTransformation ⟨L, hL⟩
  refine ⟨τ 1 - 2 * L * deriv τ 1, ?_⟩
  rintro _ ⟨ε, hε, rfl⟩
  rw [Set.mem_Ioi] at hε
  rcases le_or_gt 1 ε with h1ε | hε1
  · have hle : τ 1 ≤ τ ε := hmono (Set.mem_Ioi.2 one_pos) hε h1ε
    have hd1 : 0 ≤ deriv τ 1 := deriv_nonneg_of_isQuadrupleTransformation ⟨L, hL⟩ one_pos
    have : 0 ≤ 2 * L * deriv τ 1 := by positivity [hL.2.1]
    linarith
  · set c : ℝ := 1 - ε ^ 2 / 2
    have hc_le : c ≤ 1 := by
      have : 0 ≤ ε ^ 2 / 2 := by positivity
      linarith [show c = 1 - ε ^ 2 / 2 from rfl]
    have hc_ge : -1 < c := by
      have : ε ^ 2 < 1 := by nlinarith
      linarith [show c = 1 - ε ^ 2 / 2 from rfl]
    set α : ℝ := Real.arccos c
    have hcosα : Real.cos α = c := Real.cos_arccos hc_ge.le hc_le
    let y : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
    let z : EuclideanSpace ℝ (Fin 2) := !₂[0, 0]
    let q : EuclideanSpace ℝ (Fin 2) := !₂[-Real.sqrt 3 / 2, 1 / 2]
    let p : EuclideanSpace ℝ (Fin 2) := !₂[Real.sin α, Real.cos α]
    have dyq : dist y q = 1 := by
      change dist (!₂[0, 1] : EuclideanSpace ℝ (Fin 2)) !₂[-Real.sqrt 3 / 2, 1 / 2] = 1
      rw [dist_euclidean_fin2, show (0 - -Real.sqrt 3 / 2) ^ 2 + (1 - 1 / 2) ^ 2 = 1 by
        calc _ = Real.sqrt 3 ^ 2 / 4 + 1 / 4 := by ring
          _ = 3 / 4 + 1 / 4 := by rw [Real.sq_sqrt (by norm_num)]
          _ = 1 := by ring, Real.sqrt_one]
    have dzq : dist z q = 1 := by
      change dist (!₂[0, 0] : EuclideanSpace ℝ (Fin 2)) !₂[-Real.sqrt 3 / 2, 1 / 2] = 1
      rw [dist_euclidean_fin2, show (0 - -Real.sqrt 3 / 2) ^ 2 + (0 - 1 / 2) ^ 2 = 1 by
        calc _ = Real.sqrt 3 ^ 2 / 4 + 1 / 4 := by ring
          _ = 3 / 4 + 1 / 4 := by rw [Real.sq_sqrt (by norm_num)]
          _ = 1 := by ring, Real.sqrt_one]
    have dzp : dist z p = 1 := by
      change dist (!₂[0, 0] : EuclideanSpace ℝ (Fin 2)) !₂[Real.sin α, Real.cos α] = 1
      rw [dist_euclidean_fin2, show (0 - Real.sin α) ^ 2 + (0 - Real.cos α) ^ 2 = 1 by
        linear_combination Real.sin_sq_add_cos_sq α, Real.sqrt_one]
    have dyz : dist y z = 1 := by
      change dist (!₂[0, 1] : EuclideanSpace ℝ (Fin 2)) !₂[0, 0] = 1
      rw [dist_euclidean_fin2]; norm_num
    have dyp : dist y p = ε := by
      change dist (!₂[0, 1] : EuclideanSpace ℝ (Fin 2)) !₂[Real.sin α, Real.cos α] = ε
      rw [dist_euclidean_fin2, show (0 - Real.sin α) ^ 2 + (1 - Real.cos α) ^ 2 = ε ^ 2 by
        calc _ = (Real.sin α ^ 2 + Real.cos α ^ 2) + 1 - 2 * Real.cos α := by ring
          _ = 1 + 1 - 2 * c := by rw [Real.sin_sq_add_cos_sq α, hcosα]
          _ = ε ^ 2 := by dsimp [c]; ring, Real.sqrt_sq hε.le]
    have dqp_le : dist q p ≤ 2 := by
      have htri := dist_triangle q z p
      rw [dist_comm q z, dzq, dzp] at htri
      linarith
    have hsinα_pos : 0 < Real.sin α := by
      have hc_lt1 : c < 1 := by
        have : 0 < ε ^ 2 / 2 := by positivity
        linarith [show c = 1 - ε ^ 2 / 2 from rfl]
      have hsin_sq_pos : 0 < Real.sin α ^ 2 := by
        rw [Real.sin_sq, hcosα]; nlinarith
      have hsin_nn : 0 ≤ Real.sin α :=
        Real.sin_nonneg_of_nonneg_of_le_pi (Real.arccos_nonneg c) (Real.arccos_le_pi c)
      exact lt_of_le_of_ne hsin_nn fun h0 ↦ by rw [← h0] at hsin_sq_pos; norm_num at hsin_sq_pos
    have hyp : y ≠ p := fun h ↦ by rw [h, dist_self] at dyp; exact hε.ne dyp
    have hzp : z ≠ p := fun h ↦ by rw [h, dist_self] at dzp; norm_num at dzp
    have hqp : q ≠ p := by
      refine fin2_ne_of_zero ?_
      have : 0 < Real.sqrt 3 / 2 := by positivity
      linarith
    have hineq := hL.apply (fin2_ne_of_one (by norm_num)) (fin2_ne_of_one (by norm_num))
      hyp (fin2_ne_of_one (by norm_num)) hzp hqp
      (isCosqQuadruple_of_innerProductSpace y z q p)
    rw [dyq, dyp, dzq, dzp, dyz] at hineq
    have hd1 : 0 ≤ deriv τ 1 := deriv_nonneg_of_isQuadrupleTransformation ⟨L, hL⟩ one_pos
    have h1 : L * dist q p ≤ L * 2 := mul_le_mul_of_nonneg_left dqp_le hL.2.1
    have hrhs : L * dist q p * deriv τ 1 ≤ 2 * L * deriv τ 1 := by
      calc L * dist q p * deriv τ 1 ≤ (L * 2) * deriv τ 1 := mul_le_mul_of_nonneg_right h1 hd1
        _ = 2 * L * deriv τ 1 := by ring
    linarith

/-- For every quadruple transformation $\tau$, $\inf_{x \in (0, \infty)} \tau(x) > -\infty$ in
`EReal`. -/
theorem bot_lt_iInf_of_isQuadrupleTransformation {τ : ℝ → ℝ}
    (hτ : IsQuadrupleTransformation τ) :
    (⊥ : EReal) < ⨅ x ∈ Set.Ioi (0 : ℝ), (τ x : EReal) := by
  obtain ⟨m, hm⟩ := bddBelow_of_isQuadrupleTransformation hτ
  have hle : (m : EReal) ≤ ⨅ x ∈ Set.Ioi (0 : ℝ), (τ x : EReal) :=
    le_iInf fun x ↦ le_iInf fun hx ↦ EReal.coe_le_coe_iff.2 (hm ⟨x, hx, rfl⟩)
  exact lt_of_lt_of_le (EReal.bot_lt_coe m) hle

end Nondecreasing

/-! ### Well-Definedness of $L^*_\tau$ and Basic Examples ($\tau_1, \tau_2$) -/

section WellDefinedness

/-- For any quadruple transformation $\tau$, the set of admissible constants $L \ge 0$ is closed,
so `quadrupleConstant τ` is its least element. -/
theorem isLeast_quadrupleConstant {τ : ℝ → ℝ} (hτ : IsQuadrupleTransformation τ) :
    IsLeast {L : ℝ | IsQuadrupleTransformationWith τ L} (quadrupleConstant τ) := by
  have hne : {L : ℝ | IsQuadrupleTransformationWith τ L}.Nonempty := hτ
  have hbdd : BddBelow {L : ℝ | IsQuadrupleTransformationWith τ L} := ⟨0, fun _ hL ↦ hL.2.1⟩
  have hclosed : IsClosed {L : ℝ | IsQuadrupleTransformationWith τ L} := by
    obtain ⟨L₀, hL₀⟩ := hτ
    have hdiff : DifferentiableOn ℝ τ (Set.Ioi 0) := hL₀.1
    have heq : {L : ℝ | IsQuadrupleTransformationWith τ L} =
        Set.Ici 0 ∩ ⋂ (Q : Type) (_ : MetricSpace Q) (y : Q) (z : Q) (q : Q) (p : Q)
          (_ : Function.Injective ![y, z, q, p])
          (_ : dist y q ^ 2 - dist y p ^ 2 - dist z q ^ 2 + dist z p ^ 2 ≤
            2 * dist q p * dist y z),
          {L : ℝ | τ (dist y q) - τ (dist y p) - τ (dist z q) + τ (dist z p) ≤
            L * dist q p * deriv τ (dist y z)} := by
      ext L
      simp only [Set.mem_ofPred_eq, isQuadrupleTransformationWith_iff, Set.mem_inter_iff,
        Set.mem_Ici, Set.mem_iInter, hdiff, true_and]
    rw [heq]
    refine isClosed_Ici.inter (isClosed_iInter fun Q ↦ isClosed_iInter fun _ ↦
      isClosed_iInter fun y ↦ isClosed_iInter fun z ↦ isClosed_iInter fun q ↦
      isClosed_iInter fun p ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ ?_)
    exact isClosed_le continuous_const ((continuous_id.mul continuous_const).mul continuous_const)
  rw [quadrupleConstant_def]
  exact hclosed.isLeast_csInf hne hbdd

/-- The quadruple constant $L^*_\tau$ itself is an admissible constant for $\tau$. -/
theorem isQuadrupleTransformationWith_quadrupleConstant {τ : ℝ → ℝ}
    (hτ : IsQuadrupleTransformation τ) :
    IsQuadrupleTransformationWith τ (quadrupleConstant τ) :=
  (isLeast_quadrupleConstant hτ).1

/-- Any admissible constant $L$ for $\tau$ satisfies $L^*_\tau \le L$. -/
theorem quadrupleConstant_le {τ : ℝ → ℝ} {L : ℝ} (h : IsQuadrupleTransformationWith τ L) :
    quadrupleConstant τ ≤ L :=
  (isLeast_quadrupleConstant ⟨L, h⟩).2 h

/-- Monotonicity of `IsQuadrupleTransformationWith` in the constant $L$. -/
theorem IsQuadrupleTransformationWith.mono {τ : ℝ → ℝ} {L₁ L₂ : ℝ}
    (h : IsQuadrupleTransformationWith τ L₁) (hL : L₁ ≤ L₂) :
    IsQuadrupleTransformationWith τ L₂ := by
  refine ⟨h.1, h.2.1.trans hL, fun Q _ y z q p hinj hcosq ↦ ?_⟩
  obtain ⟨hyz, hyq, hyp, hzq, hzp, hqp⟩ := injective_vec4_iff.1 hinj
  have hd_nn : 0 ≤ deriv τ (dist y z) :=
    deriv_nonneg_of_isQuadrupleTransformation ⟨L₁, h⟩ (dist_pos.2 hyz)
  have hmul : L₁ * dist q p * deriv τ (dist y z) ≤ L₂ * dist q p * deriv τ (dist y z) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hL dist_nonneg) hd_nn
  exact (h.apply hyz hyq hyp hzq hzp hqp hcosq).trans hmul

/-- The quadruple constant of any quadruple transformation is nonnegative. -/
theorem quadrupleConstant_nonneg {τ : ℝ → ℝ} (hτ : IsQuadrupleTransformation τ) :
    0 ≤ quadrupleConstant τ :=
  (isQuadrupleTransformationWith_quadrupleConstant hτ).2.1

/-- The identity function $\tau_1(x) = x$ is a quadruple transformation with constant $2$. -/
theorem isQuadrupleTransformationWith_id : IsQuadrupleTransformationWith id 2 := by
  refine ⟨differentiableOn_id, by norm_num, fun Q _ y z q p _ _ ↦ ?_⟩
  simpa [deriv_id''] using dist_sub_dist_sub_dist_add_dist_le_two_mul y z q p

/-- The identity function $\tau_1(x) = x$ is a quadruple transformation. -/
theorem isQuadrupleTransformation_id : IsQuadrupleTransformation id :=
  ⟨2, isQuadrupleTransformationWith_id⟩

private lemma apply_real_2_neg1_0_1 {τ : ℝ → ℝ} {L : ℝ}
    (h : IsQuadrupleTransformationWith τ L) :
    τ 2 - τ 1 - τ 1 + τ 2 ≤ L * deriv τ 3 := by
  have hcosq : dist (2 : ℝ) 0 ^ 2 - dist (2 : ℝ) 1 ^ 2 -
      dist (-1 : ℝ) 0 ^ 2 + dist (-1 : ℝ) 1 ^ 2 ≤ 2 * dist (0 : ℝ) 1 * dist (2 : ℝ) (-1) := by
    norm_num [Real.dist_eq]
  have hineq := h.apply (Q := ℝ) (y := (2 : ℝ)) (z := (-1 : ℝ)) (q := (0 : ℝ)) (p := (1 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hcosq
  simp only [Real.dist_eq] at hineq
  norm_num at hineq
  exact hineq

/-- The quadruple constant of the identity function $\tau_1(x) = x$ is $2$. -/
theorem quadrupleConstant_id : quadrupleConstant id = 2 := by
  refine le_antisymm (quadrupleConstant_le isQuadrupleTransformationWith_id) ?_
  have hineq := apply_real_2_neg1_0_1
    (isQuadrupleTransformationWith_quadrupleConstant isQuadrupleTransformation_id)
  have hd : deriv id (3 : ℝ) = 1 := deriv_id 3
  rw [hd] at hineq
  simp only [id_eq] at hineq
  linarith

/-- The square function $\tau_2(x) = x^2$ is a quadruple transformation with constant $1$. -/
theorem isQuadrupleTransformationWith_sq :
    IsQuadrupleTransformationWith (fun x : ℝ ↦ x ^ 2) 1 := by
  refine ⟨differentiableOn_pow 2, zero_le_one, fun Q _ y z q p _ hcosq ↦ ?_⟩
  have hd := (hasDerivAt_pow 2 (dist y z)).deriv
  have hderiv : deriv (fun x : ℝ ↦ x ^ 2) (dist y z) = 2 * dist y z := by simp [hd]
  rw [hderiv]
  linarith

/-- The square function $\tau_2(x) = x^2$ is a quadruple transformation. -/
theorem isQuadrupleTransformation_sq :
    IsQuadrupleTransformation (fun x : ℝ ↦ x ^ 2) :=
  ⟨1, isQuadrupleTransformationWith_sq⟩

/-- The quadruple constant of the square function $\tau_2(x) = x^2$ is $1$. -/
theorem quadrupleConstant_sq : quadrupleConstant (fun x : ℝ ↦ x ^ 2) = 1 := by
  refine le_antisymm (quadrupleConstant_le isQuadrupleTransformationWith_sq) ?_
  have hineq := apply_real_2_neg1_0_1
    (isQuadrupleTransformationWith_quadrupleConstant isQuadrupleTransformation_sq)
  have hd0 := (hasDerivAt_pow 2 (3 : ℝ)).deriv
  have hd : deriv (fun x : ℝ ↦ x ^ 2) 3 = 6 := by simp [hd0]; norm_num
  rw [hd] at hineq
  linarith

end WellDefinedness

/-! ### Extension of $\tau \in \mathcal{T}$ to $0$ (`quadruple.tex:175`) -/

section ExtendZero

/-- Extension of $\tau$ to $0$ via the right limit $\tau(0) := \lim_{x \searrow 0} \tau(x)$. -/
noncomputable def quadrupleExtendZero (τ : ℝ → ℝ) (x : ℝ) : ℝ :=
  if x = 0 then limUnder (𝓝[>] (0 : ℝ)) τ else τ x

/-- Definitional equality for `quadrupleExtendZero`. -/
theorem quadrupleExtendZero_def (τ : ℝ → ℝ) (x : ℝ) :
    quadrupleExtendZero τ x = if x = 0 then limUnder (𝓝[>] (0 : ℝ)) τ else τ x :=
  rfl

/-- Evaluation of `quadrupleExtendZero` at $0$. -/
@[simp, grind =]
theorem quadrupleExtendZero_zero (τ : ℝ → ℝ) :
    quadrupleExtendZero τ 0 = limUnder (𝓝[>] (0 : ℝ)) τ := by
  simp [quadrupleExtendZero_def]

/-- Evaluation of `quadrupleExtendZero` away from $0$. -/
@[simp, grind =]
theorem quadrupleExtendZero_of_ne_zero (τ : ℝ → ℝ) {x : ℝ} (hx : x ≠ 0) :
    quadrupleExtendZero τ x = τ x := by
  simp [quadrupleExtendZero_def, hx]

/-- Evaluation of `quadrupleExtendZero` for strictly positive arguments. -/
@[simp, grind =]
theorem quadrupleExtendZero_of_pos (τ : ℝ → ℝ) {x : ℝ} (hx : 0 < x) :
    quadrupleExtendZero τ x = τ x :=
  quadrupleExtendZero_of_ne_zero τ hx.ne'

/-- Extension of $\tau'$ to $0$ via $\tau'(0) := \liminf_{x \searrow 0} \tau'(x)$. -/
noncomputable def quadrupleDerivExtendZero (τ : ℝ → ℝ) (x : ℝ) : ℝ :=
  if x = 0 then Filter.liminf (deriv τ) (𝓝[>] 0) else deriv τ x

/-- Definitional equality for `quadrupleDerivExtendZero`. -/
theorem quadrupleDerivExtendZero_def (τ : ℝ → ℝ) (x : ℝ) :
    quadrupleDerivExtendZero τ x = if x = 0 then Filter.liminf (deriv τ) (𝓝[>] 0) else deriv τ x :=
  rfl

/-- Evaluation of `quadrupleDerivExtendZero` at $0$. -/
@[simp, grind =]
theorem quadrupleDerivExtendZero_zero (τ : ℝ → ℝ) :
    quadrupleDerivExtendZero τ 0 = Filter.liminf (deriv τ) (𝓝[>] 0) := by
  simp [quadrupleDerivExtendZero_def]

/-- Evaluation of `quadrupleDerivExtendZero` away from $0$. -/
@[simp, grind =]
theorem quadrupleDerivExtendZero_of_ne_zero (τ : ℝ → ℝ) {x : ℝ} (hx : x ≠ 0) :
    quadrupleDerivExtendZero τ x = deriv τ x := by
  simp [quadrupleDerivExtendZero_def, hx]

/-- Evaluation of `quadrupleDerivExtendZero` for strictly positive arguments. -/
@[simp, grind =]
theorem quadrupleDerivExtendZero_of_pos (τ : ℝ → ℝ) {x : ℝ} (hx : 0 < x) :
    quadrupleDerivExtendZero τ x = deriv τ x :=
  quadrupleDerivExtendZero_of_ne_zero τ hx.ne'

/-- For every quadruple transformation $\tau$, $\tau(x) \to \tau_0(0)$ as $x \searrow 0$. -/
theorem tendsto_quadrupleExtendZero_zero {τ : ℝ → ℝ} (hτ : IsQuadrupleTransformation τ) :
    Tendsto τ (𝓝[>] 0) (𝓝 (quadrupleExtendZero τ 0)) := by
  have hmono : MonotoneOn τ (Set.Ioi 0) := monotoneOn_of_isQuadrupleTransformation hτ
  have hbdd : BddBelow (τ '' Set.Ioi 0) := bddBelow_of_isQuadrupleTransformation hτ
  have hsub : Set.Ioo (0 : ℝ) 1 ⊆ Set.Ioi 0 := fun _ h ↦ h.1
  have ht : Tendsto τ (𝓝[>] 0) (𝓝 (sInf (τ '' Set.Ioo 0 1))) :=
    MonotoneOn.tendsto_nhdsWithin_Ioo_right ⟨1 / 2, by norm_num, by norm_num⟩
      (hmono.mono hsub) (hbdd.mono (Set.image_mono hsub))
  rw [quadrupleExtendZero_zero]
  exact tendsto_nhds_limUnder ⟨_, ht⟩

/-- Monotonicity of `quadrupleExtendZero τ` on $[0, \infty)$ for any quadruple
transformation $\tau$. -/
theorem monotoneOn_quadrupleExtendZero_Ici {τ : ℝ → ℝ} (hτ : IsQuadrupleTransformation τ) :
    MonotoneOn (quadrupleExtendZero τ) (Set.Ici 0) := by
  intro x hx y hy hxy
  rw [Set.mem_Ici] at hx hy
  rcases hx.eq_or_lt with rfl | hxpos
  · rcases hy.eq_or_lt with rfl | hypos
    · exact le_rfl
    · rw [quadrupleExtendZero_zero, quadrupleExtendZero_of_pos τ hypos]
      have ht := tendsto_quadrupleExtendZero_zero hτ
      rw [quadrupleExtendZero_zero] at ht
      have hmono := monotoneOn_of_isQuadrupleTransformation hτ
      refine le_of_tendsto ht ?_
      filter_upwards [Ioo_mem_nhdsGT hypos] with z hz
      exact hmono hz.1 hypos hz.2.le
  · have hypos : 0 < y := hxpos.trans_le hxy
    rw [quadrupleExtendZero_of_pos τ hxpos, quadrupleExtendZero_of_pos τ hypos]
    exact monotoneOn_of_isQuadrupleTransformation hτ hxpos hypos hxy

private lemma tendsto_sub_div_nhdsGT_zero_of_differentiableOn {τ : ℝ → ℝ}
    (hdiff : DifferentiableOn ℝ τ (Set.Ioi 0)) {w : ℝ} (hw : 0 < w) :
    Tendsto (fun t : ℝ ↦ (τ w - τ (w - t)) / t) (𝓝[>] 0) (𝓝 (deriv τ w)) := by
  have hderiv : HasDerivAt τ (deriv τ w) w :=
    (hdiff w hw).differentiableAt (Ioi_mem_nhds hw) |>.hasDerivAt
  have ht0 : Tendsto (fun t : ℝ ↦ w - t) (𝓝[>] (0 : ℝ)) (𝓝[<] w) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have hcont : Tendsto (fun t : ℝ ↦ w - t) (𝓝 (0 : ℝ)) (𝓝 (w - 0)) :=
        (continuous_const.sub continuous_id).continuousAt.tendsto
      rw [sub_zero] at hcont
      exact hcont.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact sub_lt_self w (Set.mem_Ioi.1 ht)
  have hts' : Tendsto (slope τ w ∘ (fun t : ℝ ↦ w - t)) (𝓝[>] (0 : ℝ)) (𝓝 (deriv τ w)) :=
    hderiv.tendsto_slope.comp (ht0.mono_right (nhdsLT_le_nhdsNE w))
  refine hts'.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0' : (t : ℝ) ≠ 0 := ne_of_gt (Set.mem_Ioi.1 ht)
  simp only [Function.comp_apply, slope_def_field]
  have hsub : w - t - w = -t := by ring
  rw [hsub]; field_simp; ring

/-- For any quadruple transformation $\tau$, $\tau'(u)$ is uniformly bounded on $(0, 1)$, so
$\tau'$ is bounded above along $\mathcal{N}_>(0)$. -/
theorem isBoundedUnder_deriv_nhdsGT_zero {τ : ℝ → ℝ} (hτ : IsQuadrupleTransformation τ) :
    Filter.IsBoundedUnder (· ≤ ·) (𝓝[>] 0) (deriv τ) := by
  obtain ⟨L, hL⟩ := hτ
  refine ⟨L * deriv τ 1, ?_⟩
  rw [Filter.eventually_map]
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with u hu
  have hu0 : 0 < u := hu.1
  have hu1 : u < 1 := hu.2
  have hbound (ε : ℝ) (hε0 : 0 < ε) (hεu : ε < u) (hε1 : ε < 1 - u) :
      (τ u - τ (u - ε)) / ε ≤ L * deriv τ 1 := by
    have hcosq : dist (u : ℝ) 0 ^ 2 - dist (u : ℝ) ε ^ 2 -
        dist (-(1 - u) : ℝ) 0 ^ 2 + dist (-(1 - u) : ℝ) ε ^ 2 ≤
        2 * dist (0 : ℝ) ε * dist (u : ℝ) (-(1 - u)) := by
      simp only [Real.dist_eq, sub_zero, zero_sub, abs_neg]
      have h1m : |1 - u| = 1 - u := abs_of_pos (by linarith)
      have h1me : |-(1 - u) - ε| = 1 - u + ε := by rw [abs_of_neg (by linarith)]; ring
      have h1u : |u - -(1 - u)| = 1 := by rw [show u - -(1 - u) = 1 by ring, abs_one]
      rw [abs_of_pos hu0, abs_of_pos (sub_pos.2 hεu), h1m, h1me, abs_of_pos hε0, h1u]
      ring_nf; nlinarith
    have hineq := hL.apply (Q := ℝ) (y := u) (z := -(1 - u)) (q := 0) (p := ε)
      (by linarith) hu0.ne' (by linarith) (by linarith) (by linarith) hε0.ne hcosq
    simp only [Real.dist_eq, sub_zero, zero_sub, abs_neg] at hineq
    have h1m : |1 - u| = 1 - u := abs_of_pos (by linarith)
    have h1me : |-(1 - u) - ε| = 1 - u + ε := by rw [abs_of_neg (by linarith)]; ring
    have h1u : |u - -(1 - u)| = 1 := by rw [show u - -(1 - u) = 1 by ring, abs_one]
    rw [abs_of_pos hu0, abs_of_pos (sub_pos.2 hεu), h1m, h1me, abs_of_pos hε0, h1u] at hineq
    have hle_z := monotoneOn_of_isQuadrupleTransformation ⟨L, hL⟩
      (Set.mem_Ioi.2 (by linarith : 0 < 1 - u))
      (Set.mem_Ioi.2 (by linarith : 0 < 1 - u + ε)) (by linarith)
    have hdiff_le : τ u - τ (u - ε) ≤ L * ε * deriv τ 1 := by linarith
    rw [div_le_iff₀ hε0]
    linarith
  refine le_of_tendsto (tendsto_sub_div_nhdsGT_zero_of_differentiableOn hL.1 hu0) ?_
  filter_upwards [Ioo_mem_nhdsGT (lt_min hu0 (sub_pos.2 hu1))] with ε hε
  exact hbound ε hε.1 (hε.2.trans_le (min_le_left _ _)) (hε.2.trans_le (min_le_right _ _))

/-- Along $\mathcal{N}_>(0)$, `deriv τ` is cobounded below (for `liminf`) whenever $\tau$ is a
quadruple transformation. -/
theorem isCoboundedUnder_deriv_nhdsGT_zero {τ : ℝ → ℝ} (hτ : IsQuadrupleTransformation τ) :
    Filter.IsCoboundedUnder (· ≥ ·) (𝓝[>] 0) (deriv τ) :=
  (isBoundedUnder_deriv_nhdsGT_zero hτ).isCoboundedUnder_ge

/-- For every quadruple transformation $\tau$,
$\tau'_0(0) = \liminf_{x \searrow 0} \tau'(x) \ge 0$. -/
theorem quadrupleDerivExtendZero_zero_nonneg {τ : ℝ → ℝ} (hτ : IsQuadrupleTransformation τ) :
    0 ≤ quadrupleDerivExtendZero τ 0 := by
  rw [quadrupleDerivExtendZero_zero]
  refine Filter.le_liminf_of_le (isCoboundedUnder_deriv_nhdsGT_zero hτ) ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  exact deriv_nonneg_of_isQuadrupleTransformation hτ (Set.mem_Ioi.1 hu)

/-- Nonnegativity of `quadrupleDerivExtendZero τ x` for all $x \ge 0$. -/
theorem quadrupleDerivExtendZero_nonneg {τ : ℝ → ℝ} (hτ : IsQuadrupleTransformation τ)
    {x : ℝ} (hx : 0 ≤ x) : 0 ≤ quadrupleDerivExtendZero τ x := by
  rcases hx.eq_or_lt with rfl | hxpos
  · exact quadrupleDerivExtendZero_zero_nonneg hτ
  · rw [quadrupleDerivExtendZero_of_pos τ hxpos]
    exact deriv_nonneg_of_isQuadrupleTransformation hτ hxpos

private lemma exists_three_point_euclidean_fin2 {Q : Type*} [PseudoMetricSpace Q] (y q p : Q) :
    ∃ (ey eq ep : EuclideanSpace ℝ (Fin 2)),
      dist ey ep = dist y p ∧ dist eq ep = dist q p ∧ dist ey eq = dist y q := by
  obtain ⟨ι, hι⟩ := exists_isometry_three_point_euclidean y q p
  refine ⟨ι ⟨y, by simp⟩, ι ⟨q, by simp⟩, ι ⟨p, by simp⟩, ?_, ?_, ?_⟩
  · simpa [Subtype.dist_eq] using hι.dist_eq ⟨y, by simp⟩ ⟨p, by simp⟩
  · simpa [Subtype.dist_eq] using hι.dist_eq ⟨q, by simp⟩ ⟨p, by simp⟩
  · simpa [Subtype.dist_eq] using hι.dist_eq ⟨y, by simp⟩ ⟨q, by simp⟩

private lemma exists_distinct_seq_in_euclidean_fin2 (y₀ z₀ q₀ p₀ : EuclideanSpace ℝ (Fin 2))
    (hyz : y₀ ≠ z₀) :
    ∃ qseq pseq : ℕ → EuclideanSpace ℝ (Fin 2),
      Tendsto qseq atTop (𝓝 q₀) ∧ Tendsto pseq atTop (𝓝 p₀) ∧
      ∀ n : ℕ, y₀ ≠ z₀ ∧ y₀ ≠ qseq n ∧ y₀ ≠ pseq n ∧
        z₀ ≠ qseq n ∧ z₀ ≠ pseq n ∧ qseq n ≠ pseq n := by
  let dir : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  have hdir : dir ≠ 0 := by
    intro h
    have heq := congr_arg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) h
    change (1 : ℝ) = 0 at heq
    exact one_ne_zero heq
  have pick_avoid (x₀ : EuclideanSpace ℝ (Fin 2)) (T : Finset (EuclideanSpace ℝ (Fin 2)))
      (n : ℕ) : ∃ v : EuclideanSpace ℝ (Fin 2), v ∉ T ∧ dist v x₀ < 1 / (n + 1 : ℝ) := by
    let f : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ x₀ + t • dir
    have hinj : Function.Injective f := fun a b hab ↦ by
      have h0 : (a - b) • dir = 0 := by rw [sub_smul, sub_eq_zero]; exact add_left_cancel hab
      exact (smul_eq_zero.1 h0).elim sub_eq_zero.1 (fun hd ↦ absurd hd hdir)
    have hinf_im : (f '' Set.Ioo (0 : ℝ) (1 / ((n + 1 : ℝ) * ‖dir‖ + 1))).Infinite :=
      (Set.Ioo_infinite (by positivity)).image hinj.injOn
    obtain ⟨v, ⟨t, ht, rfl⟩, hvT⟩ := (hinf_im.sdiff T.finite_toSet).nonempty
    refine ⟨f t, hvT, ?_⟩
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht.1]
    have hpos : (0 : ℝ) < (n + 1 : ℝ) * ‖dir‖ + 1 := by positivity
    calc t * ‖dir‖ < (1 / ((n + 1 : ℝ) * ‖dir‖ + 1)) * ‖dir‖ :=
          mul_lt_mul_of_pos_right ht.2 (norm_pos_iff.2 hdir)
      _ = ‖dir‖ / ((n + 1 : ℝ) * ‖dir‖ + 1) := by ring
      _ < 1 / (n + 1 : ℝ) := by rw [div_lt_div_iff₀ hpos (by positivity)]; linarith
  choose qseq hq_mem hq_dist using fun n ↦ pick_avoid q₀ {y₀, z₀} n
  choose pseq hp_mem hp_dist using fun n ↦ pick_avoid p₀ {y₀, z₀, qseq n} n
  have ht_conv (x₀ : EuclideanSpace ℝ (Fin 2)) {seq : ℕ → EuclideanSpace ℝ (Fin 2)}
      (hseq : ∀ n : ℕ, dist (seq n) x₀ < 1 / (n + 1 : ℝ)) : Tendsto seq atTop (𝓝 x₀) := by
    rw [Metric.tendsto_atTop]
    intro ε hε; obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun n hn ↦ (hseq n).trans_le ((one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.add_le_add_right hn 1)).trans hN.le)⟩
  refine ⟨qseq, pseq, ht_conv q₀ hq_dist, ht_conv p₀ hp_dist, fun n ↦ ?_⟩
  have hq1 := hq_mem n; have hp1 := hp_mem n
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hq1 hp1
  exact ⟨hyz, Ne.symm hq1.1, Ne.symm hp1.1, Ne.symm hq1.2, Ne.symm hp1.2.1, Ne.symm hp1.2.2⟩

private lemma continuousOn_quadrupleExtendZero_Ici {τ : ℝ → ℝ}
    (hτ : IsQuadrupleTransformation τ) : ContinuousOn (quadrupleExtendZero τ) (Set.Ici 0) := by
  obtain ⟨L, hL⟩ := hτ; intro x hx; rw [Set.mem_Ici] at hx
  rcases hx.eq_or_lt with rfl | hxpos
  · have ht := tendsto_quadrupleExtendZero_zero ⟨L, hL⟩
    have hinsert : Set.Ici (0 : ℝ) = insert 0 (Set.Ioi 0) := by
      ext y; simp [le_iff_lt_or_eq, eq_comm]
    rw [ContinuousWithinAt, hinsert, nhdsWithin_insert]
    refine tendsto_sup.2 ⟨by rw [tendsto_pure_left]; exact fun s hs ↦ mem_of_mem_nhds hs,
      ht.congr' ?_⟩
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact (quadrupleExtendZero_of_pos τ hz).symm
  · have hcont := hL.1.continuousOn.continuousAt (Ioi_mem_nhds hxpos)
    have hev : quadrupleExtendZero τ =ᶠ[𝓝 x] τ :=
      Filter.eventually_of_mem (Ioi_mem_nhds hxpos) fun z hz ↦ quadrupleExtendZero_of_pos τ hz
    exact (hcont.congr hev.symm).continuousWithinAt

/-- Extension of the quadruple inequality to $0$: for any metric space
$(Q, d)$, any quadruple $y, z, q, p \in Q$ (not necessarily pairwise distinct) satisfying the
four-point cosq condition, and any `IsQuadrupleTransformationWith τ L`, the zero-extended function
`quadrupleExtendZero τ` and derivative `quadrupleDerivExtendZero τ` satisfy the quadruple
inequality. -/
theorem IsQuadrupleTransformationWith.apply_extendZero {τ : ℝ → ℝ} {L : ℝ}
    (hL : IsQuadrupleTransformationWith τ L) {Q : Type*} [MetricSpace Q] (y z q p : Q)
    (hcosq : dist y q ^ 2 - dist y p ^ 2 - dist z q ^ 2 + dist z p ^ 2 ≤
      2 * dist q p * dist y z) :
    quadrupleExtendZero τ (dist y q) - quadrupleExtendZero τ (dist y p) -
      quadrupleExtendZero τ (dist z q) + quadrupleExtendZero τ (dist z p) ≤
      L * dist q p * quadrupleDerivExtendZero τ (dist y z) := by
  have hτ : IsQuadrupleTransformation τ := ⟨L, hL⟩
  by_cases hyz : y = z
  · subst hyz; simp only [dist_self]
    have h1 : 0 ≤ L := hL.2.1; have h2 : 0 ≤ dist q p := dist_nonneg
    have h3 : 0 ≤ quadrupleDerivExtendZero τ 0 := quadrupleDerivExtendZero_zero_nonneg hτ
    linarith [show 0 ≤ L * dist q p * quadrupleDerivExtendZero τ 0 by positivity]
  by_cases hdistinct : y ≠ z ∧ y ≠ q ∧ y ≠ p ∧ z ≠ q ∧ z ≠ p ∧ q ≠ p
  · rw [quadrupleExtendZero_of_ne_zero τ (dist_ne_zero.2 hdistinct.2.1),
      quadrupleExtendZero_of_ne_zero τ (dist_ne_zero.2 hdistinct.2.2.1),
      quadrupleExtendZero_of_ne_zero τ (dist_ne_zero.2 hdistinct.2.2.2.1),
      quadrupleExtendZero_of_ne_zero τ (dist_ne_zero.2 hdistinct.2.2.2.2.1),
      quadrupleDerivExtendZero_of_ne_zero τ (dist_ne_zero.2 hyz)]
    exact hL.apply hdistinct.1 hdistinct.2.1 hdistinct.2.2.1 hdistinct.2.2.2.1
      hdistinct.2.2.2.2.1 hdistinct.2.2.2.2.2 hcosq
  · have h3 : ∃ y₀ z₀ q₀ p₀ : EuclideanSpace ℝ (Fin 2),
        dist y₀ q₀ = dist y q ∧ dist y₀ p₀ = dist y p ∧ dist z₀ q₀ = dist z q ∧
        dist z₀ p₀ = dist z p ∧ dist y₀ z₀ = dist y z ∧ dist q₀ p₀ = dist q p := by
      simp only [not_and_or, not_ne_iff] at hdistinct
      rcases hdistinct with rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd rfl hyz
      · obtain ⟨ey, ez, ep, hyp_e, hzp_e, hyz_e⟩ := exists_three_point_euclidean_fin2 y z p
        exact ⟨ey, ez, ey, ep, by rw [dist_self, dist_self], hyp_e,
          by rw [dist_comm ez ey, hyz_e, dist_comm z y], hzp_e, hyz_e, hyp_e⟩
      · obtain ⟨ey, ez, eq, hyq_e, hzq_e, hyz_e⟩ := exists_three_point_euclidean_fin2 y z q
        exact ⟨ey, ez, eq, ey, hyq_e, by rw [dist_self, dist_self], hzq_e,
          by rw [dist_comm ez ey, hyz_e, dist_comm z y], hyz_e,
          by rw [dist_comm eq ey, hyq_e, dist_comm q y]⟩
      · obtain ⟨ey, ez, ep, hyp_e, hzp_e, hyz_e⟩ := exists_three_point_euclidean_fin2 y z p
        exact ⟨ey, ez, ez, ep, hyz_e, hyp_e, by rw [dist_self, dist_self], hzp_e, hyz_e, hzp_e⟩
      · obtain ⟨ey, ez, eq, hyq_e, hzq_e, hyz_e⟩ := exists_three_point_euclidean_fin2 y z q
        exact ⟨ey, ez, eq, ez, hyq_e, hyz_e, hzq_e, by rw [dist_self, dist_self], hyz_e,
          by rw [dist_comm eq ez, hzq_e, dist_comm q z]⟩
      · obtain ⟨ey, ez, eq, hyq_e, hzq_e, hyz_e⟩ := exists_three_point_euclidean_fin2 y z q
        exact ⟨ey, ez, eq, eq, hyq_e, hyq_e, hzq_e, hzq_e, hyz_e, by rw [dist_self, dist_self]⟩
    obtain ⟨y₀, z₀, q₀, p₀, hyq_e, hyp_e, hzq_e, hzp_e, hyz_e, hqp_e⟩ := h3
    have hyz₀ : y₀ ≠ z₀ := fun h ↦ hyz (dist_eq_zero.1 (by rw [← hyz_e, h, dist_self]))
    obtain ⟨qseq, pseq, hqt, hpt, hdist_n⟩ :=
      exists_distinct_seq_in_euclidean_fin2 y₀ z₀ q₀ p₀ hyz₀
    have hyz_pos : 0 < dist y z := dist_pos.2 hyz
    have hcont := continuousOn_quadrupleExtendZero_Ici hτ
    have ht_ext (a : EuclideanSpace ℝ (Fin 2)) {seq : ℕ → EuclideanSpace ℝ (Fin 2)}
        {b : EuclideanSpace ℝ (Fin 2)} (hb : Tendsto seq atTop (𝓝 b)) :
        Tendsto (fun n ↦ quadrupleExtendZero τ (dist a (seq n))) atTop
          (𝓝 (quadrupleExtendZero τ (dist a b))) :=
      (hcont.continuousWithinAt (Set.mem_Ici.2 dist_nonneg)).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          ((continuous_const.dist continuous_id).continuousAt.tendsto.comp hb)
          (Eventually.of_forall fun _ ↦ Set.mem_Ici.2 dist_nonneg))
    have hlim_lhs := (((ht_ext y₀ hqt).sub (ht_ext y₀ hpt)).sub (ht_ext z₀ hqt)).add (ht_ext z₀ hpt)
    have hlim_rhs : Tendsto (fun n ↦ L * dist (qseq n) (pseq n) * deriv τ (dist y₀ z₀)) atTop
        (𝓝 (L * dist q₀ p₀ * deriv τ (dist y₀ z₀))) :=
      (tendsto_const_nhds.mul ((continuous_fst.dist continuous_snd).continuousAt.tendsto.comp
        (hqt.prodMk_nhds hpt))).mul tendsto_const_nhds
    have h_app (n : ℕ) :
        quadrupleExtendZero τ (dist y₀ (qseq n)) - quadrupleExtendZero τ (dist y₀ (pseq n)) -
          quadrupleExtendZero τ (dist z₀ (qseq n)) + quadrupleExtendZero τ (dist z₀ (pseq n)) ≤
          L * dist (qseq n) (pseq n) * deriv τ (dist y₀ z₀) := by
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hdist_n n
      rw [quadrupleExtendZero_of_ne_zero τ (dist_ne_zero.2 h2),
        quadrupleExtendZero_of_ne_zero τ (dist_ne_zero.2 h3),
        quadrupleExtendZero_of_ne_zero τ (dist_ne_zero.2 h4),
        quadrupleExtendZero_of_ne_zero τ (dist_ne_zero.2 h5)]
      exact hL.apply h1 h2 h3 h4 h5 h6
        (isCosqQuadruple_of_innerProductSpace y₀ z₀ (qseq n) (pseq n))
    have heq_goal := le_of_tendsto_of_tendsto' hlim_lhs hlim_rhs h_app
    rw [hyq_e, hyp_e, hzq_e, hzp_e, hyz_e, hqp_e] at heq_goal
    rwa [quadrupleDerivExtendZero_of_pos τ hyz_pos]

end ExtendZero

section LowerBounds

/-- Lower bound (i): for $\tau \in \mathcal{T}$ and $u > 0$ with
$\tau'(u) \ne 0$, $2 (\tau(u) - \tau_0(0)) / (u \tau'(u)) \le L^*_\tau$. -/
theorem quadrupleConstant_ge_two_mul_sub_div {τ : ℝ → ℝ}
    (hτ : IsQuadrupleTransformation τ) {u : ℝ} (hu : 0 < u) (hdu : deriv τ u ≠ 0) :
    2 * (quadrupleExtendZero τ u - quadrupleExtendZero τ 0) / (u * deriv τ u) ≤
      quadrupleConstant τ := by
  have hL := isQuadrupleTransformationWith_quadrupleConstant hτ
  have hcosq : dist (u : ℝ) 0 ^ 2 - dist (u : ℝ) (u / 2) ^ 2 -
      dist (0 : ℝ) 0 ^ 2 + dist (0 : ℝ) (u / 2) ^ 2 ≤
      2 * dist (0 : ℝ) (u / 2) * dist (u : ℝ) 0 := by
    simp only [Real.dist_eq, dist_self, sub_zero, zero_sub, abs_neg]
    rw [abs_of_pos hu, abs_of_pos (by linarith : 0 < u - u / 2),
      abs_of_pos (by linarith : 0 < u / 2)]
    ring_nf; exact le_rfl
  have hineq := hL.apply_extendZero (Q := ℝ) u 0 0 (u / 2) hcosq
  simp only [Real.dist_eq, dist_self, sub_zero, zero_sub, abs_neg] at hineq
  rw [abs_of_pos hu, abs_of_pos (by linarith : 0 < u - u / 2),
    abs_of_pos (by linarith : 0 < u / 2), quadrupleExtendZero_of_pos τ hu,
    quadrupleDerivExtendZero_of_pos τ hu, show u - u / 2 = u / 2 by ring] at hineq
  have hd_pos : 0 < deriv τ u :=
    lt_of_le_of_ne (deriv_nonneg_of_isQuadrupleTransformation hτ hu) hdu.symm
  rw [div_le_iff₀ (mul_pos hu hd_pos), quadrupleExtendZero_of_pos τ hu]
  linarith

/-- Lower bound (ii): for $\tau \in \mathcal{T}$ and $u > 0$ with
$\tau'(u) \ne 0$, $(\tau_0(2u) - \tau_0(0)) / (2u \tau'(u)) \le L^*_\tau$. -/
theorem quadrupleConstant_ge_sub_div_two_mul {τ : ℝ → ℝ}
    (hτ : IsQuadrupleTransformation τ) {u : ℝ} (hu : 0 < u) (hdu : deriv τ u ≠ 0) :
    (quadrupleExtendZero τ (2 * u) - quadrupleExtendZero τ 0) / (2 * u * deriv τ u) ≤
      quadrupleConstant τ := by
  have hL := isQuadrupleTransformationWith_quadrupleConstant hτ
  have hcosq : dist (u : ℝ) 0 ^ 2 - dist (u : ℝ) (2 * u) ^ 2 -
      dist (0 : ℝ) 0 ^ 2 + dist (0 : ℝ) (2 * u) ^ 2 ≤
      2 * dist (0 : ℝ) (2 * u) * dist (u : ℝ) 0 := by
    simp only [Real.dist_eq, dist_self, sub_zero, zero_sub, abs_neg]
    rw [abs_of_pos hu, abs_of_neg (by linarith : u - 2 * u < 0),
      abs_of_pos (by linarith : 0 < 2 * u)]
    ring_nf; nlinarith
  have hineq := hL.apply_extendZero (Q := ℝ) u 0 0 (2 * u) hcosq
  simp only [Real.dist_eq, dist_self, sub_zero, zero_sub, abs_neg] at hineq
  have hneg : |-(u - 2 * u)| = u := by rw [show -(u - 2 * u) = u by ring, abs_of_pos hu]
  have hu2 : |u - 2 * u| = u := by rw [abs_of_neg (by linarith)]; ring
  have h2u : 0 < 2 * u := by linarith
  rw [abs_of_pos hu, hu2, abs_of_pos h2u, quadrupleExtendZero_of_pos τ hu,
    quadrupleExtendZero_of_pos τ h2u, quadrupleDerivExtendZero_of_pos τ hu] at hineq
  have hd_pos : 0 < deriv τ u :=
    lt_of_le_of_ne (deriv_nonneg_of_isQuadrupleTransformation hτ hu) hdu.symm
  rw [div_le_iff₀ (by positivity), quadrupleExtendZero_of_pos τ h2u]
  linarith

/-- Lower bound (iii): for $\tau \in \mathcal{T}$ and $u, v > 0$ with
$\tau'_0(|u - v|) \ne 0$, $(\tau'(u) - \tau'(v)) / \tau'_0(|u - v|) \le L^*_\tau$. -/
theorem quadrupleConstant_ge_deriv_sub_div_extendZero {τ : ℝ → ℝ}
    (hτ : IsQuadrupleTransformation τ) {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hduv : quadrupleDerivExtendZero τ |u - v| ≠ 0) :
    (deriv τ u - deriv τ v) / quadrupleDerivExtendZero τ |u - v| ≤ quadrupleConstant τ := by
  have hL := isQuadrupleTransformationWith_quadrupleConstant hτ
  have h_eps (ε : ℝ) (hε0 : 0 < ε) (hεu : ε < u) (hεv : ε < v) :
      (τ u - τ (u - ε)) / ε - (τ v - τ (v - ε)) / ε ≤
        quadrupleConstant τ * quadrupleDerivExtendZero τ |u - v| := by
    have hcosq : dist (u : ℝ) 0 ^ 2 - dist (u : ℝ) ε ^ 2 -
        dist (v : ℝ) 0 ^ 2 + dist (v : ℝ) ε ^ 2 ≤
        2 * dist (0 : ℝ) ε * dist (u : ℝ) v := by
      simp only [Real.dist_eq, sub_zero, zero_sub, abs_neg]
      rw [abs_of_pos hu, abs_of_pos hv, abs_of_pos (sub_pos.2 hεu),
        abs_of_pos (sub_pos.2 hεv), abs_of_pos hε0]
      nlinarith [le_abs_self (u - v), neg_le_abs (u - v)]
    have hineq := hL.apply_extendZero (Q := ℝ) u v 0 ε hcosq
    simp only [Real.dist_eq, sub_zero, zero_sub, abs_neg] at hineq
    rw [abs_of_pos hu, abs_of_pos hv, abs_of_pos (sub_pos.2 hεu),
      abs_of_pos (sub_pos.2 hεv), abs_of_pos hε0,
      quadrupleExtendZero_of_pos τ hu, quadrupleExtendZero_of_pos τ (sub_pos.2 hεu),
      quadrupleExtendZero_of_pos τ hv, quadrupleExtendZero_of_pos τ (sub_pos.2 hεv)] at hineq
    rw [show (τ u - τ (u - ε)) / ε - (τ v - τ (v - ε)) / ε =
        (τ u - τ (u - ε) - τ v + τ (v - ε)) / ε by ring, div_le_iff₀ hε0]
    linarith
  have hlim : Tendsto (fun t : ℝ ↦ (τ u - τ (u - t)) / t - (τ v - τ (v - t)) / t)
      (𝓝[>] 0) (𝓝 (deriv τ u - deriv τ v)) :=
    (tendsto_sub_div_nhdsGT_zero_of_differentiableOn hL.1 hu).sub
      (tendsto_sub_div_nhdsGT_zero_of_differentiableOn hL.1 hv)
  have hle : deriv τ u - deriv τ v ≤ quadrupleConstant τ * quadrupleDerivExtendZero τ |u - v| := by
    refine le_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT (lt_min hu hv)] with ε hε
    exact h_eps ε hε.1 (hε.2.trans_le (min_le_left _ _)) (hε.2.trans_le (min_le_right _ _))
  have hden_pos : 0 < quadrupleDerivExtendZero τ |u - v| :=
    lt_of_le_of_ne (quadrupleDerivExtendZero_nonneg hτ (abs_nonneg _)) hduv.symm
  rwa [div_le_iff₀ hden_pos]

/-- Lower bound (iii) when $u \ne v$: for $\tau \in \mathcal{T}$ and
$u, v > 0$ with $u \ne v$ and $\tau'(|u - v|) \ne 0$,
$(\tau'(u) - \tau'(v)) / \tau'(|u - v|) \le L^*_\tau$. -/
theorem quadrupleConstant_ge_deriv_sub_div_abs {τ : ℝ → ℝ}
    (hτ : IsQuadrupleTransformation τ) {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (huv : u ≠ v)
    (hduv : deriv τ |u - v| ≠ 0) :
    (deriv τ u - deriv τ v) / deriv τ |u - v| ≤ quadrupleConstant τ := by
  have habs : |u - v| ≠ 0 := abs_ne_zero.2 (sub_ne_zero.2 huv)
  have h := quadrupleConstant_ge_deriv_sub_div_extendZero hτ hu hv
    (by rwa [quadrupleDerivExtendZero_of_ne_zero τ habs])
  rwa [quadrupleDerivExtendZero_of_ne_zero τ habs] at h

/-- Lower bound (iv): for $\tau \in \mathcal{T}$ and $u, v > 0$ with
$\tau'(u + v) \ne 0$, $(\tau'(u) + \tau'(v)) / \tau'(u + v) \le L^*_\tau$. -/
theorem quadrupleConstant_ge_deriv_add_div {τ : ℝ → ℝ}
    (hτ : IsQuadrupleTransformation τ) {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hduv : deriv τ (u + v) ≠ 0) :
    (deriv τ u + deriv τ v) / deriv τ (u + v) ≤ quadrupleConstant τ := by
  have hL := isQuadrupleTransformationWith_quadrupleConstant hτ
  have h_eps (ε : ℝ) (hε0 : 0 < ε) (hεu : ε < u) (hεv : ε < v) :
      (τ u - τ (u - ε)) / ε + (τ (v + ε) - τ v) / ε ≤
        quadrupleConstant τ * deriv τ (u + v) := by
    have hcosq : dist (u : ℝ) 0 ^ 2 - dist (u : ℝ) ε ^ 2 -
        dist (-v : ℝ) 0 ^ 2 + dist (-v : ℝ) ε ^ 2 ≤
        2 * dist (0 : ℝ) ε * dist (u : ℝ) (-v) := by
      simp only [Real.dist_eq, sub_zero, zero_sub, abs_neg]
      rw [abs_of_pos hu, abs_of_pos (sub_pos.2 hεu), abs_of_pos hv,
        abs_of_neg (by linarith : -v - ε < 0), abs_of_pos hε0,
        abs_of_pos (by linarith : 0 < u - -v)]
      ring_nf; nlinarith
    have hineq := hL.apply_extendZero (Q := ℝ) u (-v) 0 ε hcosq
    simp only [Real.dist_eq, sub_zero, zero_sub, abs_neg] at hineq
    rw [abs_of_pos hu, abs_of_pos (sub_pos.2 hεu), abs_of_pos hv,
      abs_of_neg (by linarith : -v - ε < 0), abs_of_pos hε0,
      abs_of_pos (by linarith : 0 < u - -v),
      quadrupleExtendZero_of_pos τ hu, quadrupleExtendZero_of_pos τ (sub_pos.2 hεu),
      quadrupleExtendZero_of_pos τ hv,
      quadrupleExtendZero_of_pos τ (by linarith : 0 < -(-v - ε)),
      quadrupleDerivExtendZero_of_pos τ (by linarith : 0 < u - -v),
      show -(-v - ε) = v + ε by ring, show u - -v = u + v by ring] at hineq
    rw [show (τ u - τ (u - ε)) / ε + (τ (v + ε) - τ v) / ε =
        (τ u - τ (u - ε) - τ v + τ (v + ε)) / ε by ring, div_le_iff₀ hε0]
    linarith
  have hslope_right :
      Tendsto (fun t : ℝ ↦ (τ (v + t) - τ v) / t) (𝓝[>] 0) (𝓝 (deriv τ v)) := by
    have hderiv : HasDerivAt τ (deriv τ v) v :=
      (hL.1 v hv).differentiableAt (Ioi_mem_nhds hv) |>.hasDerivAt
    refine hderiv.tendsto_slope_zero_right.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t _
    simp [smul_eq_mul, div_eq_inv_mul]
  have hlim : Tendsto (fun t : ℝ ↦ (τ u - τ (u - t)) / t + (τ (v + t) - τ v) / t)
      (𝓝[>] 0) (𝓝 (deriv τ u + deriv τ v)) :=
    (tendsto_sub_div_nhdsGT_zero_of_differentiableOn hL.1 hu).add hslope_right
  have hle : deriv τ u + deriv τ v ≤ quadrupleConstant τ * deriv τ (u + v) := by
    refine le_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT (lt_min hu hv)] with ε hε
    exact h_eps ε hε.1 (hε.2.trans_le (min_le_left _ _)) (hε.2.trans_le (min_le_right _ _))
  have hden_pos : 0 < deriv τ (u + v) :=
    lt_of_le_of_ne (deriv_nonneg_of_isQuadrupleTransformation hτ (add_pos hu hv)) hduv.symm
  rwa [div_le_iff₀ hden_pos]

/-- Lower bound $1 \le L^*_\tau$ for every nonconstant quadruple transformation $\tau$. -/
theorem one_le_quadrupleConstant {τ : ℝ → ℝ} (hτ : IsQuadrupleTransformation τ)
    (hnc : ¬ ∃ c : ℝ, Set.EqOn τ (Function.const ℝ c) (Set.Ioi 0)) :
    1 ≤ quadrupleConstant τ := by
  have hL := isQuadrupleTransformationWith_quadrupleConstant hτ
  have h_pos_deriv : ∃ u : ℝ, 0 < u ∧ deriv τ u ≠ 0 := by
    by_contra! hall; apply hnc; refine ⟨τ 1, fun x hx ↦ ?_⟩; rw [Set.mem_Ioi] at hx
    have h0 : ∀ y ∈ Set.Ioi (0 : ℝ), deriv τ y = 0 := fun y hy ↦ hall y hy
    have hmono1 := monotoneOn_of_deriv_nonneg (convex_Ioi 0) hL.1.continuousOn
      (by rw [interior_Ioi]; exact hL.1) (by rw [interior_Ioi]; intro y hy; rw [h0 y hy])
    have hanti1 := antitoneOn_of_deriv_nonpos (convex_Ioi 0) hL.1.continuousOn
      (by rw [interior_Ioi]; exact hL.1) (by rw [interior_Ioi]; intro y hy; rw [h0 y hy])
    rcases le_total x 1 with hx1 | hx1
    · exact le_antisymm (hmono1 hx one_pos hx1) (hanti1 hx one_pos hx1)
    · exact le_antisymm (hanti1 one_pos hx hx1) (hmono1 one_pos hx hx1)
  obtain ⟨u, hu, hdu⟩ := h_pos_deriv
  have hdu_pos : 0 < deriv τ u :=
    lt_of_le_of_ne (deriv_nonneg_of_isQuadrupleTransformation hτ hu) hdu.symm
  have h_eps (ε : ℝ) (hε0 : 0 < ε) (hεu : ε < u) :
      (τ u - τ (u - ε)) / ε ≤ quadrupleConstant τ * deriv τ u := by
    have hcosq : dist (u : ℝ) 0 ^ 2 - dist (u : ℝ) ε ^ 2 -
        dist (0 : ℝ) 0 ^ 2 + dist (0 : ℝ) ε ^ 2 ≤ 2 * dist (0 : ℝ) ε * dist (u : ℝ) 0 := by
      simp only [Real.dist_eq, dist_self, sub_zero, zero_sub, abs_neg]
      rw [abs_of_pos hu, abs_of_pos (sub_pos.2 hεu), abs_of_pos hε0]; nlinarith
    have hineq := hL.apply_extendZero (Q := ℝ) u 0 0 ε hcosq
    simp only [Real.dist_eq, dist_self, sub_zero, zero_sub, abs_neg] at hineq
    rw [abs_of_pos hu, abs_of_pos (sub_pos.2 hεu), abs_of_pos hε0,
      quadrupleExtendZero_of_pos τ hu, quadrupleExtendZero_of_pos τ (sub_pos.2 hεu),
      quadrupleExtendZero_of_pos τ hε0, quadrupleDerivExtendZero_of_pos τ hu] at hineq
    have hmono0 : quadrupleExtendZero τ 0 ≤ τ ε := by
      have h0ε := monotoneOn_quadrupleExtendZero_Ici hτ
        (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hε0.le) hε0.le
      rwa [quadrupleExtendZero_of_pos τ hε0] at h0ε
    rw [div_le_iff₀ hε0]; linarith
  have hle : deriv τ u ≤ quadrupleConstant τ * deriv τ u := by
    refine le_of_tendsto (tendsto_sub_div_nhdsGT_zero_of_differentiableOn hL.1 hu) ?_
    filter_upwards [Ioo_mem_nhdsGT hu] with ε hε; exact h_eps ε hε.1 hε.2
  nlinarith

end LowerBounds

/-! ### Stability Under Limits and Positive Linear Combinations (`lmm:quad:limit`,
`lmm:quadstablin`) -/

section Stability

/-- Limit stability: a pointwise limit $\tau$ of quadruple
transformations $(\tau_n)$ with constants $(L_n)$ satisfying
$\limsup_n \tau_n'(x) \le \tau'(x)$ for all $x > 0$ and $\limsup_n L_n < \infty$ is a quadruple
transformation with constant $(\limsup_n L_n).\mathrm{toReal}$. -/
theorem isQuadrupleTransformationWith_of_limsup {τseq : ℕ → ℝ → ℝ} {Lseq : ℕ → ℝ}
    {τ : ℝ → ℝ}
    (hseq : ∀ n : ℕ, IsQuadrupleTransformationWith (τseq n) (Lseq n))
    (hdiff : DifferentiableOn ℝ τ (Set.Ioi 0))
    (htend : ∀ x : ℝ, 0 < x → Tendsto (fun n ↦ τseq n x) atTop (𝓝 (τ x)))
    (hderiv : ∀ x : ℝ, 0 < x →
      Filter.limsup (fun n ↦ ((deriv (τseq n) x : ℝ) : EReal)) atTop ≤ ((deriv τ x : ℝ) : EReal))
    (hLtop : Filter.limsup (fun n ↦ (Lseq n : EReal)) atTop < ⊤) :
    IsQuadrupleTransformationWith τ
      (Filter.limsup (fun n ↦ (Lseq n : EReal)) atTop).toReal := by
  set Llim : EReal := Filter.limsup (fun n ↦ (Lseq n : EReal)) atTop
  have hL_nonneg_e : (0 : EReal) ≤ Llim :=
    Filter.le_limsup_of_frequently_le (Frequently.of_forall fun n ↦
      EReal.coe_nonneg.2 (hseq n).2.1)
  have hL_ne_bot : Llim ≠ ⊥ := (lt_of_lt_of_le (EReal.bot_lt_coe 0) hL_nonneg_e).ne'
  have hL_ne_top : Llim ≠ ⊤ := hLtop.ne
  have hL_coe : (Llim.toReal : EReal) = Llim := EReal.coe_toReal hL_ne_top hL_ne_bot
  refine ⟨hdiff, EReal.toReal_nonneg hL_nonneg_e, fun Q _ y z q p hinj hcosq ↦ ?_⟩
  obtain ⟨hyz, hyq, hyp, hzq, hzp, hqp⟩ := injective_vec4_iff.1 hinj
  have hlhs_tend :=
    (((htend _ (dist_pos.2 hyq)).sub (htend _ (dist_pos.2 hyp))).sub
      (htend _ (dist_pos.2 hzq))).add (htend _ (dist_pos.2 hzp))
  have hlhs_ereal :
      Filter.limsup (fun n ↦ ((τseq n (dist y q) - τseq n (dist y p) -
          τseq n (dist z q) + τseq n (dist z p) : ℝ) : EReal)) atTop =
        ((τ (dist y q) - τ (dist y p) - τ (dist z q) + τ (dist z p) : ℝ) : EReal) :=
    (EReal.tendsto_coe.2 hlhs_tend).limsup_eq
  have hrhs_le_e :
      Filter.limsup (fun n ↦ ((Lseq n * dist q p * deriv (τseq n) (dist y z) : ℝ) : EReal))
        atTop ≤ ((Llim.toReal * dist q p * deriv τ (dist y z) : ℝ) : EReal) := by
    have h1 :
        Filter.limsup (fun n ↦ ((Lseq n : EReal) * ((deriv (τseq n) (dist y z) : ℝ) : EReal)))
          atTop ≤
          Llim * Filter.limsup (fun n ↦ ((deriv (τseq n) (dist y z) : ℝ) : EReal)) atTop := by
      refine EReal.limsup_mul_le ?_ ?_ ?_ ?_
      · exact Frequently.of_forall fun n ↦ EReal.coe_nonneg.2 (hseq n).2.1
      · exact Eventually.of_forall fun n ↦ EReal.coe_nonneg.2
          (deriv_nonneg_of_isQuadrupleTransformation ⟨Lseq n, hseq n⟩ (dist_pos.2 hyz))
      · exact Or.inr (lt_of_le_of_lt (hderiv _ (dist_pos.2 hyz)) (EReal.coe_lt_top _)).ne
      · exact Or.inl hL_ne_top
    have h2 :
        Llim * Filter.limsup (fun n ↦ ((deriv (τseq n) (dist y z) : ℝ) : EReal)) atTop ≤
          Llim * ((deriv τ (dist y z) : ℝ) : EReal) :=
      mul_le_mul_of_nonneg_left (hderiv _ (dist_pos.2 hyz)) hL_nonneg_e
    have h_const_smul :
        Filter.limsup (fun n ↦ ((Lseq n * dist q p * deriv (τseq n) (dist y z) : ℝ) : EReal))
          atTop =
        (dist q p : EReal) *
          Filter.limsup (fun n ↦ ((Lseq n : EReal) * ((deriv (τseq n) (dist y z) : ℝ) : EReal)))
            atTop := by
      rw [← EReal.limsup_const_mul_of_nonneg_of_ne_top
        (EReal.coe_nonneg.2 (dist_pos.2 hqp).le) (EReal.coe_ne_top _)]
      congr 1; ext n
      rw [← EReal.coe_mul, ← EReal.coe_mul]
      congr 1; ring
    rw [h_const_smul]
    calc (dist q p : EReal) *
            Filter.limsup (fun n ↦ (Lseq n : EReal) * ((deriv (τseq n) (dist y z) : ℝ) : EReal))
              atTop
        ≤ (dist q p : EReal) * (Llim * ((deriv τ (dist y z) : ℝ) : EReal)) :=
            mul_le_mul_of_nonneg_left (h1.trans h2) (EReal.coe_nonneg.2 (dist_pos.2 hqp).le)
      _ = ((Llim.toReal * dist q p * deriv τ (dist y z) : ℝ) : EReal) := by
            rw [← hL_coe, ← EReal.coe_mul, ← EReal.coe_mul, EReal.toReal_coe]
            congr 1; ring
  have hpoint_le :
      Filter.limsup (fun n ↦ ((τseq n (dist y q) - τseq n (dist y p) -
          τseq n (dist z q) + τseq n (dist z p) : ℝ) : EReal)) atTop ≤
      Filter.limsup (fun n ↦ ((Lseq n * dist q p * deriv (τseq n) (dist y z) : ℝ) : EReal))
        atTop := by
    refine Filter.limsup_le_limsup (Eventually.of_forall fun n ↦ ?_)
    exact EReal.coe_le_coe_iff.2 ((hseq n).apply hyz hyq hyp hzq hzp hqp hcosq)
  rw [← EReal.coe_le_coe_iff, ← hlhs_ereal]
  exact hpoint_le.trans hrhs_le_e

/-- Specialization of `isQuadrupleTransformationWith_of_limsup` for a constant bound $L$
and pointwise convergent derivatives. -/
theorem isQuadrupleTransformationWith_of_tendsto {τseq : ℕ → ℝ → ℝ} {L : ℝ} {τ : ℝ → ℝ}
    (hseq : ∀ n : ℕ, IsQuadrupleTransformationWith (τseq n) L)
    (hdiff : DifferentiableOn ℝ τ (Set.Ioi 0))
    (htend : ∀ x : ℝ, 0 < x → Tendsto (fun n ↦ τseq n x) atTop (𝓝 (τ x)))
    (hderiv : ∀ x : ℝ, 0 < x → Tendsto (fun n ↦ deriv (τseq n) x) atTop (𝓝 (deriv τ x))) :
    IsQuadrupleTransformationWith τ L := by
  have hderiv_e : ∀ x : ℝ, 0 < x →
      Filter.limsup (fun n ↦ ((deriv (τseq n) x : ℝ) : EReal)) atTop ≤
        ((deriv τ x : ℝ) : EReal) :=
    fun x hx ↦ le_of_eq (EReal.tendsto_coe.2 (hderiv x hx)).limsup_eq
  have hLtop : Filter.limsup (fun _ : ℕ ↦ (L : EReal)) atTop < ⊤ := by
    rw [Filter.limsup_const]; exact EReal.coe_lt_top L
  have hres := isQuadrupleTransformationWith_of_limsup hseq hdiff htend hderiv_e hLtop
  rwa [Filter.limsup_const, EReal.toReal_coe] at hres

/-- Scaling stability: if $\tau \in \mathcal{T}$ with constant $L$ and $a \ge 0$, then
$x \mapsto a \tau(x)$ is a quadruple transformation with constant $L$. -/
theorem isQuadrupleTransformationWith_const_mul {τ : ℝ → ℝ} {L a : ℝ}
    (hτ : IsQuadrupleTransformationWith τ L) (ha : 0 ≤ a) :
    IsQuadrupleTransformationWith (fun x ↦ a * τ x) L := by
  refine ⟨hτ.1.const_mul a, hτ.2.1, fun Q _ y z q p hinj hcosq ↦ ?_⟩
  obtain ⟨hyz, hyq, hyp, hzq, hzp, hqp⟩ := injective_vec4_iff.1 hinj
  have hyz_pos : 0 < dist y z := dist_pos.2 hyz
  have hda : DifferentiableAt ℝ τ (dist y z) :=
    (hτ.1 (dist y z) hyz_pos).differentiableAt (Ioi_mem_nhds hyz_pos)
  rw [deriv_const_mul a hda]
  have hineq := hτ.apply hyz hyq hyp hzq hzp hqp hcosq
  dsimp only
  calc a * τ (dist y q) - a * τ (dist y p) - a * τ (dist z q) + a * τ (dist z p)
      = a * (τ (dist y q) - τ (dist y p) - τ (dist z q) + τ (dist z p)) := by ring
    _ ≤ a * (L * dist q p * deriv τ (dist y z)) := mul_le_mul_of_nonneg_left hineq ha
    _ = L * dist q p * (a * deriv τ (dist y z)) := by ring

/-- For any $a > 0$, scaling $\tau$ by $a$ preserves the set of admissible quadruple constants. -/
theorem isQuadrupleTransformationWith_const_mul_iff {τ : ℝ → ℝ} {L a : ℝ} (ha : 0 < a) :
    IsQuadrupleTransformationWith (fun x ↦ a * τ x) L ↔ IsQuadrupleTransformationWith τ L := by
  refine ⟨fun h ↦ ?_, fun h ↦ isQuadrupleTransformationWith_const_mul h ha.le⟩
  have h1 := isQuadrupleTransformationWith_const_mul h (inv_pos.2 ha).le
  have hfn : (fun x ↦ a⁻¹ * (a * τ x)) = τ := by
    ext x; rw [← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul]
  rwa [hfn] at h1

/-- For any $a > 0$, scaling $\tau$ by $a$ preserves the quadruple constant:
$L^*_{a\tau} = L^*_\tau$. -/
theorem quadrupleConstant_const_mul_of_pos {τ : ℝ → ℝ} {a : ℝ} (ha : 0 < a) :
    quadrupleConstant (fun x ↦ a * τ x) = quadrupleConstant τ := by
  simp only [quadrupleConstant_def, isQuadrupleTransformationWith_const_mul_iff ha]

/-- Scaling stability for `IsQuadrupleTransformation`: if $\tau \in \mathcal{T}$ and
$a \ge 0$, then $x \mapsto a \tau(x) \in \mathcal{T}$. -/
theorem isQuadrupleTransformation_const_mul {τ : ℝ → ℝ}
    (hτ : IsQuadrupleTransformation τ) {a : ℝ} (ha : 0 ≤ a) :
    IsQuadrupleTransformation (fun x ↦ a * τ x) :=
  let ⟨L, hL⟩ := hτ
  ⟨L, isQuadrupleTransformationWith_const_mul hL ha⟩

/-- Explicit counterexample to scaling the quadruple constant by $a$: $\tau_2(x) = x^2$ satisfies
`IsQuadrupleTransformationWith _ 1` and $0 \le 1 / 2$, yet $x \mapsto (1 / 2) x^2$ is not a
quadruple transformation with constant $(1 / 2) \cdot 1$. -/
theorem not_isQuadrupleTransformationWith_half_sq :
    IsQuadrupleTransformationWith (fun x : ℝ ↦ x ^ 2) 1 ∧
      (0 : ℝ) ≤ 1 / 2 ∧
      ¬ IsQuadrupleTransformationWith (fun x : ℝ ↦ (1 / 2 : ℝ) * x ^ 2) ((1 / 2 : ℝ) * 1) := by
  refine ⟨isQuadrupleTransformationWith_sq, by norm_num, fun h ↦ ?_⟩
  have hineq := apply_real_2_neg1_0_1 h
  have hda : HasDerivAt (fun x : ℝ ↦ (1 / 2 : ℝ) * x ^ 2)
      ((1 / 2 : ℝ) * (↑(2 : ℕ) * (3 : ℝ) ^ (2 - 1))) 3 :=
    (hasDerivAt_pow 2 (3 : ℝ)).const_mul (1 / 2 : ℝ)
  have hd : deriv (fun x : ℝ ↦ (1 / 2 : ℝ) * x ^ 2) 3 = 3 := by
    rw [hda.deriv]; norm_num [pow_one]
  rw [hd] at hineq
  norm_num at hineq

/-- General counterexample to the constant $a L$ when $0 < a < 1$ and $\tau \in \mathcal{T}$ is
nonconstant with $L = L^*_\tau$. -/
theorem not_isQuadrupleTransformationWith_const_mul_of_lt {τ : ℝ → ℝ}
    (hτ : IsQuadrupleTransformation τ)
    (hnc : ¬ ∃ c : ℝ, Set.EqOn τ (Function.const ℝ c) (Set.Ioi 0))
    {a L : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hL : L = quadrupleConstant τ) :
    ¬ IsQuadrupleTransformationWith (fun x ↦ a * τ x) (a * L) := by
  intro h
  have hle : quadrupleConstant τ ≤ a * L := by
    rw [← quadrupleConstant_const_mul_of_pos ha0]
    exact quadrupleConstant_le h
  have h1 : 1 ≤ quadrupleConstant τ := one_le_quadrupleConstant hτ hnc
  nlinarith

/-- Sharp additive stability: if $\tau_1, \tau_2 \in \mathcal{T}$ with constants $L_1, L_2$, then
$\tau_1 + \tau_2 \in \mathcal{T}$ with constant $\max L_1 L_2$. -/
theorem isQuadrupleTransformationWith_add_max {τ₁ τ₂ : ℝ → ℝ} {L₁ L₂ : ℝ}
    (h₁ : IsQuadrupleTransformationWith τ₁ L₁) (h₂ : IsQuadrupleTransformationWith τ₂ L₂) :
    IsQuadrupleTransformationWith (fun x ↦ τ₁ x + τ₂ x) (max L₁ L₂) := by
  refine ⟨h₁.1.add h₂.1, le_max_of_le_left h₁.2.1, fun Q _ y z q p hinj hcosq ↦ ?_⟩
  obtain ⟨hyz, hyq, hyp, hzq, hzp, hqp⟩ := injective_vec4_iff.1 hinj
  have hyz_pos : 0 < dist y z := dist_pos.2 hyz
  have hd1 : DifferentiableAt ℝ τ₁ (dist y z) :=
    (h₁.1 (dist y z) hyz_pos).differentiableAt (Ioi_mem_nhds hyz_pos)
  have hd2 : DifferentiableAt ℝ τ₂ (dist y z) :=
    (h₂.1 (dist y z) hyz_pos).differentiableAt (Ioi_mem_nhds hyz_pos)
  have hda : deriv (fun x ↦ τ₁ x + τ₂ x) (dist y z) = deriv τ₁ (dist y z) + deriv τ₂ (dist y z) :=
    deriv_add hd1 hd2
  rw [hda]
  have hi1 := h₁.apply hyz hyq hyp hzq hzp hqp hcosq
  have hi2 := h₂.apply hyz hyq hyp hzq hzp hqp hcosq
  have h_nn1 : 0 ≤ deriv τ₁ (dist y z) :=
    deriv_nonneg_of_isQuadrupleTransformation ⟨L₁, h₁⟩ hyz_pos
  have h_nn2 : 0 ≤ deriv τ₂ (dist y z) :=
    deriv_nonneg_of_isQuadrupleTransformation ⟨L₂, h₂⟩ hyz_pos
  have hqp_nn : 0 ≤ dist q p := dist_nonneg
  have hmax1 : L₁ * dist q p * deriv τ₁ (dist y z) ≤
      max L₁ L₂ * dist q p * deriv τ₁ (dist y z) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left L₁ L₂) hqp_nn) h_nn1
  have hmax2 : L₂ * dist q p * deriv τ₂ (dist y z) ≤
      max L₁ L₂ * dist q p * deriv τ₂ (dist y z) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right L₁ L₂) hqp_nn) h_nn2
  dsimp only
  linarith

/-- Additive stability: if $\tau_1, \tau_2 \in \mathcal{T}$ with constants
$L_1, L_2$, then $\tau_1 + \tau_2 \in \mathcal{T}$ with constant $L_1 + L_2$. -/
theorem isQuadrupleTransformationWith_add {τ₁ τ₂ : ℝ → ℝ} {L₁ L₂ : ℝ}
    (h₁ : IsQuadrupleTransformationWith τ₁ L₁) (h₂ : IsQuadrupleTransformationWith τ₂ L₂) :
    IsQuadrupleTransformationWith (fun x ↦ τ₁ x + τ₂ x) (L₁ + L₂) :=
  (isQuadrupleTransformationWith_add_max h₁ h₂).mono
    (max_le (le_add_of_nonneg_right h₂.2.1) (le_add_of_nonneg_left h₁.2.1))

/-- Additive stability for `IsQuadrupleTransformation`: if $\tau_1, \tau_2 \in \mathcal{T}$,
then $x \mapsto \tau_1(x) + \tau_2(x) \in \mathcal{T}$. -/
theorem isQuadrupleTransformation_add {τ₁ τ₂ : ℝ → ℝ}
    (h₁ : IsQuadrupleTransformation τ₁) (h₂ : IsQuadrupleTransformation τ₂) :
    IsQuadrupleTransformation (fun x ↦ τ₁ x + τ₂ x) :=
  let ⟨L₁, hL₁⟩ := h₁
  let ⟨L₂, hL₂⟩ := h₂
  ⟨L₁ + L₂, isQuadrupleTransformationWith_add hL₁ hL₂⟩

end Stability

end Papers.arxiv_2307_01361
