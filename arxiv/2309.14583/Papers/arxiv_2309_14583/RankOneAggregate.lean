module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martina Alutto, Leonardo Cianfanelli,
   Giacomo Como, Fabio Fagnani, "On the dynamic behavior of the network SIR epidemic model",
   arXiv:2309.14583v2, https://arxiv.org/abs/2309.14583v2. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2309_14583.NetworkBasic

import PaperLib.LinearAlgebra.Matrix.SmallGain
import TauCeti.Analysis.ODE.ScalarLinear
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative

/-!
# Rank-One Network SIR Epidemic Model and Unimodality of the Weighted Aggregate Infection Curve

This module formalizes Section 3 (up to Subsection 3.1) and Appendix A of Martina Alutto, Leonardo
Cianfanelli, Giacomo Como, and Fabio Fagnani, *On the dynamic behavior of the network SIR epidemic
model* (`arXiv:2309.14583v2`, `TCNS-Revision6.tex`): the equivalence between irreducible rank-one
interaction matrices and outer products $A = a b^T$ of strictly positive vectors, the weighted
susceptible and infected aggregates $\bar{y}$, $\bar{x}$, and $\tilde{x}$, their time-derivative
identities, and the subcritical/supercritical unimodality dichotomy for $\bar{y}(t)$.

## Main declarations

* `Papers.arxiv_2309_14583.isIrreducible_vecMulVec`,
  `Papers.arxiv_2309_14583.isIrreducible_and_rank_eq_one_iff`: characterization of
  irreducible rank-one real square matrices as outer products `Matrix.vecMulVec a b` with
  `a > 0` and `b > 0`.
* `Papers.arxiv_2309_14583.sirWeightedInfected`, `Papers.arxiv_2309_14583.sirWeightedSusceptible`,
  `Papers.arxiv_2309_14583.sirEffectiveSusceptible`:
  weighted aggregates $\bar{y} = \sum_j b_j y_j$, $\bar{x} = \sum_j b_j x_j$, and
  $\tilde{x} = \sum_j a_j b_j x_j$, together with rank-one vector field evaluations
  `Papers.arxiv_2309_14583.networkSIRField_vecMulVec_fst_apply`,
  `Papers.arxiv_2309_14583.networkSIRField_vecMulVec_snd_apply`, spectral
  radius formula `Papers.arxiv_2309_14583.perronRoot_diagonal_mul_vecMulVec`, and positivity
  `Papers.arxiv_2309_14583.sirWeightedInfected_pos`.
* `Papers.arxiv_2309_14583.hasDerivWithinAt_sirWeightedSusceptible`,
  `Papers.arxiv_2309_14583.hasDerivWithinAt_sirWeightedInfected`,
  `Papers.arxiv_2309_14583.hasDerivWithinAt_sirEffectiveSusceptible`: aggregate ODE identities
  $\dot{\bar{x}} = -\bar{y}\tilde{x}$, $\dot{\bar{y}} = \bar{y}(\tilde{x} - \gamma)$, and
  $\dot{\tilde{x}} = -\bar{y}\sum_j a_j^2 b_j x_j$.
* `Papers.arxiv_2309_14583.strictAntiOn_sirEffectiveSusceptible`,
  `Papers.arxiv_2309_14583.exists_tendsto_sirEffectiveSusceptible_lt`,
  `Papers.arxiv_2309_14583.strictAntiOn_sirWeightedInfected_of_le`,
  `Papers.arxiv_2309_14583.exists_peak_sirWeightedInfected_of_gt`:
  strict decrease and sub-$\gamma$ asymptotic limit of $\tilde{x}(t)$, and the unimodality
  dichotomy of $\bar{y}(t)$.

## Source correspondence

Corresponds to `arXiv:2309.14583v2` (`TCNS-Revision6.tex`, Section 3 `\label{sec:3}` and
Appendix A `\label{sec:proof-lemma1}`):
* `\label{ass:rank1}`, `\label{eq:rank1}`: `Papers.arxiv_2309_14583.isIrreducible_vecMulVec`,
  `Papers.arxiv_2309_14583.isIrreducible_and_rank_eq_one_iff`.
* `\label{eq:dynamics}`, `\label{barxy}`, `\label{eq:tildex}`:
  `Papers.arxiv_2309_14583.sirWeightedInfected`,
  `Papers.arxiv_2309_14583.sirWeightedSusceptible`,
  `Papers.arxiv_2309_14583.sirEffectiveSusceptible`,
  `Papers.arxiv_2309_14583.networkSIRField_vecMulVec_fst_apply`,
  `Papers.arxiv_2309_14583.networkSIRField_vecMulVec_snd_apply`.
* `\label{lemma1}`, `\label{dotovx+dotovy}`, `\label{dottilldex}`, and `\label{sec:proof-lemma1}`:
  `Papers.arxiv_2309_14583.hasDerivWithinAt_sirWeightedSusceptible`,
  `Papers.arxiv_2309_14583.hasDerivWithinAt_sirWeightedInfected`,
  `Papers.arxiv_2309_14583.hasDerivWithinAt_sirEffectiveSusceptible`.
* `\label{theo:bary}`, `\label{initial-cond}`, `\label{limtildex}`, `\label{subcritical}`,
  `\label{supercritical}`: `Papers.arxiv_2309_14583.strictAntiOn_sirEffectiveSusceptible`,
  `Papers.arxiv_2309_14583.exists_tendsto_sirEffectiveSusceptible_lt`,
  `Papers.arxiv_2309_14583.strictAntiOn_sirWeightedInfected_of_le`,
  `Papers.arxiv_2309_14583.exists_peak_sirWeightedInfected_of_gt`.

## Formalization notes

In the proof of `\label{theo:bary}` (line 506), positivity
of $\bar{y}(t)$ under $\mathbf{0} \lneq x(0)$ and $y(0) \neq \mathbf{0}$ is established directly via
`Papers.arxiv_2309_14583.sirWeightedInfected_pos` without invoking `\label{lemma:basic}` (v) when
some coordinates of $x(0)$ vanish.
-/

@[expose] public section

open Filter Matrix ODE Set
open scoped Topology intervalIntegral

namespace Papers.arxiv_2309_14583

/-! ### 1. Irreducible Rank-One Matrices and Positive Outer Products -/

section RankOneMatrix

/-- The outer product `Matrix.vecMulVec a b` of two entrywise strictly positive vectors is
irreducible. -/
theorem isIrreducible_vecMulVec {n : ℕ} {a b : Fin n → ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) :
    (Matrix.vecMulVec a b).IsIrreducible := by
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
  · rw [Matrix.vecMulVec_apply]
    exact (mul_pos (ha i) (hb j)).le
  · let _ : Quiver (Fin n) := (Matrix.vecMulVec a b).toQuiver
    have hpos : 0 < Matrix.vecMulVec a b i j := by
      rw [Matrix.vecMulVec_apply]
      exact mul_pos (ha i) (hb j)
    exact ⟨Quiver.Hom.toPath (PLift.up hpos), by simp⟩

/-- Every column of an irreducible matrix contains at least one strictly positive entry. -/
private lemma exists_col_pos_of_isIrreducible {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsIrreducible) (j : Fin n) : ∃ i, 0 < A i j := by
  let _ : Quiver (Fin n) := A.toQuiver
  obtain ⟨p, hp⟩ := hA.connected j j
  cases p with
  | nil => simp [Quiver.Path.length] at hp
  | @cons k _ _ e => exact ⟨k, e.down⟩

/-- **Characterization of irreducible rank-one matrices**: for `n ≠ 0`,
`A : Matrix (Fin n) (Fin n) ℝ` is irreducible and has rank `1` if and only if
`A = Matrix.vecMulVec a b` for entrywise strictly positive vectors `a, b : Fin n → ℝ`. -/
theorem isIrreducible_and_rank_eq_one_iff {n : ℕ} [NeZero n] (A : Matrix (Fin n) (Fin n) ℝ) :
    A.IsIrreducible ∧ A.rank = 1 ↔
      ∃ a b : Fin n → ℝ, (∀ i, 0 < a i) ∧ (∀ i, 0 < b i) ∧ A = Matrix.vecMulVec a b := by
  constructor
  · rintro ⟨hA, hrank⟩
    rw [Matrix.rank] at hrank
    obtain ⟨⟨a₀, ha₀_mem⟩, ha₀_ne, hspan⟩ := finrank_eq_one_iff'.mp hrank
    have ha₀_vec_ne : a₀ ≠ 0 := fun h0 ↦ ha₀_ne (Subtype.ext h0)
    have hcol : ∀ j : Fin n, ∃ c : ℝ, ∀ i, A i j = a₀ i * c := fun j ↦ by
      let colj : Fin n → ℝ := A.mulVecLin (Pi.single j 1)
      obtain ⟨c, hc⟩ := hspan ⟨colj, LinearMap.mem_range_self _ _⟩
      refine ⟨c, fun i ↦ ?_⟩
      have hi : c * a₀ i = colj i := congrFun (congrArg Subtype.val hc) i
      have hcj : colj i = A i j := by simp [colj, Matrix.mulVec_single]
      linarith
    choose b₀ hb₀ using hcol
    obtain ⟨i₀, hi₀_ne⟩ := Function.ne_iff.mp ha₀_vec_ne
    obtain ⟨a, b, hA_eq, hai₀⟩ :
        ∃ a b : Fin n → ℝ, A = Matrix.vecMulVec a b ∧ 0 < a i₀ := by
      rcases lt_or_gt_of_ne hi₀_ne with hneg | hpos
      · refine ⟨-a₀, -b₀, ?_, by simpa using hneg⟩
        ext i j
        simp [Matrix.vecMulVec_apply, hb₀ j i]
      · refine ⟨a₀, b₀, ?_, hpos⟩
        ext i j
        simp [Matrix.vecMulVec_apply, hb₀ j i]
    have hb_nonneg : ∀ j, 0 ≤ b j := fun j ↦ by
      have hnn := hA.nonneg i₀ j
      rw [hA_eq, Matrix.vecMulVec_apply] at hnn
      exact nonneg_of_mul_nonneg_right hnn hai₀
    have hb_pos : ∀ j, 0 < b j := fun j ↦ by
      obtain ⟨k, hk⟩ := exists_col_pos_of_isIrreducible hA j
      rw [hA_eq, Matrix.vecMulVec_apply] at hk
      have hbj_ne : b j ≠ 0 := right_ne_zero_of_mul hk.ne'
      exact lt_of_le_of_ne (hb_nonneg j) hbj_ne.symm
    have ha_nonneg : ∀ i, 0 ≤ a i := fun i ↦ by
      have hnn := hA.nonneg i i₀
      rw [hA_eq, Matrix.vecMulVec_apply] at hnn
      exact nonneg_of_mul_nonneg_left hnn (hb_pos i₀)
    have ha_pos : ∀ i, 0 < a i := fun i ↦ by
      obtain ⟨j, hj⟩ := exists_col_pos_of_isIrreducible hA.transpose i
      rw [Matrix.transpose_apply, hA_eq, Matrix.vecMulVec_apply] at hj
      have hai_ne : a i ≠ 0 := left_ne_zero_of_mul hj.ne'
      exact lt_of_le_of_ne (ha_nonneg i) hai_ne.symm
    exact ⟨a, b, ha_pos, hb_pos, hA_eq⟩
  · rintro ⟨a, b, ha, hb, rfl⟩
    refine ⟨isIrreducible_vecMulVec ha hb, ?_⟩
    have hle : (Matrix.vecMulVec a b).rank ≤ 1 := Matrix.rank_vecMulVec_le a b
    let idx0 : Fin n := ⟨0, NeZero.pos n⟩
    let v : Fin n → ℝ := (Matrix.vecMulVec a b).mulVecLin (Pi.single idx0 1)
    have hv_ne : v ≠ 0 := by
      intro h0
      have h1 : v idx0 = 0 := congrFun h0 idx0
      simp only [v, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply,
        Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte] at h1
      exact (mul_pos (ha idx0) (hb idx0)).ne' h1
    have _ : Nontrivial (LinearMap.range (Matrix.vecMulVec a b).mulVecLin) :=
      ⟨⟨⟨v, LinearMap.mem_range_self _ _⟩, 0, fun h ↦ hv_ne (congrArg Subtype.val h)⟩⟩
    have hpos : 0 < (Matrix.vecMulVec a b).rank := by
      rw [Matrix.rank]
      exact Module.finrank_pos
    omega

end RankOneMatrix

/-! ### 2. Weighted Aggregates and Rank-One Network SIR Vector Field -/

section WeightedAggregates

/-- Weighted aggregate of infected individuals $\bar{y} = \sum_j b_j y_j$. -/
def sirWeightedInfected {n : ℕ} (b y : Fin n → ℝ) : ℝ :=
  ∑ j, b j * y j

/-- Defining equality for `Papers.arxiv_2309_14583.sirWeightedInfected`. -/
theorem sirWeightedInfected_def {n : ℕ} (b y : Fin n → ℝ) :
    sirWeightedInfected b y = ∑ j, b j * y j := rfl

/-- Weighted aggregate of susceptible individuals $\bar{x} = \sum_j b_j x_j$. -/
def sirWeightedSusceptible {n : ℕ} (b x : Fin n → ℝ) : ℝ :=
  ∑ j, b j * x j

/-- Defining equality for `Papers.arxiv_2309_14583.sirWeightedSusceptible`. -/
theorem sirWeightedSusceptible_def {n : ℕ} (b x : Fin n → ℝ) :
    sirWeightedSusceptible b x = ∑ j, b j * x j := rfl

/-- Effective susceptibility-weighted aggregate $\tilde{x} = \sum_j a_j b_j x_j$. -/
def sirEffectiveSusceptible {n : ℕ} (a b x : Fin n → ℝ) : ℝ :=
  ∑ j, a j * b j * x j

/-- Defining equality for `Papers.arxiv_2309_14583.sirEffectiveSusceptible`. -/
theorem sirEffectiveSusceptible_def {n : ℕ} (a b x : Fin n → ℝ) :
    sirEffectiveSusceptible a b x = ∑ j, a j * b j * x j := rfl

@[simp, grind =]
theorem sirWeightedInfected_zero_right {n : ℕ} (b : Fin n → ℝ) :
    sirWeightedInfected b 0 = 0 := by
  simp [sirWeightedInfected_def]

@[simp, grind =]
theorem sirWeightedInfected_zero_left {n : ℕ} (y : Fin n → ℝ) :
    sirWeightedInfected 0 y = 0 := by
  simp [sirWeightedInfected_def]

@[simp, grind =]
theorem sirWeightedInfected_add {n : ℕ} (b y₁ y₂ : Fin n → ℝ) :
    sirWeightedInfected b (y₁ + y₂) = sirWeightedInfected b y₁ + sirWeightedInfected b y₂ := by
  simp [sirWeightedInfected_def, mul_add, Finset.sum_add_distrib]

@[simp, grind =]
theorem sirWeightedInfected_sub {n : ℕ} (b y₁ y₂ : Fin n → ℝ) :
    sirWeightedInfected b (y₁ - y₂) = sirWeightedInfected b y₁ - sirWeightedInfected b y₂ := by
  simp [sirWeightedInfected_def, mul_sub, Finset.sum_sub_distrib]

@[simp, grind =]
theorem sirWeightedInfected_smul {n : ℕ} (b : Fin n → ℝ) (c : ℝ) (y : Fin n → ℝ) :
    sirWeightedInfected b (c • y) = c * sirWeightedInfected b y := by
  simp only [sirWeightedInfected_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

@[simp, grind =]
theorem sirWeightedSusceptible_zero_right {n : ℕ} (b : Fin n → ℝ) :
    sirWeightedSusceptible b 0 = 0 := by
  simp [sirWeightedSusceptible_def]

@[simp, grind =]
theorem sirWeightedSusceptible_zero_left {n : ℕ} (x : Fin n → ℝ) :
    sirWeightedSusceptible 0 x = 0 := by
  simp [sirWeightedSusceptible_def]

@[simp, grind =]
theorem sirWeightedSusceptible_add {n : ℕ} (b x₁ x₂ : Fin n → ℝ) :
    sirWeightedSusceptible b (x₁ + x₂) =
      sirWeightedSusceptible b x₁ + sirWeightedSusceptible b x₂ := by
  simp [sirWeightedSusceptible_def, mul_add, Finset.sum_add_distrib]

@[simp, grind =]
theorem sirWeightedSusceptible_sub {n : ℕ} (b x₁ x₂ : Fin n → ℝ) :
    sirWeightedSusceptible b (x₁ - x₂) =
      sirWeightedSusceptible b x₁ - sirWeightedSusceptible b x₂ := by
  simp [sirWeightedSusceptible_def, mul_sub, Finset.sum_sub_distrib]

@[simp, grind =]
theorem sirWeightedSusceptible_smul {n : ℕ} (b : Fin n → ℝ) (c : ℝ) (x : Fin n → ℝ) :
    sirWeightedSusceptible b (c • x) = c * sirWeightedSusceptible b x := by
  simp only [sirWeightedSusceptible_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

@[simp, grind =]
theorem sirEffectiveSusceptible_zero_right {n : ℕ} (a b : Fin n → ℝ) :
    sirEffectiveSusceptible a b 0 = 0 := by
  simp [sirEffectiveSusceptible_def]

@[simp, grind =]
theorem sirEffectiveSusceptible_add {n : ℕ} (a b x₁ x₂ : Fin n → ℝ) :
    sirEffectiveSusceptible a b (x₁ + x₂) =
      sirEffectiveSusceptible a b x₁ + sirEffectiveSusceptible a b x₂ := by
  simp [sirEffectiveSusceptible_def, mul_add, Finset.sum_add_distrib]

@[simp, grind =]
theorem sirEffectiveSusceptible_sub {n : ℕ} (a b x₁ x₂ : Fin n → ℝ) :
    sirEffectiveSusceptible a b (x₁ - x₂) =
      sirEffectiveSusceptible a b x₁ - sirEffectiveSusceptible a b x₂ := by
  simp [sirEffectiveSusceptible_def, mul_sub, Finset.sum_sub_distrib]

@[simp, grind =]
theorem sirEffectiveSusceptible_smul {n : ℕ} (a b : Fin n → ℝ) (c : ℝ) (x : Fin n → ℝ) :
    sirEffectiveSusceptible a b (c • x) = c * sirEffectiveSusceptible a b x := by
  simp only [sirEffectiveSusceptible_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Nonnegativity of `sirWeightedInfected b y` for `b ≥ 0` and `y ≥ 0`. -/
theorem sirWeightedInfected_nonneg {n : ℕ} {b y : Fin n → ℝ}
    (hb : ∀ j, 0 ≤ b j) (hy : ∀ j, 0 ≤ y j) : 0 ≤ sirWeightedInfected b y :=
  Finset.sum_nonneg fun j _ ↦ mul_nonneg (hb j) (hy j)

/-- Nonnegativity of `sirWeightedSusceptible b x` for `b ≥ 0` and `x ≥ 0`. -/
theorem sirWeightedSusceptible_nonneg {n : ℕ} {b x : Fin n → ℝ}
    (hb : ∀ j, 0 ≤ b j) (hx : ∀ j, 0 ≤ x j) : 0 ≤ sirWeightedSusceptible b x :=
  Finset.sum_nonneg fun j _ ↦ mul_nonneg (hb j) (hx j)

/-- Nonnegativity of `sirEffectiveSusceptible a b x` for `a ≥ 0`, `b ≥ 0`, and `x ≥ 0`. -/
theorem sirEffectiveSusceptible_nonneg {n : ℕ} {a b x : Fin n → ℝ}
    (ha : ∀ j, 0 ≤ a j) (hb : ∀ j, 0 ≤ b j) (hx : ∀ j, 0 ≤ x j) :
    0 ≤ sirEffectiveSusceptible a b x :=
  Finset.sum_nonneg fun j _ ↦ mul_nonneg (mul_nonneg (ha j) (hb j)) (hx j)

/-- Strict positivity of `sirWeightedInfected b y` when `b > 0`, `y ≥ 0`, and `y ≠ 0`. -/
theorem sirWeightedInfected_pos_of_ne_zero {n : ℕ} {b y : Fin n → ℝ}
    (hb : ∀ j, 0 < b j) (hy : ∀ j, 0 ≤ y j) (hy_ne : y ≠ 0) :
    0 < sirWeightedInfected b y := by
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hy_ne
  exact Finset.sum_pos' (fun j _ ↦ mul_nonneg (hb j).le (hy j))
    ⟨j₀, Finset.mem_univ j₀, mul_pos (hb j₀) (lt_of_le_of_ne (hy j₀) hj₀.symm)⟩

/-- Strict positivity of `sirWeightedSusceptible b x` when `b > 0`, `x ≥ 0`, and `x ≠ 0`. -/
theorem sirWeightedSusceptible_pos_of_ne_zero {n : ℕ} {b x : Fin n → ℝ}
    (hb : ∀ j, 0 < b j) (hx : ∀ j, 0 ≤ x j) (hx_ne : x ≠ 0) :
    0 < sirWeightedSusceptible b x :=
  sirWeightedInfected_pos_of_ne_zero hb hx hx_ne

/-- Strict positivity of `sirEffectiveSusceptible a b x` when `a > 0`, `b > 0`, `x ≥ 0`, and
`x ≠ 0`. -/
theorem sirEffectiveSusceptible_pos_of_ne_zero {n : ℕ} {a b x : Fin n → ℝ}
    (ha : ∀ j, 0 < a j) (hb : ∀ j, 0 < b j) (hx : ∀ j, 0 ≤ x j) (hx_ne : x ≠ 0) :
    0 < sirEffectiveSusceptible a b x := by
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hx_ne
  exact Finset.sum_pos' (fun j _ ↦ mul_nonneg (mul_nonneg (ha j).le (hb j).le) (hx j))
    ⟨j₀, Finset.mem_univ j₀,
      mul_pos (mul_pos (ha j₀) (hb j₀)) (lt_of_le_of_ne (hx j₀) hj₀.symm)⟩

/-- For `b > 0` and `y ≥ 0`, `sirWeightedInfected b y = 0` iff `y = 0`. -/
theorem sirWeightedInfected_eq_zero_iff {n : ℕ} {b y : Fin n → ℝ}
    (hb : ∀ j, 0 < b j) (hy : ∀ j, 0 ≤ y j) :
    sirWeightedInfected b y = 0 ↔ y = 0 := by
  constructor
  · intro h0
    by_contra hne
    exact (sirWeightedInfected_pos_of_ne_zero hb hy hne).ne' h0
  · rintro rfl
    exact sirWeightedInfected_zero_right b

/-- For `b > 0` and `x ≥ 0`, `sirWeightedSusceptible b x = 0` iff `x = 0`. -/
theorem sirWeightedSusceptible_eq_zero_iff {n : ℕ} {b x : Fin n → ℝ}
    (hb : ∀ j, 0 < b j) (hx : ∀ j, 0 ≤ x j) :
    sirWeightedSusceptible b x = 0 ↔ x = 0 :=
  sirWeightedInfected_eq_zero_iff hb hx

/-- Monotonicity of `sirWeightedSusceptible b` with respect to entrywise order for `b ≥ 0`. -/
theorem sirWeightedSusceptible_mono {n : ℕ} {b x₁ x₂ : Fin n → ℝ}
    (hb : ∀ j, 0 ≤ b j) (hx : x₁ ≤ x₂) :
    sirWeightedSusceptible b x₁ ≤ sirWeightedSusceptible b x₂ :=
  Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hx j) (hb j)

/-- Continuity of `y ↦ sirWeightedInfected b y`. -/
theorem continuous_sirWeightedInfected {n : ℕ} (b : Fin n → ℝ) :
    Continuous (sirWeightedInfected b) := by
  rw [show sirWeightedInfected b = fun y : Fin n → ℝ ↦ ∑ j, b j * y j from rfl]
  fun_prop

/-- Continuity of `x ↦ sirWeightedSusceptible b x`. -/
theorem continuous_sirWeightedSusceptible {n : ℕ} (b : Fin n → ℝ) :
    Continuous (sirWeightedSusceptible b) := by
  rw [show sirWeightedSusceptible b = fun x : Fin n → ℝ ↦ ∑ j, b j * x j from rfl]
  fun_prop

/-- Continuity of `x ↦ sirEffectiveSusceptible a b x`. -/
theorem continuous_sirEffectiveSusceptible {n : ℕ} (a b : Fin n → ℝ) :
    Continuous (sirEffectiveSusceptible a b) := by
  rw [show sirEffectiveSusceptible a b = fun x : Fin n → ℝ ↦ ∑ j, a j * b j * x j from rfl]
  fun_prop

/-- Coordinate evaluation of the susceptible drift for a rank-one interaction matrix
`Matrix.vecMulVec a b`. -/
@[simp high, grind =]
theorem networkSIRField_vecMulVec_fst_apply {n : ℕ} (a b : Fin n → ℝ) (γ : ℝ)
    (z : (Fin n → ℝ) × (Fin n → ℝ)) (i : Fin n) :
    (networkSIRField (Matrix.vecMulVec a b) γ z).1 i =
      -a i * z.1 i * sirWeightedInfected b z.2 := by
  rw [networkSIRField_fst_apply, sirWeightedInfected_def]
  simp only [Matrix.vecMulVec_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Coordinate evaluation of the infected drift for a rank-one interaction matrix
`Matrix.vecMulVec a b`. -/
@[simp high, grind =]
theorem networkSIRField_vecMulVec_snd_apply {n : ℕ} (a b : Fin n → ℝ) (γ : ℝ)
    (z : (Fin n → ℝ) × (Fin n → ℝ)) (i : Fin n) :
    (networkSIRField (Matrix.vecMulVec a b) γ z).2 i =
      a i * z.1 i * sirWeightedInfected b z.2 - γ * z.2 i := by
  rw [networkSIRField_snd_apply, sirWeightedInfected_def]
  simp only [Matrix.vecMulVec_apply, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Spectral radius identity $\lambda_{\max}([x] a b^T) = \tilde{x}$ for entrywise nonnegative
vectors `a`, `b`, and `x`. -/
theorem perronRoot_diagonal_mul_vecMulVec {n : ℕ} {a b x : Fin n → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (hx : ∀ i, 0 ≤ x i) :
    Matrix.perronRoot (Matrix.diagonal x * Matrix.vecMulVec a b) =
      sirEffectiveSusceptible a b x := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Matrix.perronRoot_def, sirEffectiveSusceptible_def]
  · have _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    let M : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal x * Matrix.vecMulVec a b
    have hM_nn : ∀ i j, 0 ≤ M i j := fun i j ↦ by
      change 0 ≤ (Matrix.diagonal x * Matrix.vecMulVec a b) i j
      rw [Matrix.diagonal_mul, Matrix.vecMulVec_apply]
      exact mul_nonneg (hx i) (mul_nonneg (ha i) (hb j))
    obtain ⟨r, hr0, hspec, v, hv0, hv_ne, hMv⟩ :=
      Matrix.exists_mulVec_eq_smul_of_nonneg hM_nn
    have hr_eq : Matrix.perronRoot M = r := by
      rw [Matrix.perronRoot_def, hspec, ENNReal.toReal_ofReal hr0]
    have hmulVec : ∀ w : Fin n → ℝ, M *ᵥ w = (sirWeightedInfected b w) • (fun i ↦ x i * a i) := by
      intro w
      ext i
      simp only [M, Matrix.mulVec, dotProduct, Matrix.diagonal_mul, Matrix.vecMulVec_apply,
        Pi.smul_apply, smul_eq_mul, sirWeightedInfected_def, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hbw_eq : sirWeightedInfected b (M *ᵥ v) = r * sirWeightedInfected b v := by
      rw [hMv, sirWeightedInfected_smul]
    have hbw_lhs : sirWeightedInfected b (M *ᵥ v) =
        sirEffectiveSusceptible a b x * sirWeightedInfected b v := by
      rw [hmulVec v, sirWeightedInfected_smul, sirWeightedInfected_def, sirEffectiveSusceptible_def]
      rw [mul_comm]
      congr 1
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    by_cases hbv : sirWeightedInfected b v = 0
    · have hMv0 : M *ᵥ v = 0 := by rw [hmulVec v, hbv, zero_smul]
      obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv_ne
      have hr_zero : r = 0 := by
        have hi := congrFun hMv i₀
        rw [hMv0, Pi.zero_apply, Pi.smul_apply, smul_eq_mul] at hi
        exact (mul_eq_zero.mp hi.symm).resolve_right hi₀
      have hu_nn : 0 ≤ (fun i ↦ x i * a i) := fun i ↦ mul_nonneg (hx i) (ha i)
      by_cases hu0 : (fun i ↦ x i * a i) = 0
      · have htilde0 : sirEffectiveSusceptible a b x = 0 := by
          rw [sirEffectiveSusceptible_def]
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          have hj : x j * a j = 0 := congrFun hu0 j
          calc a j * b j * x j = (x j * a j) * b j := by ring
            _ = 0 := by rw [hj, zero_mul]
        rw [hr_eq, hr_zero, htilde0]
      · have hMu : M *ᵥ (fun i ↦ x i * a i) =
            (sirEffectiveSusceptible a b x) • (fun i ↦ x i * a i) := by
          rw [hmulVec]
          congr 1
          rw [sirWeightedInfected_def, sirEffectiveSusceptible_def]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
        have hcw := Matrix.ofReal_le_spectralRadius_of_smul_le_mulVec hM_nn hu_nn hu0 hMu.ge
        rw [hspec, hr_zero, ENNReal.ofReal_zero, nonpos_iff_eq_zero,
          ENNReal.ofReal_eq_zero] at hcw
        have htilde0 : sirEffectiveSusceptible a b x = 0 :=
          le_antisymm hcw (sirEffectiveSusceptible_nonneg ha hb hx)
        rw [hr_eq, hr_zero, htilde0]
    · rw [hbw_lhs] at hbw_eq
      rw [hr_eq]
      exact (mul_right_cancel₀ hbv hbw_eq).symm

end WeightedAggregates

/-! ### 3. Coordinate and Aggregate Time Derivatives -/

section AggregateDerivatives

/-- Rank-one coordinate derivative of `(z s).1 i` within `Set.Ici 0`. -/
theorem hasDerivWithinAt_vecMulVec_susceptible {n : ℕ} {a b : Fin n → ℝ} {γ : ℝ}
    {z₀ : (Fin n → ℝ) × (Fin n → ℝ)} {z : ℝ → (Fin n → ℝ) × (Fin n → ℝ)}
    (hz : IsGlobalForwardODESol (networkSIRField (Matrix.vecMulVec a b) γ) univ z₀ z)
    {t : ℝ} (ht : t ∈ Ici 0) (i : Fin n) :
    HasDerivWithinAt (fun s ↦ (z s).1 i)
      (-a i * (z t).1 i * sirWeightedInfected b (z t).2) (Ici 0) t := by
  refine (hasDerivWithinAt_susceptible hz ht i).congr_deriv ?_
  rw [← networkSIRField_fst_apply (Matrix.vecMulVec a b) γ (z t) i,
    networkSIRField_vecMulVec_fst_apply]

/-- Rank-one interior coordinate derivative of `(z s).1 i` at `t > 0`. -/
theorem hasDerivAt_vecMulVec_susceptible {n : ℕ} {a b : Fin n → ℝ} {γ : ℝ}
    {z₀ : (Fin n → ℝ) × (Fin n → ℝ)} {z : ℝ → (Fin n → ℝ) × (Fin n → ℝ)}
    (hz : IsGlobalForwardODESol (networkSIRField (Matrix.vecMulVec a b) γ) univ z₀ z)
    {t : ℝ} (ht : 0 < t) (i : Fin n) :
    HasDerivAt (fun s ↦ (z s).1 i)
      (-a i * (z t).1 i * sirWeightedInfected b (z t).2) t :=
  (hasDerivWithinAt_vecMulVec_susceptible hz ht.le i).hasDerivAt (Ici_mem_nhds ht)

/-- Rank-one coordinate derivative of `(z s).2 i` within `Set.Ici 0`. -/
theorem hasDerivWithinAt_vecMulVec_infected {n : ℕ} {a b : Fin n → ℝ} {γ : ℝ}
    {z₀ : (Fin n → ℝ) × (Fin n → ℝ)} {z : ℝ → (Fin n → ℝ) × (Fin n → ℝ)}
    (hz : IsGlobalForwardODESol (networkSIRField (Matrix.vecMulVec a b) γ) univ z₀ z)
    {t : ℝ} (ht : t ∈ Ici 0) (i : Fin n) :
    HasDerivWithinAt (fun s ↦ (z s).2 i)
      (a i * (z t).1 i * sirWeightedInfected b (z t).2 - γ * (z t).2 i) (Ici 0) t := by
  refine (hasDerivWithinAt_infected hz ht i).congr_deriv ?_
  rw [← networkSIRField_snd_apply (Matrix.vecMulVec a b) γ (z t) i,
    networkSIRField_vecMulVec_snd_apply]

/-- Rank-one interior coordinate derivative of `(z s).2 i` at `t > 0`. -/
theorem hasDerivAt_vecMulVec_infected {n : ℕ} {a b : Fin n → ℝ} {γ : ℝ}
    {z₀ : (Fin n → ℝ) × (Fin n → ℝ)} {z : ℝ → (Fin n → ℝ) × (Fin n → ℝ)}
    (hz : IsGlobalForwardODESol (networkSIRField (Matrix.vecMulVec a b) γ) univ z₀ z)
    {t : ℝ} (ht : 0 < t) (i : Fin n) :
    HasDerivAt (fun s ↦ (z s).2 i)
      (a i * (z t).1 i * sirWeightedInfected b (z t).2 - γ * (z t).2 i) t :=
  (hasDerivWithinAt_vecMulVec_infected hz ht.le i).hasDerivAt (Ici_mem_nhds ht)

/-- **Aggregate susceptible ODE** $\dot{\bar{x}} = -\bar{y}\tilde{x}$ within `Set.Ici 0`. -/
theorem hasDerivWithinAt_sirWeightedSusceptible {n : ℕ} {a b : Fin n → ℝ} {γ : ℝ}
    {z₀ : (Fin n → ℝ) × (Fin n → ℝ)} {z : ℝ → (Fin n → ℝ) × (Fin n → ℝ)}
    (hz : IsGlobalForwardODESol (networkSIRField (Matrix.vecMulVec a b) γ) univ z₀ z)
    {t : ℝ} (ht : t ∈ Ici 0) :
    HasDerivWithinAt (fun s ↦ sirWeightedSusceptible b (z s).1)
      (-sirWeightedInfected b (z t).2 * sirEffectiveSusceptible a b (z t).1) (Ici 0) t := by
  have hsum : HasDerivWithinAt (fun s ↦ ∑ j, b j * (z s).1 j)
      (∑ j, b j * (-a j * (z t).1 j * sirWeightedInfected b (z t).2)) (Ici 0) t :=
    HasDerivWithinAt.fun_sum fun j _ ↦
      (hasDerivWithinAt_vecMulVec_susceptible hz ht j).const_mul (b j)
  refine (hsum.congr (fun _ _ ↦ rfl) rfl).congr_deriv ?_
  rw [sirEffectiveSusceptible_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- `derivWithin` form of $\dot{\bar{x}} = -\bar{y}\tilde{x}$ on `Set.Ici 0`. -/
theorem derivWithin_sirWeightedSusceptible {n : ℕ} {a b : Fin n → ℝ} {γ : ℝ}
    {z₀ : (Fin n → ℝ) × (Fin n → ℝ)} {z : ℝ → (Fin n → ℝ) × (Fin n → ℝ)}
    (hz : IsGlobalForwardODESol (networkSIRField (Matrix.vecMulVec a b) γ) univ z₀ z)
    {t : ℝ} (ht : t ∈ Ici 0) :
    derivWithin (fun s ↦ sirWeightedSusceptible b (z s).1) (Ici 0) t =
      -sirWeightedInfected b (z t).2 * sirEffectiveSusceptible a b (z t).1 :=
  (hasDerivWithinAt_sirWeightedSusceptible hz ht).derivWithin (uniqueDiffOn_Ici 0 t ht)

/-- Interior `HasDerivAt` form of $\dot{\bar{x}} = -\bar{y}\tilde{x}$ at `t > 0`. -/
theorem hasDerivAt_sirWeightedSusceptible {n : ℕ} {a b : Fin n → ℝ} {γ : ℝ}
    {z₀ : (Fin n → ℝ) × (Fin n → ℝ)} {z : ℝ → (Fin n → ℝ) × (Fin n → ℝ)}
    (hz : IsGlobalForwardODESol (networkSIRField (Matrix.vecMulVec a b) γ) univ z₀ z)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s ↦ sirWeightedSusceptible b (z s).1)
      (-sirWeightedInfected b (z t).2 * sirEffectiveSusceptible a b (z t).1) t :=
  (hasDerivWithinAt_sirWeightedSusceptible hz ht.le).hasDerivAt (Ici_mem_nhds ht)

/-- Interior `deriv` form of $\dot{\bar{x}} = -\bar{y}\tilde{x}$ at `t > 0`. -/
theorem deriv_sirWeightedSusceptible {n : ℕ} {a b : Fin n → ℝ} {γ : ℝ}
    {z₀ : (Fin n → ℝ) × (Fin n → ℝ)} {z : ℝ → (Fin n → ℝ) × (Fin n → ℝ)}
    (hz : IsGlobalForwardODESol (networkSIRField (Matrix.vecMulVec a b) γ) univ z₀ z)
    {t : ℝ} (ht : 0 < t) :
    deriv (fun s ↦ sirWeightedSusceptible b (z s).1) t =
      -sirWeightedInfected b (z t).2 * sirEffectiveSusceptible a b (z t).1 :=
  (hasDerivAt_sirWeightedSusceptible hz ht).deriv

/-- **Aggregate infected ODE** $\dot{\bar{y}} = \bar{y}(\tilde{x} - \gamma)$ within `Set.Ici 0`. -/
theorem hasDerivWithinAt_sirWeightedInfected {n : ℕ} {a b : Fin n → ℝ} {γ : ℝ}
    {z₀ : (Fin n → ℝ) × (Fin n → ℝ)} {z : ℝ → (Fin n → ℝ) × (Fin n → ℝ)}
    (hz : IsGlobalForwardODESol (networkSIRField (Matrix.vecMulVec a b) γ) univ z₀ z)
    {t : ℝ} (ht : t ∈ Ici 0) :
    HasDerivWithinAt (fun s ↦ sirWeightedInfected b (z s).2)
      (sirWeightedInfected b (z t).2 * (sirEffectiveSusceptible a b (z t).1 - γ)) (Ici 0) t := by
  have hsum : HasDerivWithinAt (fun s ↦ ∑ j, b j * (z s).2 j)
      (∑ j, b j * (a j * (z t).1 j * sirWeightedInfected b (z t).2 - γ * (z t).2 j))
      (Ici 0) t :=
    HasDerivWithinAt.fun_sum fun j _ ↦
      (hasDerivWithinAt_vecMulVec_infected hz ht j).const_mul (b j)
  refine (hsum.congr (fun _ _ ↦ rfl) rfl).congr_deriv ?_
  have hsplit :
      ∑ j, b j * (a j * (z t).1 j * sirWeightedInfected b (z t).2 - γ * (z t).2 j) =
      (∑ j, a j * b j * (z t).1 j * sirWeightedInfected b (z t).2) -
        ∑ j, γ * (b j * (z t).2 j) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsplit, ← Finset.sum_mul, ← Finset.mul_sum, ← sirEffectiveSusceptible_def,
    ← sirWeightedInfected_def]
  ring

/-- `derivWithin` form of $\dot{\bar{y}} = \bar{y}(\tilde{x} - \gamma)$ on `Set.Ici 0`. -/
theorem derivWithin_sirWeightedInfected {n : ℕ} {a b : Fin n → ℝ} {γ : ℝ}
    {z₀ : (Fin n → ℝ) × (Fin n → ℝ)} {z : ℝ → (Fin n → ℝ) × (Fin n → ℝ)}
    (hz : IsGlobalForwardODESol (networkSIRField (Matrix.vecMulVec a b) γ) univ z₀ z)
    {t : ℝ} (ht : t ∈ Ici 0) :
    derivWithin (fun s ↦ sirWeightedInfected b (z s).2) (Ici 0) t =
      sirWeightedInfected b (z t).2 * (sirEffectiveSusceptible a b (z t).1 - γ) :=
  (hasDerivWithinAt_sirWeightedInfected hz ht).derivWithin (uniqueDiffOn_Ici 0 t ht)

/-- Interior `HasDerivAt` form of $\dot{\bar{y}} = \bar{y}(\tilde{x} - \gamma)$ at `t > 0`. -/
theorem hasDerivAt_sirWeightedInfected {n : ℕ} {a b : Fin n → ℝ} {γ : ℝ}
    {z₀ : (Fin n → ℝ) × (Fin n → ℝ)} {z : ℝ → (Fin n → ℝ) × (Fin n → ℝ)}
    (hz : IsGlobalForwardODESol (networkSIRField (Matrix.vecMulVec a b) γ) univ z₀ z)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s ↦ sirWeightedInfected b (z s).2)
      (sirWeightedInfected b (z t).2 * (sirEffectiveSusceptible a b (z t).1 - γ)) t :=
  (hasDerivWithinAt_sirWeightedInfected hz ht.le).hasDerivAt (Ici_mem_nhds ht)

/-- Interior `deriv` form of $\dot{\bar{y}} = \bar{y}(\tilde{x} - \gamma)$ at `t > 0`. -/
theorem deriv_sirWeightedInfected {n : ℕ} {a b : Fin n → ℝ} {γ : ℝ}
    {z₀ : (Fin n → ℝ) × (Fin n → ℝ)} {z : ℝ → (Fin n → ℝ) × (Fin n → ℝ)}
    (hz : IsGlobalForwardODESol (networkSIRField (Matrix.vecMulVec a b) γ) univ z₀ z)
    {t : ℝ} (ht : 0 < t) :
    deriv (fun s ↦ sirWeightedInfected b (z s).2) t =
      sirWeightedInfected b (z t).2 * (sirEffectiveSusceptible a b (z t).1 - γ) :=
  (hasDerivAt_sirWeightedInfected hz ht).deriv

/-- **Effective susceptible ODE** $\dot{\tilde{x}} = -\bar{y} \sum_j a_j^2 b_j x_j$ within
`Set.Ici 0`. -/
theorem hasDerivWithinAt_sirEffectiveSusceptible {n : ℕ} {a b : Fin n → ℝ} {γ : ℝ}
    {z₀ : (Fin n → ℝ) × (Fin n → ℝ)} {z : ℝ → (Fin n → ℝ) × (Fin n → ℝ)}
    (hz : IsGlobalForwardODESol (networkSIRField (Matrix.vecMulVec a b) γ) univ z₀ z)
    {t : ℝ} (ht : t ∈ Ici 0) :
    HasDerivWithinAt (fun s ↦ sirEffectiveSusceptible a b (z s).1)
      (-sirWeightedInfected b (z t).2 * ∑ j, a j ^ 2 * b j * (z t).1 j) (Ici 0) t := by
  have hsum : HasDerivWithinAt (fun s ↦ ∑ j, (a j * b j) * (z s).1 j)
      (∑ j, (a j * b j) * (-a j * (z t).1 j * sirWeightedInfected b (z t).2)) (Ici 0) t :=
    HasDerivWithinAt.fun_sum fun j _ ↦
      (hasDerivWithinAt_vecMulVec_susceptible hz ht j).const_mul (a j * b j)
  refine (hsum.congr (fun s _ ↦ ?_) ?_).congr_deriv ?_
  · simp only [sirEffectiveSusceptible_def]
  · simp only [sirEffectiveSusceptible_def]
  · rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- `derivWithin` form of $\dot{\tilde{x}} = -\bar{y} \sum_j a_j^2 b_j x_j$ on `Set.Ici 0`. -/
theorem derivWithin_sirEffectiveSusceptible {n : ℕ} {a b : Fin n → ℝ} {γ : ℝ}
    {z₀ : (Fin n → ℝ) × (Fin n → ℝ)} {z : ℝ → (Fin n → ℝ) × (Fin n → ℝ)}
    (hz : IsGlobalForwardODESol (networkSIRField (Matrix.vecMulVec a b) γ) univ z₀ z)
    {t : ℝ} (ht : t ∈ Ici 0) :
    derivWithin (fun s ↦ sirEffectiveSusceptible a b (z s).1) (Ici 0) t =
      -sirWeightedInfected b (z t).2 * ∑ j, a j ^ 2 * b j * (z t).1 j :=
  (hasDerivWithinAt_sirEffectiveSusceptible hz ht).derivWithin (uniqueDiffOn_Ici 0 t ht)

/-- Interior `HasDerivAt` form of $\dot{\tilde{x}} = -\bar{y} \sum_j a_j^2 b_j x_j$ at `t > 0`. -/
theorem hasDerivAt_sirEffectiveSusceptible {n : ℕ} {a b : Fin n → ℝ} {γ : ℝ}
    {z₀ : (Fin n → ℝ) × (Fin n → ℝ)} {z : ℝ → (Fin n → ℝ) × (Fin n → ℝ)}
    (hz : IsGlobalForwardODESol (networkSIRField (Matrix.vecMulVec a b) γ) univ z₀ z)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s ↦ sirEffectiveSusceptible a b (z s).1)
      (-sirWeightedInfected b (z t).2 * ∑ j, a j ^ 2 * b j * (z t).1 j) t :=
  (hasDerivWithinAt_sirEffectiveSusceptible hz ht.le).hasDerivAt (Ici_mem_nhds ht)

/-- Interior `deriv` form of $\dot{\tilde{x}} = -\bar{y} \sum_j a_j^2 b_j x_j$ at `t > 0`. -/
theorem deriv_sirEffectiveSusceptible {n : ℕ} {a b : Fin n → ℝ} {γ : ℝ}
    {z₀ : (Fin n → ℝ) × (Fin n → ℝ)} {z : ℝ → (Fin n → ℝ) × (Fin n → ℝ)}
    (hz : IsGlobalForwardODESol (networkSIRField (Matrix.vecMulVec a b) γ) univ z₀ z)
    {t : ℝ} (ht : 0 < t) :
    deriv (fun s ↦ sirEffectiveSusceptible a b (z s).1) t =
      -sirWeightedInfected b (z t).2 * ∑ j, a j ^ 2 * b j * (z t).1 j :=
  (hasDerivAt_sirEffectiveSusceptible hz ht).deriv

/-- Exact integrating-factor formula
$\bar{y}(t) = \bar{y}(0) \exp\left(\int_0^t (\tilde{x}(s) - \gamma)\, ds\right)$ for `t ≥ 0`. -/
theorem sirWeightedInfected_eq_mul_exp {n : ℕ} {a b : Fin n → ℝ} {γ : ℝ}
    {z₀ : (Fin n → ℝ) × (Fin n → ℝ)} {z : ℝ → (Fin n → ℝ) × (Fin n → ℝ)}
    (hz : IsGlobalForwardODESol (networkSIRField (Matrix.vecMulVec a b) γ) univ z₀ z)
    {t : ℝ} (ht : 0 ≤ t) :
    sirWeightedInfected b (z t).2 =
      sirWeightedInfected b (z 0).2 *
        Real.exp (∫ s in 0..t, (sirEffectiveSusceptible a b (z s).1 - γ)) := by
  have hg : ContinuousOn (fun s ↦ sirEffectiveSusceptible a b (z s).1 - γ) (Ici 0) :=
    ((continuous_sirEffectiveSusceptible a b).comp_continuousOn
      (continuous_fst.comp_continuousOn hz.continuousOn)).sub continuousOn_const
  have hsol := TauCeti.eq_exp_integral_smul_of_hasDerivWithinAt_smul ordConnected_Ici hg
    (P := fun s ↦ sirWeightedInfected b (z s).2)
    (fun s hs ↦ by
      simpa only [smul_eq_mul, mul_comm] using hasDerivWithinAt_sirWeightedInfected hz hs)
    self_mem_Ici ht
  simpa only [smul_eq_mul, mul_comm] using hsol

/-- **Unconditional positivity of the weighted infected aggregate $\bar{y}(t)$**: if `b > 0`,
`0 < γ`, `z 0 ∈ sirStateSpace n`, and `(z 0).2 ≠ 0`, then `0 < sirWeightedInfected b (z t).2` for
all `t ≥ 0`. -/
theorem sirWeightedInfected_pos {n : ℕ} {a b : Fin n → ℝ} {γ : ℝ}
    {z : ℝ → (Fin n → ℝ) × (Fin n → ℝ)}
    (hb : ∀ i, 0 < b i) (hz0 : z 0 ∈ sirStateSpace n) (hy0 : (z 0).2 ≠ 0)
    (hz : IsGlobalForwardODESol (networkSIRField (Matrix.vecMulVec a b) γ) univ (z 0) z) :
    ∀ t ≥ 0, 0 < sirWeightedInfected b (z t).2 := by
  have hy0_pos : 0 < sirWeightedInfected b (z 0).2 :=
    sirWeightedInfected_pos_of_ne_zero hb
      (infected_nonneg_of_mem_sirStateSpace hz0) hy0
  intro t ht
  rw [sirWeightedInfected_eq_mul_exp hz ht]
  exact mul_pos hy0_pos (Real.exp_pos _)

/-- Nonincreasing property of `t ↦ sirWeightedSusceptible b (z t).1` on `[0, ∞)` for `a ≥ 0`,
`b ≥ 0`, `0 ≤ γ`, and `z 0 ∈ sirStateSpace n`. -/
theorem antitoneOn_sirWeightedSusceptible {n : ℕ} {a b : Fin n → ℝ} {γ : ℝ}
    {z : ℝ → (Fin n → ℝ) × (Fin n → ℝ)}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (hγ : 0 ≤ γ)
    (hz0 : z 0 ∈ sirStateSpace n)
    (hz : IsGlobalForwardODESol (networkSIRField (Matrix.vecMulVec a b) γ) univ (z 0) z) :
    AntitoneOn (fun t ↦ sirWeightedSusceptible b (z t).1) (Ici 0) := by
  have hA_nn : ∀ i j, 0 ≤ Matrix.vecMulVec a b i j := fun i j ↦ by
    rw [Matrix.vecMulVec_apply]; exact mul_nonneg (ha i) (hb j)
  intro s hs t ht hst
  exact Finset.sum_le_sum fun j _ ↦
    mul_le_mul_of_nonneg_left
      (susceptible_antitoneOn_of_nonneg hA_nn hγ hz0 hz j hs ht hst) (hb j)

/-- Nonincreasing property of `t ↦ sirEffectiveSusceptible a b (z t).1` on `[0, ∞)` for `a ≥ 0`,
`b ≥ 0`, `0 ≤ γ`, and `z 0 ∈ sirStateSpace n`. -/
theorem antitoneOn_sirEffectiveSusceptible {n : ℕ} {a b : Fin n → ℝ} {γ : ℝ}
    {z : ℝ → (Fin n → ℝ) × (Fin n → ℝ)}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (hγ : 0 ≤ γ)
    (hz0 : z 0 ∈ sirStateSpace n)
    (hz : IsGlobalForwardODESol (networkSIRField (Matrix.vecMulVec a b) γ) univ (z 0) z) :
    AntitoneOn (fun t ↦ sirEffectiveSusceptible a b (z t).1) (Ici 0) := by
  have hA_nn : ∀ i j, 0 ≤ Matrix.vecMulVec a b i j := fun i j ↦ by
    rw [Matrix.vecMulVec_apply]; exact mul_nonneg (ha i) (hb j)
  intro s hs t ht hst
  exact Finset.sum_le_sum fun j _ ↦
    mul_le_mul_of_nonneg_left
      (susceptible_antitoneOn_of_nonneg hA_nn hγ hz0 hz j hs ht hst)
      (mul_nonneg (ha j) (hb j))

/-- Nonincreasing property of `t ↦ sirWeightedInfected b (z t).2` on `[0, ∞)` whenever
`sirEffectiveSusceptible a b (z 0).1 ≤ γ` (allowing `(z 0).1 = 0` or `(z 0).2 = 0`). -/
theorem antitoneOn_sirWeightedInfected_of_le {n : ℕ} {a b : Fin n → ℝ} {γ : ℝ}
    {z : ℝ → (Fin n → ℝ) × (Fin n → ℝ)}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (hγ : 0 ≤ γ)
    (hz0 : z 0 ∈ sirStateSpace n)
    (hz : IsGlobalForwardODESol (networkSIRField (Matrix.vecMulVec a b) γ) univ (z 0) z)
    (hsub : sirEffectiveSusceptible a b (z 0).1 ≤ γ) :
    AntitoneOn (fun t ↦ sirWeightedInfected b (z t).2) (Ici 0) := by
  have hA_nn : ∀ i j, 0 ≤ Matrix.vecMulVec a b i j := fun i j ↦ by
    rw [Matrix.vecMulVec_apply]; exact mul_nonneg (ha i) (hb j)
  have hcont : ContinuousOn (fun t ↦ sirWeightedInfected b (z t).2) (Ici 0) :=
    (continuous_sirWeightedInfected b).comp_continuousOn
      (continuous_snd.comp_continuousOn hz.continuousOn)
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) hcont
    (f' := fun t ↦ sirWeightedInfected b (z t).2 * (sirEffectiveSusceptible a b (z t).1 - γ))
    (fun t ht ↦ ?_) (fun t ht ↦ ?_)
  · rw [interior_Ici] at ht
    exact (hasDerivAt_sirWeightedInfected hz ht).hasDerivWithinAt
  · rw [interior_Ici] at ht
    have hmem := isPositivelyInvariant_sirStateSpace_of_nonneg hA_nn hγ z hz hz0 t ht.le
    have hy_nn : 0 ≤ sirWeightedInfected b (z t).2 :=
      sirWeightedInfected_nonneg hb (infected_nonneg_of_mem_sirStateSpace hmem)
    have hx_le : sirEffectiveSusceptible a b (z t).1 ≤ γ :=
      (antitoneOn_sirEffectiveSusceptible ha hb hγ hz0 hz self_mem_Ici ht.le ht.le).trans hsub
    exact mul_nonpos_of_nonneg_of_nonpos hy_nn (sub_nonpos.mpr hx_le)

end AggregateDerivatives

/-! ### 4. Unimodality Dichotomy of the Weighted Aggregate Infection Curve -/

section UnimodalityDichotomy

/-- **Strict decrease of $\tilde{x}(t)$**: for positive rank-one weights `a > 0`, `b > 0`, recovery
rate `0 < γ`, and initial state `z 0 ∈ sirStateSpace n` with `(z 0).1 ≠ 0` and `(z 0).2 ≠ 0`, the
effective susceptible aggregate `t ↦ sirEffectiveSusceptible a b (z t).1` is strictly decreasing on
`[0, ∞)`. -/
theorem strictAntiOn_sirEffectiveSusceptible {n : ℕ} {a b : Fin n → ℝ} {γ : ℝ}
    {z : ℝ → (Fin n → ℝ) × (Fin n → ℝ)}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (hγ : 0 < γ)
    (hz0 : z 0 ∈ sirStateSpace n) (hx0_ne : (z 0).1 ≠ 0) (hy0_ne : (z 0).2 ≠ 0)
    (hz : IsGlobalForwardODESol (networkSIRField (Matrix.vecMulVec a b) γ) univ (z 0) z) :
    StrictAntiOn (fun t ↦ sirEffectiveSusceptible a b (z t).1) (Ici 0) := by
  obtain ⟨i₀, hi₀_ne⟩ := Function.ne_iff.mp hx0_ne
  have hi₀_pos : 0 < (z 0).1 i₀ :=
    lt_of_le_of_ne (susceptible_nonneg_of_mem_sirStateSpace hz0 i₀) hi₀_ne.symm
  have hxi₀_all : ∀ t ≥ 0, 0 < (z t).1 i₀ := (susceptible_pos_iff hz i₀).mp hi₀_pos
  have hmem : ∀ t ≥ 0, z t ∈ sirStateSpace n :=
    isPositivelyInvariant_sirStateSpace (isIrreducible_vecMulVec ha hb) hγ z hz hz0
  have hybar_pos : ∀ t ≥ 0, 0 < sirWeightedInfected b (z t).2 :=
    sirWeightedInfected_pos hb hz0 hy0_ne hz
  have hcont : ContinuousOn (fun t ↦ sirEffectiveSusceptible a b (z t).1) (Ici 0) :=
    (continuous_sirEffectiveSusceptible a b).comp_continuousOn
      (continuous_fst.comp_continuousOn hz.continuousOn)
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Ici 0) hcont
    (f' := fun t ↦ -sirWeightedInfected b (z t).2 * ∑ j, a j ^ 2 * b j * (z t).1 j)
    (fun t ht ↦ ?_) (fun t ht ↦ ?_)
  · rw [interior_Ici] at ht
    exact (hasDerivAt_sirEffectiveSusceptible hz ht).hasDerivWithinAt
  · rw [interior_Ici] at ht
    have hsum_pos : 0 < ∑ j, a j ^ 2 * b j * (z t).1 j :=
      Finset.sum_pos'
        (fun j _ ↦ mul_nonneg (mul_nonneg (sq_nonneg (a j)) (hb j).le)
          (susceptible_nonneg_of_mem_sirStateSpace (hmem t ht.le) j))
        ⟨i₀, Finset.mem_univ i₀,
          mul_pos (mul_pos (sq_pos_of_pos (ha i₀)) (hb i₀)) (hxi₀_all t ht.le)⟩
    have hprod_pos : 0 < sirWeightedInfected b (z t).2 * ∑ j, a j ^ 2 * b j * (z t).1 j :=
      mul_pos (hybar_pos t ht.le) hsum_pos
    linarith

/-- **Sub-$\gamma$ asymptotic limit of $\tilde{x}(t)$**: under the hypotheses of
`Papers.arxiv_2309_14583.strictAntiOn_sirEffectiveSusceptible`,
`sirEffectiveSusceptible a b (z t).1` converges as
`t → +∞` to a limit `L < γ`. -/
theorem exists_tendsto_sirEffectiveSusceptible_lt {n : ℕ} {a b : Fin n → ℝ} {γ : ℝ}
    {z : ℝ → (Fin n → ℝ) × (Fin n → ℝ)}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (hγ : 0 < γ)
    (hz0 : z 0 ∈ sirStateSpace n) (hx0_ne : (z 0).1 ≠ 0) (hy0_ne : (z 0).2 ≠ 0)
    (hz : IsGlobalForwardODESol (networkSIRField (Matrix.vecMulVec a b) γ) univ (z 0) z) :
    ∃ L : ℝ, Tendsto (fun t ↦ sirEffectiveSusceptible a b (z t).1) atTop (𝓝 L) ∧ L < γ := by
  obtain ⟨xStar, -, -, hx_lim, hy_lim⟩ :=
    exists_tendsto_sir_limit (isIrreducible_vecMulVec ha hb) hγ hz0 hz
  let L : ℝ := sirEffectiveSusceptible a b xStar
  have htilde_lim : Tendsto (fun t ↦ sirEffectiveSusceptible a b (z t).1) atTop (𝓝 L) :=
    ((continuous_sirEffectiveSusceptible a b).tendsto xStar).comp hx_lim
  have hanti := strictAntiOn_sirEffectiveSusceptible ha hb hγ hz0 hx0_ne hy0_ne hz
  have hL_lt : ∀ t ≥ 0, L < sirEffectiveSusceptible a b (z t).1 := fun t ht ↦ by
    have ht1 : (t + 1 : ℝ) ∈ Ici 0 := by rw [mem_Ici]; linarith
    have hle_next : L ≤ sirEffectiveSusceptible a b (z (t + 1)).1 :=
      le_of_tendsto htilde_lim (by
        filter_upwards [eventually_ge_atTop (t + 1)] with s hs
        have hs0 : s ∈ Ici 0 := by rw [mem_Ici]; linarith [ht, hs]
        exact hanti.antitoneOn ht1 hs0 hs)
    exact hle_next.trans_lt (hanti ht ht1 (lt_add_one t))
  refine ⟨L, htilde_lim, ?_⟩
  by_contra hnot_lt
  have hγ_le : γ ≤ L := not_lt.mp hnot_lt
  have hybar_pos : ∀ t ≥ 0, 0 < sirWeightedInfected b (z t).2 :=
    sirWeightedInfected_pos hb hz0 hy0_ne hz
  have hybar_mono : MonotoneOn (fun t ↦ sirWeightedInfected b (z t).2) (Ici 0) := by
    have hcont : ContinuousOn (fun t ↦ sirWeightedInfected b (z t).2) (Ici 0) :=
      (continuous_sirWeightedInfected b).comp_continuousOn
        (continuous_snd.comp_continuousOn hz.continuousOn)
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) hcont
      (f' := fun t ↦ sirWeightedInfected b (z t).2 * (sirEffectiveSusceptible a b (z t).1 - γ))
      (fun t ht ↦ ?_) (fun t ht ↦ ?_)
    · rw [interior_Ici] at ht
      exact (hasDerivAt_sirWeightedInfected hz ht).hasDerivWithinAt
    · rw [interior_Ici] at ht
      have hgt : γ < sirEffectiveSusceptible a b (z t).1 := hγ_le.trans_lt (hL_lt t ht.le)
      exact mul_nonneg (hybar_pos t ht.le).le (sub_nonneg.mpr hgt.le)
  have hybar_lim_zero : Tendsto (fun t ↦ sirWeightedInfected b (z t).2) atTop (𝓝 0) := by
    simpa only [Function.comp_def, sirWeightedInfected_zero_right] using
      ((continuous_sirWeightedInfected b).tendsto 0).comp hy_lim
  have hybar0_nonpos : sirWeightedInfected b (z 0).2 ≤ 0 :=
    ge_of_tendsto hybar_lim_zero (by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      exact hybar_mono self_mem_Ici ht ht)
  exact (hybar_pos 0 le_rfl).not_ge hybar0_nonpos

/-- **Subcritical regime**: if `sirEffectiveSusceptible a b (z 0).1 ≤ γ`, then the weighted
infected aggregate `t ↦ sirWeightedInfected b (z t).2` is strictly decreasing on `[0, ∞)`. -/
theorem strictAntiOn_sirWeightedInfected_of_le {n : ℕ} {a b : Fin n → ℝ} {γ : ℝ}
    {z : ℝ → (Fin n → ℝ) × (Fin n → ℝ)}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (hγ : 0 < γ)
    (hz0 : z 0 ∈ sirStateSpace n) (hx0_ne : (z 0).1 ≠ 0) (hy0_ne : (z 0).2 ≠ 0)
    (hz : IsGlobalForwardODESol (networkSIRField (Matrix.vecMulVec a b) γ) univ (z 0) z)
    (hsub : sirEffectiveSusceptible a b (z 0).1 ≤ γ) :
    StrictAntiOn (fun t ↦ sirWeightedInfected b (z t).2) (Ici 0) := by
  have hanti := strictAntiOn_sirEffectiveSusceptible ha hb hγ hz0 hx0_ne hy0_ne hz
  have hybar_pos := sirWeightedInfected_pos hb hz0 hy0_ne hz
  have hcont : ContinuousOn (fun t ↦ sirWeightedInfected b (z t).2) (Ici 0) :=
    (continuous_sirWeightedInfected b).comp_continuousOn
      (continuous_snd.comp_continuousOn hz.continuousOn)
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Ici 0) hcont
    (f' := fun t ↦ sirWeightedInfected b (z t).2 * (sirEffectiveSusceptible a b (z t).1 - γ))
    (fun t ht ↦ ?_) (fun t ht ↦ ?_)
  · rw [interior_Ici] at ht
    exact (hasDerivAt_sirWeightedInfected hz ht).hasDerivWithinAt
  · rw [interior_Ici] at ht
    have hlt : sirEffectiveSusceptible a b (z t).1 < γ :=
      (hanti self_mem_Ici ht.le ht).trans_le hsub
    exact mul_neg_of_pos_of_neg (hybar_pos t ht.le) (sub_neg.mpr hlt)

/-- **Supercritical regime**: if `γ < sirEffectiveSusceptible a b (z 0).1`, then there exists a
peak time `tHat > 0` with `sirEffectiveSusceptible a b (z tHat).1 = γ` such that
`t ↦ sirWeightedInfected b (z t).2` is strictly increasing on `[0, tHat]` and strictly decreasing
on `[tHat, ∞)`. -/
theorem exists_peak_sirWeightedInfected_of_gt {n : ℕ} {a b : Fin n → ℝ} {γ : ℝ}
    {z : ℝ → (Fin n → ℝ) × (Fin n → ℝ)}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (hγ : 0 < γ)
    (hz0 : z 0 ∈ sirStateSpace n) (hx0_ne : (z 0).1 ≠ 0) (hy0_ne : (z 0).2 ≠ 0)
    (hz : IsGlobalForwardODESol (networkSIRField (Matrix.vecMulVec a b) γ) univ (z 0) z)
    (hsup : γ < sirEffectiveSusceptible a b (z 0).1) :
    ∃ tHat > 0, sirEffectiveSusceptible a b (z tHat).1 = γ ∧
      StrictMonoOn (fun t ↦ sirWeightedInfected b (z t).2) (Icc 0 tHat) ∧
      StrictAntiOn (fun t ↦ sirWeightedInfected b (z t).2) (Ici tHat) := by
  have hanti := strictAntiOn_sirEffectiveSusceptible ha hb hγ hz0 hx0_ne hy0_ne hz
  have hybar_pos := sirWeightedInfected_pos hb hz0 hy0_ne hz
  obtain ⟨L, htilde_lim, hL_lt⟩ :=
    exists_tendsto_sirEffectiveSusceptible_lt ha hb hγ hz0 hx0_ne hy0_ne hz
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp (htilde_lim.eventually (Iio_mem_nhds hL_lt))
  let T : ℝ := max T₀ 1
  have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_right T₀ 1)
  have hfT_lt : sirEffectiveSusceptible a b (z T).1 < γ := hT₀ T (le_max_left T₀ 1)
  have htilde_cont : ContinuousOn (fun t ↦ sirEffectiveSusceptible a b (z t).1) (Ici 0) :=
    (continuous_sirEffectiveSusceptible a b).comp_continuousOn
      (continuous_fst.comp_continuousOn hz.continuousOn)
  obtain ⟨tHat, htHat_mem, htHat_eq⟩ := intermediate_value_Icc' hT_pos.le
    (htilde_cont.mono Icc_subset_Ici_self) ⟨hfT_lt.le, hsup.le⟩
  have htHat_pos : 0 < tHat := by
    refine lt_of_le_of_ne htHat_mem.1 fun h0 ↦ ?_
    rw [← h0] at htHat_eq
    exact hsup.ne' htHat_eq
  have hybar_cont : ContinuousOn (fun t ↦ sirWeightedInfected b (z t).2) (Ici 0) :=
    (continuous_sirWeightedInfected b).comp_continuousOn
      (continuous_snd.comp_continuousOn hz.continuousOn)
  refine ⟨tHat, htHat_pos, htHat_eq, ?_, ?_⟩
  · refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 tHat)
      (hybar_cont.mono Icc_subset_Ici_self)
      (f' := fun t ↦ sirWeightedInfected b (z t).2 * (sirEffectiveSusceptible a b (z t).1 - γ))
      (fun t ht ↦ ?_) (fun t ht ↦ ?_)
    · rw [interior_Icc] at ht
      exact (hasDerivAt_sirWeightedInfected hz ht.1).hasDerivWithinAt
    · rw [interior_Icc] at ht
      have hgt : γ < sirEffectiveSusceptible a b (z t).1 :=
        htHat_eq ▸ hanti ht.1.le htHat_pos.le ht.2
      exact mul_pos (hybar_pos t ht.1.le) (sub_pos.mpr hgt)
  · refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Ici tHat)
      (hybar_cont.mono (Ici_subset_Ici.mpr htHat_pos.le))
      (f' := fun t ↦ sirWeightedInfected b (z t).2 * (sirEffectiveSusceptible a b (z t).1 - γ))
      (fun t ht ↦ ?_) (fun t ht ↦ ?_)
    · rw [interior_Ici] at ht
      exact (hasDerivAt_sirWeightedInfected hz (htHat_pos.trans ht)).hasDerivWithinAt
    · rw [interior_Ici] at ht
      have ht_nn : 0 ≤ t := htHat_pos.le.trans ht.le
      have hlt : sirEffectiveSusceptible a b (z t).1 < γ :=
        htHat_eq ▸ hanti htHat_pos.le ht_nn ht
      exact mul_neg_of_pos_of_neg (hybar_pos t ht_nn) (sub_neg.mpr hlt)

end UnimodalityDichotomy

end Papers.arxiv_2309_14583

end
