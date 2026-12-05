module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Tong Guanchun and Michael Muehlebach, "A Dynamical Systems Perspective on Discrete Optimization",
arXiv:2305.08536 (v1), https://arxiv.org/abs/2305.08536v1. Original paper copyright (c) 2023
Tong Guanchun and Michael Muehlebach, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
public import Mathlib.LinearAlgebra.Matrix.Symmetric

/-!
# Angle-Penalized Ising Objective on Euclidean Space and the Phase Torus

Formalization of the angle-penalized rank-two Ising objective from Section 3.2 (Eq. (5)) of Tong
Guanchun and Michael Muehlebach, *A Dynamical Systems Perspective on Discrete Optimization*
(`arXiv:2305.08536v1`).

Given a coupling matrix $J \in \mathbb{R}^{V \times V}$ and penalty weight $\mu \in \mathbb{R}$,
the angle-penalized rank-two Ising objective
$$L(\theta; J, \mu)
  = -\frac{1}{2} \sum_{i \in V} \sum_{j \neq i} J_{ij} \cos(\theta_i - \theta_j)
    + \frac{\mu}{2} \sum_{i \in V} \sin^2 \theta_i$$
descends from the Euclidean phase space $\mathbb{R}^V$ (`EuclideanSpace ℝ V`) to the compact torus
$\mathbb{T}^V = (\mathbb{R} / 2\pi\mathbb{Z})^V$ (`V → Real.Angle`), is continuous and attains a
global minimum on $\mathbb{T}^V$, satisfies global sign-inversion and half-turn shift invariances as
well as the quarter-period duality
$$L\Bigl(\theta + \frac{\pi}{2}\mathbf{1}; J, \mu\Bigr)
  = L(\theta; J, -\mu) + \frac{|V|\mu}{2},$$
and reduces to the strictly upper-triangular pairwise sum for symmetric $J$ on `Fin n`.

## Main declarations

- `Papers.arxiv_2305_08536.penalizedIsingObj`,
  `Papers.arxiv_2305_08536.penalizedIsingObj_def`,
  `Papers.arxiv_2305_08536.penalizedIsingObj_add_pi_div_two`,
  `Papers.arxiv_2305_08536.penalizedIsingObj_fin_eq`.
- `Papers.arxiv_2305_08536.torusPenalizedObj`,
  `Papers.arxiv_2305_08536.torusPenalizedObj_def`,
  `Papers.arxiv_2305_08536.torusPenalizedObj_coe`,
  `Papers.arxiv_2305_08536.torusPenalizedObj_neg`,
  `Papers.arxiv_2305_08536.torusPenalizedObj_add_pi`,
  `Papers.arxiv_2305_08536.torusPenalizedObj_add_pi_div_two`,
  `Papers.arxiv_2305_08536.continuous_torusPenalizedObj`,
  `Papers.arxiv_2305_08536.exists_isMinOn_torusPenalizedObj`,
  `Papers.arxiv_2305_08536.torusPenalizedObj_fin_eq`.

## Source correspondence

Anchored to `l4dc2023-dsco.tex` (`arXiv:2305.08536v1`):
- Section 3.2, Eq. `\eqref{eq:penalized objective}` (line 286):
  `penalizedIsingObj`, `penalizedIsingObj_fin_eq`, `torusPenalizedObj`, `torusPenalizedObj_coe`,
  `torusPenalizedObj_fin_eq`, `continuous_torusPenalizedObj`,
  `exists_isMinOn_torusPenalizedObj`, `torusPenalizedObj_add_pi_div_two`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_08536

noncomputable section

/-! ### Finite-sum off-diagonal splitting helpers -/

private lemma fin_erase_eq_Iio_union_Ioi {n : ℕ} (i : Fin n) :
    Finset.univ.erase i = Finset.Iio i ∪ Finset.Ioi i := by
  ext j
  simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union, Finset.mem_Iio,
    Finset.mem_Ioi]
  exact ne_iff_lt_or_gt

private lemma disjoint_Iio_Ioi_fin {n : ℕ} (i : Fin n) :
    Disjoint (Finset.Iio i) (Finset.Ioi i) := by
  rw [Finset.disjoint_left]
  intro j hj₁ hj₂
  rw [Finset.mem_Iio] at hj₁
  rw [Finset.mem_Ioi] at hj₂
  exact lt_asymm hj₁ hj₂

private lemma sum_Iio_eq_sum_Ioi_swap {n : ℕ} (F : Fin n → Fin n → ℝ) :
    (∑ i : Fin n, ∑ j ∈ Finset.Iio i, F i j) =
      ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, F j i := by
  have h1 : (∑ i : Fin n, ∑ j ∈ Finset.Iio i, F i j) =
      ∑ i : Fin n, ∑ j : Fin n, if j < i then F i j else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun j _ ↦ rfl
    ext j
    simp
  have h2 : (∑ j : Fin n, ∑ i ∈ Finset.Ioi j, F i j) =
      ∑ j : Fin n, ∑ i : Fin n, if j < i then F i j else 0 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun i _ ↦ rfl
    ext i
    simp
  rw [h1, Finset.sum_comm, ← h2]

private lemma sum_erase_eq_two_mul_sum_Ioi_of_symm {n : ℕ} (F : Fin n → Fin n → ℝ)
    (hF : ∀ i j, F j i = F i j) :
    (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, F i j) =
      2 * ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, F i j := by
  have hsplit : ∀ i : Fin n,
      (∑ j ∈ Finset.univ.erase i, F i j) =
        (∑ j ∈ Finset.Iio i, F i j) + ∑ j ∈ Finset.Ioi i, F i j := fun i ↦ by
    rw [fin_erase_eq_Iio_union_Ioi i, Finset.sum_union (disjoint_Iio_Ioi_fin i)]
  simp_rw [hsplit, Finset.sum_add_distrib, sum_Iio_eq_sum_Ioi_swap, hF]
  ring

/-! ### Penalized Ising objective on Euclidean space and on the torus -/

section PenalizedObjective

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Angle-penalized rank-two Ising objective on `EuclideanSpace ℝ V`:
`-(1 / 2) * ∑ i, ∑ j ∈ univ.erase i, J i j * cos(θ i - θ j) + (μ / 2) * ∑ i, sin(θ i) ^ 2`. -/
@[expose] def penalizedIsingObj (J : Matrix V V ℝ) (μ : ℝ) (θ : EuclideanSpace ℝ V) : ℝ :=
  -(1 / 2 : ℝ) * (∑ i : V, ∑ j ∈ Finset.univ.erase i, J i j * Real.cos (θ i - θ j)) +
    (μ / 2) * ∑ i : V, Real.sin (θ i) ^ 2

/-- Definitional unfolding of `penalizedIsingObj`. -/
theorem penalizedIsingObj_def (J : Matrix V V ℝ) (μ : ℝ) (θ : EuclideanSpace ℝ V) :
    penalizedIsingObj J μ θ =
      -(1 / 2 : ℝ) * (∑ i : V, ∑ j ∈ Finset.univ.erase i, J i j * Real.cos (θ i - θ j)) +
        (μ / 2) * ∑ i : V, Real.sin (θ i) ^ 2 :=
  rfl

/-- Quotient angle-penalized Ising objective on the compact phase torus `V → Real.Angle`:
`-(1 / 2) * ∑ i, ∑ j ∈ univ.erase i, J i j * cos(θ i - θ j) + (μ / 2) * ∑ i, sin(θ i) ^ 2`. -/
@[expose] def torusPenalizedObj (J : Matrix V V ℝ) (μ : ℝ) (θ : V → Real.Angle) : ℝ :=
  -(1 / 2 : ℝ) * (∑ i : V, ∑ j ∈ Finset.univ.erase i, J i j * Real.Angle.cos (θ i - θ j)) +
    (μ / 2) * ∑ i : V, Real.Angle.sin (θ i) ^ 2

/-- Definitional unfolding of `torusPenalizedObj`. -/
theorem torusPenalizedObj_def (J : Matrix V V ℝ) (μ : ℝ) (θ : V → Real.Angle) :
    torusPenalizedObj J μ θ =
      -(1 / 2 : ℝ) * (∑ i : V, ∑ j ∈ Finset.univ.erase i, J i j * Real.Angle.cos (θ i - θ j)) +
        (μ / 2) * ∑ i : V, Real.Angle.sin (θ i) ^ 2 :=
  rfl

/-- Evaluating `torusPenalizedObj` at the coordinatewise quotient projection of a Euclidean phase
vector `θ` recovers `penalizedIsingObj`. -/
@[simp]
theorem torusPenalizedObj_coe (J : Matrix V V ℝ) (μ : ℝ) (θ : EuclideanSpace ℝ V) :
    torusPenalizedObj J μ (fun i ↦ (θ i : Real.Angle)) = penalizedIsingObj J μ θ := by
  rw [torusPenalizedObj_def, penalizedIsingObj_def]
  have hcos :
      (∑ i : V, ∑ j ∈ Finset.univ.erase i,
          J i j * Real.Angle.cos ((θ i : Real.Angle) - (θ j : Real.Angle))) =
        ∑ i : V, ∑ j ∈ Finset.univ.erase i, J i j * Real.cos (θ i - θ j) := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Real.Angle.coe_sub, Real.Angle.cos_coe]
  have hsin :
      (∑ i : V, Real.Angle.sin (θ i : Real.Angle) ^ 2) = ∑ i : V, Real.sin (θ i) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.Angle.sin_coe]
  rw [hcos, hsin]

/-- Global sign-inversion symmetry of `torusPenalizedObj`. -/
@[simp, grind =]
theorem torusPenalizedObj_neg (J : Matrix V V ℝ) (μ : ℝ) (θ : V → Real.Angle) :
    torusPenalizedObj J μ (-θ) = torusPenalizedObj J μ θ := by
  rw [torusPenalizedObj_def, torusPenalizedObj_def]
  have hcos :
      (∑ i : V, ∑ j ∈ Finset.univ.erase i, J i j * Real.Angle.cos ((-θ) i - (-θ) j)) =
        ∑ i : V, ∑ j ∈ Finset.univ.erase i, J i j * Real.Angle.cos (θ i - θ j) := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hsub : (-θ) i - (-θ) j = -(θ i - θ j) := by simp [sub_eq_add_neg, add_comm]
    rw [hsub, Real.Angle.cos_neg]
  have hsin :
      (∑ i : V, Real.Angle.sin ((-θ) i) ^ 2) = ∑ i : V, Real.Angle.sin (θ i) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Real.Angle.sin_neg]
  rw [hcos, hsin]

/-- Global half-turn shift invariance `θ ↦ θ + π` of `torusPenalizedObj`, corresponding to
simultaneous Ising spin inversion `σ ↦ -σ`. -/
@[simp]
theorem torusPenalizedObj_add_pi (J : Matrix V V ℝ) (μ : ℝ) (θ : V → Real.Angle) :
    torusPenalizedObj J μ (fun i ↦ θ i + (Real.pi : Real.Angle)) = torusPenalizedObj J μ θ := by
  rw [torusPenalizedObj_def, torusPenalizedObj_def]
  have hcos :
      (∑ i : V, ∑ j ∈ Finset.univ.erase i,
          J i j * Real.Angle.cos ((θ i + (Real.pi : Real.Angle)) -
            (θ j + (Real.pi : Real.Angle)))) =
        ∑ i : V, ∑ j ∈ Finset.univ.erase i, J i j * Real.Angle.cos (θ i - θ j) := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [add_sub_add_right_eq_sub]
  have hsin :
      (∑ i : V, Real.Angle.sin (θ i + (Real.pi : Real.Angle)) ^ 2) =
        ∑ i : V, Real.Angle.sin (θ i) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.Angle.sin_add_pi, neg_sq]
  rw [hcos, hsin]

/-- Quarter-period shift duality on the torus: shifting every phase by `π / 2` flips the sign of
the penalty coefficient `μ` up to the additive constant `(|V| * μ) / 2`. -/
theorem torusPenalizedObj_add_pi_div_two (J : Matrix V V ℝ) (μ : ℝ) (θ : V → Real.Angle) :
    torusPenalizedObj J μ (fun i ↦ θ i + (Real.pi / 2 : ℝ)) =
      torusPenalizedObj J (-μ) θ + (Fintype.card V : ℝ) * μ / 2 := by
  rw [torusPenalizedObj_def, torusPenalizedObj_def]
  have hcos :
      (∑ i : V, ∑ j ∈ Finset.univ.erase i,
          J i j * Real.Angle.cos ((θ i + (Real.pi / 2 : ℝ)) - (θ j + (Real.pi / 2 : ℝ)))) =
        ∑ i : V, ∑ j ∈ Finset.univ.erase i, J i j * Real.Angle.cos (θ i - θ j) := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [add_sub_add_right_eq_sub]
  have hsin :
      (∑ i : V, Real.Angle.sin (θ i + (Real.pi / 2 : ℝ)) ^ 2) =
        (Fintype.card V : ℝ) - ∑ i : V, Real.Angle.sin (θ i) ^ 2 := by
    have hterm : ∀ i : V,
        Real.Angle.sin (θ i + (Real.pi / 2 : ℝ)) ^ 2 = 1 - Real.Angle.sin (θ i) ^ 2 := fun i ↦ by
      rw [Real.Angle.sin_add_pi_div_two]
      linarith [Real.Angle.cos_sq_add_sin_sq (θ i)]
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one]
  rw [hcos, hsin]
  ring

/-- Quarter-period shift duality for `penalizedIsingObj` on `EuclideanSpace ℝ V`. -/
theorem penalizedIsingObj_add_pi_div_two (J : Matrix V V ℝ) (μ : ℝ) (θ : EuclideanSpace ℝ V) :
    penalizedIsingObj J μ (WithLp.toLp 2 fun i ↦ θ i + Real.pi / 2) =
      penalizedIsingObj J (-μ) θ + (Fintype.card V : ℝ) * μ / 2 := by
  rw [← torusPenalizedObj_coe, ← torusPenalizedObj_coe]
  simpa only [PiLp.toLp_apply, Real.Angle.coe_add] using
    torusPenalizedObj_add_pi_div_two J μ (fun i ↦ (θ i : Real.Angle))

private lemma continuous_sum_finset {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction with
  | empty => simpa only [Finset.sum_empty] using continuous_const
  | insert i t hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i t)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Continuity of `torusPenalizedObj J μ` on the product torus `V → Real.Angle`. -/
@[continuity, fun_prop]
theorem continuous_torusPenalizedObj (J : Matrix V V ℝ) (μ : ℝ) :
    Continuous (torusPenalizedObj J μ) := by
  rw [show torusPenalizedObj J μ = fun θ ↦
      -(1 / 2 : ℝ) * (∑ i : V, ∑ j ∈ Finset.univ.erase i, J i j * Real.Angle.cos (θ i - θ j)) +
        (μ / 2) * ∑ i : V, Real.Angle.sin (θ i) ^ 2 from funext (torusPenalizedObj_def J μ)]
  refine Continuous.add ?_ ?_
  · refine continuous_const.mul (continuous_sum_finset _ fun i _ ↦ ?_)
    refine continuous_sum_finset _ fun j _ ↦ continuous_const.mul ?_
    exact Real.Angle.continuous_cos.comp ((continuous_apply i).sub (continuous_apply j))
  · refine continuous_const.mul (continuous_sum_finset _ fun i _ ↦ ?_)
    exact (Real.Angle.continuous_sin.comp (continuous_apply i)).pow 2

/-- Existence of a global minimizer of `torusPenalizedObj J μ` on the compact torus
`V → Real.Angle`. -/
theorem exists_isMinOn_torusPenalizedObj (J : Matrix V V ℝ) (μ : ℝ) :
    ∃ θ_min : V → Real.Angle, IsMinOn (torusPenalizedObj J μ) Set.univ θ_min := by
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  have : CompactSpace Real.Angle := AddCircle.compactSpace (2 * Real.pi)
  obtain ⟨θ_min, -, hmin⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty
    (continuous_torusPenalizedObj J μ).continuousOn
  exact ⟨θ_min, hmin⟩

end PenalizedObjective

section FinUpperTriangular

/-- On `Fin n` with a symmetric coupling matrix `J`, `torusPenalizedObj J μ θ` equals the
strictly upper-triangular sum `-∑ i, ∑ j ∈ Ioi i, J i j * cos(θ i - θ j) + (μ / 2) * ∑ i, sin²θ i`.
-/
theorem torusPenalizedObj_fin_eq {n : ℕ} {J : Matrix (Fin n) (Fin n) ℝ} (hJ : J.IsSymm)
    (μ : ℝ) (θ : Fin n → Real.Angle) :
    torusPenalizedObj J μ θ =
      -∑ i : Fin n, ∑ j ∈ Finset.Ioi i, J i j * Real.Angle.cos (θ i - θ j) +
        (μ / 2) * ∑ i : Fin n, Real.Angle.sin (θ i) ^ 2 := by
  rw [torusPenalizedObj_def]
  have hsymm : ∀ i j : Fin n,
      J j i * Real.Angle.cos (θ j - θ i) = J i j * Real.Angle.cos (θ i - θ j) := fun i j ↦ by
    rw [hJ.apply i j, ← neg_sub, Real.Angle.cos_neg]
  rw [sum_erase_eq_two_mul_sum_Ioi_of_symm _ hsymm]
  ring

/-- On `Fin n` with a symmetric coupling matrix `J`, `penalizedIsingObj J μ θ` equals the
strictly upper-triangular sum `-∑ i, ∑ j ∈ Ioi i, J i j * cos(θ i - θ j) + (μ / 2) * ∑ i, sin²θ i`.
-/
theorem penalizedIsingObj_fin_eq {n : ℕ} {J : Matrix (Fin n) (Fin n) ℝ} (hJ : J.IsSymm)
    (μ : ℝ) (θ : EuclideanSpace ℝ (Fin n)) :
    penalizedIsingObj J μ θ =
      -∑ i : Fin n, ∑ j ∈ Finset.Ioi i, J i j * Real.cos (θ i - θ j) +
        (μ / 2) * ∑ i : Fin n, Real.sin (θ i) ^ 2 := by
  rw [← torusPenalizedObj_coe, torusPenalizedObj_fin_eq hJ]
  have hcos :
      (∑ i : Fin n, ∑ j ∈ Finset.Ioi i,
          J i j * Real.Angle.cos ((θ i : Real.Angle) - (θ j : Real.Angle))) =
        ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, J i j * Real.cos (θ i - θ j) := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Real.Angle.coe_sub, Real.Angle.cos_coe]
  have hsin :
      (∑ i : Fin n, Real.Angle.sin (θ i : Real.Angle) ^ 2) =
        ∑ i : Fin n, Real.sin (θ i) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.Angle.sin_coe]
  rw [hcos, hsin]

end FinUpperTriangular

end

end Papers.arxiv_2305_08536
