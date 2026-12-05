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
public import Papers.arxiv_2305_08536.IsingMaxCut

/-!
# Rank-Two Euclidean and Polar Angle-Constrained Ising Formulations

Formalization of Section 3.1 (`\label{angle-constraints}`, Eqs. `\eqref{eq:dot-form}` and
`\eqref{eq:polar}`) of Tong Guanchun and Michael Muehlebach, *A Dynamical Systems Perspective on
Discrete Optimization* (`arXiv:2305.08536v1`):

1. **Polar unit-circle parameterization**:
   `Papers.arxiv_2305_08536.polarUnitVec`, `Papers.arxiv_2305_08536.norm_polarUnitVec`,
   `Papers.arxiv_2305_08536.norm_polarUnitVec_sq`,
   `Papers.arxiv_2305_08536.inner_polarUnitVec`,
   `Papers.arxiv_2305_08536.inner_single_one_polarUnitVec`,
   `Papers.arxiv_2305_08536.continuous_polarUnitVec`,
   `Papers.arxiv_2305_08536.polarUnitVec_injective`.
2. **Rank-two Euclidean and polar angle-constrained formulations**:
   `Papers.arxiv_2305_08536.IsRankTwoAngleConstrained`,
   `Papers.arxiv_2305_08536.rankTwoIsingObj`,
   `Papers.arxiv_2305_08536.rankTwoIsingObj_fin_eq`,
   `Papers.arxiv_2305_08536.IsPolarAngleConstrained`,
   `Papers.arxiv_2305_08536.polarIsingObj`,
   `Papers.arxiv_2305_08536.polarIsingObj_fin_eq`,
   `Papers.arxiv_2305_08536.rankTwoIsingObj_polarUnitVec`,
   `Papers.arxiv_2305_08536.spinToAngle`.
3. **Constrained global minimization equivalences and graph-polar Max-Cut bridges**:
   `Papers.arxiv_2305_08536.isMinOn_rankTwoIsingObj_polarUnitVec_iff`,
   `Papers.arxiv_2305_08536.isMinOn_polarIsingObj_spinToAngle_iff`,
   `Papers.arxiv_2305_08536.isMinOn_rankTwoIsingObj_spinToAngle_iff`,
   `Papers.arxiv_2305_08536.isMinOn_polarIsingObj_iff_of_isPolarAngleConstrained`,
   `Papers.arxiv_2305_08536.isMinOn_rankTwoIsingObj_iff_of_isRankTwoAngleConstrained`,
   `Papers.arxiv_2305_08536.isMinOn_polarIsingObj_iff_isMinOn_isingGraphHamiltonian`,
   `Papers.arxiv_2305_08536.isMinOn_polarIsingObj_neg_adjMatrix_iff_isMaxCut`,
   `Papers.arxiv_2305_08536.isMinOn_rankTwoIsingObj_neg_adjMatrix_iff_isMaxCut`.
4. **Concrete $K_3$ polar and rank-two benchmarks**:
   `Papers.arxiv_2305_08536.polarIsingObj_top_fin_three_min`,
   `Papers.arxiv_2305_08536.rankTwoIsingObj_top_fin_three_min`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_08536

open scoped InnerProductSpace

private lemma sum_erase_eq_two_mul_sum_Ioi_polar {n : ℕ} (F : Fin n → Fin n → ℝ)
    (hF : ∀ i j : Fin n, F j i = F i j) :
    (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, F i j) =
      2 * ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, F i j := by
  have hsplit : ∀ i : Fin n,
      Finset.univ.erase i = Finset.Iio i ∪ Finset.Ioi i := fun i ↦ by
    ext j
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
      Finset.mem_Iio, Finset.mem_Ioi]
    exact ne_iff_lt_or_gt
  have hdisj : ∀ i : Fin n, Disjoint (Finset.Iio i) (Finset.Ioi i) := fun i ↦ by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    exact lt_asymm (Finset.mem_Iio.mp hj1) (Finset.mem_Ioi.mp hj2)
  have hpart :
      (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, F i j) =
        (∑ i : Fin n, ∑ j ∈ Finset.Iio i, F i j) +
          ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, F i j := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hsplit i, Finset.sum_union (hdisj i)]
  have hswap :
      (∑ i : Fin n, ∑ j ∈ Finset.Iio i, F i j) =
        ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, F i j := by
    have h1 : ∀ i : Fin n,
        ∑ j ∈ Finset.Iio i, F i j = ∑ j : Fin n, if j < i then F i j else 0 := fun i ↦ by
      rw [← Finset.sum_filter]
      congr 1; ext j; simp
    have h2 : ∀ i : Fin n,
        ∑ j ∈ Finset.Ioi i, F i j = ∑ j : Fin n, if i < j then F i j else 0 := fun i ↦ by
      rw [← Finset.sum_filter]
      congr 1; ext j; simp
    simp_rw [h1, h2]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hF i j]
  rw [hpart, hswap, two_mul]

/-! ### 1. Polar Unit-Circle Parameterization -/

section PolarUnitVec

/-- Polar unit-circle parameterization $\theta \mapsto (\cos \theta, \sin \theta) \in \mathbb{R}^2$
equipped with the Euclidean $L^2$ norm. -/
noncomputable def polarUnitVec (θ : Real.Angle) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.Angle.cos θ, Real.Angle.sin θ]

/-- Definitional unfolding of `polarUnitVec`. -/
theorem polarUnitVec_def (θ : Real.Angle) :
    polarUnitVec θ = WithLp.toLp 2 ![Real.Angle.cos θ, Real.Angle.sin θ] := by
  rw [polarUnitVec]

@[simp, grind =]
theorem polarUnitVec_apply_zero (θ : Real.Angle) :
    polarUnitVec θ 0 = Real.Angle.cos θ := by
  rw [polarUnitVec_def]; rfl

@[simp, grind =]
theorem polarUnitVec_apply_one (θ : Real.Angle) :
    polarUnitVec θ 1 = Real.Angle.sin θ := by
  rw [polarUnitVec_def]; rfl

/-- Every polar vector `polarUnitVec θ` has squared Euclidean norm `1`. -/
theorem norm_polarUnitVec_sq (θ : Real.Angle) : ‖polarUnitVec θ‖ ^ 2 = 1 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, polarUnitVec_apply_zero,
    polarUnitVec_apply_one, Real.Angle.cos_sq_add_sin_sq]

/-- Every polar vector `polarUnitVec θ` has Euclidean norm `1`. -/
@[simp]
theorem norm_polarUnitVec (θ : Real.Angle) : ‖polarUnitVec θ‖ = 1 := by
  have hsq := sq_eq_one_iff.mp (norm_polarUnitVec_sq θ)
  rcases hsq with h | h
  · exact h
  · linarith [norm_nonneg (polarUnitVec θ)]

/-- The Euclidean inner product of two polar unit vectors equals the cosine of their phase
difference: $\langle u(\theta_1), u(\theta_2) \rangle = \cos(\theta_1 - \theta_2)$. -/
@[simp]
theorem inner_polarUnitVec (θ₁ θ₂ : Real.Angle) :
    ⟪polarUnitVec θ₁, polarUnitVec θ₂⟫_ℝ = Real.Angle.cos (θ₁ - θ₂) := by
  rw [PiLp.inner_apply, Fin.sum_univ_two, sub_eq_add_neg, Real.Angle.cos_add,
    Real.Angle.cos_neg, Real.Angle.sin_neg]
  simp only [polarUnitVec_apply_zero, polarUnitVec_apply_one]
  change θ₂.cos * θ₁.cos + θ₂.sin * θ₁.sin = θ₁.cos * θ₂.cos - θ₁.sin * -θ₂.sin
  ring

/-- The inner product of the second standard basis vector $e_2$ with `polarUnitVec θ` equals
$\sin \theta$. -/
@[simp]
theorem inner_single_one_polarUnitVec (θ : Real.Angle) :
    ⟪EuclideanSpace.single (1 : Fin 2) (1 : ℝ), polarUnitVec θ⟫_ℝ = Real.Angle.sin θ := by
  rw [EuclideanSpace.inner_single_left, polarUnitVec_apply_one]
  simp

/-- Continuity of `polarUnitVec`. -/
@[continuity, fun_prop]
theorem continuous_polarUnitVec : Continuous polarUnitVec := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  fin_cases i
  · exact Real.Angle.continuous_cos
  · exact Real.Angle.continuous_sin

/-- Injectivity of `polarUnitVec`. -/
theorem polarUnitVec_injective : Function.Injective polarUnitVec := by
  intro θ₁ θ₂ h
  induction θ₁ using Real.Angle.induction_on with | _ x₁ =>
  induction θ₂ using Real.Angle.induction_on with | _ x₂ =>
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
  simp only [polarUnitVec_apply_zero, polarUnitVec_apply_one,
    Real.Angle.cos_coe, Real.Angle.sin_coe] at h0 h1
  exact Real.Angle.cos_sin_inj h0 h1

end PolarUnitVec

/-! ### 2. Rank-Two Euclidean and Polar Angle-Constrained Formulations -/

section RankTwoAndPolar

variable {V : Type*}

/-- Rank-two length and angle constraints on `u : V → EuclideanSpace ℝ (Fin 2)`:
$\|u_i\|_2^2 = 1$ and $\langle e_2, u_i \rangle = 0$ for every vertex $i \in V$. -/
def IsRankTwoAngleConstrained (u : V → EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∀ i : V, ‖u i‖ ^ 2 = 1 ∧ ⟪EuclideanSpace.single (1 : Fin 2) (1 : ℝ), u i⟫_ℝ = 0

/-- Definitional unfolding of `IsRankTwoAngleConstrained`. -/
theorem isRankTwoAngleConstrained_def (u : V → EuclideanSpace ℝ (Fin 2)) :
    IsRankTwoAngleConstrained u ↔
      ∀ i : V, ‖u i‖ ^ 2 = 1 ∧ ⟪EuclideanSpace.single (1 : Fin 2) (1 : ℝ), u i⟫_ℝ = 0 :=
  Iff.rfl

@[simp, grind =]
theorem isRankTwoAngleConstrained_iff {u : V → EuclideanSpace ℝ (Fin 2)} :
    IsRankTwoAngleConstrained u ↔
      ∀ i : V, ‖u i‖ ^ 2 = 1 ∧ ⟪EuclideanSpace.single (1 : Fin 2) (1 : ℝ), u i⟫_ℝ = 0 :=
  Iff.rfl

/-- Coordinate characterization of `IsRankTwoAngleConstrained`: a family `u` satisfies the length
and angle constraints iff `u i 0 ∈ {1, -1}` and `u i 1 = 0` for all `i`. -/
theorem isRankTwoAngleConstrained_iff_coord {u : V → EuclideanSpace ℝ (Fin 2)} :
    IsRankTwoAngleConstrained u ↔ ∀ i : V, (u i 0 = 1 ∨ u i 0 = -1) ∧ u i 1 = 0 := by
  rw [isRankTwoAngleConstrained_iff]
  refine forall_congr' fun i ↦ ?_
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, EuclideanSpace.inner_single_left]
  simp only [conj_trivial, one_mul]
  constructor
  · rintro ⟨hsq, h1⟩
    rw [h1] at hsq
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
      sq_eq_one_iff] at hsq
    exact ⟨hsq, h1⟩
  · rintro ⟨h0, h1⟩
    refine ⟨?_, h1⟩
    rcases h0 with h0 | h0 <;> simp [h0, h1]

/-- For `u` satisfying `IsRankTwoAngleConstrained u`, the first coordinates `i ↦ u i 0` form an
Ising spin vector. -/
theorem IsRankTwoAngleConstrained.isIsingSpinVec_coord_zero {u : V → EuclideanSpace ℝ (Fin 2)}
    (hu : IsRankTwoAngleConstrained u) :
    Optimization.Qubo.IsIsingSpinVec (fun i ↦ u i 0) :=
  (Optimization.Qubo.isIsingSpinVec_iff _).mpr fun i ↦
    (isRankTwoAngleConstrained_iff_coord.mp hu i).1

/-- The rank-two Euclidean Ising objective
$$-\frac{1}{2} \sum_{i \in V} \sum_{j \neq i} J_{ij} \langle u_i, u_j \rangle.$$ -/
noncomputable def rankTwoIsingObj [Fintype V] [DecidableEq V] (J : Matrix V V ℝ)
    (u : V → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -(1 / 2 : ℝ) * ∑ i : V, ∑ j ∈ Finset.univ.erase i, J i j * ⟪u i, u j⟫_ℝ

/-- Definitional unfolding of `rankTwoIsingObj`. -/
theorem rankTwoIsingObj_def [Fintype V] [DecidableEq V] (J : Matrix V V ℝ)
    (u : V → EuclideanSpace ℝ (Fin 2)) :
    rankTwoIsingObj J u =
      -(1 / 2 : ℝ) * ∑ i : V, ∑ j ∈ Finset.univ.erase i, J i j * ⟪u i, u j⟫_ℝ := by
  rw [rankTwoIsingObj]

/-- On `Fin n` with symmetric `J`, `rankTwoIsingObj J u` equals the upper-triangular sum
$-\sum_{i < j} J_{ij} \langle u_i, u_j \rangle$. -/
theorem rankTwoIsingObj_fin_eq {n : ℕ} {J : Matrix (Fin n) (Fin n) ℝ} (hJ : J.IsSymm)
    (u : Fin n → EuclideanSpace ℝ (Fin 2)) :
    rankTwoIsingObj J u = -∑ i : Fin n, ∑ j ∈ Finset.Ioi i, J i j * ⟪u i, u j⟫_ℝ := by
  rw [rankTwoIsingObj_def,
    sum_erase_eq_two_mul_sum_Ioi_polar (fun i j ↦ J i j * ⟪u i, u j⟫_ℝ) fun i j ↦ by
      rw [hJ.apply i j, real_inner_comm]]
  ring

/-- Polar angle constraint on phases `θ : V → Real.Angle`: $\sin \theta_i = 0$ for every $i \in V$,
enforcing bi-stability at $0$ and $\pi$. -/
def IsPolarAngleConstrained (θ : V → Real.Angle) : Prop :=
  ∀ i : V, Real.Angle.sin (θ i) = 0

/-- Definitional unfolding of `IsPolarAngleConstrained`. -/
theorem isPolarAngleConstrained_def (θ : V → Real.Angle) :
    IsPolarAngleConstrained θ ↔ ∀ i : V, Real.Angle.sin (θ i) = 0 :=
  Iff.rfl

theorem isPolarAngleConstrained_iff {θ : V → Real.Angle} :
    IsPolarAngleConstrained θ ↔ ∀ i : V, Real.Angle.sin (θ i) = 0 :=
  Iff.rfl

/-- Bi-stability characterization of `IsPolarAngleConstrained`: every phase `θ i` has vanishing sine
if and only if `θ i = 0` or `θ i = π` in `Real.Angle`. -/
@[simp, grind =]
theorem isPolarAngleConstrained_iff_eq_zero_or_pi {θ : V → Real.Angle} :
    IsPolarAngleConstrained θ ↔ ∀ i : V, θ i = 0 ∨ θ i = (Real.pi : Real.Angle) := by
  rw [isPolarAngleConstrained_iff]
  exact forall_congr' fun _ ↦ Real.Angle.sin_eq_zero_iff

/-- Polar coordinates automatically satisfy the unit-length constraint and reduce the rank-two
angle constraint to `IsPolarAngleConstrained`. -/
theorem isRankTwoAngleConstrained_polarUnitVec_iff {θ : V → Real.Angle} :
    IsRankTwoAngleConstrained (fun i ↦ polarUnitVec (θ i)) ↔ IsPolarAngleConstrained θ := by
  simp [isRankTwoAngleConstrained_iff, Real.Angle.sin_eq_zero_iff]

/-- For `θ` satisfying `IsPolarAngleConstrained θ`, the cosines `i ↦ (θ i).cos` form an Ising spin
vector in `{-1, 1}^V`. -/
theorem IsPolarAngleConstrained.isIsingSpinVec_cos {θ : V → Real.Angle}
    (hθ : IsPolarAngleConstrained θ) :
    Optimization.Qubo.IsIsingSpinVec (fun i ↦ (θ i).cos) := by
  rw [Optimization.Qubo.isIsingSpinVec_iff]
  intro i
  rcases isPolarAngleConstrained_iff_eq_zero_or_pi.mp hθ i with h0 | hpi
  · left; rw [h0, Real.Angle.cos_zero]
  · right; rw [hpi, Real.Angle.cos_coe_pi]

/-- The polar Ising objective
$$-\frac{1}{2} \sum_{i \in V} \sum_{j \neq i} J_{ij} \cos(\theta_i - \theta_j).$$ -/
noncomputable def polarIsingObj [Fintype V] [DecidableEq V] (J : Matrix V V ℝ)
    (θ : V → Real.Angle) : ℝ :=
  -(1 / 2 : ℝ) * ∑ i : V, ∑ j ∈ Finset.univ.erase i, J i j * Real.Angle.cos (θ i - θ j)

/-- Definitional unfolding of `polarIsingObj`. -/
theorem polarIsingObj_def [Fintype V] [DecidableEq V] (J : Matrix V V ℝ)
    (θ : V → Real.Angle) :
    polarIsingObj J θ =
      -(1 / 2 : ℝ) * ∑ i : V, ∑ j ∈ Finset.univ.erase i, J i j * Real.Angle.cos (θ i - θ j) := by
  rw [polarIsingObj]

/-- On `Fin n` with symmetric `J`, `polarIsingObj J θ` equals the upper-triangular sum
$-\sum_{i < j} J_{ij} \cos(\theta_i - \theta_j)$. -/
theorem polarIsingObj_fin_eq {n : ℕ} {J : Matrix (Fin n) (Fin n) ℝ} (hJ : J.IsSymm)
    (θ : Fin n → Real.Angle) :
    polarIsingObj J θ = -∑ i : Fin n, ∑ j ∈ Finset.Ioi i, J i j * Real.Angle.cos (θ i - θ j) := by
  rw [polarIsingObj_def,
    sum_erase_eq_two_mul_sum_Ioi_polar (fun i j ↦ J i j * Real.Angle.cos (θ i - θ j)) fun i j ↦ by
      have hcos : Real.Angle.cos (θ j - θ i) = Real.Angle.cos (θ i - θ j) := by
        rw [← Real.Angle.cos_neg, neg_sub]
      rw [hJ.apply i j, hcos]]
  ring

/-- Evaluating `rankTwoIsingObj` on polar unit vectors `i ↦ polarUnitVec (θ i)` yields
`polarIsingObj J θ`. -/
@[simp]
theorem rankTwoIsingObj_polarUnitVec [Fintype V] [DecidableEq V] (J : Matrix V V ℝ)
    (θ : V → Real.Angle) :
    rankTwoIsingObj J (fun i ↦ polarUnitVec (θ i)) = polarIsingObj J θ := by
  simp [rankTwoIsingObj_def, polarIsingObj_def]

end RankTwoAndPolar

/-! ### 3. Discrete-to-Polar Encoding and Constrained Global Minimization Equivalences -/

section MinimizationEquivalences

variable {V : Type*}

/-- Encoding of a scalar Ising spin into a bi-stable phase in `Real.Angle`, mapping `1` to `0`
(in-phase) and any other value (in particular `-1`) to `π` (anti-phase). -/
noncomputable def spinToAngle (s : ℝ) : Real.Angle :=
  @ite Real.Angle (s = 1) (Classical.propDecidable _) 0 (Real.pi : Real.Angle)

/-- Definitional unfolding of `spinToAngle`. -/
theorem spinToAngle_def (s : ℝ) [Decidable (s = 1)] :
    spinToAngle s = if s = 1 then 0 else (Real.pi : Real.Angle) := by
  simp only [spinToAngle]
  congr

@[simp, grind =]
theorem spinToAngle_one : spinToAngle 1 = 0 := by
  simp [spinToAngle]

@[simp, grind =]
theorem spinToAngle_neg_one : spinToAngle (-1) = (Real.pi : Real.Angle) := by
  have hne : (-1 : ℝ) ≠ 1 := by norm_num
  simp [spinToAngle, hne]

@[simp]
theorem sin_spinToAngle (s : ℝ) : (spinToAngle s).sin = 0 := by
  by_cases hs : s = 1 <;> simp [spinToAngle, hs]

/-- For a binary spin scalar `s ∈ {1, -1}`, the cosine of `spinToAngle s` recovers `s`. -/
theorem cos_spinToAngle_of_eq_one_or_neg_one {s : ℝ} (hs : s = 1 ∨ s = -1) :
    (spinToAngle s).cos = s := by
  rcases hs with rfl | rfl
  · rw [spinToAngle_one, Real.Angle.cos_zero]
  · rw [spinToAngle_neg_one, Real.Angle.cos_coe_pi]

/-- Every spin vector maps into the polar angle-constrained feasible set under `spinToAngle`. -/
theorem isPolarAngleConstrained_spinToAngle (σ : V → ℝ) :
    IsPolarAngleConstrained (fun i ↦ spinToAngle (σ i)) := by
  rw [isPolarAngleConstrained_iff]
  exact fun i ↦ sin_spinToAngle (σ i)

/-- Every spin vector maps into the rank-two angle-constrained feasible set under
`i ↦ polarUnitVec (spinToAngle (σ i))`. -/
theorem isRankTwoAngleConstrained_polarUnitVec_spinToAngle (σ : V → ℝ) :
    IsRankTwoAngleConstrained (fun i ↦ polarUnitVec (spinToAngle (σ i))) :=
  isRankTwoAngleConstrained_polarUnitVec_iff.mpr (isPolarAngleConstrained_spinToAngle σ)

/-- On polar angle-constrained phases `θ`, applying `spinToAngle` to `(θ i).cos` recovers `θ`. -/
theorem IsPolarAngleConstrained.spinToAngle_cos {θ : V → Real.Angle}
    (hθ : IsPolarAngleConstrained θ) :
    (fun i ↦ spinToAngle ((θ i).cos)) = θ := by
  ext i
  rcases isPolarAngleConstrained_iff_eq_zero_or_pi.mp hθ i with h0 | hpi
  · rw [h0, Real.Angle.cos_zero, spinToAngle_one]
  · rw [hpi, Real.Angle.cos_coe_pi, spinToAngle_neg_one]

/-- On rank-two angle-constrained vectors `u`, reconstructing polar unit vectors from `u i 0`
recovers `u`. -/
theorem IsRankTwoAngleConstrained.polarUnitVec_spinToAngle_coord_zero
    {u : V → EuclideanSpace ℝ (Fin 2)} (hu : IsRankTwoAngleConstrained u) :
    (fun i ↦ polarUnitVec (spinToAngle (u i 0))) = u := by
  ext i k
  obtain ⟨h0, h1⟩ := isRankTwoAngleConstrained_iff_coord.mp hu i
  fin_cases k
  · simp [cos_spinToAngle_of_eq_one_or_neg_one h0]
  · simp [h1]

/-- For any Ising spin configuration `σ ∈ {-1, 1}^V`, `(spinToAngle (σ i)).cos = σ i`. -/
theorem cos_spinToAngle_of_isIsingSpinVec {σ : V → ℝ}
    (hσ : Optimization.Qubo.IsIsingSpinVec σ) :
    (fun i ↦ (spinToAngle (σ i)).cos) = σ := by
  ext i
  exact cos_spinToAngle_of_eq_one_or_neg_one ((Optimization.Qubo.isIsingSpinVec_iff σ).mp hσ i)

/-- On any polar angle-constrained configuration `θ`, `polarIsingObj J θ` equals the complete-graph
Ising Hamiltonian evaluated at the spin vector `i ↦ (θ i).cos`. -/
theorem IsPolarAngleConstrained.polarIsingObj_eq_isingGraphHamiltonian_top
    [Fintype V] [DecidableEq V] (J : Matrix V V ℝ) {θ : V → Real.Angle}
    (hθ : IsPolarAngleConstrained θ) :
    polarIsingObj J θ = isingGraphHamiltonian (⊤ : SimpleGraph V) J (fun i ↦ (θ i).cos) := by
  rw [polarIsingObj_def, isingGraphHamiltonian_top]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hsin_i : (θ i).sin = 0 := isPolarAngleConstrained_iff.mp hθ i
  have hsin_j : (θ j).sin = 0 := isPolarAngleConstrained_iff.mp hθ j
  rw [sub_eq_add_neg, Real.Angle.cos_add, Real.Angle.cos_neg, Real.Angle.sin_neg, hsin_i, hsin_j]
  ring

/-- For any Ising spin configuration `σ ∈ {-1, 1}^V`, `polarIsingObj J (fun i ↦ spinToAngle (σ i))`
equals `isingGraphHamiltonian (⊤ : SimpleGraph V) J σ`. -/
theorem polarIsingObj_spinToAngle_eq_isingGraphHamiltonian_top [Fintype V] [DecidableEq V]
    (J : Matrix V V ℝ) {σ : V → ℝ} (hσ : Optimization.Qubo.IsIsingSpinVec σ) :
    polarIsingObj J (fun i ↦ spinToAngle (σ i)) =
      isingGraphHamiltonian (⊤ : SimpleGraph V) J σ := by
  rw [(isPolarAngleConstrained_spinToAngle σ).polarIsingObj_eq_isingGraphHamiltonian_top J,
    cos_spinToAngle_of_isIsingSpinVec hσ]

/-- On any rank-two angle-constrained configuration `u`, `rankTwoIsingObj J u` equals the
complete-graph Ising Hamiltonian evaluated at the first-coordinate spin vector `i ↦ u i 0`. -/
theorem IsRankTwoAngleConstrained.rankTwoIsingObj_eq_isingGraphHamiltonian_top
    [Fintype V] [DecidableEq V] (J : Matrix V V ℝ) {u : V → EuclideanSpace ℝ (Fin 2)}
    (hu : IsRankTwoAngleConstrained u) :
    rankTwoIsingObj J u = isingGraphHamiltonian (⊤ : SimpleGraph V) J (fun i ↦ u i 0) := by
  nth_rw 1 [← hu.polarUnitVec_spinToAngle_coord_zero]
  rw [rankTwoIsingObj_polarUnitVec,
    polarIsingObj_spinToAngle_eq_isingGraphHamiltonian_top J hu.isIsingSpinVec_coord_zero]

/-- For any Ising spin configuration `σ ∈ {-1, 1}^V`, evaluating `rankTwoIsingObj J` at
`i ↦ polarUnitVec (spinToAngle (σ i))` equals `isingGraphHamiltonian (⊤ : SimpleGraph V) J σ`. -/
theorem rankTwoIsingObj_spinToAngle_eq_isingGraphHamiltonian_top [Fintype V] [DecidableEq V]
    (J : Matrix V V ℝ) {σ : V → ℝ} (hσ : Optimization.Qubo.IsIsingSpinVec σ) :
    rankTwoIsingObj J (fun i ↦ polarUnitVec (spinToAngle (σ i))) =
      isingGraphHamiltonian (⊤ : SimpleGraph V) J σ := by
  rw [rankTwoIsingObj_polarUnitVec, polarIsingObj_spinToAngle_eq_isingGraphHamiltonian_top J hσ]

/-- Equivalence of constrained global minimization between the rank-two Euclidean formulation and
the polar angle-constrained formulation. -/
theorem isMinOn_rankTwoIsingObj_polarUnitVec_iff [Fintype V] [DecidableEq V]
    (J : Matrix V V ℝ) (θ : V → Real.Angle) :
    IsMinOn (rankTwoIsingObj J) {u | IsRankTwoAngleConstrained u}
        (fun i ↦ polarUnitVec (θ i)) ↔
      IsMinOn (polarIsingObj J) {θ' | IsPolarAngleConstrained θ'} θ := by
  rw [isMinOn_iff, isMinOn_iff, rankTwoIsingObj_polarUnitVec]
  constructor
  · intro hmin θ' hθ'
    have hle := hmin (fun i ↦ polarUnitVec (θ' i))
      (isRankTwoAngleConstrained_polarUnitVec_iff.mpr hθ')
    rwa [rankTwoIsingObj_polarUnitVec] at hle
  · intro hmin u hu
    have hu_mem : IsRankTwoAngleConstrained u := hu
    have hle := hmin (fun i ↦ spinToAngle (u i 0)) (isPolarAngleConstrained_spinToAngle _)
    have heq : rankTwoIsingObj J u = polarIsingObj J (fun i ↦ spinToAngle (u i 0)) := by
      nth_rw 1 [← hu_mem.polarUnitVec_spinToAngle_coord_zero]
      exact rankTwoIsingObj_polarUnitVec J _
    rwa [← heq] at hle

/-- Equivalence of constrained global minimization between the polar angle-constrained formulation
and discrete Ising spin minimization. -/
theorem isMinOn_polarIsingObj_spinToAngle_iff [Fintype V] [DecidableEq V]
    (J : Matrix V V ℝ) {σ : V → ℝ} (hσ : Optimization.Qubo.IsIsingSpinVec σ) :
    IsMinOn (polarIsingObj J) {θ | IsPolarAngleConstrained θ}
        (fun i ↦ spinToAngle (σ i)) ↔
      IsMinOn (isingGraphHamiltonian (⊤ : SimpleGraph V) J)
        {τ | Optimization.Qubo.IsIsingSpinVec τ} σ := by
  rw [isMinOn_iff, isMinOn_iff, polarIsingObj_spinToAngle_eq_isingGraphHamiltonian_top J hσ]
  constructor
  · intro hmin τ hτ
    have hτ_mem : Optimization.Qubo.IsIsingSpinVec τ := hτ
    have hle := hmin (fun i ↦ spinToAngle (τ i)) (isPolarAngleConstrained_spinToAngle τ)
    rwa [polarIsingObj_spinToAngle_eq_isingGraphHamiltonian_top J hτ_mem] at hle
  · intro hmin θ hθ
    have hθ_mem : IsPolarAngleConstrained θ := hθ
    have hle := hmin (fun i ↦ (θ i).cos) hθ_mem.isIsingSpinVec_cos
    rwa [← hθ_mem.polarIsingObj_eq_isingGraphHamiltonian_top J] at hle

/-- Equivalence of constrained global minimization between the rank-two Euclidean formulation and
discrete Ising spin minimization. -/
theorem isMinOn_rankTwoIsingObj_spinToAngle_iff [Fintype V] [DecidableEq V]
    (J : Matrix V V ℝ) {σ : V → ℝ} (hσ : Optimization.Qubo.IsIsingSpinVec σ) :
    IsMinOn (rankTwoIsingObj J) {u | IsRankTwoAngleConstrained u}
        (fun i ↦ polarUnitVec (spinToAngle (σ i))) ↔
      IsMinOn (isingGraphHamiltonian (⊤ : SimpleGraph V) J)
        {τ | Optimization.Qubo.IsIsingSpinVec τ} σ := by
  rw [isMinOn_rankTwoIsingObj_polarUnitVec_iff J,
    isMinOn_polarIsingObj_spinToAngle_iff J hσ]

/-- A polar angle-constrained configuration `θ` minimizes `polarIsingObj J` over
`IsPolarAngleConstrained` iff its cosine projection `i ↦ (θ i).cos` minimizes
`isingGraphHamiltonian (⊤ : SimpleGraph V) J` over discrete Ising spins. -/
theorem isMinOn_polarIsingObj_iff_of_isPolarAngleConstrained [Fintype V] [DecidableEq V]
    (J : Matrix V V ℝ) {θ : V → Real.Angle} (hθ : IsPolarAngleConstrained θ) :
    IsMinOn (polarIsingObj J) {θ' | IsPolarAngleConstrained θ'} θ ↔
      IsMinOn (isingGraphHamiltonian (⊤ : SimpleGraph V) J)
        {τ | Optimization.Qubo.IsIsingSpinVec τ} (fun i ↦ (θ i).cos) := by
  nth_rw 1 [← hθ.spinToAngle_cos]
  exact isMinOn_polarIsingObj_spinToAngle_iff J hθ.isIsingSpinVec_cos

/-- A rank-two angle-constrained configuration `u` minimizes `rankTwoIsingObj J` over
`IsRankTwoAngleConstrained` iff its first-coordinate spin vector `i ↦ u i 0` minimizes
`isingGraphHamiltonian (⊤ : SimpleGraph V) J` over discrete Ising spins. -/
theorem isMinOn_rankTwoIsingObj_iff_of_isRankTwoAngleConstrained [Fintype V] [DecidableEq V]
    (J : Matrix V V ℝ) {u : V → EuclideanSpace ℝ (Fin 2)} (hu : IsRankTwoAngleConstrained u) :
    IsMinOn (rankTwoIsingObj J) {u' | IsRankTwoAngleConstrained u'} u ↔
      IsMinOn (isingGraphHamiltonian (⊤ : SimpleGraph V) J)
        {τ | Optimization.Qubo.IsIsingSpinVec τ} (fun i ↦ u i 0) := by
  nth_rw 1 [← hu.polarUnitVec_spinToAngle_coord_zero]
  exact isMinOn_rankTwoIsingObj_spinToAngle_iff J hu.isIsingSpinVec_coord_zero

/-- The image of feasible configurations under `rankTwoIsingObj J` coincides with the image under
`polarIsingObj J`. -/
theorem image_rankTwoIsingObj_eq_image_polarIsingObj [Fintype V] [DecidableEq V]
    (J : Matrix V V ℝ) :
    rankTwoIsingObj J '' {u | IsRankTwoAngleConstrained u} =
      polarIsingObj J '' {θ | IsPolarAngleConstrained θ} := by
  ext val
  constructor
  · rintro ⟨u, hu, rfl⟩
    have hu_mem : IsRankTwoAngleConstrained u := hu
    refine ⟨fun i ↦ spinToAngle (u i 0), isPolarAngleConstrained_spinToAngle _, ?_⟩
    rw [← rankTwoIsingObj_polarUnitVec, hu_mem.polarUnitVec_spinToAngle_coord_zero]
  · rintro ⟨θ, hθ, rfl⟩
    exact ⟨fun i ↦ polarUnitVec (θ i), isRankTwoAngleConstrained_polarUnitVec_iff.mpr hθ,
      rankTwoIsingObj_polarUnitVec J θ⟩

/-- The image of feasible configurations under `polarIsingObj J` coincides with the image of
discrete Ising spin vectors under `isingGraphHamiltonian (⊤ : SimpleGraph V) J`. -/
theorem image_polarIsingObj_eq_image_isingGraphHamiltonian_top [Fintype V] [DecidableEq V]
    (J : Matrix V V ℝ) :
    polarIsingObj J '' {θ | IsPolarAngleConstrained θ} =
      isingGraphHamiltonian (⊤ : SimpleGraph V) J ''
        {σ | Optimization.Qubo.IsIsingSpinVec σ} := by
  ext val
  constructor
  · rintro ⟨θ, hθ, rfl⟩
    have hθ_mem : IsPolarAngleConstrained θ := hθ
    exact ⟨fun i ↦ (θ i).cos, hθ_mem.isIsingSpinVec_cos,
      (hθ_mem.polarIsingObj_eq_isingGraphHamiltonian_top J).symm⟩
  · rintro ⟨σ, hσ, rfl⟩
    exact ⟨fun i ↦ spinToAngle (σ i), isPolarAngleConstrained_spinToAngle σ,
      polarIsingObj_spinToAngle_eq_isingGraphHamiltonian_top J hσ⟩

end MinimizationEquivalences

/-! ### 4. Graph-Polar Bridges and Concrete $K_3$ Benchmarks -/

section GraphPolarBridge

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- When `J` vanishes on non-adjacent distinct pairs of `G`, constrained global minimization of
`polarIsingObj J` is equivalent to minimizing `isingGraphHamiltonian G J` over Ising spins. -/
theorem isMinOn_polarIsingObj_iff_isMinOn_isingGraphHamiltonian
    (G : SimpleGraph V) [DecidableRel G.Adj] {J : Matrix V V ℝ}
    (hJ_zero : ∀ i j : V, i ≠ j → ¬ G.Adj i j → J i j = 0) {σ : V → ℝ}
    (hσ : Optimization.Qubo.IsIsingSpinVec σ) :
    IsMinOn (polarIsingObj J) {θ | IsPolarAngleConstrained θ}
        (fun i ↦ spinToAngle (σ i)) ↔
      IsMinOn (isingGraphHamiltonian G J) {τ | Optimization.Qubo.IsIsingSpinVec τ} σ := by
  rw [isMinOn_polarIsingObj_spinToAngle_iff J hσ]
  have heq : isingGraphHamiltonian G J = isingGraphHamiltonian (⊤ : SimpleGraph V) J := by
    ext τ
    exact isingGraphHamiltonian_eq_top_of_eq_zero G hJ_zero τ
  rw [heq]

/-- End-to-end equivalence between polar angle-constrained minimization for `J = -G.adjMatrix ℝ`
and the unweighted maximum-cut problem on `G`. -/
theorem isMinOn_polarIsingObj_neg_adjMatrix_iff_isMaxCut
    (G : SimpleGraph V) [DecidableRel G.Adj] {σ : V → ℝ}
    (hσ : Optimization.Qubo.IsIsingSpinVec σ) :
    IsMinOn (polarIsingObj (-G.adjMatrix ℝ)) {θ | IsPolarAngleConstrained θ}
        (fun i ↦ spinToAngle (σ i)) ↔
      G.IsMaxCut (spinPosFinset σ) (spinNegFinset σ) := by
  rw [isMinOn_polarIsingObj_iff_isMinOn_isingGraphHamiltonian G
      (fun i j _ hadj ↦ by simp [hadj]) hσ]
  have heq : isingGraphHamiltonian G (-G.adjMatrix ℝ) = isingMaxCutObj G := by
    ext τ
    exact (isingMaxCutObj_eq_isingGraphHamiltonian G τ).symm
  rw [heq, isMinOn_isingMaxCutObj_iff_isMaxCut G hσ]

/-- End-to-end equivalence between rank-two Euclidean angle-constrained minimization for
`J = -G.adjMatrix ℝ` and the unweighted maximum-cut problem on `G`. -/
theorem isMinOn_rankTwoIsingObj_neg_adjMatrix_iff_isMaxCut
    (G : SimpleGraph V) [DecidableRel G.Adj] {σ : V → ℝ}
    (hσ : Optimization.Qubo.IsIsingSpinVec σ) :
    IsMinOn (rankTwoIsingObj (-G.adjMatrix ℝ)) {u | IsRankTwoAngleConstrained u}
        (fun i ↦ polarUnitVec (spinToAngle (σ i))) ↔
      G.IsMaxCut (spinPosFinset σ) (spinNegFinset σ) := by
  rw [isMinOn_rankTwoIsingObj_polarUnitVec_iff (-G.adjMatrix ℝ),
    isMinOn_polarIsingObj_neg_adjMatrix_iff_isMaxCut G hσ]

end GraphPolarBridge

section K3PolarAndRankTwoBenchmarks

/-- On $K_3$, the bi-stable phase configuration `![0, π, π]` minimizes `polarIsingObj` for
`J = -(⊤ : SimpleGraph (Fin 3)).adjMatrix ℝ` over `IsPolarAngleConstrained` with value `-1`. -/
theorem polarIsingObj_top_fin_three_min :
    IsPolarAngleConstrained (![0, (Real.pi : Real.Angle), Real.pi] : Fin 3 → Real.Angle) ∧
      IsMinOn (polarIsingObj (-(⊤ : SimpleGraph (Fin 3)).adjMatrix ℝ))
        {θ | IsPolarAngleConstrained θ} ![0, Real.pi, Real.pi] ∧
      polarIsingObj (-(⊤ : SimpleGraph (Fin 3)).adjMatrix ℝ) ![0, Real.pi, Real.pi] = -1 := by
  obtain ⟨hσ, hmin_σ, hval_σ, _⟩ := isingMaxCutObj_top_fin_three_min
  have hθ_eq : (![0, (Real.pi : Real.Angle), Real.pi] : Fin 3 → Real.Angle) =
      fun i ↦ spinToAngle ((![1, -1, -1] : Fin 3 → ℝ) i) := by
    ext i; fin_cases i <;> simp
  rw [hθ_eq]
  refine ⟨isPolarAngleConstrained_spinToAngle _, ?_, ?_⟩
  · rw [isMinOn_polarIsingObj_neg_adjMatrix_iff_isMaxCut (⊤ : SimpleGraph (Fin 3)) hσ]
    exact (isMinOn_isingMaxCutObj_iff_isMaxCut (⊤ : SimpleGraph (Fin 3)) hσ).mp hmin_σ
  · rw [polarIsingObj_spinToAngle_eq_isingGraphHamiltonian_top _ hσ,
      ← isingMaxCutObj_eq_isingGraphHamiltonian, hval_σ]

/-- On $K_3$, the rank-two unit-vector configuration `i ↦ polarUnitVec (![0, π, π] i)` minimizes
`rankTwoIsingObj` for `J = -(⊤ : SimpleGraph (Fin 3)).adjMatrix ℝ` over
`IsRankTwoAngleConstrained` with value `-1`. -/
theorem rankTwoIsingObj_top_fin_three_min :
    IsRankTwoAngleConstrained
        (fun i : Fin 3 ↦ polarUnitVec (![0, (Real.pi : Real.Angle), Real.pi] i)) ∧
      IsMinOn (rankTwoIsingObj (-(⊤ : SimpleGraph (Fin 3)).adjMatrix ℝ))
        {u | IsRankTwoAngleConstrained u}
        (fun i : Fin 3 ↦ polarUnitVec (![0, (Real.pi : Real.Angle), Real.pi] i)) ∧
      rankTwoIsingObj (-(⊤ : SimpleGraph (Fin 3)).adjMatrix ℝ)
        (fun i : Fin 3 ↦ polarUnitVec (![0, (Real.pi : Real.Angle), Real.pi] i)) = -1 := by
  obtain ⟨hpolar, hmin_polar, hval_polar⟩ := polarIsingObj_top_fin_three_min
  refine ⟨isRankTwoAngleConstrained_polarUnitVec_iff.mpr hpolar, ?_, ?_⟩
  · exact (isMinOn_rankTwoIsingObj_polarUnitVec_iff
      (-(⊤ : SimpleGraph (Fin 3)).adjMatrix ℝ) ![0, Real.pi, Real.pi]).mpr hmin_polar
  · rw [rankTwoIsingObj_polarUnitVec, hval_polar]

end K3PolarAndRankTwoBenchmarks

end Papers.arxiv_2305_08536
