module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evgeni Nurminski, Roman Tarasov, "Linear
   Optimization by Conical Projection", arXiv:2309.03361, https://arxiv.org/abs/2309.03361v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Conic.ConicalProjection.PolyhedralConical
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.Orthogonal
public import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Inside-Out Conical Reformulation and Test LP Reductions

Formalization under standard Lean axioms of Sections 2 and 3 of Evgeni Nurminski and Roman
Tarasov, *"Linear Optimization by Conical Projection"* (`arXiv:2309.03361`):

1. **Outer and inner polytope descriptions**: any bounded
   half-space polyhedron `Optimization.innerPolyhedron a b` in a finite-dimensional real inner
   product space `E` has finitely many extreme points and equals the convex hull of its extreme
   points (`polytope_eq_convexHull_extremePoints`).
2. **Homogenized least-norm problem and saddle-point duality**: lifting
   `Optimization.innerPolyhedron a b` into `WithLp 2 (E × ℝ)` via `homogenizedPolyhedralSet a b`
   preserves the shifted least-norm infimum (`homogenized_leastNorm_eq`), satisfies strong
   Lagrangian saddle-point duality (`sInf_insideOutLagrangian_eq`, `insideOutCone_smul_eq`,
   `insideOut_saddle_point_duality`, `insideOut_saddle_point_ineq`) with common optimal value
   `1 / (2 * γSq)`, and recovers the primal homogenized solution
   `xBarStar = θStar • (Optimization.homogenizedTarget E - zStar)` (`insideOut_primal_recovery`,
   `insideOut_primal_recovery_eq_hilbertProjection`).
3. **Sign counterexample for primal recovery**: an explicit 1-dimensional witness
   (`insideOut_sign_counterexample` on `E = ℝ` with bounded polytope `{x : ℝ | -3 ≤ x ∧ x ≤ -2}`)
   showing that the sign-reversed formula `θStar • (zStar - Optimization.homogenizedTarget ℝ)`
   evaluates to `WithLp.toLp 2 (2, -1) ∉ homogenizedPolyhedralSet a b`, whereas
   `θStar • (Optimization.homogenizedTarget ℝ - zStar) = WithLp.toLp 2 (-2, 1)` is primal-dual
   optimal.
4. **Box-constrained test LPs and orthogonal transformations**: block-row matrix formulation
   (`stackedBoxMatrix`, `stackedBoxRhs`), constraint unpacking (`mem_stackedBoxPolyhedron_iff`),
   feasibility of `0`
   (`zero_mem_stackedBoxPolyhedron`), boundedness (`isBounded_stackedBoxPolyhedron`), orthogonal
   change of variables `x = Q *ᵥ z` preserving feasibility (`orthogonalTransformedLP_bij`) and
   `sInf` optimal objective values (`orthogonalTransformedLP_sInf_eq`), and a joint non-degenerate
   `Fin 2` pipeline witness (`intended_domain_joint_pipeline_witness`).

## Main declarations

- `Papers.arxiv_2309_03361.polytope_eq_convexHull_extremePoints`
- `Papers.arxiv_2309_03361.homogenizedPolyhedralSet`,
  `Papers.arxiv_2309_03361.homogenizedPolyhedralSet_def`,
  `Papers.arxiv_2309_03361.mem_homogenizedPolyhedralSet_iff`,
  `Papers.arxiv_2309_03361.mem_homogenizedPolyhedralSet_iff_fst_mem`,
  `Papers.arxiv_2309_03361.toLp_one_mem_homogenizedPolyhedralSet_iff`,
  `Papers.arxiv_2309_03361.homogenized_leastNorm_eq`
- `Papers.arxiv_2309_03361.insideOutCone`, `Papers.arxiv_2309_03361.insideOutCone_def`,
  `Papers.arxiv_2309_03361.insideOutLagrangian`,
  `Papers.arxiv_2309_03361.insideOutLagrangian_def`,
  `Papers.arxiv_2309_03361.sInf_insideOutLagrangian_eq`,
  `Papers.arxiv_2309_03361.insideOutCone_smul_eq`,
  `Papers.arxiv_2309_03361.insideOut_saddle_point_duality`,
  `Papers.arxiv_2309_03361.insideOut_primal_recovery`,
  `Papers.arxiv_2309_03361.insideOut_saddle_point_ineq`,
  `Papers.arxiv_2309_03361.insideOut_primal_recovery_eq_hilbertProjection`,
  `Papers.arxiv_2309_03361.insideOut_sign_counterexample`
- `Papers.arxiv_2309_03361.stackedBoxMatrix`, `Papers.arxiv_2309_03361.stackedBoxMatrix_def`,
  `Papers.arxiv_2309_03361.stackedBoxRhs`, `Papers.arxiv_2309_03361.stackedBoxRhs_def`,
  `Papers.arxiv_2309_03361.mem_stackedBoxPolyhedron_iff`,
  `Papers.arxiv_2309_03361.zero_mem_stackedBoxPolyhedron`,
  `Papers.arxiv_2309_03361.isBounded_stackedBoxPolyhedron`,
  `Papers.arxiv_2309_03361.orthogonalTransformedLP_bij`,
  `Papers.arxiv_2309_03361.orthogonalTransformedLP_sInf_eq`,
  `Papers.arxiv_2309_03361.intended_domain_joint_pipeline_witness`

## Source correspondence

Anchored to `arXiv:2309.03361` (Sections 2 and 3):

- Section 2, `\label{hs}` and `\label{coex}`: `polytope_eq_convexHull_extremePoints`.
- Section 2, `\label{lis}`: `homogenizedPolyhedralSet`, `homogenized_leastNorm_eq`,
  `insideOutCone`, `insideOutLagrangian`, `sInf_insideOutLagrangian_eq`,
  `insideOutCone_smul_eq`, `insideOut_saddle_point_duality`, `insideOut_primal_recovery`,
  `insideOut_saddle_point_ineq`, `insideOut_primal_recovery_eq_hilbertProjection`,
  `insideOut_sign_counterexample`.
- Section 3, `\label{test-lp}`: `stackedBoxMatrix`, `stackedBoxRhs`,
  `mem_stackedBoxPolyhedron_iff`, `zero_mem_stackedBoxPolyhedron`,
  `isBounded_stackedBoxPolyhedron`.
- Section 3, `\label{test-lp-Q}`: `orthogonalTransformedLP_bij`, `orthogonalTransformedLP_sInf_eq`,
  `intended_domain_joint_pipeline_witness`.

## Formalization Notes

- Section 2, `\label{lis}` (primal recovery formula): the unnumbered recovery equation at the end
  of Section 2 writes $\bar x^\star = \theta^\star (z^\star - \bar e)$, which reverses the sign
  of $\bar e - z^\star$ and yields last coordinate $-1 \neq 1$. The corrected primal recovery
  formula is $\bar x^\star = \theta^\star (\bar e - z^\star)$, proved in
  `insideOut_primal_recovery`, and the sign reversal is witnessed by
  `insideOut_sign_counterexample`.
-/

@[expose] public section

open PaperLib
open scoped Pointwise RealInnerProductSpace Matrix

namespace Papers.arxiv_2309_03361

private lemma prodLp_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (z w : WithLp 2 (E × ℝ)) :
    inner ℝ z w = inner ℝ z.fst w.fst + z.snd * w.snd := by
  rw [WithLp.prod_inner_apply]
  simp [mul_comm]

private lemma norm_sq_prodLp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (z : WithLp 2 (E × ℝ)) :
    ‖z‖ ^ 2 = ‖z.fst‖ ^ 2 + z.snd ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, prodLp_inner, real_inner_self_eq_norm_sq]
  simp only [sq]

/-! ### Section 2: Outer vs. inner polytope representation -/

/-- Every bounded finite-constraint half-space polyhedron `Optimization.innerPolyhedron a b` in a
finite-dimensional real inner product space has finitely many extreme points and equals the convex
hull of its extreme points. -/
theorem polytope_eq_convexHull_extremePoints {E m : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Finite m]
    (a : m → E) (b : m → ℝ) (hbdd : Bornology.IsBounded (Optimization.innerPolyhedron a b)) :
    (Set.extremePoints ℝ (Optimization.innerPolyhedron a b)).Finite ∧
      convexHull ℝ (Set.extremePoints ℝ (Optimization.innerPolyhedron a b)) =
        Optimization.innerPolyhedron a b :=
  ⟨Optimization.finite_extremePoints_innerPolyhedron a b,
    Optimization.convexHull_extremePoints_innerPolyhedron hbdd⟩

/-! ### Section 2: Homogenization and saddle-point duality -/

/-- Homogenized feasible set `{xBar : WithLp 2 (E × ℝ) | (∀ i, ⟪(a i, -b i), xBar⟫ ≤ 0) ∧
⟪(0, 1), xBar⟫ = 1}` in `WithLp 2 (E × ℝ)`. -/
def homogenizedPolyhedralSet {E m : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a : m → E) (b : m → ℝ) : Set (WithLp 2 (E × ℝ)) :=
  {xBar : WithLp 2 (E × ℝ) |
    (∀ i, inner ℝ (Optimization.homogenizedGen a b i) xBar ≤ 0) ∧
      inner ℝ (Optimization.homogenizedTarget E) xBar = 1}

/-- Definitional equality for `homogenizedPolyhedralSet`. -/
lemma homogenizedPolyhedralSet_def {E m : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a : m → E) (b : m → ℝ) :
    homogenizedPolyhedralSet a b =
      {xBar : WithLp 2 (E × ℝ) |
        (∀ i, inner ℝ (Optimization.homogenizedGen a b i) xBar ≤ 0) ∧
          inner ℝ (Optimization.homogenizedTarget E) xBar = 1} :=
  rfl

/-- Membership characterization for `homogenizedPolyhedralSet`. -/
@[simp, grind =]
lemma mem_homogenizedPolyhedralSet_iff {E m : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {a : m → E} {b : m → ℝ} {xBar : WithLp 2 (E × ℝ)} :
    xBar ∈ homogenizedPolyhedralSet a b ↔
      (∀ i, inner ℝ (Optimization.homogenizedGen a b i) xBar ≤ 0) ∧
        inner ℝ (Optimization.homogenizedTarget E) xBar = 1 :=
  Iff.rfl

/-- Coordinate characterization of membership in `homogenizedPolyhedralSet a b`: `xBar.fst` lies
in `Optimization.innerPolyhedron a b` and `xBar.snd = 1`. -/
lemma mem_homogenizedPolyhedralSet_iff_fst_mem {E m : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {a : m → E} {b : m → ℝ} {xBar : WithLp 2 (E × ℝ)} :
    xBar ∈ homogenizedPolyhedralSet a b ↔
      xBar.fst ∈ Optimization.innerPolyhedron a b ∧ xBar.snd = 1 := by
  rw [mem_homogenizedPolyhedralSet_iff, Optimization.inner_homogenizedTarget_left,
    Optimization.mem_innerPolyhedron_iff]
  constructor
  · rintro ⟨hle, hsnd⟩
    refine ⟨fun i ↦ ?_, hsnd⟩
    have hi := hle i
    rw [prodLp_inner, Optimization.homogenizedGen_fst, Optimization.homogenizedGen_snd,
      hsnd, mul_one] at hi
    linarith
  · rintro ⟨hx, hsnd⟩
    refine ⟨fun i ↦ ?_, hsnd⟩
    rw [prodLp_inner, Optimization.homogenizedGen_fst, Optimization.homogenizedGen_snd,
      hsnd, mul_one]
    linarith [hx i]

/-- Embedding `x ↦ WithLp.toLp 2 (x, 1)` characterizes membership in `homogenizedPolyhedralSet a b`
via membership in `Optimization.innerPolyhedron a b`. -/
lemma toLp_one_mem_homogenizedPolyhedralSet_iff {E m : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {a : m → E} {b : m → ℝ} {x : E} :
    WithLp.toLp 2 (x, (1 : ℝ)) ∈ homogenizedPolyhedralSet a b ↔
      x ∈ Optimization.innerPolyhedron a b := by
  rw [mem_homogenizedPolyhedralSet_iff_fst_mem]
  simp

/-- Equivalence of the shifted least-norm infimum on `Optimization.innerPolyhedron a b` and the
homogenized squared-norm infimum on `homogenizedPolyhedralSet a b`. -/
theorem homogenized_leastNorm_eq {E m : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a : m → E) (b : m → ℝ) (hne : (Optimization.innerPolyhedron a b).Nonempty) :
    sInf ((fun x : E ↦ (1 / 2 : ℝ) * (‖x‖ ^ 2 + 1)) '' Optimization.innerPolyhedron a b) =
      sInf ((fun xBar : WithLp 2 (E × ℝ) ↦ (1 / 2 : ℝ) * ‖xBar‖ ^ 2) ''
        homogenizedPolyhedralSet a b) := by
  obtain ⟨x0, hx0⟩ := hne
  have hS1 : ((fun x : E ↦ (1 / 2 : ℝ) * (‖x‖ ^ 2 + 1)) ''
      Optimization.innerPolyhedron a b).Nonempty :=
    ⟨_, x0, hx0, rfl⟩
  have hS2 : ((fun xBar : WithLp 2 (E × ℝ) ↦ (1 / 2 : ℝ) * ‖xBar‖ ^ 2) ''
      homogenizedPolyhedralSet a b).Nonempty :=
    ⟨_, WithLp.toLp 2 (x0, (1 : ℝ)),
      toLp_one_mem_homogenizedPolyhedralSet_iff.mpr hx0, rfl⟩
  have hB1 : BddBelow ((fun x : E ↦ (1 / 2 : ℝ) * (‖x‖ ^ 2 + 1)) ''
      Optimization.innerPolyhedron a b) :=
    ⟨0, by rintro _ ⟨x, _, rfl⟩; positivity⟩
  have hB2 : BddBelow ((fun xBar : WithLp 2 (E × ℝ) ↦ (1 / 2 : ℝ) * ‖xBar‖ ^ 2) ''
      homogenizedPolyhedralSet a b) :=
    ⟨0, by rintro _ ⟨xBar, _, rfl⟩; positivity⟩
  refine le_antisymm (le_csInf hS2 ?_) (le_csInf hS1 ?_)
  · rintro _ ⟨xBar, hxBar, rfl⟩
    obtain ⟨hx, hsnd⟩ := mem_homogenizedPolyhedralSet_iff_fst_mem.mp hxBar
    dsimp only
    have hnorm : (1 / 2 : ℝ) * ‖xBar‖ ^ 2 = (1 / 2 : ℝ) * (‖xBar.fst‖ ^ 2 + 1) := by
      rw [norm_sq_prodLp, hsnd, one_pow]
    rw [hnorm]
    exact csInf_le hB1 ⟨xBar.fst, hx, rfl⟩
  · rintro _ ⟨x, hx, rfl⟩
    have hxBar : WithLp.toLp 2 (x, (1 : ℝ)) ∈ homogenizedPolyhedralSet a b :=
      toLp_one_mem_homogenizedPolyhedralSet_iff.mpr hx
    dsimp only
    have hnorm : (1 / 2 : ℝ) * (‖x‖ ^ 2 + 1) =
        (1 / 2 : ℝ) * ‖WithLp.toLp 2 (x, (1 : ℝ))‖ ^ 2 := by
      rw [norm_sq_prodLp]
      simp
    rw [hnorm]
    exact csInf_le hB2 ⟨WithLp.toLp 2 (x, (1 : ℝ)), hxBar, rfl⟩

/-- Homogenized finitely generated proper cone `Optimization.homogenizedCone a b` in
`WithLp 2 (E × ℝ)`. -/
noncomputable def insideOutCone {E m : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Fintype m]
    (a : m → E) (b : m → ℝ) : ProperCone ℝ (WithLp 2 (E × ℝ)) :=
  Optimization.homogenizedCone a b

/-- Definitional equality for `insideOutCone`. -/
lemma insideOutCone_def {E m : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Fintype m]
    (a : m → E) (b : m → ℝ) :
    insideOutCone a b = Optimization.homogenizedCone a b :=
  rfl

/-- Homogenized Lagrangian `Optimization.homogenizedLagrangian a b` for the inside-out
reformulation. -/
noncomputable def insideOutLagrangian {E m : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Fintype m]
    (a : m → E) (b : m → ℝ) (xBar : WithLp 2 (E × ℝ)) (u : m → ℝ) (θ : ℝ) : ℝ :=
  Optimization.homogenizedLagrangian a b xBar u θ

/-- Definitional equality for `insideOutLagrangian`. -/
lemma insideOutLagrangian_def {E m : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Fintype m]
    (a : m → E) (b : m → ℝ) (xBar : WithLp 2 (E × ℝ)) (u : m → ℝ) (θ : ℝ) :
    insideOutLagrangian a b xBar u θ = Optimization.homogenizedLagrangian a b xBar u θ :=
  rfl

/-- Closed-form unconstrained infimum of `insideOutLagrangian a b · u θ` over `Set.univ`. -/
theorem sInf_insideOutLagrangian_eq {E m : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Fintype m]
    (a : m → E) (b : m → ℝ) (u : m → ℝ) (θ : ℝ) :
    sInf ((fun xBar ↦ insideOutLagrangian a b xBar u θ) '' Set.univ) =
      θ - (1 / 2 : ℝ) *
        ‖θ • Optimization.homogenizedTarget E -
          ∑ i, u i • Optimization.homogenizedGen a b i‖ ^ 2 :=
  Optimization.sInf_homogenizedLagrangian_eq a b u θ

/-- Positive conic invariance `α • insideOutCone a b = insideOutCone a b` for `0 < α`. -/
theorem insideOutCone_smul_eq {E m : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Fintype m]
    (a : m → E) (b : m → ℝ) {α : ℝ} (hα : 0 < α) :
    α • (insideOutCone a b : Set (WithLp 2 (E × ℝ))) =
      (insideOutCone a b : Set (WithLp 2 (E × ℝ))) := by
  ext z
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hα.ne']
  exact ⟨fun hz ↦ by
    have h := (insideOutCone a b).smul_mem hz hα.le
    rwa [smul_inv_smul₀ hα.ne'] at h,
    fun hz ↦ (insideOutCone a b).smul_mem hz (inv_nonneg.mpr hα.le)⟩

/-- **Saddle-point duality for the homogenized least-norm problem**: when
`Optimization.innerPolyhedron a b` is nonempty, `γSq` is strictly positive, strong duality holds
between the homogenized primal infimum and the unconstrained Lagrangian dual supremum, and both
equal `1 / (2 * γSq)`. -/
theorem insideOut_saddle_point_duality {E m : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Fintype m]
    (a : m → E) (b : m → ℝ) (hne : (Optimization.innerPolyhedron a b).Nonempty) :
    let zStar := (insideOutCone a b).proj (Optimization.homogenizedTarget E)
    let γSq := ‖Optimization.homogenizedTarget E - zStar‖ ^ 2
    0 < γSq ∧
      sInf ((fun xBar : WithLp 2 (E × ℝ) ↦ (1 / 2 : ℝ) * ‖xBar‖ ^ 2) ''
        homogenizedPolyhedralSet a b) =
        sSup {v | ∃ (u : m → ℝ) (_ : ∀ i, 0 ≤ u i) (θ : ℝ),
          v = sInf ((fun xBar ↦ insideOutLagrangian a b xBar u θ) '' Set.univ)} ∧
      sInf ((fun xBar : WithLp 2 (E × ℝ) ↦ (1 / 2 : ℝ) * ‖xBar‖ ^ 2) ''
        homogenizedPolyhedralSet a b) = 1 / (2 * γSq) ∧
      sSup {v | ∃ (u : m → ℝ) (_ : ∀ i, 0 ≤ u i) (θ : ℝ),
          v = sInf ((fun xBar ↦ insideOutLagrangian a b xBar u θ) '' Set.univ)} =
        1 / (2 * γSq) := by
  intro zStar γSq
  have hzStar :
      zStar = (Optimization.homogenizedCone a b).proj (Optimization.homogenizedTarget E) :=
    rfl
  have hγSq : 0 < γSq := by
    dsimp only [γSq]
    rw [hzStar]
    exact (Optimization.nonempty_innerPolyhedron_iff_dist_sq_pos a b).mp hne
  have hP :
      sInf ((fun xBar : WithLp 2 (E × ℝ) ↦ (1 / 2 : ℝ) * ‖xBar‖ ^ 2) ''
        homogenizedPolyhedralSet a b) = 1 / (2 * γSq) := by
    dsimp only [γSq]
    rw [← homogenized_leastNorm_eq a b hne, hzStar]
    exact Optimization.sInf_innerPolyhedron_eq_inv_dist_sq a b hne
  have hD :
      sSup {v | ∃ (u : m → ℝ) (_ : ∀ i, 0 ≤ u i) (θ : ℝ),
        v = sInf ((fun xBar ↦ insideOutLagrangian a b xBar u θ) '' Set.univ)} =
        1 / (2 * γSq) := by
    simp only [insideOutLagrangian_def]
    dsimp only [γSq]
    rw [hzStar]
    exact Optimization.sSup_homogenizedLagrangian_eq_inv_dist_sq a b hne
  exact ⟨hγSq, hP.trans hD.symm, hP, hD⟩

/-- **Primal homogenized KKT recovery**: when `Optimization.innerPolyhedron a b` is nonempty,
`xBarStar := (1 / γSq) • (Optimization.homogenizedTarget E - zStar)` lies in
`homogenizedPolyhedralSet a b`, satisfies `xBarStar.fst = Optimization.conicalLeastNormPoint zStar`,
and attains `(1 / 2 : ℝ) * ‖xBarStar‖ ^ 2 = 1 / (2 * γSq)`. -/
theorem insideOut_primal_recovery {E m : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Fintype m]
    (a : m → E) (b : m → ℝ) (hne : (Optimization.innerPolyhedron a b).Nonempty) :
    let zStar := (insideOutCone a b).proj (Optimization.homogenizedTarget E)
    let γSq := ‖Optimization.homogenizedTarget E - zStar‖ ^ 2
    let θStar := 1 / γSq
    let xBarStar := θStar • (Optimization.homogenizedTarget E - zStar)
    xBarStar ∈ homogenizedPolyhedralSet a b ∧
      xBarStar.fst = Optimization.conicalLeastNormPoint zStar ∧
      (1 / 2 : ℝ) * ‖xBarStar‖ ^ 2 = 1 / (2 * γSq) := by
  intro zStar γSq θStar xBarStar
  have hzStar :
      zStar = (Optimization.homogenizedCone a b).proj (Optimization.homogenizedTarget E) :=
    rfl
  have hxBarEq :
      xBarStar = WithLp.toLp 2 (Optimization.conicalLeastNormPoint zStar, (1 : ℝ)) := by
    dsimp only [xBarStar, θStar, γSq]
    rw [hzStar]
    exact (Optimization.primalHomogenized_eq_thetaStar_smul_target_sub_proj hne).symm
  have hmem : xBarStar ∈ homogenizedPolyhedralSet a b := by
    rw [hxBarEq, toLp_one_mem_homogenizedPolyhedralSet_iff, hzStar]
    exact Optimization.conicalLeastNormPoint_mem_innerPolyhedron hne
  have hfst : xBarStar.fst = Optimization.conicalLeastNormPoint zStar := by
    rw [hxBarEq]
    rfl
  have hval : (1 / 2 : ℝ) * ‖xBarStar‖ ^ 2 = 1 / (2 * γSq) := by
    have hγSq : 0 < γSq := by
      dsimp only [γSq]
      rw [hzStar]
      exact (Optimization.nonempty_innerPolyhedron_iff_dist_sq_pos a b).mp hne
    have hne0 : γSq ≠ 0 := hγSq.ne'
    dsimp only [xBarStar, θStar]
    rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]
    change (1 / 2 : ℝ) * ((1 / γSq) ^ 2 * γSq) = 1 / (2 * γSq)
    field_simp
  exact ⟨hmem, hfst, hval⟩

/-- **Explicit Lagrangian saddle-point inequalities**: when `Optimization.innerPolyhedron a b` is
nonempty, `xBarStar = θStar • (homogenizedTarget E - zStar)` and a nonnegative cone representation
`uStar` of `θStar • zStar` form a global saddle point of `insideOutLagrangian a b`. -/
theorem insideOut_saddle_point_ineq {E m : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Fintype m]
    (a : m → E) (b : m → ℝ) (hne : (Optimization.innerPolyhedron a b).Nonempty) :
    let zStar := (insideOutCone a b).proj (Optimization.homogenizedTarget E)
    let γSq := ‖Optimization.homogenizedTarget E - zStar‖ ^ 2
    let θStar := 1 / γSq
    let xBarStar := θStar • (Optimization.homogenizedTarget E - zStar)
    ∃ uStar : m → ℝ, (∀ i, 0 ≤ uStar i) ∧
      (∀ (xBar : WithLp 2 (E × ℝ)) (u : m → ℝ), (∀ i, 0 ≤ u i) → ∀ θ : ℝ,
        insideOutLagrangian a b xBarStar u θ ≤
          insideOutLagrangian a b xBarStar uStar θStar ∧
        insideOutLagrangian a b xBarStar uStar θStar ≤
          insideOutLagrangian a b xBar uStar θStar) := by
  intro zStar γSq θStar xBarStar
  have hγSq : 0 < γSq := (insideOut_saddle_point_duality a b hne).1
  have hθStar : 0 < θStar := one_div_pos.mpr hγSq
  have hzCone : θStar • zStar ∈ insideOutCone a b :=
    (insideOutCone a b).smul_mem ((insideOutCone a b).proj_mem _) hθStar.le
  obtain ⟨uStar, huStar, hsum⟩ :=
    (Optimization.mem_homogenizedCone_iff (a := a) (b := b)).mp hzCone
  have hmem : xBarStar ∈ homogenizedPolyhedralSet a b :=
    (insideOut_primal_recovery a b hne).1
  obtain ⟨hle_gen, htarget⟩ := mem_homogenizedPolyhedralSet_iff.mp hmem
  have horth : inner ℝ zStar xBarStar = 0 := by
    dsimp only [xBarStar]
    rw [inner_smul_right, real_inner_comm]
    have h0 :
        inner ℝ (Optimization.homogenizedTarget E - zStar) zStar = 0 :=
      (Optimization.homogenizedCone a b).inner_sub_proj_self (Optimization.homogenizedTarget E)
    rw [h0, mul_zero]
  have hcomp : ∑ i, uStar i * inner ℝ (Optimization.homogenizedGen a b i) xBarStar = 0 := by
    have hsum_inner :
        ∑ i, uStar i * inner ℝ (Optimization.homogenizedGen a b i) xBarStar =
          inner ℝ (∑ i, uStar i • Optimization.homogenizedGen a b i) xBarStar := by
      rw [sum_inner]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [real_inner_smul_left]
    rw [hsum_inner, hsum, real_inner_smul_left, horth, mul_zero]
  refine ⟨uStar, huStar, fun xBar u hu θ ↦ ⟨?_, ?_⟩⟩
  · simp only [insideOutLagrangian_def, Optimization.homogenizedLagrangian_def]
    rw [htarget, sub_self, mul_zero, add_zero, mul_zero, add_zero, hcomp, add_zero]
    have hnonpos : ∑ i, u i * inner ℝ (Optimization.homogenizedGen a b i) xBarStar ≤ 0 :=
      Finset.sum_nonpos fun i _ ↦ mul_nonpos_of_nonneg_of_nonpos (hu i) (hle_gen i)
    linarith
  · have hmin := Optimization.isMinOn_homogenizedLagrangian_univ a b uStar θStar (Set.mem_univ xBar)
    have hxBarEq :
        θStar • Optimization.homogenizedTarget E -
            ∑ i, uStar i • Optimization.homogenizedGen a b i =
          xBarStar := by
      rw [hsum, ← smul_sub]
    rw [hxBarEq] at hmin
    exact hmin

/-- Companion identification showing that `xBarStar.fst` in `insideOut_primal_recovery` coincides
with the Hilbert projection of `0` onto `Optimization.innerPolyhedron a b`. -/
theorem insideOut_primal_recovery_eq_hilbertProjection {E m : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Fintype m]
    (a : m → E) (b : m → ℝ) (hne : (Optimization.innerPolyhedron a b).Nonempty) :
    let zStar := (insideOutCone a b).proj (Optimization.homogenizedTarget E)
    let γSq := ‖Optimization.homogenizedTarget E - zStar‖ ^ 2
    let θStar := 1 / γSq
    let xBarStar := θStar • (Optimization.homogenizedTarget E - zStar)
    xBarStar.fst =
      GameTheory.hilbertProjection (Optimization.innerPolyhedron a b) hne
        (Optimization.isClosed_innerPolyhedron a b).isComplete
        (Optimization.convex_innerPolyhedron a b) 0 := by
  intro zStar γSq θStar xBarStar
  rw [(insideOut_primal_recovery a b hne).2.1]
  exact Optimization.conicalLeastNormPoint_eq_hilbertProjection_zero hne

/-- **Explicit sign counterexample for Section 2 primal recovery**: for `E = ℝ` and the bounded
polytope `X = [-3, -2] = {x : ℝ | x ≤ -2 ∧ -x ≤ 3}`, the cone projection of `(0, 1)` is
`(2 / 5, 4 / 5)` with `γSq = 1 / 5` and `θStar = 5`, so the literal sign-reversed expression
`θStar • (zStar - (0, 1))` equals `(2, -1) ∉ homogenizedPolyhedralSet a b`, whereas
`θStar • ((0, 1) - zStar) = (-2, 1)` lies in `homogenizedPolyhedralSet a b`. -/
theorem insideOut_sign_counterexample :
    ∃ (a : Fin 2 → ℝ) (b : Fin 2 → ℝ),
      Optimization.innerPolyhedron a b = Set.Icc (-3 : ℝ) (-2) ∧
      Bornology.IsBounded (Optimization.innerPolyhedron a b) ∧
      let zStar := (insideOutCone a b).proj (Optimization.homogenizedTarget ℝ)
      let γSq := ‖Optimization.homogenizedTarget ℝ - zStar‖ ^ 2
      let θStar := 1 / γSq
      zStar = WithLp.toLp 2 ((2 / 5 : ℝ), (4 / 5 : ℝ)) ∧
      γSq = 1 / 5 ∧
      θStar = 5 ∧
      θStar • (zStar - Optimization.homogenizedTarget ℝ) = WithLp.toLp 2 ((2 : ℝ), (-1 : ℝ)) ∧
      θStar • (zStar - Optimization.homogenizedTarget ℝ) ∉ homogenizedPolyhedralSet a b ∧
      θStar • (Optimization.homogenizedTarget ℝ - zStar) = WithLp.toLp 2 ((-2 : ℝ), (1 : ℝ)) ∧
      θStar • (Optimization.homogenizedTarget ℝ - zStar) ∈ homogenizedPolyhedralSet a b := by
  let a : Fin 2 → ℝ := ![1, -1]
  let b : Fin 2 → ℝ := ![-2, 3]
  have hpoly : Optimization.innerPolyhedron a b = Set.Icc (-3 : ℝ) (-2) := by
    ext x
    rw [Optimization.mem_innerPolyhedron_iff, Fin.forall_fin_two, Set.mem_Icc]
    simp only [a, b, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      RCLike.inner_apply, conj_trivial]
    constructor <;> intro h <;> constructor <;> linarith
  have hbdd : Bornology.IsBounded (Optimization.innerPolyhedron a b) := by
    rw [hpoly]
    exact Metric.isBounded_Icc (-3 : ℝ) (-2)
  refine ⟨a, b, hpoly, hbdd, ?_⟩
  intro zStar γSq θStar
  let p : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 ((2 / 5 : ℝ), (4 / 5 : ℝ))
  have hp_mem : p ∈ insideOutCone a b := by
    rw [insideOutCone_def, Optimization.mem_homogenizedCone_iff]
    refine ⟨![2 / 5, 0], fun i ↦ by fin_cases i <;> norm_num, ?_⟩
    rw [Fin.sum_univ_two]
    apply (WithLp.equiv 2 (ℝ × ℝ)).injective
    ext
    · simp [a, p]
    · simp [b, p]
      norm_num
  have hp_orth : inner ℝ (Optimization.homogenizedTarget ℝ - p) p = 0 := by
    rw [prodLp_inner]
    simp [p, Optimization.homogenizedTarget_fst, Optimization.homogenizedTarget_snd]
    norm_num
  have hp_pol : Optimization.homogenizedTarget ℝ - p ∈ (insideOutCone a b).polar := by
    rw [ProperCone.mem_polar_iff]
    intro w hw
    rw [insideOutCone_def, Optimization.mem_homogenizedCone_iff] at hw
    obtain ⟨u, hu, rfl⟩ := hw
    rw [sum_inner, Fin.sum_univ_two, real_inner_smul_left, real_inner_smul_left]
    have hg0 :
        inner ℝ (Optimization.homogenizedGen a b 0) (Optimization.homogenizedTarget ℝ - p) = 0 := by
      rw [prodLp_inner]
      simp [a, b, p, Optimization.homogenizedTarget_fst, Optimization.homogenizedTarget_snd]
      norm_num
    have hg1 :
        inner ℝ (Optimization.homogenizedGen a b 1) (Optimization.homogenizedTarget ℝ - p) =
          -1 / 5 := by
      rw [prodLp_inner]
      simp [a, b, p, Optimization.homogenizedTarget_fst, Optimization.homogenizedTarget_snd]
      norm_num
    rw [hg0, hg1]
    linarith [hu 0, hu 1]
  have hzStar : zStar = p :=
    (ProperCone.eq_proj_iff.mpr ⟨hp_mem, hp_orth, hp_pol⟩).symm
  have hγSq : γSq = 1 / 5 := by
    dsimp only [γSq]
    rw [hzStar, norm_sq_prodLp]
    simp [p, Optimization.homogenizedTarget_fst, Optimization.homogenizedTarget_snd]
    norm_num
  have hθStar : θStar = 5 := by
    dsimp only [θStar]
    rw [hγSq]
    norm_num
  have hlit :
      θStar • (zStar - Optimization.homogenizedTarget ℝ) =
        WithLp.toLp 2 ((2 : ℝ), (-1 : ℝ)) := by
    rw [hθStar, hzStar]
    apply (WithLp.equiv 2 (ℝ × ℝ)).injective
    ext <;>
      simp [p, Optimization.homogenizedTarget_fst, Optimization.homogenizedTarget_snd] <;>
      norm_num
  have hnotMem :
      θStar • (zStar - Optimization.homogenizedTarget ℝ) ∉ homogenizedPolyhedralSet a b := by
    rw [hlit, mem_homogenizedPolyhedralSet_iff, Optimization.inner_homogenizedTarget_left]
    norm_num
  have hcorr :
      θStar • (Optimization.homogenizedTarget ℝ - zStar) =
        WithLp.toLp 2 ((-2 : ℝ), (1 : ℝ)) := by
    rw [hθStar, hzStar]
    apply (WithLp.equiv 2 (ℝ × ℝ)).injective
    ext <;>
      simp [p, Optimization.homogenizedTarget_fst, Optimization.homogenizedTarget_snd] <;>
      norm_num
  have hmem :
      θStar • (Optimization.homogenizedTarget ℝ - zStar) ∈ homogenizedPolyhedralSet a b := by
    rw [hcorr, toLp_one_mem_homogenizedPolyhedralSet_iff, hpoly, Set.mem_Icc]
    norm_num
  exact ⟨hzStar, hγSq, hθStar, hlit, hnotMem, hcorr, hmem⟩

/-! ### Section 3: Box-constrained test LPs and orthogonal transformations -/

/-- Block-stacked constraint matrix `[A; I; -I]` for the box-constrained linear program in
Section 3. -/
def stackedBoxMatrix {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin m ⊕ (Fin n ⊕ Fin n)) (Fin n) ℝ :=
  Matrix.fromRows A (Matrix.fromRows (1 : Matrix (Fin n) (Fin n) ℝ) (-1))

/-- Definitional equality for `stackedBoxMatrix`. -/
lemma stackedBoxMatrix_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    stackedBoxMatrix A =
      Matrix.fromRows A (Matrix.fromRows (1 : Matrix (Fin n) (Fin n) ℝ) (-1)) :=
  rfl

/-- Block-stacked right-hand side `[0; f; g]` for the box-constrained linear program in
Section 3. -/
def stackedBoxRhs {m n : ℕ} (f g : Fin n → ℝ) :
    Fin m ⊕ (Fin n ⊕ Fin n) → ℝ :=
  Sum.elim (0 : Fin m → ℝ) (Sum.elim f g)

/-- Definitional equality for `stackedBoxRhs`. -/
lemma stackedBoxRhs_def {m n : ℕ} (f g : Fin n → ℝ) :
    stackedBoxRhs f g = Sum.elim (0 : Fin m → ℝ) (Sum.elim f g) :=
  rfl

/-- Unpacks the stacked inequality `stackedBoxMatrix A *ᵥ x ≤ stackedBoxRhs f g` into
`A *ᵥ x ≤ 0` and coordinatewise box bounds `-g j ≤ x j ∧ x j ≤ f j`. -/
@[simp]
theorem mem_stackedBoxPolyhedron_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (f g x : Fin n → ℝ) :
    stackedBoxMatrix A *ᵥ x ≤ stackedBoxRhs f g ↔
      (A *ᵥ x ≤ 0 ∧ ∀ j, -g j ≤ x j ∧ x j ≤ f j) := by
  rw [stackedBoxMatrix_def, stackedBoxRhs_def, Matrix.fromRows_mulVec, Matrix.fromRows_mulVec,
    Matrix.one_mulVec, Matrix.neg_mulVec, Matrix.one_mulVec]
  simp only [Pi.le_def, Sum.forall, Sum.elim_inl, Sum.elim_inr, Pi.neg_apply]
  refine and_congr_right fun _ ↦ ⟨fun ⟨hxf, hxg⟩ j ↦ ?_, fun h ↦ ⟨fun j ↦ (h j).2, fun j ↦ ?_⟩⟩
  · exact ⟨neg_le.mp (hxg j), hxf j⟩
  · exact neg_le.mp (h j).1

/-- Whenever `0 ≤ f` and `0 ≤ g`, the origin `0` is feasible for `stackedBoxMatrix A *ᵥ x ≤
stackedBoxRhs f g`. -/
theorem zero_mem_stackedBoxPolyhedron {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {f g : Fin n → ℝ} (hf : 0 ≤ f) (hg : 0 ≤ g) :
    stackedBoxMatrix A *ᵥ 0 ≤ stackedBoxRhs f g := by
  rw [mem_stackedBoxPolyhedron_iff, Matrix.mulVec_zero]
  refine ⟨le_rfl, fun j ↦ ⟨?_, hf j⟩⟩
  simpa using neg_nonpos.mpr (hg j)

/-- The feasible set `{x : Fin n → ℝ | stackedBoxMatrix A *ᵥ x ≤ stackedBoxRhs f g}` is bounded in
`Fin n → ℝ`. -/
theorem isBounded_stackedBoxPolyhedron {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (f g : Fin n → ℝ) :
    Bornology.IsBounded {x : Fin n → ℝ | stackedBoxMatrix A *ᵥ x ≤ stackedBoxRhs f g} := by
  let R : ℝ := ∑ j : Fin n, (|f j| + |g j|)
  have hR : 0 ≤ R := Finset.sum_nonneg fun j _ ↦ by positivity
  have hcb : Bornology.IsBounded (Metric.closedBall (0 : Fin n → ℝ) R) :=
    Metric.isBounded_closedBall
  refine hcb.subset fun x hx ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hR]
  have hbox := (mem_stackedBoxPolyhedron_iff A f g x).mp hx
  intro j
  rw [Real.norm_eq_abs]
  have hj : |x j| ≤ |f j| + |g j| := by
    have h1 : -g j ≤ x j := (hbox.2 j).1
    have h2 : x j ≤ f j := (hbox.2 j).2
    have hg1 : -|g j| ≤ -g j := neg_le_neg (le_abs_self (g j))
    have hf1 : f j ≤ |f j| := le_abs_self (f j)
    have hfn : 0 ≤ |f j| := abs_nonneg (f j)
    have hgn : 0 ≤ |g j| := abs_nonneg (g j)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  dsimp only [R]
  exact hj.trans
    (Finset.single_le_sum (f := fun k ↦ |f k| + |g k|)
      (fun k _ ↦ by positivity) (Finset.mem_univ j))

/-- For any orthogonal matrix `Q ∈ Matrix.orthogonalGroup (Fin n) ℝ`, `z ↦ Q *ᵥ z` is a
bijection from `{z | (stackedBoxMatrix A * Q) *ᵥ z ≤ stackedBoxRhs f g}` to
`{x | stackedBoxMatrix A *ᵥ x ≤ stackedBoxRhs f g}`. -/
theorem orthogonalTransformedLP_bij {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (f g : Fin n → ℝ) (Q : Matrix (Fin n) (Fin n) ℝ)
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    Set.BijOn (fun z : Fin n → ℝ ↦ Q *ᵥ z)
      {z : Fin n → ℝ | (stackedBoxMatrix A * Q) *ᵥ z ≤ stackedBoxRhs f g}
      {x : Fin n → ℝ | stackedBoxMatrix A *ᵥ x ≤ stackedBoxRhs f g} := by
  have hQQ : Q * Qᵀ = 1 := by rwa [Matrix.mem_orthogonalGroup_iff] at hQ
  have hQQ' : Qᵀ * Q = 1 := by rwa [Matrix.mem_orthogonalGroup_iff'] at hQ
  refine ⟨fun z hz ↦ ?_, fun z₁ _ z₂ _ h ↦ ?_, fun x hx ↦ ?_⟩
  · rw [Set.mem_ofPred_eq, Matrix.mulVec_mulVec]
    exact hz
  · have h' := congrArg (fun v ↦ Qᵀ *ᵥ v) h
    rwa [Matrix.mulVec_mulVec, hQQ', Matrix.one_mulVec,
      Matrix.mulVec_mulVec, hQQ', Matrix.one_mulVec] at h'
  · refine ⟨Qᵀ *ᵥ x, ?_, ?_⟩
    · rw [Set.mem_ofPred_eq, Matrix.mulVec_mulVec, Matrix.mul_assoc, hQQ, Matrix.mul_one]
      exact hx
    · dsimp only
      rw [Matrix.mulVec_mulVec, hQQ, Matrix.one_mulVec]

/-- For any orthogonal matrix `Q ∈ Matrix.orthogonalGroup (Fin n) ℝ`, the change of variables
`x = Q *ᵥ z` preserves linear objectives `(Qᵀ *ᵥ c) ⬝ᵥ z = c ⬝ᵥ (Q *ᵥ z)` and the `sInf` optimal
objective value of the Section 3 test LP. -/
theorem orthogonalTransformedLP_sInf_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (f g c : Fin n → ℝ) (Q : Matrix (Fin n) (Fin n) ℝ)
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    (∀ z : Fin n → ℝ, (Qᵀ *ᵥ c) ⬝ᵥ z = c ⬝ᵥ (Q *ᵥ z)) ∧
      sInf ((fun z : Fin n → ℝ ↦ (Qᵀ *ᵥ c) ⬝ᵥ z) ''
        {z : Fin n → ℝ | (stackedBoxMatrix A * Q) *ᵥ z ≤ stackedBoxRhs f g}) =
      sInf ((fun x : Fin n → ℝ ↦ c ⬝ᵥ x) ''
        {x : Fin n → ℝ | stackedBoxMatrix A *ᵥ x ≤ stackedBoxRhs f g}) := by
  have hobj : ∀ z : Fin n → ℝ, (Qᵀ *ᵥ c) ⬝ᵥ z = c ⬝ᵥ (Q *ᵥ z) := by
    intro z
    rw [Matrix.mulVec_transpose, Matrix.dotProduct_mulVec]
  refine ⟨hobj, ?_⟩
  have hbij := orthogonalTransformedLP_bij A f g Q hQ
  have himg :
      (fun z : Fin n → ℝ ↦ (Qᵀ *ᵥ c) ⬝ᵥ z) ''
          {z : Fin n → ℝ | (stackedBoxMatrix A * Q) *ᵥ z ≤ stackedBoxRhs f g} =
        (fun x : Fin n → ℝ ↦ c ⬝ᵥ x) ''
          {x : Fin n → ℝ | stackedBoxMatrix A *ᵥ x ≤ stackedBoxRhs f g} := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨Q *ᵥ z, hbij.mapsTo hz, (hobj z).symm⟩
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨z, hz, rfl⟩ := hbij.surjOn hx
      exact ⟨z, hz, hobj z⟩
  rw [himg]

/-- **Joint intended-domain non-vacuity witness on `Fin 2`**: simultaneously instantiates a
non-degenerate box-constrained LP, a 100%-dense orthogonal matrix
`Q ∈ Matrix.orthogonalGroup (Fin 2) ℝ`, extreme-point polytope hull
representation, and inside-out conical projection saddle-point duality and primal
recovery. -/
theorem intended_domain_joint_pipeline_witness :
    ∃ (A : Matrix (Fin 1) (Fin 2) ℝ) (f g c : Fin 2 → ℝ)
      (Q : Matrix (Fin 2) (Fin 2) ℝ) (xStar zStarLP : Fin 2 → ℝ)
      (x0 : EuclideanSpace ℝ (Fin 2)) (θ : ℝ),
      0 ≤ f ∧ 0 ≤ g ∧
      Q ∈ Matrix.orthogonalGroup (Fin 2) ℝ ∧ Q ≠ 1 ∧
      stackedBoxMatrix A *ᵥ 0 ≤ stackedBoxRhs f g ∧
      stackedBoxMatrix A *ᵥ xStar ≤ stackedBoxRhs f g ∧
      (stackedBoxMatrix A * Q) *ᵥ zStarLP ≤ stackedBoxRhs f g ∧
      Q *ᵥ zStarLP = xStar ∧
      (∀ x : Fin 2 → ℝ, stackedBoxMatrix A *ᵥ x ≤ stackedBoxRhs f g →
        x ≠ xStar → c ⬝ᵥ xStar < c ⬝ᵥ x) ∧
      sInf ((fun z : Fin 2 → ℝ ↦ (Qᵀ *ᵥ c) ⬝ᵥ z) ''
        {z : Fin 2 → ℝ | (stackedBoxMatrix A * Q) *ᵥ z ≤ stackedBoxRhs f g}) = c ⬝ᵥ xStar ∧
      sInf ((fun x : Fin 2 → ℝ ↦ c ⬝ᵥ x) ''
        {x : Fin 2 → ℝ | stackedBoxMatrix A *ᵥ x ≤ stackedBoxRhs f g}) = c ⬝ᵥ xStar ∧
      let a : Fin 1 ⊕ (Fin 2 ⊕ Fin 2) → EuclideanSpace ℝ (Fin 2) :=
        fun i ↦ (WithLp.equiv 2 (Fin 2 → ℝ)).symm (stackedBoxMatrix A i)
      let b : Fin 1 ⊕ (Fin 2 ⊕ Fin 2) → ℝ := stackedBoxRhs f g
      let cVec : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm c
      let xStarVec : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm xStar
      let bShift := Optimization.shiftedRhs a b x0 cVec θ
      (Set.extremePoints ℝ (Optimization.innerPolyhedron a b)).Finite ∧
      convexHull ℝ (Set.extremePoints ℝ (Optimization.innerPolyhedron a b)) =
        Optimization.innerPolyhedron a b ∧
      0 < θ ∧ x0 ≠ xStarVec ∧
      (Optimization.innerPolyhedron a bShift).Nonempty ∧
      let projCone := (insideOutCone a bShift).proj
        (Optimization.homogenizedTarget (EuclideanSpace ℝ (Fin 2)))
      let γSq := ‖Optimization.homogenizedTarget (EuclideanSpace ℝ (Fin 2)) - projCone‖ ^ 2
      let xBarStar := (1 / γSq) •
        (Optimization.homogenizedTarget (EuclideanSpace ℝ (Fin 2)) - projCone)
      0 < γSq ∧
      xBarStar ∈ homogenizedPolyhedralSet a bShift ∧
      xBarStar.fst + (x0 - θ • cVec) = xStarVec ∧
      (1 / 2 : ℝ) * ‖xBarStar‖ ^ 2 = 1 / (2 * γSq) ∧
      sInf ((fun xBar : WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ) ↦ (1 / 2 : ℝ) * ‖xBar‖ ^ 2) ''
        homogenizedPolyhedralSet a bShift) =
        sSup {v | ∃ (u : Fin 1 ⊕ (Fin 2 ⊕ Fin 2) → ℝ) (_ : ∀ i, 0 ≤ u i) (θ : ℝ),
          v = sInf ((fun xBar ↦ insideOutLagrangian a bShift xBar u θ) '' Set.univ)} := by
  let A : Matrix (Fin 1) (Fin 2) ℝ := !![1, 1]
  let f : Fin 2 → ℝ := ![1, 1]
  let g : Fin 2 → ℝ := ![1, 1]
  let c : Fin 2 → ℝ := ![-2, -1]
  let Q : Matrix (Fin 2) (Fin 2) ℝ := !![(3 / 5 : ℝ), -(4 / 5 : ℝ); (4 / 5 : ℝ), (3 / 5 : ℝ)]
  let xStar : Fin 2 → ℝ := ![1, -1]
  let zStarLP : Fin 2 → ℝ := Qᵀ *ᵥ xStar
  let x0 : EuclideanSpace ℝ (Fin 2) := 0
  have hf : 0 ≤ f := by
    intro j
    fin_cases j <;> simp [f]
  have hg : 0 ≤ g := by
    intro j
    fin_cases j <;> simp [g]
  have hQ : Q ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Q, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hQne : Q ≠ 1 := by
    intro h
    have h00 : Q 0 0 = (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 := congrFun (congrFun h 0) 0
    simp [Q] at h00
    norm_num at h00
  have hxStar : stackedBoxMatrix A *ᵥ xStar ≤ stackedBoxRhs f g := by
    rw [mem_stackedBoxPolyhedron_iff]
    refine ⟨?_, ?_⟩
    · intro i
      fin_cases i
      simp [A, xStar, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · intro j
      fin_cases j <;> simp [f, g, xStar]
  have hQQ : Q * Qᵀ = 1 := by rwa [Matrix.mem_orthogonalGroup_iff] at hQ
  have hQz : Q *ᵥ zStarLP = xStar := by
    dsimp only [zStarLP]
    rw [Matrix.mulVec_mulVec, hQQ, Matrix.one_mulVec]
  have hzStarLP : (stackedBoxMatrix A * Q) *ᵥ zStarLP ≤ stackedBoxRhs f g := by
    dsimp only [zStarLP]
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, hQQ, Matrix.mul_one]
    exact hxStar
  have huniq : ∀ x : Fin 2 → ℝ, stackedBoxMatrix A *ᵥ x ≤ stackedBoxRhs f g →
      x ≠ xStar → c ⬝ᵥ xStar < c ⬝ᵥ x := by
    intro x hx hne
    obtain ⟨hAx, hbox⟩ := (mem_stackedBoxPolyhedron_iff A f g x).mp hx
    have hsum : x 0 + x 1 ≤ 0 := by
      simpa [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hAx 0
    have hx0_le : x 0 ≤ 1 := by simpa [f] using (hbox 0).2
    have hnot : ¬ (x 0 = 1 ∧ x 1 = -1) := by
      rintro ⟨h0, h1⟩
      apply hne
      ext j
      fin_cases j <;> simp [xStar, h0, h1]
    have hcxStar : c ⬝ᵥ xStar = -1 := by
      simp [c, xStar, dotProduct, Fin.sum_univ_two]
      norm_num
    have hcx : c ⬝ᵥ x = -2 * x 0 - x 1 := by
      simp [c, dotProduct, Fin.sum_univ_two]
      ring
    rw [hcxStar, hcx]
    rcases lt_or_eq_of_le hx0_le with hlt0 | heq0
    · linarith
    · have hx1_le : x 1 ≤ -1 := by linarith
      rcases lt_or_eq_of_le hx1_le with hlt1 | heq1
      · linarith
      · exact False.elim (hnot ⟨heq0, heq1⟩)
  have hsInfX :
      sInf ((fun x : Fin 2 → ℝ ↦ c ⬝ᵥ x) ''
        {x : Fin 2 → ℝ | stackedBoxMatrix A *ᵥ x ≤ stackedBoxRhs f g}) = c ⬝ᵥ xStar := by
    have hleast :
        IsLeast ((fun x : Fin 2 → ℝ ↦ c ⬝ᵥ x) ''
          {x : Fin 2 → ℝ | stackedBoxMatrix A *ᵥ x ≤ stackedBoxRhs f g}) (c ⬝ᵥ xStar) := by
      refine ⟨⟨xStar, hxStar, rfl⟩, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      rcases eq_or_ne x xStar with rfl | hne
      · exact le_rfl
      · exact (huniq x hx hne).le
    exact hleast.csInf_eq
  have hsInfZ :
      sInf ((fun z : Fin 2 → ℝ ↦ (Qᵀ *ᵥ c) ⬝ᵥ z) ''
        {z : Fin 2 → ℝ | (stackedBoxMatrix A * Q) *ᵥ z ≤ stackedBoxRhs f g}) = c ⬝ᵥ xStar := by
    rw [(orthogonalTransformedLP_sInf_eq A f g c Q hQ).2, hsInfX]
  let a : Fin 1 ⊕ (Fin 2 ⊕ Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun i ↦ (WithLp.equiv 2 (Fin 2 → ℝ)).symm (stackedBoxMatrix A i)
  let b : Fin 1 ⊕ (Fin 2 ⊕ Fin 2) → ℝ := stackedBoxRhs f g
  let cVec : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm c
  let xStarVec : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm xStar
  have hmem_iff : ∀ x : EuclideanSpace ℝ (Fin 2),
      x ∈ Optimization.innerPolyhedron a b ↔
        stackedBoxMatrix A *ᵥ x.ofLp ≤ stackedBoxRhs f g := by
    intro x
    rw [Optimization.mem_innerPolyhedron_iff, Pi.le_def]
    refine forall_congr' fun i ↦ ?_
    rw [PiLp.inner_apply]
    simp [a, b, Matrix.mulVec, dotProduct, mul_comm]
  have hbdd : Bornology.IsBounded (Optimization.innerPolyhedron a b) := by
    have hcb : Bornology.IsBounded (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2) :=
      Metric.isBounded_closedBall
    refine hcb.subset fun x hx ↦ ?_
    have hbox := (mem_stackedBoxPolyhedron_iff A f g x.ofLp).mp ((hmem_iff x).mp hx)
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖x‖ ^ 2 ≤ 2 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      have h0 : ‖x 0‖ ^ 2 ≤ 1 := by
        have habs : |x 0| ≤ 1 :=
          abs_le.mpr ⟨by simpa [g] using (hbox.2 0).1, by simpa [f] using (hbox.2 0).2⟩
        rw [Real.norm_eq_abs]
        nlinarith [abs_nonneg (x 0)]
      have h1 : ‖x 1‖ ^ 2 ≤ 1 := by
        have habs : |x 1| ≤ 1 :=
          abs_le.mpr ⟨by simpa [g] using (hbox.2 1).1, by simpa [f] using (hbox.2 1).2⟩
        rw [Real.norm_eq_abs]
        nlinarith [abs_nonneg (x 1)]
      linarith
    exact le_of_pow_le_pow_left₀ (by decide) (by positivity) hsq
  have hxStarVec : xStarVec ∈ Optimization.innerPolyhedron a b :=
    (hmem_iff xStarVec).mpr hxStar
  have huniqVec : ∀ x ∈ Optimization.innerPolyhedron a b,
      x ≠ xStarVec → inner ℝ cVec xStarVec < inner ℝ cVec x := by
    intro x hx hne
    have hne' : x.ofLp ≠ xStar := fun h ↦ hne ((WithLp.equiv 2 (Fin 2 → ℝ)).injective h)
    have hlt := huniq x.ofLp ((hmem_iff x).mp hx) hne'
    have hc1 : inner ℝ cVec xStarVec = c ⬝ᵥ xStar := by
      rw [PiLp.inner_apply]
      simp [cVec, xStarVec, dotProduct, mul_comm]
    have hc2 : inner ℝ cVec x = c ⬝ᵥ x.ofLp := by
      rw [PiLp.inner_apply]
      simp [cVec, dotProduct, mul_comm]
    rwa [hc1, hc2]
  have hx0ne : x0 ≠ xStarVec := by
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    simp [x0, xStarVec, xStar] at h0
  obtain ⟨θ, hθ, hrec⟩ := Optimization.conicalLP_exact_recovery a b hxStarVec huniqVec x0
  have hrecθ := hrec θ le_rfl
  let bShift := Optimization.shiftedRhs a b x0 cVec θ
  have hneShift : (Optimization.innerPolyhedron a bShift).Nonempty :=
    (Optimization.nonempty_shiftedPolyhedron_iff a b x0 cVec θ).mpr ⟨xStarVec, hxStarVec⟩
  have hduality := insideOut_saddle_point_duality a bShift hneShift
  have hprimal := insideOut_primal_recovery a bShift hneShift
  refine ⟨A, f, g, c, Q, xStar, zStarLP, x0, θ, hf, hg, hQ, hQne,
    zero_mem_stackedBoxPolyhedron A hf hg, hxStar, hzStarLP, hQz, huniq, hsInfZ, hsInfX,
    (polytope_eq_convexHull_extremePoints a b hbdd).1,
    (polytope_eq_convexHull_extremePoints a b hbdd).2, hθ, hx0ne, hneShift,
    hduality.1, hprimal.1, ?_, hprimal.2.2, hduality.2.1⟩
  rw [hprimal.2.1]
  exact hrecθ.2

end Papers.arxiv_2309_03361
