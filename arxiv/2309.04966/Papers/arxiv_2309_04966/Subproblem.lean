module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jian-Wen Peng, Jen-Chih Yao, "The
   Quasi-Newton Method for the Composite Multiobjective Optimization Problems",
   arXiv:2309.04966 (v1), https://arxiv.org/abs/2309.04966v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_04966.Preliminaries

import PaperLib.Optimization.FirstOrder.ConvexGradient
import PaperLib.Optimization.Multiobjective.ProperEfficiency
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.FinCases
import TauCeti.Analysis.Calculus.Gradient

/-!
# Quasi-Newton Subproblem, Optimality Conditions, and Armijo Descent

This module formalizes the quasi-Newton search-direction subproblem, Karush–Kuhn–Tucker
optimality system, and Pareto-stationarity characterizations for composite multiobjective
optimization problems on `EuclideanSpace ℝ (Fin n)`:

1. **Uniform positive-definite matrix approximations**: explicit-moduli predicate
   `HasPosDefModuli B x σ`, existential predicate `IsUniformlyPosDefApprox B x`, exact equivalence
   with componentwise `Matrix.PosDef` on finite-dimensional `EuclideanSpace ℝ (Fin n)`, uniform
   minimum modulus `minModulus σ`, automatic satisfaction by the Euclidean Hessian of strongly
   convex `C²` objectives, and a counterexample demonstrating why positive quadratic homogeneity is
   required for subproblem solvability.
2. **Quasi-Newton subproblem, direction, and optimal value**: componentwise model
   `subproblemComp g h B i x d`, max-model `subproblemObj g h B x d`, continuity and strong
   convexity in `d`, unique global minimizer `quasiNewtonDir g h B x`, optimal value
   `quasiNewtonVal g h B x`, nonpositivity, zero-direction characterization, and specialization to
   the exact Newton subproblem when `B i = hessianMatrix (g i)`.
3. **Directional derivative of the max-model at zero**: exact coincidence of
   `directionalDeriv (subproblemObj g h B x) 0 d` with the maximum of the composite component
   directional derivatives `directionalDeriv (cmopComp g h i) x d`.
4. **Active-index set and nonsmooth KKT optimality conditions**: active index set
   `activeSubproblemSet g h B x d`, active-set convex-subdifferential KKT multipliers, and full
   `Fin m`-indexed KKT multipliers with complementary slackness.
5. **Pareto-stationarity characterizations**: equivalence between `IsParetoStationary (cmopObj g h)`
   and vanishing of `quasiNewtonDir g h B x` and `quasiNewtonVal g h B x`, together with the
   contrapositive descent characterization at nonstationary points.
6. **Quadratic decrease bound and Armijo line-search feasibility**: upper bound
   `quasiNewtonVal g h B x ≤ -(minModulus σ / 2) * ‖quasiNewtonDir g h B x‖ ^ 2`, eventual Armijo
   inequality along `𝓝[>] 0`, and existence of a positive interval `(0, lamBar]` of valid Armijo
   step sizes at every nonstationary point.

Parametric continuity of `quasiNewtonDir` and `quasiNewtonVal`, sequential closedness, the
discontinuity counterexample, and the full `n = 2, m = 2` witness reside in
`Papers.arxiv_2309_04966.SubproblemContinuity`.

## Main declarations

- `Papers.arxiv_2309_04966.HasPosDefModuli`,
  `Papers.arxiv_2309_04966.IsUniformlyPosDefApprox`,
  `Papers.arxiv_2309_04966.isUniformlyPosDefApprox_iff_forall_posDef`,
  `Papers.arxiv_2309_04966.minModulus`,
  `Papers.arxiv_2309_04966.hasPosDefModuli_hessianMatrix`,
  `Papers.arxiv_2309_04966.literalCondition31_nonpos`,
  `Papers.arxiv_2309_04966.counterexample_literal_condition31_no_minimizer`.
- `Papers.arxiv_2309_04966.subproblemComp`,
  `Papers.arxiv_2309_04966.subproblemObj`,
  `Papers.arxiv_2309_04966.strongConvexOn_subproblemComp`,
  `Papers.arxiv_2309_04966.strongConvexOn_subproblemObj`,
  `Papers.arxiv_2309_04966.existsUnique_isMinOn_subproblemObj`,
  `Papers.arxiv_2309_04966.quasiNewtonDir`,
  `Papers.arxiv_2309_04966.quasiNewtonVal`,
  `Papers.arxiv_2309_04966.quasiNewtonDir_eq_zero_iff_quasiNewtonVal_eq_zero`.
- `Papers.arxiv_2309_04966.directionalDeriv_subproblemObj_zero`,
  `Papers.arxiv_2309_04966.activeSubproblemSet`,
  `Papers.arxiv_2309_04966.exists_active_kkt_quasiNewtonDir`,
  `Papers.arxiv_2309_04966.exists_full_kkt_quasiNewtonDir`.
- `Papers.arxiv_2309_04966.isParetoStationary_iff_quasiNewtonDir_and_val_eq_zero`,
  `Papers.arxiv_2309_04966.not_isParetoStationary_iff_quasiNewtonDir_ne_zero_and_val_neg`,
  `Papers.arxiv_2309_04966.isParetoStationary_iff_quasiNewtonDir_eq_zero`,
  `Papers.arxiv_2309_04966.isParetoStationary_iff_quasiNewtonVal_eq_zero`.
- `Papers.arxiv_2309_04966.quasiNewtonVal_le_neg_half_minModulus_mul_norm_sq`,
  `Papers.arxiv_2309_04966.eventually_armijo_le_of_not_isParetoStationary`,
  `Papers.arxiv_2309_04966.quasiNewtonVal_hessianMatrix_le`,
  `Papers.arxiv_2309_04966.exists_pos_armijo_interval_of_not_isParetoStationary`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2309.04966v1`):

- Section 3, Condition 3.1 and Remark 3.1(i)–(ii): `HasPosDefModuli`, `IsUniformlyPosDefApprox`,
  `isUniformlyPosDefApprox_iff_forall_posDef`, `minModulus`, `minModulus_pos`,
  `minModulus_mul_norm_sq_le`, `hasPosDefModuli_hessianMatrix`,
  `isUniformlyPosDefApprox_hessianMatrix`.
- Section 3, Equations (3)–(6), Remark 3.2(i)–(ii), and Remark 3.3(ii): `subproblemComp`,
  `subproblemObj`, `continuous_subproblemComp`, `continuous_subproblemObj`,
  `strongConvexOn_subproblemComp`, `strongConvexOn_subproblemObj`,
  `existsUnique_isMinOn_subproblemObj`, `quasiNewtonDir`, `quasiNewtonVal`,
  `isMinOn_quasiNewtonDir`, `subproblemObj_quasiNewtonDir`, `subproblemComp_quasiNewtonDir_le`,
  `quasiNewtonDir_eq_iff_isMinOn`, `quasiNewtonVal_eq_ciInf`, `quasiNewtonVal_nonpos`,
  `quasiNewtonDir_eq_zero_iff_quasiNewtonVal_eq_zero`, `subproblemObj_hessianMatrix`,
  `quasiNewtonDir_hessianMatrix`.
- Section 3, Lemma 3.2: `hasDirectionalDerivAt_subproblemObj_zero`,
  `directionalDeriv_subproblemObj_zero`.
- Section 3, Active Set and Lemma 3.3(i)–(ii), Equations (7)–(12): `activeSubproblemSet`,
  `mem_activeSubproblemSet_iff`, `activeSubproblemSet_nonempty`, `activeSubproblemSet_zero_eq_univ`,
  `exists_active_kkt_of_isMinOn`, `exists_active_kkt_quasiNewtonDir`,
  `exists_full_kkt_of_isMinOn`, `exists_full_kkt_quasiNewtonDir`.
- Section 3, Lemma 3.4(1)–(2) and Remark 3.4(i):
  `isParetoStationary_iff_quasiNewtonDir_and_val_eq_zero`,
  `not_isParetoStationary_iff_quasiNewtonDir_ne_zero_and_val_neg`,
  `isParetoStationary_iff_quasiNewtonDir_eq_zero`,
  `isParetoStationary_iff_quasiNewtonVal_eq_zero`.
- Section 3, Theorem 3.1(i)–(ii) (Equations (15)–(16)), Remark 3.5, and Lemma 3.6:
  `quasiNewtonVal_le_neg_half_minModulus_mul_norm_sq`,
  `eventually_armijo_le_of_not_isParetoStationary`, `quasiNewtonVal_hessianMatrix_le`,
  `exists_pos_armijo_interval_of_not_isParetoStationary`.

## Formalization Notes

Anchored to `main.tex` (`arXiv:2309.04966v1`):

1. **Condition 3.1 and Remark 3.1(i) (`main.tex` lines 191–195)**: The displayed inequalities write
   `zᵀ B_i(x) z ≥ σ_i` and `zᵀ B_i(x) z ≥ σ` without the quadratic factor `‖z‖²` and without
   explicit positivity `σ_i > 0` (nor symmetry of `B_i(x)`). Evaluating at `z = 0` forces
   `σ_i ≤ 0` (`literalCondition31_nonpos`), so `B_i(x) = 0` with `σ_i = 0` satisfies the literal
   display while `θ(x, ·)` fails to be strongly convex or bounded below and has no minimizer
   (`counterexample_literal_condition31_no_minimizer`). Consistent with Condition 4.1 (`main.tex`
   line 514), Remark 3.1(ii) (`main.tex` line 197), and Equation (15) (`main.tex` line 368),
   `HasPosDefModuli` restores symmetry, `0 < σ i`, and `σ i * ‖z‖ ^ 2 ≤ zᵀ B_i(x) z`.
2. **Minor notation**: In Lemma 3.4(2) (`main.tex` line 290), `β(x) < 0` is a typographical slip
   for `α(x) < 0`; in Lemma 3.6 (`main.tex` line 432), `Ψ(x^k)` is a typographical slip for
   `Φ(x^k)`.
-/

@[expose] public section

namespace Papers.arxiv_2309_04966

open Filter Set Matrix
open scoped Topology InnerProductSpace

/-! ### Positive-Definite Matrix Approximations and Moduli -/

section QuadFormHelpers

private lemma continuous_finset_sup'_aux {X ι : Type*} [TopologicalSpace X] {s : Finset ι}
    (hs : s.Nonempty) {φ : ι → X → ℝ} (hφ : ∀ i ∈ s, Continuous (φ i)) :
    Continuous (fun p : X ↦ s.sup' hs (fun i ↦ φ i p)) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hφ a (Finset.mem_singleton_self a)
  | cons a t hat ht ih =>
    have hmax := (hφ a (Finset.mem_cons_self a t)).sup
      (ih fun i hi ↦ hφ i (Finset.mem_cons_of_mem hi))
    simpa only [Finset.sup'_cons ht] using hmax

private lemma quadForm_continuous_of_continuous {X : Type*} [TopologicalSpace X] {n : ℕ}
    {M : X → Matrix (Fin n) (Fin n) ℝ} {v : X → EuclideanSpace ℝ (Fin n)}
    (hM : Continuous M) (hv : Continuous v) :
    Continuous (fun p : X ↦ (v p).ofLp ⬝ᵥ (M p *ᵥ (v p).ofLp)) := by
  have hcoord : ∀ q : Fin n, Continuous (fun p : X ↦ (v p).ofLp q) :=
    fun q ↦ (EuclideanSpace.proj (𝕜 := ℝ) q).continuous.comp hv
  have hentry : ∀ q r : Fin n, Continuous (fun p : X ↦ M p q r) :=
    fun q r ↦ (continuous_apply r).comp ((continuous_apply q).comp hM)
  have heq : (fun p : X ↦ (v p).ofLp ⬝ᵥ (M p *ᵥ (v p).ofLp)) =
      fun p : X ↦ ∑ q : Fin n, (v p).ofLp q * ∑ r : Fin n, M p q r * (v p).ofLp r := by
    ext p; simp [dotProduct, mulVec]
  rw [heq]
  exact continuous_finsetSum _ fun q _ ↦
    (hcoord q).mul (continuous_finsetSum _ fun r _ ↦ (hentry q r).mul (hcoord r))

private lemma quadForm_smul {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (c : ℝ) (z : EuclideanSpace ℝ (Fin n)) :
    (c • z).ofLp ⬝ᵥ (M *ᵥ (c • z).ofLp) = c ^ 2 * (z.ofLp ⬝ᵥ (M *ᵥ z.ofLp)) := by
  change (c • z.ofLp) ⬝ᵥ (M *ᵥ (c • z.ofLp)) = _
  rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  ring

private lemma quadForm_comm_of_isSymm {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsSymm) (u v : EuclideanSpace ℝ (Fin n)) :
    u.ofLp ⬝ᵥ (M *ᵥ v.ofLp) = v.ofLp ⬝ᵥ (M *ᵥ u.ofLp) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hM.eq, dotProduct_comm]

private lemma inner_toLp_mulVec {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (u v : EuclideanSpace ℝ (Fin n)) :
    ⟪u, WithLp.toLp 2 (M *ᵥ v.ofLp)⟫_ℝ = u.ofLp ⬝ᵥ (M *ᵥ v.ofLp) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct_comm]

private lemma posDef_iff_isSymm_and_exists_pos_lower_bound {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} :
    M.PosDef ↔
      M.IsSymm ∧ ∃ σ > 0, ∀ z : EuclideanSpace ℝ (Fin n),
        σ * ‖z‖ ^ 2 ≤ z.ofLp ⬝ᵥ (M *ᵥ z.ofLp) := by
  constructor
  · intro hM
    refine ⟨isHermitian_iff_isSymm.mp hM.isHermitian, ?_⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · refine ⟨1, zero_lt_one, fun z ↦ ?_⟩
      have hz : z = 0 := Subsingleton.elim z 0
      subst hz; simp
    · let S : Set (EuclideanSpace ℝ (Fin n)) := Metric.sphere 0 1
      let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ 1
      have hq_cont : Continuous (fun z : EuclideanSpace ℝ (Fin n) ↦ z.ofLp ⬝ᵥ (M *ᵥ z.ofLp)) :=
        quadForm_continuous_of_continuous continuous_const continuous_id
      obtain ⟨z₀, hz₀_mem, hz₀_min⟩ :=
        (isCompact_sphere (0 : EuclideanSpace ℝ (Fin n)) 1).exists_isMinOn
          ⟨e₀, by simp [e₀]⟩ hq_cont.continuousOn
      have hz₀_norm : ‖z₀‖ = 1 := by simpa [S] using hz₀_mem
      have hz₀_ne : z₀.ofLp ≠ 0 := fun h0 ↦ by
        have : z₀ = 0 := by ext i; exact congrFun h0 i
        simp [this] at hz₀_norm
      refine ⟨z₀.ofLp ⬝ᵥ (M *ᵥ z₀.ofLp), by simpa using hM.dotProduct_mulVec_pos hz₀_ne, fun z ↦ ?_⟩
      by_cases hz : z = 0
      · subst hz; simp
      · have hnz : 0 < ‖z‖ := norm_pos_iff.mpr hz
        have hu_mem : ‖z‖⁻¹ • z ∈ S := by simp [S, norm_smul, inv_mul_cancel₀ hnz.ne']
        have hle : z₀.ofLp ⬝ᵥ (M *ᵥ z₀.ofLp) ≤
            (‖z‖⁻¹ • z).ofLp ⬝ᵥ (M *ᵥ (‖z‖⁻¹ • z).ofLp) := hz₀_min hu_mem
        rw [quadForm_smul] at hle
        have hmul := mul_le_mul_of_nonneg_right hle (sq_nonneg ‖z‖)
        have hcancel : (‖z‖⁻¹) ^ 2 * (z.ofLp ⬝ᵥ (M *ᵥ z.ofLp)) * ‖z‖ ^ 2 =
            z.ofLp ⬝ᵥ (M *ᵥ z.ofLp) := by field_simp [hnz.ne']
        rwa [hcancel] at hmul
  · rintro ⟨hsymm, σ, hσ_pos, hge⟩
    refine PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr hsymm) fun v hv ↦ ?_
    let z : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 v
    have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr fun h0 ↦ hv (congrArg WithLp.ofLp h0)
    have hpos : 0 < σ * ‖z‖ ^ 2 := by positivity
    simpa [z] using hpos.trans_le (hge z)

end QuadFormHelpers

section PosDefModuli

variable {m n : ℕ}

/-- Pointwise symmetric positive-definite lower-modulus condition for a family of `n × n` matrices
`B i x` with explicit positive moduli `σ i > 0`: each `B i x` is symmetric and satisfies
`σ i * ‖z‖ ^ 2 ≤ zᵀ B_i(x) z` for every `z ∈ ℝⁿ`. -/
def HasPosDefModuli (B : Fin m → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (σ : Fin m → ℝ) : Prop :=
  ∀ i : Fin m, (B i x).IsSymm ∧ 0 < σ i ∧
    ∀ z : EuclideanSpace ℝ (Fin n), σ i * ‖z‖ ^ 2 ≤ z.ofLp ⬝ᵥ (B i x *ᵥ z.ofLp)

/-- Definitional unfolding of `HasPosDefModuli`. -/
theorem hasPosDefModuli_def (B : Fin m → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (σ : Fin m → ℝ) :
    HasPosDefModuli B x σ =
      (∀ i : Fin m, (B i x).IsSymm ∧ 0 < σ i ∧
        ∀ z : EuclideanSpace ℝ (Fin n), σ i * ‖z‖ ^ 2 ≤ z.ofLp ⬝ᵥ (B i x *ᵥ z.ofLp)) := rfl

@[simp, grind =]
theorem hasPosDefModuli_iff {B : Fin m → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {σ : Fin m → ℝ} :
    HasPosDefModuli B x σ ↔
      ∀ i : Fin m, (B i x).IsSymm ∧ 0 < σ i ∧
        ∀ z : EuclideanSpace ℝ (Fin n), σ i * ‖z‖ ^ 2 ≤ z.ofLp ⬝ᵥ (B i x *ᵥ z.ofLp) := Iff.rfl

/-- Symmetry of each `B i x` extracted from `HasPosDefModuli B x σ`. -/
theorem HasPosDefModuli.isSymm {B : Fin m → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {σ : Fin m → ℝ} (hB : HasPosDefModuli B x σ) (i : Fin m) :
    (B i x).IsSymm := (hB i).1

/-- Positivity of each modulus `σ i` extracted from `HasPosDefModuli B x σ`. -/
theorem HasPosDefModuli.modulus_pos
    {B : Fin m → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {σ : Fin m → ℝ} (hB : HasPosDefModuli B x σ) (i : Fin m) :
    0 < σ i := (hB i).2.1

/-- Quadratic lower bound `σ i * ‖z‖ ^ 2 ≤ zᵀ B_i(x) z` extracted from `HasPosDefModuli B x σ`. -/
theorem HasPosDefModuli.mul_norm_sq_le
    {B : Fin m → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {σ : Fin m → ℝ} (hB : HasPosDefModuli B x σ)
    (i : Fin m) (z : EuclideanSpace ℝ (Fin n)) :
    σ i * ‖z‖ ^ 2 ≤ z.ofLp ⬝ᵥ (B i x *ᵥ z.ofLp) := (hB i).2.2 z

/-- Every matrix family satisfying `HasPosDefModuli B x σ` consists of positive-definite matrices at
`x`. -/
theorem HasPosDefModuli.posDef {B : Fin m → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {σ : Fin m → ℝ} (hB : HasPosDefModuli B x σ) (i : Fin m) :
    (B i x).PosDef :=
  posDef_iff_isSymm_and_exists_pos_lower_bound.mpr
    ⟨hB.isSymm i, σ i, hB.modulus_pos i, hB.mul_norm_sq_le i⟩

/-- Existential positive-definite matrix approximation condition at `x`: there exist positive
moduli `σ : Fin m → ℝ` satisfying `HasPosDefModuli B x σ`. -/
def IsUniformlyPosDefApprox (B : Fin m → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∃ σ : Fin m → ℝ, HasPosDefModuli B x σ

/-- Definitional unfolding of `IsUniformlyPosDefApprox`. -/
theorem isUniformlyPosDefApprox_def
    (B : Fin m → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    IsUniformlyPosDefApprox B x = ∃ σ : Fin m → ℝ, HasPosDefModuli B x σ := rfl

@[simp, grind =]
theorem isUniformlyPosDefApprox_iff
    {B : Fin m → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {x : EuclideanSpace ℝ (Fin n)} :
    IsUniformlyPosDefApprox B x ↔ ∃ σ : Fin m → ℝ, HasPosDefModuli B x σ := Iff.rfl

/-- On finite-dimensional `EuclideanSpace ℝ (Fin n)`, `IsUniformlyPosDefApprox B x` holds if and
only if every matrix `B i x` is symmetric positive definite (`(B i x).PosDef`). -/
theorem isUniformlyPosDefApprox_iff_forall_posDef
    {B : Fin m → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {x : EuclideanSpace ℝ (Fin n)} :
    IsUniformlyPosDefApprox B x ↔ ∀ i : Fin m, (B i x).PosDef := by
  refine ⟨fun ⟨σ, hσ⟩ i ↦ hσ.posDef i, fun hpd ↦ ?_⟩
  have hex : ∀ i : Fin m, ∃ σ_i > 0,
      ∀ z : EuclideanSpace ℝ (Fin n), σ_i * ‖z‖ ^ 2 ≤ z.ofLp ⬝ᵥ (B i x *ᵥ z.ofLp) :=
    fun i ↦ (posDef_iff_isSymm_and_exists_pos_lower_bound.mp (hpd i)).2
  choose σ hσ_pos hσ_le using hex
  exact ⟨σ, fun i ↦ ⟨(posDef_iff_isSymm_and_exists_pos_lower_bound.mp (hpd i)).1,
    hσ_pos i, hσ_le i⟩⟩

/-- Componentwise positive definiteness extracted from `IsUniformlyPosDefApprox B x`. -/
theorem IsUniformlyPosDefApprox.posDef
    {B : Fin m → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hB : IsUniformlyPosDefApprox B x) (i : Fin m) :
    (B i x).PosDef :=
  isUniformlyPosDefApprox_iff_forall_posDef.mp hB i

/-- Componentwise positive semidefiniteness extracted from `IsUniformlyPosDefApprox B x`. -/
theorem IsUniformlyPosDefApprox.posSemidef
    {B : Fin m → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hB : IsUniformlyPosDefApprox B x) (i : Fin m) :
    (B i x).PosSemidef :=
  (hB.posDef i).posSemidef

/-- Componentwise symmetry extracted from `IsUniformlyPosDefApprox B x`. -/
theorem IsUniformlyPosDefApprox.isSymm
    {B : Fin m → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hB : IsUniformlyPosDefApprox B x) (i : Fin m) :
    (B i x).IsSymm :=
  isHermitian_iff_isSymm.mp (hB.posDef i).isHermitian

/-- If `g i` is `C²` and `η i`-strongly convex (`0 < η i`) for every `i`, then the exact Euclidean
Hessians `hessianMatrix (g i)` satisfy `HasPosDefModuli` with moduli `η` at every point `x`. -/
theorem hasPosDefModuli_hessianMatrix {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {η : Fin m → ℝ}
    (hg_c2 : ∀ i : Fin m, ContDiff ℝ 2 (g i)) (hη : ∀ i : Fin m, 0 < η i)
    (hg_sc : ∀ i : Fin m, StrongConvexOn Set.univ (η i) (g i))
    (x : EuclideanSpace ℝ (Fin n)) :
    HasPosDefModuli (fun i ↦ hessianMatrix (g i)) x η :=
  fun i ↦ ⟨isSymm_hessianMatrix (hg_c2 i) x, hη i,
    (strongConvexOn_univ_iff_hessianMatrix_ge (hg_c2 i)).mp (hg_sc i) x⟩

/-- Existential form of the Hessian positive-definite approximation property for `C²` strongly
convex smooth components `g i`. -/
theorem isUniformlyPosDefApprox_hessianMatrix
    {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {η : Fin m → ℝ}
    (hg_c2 : ∀ i : Fin m, ContDiff ℝ 2 (g i)) (hη : ∀ i : Fin m, 0 < η i)
    (hg_sc : ∀ i : Fin m, StrongConvexOn Set.univ (η i) (g i))
    (x : EuclideanSpace ℝ (Fin n)) :
    IsUniformlyPosDefApprox (fun i ↦ hessianMatrix (g i)) x :=
  ⟨η, hasPosDefModuli_hessianMatrix hg_c2 hη hg_sc x⟩

/-- Any constant `σ_i` satisfying the unhomogenized inequality `∀ z, σ_i ≤ zᵀ B_i(x) z` is forced
to be nonpositive by evaluation at `z = 0`. -/
theorem literalCondition31_nonpos
    {B : Fin m → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {i : Fin m} {σ_i : ℝ}
    (h : ∀ z : EuclideanSpace ℝ (Fin n), σ_i ≤ z.ofLp ⬝ᵥ (B i x *ᵥ z.ofLp)) :
    σ_i ≤ 0 := by
  simpa using h 0

end PosDefModuli

section MinModulus

variable {m n : ℕ} [NeZero m]

/-- Uniform minimum modulus `min_{i} σ_i` across the `m` objective components (`m ≥ 1`). -/
noncomputable def minModulus (σ : Fin m → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty σ

/-- Definitional unfolding of `minModulus`. -/
theorem minModulus_def (σ : Fin m → ℝ) :
    minModulus σ = Finset.univ.inf' Finset.univ_nonempty σ := rfl

/-- `minModulus σ` bounds every component modulus `σ i` from below. -/
theorem minModulus_le (σ : Fin m → ℝ) (i : Fin m) :
    minModulus σ ≤ σ i :=
  Finset.inf'_le σ (Finset.mem_univ i)

/-- If every component modulus `σ i` is strictly positive, then `minModulus σ > 0`. -/
theorem minModulus_pos {σ : Fin m → ℝ} (hσ : ∀ i : Fin m, 0 < σ i) :
    0 < minModulus σ := by
  simp [minModulus_def, hσ]

/-- Uniform quadratic lower bound across all `i : Fin m` with modulus `minModulus σ`. -/
theorem minModulus_mul_norm_sq_le
    {B : Fin m → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {σ : Fin m → ℝ}
    (hB : HasPosDefModuli B x σ) (i : Fin m) (z : EuclideanSpace ℝ (Fin n)) :
    minModulus σ * ‖z‖ ^ 2 ≤ z.ofLp ⬝ᵥ (B i x *ᵥ z.ofLp) :=
  (mul_le_mul_of_nonneg_right (minModulus_le σ i) (sq_nonneg ‖z‖)).trans (hB.mul_norm_sq_le i z)

end MinModulus

/-! ### Quasi-Newton Subproblem Objective, Direction, and Value -/

section SubproblemComp

variable {m n : ℕ}

/-- The `i`-th composite quadratic-plus-nonsmooth subproblem model
`θ_i(x, d) = ⟪∇g_i(x), d⟫ + (1/2) dᵀ B_i(x) d + h_i(x + d) - h_i(x)`. -/
noncomputable def subproblemComp (g h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (B : Fin m → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (i : Fin m) (x d : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ⟪gradient (g i) x, d⟫_ℝ + (1 / 2 : ℝ) * (d.ofLp ⬝ᵥ (B i x *ᵥ d.ofLp)) + h i (x + d) - h i x

/-- Function-level unfolding of `subproblemComp`. -/
theorem subproblemComp_def (g h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (B : Fin m → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (i : Fin m) (x : EuclideanSpace ℝ (Fin n)) :
    subproblemComp g h B i x =
      fun d ↦ ⟪gradient (g i) x, d⟫_ℝ + (1 / 2 : ℝ) * (d.ofLp ⬝ᵥ (B i x *ᵥ d.ofLp)) +
        h i (x + d) - h i x := rfl

@[simp, grind =]
theorem subproblemComp_apply (g h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (B : Fin m → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (i : Fin m) (x d : EuclideanSpace ℝ (Fin n)) :
    subproblemComp g h B i x d =
      ⟪gradient (g i) x, d⟫_ℝ + (1 / 2 : ℝ) * (d.ofLp ⬝ᵥ (B i x *ᵥ d.ofLp)) +
        h i (x + d) - h i x := rfl

/-- At `d = 0`, each component subproblem model vanishes. -/
theorem subproblemComp_zero (g h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (B : Fin m → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (i : Fin m) (x : EuclideanSpace ℝ (Fin n)) :
    subproblemComp g h B i x 0 = 0 := by simp

/-- For any fixed `x`, if `h i` is convex on `ℝⁿ`, then `d ↦ subproblemComp g h B i x d` is
continuous on `ℝⁿ`. -/
theorem continuous_subproblemComp {g h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {B : Fin m → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {i : Fin m} (hh : ConvexOn ℝ Set.univ (h i)) (x : EuclideanSpace ℝ (Fin n)) :
    Continuous (subproblemComp g h B i x) := by
  have hh_cont : Continuous (h i) := continuousOn_univ.mp (hh.continuousOn isOpen_univ)
  have hlin : Continuous (fun d : EuclideanSpace ℝ (Fin n) ↦ ⟪gradient (g i) x, d⟫_ℝ) :=
    continuous_const.inner continuous_id
  have hquad : Continuous (fun d : EuclideanSpace ℝ (Fin n) ↦
      (1 / 2 : ℝ) * (d.ofLp ⬝ᵥ (B i x *ᵥ d.ofLp))) :=
    continuous_const.mul (quadForm_continuous_of_continuous continuous_const continuous_id)
  rw [subproblemComp_def]
  exact ((hlin.add hquad).add (hh_cont.comp (continuous_const.add continuous_id))).sub
    continuous_const

private lemma quadForm_convex_comb {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm)
    (u v : EuclideanSpace ℝ (Fin n)) {a b : ℝ} (hab : a + b = 1) :
    (1 / 2 : ℝ) * ((a • u + b • v).ofLp ⬝ᵥ (M *ᵥ (a • u + b • v).ofLp)) +
      a * b * ((1 / 2 : ℝ) * ((u - v).ofLp ⬝ᵥ (M *ᵥ (u - v).ofLp))) =
      a * ((1 / 2 : ℝ) * (u.ofLp ⬝ᵥ (M *ᵥ u.ofLp))) +
        b * ((1 / 2 : ℝ) * (v.ofLp ⬝ᵥ (M *ᵥ v.ofLp))) := by
  have hsymm : v.ofLp ⬝ᵥ (M *ᵥ u.ofLp) = u.ofLp ⬝ᵥ (M *ᵥ v.ofLp) :=
    quadForm_comm_of_isSymm hM v u
  have hexp1 : (a • u + b • v).ofLp ⬝ᵥ (M *ᵥ (a • u + b • v).ofLp) =
      a ^ 2 * (u.ofLp ⬝ᵥ (M *ᵥ u.ofLp)) + 2 * a * b * (u.ofLp ⬝ᵥ (M *ᵥ v.ofLp)) +
        b ^ 2 * (v.ofLp ⬝ᵥ (M *ᵥ v.ofLp)) := by
    change (a • u.ofLp + b • v.ofLp) ⬝ᵥ (M *ᵥ (a • u.ofLp + b • v.ofLp)) = _
    simp only [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, hsymm]
    ring
  have hexp2 : (u - v).ofLp ⬝ᵥ (M *ᵥ (u - v).ofLp) =
      u.ofLp ⬝ᵥ (M *ᵥ u.ofLp) - 2 * (u.ofLp ⬝ᵥ (M *ᵥ v.ofLp)) + v.ofLp ⬝ᵥ (M *ᵥ v.ofLp) := by
    change (u.ofLp - v.ofLp) ⬝ᵥ (M *ᵥ (u.ofLp - v.ofLp)) = _
    simp only [mulVec_sub, sub_dotProduct, dotProduct_sub, hsymm]
    ring
  rw [hexp1, hexp2]
  have ha : a = 1 - b := eq_sub_of_add_eq hab
  subst ha; ring

private lemma strongConvexOn_half_quadForm {M : Matrix (Fin n) (Fin n) ℝ} {μ : ℝ} (hM : M.IsSymm)
    (hge : ∀ z : EuclideanSpace ℝ (Fin n), μ * ‖z‖ ^ 2 ≤ z.ofLp ⬝ᵥ (M *ᵥ z.ofLp)) :
    StrongConvexOn Set.univ μ
      (fun d : EuclideanSpace ℝ (Fin n) ↦ (1 / 2 : ℝ) * (d.ofLp ⬝ᵥ (M *ᵥ d.ofLp))) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  dsimp only
  have hquad := quadForm_convex_comb hM u v hab
  have hlow : μ / 2 * ‖u - v‖ ^ 2 ≤ (1 / 2 : ℝ) * ((u - v).ofLp ⬝ᵥ (M *ᵥ (u - v).ofLp)) := by
    linarith [hge (u - v)]
  have hmul := mul_le_mul_of_nonneg_left hlow (mul_nonneg ha hb)
  simp only [smul_eq_mul]
  linarith

private lemma strongConvexOn_add_convexOn {s : Set (EuclideanSpace ℝ (Fin n))} {η : ℝ}
    {f₁ f₂ : EuclideanSpace ℝ (Fin n) → ℝ} (hf₁ : StrongConvexOn s η f₁)
    (hf₂ : ConvexOn ℝ s f₂) :
    StrongConvexOn s η (fun x ↦ f₁ x + f₂ x) := by
  rw [← Pi.add_def]
  simpa only [StrongConvexOn, add_zero] using UniformConvexOn.add hf₁ hf₂.uniformConvexOn_zero

private lemma convexOn_linear_plus_shift (w x : EuclideanSpace ℝ (Fin n))
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ConvexOn ℝ Set.univ f) :
    ConvexOn ℝ Set.univ (fun d : EuclideanSpace ℝ (Fin n) ↦ ⟪w, d⟫_ℝ + f (x + d) - f x) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  dsimp only
  have hpt : x + (a • u + b • v) = a • (x + u) + b • (x + v) := by
    calc x + (a • u + b • v)
        = (a + b) • x + (a • u + b • v) := by rw [hab, one_smul]
      _ = (a • x + a • u) + (b • x + b • v) := by rw [add_smul]; abel
      _ = a • (x + u) + b • (x + v) := by rw [← smul_add, ← smul_add]
  have hconv := hf.2 (mem_univ (x + u)) (mem_univ (x + v)) ha hb hab
  rw [← hpt, smul_eq_mul, smul_eq_mul] at hconv
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  simp only [smul_eq_mul]
  have hconst : f x = (a + b) * f x := by rw [hab, one_mul]
  linarith

/-- If `(B i x).PosSemidef` and `h i` is convex on `ℝⁿ`, then `subproblemComp g h B i x` is convex
on `ℝⁿ`. -/
theorem convexOn_subproblemComp_of_posSemidef {g h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {B : Fin m → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {i : Fin m} {x : EuclideanSpace ℝ (Fin n)}
    (hB : (B i x).PosSemidef) (hh : ConvexOn ℝ Set.univ (h i)) :
    ConvexOn ℝ Set.univ (subproblemComp g h B i x) := by
  have hsc0 := strongConvexOn_half_quadForm (μ := 0) (isHermitian_iff_isSymm.mp hB.isHermitian)
    fun z ↦ by simpa using hB.dotProduct_mulVec_nonneg z.ofLp
  have hsc := strongConvexOn_add_convexOn hsc0 (convexOn_linear_plus_shift (gradient (g i) x) x hh)
  have heq : (fun d : EuclideanSpace ℝ (Fin n) ↦
      (1 / 2 : ℝ) * (d.ofLp ⬝ᵥ (B i x *ᵥ d.ofLp)) +
        (⟪gradient (g i) x, d⟫_ℝ + h i (x + d) - h i x)) = subproblemComp g h B i x := by
    ext d; simp only [subproblemComp_apply]; ring
  rw [heq] at hsc
  exact strongConvexOn_zero.mp hsc

/-- Under `HasPosDefModuli B x σ` and convexity of `h i`, the component model
`subproblemComp g h B i x` is `σ i`-strongly convex in `d` on `ℝⁿ`. -/
theorem strongConvexOn_subproblemComp {g h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {B : Fin m → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {σ : Fin m → ℝ} {i : Fin m}
    (hh : ConvexOn ℝ Set.univ (h i)) (hB : HasPosDefModuli B x σ) :
    StrongConvexOn Set.univ (σ i) (subproblemComp g h B i x) := by
  have hsc := strongConvexOn_add_convexOn
    (strongConvexOn_half_quadForm (hB.isSymm i) (hB.mul_norm_sq_le i))
    (convexOn_linear_plus_shift (gradient (g i) x) x hh)
  have heq : (fun d : EuclideanSpace ℝ (Fin n) ↦
      (1 / 2 : ℝ) * (d.ofLp ⬝ᵥ (B i x *ᵥ d.ofLp)) +
        (⟪gradient (g i) x, d⟫_ℝ + h i (x + d) - h i x)) = subproblemComp g h B i x := by
    ext d; simp only [subproblemComp_apply]; ring
  rwa [heq] at hsc

/-- Exact Newton specialization of `subproblemComp` when `B i = hessianMatrix (g i)`. -/
theorem subproblemComp_hessianMatrix (g h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (i : Fin m) (x d : EuclideanSpace ℝ (Fin n)) :
    subproblemComp g h (fun j ↦ hessianMatrix (g j)) i x d =
      ⟪gradient (g i) x, d⟫_ℝ + (1 / 2 : ℝ) * ⟪d, fderiv ℝ (gradient (g i)) x d⟫_ℝ +
        h i (x + d) - h i x := by
  rw [subproblemComp_apply, dotProduct_hessianMatrix_mulVec]

end SubproblemComp

section SubproblemObj

variable {m n : ℕ} [NeZero m]

/-- The composite max-subproblem objective `θ(x, d) = max_{i} θ_i(x, d)` (`m ≥ 1`). -/
noncomputable def subproblemObj (g h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (B : Fin m → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (x d : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i ↦ subproblemComp g h B i x d)

/-- Definitional unfolding of `subproblemObj`. -/
theorem subproblemObj_def (g h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (B : Fin m → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (x d : EuclideanSpace ℝ (Fin n)) :
    subproblemObj g h B x d =
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ subproblemComp g h B i x d) := rfl

/-- At `d = 0`, the max-subproblem objective vanishes: `subproblemObj g h B x 0 = 0`. -/
@[simp]
theorem subproblemObj_zero (g h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (B : Fin m → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    subproblemObj g h B x 0 = 0 := by simp [subproblemObj_def]

/-- Every component model is bounded above by `subproblemObj g h B x d`. -/
theorem le_subproblemObj (g h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (B : Fin m → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (i : Fin m) (x d : EuclideanSpace ℝ (Fin n)) :
    subproblemComp g h B i x d ≤ subproblemObj g h B x d :=
  Finset.le_sup' (fun j ↦ subproblemComp g h B j x d) (Finset.mem_univ i)

/-- Upper-bound characterization for `subproblemObj`. -/
theorem subproblemObj_le_iff {g h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {B : Fin m → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {x d : EuclideanSpace ℝ (Fin n)} {c : ℝ} :
    subproblemObj g h B x d ≤ c ↔ ∀ i : Fin m, subproblemComp g h B i x d ≤ c := by
  simp [subproblemObj_def]

/-- For any fixed `x`, if every `h i` is convex on `ℝⁿ`, then `d ↦ subproblemObj g h B x d` is
continuous on `ℝⁿ`. -/
theorem continuous_subproblemObj {g h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {B : Fin m → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    (hh : ∀ i : Fin m, ConvexOn ℝ Set.univ (h i)) (x : EuclideanSpace ℝ (Fin n)) :
    Continuous (subproblemObj g h B x) :=
  continuous_finset_sup'_aux Finset.univ_nonempty fun i _ ↦ continuous_subproblemComp (hh i) x

/-- Under `HasPosDefModuli B x σ` and convexity of every `h i`, the max-subproblem objective
`subproblemObj g h B x` is `minModulus σ`-strongly convex in `d` on `ℝⁿ`. -/
theorem strongConvexOn_subproblemObj {g h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {B : Fin m → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {σ : Fin m → ℝ}
    (hh : ∀ i : Fin m, ConvexOn ℝ Set.univ (h i)) (hB : HasPosDefModuli B x σ) :
    StrongConvexOn Set.univ (minModulus σ) (subproblemObj g h B x) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  dsimp only
  simp only [smul_eq_mul]
  rw [subproblemObj_le_iff]
  intro i
  have hsc_i := (strongConvexOn_subproblemComp (g := g) (hh i) hB).mono (minModulus_le σ i)
  have hineq := hsc_i.2 (mem_univ u) (mem_univ v) ha hb hab
  dsimp only at hineq
  simp only [smul_eq_mul] at hineq
  have hle_u := mul_le_mul_of_nonneg_left (le_subproblemObj g h B i x u) ha
  have hle_v := mul_le_mul_of_nonneg_left (le_subproblemObj g h B i x v) hb
  linarith

/-- Under `IsUniformlyPosDefApprox B x` and convexity of every `h i`, the subproblem
`min_{d ∈ ℝⁿ} subproblemObj g h B x d` admits a unique global minimizer. -/
theorem existsUnique_isMinOn_subproblemObj {g h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {B : Fin m → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {x : EuclideanSpace ℝ (Fin n)}
    (hh : ∀ i : Fin m, ConvexOn ℝ Set.univ (h i)) (hB : IsUniformlyPosDefApprox B x) :
    ∃! dStar : EuclideanSpace ℝ (Fin n), IsMinOn (subproblemObj g h B x) Set.univ dStar := by
  obtain ⟨σ, hσ⟩ := hB
  exact PaperLib.Optimization.FirstOrder.existsUnique_isMinOn_of_strongConvexOn
    (minModulus_pos hσ.modulus_pos) (strongConvexOn_subproblemObj hh hσ)

/-- The quasi-Newton search direction `d(x) = argmin_{d ∈ ℝⁿ} θ(x, d)`, returning `0` if no global
minimizer exists. -/
noncomputable def quasiNewtonDir (g h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (B : Fin m → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  @dite _ (∃ dStar : EuclideanSpace ℝ (Fin n), IsMinOn (subproblemObj g h B x) Set.univ dStar)
    (Classical.dec _) (fun hEx ↦ hEx.choose) (fun _ ↦ 0)

/-- Definitional unfolding of `quasiNewtonDir`. -/
theorem quasiNewtonDir_def (g h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (B : Fin m → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    quasiNewtonDir g h B x =
      @dite _ (∃ dStar : EuclideanSpace ℝ (Fin n), IsMinOn (subproblemObj g h B x) Set.univ dStar)
        (Classical.dec _) (fun hEx ↦ hEx.choose) (fun _ ↦ 0) := rfl

/-- The optimal subproblem value `α(x) = θ(x, d(x))`. -/
noncomputable def quasiNewtonVal (g h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (B : Fin m → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  subproblemObj g h B x (quasiNewtonDir g h B x)

/-- Definitional unfolding of `quasiNewtonVal`. -/
theorem quasiNewtonVal_def (g h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (B : Fin m → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    quasiNewtonVal g h B x = subproblemObj g h B x (quasiNewtonDir g h B x) := rfl

/-- Under `IsUniformlyPosDefApprox B x` and convexity of every `h i`, `quasiNewtonDir g h B x` is a
global minimizer of `subproblemObj g h B x` on `ℝⁿ`. -/
theorem isMinOn_quasiNewtonDir {g h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {B : Fin m → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {x : EuclideanSpace ℝ (Fin n)}
    (hh : ∀ i : Fin m, ConvexOn ℝ Set.univ (h i)) (hB : IsUniformlyPosDefApprox B x) :
    IsMinOn (subproblemObj g h B x) Set.univ (quasiNewtonDir g h B x) := by
  have hex : ∃ dStar, IsMinOn (subproblemObj g h B x) Set.univ dStar :=
    (existsUnique_isMinOn_subproblemObj hh hB).exists
  rw [quasiNewtonDir_def]
  split_ifs
  exact hex.choose_spec

/-- Evaluation of `subproblemObj` at `quasiNewtonDir` equals `quasiNewtonVal`. -/
@[simp]
theorem subproblemObj_quasiNewtonDir (g h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (B : Fin m → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    subproblemObj g h B x (quasiNewtonDir g h B x) = quasiNewtonVal g h B x := rfl

/-- Under `IsUniformlyPosDefApprox B x` and convexity of every `h i`, `quasiNewtonVal g h B x`
bounds `subproblemObj g h B x d` from below for all `d ∈ ℝⁿ`. -/
theorem quasiNewtonVal_le_subproblemObj {g h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {B : Fin m → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {x : EuclideanSpace ℝ (Fin n)}
    (hh : ∀ i : Fin m, ConvexOn ℝ Set.univ (h i)) (hB : IsUniformlyPosDefApprox B x)
    (d : EuclideanSpace ℝ (Fin n)) :
    quasiNewtonVal g h B x ≤ subproblemObj g h B x d :=
  isMinOn_quasiNewtonDir hh hB (mem_univ d)

/-- Every component model evaluated at `quasiNewtonDir g h B x` is bounded above by
`quasiNewtonVal g h B x`. -/
theorem subproblemComp_quasiNewtonDir_le (g h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (B : Fin m → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (i : Fin m) (x : EuclideanSpace ℝ (Fin n)) :
    subproblemComp g h B i x (quasiNewtonDir g h B x) ≤ quasiNewtonVal g h B x :=
  le_subproblemObj g h B i x (quasiNewtonDir g h B x)

/-- Unique minimizer characterization of `quasiNewtonDir g h B x`. -/
theorem quasiNewtonDir_eq_iff_isMinOn {g h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {B : Fin m → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {x dStar : EuclideanSpace ℝ (Fin n)}
    (hh : ∀ i : Fin m, ConvexOn ℝ Set.univ (h i)) (hB : IsUniformlyPosDefApprox B x) :
    quasiNewtonDir g h B x = dStar ↔ IsMinOn (subproblemObj g h B x) Set.univ dStar := by
  obtain ⟨u, _, hu_uniq⟩ := existsUnique_isMinOn_subproblemObj (g := g) hh hB
  have hq : quasiNewtonDir g h B x = u := hu_uniq _ (isMinOn_quasiNewtonDir hh hB)
  exact ⟨fun h ↦ h ▸ isMinOn_quasiNewtonDir hh hB, fun hd ↦ hq.trans (hu_uniq dStar hd).symm⟩

/-- Infimum representation `quasiNewtonVal g h B x = ⨅ d, subproblemObj g h B x d`. -/
theorem quasiNewtonVal_eq_ciInf {g h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {B : Fin m → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {x : EuclideanSpace ℝ (Fin n)}
    (hh : ∀ i : Fin m, ConvexOn ℝ Set.univ (h i)) (hB : IsUniformlyPosDefApprox B x) :
    quasiNewtonVal g h B x = ⨅ d : EuclideanSpace ℝ (Fin n), subproblemObj g h B x d := by
  have hbdd : BddBelow (Set.range (subproblemObj g h B x)) :=
    ⟨quasiNewtonVal g h B x, by rintro _ ⟨d, rfl⟩; exact quasiNewtonVal_le_subproblemObj hh hB d⟩
  refine le_antisymm (le_ciInf fun d ↦ quasiNewtonVal_le_subproblemObj hh hB d) ?_
  simpa only [subproblemObj_quasiNewtonDir] using ciInf_le hbdd (quasiNewtonDir g h B x)

/-- Since `subproblemObj g h B x 0 = 0`, the optimal subproblem value satisfies `α(x) ≤ 0`. -/
theorem quasiNewtonVal_nonpos {g h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {B : Fin m → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {x : EuclideanSpace ℝ (Fin n)}
    (hh : ∀ i : Fin m, ConvexOn ℝ Set.univ (h i)) (hB : IsUniformlyPosDefApprox B x) :
    quasiNewtonVal g h B x ≤ 0 := by
  simpa using quasiNewtonVal_le_subproblemObj (g := g) hh hB 0

/-- Under `IsUniformlyPosDefApprox B x` and convexity of every `h i`, `d(x) = 0` if and only if
`α(x) = 0`. -/
theorem quasiNewtonDir_eq_zero_iff_quasiNewtonVal_eq_zero
    {g h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {B : Fin m → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {x : EuclideanSpace ℝ (Fin n)}
    (hh : ∀ i : Fin m, ConvexOn ℝ Set.univ (h i)) (hB : IsUniformlyPosDefApprox B x) :
    quasiNewtonDir g h B x = 0 ↔ quasiNewtonVal g h B x = 0 := by
  refine ⟨fun hd0 ↦ by rw [quasiNewtonVal_def, hd0, subproblemObj_zero], fun hα0 ↦ ?_⟩
  rw [quasiNewtonDir_eq_iff_isMinOn hh hB]
  intro d _
  change subproblemObj g h B x 0 ≤ subproblemObj g h B x d
  rw [subproblemObj_zero, ← hα0]
  exact quasiNewtonVal_le_subproblemObj hh hB d

/-- Contrapositive strict-negativity equivalence: `d(x) ≠ 0` if and only if `α(x) < 0`. -/
theorem quasiNewtonDir_ne_zero_iff_quasiNewtonVal_neg
    {g h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {B : Fin m → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {x : EuclideanSpace ℝ (Fin n)}
    (hh : ∀ i : Fin m, ConvexOn ℝ Set.univ (h i)) (hB : IsUniformlyPosDefApprox B x) :
    quasiNewtonDir g h B x ≠ 0 ↔ quasiNewtonVal g h B x < 0 := by
  rw [ne_eq, quasiNewtonDir_eq_zero_iff_quasiNewtonVal_eq_zero hh hB]
  have hle := quasiNewtonVal_nonpos (g := g) hh hB
  exact ⟨fun hne ↦ lt_of_le_of_ne hle hne, fun hlt ↦ hlt.ne⟩

/-- Exact Newton specialization of `subproblemObj` when `B i = hessianMatrix (g i)`. -/
theorem subproblemObj_hessianMatrix (g h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (x d : EuclideanSpace ℝ (Fin n)) :
    subproblemObj g h (fun j ↦ hessianMatrix (g j)) x d =
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦
        ⟪gradient (g i) x, d⟫_ℝ + (1 / 2 : ℝ) * ⟪d, fderiv ℝ (gradient (g i)) x d⟫_ℝ +
          h i (x + d) - h i x) := by
  simp only [subproblemObj_def, subproblemComp_hessianMatrix]

/-- Exact Newton direction characterization when `B i = hessianMatrix (g i)` for `C²` strongly
convex `g i` and convex `h i`. -/
theorem quasiNewtonDir_hessianMatrix {g h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {η : Fin m → ℝ}
    {x dStar : EuclideanSpace ℝ (Fin n)}
    (hg_c2 : ∀ i : Fin m, ContDiff ℝ 2 (g i)) (hη : ∀ i : Fin m, 0 < η i)
    (hg_sc : ∀ i : Fin m, StrongConvexOn Set.univ (η i) (g i))
    (hh : ∀ i : Fin m, ConvexOn ℝ Set.univ (h i)) :
    quasiNewtonDir g h (fun j ↦ hessianMatrix (g j)) x = dStar ↔
      IsMinOn (subproblemObj g h (fun j ↦ hessianMatrix (g j)) x) Set.univ dStar :=
  quasiNewtonDir_eq_iff_isMinOn hh (isUniformlyPosDefApprox_hessianMatrix hg_c2 hη hg_sc x)

end SubproblemObj

section Erratum1Counterexample

/-- Counterexample on `n = 1, m = 1` with `C²` `1`-strongly convex `g`, convex `h = 0`, and
symmetric `B = 0` satisfying the literal unhomogenized inequality `∀ z, 0 ≤ zᵀ B_0(x) z`, for which
`subproblemObj g h B x` is unbounded below and admits no global minimizer on `ℝ¹`. -/
theorem counterexample_literal_condition31_no_minimizer :
    ∃ (g h : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ)
      (B : Fin 1 → EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ)
      (σ : Fin 1 → ℝ) (x : EuclideanSpace ℝ (Fin 1)),
      (∀ i, ContDiff ℝ 2 (g i)) ∧
      (∀ i, StrongConvexOn Set.univ 1 (g i)) ∧
      (∀ i, ConvexOn ℝ Set.univ (h i)) ∧
      (∀ i, (B i x).IsSymm) ∧
      (∀ i (z : EuclideanSpace ℝ (Fin 1)), σ i ≤ z.ofLp ⬝ᵥ (B i x *ᵥ z.ofLp)) ∧
      ¬ ∃ dStar : EuclideanSpace ℝ (Fin 1), IsMinOn (subproblemObj g h B x) Set.univ dStar := by
  let g : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ y ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2
  let h : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ _ ↦ 0
  let B : Fin 1 → EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ := fun _ _ ↦ 0
  let σ : Fin 1 → ℝ := fun _ ↦ 0
  let x : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have hg_c2 : ∀ i, ContDiff ℝ 2 (g i) := fun _ ↦ contDiff_const.mul (contDiff_norm_sq ℝ)
  have hg_sc : ∀ i, StrongConvexOn Set.univ 1 (g i) := fun _ ↦ by
    rw [strongConvexOn_iff_convex]
    simpa [g] using convexOn_const (0 : ℝ) convex_univ
  have hh_cvx : ∀ i, ConvexOn ℝ Set.univ (h i) := fun _ ↦ convexOn_const (0 : ℝ) convex_univ
  have hgrad : gradient (g 0) x = x := by
    simpa [g] using TauCeti.gradient_mul_norm_sq_add (E := EuclideanSpace ℝ (Fin 1)) 1 0 x
  have hobj : ∀ d : EuclideanSpace ℝ (Fin 1), subproblemObj g h B x d = ⟪x, d⟫_ℝ := fun d ↦ by
    have huniv : (Finset.univ : Finset (Fin 1)) = {0} := rfl
    simp only [subproblemObj_def, huniv, Finset.sup'_singleton, subproblemComp_apply, hgrad, B, h,
      zero_mulVec, dotProduct_zero, mul_zero, add_zero, sub_zero]
  refine ⟨g, h, B, σ, x, hg_c2, hg_sc, hh_cvx, fun _ ↦ Matrix.isSymm_zero,
    fun _ _ ↦ by simp [B, σ], ?_⟩
  rintro ⟨dStar, hdStar⟩
  have hle : subproblemObj g h B x dStar ≤ subproblemObj g h B x (dStar - x) :=
    hdStar (mem_univ (dStar - x))
  rw [hobj dStar, hobj (dStar - x), inner_sub_right, real_inner_self_eq_norm_sq] at hle
  have hx_norm : ‖x‖ = 1 := by simp [x]
  rw [hx_norm, one_pow] at hle
  linarith

end Erratum1Counterexample

/-! ### Directional Derivative of the Subproblem Objective at Zero -/

section SubproblemDirectionalDeriv

private lemma div_pos_finset_sup' {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    (f : ι → ℝ) {α : ℝ} (hα : 0 < α) :
    s.sup' hs f / α = s.sup' hs (fun i ↦ f i / α) := by
  refine le_antisymm ?_ ?_
  · rw [div_le_iff₀ hα, Finset.sup'_le_iff]
    intro i hi
    exact (div_le_iff₀ hα).mp (Finset.le_sup' (fun j ↦ f j / α) hi)
  · rw [Finset.sup'_le_iff]
    exact fun i hi ↦ div_le_div_of_nonneg_right (Finset.le_sup' f hi) hα.le

private lemma tendsto_finset_sup' {α ι : Type*} {l : Filter α} {s : Finset ι} (hs : s.Nonempty)
    {φ : α → ι → ℝ} {L : ι → ℝ} (h : ∀ i ∈ s, Tendsto (fun t ↦ φ t i) l (𝓝 (L i))) :
    Tendsto (fun t ↦ s.sup' hs (φ t)) l (𝓝 (s.sup' hs L)) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using h a (Finset.mem_singleton_self a)
  | cons a t hat ht ih =>
    have hsup := (h a (Finset.mem_cons_self a t)).max
      (ih fun i hi ↦ h i (Finset.mem_cons_of_mem hi))
    have heq : (fun u ↦ (Finset.cons a t hat).sup' (Finset.cons_nonempty _) (φ u)) =
        fun u ↦ max (φ u a) (t.sup' ht (φ u)) := by
      ext u; exact Finset.sup'_cons ht (fun i ↦ φ u i)
    rw [heq, Finset.sup'_cons ht L]
    exact hsup

variable {m n : ℕ} [NeZero m]

/-- Right directional derivative of `d ↦ subproblemObj g h B x d` at `0` in any direction `d`
equals `max_{i} directionalDeriv (cmopComp g h i) x d`. -/
theorem hasDirectionalDerivAt_subproblemObj_zero
    {g h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    (B : Fin m → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (d : EuclideanSpace ℝ (Fin n))
    (hg : ∀ i : Fin m, DifferentiableAt ℝ (g i) x)
    (hh : ∀ i : Fin m, ConvexOn ℝ Set.univ (h i)) :
    HasDirectionalDerivAt (subproblemObj g h B x)
      (Finset.univ.sup' Finset.univ_nonempty
        (fun i ↦ directionalDeriv (cmopComp g h i) x d)) 0 d := by
  rw [hasDirectionalDerivAt_iff_tendsto]
  have hcomp_lim : ∀ i : Fin m,
      Tendsto (fun α : ℝ ↦ subproblemComp g h B i x (α • d) / α) (𝓝[>] 0)
        (𝓝 (directionalDeriv (cmopComp g h i) x d)) := fun i ↦ by
    have hh_lim :=
      hasDirectionalDerivAt_iff_tendsto.mp (hasDirectionalDerivAt_of_convexOn (hh i) x d)
    have hq_lim : Tendsto
        (fun α : ℝ ↦ α * ((1 / 2 : ℝ) * (d.ofLp ⬝ᵥ (B i x *ᵥ d.ofLp)))) (𝓝[>] 0) (𝓝 0) := by
      have hid : Tendsto (fun α : ℝ ↦ α) (𝓝[>] 0) (𝓝 0) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      simpa using hid.mul_const ((1 / 2 : ℝ) * (d.ofLp ⬝ᵥ (B i x *ᵥ d.ofLp)))
    have hsum_lim : Tendsto
        (fun α : ℝ ↦ (⟪gradient (g i) x, d⟫_ℝ +
          α * ((1 / 2 : ℝ) * (d.ofLp ⬝ᵥ (B i x *ᵥ d.ofLp)))) +
            (h i (x + α • d) - h i x) / α)
        (𝓝[>] 0) (𝓝 (directionalDeriv (cmopComp g h i) x d)) := by
      rw [directionalDeriv_cmopComp d (hg i) (hh i)]
      simpa using (tendsto_const_nhds.add hq_lim).add hh_lim
    refine hsum_lim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
    rw [subproblemComp_apply, real_inner_smul_right, quadForm_smul]
    field_simp [hα.ne']; ring
  refine (tendsto_finset_sup' Finset.univ_nonempty fun i _ ↦ hcomp_lim i).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
  rw [zero_add, subproblemObj_zero, sub_zero, subproblemObj_def,
    div_pos_finset_sup' Finset.univ_nonempty _ hα]

/-- Directional derivative identity at zero search direction:
`directionalDeriv (subproblemObj g h B x) 0 d = max_{i} directionalDeriv (cmopComp g h i) x d`. -/
theorem directionalDeriv_subproblemObj_zero
    {g h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    (B : Fin m → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (d : EuclideanSpace ℝ (Fin n))
    (hg : ∀ i : Fin m, DifferentiableAt ℝ (g i) x)
    (hh : ∀ i : Fin m, ConvexOn ℝ Set.univ (h i)) :
    directionalDeriv (subproblemObj g h B x) 0 d =
      Finset.univ.sup' Finset.univ_nonempty
        (fun i ↦ directionalDeriv (cmopComp g h i) x d) :=
  (hasDirectionalDerivAt_subproblemObj_zero B d hg hh).directionalDeriv_eq

end SubproblemDirectionalDeriv

/-! ### Active-Index Set and Nonsmooth KKT Optimality Conditions -/

section ActiveKKT

private lemma hasGradientAt_linear_add_half_quadForm {n : ℕ}
    (v : EuclideanSpace ℝ (Fin n)) {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm)
    (d : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt
      (fun u : EuclideanSpace ℝ (Fin n) ↦ ⟪v, u⟫_ℝ + (1 / 2 : ℝ) * (u.ofLp ⬝ᵥ (M *ᵥ u.ofLp)))
      (v + WithLp.toLp 2 (M *ᵥ d.ofLp)) d := by
  let Llin : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    { toFun := fun u ↦ WithLp.toLp 2 (M *ᵥ u.ofLp)
      map_add' := fun u w ↦ by ext p; simp [mulVec_add]
      map_smul' := fun c u ↦ by ext p; simp [mulVec_smul] }
  let T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) := Llin.toContinuousLinearMap
  have hT_apply : ∀ u, T u = WithLp.toLp 2 (M *ᵥ u.ofLp) := fun _ ↦ rfl
  have hlin_fderiv : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin n) ↦ ⟪v, u⟫_ℝ)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) v) d := by
    have h1 : (fun u : EuclideanSpace ℝ (Fin n) ↦ ⟪v, u⟫_ℝ) =
        InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) v := by ext u; simp
    rw [h1]
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) v).hasFDerivAt
  have hquad_eq : (fun u : EuclideanSpace ℝ (Fin n) ↦ (1 / 2 : ℝ) * (u.ofLp ⬝ᵥ (M *ᵥ u.ofLp))) =
      fun u ↦ (1 / 2 : ℝ) * ⟪u, T u⟫_ℝ := by
    ext u; rw [hT_apply, inner_toLp_mulVec]
  have hquad_fderiv : HasFDerivAt
      (fun u : EuclideanSpace ℝ (Fin n) ↦ (1 / 2 : ℝ) * (u.ofLp ⬝ᵥ (M *ᵥ u.ofLp)))
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (WithLp.toLp 2 (M *ᵥ d.ofLp))) d := by
    rw [hquad_eq]
    refine (((hasFDerivAt_id d).inner ℝ T.hasFDerivAt).const_mul (1 / 2 : ℝ)).congr_fderiv ?_
    ext z
    simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.coe_id', id_eq, fderivInnerCLM_apply,
      InnerProductSpace.toDual_apply_apply, smul_eq_mul, hT_apply]
    rw [inner_toLp_mulVec, inner_toLp_mulVec, quadForm_comm_of_isSymm hM d z]
    have hrhs : ⟪WithLp.toLp 2 (M *ᵥ d.ofLp), z⟫_ℝ = z.ofLp ⬝ᵥ (M *ᵥ d.ofLp) := by
      rw [real_inner_comm, inner_toLp_mulVec]
    rw [hrhs]
    ring
  rw [hasGradientAt_iff_hasFDerivAt, map_add]
  exact hlin_fderiv.add hquad_fderiv

variable {m n : ℕ} [NeZero m]

/-- Active component index set `I(x, d) = {j | θ(x, d) = θ_j(x, d)}` for `subproblemObj`. -/
noncomputable def activeSubproblemSet (g h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (B : Fin m → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (x d : EuclideanSpace ℝ (Fin n)) : Finset (Fin m) :=
  @Finset.filter (Fin m) (fun j ↦ subproblemObj g h B x d = subproblemComp g h B j x d)
    (Classical.decPred _) Finset.univ

/-- Definitional unfolding of `activeSubproblemSet`. -/
theorem activeSubproblemSet_def (g h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (B : Fin m → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (x d : EuclideanSpace ℝ (Fin n)) :
    activeSubproblemSet g h B x d =
      @Finset.filter (Fin m) (fun j ↦ subproblemObj g h B x d = subproblemComp g h B j x d)
        (Classical.decPred _) Finset.univ := rfl

@[simp, grind =]
theorem mem_activeSubproblemSet_iff {g h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {B : Fin m → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {x d : EuclideanSpace ℝ (Fin n)} {j : Fin m} :
    j ∈ activeSubproblemSet g h B x d ↔
      subproblemObj g h B x d = subproblemComp g h B j x d := by
  simp [activeSubproblemSet_def]

/-- The active index set `activeSubproblemSet g h B x d` is always nonempty (`m ≥ 1`). -/
theorem activeSubproblemSet_nonempty (g h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (B : Fin m → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (x d : EuclideanSpace ℝ (Fin n)) :
    (activeSubproblemSet g h B x d).Nonempty := by
  obtain ⟨j, _, hj⟩ :=
    Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i ↦ subproblemComp g h B i x d)
  exact ⟨j, mem_activeSubproblemSet_iff.mpr hj⟩

/-- At `d = 0`, every component index is active: `activeSubproblemSet g h B x 0 = Finset.univ`. -/
@[simp]
theorem activeSubproblemSet_zero_eq_univ (g h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (B : Fin m → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    activeSubproblemSet g h B x 0 = Finset.univ := by ext j; simp

/-- Active-set KKT optimality conditions for any global minimizer `dStar` of `subproblemObj g h B x`
under positive semidefinite matrices `B j x` and convex nonsmooth parts `h j`. -/
theorem exists_active_kkt_of_isMinOn {g h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {B : Fin m → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {x dStar : EuclideanSpace ℝ (Fin n)}
    (hB : ∀ j : Fin m, (B j x).PosSemidef) (hh : ∀ j : Fin m, ConvexOn ℝ Set.univ (h j))
    (hd : IsMinOn (subproblemObj g h B x) Set.univ dStar) :
    ∃ (w : activeSubproblemSet g h B x dStar → ℝ)
      (ξ : activeSubproblemSet g h B x dStar → EuclideanSpace ℝ (Fin n)),
      (∀ j, 0 ≤ w j) ∧
      ∑ j, w j = 1 ∧
      (∀ j, ξ j ∈ convexSubdiff (h j.1) (x + dStar)) ∧
      ∑ j, w j • (gradient (g j.1) x + WithLp.toLp 2 (B j.1 x *ᵥ dStar.ofLp) + ξ j) = 0 := by
  classical
  let I : Finset (Fin m) := activeSubproblemSet g h B x dStar
  have hI_ne : Nonempty ↥I := (activeSubproblemSet_nonempty g h B x dStar).to_subtype
  let αStar : ℝ := subproblemObj g h B x dStar
  have hcomp_cvx : ∀ j : Fin m, ConvexOn ℝ Set.univ (subproblemComp g h B j x) :=
    fun j ↦ convexOn_subproblemComp_of_posSemidef (hB j) (hh j)
  have hinfeas : ¬ ∃ u ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin n))),
      ∀ j : ↥I, subproblemComp g h B j.1 x u - αStar < 0 := by
    rintro ⟨u, -, hlt⟩
    let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ (1 - t) • dStar + t • u
    have hγ_cont : Continuous γ :=
      ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
    have hev_all : ∀ j : Fin m, ∀ᶠ t : ℝ in 𝓝[>] 0,
        subproblemComp g h B j x (γ t) < αStar := fun j ↦ by
      by_cases hj : j ∈ I
      · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
        have hj_eq : αStar = subproblemComp g h B j x dStar := mem_activeSubproblemSet_iff.mp hj
        have hconv := (hcomp_cvx j).2 (mem_univ dStar) (mem_univ u)
          (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
        rw [smul_eq_mul, smul_eq_mul, ← hj_eq] at hconv
        have hu_lt : subproblemComp g h B j x u < αStar := sub_neg.mp (hlt ⟨j, hj⟩)
        have hmul := mul_lt_mul_of_pos_left hu_lt ht.1
        linarith
      · have hj_ne : αStar ≠ subproblemComp g h B j x dStar :=
          fun heq ↦ hj (mem_activeSubproblemSet_iff.mpr heq)
        have hj_lt : subproblemComp g h B j x dStar < αStar :=
          lt_of_le_of_ne (le_subproblemObj g h B j x dStar) hj_ne.symm
        have hcont_t : Continuous (fun t : ℝ ↦ subproblemComp g h B j x (γ t)) :=
          (continuous_subproblemComp (hh j) x).comp hγ_cont
        have hγ0 : subproblemComp g h B j x (γ 0) < αStar := by simpa [γ] using hj_lt
        exact ((hcont_t.tendsto 0).eventually (Iio_mem_nhds hγ0)).filter_mono nhdsWithin_le_nhds
    obtain ⟨t₀, ht₀⟩ := (Filter.eventually_all.mpr hev_all).exists
    have hsup_lt : subproblemObj g h B x (γ t₀) < αStar := by
      rw [subproblemObj_def, Finset.sup'_lt_iff]
      exact fun j _ ↦ ht₀ j
    exact hsup_lt.not_ge (hd (mem_univ (γ t₀)))
  have hsub_cvx : ∀ j : ↥I,
      ConvexOn ℝ Set.univ (fun u ↦ subproblemComp g h B j.1 x u - αStar) := fun j ↦
    ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ by
      dsimp only
      have h1 := (hcomp_cvx j.1).2 (mem_univ u) (mem_univ v) ha hb hab
      simp only [smul_eq_mul] at h1 ⊢
      have h2 : αStar = (a + b) * αStar := by rw [hab, one_mul]
      linarith⟩
  obtain ⟨w, hw_nn, hw_sum, hw_nonneg⟩ :=
    Multiobjective.exists_nonneg_sum_one_forall_nonneg_of_forall_not_lt
      convex_univ hsub_cvx hinfeas
  have hw_min : IsMinOn (fun u ↦ ∑ j : ↥I, w j * subproblemComp g h B j.1 x u) Set.univ dStar := by
    intro u _
    have hu := hw_nonneg u (mem_univ u)
    have hd_eq : ∑ j : ↥I, w j * subproblemComp g h B j.1 x dStar = αStar := by
      have hcongr : ∑ j : ↥I, w j * subproblemComp g h B j.1 x dStar = ∑ j : ↥I, w j * αStar :=
        Finset.sum_congr rfl fun j _ ↦ by rw [← mem_activeSubproblemSet_iff.mp j.2]
      rw [hcongr, ← Finset.sum_mul, hw_sum, one_mul]
    have hexp : ∑ j : ↥I, w j * (subproblemComp g h B j.1 x u - αStar) =
        (∑ j : ↥I, w j * subproblemComp g h B j.1 x u) - αStar := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw_sum, one_mul]
    change ∑ j : ↥I, w j * subproblemComp g h B j.1 x dStar ≤
      ∑ j : ↥I, w j * subproblemComp g h B j.1 x u
    linarith
  obtain ⟨η, hη_mem, hη_sum⟩ := mem_convexSubdiff_finset_sum_smul_of_convexOn
    (s := (Finset.univ : Finset ↥I)) (fun j _ ↦ hw_nn j) (fun j _ ↦ hcomp_cvx j.1)
    (zero_mem_convexSubdiff_iff_isMinOn.mpr hw_min)
  have hdecomp : ∀ j : ↥I, ∃ ξ_j ∈ convexSubdiff (h j.1) (x + dStar),
      η j = gradient (g j.1) x + WithLp.toLp 2 (B j.1 x *ᵥ dStar.ofLp) + ξ_j := fun j ↦ by
    let q : EuclideanSpace ℝ (Fin n) → ℝ :=
      fun u ↦ ⟪gradient (g j.1) x, u⟫_ℝ + (1 / 2 : ℝ) * (u.ofLp ⬝ᵥ (B j.1 x *ᵥ u.ofLp))
    let r : EuclideanSpace ℝ (Fin n) → ℝ := fun u ↦ h j.1 (x + u) - h j.1 x
    have hsymm : (B j.1 x).IsSymm := isHermitian_iff_isSymm.mp (hB j.1).isHermitian
    have hq_cvx : ConvexOn ℝ Set.univ q := by
      have h1 := convexOn_subproblemComp_of_posSemidef (g := g)
        (h := fun _ _ ↦ (0 : ℝ)) (i := j.1) (hB j.1) (convexOn_const 0 convex_univ)
      simpa [q, subproblemComp_def] using h1
    have hr_cvx : ConvexOn ℝ Set.univ r := by
      simpa [r] using convexOn_linear_plus_shift 0 x (hh j.1)
    have hqr_eq : subproblemComp g h B j.1 x = fun u ↦ q u + r u := by
      ext u; simp only [subproblemComp_apply, q, r]; ring
    have hηj := hη_mem j (Finset.mem_univ j)
    rw [hqr_eq] at hηj
    obtain ⟨ξ₁, hξ₁, ξ₂, hξ₂, hη_split⟩ :=
      (mem_convexSubdiff_add_iff_of_convexOn hq_cvx hr_cvx).mp hηj
    have hq_grad := hasGradientAt_linear_add_half_quadForm (gradient (g j.1) x) hsymm dStar
    have hξ₁_eq : ξ₁ = gradient (g j.1) x + WithLp.toLp 2 (B j.1 x *ᵥ dStar.ofLp) := by
      rw [convexSubdiff_eq_singleton_gradient_of_convexOn hq_cvx hq_grad.differentiableAt,
        Set.mem_singleton_iff] at hξ₁
      rw [hξ₁, hq_grad.gradient]
    exact ⟨ξ₂, by simpa [r] using hξ₂, by rw [hη_split, hξ₁_eq]⟩
  choose ξ hξ_mem hη_eq using hdecomp
  refine ⟨w, ξ, hw_nn, hw_sum, hξ_mem, ?_⟩
  calc ∑ j : ↥I, w j • (gradient (g j.1) x + WithLp.toLp 2 (B j.1 x *ᵥ dStar.ofLp) + ξ j)
      = ∑ j : ↥I, w j • η j := Finset.sum_congr rfl fun j _ ↦ by rw [← hη_eq j]
    _ = 0 := hη_sum.symm

/-- Active-set KKT optimality conditions specialized to `quasiNewtonDir g h B x`. -/
theorem exists_active_kkt_quasiNewtonDir {g h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {B : Fin m → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {x : EuclideanSpace ℝ (Fin n)}
    (hh : ∀ j : Fin m, ConvexOn ℝ Set.univ (h j)) (hB : IsUniformlyPosDefApprox B x) :
    ∃ (w : activeSubproblemSet g h B x (quasiNewtonDir g h B x) → ℝ)
      (ξ : activeSubproblemSet g h B x (quasiNewtonDir g h B x) → EuclideanSpace ℝ (Fin n)),
      (∀ j, 0 ≤ w j) ∧
      ∑ j, w j = 1 ∧
      (∀ j, ξ j ∈ convexSubdiff (h j.1) (x + quasiNewtonDir g h B x)) ∧
      ∑ j, w j • (gradient (g j.1) x +
        WithLp.toLp 2 (B j.1 x *ᵥ (quasiNewtonDir g h B x).ofLp) + ξ j) = 0 :=
  exists_active_kkt_of_isMinOn hB.posSemidef hh (isMinOn_quasiNewtonDir hh hB)

/-- Full `Fin m`-indexed KKT optimality system with complementary slackness for any global minimizer
`dStar` of `subproblemObj g h B x`. -/
theorem exists_full_kkt_of_isMinOn {g h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {B : Fin m → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {x dStar : EuclideanSpace ℝ (Fin n)}
    (hB : ∀ j : Fin m, (B j x).PosSemidef) (hh : ∀ j : Fin m, ConvexOn ℝ Set.univ (h j))
    (hd : IsMinOn (subproblemObj g h B x) Set.univ dStar) :
    ∃ (w : Fin m → ℝ) (ξ : Fin m → EuclideanSpace ℝ (Fin n)),
      (∀ j, 0 ≤ w j) ∧
      ∑ j, w j = 1 ∧
      (∀ j, ξ j ∈ convexSubdiff (h j) (x + dStar)) ∧
      ∑ j, w j • (gradient (g j) x + WithLp.toLp 2 (B j x *ᵥ dStar.ofLp) + ξ j) = 0 ∧
      (∀ j, w j * (subproblemComp g h B j x dStar - subproblemObj g h B x dStar) = 0) ∧
      (∀ j, subproblemComp g h B j x dStar ≤ subproblemObj g h B x dStar) := by
  classical
  obtain ⟨wAct, ξAct, hw_nn, hw_sum, hξ_act, hkkt_act⟩ := exists_active_kkt_of_isMinOn hB hh hd
  let I : Finset (Fin m) := activeSubproblemSet g h B x dStar
  choose ξDef hξDef using fun j ↦ nonempty_convexSubdiff_of_convexOn (hh j) (x := x + dStar)
  let w : Fin m → ℝ := fun j ↦ if hj : j ∈ I then wAct ⟨j, hj⟩ else 0
  let ξ : Fin m → EuclideanSpace ℝ (Fin n) := fun j ↦ if hj : j ∈ I then ξAct ⟨j, hj⟩ else ξDef j
  refine ⟨w, ξ, ?_, ?_, ?_, ?_, ?_, fun j ↦ le_subproblemObj g h B j x dStar⟩
  · intro j; dsimp only [w]; split_ifs with hj; exacts [hw_nn ⟨j, hj⟩, le_rfl]
  · have hsum_I : ∑ j : Fin m, w j = ∑ j ∈ I, w j :=
      (Finset.sum_subset (Finset.subset_univ I) fun j _ hj ↦ by simp [w, hj]).symm
    rw [hsum_I, ← Finset.sum_coe_sort I]
    simpa [w] using hw_sum
  · intro j; dsimp only [ξ]; split_ifs with hj; exacts [hξ_act ⟨j, hj⟩, hξDef j]
  · have hsum_I : ∑ j : Fin m,
        w j • (gradient (g j) x + WithLp.toLp 2 (B j x *ᵥ dStar.ofLp) + ξ j) =
        ∑ j ∈ I, w j • (gradient (g j) x + WithLp.toLp 2 (B j x *ᵥ dStar.ofLp) + ξ j) :=
      (Finset.sum_subset (Finset.subset_univ I) fun j _ hj ↦ by simp [w, hj]).symm
    rw [hsum_I, ← Finset.sum_coe_sort I]
    have hcongr : (∑ j : ↥I,
        w j.1 • (gradient (g j.1) x + WithLp.toLp 2 (B j.1 x *ᵥ dStar.ofLp) + ξ j.1)) =
        ∑ j : ↥I,
          wAct j • (gradient (g j.1) x + WithLp.toLp 2 (B j.1 x *ᵥ dStar.ofLp) + ξAct j) :=
      Finset.sum_congr rfl fun j _ ↦ by simp [w, ξ, j.2]
    rw [hcongr, hkkt_act]
  · intro j; dsimp only [w]; split_ifs with hj
    · rw [mem_activeSubproblemSet_iff.mp hj, sub_self, mul_zero]
    · rw [zero_mul]

/-- Full `Fin m`-indexed KKT optimality system with complementary slackness specialized to
`quasiNewtonDir g h B x` and `quasiNewtonVal g h B x`. -/
theorem exists_full_kkt_quasiNewtonDir {g h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {B : Fin m → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {x : EuclideanSpace ℝ (Fin n)}
    (hh : ∀ j : Fin m, ConvexOn ℝ Set.univ (h j)) (hB : IsUniformlyPosDefApprox B x) :
    ∃ (w : Fin m → ℝ) (ξ : Fin m → EuclideanSpace ℝ (Fin n)),
      (∀ j, 0 ≤ w j) ∧
      ∑ j, w j = 1 ∧
      (∀ j, ξ j ∈ convexSubdiff (h j) (x + quasiNewtonDir g h B x)) ∧
      ∑ j, w j • (gradient (g j) x +
        WithLp.toLp 2 (B j x *ᵥ (quasiNewtonDir g h B x).ofLp) + ξ j) = 0 ∧
      (∀ j, w j * (subproblemComp g h B j x (quasiNewtonDir g h B x) -
        quasiNewtonVal g h B x) = 0) ∧
      (∀ j, subproblemComp g h B j x (quasiNewtonDir g h B x) ≤ quasiNewtonVal g h B x) :=
  exists_full_kkt_of_isMinOn hB.posSemidef hh (isMinOn_quasiNewtonDir hh hB)

end ActiveKKT

/-! ### Pareto-Stationarity Characterizations via `d(x)` and `α(x)` -/

section ParetoStationarityCharacterization

variable {m n : ℕ} [NeZero m]

/-- A point `x` is Pareto stationary for the composite problem `cmopObj g h` if and only if
`quasiNewtonDir g h B x = 0` and `quasiNewtonVal g h B x = 0`. -/
theorem isParetoStationary_iff_quasiNewtonDir_and_val_eq_zero
    {g h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {B : Fin m → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {x : EuclideanSpace ℝ (Fin n)}
    (hg : ∀ i : Fin m, DifferentiableAt ℝ (g i) x)
    (hh : ∀ i : Fin m, ConvexOn ℝ Set.univ (h i))
    (hB : IsUniformlyPosDefApprox B x) :
    IsParetoStationary (cmopObj g h) x ↔
      quasiNewtonDir g h B x = 0 ∧ quasiNewtonVal g h B x = 0 := by
  constructor
  · intro hstat
    suffices hd0 : quasiNewtonDir g h B x = 0 by
      exact ⟨hd0, (quasiNewtonDir_eq_zero_iff_quasiNewtonVal_eq_zero hh hB).mp hd0⟩
    by_contra hd_ne
    have hα_neg : quasiNewtonVal g h B x < 0 :=
      (quasiNewtonDir_ne_zero_iff_quasiNewtonVal_neg hh hB).mp hd_ne
    let dStar := quasiNewtonDir g h B x
    obtain ⟨j, hj⟩ := isParetoStationary_iff_exists_nonneg.mp hstat dStar
    change 0 ≤ directionalDeriv (fun y ↦ cmopObj g h y j) x dStar at hj
    have hfn : (fun y ↦ cmopObj g h y j) = cmopComp g h j := rfl
    rw [hfn, directionalDeriv_cmopComp dStar (hg j) (hh j)] at hj
    have hsec := directionalDeriv_le_sub_of_convexOn (hh j) x dStar
    have hquad_nn : 0 ≤ (1 / 2 : ℝ) * (dStar.ofLp ⬝ᵥ (B j x *ᵥ dStar.ofLp)) := by
      have h0 : 0 ≤ dStar.ofLp ⬝ᵥ (B j x *ᵥ dStar.ofLp) := by
        simpa using (hB.posSemidef j).dotProduct_mulVec_nonneg dStar.ofLp
      positivity
    have hcomp_le := subproblemComp_quasiNewtonDir_le g h B j x
    rw [subproblemComp_apply] at hcomp_le
    linarith
  · rintro ⟨hd0, -⟩
    rw [isParetoStationary_iff]
    intro d
    have hfn : (fun i : Fin m ↦ directionalDeriv (fun y ↦ cmopObj g h y i) x d) =
        fun i : Fin m ↦ directionalDeriv (cmopComp g h i) x d := rfl
    rw [hfn]
    have hmin0 : IsMinOn (subproblemObj g h B x) Set.univ 0 := by
      rw [← hd0]; exact isMinOn_quasiNewtonDir hh hB
    refine ge_of_tendsto (hasDirectionalDerivAt_iff_tendsto.mp
      (hasDirectionalDerivAt_subproblemObj_zero B d hg hh)) ?_
    filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
    exact div_nonneg (sub_nonneg.mpr (hmin0 (mem_univ (0 + α • d)))) hα.le

/-- Contrapositive descent characterization: `x` is not Pareto stationary for `cmopObj g h` if and
only if `quasiNewtonDir g h B x ≠ 0` and `quasiNewtonVal g h B x < 0`. -/
theorem not_isParetoStationary_iff_quasiNewtonDir_ne_zero_and_val_neg
    {g h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {B : Fin m → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {x : EuclideanSpace ℝ (Fin n)}
    (hg : ∀ i : Fin m, DifferentiableAt ℝ (g i) x)
    (hh : ∀ i : Fin m, ConvexOn ℝ Set.univ (h i))
    (hB : IsUniformlyPosDefApprox B x) :
    ¬ IsParetoStationary (cmopObj g h) x ↔
      quasiNewtonDir g h B x ≠ 0 ∧ quasiNewtonVal g h B x < 0 := by
  rw [isParetoStationary_iff_quasiNewtonDir_and_val_eq_zero hg hh hB]
  refine ⟨fun hnot ↦ ?_, fun ⟨hd_ne, _⟩ ⟨hd0, _⟩ ↦ hd_ne hd0⟩
  have hd_ne : quasiNewtonDir g h B x ≠ 0 := fun hd0 ↦
    hnot ⟨hd0, (quasiNewtonDir_eq_zero_iff_quasiNewtonVal_eq_zero hh hB).mp hd0⟩
  exact ⟨hd_ne, (quasiNewtonDir_ne_zero_iff_quasiNewtonVal_neg hh hB).mp hd_ne⟩

/-- Single-condition characterization: `x` is Pareto stationary for `cmopObj g h` if and only if
`quasiNewtonDir g h B x = 0`. -/
theorem isParetoStationary_iff_quasiNewtonDir_eq_zero
    {g h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {B : Fin m → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {x : EuclideanSpace ℝ (Fin n)}
    (hg : ∀ i : Fin m, DifferentiableAt ℝ (g i) x)
    (hh : ∀ i : Fin m, ConvexOn ℝ Set.univ (h i))
    (hB : IsUniformlyPosDefApprox B x) :
    IsParetoStationary (cmopObj g h) x ↔ quasiNewtonDir g h B x = 0 := by
  rw [isParetoStationary_iff_quasiNewtonDir_and_val_eq_zero hg hh hB, and_iff_left_iff_imp]
  exact (quasiNewtonDir_eq_zero_iff_quasiNewtonVal_eq_zero hh hB).mp

/-- Optimal-value characterization: `x` is Pareto stationary for `cmopObj g h` if and only if
`quasiNewtonVal g h B x = 0`. -/
theorem isParetoStationary_iff_quasiNewtonVal_eq_zero
    {g h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {B : Fin m → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {x : EuclideanSpace ℝ (Fin n)}
    (hg : ∀ i : Fin m, DifferentiableAt ℝ (g i) x)
    (hh : ∀ i : Fin m, ConvexOn ℝ Set.univ (h i))
    (hB : IsUniformlyPosDefApprox B x) :
    IsParetoStationary (cmopObj g h) x ↔ quasiNewtonVal g h B x = 0 := by
  rw [isParetoStationary_iff_quasiNewtonDir_eq_zero hg hh hB,
    quasiNewtonDir_eq_zero_iff_quasiNewtonVal_eq_zero hh hB]

end ParetoStationarityCharacterization

/-! ### Quadratic Sufficient Decrease and Armijo Step-Size Existence -/

section SufficientDecreaseAndArmijo

variable {m n : ℕ} [NeZero m]

/-- Quadratic sufficient-decrease bound for the optimal subproblem value: under
`HasPosDefModuli B x σ` and convexity of every `h i`,
`α(x) ≤ -(minModulus σ / 2) * ‖d(x)‖ ^ 2`. -/
theorem quasiNewtonVal_le_neg_half_minModulus_mul_norm_sq
    {g h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {B : Fin m → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {σ : Fin m → ℝ}
    (hh : ∀ i : Fin m, ConvexOn ℝ Set.univ (h i)) (hB : HasPosDefModuli B x σ) :
    quasiNewtonVal g h B x ≤ -(minModulus σ / 2) * ‖quasiNewtonDir g h B x‖ ^ 2 := by
  let d := quasiNewtonDir g h B x
  let α := quasiNewtonVal g h B x
  obtain ⟨w, ξ, hw_nn, hw_sum, hξ_mem, hkkt, hcompl, -⟩ :=
    exists_full_kkt_quasiNewtonDir (g := g) hh ⟨σ, hB⟩
  have hsub_le : ∀ j : Fin m, h j (x + d) - h j x ≤ ⟪ξ j, d⟫_ℝ := fun j ↦ by
    have h1 := mem_convexSubdiff_iff.mp (hξ_mem j) x
    rw [show x - (x + d) = -d by abel, inner_neg_right] at h1
    linarith
  have hinner_zero : ∑ j : Fin m,
      w j * (⟪gradient (g j) x, d⟫_ℝ + d.ofLp ⬝ᵥ (B j x *ᵥ d.ofLp) + ⟪ξ j, d⟫_ℝ) = 0 := by
    have h0 : ⟪∑ j : Fin m, w j •
        (gradient (g j) x + WithLp.toLp 2 (B j x *ᵥ d.ofLp) + ξ j), d⟫_ℝ = 0 := by
      rw [hkkt, inner_zero_left]
    rw [sum_inner] at h0
    refine Eq.trans (Finset.sum_congr rfl fun j _ ↦ ?_) h0
    rw [real_inner_smul_left, inner_add_left, inner_add_left,
      real_inner_comm d (WithLp.toLp 2 (B j x *ᵥ d.ofLp)), inner_toLp_mulVec]
  have hsum_nonpos : ∑ j : Fin m,
      w j * (subproblemComp g h B j x d + (1 / 2 : ℝ) * (d.ofLp ⬝ᵥ (B j x *ᵥ d.ofLp))) ≤ 0 := by
    rw [← hinner_zero]
    refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (hw_nn j)
    rw [subproblemComp_apply]; linarith [hsub_le j]
  have hsum_comp_eq : ∑ j : Fin m, w j * subproblemComp g h B j x d = α := by
    have h1 : ∑ j : Fin m, w j * (subproblemComp g h B j x d - α) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ hcompl j
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw_sum, one_mul] at h1
    exact sub_eq_zero.mp h1
  have hα_le_quad : α ≤ -∑ j : Fin m, w j * ((1 / 2 : ℝ) * (d.ofLp ⬝ᵥ (B j x *ᵥ d.ofLp))) := by
    simp only [mul_add, Finset.sum_add_distrib, hsum_comp_eq] at hsum_nonpos
    linarith
  have hquad_lower : ∑ j : Fin m, w j * ((minModulus σ / 2) * ‖d‖ ^ 2) ≤
      ∑ j : Fin m, w j * ((1 / 2 : ℝ) * (d.ofLp ⬝ᵥ (B j x *ᵥ d.ofLp))) :=
    Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
      (by linarith [minModulus_mul_norm_sq_le hB j d]) (hw_nn j)
  rw [← Finset.sum_mul, hw_sum, one_mul] at hquad_lower
  linarith

/-- Eventual Armijo sufficient decrease along `𝓝[>] 0`: for `ρ ∈ (0, 1)` and any
non-Pareto-stationary point `x`, `f_j(x + lam • d(x)) ≤ f_j(x) + ρ * lam * α(x)` holds for all `j`
and all sufficiently small `lam > 0`. -/
theorem eventually_armijo_le_of_not_isParetoStationary
    {g h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {B : Fin m → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {ρ : ℝ}
    (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1) (hg : ∀ i : Fin m, DifferentiableAt ℝ (g i) x)
    (hh : ∀ i : Fin m, ConvexOn ℝ Set.univ (h i)) (hB : IsUniformlyPosDefApprox B x)
    (hstat : ¬ IsParetoStationary (cmopObj g h) x) :
    ∀ᶠ lam : ℝ in 𝓝[>] 0, ∀ j : Fin m,
      cmopComp g h j (x + lam • quasiNewtonDir g h B x) ≤
        cmopComp g h j x + ρ * lam * quasiNewtonVal g h B x := by
  let d := quasiNewtonDir g h B x
  let α := quasiNewtonVal g h B x
  have hα_neg : α < 0 :=
    ((not_isParetoStationary_iff_quasiNewtonDir_ne_zero_and_val_neg hg hh hB).mp hstat).2
  have hα_lt_ρα : α < ρ * α := by
    have h2 : (1 - ρ) * α < 0 := mul_neg_of_pos_of_neg (sub_pos.mpr hρ.2) hα_neg
    linarith
  rw [Filter.eventually_all]
  intro j
  have hsum_tend : Tendsto
      (fun lam : ℝ ↦ (g j (x + lam • d) - g j x) / lam + (h j (x + d) - h j x))
      (𝓝[>] 0) (𝓝 (⟪gradient (g j) x, d⟫_ℝ + (h j (x + d) - h j x))) :=
    (hasDirectionalDerivAt_iff_tendsto.mp
      (hasDirectionalDerivAt_of_differentiableAt (d := d) (hg j))).add tendsto_const_nhds
  have hlim_lt : ⟪gradient (g j) x, d⟫_ℝ + (h j (x + d) - h j x) < ρ * α := by
    have hquad_nn : 0 ≤ (1 / 2 : ℝ) * (d.ofLp ⬝ᵥ (B j x *ᵥ d.ofLp)) := by
      have h0 : 0 ≤ d.ofLp ⬝ᵥ (B j x *ᵥ d.ofLp) := by
        simpa using (hB.posSemidef j).dotProduct_mulVec_nonneg d.ofLp
      positivity
    have hcomp_le : subproblemComp g h B j x d ≤ α := subproblemComp_quasiNewtonDir_le g h B j x
    rw [subproblemComp_apply] at hcomp_le
    linarith
  filter_upwards [hsum_tend.eventually (Iio_mem_nhds hlim_lt), Ioc_mem_nhdsGT zero_lt_one]
    with lam hlam_lt hlam_Ioc
  have hsec := div_le_sub_of_convexOn (hh j) x d hlam_Ioc
  have hquot_le : (cmopComp g h j (x + lam • d) - cmopComp g h j x) / lam ≤ ρ * α := by
    have hsplit : (cmopComp g h j (x + lam • d) - cmopComp g h j x) / lam =
        (g j (x + lam • d) - g j x) / lam + (h j (x + lam • d) - h j x) / lam := by
      rw [cmopComp_apply, cmopComp_apply]; ring
    rw [hsplit]; linarith
  have hmul := (div_le_iff₀ hlam_Ioc.1).mp hquot_le
  change cmopComp g h j (x + lam • d) ≤ cmopComp g h j x + ρ * lam * α
  linarith

/-- Exact Newton specialization of the quadratic sufficient-decrease bound when
`B i = hessianMatrix (g i)` for `C²` `η i`-strongly convex smooth components `g i`. -/
theorem quasiNewtonVal_hessianMatrix_le {g h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {η : Fin m → ℝ} (hg_c2 : ∀ i : Fin m, ContDiff ℝ 2 (g i)) (hη : ∀ i : Fin m, 0 < η i)
    (hg_sc : ∀ i : Fin m, StrongConvexOn Set.univ (η i) (g i))
    (hh : ∀ i : Fin m, ConvexOn ℝ Set.univ (h i)) (x : EuclideanSpace ℝ (Fin n)) :
    quasiNewtonVal g h (fun i ↦ hessianMatrix (g i)) x ≤
      -(minModulus η / 2) * ‖quasiNewtonDir g h (fun i ↦ hessianMatrix (g i)) x‖ ^ 2 :=
  quasiNewtonVal_le_neg_half_minModulus_mul_norm_sq hh
    (hasPosDefModuli_hessianMatrix hg_c2 hη hg_sc x)

/-- Interval form of Armijo line-search feasibility: at every non-Pareto-stationary point `x`,
there exists `lamBar > 0` such that `f_i(x + lam • d(x)) ≤ f_i(x) + lam * ρ * α(x)` holds for all
`lam ∈ (0, lamBar]` and all `i : Fin m`. -/
theorem exists_pos_armijo_interval_of_not_isParetoStationary
    {g h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {B : Fin m → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {ρ : ℝ}
    (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1) (hg : ∀ i : Fin m, DifferentiableAt ℝ (g i) x)
    (hh : ∀ i : Fin m, ConvexOn ℝ Set.univ (h i)) (hB : IsUniformlyPosDefApprox B x)
    (hstat : ¬ IsParetoStationary (cmopObj g h) x) :
    ∃ lamBar > 0, ∀ lam ∈ Set.Ioc 0 lamBar, ∀ i : Fin m,
      cmopComp g h i (x + lam • quasiNewtonDir g h B x) ≤
        cmopComp g h i x + lam * ρ * quasiNewtonVal g h B x := by
  obtain ⟨ε, hε_pos, hball⟩ := Metric.mem_nhdsWithin_iff.mp
    (eventually_armijo_le_of_not_isParetoStationary hρ hg hh hB hstat)
  refine ⟨ε / 2, half_pos hε_pos, fun lam hlam i ↦ ?_⟩
  have hmem : lam ∈ Metric.ball (0 : ℝ) ε ∩ Set.Ioi 0 :=
    ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hlam.1]; linarith [hlam.2], hlam.1⟩
  linarith [hball hmem i]

end SufficientDecreaseAndArmijo

end Papers.arxiv_2309_04966
