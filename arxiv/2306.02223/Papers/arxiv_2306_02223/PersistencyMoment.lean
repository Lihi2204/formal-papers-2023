module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Long He, Ho-Yin Mak, "Prescriptive PCA:
   Dimensionality Reduction for Two-stage Stochastic Optimization", arXiv:2306.02223 (v1),
   https://arxiv.org/abs/2306.02223, DOI: https://doi.org/10.1145/3580305.3599474. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_02223.Selectors
public import PaperLib.Optimization.Conic.SemidefiniteCone
public import PaperLib.Optimization.Conic.Duality
public import PaperLib.Probability.Moments.SecondMomentMatrix

import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Persistency Moment Semidefinite Relaxation, Entrywise Nonnegative Cones, and PPCA Primitives

Formalizes the distributionally-robust persistency moment semidefinite relaxation, its
distribution-free approximation bound for expected recourse error, the entrywise nonnegative
symmetric proper cone, the low-rank spectral factorization characterization of the outer
Prescriptive PCA feasible set, and the inner dual block-matrix primitives of He and Mak
(`arXiv:2306.02223v1`).

## Main declarations

- `persistencyMomentMatrix`, `PersistencyMomentFeasible`, `persistencyBound`,
  `bddAbove_persistencyBound`, `exists_persistencyMomentFeasible_of_memLp`,
  `persistency_bound_le`, `persistency_bound_le_cov_add_outer`, `persistency_bound_le_zero_mean`,
  `abs_integral_recourseValue_sub_le_persistencyBound`,
  `persistency_covMatrix_infeasible_counterexample`.
- `nonnegSymmCone`, `innerDual_nonnegSymmCone`, `isSelfDual_nonnegSymmCone`,
  `isRegular_nonnegSymmCone`, `mem_interior_nonnegSymmCone_iff`.
- `PPCAFeasible`, `ppcaFeasible_zero_self`, `isHermitian_eq_sum_eigenvalues₀_smul_vecMulVec`,
  `posSemidef_and_rank_le_iff_exists_mul_diagonal_transpose`,
  `posSemidef_and_rank_le_iff_exists_mul_transpose`, `ppcaPrimalObj`.
- `rankOneRow`, `symmRankOne`, `dualSDPBlockMatrix`, `symmDualSDPBlockMatrix`,
  `inner_symmDualSDPBlockMatrix`, `PersistencyDualFeasibleLiteral`,
  `PersistencyDualFeasibleRepaired`, `PersistencyDualFeasibleLiteral.toRepaired`,
  `persistencyDualObj`.

## Source correspondence

Formalizes Section 2.3 and dual primitives from Appendix A.1 of
`main.tex` (`arXiv:2306.02223v1`):
- Proposition `\label{prop:persistency}`, `\eqref{eq:persistency}`: `persistencyMomentMatrix`,
  `PersistencyMomentFeasible`, `persistencyBound`, `bddAbove_persistencyBound`,
  `exists_persistencyMomentFeasible_of_memLp`, `persistency_bound_le`,
  `persistency_bound_le_cov_add_outer`, `persistency_bound_le_zero_mean`.
- Section 2.3 (`main.tex:265-266`), chaining Proposition `\label{prop:bound_error}` and
  Proposition `\label{prop:persistency}`: `abs_integral_recourseValue_sub_le_persistencyBound`.
- Section 2.3 (`main.tex:270`) & `\eqref{eq:min-max}`–`\eqref{eq:rank}`: `PPCAFeasible`,
  `posSemidef_and_rank_le_iff_exists_mul_diagonal_transpose`,
  `posSemidef_and_rank_le_iff_exists_mul_transpose`, `ppcaPrimalObj`.
- Proposition `\label{prop:PPCA_SDP}`, `\eqref{eq:min-min}`–`\eqref{eq:dual-constraints}` and
  Appendix A.1: `nonnegSymmCone`, `rankOneRow`, `symmRankOne`, `dualSDPBlockMatrix`,
  `symmDualSDPBlockMatrix`, `inner_symmDualSDPBlockMatrix`, `PersistencyDualFeasibleLiteral`,
  `PersistencyDualFeasibleRepaired`, `persistencyDualObj`.

## Formalization notes

1. Proposition `\label{prop:persistency}` writes the covariance matrix `\boldsymbol{\Sigma}` in
   the `(2, 2)` moment block; for nonzero mean `\boldsymbol{\mu} \ne 0`, feasibility requires the
   raw second-moment matrix `E[z zᵀ] = Cov(z) + \mu \muᵀ`
   (`persistency_bound_le_cov_add_outer`, `persistency_covMatrix_infeasible_counterexample`).
   In `\eqref{eq:min-max}`, `\bar{h}(0, \boldsymbol{\Sigma}_e)` is evaluated at zero mean where
   `E[z_e z_eᵀ] = Cov(z_e)` (`persistency_bound_le_zero_mean`).
-/

public section

open scoped Matrix NNReal ENNReal RealInnerProductSpace
open MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2306_02223

/-! ### 1. Persistency moment semidefinite relaxation -/

section PersistencyMomentSDP

/-- Symmetric block moment matrix `[[1, μᵀ, pᵀ], [μ, S, Yᵀ], [p, Y, X]]` on `Unit ⊕ n ⊕ n`
used in the persistency semidefinite relaxation. -/
def persistencyMomentMatrix {n : Type*} (μ : n → ℝ) (S : Matrix n n ℝ)
    (p : n → ℝ) (Y X : Matrix n n ℝ) : Matrix (Unit ⊕ n ⊕ n) (Unit ⊕ n ⊕ n) ℝ :=
  Matrix.of fun a b ↦ match a, b with
    | .inl (), .inl () => 1 | .inl (), .inr (.inl j) => μ j | .inl (), .inr (.inr j) => p j
    | .inr (.inl i), .inl () => μ i | .inr (.inl i), .inr (.inl j) => S i j
    | .inr (.inl i), .inr (.inr j) => Y j i | .inr (.inr i), .inl () => p i
    | .inr (.inr i), .inr (.inl j) => Y i j | .inr (.inr i), .inr (.inr j) => X i j

lemma persistencyMomentMatrix_def {n : Type*} (μ : n → ℝ) (S : Matrix n n ℝ)
    (p : n → ℝ) (Y X : Matrix n n ℝ) :
    persistencyMomentMatrix μ S p Y X = Matrix.of fun a b ↦ match a, b with
      | .inl (), .inl () => 1 | .inl (), .inr (.inl j) => μ j | .inl (), .inr (.inr j) => p j
      | .inr (.inl i), .inl () => μ i | .inr (.inl i), .inr (.inl j) => S i j
      | .inr (.inl i), .inr (.inr j) => Y j i | .inr (.inr i), .inl () => p i
      | .inr (.inr i), .inr (.inl j) => Y i j | .inr (.inr i), .inr (.inr j) => X i j := by rfl

section MomentEntries
variable {n : Type*} (μ : n → ℝ) (S : Matrix n n ℝ) (p : n → ℝ) (Y X : Matrix n n ℝ)
@[simp, grind =] lemma persistencyMomentMatrix_inl_inl :
    persistencyMomentMatrix μ S p Y X (.inl ()) (.inl ()) = 1 := by rfl
@[simp, grind =] lemma persistencyMomentMatrix_inl_inr_inl (j : n) :
    persistencyMomentMatrix μ S p Y X (.inl ()) (.inr (.inl j)) = μ j := by rfl
@[simp, grind =] lemma persistencyMomentMatrix_inl_inr_inr (j : n) :
    persistencyMomentMatrix μ S p Y X (.inl ()) (.inr (.inr j)) = p j := by rfl
@[simp, grind =] lemma persistencyMomentMatrix_inr_inl_inl (i : n) :
    persistencyMomentMatrix μ S p Y X (.inr (.inl i)) (.inl ()) = μ i := by rfl
@[simp, grind =] lemma persistencyMomentMatrix_inr_inl_inr_inl (i j : n) :
    persistencyMomentMatrix μ S p Y X (.inr (.inl i)) (.inr (.inl j)) = S i j := by rfl
@[simp, grind =] lemma persistencyMomentMatrix_inr_inl_inr_inr (i j : n) :
    persistencyMomentMatrix μ S p Y X (.inr (.inl i)) (.inr (.inr j)) = Y j i := by rfl
@[simp, grind =] lemma persistencyMomentMatrix_inr_inr_inl (i : n) :
    persistencyMomentMatrix μ S p Y X (.inr (.inr i)) (.inl ()) = p i := by rfl
@[simp, grind =] lemma persistencyMomentMatrix_inr_inr_inr_inl (i j : n) :
    persistencyMomentMatrix μ S p Y X (.inr (.inr i)) (.inr (.inl j)) = Y i j := by rfl
@[simp, grind =] lemma persistencyMomentMatrix_inr_inr_inr_inr (i j : n) :
    persistencyMomentMatrix μ S p Y X (.inr (.inr i)) (.inr (.inr j)) = X i j := by rfl
end MomentEntries

/-- Symmetry of `persistencyMomentMatrix μ S p Y X` when `S` and `X` are symmetric. -/
theorem isSymm_persistencyMomentMatrix {n : Type*} {μ : n → ℝ} {S : Matrix n n ℝ}
    (p : n → ℝ) (Y : Matrix n n ℝ) {X : Matrix n n ℝ} (hS : S.IsSymm) (hX : X.IsSymm) :
    (persistencyMomentMatrix μ S p Y X).IsSymm := by
  ext a b
  rcases a with ⟨⟨⟩⟩ | (i | i) <;> rcases b with ⟨⟨⟩⟩ | (j | j) <;>
    first | (simp; done) | exact congrFun (congrFun hS i) j | exact congrFun (congrFun hX i) j

/-- Feasibility predicate for the persistency moment semidefinite relaxation: `Aᵀ p = b`,
`(Aᵀ X A)_{ii} = b_i²`, `p ≥ 0`, `X ≥ 0` entrywise, and block moment positive semidefiniteness. -/
def PersistencyMomentFeasible {m n : Type*} [Fintype n] (A : Matrix n m ℝ)
    (b : m → ℝ) (μ : n → ℝ) (S : Matrix n n ℝ) (p : n → ℝ) (Y X : Matrix n n ℝ) : Prop :=
  Aᵀ *ᵥ p = b ∧ (∀ i : m, (Aᵀ * X * A) i i = b i ^ 2) ∧
    (∀ j : n, 0 ≤ p j) ∧ (∀ i j : n, 0 ≤ X i j) ∧ (persistencyMomentMatrix μ S p Y X).PosSemidef

lemma persistencyMomentFeasible_def {m n : Type*} [Fintype n] (A : Matrix n m ℝ)
    (b : m → ℝ) (μ : n → ℝ) (S : Matrix n n ℝ) (p : n → ℝ) (Y X : Matrix n n ℝ) :
    PersistencyMomentFeasible A b μ S p Y X = (Aᵀ *ᵥ p = b ∧ (∀ i : m, (Aᵀ * X * A) i i = b i ^ 2) ∧
      (∀ j : n, 0 ≤ p j) ∧ (∀ i j : n, 0 ≤ X i j) ∧
      (persistencyMomentMatrix μ S p Y X).PosSemidef) := by rfl

@[simp, grind =] lemma persistencyMomentFeasible_iff {m n : Type*} [Fintype n]
    {A : Matrix n m ℝ} {b : m → ℝ} {μ : n → ℝ} {S : Matrix n n ℝ} {p : n → ℝ} {Y X : Matrix n n ℝ} :
    PersistencyMomentFeasible A b μ S p Y X ↔ Aᵀ *ᵥ p = b ∧ (∀ i : m, (Aᵀ * X * A) i i = b i ^ 2) ∧
      (∀ j : n, 0 ≤ p j) ∧ (∀ i j : n, 0 ≤ X i j) ∧
      (persistencyMomentMatrix μ S p Y X).PosSemidef := .rfl

/-- Optimal value `sSup {Y.trace | PersistencyMomentFeasible A b μ S p Y X}` of the persistency
moment semidefinite relaxation. -/
noncomputable def persistencyBound {m n : Type*} [Fintype n]
    (A : Matrix n m ℝ) (b : m → ℝ) (μ : n → ℝ) (S : Matrix n n ℝ) : ℝ :=
  sSup {v : ℝ | ∃ p Y X, PersistencyMomentFeasible A b μ S p Y X ∧ Y.trace = v}

lemma persistencyBound_def {m n : Type*} [Fintype n]
    (A : Matrix n m ℝ) (b : m → ℝ) (μ : n → ℝ) (S : Matrix n n ℝ) :
    persistencyBound A b μ S =
      sSup {v : ℝ | ∃ p Y X, PersistencyMomentFeasible A b μ S p Y X ∧ Y.trace = v} := by rfl

@[simp, grind =] lemma persistencyBound_apply {m n : Type*} [Fintype n]
    (A : Matrix n m ℝ) (b : m → ℝ) (μ : n → ℝ) (S : Matrix n n ℝ) :
    persistencyBound A b μ S =
      sSup {v : ℝ | ∃ p Y X, PersistencyMomentFeasible A b μ S p Y X ∧ Y.trace = v} := by rfl

private lemma posSemidef_quad_add_sub_abs_le {m : Type*} [Finite m] {Q : Matrix m m ℝ}
    (hQ : Q.PosSemidef) (i j : m) : |Q i j| ≤ (Q i i + Q j j) / 2 := by
  classical
  let _ := Fintype.ofFinite m
  have h1 := hQ.dotProduct_mulVec_nonneg (Pi.single i (1 : ℝ) + Pi.single j (1 : ℝ))
  have h2 := hQ.dotProduct_mulVec_nonneg (Pi.single i (1 : ℝ) - Pi.single j (1 : ℝ))
  have hsym : Q j i = Q i j := by
    simpa only [Matrix.conjTranspose_apply, star_trivial] using congrFun (congrFun hQ.1 i) j
  simp only [star_trivial, dotProduct, Matrix.mulVec, Pi.add_apply, Pi.sub_apply,
    Pi.single_apply, add_mul, sub_mul, mul_add, mul_sub, ite_mul, one_mul, zero_mul,
    mul_ite, mul_one, mul_zero, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hsym] at h1 h2
  rw [abs_le]; constructor <;> linarith

private lemma diag_le_quad_of_nonneg_of_le_mulVec {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix n m ℝ} {X : Matrix n n ℝ} (hX_nn : ∀ r s, 0 ≤ X r s)
    {u : m → ℝ} {k : n} (hk1 : 1 ≤ (A *ᵥ u) k) (hu0 : ∀ r, 0 ≤ (A *ᵥ u) r) :
    X k k ≤ u ⬝ᵥ (Aᵀ * X * A) *ᵥ u := by
  have hXkk : 0 ≤ X k k := hX_nn k k
  have hterm : X k k ≤ (A *ᵥ u) k * (X k k * (A *ᵥ u) k) :=
    (le_mul_of_one_le_right hXkk hk1).trans
      (le_mul_of_one_le_left (mul_nonneg hXkk (hu0 k)) hk1)
  have hrow : X k k * (A *ᵥ u) k ≤ ∑ s : n, X k s * (A *ᵥ u) s :=
    Finset.single_le_sum (fun s _ ↦ mul_nonneg (hX_nn k s) (hu0 s)) (Finset.mem_univ k)
  have hcol : (A *ᵥ u) k * (∑ s : n, X k s * (A *ᵥ u) s) ≤
      ∑ r : n, (A *ᵥ u) r * ∑ s : n, X r s * (A *ᵥ u) s :=
    Finset.single_le_sum (fun r _ ↦ mul_nonneg (hu0 r)
      (Finset.sum_nonneg fun s _ ↦ mul_nonneg (hX_nn r s) (hu0 s))) (Finset.mem_univ k)
  have hle1 : X k k ≤ (A *ᵥ u) ⬝ᵥ X *ᵥ (A *ᵥ u) :=
    hterm.trans ((mul_le_mul_of_nonneg_left hrow (hu0 k)).trans hcol)
  have hquad : (A *ᵥ u) ⬝ᵥ X *ᵥ (A *ᵥ u) = u ⬝ᵥ (Aᵀ * X * A) *ᵥ u := by
    calc (A *ᵥ u) ⬝ᵥ X *ᵥ (A *ᵥ u)
      _ = (u ᵥ* Aᵀ) ⬝ᵥ (X *ᵥ (A *ᵥ u)) := by
          rw [← Matrix.mulVec_transpose Aᵀ u, Matrix.transpose_transpose]
      _ = u ⬝ᵥ (Aᵀ *ᵥ (X *ᵥ (A *ᵥ u))) := (Matrix.dotProduct_mulVec u Aᵀ _).symm
      _ = u ⬝ᵥ (Aᵀ * X * A) *ᵥ u := by simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  exact hquad ▸ hle1

/-- Under complete recourse, the objective value set of the persistency moment semidefinite
relaxation is bounded above. -/
theorem bddAbove_persistencyBound {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix n m ℝ} (hcr : IsCompleteRecourse A)
    (b : m → ℝ) (μ : n → ℝ) (S : Matrix n n ℝ) :
    BddAbove {v : ℝ | ∃ p Y X, PersistencyMomentFeasible A b μ S p Y X ∧ Y.trace = v} := by
  classical
  choose y hy using fun k : n ↦ hcr (WithLp.toLp 2 (Pi.single k (1 : ℝ)))
  let C : n → ℝ := fun k ↦
    ∑ i : m, ∑ j : m, |y k i| * ((b i ^ 2 + b j ^ 2) / 2) * |y k j|
  refine ⟨∑ k : n, (S k k + C k) / 2, ?_⟩
  rintro _ ⟨p, Y, X, ⟨_, hAXA, _, hX_nn, hM_psd⟩, rfl⟩
  have hX_psd : X.PosSemidef := by
    simpa only [show (persistencyMomentMatrix μ S p Y X).submatrix
        (Sum.inr ∘ Sum.inr) (Sum.inr ∘ Sum.inr) = X from by ext i j; simp] using
      hM_psd.submatrix (Sum.inr ∘ Sum.inr)
  let Q : Matrix m m ℝ := Aᵀ * X * A
  have hQ_psd : Q.PosSemidef := by
    simpa only [Q, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hX_psd.conjTranspose_mul_mul_same A
  have hQ_bound (i j : m) : |Q i j| ≤ (b i ^ 2 + b j ^ 2) / 2 := by
    simpa only [Q, hAXA i, hAXA j] using posSemidef_quad_add_sub_abs_le hQ_psd i j
  have hX_diag (k : n) : X k k ≤ C k := by
    have hk1 : 1 ≤ (A *ᵥ y k) k := by simpa using (hy k).le_mulVec k
    have hu0 : ∀ r : n, 0 ≤ (A *ᵥ y k) r := fun r ↦
      le_trans (by simp [Pi.single_apply]; split_ifs <;> norm_num) ((hy k).le_mulVec r)
    refine (diag_le_quad_of_nonneg_of_le_mulVec hX_nn hk1 hu0).trans ?_
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, C]
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    calc y k i * (Q i j * y k j) ≤ |y k i * (Q i j * y k j)| := le_abs_self _
      _ = |y k i| * |Q i j| * |y k j| := by rw [abs_mul, abs_mul]; ring
      _ ≤ |y k i| * ((b i ^ 2 + b j ^ 2) / 2) * |y k j| := by gcongr; exact hQ_bound i j
  have hY_diag (k : n) : Y k k ≤ (S k k + X k k) / 2 := by
    let v : Unit ⊕ n ⊕ n → ℝ :=
      Sum.elim (fun _ ↦ 0) (Sum.elim (Pi.single k 1) (-Pi.single k 1))
    have hv := hM_psd.dotProduct_mulVec_nonneg v
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Finset.univ_unique,
      PUnit.default_eq_unit, Finset.sum_singleton, v, Sum.elim_inl, Sum.elim_inr,
      Pi.neg_apply, Pi.single_apply, zero_mul, mul_zero, zero_add, ite_mul, one_mul,
      neg_mul, mul_ite, mul_one, mul_neg, Finset.sum_neg_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      persistencyMomentMatrix_inr_inl_inr_inl, persistencyMomentMatrix_inr_inl_inr_inr,
      persistencyMomentMatrix_inr_inr_inr_inl, persistencyMomentMatrix_inr_inr_inr_inr] at hv
    linarith
  simp only [Matrix.trace, Matrix.diag_apply]
  exact Finset.sum_le_sum fun k _ ↦ by linarith [hY_diag k, hX_diag k]

private lemma sum_sq_le_card_mul_max_sq {n : Type*} [Fintype n] {u : n → ℝ} {R : ℝ}
    (hu : ‖u‖ ≤ R) : ∑ i : n, u i ^ 2 ≤ (√(Fintype.card n : ℝ) * max R 0) ^ 2 := by
  have hcoord (i : n) : u i ^ 2 ≤ (max R 0) ^ 2 := by
    have hi : |u i| ≤ max R 0 :=
      (Real.norm_eq_abs _ ▸ norm_le_pi_norm u i).trans (hu.trans (le_max_left R 0))
    rw [← sq_abs (u i)]; exact sq_le_sq' (by linarith [abs_nonneg (u i)]) hi
  calc ∑ i : n, u i ^ 2 ≤ ∑ _i : n, (max R 0) ^ 2 := Finset.sum_le_sum fun i _ ↦ hcoord i
    _ = (√(Fintype.card n : ℝ) * max R 0) ^ 2 := by
        simp [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]

private lemma memLp_two_unit_sum_sum {n Ω : Type*} [Fintype n] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → EuclideanSpace ℝ n} (hZ : MemLp Z 2 P)
    {g : EuclideanSpace ℝ n → (n → ℝ)} (hg_meas : Measurable g)
    {R : ℝ} (hg_bound : ∀ z, ‖g z‖ ≤ R) :
    MemLp (fun ω ↦ WithLp.toLp 2 (Sum.elim (fun _ : Unit ↦ (1 : ℝ))
      (Sum.elim (Z ω).ofLp (g (Z ω))))) 2 P := by
  let W : Ω → EuclideanSpace ℝ (Unit ⊕ n ⊕ n) := fun ω ↦
    WithLp.toLp 2 (Sum.elim (fun _ : Unit ↦ (1 : ℝ)) (Sum.elim (Z ω).ofLp (g (Z ω))))
  have hW_meas : AEStronglyMeasurable W P := by
    have hcoord : Measurable (fun z : EuclideanSpace ℝ n ↦
        Sum.elim (fun _ : Unit ↦ (1 : ℝ)) (Sum.elim z.ofLp (g z))) :=
      measurable_pi_iff.mpr fun idx ↦ match idx with
        | .inl () => measurable_const
        | .inr (.inl i) => ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _)).measurable
        | .inr (.inr i) => (measurable_pi_apply i).comp hg_meas
    exact (((PiLp.continuous_toLp 2 (fun _ ↦ ℝ)).measurable.comp hcoord).comp_aemeasurable
      hZ.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
  let C : ℝ := 1 + √(Fintype.card n : ℝ) * max R 0
  refine ((memLp_const C).add hZ.norm).mono' hW_meas (Filter.Eventually.of_forall fun ω ↦ ?_)
  have hnorm_sq : ‖W ω‖ ^ 2 ≤ (C + ‖Z ω‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, Finset.univ_unique,
      PUnit.default_eq_unit, Finset.sum_singleton, Fintype.sum_sum_type]
    simp only [W, Sum.elim_inl, Sum.elim_inr, Real.norm_eq_abs, sq_abs, one_pow]
    have hZ_sq : ∑ i : n, (Z ω).ofLp i ^ 2 = ‖Z ω‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs]
    rw [hZ_sq]
    calc 1 + (‖Z ω‖ ^ 2 + ∑ i : n, g (Z ω) i ^ 2)
      _ ≤ 1 + (‖Z ω‖ ^ 2 + (√(Fintype.card n : ℝ) * max R 0) ^ 2) := by
          gcongr; exact sum_sq_le_card_mul_max_sq (hg_bound (Z ω))
      _ ≤ (C + ‖Z ω‖) ^ 2 := by
          refine sub_nonneg.mp ?_
          have hdiff : (C + ‖Z ω‖) ^ 2 -
              (1 + (‖Z ω‖ ^ 2 + (√(Fintype.card n : ℝ) * max R 0) ^ 2)) =
              2 * (√(Fintype.card n : ℝ) * max R 0) + 2 * ‖Z ω‖ +
                2 * (√(Fintype.card n : ℝ) * max R 0) * ‖Z ω‖ := by dsimp only [C]; ring
          rw [hdiff]; positivity
  have hC0 : 0 ≤ C := by positivity
  exact le_of_sq_le_sq hnorm_sq (add_nonneg hC0 (norm_nonneg _))

/-- Existence of a feasible persistency moment witness attaining the expected recourse value
`∫ ω, recourseValue A b (Z ω) ∂P` for any square-integrable random vector `Z` under complete
recourse and dual feasibility. -/
theorem exists_persistencyMomentFeasible_of_memLp {m n Ω : Type*} [Fintype m] [Fintype n]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {A : Matrix n m ℝ} {b : m → ℝ}
    (hcr : IsCompleteRecourse A) (hd : (dualPolyhedron A b).Nonempty)
    {Z : Ω → EuclideanSpace ℝ n} (hZ : MemLp Z 2 P) :
    ∃ p Y X, PersistencyMomentFeasible A b (∫ ω, Z ω ∂P).ofLp
        (ProbabilityTheory.secondMomentMatrix P Z) p Y X ∧
      Y.trace = ∫ ω, recourseValue A b (Z ω) ∂P := by
  obtain ⟨w_sel, hw_meas, hw_prop⟩ := exists_measurable_dual_selector_id hcr hd
  obtain ⟨R, _, hR⟩ := exists_norm_le_of_mem_dualPolyhedron hcr b
  have hw_bound : ∀ z : EuclideanSpace ℝ n, ‖w_sel z‖ ≤ R := fun z ↦ hR (w_sel z) (hw_prop z).1
  let wVec : Ω → EuclideanSpace ℝ n := fun ω ↦ WithLp.toLp 2 (w_sel (Z ω))
  have hwVec_memLp : MemLp wVec 2 P := memLp_two_of_measurable_norm_le
    (f := fun z ↦ (WithLp.toLp 2 (w_sel z) : EuclideanSpace ℝ n))
    ((PiLp.continuous_toLp 2 (fun _ : n ↦ ℝ)).measurable.comp hw_meas)
    (fun z ↦ le_of_sq_le_sq (by
      rw [EuclideanSpace.norm_sq_eq]
      simpa only [WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs] using
        sum_sq_le_card_mul_max_sq (hw_bound z)) (by positivity))
    hZ.aestronglyMeasurable.aemeasurable
  let W : Ω → EuclideanSpace ℝ (Unit ⊕ n ⊕ n) := fun ω ↦
    WithLp.toLp 2 (Sum.elim (fun _ : Unit ↦ (1 : ℝ)) (Sum.elim (Z ω).ofLp (w_sel (Z ω))))
  have hM_psd : (ProbabilityTheory.secondMomentMatrix P W).PosSemidef :=
    ProbabilityTheory.posSemidef_secondMomentMatrix (memLp_two_unit_sum_sum hZ hw_meas hw_bound)
  let p : n → ℝ := fun j ↦ ∫ ω, w_sel (Z ω) j ∂P
  let Y : Matrix n n ℝ := Matrix.of fun i j ↦ ∫ ω, w_sel (Z ω) i * (Z ω).ofLp j ∂P
  let X : Matrix n n ℝ := ProbabilityTheory.secondMomentMatrix P wVec
  have hM_eq : persistencyMomentMatrix (∫ ω, Z ω ∂P).ofLp
      (ProbabilityTheory.secondMomentMatrix P Z) p Y X =
      ProbabilityTheory.secondMomentMatrix P W := by
    ext a b'
    rcases a with ⟨⟨⟩⟩ | (i | i) <;> rcases b' with ⟨⟨⟩⟩ | (j | j)
    · simp [W]
    · simp only [persistencyMomentMatrix_inl_inr_inl, secondMomentMatrix_apply, W,
        Sum.elim_inl, Sum.elim_inr, one_mul]
      exact ((EuclideanSpace.proj (𝕜 := ℝ) j).integral_comp_comm (hZ.integrable one_le_two)).symm
    · simp [p, W]
    · simp only [persistencyMomentMatrix_inr_inl_inl, secondMomentMatrix_apply, W,
        Sum.elim_inr, Sum.elim_inl, mul_one]
      exact ((EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm (hZ.integrable one_le_two)).symm
    · simp [W]
    · simp only [persistencyMomentMatrix_inr_inl_inr_inr, Y, Matrix.of_apply,
        secondMomentMatrix_apply, W, Sum.elim_inr]
      exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ mul_comm _ _)
    · simp [p, W]
    · simp [Y, W]
    · simp [X, wVec, W]
  have hw_coord (j : n) : MemLp (fun ω ↦ w_sel (Z ω) j) 2 P := by
    simpa only [Function.comp_def, EuclideanSpace.coe_proj, wVec, WithLp.ofLp_toLp] using
      (EuclideanSpace.proj (𝕜 := ℝ) j).comp_memLp' hwVec_memLp
  have hp_eq : Aᵀ *ᵥ p = b := by
    ext i; simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, p]
    calc ∑ j : n, A j i * ∫ ω, w_sel (Z ω) j ∂P
      _ = ∑ j : n, ∫ ω, A j i * w_sel (Z ω) j ∂P :=
          Finset.sum_congr rfl fun j _ ↦ (integral_const_mul _ _).symm
      _ = ∫ ω, ∑ j : n, A j i * w_sel (Z ω) j ∂P := (integral_finsetSum Finset.univ fun j _ ↦
          ((hw_coord j).integrable one_le_two).const_mul (A j i)).symm
      _ = ∫ _ω, b i ∂P := integral_congr_ae (Filter.Eventually.of_forall fun ω ↦
          congrFun (hw_prop (Z ω)).1.transpose_mulVec_eq i)
      _ = b i := by simp
  have hAXA_eq (i : m) : (Aᵀ * X * A) i i = b i ^ 2 := by
    let col : n → ℝ := fun j ↦ A j i
    have hX_sym (k j : n) : X j k = X k j := by
      simp only [X, secondMomentMatrix_apply]
      exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ mul_comm _ _)
    have hquad : (Aᵀ * X * A) i i = col ⬝ᵥ X *ᵥ col := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec, col]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [hX_sym k j]; ring
    rw [hquad, ProbabilityTheory.dotProduct_secondMomentMatrix_mulVec hwVec_memLp col]
    calc ∫ ω, (col ⬝ᵥ (wVec ω).ofLp) ^ 2 ∂P
      _ = ∫ _ω, b i ^ 2 ∂P := integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by
          have hb := congrFun (hw_prop (Z ω)).1.transpose_mulVec_eq i
          simpa [col, wVec, Matrix.mulVec, dotProduct] using congrArg (· ^ 2) hb)
      _ = b i ^ 2 := by simp
  have hY_int (i : n) : Integrable (fun ω ↦ w_sel (Z ω) i * (Z ω).ofLp i) P :=
    (hw_coord i).integrable_mul (by
      simpa only [Function.comp_def, EuclideanSpace.coe_proj] using
        (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' hZ)
  have hY_tr : Y.trace = ∫ ω, recourseValue A b (Z ω) ∂P := by
    simp only [Matrix.trace, Matrix.diag_apply]
    calc ∑ i : n, Y i i
      _ = ∫ ω, ∑ i : n, w_sel (Z ω) i * (Z ω).ofLp i ∂P := by
          simpa only [Y, Matrix.of_apply] using
            (integral_finsetSum Finset.univ fun i _ ↦ hY_int i).symm
      _ = ∫ ω, recourseValue A b (Z ω) ∂P :=
          integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ (hw_prop (Z ω)).2)
  exact ⟨p, Y, X, ⟨hp_eq, hAXA_eq, fun j ↦ integral_nonneg fun ω ↦ (hw_prop (Z ω)).1.nonneg j,
    fun i j ↦ integral_nonneg fun ω ↦ mul_nonneg ((hw_prop (Z ω)).1.nonneg i)
      ((hw_prop (Z ω)).1.nonneg j), hM_eq.symm ▸ hM_psd⟩, hY_tr⟩

/-- Distributionally-robust persistency semidefinite upper bound: for any square-integrable
random vector `Z`, the expected recourse value is bounded above by `persistencyBound` evaluated
at the mean and raw second-moment matrix of `Z`. -/
theorem persistency_bound_le {m n Ω : Type*} [Fintype m] [Fintype n]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {A : Matrix n m ℝ} {b : m → ℝ}
    (hcr : IsCompleteRecourse A) (hd : (dualPolyhedron A b).Nonempty)
    {Z : Ω → EuclideanSpace ℝ n} (hZ : MemLp Z 2 P) :
    ∫ ω, recourseValue A b (Z ω) ∂P ≤
      persistencyBound A b (∫ ω, Z ω ∂P).ofLp (ProbabilityTheory.secondMomentMatrix P Z) := by
  obtain ⟨p, Y, X, hfeas, htr⟩ := exists_persistencyMomentFeasible_of_memLp hcr hd hZ
  rw [← htr, persistencyBound_apply]
  exact le_csSup (bddAbove_persistencyBound hcr _ _ _) ⟨p, Y, X, hfeas, rfl⟩

/-- Explicit covariance plus mean-outer-product form of the persistency semidefinite upper bound
for square-integrable random vectors with arbitrary mean. -/
theorem persistency_bound_le_cov_add_outer {m n Ω : Type*} [Fintype m] [Fintype n]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {A : Matrix n m ℝ} {b : m → ℝ}
    (hcr : IsCompleteRecourse A) (hd : (dualPolyhedron A b).Nonempty)
    {Z : Ω → EuclideanSpace ℝ n} (hZ : MemLp Z 2 P) :
    ∫ ω, recourseValue A b (Z ω) ∂P ≤
      persistencyBound A b (∫ ω, Z ω ∂P).ofLp
        (TauCeti.covMatrix (P.map Z) +
          Matrix.vecMulVec (∫ ω, Z ω ∂P).ofLp (∫ ω, Z ω ∂P).ofLp) := by
  rw [← ProbabilityTheory.secondMomentMatrix_eq_covMatrix_add_outer hZ]
  exact persistency_bound_le hcr hd hZ

/-- Zero-mean persistency semidefinite upper bound: when `∫ ω, Z ω ∂P = 0`, the expected recourse
value is bounded above by `persistencyBound A b 0 (TauCeti.covMatrix (P.map Z))`. -/
theorem persistency_bound_le_zero_mean {m n Ω : Type*} [Fintype m] [Fintype n]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {A : Matrix n m ℝ} {b : m → ℝ}
    (hcr : IsCompleteRecourse A) (hd : (dualPolyhedron A b).Nonempty)
    {Z : Ω → EuclideanSpace ℝ n} (hZ : MemLp Z 2 P) (hmean : ∫ ω, Z ω ∂P = 0) :
    ∫ ω, recourseValue A b (Z ω) ∂P ≤
      persistencyBound A b 0 (TauCeti.covMatrix (P.map Z)) := by
  have hsm : ProbabilityTheory.secondMomentMatrix P Z = TauCeti.covMatrix (P.map Z) := by
    rw [ProbabilityTheory.secondMomentMatrix_eq_covMatrix_add_outer hZ, hmean,
      WithLp.ofLp_zero, Matrix.vecMulVec_zero, add_zero]
  simpa only [hmean, WithLp.ofLp_zero, hsm] using persistency_bound_le hcr hd hZ

/-- Distribution-free persistency bound on the expected recourse approximation error: for
integrable `Z₀, Z₁` and a zero-mean square-integrable residual `Zₑ =ᵐ[P] Z₀ - Z₁`, the absolute
difference between expected recourse values under `μ + Z₁` and `μ + Z₀` is bounded by
`persistencyBound A b 0 (TauCeti.covMatrix (P.map Zₑ))` without a `max` operator. -/
theorem abs_integral_recourseValue_sub_le_persistencyBound {m n Ω : Type*}
    [Fintype m] [Fintype n] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {A : Matrix n m ℝ} {b : m → ℝ}
    (hcr : IsCompleteRecourse A) (hd : (dualPolyhedron A b).Nonempty)
    (μ : EuclideanSpace ℝ n) {Z₀ Z₁ Zₑ : Ω → EuclideanSpace ℝ n}
    (hZ₀ : Integrable Z₀ P) (hZ₁ : Integrable Z₁ P)
    (hZe_lp : MemLp Zₑ 2 P) (hZe : Zₑ =ᵐ[P] Z₀ - Z₁) (hmean : ∫ ω, Zₑ ω ∂P = 0) :
    |∫ ω, recourseValue A b (μ + Z₁ ω) ∂P - ∫ ω, recourseValue A b (μ + Z₀ ω) ∂P| ≤
      persistencyBound A b 0 (TauCeti.covMatrix (P.map Zₑ)) := by
  have hmax := abs_integral_recourseValue_sub_le hcr hd μ hZ₀ hZ₁ hZe
  have hpos := persistency_bound_le_zero_mean hcr hd hZe_lp hmean
  have hneg_mean : ∫ ω, (-Zₑ) ω ∂P = 0 := by
    simp only [Pi.neg_apply, integral_neg, hmean, neg_zero]
  have hcov_eq : TauCeti.covMatrix (P.map (-Zₑ)) = TauCeti.covMatrix (P.map Zₑ) := by
    have hsm₁ : ProbabilityTheory.secondMomentMatrix P Zₑ = TauCeti.covMatrix (P.map Zₑ) := by
      rw [ProbabilityTheory.secondMomentMatrix_eq_covMatrix_add_outer hZe_lp, hmean,
        WithLp.ofLp_zero, Matrix.vecMulVec_zero, add_zero]
    have hsm₂ : ProbabilityTheory.secondMomentMatrix P (-Zₑ) =
        TauCeti.covMatrix (P.map (-Zₑ)) := by
      rw [ProbabilityTheory.secondMomentMatrix_eq_covMatrix_add_outer hZe_lp.neg, hneg_mean,
        WithLp.ofLp_zero, Matrix.vecMulVec_zero, add_zero]
    rw [← hsm₁, ← hsm₂]
    ext i j
    simp [ProbabilityTheory.secondMomentMatrix_apply]
  have hneg : ∫ ω, recourseValue A b (-Zₑ ω) ∂P ≤
      persistencyBound A b 0 (TauCeti.covMatrix (P.map Zₑ)) := by
    simpa only [Pi.neg_apply, hcov_eq] using
      persistency_bound_le_zero_mean hcr hd hZe_lp.neg hneg_mean
  exact hmax.trans (max_le hpos hneg)

/-- Counterexample showing that substituting the centered covariance matrix in place of the raw
second-moment matrix in `PersistencyMomentFeasible` makes the relaxation infeasible for nonzero
mean: on `Fin 1` with `A = 1`, `b = ![1]`, and `Z ∈ {1/2, 3/2}` equiprobable, complete recourse
and dual feasibility hold and the expected recourse value is `1`, while `(![1], (1/4) • 1)` has
no feasible moment witness. -/
theorem persistency_covMatrix_infeasible_counterexample :
    ∃ P : Measure (EuclideanSpace ℝ (Fin 1)),
      IsProbabilityMeasure P ∧ MemLp id 2 P ∧
      IsCompleteRecourse (1 : Matrix (Fin 1) (Fin 1) ℝ) ∧
      (dualPolyhedron (1 : Matrix (Fin 1) (Fin 1) ℝ) ![1]).Nonempty ∧
      (∫ z, z ∂P).ofLp = ![1] ∧
      TauCeti.covMatrix P = (1 / 4 : ℝ) • 1 ∧
      (∀ p Y X, ¬ PersistencyMomentFeasible (1 : Matrix (Fin 1) (Fin 1) ℝ) ![1]
        (fun _ ↦ 1) (TauCeti.covMatrix P) p Y X) ∧
      ∫ z, recourseValue (1 : Matrix (Fin 1) (Fin 1) ℝ) ![1] z ∂P = 1 := by
  let z₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1 / 2]
  let z₂ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![3 / 2]
  let P : Measure (EuclideanSpace ℝ (Fin 1)) :=
    (2⁻¹ : ℝ≥0∞) • Measure.dirac z₁ + (2⁻¹ : ℝ≥0∞) • Measure.dirac z₂
  have hP_prob : IsProbabilityMeasure P := ⟨by
    simp only [P, add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
    exact ENNReal.inv_two_add_inv_two⟩
  have hfin₁ : IsFiniteMeasure ((2⁻¹ : ℝ≥0∞) • Measure.dirac z₁) := ⟨by simp⟩
  have hfin₂ : IsFiniteMeasure ((2⁻¹ : ℝ≥0∞) • Measure.dirac z₂) := ⟨by simp⟩
  have hint_fn {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      (f : EuclideanSpace ℝ (Fin 1) → E) :
      ∫ z, f z ∂P = (2⁻¹ : ℝ) • f z₁ + (2⁻¹ : ℝ) • f z₂ := by
    have h1 : Integrable f ((2⁻¹ : ℝ≥0∞) • Measure.dirac z₁) :=
      (integrable_dirac (a := z₁) (f := f) (by simp)).smul_measure (by simp)
    have h2 : Integrable f ((2⁻¹ : ℝ≥0∞) • Measure.dirac z₂) :=
      (integrable_dirac (a := z₂) (f := f) (by simp)).smul_measure (by simp)
    dsimp only [P]
    rw [integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac]
    simp [ENNReal.toReal_inv]
  have hid_memLp : MemLp id 2 P := by
    rw [memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id]
    exact Integrable.add_measure
      ((integrable_dirac (a := z₁) (by simp)).smul_measure (by simp))
      ((integrable_dirac (a := z₂) (by simp)).smul_measure (by simp))
  have hcr : IsCompleteRecourse (1 : Matrix (Fin 1) (Fin 1) ℝ) := fun z ↦
    ⟨z.ofLp, by simp [mem_recoursePrimalFeasible_iff]⟩
  have hd : (dualPolyhedron (1 : Matrix (Fin 1) (Fin 1) ℝ) ![1]).Nonempty :=
    ⟨![1], by simp [mem_dualPolyhedron_iff]⟩
  have hmean : (∫ z, z ∂P).ofLp = ![1] := by
    ext i; fin_cases i
    rw [hint_fn (fun z : EuclideanSpace ℝ (Fin 1) ↦ z)]; simp [z₁, z₂]; norm_num
  have hcov : TauCeti.covMatrix P = (1 / 4 : ℝ) • 1 := by
    ext i j; fin_cases i; fin_cases j; dsimp
    have hm0 : ∫ z : EuclideanSpace ℝ (Fin 1), z 0 ∂P = 1 := by
      rw [hint_fn (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0)]; simp [z₁, z₂]; norm_num
    have hsq0 : ∫ z : EuclideanSpace ℝ (Fin 1), z 0 * z 0 ∂P = 5 / 4 := by
      rw [hint_fn (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0 * z 0)]; simp [z₁, z₂]; norm_num
    have hcoord : MemLp (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) 2 P := by
      simpa only [Function.comp_def, id_eq, EuclideanSpace.coe_proj] using
        (EuclideanSpace.proj (𝕜 := ℝ) 0).comp_memLp' hid_memLp
    rw [TauCeti.covMatrix_apply, covariance_eq_sub hcoord hcoord]
    change (∫ z : EuclideanSpace ℝ (Fin 1), z 0 * z 0 ∂P) -
      (∫ z : EuclideanSpace ℝ (Fin 1), z 0 ∂P) * (∫ z : EuclideanSpace ℝ (Fin 1), z 0 ∂P) = _
    rw [hm0, hsq0]; norm_num
  have hinfeas : ∀ p Y X, ¬ PersistencyMomentFeasible (1 : Matrix (Fin 1) (Fin 1) ℝ) ![1]
      (fun _ ↦ 1) (TauCeti.covMatrix P) p Y X := by
    rintro p Y X ⟨_, _, _, _, hM⟩
    let v : Unit ⊕ Fin 1 ⊕ Fin 1 → ℝ :=
      Sum.elim (fun _ ↦ 1) (Sum.elim (fun _ ↦ -1) (fun _ ↦ 0))
    have hv := hM.dotProduct_mulVec_nonneg v
    rw [hcov] at hv
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Finset.univ_unique,
      PUnit.default_eq_unit, Finset.sum_singleton, v, Sum.elim_inl, Sum.elim_inr,
      persistencyMomentMatrix_inl_inl, persistencyMomentMatrix_inl_inr_inl,
      persistencyMomentMatrix_inr_inl_inl, persistencyMomentMatrix_inr_inl_inr_inl,
      Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, mul_zero, add_zero, zero_mul]
      at hv
    norm_num at hv
  have hval : ∫ z, recourseValue (1 : Matrix (Fin 1) (Fin 1) ℝ) ![1] z ∂P = 1 := by
    have hrec (z : EuclideanSpace ℝ (Fin 1)) :
        recourseValue (1 : Matrix (Fin 1) (Fin 1) ℝ) ![1] z = z.ofLp 0 := by
      have hpoly : dualPolyhedron (1 : Matrix (Fin 1) (Fin 1) ℝ) ![1] = {![1]} := by
        ext w
        simp only [mem_dualPolyhedron_iff, LinearProgramming.isUnrestrictedIneqDualFeasible_iff,
          Matrix.transpose_one, Matrix.one_mulVec, Set.mem_singleton_iff]
        exact ⟨fun ⟨hw, _⟩ ↦ hw, fun hw ↦ ⟨hw, fun i ↦ by fin_cases i; simp [hw]⟩⟩
      rw [recourseValue_apply, hpoly, Set.image_singleton, csSup_singleton,
        recourseDualObj_apply]
      simp [dotProduct]
    simp_rw [hrec]
    rw [hint_fn (fun z : EuclideanSpace ℝ (Fin 1) ↦ z.ofLp 0)]; simp [z₁, z₂]; norm_num
  exact ⟨P, hP_prob, hid_memLp, hcr, hd, hmean, hcov, hinfeas, hval⟩

end PersistencyMomentSDP

/-! ### 2. Entrywise nonnegative symmetric cone, spectral low-rank characterization, and dual SDP -/

section NonnegSymmConeAndPPCA

/-- Entrywise nonnegative symmetric proper cone `{X | ∀ i j, 0 ≤ X.toMatrix i j}` in
`Matrix.SymmFrobenius n`. -/
noncomputable def nonnegSymmCone (n : Type*) [Fintype n] :
    ProperCone ℝ (Matrix.SymmFrobenius n) where
  carrier := {X | ∀ i j, 0 ≤ X.toMatrix i j}
  add_mem' {X Y} hX hY i j := by
    simp only [Set.mem_ofPred_eq, map_add, Matrix.add_apply] at hX hY ⊢
    exact add_nonneg (hX i j) (hY i j)
  zero_mem' i j := by simp
  smul_mem' c {X} hX i j := by
    simp only [Set.mem_ofPred_eq] at hX ⊢
    change 0 ≤ ((c : ℝ) • X).toMatrix i j
    rw [map_smul, Matrix.smul_apply]; exact mul_nonneg c.2 (hX i j)
  isClosed' := by
    rw [show {X : Matrix.SymmFrobenius n | ∀ i j, 0 ≤ X.toMatrix i j} =
        ⋂ i, ⋂ j, {X : Matrix.SymmFrobenius n | 0 ≤ X.toMatrix i j} by ext X; simp]
    exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
      isClosed_Ici.preimage (Matrix.SymmFrobenius.continuous_toMatrix_apply i j)

lemma nonnegSymmCone_def (n : Type*) [Fintype n] :
    (nonnegSymmCone n : Set (Matrix.SymmFrobenius n)) =
      {X | ∀ i j, 0 ≤ X.toMatrix i j} := by rfl

@[simp, grind =] lemma mem_nonnegSymmCone_iff {n : Type*} [Fintype n]
    {X : Matrix.SymmFrobenius n} :
    X ∈ nonnegSymmCone n ↔ ∀ i j, 0 ≤ X.toMatrix i j := .rfl

/-- `nonnegSymmCone n` coincides with its Frobenius inner dual cone in `Matrix.SymmFrobenius n`. -/
@[simp] theorem innerDual_nonnegSymmCone (n : Type*) [Fintype n] :
    ProperCone.innerDual (nonnegSymmCone n : Set (Matrix.SymmFrobenius n)) =
      nonnegSymmCone n := by
  classical
  ext X
  simp only [ProperCone.mem_innerDual, SetLike.mem_coe, mem_nonnegSymmCone_iff]
  refine ⟨fun h i j ↦ ?_, fun hX Y hY ↦ ?_⟩
  · have hE : Matrix.SymmFrobenius.symmSingle i j ∈ nonnegSymmCone n := fun k l ↦ by
      rw [Matrix.SymmFrobenius.toMatrix_symmSingle_apply]; split_ifs <;> norm_num
    have h0 := h hE
    by_cases hij : i = j
    · subst hij; simpa only [Matrix.SymmFrobenius.inner_symmSingle_self_left] using h0
    · rw [Matrix.SymmFrobenius.inner_symmSingle_left_of_ne hij] at h0; linarith
  · rw [Matrix.SymmFrobenius.inner_eq_sum]
    exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (hY i j) (hX i j)

/-- `nonnegSymmCone n` is self-dual in `Matrix.SymmFrobenius n`. -/
theorem isSelfDual_nonnegSymmCone (n : Type*) [Fintype n] : (nonnegSymmCone n).IsSelfDual :=
  ProperCone.isSelfDual_iff.mpr (innerDual_nonnegSymmCone n)

/-- `nonnegSymmCone n` is a regular (salient and solid) proper cone. -/
theorem isRegular_nonnegSymmCone (n : Type*) [Fintype n] : (nonnegSymmCone n).IsRegular :=
  (isSelfDual_nonnegSymmCone n).isRegular

/-- The topological interior of `nonnegSymmCone n` consists of symmetric matrices with strictly
positive entries. -/
@[simp] theorem mem_interior_nonnegSymmCone_iff {n : Type*} [Fintype n]
    {X : Matrix.SymmFrobenius n} :
    X ∈ interior (nonnegSymmCone n : Set (Matrix.SymmFrobenius n)) ↔
      ∀ i j, 0 < X.toMatrix i j := by
  rw [ProperCone.mem_interior_iff_forall_innerDual_pos, innerDual_nonnegSymmCone]
  refine ⟨fun h i j ↦ ?_, fun hX Y hY hY0 ↦ ?_⟩
  · have hE : Matrix.SymmFrobenius.symmSingle i j ∈ nonnegSymmCone n := fun k l ↦ by
      classical
      rw [Matrix.SymmFrobenius.toMatrix_symmSingle_apply]; split_ifs <;> norm_num
    have hpos := h _ hE (Matrix.SymmFrobenius.symmSingle_ne_zero i j)
    by_cases hij : i = j
    · subst hij; simpa only [Matrix.SymmFrobenius.inner_symmSingle_self_right] using hpos
    · rw [Matrix.SymmFrobenius.inner_symmSingle_right_of_ne hij] at hpos; linarith
  · have hex : ∃ p : n × n, Y.toMatrix p.1 p.2 ≠ 0 := by
      by_contra! hall
      exact hY0 (Matrix.SymmFrobenius.ext fun i j ↦ hall (i, j))
    obtain ⟨⟨i₀, j₀⟩, hij₀⟩ := hex
    rw [Matrix.SymmFrobenius.inner_eq_sum]
    refine Finset.sum_pos'
      (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ mul_nonneg (hX i j).le (hY i j))
      ⟨i₀, Finset.mem_univ _, Finset.sum_pos'
        (fun j _ ↦ mul_nonneg (hX i₀ j).le (hY i₀ j))
        ⟨j₀, Finset.mem_univ _, mul_pos (hX i₀ j₀) (lt_of_le_of_ne (hY i₀ j₀) hij₀.symm)⟩⟩

/-- Feasibility predicate for the outer Prescriptive PCA covariance decomposition:
`S₁ + Sₑ = S₀`, `S₁` and `Sₑ` positive semidefinite, and `S₁.rank ≤ k`. -/
def PPCAFeasible {n : Type*} [Fintype n] (S₀ : Matrix n n ℝ) (k : ℕ)
    (S₁ Sₑ : Matrix n n ℝ) : Prop :=
  S₁ + Sₑ = S₀ ∧ S₁.PosSemidef ∧ Sₑ.PosSemidef ∧ S₁.rank ≤ k

lemma ppcaFeasible_def {n : Type*} [Fintype n] (S₀ : Matrix n n ℝ) (k : ℕ)
    (S₁ Sₑ : Matrix n n ℝ) :
    PPCAFeasible S₀ k S₁ Sₑ =
      (S₁ + Sₑ = S₀ ∧ S₁.PosSemidef ∧ Sₑ.PosSemidef ∧ S₁.rank ≤ k) := by rfl

@[simp, grind =] lemma ppcaFeasible_iff {n : Type*} [Fintype n] {S₀ : Matrix n n ℝ} {k : ℕ}
    {S₁ Sₑ : Matrix n n ℝ} :
    PPCAFeasible S₀ k S₁ Sₑ ↔
      S₁ + Sₑ = S₀ ∧ S₁.PosSemidef ∧ Sₑ.PosSemidef ∧ S₁.rank ≤ k := .rfl

/-- Trivial rank-zero feasible covariance split `(S₁, Sₑ) = (0, S₀)` when `S₀` is positive
semidefinite. -/
theorem ppcaFeasible_zero_self {n : Type*} [Fintype n] {S₀ : Matrix n n ℝ}
    (hS₀ : S₀.PosSemidef) (k : ℕ) : PPCAFeasible S₀ k 0 S₀ :=
  ⟨zero_add S₀, Matrix.PosSemidef.zero, hS₀, by simp⟩

/-- Spectral rank-one outer-product expansion of a real symmetric matrix along its decreasingly
ordered eigenvalues `hS.eigenvalues₀` and associated orthonormal eigenvector basis. -/
theorem isHermitian_eq_sum_eigenvalues₀_smul_vecMulVec {n : Type*} [Fintype n] [DecidableEq n]
    {S : Matrix n n ℝ} (hS : S.IsHermitian) :
    let b₀ := (Matrix.isSymmetric_toEuclideanLin_iff.mpr hS).eigenvectorBasis
      (finrank_euclideanSpace (𝕜 := ℝ) (ι := n))
    S = ∑ i : Fin (Fintype.card n),
      hS.eigenvalues₀ i • Matrix.vecMulVec (b₀ i).ofLp (b₀ i).ofLp := by
  let hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hS
  let hn := finrank_euclideanSpace (𝕜 := ℝ) (ι := n)
  let b₀ := hT.eigenvectorBasis hn
  ext r s
  let es : EuclideanSpace ℝ n := EuclideanSpace.single s 1
  have hlhs : S r s = (S.toEuclideanLin es).ofLp r := by simp [es, EuclideanSpace.single]
  have hsum : (S.toEuclideanLin es).ofLp r =
      ∑ i : Fin (Fintype.card n), b₀.repr (S.toEuclideanLin es) i * (b₀ i).ofLp r := by
    have h1 := congrArg (fun v : EuclideanSpace ℝ n ↦ v.ofLp r)
      (b₀.sum_repr (S.toEuclideanLin es)).symm
    simpa only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
      smul_eq_mul] using h1
  rw [hlhs, hsum, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hrepr : b₀.repr (S.toEuclideanLin es) i = hS.eigenvalues₀ i * (b₀ i).ofLp s := by
    rw [hT.eigenvectorBasis_apply_self_apply hn es i]
    have hinner : b₀.repr es i = (b₀ i).ofLp s := by
      rw [OrthonormalBasis.repr_apply_apply]
      simp [es, EuclideanSpace.single, PiLp.inner_apply]
    rw [hinner]; rfl
  simp only [hrepr, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
  ring

private lemma mul_diagonal_sqrt_mul_transpose {n : Type*} {k : ℕ} (V : Matrix n (Fin k) ℝ)
    {d : Fin k → ℝ} (hd : ∀ i, 0 ≤ d i) :
    V * Matrix.diagonal d * Vᵀ =
      (V * Matrix.diagonal (fun i ↦ √(d i))) * (V * Matrix.diagonal (fun i ↦ √(d i)))ᵀ := by
  have hdiag : Matrix.diagonal (fun i ↦ √(d i)) * (Matrix.diagonal (fun i ↦ √(d i)))ᵀ =
      Matrix.diagonal d := by
    rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
    congr 1; ext i; exact Real.mul_self_sqrt (hd i)
  rw [← hdiag]; simp only [Matrix.transpose_mul, Matrix.mul_assoc]

/-- Tall diagonal spectral characterization: a real `n × n` matrix `S₁` is positive semidefinite
with `S₁.rank ≤ k` if and only if `S₁ = V * Matrix.diagonal d * Vᵀ` for some
`V : Matrix n (Fin k) ℝ` and nonnegative diagonal entries `d : Fin k → ℝ`. -/
theorem posSemidef_and_rank_le_iff_exists_mul_diagonal_transpose {n : Type*} [Fintype n]
    (S₁ : Matrix n n ℝ) (k : ℕ) :
    S₁.PosSemidef ∧ S₁.rank ≤ k ↔
      ∃ (V : Matrix n (Fin k) ℝ) (d : Fin k → ℝ),
        (∀ i, 0 ≤ d i) ∧ S₁ = V * Matrix.diagonal d * Vᵀ := by
  classical
  refine ⟨fun ⟨hS₁, hrank⟩ ↦ ?_, fun ⟨V, d, hd, hS₁⟩ ↦ ?_⟩
  · let b₀ := (Matrix.isSymmetric_toEuclideanLin_iff.mpr hS₁.isHermitian).eigenvectorBasis
      (finrank_euclideanSpace (𝕜 := ℝ) (ι := n))
    let V : Matrix n (Fin k) ℝ := Matrix.of fun r j ↦
      if hj : (j : ℕ) < Fintype.card n then (b₀ ⟨j, hj⟩).ofLp r else 0
    let d : Fin k → ℝ := fun j ↦
      if hj : (j : ℕ) < Fintype.card n then hS₁.isHermitian.eigenvalues₀ ⟨j, hj⟩ else 0
    refine ⟨V, d, fun j ↦ by dsimp only [d]; split_ifs with hj; exacts
      [hS₁.eigenvalues₀_nonneg ⟨j, hj⟩, le_rfl], ?_⟩
    have hspec := isHermitian_eq_sum_eigenvalues₀_smul_vecMulVec hS₁.isHermitian
    have hvanish := (Matrix.PosSemidef.rank_le_iff_eigenvalues₀_eq_zero hS₁ k).mp hrank
    ext r s
    rw [hspec, Matrix.sum_apply, Matrix.mul_apply]
    simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
    have hrhs : ∑ j : Fin k, (V * Matrix.diagonal d) r j * Vᵀ j s =
        ∑ m ∈ Finset.univ.filter (fun m : Fin (Fintype.card n) ↦ (m : ℕ) < k),
          hS₁.isHermitian.eigenvalues₀ m * ((b₀ m).ofLp r * (b₀ m).ofLp s) := by
      calc ∑ j : Fin k, (V * Matrix.diagonal d) r j * Vᵀ j s
        _ = ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ (j : ℕ) < Fintype.card n),
              (V * Matrix.diagonal d) r j * Vᵀ j s := by
            symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj ↦ ?_
            have hj' : ¬ (j : ℕ) < Fintype.card n := fun h ↦
              hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
            simp [Matrix.mul_diagonal, V, d, hj']
        _ = ∑ m ∈ Finset.univ.filter (fun m : Fin (Fintype.card n) ↦ (m : ℕ) < k),
              hS₁.isHermitian.eigenvalues₀ m * ((b₀ m).ofLp r * (b₀ m).ofLp s) := by
            refine Finset.sum_bij
              (fun j hj ↦ (⟨j.1, (Finset.mem_filter.mp hj).2⟩ : Fin (Fintype.card n)))
              (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩)
              (fun j₁ _ j₂ _ h ↦ Fin.ext (congrArg (Fin.val : Fin (Fintype.card n) → ℕ) h))
              (fun m hm ↦ ⟨⟨m.1, (Finset.mem_filter.mp hm).2⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, m.2⟩, Fin.ext rfl⟩)
              (fun j hj ↦ ?_)
            have hj' : (j : ℕ) < Fintype.card n := (Finset.mem_filter.mp hj).2
            simp only [Matrix.mul_diagonal, Matrix.transpose_apply, V, d, Matrix.of_apply]
            split_ifs; ring
    rw [hrhs]
    symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun m _ hm ↦ ?_
    have hm_ge : k ≤ (m : ℕ) := Nat.le_of_not_lt fun hlt ↦
      hm (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
    simp [hvanish m hm_ge]
  · subst hS₁
    refine ⟨?_, ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)).trans ?_⟩
    · rw [mul_diagonal_sqrt_mul_transpose V hd, ← Matrix.conjTranspose_eq_transpose_of_trivial]
      exact Matrix.posSemidef_self_mul_conjTranspose _
    · rw [Matrix.rank_diagonal]; exact (Fintype.card_subtype_le _).trans_eq (Fintype.card_fin k)

/-- Gram-factor characterization of positive semidefinite matrices of rank at most `k`:
`S₁.PosSemidef ∧ S₁.rank ≤ k ↔ ∃ B : Matrix n (Fin k) ℝ, S₁ = B * Bᵀ`. -/
theorem posSemidef_and_rank_le_iff_exists_mul_transpose {n : Type*} [Fintype n]
    (S₁ : Matrix n n ℝ) (k : ℕ) :
    S₁.PosSemidef ∧ S₁.rank ≤ k ↔ ∃ B : Matrix n (Fin k) ℝ, S₁ = B * Bᵀ := by
  rw [posSemidef_and_rank_le_iff_exists_mul_diagonal_transpose]
  exact ⟨fun ⟨V, d, hd, h⟩ ↦ ⟨_, h.trans (mul_diagonal_sqrt_mul_transpose V hd)⟩,
    fun ⟨B, hB⟩ ↦ ⟨B, fun _ ↦ 1, fun _ ↦ zero_le_one, by simp [hB]⟩⟩

/-- Outer Prescriptive PCA objective `persistencyBound A b 0 Sₑ + θ * (S₁ᵀ * Sₑ).trace`. -/
noncomputable def ppcaPrimalObj {m n : Type*} [Fintype n]
    (A : Matrix n m ℝ) (b : m → ℝ) (θ : ℝ) (S₁ Sₑ : Matrix n n ℝ) : ℝ :=
  persistencyBound A b 0 Sₑ + θ * (S₁ᵀ * Sₑ).trace

lemma ppcaPrimalObj_def {m n : Type*} [Fintype n] (A : Matrix n m ℝ) (b : m → ℝ)
    (θ : ℝ) (S₁ Sₑ : Matrix n n ℝ) :
    ppcaPrimalObj A b θ S₁ Sₑ = persistencyBound A b 0 Sₑ + θ * (S₁ᵀ * Sₑ).trace := by rfl

@[simp, grind =] lemma ppcaPrimalObj_apply {m n : Type*} [Fintype n]
    (A : Matrix n m ℝ) (b : m → ℝ) (θ : ℝ) (S₁ Sₑ : Matrix n n ℝ) :
    ppcaPrimalObj A b θ S₁ Sₑ = persistencyBound A b 0 Sₑ + θ * (S₁ᵀ * Sₑ).trace := by rfl

/-- Rank-one symmetric outer product `aᵢ aᵢᵀ` of the `i`-th column of `A`. -/
def rankOneRow {m n : Type*} (A : Matrix n m ℝ) (i : m) : Matrix n n ℝ :=
  Matrix.vecMulVec (fun r ↦ A r i) (fun r ↦ A r i)

lemma rankOneRow_def {m n : Type*} (A : Matrix n m ℝ) (i : m) :
    rankOneRow A i = Matrix.vecMulVec (fun r ↦ A r i) (fun r ↦ A r i) := by rfl

@[simp, grind =] lemma rankOneRow_apply {m n : Type*} (A : Matrix n m ℝ) (i : m) (r s : n) :
    rankOneRow A i r s = A r i * A s i := by rfl

/-- `rankOneRow A i` bundled as an element of `Matrix.SymmFrobenius n`. -/
noncomputable def symmRankOne {m n : Type*} (A : Matrix n m ℝ) (i : m) : Matrix.SymmFrobenius n :=
  Matrix.SymmFrobenius.outerSelf (WithLp.toLp 2 fun r ↦ A r i)

lemma symmRankOne_def {m n : Type*} (A : Matrix n m ℝ) (i : m) :
    symmRankOne A i = Matrix.SymmFrobenius.outerSelf (WithLp.toLp 2 fun r ↦ A r i) := by rfl

@[simp, grind =] lemma toMatrix_symmRankOne {m n : Type*} (A : Matrix n m ℝ) (i : m) :
    (symmRankOne A i).toMatrix = rankOneRow A i := by
  rw [symmRankOne_def, Matrix.SymmFrobenius.toMatrix_outerSelf, WithLp.ofLp_toLp, rankOneRow_def]

/-- Symmetric block matrix `[[g₁, g₂ᵀ, g₃ᵀ], [g₂, G₂₂, G₃₂ᵀ], [g₃, G₃₂, G₃₃]]` on `Unit ⊕ n ⊕ n`
representing the dual semidefinite slack matrix. -/
def dualSDPBlockMatrix {n : Type*} (g₁ : ℝ) (g₂ g₃ : n → ℝ)
    (G₂₂ G₃₂ G₃₃ : Matrix n n ℝ) : Matrix (Unit ⊕ n ⊕ n) (Unit ⊕ n ⊕ n) ℝ :=
  Matrix.of fun a b ↦ match a, b with
    | .inl (), .inl () => g₁ | .inl (), .inr (.inl j) => g₂ j | .inl (), .inr (.inr j) => g₃ j
    | .inr (.inl i), .inl () => g₂ i | .inr (.inl i), .inr (.inl j) => G₂₂ i j
    | .inr (.inl i), .inr (.inr j) => G₃₂ j i | .inr (.inr i), .inl () => g₃ i
    | .inr (.inr i), .inr (.inl j) => G₃₂ i j | .inr (.inr i), .inr (.inr j) => G₃₃ i j

lemma dualSDPBlockMatrix_def {n : Type*} (g₁ : ℝ) (g₂ g₃ : n → ℝ) (G₂₂ G₃₂ G₃₃ : Matrix n n ℝ) :
    dualSDPBlockMatrix g₁ g₂ g₃ G₂₂ G₃₂ G₃₃ = Matrix.of fun a b ↦ match a, b with
      | .inl (), .inl () => g₁ | .inl (), .inr (.inl j) => g₂ j | .inl (), .inr (.inr j) => g₃ j
      | .inr (.inl i), .inl () => g₂ i | .inr (.inl i), .inr (.inl j) => G₂₂ i j
      | .inr (.inl i), .inr (.inr j) => G₃₂ j i | .inr (.inr i), .inl () => g₃ i
      | .inr (.inr i), .inr (.inl j) => G₃₂ i j
      | .inr (.inr i), .inr (.inr j) => G₃₃ i j := by rfl

section DualEntries
variable {n : Type*} (g₁ : ℝ) (g₂ g₃ : n → ℝ) (G₂₂ G₃₂ G₃₃ : Matrix n n ℝ)
@[simp, grind =] lemma dualSDPBlockMatrix_inl_inl :
    dualSDPBlockMatrix g₁ g₂ g₃ G₂₂ G₃₂ G₃₃ (.inl ()) (.inl ()) = g₁ := by rfl
@[simp, grind =] lemma dualSDPBlockMatrix_inl_inr_inl (j : n) :
    dualSDPBlockMatrix g₁ g₂ g₃ G₂₂ G₃₂ G₃₃ (.inl ()) (.inr (.inl j)) = g₂ j := by rfl
@[simp, grind =] lemma dualSDPBlockMatrix_inl_inr_inr (j : n) :
    dualSDPBlockMatrix g₁ g₂ g₃ G₂₂ G₃₂ G₃₃ (.inl ()) (.inr (.inr j)) = g₃ j := by rfl
@[simp, grind =] lemma dualSDPBlockMatrix_inr_inl_inl (i : n) :
    dualSDPBlockMatrix g₁ g₂ g₃ G₂₂ G₃₂ G₃₃ (.inr (.inl i)) (.inl ()) = g₂ i := by rfl
@[simp, grind =] lemma dualSDPBlockMatrix_inr_inl_inr_inl (i j : n) :
    dualSDPBlockMatrix g₁ g₂ g₃ G₂₂ G₃₂ G₃₃ (.inr (.inl i)) (.inr (.inl j)) = G₂₂ i j := by rfl
@[simp, grind =] lemma dualSDPBlockMatrix_inr_inl_inr_inr (i j : n) :
    dualSDPBlockMatrix g₁ g₂ g₃ G₂₂ G₃₂ G₃₃ (.inr (.inl i)) (.inr (.inr j)) = G₃₂ j i := by rfl
@[simp, grind =] lemma dualSDPBlockMatrix_inr_inr_inl (i : n) :
    dualSDPBlockMatrix g₁ g₂ g₃ G₂₂ G₃₂ G₃₃ (.inr (.inr i)) (.inl ()) = g₃ i := by rfl
@[simp, grind =] lemma dualSDPBlockMatrix_inr_inr_inr_inl (i j : n) :
    dualSDPBlockMatrix g₁ g₂ g₃ G₂₂ G₃₂ G₃₃ (.inr (.inr i)) (.inr (.inl j)) = G₃₂ i j := by rfl
@[simp, grind =] lemma dualSDPBlockMatrix_inr_inr_inr_inr (i j : n) :
    dualSDPBlockMatrix g₁ g₂ g₃ G₂₂ G₃₂ G₃₃ (.inr (.inr i)) (.inr (.inr j)) = G₃₃ i j := by rfl
end DualEntries

/-- Symmetry of `dualSDPBlockMatrix` when `G₂₂` and `G₃₃` are symmetric. -/
theorem isSymm_dualSDPBlockMatrix {n : Type*} (g₁ : ℝ) (g₂ g₃ : n → ℝ)
    {G₂₂ G₃₃ : Matrix n n ℝ} (G₃₂ : Matrix n n ℝ) (h₂₂ : G₂₂.IsSymm) (h₃₃ : G₃₃.IsSymm) :
    (dualSDPBlockMatrix g₁ g₂ g₃ G₂₂ G₃₂ G₃₃).IsSymm := by
  ext a b
  rcases a with ⟨⟨⟩⟩ | (i | i) <;> rcases b with ⟨⟨⟩⟩ | (j | j) <;>
    first | (simp; done) | exact congrFun (congrFun h₂₂ i) j | exact congrFun (congrFun h₃₃ i) j

/-- `dualSDPBlockMatrix` bundled as an element of `Matrix.SymmFrobenius (Unit ⊕ n ⊕ n)` when `G₂₂`
and `G₃₃` are `SymmFrobenius n` matrices. -/
def symmDualSDPBlockMatrix {n : Type*} (g₁ : ℝ) (g₂ g₃ : n → ℝ)
    (Λ : Matrix.SymmFrobenius n) (G₃₂ : Matrix n n ℝ) (G₃₃ : Matrix.SymmFrobenius n) :
    Matrix.SymmFrobenius (Unit ⊕ n ⊕ n) :=
  Matrix.SymmFrobenius.ofIsSymm (dualSDPBlockMatrix g₁ g₂ g₃ Λ.toMatrix G₃₂ G₃₃.toMatrix)
    (isSymm_dualSDPBlockMatrix g₁ g₂ g₃ G₃₂ Λ.isSymm_toMatrix G₃₃.isSymm_toMatrix)

lemma symmDualSDPBlockMatrix_def {n : Type*} (g₁ : ℝ) (g₂ g₃ : n → ℝ)
    (Λ : Matrix.SymmFrobenius n) (G₃₂ : Matrix n n ℝ) (G₃₃ : Matrix.SymmFrobenius n) :
    symmDualSDPBlockMatrix g₁ g₂ g₃ Λ G₃₂ G₃₃ =
      Matrix.SymmFrobenius.ofIsSymm (dualSDPBlockMatrix g₁ g₂ g₃ Λ.toMatrix G₃₂ G₃₃.toMatrix)
        (isSymm_dualSDPBlockMatrix g₁ g₂ g₃ G₃₂ Λ.isSymm_toMatrix G₃₃.isSymm_toMatrix) := by rfl

@[simp, grind =] lemma toMatrix_symmDualSDPBlockMatrix {n : Type*} (g₁ : ℝ) (g₂ g₃ : n → ℝ)
    (Λ : Matrix.SymmFrobenius n) (G₃₂ : Matrix n n ℝ) (G₃₃ : Matrix.SymmFrobenius n) :
    (symmDualSDPBlockMatrix g₁ g₂ g₃ Λ G₃₂ G₃₃).toMatrix =
      dualSDPBlockMatrix g₁ g₂ g₃ Λ.toMatrix G₃₂ G₃₃.toMatrix :=
  Matrix.SymmFrobenius.toMatrix_ofIsSymm _ _

/-- Exact Frobenius inner product between `symmDualSDPBlockMatrix` and any symmetric block matrix
`M : Matrix.SymmFrobenius (Unit ⊕ n ⊕ n)`. -/
theorem inner_symmDualSDPBlockMatrix {n : Type*} [Fintype n] (g₁ : ℝ) (g₂ g₃ : n → ℝ)
    (Λ : Matrix.SymmFrobenius n) (G₃₂ : Matrix n n ℝ) (G₃₃ : Matrix.SymmFrobenius n)
    (M : Matrix.SymmFrobenius (Unit ⊕ n ⊕ n)) :
    inner ℝ (symmDualSDPBlockMatrix g₁ g₂ g₃ Λ G₃₂ G₃₃) M =
      g₁ * M.toMatrix (.inl ()) (.inl ()) +
        2 * (∑ j : n, g₂ j * M.toMatrix (.inr (.inl j)) (.inl ())) +
        2 * (∑ j : n, g₃ j * M.toMatrix (.inr (.inr j)) (.inl ())) +
        (∑ i : n, ∑ j : n, Λ.toMatrix i j * M.toMatrix (.inr (.inl i)) (.inr (.inl j))) +
        2 * (∑ i : n, ∑ j : n, G₃₂ i j * M.toMatrix (.inr (.inr i)) (.inr (.inl j))) +
        (∑ i : n, ∑ j : n, G₃₃.toMatrix i j * M.toMatrix (.inr (.inr i)) (.inr (.inr j))) := by
  rw [Matrix.SymmFrobenius.inner_eq_sum]
  simp only [Fintype.sum_sum_type, Finset.univ_unique, PUnit.default_eq_unit,
    Finset.sum_singleton, Finset.sum_add_distrib, toMatrix_symmDualSDPBlockMatrix,
    dualSDPBlockMatrix_inl_inl, dualSDPBlockMatrix_inl_inr_inl, dualSDPBlockMatrix_inl_inr_inr,
    dualSDPBlockMatrix_inr_inl_inl, dualSDPBlockMatrix_inr_inl_inr_inl,
    dualSDPBlockMatrix_inr_inl_inr_inr, dualSDPBlockMatrix_inr_inr_inl,
    dualSDPBlockMatrix_inr_inr_inr_inl, dualSDPBlockMatrix_inr_inr_inr_inr]
  have hv : (∑ j : n, g₂ j * M.toMatrix (.inl ()) (.inr (.inl j))) =
      ∑ j : n, g₂ j * M.toMatrix (.inr (.inl j)) (.inl ()) :=
    Finset.sum_congr rfl fun j _ ↦ by rw [M.toMatrix_apply_comm]
  have hp : (∑ j : n, g₃ j * M.toMatrix (.inl ()) (.inr (.inr j))) =
      ∑ j : n, g₃ j * M.toMatrix (.inr (.inr j)) (.inl ()) :=
    Finset.sum_congr rfl fun j _ ↦ by rw [M.toMatrix_apply_comm]
  have hY : (∑ i : n, ∑ j : n, G₃₂ j i * M.toMatrix (.inr (.inl i)) (.inr (.inr j))) =
      ∑ i : n, ∑ j : n, G₃₂ i j * M.toMatrix (.inr (.inr i)) (.inr (.inl j)) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [M.toMatrix_apply_comm]
  rw [hv, hp, hY]; ring

/-- Literal inner dual feasibility predicate with equality `G₃₃ = ∑ i, β i • rankOneRow A i`
(corresponding to omitting the entrywise nonnegativity constraint `X ≥ 0`). -/
def PersistencyDualFeasibleLiteral {m n : Type*} [Fintype m] [DecidableEq n]
    (A : Matrix n m ℝ) (α β : m → ℝ) (ν : ℝ) (γ g₃ : n → ℝ) (Λ G₃₃ : Matrix.SymmFrobenius n) :
    Prop :=
  (∀ j : n, g₃ j ≤ (1 / 2 : ℝ) * (A *ᵥ α) j) ∧ G₃₃.toMatrix = (∑ i : m, β i • rankOneRow A i) ∧
    (dualSDPBlockMatrix ν ((1 / 2 : ℝ) • γ) g₃ Λ.toMatrix
      (-(1 / 2 : ℝ) • 1) G₃₃.toMatrix).PosSemidef

lemma persistencyDualFeasibleLiteral_def {m n : Type*} [Fintype m] [DecidableEq n]
    (A : Matrix n m ℝ) (α β : m → ℝ) (ν : ℝ) (γ g₃ : n → ℝ) (Λ G₃₃ : Matrix.SymmFrobenius n) :
    PersistencyDualFeasibleLiteral A α β ν γ g₃ Λ G₃₃ =
      ((∀ j : n, g₃ j ≤ (1 / 2 : ℝ) * (A *ᵥ α) j) ∧
        G₃₃.toMatrix = (∑ i : m, β i • rankOneRow A i) ∧
        (dualSDPBlockMatrix ν ((1 / 2 : ℝ) • γ) g₃ Λ.toMatrix
          (-(1 / 2 : ℝ) • 1) G₃₃.toMatrix).PosSemidef) := by rfl

@[simp, grind =] lemma persistencyDualFeasibleLiteral_iff {m n : Type*}
    [Fintype m] [DecidableEq n] {A : Matrix n m ℝ} {α β : m → ℝ} {ν : ℝ}
    {γ g₃ : n → ℝ} {Λ G₃₃ : Matrix.SymmFrobenius n} :
    PersistencyDualFeasibleLiteral A α β ν γ g₃ Λ G₃₃ ↔
      (∀ j : n, g₃ j ≤ (1 / 2 : ℝ) * (A *ᵥ α) j) ∧ G₃₃.toMatrix = (∑ i : m, β i • rankOneRow A i) ∧
        (dualSDPBlockMatrix ν ((1 / 2 : ℝ) • γ) g₃ Λ.toMatrix
          (-(1 / 2 : ℝ) • 1) G₃₃.toMatrix).PosSemidef := .rfl

/-- Repaired inner dual feasibility predicate incorporating the entrywise dual slack for `X ≥ 0`
via the entrywise inequality `G₃₃ ≤ ∑ i, β i • rankOneRow A i`. -/
def PersistencyDualFeasibleRepaired {m n : Type*} [Fintype m] [DecidableEq n]
    (A : Matrix n m ℝ) (α β : m → ℝ) (ν : ℝ) (γ g₃ : n → ℝ) (Λ G₃₃ : Matrix.SymmFrobenius n) :
    Prop :=
  (∀ j : n, g₃ j ≤ (1 / 2 : ℝ) * (A *ᵥ α) j) ∧
    (∀ r s : n, G₃₃.toMatrix r s ≤ (∑ i : m, β i • rankOneRow A i) r s) ∧
    (dualSDPBlockMatrix ν ((1 / 2 : ℝ) • γ) g₃ Λ.toMatrix
      (-(1 / 2 : ℝ) • 1) G₃₃.toMatrix).PosSemidef

lemma persistencyDualFeasibleRepaired_def {m n : Type*} [Fintype m] [DecidableEq n]
    (A : Matrix n m ℝ) (α β : m → ℝ) (ν : ℝ) (γ g₃ : n → ℝ) (Λ G₃₃ : Matrix.SymmFrobenius n) :
    PersistencyDualFeasibleRepaired A α β ν γ g₃ Λ G₃₃ =
      ((∀ j : n, g₃ j ≤ (1 / 2 : ℝ) * (A *ᵥ α) j) ∧
        (∀ r s : n, G₃₃.toMatrix r s ≤ (∑ i : m, β i • rankOneRow A i) r s) ∧
        (dualSDPBlockMatrix ν ((1 / 2 : ℝ) • γ) g₃ Λ.toMatrix
          (-(1 / 2 : ℝ) • 1) G₃₃.toMatrix).PosSemidef) := by rfl

@[simp, grind =] lemma persistencyDualFeasibleRepaired_iff {m n : Type*}
    [Fintype m] [DecidableEq n] {A : Matrix n m ℝ} {α β : m → ℝ} {ν : ℝ}
    {γ g₃ : n → ℝ} {Λ G₃₃ : Matrix.SymmFrobenius n} :
    PersistencyDualFeasibleRepaired A α β ν γ g₃ Λ G₃₃ ↔
      (∀ j : n, g₃ j ≤ (1 / 2 : ℝ) * (A *ᵥ α) j) ∧
        (∀ r s : n, G₃₃.toMatrix r s ≤ (∑ i : m, β i • rankOneRow A i) r s) ∧
        (dualSDPBlockMatrix ν ((1 / 2 : ℝ) • γ) g₃ Λ.toMatrix
          (-(1 / 2 : ℝ) • 1) G₃₃.toMatrix).PosSemidef := .rfl

/-- Every literal dual-feasible tuple is also repaired dual-feasible. -/
theorem PersistencyDualFeasibleLiteral.toRepaired {m n : Type*}
    [Fintype m] [DecidableEq n] {A : Matrix n m ℝ} {α β : m → ℝ} {ν : ℝ}
    {γ g₃ : n → ℝ} {Λ G₃₃ : Matrix.SymmFrobenius n}
    (h : PersistencyDualFeasibleLiteral A α β ν γ g₃ Λ G₃₃) :
    PersistencyDualFeasibleRepaired A α β ν γ g₃ Λ G₃₃ :=
  ⟨h.1, fun r s ↦ le_of_eq (congrFun (congrFun h.2.1 r) s), h.2.2⟩

/-- Inner dual persistency objective
`α ⬝ᵥ b + β ⬝ᵥ (fun i ↦ b i ^ 2) + ν + (Λ.toMatrix * Sₑ).trace`. -/
def persistencyDualObj {m n : Type*} [Fintype m] [Fintype n]
    (b : m → ℝ) (Sₑ : Matrix n n ℝ) (α β : m → ℝ) (ν : ℝ) (Λ : Matrix.SymmFrobenius n) : ℝ :=
  α ⬝ᵥ b + β ⬝ᵥ (fun i ↦ b i ^ 2) + ν + (Λ.toMatrix * Sₑ).trace

lemma persistencyDualObj_def {m n : Type*} [Fintype m] [Fintype n]
    (b : m → ℝ) (Sₑ : Matrix n n ℝ) (α β : m → ℝ) (ν : ℝ) (Λ : Matrix.SymmFrobenius n) :
    persistencyDualObj b Sₑ α β ν Λ =
      α ⬝ᵥ b + β ⬝ᵥ (fun i ↦ b i ^ 2) + ν + (Λ.toMatrix * Sₑ).trace := by rfl

@[simp, grind =] lemma persistencyDualObj_apply {m n : Type*} [Fintype m] [Fintype n]
    (b : m → ℝ) (Sₑ : Matrix n n ℝ) (α β : m → ℝ) (ν : ℝ) (Λ : Matrix.SymmFrobenius n) :
    persistencyDualObj b Sₑ α β ν Λ =
      α ⬝ᵥ b + β ⬝ᵥ (fun i ↦ b i ^ 2) + ν + (Λ.toMatrix * Sₑ).trace := by rfl

end NonnegSymmConeAndPPCA

end Papers.arxiv_2306_02223
