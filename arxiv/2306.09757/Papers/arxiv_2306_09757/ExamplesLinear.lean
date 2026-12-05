module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacopo Piccini, Elias August, Sigurdur
   Hafstein, Stefania Andersen, "Sufficient Stability Conditions for a Class of Switched Systems
   with Multiple Steady States", arXiv:2306.09757 (v1), https://arxiv.org/abs/2306.09757, DOI:
   https://doi.org/10.1109/LCSYS.2023.3288735. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2306_09757.AbsorbingSet
public import Papers.arxiv_2306_09757.LinearStability

import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Section IV-A: Common Quadratic LMI and Degree-12 SOS Stability Certificates

Formalization of Section IV-A (`Sufficient_Stability_for_a_Class_of_Switched_Systems.tex:267-296`)
of `arXiv:2306.09757v1` (*Sufficient Stability Conditions for a Class of Switched Systems with
Multiple Steady States*):

1. **Common quadratic Lyapunov LMI (Eq. (9), lines 280–282)**:
   Defines `SatisfiesCommonQuadraticLMI` ($P = P^\mathrm{T} \succ 0$ and
   $P A_i + A_i^\mathrm{T} P \prec 0$ for all $i$), proves that any feasible $P$ yields a compact
   absorbing ellipsoid (`isAbsorbingSet_ellipsoid_of_commonQuadraticLMI`) via Theorem 1 and hence
   global asymptotic stability under arbitrary switching
   (`isSwitchedGloballyAsymptoticallyStable_of_commonQuadraticLMI`) via Theorem 4.
2. **Planar linear switched system on $b \in [0.1, 5.36]$ (Eqs. (7)–(9))**:
   Exhibits the explicit rational matrix `ex1CommonQuadraticMatrix` certifying Eq. (9)
   (`satisfiesCommonQuadraticLMI_ex1_of_mem_Icc`) and global asymptotic stability
   (`isSwitchedGloballyAsymptoticallyStable_ex1_of_mem_Icc`) simultaneously for all
   $b \in [0.1, 5.36]$.
3. **Degree-12 homogeneous SOS certificate at $b = 12$ (lines 285–295)**:
   Formalizes the exact printed degree-12 homogeneous polynomial `ex1HomogeneousLyapunovPoly`,
   proves that $V(x) - 0.001 \|x\|_{12}^{12}$ and both subsystem expressions
   $-f_i(x) \cdot \nabla V(x) - 0.001 \|x\|_{12}^{12}$ ($i = 1, 2$ at $b = 12$) are sums of
   squares (`isSumSq_ex1HomogeneousLyapunovPoly_sub_lpEven`, `isSumSq_ex1HomogeneousLyapunovPoly`,
   `ex1HomogeneousLyapunovPoly_ge_lpEven`, `ex1_deg12_eq2_sos_certificate`), derives a compact
   absorbing set via Theorem 3 at $\beta = 0$ (`isAbsorbingSet_ex1_deg12_sublevel`), and proves
   global asymptotic stability at $b = 12$ (`isSwitchedGloballyAsymptoticallyStable_ex1_12`) via
   Theorem 4.

All proofs rely solely on standard Lean axioms.

## Main declarations

- `Papers.arxiv_2306_09757.SatisfiesCommonQuadraticLMI`
- `Papers.arxiv_2306_09757.quadLyapunovPoly`
- `Papers.arxiv_2306_09757.isAbsorbingSet_ellipsoid_of_commonQuadraticLMI`
- `Papers.arxiv_2306_09757.isSwitchedGloballyAsymptoticallyStable_of_commonQuadraticLMI`
- `Papers.arxiv_2306_09757.ex1Matrices`
- `Papers.arxiv_2306_09757.ex1CommonQuadraticMatrix`
- `Papers.arxiv_2306_09757.satisfiesCommonQuadraticLMI_ex1_of_mem_Icc`
- `Papers.arxiv_2306_09757.isSwitchedGloballyAsymptoticallyStable_ex1_of_mem_Icc`
- `Papers.arxiv_2306_09757.ex1HomogeneousLyapunovPoly`
- `Papers.arxiv_2306_09757.isSumSq_ex1HomogeneousLyapunovPoly`
- `Papers.arxiv_2306_09757.ex1HomogeneousLyapunovPoly_ge_lpEven`
- `Papers.arxiv_2306_09757.ex1_deg12_eq2_sos_certificate`
- `Papers.arxiv_2306_09757.isAbsorbingSet_ex1_deg12_sublevel`
- `Papers.arxiv_2306_09757.isSwitchedGloballyAsymptoticallyStable_ex1_12`

## Source correspondence

- Section IV-A
  (`Sufficient_Stability_for_a_Class_of_Switched_Systems.tex:267-296`, `arXiv:2306.09757v1`):
  all declarations in this module.
-/

public section

namespace Papers.arxiv_2306_09757

open Filter Topology Set Matrix MvPolynomial
open scoped InnerProductSpace Matrix

/-! ### Common Quadratic Lyapunov LMI and General Stability Theorem -/

/-- Criterion for positive definiteness of a symmetric $2 \times 2$ real matrix via its leading
entry and determinant. -/
private lemma posDef_of_symm_fin2_lin {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hsym : M 0 1 = M 1 0) (h00 : 0 < M 0 0) (hdet : 0 < M 0 0 * M 1 1 - M 0 1 ^ 2) :
    M.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx ↦ ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [hsym]
  · simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_two, hsym]
    have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h
      push Not at h
      apply hx
      ext i
      fin_cases i
      · exact h.1
      · exact h.2
    have hquad : M 0 0 * (x 0 * (M 0 0 * x 0 + M 1 0 * x 1) +
        x 1 * (M 1 0 * x 0 + M 1 1 * x 1)) =
        (M 0 0 * x 0 + M 1 0 * x 1) ^ 2 + (M 0 0 * M 1 1 - M 1 0 ^ 2) * (x 1) ^ 2 := by
      ring
    have hdet' : 0 < M 0 0 * M 1 1 - M 1 0 ^ 2 := by rwa [← hsym]
    have hrhs_pos :
        0 < (M 0 0 * x 0 + M 1 0 * x 1) ^ 2 + (M 0 0 * M 1 1 - M 1 0 ^ 2) * (x 1) ^ 2 := by
      rcases hne with hx0 | hx1
      · by_cases h1 : x 1 = 0
        · rw [h1]
          have hnz : M 0 0 * x 0 ≠ 0 := mul_ne_zero (ne_of_gt h00) hx0
          nlinarith [sq_pos_of_ne_zero hnz]
        · nlinarith [sq_nonneg (M 0 0 * x 0 + M 1 0 * x 1), sq_pos_of_ne_zero h1]
      · nlinarith [sq_nonneg (M 0 0 * x 0 + M 1 0 * x 1), sq_pos_of_ne_zero hx1]
    nlinarith

/-- Common quadratic Lyapunov matrix inequality (Eq. (9),
`Sufficient_Stability_for_a_Class_of_Switched_Systems.tex:280-282`):
$P = P^\mathrm{T} \succ 0$ and $P A_i + A_i^\mathrm{T} P \prec 0$ for all $i$. -/
def SatisfiesCommonQuadraticLMI {n N : ℕ}
    (A : Fin N → Matrix (Fin n) (Fin n) ℝ) (P : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  P.PosDef ∧ ∀ i : Fin N, (-(P * A i + (A i)ᵀ * P)).PosDef

lemma satisfiesCommonQuadraticLMI_def {n N : ℕ}
    (A : Fin N → Matrix (Fin n) (Fin n) ℝ) (P : Matrix (Fin n) (Fin n) ℝ) :
    SatisfiesCommonQuadraticLMI A P =
      (P.PosDef ∧ ∀ i : Fin N, (-(P * A i + (A i)ᵀ * P)).PosDef) := by rfl

@[simp, grind =]
lemma satisfiesCommonQuadraticLMI_iff {n N : ℕ}
    {A : Fin N → Matrix (Fin n) (Fin n) ℝ} {P : Matrix (Fin n) (Fin n) ℝ} :
    SatisfiesCommonQuadraticLMI A P ↔
      P.PosDef ∧ ∀ i : Fin N, (-(P * A i + (A i)ᵀ * P)).PosDef := by rfl

/-- The quadratic Lyapunov polynomial $V_P(x) = x^\mathrm{T} P x = \sum_{j,k} P_{jk} x_j x_k$
associated with a matrix $P \in \mathbb{R}^{n \times n}$. -/
noncomputable def quadLyapunovPoly {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) :
    MvPolynomial (Fin n) ℝ :=
  ∑ j : Fin n, ∑ k : Fin n, C (P j k) * (X j * X k)

lemma quadLyapunovPoly_def {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) :
    quadLyapunovPoly P = ∑ j : Fin n, ∑ k : Fin n, C (P j k) * (X j * X k) := by rfl

@[simp, grind =]
lemma polyEval_quadLyapunovPoly {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    polyEval (quadLyapunovPoly P) x = x.ofLp ⬝ᵥ (P *ᵥ x.ofLp) := by
  simp only [quadLyapunovPoly_def, polyEval_sum, polyEval_mul, polyEval_C, polyEval_X,
    dotProduct, mulVec]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

private lemma inner_gradient_quadLyapunovPoly {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hPsym : P.IsSymm) (A : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ⟪gradient (polyEval (quadLyapunovPoly P)) x, linearVecField A x⟫_ℝ =
      x.ofLp ⬝ᵥ ((P * A + Aᵀ * P) *ᵥ x.ofLp) := by
  have hlin : linearVecField A x =
      polyVecEval (fun j ↦ ∑ k : Fin n, C (A j k) * X k) x := by
    ext j
    simp [linearVecField_apply, polyVecEval_apply, mulVec, dotProduct]
  rw [hlin, inner_gradient_polyEval, polyEval_polyDirectionalDeriv]
  have hpd : ∀ j : Fin n,
      polyEval (MvPolynomial.pderiv j (quadLyapunovPoly P)) x = 2 * (P *ᵥ x.ofLp) j := by
    intro j
    rw [quadLyapunovPoly_def]
    simp only [map_sum, Derivation.leibniz, MvPolynomial.pderiv_C, MvPolynomial.pderiv_X,
      smul_eq_mul, mul_zero, add_zero, polyEval_sum, polyEval_mul, polyEval_C, polyEval_add,
      polyEval_X]
    let ej : Fin n → MvPolynomial (Fin n) ℝ := Pi.single j (1 : MvPolynomial (Fin n) ℝ)
    have hsum1 :
        ∑ a : Fin n, ∑ b : Fin n, P a b * (polyEval (ej a) x * x b) = (P *ᵥ x.ofLp) j := by
      rw [Finset.sum_eq_single j]
      · simp only [ej, Pi.single_eq_same, polyEval_one, one_mul, mulVec, dotProduct]
      · intro a _ haj
        simp [ej, Pi.single_eq_of_ne haj]
      · intro hj; exact False.elim (hj (Finset.mem_univ j))
    have hsum2 :
        ∑ a : Fin n, ∑ b : Fin n, P a b * (x a * polyEval (ej b) x) = (P *ᵥ x.ofLp) j := by
      rw [Finset.sum_comm, Finset.sum_eq_single j]
      · simp only [ej, Pi.single_eq_same, polyEval_one, mul_one, mulVec, dotProduct]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        have hpa : P a j = P j a := congrFun (congrFun hPsym.eq j) a
        rw [hpa]
      · intro b _ hbj
        simp [ej, Pi.single_eq_of_ne hbj]
      · intro hj; exact False.elim (hj (Finset.mem_univ j))
    have hrewrite :
        ∑ a : Fin n, ∑ b : Fin n, P a b * (x a * polyEval (ej b) x + x b * polyEval (ej a) x) =
        (∑ a : Fin n, ∑ b : Fin n, P a b * (polyEval (ej a) x * x b)) +
          (∑ a : Fin n, ∑ b : Fin n, P a b * (x a * polyEval (ej b) x)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ ↦ by ring
    change ∑ a : Fin n, ∑ b : Fin n,
        P a b * (x a * polyEval (ej b) x + x b * polyEval (ej a) x) = 2 * (P *ᵥ x.ofLp) j
    rw [hrewrite, hsum1, hsum2]
    ring
  simp_rw [hpd, polyEval_sum, polyEval_mul, polyEval_C, polyEval_X]
  have h1 : x.ofLp ⬝ᵥ ((P * A) *ᵥ x.ofLp) = (P *ᵥ x.ofLp) ⬝ᵥ (A *ᵥ x.ofLp) := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
    have hvt : x.ofLp ᵥ* P = P *ᵥ x.ofLp := by
      calc x.ofLp ᵥ* P = x.ofLp ᵥ* Pᵀ := by rw [hPsym.eq]
        _ = P *ᵥ x.ofLp := Matrix.vecMul_transpose P x.ofLp
    rw [hvt]
  have h2 : x.ofLp ⬝ᵥ ((Aᵀ * P) *ᵥ x.ofLp) = (A *ᵥ x.ofLp) ⬝ᵥ (P *ᵥ x.ofLp) := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  rw [Matrix.add_mulVec, dotProduct_add, h1, h2, dotProduct_comm (P *ᵥ x.ofLp) (A *ᵥ x.ofLp)]
  simp only [dotProduct, mulVec]
  rw [← two_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

private lemma exists_pos_mul_norm_sq_le_quadForm {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) :
    ∃ c > 0, ∀ x : EuclideanSpace ℝ (Fin n), c * ‖x‖ ^ 2 ≤ x.ofLp ⬝ᵥ (M *ᵥ x.ofLp) := by
  by_cases hn : n = 0
  · subst hn
    refine ⟨1, zero_lt_one, fun x ↦ ?_⟩
    have hx : x = 0 := Subsingleton.elim x 0
    simp [hx]
  · have : NeZero n := ⟨hn⟩
    let S : Set (EuclideanSpace ℝ (Fin n)) := Metric.sphere 0 1
    have hS_compact : IsCompact S := isCompact_sphere 0 1
    have hS_ne : S.Nonempty := by
      let e : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (Pi.single (0 : Fin n) (1 : ℝ))
      refine ⟨e, ?_⟩
      rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq]
      simp [e, Pi.single_apply]
    have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ x.ofLp ⬝ᵥ (M *ᵥ x.ofLp)) := by
      have h : (fun x : EuclideanSpace ℝ (Fin n) ↦ x.ofLp ⬝ᵥ (M *ᵥ x.ofLp)) =
          polyEval (quadLyapunovPoly M) := by
        ext x; exact (polyEval_quadLyapunovPoly M x).symm
      rw [h]
      exact continuous_polyEval (quadLyapunovPoly M)
    rcases hS_compact.exists_isMinOn hS_ne hcont.continuousOn with ⟨u, huS, hu_min⟩
    have hu_ne : u.ofLp ≠ 0 := by
      intro h0
      have hu0 : u = 0 := by ext j; exact congrFun h0 j
      rw [Metric.mem_sphere, dist_zero_right, hu0, norm_zero] at huS
      norm_num at huS
    have hc_pos : 0 < u.ofLp ⬝ᵥ (M *ᵥ u.ofLp) := by
      simpa [star_trivial] using (Matrix.posDef_iff_dotProduct_mulVec.mp hM).2 hu_ne
    refine ⟨u.ofLp ⬝ᵥ (M *ᵥ u.ofLp), hc_pos, fun x ↦ ?_⟩
    by_cases hx0 : x = 0
    · simp [hx0]
    · have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      let y : EuclideanSpace ℝ (Fin n) := ‖x‖⁻¹ • x
      have hyS : y ∈ S := by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ hnorm_pos.ne']
      have hy_ge : u.ofLp ⬝ᵥ (M *ᵥ u.ofLp) ≤ y.ofLp ⬝ᵥ (M *ᵥ y.ofLp) := hu_min hyS
      have hscale : y.ofLp ⬝ᵥ (M *ᵥ y.ofLp) = (‖x‖ ^ 2)⁻¹ * (x.ofLp ⬝ᵥ (M *ᵥ x.ofLp)) := by
        have hy_ofLp : y.ofLp = ‖x‖⁻¹ • x.ofLp := rfl
        rw [hy_ofLp, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul,
          smul_eq_mul]
        ring
      rw [hscale] at hy_ge
      have hmul := mul_le_mul_of_nonneg_right hy_ge (sq_nonneg ‖x‖)
      rwa [mul_assoc, mul_comm (x.ofLp ⬝ᵥ (M *ᵥ x.ofLp)), ← mul_assoc,
        inv_mul_cancel₀ (sq_pos_of_pos hnorm_pos).ne', one_mul] at hmul

/-- Any linear switched system admitting a common quadratic Lyapunov matrix $P$ satisfying
Eq. (9) (`SatisfiesCommonQuadraticLMI A P`) possesses the compact absorbing ellipsoid
$\{x \in \mathbb{R}^n \mid x^\mathrm{T} P x \le 1\}$ (via Theorem 1). -/
theorem isAbsorbingSet_ellipsoid_of_commonQuadraticLMI {n N : ℕ} [NeZero N]
    {A : Fin N → Matrix (Fin n) (Fin n) ℝ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hLMI : SatisfiesCommonQuadraticLMI A P) :
    IsCompact {x : EuclideanSpace ℝ (Fin n) | polyEval (quadLyapunovPoly P) x ≤ 1} ∧
      IsAbsorbingSet (linearSwitchedField A)
        {x : EuclideanSpace ℝ (Fin n) | polyEval (quadLyapunovPoly P) x ≤ 1} := by
  rcases hLMI with ⟨hP, hQ⟩
  have hPsym : P.IsSymm := Matrix.isHermitian_iff_isSymm.mp hP.isHermitian
  rcases exists_pos_mul_norm_sq_le_quadForm hP with ⟨cP, hcP_pos, hcP⟩
  have hV_ge : ∀ x : EuclideanSpace ℝ (Fin n),
      cP * lpEvenNormPow 1 x ≤ polyEval (quadLyapunovPoly P) x := by
    intro x
    rw [polyEval_quadLyapunovPoly]
    have hlp : lpEvenNormPow 1 x = ‖x‖ ^ 2 := by
      rw [lpEvenNormPow_def, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun j _ ↦ by simp [Real.norm_eq_abs, sq_abs]
    rw [hlp]
    exact hcP x
  have hB_compact : IsCompact {x : EuclideanSpace ℝ (Fin n) |
      polyEval (quadLyapunovPoly P) x ≤ 1} :=
    isCompact_sublevel_of_lpEvenNormPow_le hcP_pos Nat.one_pos hV_ge
  have hq_ex : ∀ i : Fin N, ∃ c > 0, ∀ x : EuclideanSpace ℝ (Fin n),
      c * ‖x‖ ^ 2 ≤ x.ofLp ⬝ᵥ ((-(P * A i + (A i)ᵀ * P)) *ᵥ x.ofLp) :=
    fun i ↦ exists_pos_mul_norm_sq_le_quadForm (hQ i)
  choose cQ hcQ_pos hcQ using hq_ex
  let cMin : ℝ := Finset.univ.inf' Finset.univ_nonempty cQ
  have hcMin_pos : 0 < cMin := (Finset.lt_inf'_iff _).mpr fun i _ ↦ hcQ_pos i
  have hB_upper : ∃ M > 0, ∀ x : EuclideanSpace ℝ (Fin n),
      polyEval (quadLyapunovPoly P) x ≤ M * ‖x‖ ^ 2 := by
    by_cases hn : n = 0
    · subst hn
      refine ⟨1, zero_lt_one, fun x ↦ ?_⟩
      have hx : x = 0 := Subsingleton.elim x 0
      simp [hx]
    · let S : Set (EuclideanSpace ℝ (Fin n)) := Metric.sphere 0 1
      have hS_ne : S.Nonempty := by
        have : NeZero n := ⟨hn⟩
        refine ⟨WithLp.toLp 2 (Pi.single (0 : Fin n) (1 : ℝ)), ?_⟩
        rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq]
        simp [Pi.single_apply]
      rcases (isCompact_sphere (0 : EuclideanSpace ℝ (Fin n)) 1).exists_isMaxOn hS_ne
          (continuous_polyEval (quadLyapunovPoly P)).continuousOn with ⟨u, _, hu_max⟩
      let M : ℝ := max (polyEval (quadLyapunovPoly P) u) 1
      refine ⟨M, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun x ↦ ?_⟩
      by_cases hx0 : x = 0
      · simp [hx0]
      · have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
        let y : EuclideanSpace ℝ (Fin n) := ‖x‖⁻¹ • x
        have hyS : y ∈ S := by
          rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm,
            inv_mul_cancel₀ hnorm_pos.ne']
        have hy_le : polyEval (quadLyapunovPoly P) y ≤ M :=
          le_trans (hu_max hyS) (le_max_left _ _)
        have hscale : polyEval (quadLyapunovPoly P) y =
            (‖x‖ ^ 2)⁻¹ * polyEval (quadLyapunovPoly P) x := by
          rw [polyEval_quadLyapunovPoly, polyEval_quadLyapunovPoly]
          have hy_ofLp : y.ofLp = ‖x‖⁻¹ • x.ofLp := rfl
          rw [hy_ofLp, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul,
            smul_eq_mul]
          ring
        rw [hscale] at hy_le
        have hmul := mul_le_mul_of_nonneg_right hy_le (sq_nonneg ‖x‖)
        rwa [mul_assoc, mul_comm (polyEval (quadLyapunovPoly P) x), ← mul_assoc,
          inv_mul_cancel₀ (sq_pos_of_pos hnorm_pos).ne', one_mul] at hmul
  rcases hB_upper with ⟨M, hM_pos, hM⟩
  let ρ : ℝ := cMin / M
  have hρ_pos : 0 < ρ := div_pos hcMin_pos hM_pos
  have hfront : ∀ x ∈ frontier {y : EuclideanSpace ℝ (Fin n) |
      polyEval (quadLyapunovPoly P) y ≤ 1}, polyEval (quadLyapunovPoly P) x = 1 := by
    intro x hx
    have hclosed : IsClosed {y : EuclideanSpace ℝ (Fin n) |
        polyEval (quadLyapunovPoly P) y ≤ 1} :=
      isClosed_le (continuous_polyEval (quadLyapunovPoly P)) continuous_const
    have hle : polyEval (quadLyapunovPoly P) x ≤ 1 := by
      have := hx.1
      rwa [hclosed.closure_eq] at this
    have hopen : IsOpen {y : EuclideanSpace ℝ (Fin n) |
        polyEval (quadLyapunovPoly P) y < 1} :=
      isOpen_lt (continuous_polyEval (quadLyapunovPoly P)) continuous_const
    have hsub : {y : EuclideanSpace ℝ (Fin n) | polyEval (quadLyapunovPoly P) y < 1} ⊆
        interior {y : EuclideanSpace ℝ (Fin n) | polyEval (quadLyapunovPoly P) y ≤ 1} :=
      interior_maximal (fun _ (hy : polyEval (quadLyapunovPoly P) _ < 1) ↦
        show polyEval (quadLyapunovPoly P) _ ≤ 1 from le_of_lt hy) hopen
    have hnotlt : ¬ (polyEval (quadLyapunovPoly P) x < 1) := fun hlt ↦ hx.2 (hsub hlt)
    linarith
  have hdot : ∀ x ∈ ({y : EuclideanSpace ℝ (Fin n) |
      polyEval (quadLyapunovPoly P) y ≤ 1})ᶜ,
      maxDirectionalDeriv (linearSwitchedField A) (polyEval (quadLyapunovPoly P)) x ≤ -ρ := by
    intro x hx
    have hx_gt : 1 < polyEval (quadLyapunovPoly P) x := by simpa using hx
    have hnorm_ge : 1 / M ≤ ‖x‖ ^ 2 := by
      rw [div_le_iff₀ hM_pos]
      linarith [hM x]
    rw [maxDirectionalDeriv_le_iff]
    intro i
    rw [linearSwitchedField_apply, inner_gradient_quadLyapunovPoly hPsym (A i) x]
    have hci : cMin ≤ cQ i := Finset.inf'_le cQ (Finset.mem_univ i)
    have hq_i := hcQ i x
    rw [Matrix.neg_mulVec, dotProduct_neg] at hq_i
    have h1 : cMin * ‖x‖ ^ 2 ≤ -(x.ofLp ⬝ᵥ ((P * A i + (A i)ᵀ * P) *ᵥ x.ofLp)) :=
      le_trans (mul_le_mul_of_nonneg_right hci (sq_nonneg ‖x‖)) hq_i
    have h2 : ρ ≤ cMin * ‖x‖ ^ 2 := by
      dsimp [ρ]
      calc cMin / M = cMin * (1 / M) := by ring
        _ ≤ cMin * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_left hnorm_ge hcMin_pos.le
    linarith
  exact ⟨hB_compact, isAbsorbingSet_of_lyapunov_boundary
    (contDiff_one_polyEval (quadLyapunovPoly P))
    hB_compact hρ_pos hfront (fun x hx ↦ by simpa using hx) hdot⟩

/-- Any linear switched system admitting a common quadratic Lyapunov matrix $P$ satisfying
Eq. (9) is globally asymptotically stable under arbitrary switching (combining Theorem 1
with Theorem 4). -/
theorem isSwitchedGloballyAsymptoticallyStable_of_commonQuadraticLMI {n N : ℕ} [NeZero N]
    {A : Fin N → Matrix (Fin n) (Fin n) ℝ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hLMI : SatisfiesCommonQuadraticLMI A P) :
    IsSwitchedGloballyAsymptoticallyStable (linearSwitchedField A) := by
  have habs := isAbsorbingSet_ellipsoid_of_commonQuadraticLMI hLMI
  exact isSwitchedGloballyAsymptoticallyStable_of_isAbsorbingSet A habs.1 habs.2

/-! ### Section IV-A: Planar Linear Switched System on $b \in [0.1, 5.36]$ -/

/-- Subsystem matrices $A_1 = \begin{pmatrix} 0 & 1 \\ -0.1 & -2 \end{pmatrix}$ and
$A_2(b) = \begin{pmatrix} 0 & 1 \\ -b & -2 \end{pmatrix}$ of Example IV-A (Eq. (8),
`Sufficient_Stability_for_a_Class_of_Switched_Systems.tex:274-278`). -/
noncomputable def ex1Matrices (b : ℝ) : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ
  | ⟨0, _⟩ => !![(0 : ℝ), 1; -(1 / 10 : ℝ), -2]
  | ⟨1, _⟩ => !![(0 : ℝ), 1; -b, -2]

/-- Explicit rational common quadratic Lyapunov matrix
$P = \begin{pmatrix} 273/100 & 1 \\ 1 & 1 \end{pmatrix}$ certifying the LMI (9) for
Example IV-A across the entire interval $b \in [0.1, 5.36]$. -/
noncomputable def ex1CommonQuadraticMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(273 / 100 : ℝ), 1; 1, 1]

/-- Exact LMI certificate for Example IV-A
(`Sufficient_Stability_for_a_Class_of_Switched_Systems.tex:279-283`):
`ex1CommonQuadraticMatrix` satisfies Eq. (9) for every parameter $b \in [0.1, 5.36]$. -/
theorem satisfiesCommonQuadraticLMI_ex1_of_mem_Icc {b : ℝ}
    (hb : b ∈ Icc (1 / 10 : ℝ) (536 / 100 : ℝ)) :
    SatisfiesCommonQuadraticLMI (ex1Matrices b) ex1CommonQuadraticMatrix := by
  rw [satisfiesCommonQuadraticLMI_iff]
  refine ⟨?_, fun i ↦ ?_⟩
  · apply posDef_of_symm_fin2_lin
    · simp [ex1CommonQuadraticMatrix]
    · simp [ex1CommonQuadraticMatrix]
    · simp [ex1CommonQuadraticMatrix]; norm_num
  · fin_cases i
    · apply posDef_of_symm_fin2_lin <;>
        simp [ex1Matrices, ex1CommonQuadraticMatrix, Matrix.mul_apply, Fin.sum_univ_two] <;>
        norm_num
    · apply posDef_of_symm_fin2_lin
      · simp [ex1Matrices, ex1CommonQuadraticMatrix, Matrix.mul_apply, Fin.sum_univ_two]; ring
      · simp [ex1Matrices, ex1CommonQuadraticMatrix, Matrix.mul_apply, Fin.sum_univ_two]
        linarith [hb.1]
      · simp [ex1Matrices, ex1CommonQuadraticMatrix, Matrix.mul_apply, Fin.sum_univ_two]
        have hlo : (1 / 10 : ℝ) ≤ b := hb.1
        have hhi : b ≤ 536 / 100 := hb.2
        nlinarith

/-- Global asymptotic stability of Example IV-A under arbitrary switching for all
$b \in [0.1, 5.36]$, established via the common quadratic Lyapunov LMI (9). -/
theorem isSwitchedGloballyAsymptoticallyStable_ex1_of_mem_Icc {b : ℝ}
    (hb : b ∈ Icc (1 / 10 : ℝ) (536 / 100 : ℝ)) :
    IsSwitchedGloballyAsymptoticallyStable (linearSwitchedField (ex1Matrices b)) :=
  isSwitchedGloballyAsymptoticallyStable_of_commonQuadraticLMI
    (satisfiesCommonQuadraticLMI_ex1_of_mem_Icc hb)

/-! ### Section IV-A: Degree-12 Homogeneous SOS Certificate and Stability at $b = 12$ -/

private lemma isSumSq_C_mul_sq_lin {n : ℕ} {c : ℝ} (hc : 0 ≤ c) (p : MvPolynomial (Fin n) ℝ) :
    IsSumSq (C c * p ^ 2) := by
  have h1 : IsSumSq (C c : MvPolynomial (Fin n) ℝ) := isSumSq_C_of_nonneg hc
  have h2 : IsSumSq (p ^ 2) := by rw [sq]; exact IsSumSq.mul_self p
  exact h1.mul h2

private lemma isSumSq_pair_abs (r : ℝ) (u v : MvPolynomial (Fin 2) ℝ) :
    IsSumSq (C (|r| / 2) * u ^ 2 + C r * (u * v) + C (|r| / 2) * v ^ 2) := by
  rcases le_or_gt 0 r with hr | hr
  · rw [abs_of_nonneg hr]
    have h : C (r / 2) * u ^ 2 + C r * (u * v) + C (r / 2) * v ^ 2 =
        C (r / 2) * (u + v) ^ 2 := by
      rw [show (C r : MvPolynomial (Fin 2) ℝ) = C (2 * (r / 2)) from congrArg C (by ring),
        map_mul, map_ofNat]
      ring
    rw [h]
    exact isSumSq_C_mul_sq_lin (by linarith) (u + v)
  · rw [abs_of_neg hr]
    have h : C (-r / 2) * u ^ 2 + C r * (u * v) + C (-r / 2) * v ^ 2 =
        C (-r / 2) * (u - v) ^ 2 := by
      rw [show (C r : MvPolynomial (Fin 2) ℝ) = C (-(2 * (-r / 2))) from congrArg C (by ring),
        map_neg, map_mul, map_ofNat]
      ring
    rw [h]
    exact isSumSq_C_mul_sq_lin (by linarith) (u - v)

/-- Homogeneous bivariate polynomial of degree 12 specified by its 13 coefficients. -/
private noncomputable def homog12 (c : Fin 13 → ℝ) : MvPolynomial (Fin 2) ℝ :=
  C (c 0) * X 0 ^ 12 + C (c 1) * (X 0 ^ 11 * X 1) + C (c 2) * (X 0 ^ 10 * X 1 ^ 2) +
    C (c 3) * (X 0 ^ 9 * X 1 ^ 3) + C (c 4) * (X 0 ^ 8 * X 1 ^ 4) +
    C (c 5) * (X 0 ^ 7 * X 1 ^ 5) + C (c 6) * (X 0 ^ 6 * X 1 ^ 6) +
    C (c 7) * (X 0 ^ 5 * X 1 ^ 7) + C (c 8) * (X 0 ^ 4 * X 1 ^ 8) +
    C (c 9) * (X 0 ^ 3 * X 1 ^ 9) + C (c 10) * (X 0 ^ 2 * X 1 ^ 10) +
    C (c 11) * (X 0 * X 1 ^ 11) + C (c 12) * X 1 ^ 12

/-- Homogeneous bivariate polynomial of degree 6 specified by its 7 coefficients. -/
private noncomputable def homog6 (a : Fin 7 → ℝ) : MvPolynomial (Fin 2) ℝ :=
  C (a 0) * X 0 ^ 6 + C (a 1) * (X 0 ^ 5 * X 1) + C (a 2) * (X 0 ^ 4 * X 1 ^ 2) +
    C (a 3) * (X 0 ^ 3 * X 1 ^ 3) + C (a 4) * (X 0 ^ 2 * X 1 ^ 4) +
    C (a 5) * (X 0 * X 1 ^ 5) + C (a 6) * X 1 ^ 6

/-- Tridiagonal diagonal-dominance SOS criterion for a degree-12 homogeneous bivariate
polynomial. -/
private lemma isSumSq_homog12_of_tridiag (r : Fin 13 → ℝ)
    (h0 : |r 1| / 2 ≤ r 0)
    (h2 : (|r 1| + |r 3|) / 2 ≤ r 2)
    (h4 : (|r 3| + |r 5|) / 2 ≤ r 4)
    (h6 : (|r 5| + |r 7|) / 2 ≤ r 6)
    (h8 : (|r 7| + |r 9|) / 2 ≤ r 8)
    (h10 : (|r 9| + |r 11|) / 2 ≤ r 10)
    (h12 : |r 11| / 2 ≤ r 12) :
    IsSumSq (homog12 r) := by
  let m : Fin 7 → MvPolynomial (Fin 2) ℝ := fun j ↦ X 0 ^ (6 - j.1) * X 1 ^ j.1
  have hpair : ∀ j : Fin 6, IsSumSq (C (|r ⟨2 * j.1 + 1, by omega⟩| / 2) * m ⟨j.1, by omega⟩ ^ 2 +
      C (r ⟨2 * j.1 + 1, by omega⟩) * (m ⟨j.1, by omega⟩ * m ⟨j.1 + 1, by omega⟩) +
      C (|r ⟨2 * j.1 + 1, by omega⟩| / 2) * m ⟨j.1 + 1, by omega⟩ ^ 2) :=
    fun j ↦ isSumSq_pair_abs _ _ _
  have hid : homog12 r =
      (C (|r 1| / 2) * m 0 ^ 2 + C (r 1) * (m 0 * m 1) + C (|r 1| / 2) * m 1 ^ 2) +
      (C (|r 3| / 2) * m 1 ^ 2 + C (r 3) * (m 1 * m 2) + C (|r 3| / 2) * m 2 ^ 2) +
      (C (|r 5| / 2) * m 2 ^ 2 + C (r 5) * (m 2 * m 3) + C (|r 5| / 2) * m 3 ^ 2) +
      (C (|r 7| / 2) * m 3 ^ 2 + C (r 7) * (m 3 * m 4) + C (|r 7| / 2) * m 4 ^ 2) +
      (C (|r 9| / 2) * m 4 ^ 2 + C (r 9) * (m 4 * m 5) + C (|r 9| / 2) * m 5 ^ 2) +
      (C (|r 11| / 2) * m 5 ^ 2 + C (r 11) * (m 5 * m 6) + C (|r 11| / 2) * m 6 ^ 2) +
      C (r 0 - |r 1| / 2) * m 0 ^ 2 +
      C (r 2 - |r 1| / 2 - |r 3| / 2) * m 1 ^ 2 +
      C (r 4 - |r 3| / 2 - |r 5| / 2) * m 2 ^ 2 +
      C (r 6 - |r 5| / 2 - |r 7| / 2) * m 3 ^ 2 +
      C (r 8 - |r 7| / 2 - |r 9| / 2) * m 4 ^ 2 +
      C (r 10 - |r 9| / 2 - |r 11| / 2) * m 5 ^ 2 +
      C (r 12 - |r 11| / 2) * m 6 ^ 2 := by
    dsimp [homog12, m]
    simp only [map_sub]
    ring
  rw [hid]
  exact ((((((((((((hpair 0).add (hpair 1)).add (hpair 2)).add (hpair 3)).add (hpair 4)).add
    (hpair 5)).add (isSumSq_C_mul_sq_lin (by linarith) (m 0))).add
    (isSumSq_C_mul_sq_lin (by linarith) (m 1))).add
    (isSumSq_C_mul_sq_lin (by linarith) (m 2))).add
    (isSumSq_C_mul_sq_lin (by linarith) (m 3))).add
    (isSumSq_C_mul_sq_lin (by linarith) (m 4))).add
    (isSumSq_C_mul_sq_lin (by linarith) (m 5))).add
    (isSumSq_C_mul_sq_lin (by linarith) (m 6))

/-- Convolution coefficient of $x_0^{12-k} x_1^k$ in $w (A^2 + B^2)$ for degree-6 polynomials
$A, B$. -/
private noncomputable def twoSqConv (w : ℝ) (a b : Fin 7 → ℝ) : Fin 13 → ℝ
  | ⟨0, _⟩ => w * (a 0 * a 0 + b 0 * b 0)
  | ⟨1, _⟩ => w * (2 * (a 0 * a 1 + b 0 * b 1))
  | ⟨2, _⟩ => w * (2 * (a 0 * a 2 + b 0 * b 2) + a 1 * a 1 + b 1 * b 1)
  | ⟨3, _⟩ => w * (2 * (a 0 * a 3 + a 1 * a 2 + b 0 * b 3 + b 1 * b 2))
  | ⟨4, _⟩ => w * (2 * (a 0 * a 4 + a 1 * a 3 + b 0 * b 4 + b 1 * b 3) + a 2 * a 2 + b 2 * b 2)
  | ⟨5, _⟩ => w * (2 * (a 0 * a 5 + a 1 * a 4 + a 2 * a 3 + b 0 * b 5 + b 1 * b 4 + b 2 * b 3))
  | ⟨6, _⟩ => w * (2 * (a 0 * a 6 + a 1 * a 5 + a 2 * a 4 + b 0 * b 6 + b 1 * b 5 + b 2 * b 4) +
      a 3 * a 3 + b 3 * b 3)
  | ⟨7, _⟩ => w * (2 * (a 1 * a 6 + a 2 * a 5 + a 3 * a 4 + b 1 * b 6 + b 2 * b 5 + b 3 * b 4))
  | ⟨8, _⟩ => w * (2 * (a 2 * a 6 + a 3 * a 5 + b 2 * b 6 + b 3 * b 5) + a 4 * a 4 + b 4 * b 4)
  | ⟨9, _⟩ => w * (2 * (a 3 * a 6 + a 4 * a 5 + b 3 * b 6 + b 4 * b 5))
  | ⟨10, _⟩ => w * (2 * (a 4 * a 6 + b 4 * b 6) + a 5 * a 5 + b 5 * b 5)
  | ⟨11, _⟩ => w * (2 * (a 5 * a 6 + b 5 * b 6))
  | ⟨12, _⟩ => w * (a 6 * a 6 + b 6 * b 6)

/-- Exact algebraic identity decomposing `homog12 c` as $w (A^2 + B^2)$ plus its degree-12
coefficient residual. -/
private lemma homog12_eq_two_sq_add_residual (c : Fin 13 → ℝ) (w : ℝ) (a b : Fin 7 → ℝ) :
    homog12 c = C w * (homog6 a ^ 2 + homog6 b ^ 2) +
      homog12 (fun k ↦ c k - twoSqConv w a b k) := by
  dsimp [homog12, homog6, twoSqConv]
  simp only [map_sub, map_add, map_mul, map_ofNat]
  ring

/-- Two-square plus tridiagonal residual SOS certificate for a degree-12 homogeneous bivariate
polynomial `homog12 c`. -/
private lemma isSumSq_homog12_of_two_sq_tridiag (c : Fin 13 → ℝ) (w : ℝ) (a b : Fin 7 → ℝ)
    (hw : 0 ≤ w)
    (h0 : |c 1 - twoSqConv w a b 1| / 2 ≤ c 0 - twoSqConv w a b 0)
    (h2 : (|c 1 - twoSqConv w a b 1| + |c 3 - twoSqConv w a b 3|) / 2 ≤
      c 2 - twoSqConv w a b 2)
    (h4 : (|c 3 - twoSqConv w a b 3| + |c 5 - twoSqConv w a b 5|) / 2 ≤
      c 4 - twoSqConv w a b 4)
    (h6 : (|c 5 - twoSqConv w a b 5| + |c 7 - twoSqConv w a b 7|) / 2 ≤
      c 6 - twoSqConv w a b 6)
    (h8 : (|c 7 - twoSqConv w a b 7| + |c 9 - twoSqConv w a b 9|) / 2 ≤
      c 8 - twoSqConv w a b 8)
    (h10 : (|c 9 - twoSqConv w a b 9| + |c 11 - twoSqConv w a b 11|) / 2 ≤
      c 10 - twoSqConv w a b 10)
    (h12 : |c 11 - twoSqConv w a b 11| / 2 ≤ c 12 - twoSqConv w a b 12) :
    IsSumSq (homog12 c) := by
  rw [homog12_eq_two_sq_add_residual c w a b]
  have h1 : IsSumSq (C w * (homog6 a ^ 2 + homog6 b ^ 2)) := by
    rw [mul_add]
    exact (isSumSq_C_mul_sq_lin hw (homog6 a)).add (isSumSq_C_mul_sq_lin hw (homog6 b))
  exact h1.add (isSumSq_homog12_of_tridiag _ h0 h2 h4 h6 h8 h10 h12)

/-- Coefficient array of the degree-12 homogeneous polynomial Lyapunov function reported in
Section IV-A at $b = 12$ (`Sufficient_Stability_for_a_Class_of_Switched_Systems.tex:287-293`). -/
private noncomputable def ex1LyapunovCoeffs : Fin 13 → ℝ
  | ⟨0, _⟩ => 13268 / 10
  | ⟨1, _⟩ => 39970355 / 10000
  | ⟨2, _⟩ => 13366
  | ⟨3, _⟩ => 22545
  | ⟨4, _⟩ => 24318
  | ⟨5, _⟩ => 17999
  | ⟨6, _⟩ => 10097
  | ⟨7, _⟩ => 43336 / 10
  | ⟨8, _⟩ => 13792 / 10
  | ⟨9, _⟩ => 30499 / 100
  | ⟨10, _⟩ => 44607 / 1000
  | ⟨11, _⟩ => 39466 / 10000
  | ⟨12, _⟩ => 1836 / 10000

/-- The degree-12 homogeneous polynomial Lyapunov function $V(x)$ computed by SOSTOOLS for
Example IV-A at $b = 12$ (`Sufficient_Stability_for_a_Class_of_Switched_Systems.tex:287-293`). -/
noncomputable def ex1HomogeneousLyapunovPoly : MvPolynomial (Fin 2) ℝ :=
  C (13268 / 10 : ℝ) * X 0 ^ 12 +
    C (39970355 / 10000 : ℝ) * (X 0 ^ 11 * X 1) +
    C (13366 : ℝ) * (X 0 ^ 10 * X 1 ^ 2) +
    C (22545 : ℝ) * (X 0 ^ 9 * X 1 ^ 3) +
    C (24318 : ℝ) * (X 0 ^ 8 * X 1 ^ 4) +
    C (17999 : ℝ) * (X 0 ^ 7 * X 1 ^ 5) +
    C (10097 : ℝ) * (X 0 ^ 6 * X 1 ^ 6) +
    C (43336 / 10 : ℝ) * (X 0 ^ 5 * X 1 ^ 7) +
    C (13792 / 10 : ℝ) * (X 0 ^ 4 * X 1 ^ 8) +
    C (30499 / 100 : ℝ) * (X 0 ^ 3 * X 1 ^ 9) +
    C (44607 / 1000 : ℝ) * (X 0 ^ 2 * X 1 ^ 10) +
    C (39466 / 10000 : ℝ) * (X 0 * X 1 ^ 11) +
    C (1836 / 10000 : ℝ) * X 1 ^ 12

private lemma ex1HomogeneousLyapunovPoly_eq_homog12 :
    ex1HomogeneousLyapunovPoly = homog12 ex1LyapunovCoeffs := rfl

/-- Polynomial vector fields for the two linear subsystems of Example IV-A at parameter $b$. -/
noncomputable def ex1PolyField (b : ℝ) : Fin 2 → Fin 2 → MvPolynomial (Fin 2) ℝ
  | ⟨0, _⟩, ⟨0, _⟩ => X 1
  | ⟨0, _⟩, ⟨1, _⟩ => -C (1 / 10 : ℝ) * X 0 - C (2 : ℝ) * X 1
  | ⟨1, _⟩, ⟨0, _⟩ => X 1
  | ⟨1, _⟩, ⟨1, _⟩ => -C b * X 0 - C (2 : ℝ) * X 1

/-- The polynomial vector fields `ex1PolyField b` evaluate identically to
`linearSwitchedField (ex1Matrices b)`. -/
theorem polyVecEval_ex1PolyField_eq_linearSwitchedField (b : ℝ) (i : Fin 2) :
    polyVecEval (ex1PolyField b i) = linearSwitchedField (ex1Matrices b) i := by
  ext x j
  fin_cases i <;> fin_cases j <;>
    simp [ex1PolyField, ex1Matrices, linearSwitchedField_apply, linearVecField_apply,
      mulVec, dotProduct, Fin.sum_univ_two] <;> ring

/-- Coefficient formula for $-f \cdot \nabla(\mathrm{homog12}\ c) - \delta (x_1^{12} + x_2^{12})$
along $f(x) = (x_2, -b x_1 - 2 x_2)$. -/
private noncomputable def negDeriv12Coeffs (c : Fin 13 → ℝ) (b δ : ℝ) : Fin 13 → ℝ
  | ⟨0, _⟩ => b * c 1 - δ
  | ⟨1, _⟩ => -12 * c 0 + 2 * b * c 2 + 2 * c 1
  | ⟨2, _⟩ => -11 * c 1 + 3 * b * c 3 + 4 * c 2
  | ⟨3, _⟩ => -10 * c 2 + 4 * b * c 4 + 6 * c 3
  | ⟨4, _⟩ => -9 * c 3 + 5 * b * c 5 + 8 * c 4
  | ⟨5, _⟩ => -8 * c 4 + 6 * b * c 6 + 10 * c 5
  | ⟨6, _⟩ => -7 * c 5 + 7 * b * c 7 + 12 * c 6
  | ⟨7, _⟩ => -6 * c 6 + 8 * b * c 8 + 14 * c 7
  | ⟨8, _⟩ => -5 * c 7 + 9 * b * c 9 + 16 * c 8
  | ⟨9, _⟩ => -4 * c 8 + 10 * b * c 10 + 18 * c 9
  | ⟨10, _⟩ => -3 * c 9 + 11 * b * c 11 + 20 * c 10
  | ⟨11, _⟩ => -2 * c 10 + 12 * b * c 12 + 22 * c 11
  | ⟨12, _⟩ => -c 11 + 24 * c 12 - δ

private lemma neg_polyDirectionalDeriv_homog12 (c : Fin 13 → ℝ) (b δ : ℝ) :
    -polyDirectionalDeriv
        (fun j : Fin 2 ↦ if j = 0 then X 1 else -C b * X 0 - C (2 : ℝ) * X 1)
        (homog12 c) - C δ * lpEvenPoly 2 6 =
      homog12 (negDeriv12Coeffs c b δ) := by
  rw [polyDirectionalDeriv_def, lpEvenPoly_def, Fin.sum_univ_two, Fin.sum_univ_two]
  dsimp [homog12, negDeriv12Coeffs]
  simp only [Fin.isValue, map_add, map_sub, map_mul, map_neg, map_ofNat, Derivation.leibniz,
    MvPolynomial.pderiv_C, MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X, smul_eq_mul,
    Pi.single_eq_same, Pi.single_eq_of_ne (show (0 : Fin 2) ≠ 1 by decide),
    Pi.single_eq_of_ne (show (1 : Fin 2) ≠ 0 by decide)]
  ring

private noncomputable def ex1VCertA : Fin 7 → ℝ
  | ⟨0, _⟩ => 93129 / 1250
  | ⟨1, _⟩ => -(159529 / 2500)
  | ⟨2, _⟩ => -(182923 / 400)
  | ⟨3, _⟩ => -(651429 / 2500)
  | ⟨4, _⟩ => -(77557 / 10000)
  | ⟨5, _⟩ => 14291 / 1250
  | ⟨6, _⟩ => 1

private noncomputable def ex1VCertB : Fin 7 → ℝ
  | ⟨0, _⟩ => 462207 / 10000
  | ⟨1, _⟩ => 220857 / 625
  | ⟨2, _⟩ => 71991 / 400
  | ⟨3, _⟩ => -(871583 / 5000)
  | ⟨4, _⟩ => -(1031257 / 10000)
  | ⟨5, _⟩ => -(119539 / 10000)
  | ⟨6, _⟩ => 0

private noncomputable def ex1Mode0CertA : Fin 7 → ℝ
  | ⟨0, _⟩ => -(3087 / 1000)
  | ⟨1, _⟩ => -(247867 / 5000)
  | ⟨2, _⟩ => 1138959 / 5000
  | ⟨3, _⟩ => 30893 / 1250
  | ⟨4, _⟩ => -(284277 / 5000)
  | ⟨5, _⟩ => -(24159 / 10000)
  | ⟨6, _⟩ => 1

private noncomputable def ex1Mode0CertB : Fin 7 → ℝ
  | ⟨0, _⟩ => 11873 / 400
  | ⟨1, _⟩ => -(2023679 / 10000)
  | ⟨2, _⟩ => -(486301 / 5000)
  | ⟨3, _⟩ => 1454369 / 10000
  | ⟨4, _⟩ => 87301 / 5000
  | ⟨5, _⟩ => -(3263 / 400)
  | ⟨6, _⟩ => 0

private noncomputable def ex1Mode1CertA : Fin 7 → ℝ
  | ⟨0, _⟩ => -(142488027 / 1000000)
  | ⟨1, _⟩ => -(21307541 / 100000)
  | ⟨2, _⟩ => 283742163 / 1000000
  | ⟨3, _⟩ => 465396681 / 1000000
  | ⟨4, _⟩ => 46929207 / 250000
  | ⟨5, _⟩ => 5247567 / 200000
  | ⟨6, _⟩ => 1

private noncomputable def ex1Mode1CertB : Fin 7 → ℝ
  | ⟨0, _⟩ => -(4538099 / 15625)
  | ⟨1, _⟩ => -(53533239 / 50000)
  | ⟨2, _⟩ => -(586004739 / 500000)
  | ⟨3, _⟩ => -(126679799 / 250000)
  | ⟨4, _⟩ => -(87481449 / 1000000)
  | ⟨5, _⟩ => -(599801 / 125000)
  | ⟨6, _⟩ => 0

/-- Exact SOS certificate showing $V(x) - 0.001 \|x\|_{12}^{12}$ is SOS for the degree-12
homogeneous Lyapunov polynomial `ex1HomogeneousLyapunovPoly` of Section IV-A. -/
theorem isSumSq_ex1HomogeneousLyapunovPoly_sub_lpEven :
    IsSumSq (ex1HomogeneousLyapunovPoly - C (1 / 1000 : ℝ) * lpEvenPoly 2 6) := by
  let cSub : Fin 13 → ℝ := fun k ↦
    ex1LyapunovCoeffs k - (if k.1 = 0 ∨ k.1 = 12 then (1 / 1000 : ℝ) else 0)
  have hsub : ex1HomogeneousLyapunovPoly - C (1 / 1000 : ℝ) * lpEvenPoly 2 6 = homog12 cSub := by
    rw [ex1HomogeneousLyapunovPoly_eq_homog12, lpEvenPoly_def, Fin.sum_univ_two]
    dsimp [homog12, cSub]
    simp only [map_sub, sub_zero]
    ring
  rw [hsub]
  apply isSumSq_homog12_of_two_sq_tridiag cSub (863 / 5000) ex1VCertA ex1VCertB (by norm_num) <;>
    · dsimp only [cSub, twoSqConv, ex1LyapunovCoeffs, ex1VCertA, ex1VCertB]
      norm_num

/-- `ex1HomogeneousLyapunovPoly` is SOS (`IsSumSq`). -/
theorem isSumSq_ex1HomogeneousLyapunovPoly : IsSumSq ex1HomogeneousLyapunovPoly := by
  have hlp : IsSumSq (C (1 / 1000 : ℝ) * lpEvenPoly 2 6) := by
    rw [lpEvenPoly_def, Fin.sum_univ_two, mul_add]
    have h0 : (X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ) ^ (2 * 6) = (X 0 ^ 6) ^ 2 := by ring
    have h1 : (X (1 : Fin 2) : MvPolynomial (Fin 2) ℝ) ^ (2 * 6) = (X 1 ^ 6) ^ 2 := by ring
    rw [h0, h1]
    exact (isSumSq_C_mul_sq_lin (by norm_num) (X 0 ^ 6)).add
      (isSumSq_C_mul_sq_lin (by norm_num) (X 1 ^ 6))
  have heq : ex1HomogeneousLyapunovPoly =
      (ex1HomogeneousLyapunovPoly - C (1 / 1000 : ℝ) * lpEvenPoly 2 6) +
        C (1 / 1000 : ℝ) * lpEvenPoly 2 6 := by ring
  rw [heq]
  exact isSumSq_ex1HomogeneousLyapunovPoly_sub_lpEven.add hlp

/-- `ex1HomogeneousLyapunovPoly` dominates $0.001 \|x\|_{12}^{12}$ pointwise ($\delta = 0.001$,
$\ell = 6$). -/
theorem ex1HomogeneousLyapunovPoly_ge_lpEven (x : EuclideanSpace ℝ (Fin 2)) :
    (1 / 1000 : ℝ) * lpEvenNormPow 6 x ≤ polyEval ex1HomogeneousLyapunovPoly x := by
  have h := polyEval_nonneg_of_isSumSq isSumSq_ex1HomogeneousLyapunovPoly_sub_lpEven x
  simp only [polyEval_sub, polyEval_mul, polyEval_C, polyEval_lpEvenPoly] at h
  linarith

/-- `ex1HomogeneousLyapunovPoly` vanishes at the origin ($V(0) = 0$). -/
theorem polyEval_ex1HomogeneousLyapunovPoly_zero :
    polyEval ex1HomogeneousLyapunovPoly 0 = 0 := by
  simp [ex1HomogeneousLyapunovPoly]

/-- Complete exact SOS certificate for equation (2) across both subsystems of Example IV-A at
$b = 12$, with $\beta = 0$, $\delta = 0.001$, $\ell = 6$, and $p_i = 0$
(`Sufficient_Stability_for_a_Class_of_Switched_Systems.tex:285-294`). -/
theorem ex1_deg12_eq2_sos_certificate (i : Fin 2) :
    IsSumSq (-polyDirectionalDeriv (ex1PolyField 12 i) ex1HomogeneousLyapunovPoly -
      (0 : MvPolynomial (Fin 2) ℝ) * (normSqPoly 2 - C (0 : ℝ)) -
      C (1 / 1000 : ℝ) * lpEvenPoly 2 6) := by
  fin_cases i
  · have hf : ex1PolyField 12 0 =
        fun j : Fin 2 ↦ if j = 0 then X 1 else -C (1 / 10 : ℝ) * X 0 - C (2 : ℝ) * X 1 := by
      ext j; fin_cases j <;> simp [ex1PolyField]
    change IsSumSq (-polyDirectionalDeriv (ex1PolyField 12 0) ex1HomogeneousLyapunovPoly -
      (0 : MvPolynomial (Fin 2) ℝ) * (normSqPoly 2 - C (0 : ℝ)) -
      C (1 / 1000 : ℝ) * lpEvenPoly 2 6)
    rw [zero_mul, sub_zero, hf, ex1HomogeneousLyapunovPoly_eq_homog12,
      neg_polyDirectionalDeriv_homog12]
    apply isSumSq_homog12_of_two_sq_tridiag _ (561 / 1250) ex1Mode0CertA ex1Mode0CertB
      (by norm_num) <;>
      · dsimp only [negDeriv12Coeffs, twoSqConv, ex1LyapunovCoeffs, ex1Mode0CertA, ex1Mode0CertB]
        norm_num
  · have hf : ex1PolyField 12 1 =
        fun j : Fin 2 ↦ if j = 0 then X 1 else -C (12 : ℝ) * X 0 - C (2 : ℝ) * X 1 := by
      ext j; fin_cases j <;> simp [ex1PolyField]
    change IsSumSq (-polyDirectionalDeriv (ex1PolyField 12 1) ex1HomogeneousLyapunovPoly -
      (0 : MvPolynomial (Fin 2) ℝ) * (normSqPoly 2 - C (0 : ℝ)) -
      C (1 / 1000 : ℝ) * lpEvenPoly 2 6)
    rw [zero_mul, sub_zero, hf, ex1HomogeneousLyapunovPoly_eq_homog12,
      neg_polyDirectionalDeriv_homog12]
    apply isSumSq_homog12_of_two_sq_tridiag _ (4583 / 10000) ex1Mode1CertA ex1Mode1CertB
      (by norm_num) <;>
      · dsimp only [negDeriv12Coeffs, twoSqConv, ex1LyapunovCoeffs, ex1Mode1CertA, ex1Mode1CertB]
        norm_num

/-- Compact absorbing set for Example IV-A at $b = 12$, certified via the exact degree-12
homogeneous Lyapunov polynomial `ex1HomogeneousLyapunovPoly` at $\beta = 0, \gamma = 1$. -/
theorem isAbsorbingSet_ex1_deg12_sublevel :
    IsCompact {x : EuclideanSpace ℝ (Fin 2) | polyEval ex1HomogeneousLyapunovPoly x ≤ 1} ∧
      IsAbsorbingSet (linearSwitchedField (ex1Matrices 12))
        {x : EuclideanSpace ℝ (Fin 2) | polyEval ex1HomogeneousLyapunovPoly x ≤ 1} := by
  have h := isAbsorbingSet_sublevel_of_beta_zero_of_eval_zero_eq_zero
    (f := ex1PolyField 12) (V := ex1HomogeneousLyapunovPoly) (p := fun _ ↦ 0)
    (δ := 1 / 1000) (γ := 1) (ℓ := 6)
    (by norm_num) (by norm_num) zero_lt_one
    ex1HomogeneousLyapunovPoly_ge_lpEven polyEval_ex1HomogeneousLyapunovPoly_zero
    (fun _ ↦ IsSumSq.zero) ex1_deg12_eq2_sos_certificate
  have hfeq : (fun i ↦ polyVecEval (ex1PolyField 12 i)) = linearSwitchedField (ex1Matrices 12) := by
    funext i
    exact polyVecEval_ex1PolyField_eq_linearSwitchedField 12 i
  rwa [hfeq] at h

/-- Global asymptotic stability of Example IV-A at $b = 12$ under arbitrary switching
(`Sufficient_Stability_for_a_Class_of_Switched_Systems.tex:294`), established from the exact
degree-12 homogeneous Lyapunov polynomial `ex1HomogeneousLyapunovPoly` via Theorems 3 and 4. -/
theorem isSwitchedGloballyAsymptoticallyStable_ex1_12 :
    IsSwitchedGloballyAsymptoticallyStable (linearSwitchedField (ex1Matrices 12)) :=
  isSwitchedGloballyAsymptoticallyStable_of_isAbsorbingSet (ex1Matrices 12)
    isAbsorbingSet_ex1_deg12_sublevel.1 isAbsorbingSet_ex1_deg12_sublevel.2

end Papers.arxiv_2306_09757
