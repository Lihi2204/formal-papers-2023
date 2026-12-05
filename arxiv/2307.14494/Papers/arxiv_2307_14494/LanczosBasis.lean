module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hanwen Zhang, Vladimir Rokhlin, "Finding
   roots of complex analytic functions via generalized colleague matrices", arXiv:2307.14494,
   https://arxiv.org/abs/2307.14494, DOI: https://doi.org/10.1007/s10444-024-10174-z. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_14494.ColleagueMatrix
public import Papers.arxiv_2307_14494.ComplexLanczos
public import Papers.arxiv_2307_14494.MaximumPrinciple

/-!
# Complex Lanczos Three-Term Polynomial Bases and Reorthogonalization

This module formalizes Section 3.2.1 and the exact-arithmetic reorthogonalization identity of
Section 5.1 in Hanwen Zhang and Vladimir Rokhlin, *Finding roots of complex analytic functions via
generalized colleague matrices* (`arXiv:2307.14494`), under standard Lean axioms.

## Main declarations

* `Complex.lanczosPoly`, `Complex.eval_lanczosPoly_node`,
  `Complex.isComplexOrthonormal_eval_lanczosPoly`, `Complex.isThreeTermPolyBasis_lanczosPoly`,
  `Complex.exists_lanczos_threeTermPolyBasis`: polynomial sequence $P_j$ extending the complex
  Lanczos vectors on discrete nodes to all of $\mathbb{C}$.
* `Complex.unitSquareSidePoint`, `Complex.unitSquareBoundaryNode`,
  `Complex.unitSquareBoundaryWeight`, `Complex.lanczosBeta_unitSquareBoundary_zero_iff`,
  `Complex.lanczosBeta_unitSquareBoundary_zero_eq_zero`: first-step complex Lanczos breakdown on
  symmetric square-boundary quadrature grids.
* `Complex.reorthogonalize`, `Complex.weightedBilin_reorthogonalize_eq_zero`,
  `Complex.reorthogonalize_reorthogonalize`, `Complex.reorthogonalize_lanczosResidual_eq`:
  exact-arithmetic complex Gram-Schmidt reorthogonalization.
* `Complex.exists_unitSquare_lanczos_colleague_quadratic_witness`: non-degenerate quadratic
  root-recovery witness on `frontier Complex.unitSquare`.

## Source correspondence

* Section 3.2.1 (`\label{sec:poly_three}`, `\label{eq:Z}`–`\label{eq:threeq}`, and symmetric
  square-side breakdown, `main.tex:504-560`).
* Section 5.1 (`\label{eq:reortho}`, `main.tex:1090-1097`).

## Formalization Notes

None.
-/

public section

namespace Complex

open scoped Matrix

private lemma degree_C_mul_le_self (a : ℂ) (p : Polynomial ℂ) :
    (Polynomial.C a * p).degree ≤ p.degree := by
  by_cases ha : a = 0; · simp [ha]
  rw [Polynomial.degree_C_mul ha]

/-! ### Constructive complex Lanczos polynomials -/

private noncomputable def lanczosPolyPair {m : ℕ} (w z : Fin m → ℂ) :
    ℕ → Polynomial ℂ × Polynomial ℂ
  | 0 => (0, Polynomial.C (weightedQuasiNorm w (fun _ ↦ 1))⁻¹)
  | j + 1 =>
    let p := lanczosPolyPair w z j; let b : Fin m → ℂ := fun _ ↦ 1; let Z := Matrix.diagonal z
    (p.2, Polynomial.C (lanczosBeta w b Z j)⁻¹ * (Polynomial.X * p.2 -
      (if j = 0 then 0 else Polynomial.C (lanczosBeta w b Z (j - 1)) * p.1) -
      Polynomial.C (lanczosAlpha w b Z j) * p.2))

/-- Constructive complex Lanczos polynomial sequence $P_j \in \mathbb{C}[X]$ built from complex
weights $w \in \mathbb{C}^m$ and nodes $z \in \mathbb{C}^m$, matching
`lanczosVec w (fun _ ↦ 1) (Matrix.diagonal z)`. -/
noncomputable def lanczosPoly {m : ℕ} (w z : Fin m → ℂ) (j : ℕ) : Polynomial ℂ :=
  (lanczosPolyPair w z j).2

@[simp, grind =]
theorem lanczosPoly_zero {m : ℕ} (w z : Fin m → ℂ) :
    lanczosPoly w z 0 = Polynomial.C (weightedQuasiNorm w (fun _ ↦ 1))⁻¹ := by rfl

@[simp, grind =]
theorem lanczosPoly_succ {m : ℕ} (w z : Fin m → ℂ) (j : ℕ) :
    lanczosPoly w z (j + 1) =
      Polynomial.C (lanczosBeta w (fun _ ↦ 1) (Matrix.diagonal z) j)⁻¹ *
        (Polynomial.X * lanczosPoly w z j -
          (if j = 0 then 0 else Polynomial.C (lanczosBeta w (fun _ ↦ 1) (Matrix.diagonal z) (j - 1))
            * lanczosPoly w z (j - 1)) -
          Polynomial.C (lanczosAlpha w (fun _ ↦ 1) (Matrix.diagonal z) j) *
            lanczosPoly w z j) := by cases j <;> rfl

theorem lanczosPoly_def {m : ℕ} (w z : Fin m → ℂ) (j : ℕ) :
    lanczosPoly w z j = if j = 0 then Polynomial.C (weightedQuasiNorm w (fun _ ↦ 1))⁻¹
      else Polynomial.C (lanczosBeta w (fun _ ↦ 1) (Matrix.diagonal z) (j - 1))⁻¹ *
        (Polynomial.X * lanczosPoly w z (j - 1) -
          (if j - 1 = 0 then 0
           else Polynomial.C (lanczosBeta w (fun _ ↦ 1) (Matrix.diagonal z) (j - 2)) *
             lanczosPoly w z (j - 2)) -
          Polynomial.C (lanczosAlpha w (fun _ ↦ 1) (Matrix.diagonal z) (j - 1)) *
            lanczosPoly w z (j - 1)) := by cases j <;> simp

/-- Evaluating `lanczosPoly w z j` at $z_i$ agrees with entry $i$ of
`lanczosVec w (fun _ ↦ 1) (Matrix.diagonal z) j`. -/
theorem eval_lanczosPoly_node {m : ℕ} (w z : Fin m → ℂ) (j : ℕ) (i : Fin m) :
    (lanczosPoly w z j).eval (z i) = lanczosVec w (fun _ ↦ 1) (Matrix.diagonal z) j i := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    rcases j with _ | k; · simp
    rw [lanczosPoly_succ, lanczosVec_succ]
    rcases k with _ | r
    · rw [lanczosResidual_zero]
      simp only [↓reduceIte, sub_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C,
        Polynomial.eval_X, Pi.smul_apply, Pi.sub_apply, Matrix.mulVec_diagonal, smul_eq_mul,
        ih 0 (Nat.zero_lt_succ 0)]
    · rw [lanczosResidual_succ]
      simp only [Nat.add_one_sub_one, Nat.succ_ne_zero, ↓reduceIte, Polynomial.eval_mul,
        Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X, Pi.smul_apply, Pi.sub_apply,
        Matrix.mulVec_diagonal, smul_eq_mul, ih (r + 1) (Nat.lt_succ_self (r + 1)),
        ih r (Nat.lt_succ_of_lt (Nat.lt_succ_self r))]

/-- Provided the complex Lanczos iteration from $b = (1, \ldots, 1)^T$ and $Z = \mathrm{diag}(z)$
does not break down through step $n$, the nodal evaluations $(P_j(z_i))_{i < m}$ form a complex
$w$-orthonormal family in $\mathbb{C}^m$. -/
theorem isComplexOrthonormal_eval_lanczosPoly {m n : ℕ} {w z : Fin m → ℂ}
    (hb : weightedNormSq w (fun _ ↦ 1) ≠ 0)
    (hβ : ∀ j < n, lanczosBeta w (fun _ ↦ 1) (Matrix.diagonal z) j ≠ 0) :
    IsComplexOrthonormal w
      (fun (j : Fin (n + 1)) (i : Fin m) ↦ (lanczosPoly w z j).eval (z i)) := by
  rw [show (fun (j : Fin (n + 1)) (i : Fin m) ↦ (lanczosPoly w z j).eval (z i)) =
    fun j : Fin (n + 1) ↦ lanczosVec w (fun _ ↦ 1) (Matrix.diagonal z) j from
      funext₂ fun j i ↦ eval_lanczosPoly_node w z j i]
  exact isComplexOrthonormal_lanczosVec (weightedBilin_diagonal_mulVec_symm w z) hb hβ

private lemma degree_lanczosPoly {m n : ℕ} {w z : Fin m → ℂ}
    (hb : weightedNormSq w (fun _ ↦ 1) ≠ 0)
    (hβ : ∀ j < n, lanczosBeta w (fun _ ↦ 1) (Matrix.diagonal z) j ≠ 0) :
    ∀ j ≤ n, (lanczosPoly w z j).degree = (j : WithBot ℕ) := by
  intro j; induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hjn; rcases j with _ | k
    · rw [lanczosPoly_zero]
      exact Polynomial.degree_C (inv_ne_zero ((weightedQuasiNorm_eq_zero_iff w _).not.mpr hb))
    · have hk_lt : k < n := Nat.lt_of_succ_le hjn
      have hk_deg : (lanczosPoly w z k).degree = (k : WithBot ℕ) :=
        ih k (Nat.lt_succ_self k) hk_lt.le
      have hX_deg : (Polynomial.X * lanczosPoly w z k).degree = ((k + 1 : ℕ) : WithBot ℕ) := by
        rw [Polynomial.degree_mul, Polynomial.degree_X, hk_deg, Nat.cast_add, Nat.cast_one,
          add_comm]
      have hprev_lt : (if k = 0 then (0 : Polynomial ℂ)
           else Polynomial.C (lanczosBeta w (fun _ ↦ 1) (Matrix.diagonal z) (k - 1)) *
             lanczosPoly w z (k - 1)).degree < (Polynomial.X * lanczosPoly w z k).degree := by
        rw [hX_deg]; split_ifs with hk0; · simp
        refine (degree_C_mul_le_self _ _).trans_lt ?_
        rw [ih (k - 1) (by omega) (by omega)]
        exact WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le (Nat.sub_le k 1))
      have hsub1_deg : (Polynomial.X * lanczosPoly w z k - (if k = 0 then 0 else
          Polynomial.C (lanczosBeta w (fun _ ↦ 1) (Matrix.diagonal z) (k - 1)) *
            lanczosPoly w z (k - 1))).degree = ((k + 1 : ℕ) : WithBot ℕ) := by
        rw [Polynomial.degree_sub_eq_left_of_degree_lt hprev_lt, hX_deg]
      rw [lanczosPoly_succ, Polynomial.degree_C_mul (inv_ne_zero (hβ k hk_lt)),
        Polynomial.degree_sub_eq_left_of_degree_lt (by
          rw [hsub1_deg]; exact (degree_C_mul_le_self _ _).trans_lt
            (hk_deg ▸ WithBot.coe_lt_coe.mpr (Nat.lt_succ_self k))), hsub1_deg]

/-- Provided the complex Lanczos iteration from $b = (1, \ldots, 1)^T$ and $Z = \mathrm{diag}(z)$
does not break down through step $n$, `lanczosPoly w z 0`, ..., `lanczosPoly w z n` form a
three-term polynomial basis with recurrence coefficients `lanczosAlpha` and `lanczosBeta`. -/
theorem isThreeTermPolyBasis_lanczosPoly {m n : ℕ} {w z : Fin m → ℂ}
    (hb : weightedNormSq w (fun _ ↦ 1) ≠ 0)
    (hβ : ∀ j < n, lanczosBeta w (fun _ ↦ 1) (Matrix.diagonal z) j ≠ 0) :
    Polynomial.IsThreeTermPolyBasis (fun j : Fin (n + 1) ↦ lanczosPoly w z j)
      (fun j : Fin n ↦ lanczosAlpha w (fun _ ↦ 1) (Matrix.diagonal z) j)
      (fun j : Fin n ↦ lanczosBeta w (fun _ ↦ 1) (Matrix.diagonal z) j) := by
  refine Polynomial.isThreeTermPolyBasis_iff.mpr
    ⟨fun j ↦ degree_lanczosPoly hb hβ j j.is_le, fun j ↦ ?_⟩
  have hsucc := congr_arg
    (fun q ↦ Polynomial.C (lanczosBeta w (fun _ ↦ 1) (Matrix.diagonal z) j) * q)
    (lanczosPoly_succ w z j)
  rw [← mul_assoc, ← Polynomial.C_mul, mul_inv_cancel₀ (hβ j j.isLt), map_one, one_mul,
    show (if (j : ℕ) = 0 then (0 : Polynomial ℂ)
      else Polynomial.C (lanczosBeta w (fun _ ↦ 1) (Matrix.diagonal z) ((j : ℕ) - 1)) *
        lanczosPoly w z ((j : ℕ) - 1)) =
      (if hj : 1 ≤ (j : ℕ) then
        Polynomial.C (lanczosBeta w (fun _ ↦ 1) (Matrix.diagonal z) ((j : ℕ) - 1)) *
          lanczosPoly w z ((j : ℕ) - 1) else 0) by
      by_cases hj0 : (j : ℕ) = 0 <;> simp [hj0, Nat.one_le_iff_ne_zero.mpr]] at hsucc
  simp only [Fin.val_castSucc, Fin.val_succ]; linear_combination -hsucc

/-- Existence and properties of complex Lanczos polynomial bases: given $z, w \in \mathbb{C}^m$
such that the complex Lanczos orthogonalization with $Z = \mathrm{diag}(z)$ and
$b = (1, \ldots, 1)^T$ does not break down through step $n$, one has $n + 1 \le m$ and there exist
polynomials $P_0, \ldots, P_n \in \mathbb{C}[X]$ and vectors $\alpha, \beta \in \mathbb{C}^n$
forming a three-term polynomial basis whose nodal evaluations are complex $w$-orthonormal. -/
theorem exists_lanczos_threeTermPolyBasis {m n : ℕ} {w z : Fin m → ℂ}
    (hb : weightedNormSq w (fun _ ↦ 1) ≠ 0)
    (hβ : ∀ j < n, lanczosBeta w (fun _ ↦ 1) (Matrix.diagonal z) j ≠ 0) :
    n + 1 ≤ m ∧
      ∃ (P : Fin (n + 1) → Polynomial ℂ) (α β : Fin n → ℂ),
        Polynomial.IsThreeTermPolyBasis P α β ∧
        IsComplexOrthonormal w (fun j i ↦ (P j).eval (z i)) ∧
        ∀ (j : Fin n) (ζ : ℂ), ζ * (P j.castSucc).eval ζ =
          (if hj : 1 ≤ (j : ℕ) then β ⟨(j : ℕ) - 1, by omega⟩ * (P ⟨(j : ℕ) - 1, by omega⟩).eval ζ
           else 0) + α j * (P j.castSucc).eval ζ + β j * (P j.succ).eval ζ :=
  let horth := isComplexOrthonormal_eval_lanczosPoly hb hβ
  let hbasis := isThreeTermPolyBasis_lanczosPoly hb hβ
  ⟨horth.card_le, _, _, _, hbasis, horth, fun j ζ ↦ hbasis.eval_three_term j ζ⟩

/-! ### Symmetric square-side breakdown on `unitSquare` -/

/-- Parameterization of the four sides of `unitSquare = [-1, 1] ×ℂ [-1, 1]` sending
`(0, x) ↦ x - i`, `(1, x) ↦ 1 + i x`, `(2, x) ↦ x + i`, and `(3, x) ↦ -1 + i x`. -/
def unitSquareSidePoint (s : Fin 4) (x : ℝ) : ℂ :=
  match s with
  | 0 => (x : ℂ) - I | 1 => 1 + I * (x : ℂ) | 2 => (x : ℂ) + I | 3 => -1 + I * (x : ℂ)

theorem unitSquareSidePoint_def (s : Fin 4) (x : ℝ) :
    unitSquareSidePoint s x = match s with
      | 0 => (x : ℂ) - I | 1 => 1 + I * (x : ℂ) | 2 => (x : ℂ) + I | 3 => -1 + I * (x : ℂ) := by rfl

/-- Placing 1D nodes `t : Fin k → ℝ` along the four sides of `unitSquare` produces `4 * k` boundary
nodes in $\mathbb{C}$ indexed via `finProdFinEquiv : Fin 4 × Fin k ≃ Fin (4 * k)`. -/
def unitSquareBoundaryNode {k : ℕ} (t : Fin k → ℝ) (idx : Fin (4 * k)) : ℂ :=
  unitSquareSidePoint (finProdFinEquiv.symm idx).1 (t (finProdFinEquiv.symm idx).2)

theorem unitSquareBoundaryNode_def {k : ℕ} (t : Fin k → ℝ) (idx : Fin (4 * k)) :
    unitSquareBoundaryNode t idx =
      unitSquareSidePoint (finProdFinEquiv.symm idx).1 (t (finProdFinEquiv.symm idx).2) := by rfl

@[simp, grind =]
theorem unitSquareBoundaryNode_finProdFinEquiv {k : ℕ} (t : Fin k → ℝ) (s : Fin 4) (r : Fin k) :
    unitSquareBoundaryNode t (finProdFinEquiv (s, r)) = unitSquareSidePoint s (t r) := by
  simp [unitSquareBoundaryNode_def]

/-- Whenever $|t_r| \le 1$ for all $r$, every `unitSquareBoundaryNode t idx` lies on
`frontier unitSquare`. -/
theorem unitSquareBoundaryNode_mem_frontier_unitSquare {k : ℕ} {t : Fin k → ℝ}
    (ht : ∀ r : Fin k, |t r| ≤ 1) (idx : Fin (4 * k)) :
    unitSquareBoundaryNode t idx ∈ frontier unitSquare := by
  obtain ⟨⟨s, r⟩, rfl⟩ := finProdFinEquiv.surjective idx
  rw [unitSquareBoundaryNode_finProdFinEquiv, unitSquare_def, mem_frontier_squareDomain_iff]
  have htr := ht r; fin_cases s <;> simp [unitSquareSidePoint_def, htr]

/-- Assigning 1D quadrature weights `ω : Fin k → ℝ` to each of the four sides of `unitSquare`. -/
def unitSquareBoundaryWeight {k : ℕ} (ω : Fin k → ℝ) (idx : Fin (4 * k)) : ℂ :=
  (ω (finProdFinEquiv.symm idx).2 : ℂ)

theorem unitSquareBoundaryWeight_def {k : ℕ} (ω : Fin k → ℝ) (idx : Fin (4 * k)) :
    unitSquareBoundaryWeight ω idx = (ω (finProdFinEquiv.symm idx).2 : ℂ) := by rfl

@[simp, grind =]
theorem unitSquareBoundaryWeight_finProdFinEquiv {k : ℕ} (ω : Fin k → ℝ) (s : Fin 4) (r : Fin k) :
    unitSquareBoundaryWeight ω (finProdFinEquiv (s, r)) = (ω r : ℂ) := by
  simp [unitSquareBoundaryWeight_def]

/-- Squared complex quasi-norm of the all-ones vector under equal four-side weights on
`unitSquare`: $[b, b]_w = 4 \sum_{r=0}^{k-1} \omega_r$. -/
theorem weightedNormSq_unitSquareBoundaryWeight {k : ℕ} (ω : Fin k → ℝ) :
    weightedNormSq (unitSquareBoundaryWeight ω) (fun _ ↦ 1) =
      4 * ((∑ r : Fin k, ω r : ℝ) : ℂ) := by
  rw [weightedNormSq_def, weightedBilin_def, ← finProdFinEquiv.sum_comp,
    Fintype.sum_prod_type_right]
  simp only [Fin.sum_univ_four, unitSquareBoundaryWeight_finProdFinEquiv, mul_one]
  push_cast; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Exact characterization of first-step Lanczos breakdown on the four sides of `unitSquare` with
equal side weights `ω`: assuming $\sum_r \omega_r \ne 0$, $\beta_1 = 0$ if and only if
$\sum_r \omega_r t_r = 0$. -/
theorem lanczosBeta_unitSquareBoundary_zero_iff {k : ℕ} {t ω : Fin k → ℝ}
    (hω : ∑ r : Fin k, ω r ≠ 0) :
    lanczosBeta (unitSquareBoundaryWeight ω) (fun _ ↦ 1)
        (Matrix.diagonal (unitSquareBoundaryNode t)) 0 = 0 ↔
      ∑ r : Fin k, ω r * t r = 0 := by
  let w := unitSquareBoundaryWeight ω; let z := unitSquareBoundaryNode t
  let b : Fin (4 * k) → ℂ := fun _ ↦ 1; let Z := Matrix.diagonal z
  have hb_ne : weightedNormSq w b ≠ 0 := by
    rw [weightedNormSq_unitSquareBoundaryWeight]
    exact mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr hω)
  have hs_ne : weightedQuasiNorm w b ≠ 0 := (weightedQuasiNorm_eq_zero_iff w b).not.mpr hb_ne
  have hq0_unit : weightedBilin w (lanczosVec w b Z 0) (lanczosVec w b Z 0) = 1 := by
    rw [lanczosVec_zero, ← weightedNormSq_def, weightedNormSq_smul, inv_pow,
      ← weightedQuasiNorm_sq w b, inv_mul_cancel₀ (pow_ne_zero 2 hs_ne)]
  have hZb2 : weightedBilin w (Z *ᵥ b) (Z *ᵥ b) = 0 := by
    rw [weightedBilin_def, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type_right]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    simp only [Z, b, w, z, Fin.sum_univ_four, Matrix.mulVec_diagonal,
      unitSquareBoundaryWeight_finProdFinEquiv, unitSquareBoundaryNode_finProdFinEquiv,
      unitSquareSidePoint_def, mul_one]
    linear_combination (2 * (ω r : ℂ) * ((t r : ℂ) ^ 2 + 1)) * I_sq
  have hZq0_sq : weightedBilin w (Z *ᵥ lanczosVec w b Z 0) (Z *ᵥ lanczosVec w b Z 0) = 0 := by
    rw [lanczosVec_zero, Matrix.mulVec_smul, weightedBilin_smul_left, weightedBilin_smul_right,
      hZb2, mul_zero, mul_zero]
  have hres_sq : weightedNormSq w (lanczosResidual w b Z 0) = -(lanczosAlpha w b Z 0) ^ 2 := by
    rw [weightedNormSq_def, lanczosResidual_zero, weightedBilin_sub_left, weightedBilin_sub_right,
      weightedBilin_sub_right, weightedBilin_smul_left, weightedBilin_smul_right,
      weightedBilin_smul_left, weightedBilin_smul_right, hZq0_sq, hq0_unit,
      weightedBilin_comm w (Z *ᵥ lanczosVec w b Z 0) (lanczosVec w b Z 0), ← lanczosAlpha_apply]
    ring
  have hα0 : lanczosAlpha w b Z 0 =
      (weightedNormSq w b)⁻¹ * (2 * (1 + I) * ((∑ r : Fin k, ω r * t r : ℝ) : ℂ)) := by
    rw [lanczosAlpha_apply, lanczosVec_zero, Matrix.mulVec_smul, weightedBilin_smul_left,
      weightedBilin_smul_right, ← mul_assoc, ← sq, inv_pow, weightedQuasiNorm_sq]; congr 1
    rw [weightedBilin_def, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type_right]
    simp only [Z, b, w, z, Fin.sum_univ_four, Matrix.mulVec_diagonal,
      unitSquareBoundaryWeight_finProdFinEquiv, unitSquareBoundaryNode_finProdFinEquiv,
      unitSquareSidePoint_def, mul_one]
    push_cast; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ ↦ by ring
  have h1I_ne : (1 + I : ℂ) ≠ 0 := fun h0 ↦ by
    have hre : (1 + I : ℂ).re = 0 := congr_arg Complex.re h0; norm_num at hre
  rw [lanczosBeta_apply, weightedQuasiNorm_eq_zero_iff, hres_sq, neg_eq_zero, sq_eq_zero_iff, hα0,
    mul_eq_zero, inv_eq_zero, or_iff_right hb_ne, mul_eq_zero,
    or_iff_right (mul_ne_zero two_ne_zero h1I_ne), ofReal_eq_zero]

/-- Symmetric square-side breakdown: for any 1D quadrature rule $(t, \omega)$ with
$\sum_r \omega_r \ne 0$ and $\sum_r \omega_r t_r = 0$, placing the rule on all four sides of
`unitSquare` gives $[b, b]_w \ne 0$ yet $\beta_1 = 0$. -/
theorem lanczosBeta_unitSquareBoundary_zero_eq_zero {k : ℕ} {t ω : Fin k → ℝ}
    (hω : ∑ r : Fin k, ω r ≠ 0) (hsym : ∑ r : Fin k, ω r * t r = 0) :
    weightedNormSq (unitSquareBoundaryWeight ω) (fun _ ↦ 1) ≠ 0 ∧
      lanczosBeta (unitSquareBoundaryWeight ω) (fun _ ↦ 1)
        (Matrix.diagonal (unitSquareBoundaryNode t)) 0 = 0 :=
  ⟨by rw [weightedNormSq_unitSquareBoundaryWeight]
      exact mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr hω),
   (lanczosBeta_unitSquareBoundary_zero_iff hω).mpr hsym⟩

/-! ### Complex Gram-Schmidt reorthogonalization -/

/-- Full complex bilinear Gram-Schmidt reorthogonalization
$v \mapsto v - \sum_{r=0}^{k-1} [v, q_r]_w q_r$. -/
def reorthogonalize {m k : ℕ} (w : Fin m → ℂ) (q : Fin k → Fin m → ℂ) (v : Fin m → ℂ) :
    Fin m → ℂ := v - ∑ r : Fin k, weightedBilin w v (q r) • q r

theorem reorthogonalize_def {m k : ℕ} (w : Fin m → ℂ) (q : Fin k → Fin m → ℂ) (v : Fin m → ℂ) :
    reorthogonalize w q v = v - ∑ r : Fin k, weightedBilin w v (q r) • q r := by rfl

@[simp, grind =]
theorem reorthogonalize_apply {m k : ℕ} (w : Fin m → ℂ) (q : Fin k → Fin m → ℂ)
    (v : Fin m → ℂ) (i : Fin m) :
    reorthogonalize w q v i = v i - ∑ r : Fin k, weightedBilin w v (q r) * q r i := by
  simp [reorthogonalize_def]

/-- Reorthogonalizing any $v \in \mathbb{C}^m$ against a complex $w$-orthonormal family $q$
produces a vector strictly $w$-orthogonal to every $q_r$. -/
theorem weightedBilin_reorthogonalize_eq_zero {m k : ℕ} {w : Fin m → ℂ}
    {q : Fin k → Fin m → ℂ} (hq : IsComplexOrthonormal w q) (v : Fin m → ℂ) (r : Fin k) :
    weightedBilin w (reorthogonalize w q v) (q r) = 0 := by
  rw [reorthogonalize_def, weightedBilin_sub_left, weightedBilin_sum_left,
    Finset.sum_eq_single r
      (fun s _ hsr ↦ by rw [weightedBilin_smul_left, hq.apply_ne hsr, mul_zero])
      (fun h ↦ absurd (Finset.mem_univ r) h),
    weightedBilin_smul_left, hq.apply_self r, mul_one, sub_self]

/-- Reorthogonalize is idempotent when $q$ is complex $w$-orthonormal. -/
theorem reorthogonalize_reorthogonalize {m k : ℕ} {w : Fin m → ℂ}
    {q : Fin k → Fin m → ℂ} (hq : IsComplexOrthonormal w q) (v : Fin m → ℂ) :
    reorthogonalize w q (reorthogonalize w q v) = reorthogonalize w q v := by
  rw [reorthogonalize_def]; simp [weightedBilin_reorthogonalize_eq_zero hq v]

/-- If $v$ is already $w$-orthogonal to every $q_r$, then `reorthogonalize w q v = v`. -/
theorem reorthogonalize_eq_self_of_orth {m k : ℕ} {w : Fin m → ℂ}
    {q : Fin k → Fin m → ℂ} {v : Fin m → ℂ}
    (horth : ∀ r : Fin k, weightedBilin w v (q r) = 0) : reorthogonalize w q v = v := by
  rw [reorthogonalize_def]; simp [horth]

/-- In exact arithmetic, for any $w$-self-adjoint matrix $Z \in \mathbb{C}^{m \times m}$ and
non-breakdown through step $n$, reorthogonalizing `lanczosResidual w b Z n` against
`lanczosVec w b Z 0`, ..., `lanczosVec w b Z n` leaves it unchanged. -/
theorem reorthogonalize_lanczosResidual_eq {m n : ℕ} {w b : Fin m → ℂ}
    {Z : Matrix (Fin m) (Fin m) ℂ}
    (hZ : ∀ u v : Fin m → ℂ, weightedBilin w (Z *ᵥ u) v = weightedBilin w u (Z *ᵥ v))
    (hb : weightedNormSq w b ≠ 0) (hβ : ∀ j < n, lanczosBeta w b Z j ≠ 0) :
    reorthogonalize w (fun r : Fin (n + 1) ↦ lanczosVec w b Z r) (lanczosResidual w b Z n) =
      lanczosResidual w b Z n := by
  let q : Fin (n + 1) → Fin m → ℂ := fun i ↦ lanczosVec w b Z i
  have horth : IsComplexOrthonormal w q := isComplexOrthonormal_lanczosVec hZ hb hβ
  refine reorthogonalize_eq_self_of_orth fun r ↦ ?_
  change weightedBilin w (lanczosResidual w b Z n) (q r) = 0
  rcases n with _ | k
  · fin_cases r
    rw [lanczosResidual_zero, weightedBilin_sub_left, weightedBilin_smul_left, lanczosAlpha_apply]
    change weightedBilin w (Z *ᵥ q 0) (q 0) -
      weightedBilin w (q 0) (Z *ᵥ q 0) * weightedBilin w (q 0) (q 0) = 0
    rw [horth.apply_self 0, mul_one, weightedBilin_comm, sub_self]
  · rw [lanczosResidual_succ, weightedBilin_sub_left, weightedBilin_sub_left,
      weightedBilin_smul_left, weightedBilin_smul_left]
    change weightedBilin w (Z *ᵥ q (Fin.last (k + 1))) (q r) -
      lanczosBeta w b Z k * weightedBilin w (q (Fin.last k).castSucc) (q r) -
      lanczosAlpha w b Z (k + 1) * weightedBilin w (q (Fin.last (k + 1))) (q r) = 0
    rcases eq_or_lt_of_le (Fin.le_last r) with rfl | hr_lt
    · rw [horth.apply_ne (Fin.ne_of_val_ne (by simp)), horth.apply_self (Fin.last (k + 1)),
        mul_zero, sub_zero, mul_one, lanczosAlpha_apply]
      dsimp only [q, Fin.val_last]
      rw [weightedBilin_comm, sub_self]
    · let rFin : Fin (k + 1) := ⟨r, hr_lt⟩
      have hlast0 : weightedBilin w (q (Fin.last (k + 1))) (q r) = 0 :=
        horth.apply_ne (Ne.symm hr_lt.ne)
      rw [hlast0, mul_zero, sub_zero, hZ, show r = rFin.castSucc from rfl]
      have hrec : Z *ᵥ q rFin.castSucc =
          (if hj : 1 ≤ (rFin : ℕ) then
            lanczosBeta w b Z ((rFin : ℕ) - 1) • q ⟨(rFin : ℕ) - 1, by omega⟩ else 0) +
          lanczosAlpha w b Z rFin • q rFin.castSucc + lanczosBeta w b Z rFin • q rFin.succ :=
        lanczosVec_three_term_recurrence hβ rFin
      rw [hrec, weightedBilin_add_right, weightedBilin_add_right, weightedBilin_smul_right,
        weightedBilin_smul_right, show weightedBilin w (q (Fin.last (k + 1)))
          (if hj : 1 ≤ (rFin : ℕ) then
            lanczosBeta w b Z ((rFin : ℕ) - 1) • q ⟨(rFin : ℕ) - 1, by omega⟩ else 0) = 0 by
          split_ifs with hj
          · rw [weightedBilin_smul_right, horth.apply_ne (Fin.ne_of_val_ne (by
              simp only [Fin.val_last]; dsimp [rFin]; omega)), mul_zero]
          · simp,
        show weightedBilin w (q (Fin.last (k + 1))) (q rFin.castSucc) = 0 from hlast0,
        mul_zero, add_zero, zero_add]
      by_cases hrk : (r : ℕ) = k
      · rw [show rFin.succ = Fin.last (k + 1) from Fin.ext (by simp [rFin, hrk]),
          horth.apply_self (Fin.last (k + 1)), mul_one, show rFin = Fin.last k from Fin.ext hrk,
          horth.apply_self (Fin.last k).castSucc, mul_one, Fin.val_last, sub_self]
      · rw [horth.apply_ne (Fin.ne_of_val_ne (by
            simp only [Fin.val_last, Fin.val_succ]; dsimp [rFin]; omega)),
          horth.apply_ne (Fin.ne_of_val_ne (Ne.symm hrk)), mul_zero, mul_zero, sub_zero]

/-! ### Concrete non-vacuity witness on `frontier unitSquare` -/

/-- Three concrete boundary nodes $(1, i, -1)^T$ on `frontier unitSquare`. -/
def lanczosWitnessNode : Fin 3 → ℂ := ![1, I, -1]

/-- Three positive real weights $(1/4, 1/2, 1)^T \in [0, 1]^3$ avoiding symmetric breakdown. -/
noncomputable def lanczosWitnessWeight : Fin 3 → ℂ := ![1 / 4, 1 / 2, 1]

/-- End-to-end non-vacuity witness on `unitSquare`: at boundary nodes $z = (1, i, -1)^T$ with
weights $w = (1/4, 1/2, 1)^T$, the complex Lanczos iteration does not break down through $n = 2$,
forms a complex $w$-orthonormal three-term polynomial basis $P_0, P_1, P_2$, and recovers the
distinct interior roots $1/2 \ne i/2$ of $p(X) = (X - 1/2)(X - i/2)$ via the characteristic
polynomial, root multiset, and eigenvalues of the $2 \times 2$ generalized colleague matrix. -/
theorem exists_unitSquare_lanczos_colleague_quadratic_witness :
    (∀ i : Fin 3, lanczosWitnessNode i ∈ frontier unitSquare) ∧
    weightedNormSq lanczosWitnessWeight (fun _ ↦ 1) ≠ 0 ∧
    (∀ j < 2,
      lanczosBeta lanczosWitnessWeight (fun _ ↦ 1) (Matrix.diagonal lanczosWitnessNode) j ≠ 0) ∧
    ∃ (P : Fin 3 → Polynomial ℂ) (α β : Fin 2 → ℂ) (c : Fin 3 → ℂ),
      Polynomial.IsThreeTermPolyBasis P α β ∧
      IsComplexOrthonormal lanczosWitnessWeight (fun j i ↦ (P j).eval (lanczosWitnessNode i)) ∧
      c (Fin.last 2) ≠ 0 ∧
      let p : Polynomial ℂ :=
        (Polynomial.X - Polynomial.C (1 / 2 : ℂ)) * (Polynomial.X - Polynomial.C (I / 2))
      p = ∑ j : Fin 3, Polynomial.C (c j) * P j ∧
      (1 / 2 : ℂ) ∈ interior unitSquare ∧ (I / 2 : ℂ) ∈ interior unitSquare ∧
      (1 / 2 : ℂ) ≠ I / 2 ∧
      (Matrix.colleagueMatrix α β c).charpoly = p ∧
      (Matrix.colleagueMatrix α β c).charpoly.roots = {1 / 2, I / 2} ∧
      ∀ ζ : ℂ, Module.End.HasEigenvalue (Matrix.toLin' (Matrix.colleagueMatrix α β c)) ζ ↔
        ζ = 1 / 2 ∨ ζ = I / 2 := by
  let w := lanczosWitnessWeight; let z := lanczosWitnessNode
  let b : Fin 3 → ℂ := fun _ ↦ 1; let Z := Matrix.diagonal z
  have hfront : ∀ i : Fin 3, z i ∈ frontier unitSquare := fun i ↦ by
    rw [unitSquare_def, mem_frontier_squareDomain_iff]; fin_cases i <;> simp [z, lanczosWitnessNode]
  have hs0 : weightedNormSq w b = 7 / 4 := by
    rw [weightedNormSq_def, weightedBilin_def, Fin.sum_univ_three]
    simp only [w, b, lanczosWitnessWeight, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]; norm_num
  have hb_ne : weightedNormSq w b ≠ 0 := by rw [hs0]; norm_num
  let s0 := weightedQuasiNorm w b
  have hs0_ne : s0 ≠ 0 := (weightedQuasiNorm_eq_zero_iff w b).not.mpr hb_ne
  have hs0_sq : s0 ^ 2 = 7 / 4 := by dsimp only [s0]; rw [weightedQuasiNorm_sq, hs0]
  have hα0 : lanczosAlpha w b Z 0 = -3 / 7 + 2 / 7 * I := by
    rw [lanczosAlpha_apply, lanczosVec_zero, Matrix.mulVec_smul, weightedBilin_smul_left,
      weightedBilin_smul_right, ← mul_assoc, ← sq, inv_pow, hs0_sq, weightedBilin_def,
      Fin.sum_univ_three]
    simp only [w, z, b, Z, lanczosWitnessWeight, lanczosWitnessNode, Matrix.mulVec_diagonal,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  let u1 : Fin 3 → ℂ := Z *ᵥ b - lanczosAlpha w b Z 0 • b
  have hv0 : lanczosResidual w b Z 0 = s0⁻¹ • u1 := by
    rw [lanczosResidual_zero, lanczosVec_zero, Matrix.mulVec_smul, smul_comm (lanczosAlpha w b Z 0),
      ← smul_sub]
  have hI3 : I ^ 3 = -I := by rw [pow_succ, I_sq]; ring
  have hI4 : I ^ 4 = 1 := by rw [show 4 = 2 + 2 from rfl, pow_add, I_sq]; ring
  have hI5 : I ^ 5 = I := by rw [pow_succ, hI4]; ring
  let β0 := lanczosBeta w b Z 0
  have hβ0_sq : β0 ^ 2 = 16 / 49 + 12 / 49 * I := by
    dsimp only [β0]
    rw [lanczosBeta_apply, weightedQuasiNorm_sq, hv0, weightedNormSq_smul, inv_pow, hs0_sq,
      weightedNormSq_def, weightedBilin_def, Fin.sum_univ_three]
    simp only [u1, hα0]; simp only [w, z, b, Z, lanczosWitnessWeight, lanczosWitnessNode,
      Matrix.mulVec_diagonal, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]; ring_nf; rw [I_sq]; ring
  have hβ0_ne : β0 ≠ 0 := fun h0 ↦ by
    have hre := congr_arg Complex.re hβ0_sq; rw [h0] at hre; norm_num at hre
  have hq1 : lanczosVec w b Z 1 = (s0 * β0)⁻¹ • u1 := by
    rw [lanczosVec_succ, hv0, smul_smul, mul_inv_rev]
  have hs0β0_sq : (s0 * β0) ^ 2 = 4 / 7 + 3 / 7 * I := by rw [mul_pow, hs0_sq, hβ0_sq]; ring
  have hinv_s0β0 : (4 / 7 + 3 / 7 * I : ℂ)⁻¹ = 28 / 25 - 21 / 25 * I := by
    apply inv_eq_of_mul_eq_one_right; linear_combination -(63 / 175 : ℂ) * I_sq
  have hα1 : lanczosAlpha w b Z 1 = -114 / 175 - 127 / 175 * I := by
    rw [lanczosAlpha_apply, hq1, Matrix.mulVec_smul, weightedBilin_smul_left,
      weightedBilin_smul_right, ← mul_assoc, ← sq, inv_pow, hs0β0_sq, hinv_s0β0,
      weightedBilin_def, Fin.sum_univ_three]
    simp only [u1, hα0]; simp only [w, z, b, Z, lanczosWitnessWeight, lanczosWitnessNode,
      Matrix.mulVec_diagonal, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]; ring_nf; rw [hI4, hI3, I_sq]; ring
  let u2 : Fin 3 → ℂ := Z *ᵥ u1 - β0 ^ 2 • b - lanczosAlpha w b Z 1 • u1
  have hv1 : lanczosResidual w b Z 1 = (s0 * β0)⁻¹ • u2 := by
    rw [lanczosResidual_succ, hq1, lanczosVec_zero, Matrix.mulVec_smul,
      smul_comm (lanczosAlpha w b Z 1)]; ext i
    simp only [u2, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_inv]
    have hmul : β0 * (s0⁻¹ * b i) = β0⁻¹ * s0⁻¹ * (β0 ^ 2 * b i) := by
      have h1 : β0 = β0⁻¹ * β0 ^ 2 := by rw [sq, ← mul_assoc, inv_mul_cancel₀ hβ0_ne, one_mul]
      conv_lhs => rw [h1]
      ring
    rw [hmul]; ring
  have hβ1_ne : lanczosBeta w b Z 1 ≠ 0 := by
    rw [lanczosBeta_apply, Ne, weightedQuasiNorm_eq_zero_iff, hv1, weightedNormSq_smul]
    refine mul_ne_zero (pow_ne_zero 2 (inv_ne_zero (mul_ne_zero hs0_ne hβ0_ne))) ?_
    have hu2 : weightedNormSq w u2 = 32 / 25 - 24 / 25 * I := by
      rw [weightedNormSq_def, weightedBilin_def, Fin.sum_univ_three]
      simp only [u2, u1, hβ0_sq, hα1, hα0]; simp only [w, z, b, Z, lanczosWitnessWeight,
        lanczosWitnessNode, Matrix.mulVec_diagonal, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring_nf; rw [hI4, hI3, I_sq]; ring
    intro h0; have hre := congr_arg Complex.re (h0.symm.trans hu2); norm_num at hre
  have hβ : ∀ j < 2, lanczosBeta w b Z j ≠ 0 := fun j hj ↦ by
    interval_cases j; · exact hβ0_ne
    exact hβ1_ne
  let P : Fin 3 → Polynomial ℂ := fun j ↦ lanczosPoly w z j
  let α : Fin 2 → ℂ := fun j ↦ lanczosAlpha w b Z j
  let β : Fin 2 → ℂ := fun j ↦ lanczosBeta w b Z j
  have hP : Polynomial.IsThreeTermPolyBasis P α β := isThreeTermPolyBasis_lanczosPoly hb_ne hβ
  let p : Polynomial ℂ :=
    (Polynomial.X - Polynomial.C (1 / 2 : ℂ)) * (Polynomial.X - Polynomial.C (I / 2))
  have hp_monic : p.Monic :=
    (Polynomial.monic_X_sub_C (1 / 2 : ℂ)).mul (Polynomial.monic_X_sub_C (I / 2))
  have hp_deg : p.degree = (2 : WithBot ℕ) := by
    dsimp [p]; rw [Polynomial.degree_mul, Polynomial.degree_X_sub_C, Polynomial.degree_X_sub_C]; rfl
  obtain ⟨c, hp_eq, _⟩ := hP.existsUnique_eq_sum_C_mul (n := 2) hp_deg.le
  have hc : c (Fin.last 2) ≠ 0 := (hP.degree_sum_C_mul_eq_iff c).mp (hp_eq ▸ hp_deg)
  have hchar : (Matrix.colleagueMatrix α β c).charpoly = p := by
    rw [Polynomial.charpoly_colleagueMatrix hP hc, ← hp_eq, hp_monic.leadingCoeff, inv_one,
      map_one, one_mul]
  have hne_roots : (1 / 2 : ℂ) ≠ I / 2 := fun h ↦ by
    have hre := congr_arg Complex.re h; norm_num at hre
  refine ⟨hfront, hb_ne, hβ, P, α, β, c, hP, isComplexOrthonormal_eval_lanczosPoly hb_ne hβ, hc,
    ?_⟩
  dsimp only
  refine ⟨hp_eq, ?_, ?_, hne_roots, hchar, ?_, fun ζ ↦ ?_⟩
  · rw [unitSquare_def, interior_squareDomain]; simp only [Set.mem_ofPred_eq]; norm_num
  · rw [unitSquare_def, interior_squareDomain]; simp only [Set.mem_ofPred_eq]; norm_num
  · rw [hchar]; dsimp [p]
    rw [Polynomial.roots_mul hp_monic.ne_zero, Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
    rfl
  · rw [Polynomial.hasEigenvalue_toLin'_colleagueMatrix_iff_isRoot hP (by decide) hc, ← hp_eq]
    dsimp [p]; simp [Polynomial.IsRoot.def, sub_eq_zero]

end Complex

end
