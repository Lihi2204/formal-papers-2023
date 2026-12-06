module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrius Grigutis, "On the exact survival
   probability by setting discrete random variables in E. Sparre Andersen's model",
   arXiv:2306.16897, https://arxiv.org/abs/2306.16897, DOI:
   https://doi.org/10.3934/puqr.2023020. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Derivative
public import Papers.arxiv_2306_16897.DeterminantSystem

import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.RingTheory.Polynomial.Vieta

/-!
# Exact Recursive Solutions and Confluent Multiple-Root Linear System

Exact recursive solutions $\tilde{\pi}_c$ and $\tilde{\varphi}(u)$ for the simple-root
system `survivalSystemMatrix`, the confluent (multiple-root) system `confluentSystemMatrix` with
iterated derivatives, and the zero-column degeneracy criterion.

## Main declarations

* **Exact recursive solutions**: `exactPiRec`, `exactPiRec_zero`, `exactPiRec_one`,
  `exactPiRec_two`, `exactPiRec_last`, `stepAccumMatrix_mulVec_exactPiRec`,
  `survivalSystemMatrix_mulVec_exactPiRec`, `survivalSystemMatrix_mulVec_eq_single_iff`,
  `cramer_last_eq_exactPiRec`, `exactPhiRec`, `exactPhiRec_zero`, `exactPhiRec_succ`,
  `exactPhiRec_zero_eq_sum`, `exactPhiRec_one`, `exactPhiRec_two`, `exactPhiRec_three`,
  `exactPhiRec_succ_last`, `exactPhiRec_succ_last_eq_recurrence`.
* **Confluent system & degeneracy**: `confluentVandermonde`, `confluentSystemMatrix`,
  `confluentSystemMatrix_eq_vandermonde_mul`,
  `confluentSystemMatrix_inl_eq_eval_iterate_derivative`, `confluentSystemMatrix_inr_eq_last`,
  `confluentVandermonde_mulVec_injective`, `det_confluentVandermonde_reindex_ne_zero`,
  `det_confluentSystemMatrix_reindex_ne_zero`, `confluentSystemMatrix_mulVec_injective`,
  `confluentVandermonde_mulVec_prod_sub_C`, `confluentPiRec`,
  `stepAccumMatrix_mulVec_confluentPiRec`,
  `confluentSystemMatrix_mulVec_eq_single_iff_stepAccum`,
  `confluentSystemMatrix_mulVec_eq_single_iff`,
  `survivalSystemMatrix_col_eq_zero_of_forall_lt`, `det_survivalSystemMatrix_eq_zero_of_forall_lt`.

## Source correspondence

* `sn-article.tex` (compiled text before `\end{document}`):
  - Theorem 3 and Eq. `(23)` (lines 361–404, 622–637): `exactPiRec`,
    `survivalSystemMatrix_mulVec_eq_single_iff`, `cramer_last_eq_exactPiRec`, `exactPhiRec` and its
    specializations.
  - Corollary 2 and multiple-root / zero-column remarks (lines 300–314, 406–409):
    `confluentVandermonde`, `confluentSystemMatrix`,
    `confluentSystemMatrix_inl_eq_eval_iterate_derivative`,
    `confluentSystemMatrix_mulVec_injective`, `confluentSystemMatrix_mulVec_eq_single_iff`,
    `survivalSystemMatrix_col_eq_zero_of_forall_lt`,
    `det_survivalSystemMatrix_eq_zero_of_forall_lt`.

## Formalization Notes

* In Theorem 3 (lines 384, 386, 393–394 of `sn-article.tex`), the factor
  $\prod_{j=1}^{m-1} \frac{1/f(-m)}{\alpha_j - 1}$ places $1/f(-m)$ inside the product
  (yielding $1/f(-m)^{m-1}$ instead of $1/f(-m)$), whereas the proof and Example 2
  (lines 768–769) use $\frac{1}{f(-m)} \prod_{j=1}^{m-1} \frac{1}{\alpha_j - 1}$.
  `exactPhiRec_two`, `exactPhiRec_three`, and `exactPhiRec_succ_last` formalize the mathematically
  valid single-factor identity.
* In Corollary 2 (line 311), `s^{j+j}` is a typographical slip for `s^{j+i}`.
-/

public section

namespace Papers.arxiv_2306_16897

open scoped BigOperators Matrix


open Matrix Polynomial

/-! ### 3. Exact Recursive Solution for the Linear System -/

section ExactSolution

variable {K : Type*} [Field K]

/-- Exact normalized solution vector $\tilde{\pi}_c = \pi_c / \mathbb{E}(c\theta - X)$ defined
recursively for $c : \mathrm{Fin}\,(n + 1)$. -/
@[nolint defsWithUnderscore]
def exactPiRec {n : ℕ} (f F : ℤ → K) (α : Fin n → K) (c : Fin (n + 1)) : K :=
  ((-1 : K) ^ (c : ℕ) * (Finset.univ.val.map α).esymm (n - (c : ℕ))) /
      (f (-(n + 1 : ℤ)) * ∏ j : Fin n, (α j - 1)) -
    (1 / f (-(n + 1 : ℤ))) * ∑ k : {k : Fin (n + 1) // k < c},
      F (-(n + 1 : ℤ) + ((c : ℕ) - (k.1 : ℕ) : ℕ)) * exactPiRec f F α k.1
termination_by c.1
decreasing_by exact k.2

/-- Definitional recurrence equation for `exactPiRec`. -/
theorem exactPiRec_def {n : ℕ} (f F : ℤ → K) (α : Fin n → K) (c : Fin (n + 1)) :
    exactPiRec f F α c = ((-1 : K) ^ (c : ℕ) * (Finset.univ.val.map α).esymm (n - (c : ℕ))) /
        (f (-(n + 1 : ℤ)) * ∏ j : Fin n, (α j - 1)) - (1 / f (-(n + 1 : ℤ))) *
      ∑ k : {k : Fin (n + 1) // k < c}, F (-(n + 1 : ℤ) + ((c : ℕ) - (k.1 : ℕ) : ℕ)) *
        exactPiRec f F α k.1 := by rw [exactPiRec]

/-- Explicit formula for `exactPiRec f F α 0` ($\tilde{\pi}_0$). -/
theorem exactPiRec_zero {n : ℕ} (f F : ℤ → K) (α : Fin n → K) :
    exactPiRec f F α 0 = (1 / f (-(n + 1 : ℤ))) * ∏ j : Fin n, (α j / (α j - 1)) := by
  rw [exactPiRec_def, show (∑ k : {k : Fin (n + 1) // k < (0 : Fin (n + 1))},
    F (-(n + 1 : ℤ) + (((0 : Fin (n + 1)) : ℕ) - (k.1 : ℕ) : ℕ)) * exactPiRec f F α k.1) = 0 from
    Finset.sum_eq_zero fun k _ ↦ False.elim (Fin.not_lt_zero k.1 k.2),
    mul_zero, sub_zero, Fin.val_zero, Nat.sub_zero, pow_zero, one_mul, esymm_map_univ_eq_prod,
    ← div_div, div_eq_mul_inv (∏ j : Fin n, α j), mul_comm _ (f (-(n + 1 : ℤ)))⁻¹, ← one_div,
    Finset.prod_div_distrib, mul_div_assoc]

/-- Explicit formula for `exactPiRec f F α 1` ($\tilde{\pi}_1$) when `1 ≤ n`. -/
theorem exactPiRec_one {n : ℕ} (hn : 1 ≤ n) (f F : ℤ → K) (α : Fin n → K) :
    exactPiRec f F α (1 : Fin (n + 1)) =
      -((Finset.univ.val.map α).esymm (n - 1)) / (f (-(n + 1 : ℤ)) * ∏ j : Fin n, (α j - 1)) -
        (F (-(n + 1 : ℤ) + 1) / f (-(n + 1 : ℤ))) * exactPiRec f F α 0 := by
  have h1 : ((1 : Fin (n + 1)) : ℕ) = 1 := by simp [Nat.mod_eq_of_lt (by omega : 1 < n + 1)]
  rw [exactPiRec_def, h1, pow_one, neg_one_mul, sum_subtype_lt_one hn (fun k ↦
    F (-(n + 1 : ℤ) + ((1 - (k : ℕ) : ℕ) : ℤ)) * exactPiRec f F α k)]
  simp only [Fin.val_zero, Nat.sub_zero, Nat.cast_one]; ring

/-- Explicit formula for `exactPiRec f F α 2` ($\tilde{\pi}_2$) when `2 ≤ n`. -/
theorem exactPiRec_two {n : ℕ} (hn : 2 ≤ n) (f F : ℤ → K) (α : Fin n → K) :
    exactPiRec f F α (2 : Fin (n + 1)) =
      ((Finset.univ.val.map α).esymm (n - 2)) / (f (-(n + 1 : ℤ)) * ∏ j : Fin n, (α j - 1)) -
        (F (-(n + 1 : ℤ) + 2) / f (-(n + 1 : ℤ))) * exactPiRec f F α 0 -
        (F (-(n + 1 : ℤ) + 1) / f (-(n + 1 : ℤ))) * exactPiRec f F α (1 : Fin (n + 1)) := by
  have h1 : ((1 : Fin (n + 1)) : ℕ) = 1 := by simp [Nat.mod_eq_of_lt (by omega : 1 < n + 1)]
  have h2 : ((2 : Fin (n + 1)) : ℕ) = 2 := by simp [Nat.mod_eq_of_lt (by omega : 2 < n + 1)]
  rw [exactPiRec_def, h2, sum_subtype_lt_two hn (fun k ↦
    F (-(n + 1 : ℤ) + ((2 - (k : ℕ) : ℕ) : ℤ)) * exactPiRec f F α k)]
  simp only [Fin.val_zero, Nat.sub_zero, h1, show (2 : ℕ) - 1 = 1 from rfl]; norm_num; ring

/-- Explicit formula for `exactPiRec f F α (Fin.last n)` ($\tilde{\pi}_{m - 1}$). -/
theorem exactPiRec_last {n : ℕ} (f F : ℤ → K) (α : Fin n → K) :
    exactPiRec f F α (Fin.last n) =
      ((-1 : K) ^ (n + 2) / f (-(n + 1 : ℤ))) * (∏ j : Fin n, (1 / (α j - 1))) -
        (1 / f (-(n + 1 : ℤ))) * ∑ i : Fin n, exactPiRec f F α i.castSucc * F (-1 - (i : ℤ)) := by
  rw [exactPiRec_def, Fin.val_last, Nat.sub_self, Multiset.esymm_zero, mul_one,
    show (-1 : K) ^ n = (-1 : K) ^ (n + 2) by rw [pow_add, neg_one_sq, mul_one]]
  congr 1
  · rw [Finset.prod_div_distrib, Finset.prod_const_one]; ring
  · congr 1; exact Finset.sum_bij (fun (k : {k : Fin (n + 1) // k < Fin.last n}) _ ↦
        k.1.castLT (Fin.lt_def.mp k.2)) (fun _ _ ↦ Finset.mem_univ _)
      (fun k₁ _ k₂ _ h ↦ Subtype.ext (Fin.ext (by simpa using congr_arg Fin.val h)))
      (fun i _ ↦ ⟨⟨i.castSucc, Fin.castSucc_lt_last i⟩, Finset.mem_univ _, by ext; simp⟩)
      (fun k _ ↦ by
        have hk_le : (k.1 : ℕ) ≤ n := Nat.le_of_lt_succ k.1.isLt
        have hcast : (k.1.castLT (Fin.lt_def.mp k.2)).castSucc = k.1 := by ext; simp
        rw [show -(n + 1 : ℤ) + ((n - (k.1 : ℕ) : ℕ) : ℤ) = -1 - (k.1 : ℤ) by omega,
          Fin.val_castLT, hcast, mul_comm])

private lemma stepAccumMatrix_mulVec_of_rec {n : ℕ} {f F : ℤ → K} (g x : Fin (n + 1) → K)
    (hF0 : F (-(n + 1 : ℤ)) = f (-(n + 1 : ℤ))) (hf : f (-(n + 1 : ℤ)) ≠ 0)
    (hx : ∀ c : Fin (n + 1), x c = g c / f (-(n + 1 : ℤ)) - (1 / f (-(n + 1 : ℤ))) *
      ∑ k : {k : Fin (n + 1) // k < c}, F (-(n + 1 : ℤ) + ((c : ℕ) - (k.1 : ℕ) : ℕ)) * x k.1) :
    stepAccumMatrix F *ᵥ x = g := by
  ext c; rw [stepAccumMatrix_mulVec_apply, hF0, hx c]; field_simp [hf]; ring

/-- Multiplying `stepAccumMatrix F` by `exactPiRec f F α` recovers the normalized Vieta vector
assuming `F (-(n + 1 : ℤ)) = f (-(n + 1 : ℤ))` and `f (-(n + 1 : ℤ)) ≠ 0`. -/
theorem stepAccumMatrix_mulVec_exactPiRec {n : ℕ} {f F : ℤ → K} (α : Fin n → K)
    (hF0 : F (-(n + 1 : ℤ)) = f (-(n + 1 : ℤ))) (hf : f (-(n + 1 : ℤ)) ≠ 0) :
    stepAccumMatrix F *ᵥ exactPiRec f F α = fun k : Fin (n + 1) ↦
      (-1 : K) ^ (k : ℕ) * (Finset.univ.val.map α).esymm (n - (k : ℕ)) /
        ∏ j : Fin n, (α j - 1) := by
  refine stepAccumMatrix_mulVec_of_rec _ _ hF0 hf fun c ↦ ?_
  rw [exactPiRec_def]; congr 1; rw [div_div, mul_comm (∏ j : Fin n, (α j - 1))]

/-- `exactPiRec f F α` solves `survivalSystemMatrix f F α *ᵥ x = Pi.single (Fin.last n) 1`. -/
theorem survivalSystemMatrix_mulVec_exactPiRec {n : ℕ} {f F : ℤ → K} (α : Fin n → K)
    (hF : ∀ j ≤ n, F (-(n + 1 : ℤ) + j) = ∑ t ∈ Finset.range (j + 1), f (-(n + 1 : ℤ) + t))
    (hf : f (-(n + 1 : ℤ)) ≠ 0) (h1 : ∀ j : Fin n, α j ≠ 1) :
    survivalSystemMatrix f F α *ᵥ exactPiRec f F α = Pi.single (Fin.last n) 1 := by
  have hF0 : F (-(n + 1 : ℤ)) = f (-(n + 1 : ℤ)) := by simpa using hF 0 (Nat.zero_le n)
  rw [survivalSystemMatrix_eq_vandermonde_mul α hF, ← Matrix.mulVec_mulVec,
    stepAccumMatrix_mulVec_exactPiRec α hF0 hf, extendedVandermonde_mulVec_vieta α h1]


private lemma mulVec_inj_of_det_ne_zero {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m K} (hdet : A.det ≠ 0) : Function.Injective A.mulVec :=
  Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det A).mpr hdet.isUnit)

/-- Unique solvability and closed-form solution of
`survivalSystemMatrix f F α *ᵥ x = Pi.single (Fin.last n) d`. -/
theorem survivalSystemMatrix_mulVec_eq_single_iff {n : ℕ} {f F : ℤ → K} (α : Fin n → K)
    (hF : ∀ j ≤ n, F (-(n + 1 : ℤ) + j) = ∑ t ∈ Finset.range (j + 1), f (-(n + 1 : ℤ) + t))
    (hf : f (-(n + 1 : ℤ)) ≠ 0) (h1 : ∀ j : Fin n, α j ≠ 1)
    (hpair : Pairwise fun i j ↦ α i ≠ α j) (x : Fin (n + 1) → K) (d : K) :
    survivalSystemMatrix f F α *ᵥ x = Pi.single (Fin.last n) d ↔
      x = fun c ↦ d * exactPiRec f F α c := by
  have hinj := mulVec_inj_of_det_ne_zero (det_survivalSystemMatrix_ne_zero α hF hf h1 hpair)
  have hsol : survivalSystemMatrix f F α *ᵥ (fun c ↦ d * exactPiRec f F α c) =
      Pi.single (Fin.last n) d := by
    change survivalSystemMatrix f F α *ᵥ (d • exactPiRec f F α) = Pi.single (Fin.last n) d
    rw [Matrix.mulVec_smul, survivalSystemMatrix_mulVec_exactPiRec α hF hf h1]
    ext i; simp [Pi.single_apply]
  exact ⟨fun h ↦ hinj (h.trans hsol.symm), fun h ↦ h ▸ hsol⟩

/-- Cramer's rule expression `(-1)^(m + c + 1) * M_{m, c + 1} / |A| * d` matches
`d * exactPiRec f F α c`. -/
theorem cramer_last_eq_exactPiRec {n : ℕ} {f F : ℤ → K} (α : Fin n → K)
    (hF : ∀ j ≤ n, F (-(n + 1 : ℤ) + j) = ∑ t ∈ Finset.range (j + 1), f (-(n + 1 : ℤ) + t))
    (hf : f (-(n + 1 : ℤ)) ≠ 0) (h1 : ∀ j : Fin n, α j ≠ 1)
    (hpair : Pairwise fun i j ↦ α i ≠ α j) (c : Fin (n + 1)) (d : K) :
    (-1 : K) ^ ((n + 1) + (c : ℕ) + 1) * lastRowMinor (survivalSystemMatrix f F α) c /
        (survivalSystemMatrix f F α).det * d = d * exactPiRec f F α c := by
  set A := survivalSystemMatrix f F α
  have hdet : A.det ≠ 0 := det_survivalSystemMatrix_ne_zero α hF hf h1 hpair
  let xCramer : Fin (n + 1) → K := fun j ↦ A.adjugate j (Fin.last n) / A.det * d
  have hmul : A *ᵥ xCramer = Pi.single (Fin.last n) d := by
    have hc := Matrix.mulVec_cramer A (Pi.single (Fin.last n) d)
    have hcr : A.cramer (Pi.single (Fin.last n) d) = A.det • xCramer := by
      ext j; rw [Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec, dotProduct,
        Finset.sum_eq_single (Fin.last n)]
      · simp only [Pi.single_eq_same, Pi.smul_apply, smul_eq_mul, xCramer]; field_simp [hdet]
      · intro i _ hi; simp [Pi.single_eq_of_ne hi]
      · simp
    rw [hcr, Matrix.mulVec_smul] at hc
    ext i; exact mul_left_cancel₀ hdet (by simpa [Pi.smul_apply, smul_eq_mul] using congr_fun hc i)
  have hx_eq := (survivalSystemMatrix_mulVec_eq_single_iff α hF hf h1 hpair xCramer d).mp hmul
  have hxc := congr_fun hx_eq c; dsimp [xCramer] at hxc
  rw [adjugate_last_eq_neg_one_pow_mul_lastRowMinor] at hxc
  have hsign : (-1 : K) ^ ((n + 1) + (c : ℕ) + 1) = (-1 : K) ^ (n + (c : ℕ)) := by
    rw [show (n + 1) + (c : ℕ) + 1 = (n + (c : ℕ)) + 2 by omega, pow_add, neg_one_sq, mul_one]
  simpa [hsign] using hxc

/-- Normalized cumulative survival values
$\tilde{\varphi}(u) = \varphi(u) / \mathbb{E}(c\theta - X)$ for $u \le n + 1$. -/
@[expose, nolint defsWithUnderscore]
def exactPhiRec {n : ℕ} (f F : ℤ → K) (α : Fin n → K) : ℕ → K
  | 0 => (-1 : K) ^ n / ∏ j : Fin n, (α j - 1)
  | u + 1 => ∑ c ∈ Finset.univ.filter (fun c : Fin (n + 1) ↦ (c : ℕ) ≤ u), exactPiRec f F α c

/-- Value of `exactPhiRec f F α 0`. -/
@[simp, grind =]
theorem exactPhiRec_zero {n : ℕ} (f F : ℤ → K) (α : Fin n → K) :
    exactPhiRec f F α 0 = (-1 : K) ^ n / ∏ j : Fin n, (α j - 1) := rfl

/-- Value of `exactPhiRec f F α (u + 1)`. -/
@[simp, grind =]
theorem exactPhiRec_succ {n : ℕ} (f F : ℤ → K) (α : Fin n → K) (u : ℕ) :
    exactPhiRec f F α (u + 1) = ∑ c ∈ Finset.univ.filter (fun c : Fin (n + 1) ↦ (c : ℕ) ≤ u),
      exactPiRec f F α c := rfl

/-- Compatibility of `exactPhiRec f F α 0` with the last-row cumulative sum
`∑ c, exactPiRec f F α c * F (-1 - c)`. -/
theorem exactPhiRec_zero_eq_sum {n : ℕ} {f F : ℤ → K} (α : Fin n → K)
    (hF0 : F (-(n + 1 : ℤ)) = f (-(n + 1 : ℤ))) (hf : f (-(n + 1 : ℤ)) ≠ 0) :
    exactPhiRec f F α 0 = ∑ c : Fin (n + 1), exactPiRec f F α c * F (-1 - (c : ℤ)) := by
  have hrow := congr_fun (stepAccumMatrix_mulVec_exactPiRec α hF0 hf) (Fin.last n)
  rw [Matrix.mulVec, dotProduct] at hrow
  simp only [Fin.val_last, Nat.sub_self, Multiset.esymm_zero, mul_one] at hrow
  rw [exactPhiRec_zero, ← hrow]; refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [stepAccumMatrix_apply_of_le F (Fin.le_last c), Fin.val_last]
  have hle : (c : ℕ) ≤ n := Nat.le_of_lt_succ c.isLt
  rw [show -(n + 1 : ℤ) + ((n - (c : ℕ) : ℕ) : ℤ) = -1 - (c : ℤ) by omega, mul_comm]

/-- Explicit formula for `exactPhiRec f F α 1` ($\tilde{\varphi}(1)$). -/
theorem exactPhiRec_one {n : ℕ} (f F : ℤ → K) (α : Fin n → K) :
    exactPhiRec f F α 1 = (1 / f (-(n + 1 : ℤ))) * ∏ j : Fin n, (α j / (α j - 1)) := by
  rw [exactPhiRec_succ, show Finset.univ.filter (fun c : Fin (n + 1) ↦ (c : ℕ) ≤ 0) = {0} from by
    ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      Fin.ext_iff, Fin.val_zero, Nat.le_zero], Finset.sum_singleton, exactPiRec_zero]

private lemma exactPhiRec_succ_eq_sum_range {n : ℕ} (f F : ℤ → K) (α : Fin n → K)
    {u : ℕ} (hu : u ≤ n) : exactPhiRec f F α (u + 1) = ∑ c ∈ Finset.range (u + 1),
      if h : c < n + 1 then exactPiRec f F α ⟨c, h⟩ else 0 := by
  rw [exactPhiRec_succ]; exact Finset.sum_bij (fun (c : Fin (n + 1)) _ ↦ (c : ℕ))
    (fun c hc ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hc).2))
    (fun _ _ _ _ h ↦ Fin.ext h)
    (fun c hc ↦ by rw [Finset.mem_range] at hc; exact ⟨⟨c, by omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_of_lt_succ hc⟩, rfl⟩)
    (fun c _ ↦ by simp [c.isLt])

private lemma exactPhiRec_add_one_of_le {n : ℕ} (f F : ℤ → K) (α : Fin n → K)
    {u : ℕ} (hu : u ≤ n) :
    exactPhiRec f F α (u + 1) = -(1 / f (-(n + 1 : ℤ))) *
          ∑ i ∈ Finset.Icc 1 u, F (-(n + 1 : ℤ) + (i : ℤ)) * exactPhiRec f F α (u + 1 - i) +
        (1 / (f (-(n + 1 : ℤ)) * ∏ j : Fin n, (α j - 1))) *
          ∑ c ∈ Finset.range (u + 1), (-1 : K) ^ c * (Finset.univ.val.map α).esymm (n - c) := by
  let piNat : ℕ → K := fun c ↦ if h : c < n + 1 then exactPiRec f F α ⟨c, h⟩ else 0
  have hpi : ∀ (c : ℕ) (hc : c ≤ n), piNat c = exactPiRec f F α ⟨c, by omega⟩ := fun c hc ↦ by
    dsimp [piNat]; split_ifs <;> [rfl; omega]
  have hterm : ∀ c ∈ Finset.range (u + 1), piNat c = (1 / (f (-(n + 1 : ℤ)) *
        ∏ j : Fin n, (α j - 1))) * ((-1 : K) ^ c * (Finset.univ.val.map α).esymm (n - c)) -
      (1 / f (-(n + 1 : ℤ))) *
        ∑ k ∈ Finset.range c, F (-(n + 1 : ℤ) + ((c - k : ℕ) : ℤ)) * piNat k := by
    intro c hc; rw [Finset.mem_range] at hc; rw [hpi c (by omega), exactPiRec_def]
    have hsub : (∑ k : {k : Fin (n + 1) // k < ⟨c, by omega⟩},
          F (-(n + 1 : ℤ) + (c - (k.1 : ℕ) : ℕ)) * exactPiRec f F α k.1) =
        ∑ k ∈ Finset.range c, F (-(n + 1 : ℤ) + ((c - k : ℕ) : ℤ)) * piNat k :=
      Finset.sum_bij (fun k _ ↦ (k.1 : ℕ))
        (fun k _ ↦ Finset.mem_range.mpr (by simpa [Fin.lt_def] using k.2))
        (fun _ _ _ _ h ↦ Subtype.ext (Fin.ext h))
        (fun k hk ↦ by rw [Finset.mem_range] at hk; exact ⟨⟨⟨k, by omega⟩,
          by simp [Fin.lt_def, hk]⟩, Finset.mem_univ _, rfl⟩)
        (fun k _ ↦ by rw [hpi _ (Nat.le_of_lt_succ k.1.isLt)])
    rw [hsub]; ring
  have hdouble : (∑ c ∈ Finset.range (u + 1), ∑ k ∈ Finset.range c,
        F (-(n + 1 : ℤ) + ((c - k : ℕ) : ℤ)) * piNat k) =
      ∑ i ∈ Finset.Icc 1 u, F (-(n + 1 : ℤ) + (i : ℤ)) * exactPhiRec f F α (u + 1 - i) := by
    have hsigma : (∑ c ∈ Finset.range (u + 1), ∑ k ∈ Finset.range c,
          F (-(n + 1 : ℤ) + ((c - k : ℕ) : ℤ)) * piNat k) = ∑ i ∈ Finset.Icc 1 u,
          ∑ k ∈ Finset.range (u + 1 - i), F (-(n + 1 : ℤ) + (i : ℤ)) * piNat k := by
      simp_rw [Finset.sum_sigma']
      refine Finset.sum_bij (fun (p : Σ _ : ℕ, ℕ) _ ↦ ⟨p.1 - p.2, p.2⟩)
        (fun p hp ↦ by
          simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc] at hp ⊢; omega)
        (fun p₁ hp₁ p₂ hp₂ h ↦ by
          simp only [Finset.mem_sigma, Finset.mem_range] at hp₁ hp₂
          have h1 := congr_arg Sigma.fst h; have h2 := congr_arg Sigma.snd h
          dsimp at h1 h2; exact Sigma.ext (by omega) (heq_of_eq h2))
        (fun q hq ↦ by
          simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range] at hq
          exact ⟨⟨q.2 + q.1, q.2⟩, by simp only [Finset.mem_sigma, Finset.mem_range]; omega,
            Sigma.ext (by simp) (heq_of_eq rfl)⟩)
        (fun _ _ ↦ rfl)
    rw [hsigma]; refine Finset.sum_congr rfl fun i hi ↦ ?_; rw [Finset.mem_Icc] at hi
    rw [← Finset.mul_sum, show u + 1 - i = (u - i) + 1 by omega,
      exactPhiRec_succ_eq_sum_range f F α (by omega), show u - i + 1 = u + 1 - i by omega]
  rw [exactPhiRec_succ_eq_sum_range f F α hu]; change ∑ c ∈ Finset.range (u + 1), piNat c = _
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    hdouble]; ring

/-- Explicit formula for `exactPhiRec f F α 2` ($\tilde{\varphi}(2)$) when `1 ≤ n`. -/
theorem exactPhiRec_two {n : ℕ} (hn : 1 ≤ n) (f F : ℤ → K) (α : Fin n → K) :
    exactPhiRec f F α 2 =
      -(F (-(n + 1 : ℤ) + 1) / f (-(n + 1 : ℤ))) * exactPhiRec f F α 1 +
        (1 / (f (-(n + 1 : ℤ)) * ∏ j : Fin n, (α j - 1))) *
          (∏ j : Fin n, α j - (Finset.univ.val.map α).esymm (n - 1)) := by
  rw [exactPhiRec_add_one_of_le f F α hn]
  simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, Finset.sum_range_succ,
    Finset.sum_range_zero, zero_add, pow_zero, one_mul, pow_one, neg_one_mul, Nat.sub_zero,
    esymm_map_univ_eq_prod]; ring

/-- Explicit formula for `exactPhiRec f F α 3` ($\tilde{\varphi}(3)$) when `2 ≤ n`. -/
theorem exactPhiRec_three {n : ℕ} (hn : 2 ≤ n) (f F : ℤ → K) (α : Fin n → K) :
    exactPhiRec f F α 3 = -(F (-(n + 1 : ℤ) + 1) / f (-(n + 1 : ℤ))) * exactPhiRec f F α 2 -
        (F (-(n + 1 : ℤ) + 2) / f (-(n + 1 : ℤ))) * exactPhiRec f F α 1 +
        (1 / (f (-(n + 1 : ℤ)) * ∏ j : Fin n, (α j - 1))) * (∏ j : Fin n, α j -
          (Finset.univ.val.map α).esymm (n - 1) + (Finset.univ.val.map α).esymm (n - 2)) := by
  rw [exactPhiRec_add_one_of_le f F α hn, show Finset.Icc 1 2 = {1, 2} by decide,
    Finset.sum_pair (by decide)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, one_mul,
    pow_one, neg_one_mul, Nat.sub_zero, esymm_map_univ_eq_prod]; norm_num; ring

/-- Explicit formula for `exactPhiRec f F α (n + 1)` ($\tilde{\varphi}(m)$). -/
theorem exactPhiRec_succ_last {n : ℕ} (f F : ℤ → K) (α : Fin n → K) :
    exactPhiRec f F α (n + 1) =
      -(1 / f (-(n + 1 : ℤ))) * ∑ i ∈ Finset.Icc 1 n, F (-(i : ℤ)) * exactPhiRec f F α i +
        (1 / (f (-(n + 1 : ℤ)) * ∏ j : Fin n, (α j - 1))) *
          ∑ c : Fin (n + 1), (-1 : K) ^ (c : ℕ) * (Finset.univ.val.map α).esymm (n - (c : ℕ)) := by
  rw [exactPhiRec_add_one_of_le f F α le_rfl, ← Fin.sum_univ_eq_sum_range]; congr 2
  exact Finset.sum_bij (fun (i : ℕ) _ ↦ n + 1 - i)
    (fun i hi ↦ by rw [Finset.mem_Icc] at hi ⊢; omega)
    (fun i₁ hi₁ i₂ hi₂ heq ↦ by rw [Finset.mem_Icc] at hi₁ hi₂; omega)
    (fun i hi ↦ by rw [Finset.mem_Icc] at hi; exact ⟨n + 1 - i, Finset.mem_Icc.mpr (by omega),
      by omega⟩)
    (fun i hi ↦ by rw [Finset.mem_Icc] at hi; rw [show -(n + 1 : ℤ) + (i : ℤ) =
      -((n + 1 - i : ℕ) : ℤ) by omega])

/-- `exactPhiRec f F α (n + 1)` satisfies the survival probability recurrence at $u = m = n + 1$. -/
theorem exactPhiRec_succ_last_eq_recurrence {n : ℕ} {f F : ℤ → K} (α : Fin n → K)
    (hF : ∀ j ≤ n, F (-(n + 1 : ℤ) + j) = ∑ t ∈ Finset.range (j + 1), f (-(n + 1 : ℤ) + t))
    (hf : f (-(n + 1 : ℤ)) ≠ 0) :
    exactPhiRec f F α (n + 1) = (1 / f (-(n + 1 : ℤ))) *
      (exactPhiRec f F α 0 - ∑ i ∈ Finset.Icc 1 n, exactPhiRec f F α i * f (-(i : ℤ))) := by
  have hF0 : F (-(n + 1 : ℤ)) = f (-(n + 1 : ℤ)) := by simpa using hF 0 (Nat.zero_le n)
  have hphi0 := exactPhiRec_zero_eq_sum α hF0 hf
  have hphi_i : ∀ i ∈ Finset.Icc 1 n, exactPhiRec f F α i =
      ∑ c : Fin (n + 1), if (c : ℕ) < i then exactPiRec f F α c else 0 := fun i hi ↦ by
    rw [Finset.mem_Icc] at hi; conv_lhs => rw [show i = (i - 1) + 1 by omega, exactPhiRec_succ]
    rw [← Finset.sum_filter]; exact Finset.sum_congr (by ext c; simp; omega) (fun _ _ ↦ rfl)
  have hphi_last : exactPhiRec f F α (n + 1) = ∑ c : Fin (n + 1), exactPiRec f F α c := by
    rw [exactPhiRec_succ, show Finset.univ.filter (fun c : Fin (n + 1) ↦ (c : ℕ) ≤ n) =
      Finset.univ by ext c; simp [Nat.le_of_lt_succ c.isLt]]
  have hsum1 : ∑ i ∈ Finset.Icc 1 n, exactPhiRec f F α i * f (-(i : ℤ)) =
      ∑ c : Fin (n + 1), exactPiRec f F α c * ∑ i ∈ Finset.Icc ((c : ℕ) + 1) n, f (-(i : ℤ)) := by
    calc ∑ i ∈ Finset.Icc 1 n, exactPhiRec f F α i * f (-(i : ℤ))
        = ∑ i ∈ Finset.Icc 1 n, ∑ c : Fin (n + 1),
            (if (c : ℕ) < i then exactPiRec f F α c * f (-(i : ℤ)) else 0) :=
          Finset.sum_congr rfl fun i hi ↦ by
            rw [hphi_i i hi, Finset.sum_mul]
            exact Finset.sum_congr rfl fun c _ ↦ by split_ifs <;> simp
      _ = ∑ c : Fin (n + 1), ∑ i ∈ Finset.Icc 1 n,
            (if (c : ℕ) < i then exactPiRec f F α c * f (-(i : ℤ)) else 0) := Finset.sum_comm
      _ = ∑ c : Fin (n + 1), exactPiRec f F α c *
            ∑ i ∈ Finset.Icc ((c : ℕ) + 1) n, f (-(i : ℤ)) := by
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          have hfilt : (Finset.Icc 1 n).filter (fun i ↦ (c : ℕ) < i) =
              Finset.Icc ((c : ℕ) + 1) n := by
            ext i; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
          rw [Finset.mul_sum, ← Finset.sum_filter, hfilt]
  have hsum_swap : ∑ i ∈ Finset.Icc 1 n, exactPhiRec f F α i * f (-(i : ℤ)) +
      f (-(n + 1 : ℤ)) * exactPhiRec f F α (n + 1) = exactPhiRec f F α 0 := by
    rw [hsum1, hphi_last, Finset.mul_sum, ← Finset.sum_add_distrib, hphi0]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    have hc_le : (c : ℕ) ≤ n := Nat.le_of_lt_succ c.isLt
    have hF_c := hF (n - (c : ℕ)) (Nat.sub_le n (c : ℕ))
    rw [show -(n + 1 : ℤ) + ((n - (c : ℕ) : ℕ) : ℤ) = -1 - (c : ℤ) by omega] at hF_c
    have hrng : ∑ t ∈ Finset.range (n - (c : ℕ) + 1), f (-(n + 1 : ℤ) + t) =
        ∑ i ∈ Finset.Icc ((c : ℕ) + 1) (n + 1), f (-(i : ℤ)) :=
      Finset.sum_bij (fun (t : ℕ) _ ↦ n + 1 - t)
        (fun t ht ↦ by rw [Finset.mem_range] at ht; rw [Finset.mem_Icc]; omega)
        (fun t₁ ht₁ t₂ ht₂ heq ↦ by rw [Finset.mem_range] at ht₁ ht₂; omega)
        (fun i hi ↦ by rw [Finset.mem_Icc] at hi; exact ⟨n + 1 - i, Finset.mem_range.mpr
          (by omega), by omega⟩)
        (fun t ht ↦ by rw [Finset.mem_range] at ht; rw [show -(n + 1 : ℤ) + (t : ℤ) =
          -((n + 1 - t : ℕ) : ℤ) by omega])
    rw [← show ∑ i ∈ Finset.Icc ((c : ℕ) + 1) n, f (-(i : ℤ)) + f (-(n + 1 : ℤ)) =
      F (-1 - (c : ℤ)) from by
        rw [hF_c, hrng, ← Finset.insert_Icc_right_eq_Icc_add_one (by omega),
          Finset.sum_insert (by simp), show -((n + 1 : ℕ) : ℤ) = -(n + 1 : ℤ) by omega]; ring]
    ring
  rw [← eq_sub_of_add_eq' hsum_swap, one_div, inv_mul_cancel_left₀ hf]

end ExactSolution

/-! ### 4. Confluent (Multiple-Root) System and Zero-Column Degeneracy -/

section ConfluentSystem

section CommRing

variable {R : Type*} [CommRing R]

/-- Confluent Vandermonde matrix with row `inl ⟨r, d⟩` evaluating the `d`-th iterated derivative
of the monomials $X^0, X^1, \dots, X^n$ at $\beta_r$, and row `inr ()` equal to all ones. -/
@[expose, nolint defsWithUnderscore]
def confluentVandermonde {g n : ℕ} (β : Fin g → R) (mult : Fin g → ℕ) :
    Matrix ((Σ r : Fin g, Fin (mult r)) ⊕ Unit) (Fin (n + 1)) R :=
  Matrix.of (Sum.elim (fun (p : Σ r : Fin g, Fin (mult r)) (k : Fin (n + 1)) ↦
    (Nat.descFactorial (k : ℕ) p.2.1 : R) * β p.1 ^ ((k : ℕ) - p.2.1)) fun _ _ ↦ 1)

/-- Definitional unfolding of `confluentVandermonde`. -/
theorem confluentVandermonde_def {g n : ℕ} (β : Fin g → R) (mult : Fin g → ℕ) :
    confluentVandermonde (n := n) β mult = Matrix.of (Sum.elim (fun (p : Σ r : Fin g, Fin (mult r))
      (k : Fin (n + 1)) ↦ (Nat.descFactorial (k : ℕ) p.2.1 : R) * β p.1 ^ ((k : ℕ) - p.2.1))
      fun _ _ ↦ 1) := rfl

/-- Entry of `confluentVandermonde` on a derivative row `Sum.inl ⟨r, d⟩`. -/
@[simp, grind =]
theorem confluentVandermonde_inl {g n : ℕ} (β : Fin g → R) (mult : Fin g → ℕ) (r : Fin g)
    (d : Fin (mult r)) (k : Fin (n + 1)) : confluentVandermonde (n := n) β mult (Sum.inl ⟨r, d⟩)
      k = (Nat.descFactorial (k : ℕ) d.1 : R) * β r ^ ((k : ℕ) - d.1) := rfl

/-- Entry of `confluentVandermonde` on the terminal unit row `Sum.inr ()`. -/
@[simp, grind =]
theorem confluentVandermonde_inr {g n : ℕ} (β : Fin g → R) (mult : Fin g → ℕ) (k : Fin (n + 1)) :
    confluentVandermonde (n := n) β mult (Sum.inr ()) k = 1 := rfl

/-- Confluent system matrix obtained by replacing repeated-root rows with iterated derivatives
while retaining the net-profit last row. -/
@[expose, nolint defsWithUnderscore]
def confluentSystemMatrix {g n : ℕ} (f F : ℤ → R) (β : Fin g → R) (mult : Fin g → ℕ) :
    Matrix ((Σ r : Fin g, Fin (mult r)) ⊕ Unit) (Fin (n + 1)) R :=
  Matrix.of (Sum.elim (fun (p : Σ r : Fin g, Fin (mult r)) (c : Fin (n + 1)) ↦
      ∑ j ∈ Finset.range (n - (c : ℕ) + 1), (Nat.descFactorial (j + (c : ℕ)) p.2.1 : R) *
        β p.1 ^ (j + (c : ℕ) - p.2.1) * F (-(n + 1 : ℤ) + j)) fun _ c ↦
      ∑ j ∈ Finset.Icc ((c : ℕ) + 1) (n + 1), ((j - (c : ℕ) : ℕ) : R) * f (-(j : ℤ)))

/-- Definitional unfolding of `confluentSystemMatrix`. -/
theorem confluentSystemMatrix_def {g n : ℕ} (f F : ℤ → R) (β : Fin g → R) (mult : Fin g → ℕ) :
    confluentSystemMatrix (n := n) f F β mult = Matrix.of (Sum.elim
      (fun (p : Σ r : Fin g, Fin (mult r)) (c : Fin (n + 1)) ↦
        ∑ j ∈ Finset.range (n - (c : ℕ) + 1), (Nat.descFactorial (j + (c : ℕ)) p.2.1 : R) *
          β p.1 ^ (j + (c : ℕ) - p.2.1) * F (-(n + 1 : ℤ) + j)) fun _ c ↦
      ∑ j ∈ Finset.Icc ((c : ℕ) + 1) (n + 1), ((j - (c : ℕ) : ℕ) : R) * f (-(j : ℤ))) := rfl

/-- Entry of `confluentSystemMatrix` on a derivative row `Sum.inl ⟨r, d⟩`. -/
@[simp, grind =]
theorem confluentSystemMatrix_inl {g n : ℕ} (f F : ℤ → R) (β : Fin g → R) (mult : Fin g → ℕ)
    (r : Fin g) (d : Fin (mult r)) (c : Fin (n + 1)) :
    confluentSystemMatrix (n := n) f F β mult (Sum.inl ⟨r, d⟩) c =
      ∑ j ∈ Finset.range (n - (c : ℕ) + 1), (Nat.descFactorial (j + (c : ℕ)) d.1 : R) *
        β r ^ (j + (c : ℕ) - d.1) * F (-(n + 1 : ℤ) + j) := rfl

/-- Entry of `confluentSystemMatrix` on the terminal unit row `Sum.inr ()`. -/
@[simp, grind =]
theorem confluentSystemMatrix_inr {g n : ℕ} (f F : ℤ → R) (β : Fin g → R) (mult : Fin g → ℕ)
    (c : Fin (n + 1)) : confluentSystemMatrix (n := n) f F β mult (Sum.inr ()) c =
      ∑ j ∈ Finset.Icc ((c : ℕ) + 1) (n + 1), ((j - (c : ℕ) : ℕ) : R) * f (-(j : ℤ)) := rfl

/-- The terminal row `Sum.inr ()` of `confluentSystemMatrix` equals the last row `Fin.last n`
of `survivalSystemMatrix`. -/
theorem confluentSystemMatrix_inr_eq_last {g n : ℕ} (f F : ℤ → R) (β : Fin g → R)
    (mult : Fin g → ℕ) (α : Fin n → R) (c : Fin (n + 1)) :
    confluentSystemMatrix (n := n) f F β mult (Sum.inr ()) c =
      survivalSystemMatrix f F α (Fin.last n) c := by simp

/-- Entry `Sum.inl ⟨r, d⟩`, column `c` of `confluentSystemMatrix` equals the evaluation at `β r`
of the `d`-th derivative of $\sum_{j=0}^{n-c} F(-(n+1) + j) X^{j+c}$. -/
theorem confluentSystemMatrix_inl_eq_eval_iterate_derivative {g n : ℕ} (f F : ℤ → R)
    (β : Fin g → R) (mult : Fin g → ℕ) (r : Fin g) (d : Fin (mult r)) (c : Fin (n + 1)) :
    confluentSystemMatrix (n := n) f F β mult (Sum.inl ⟨r, d⟩) c =
      (Polynomial.derivative^[d.1] (∑ j ∈ Finset.range (n - (c : ℕ) + 1),
        Polynomial.C (F (-(n + 1 : ℤ) + j)) * Polynomial.X ^ (j + (c : ℕ)))).eval (β r) := by
  rw [confluentSystemMatrix_inl, Polynomial.iterate_derivative_sum, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Polynomial.iterate_derivative_C_mul, Polynomial.iterate_derivative_X_pow_eq_C_mul,
    Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]; ring

/-- Factorization `confluentSystemMatrix f F β mult = confluentVandermonde β mult *
stepAccumMatrix F` under `hF`. -/
theorem confluentSystemMatrix_eq_vandermonde_mul {g n : ℕ} {f F : ℤ → R} (β : Fin g → R)
    (mult : Fin g → ℕ)
    (hF : ∀ j ≤ n, F (-(n + 1 : ℤ) + j) = ∑ t ∈ Finset.range (j + 1), f (-(n + 1 : ℤ) + t)) :
    confluentSystemMatrix (n := n) f F β mult =
      confluentVandermonde (n := n) β mult * stepAccumMatrix F := by
  ext i c; rw [Matrix.mul_apply]
  have hrow := sum_mul_stepAccum F (fun k ↦ confluentVandermonde (n := n) β mult i k) c
  rcases i with ⟨r, d⟩ | ⟨⟩
  · rw [confluentSystemMatrix_inl, show (∑ k : Fin (n + 1), confluentVandermonde (n := n) β mult
      (Sum.inl ⟨r, d⟩) k * stepAccumMatrix F k c) = _ from hrow]
    refine Finset.sum_congr rfl fun j hj ↦ ?_; rw [Finset.mem_range] at hj
    split_ifs with h <;> [rw [confluentVandermonde_inl]; omega]
  · rw [confluentSystemMatrix_inr]
    have hrow' : ∑ k : Fin (n + 1), confluentVandermonde (n := n) β mult (Sum.inr ()) k *
        stepAccumMatrix F k c = ∑ j ∈ Finset.range (n - (c : ℕ) + 1), F (-(n + 1 : ℤ) + j) := by
      rw [show (∑ k : Fin (n + 1), confluentVandermonde (n := n) β mult (Sum.inr ()) k *
          stepAccumMatrix F k c) = _ from hrow]
      refine Finset.sum_congr rfl fun j hj ↦ ?_; rw [Finset.mem_range] at hj
      split_ifs with h <;> [rw [confluentVandermonde_inr, one_mul]; omega]
    rw [hrow', show ∑ j ∈ Finset.range (n - (c : ℕ) + 1), F (-(n + 1 : ℤ) + j) =
      ∑ j ∈ Finset.range (n - (c : ℕ) + 1), ∑ t ∈ Finset.range (j + 1), f (-(n + 1 : ℤ) + t) from
        Finset.sum_congr rfl fun j hj ↦ hF j (by rw [Finset.mem_range] at hj; omega),
      sum_range_double_eq_sum_Icc (Nat.le_of_lt_succ c.isLt) f]

/-- Zero-column degeneracy observation: if $f(k) = 0$ for all $k < -(n + 1) + i$, then under
`hF`, every column `c` with `n + 1 - i ≤ (c : ℕ)` of `survivalSystemMatrix f F α` vanishes
identically. -/
theorem survivalSystemMatrix_col_eq_zero_of_forall_lt {n i : ℕ} {f F : ℤ → R} (α : Fin n → R)
    (hf_zero : ∀ k < -(n + 1 : ℤ) + i, f k = 0)
    (hF : ∀ j ≤ n, F (-(n + 1 : ℤ) + j) = ∑ t ∈ Finset.range (j + 1), f (-(n + 1 : ℤ) + t))
    {c : Fin (n + 1)} (hc : n + 1 - i ≤ (c : ℕ)) (r : Fin (n + 1)) :
    survivalSystemMatrix f F α r c = 0 := by
  cases r using Fin.lastCases with
  | last =>
    rw [survivalSystemMatrix_last]; exact Finset.sum_eq_zero fun j hj ↦ by
      rw [Finset.mem_Icc] at hj; rw [hf_zero _ (by omega), mul_zero]
  | cast r =>
    rw [survivalSystemMatrix_castSucc]; refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [Finset.mem_range] at hj; rw [hF j (by omega)]
    rw [Finset.sum_eq_zero fun t ht ↦ hf_zero _ (by rw [Finset.mem_range] at ht; omega), mul_zero]

/-- In particular, if $f(k) = 0$ for all $k < -(n + 1) + i$ ($1 \le i$), then under `hF`, the
determinant of `survivalSystemMatrix f F α` vanishes. -/
theorem det_survivalSystemMatrix_eq_zero_of_forall_lt {n i : ℕ} {f F : ℤ → R} (α : Fin n → R)
    (hi : 1 ≤ i) (hf_zero : ∀ k < -(n + 1 : ℤ) + i, f k = 0)
    (hF : ∀ j ≤ n, F (-(n + 1 : ℤ) + j) = ∑ t ∈ Finset.range (j + 1), f (-(n + 1 : ℤ) + t)) :
    (survivalSystemMatrix f F α).det = 0 :=
  Matrix.det_eq_zero_of_column_eq_zero (Fin.last n) fun r ↦
    survivalSystemMatrix_col_eq_zero_of_forall_lt α hf_zero hF (by simp; omega) r

end CommRing

section Field

variable {K : Type*} [Field K]

private lemma confluentVandermonde_mulVec_eq_eval {g n : ℕ} (β : Fin g → K) (mult : Fin g → ℕ)
    (y : Fin (n + 1) → K) :
    let P : K[X] := ∑ k : Fin (n + 1), Polynomial.C (y k) * Polynomial.X ^ (k : ℕ)
    (∀ r : Fin g, ∀ d : Fin (mult r),
      (confluentVandermonde (n := n) β mult *ᵥ y) (Sum.inl ⟨r, d⟩) =
        (Polynomial.derivative^[d.1] P).eval (β r)) ∧
      (confluentVandermonde (n := n) β mult *ᵥ y) (Sum.inr ()) = P.eval 1 := by
  intro P; refine ⟨fun r d ↦ ?_, ?_⟩
  · rw [Matrix.mulVec, dotProduct]; dsimp [P]
    rw [Polynomial.iterate_derivative_sum, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Polynomial.iterate_derivative_C_mul, Polynomial.iterate_derivative_X_pow_eq_C_mul,
      Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]; ring
  · rw [Matrix.mulVec, dotProduct]; dsimp [P]; simp [Polynomial.eval_finsetSum]

/-- Evaluation of `confluentVandermonde β mult` on the normalized coefficients of
$\prod_r (X - \beta_r)^{\mathrm{mult}(r)}$. -/
theorem confluentVandermonde_mulVec_prod_sub_C {g n : ℕ} (β : Fin g → K) (mult : Fin g → ℕ)
    (hsum : ∑ r : Fin g, mult r = n) (h1 : ∀ r : Fin g, β r ≠ 1) :
    confluentVandermonde (n := n) β mult *ᵥ (fun k : Fin (n + 1) ↦
        (∏ r : Fin g, (Polynomial.X - Polynomial.C (β r)) ^ mult r).coeff (k : ℕ) /
          ∏ r : Fin g, (1 - β r) ^ mult r) = Pi.single (Sum.inr ()) 1 := by
  let Q : K[X] := ∏ r : Fin g, (Polynomial.X - Polynomial.C (β r)) ^ mult r
  let C0 : K := ∏ r : Fin g, (1 - β r) ^ mult r
  have hC0_ne : C0 ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun r _ ↦ pow_ne_zero _ (sub_ne_zero.mpr (Ne.symm (h1 r)))
  have hQ_deg : Q.natDegree = n := by
    rw [← hsum]; dsimp [Q]; rw [Polynomial.natDegree_prod_of_monic _ _ fun r _ ↦
      (Polynomial.monic_X_sub_C (β r)).pow (mult r)]; simp
  have hP_eq : (∑ k : Fin (n + 1), Polynomial.C (Q.coeff (k : ℕ) / C0) * Polynomial.X ^ (k : ℕ)) =
      Polynomial.C C0⁻¹ * Q := by
    have hQ_sum : Q = ∑ k : Fin (n + 1), Polynomial.C (Q.coeff (k : ℕ)) * Polynomial.X ^ (k : ℕ) :=
      by rw [Fin.sum_univ_eq_sum_range (fun k ↦ Polynomial.C (Q.coeff k) * Polynomial.X ^ k)]
         exact Polynomial.as_sum_range_C_mul_X_pow' Q (by omega)
    conv_rhs => rw [hQ_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by rw [← mul_assoc, ← Polynomial.C_mul, div_eq_inv_mul]
  have hmul := confluentVandermonde_mulVec_eq_eval β mult (fun k : Fin (n + 1) ↦ Q.coeff k / C0)
  ext i; rcases i with ⟨r, d⟩ | ⟨⟩
  · rw [hmul.1 r d, hP_eq, Polynomial.iterate_derivative_C_mul, Polynomial.eval_mul,
      Polynomial.eval_C, Pi.single_eq_of_ne (by simp)]
    have hlin_dvd : Polynomial.X - Polynomial.C (β r) ∣ Polynomial.derivative^[d.1] Q :=
      dvd_trans (dvd_pow_self _ (Nat.ne_of_gt (Nat.sub_pos_of_lt d.2)))
        (Polynomial.pow_sub_dvd_iterate_derivative_of_pow_dvd d.1
          (Finset.dvd_prod_of_mem _ (Finset.mem_univ r)))
    rw [(Polynomial.dvd_iff_isRoot.mp hlin_dvd).eq_zero, mul_zero]
  · rw [hmul.2, hP_eq, Polynomial.eval_mul, Polynomial.eval_C, Pi.single_eq_same,
      show Q.eval 1 = C0 from by simp [Q, C0, Polynomial.eval_prod], inv_mul_cancel₀ hC0_ne]

/-- Recursive solution vector for the confluent (multiple-root) linear system. -/
@[nolint defsWithUnderscore]
noncomputable def confluentPiRec {g n : ℕ} (f F : ℤ → K) (β : Fin g → K) (mult : Fin g → ℕ)
    (c : Fin (n + 1)) : K :=
  ((∏ r : Fin g, (Polynomial.X - Polynomial.C (β r)) ^ mult r).coeff (c : ℕ) /
      (f (-(n + 1 : ℤ)) * ∏ r : Fin g, (1 - β r) ^ mult r)) -
    (1 / f (-(n + 1 : ℤ))) * ∑ k : {k : Fin (n + 1) // k < c},
      F (-(n + 1 : ℤ) + ((c : ℕ) - (k.1 : ℕ) : ℕ)) * confluentPiRec f F β mult k.1
termination_by c.1
decreasing_by exact k.2

/-- Definitional recurrence equation for `confluentPiRec`. -/
theorem confluentPiRec_def {g n : ℕ} (f F : ℤ → K) (β : Fin g → K) (mult : Fin g → ℕ)
    (c : Fin (n + 1)) : confluentPiRec f F β mult c = ((∏ r : Fin g, (Polynomial.X -
        Polynomial.C (β r)) ^ mult r).coeff (c : ℕ) / (f (-(n + 1 : ℤ)) * ∏ r : Fin g,
          (1 - β r) ^ mult r)) - (1 / f (-(n + 1 : ℤ))) * ∑ k : {k : Fin (n + 1) // k < c},
      F (-(n + 1 : ℤ) + ((c : ℕ) - (k.1 : ℕ) : ℕ)) * confluentPiRec f F β mult k.1 := by
  rw [confluentPiRec]

/-- Multiplying `stepAccumMatrix F` by `confluentPiRec f F β mult` recovers the normalized
polynomial coefficients. -/
theorem stepAccumMatrix_mulVec_confluentPiRec {g n : ℕ} {f F : ℤ → K} (β : Fin g → K)
    (mult : Fin g → ℕ) (hF0 : F (-(n + 1 : ℤ)) = f (-(n + 1 : ℤ)))
    (hf : f (-(n + 1 : ℤ)) ≠ 0) :
    stepAccumMatrix F *ᵥ confluentPiRec (n := n) f F β mult = fun k : Fin (n + 1) ↦
      (∏ r : Fin g, (Polynomial.X - Polynomial.C (β r)) ^ mult r).coeff (k : ℕ) /
        ∏ r : Fin g, (1 - β r) ^ mult r := by
  refine stepAccumMatrix_mulVec_of_rec _ _ hF0 hf fun c ↦ ?_
  rw [confluentPiRec_def]; congr 1; rw [div_div, mul_comm (∏ r : Fin g, (1 - β r) ^ mult r)]

section CharZero

variable [CharZero K]

/-- Over a characteristic-zero field `K`, `(confluentVandermonde β mult).mulVec` is injective
whenever `∑ r, mult r = n`, `∀ r, 1 ≤ mult r`, `β` is pairwise distinct, and `∀ r, β r ≠ 1`. -/
theorem confluentVandermonde_mulVec_injective {g n : ℕ} (β : Fin g → K) (mult : Fin g → ℕ)
    (hsum : ∑ r : Fin g, mult r = n) (hpos : ∀ r : Fin g, 1 ≤ mult r)
    (hpair : Pairwise fun i j ↦ β i ≠ β j) (h1 : ∀ r : Fin g, β r ≠ 1) :
    Function.Injective (confluentVandermonde (n := n) β mult).mulVec := by
  have hker : ∀ y : Fin (n + 1) → K, confluentVandermonde (n := n) β mult *ᵥ y = 0 → y = 0 := by
    intro y hy
    let P : K[X] := ∑ k : Fin (n + 1), Polynomial.C (y k) * Polynomial.X ^ (k : ℕ)
    have hP_deg : P.natDegree ≤ n := (Polynomial.natDegree_sum_le _ _).trans <| by
      rw [Finset.fold_max_le]; exact ⟨Nat.zero_le n, fun k _ ↦
        (Polynomial.natDegree_C_mul_X_pow_le (y k) (k : ℕ)).trans (Nat.le_of_lt_succ k.isLt)⟩
    have hmul := confluentVandermonde_mulVec_eq_eval β mult y
    by_contra hy_ne
    have hP_ne : P ≠ 0 := fun h0 ↦ hy_ne <| by
      ext k; have hk := congr_arg (fun p : K[X] ↦ p.coeff (k : ℕ)) h0
      simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
        Polynomial.coeff_zero] at hk
      rw [Finset.sum_eq_single k] at hk
      · simpa using hk
      · intro k' _ hk'; rw [ite_eq_right_iff]; intro h; exact False.elim (hk' (Fin.ext h.symm))
      · simp
    have hroot1 : Polynomial.X - Polynomial.C (1 : K) ∣ P :=
      Polynomial.dvd_iff_isRoot.mpr (by have h := congr_fun hy (Sum.inr ()); rwa [hmul.2] at h)
    have hpow_dvd : ∀ r : Fin g, (Polynomial.X - Polynomial.C (β r)) ^ mult r ∣ P := fun r ↦ by
      have hm_lt : mult r - 1 < P.rootMultiplicity (β r) := by
        refine (Polynomial.lt_rootMultiplicity_iff_isRoot_iterate_derivative_of_mem_nonZeroDivisors
          hP_ne (mem_nonZeroDivisors_of_ne_zero (Nat.cast_ne_zero.mpr
            (Nat.factorial_ne_zero _)))).mpr fun m hm ↦ ?_
        have hm_lt_mult : m < mult r := by have := hpos r; omega
        have h_inl := congr_fun hy (Sum.inl ⟨r, ⟨m, hm_lt_mult⟩⟩)
        rwa [hmul.1 r ⟨m, hm_lt_mult⟩] at h_inl
      exact dvd_trans (pow_dvd_pow _ (by have := hpos r; omega)) (P.pow_rootMultiplicity_dvd (β r))
    let fac : Option (Fin g) → K[X]
      | none => Polynomial.X - Polynomial.C 1
      | some r => (Polynomial.X - Polynomial.C (β r)) ^ mult r
    have hcop : Pairwise fun a b ↦ IsCoprime (fac a) (fac b) := fun a b hab ↦ by
      rcases a with _ | r <;> rcases b with _ | r'
      · exact False.elim (hab rfl)
      · exact (Polynomial.isCoprime_X_sub_C_of_isUnit_sub
          (sub_ne_zero.mpr (Ne.symm (h1 r'))).isUnit).pow_right
      · exact (Polynomial.isCoprime_X_sub_C_of_isUnit_sub
          (sub_ne_zero.mpr (h1 r)).isUnit).pow_left
      · exact (Polynomial.isCoprime_X_sub_C_of_isUnit_sub
          (sub_ne_zero.mpr (hpair (fun h ↦ hab (congr_arg some h)))).isUnit).pow_left.pow_right
    have hdvd_prod : (∏ x : Option (Fin g), fac x) ∣ P := Fintype.prod_dvd_of_coprime hcop
      fun x ↦ match x with | none => hroot1 | some r => hpow_dvd r
    have hdeg_prod : (∏ x : Option (Fin g), fac x).natDegree = n + 1 := by
      rw [Polynomial.natDegree_prod_of_monic _ _ fun x _ ↦ match x with
        | none => Polynomial.monic_X_sub_C 1
        | some r => (Polynomial.monic_X_sub_C (β r)).pow (mult r), Fintype.sum_option, add_comm]
      have hdeg1 : (fac none).natDegree = 1 := Polynomial.natDegree_X_sub_C 1
      have hdegr : ∀ r : Fin g, (fac (some r)).natDegree = mult r := fun r ↦ by simp [fac]
      simp [hdeg1, hdegr, hsum]
    have hdeg_le := Polynomial.natDegree_le_of_dvd hdvd_prod hP_ne; omega
  intro y₁ y₂ heq; exact sub_eq_zero.mp (hker (y₁ - y₂) (by rw [Matrix.mulVec_sub, heq, sub_self]))

/-- Reindexing the rows of `confluentVandermonde β mult` via any equivalence to `Fin (n + 1)`
yields a nonsingular square matrix. -/
theorem det_confluentVandermonde_reindex_ne_zero {g n : ℕ} (β : Fin g → K) (mult : Fin g → ℕ)
    (e : ((Σ r : Fin g, Fin (mult r)) ⊕ Unit) ≃ Fin (n + 1)) (hpos : ∀ r : Fin g, 1 ≤ mult r)
    (hpair : Pairwise fun i j ↦ β i ≠ β j) (h1 : ∀ r : Fin g, β r ≠ 1) :
    ((confluentVandermonde (n := n) β mult).submatrix e.symm id).det ≠ 0 := by
  have hsum : ∑ r : Fin g, mult r = n := by
    have hcard := Fintype.card_congr e
    simp only [Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin, Fintype.card_unit] at hcard
    omega
  have hinj_sq :
      Function.Injective ((confluentVandermonde (n := n) β mult).submatrix e.symm id).mulVec :=
    fun y₁ y₂ h ↦ confluentVandermonde_mulVec_injective β mult hsum hpos hpair h1 <| by
      ext i; simpa [Matrix.mulVec, dotProduct] using congr_fun h (e i)
  intro hdet; obtain ⟨v, hv_ne, hv_zero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  exact hv_ne (hinj_sq (hv_zero.trans (Matrix.mulVec_zero _).symm))

/-- Reindexing the rows of `confluentSystemMatrix f F β mult` via any equivalence to `Fin (n + 1)`
yields a nonsingular square matrix under `hF` and `f (-(n + 1 : ℤ)) ≠ 0`. -/
theorem det_confluentSystemMatrix_reindex_ne_zero {g n : ℕ} {f F : ℤ → K} (β : Fin g → K)
    (mult : Fin g → ℕ) (e : ((Σ r : Fin g, Fin (mult r)) ⊕ Unit) ≃ Fin (n + 1))
    (hpos : ∀ r : Fin g, 1 ≤ mult r) (hpair : Pairwise fun i j ↦ β i ≠ β j)
    (h1 : ∀ r : Fin g, β r ≠ 1)
    (hF : ∀ j ≤ n, F (-(n + 1 : ℤ) + j) = ∑ t ∈ Finset.range (j + 1), f (-(n + 1 : ℤ) + t))
    (hf : f (-(n + 1 : ℤ)) ≠ 0) :
    ((confluentSystemMatrix (n := n) f F β mult).submatrix e.symm id).det ≠ 0 := by
  have hF0 : F (-(n + 1 : ℤ)) = f (-(n + 1 : ℤ)) := by simpa using hF 0 (Nat.zero_le n)
  have hsub_mul : (confluentSystemMatrix (n := n) f F β mult).submatrix e.symm id =
      (confluentVandermonde (n := n) β mult).submatrix e.symm id * stepAccumMatrix F := by
    rw [confluentSystemMatrix_eq_vandermonde_mul β mult hF]; ext i c; simp [Matrix.mul_apply]
  rw [hsub_mul, Matrix.det_mul, det_stepAccumMatrix hF0]
  exact mul_ne_zero (det_confluentVandermonde_reindex_ne_zero β mult e hpos hpair h1)
    (pow_ne_zero _ hf)

/-- `(confluentSystemMatrix f F β mult).mulVec` is injective (trivial kernel). -/
theorem confluentSystemMatrix_mulVec_injective {g n : ℕ} {f F : ℤ → K} (β : Fin g → K)
    (mult : Fin g → ℕ) (hsum : ∑ r : Fin g, mult r = n) (hpos : ∀ r : Fin g, 1 ≤ mult r)
    (hpair : Pairwise fun i j ↦ β i ≠ β j) (h1 : ∀ r : Fin g, β r ≠ 1)
    (hF : ∀ j ≤ n, F (-(n + 1 : ℤ) + j) = ∑ t ∈ Finset.range (j + 1), f (-(n + 1 : ℤ) + t))
    (hf : f (-(n + 1 : ℤ)) ≠ 0) :
    Function.Injective (confluentSystemMatrix (n := n) f F β mult).mulVec := by
  have hF0 : F (-(n + 1 : ℤ)) = f (-(n + 1 : ℤ)) := by simpa using hF 0 (Nat.zero_le n)
  have hU_inj := mulVec_inj_of_det_ne_zero (by rw [det_stepAccumMatrix hF0]; exact pow_ne_zero _ hf)
  intro x₁ x₂ h; rw [confluentSystemMatrix_eq_vandermonde_mul β mult hF, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec] at h
  exact hU_inj (confluentVandermonde_mulVec_injective β mult hsum hpos hpair h1 h)

/-- Unique solution characterization for `confluentSystemMatrix f F β mult *ᵥ x =
Pi.single (Sum.inr ()) d` via `stepAccumMatrix F *ᵥ x`. -/
theorem confluentSystemMatrix_mulVec_eq_single_iff_stepAccum {g n : ℕ} {f F : ℤ → K}
    (β : Fin g → K) (mult : Fin g → ℕ) (hsum : ∑ r : Fin g, mult r = n)
    (hpos : ∀ r : Fin g, 1 ≤ mult r) (hpair : Pairwise fun i j ↦ β i ≠ β j)
    (h1 : ∀ r : Fin g, β r ≠ 1)
    (hF : ∀ j ≤ n, F (-(n + 1 : ℤ) + j) = ∑ t ∈ Finset.range (j + 1), f (-(n + 1 : ℤ) + t))
    (x : Fin (n + 1) → K) (d : K) :
    confluentSystemMatrix (n := n) f F β mult *ᵥ x = Pi.single (Sum.inr ()) d ↔
      stepAccumMatrix F *ᵥ x = fun k : Fin (n + 1) ↦ d * (∏ r : Fin g,
        (Polynomial.X - Polynomial.C (β r)) ^ mult r).coeff (k : ℕ) /
          ∏ r : Fin g, (1 - β r) ^ mult r := by
  have hV_inj := confluentVandermonde_mulVec_injective β mult hsum hpos hpair h1
  have hV_sol : confluentVandermonde (n := n) β mult *ᵥ (fun k : Fin (n + 1) ↦ d *
      (∏ r : Fin g, (Polynomial.X - Polynomial.C (β r)) ^ mult r).coeff (k : ℕ) /
        ∏ r : Fin g, (1 - β r) ^ mult r) = Pi.single (Sum.inr ()) d := by
    have hsmul : (fun k : Fin (n + 1) ↦ d * (∏ r : Fin g, (Polynomial.X - Polynomial.C (β r)) ^
        mult r).coeff (k : ℕ) / ∏ r : Fin g, (1 - β r) ^ mult r) = d • (fun k : Fin (n + 1) ↦
          (∏ r : Fin g, (Polynomial.X - Polynomial.C (β r)) ^ mult r).coeff (k : ℕ) /
            ∏ r : Fin g, (1 - β r) ^ mult r) := by ext k; simp [mul_div_assoc]
    rw [hsmul, Matrix.mulVec_smul, confluentVandermonde_mulVec_prod_sub_C β mult hsum h1]
    ext i; simp [Pi.single_apply]
  rw [confluentSystemMatrix_eq_vandermonde_mul β mult hF, ← Matrix.mulVec_mulVec]
  exact ⟨fun h ↦ hV_inj (h.trans hV_sol.symm), fun h ↦ h ▸ hV_sol⟩

/-- Unique solution of `confluentSystemMatrix f F β mult *ᵥ x = Pi.single (Sum.inr ()) d` in
terms of `confluentPiRec`. -/
theorem confluentSystemMatrix_mulVec_eq_single_iff {g n : ℕ} {f F : ℤ → K} (β : Fin g → K)
    (mult : Fin g → ℕ) (hsum : ∑ r : Fin g, mult r = n) (hpos : ∀ r : Fin g, 1 ≤ mult r)
    (hpair : Pairwise fun i j ↦ β i ≠ β j) (h1 : ∀ r : Fin g, β r ≠ 1)
    (hF : ∀ j ≤ n, F (-(n + 1 : ℤ) + j) = ∑ t ∈ Finset.range (j + 1), f (-(n + 1 : ℤ) + t))
    (hf : f (-(n + 1 : ℤ)) ≠ 0) (x : Fin (n + 1) → K) (d : K) :
    confluentSystemMatrix (n := n) f F β mult *ᵥ x = Pi.single (Sum.inr ()) d ↔
      x = fun c ↦ d * confluentPiRec f F β mult c := by
  have hF0 : F (-(n + 1 : ℤ)) = f (-(n + 1 : ℤ)) := by simpa using hF 0 (Nat.zero_le n)
  have hU_inj := mulVec_inj_of_det_ne_zero (by rw [det_stepAccumMatrix hF0]; exact pow_ne_zero _ hf)
  rw [confluentSystemMatrix_mulVec_eq_single_iff_stepAccum β mult hsum hpos hpair h1 hF x d]
  have hsol : stepAccumMatrix F *ᵥ (fun c ↦ d * confluentPiRec f F β mult c) =
      fun k : Fin (n + 1) ↦ d * (∏ r : Fin g, (Polynomial.X - Polynomial.C (β r)) ^ mult r).coeff
        (k : ℕ) / ∏ r : Fin g, (1 - β r) ^ mult r := by
    change stepAccumMatrix F *ᵥ (d • confluentPiRec f F β mult) = _
    rw [Matrix.mulVec_smul, stepAccumMatrix_mulVec_confluentPiRec β mult hF0 hf]
    ext k; simp [mul_div_assoc]
  exact ⟨fun h ↦ hU_inj (h.trans hsol.symm), fun h ↦ h ▸ hsol⟩

end CharZero

end Field

end ConfluentSystem

end Papers.arxiv_2306_16897
