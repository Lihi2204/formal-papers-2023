module

public import PaperLib.LinearAlgebra.StructuredTensor.Basic
public import PaperLib.LinearAlgebra.StructuredTensor.Dominance
public import PaperLib.LinearAlgebra.StructuredTensor.Positivity
public import PaperLib.Optimization.Conic.StandardQuadratic.Basic
public import PaperLib.Optimization.Conic.StandardQuadratic.StrictCopositive

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yisheng Song, Jinjie Liu, "Copositivity
   criteria of a class of fourth order 3-dimensional symmetric tensors", arXiv:2312.01683,
   https://arxiv.org/abs/2312.01683. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Definitions, Semi-Positivity Equivalence (Theorem 1.4), and Canonical Tensor Expansions

Formalizes Section 1 Definition 1.1, Theorem 1.4 (Song–Qi equivalence between (strict) copositivity
and (strict) semi-positivity of symmetric tensors), order-2 matrix bridges, entrywise comparison
monotonicity (`\mathcal{T}' \le \mathcal{T}`), and explicit homogeneous polynomial / vector
contraction expansions for 3rd-order 2-dimensional, 4th-order 2-dimensional, and 4th-order
3-dimensional symmetric tensors on the canonical `CubicTensor m n ℝ` carrier.
-/

@[expose] public section

namespace Papers.arxiv_2312_01683

open CubicTensor Matrix

/-! ### Section 1: Definition 1.1 and Semi-Positivity (Theorem 1.4) -/

/-- Definition 1.1(i): An `m`th-order `n`-dimensional tensor `T` is even-order positive
semi-definite if `m` is even and `T.homogForm x ≥ 0` for all `x ∈ ℝⁿ`. -/
def IsEvenPosSemidef {m n : ℕ} (T : CubicTensor m n ℝ) : Prop :=
  Even m ∧ T.IsPosSemidef

theorem isEvenPosSemidef_def {m n : ℕ} (T : CubicTensor m n ℝ) :
    IsEvenPosSemidef T = (Even m ∧ T.IsPosSemidef) := rfl

@[simp] theorem isEvenPosSemidef_iff {m n : ℕ} (T : CubicTensor m n ℝ) :
    IsEvenPosSemidef T ↔ Even m ∧ ∀ x : Fin n → ℝ, 0 ≤ T.homogForm x := by
  rw [IsEvenPosSemidef, CubicTensor.isPosSemidef_iff]

/-- Definition 1.1(ii): An `m`th-order `n`-dimensional tensor `T` is even-order positive definite
if `m` is even and `T.homogForm x > 0` for all `x ∈ ℝⁿ \ {0}`. -/
def IsEvenPosDef {m n : ℕ} (T : CubicTensor m n ℝ) : Prop :=
  Even m ∧ T.IsPosDef

theorem isEvenPosDef_def {m n : ℕ} (T : CubicTensor m n ℝ) :
    IsEvenPosDef T = (Even m ∧ T.IsPosDef) := rfl

@[simp] theorem isEvenPosDef_iff {m n : ℕ} (T : CubicTensor m n ℝ) :
    IsEvenPosDef T ↔ Even m ∧ ∀ x : Fin n → ℝ, x ≠ 0 → 0 < T.homogForm x := by
  rw [IsEvenPosDef, CubicTensor.isPosDef_iff]

/-- Every positive semi-definite tensor is copositive (`main.tex:173`). -/
theorem IsEvenPosSemidef.isCopositive {m n : ℕ} {T : CubicTensor m n ℝ}
    (hT : IsEvenPosSemidef T) : T.IsCopositive :=
  hT.2.isCopositive

/-- Every positive definite tensor is strictly copositive (`main.tex:173`). -/
theorem IsEvenPosDef.isStrictlyCopositive {m n : ℕ} {T : CubicTensor m n ℝ}
    (hT : IsEvenPosDef T) : T.IsStrictlyCopositive :=
  hT.2.isStrictlyCopositive

/-- Order-2 copositive tensor equivalence with `Matrix.IsCopositive` (`main.tex:173`). -/
theorem isCopositive_two_iff_toMatrix {n : ℕ} (T : CubicTensor 2 n ℝ) :
    T.IsCopositive ↔ T.toMatrix.IsCopositive := by
  simp only [CubicTensor.isCopositive_iff, CubicTensor.homogForm_two_eq_dotProduct_mulVec]
  rfl

/-- A matrix `M` is strictly copositive if `x ⬝ᵥ (M *ᵥ x) > 0` for all `x ∈ ℝⁿ₊ \ {0}`. -/
def IsStrictlyCopositiveMatrix {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ x : Fin n → ℝ, (∀ i, 0 ≤ x i) → x ≠ 0 → 0 < x ⬝ᵥ (M *ᵥ x)

/-- Order-2 strictly copositive tensor equivalence with `IsStrictlyCopositiveMatrix`
(`main.tex:173`). -/
theorem isStrictlyCopositive_two_iff_toMatrix {n : ℕ} (T : CubicTensor 2 n ℝ) :
    T.IsStrictlyCopositive ↔ IsStrictlyCopositiveMatrix T.toMatrix := by
  simp only [CubicTensor.isStrictlyCopositive_iff, IsStrictlyCopositiveMatrix,
    CubicTensor.homogForm_two_eq_dotProduct_mulVec]

/-- `ofMatrix M` is copositive iff `M` is copositive. -/
private lemma isCopositive_ofMatrix_iff {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    (CubicTensor.ofMatrix M).IsCopositive ↔ M.IsCopositive := by
  rw [isCopositive_two_iff_toMatrix, CubicTensor.toMatrix_ofMatrix]

/-- `ofMatrix M` is strictly copositive iff `M` is strictly copositive. -/
private lemma isStrictlyCopositive_ofMatrix_iff {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    (CubicTensor.ofMatrix M).IsStrictlyCopositive ↔ IsStrictlyCopositiveMatrix M := by
  rw [isStrictlyCopositive_two_iff_toMatrix, CubicTensor.toMatrix_ofMatrix]

/-- An `m`th-order `n`-dimensional tensor `T` is **semi-positive** (Song–Qi [30], Theorem 1.4) if
for every `x ∈ ℝⁿ₊ \ {0}`, there exists `k ∈ {1, …, n}` such that `x k > 0` and
`(T x^{m-1})_k ≥ 0`. -/
def IsSemipositive {m n : ℕ} (T : CubicTensor m n ℝ) : Prop :=
  ∀ x : Fin n → ℝ, (∀ i, 0 ≤ x i) → x ≠ 0 → ∃ k : Fin n, 0 < x k ∧ 0 ≤ T.vecContract x k

theorem isSemipositive_def {m n : ℕ} (T : CubicTensor m n ℝ) :
    IsSemipositive T =
      (∀ x : Fin n → ℝ, (∀ i, 0 ≤ x i) → x ≠ 0 →
        ∃ k : Fin n, 0 < x k ∧ 0 ≤ T.vecContract x k) := rfl

@[simp] theorem isSemipositive_iff {m n : ℕ} (T : CubicTensor m n ℝ) :
    IsSemipositive T ↔
      ∀ x : Fin n → ℝ, (∀ i, 0 ≤ x i) → x ≠ 0 →
        ∃ k : Fin n, 0 < x k ∧ 0 ≤ T.vecContract x k := Iff.rfl

/-- An `m`th-order `n`-dimensional tensor `T` is **strictly semi-positive** (Song–Qi [30],
Theorem 1.4) if for every `x ∈ ℝⁿ₊ \ {0}`, there exists `k ∈ {1, …, n}` such that `x k > 0` and
`(T x^{m-1})_k > 0`. -/
def IsStrictlySemipositive {m n : ℕ} (T : CubicTensor m n ℝ) : Prop :=
  ∀ x : Fin n → ℝ, (∀ i, 0 ≤ x i) → x ≠ 0 → ∃ k : Fin n, 0 < x k ∧ 0 < T.vecContract x k

theorem isStrictlySemipositive_def {m n : ℕ} (T : CubicTensor m n ℝ) :
    IsStrictlySemipositive T =
      (∀ x : Fin n → ℝ, (∀ i, 0 ≤ x i) → x ≠ 0 →
        ∃ k : Fin n, 0 < x k ∧ 0 < T.vecContract x k) := rfl

@[simp] theorem isStrictlySemipositive_iff {m n : ℕ} (T : CubicTensor m n ℝ) :
    IsStrictlySemipositive T ↔
      ∀ x : Fin n → ℝ, (∀ i, 0 ≤ x i) → x ≠ 0 →
        ∃ k : Fin n, 0 < x k ∧ 0 < T.vecContract x k := Iff.rfl

private lemma exists_pos_coord_of_nonneg_ne_zero {n : ℕ} {x : Fin n → ℝ}
    (hx0 : ∀ i, 0 ≤ x i) (hx : x ≠ 0) : ∃ k : Fin n, 0 < x k := by
  by_contra hall
  push Not at hall
  exact hx (funext fun i ↦ le_antisymm (hall i) (hx0 i))

private lemma hasDerivAt_update_sq {n : ℕ} (x : Fin n → ℝ) (k : Fin n) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Function.update x k (s ^ 2)) (Pi.single k (2 * t)) t := by
  rw [hasDerivAt_pi]
  intro i
  by_cases hik : i = k
  · subst hik
    simp only [Function.update_self, Pi.single_eq_same]
    simpa using (hasDerivAt_pow 2 t)
  · simp only [Function.update_of_ne hik, Pi.single_eq_of_ne hik]
    exact hasDerivAt_const t (x i)

private lemma vecContract_eq_at_min_lpNonnegSphere {m n : ℕ} (hm : 1 ≤ m)
    {T : CubicTensor m n ℝ} (hT : T.IsSymmetric) {x : Fin n → ℝ}
    (hx : x ∈ lpNonnegSphere m n) (hmin : IsMinOn T.homogForm (lpNonnegSphere m n) x)
    {k : Fin n} (hxk : 0 < x k) :
    T.vecContract x k = T.homogForm x * x k ^ (m - 1) := by
  have hm0 : 0 < m := by omega
  rcases (mem_lpNonnegSphere.mp hx) with ⟨hx0, hsum1⟩
  set lam : ℝ := T.homogForm x
  have hbound : ∀ w : Fin n → ℝ, (∀ i, 0 ≤ w i) → lam * ∑ i : Fin n, w i ^ m ≤ T.homogForm w := by
    intro w hw0
    by_cases hw : w = 0
    · subst hw
      rw [homogForm_zero hm0 T]
      simp [zero_pow hm0.ne']
    · obtain ⟨r, hr0, hrpow, hrw⟩ := exists_pos_smul_mem_lpNonnegSphere hm0 hw0 hw
      have hle : lam ≤ T.homogForm (r • w) := hmin hrw
      rw [homogForm_smul] at hle
      have hrm : 0 < r ^ m := pow_pos hr0 m
      have h1 : lam * (r ^ m * ∑ i : Fin n, w i ^ m) ≤ r ^ m * T.homogForm w := by
        rwa [hrpow, mul_one]
      exact le_of_mul_le_mul_left (by linarith) hrm
  let γ : ℝ → (Fin n → ℝ) := fun s ↦ Function.update x k (s ^ 2)
  let φ : ℝ → ℝ := fun s ↦ T.homogForm (γ s) - lam * ∑ i : Fin n, (γ s i) ^ m
  let t₀ : ℝ := Real.sqrt (x k)
  have ht₀_pos : 0 < t₀ := Real.sqrt_pos.mpr hxk
  have hγt₀ : γ t₀ = x := by
    ext i
    by_cases hik : i = k
    · subst hik; simp [γ, t₀, Real.sq_sqrt hxk.le]
    · simp [γ, hik]
  have hφ_nonneg : ∀ s : ℝ, 0 ≤ φ s := fun s ↦ by
    refine sub_nonneg.mpr (hbound (γ s) fun i ↦ ?_)
    by_cases hik : i = k
    · subst hik; simp [γ, sq_nonneg]
    · simp [γ, hik, hx0 i]
  have hφt₀ : φ t₀ = 0 := by
    dsimp [φ]
    rw [hγt₀, hsum1, mul_one, sub_self]
  have hloc : IsLocalMin φ t₀ := Filter.Eventually.of_forall fun s ↦ by
    rw [hφt₀]; exact hφ_nonneg s
  have hderiv1 : HasDerivAt (fun s ↦ T.homogForm (γ s))
      ((m : ℝ) * T.vecContract x k * (2 * t₀)) t₀ := by
    have hf1 :=
      (hT.hasFDerivAt_homogForm hm (γ t₀)).comp_hasDerivAt t₀ (hasDerivAt_update_sq x k t₀)
    rw [hγt₀] at hf1
    refine hf1.congr_deriv ?_
    rw [homogFormFDeriv_apply, dotProduct_single, mul_assoc]
  have hderiv2 : HasDerivAt (fun s ↦ lam * ∑ i : Fin n, (γ s i) ^ m)
      (lam * ((m : ℝ) * x k ^ (m - 1) * (2 * t₀))) t₀ := by
    have hsum_eq : ∀ s : ℝ, (∑ i : Fin n, (γ s i) ^ m) =
        (s ^ 2) ^ m + ∑ i ∈ Finset.univ.erase k, x i ^ m := by
      intro s
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
      simp only [γ, Function.update_self, add_right_inj]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
    simp_rw [hsum_eq]
    have hpow : HasDerivAt (fun s : ℝ ↦ (s ^ 2) ^ m)
        ((m : ℝ) * (t₀ ^ 2) ^ (m - 1) * (2 * t₀)) t₀ := by
      have h1 : HasDerivAt (fun u : ℝ ↦ u ^ m) ((m : ℝ) * (t₀ ^ 2) ^ (m - 1)) (t₀ ^ 2) :=
        hasDerivAt_pow m (t₀ ^ 2)
      have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t₀) t₀ := by
        convert hasDerivAt_pow 2 t₀ using 1
        ring
      exact HasDerivAt.comp t₀ h1 h2
    have htot := (hpow.add_const (∑ i ∈ Finset.univ.erase k, x i ^ m)).const_mul lam
    rwa [Real.sq_sqrt hxk.le] at htot
  have hzero : (m : ℝ) * T.vecContract x k * (2 * t₀) -
      lam * ((m : ℝ) * x k ^ (m - 1) * (2 * t₀)) = 0 :=
    hloc.hasDerivAt_eq_zero (hderiv1.sub hderiv2)
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm0.ne'
  have ht_ne : 2 * t₀ ≠ 0 := mul_ne_zero two_ne_zero ht₀_pos.ne'
  have hfactor : ((m : ℝ) * (2 * t₀)) * (T.vecContract x k - lam * x k ^ (m - 1)) = 0 := by
    linarith
  rcases mul_eq_zero.mp hfactor with h1 | h2
  · exact absurd h1 (mul_ne_zero hm_ne ht_ne)
  · linarith

/-- **Theorem 1.4 (Song–Qi [30], `\label{thm:14}`, copositive case)**:
A symmetric tensor `T` of positive order `1 ≤ m` is copositive if and only if `T` is semi-positive.
-/
theorem IsSymmetric.isCopositive_iff_isSemipositive {m n : ℕ} (hm : 1 ≤ m)
    {T : CubicTensor m n ℝ} (hT : T.IsSymmetric) :
    T.IsCopositive ↔ IsSemipositive T := by
  have hm0 : 0 < m := by omega
  constructor
  · intro hcop x hx0 hx
    obtain ⟨k₀, hk₀⟩ := exists_pos_coord_of_nonneg_ne_zero hx0 hx
    by_contra hall
    push Not at hall
    have hsum_neg : T.homogForm x < 0 := by
      rw [← dotProduct_vecContract hm0 T x]
      change ∑ i : Fin n, x i * T.vecContract x i < 0
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₀)]
      have hk₀_neg : x k₀ * T.vecContract x k₀ < 0 :=
        mul_neg_of_pos_of_neg hk₀ (hall k₀ hk₀)
      have hrest_nonpos : ∑ i ∈ Finset.univ.erase k₀, x i * T.vecContract x i ≤ 0 := by
        refine Finset.sum_nonpos fun i _ ↦ ?_
        rcases eq_or_lt_of_le (hx0 i) with h0 | hpos
        · rw [← h0, zero_mul]
        · exact (mul_neg_of_pos_of_neg hpos (hall i hpos)).le
      linarith
    exact lt_irrefl 0 ((hcop x hx0).trans_lt hsum_neg)
  · intro hsemi
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · intro x _
      rw [show x = 0 from funext fun i ↦ Fin.elim0 i, homogForm_zero hm0 T]
    · rw [isCopositive_iff_forall_lpNonnegSphere_nonneg hm0 T]
      obtain ⟨x, hx, hmin⟩ := exists_isMinOn_lpNonnegSphere hm0 hn T
      rcases mem_lpNonnegSphere.mp hx with ⟨hx0, _⟩
      have hx_ne : x ≠ 0 := ne_zero_of_mem_lpNonnegSphere hm0 hx
      obtain ⟨k, hxk, hvk⟩ := hsemi x hx0 hx_ne
      have heq := vecContract_eq_at_min_lpNonnegSphere hm hT hx hmin hxk
      rw [heq] at hvk
      have hlam : 0 ≤ T.homogForm x := nonneg_of_mul_nonneg_left hvk (pow_pos hxk (m - 1))
      exact fun y hy ↦ hlam.trans (hmin hy)

/-- **Theorem 1.4 (Song–Qi [30], `\label{thm:14}`, strictly copositive case)**:
A symmetric tensor `T` of positive order `1 ≤ m` is strictly copositive if and only if `T` is
strictly semi-positive. -/
theorem IsSymmetric.isStrictlyCopositive_iff_isStrictlySemipositive {m n : ℕ} (hm : 1 ≤ m)
    {T : CubicTensor m n ℝ} (hT : T.IsSymmetric) :
    T.IsStrictlyCopositive ↔ IsStrictlySemipositive T := by
  have hm0 : 0 < m := by omega
  constructor
  · intro hscop x hx0 hx
    by_contra hall
    push Not at hall
    have hsum_nonpos : T.homogForm x ≤ 0 := by
      rw [← dotProduct_vecContract hm0 T x]
      change ∑ i : Fin n, x i * T.vecContract x i ≤ 0
      refine Finset.sum_nonpos fun i _ ↦ ?_
      rcases eq_or_lt_of_le (hx0 i) with h0 | hpos
      · rw [← h0, zero_mul]
      · exact mul_nonpos_of_nonneg_of_nonpos hpos.le (hall i hpos)
    exact lt_irrefl 0 ((hscop x hx0 hx).trans_le hsum_nonpos)
  · intro hssemi
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · intro x _ hx
      exact absurd (funext fun i ↦ Fin.elim0 i) hx
    · rw [isStrictlyCopositive_iff_forall_lpNonnegSphere_pos hm0 T]
      obtain ⟨x, hx, hmin⟩ := exists_isMinOn_lpNonnegSphere hm0 hn T
      rcases mem_lpNonnegSphere.mp hx with ⟨hx0, _⟩
      have hx_ne : x ≠ 0 := ne_zero_of_mem_lpNonnegSphere hm0 hx
      obtain ⟨k, hxk, hvk⟩ := hssemi x hx0 hx_ne
      have heq := vecContract_eq_at_min_lpNonnegSphere hm hT hx hmin hxk
      rw [heq] at hvk
      have hlam : 0 < T.homogForm x := pos_of_mul_pos_left hvk (pow_nonneg hxk.le (m - 1))
      exact fun y hy ↦ hlam.trans_le (hmin hy)

/-! ### Entrywise Ordering and Monotonicity (`main.tex:345-348`) -/

/-- Entrywise comparison `T' ≤ T` (`\forall idx, T' idx ≤ T idx`, `main.tex:346`). -/
def EntrywiseLE {m n : ℕ} (T' T : CubicTensor m n ℝ) : Prop :=
  ∀ idx : Fin m → Fin n, T' idx ≤ T idx

/-- If `T' ≤ T` entrywise, then `T'.homogForm x ≤ T.homogForm x` for all `x ∈ ℝⁿ₊`
(`main.tex:347-348`). -/
theorem homogForm_le_of_entrywiseLE {m n : ℕ} {T' T : CubicTensor m n ℝ}
    (hle : EntrywiseLE T' T) {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) :
    T'.homogForm x ≤ T.homogForm x := by
  simp only [homogForm_def]
  refine Finset.sum_le_sum fun idx _ ↦ ?_
  exact mul_le_mul_of_nonneg_right (hle idx) (Finset.prod_nonneg fun k _ ↦ hx (idx k))

/-- If `T' ≤ T` entrywise, then `(T' x^{m-1})_k ≤ (T x^{m-1})_k` for all `x ∈ ℝⁿ₊`. -/
theorem vecContract_le_of_entrywiseLE {m n : ℕ} {T' T : CubicTensor m n ℝ}
    (hle : EntrywiseLE T' T) {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) (k : Fin n) :
    T'.vecContract x k ≤ T.vecContract x k := by
  simp only [vecContract_apply]
  split_ifs with hm
  · refine Finset.sum_le_sum fun idx _ ↦ ?_
    split_ifs
    · exact mul_le_mul_of_nonneg_right (hle idx) (Finset.prod_nonneg fun j _ ↦ hx (idx j))
    · exact le_rfl
  · exact le_rfl

/-- If `T' ≤ T` entrywise and `T'` is copositive, then `T` is copositive (`main.tex:348`). -/
theorem isCopositive_of_entrywiseLE {m n : ℕ} {T' T : CubicTensor m n ℝ}
    (hle : EntrywiseLE T' T) (hT' : T'.IsCopositive) : T.IsCopositive :=
  fun x hx ↦ (hT' x hx).trans (homogForm_le_of_entrywiseLE hle hx)

/-- If `T' ≤ T` entrywise and `T'` is strictly copositive, then `T` is strictly copositive
(`main.tex:348`). -/
theorem isStrictlyCopositive_of_entrywiseLE {m n : ℕ} {T' T : CubicTensor m n ℝ}
    (hle : EntrywiseLE T' T) (hT' : T'.IsStrictlyCopositive) : T.IsStrictlyCopositive :=
  fun x hx hne ↦ (hT' x hx hne).trans_le (homogForm_le_of_entrywiseLE hle hx)

/-! ### Canonical Expansions for Symmetric Tensors in Orders 3 and 4, Dimensions 2 and 3 -/

private def tripleIdxEquiv (n : ℕ) : (Fin 3 → Fin n) ≃ Fin n × Fin n × Fin n where
  toFun idx := (idx 0, idx 1, idx 2)
  invFun p := ![p.1, p.2.1, p.2.2]
  left_inv idx := funext fun k ↦ by fin_cases k <;> rfl
  right_inv _ := rfl

private def quadIdxEquiv (n : ℕ) : (Fin 4 → Fin n) ≃ Fin n × Fin n × Fin n × Fin n where
  toFun idx := (idx 0, idx 1, idx 2, idx 3)
  invFun p := ![p.1, p.2.1, p.2.2.1, p.2.2.2]
  left_inv idx := funext fun k ↦ by fin_cases k <;> rfl
  right_inv _ := rfl

private lemma sum_fin3_eq {n : ℕ} (F : (Fin 3 → Fin n) → ℝ) :
    ∑ idx : Fin 3 → Fin n, F idx = ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, F ![i, j, k] := by
  rw [← Equiv.sum_comp (tripleIdxEquiv n).symm]
  simp_rw [Fintype.sum_prod_type]
  rfl

private lemma sum_fin4_eq {n : ℕ} (F : (Fin 4 → Fin n) → ℝ) :
    ∑ idx : Fin 4 → Fin n, F idx =
      ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, F ![i, j, k, l] := by
  rw [← Equiv.sum_comp (quadIdxEquiv n).symm]
  simp_rw [Fintype.sum_prod_type]
  rfl

private lemma symm3_swap01 {n : ℕ} {T : CubicTensor 3 n ℝ} (hT : T.IsSymmetric) (a b c : Fin n) :
    T ![b, a, c] = T ![a, b, c] := by
  have h : (![b, a, c] : Fin 3 → Fin n) = ![a, b, c] ∘ Equiv.swap 0 1 := by
    funext k; fin_cases k <;> rfl
  rw [h, hT]

private lemma symm3_swap12 {n : ℕ} {T : CubicTensor 3 n ℝ} (hT : T.IsSymmetric) (a b c : Fin n) :
    T ![a, c, b] = T ![a, b, c] := by
  have h : (![a, c, b] : Fin 3 → Fin n) = ![a, b, c] ∘ Equiv.swap 1 2 := by
    funext k; fin_cases k <;> rfl
  rw [h, hT]

private lemma symm4_swap01 {n : ℕ} {T : CubicTensor 4 n ℝ} (hT : T.IsSymmetric) (a b c d : Fin n) :
    T ![b, a, c, d] = T ![a, b, c, d] := by
  have h : (![b, a, c, d] : Fin 4 → Fin n) = ![a, b, c, d] ∘ Equiv.swap 0 1 := by
    funext k; fin_cases k <;> rfl
  rw [h, hT]

private lemma symm4_swap12 {n : ℕ} {T : CubicTensor 4 n ℝ} (hT : T.IsSymmetric) (a b c d : Fin n) :
    T ![a, c, b, d] = T ![a, b, c, d] := by
  have h : (![a, c, b, d] : Fin 4 → Fin n) = ![a, b, c, d] ∘ Equiv.swap 1 2 := by
    funext k; fin_cases k <;> rfl
  rw [h, hT]

private lemma symm4_swap23 {n : ℕ} {T : CubicTensor 4 n ℝ} (hT : T.IsSymmetric) (a b c d : Fin n) :
    T ![a, b, d, c] = T ![a, b, c, d] := by
  have h : (![a, b, d, c] : Fin 4 → Fin n) = ![a, b, c, d] ∘ Equiv.swap 2 3 := by
    funext k; fin_cases k <;> rfl
  rw [h, hT]

private lemma prod_fin3_vec {n : ℕ} (x : Fin n → ℝ) (i j k : Fin n) :
    (∏ r : Fin 3, x (![i, j, k] r)) = x i * x j * x k := by
  rw [Fin.prod_univ_three]
  rfl

private lemma prod_fin4_vec {n : ℕ} (x : Fin n → ℝ) (i j k l : Fin n) :
    (∏ r : Fin 4, x (![i, j, k, l] r)) = x i * x j * x k * x l := by
  rw [Fin.prod_univ_four]
  rfl

/-- Explicit homogeneous polynomial expansion for a 3rd-order 2-dimensional symmetric tensor
(`main.tex:194`). -/
theorem IsSymmetric.homogForm_three_two {T : CubicTensor 3 2 ℝ} (hT : T.IsSymmetric)
    (x : Fin 2 → ℝ) :
    T.homogForm x =
      T ![0, 0, 0] * x 0 ^ 3 + 3 * T ![0, 0, 1] * x 0 ^ 2 * x 1 +
      3 * T ![0, 1, 1] * x 0 * x 1 ^ 2 + T ![1, 1, 1] * x 1 ^ 3 := by
  rw [homogForm_def, sum_fin3_eq]
  have s01 (c : Fin 2) : T ![1, 0, c] = T ![0, 1, c] := symm3_swap01 hT 0 1 c
  have s12 (a : Fin 2) : T ![a, 1, 0] = T ![a, 0, 1] := symm3_swap12 hT a 0 1
  simp only [prod_fin3_vec, Fin.sum_univ_two, s01, s12]
  ring

/-- Constructor for a 3rd-order 2-dimensional symmetric tensor from its 4 distinct entries
`(t₁₁₁, t₁₁₂, t₁₂₂, t₂₂₂)`. -/
def mkSymm3D2 (t111 t112 t122 t222 : ℝ) : CubicTensor 3 2 ℝ :=
  fun idx ↦
    match countModeIdx idx 0 with
    | 3 => t111
    | 2 => t112
    | 1 => t122
    | _ => t222

theorem isSymmetric_mkSymm3D2 (t111 t112 t122 t222 : ℝ) :
    (mkSymm3D2 t111 t112 t122 t222).IsSymmetric := by
  intro π idx
  simp [mkSymm3D2, countModeIdx_comp_perm]

/-- Explicit homogeneous polynomial expansion for a 4th-order 2-dimensional symmetric tensor
(`main.tex:232, 281`). -/
theorem IsSymmetric.homogForm_four_two {T : CubicTensor 4 2 ℝ} (hT : T.IsSymmetric)
    (x : Fin 2 → ℝ) :
    T.homogForm x =
      T ![0, 0, 0, 0] * x 0 ^ 4 + 4 * T ![0, 0, 0, 1] * x 0 ^ 3 * x 1 +
      6 * T ![0, 0, 1, 1] * x 0 ^ 2 * x 1 ^ 2 + 4 * T ![0, 1, 1, 1] * x 0 * x 1 ^ 3 +
      T ![1, 1, 1, 1] * x 1 ^ 4 := by
  rw [homogForm_def, sum_fin4_eq]
  have s01 (c d : Fin 2) : T ![1, 0, c, d] = T ![0, 1, c, d] := symm4_swap01 hT 0 1 c d
  have s12 (a d : Fin 2) : T ![a, 1, 0, d] = T ![a, 0, 1, d] := symm4_swap12 hT a 0 1 d
  have s23 (a b : Fin 2) : T ![a, b, 1, 0] = T ![a, b, 0, 1] := symm4_swap23 hT a b 0 1
  simp only [prod_fin4_vec, Fin.sum_univ_two, s01, s12, s23]
  ring

/-- Constructor for a 4th-order 2-dimensional symmetric tensor from its 5 distinct entries
`(t₁₁₁₁, t₁₁₁₂, t₁₁₂₂, t₁₂₂₂, t₂₂₂₂)` (`main.tex:236-237`). -/
def mkSymm4D2 (t1111 t1112 t1122 t1222 t2222 : ℝ) : CubicTensor 4 2 ℝ :=
  fun idx ↦
    match countModeIdx idx 0 with
    | 4 => t1111
    | 3 => t1112
    | 2 => t1122
    | 1 => t1222
    | _ => t2222

theorem isSymmetric_mkSymm4D2 (t1111 t1112 t1122 t1222 t2222 : ℝ) :
    (mkSymm4D2 t1111 t1112 t1122 t1222 t2222).IsSymmetric := by
  intro π idx
  simp [mkSymm4D2, countModeIdx_comp_perm]

private lemma symm4_s01_10 {T : CubicTensor 4 3 ℝ} (hT : T.IsSymmetric) (c d : Fin 3) :
    T ![1, 0, c, d] = T ![0, 1, c, d] := symm4_swap01 hT 0 1 c d

private lemma symm4_s01_20 {T : CubicTensor 4 3 ℝ} (hT : T.IsSymmetric) (c d : Fin 3) :
    T ![2, 0, c, d] = T ![0, 2, c, d] := symm4_swap01 hT 0 2 c d

private lemma symm4_s01_21 {T : CubicTensor 4 3 ℝ} (hT : T.IsSymmetric) (c d : Fin 3) :
    T ![2, 1, c, d] = T ![1, 2, c, d] := symm4_swap01 hT 1 2 c d

private lemma symm4_s12_10 {T : CubicTensor 4 3 ℝ} (hT : T.IsSymmetric) (a d : Fin 3) :
    T ![a, 1, 0, d] = T ![a, 0, 1, d] := symm4_swap12 hT a 0 1 d

private lemma symm4_s12_20 {T : CubicTensor 4 3 ℝ} (hT : T.IsSymmetric) (a d : Fin 3) :
    T ![a, 2, 0, d] = T ![a, 0, 2, d] := symm4_swap12 hT a 0 2 d

private lemma symm4_s12_21 {T : CubicTensor 4 3 ℝ} (hT : T.IsSymmetric) (a d : Fin 3) :
    T ![a, 2, 1, d] = T ![a, 1, 2, d] := symm4_swap12 hT a 1 2 d

private lemma symm4_s23_10 {T : CubicTensor 4 3 ℝ} (hT : T.IsSymmetric) (a b : Fin 3) :
    T ![a, b, 1, 0] = T ![a, b, 0, 1] := symm4_swap23 hT a b 0 1

private lemma symm4_s23_20 {T : CubicTensor 4 3 ℝ} (hT : T.IsSymmetric) (a b : Fin 3) :
    T ![a, b, 2, 0] = T ![a, b, 0, 2] := symm4_swap23 hT a b 0 2

private lemma symm4_s23_21 {T : CubicTensor 4 3 ℝ} (hT : T.IsSymmetric) (a b : Fin 3) :
    T ![a, b, 2, 1] = T ![a, b, 1, 2] := symm4_swap23 hT a b 1 2

/-- Explicit homogeneous polynomial expansion for a 4th-order 3-dimensional symmetric tensor
(`main.tex:368-369, 557-558`). -/
theorem IsSymmetric.homogForm_four_three {T : CubicTensor 4 3 ℝ} (hT : T.IsSymmetric)
    (x : Fin 3 → ℝ) :
    T.homogForm x =
      T ![0, 0, 0, 0] * x 0 ^ 4 + T ![1, 1, 1, 1] * x 1 ^ 4 + T ![2, 2, 2, 2] * x 2 ^ 4 +
      6 * T ![0, 0, 1, 1] * x 0 ^ 2 * x 1 ^ 2 +
      6 * T ![0, 0, 2, 2] * x 0 ^ 2 * x 2 ^ 2 +
      6 * T ![1, 1, 2, 2] * x 1 ^ 2 * x 2 ^ 2 +
      4 * T ![0, 0, 0, 1] * x 0 ^ 3 * x 1 +
      4 * T ![0, 0, 0, 2] * x 0 ^ 3 * x 2 +
      4 * T ![0, 1, 1, 1] * x 0 * x 1 ^ 3 +
      4 * T ![0, 2, 2, 2] * x 0 * x 2 ^ 3 +
      4 * T ![1, 1, 1, 2] * x 1 ^ 3 * x 2 +
      4 * T ![1, 2, 2, 2] * x 1 * x 2 ^ 3 +
      12 * T ![0, 0, 1, 2] * x 0 ^ 2 * x 1 * x 2 +
      12 * T ![0, 1, 1, 2] * x 0 * x 1 ^ 2 * x 2 +
      12 * T ![0, 1, 2, 2] * x 0 * x 1 * x 2 ^ 2 := by
  rw [homogForm_def, sum_fin4_eq]
  simp only [prod_fin4_vec, Fin.sum_univ_three,
    symm4_s01_10 hT, symm4_s01_20 hT, symm4_s01_21 hT,
    symm4_s12_10 hT, symm4_s12_20 hT, symm4_s12_21 hT,
    symm4_s23_10 hT, symm4_s23_20 hT, symm4_s23_21 hT]
  ring

private lemma prod_erase_zero_fin4 {n : ℕ} (x : Fin n → ℝ) (i j k l : Fin n) :
    ∏ r ∈ Finset.univ.erase (0 : Fin 4), x (![i, j, k, l] r) = x j * x k * x l := by
  rw [show (Finset.univ.erase (0 : Fin 4)) = {1, 2, 3} by decide]
  simp [mul_assoc]

private lemma vecContract_four_eq_sum {n : ℕ} (T : CubicTensor 4 n ℝ) (x : Fin n → ℝ) (i₀ : Fin n) :
    T.vecContract x i₀ =
      ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, T ![i₀, j, k, l] * (x j * x k * x l) := by
  rw [vecContract_apply_of_pos (by decide), sum_fin4_eq]
  simp only [Fin.zero_eta, Matrix.cons_val_zero, prod_erase_zero_fin4]
  rw [Finset.sum_eq_single i₀]
  · simp
  · intro i _ hne
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ i₀) h

/-- Explicit first component `(T x^3)_1` of `vecContract` for a 4th-order 3-dimensional symmetric
tensor (`main.tex:322`). -/
theorem IsSymmetric.vecContract_four_three_zero {T : CubicTensor 4 3 ℝ} (hT : T.IsSymmetric)
    (x : Fin 3 → ℝ) :
    T.vecContract x 0 =
      T ![0, 0, 0, 0] * x 0 ^ 3 + T ![0, 1, 1, 1] * x 1 ^ 3 + T ![0, 2, 2, 2] * x 2 ^ 3 +
      3 * T ![0, 0, 1, 1] * x 0 * x 1 ^ 2 + 3 * T ![0, 0, 2, 2] * x 0 * x 2 ^ 2 +
      3 * T ![0, 0, 0, 1] * x 0 ^ 2 * x 1 + 3 * T ![0, 0, 0, 2] * x 0 ^ 2 * x 2 +
      3 * T ![0, 1, 1, 2] * x 1 ^ 2 * x 2 + 3 * T ![0, 1, 2, 2] * x 1 * x 2 ^ 2 +
      6 * T ![0, 0, 1, 2] * x 0 * x 1 * x 2 := by
  rw [vecContract_four_eq_sum]
  simp only [Fin.sum_univ_three,
    symm4_s12_10 hT, symm4_s12_20 hT, symm4_s12_21 hT,
    symm4_s23_10 hT, symm4_s23_20 hT, symm4_s23_21 hT]
  ring

/-- Explicit second component `(T x^3)_2` of `vecContract` for a 4th-order 3-dimensional symmetric
tensor (`main.tex:328`). -/
theorem IsSymmetric.vecContract_four_three_one {T : CubicTensor 4 3 ℝ} (hT : T.IsSymmetric)
    (x : Fin 3 → ℝ) :
    T.vecContract x 1 =
      T ![0, 0, 0, 1] * x 0 ^ 3 + T ![1, 1, 1, 1] * x 1 ^ 3 + T ![1, 2, 2, 2] * x 2 ^ 3 +
      3 * T ![0, 0, 1, 1] * x 0 ^ 2 * x 1 + 3 * T ![1, 1, 2, 2] * x 1 * x 2 ^ 2 +
      3 * T ![0, 1, 1, 1] * x 0 * x 1 ^ 2 + 3 * T ![1, 1, 1, 2] * x 1 ^ 2 * x 2 +
      3 * T ![0, 0, 1, 2] * x 0 ^ 2 * x 2 + 3 * T ![0, 1, 2, 2] * x 0 * x 2 ^ 2 +
      6 * T ![0, 1, 1, 2] * x 0 * x 1 * x 2 := by
  rw [vecContract_four_eq_sum]
  simp only [Fin.sum_univ_three, symm4_s01_10 hT,
    symm4_s12_10 hT, symm4_s12_20 hT, symm4_s12_21 hT,
    symm4_s23_10 hT, symm4_s23_20 hT, symm4_s23_21 hT]
  ring

/-- Explicit third component `(T x^3)_3` of `vecContract` for a 4th-order 3-dimensional symmetric
tensor (`main.tex:333`). -/
theorem IsSymmetric.vecContract_four_three_two {T : CubicTensor 4 3 ℝ} (hT : T.IsSymmetric)
    (x : Fin 3 → ℝ) :
    T.vecContract x 2 =
      T ![0, 0, 0, 2] * x 0 ^ 3 + T ![1, 1, 1, 2] * x 1 ^ 3 + T ![2, 2, 2, 2] * x 2 ^ 3 +
      3 * T ![0, 0, 2, 2] * x 0 ^ 2 * x 2 + 3 * T ![1, 1, 2, 2] * x 1 ^ 2 * x 2 +
      3 * T ![0, 2, 2, 2] * x 0 * x 2 ^ 2 + 3 * T ![1, 2, 2, 2] * x 1 * x 2 ^ 2 +
      3 * T ![0, 0, 1, 2] * x 0 ^ 2 * x 1 + 3 * T ![0, 1, 1, 2] * x 0 * x 1 ^ 2 +
      6 * T ![0, 1, 2, 2] * x 0 * x 1 * x 2 := by
  rw [vecContract_four_eq_sum]
  simp only [Fin.sum_univ_three,
    symm4_s01_10 hT, symm4_s01_20 hT, symm4_s01_21 hT,
    symm4_s12_10 hT, symm4_s12_20 hT, symm4_s12_21 hT,
    symm4_s23_10 hT, symm4_s23_20 hT, symm4_s23_21 hT]
  ring

/-- Constructor for a 4th-order 3-dimensional symmetric tensor from its 15 distinct canonical
entries (`main.tex:368-369, 552-555`). -/
def mkSymm4D3 (t1111 t2222 t3333 t1122 t1133 t2233
    t1112 t1113 t1222 t1333 t2223 t2333 t1123 t1223 t1233 : ℝ) : CubicTensor 4 3 ℝ :=
  fun idx ↦
    match countModeIdx idx 0, countModeIdx idx 1 with
    | 4, _ => t1111
    | 3, 1 => t1112
    | 3, _ => t1113
    | 2, 2 => t1122
    | 2, 1 => t1123
    | 2, _ => t1133
    | 1, 3 => t1222
    | 1, 2 => t1223
    | 1, 1 => t1233
    | 1, _ => t1333
    | 0, 4 => t2222
    | 0, 3 => t2223
    | 0, 2 => t2233
    | 0, 1 => t2333
    | _, _ => t3333

theorem isSymmetric_mkSymm4D3 (t1111 t2222 t3333 t1122 t1133 t2233
    t1112 t1113 t1222 t1333 t2223 t2333 t1123 t1223 t1233 : ℝ) :
    (mkSymm4D3 t1111 t2222 t3333 t1122 t1133 t2233
      t1112 t1113 t1222 t1333 t2223 t2333 t1123 t1223 t1233).IsSymmetric := by
  intro π idx
  simp [mkSymm4D3, countModeIdx_comp_perm]

end Papers.arxiv_2312_01683
