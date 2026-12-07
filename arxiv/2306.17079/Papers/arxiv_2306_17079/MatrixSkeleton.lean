module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Pasini, "Embeddings and hyperplanes
   of the Lie incidence geometry $A_{n,\{1,n\}}(\mathbb{F})$", arXiv:2306.17079 (v2),
   https://arxiv.org/abs/2306.17079. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Diagonal
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2306_17079.SemiPolynomials

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Matrix Skeletons and the Two-Dimensional Rigidity Case ($n = 2$)

This file formalizes Subsection 4.2 (`\label{sec riciclo}`, case $n = 2$) of Antonio Pasini,
*Embeddings and hyperplanes of the Lie incidence geometry $A_{n,\{1,n\}}(\mathbb{F})$*
(`arXiv:2306.17079v2`), under standard Lean axioms, without duplicating `MatrixCore`
declarations (`fun i ↦ σ (x i)` matches `MatrixCore.vecMap σ.toRingHom x` definitionally).

## Main declarations

* `Papers.arxiv_2306_17079.MatrixSkeleton`: skeleton decomposition $M = R \Delta_M + D_M$,
  $N = R \Delta_N + D_N$ for `3 × 3` matrices satisfying twisted span equivalence.
* `Papers.arxiv_2306_17079.exists_matrixSkeleton`: existence of a skeleton for any pair `(M, N)`
  satisfying the span condition.
* `Papers.arxiv_2306_17079.ColProp`: column proportionality predicate $\mathbf{u} \equiv
  \mathbf{v}$.
* `Papers.arxiv_2306_17079.rank_eq_one_of_skeleton_zero`: rank-one conclusion when `R = 0`.
* `Papers.arxiv_2306_17079.rank_eq_one_of_two_cols_zero`: rank-one conclusion when two columns
  of `R` vanish.

## Source correspondence

* Subsection 4.2, eqs. (9)–(13), skeleton decomposition, and the `R = 0` and
  two-null-column subcases: `det_cols_eq_zero_of_span_eq`,
  `mulVec_mem_span_singleton_iff_of_span_eq`, `off_diag_mul_eq_of_det_cols_eq_zero`,
  `MatrixSkeleton`, `exists_matrixSkeleton`, `rank_eq_one_of_skeleton_zero`,
  `rank_eq_one_of_two_cols_zero`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2306_17079

open Matrix Submodule

section SpanVanishing

variable {n : ℕ} {F : Type*} [Field F]

private lemma fun_map_single_one {m : ℕ} (α : F ≃+* F) (k : Fin (m + 1)) :
    (fun i ↦ α ((Pi.single k (1 : F) : Fin (m + 1) → F) i)) = Pi.single k 1 := by
  ext i; by_cases h : i = k <;> simp [h]

private lemma eq_zero_of_forall_mulVec_mem_span_singleton (hn : 1 ≤ n) {σ : F ≃+* F}
    (hσ : σ ≠ RingEquiv.refl F) (N : Matrix (Fin (n + 1)) (Fin (n + 1)) F)
    (hmem : ∀ x : Fin (n + 1) → F, N.mulVec (fun i ↦ σ (x i)) ∈ F ∙ x) :
    N = 0 := by
  have hdiag : ∀ i j : Fin (n + 1), i ≠ j → N j i = 0 := by
    intro i j hij
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hmem (Pi.single i 1))
    have h1 : N.mulVec (fun k ↦ σ ((Pi.single i (1 : F) : Fin (n + 1) → F) k)) j = N j i := by
      rw [fun_map_single_one]
      simp
    rw [← hc, show (c • Pi.single i (1 : F)) j = 0 by simp [hij.symm]] at h1
    exact h1.symm
  obtain ⟨t₀, ht₀⟩ : ∃ t₀ : F, σ t₀ ≠ t₀ := by by_contra! hall; exact hσ (RingEquiv.ext hall)
  have hdiag_zero : ∀ i : Fin (n + 1), N i i = 0 := by
    intro i
    let j : Fin (n + 1) := if i = 0 then ⟨1, Nat.succ_lt_succ hn⟩ else 0
    have hij : i ≠ j := by by_cases hi0 : i = 0 <;> simp [j, hi0, Fin.ext_iff]
    let x : Fin (n + 1) → F := Pi.single i 1 + t₀ • Pi.single j 1
    have hσx : (fun k ↦ σ (x k)) = Pi.single i 1 + σ t₀ • Pi.single j 1 := by
      ext k; simp [x, Pi.single_apply, apply_ite σ]
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hmem x)
    have hci : c = N i i := by
      have hi := congr_fun hc i
      have hNx : N.mulVec (fun k ↦ σ (x k)) i = N i i := by
        rw [hσx]
        simp [Matrix.mulVec_add, Matrix.mulVec_smul, hdiag j i hij.symm]
      rw [show (c • x) i = c by simp [x, hij], hNx] at hi; exact hi
    have hcj : c * t₀ = N j j * σ t₀ := by
      have hj := congr_fun hc j
      have hNx : N.mulVec (fun k ↦ σ (x k)) j = σ t₀ * N j j := by
        rw [hσx]
        simp [Matrix.mulVec_add, Matrix.mulVec_smul, hdiag i j hij]
      rw [show (c • x) j = c * t₀ by simp [x, hij.symm], hNx] at hj; simpa [mul_comm] using hj
    let x1 : Fin (n + 1) → F := Pi.single i 1 + Pi.single j 1
    have hσx1 : (fun k ↦ σ (x1 k)) = x1 := by
      ext k; simp [x1, Pi.single_apply, apply_ite σ]
    obtain ⟨c1, hc1⟩ := Submodule.mem_span_singleton.mp (hmem x1)
    have heq_diag : N i i = N j j := by
      have hi := congr_fun hc1 i; have hj := congr_fun hc1 j
      have hN1i : N.mulVec (fun k ↦ σ (x1 k)) i = N i i := by
        rw [hσx1]
        simp [x1, Matrix.mulVec_add, hdiag j i hij.symm]
      have hN1j : N.mulVec (fun k ↦ σ (x1 k)) j = N j j := by
        rw [hσx1]
        simp [x1, Matrix.mulVec_add, hdiag i j hij]
      rw [show (c1 • x1) i = c1 by simp [x1, hij], hN1i] at hi
      rw [show (c1 • x1) j = c1 by simp [x1, hij.symm], hN1j] at hj
      exact hi.symm.trans hj
    rw [hci, ← heq_diag] at hcj
    have hmul : N i i * (σ t₀ - t₀) = 0 := by rw [mul_sub, ← hcj, sub_self]
    exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr ht₀)
  ext i j
  by_cases hij : i = j
  · subst hij; exact hdiag_zero i
  · exact hdiag j i (Ne.symm hij)

end SpanVanishing

/-! ### Case $n = 2$: matrix skeletons and twisted rigidity -/

section CaseTwo

variable {F : Type*} [Field F]

/-- Explicit `3 × 3` determinant expansion for `Matrix.of ![u, v, w]`. -/
lemma det_of_rows (u v w : Fin 3 → F) :
    Matrix.det (Matrix.of ![u, v, w]) =
      u 0 * (v 1 * w 2 - v 2 * w 1) - u 1 * (v 0 * w 2 - v 2 * w 0) +
        u 2 * (v 0 * w 1 - v 1 * w 0) := by
  rw [Matrix.det_fin_three]
  simp [Matrix.of_apply]
  ring

/-- Equality of twisted two-dimensional spans implies vanishing of the determinant
$\det(\mathbf{x}, M \mathbf{x}^\rho, N \mathbf{x}^\sigma) = 0$ for all $\mathbf{x} \in F^3$. -/
theorem det_cols_eq_zero_of_span_eq {ρ σ : F ≃+* F} {M N : Matrix (Fin 3) (Fin 3) F}
    (hspan : ∀ x : Fin 3 → F,
      Submodule.span F {x, M.mulVec (fun i ↦ ρ (x i))} =
        Submodule.span F {x, N.mulVec (fun i ↦ σ (x i))})
    (x : Fin 3 → F) :
    Matrix.det (Matrix.of
      ![x, M.mulVec (fun i ↦ ρ (x i)), N.mulVec (fun i ↦ σ (x i))]) = 0 := by
  have hmem : N.mulVec (fun i ↦ σ (x i)) ∈
      Submodule.span F {x, M.mulVec (fun i ↦ ρ (x i))} := by
    rw [hspan x]
    exact Submodule.subset_span (by simp)
  obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp hmem
  rw [← hab, det_of_rows]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Equality of twisted two-dimensional spans implies
$M \mathbf{x}^\rho \in \langle \mathbf{x} \rangle \iff N \mathbf{x}^\sigma \in
\langle \mathbf{x} \rangle$. -/
theorem mulVec_mem_span_singleton_iff_of_span_eq {ρ σ : F ≃+* F} {M N : Matrix (Fin 3) (Fin 3) F}
    (hspan : ∀ x : Fin 3 → F,
      Submodule.span F {x, M.mulVec (fun i ↦ ρ (x i))} =
        Submodule.span F {x, N.mulVec (fun i ↦ σ (x i))})
    (x : Fin 3 → F) :
    M.mulVec (fun i ↦ ρ (x i)) ∈ F ∙ x ↔ N.mulVec (fun i ↦ σ (x i)) ∈ F ∙ x := by
  have hmem (u v : Fin 3 → F) (hsp : Submodule.span F {x, u} = Submodule.span F {x, v})
      (hu : u ∈ F ∙ x) : v ∈ F ∙ x := by
    have hv : v ∈ Submodule.span F {x, u} := by rw [hsp]; exact Submodule.subset_span (by simp)
    rw [Submodule.mem_span_pair] at hv
    obtain ⟨a, b, rfl⟩ := hv
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self x))
      (Submodule.smul_mem _ _ hu)
  exact ⟨hmem _ _ (hspan x), hmem _ _ (hspan x).symm⟩

private lemma fin3_cases {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (x : Fin 3) : P x :=
  match x with | 0 => h0 | 1 => h1 | 2 => h2

/-- For pairwise distinct `i j k : Fin 3`, vanishing of the column determinants implies
$m_{i,k} n_{j,k} = m_{j,k} n_{i,k}$. -/
theorem off_diag_mul_eq_of_det_cols_eq_zero {ρ σ : F ≃+* F} {M N : Matrix (Fin 3) (Fin 3) F}
    (hdet : ∀ x : Fin 3 → F,
      Matrix.det (Matrix.of
        ![x, M.mulVec (fun i ↦ ρ (x i)), N.mulVec (fun i ↦ σ (x i))]) = 0)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    M i k * N j k = M j k * N i k := by
  have h0 := hdet (Pi.single 0 1)
  have h1 := hdet (Pi.single 1 1)
  have h2 := hdet (Pi.single 2 1)
  rw [fun_map_single_one, fun_map_single_one, det_of_rows] at h0 h1 h2
  simp only [Matrix.mulVec_single_one, Matrix.col_apply, Fin.isValue, Pi.single_eq_same,
    Pi.single_eq_of_ne, ne_eq, Fin.reduceEq, not_false_eq_true, one_mul, zero_mul,
    sub_zero, zero_sub, add_zero, zero_add] at h0 h1 h2
  induction i using fin3_cases <;> induction j using fin3_cases <;> induction k using fin3_cases <;>
    first | exact absurd rfl hij | exact absurd rfl hik | exact absurd rfl hjk |
      linear_combination h0 | linear_combination -h0 |
      linear_combination h1 | linear_combination -h1 |
      linear_combination h2 | linear_combination -h2

/-- Skeleton decomposition of a pair `(M, N)` of `3 × 3` matrices:
$M = R \Delta_M + D_M$ and $N = R \Delta_N + D_N$ where $R$ has null diagonal and column $k$ of
$R$ is nonzero iff $\mu_k \neq 0$ iff $\nu_k \neq 0$. -/
structure MatrixSkeleton (M N : Matrix (Fin 3) (Fin 3) F) where
  /-- Off-diagonal skeleton matrix with zero diagonal entries. -/
  R : Matrix (Fin 3) (Fin 3) F
  /-- Column multipliers of `M` relative to the skeleton `R`. -/
  μ : Fin 3 → F
  /-- Column multipliers of `N` relative to the skeleton `R`. -/
  ν : Fin 3 → F
  /-- Diagonal entries of `M`. -/
  m : Fin 3 → F
  /-- Diagonal entries of `N`. -/
  n : Fin 3 → F
  /-- Every diagonal entry of `R` vanishes. -/
  diag_zero : ∀ i : Fin 3, R i i = 0
  /-- Entrywise decomposition $M = R \Delta_M + D_M$. -/
  eq_M : ∀ i j : Fin 3, M i j = if i = j then m i else R i j * μ j
  /-- Entrywise decomposition $N = R \Delta_N + D_N$. -/
  eq_N : ∀ i j : Fin 3, N i j = if i = j then n i else R i j * ν j
  /-- Column `k` of `R` is nonzero iff `μ k ≠ 0`. -/
  col_ne_zero_iff_μ : ∀ k : Fin 3, (∃ i : Fin 3, R i k ≠ 0) ↔ μ k ≠ 0
  /-- Column `k` of `R` is nonzero iff `ν k ≠ 0`. -/
  col_ne_zero_iff_ν : ∀ k : Fin 3, (∃ i : Fin 3, R i k ≠ 0) ↔ ν k ≠ 0

private lemma exists_off_diag_pair (k : Fin 3) :
    ∃ i₁ i₂ : Fin 3, i₁ ≠ k ∧ i₂ ≠ k ∧ i₁ ≠ i₂ ∧
      ∀ i : Fin 3, i = k ∨ i = i₁ ∨ i = i₂ := by
  fin_cases k
  · exact ⟨1, 2, by decide, by decide, by decide, fun i ↦ by fin_cases i <;> simp⟩
  · exact ⟨0, 2, by decide, by decide, by decide, fun i ↦ by fin_cases i <;> simp⟩
  · exact ⟨0, 1, by decide, by decide, by decide, fun i ↦ by fin_cases i <;> simp⟩

private lemma mulVec_single_one_mem_span_iff (A : Matrix (Fin 3) (Fin 3) F) (k : Fin 3) :
    A.mulVec (Pi.single k 1) ∈ F ∙ Pi.single k 1 ↔ ∀ i : Fin 3, i ≠ k → A i k = 0 := by
  constructor
  · intro h i hik
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp h
    have hi := congr_fun hc i
    simpa [Matrix.mulVec_single_one, hik] using hi.symm
  · intro h
    rw [Submodule.mem_span_singleton]
    refine ⟨A k k, ?_⟩
    ext i
    by_cases hik : i = k
    · subst hik; simp
    · simp [hik, h i hik]

/-- Existence of a `MatrixSkeleton` for every pair `(M, N)` satisfying the span equality. -/
theorem exists_matrixSkeleton {ρ σ : F ≃+* F} {M N : Matrix (Fin 3) (Fin 3) F}
    (hspan : ∀ x : Fin 3 → F,
      Submodule.span F {x, M.mulVec (fun i ↦ ρ (x i))} =
        Submodule.span F {x, N.mulVec (fun i ↦ σ (x i))}) :
    Nonempty (MatrixSkeleton M N) := by
  classical
  have hdet := det_cols_eq_zero_of_span_eq hspan
  have hiff := mulVec_mem_span_singleton_iff_of_span_eq hspan
  have hcol_equiv : ∀ k : Fin 3,
      (∃ i : Fin 3, i ≠ k ∧ M i k ≠ 0) ↔ (∃ i : Fin 3, i ≠ k ∧ N i k ≠ 0) := by
    intro k
    have hk := hiff (Pi.single k 1)
    rw [fun_map_single_one, fun_map_single_one, mulVec_single_one_mem_span_iff,
      mulVec_single_one_mem_span_iff] at hk
    constructor <;> intro ⟨i, hik, hne⟩ <;> by_contra! hall
    · exact hne (hk.mpr hall i hik)
    · exact hne (hk.mp hall i hik)
  choose i₁ i₂ hi₁ hi₂ hi₁₂ hcov using exists_off_diag_pair
  let μFun : Fin 3 → F := fun k ↦ if M (i₁ k) k ≠ 0 ∨ M (i₂ k) k ≠ 0 then 1 else 0
  let νFun : Fin 3 → F := fun k ↦
    if M (i₁ k) k ≠ 0 then N (i₁ k) k / M (i₁ k) k
    else if M (i₂ k) k ≠ 0 then N (i₂ k) k / M (i₂ k) k
    else 0
  let RFun : Matrix (Fin 3) (Fin 3) F := Matrix.of fun i k ↦ if i = k then 0 else M i k
  refine ⟨⟨RFun, μFun, νFun, fun i ↦ M i i, fun i ↦ N i i,
    fun i ↦ by simp [RFun], ?_, ?_, ?_, ?_⟩⟩
  · intro i k
    by_cases hik : i = k
    · subst hik; simp
    · simp only [hik, ↓reduceIte, RFun, Matrix.of_apply, μFun]
      rcases hcov k i with rfl | rfl | rfl
      · exact absurd rfl hik
      · split_ifs with h
        · simp
        · push Not at h; simp [h.1]
      · split_ifs with h
        · simp
        · push Not at h; simp [h.2]
  · intro i k
    by_cases hik : i = k
    · subst hik; simp
    · simp only [hik, ↓reduceIte, RFun, Matrix.of_apply, νFun]
      have hmul := off_diag_mul_eq_of_det_cols_eq_zero hdet (hi₁₂ k) (hi₁ k) (hi₂ k)
      rcases hcov k i with rfl | rfl | rfl
      · exact absurd rfl hik
      · split_ifs with h1 h2
        · field_simp [h1]
        · push Not at h1
          rw [h1, zero_mul] at hmul ⊢
          exact (mul_eq_zero.mp hmul.symm).resolve_left h2
        · push Not at h1 h2
          have hallM : ∀ r : Fin 3, r ≠ k → M r k = 0 := by
            intro r hrk
            rcases hcov k r with rfl | rfl | rfl
            · exact absurd rfl hrk
            · exact h1
            · exact h2
          have hallN : ∀ r : Fin 3, r ≠ k → N r k = 0 := by
            by_contra! hex
            obtain ⟨r, hrk, hrN⟩ := ((hcol_equiv k).mpr hex)
            exact hrN (hallM r hrk)
          simp [hallN _ (hi₁ k)]
      · split_ifs with h1 h2
        · field_simp [h1]
          rw [mul_comm (N (i₂ k) k), hmul, mul_comm (M (i₂ k) k)]
        · field_simp [h2]
        · push Not at h1 h2
          have hallM : ∀ r : Fin 3, r ≠ k → M r k = 0 := by
            intro r hrk
            rcases hcov k r with rfl | rfl | rfl
            · exact absurd rfl hrk
            · exact h1
            · exact h2
          have hallN : ∀ r : Fin 3, r ≠ k → N r k = 0 := by
            by_contra! hex
            obtain ⟨r, hrk, hrN⟩ := ((hcol_equiv k).mpr hex)
            exact hrN (hallM r hrk)
          simp [hallN _ (hi₂ k)]
  · intro k
    constructor
    · intro ⟨i, hi⟩
      have hik : i ≠ k := fun h ↦ by subst h; simp [RFun] at hi
      have hMi : M i k ≠ 0 := by simpa [RFun, hik] using hi
      rcases hcov k i with rfl | rfl | rfl
      · exact absurd rfl hik
      · simp [μFun, hMi]
      · simp [μFun, hMi]
    · intro hμ
      by_cases h1 : M (i₁ k) k ≠ 0
      · exact ⟨i₁ k, by simpa [RFun, hi₁ k] using h1⟩
      · have h2 : M (i₂ k) k ≠ 0 := by
          by_contra h2
          simp [μFun, h1, h2] at hμ
        exact ⟨i₂ k, by simpa [RFun, hi₂ k] using h2⟩
  · intro k
    have hN12 : (M (i₁ k) k ≠ 0 → N (i₁ k) k ≠ 0) ∧ (M (i₂ k) k ≠ 0 → N (i₂ k) k ≠ 0) := by
      have hmul := off_diag_mul_eq_of_det_cols_eq_zero hdet (hi₁₂ k) (hi₁ k) (hi₂ k)
      refine ⟨fun hM1 hN1 ↦ ?_, fun hM2 hN2 ↦ ?_⟩
      · have hN2 : N (i₂ k) k = 0 :=
          (mul_eq_zero.mp (by simpa [hN1] using hmul)).resolve_left hM1
        have hM_exists : ∃ r : Fin 3, r ≠ k ∧ M r k ≠ 0 := ⟨i₁ k, hi₁ k, hM1⟩
        obtain ⟨r, hrk, hrN⟩ := (hcol_equiv k).mp hM_exists
        rcases hcov k r with rfl | rfl | rfl
        · exact absurd rfl hrk
        · exact hrN hN1
        · exact hrN hN2
      · have hN1 : N (i₁ k) k = 0 :=
          (mul_eq_zero.mp (by simpa [hN2] using hmul.symm)).resolve_left hM2
        have hM_exists : ∃ r : Fin 3, r ≠ k ∧ M r k ≠ 0 := ⟨i₂ k, hi₂ k, hM2⟩
        obtain ⟨r, hrk, hrN⟩ := (hcol_equiv k).mp hM_exists
        rcases hcov k r with rfl | rfl | rfl
        · exact absurd rfl hrk
        · exact hrN hN1
        · exact hrN hN2
    constructor
    · intro ⟨i, hi⟩
      have hik : i ≠ k := fun h ↦ by subst h; simp [RFun] at hi
      have hMi : M i k ≠ 0 := by simpa [RFun, hik] using hi
      rcases hcov k i with rfl | rfl | rfl
      · exact absurd rfl hik
      · simp [νFun, hMi, div_ne_zero (hN12.1 hMi) hMi]
      · by_cases h1 : M (i₁ k) k ≠ 0
        · simp [νFun, h1, div_ne_zero (hN12.1 h1) h1]
        · push Not at h1
          simp [νFun, h1, hMi, div_ne_zero (hN12.2 hMi) hMi]
    · intro hν
      by_cases h1 : M (i₁ k) k ≠ 0
      · exact ⟨i₁ k, by simpa [RFun, hi₁ k] using h1⟩
      · have h2 : M (i₂ k) k ≠ 0 := by
          by_contra h2
          simp [νFun, h1, h2] at hν
        exact ⟨i₂ k, by simpa [RFun, hi₂ k] using h2⟩

/-- Column proportionality $\mathbf{u} \equiv \mathbf{v}$ on $F^3$: there exists a nontrivial
linear relation $a \mathbf{u} + b \mathbf{v} = 0$. -/
def ColProp (u v : Fin 3 → F) : Prop :=
  ∃ a b : F, (a ≠ 0 ∨ b ≠ 0) ∧ a • u + b • v = 0

lemma colProp_def (u v : Fin 3 → F) :
    ColProp u v ↔ ∃ a b : F, (a ≠ 0 ∨ b ≠ 0) ∧ a • u + b • v = 0 :=
  Iff.rfl

@[simp, grind =]
lemma colProp_iff_det_two (u v : Fin 3 → F) :
    ColProp u v ↔ ∀ i j : Fin 3, u i * v j = u j * v i := by
  constructor
  · rintro ⟨a, b, hab, hsum⟩ i j
    have hi := congr_fun hsum i
    have hj := congr_fun hsum j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi hj
    rcases hab with ha | hb
    · have hmul : a * (u i * v j - u j * v i) = 0 := by
        linear_combination v j * hi - v i * hj
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left ha)
    · have hmul : b * (u i * v j - u j * v i) = 0 := by
        linear_combination u i * hj - u j * hi
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hb)
  · intro h
    by_cases hu : u = 0
    · exact ⟨1, 0, Or.inl one_ne_zero, by simp [hu]⟩
    · obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin 3, u i₀ ≠ 0 := by
        by_contra! hall; exact hu (funext hall)
      refine ⟨v i₀, -u i₀, Or.inr (neg_ne_zero.mpr hi₀), ?_⟩
      ext j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, neg_mul]
      rw [h i₀ j]
      ring

lemma colProp_symm {u v : Fin 3 → F} (h : ColProp u v) : ColProp v u := by
  rw [colProp_iff_det_two] at h ⊢
  intro i j
  rw [mul_comm (v i), mul_comm (v j)]
  exact h j i

lemma colProp_trans {u v w : Fin 3 → F} (hv : v ≠ 0)
    (huv : ColProp u v) (hvw : ColProp v w) : ColProp u w := by
  rw [colProp_iff_det_two] at huv hvw ⊢
  obtain ⟨k, hk⟩ : ∃ k : Fin 3, v k ≠ 0 := by by_contra! hall; exact hv (funext hall)
  intro i j
  have hmul : v k * (u i * w j) = v k * (u j * w i) := by
    calc
      v k * (u i * w j) = (u i * v k) * w j := by ring
      _ = (u k * v i) * w j := by rw [huv i k]
      _ = u k * (v i * w j) := by ring
      _ = u k * (v j * w i) := by rw [hvw i j]
      _ = (u k * v j) * w i := by ring
      _ = (u j * v k) * w i := by rw [← huv j k]
      _ = v k * (u j * w i) := by ring
  exact mul_left_cancel₀ hk hmul

lemma mem_span_of_colProp {u v : Fin 3 → F} (hu : u ≠ 0) (h : ColProp u v) :
    v ∈ F ∙ u := by
  rw [colProp_iff_det_two] at h
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin 3, u i₀ ≠ 0 := by by_contra! hall; exact hu (funext hall)
  rw [Submodule.mem_span_singleton]
  refine ⟨v i₀ / u i₀, ?_⟩
  ext j
  simp only [Pi.smul_apply, smul_eq_mul]
  field_simp [hi₀]
  rw [mul_comm (v i₀)]
  exact h j i₀

private lemma finrank_span_singleton_le' {V : Type*} [AddCommGroup V] [Module F V] (v : V) :
    Module.finrank F (F ∙ v) ≤ 1 :=
  (finrank_span_le_card ({v} : Set V)).trans (by simp)

lemma rank_eq_one_of_cols_mem_span {N : Matrix (Fin 3) (Fin 3) F} (hN : N ≠ 0)
    {v : Fin 3 → F} (hcols : ∀ j : Fin 3, (fun i ↦ N i j) ∈ F ∙ v) : N.rank = 1 := by
  refine le_antisymm ?_ ?_
  · have hle : LinearMap.range N.mulVecLin ≤ F ∙ v := by
      rintro _ ⟨x, rfl⟩
      change N.mulVec x ∈ F ∙ v
      rw [show N.mulVec x = ∑ j : Fin 3, x j • (fun i ↦ N i j) by
        ext i; simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]]
      exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (hcols j)
    exact (Submodule.finrank_mono hle).trans (finrank_span_singleton_le' (F := F) v)
  · have hne : LinearMap.range N.mulVecLin ≠ ⊥ := by
      rw [Submodule.ne_bot_iff]
      have hex : ∃ i j : Fin 3, N i j ≠ 0 := by by_contra! h; apply hN; ext i j; exact h i j
      obtain ⟨i, j, hij⟩ := hex
      refine ⟨N.mulVec (Pi.single j 1), ⟨Pi.single j 1, rfl⟩, fun h0 ↦ hij ?_⟩
      simpa [Matrix.mulVec_single_one] using congr_fun h0 i
    exact Nat.one_le_iff_ne_zero.mpr (mt Submodule.finrank_eq_zero.mp hne)

/-! #### Semi-polynomial exponent helpers for `Fin 3` determinants -/

/-- The image of `[1 · α]` in `AutQuotMonoid F` for a field automorphism `α : F ≃+* F`. -/
noncomputable def qAut (α : F ≃+* F) : AutQuotMonoid F :=
  mkAutQuot (Finsupp.single α 1)

lemma qAut_def (α : F ≃+* F) : qAut α = mkAutQuot (Finsupp.single α 1) :=
  rfl

@[simp, grind =]
lemma autQuotEval_qAut (α : F ≃+* F) (t : F) :
    autQuotEval (qAut α) t = α t := by
  simp [qAut]

/-- A 2-tuple of `AutQuotMonoid F` exponents indexed by `Fin 2`. -/
def q2 (x₀ x₁ : AutQuotMonoid F) : Fin 2 → AutQuotMonoid F := fun s ↦
  match s with
  | 0 => x₀
  | 1 => x₁

/-- A 3-tuple of `AutQuotMonoid F` exponents indexed by `Fin 3`. -/
def q3 (x₀ x₁ x₂ : AutQuotMonoid F) : Fin 3 → AutQuotMonoid F := fun s ↦
  match s with
  | 0 => x₀
  | 1 => x₁
  | 2 => x₂

@[simp, grind =] lemma q2_zero (x₀ x₁ : AutQuotMonoid F) : q2 x₀ x₁ 0 = x₀ := rfl
@[simp, grind =] lemma q2_one (x₀ x₁ : AutQuotMonoid F) : q2 x₀ x₁ 1 = x₁ := rfl
@[simp, grind =] lemma q3_zero (x₀ x₁ x₂ : AutQuotMonoid F) : q3 x₀ x₁ x₂ 0 = x₀ := rfl
@[simp, grind =] lemma q3_one (x₀ x₁ x₂ : AutQuotMonoid F) : q3 x₀ x₁ x₂ 1 = x₁ := rfl
@[simp, grind =] lemma q3_two (x₀ x₁ x₂ : AutQuotMonoid F) : q3 x₀ x₁ x₂ 2 = x₂ := rfl

/-- A 3-tuple of field elements indexed by `Fin 3`. -/
def v3 (x₀ x₁ x₂ : F) : Fin 3 → F := fun i ↦
  match i with
  | 0 => x₀
  | 1 => x₁
  | 2 => x₂

omit [Field F] in @[simp, grind =] lemma v3_zero (x₀ x₁ x₂ : F) : v3 x₀ x₁ x₂ 0 = x₀ := rfl
omit [Field F] in @[simp, grind =] lemma v3_one (x₀ x₁ x₂ : F) : v3 x₀ x₁ x₂ 1 = x₁ := rfl
omit [Field F] in @[simp, grind =] lemma v3_two (x₀ x₁ x₂ : F) : v3 x₀ x₁ x₂ 2 = x₂ := rfl

lemma qAut_ne_zero (α : F ≃+* F) : qAut α ≠ 0 :=
  single_autQuot_ne_zero α le_rfl

lemma qAut_eq_iff {α β : F ≃+* F} : qAut α = qAut β ↔ α = β :=
  single_one_autQuot_eq_iff

lemma qAut_add_ne_zero (α β : F ≃+* F) : qAut α + qAut β ≠ 0 := by
  intro h
  have h0 := congr_arg (fun X ↦ autQuotEval X (0 : F)) h
  simp at h0

lemma qAut_add_eq_iff {α β γ : F ≃+* F} :
    qAut α + qAut β = qAut α + qAut γ ↔ β = γ :=
  mkAutQuot_single_add_eq_iff

lemma qAut_add_ne_qAut_self {σ : F ≃+* F} (hσ : σ ≠ RingEquiv.refl F)
    (α β : F ≃+* F) : qAut α + qAut β ≠ qAut α := by
  intro h
  obtain ⟨t₀, ht₀⟩ : ∃ t₀ : F, σ t₀ ≠ t₀ := by by_contra! hall; exact hσ (RingEquiv.ext hall)
  have ht₀0 : t₀ ≠ 0 := by rintro rfl; simp at ht₀
  have ht₀1 : t₀ ≠ 1 := by rintro rfl; simp at ht₀
  have h0 := AutQuotMonoid.ext_iff.mp h t₀
  have h1 := AutQuotMonoid.ext_iff.mp h 1
  simp only [autQuotEval_add, autQuotEval_qAut, map_one, mul_one] at h0 h1
  have hα0 : α t₀ ≠ 0 := by simpa using ht₀0
  have hβ0 : β t₀ = 1 := mul_left_cancel₀ hα0 (by simpa using h0)
  have hβ1 : β 1 = 1 := map_one β
  exact ht₀1 (β.injective (hβ0.trans hβ1.symm))

lemma qAut_id_add_id_eq_qAut_iff {σ : F ≃+* F} :
    qAut (RingEquiv.refl F) + qAut (RingEquiv.refl F) = qAut σ ↔ ∀ t : F, σ t = t ^ 2 := by
  classical
  have heq : qAut (RingEquiv.refl F) + qAut (RingEquiv.refl F) =
      mkAutQuot (Finsupp.single (RingEquiv.refl F) 2) := by
    rw [qAut, ← map_add]
    congr 1
    ext τ
    by_cases h : τ = RingEquiv.refl F <;> simp [h]
  rw [heq, qAut]
  exact two_id_eq_single_iff

lemma two_eq_zero_of_forall_eq_sq {σ : F ≃+* F} (hsq : ∀ t : F, σ t = t ^ 2) :
    (2 : F) = 0 := by
  have h2 := hsq (1 + 1)
  have h1 : σ (1 + 1) = (1 + 1 : F) := by simp
  rw [h1] at h2
  linear_combination -h2

lemma qAut_ne_add_of_ne (τ : F ≃+* F) {α β : F ≃+* F} (hαβ : α ≠ β) :
    qAut τ ≠ qAut α + qAut β := by
  rw [qAut, qAut, qAut, ← map_add]
  exact single_one_ne_add_single_one τ hαβ

/-! #### Permutation symmetry on `Fin 3` matrices and skeletons -/

/-- Simultaneous row-and-column permutation `(A (π i) (π j))` of a `3 × 3` matrix. -/
def permMat (π : Equiv.Perm (Fin 3)) (A : Matrix (Fin 3) (Fin 3) F) :
    Matrix (Fin 3) (Fin 3) F :=
  Matrix.of fun i j ↦ A (π i) (π j)

omit [Field F] in
lemma permMat_def (π : Equiv.Perm (Fin 3)) (A : Matrix (Fin 3) (Fin 3) F) :
    permMat π A = Matrix.of fun i j ↦ A (π i) (π j) :=
  rfl

omit [Field F] in
@[simp, grind =]
lemma permMat_apply (π : Equiv.Perm (Fin 3)) (A : Matrix (Fin 3) (Fin 3) F) (i j : Fin 3) :
    permMat π A i j = A (π i) (π j) :=
  rfl

lemma permMat_mulVec (π : Equiv.Perm (Fin 3)) (A : Matrix (Fin 3) (Fin 3) F)
    (y : Fin 3 → F) :
    (permMat π A).mulVec y = (A.mulVec (y ∘ ⇑π.symm)) ∘ π := by
  ext i
  simp only [permMat, Matrix.mulVec, Matrix.of_apply, dotProduct, Function.comp_apply]
  exact Fintype.sum_equiv π _ (fun j ↦ A (π i) j * y (π.symm j)) fun j ↦ by simp

lemma permMat_span_eq {ρ σ : F ≃+* F} {M N : Matrix (Fin 3) (Fin 3) F}
    (hspan : ∀ x : Fin 3 → F,
      Submodule.span F {x, M.mulVec (fun i ↦ ρ (x i))} =
        Submodule.span F {x, N.mulVec (fun i ↦ σ (x i))})
    (π : Equiv.Perm (Fin 3)) (y : Fin 3 → F) :
    Submodule.span F {y, (permMat π M).mulVec (fun i ↦ ρ (y i))} =
      Submodule.span F {y, (permMat π N).mulVec (fun i ↦ σ (y i))} := by
  have hvec (α : F ≃+* F) :
      (fun i ↦ α (y i)) ∘ ⇑π.symm = (fun i ↦ α ((y ∘ ⇑π.symm) i)) := rfl
  rw [permMat_mulVec, permMat_mulVec, hvec ρ, hvec σ]
  let e : (Fin 3 → F) ≃ₗ[F] (Fin 3 → F) := LinearEquiv.funCongrLeft F F π
  have he (z : Fin 3 → F) : e z = z ∘ π := rfl
  have hs := congr_arg (Submodule.map e.toLinearMap) (hspan (y ∘ ⇑π.symm))
  simp only [Submodule.map_span, Set.image_insert_eq, Set.image_singleton, LinearEquiv.coe_coe,
    he] at hs
  simpa [show (y ∘ ⇑π.symm) ∘ ⇑π = y by ext i; simp] using hs

lemma permMat_ne_zero (π : Equiv.Perm (Fin 3)) {A : Matrix (Fin 3) (Fin 3) F}
    (hA : A ≠ 0) : permMat π A ≠ 0 := by
  intro h0
  apply hA
  ext i j
  have hij := congr_fun (congr_fun h0 (π.symm i)) (π.symm j)
  simpa [permMat] using hij

lemma permMat_rank (π : Equiv.Perm (Fin 3)) (A : Matrix (Fin 3) (Fin 3) F) :
    (permMat π A).rank = A.rank := by
  let e : (Fin 3 → F) ≃ₗ[F] (Fin 3 → F) := LinearEquiv.funCongrLeft F F π
  have hcomp : (permMat π A).mulVecLin =
      e.toLinearMap.comp (A.mulVecLin.comp e.symm.toLinearMap) := by
    apply LinearMap.ext
    intro x
    ext i
    simpa [e, LinearEquiv.funCongrLeft, LinearMap.funLeft] using congr_fun (permMat_mulVec π A x) i
  change Module.finrank F (LinearMap.range (permMat π A).mulVecLin) =
    Module.finrank F (LinearMap.range A.mulVecLin)
  rw [hcomp, LinearMap.range_comp, LinearMap.range_comp, LinearEquiv.range, Submodule.map_top]
  exact LinearEquiv.finrank_map_eq e (LinearMap.range A.mulVecLin)

/-- Permutation transport of a `MatrixSkeleton` along `π : Equiv.Perm (Fin 3)`. -/
def permSkeleton (π : Equiv.Perm (Fin 3)) {M N : Matrix (Fin 3) (Fin 3) F}
    (sk : MatrixSkeleton M N) : MatrixSkeleton (permMat π M) (permMat π N) where
  R := permMat π sk.R
  μ := sk.μ ∘ π
  ν := sk.ν ∘ π
  m := sk.m ∘ π
  n := sk.n ∘ π
  diag_zero i := sk.diag_zero (π i)
  eq_M i j := by
    change M (π i) (π j) = if i = j then sk.m (π i) else sk.R (π i) (π j) * sk.μ (π j)
    rw [sk.eq_M (π i) (π j), if_congr π.injective.eq_iff rfl rfl]
  eq_N i j := by
    change N (π i) (π j) = if i = j then sk.n (π i) else sk.R (π i) (π j) * sk.ν (π j)
    rw [sk.eq_N (π i) (π j), if_congr π.injective.eq_iff rfl rfl]
  col_ne_zero_iff_μ k := by
    change (∃ i, sk.R (π i) (π k) ≠ 0) ↔ sk.μ (π k) ≠ 0
    rw [← sk.col_ne_zero_iff_μ (π k)]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨π i, hi⟩, fun ⟨i, hi⟩ ↦ ⟨π.symm i, by simpa using hi⟩⟩
  col_ne_zero_iff_ν k := by
    change (∃ i, sk.R (π i) (π k) ≠ 0) ↔ sk.ν (π k) ≠ 0
    rw [← sk.col_ne_zero_iff_ν (π k)]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨π i, hi⟩, fun ⟨i, hi⟩ ↦ ⟨π.symm i, by simpa using hi⟩⟩

@[simp, grind =]
lemma permSkeleton_R (π : Equiv.Perm (Fin 3)) {M N : Matrix (Fin 3) (Fin 3) F}
    (sk : MatrixSkeleton M N) : (permSkeleton π sk).R = permMat π sk.R :=
  rfl

lemma permMat_colProp_iff (π : Equiv.Perm (Fin 3)) (N : Matrix (Fin 3) (Fin 3) F)
    (a b : Fin 3) :
    ColProp (fun i ↦ (permMat π N) i a) (fun i ↦ (permMat π N) i b) ↔
      ColProp (fun i ↦ N i (π a)) (fun i ↦ N i (π b)) := by
  simp only [colProp_iff_det_two, permMat, Matrix.of_apply]
  constructor
  · intro h i j; simpa using h (π.symm i) (π.symm j)
  · intro h i j; exact h (π i) (π j)

/-! #### Case $R = 0$ and two null columns -/

/-- Zero-skeleton rigidity: if $M = D_M$ and $N = D_N$ are diagonal (`sk.R = 0`), then
`N.rank = 1`. -/
theorem rank_eq_one_of_skeleton_zero {ρ σ : F ≃+* F} (hρσ : ρ ≠ σ)
    (hσ : σ ≠ RingEquiv.refl F) {M N : Matrix (Fin 3) (Fin 3) F}
    (hM0 : M ≠ 0) (hN0 : N ≠ 0)
    (hspan : ∀ x : Fin 3 → F,
      Submodule.span F {x, M.mulVec (fun i ↦ ρ (x i))} =
        Submodule.span F {x, N.mulVec (fun i ↦ σ (x i))})
    (sk : MatrixSkeleton M N) (hR : sk.R = 0) :
    N.rank = 1 := by
  classical
  have hMdiag : ∀ i j : Fin 3, M i j = if i = j then sk.m i else 0 := fun i j ↦ by
    rw [sk.eq_M, hR]; simp
  have hNdiag : ∀ i j : Fin 3, N i j = if i = j then sk.n i else 0 := fun i j ↦ by
    rw [sk.eq_N, hR]; simp
  have hiff := mulVec_mem_span_singleton_iff_of_span_eq hspan
  have hdet := det_cols_eq_zero_of_span_eq hspan
  have hm_mul_n : ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k →
      (if ρ = RingEquiv.refl F then (sk.m j - sk.m i) * sk.n k else sk.m i * sk.n j) = 0 := by
    by_cases hρ : ρ = RingEquiv.refl F
    · subst hρ
      let X : Fin 3 → Fin 3 → AutQuotMonoid F := fun r ↦ match r with
        | 0 => q3 (qAut (RingEquiv.refl F)) (qAut (RingEquiv.refl F)) (qAut σ)
        | 1 => q3 (qAut σ) (qAut (RingEquiv.refl F)) (qAut (RingEquiv.refl F))
        | 2 => q3 (qAut (RingEquiv.refl F)) (qAut σ) (qAut (RingEquiv.refl F))
      let a : Fin 3 → F := fun r ↦ match r with
        | 0 => (sk.m 1 - sk.m 0) * sk.n 2
        | 1 => (sk.m 2 - sk.m 1) * sk.n 0
        | 2 => (sk.m 0 - sk.m 2) * sk.n 1
      have hXinj : Function.Injective X := by
        intro u v huv
        have h0 := congr_fun huv 0; have h1 := congr_fun huv 1; have h2 := congr_fun huv 2
        fin_cases u <;> fin_cases v <;>
          simp only [X, q3_zero, q3_one, q3_two, qAut_eq_iff] at h0 h1 h2 ⊢
        all_goals first
          | exact absurd h0 hσ
          | exact absurd h0 hσ.symm
          | exact absurd h1 hσ
          | exact absurd h1 hσ.symm
      have heval : ∀ c : Fin 3 → F,
          ∑ r : Fin 3, a r * (∏ s : Fin 3, autQuotEval (X r s) (c s)) = 0 := by
        intro c
        have hd := hdet c
        rw [det_of_rows] at hd
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, RingEquiv.refl_apply, hMdiag,
          hNdiag, ite_mul, zero_mul, ↓reduceIte, zero_ne_one, Fin.isValue, Fin.reduceEq, add_zero,
          zero_add] at hd
        rw [Fin.sum_univ_three]
        simp only [Fin.prod_univ_three, X, a, q3_zero, q3_one, q3_two, autQuotEval_qAut,
          RingEquiv.refl_apply]
        linear_combination hd
      have ha0 := (fin_sum_autQuotEval_eq_zero_iff hXinj).mp heval
      intro i j k hij hik hjk
      simp only [↓reduceIte]
      induction i using fin3_cases <;> induction j using fin3_cases <;>
        induction k using fin3_cases <;> first
        | exact absurd rfl hij
        | exact absurd rfl hik
        | exact absurd rfl hjk
        | exact ha0 0
        | (have h : a 2 = 0 := ha0 2; dsimp only [a] at h; linear_combination -h)
        | (have h : a 0 = 0 := ha0 0; dsimp only [a] at h; linear_combination -h)
        | exact ha0 1
        | exact ha0 2
        | (have h : a 1 = 0 := ha0 1; dsimp only [a] at h; linear_combination -h)
    · let X : Fin 6 → Fin 3 → AutQuotMonoid F := fun r ↦ match r with
        | 0 => q3 (qAut (RingEquiv.refl F)) (qAut ρ) (qAut σ)
        | 1 => q3 (qAut σ) (qAut (RingEquiv.refl F)) (qAut ρ)
        | 2 => q3 (qAut ρ) (qAut σ) (qAut (RingEquiv.refl F))
        | 3 => q3 (qAut (RingEquiv.refl F)) (qAut σ) (qAut ρ)
        | 4 => q3 (qAut ρ) (qAut (RingEquiv.refl F)) (qAut σ)
        | 5 => q3 (qAut σ) (qAut ρ) (qAut (RingEquiv.refl F))
      let a : Fin 6 → F := fun r ↦ match r with
        | 0 => sk.m 1 * sk.n 2
        | 1 => sk.m 2 * sk.n 0
        | 2 => sk.m 0 * sk.n 1
        | 3 => -(sk.m 2 * sk.n 1)
        | 4 => -(sk.m 0 * sk.n 2)
        | 5 => -(sk.m 1 * sk.n 0)
      have hXinj : Function.Injective X := by
        intro u v huv
        have h0 := congr_fun huv 0; have h1 := congr_fun huv 1; have h2 := congr_fun huv 2
        fin_cases u <;> fin_cases v <;> simp only [X, q3_zero, q3_one, q3_two] at h0 h1 h2 ⊢
        all_goals first
          | exact absurd h0 (qAut_eq_iff.not.mpr (fun h ↦ hρ h.symm))
          | exact absurd h0 (qAut_eq_iff.not.mpr (fun h ↦ hσ h.symm))
          | exact absurd h0 (qAut_eq_iff.not.mpr hρ)
          | exact absurd h0 (qAut_eq_iff.not.mpr hρσ)
          | exact absurd h0 (qAut_eq_iff.not.mpr hσ)
          | exact absurd h0 (qAut_eq_iff.not.mpr (fun h ↦ hρσ h.symm))
          | exact absurd h1 (qAut_eq_iff.not.mpr hρ)
          | exact absurd h1 (qAut_eq_iff.not.mpr (fun h ↦ hρ h.symm))
          | exact absurd h1 (qAut_eq_iff.not.mpr hσ)
          | exact absurd h1 (qAut_eq_iff.not.mpr (fun h ↦ hσ h.symm))
          | exact absurd h1 (qAut_eq_iff.not.mpr hρσ)
          | exact absurd h1 (qAut_eq_iff.not.mpr (fun h ↦ hρσ h.symm))
      have heval : ∀ c : Fin 3 → F,
          ∑ r : Fin 6, a r * (∏ s : Fin 3, autQuotEval (X r s) (c s)) = 0 := by
        intro c
        have hd := hdet c
        rw [det_of_rows] at hd
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hMdiag, hNdiag, ite_mul,
          zero_mul, ↓reduceIte, zero_ne_one, Fin.isValue, Fin.reduceEq, add_zero, zero_add] at hd
        rw [Fin.sum_univ_six]
        simp only [Fin.prod_univ_three, X, a, q3_zero, q3_one, q3_two, autQuotEval_qAut,
          RingEquiv.refl_apply]
        linear_combination hd
      have ha0 := (fin_sum_autQuotEval_eq_zero_iff hXinj).mp heval
      intro i j k hij hik hjk
      simp only [hρ, ↓reduceIte]
      fin_cases i <;> fin_cases j <;> fin_cases k <;> simp at hij hik hjk
      · exact ha0 2
      · exact neg_eq_zero.mp (by simpa [a] using ha0 4)
      · exact neg_eq_zero.mp (by simpa [a] using ha0 5)
      · exact ha0 0
      · exact ha0 1
      · exact neg_eq_zero.mp (by simpa [a] using ha0 3)
  have hone : ∃ k₀ : Fin 3, ∀ j : Fin 3, j ≠ k₀ → sk.n j = 0 := by
    by_contra! hall
    by_cases hρ : ρ = RingEquiv.refl F
    · subst hρ
      have hmeq : sk.m 0 = sk.m 1 ∧ sk.m 1 = sk.m 2 := by
        by_cases hn0 : sk.n 0 = 0
        · obtain ⟨j, hj0, hnj⟩ := hall 0
          fin_cases j <;> simp at hj0
          · have h2 := hm_mul_n 2 0 1 (by decide) (by decide) (by decide)
            have h1' : sk.n 2 ≠ 0 := by
              obtain ⟨k, hk1, hnk⟩ := hall 1
              fin_cases k <;> simp_all
            have h01 := hm_mul_n 0 1 2 (by decide) (by decide) (by decide)
            simp only [↓reduceIte] at h2 h01
            have hm01 : sk.m 0 = sk.m 1 :=
              (sub_eq_zero.mp ((mul_eq_zero.mp h01).resolve_right h1')).symm
            have hm20 : sk.m 0 = sk.m 2 :=
              sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_right hnj)
            exact ⟨hm01, hm01.symm.trans hm20⟩
          · have h2 := hm_mul_n 1 0 2 (by decide) (by decide) (by decide)
            have h1' : sk.n 1 ≠ 0 := by
              obtain ⟨k, hk2, hnk⟩ := hall 2
              fin_cases k <;> simp_all
            have h02 := hm_mul_n 0 2 1 (by decide) (by decide) (by decide)
            simp only [↓reduceIte] at h2 h02
            have he1 : sk.m 0 = sk.m 1 :=
              sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_right hnj)
            have he2 : sk.m 2 = sk.m 0 :=
              sub_eq_zero.mp ((mul_eq_zero.mp h02).resolve_right h1')
            exact ⟨he1, he1.symm.trans he2.symm⟩
        · obtain ⟨j, hj0, hnj⟩ := hall 0
          have h12 := hm_mul_n 1 2 0 (by decide) (by decide) (by decide)
          simp only [↓reduceIte] at h12
          have hm12 : sk.m 1 = sk.m 2 :=
            (sub_eq_zero.mp ((mul_eq_zero.mp h12).resolve_right hn0)).symm
          fin_cases j <;> simp at hj0
          · have h20 := hm_mul_n 2 0 1 (by decide) (by decide) (by decide)
            simp only [↓reduceIte] at h20
            have hm02 : sk.m 0 = sk.m 2 :=
              sub_eq_zero.mp ((mul_eq_zero.mp h20).resolve_right hnj)
            exact ⟨hm02.trans hm12.symm, hm12⟩
          · have h01 := hm_mul_n 0 1 2 (by decide) (by decide) (by decide)
            simp only [↓reduceIte] at h01
            have hm01 : sk.m 0 = sk.m 1 :=
              (sub_eq_zero.mp ((mul_eq_zero.mp h01).resolve_right hnj)).symm
            exact ⟨hm01, hm12⟩
      have hMall : ∀ x : Fin 3 → F, M.mulVec (fun i ↦ RingEquiv.refl F (x i)) ∈ F ∙ x := by
        intro x
        rw [Submodule.mem_span_singleton]
        refine ⟨sk.m 0, ?_⟩
        ext i
        fin_cases i <;> simp [Matrix.mulVec, dotProduct, hMdiag, hmeq.1, hmeq.2]
      have hNall : ∀ x : Fin 3 → F, N.mulVec (fun i ↦ σ (x i)) ∈ F ∙ x :=
        fun x ↦ (hiff x).mp (hMall x)
      exact hN0 (eq_zero_of_forall_mulVec_mem_span_singleton (by omega) hσ N hNall)
    · have hexM : ∃ i₀ : Fin 3, sk.m i₀ ≠ 0 := by
        by_contra! hm0
        apply hM0; ext i j; by_cases hij : i = j <;> simp [hMdiag, hij, hm0]
      obtain ⟨i₀, hi₀⟩ := hexM
      obtain ⟨j, hj0, hnj⟩ := hall i₀
      have hk_other : ∃ k : Fin 3, k ≠ i₀ ∧ k ≠ j := by
        fin_cases i₀ <;> fin_cases j <;> simp at hj0
        · exact ⟨2, by decide, by decide⟩
        · exact ⟨1, by decide, by decide⟩
        · exact ⟨2, by decide, by decide⟩
        · exact ⟨0, by decide, by decide⟩
        · exact ⟨1, by decide, by decide⟩
        · exact ⟨0, by decide, by decide⟩
      obtain ⟨k, hki, hkj⟩ := hk_other
      have h := hm_mul_n i₀ j k hj0.symm hki.symm hkj.symm
      simp only [hρ, ↓reduceIte] at h
      exact hnj ((mul_eq_zero.mp h).resolve_left hi₀)
  obtain ⟨k₀, hk₀⟩ := hone
  refine rank_eq_one_of_cols_mem_span hN0 (v := Pi.single k₀ 1) fun j ↦ ?_
  rw [Submodule.mem_span_singleton]
  by_cases hjk : j = k₀
  · subst hjk
    refine ⟨sk.n j, ?_⟩
    ext i
    by_cases hij : i = j <;> simp [hNdiag, hij]
  · refine ⟨0, ?_⟩
    ext i
    by_cases hij : i = j
    · subst hij; simp [hNdiag, hk₀ i hjk]
    · simp [hNdiag, hij]

private lemma rank_eq_one_of_two_cols_zero_norm {ρ σ : F ≃+* F} (hρσ : ρ ≠ σ)
    (hσ : σ ≠ RingEquiv.refl F) {M N : Matrix (Fin 3) (Fin 3) F} (hN0 : N ≠ 0)
    (hspan : ∀ x : Fin 3 → F,
      Submodule.span F {x, M.mulVec (fun i ↦ ρ (x i))} =
        Submodule.span F {x, N.mulVec (fun i ↦ σ (x i))})
    (sk : MatrixSkeleton M N) (hr0 : sk.R 1 0 ≠ 0) (hr20 : sk.R 2 0 = 0)
    (hcol1 : ∀ i : Fin 3, sk.R i 1 = 0) (hcol2 : ∀ i : Fin 3, sk.R i 2 = 0) :
    N.rank = 1 := by
  classical
  have hdet := det_cols_eq_zero_of_span_eq hspan
  have hμ0 : sk.μ 0 ≠ 0 := (sk.col_ne_zero_iff_μ 0).mp ⟨1, hr0⟩
  have hν0 : sk.ν 0 ≠ 0 := (sk.col_ne_zero_iff_ν 0).mp ⟨1, hr0⟩
  have hMcol : ∀ i j : Fin 3, M i j =
      if i = j then sk.m i else if i = 1 ∧ j = 0 then sk.R 1 0 * sk.μ 0 else 0 := by
    intro i j
    rw [sk.eq_M]
    fin_cases i <;> fin_cases j <;> simp [hr20, hcol1, hcol2]
  have hNcol : ∀ i j : Fin 3, N i j =
      if i = j then sk.n i else if i = 1 ∧ j = 0 then sk.R 1 0 * sk.ν 0 else 0 := by
    intro i j
    rw [sk.eq_N]
    fin_cases i <;> fin_cases j <;> simp [hr20, hcol1, hcol2]
  have hn0_or_hn1 : sk.n 2 = 0 ∧ (sk.n 0 = 0 ∨ sk.n 1 = 0) := by
    by_cases hρ : ρ = RingEquiv.refl F
    · subst hρ
      let X : Fin 5 → Fin 3 → AutQuotMonoid F := fun r ↦ match r with
        | 0 => q3 (qAut (RingEquiv.refl F) + qAut (RingEquiv.refl F)) 0 (qAut σ)
        | 1 => q3 (qAut (RingEquiv.refl F)) (qAut (RingEquiv.refl F)) (qAut σ)
        | 2 => q3 (qAut σ) (qAut (RingEquiv.refl F)) (qAut (RingEquiv.refl F))
        | 3 => q3 (qAut (RingEquiv.refl F)) (qAut σ) (qAut (RingEquiv.refl F))
        | 4 => q3 (qAut (RingEquiv.refl F) + qAut σ) 0 (qAut (RingEquiv.refl F))
      let a : Fin 5 → F := fun r ↦ match r with
        | 0 => sk.R 1 0 * sk.μ 0 * sk.n 2
        | 1 => (sk.m 1 - sk.m 0) * sk.n 2
        | 2 => (sk.m 2 - sk.m 1) * sk.n 0
        | 3 => (sk.m 0 - sk.m 2) * sk.n 1
        | 4 => (sk.m 0 - sk.m 2) * sk.R 1 0 * sk.ν 0 - sk.R 1 0 * sk.μ 0 * sk.n 0
      have hXinj : Function.Injective X := by
        intro u v huv
        have h0 := congr_fun huv 0; have h1 := congr_fun huv 1; have h2 := congr_fun huv 2
        fin_cases u <;> fin_cases v <;> simp only [X, q3_zero, q3_one, q3_two] at h0 h1 h2 ⊢
        all_goals first
          | exact absurd h1 (qAut_ne_zero _).symm
          | exact absurd h1.symm (qAut_ne_zero _).symm
          | exact absurd h2 (qAut_eq_iff.not.mpr hσ.symm)
          | exact absurd h2 (qAut_eq_iff.not.mpr hσ)
          | exact absurd h0 (qAut_eq_iff.not.mpr hσ)
          | exact absurd h0 (qAut_eq_iff.not.mpr hσ.symm)
      have heval : ∀ c : Fin 3 → F,
          ∑ r : Fin 5, a r * (∏ s : Fin 3, autQuotEval (X r s) (c s)) = 0 := by
        intro c
        have hd := hdet c
        rw [det_of_rows] at hd
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, RingEquiv.refl_apply, hMcol,
          hNcol, ↓reduceIte, zero_ne_one, Fin.isValue, Fin.reduceEq, true_and, false_and] at hd
        rw [Fin.sum_univ_five]
        simp only [Fin.prod_univ_three, X, a, q3_zero, q3_one, q3_two, autQuotEval_add,
          autQuotEval_qAut, autQuotEval_zero, RingEquiv.refl_apply, mul_one]
        linear_combination hd
      have ha0 := (fin_sum_autQuotEval_eq_zero_iff hXinj).mp heval
      have hn2 : sk.n 2 = 0 :=
        (mul_eq_zero.mp (by simpa [a] using ha0 0)).resolve_left (mul_ne_zero hr0 hμ0)
      refine ⟨hn2, ?_⟩
      by_cases hn1 : sk.n 1 = 0
      · exact Or.inr hn1
      · have hm02 : sk.m 0 = sk.m 2 :=
          sub_eq_zero.mp ((mul_eq_zero.mp (by simpa [a] using ha0 3)).resolve_right hn1)
        have h4 : (sk.m 0 - sk.m 2) * sk.R 1 0 * sk.ν 0 - sk.R 1 0 * sk.μ 0 * sk.n 0 = 0 :=
          ha0 4
        rw [hm02, sub_self, zero_mul, zero_mul, zero_sub, neg_eq_zero] at h4
        exact Or.inl ((mul_eq_zero.mp h4).resolve_left (mul_ne_zero hr0 hμ0))
    · let X : Fin 9 → Fin 3 → AutQuotMonoid F := fun r ↦ match r with
        | 0 => q3 (qAut (RingEquiv.refl F) + qAut ρ) 0 (qAut σ)
        | 1 => q3 (qAut (RingEquiv.refl F) + qAut σ) 0 (qAut ρ)
        | 2 => q3 (qAut ρ + qAut σ) 0 (qAut (RingEquiv.refl F))
        | 3 => q3 (qAut (RingEquiv.refl F)) (qAut ρ) (qAut σ)
        | 4 => q3 (qAut ρ) (qAut (RingEquiv.refl F)) (qAut σ)
        | 5 => q3 (qAut σ) (qAut ρ) (qAut (RingEquiv.refl F))
        | 6 => q3 (qAut σ) (qAut (RingEquiv.refl F)) (qAut ρ)
        | 7 => q3 (qAut ρ) (qAut σ) (qAut (RingEquiv.refl F))
        | 8 => q3 (qAut (RingEquiv.refl F)) (qAut σ) (qAut ρ)
      let a : Fin 9 → F := fun r ↦ match r with
        | 0 => sk.R 1 0 * sk.μ 0 * sk.n 2
        | 1 => -(sk.R 1 0 * sk.m 2 * sk.ν 0)
        | 2 => sk.R 1 0 * (sk.m 0 * sk.ν 0 - sk.μ 0 * sk.n 0)
        | 3 => sk.m 1 * sk.n 2
        | 4 => -(sk.m 0 * sk.n 2)
        | 5 => -(sk.m 1 * sk.n 0)
        | 6 => sk.m 2 * sk.n 0
        | 7 => sk.m 0 * sk.n 1
        | 8 => -(sk.m 2 * sk.n 1)
      have hXinj : Function.Injective X := by
        intro u v huv
        have h0 := congr_fun huv 0; have h1 := congr_fun huv 1; have h2 := congr_fun huv 2
        fin_cases u <;> fin_cases v <;> simp only [X, q3_zero, q3_one, q3_two] at h0 h1 h2 ⊢
        all_goals first
          | exact absurd h1 (qAut_ne_zero _).symm
          | exact absurd h1.symm (qAut_ne_zero _).symm
          | exact absurd h2 (qAut_eq_iff.not.mpr hρ)
          | exact absurd h2 (qAut_eq_iff.not.mpr (fun h ↦ hρ h.symm))
          | exact absurd h2 (qAut_eq_iff.not.mpr hσ)
          | exact absurd h2 (qAut_eq_iff.not.mpr (fun h ↦ hσ h.symm))
          | exact absurd h2 (qAut_eq_iff.not.mpr hρσ)
          | exact absurd h2 (qAut_eq_iff.not.mpr (fun h ↦ hρσ h.symm))
          | exact absurd h0 (qAut_eq_iff.not.mpr hρ)
          | exact absurd h0 (qAut_eq_iff.not.mpr (fun h ↦ hρ h.symm))
          | exact absurd h0 (qAut_eq_iff.not.mpr hσ)
          | exact absurd h0 (qAut_eq_iff.not.mpr (fun h ↦ hσ h.symm))
          | exact absurd h0 (qAut_eq_iff.not.mpr hρσ)
          | exact absurd h0 (qAut_eq_iff.not.mpr (fun h ↦ hρσ h.symm))
      have heval : ∀ c : Fin 3 → F,
          ∑ r : Fin 9, a r * (∏ s : Fin 3, autQuotEval (X r s) (c s)) = 0 := by
        intro c
        have hd := hdet c
        rw [det_of_rows] at hd
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hMcol, hNcol, ↓reduceIte,
          zero_ne_one, Fin.isValue, Fin.reduceEq, true_and, false_and] at hd
        have huniv9 : (Finset.univ : Finset (Fin 9)) = {0, 1, 2, 3, 4, 5, 6, 7, 8} := by decide
        rw [huniv9]
        simp only [Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_self,
          not_false_eq_true, Finset.sum_insert, Finset.sum_singleton, Fin.prod_univ_three,
          X, a, q3_zero, q3_one, q3_two, autQuotEval_add, autQuotEval_qAut, autQuotEval_zero,
          RingEquiv.refl_apply, mul_one]
        linear_combination hd
      have ha0 := (fin_sum_autQuotEval_eq_zero_iff hXinj).mp heval
      have hn2 : sk.n 2 = 0 :=
        (mul_eq_zero.mp (by simpa [a] using ha0 0)).resolve_left (mul_ne_zero hr0 hμ0)
      refine ⟨hn2, ?_⟩
      by_cases hm0 : sk.m 0 = 0
      · have h2 := (mul_eq_zero.mp (by simpa [a] using ha0 2)).resolve_left hr0
        rw [hm0, zero_mul, zero_sub, neg_eq_zero] at h2
        exact Or.inl ((mul_eq_zero.mp h2).resolve_left hμ0)
      · exact Or.inr ((mul_eq_zero.mp (by simpa [a] using ha0 7)).resolve_left hm0)
  rcases hn0_or_hn1 with ⟨hn2, hn0 | hn1⟩
  · refine rank_eq_one_of_cols_mem_span hN0 (v := Pi.single 1 1) fun j ↦ ?_
    rw [Submodule.mem_span_singleton]
    fin_cases j
    · refine ⟨sk.R 1 0 * sk.ν 0, ?_⟩; ext i; fin_cases i <;> simp [hNcol, hn0]
    · refine ⟨sk.n 1, ?_⟩; ext i; fin_cases i <;> simp [hNcol]
    · refine ⟨0, ?_⟩; ext i; fin_cases i <;> simp [hNcol, hn2]
  · refine rank_eq_one_of_cols_mem_span hN0 (v := fun i ↦ N i 0) fun j ↦ ?_
    rw [Submodule.mem_span_singleton]
    fin_cases j
    · exact ⟨1, by simp⟩
    · refine ⟨0, ?_⟩; ext i; fin_cases i <;> simp [hNcol, hn1]
    · refine ⟨0, ?_⟩; ext i; fin_cases i <;> simp [hNcol, hn2]

/-- Two-null-column rigidity: if `sk.R` is nonzero in column `k` and zero in the remaining two
columns, then `N.rank = 1`. -/
theorem rank_eq_one_of_two_cols_zero {ρ σ : F ≃+* F} (hρσ : ρ ≠ σ)
    (hσ : σ ≠ RingEquiv.refl F) {M N : Matrix (Fin 3) (Fin 3) F} (hN0 : N ≠ 0)
    (hspan : ∀ x : Fin 3 → F,
      Submodule.span F {x, M.mulVec (fun i ↦ ρ (x i))} =
        Submodule.span F {x, N.mulVec (fun i ↦ σ (x i))})
    (sk : MatrixSkeleton M N) {k : Fin 3} (hk : ∃ i : Fin 3, sk.R i k ≠ 0)
    (hzero : ∀ j : Fin 3, j ≠ k → ∀ i : Fin 3, sk.R i j = 0) :
    N.rank = 1 := by
  let π : Equiv.Perm (Fin 3) := Equiv.swap 0 k
  rw [← permMat_rank π N]
  let N' := permMat π N
  let sk' := permSkeleton π sk
  have hspan' := permMat_span_eq hspan π
  have hN0' := permMat_ne_zero π hN0
  have hcol0 : ∃ i : Fin 3, sk'.R i 0 ≠ 0 := by
    obtain ⟨i, hi⟩ := hk
    exact ⟨π.symm i, by
      change sk.R (π (π.symm i)) (π 0) ≠ 0
      simpa [π] using hi⟩
  have hcol1 : ∀ i : Fin 3, sk'.R i 1 = 0 := fun i ↦
    hzero (π 1) (fun h ↦ (by decide : (1 : Fin 3) ≠ 0)
      (π.injective (h.trans (Equiv.swap_apply_left 0 k).symm))) (π i)
  have hcol2 : ∀ i : Fin 3, sk'.R i 2 = 0 := fun i ↦
    hzero (π 2) (fun h ↦ (by decide : (2 : Fin 3) ≠ 0)
      (π.injective (h.trans (Equiv.swap_apply_left 0 k).symm))) (π i)
  by_cases hr10 : sk'.R 1 0 = 0
  · let τ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
    rw [← permMat_rank τ N']
    let sk'' := permSkeleton τ sk'
    have hτ0 : τ 0 = 0 := by decide
    have hτ1 : τ 1 = 2 := by decide
    have hτ2 : τ 2 = 1 := by decide
    have hr20' : sk''.R 1 0 ≠ 0 := by
      obtain ⟨i, hi⟩ := hcol0
      have hi0 : i ≠ 0 := fun h ↦ by subst h; exact hi (sk'.diag_zero 0)
      have hi1 : i ≠ 1 := fun h ↦ by subst h; exact hi hr10
      have hi2 : i = 2 := by fin_cases i <;> simp_all
      subst hi2
      change sk'.R (τ 1) (τ 0) ≠ 0
      rw [hτ1, hτ0]
      exact hi
    have hr10' : sk''.R 2 0 = 0 := by
      change sk'.R (τ 2) (τ 0) = 0
      rw [hτ2, hτ0]
      exact hr10
    have hcol1' : ∀ i : Fin 3, sk''.R i 1 = 0 := fun i ↦ by
      change sk'.R (τ i) (τ 1) = 0
      rw [hτ1]; exact hcol2 (τ i)
    have hcol2' : ∀ i : Fin 3, sk''.R i 2 = 0 := fun i ↦ by
      change sk'.R (τ i) (τ 2) = 0
      rw [hτ2]; exact hcol1 (τ i)
    exact rank_eq_one_of_two_cols_zero_norm hρσ hσ (permMat_ne_zero τ hN0')
      (permMat_span_eq hspan' τ) sk'' hr20' hr10' hcol1' hcol2'
  · by_cases hr20 : sk'.R 2 0 = 0
    · exact rank_eq_one_of_two_cols_zero_norm hρσ hσ hN0' hspan' sk' hr10 hr20 hcol1 hcol2
    · have hdet' := det_cols_eq_zero_of_span_eq hspan'
      have hμ0 : sk'.μ 0 ≠ 0 := (sk'.col_ne_zero_iff_μ 0).mp hcol0
      have hM' : ∀ i j : Fin 3, (permMat π M) i j = if i = j then sk'.m i else
          if j = 0 then sk'.R i 0 * sk'.μ 0 else 0 := fun i j ↦ by
        rw [sk'.eq_M]; fin_cases i <;> fin_cases j <;> simp [hcol1, hcol2]
      have hN' : ∀ i j : Fin 3, (permMat π N) i j = if i = j then sk'.n i else
          if j = 0 then sk'.R i 0 * sk'.ν 0 else 0 := fun i j ↦ by
        rw [sk'.eq_N]; fin_cases i <;> fin_cases j <;> simp [hcol1, hcol2]
      have hn1 : sk'.n 1 = 0 := by
        let X : Fin 3 → Fin 2 → AutQuotMonoid F := fun r ↦ match r with
          | 0 => q2 (qAut (RingEquiv.refl F) + qAut ρ) (qAut σ)
          | 1 => q2 (qAut (RingEquiv.refl F) + qAut σ) (qAut ρ)
          | 2 => q2 (qAut ρ + qAut σ) (qAut (RingEquiv.refl F))
        let a : Fin 3 → F := fun r ↦ match r with
          | 0 => -(sk'.R 2 0 * sk'.μ 0 * sk'.n 1)
          | 1 => sk'.R 2 0 * sk'.m 1 * sk'.ν 0
          | 2 => sk'.R 2 0 * (sk'.μ 0 * sk'.n 0 - sk'.m 0 * sk'.ν 0)
        have heval : ∀ c : Fin 2 → F,
            ∑ r : Fin 3, a r * (∏ s : Fin 2, autQuotEval (X r s) (c s)) = 0 := by
          intro c
          have hd := hdet' (v3 (c 0) (c 1) 0)
          rw [det_of_rows] at hd
          simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, v3_zero, v3_one, v3_two,
            hM', hN', ↓reduceIte, zero_ne_one, Fin.isValue, Fin.reduceEq, map_zero, mul_zero,
            add_zero] at hd
          rw [Fin.sum_univ_three]
          simp only [Fin.prod_univ_two, X, a, q2_zero, q2_one, autQuotEval_add, autQuotEval_qAut,
            RingEquiv.refl_apply]
          linear_combination hd
        have ha0 := eq_zero_of_sum_autQuotEval_eq_zero_at_unique_type X a (i₀ := 0) (fun j hj ↦ by
          induction j using fin3_cases
          · exact absurd rfl hj
          · intro heq; have h1 := congr_fun heq 1; simp [X, q2_one, qAut_eq_iff, hρσ] at h1
          · intro heq; have h1 := congr_fun heq 1; simp [X, q2_one, qAut_eq_iff, hσ.symm] at h1)
          heval
        dsimp only [a] at ha0
        have hmul := neg_eq_zero.mp ha0
        exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero hr20 hμ0)
      have hn2 : sk'.n 2 = 0 := by
        let X : Fin 3 → Fin 2 → AutQuotMonoid F := fun r ↦ match r with
          | 0 => q2 (qAut (RingEquiv.refl F) + qAut ρ) (qAut σ)
          | 1 => q2 (qAut (RingEquiv.refl F) + qAut σ) (qAut ρ)
          | 2 => q2 (qAut ρ + qAut σ) (qAut (RingEquiv.refl F))
        let a : Fin 3 → F := fun r ↦ match r with
          | 0 => sk'.R 1 0 * sk'.μ 0 * sk'.n 2
          | 1 => -(sk'.R 1 0 * sk'.m 2 * sk'.ν 0)
          | 2 => sk'.R 1 0 * (sk'.m 0 * sk'.ν 0 - sk'.μ 0 * sk'.n 0)
        have heval : ∀ c : Fin 2 → F,
            ∑ r : Fin 3, a r * (∏ s : Fin 2, autQuotEval (X r s) (c s)) = 0 := by
          intro c
          have hd := hdet' (v3 (c 0) 0 (c 1))
          rw [det_of_rows] at hd
          simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, v3_zero, v3_one, v3_two,
            hM', hN', ↓reduceIte, zero_ne_one, Fin.isValue, Fin.reduceEq, map_zero, mul_zero,
            add_zero, zero_mul] at hd
          rw [Fin.sum_univ_three]
          simp only [Fin.prod_univ_two, X, a, q2_zero, q2_one, autQuotEval_add, autQuotEval_qAut,
            RingEquiv.refl_apply]
          linear_combination hd
        have ha0 := eq_zero_of_sum_autQuotEval_eq_zero_at_unique_type X a (i₀ := 0) (fun j hj ↦ by
          induction j using fin3_cases
          · exact absurd rfl hj
          · intro heq; have h1 := congr_fun heq 1; simp [X, q2_one, qAut_eq_iff, hρσ] at h1
          · intro heq; have h1 := congr_fun heq 1; simp [X, q2_one, qAut_eq_iff, hσ.symm] at h1)
          heval
        dsimp only [a] at ha0
        exact (mul_eq_zero.mp ha0).resolve_left (mul_ne_zero hr10 hμ0)
      refine rank_eq_one_of_cols_mem_span hN0' (v := fun i ↦ N' i 0) fun j ↦ ?_
      fin_cases j
      · exact Submodule.mem_span_singleton_self _
      · rw [Submodule.mem_span_singleton]
        refine ⟨0, ?_⟩; ext i
        simp only [Pi.smul_apply, smul_eq_mul, zero_mul]
        change 0 = (permMat π N) i 1
        rw [hN']
        fin_cases i <;> simp [hn1]
      · rw [Submodule.mem_span_singleton]
        refine ⟨0, ?_⟩; ext i
        simp only [Pi.smul_apply, smul_eq_mul, zero_mul]
        change 0 = (permMat π N) i 2
        rw [hN']
        fin_cases i <;> simp [hn2]

end CaseTwo

end Papers.arxiv_2306_17079
