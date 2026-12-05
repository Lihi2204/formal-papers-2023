module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George A. Elliott, Qingzhai Fan, Xiaochun
   Fang, "Non unital generalized tracially approximated C*-algebras", arXiv:2310.12548,
   https://arxiv.org/abs/2310.12548. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.CStarAlgebra.Hereditary
public import PaperLib.Analysis.OperatorAlgebraClassification.CuntzComparison.CutDown
public import Papers.arxiv_2310_12548.CuntzCalculus
public import Papers.arxiv_2310_12548.Defs

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Projection
import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# Matrix Stabilization, Block Flattening, and Subalgebra Matrix Embeddings

Provides matrix-level Cuntz comparison identities for `padToMatrix`, `blockDiagMatrix`,
`repeatBlockMatrix`, block flattening $\mathrm{M}_k(\mathrm{M}_n(A)) \simeq_{\star}
\mathrm{M}_{kn}(A)$, and subalgebra matrix inclusions $\mathrm{M}_k(B) \to^{\star}
\mathrm{M}_k(E)$, supporting the $\mathrm{M}_\infty(A)_+$ calculations in Section 3 of
George A. Elliott, Qingzhai Fan, and Xiaochun Fang, *Non unital generalized tracially
approximated $C^*$-algebras* (`arXiv:2310.12548`).

## Main declarations

- `Papers.arxiv_2310_12548.padToMatrix_cuntzSubequiv`
- `Papers.arxiv_2310_12548.blockDiagMatrix_cuntzSubequiv`
- `Papers.arxiv_2310_12548.repeatBlockMatrix_cuntzSubequiv`
- `Papers.arxiv_2310_12548.padToMatrix_repeatBlockMatrix_cuntzEquiv`
- `Papers.arxiv_2310_12548.repeatBlockMatrix_add_cuntzEquiv`
- `Papers.arxiv_2310_12548.repeatBlockMatrix_mul_cuntzEquiv`
- `Papers.arxiv_2310_12548.flattenEquiv`
- `Papers.arxiv_2310_12548.mapMatrixSubalgebraHom`

## Source correspondence

- `main.tex` (`arXiv:2310.12548`):
  - Stabilized Cuntz semigroup arithmetic in $\mathrm{M}_\infty(A)_+$ used in Section 2 and
    Theorem 3.4.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

open WithCStarModule
open scoped CStarAlgebra ComplexOrder Matrix NNReal

namespace Papers.arxiv_2310_12548

section PaddingAndBlocks

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- Upper-left zero-padding preserves positivity. -/
theorem padToMatrix_nonneg {n N : ℕ} (hnN : n ≤ N)
    {a : CStarMatrix (Fin n) (Fin n) A} (ha : 0 ≤ a) :
    0 ≤ padToMatrix N a := by
  rw [CStarMatrix.nonneg_iff_forall_sum_nonneg] at ha ⊢
  intro v
  let v₀ : Fin n → A := fun i ↦ v ⟨i.1, Nat.lt_of_lt_of_le i.2 hnN⟩
  have hsum :
      (∑ i : Fin N, ∑ j : Fin N, star (v i) * padToMatrix N a i j * v j) =
        ∑ i : Fin n, ∑ j : Fin n, star (v₀ i) * a i j * v₀ j := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnN
    rw [Fin.sum_univ_add]
    have hrest :
        (∑ i : Fin k, ∑ j : Fin (n + k),
          star (v (Fin.natAdd n i)) * padToMatrix (n + k) a (Fin.natAdd n i) j * v j) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by
        simp [padToMatrix_apply, Fin.natAdd]
    rw [hrest, add_zero]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Fin.sum_univ_add]
    have hrest2 :
        (∑ j : Fin k,
          star (v (Fin.castAdd k i)) *
            padToMatrix (n + k) a (Fin.castAdd k i) (Fin.natAdd n j) *
            v (Fin.natAdd n j)) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by simp [padToMatrix_apply, Fin.castAdd, Fin.natAdd]
    rw [hrest2, add_zero]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [padToMatrix_apply, v₀, Fin.castAdd, Fin.castLE]
  rw [hsum]
  exact ha v₀

omit [PartialOrder A] [StarOrderedRing A] in
/-- Iterated upper-left padding collapses to a single padding. -/
theorem padToMatrix_padToMatrix {n m N : ℕ} (hnm : n ≤ m)
    (a : CStarMatrix (Fin n) (Fin n) A) :
    padToMatrix N (padToMatrix m a) = padToMatrix N a := by
  ext i j
  by_cases hin : i.1 < n <;> by_cases hjn : j.1 < n
  · have him : i.1 < m := Nat.lt_of_lt_of_le hin hnm
    have hjm : j.1 < m := Nat.lt_of_lt_of_le hjn hnm
    simp [padToMatrix_apply, hin, hjn, him, hjm]
  · by_cases hjm : j.1 < m <;> simp [padToMatrix_apply, hin, hjn, hjm]
  · by_cases him : i.1 < m <;> simp [padToMatrix_apply, hin, him]
  · by_cases him : i.1 < m <;> simp [padToMatrix_apply, hin, him]

omit [PartialOrder A] [StarOrderedRing A] in
/-- Upper-left padding is multiplicative. -/
theorem padToMatrix_mul {n N : ℕ} (hnN : n ≤ N)
    (a b : CStarMatrix (Fin n) (Fin n) A) :
    padToMatrix N (a * b) = padToMatrix N a * padToMatrix N b := by
  ext i j
  by_cases hi : i.1 < n <;> by_cases hj : j.1 < n
  · simp only [padToMatrix_apply, CStarMatrix.mul_apply, hi, hj, ↓reduceDIte]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnN
    rw [Fin.sum_univ_add]
    have hrest :
        (∑ r : Fin k,
          (if h : (Fin.natAdd n r).1 < n then a ⟨i.1, hi⟩ ⟨(Fin.natAdd n r).1, h⟩ else 0) *
          (if h : (Fin.natAdd n r).1 < n then b ⟨(Fin.natAdd n r).1, h⟩ ⟨j.1, hj⟩ else 0)) = 0 :=
      Finset.sum_eq_zero fun r _ ↦ by simp [Fin.natAdd]
    rw [hrest, add_zero]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp [Fin.castAdd]
  · simp [padToMatrix_apply, CStarMatrix.mul_apply, hi, hj]
  · simp [padToMatrix_apply, CStarMatrix.mul_apply, hi, hj]
  · simp [padToMatrix_apply, CStarMatrix.mul_apply, hi, hj]

omit [PartialOrder A] [StarOrderedRing A] in
/-- Upper-left padding commutes with `*`. -/
theorem padToMatrix_star {n N : ℕ}
    (a : CStarMatrix (Fin n) (Fin n) A) :
    padToMatrix N (star a) = star (padToMatrix N a) := by
  ext i j
  simp only [padToMatrix_apply, CStarMatrix.star_apply]
  split_ifs <;> simp

/-- Upper-left padding does not increase operator norm. -/
theorem padToMatrix_norm_le {n N : ℕ} (hnN : n ≤ N)
    (a : CStarMatrix (Fin n) (Fin n) A) :
    ‖padToMatrix N a‖ ≤ ‖a‖ := by
  rw [CStarMatrix.norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
  let v₀ : C⋆ᵐᵒᵈ(A, Fin n → A) :=
    (WithCStarModule.equiv A (Fin n → A)).symm fun j : Fin n ↦ v ⟨j.1, Nat.lt_of_lt_of_le j.2 hnN⟩
  have hv₀ : ‖v₀‖ ≤ ‖v‖ := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnN
    refine abs_le_of_sq_le_sq' ?_ (norm_nonneg v) |>.2
    rw [WithCStarModule.pi_norm_sq, WithCStarModule.pi_norm_sq]
    refine CStarAlgebra.norm_le_norm_of_le_of_nonneg ?_
      (Finset.sum_nonneg fun _ _ ↦ CStarModule.inner_self_nonneg)
    rw [Fin.sum_univ_add]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ CStarModule.inner_self_nonneg)
  have happly : ∀ i : Fin N,
      CStarMatrix.toCLM (padToMatrix N a) v i =
        if hi : i.1 < n then CStarMatrix.toCLM a v₀ ⟨i.1, hi⟩ else 0 := by
    intro i
    by_cases hi : i.1 < n
    · simp only [hi, ↓reduceDIte, CStarMatrix.toCLM_apply_eq_sum, padToMatrix_apply,
        WithCStarModule.equiv_symm_pi_apply]
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnN
      rw [Fin.sum_univ_add]
      have hrest :
          (∑ j : Fin k,
            v (Fin.natAdd n j) *
              if h : (Fin.natAdd n j).1 < n then
                a ⟨(Fin.natAdd n j).1, h⟩ ⟨i.1, hi⟩ else 0) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by simp [Fin.natAdd]
      rw [hrest, add_zero]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [v₀, Fin.castAdd, Fin.castLE, WithCStarModule.equiv_symm_pi_apply]
    · simp [hi, CStarMatrix.toCLM_apply_eq_sum, padToMatrix_apply,
        WithCStarModule.equiv_symm_pi_apply]
  refine abs_le_of_sq_le_sq' ?_ (mul_nonneg (norm_nonneg _) (norm_nonneg v)) |>.2
  rw [WithCStarModule.pi_norm_sq]
  simp_rw [happly]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnN
  rw [Fin.sum_univ_add]
  have hrest :
      (∑ i : Fin k,
        inner A
          (if hi : (Fin.natAdd n i).1 < n then
            CStarMatrix.toCLM a v₀ ⟨(Fin.natAdd n i).1, hi⟩ else 0)
          (if hi : (Fin.natAdd n i).1 < n then
            CStarMatrix.toCLM a v₀ ⟨(Fin.natAdd n i).1, hi⟩ else 0)) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by simp [Fin.natAdd]
  rw [hrest, add_zero]
  have hfirst :
      (∑ i : Fin n,
        inner A
          (if hi : (Fin.castAdd k i).1 < n then
            CStarMatrix.toCLM a v₀ ⟨(Fin.castAdd k i).1, hi⟩ else 0)
          (if hi : (Fin.castAdd k i).1 < n then
            CStarMatrix.toCLM a v₀ ⟨(Fin.castAdd k i).1, hi⟩ else 0)) =
        ∑ i : Fin n, inner A (CStarMatrix.toCLM a v₀ i) (CStarMatrix.toCLM a v₀ i) :=
    Finset.sum_congr rfl fun i _ ↦ by simp [Fin.castAdd]
  rw [hfirst, ← WithCStarModule.pi_norm_sq]
  have hle : ‖CStarMatrix.toCLM a v₀‖ ≤ ‖a‖ * ‖v‖ := by
    calc ‖CStarMatrix.toCLM a v₀‖
        ≤ ‖CStarMatrix.toCLM a‖ * ‖v₀‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖a‖ * ‖v₀‖ := by rw [← CStarMatrix.norm_def]
      _ ≤ ‖a‖ * ‖v‖ := mul_le_mul_of_nonneg_left hv₀ (norm_nonneg _)
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hle

/-- Upper-left padding preserves Cuntz subequivalence. -/
theorem padToMatrix_cuntzSubequiv {n N : ℕ} (hnN : n ≤ N)
    {a b : CStarMatrix (Fin n) (Fin n) A}
    (hab : CStarAlgebra.CuntzSubequiv a b) :
    CStarAlgebra.CuntzSubequiv (padToMatrix N a) (padToMatrix N b) := by
  intro ε hε
  obtain ⟨d, hd⟩ := hab ε hε
  refine ⟨padToMatrix N d, ?_⟩
  have hsub :
      star (padToMatrix N d) * padToMatrix N b * padToMatrix N d - padToMatrix N a =
        padToMatrix N (star d * b * d - a) := by
    rw [← padToMatrix_star, ← padToMatrix_mul hnN, ← padToMatrix_mul hnN]
    ext i j
    simp only [CStarMatrix.sub_apply, padToMatrix_apply]
    split_ifs <;> simp
  rw [hsub]
  exact (padToMatrix_norm_le hnN _).trans_lt hd

/-- Orthogonal block direct sum preserves positivity. -/
theorem blockDiagMatrix_nonneg {n m : ℕ}
    {a : CStarMatrix (Fin n) (Fin n) A} {b : CStarMatrix (Fin m) (Fin m) A}
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ blockDiagMatrix a b := by
  rw [CStarMatrix.nonneg_iff_forall_sum_nonneg] at ha hb ⊢
  intro v
  have hsum :
      (∑ i : Fin (n + m), ∑ j : Fin (n + m), star (v i) * blockDiagMatrix a b i j * v j) =
        (∑ i : Fin n, ∑ j : Fin n,
          star (v (Fin.castAdd m i)) * a i j * v (Fin.castAdd m j)) +
        (∑ i : Fin m, ∑ j : Fin m,
          star (v (Fin.natAdd n i)) * b i j * v (Fin.natAdd n j)) := by
    rw [Fin.sum_univ_add]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Fin.sum_univ_add]
      have h0 :
          (∑ j : Fin m,
            star (v (Fin.castAdd m i)) *
              blockDiagMatrix a b (Fin.castAdd m i) (Fin.natAdd n j) *
              v (Fin.natAdd n j)) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by simp [blockDiagMatrix_apply, Fin.natAdd]
      rw [h0, add_zero]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [blockDiagMatrix_apply, Fin.castAdd]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Fin.sum_univ_add]
      have h0 :
          (∑ j : Fin n,
            star (v (Fin.natAdd n i)) *
              blockDiagMatrix a b (Fin.natAdd n i) (Fin.castAdd m j) *
              v (Fin.castAdd m j)) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by simp [blockDiagMatrix_apply, Fin.natAdd]
      rw [h0, zero_add]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [blockDiagMatrix_apply, Fin.natAdd]
  rw [hsum]
  exact add_nonneg (ha fun i ↦ v (Fin.castAdd m i)) (hb fun i ↦ v (Fin.natAdd n i))

/-- Orthogonal block direct sum preserves Cuntz subequivalence in both summands. -/
theorem blockDiagMatrix_cuntzSubequiv {n m : ℕ}
    {a₁ b₁ : CStarMatrix (Fin n) (Fin n) A}
    {a₂ b₂ : CStarMatrix (Fin m) (Fin m) A}
    (h1 : CStarAlgebra.CuntzSubequiv a₁ b₁)
    (h2 : CStarAlgebra.CuntzSubequiv a₂ b₂) :
    CStarAlgebra.CuntzSubequiv (blockDiagMatrix a₁ a₂) (blockDiagMatrix b₁ b₂) := by
  intro ε hε
  obtain ⟨d₁, hd₁⟩ := h1 (ε / 2) (half_pos hε)
  obtain ⟨d₂, hd₂⟩ := h2 (ε / 2) (half_pos hε)
  refine ⟨blockDiagMatrix d₁ d₂, ?_⟩
  have hdiff :
      star (blockDiagMatrix d₁ d₂) * blockDiagMatrix b₁ b₂ * blockDiagMatrix d₁ d₂ -
        blockDiagMatrix a₁ a₂ =
        blockDiagMatrix (star d₁ * b₁ * d₁ - a₁) (star d₂ * b₂ * d₂ - a₂) := by
    ext i j
    refine Fin.addCases (fun i₁ ↦ Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j)
      (fun i₂ ↦ Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j) i
    · simp only [CStarMatrix.sub_apply, CStarMatrix.mul_apply, CStarMatrix.star_apply,
        blockDiagMatrix_apply, Fin.val_castAdd, i₁.2, j₁.2, ↓reduceDIte]
      rw [Fin.sum_univ_add, add_comm (∑ k : Fin n, (_ : A))]
      rw [Finset.sum_eq_zero fun k _ ↦ by simp [Fin.natAdd], zero_add]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Fin.sum_univ_add, add_comm (∑ l : Fin n, (_ : A))]
      rw [Finset.sum_eq_zero (s := (Finset.univ : Finset (Fin m))) fun l _ ↦ by
        simp [Fin.natAdd]]
      simp only [zero_add]
      congr 1
      · refine Finset.sum_congr (M := A) rfl fun l _ ↦ ?_
        simp [Fin.castAdd]
      · simp [Fin.castAdd]
    · have hi : (Fin.castAdd m i₁).1 < n := i₁.2
      have hj : ¬ (Fin.natAdd n j₂).1 < n := by simp [Fin.natAdd]
      simp only [CStarMatrix.sub_apply, CStarMatrix.mul_apply, CStarMatrix.star_apply,
        blockDiagMatrix_apply, hi, hj, ↓reduceDIte, sub_zero]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hk : k.1 < n
      · simp [hk]
      · simp only [hk, ↓reduceDIte]
        rw [Finset.sum_eq_zero fun l _ ↦ by by_cases hl : l.1 < n <;> simp [hl], zero_mul]
    · have hi : ¬ (Fin.natAdd n i₂).1 < n := by simp [Fin.natAdd]
      have hj : (Fin.castAdd m j₁).1 < n := j₁.2
      simp only [CStarMatrix.sub_apply, CStarMatrix.mul_apply, CStarMatrix.star_apply,
        blockDiagMatrix_apply, hi, hj, ↓reduceDIte, sub_zero]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hk : k.1 < n
      · simp only [hk, ↓reduceDIte]
        rw [Finset.sum_eq_zero fun l _ ↦ by by_cases hl : l.1 < n <;> simp [hl], zero_mul]
      · simp [hk]
    · have hi : ¬ (Fin.natAdd n i₂).1 < n := by simp [Fin.natAdd]
      have hj : ¬ (Fin.natAdd n j₂).1 < n := by simp [Fin.natAdd]
      simp only [CStarMatrix.sub_apply, CStarMatrix.mul_apply, CStarMatrix.star_apply,
        blockDiagMatrix_apply, hi, hj, ↓reduceDIte]
      simp only [Fin.val_natAdd, Nat.add_sub_cancel_left]
      rw [Fin.sum_univ_add]
      rw [Finset.sum_eq_zero fun k _ ↦ by simp [Fin.castAdd], zero_add]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Fin.sum_univ_add]
      rw [Finset.sum_eq_zero fun l _ ↦ by simp [Fin.castAdd], zero_add]
      simp [Fin.natAdd, Fin.eta]
  have hnorm :
      ‖blockDiagMatrix (star d₁ * b₁ * d₁ - a₁) (star d₂ * b₂ * d₂ - a₂)‖ ≤
        ‖star d₁ * b₁ * d₁ - a₁‖ + ‖star d₂ * b₂ * d₂ - a₂‖ := by
    rw [CStarMatrix.norm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    let v₁ := (WithCStarModule.equiv A (Fin n → A)).symm fun i : Fin n ↦ v (Fin.castAdd m i)
    let v₂ := (WithCStarModule.equiv A (Fin m → A)).symm fun i : Fin m ↦ v (Fin.natAdd n i)
    have hv₁ : ‖v₁‖ ≤ ‖v‖ := by
      refine abs_le_of_sq_le_sq' ?_ (norm_nonneg v) |>.2
      rw [WithCStarModule.pi_norm_sq, WithCStarModule.pi_norm_sq]
      refine CStarAlgebra.norm_le_norm_of_le_of_nonneg ?_
        (Finset.sum_nonneg fun _ _ ↦ CStarModule.inner_self_nonneg)
      rw [Fin.sum_univ_add]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ CStarModule.inner_self_nonneg)
    have hv₂ : ‖v₂‖ ≤ ‖v‖ := by
      refine abs_le_of_sq_le_sq' ?_ (norm_nonneg v) |>.2
      rw [WithCStarModule.pi_norm_sq, WithCStarModule.pi_norm_sq]
      refine CStarAlgebra.norm_le_norm_of_le_of_nonneg ?_
        (Finset.sum_nonneg fun _ _ ↦ CStarModule.inner_self_nonneg)
      rw [Fin.sum_univ_add]
      exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ CStarModule.inner_self_nonneg)
    have happly1 : ∀ i₁ : Fin n,
        CStarMatrix.toCLM
          (blockDiagMatrix (star d₁ * b₁ * d₁ - a₁) (star d₂ * b₂ * d₂ - a₂)) v
          (Fin.castAdd m i₁) =
          CStarMatrix.toCLM (star d₁ * b₁ * d₁ - a₁) v₁ i₁ := by
      intro i₁
      simp only [CStarMatrix.toCLM_apply_eq_sum, WithCStarModule.equiv_symm_pi_apply]
      rw [Fin.sum_univ_add]
      have h0 :
          (∑ j : Fin m,
            v (Fin.natAdd n j) *
              blockDiagMatrix (star d₁ * b₁ * d₁ - a₁) (star d₂ * b₂ * d₂ - a₂)
                (Fin.natAdd n j) (Fin.castAdd m i₁)) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by simp [blockDiagMatrix_apply, Fin.natAdd]
      rw [h0, add_zero]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [blockDiagMatrix_apply, Fin.castAdd, v₁, WithCStarModule.equiv_symm_pi_apply]
    have happly2 : ∀ i₂ : Fin m,
        CStarMatrix.toCLM
          (blockDiagMatrix (star d₁ * b₁ * d₁ - a₁) (star d₂ * b₂ * d₂ - a₂)) v
          (Fin.natAdd n i₂) =
          CStarMatrix.toCLM (star d₂ * b₂ * d₂ - a₂) v₂ i₂ := by
      intro i₂
      simp only [CStarMatrix.toCLM_apply_eq_sum, WithCStarModule.equiv_symm_pi_apply]
      rw [Fin.sum_univ_add]
      have h0 :
          (∑ j : Fin n,
            v (Fin.castAdd m j) *
              blockDiagMatrix (star d₁ * b₁ * d₁ - a₁) (star d₂ * b₂ * d₂ - a₂)
                (Fin.castAdd m j) (Fin.natAdd n i₂)) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by simp [blockDiagMatrix_apply, Fin.natAdd]
      rw [h0, zero_add]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [blockDiagMatrix_apply, Fin.natAdd, Fin.eta, v₂, WithCStarModule.equiv_symm_pi_apply]
    have h1_sq :
        ‖∑ i₁ : Fin n, inner A (CStarMatrix.toCLM (star d₁ * b₁ * d₁ - a₁) v₁ i₁)
          (CStarMatrix.toCLM (star d₁ * b₁ * d₁ - a₁) v₁ i₁)‖ ≤
          (‖star d₁ * b₁ * d₁ - a₁‖ * ‖v‖) ^ 2 := by
      rw [← WithCStarModule.pi_norm_sq]
      have hle : ‖CStarMatrix.toCLM (star d₁ * b₁ * d₁ - a₁) v₁‖ ≤
          ‖star d₁ * b₁ * d₁ - a₁‖ * ‖v‖ := by
        calc ‖CStarMatrix.toCLM (star d₁ * b₁ * d₁ - a₁) v₁‖
            ≤ ‖CStarMatrix.toCLM (star d₁ * b₁ * d₁ - a₁)‖ * ‖v₁‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ = ‖star d₁ * b₁ * d₁ - a₁‖ * ‖v₁‖ := by rw [← CStarMatrix.norm_def]
          _ ≤ ‖star d₁ * b₁ * d₁ - a₁‖ * ‖v‖ :=
              mul_le_mul_of_nonneg_left hv₁ (norm_nonneg _)
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hle
    have h2_sq :
        ‖∑ i₂ : Fin m, inner A (CStarMatrix.toCLM (star d₂ * b₂ * d₂ - a₂) v₂ i₂)
          (CStarMatrix.toCLM (star d₂ * b₂ * d₂ - a₂) v₂ i₂)‖ ≤
          (‖star d₂ * b₂ * d₂ - a₂‖ * ‖v‖) ^ 2 := by
      rw [← WithCStarModule.pi_norm_sq]
      have hle : ‖CStarMatrix.toCLM (star d₂ * b₂ * d₂ - a₂) v₂‖ ≤
          ‖star d₂ * b₂ * d₂ - a₂‖ * ‖v‖ := by
        calc ‖CStarMatrix.toCLM (star d₂ * b₂ * d₂ - a₂) v₂‖
            ≤ ‖CStarMatrix.toCLM (star d₂ * b₂ * d₂ - a₂)‖ * ‖v₂‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ = ‖star d₂ * b₂ * d₂ - a₂‖ * ‖v₂‖ := by rw [← CStarMatrix.norm_def]
          _ ≤ ‖star d₂ * b₂ * d₂ - a₂‖ * ‖v‖ :=
              mul_le_mul_of_nonneg_left hv₂ (norm_nonneg _)
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hle
    refine abs_le_of_sq_le_sq' ?_ (mul_nonneg (by positivity) (norm_nonneg v)) |>.2
    rw [WithCStarModule.pi_norm_sq, Fin.sum_univ_add]
    simp_rw [happly1, happly2]
    calc ‖(∑ i₁ : Fin n, inner A (CStarMatrix.toCLM (star d₁ * b₁ * d₁ - a₁) v₁ i₁)
            (CStarMatrix.toCLM (star d₁ * b₁ * d₁ - a₁) v₁ i₁)) +
          (∑ i₂ : Fin m, inner A (CStarMatrix.toCLM (star d₂ * b₂ * d₂ - a₂) v₂ i₂)
            (CStarMatrix.toCLM (star d₂ * b₂ * d₂ - a₂) v₂ i₂))‖
        ≤ ‖∑ i₁ : Fin n, inner A (CStarMatrix.toCLM (star d₁ * b₁ * d₁ - a₁) v₁ i₁)
            (CStarMatrix.toCLM (star d₁ * b₁ * d₁ - a₁) v₁ i₁)‖ +
          ‖∑ i₂ : Fin m, inner A (CStarMatrix.toCLM (star d₂ * b₂ * d₂ - a₂) v₂ i₂)
            (CStarMatrix.toCLM (star d₂ * b₂ * d₂ - a₂) v₂ i₂)‖ := norm_add_le _ _
      _ ≤ (‖star d₁ * b₁ * d₁ - a₁‖ * ‖v‖) ^ 2 + (‖star d₂ * b₂ * d₂ - a₂‖ * ‖v‖) ^ 2 :=
          add_le_add h1_sq h2_sq
      _ = (‖star d₁ * b₁ * d₁ - a₁‖ ^ 2 + ‖star d₂ * b₂ * d₂ - a₂‖ ^ 2) * ‖v‖ ^ 2 := by ring
      _ ≤ (‖star d₁ * b₁ * d₁ - a₁‖ + ‖star d₂ * b₂ * d₂ - a₂‖) ^ 2 * ‖v‖ ^ 2 :=
          mul_le_mul_of_nonneg_right
            (by nlinarith [norm_nonneg (star d₁ * b₁ * d₁ - a₁),
              norm_nonneg (star d₂ * b₂ * d₂ - a₂)])
            (sq_nonneg _)
      _ = ((‖star d₁ * b₁ * d₁ - a₁‖ + ‖star d₂ * b₂ * d₂ - a₂‖) * ‖v‖) ^ 2 := by ring
  rw [hdiff]
  exact hnorm.trans_lt (add_lt_add hd₁ hd₂ |>.trans_eq (add_halves ε))

/-- $k$-fold block repetition preserves positivity. -/
theorem repeatBlockMatrix_nonneg {n : ℕ} (k : ℕ)
    {a : CStarMatrix (Fin n) (Fin n) A} (ha : 0 ≤ a) :
    0 ≤ repeatBlockMatrix k a := by
  rw [CStarMatrix.nonneg_iff_forall_sum_nonneg] at ha ⊢
  intro v
  have hsum :
      (∑ i : Fin (k * n), ∑ j : Fin (k * n), star (v i) * repeatBlockMatrix k a i j * v j) =
        ∑ r : Fin k, ∑ i : Fin n, ∑ j : Fin n,
          star (v (finProdFinEquiv (r, i))) * a i j * v (finProdFinEquiv (r, j)) := by
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Equiv.sum_comp finProdFinEquiv (fun j : Fin (k * n) ↦
      star (v (finProdFinEquiv (r, i))) * repeatBlockMatrix k a (finProdFinEquiv (r, i)) j * v j),
      Fintype.sum_prod_type]
    rw [Finset.sum_eq_single r]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [repeatBlockMatrix_apply, Equiv.symm_apply_apply, ↓reduceIte]
    · intro r' _ hr'
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hne : r ≠ r' := hr'.symm
      simp only [repeatBlockMatrix_apply, Equiv.symm_apply_apply, hne, ↓reduceIte,
        mul_zero, zero_mul]
    · intro hr; exact absurd (Finset.mem_univ r) hr
  rw [hsum]
  exact Finset.sum_nonneg fun r _ ↦ ha fun i ↦ v (finProdFinEquiv (r, i))

/-- $k$-fold block repetition preserves Cuntz subequivalence. -/
theorem repeatBlockMatrix_cuntzSubequiv {n : ℕ} (k : ℕ)
    {a b : CStarMatrix (Fin n) (Fin n) A}
    (hab : CStarAlgebra.CuntzSubequiv a b) :
    CStarAlgebra.CuntzSubequiv (repeatBlockMatrix k a) (repeatBlockMatrix k b) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · intro ε hε
    refine ⟨0, ?_⟩
    have h0a : repeatBlockMatrix 0 a = 0 := by ext i; exact absurd i.2 (by simp)
    have h0b : repeatBlockMatrix 0 b = 0 := by ext i; exact absurd i.2 (by simp)
    rw [h0a, h0b, mul_zero, zero_mul, sub_zero, norm_zero]
    exact hε
  · intro ε hε
    obtain ⟨d, hd⟩ := hab (ε / (k : ℝ)) (div_pos hε (by positivity))
    refine ⟨repeatBlockMatrix k d, ?_⟩
    have hdiff :
        star (repeatBlockMatrix k d) * repeatBlockMatrix k b * repeatBlockMatrix k d -
          repeatBlockMatrix k a =
          repeatBlockMatrix k (star d * b * d - a) := by
      ext i j
      rcases hi : finProdFinEquiv.symm i with ⟨ri, ii⟩
      rcases hj : finProdFinEquiv.symm j with ⟨rj, ij⟩
      simp only [CStarMatrix.sub_apply, CStarMatrix.mul_apply, CStarMatrix.star_apply,
        repeatBlockMatrix_apply, hi, hj]
      by_cases hrij : ri = rj
      · subst hrij
        simp only [↓reduceIte]
        have hsum_x :
            (∑ x : Fin (k * n),
              (∑ j_1 : Fin (k * n),
                star (if (finProdFinEquiv.symm j_1).1 = ri then
                  d (finProdFinEquiv.symm j_1).2 ii else 0) *
                if (finProdFinEquiv.symm j_1).1 = (finProdFinEquiv.symm x).1 then
                  b (finProdFinEquiv.symm j_1).2 (finProdFinEquiv.symm x).2
                else 0) *
              if (finProdFinEquiv.symm x).1 = ri then d (finProdFinEquiv.symm x).2 ij else 0) =
              ∑ r1 : Fin k, ∑ p : Fin n,
                (∑ j_1 : Fin (k * n),
                  star (if (finProdFinEquiv.symm j_1).1 = ri then
                    d (finProdFinEquiv.symm j_1).2 ii else 0) *
                  if (finProdFinEquiv.symm j_1).1 = r1 then
                    b (finProdFinEquiv.symm j_1).2 p
                  else 0) *
                if r1 = ri then d p ij else 0 := by
          rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type (γ := A)]
          simp only [Equiv.symm_apply_apply]
        rw [hsum_x, Finset.sum_eq_single ri]
        · simp only [↓reduceIte]
          congr 1
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          congr 1
          have hsum_j :
              (∑ j_1 : Fin (k * n),
                star (if (finProdFinEquiv.symm j_1).1 = ri then
                    d (finProdFinEquiv.symm j_1).2 ii else 0) *
                  if (finProdFinEquiv.symm j_1).1 = ri then
                    b (finProdFinEquiv.symm j_1).2 p else 0) =
                ∑ r2 : Fin k, ∑ q2 : Fin n,
                  star (if r2 = ri then d q2 ii else 0) * if r2 = ri then b q2 p else 0 := by
            rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type (γ := A)]
            simp only [Equiv.symm_apply_apply]
          rw [hsum_j, Finset.sum_eq_single ri]
          · simp
          · intro r2 _ hr2
            refine Finset.sum_eq_zero fun p2 _ ↦ ?_
            simp [hr2]
          · intro h; exact absurd (Finset.mem_univ ri) h
        · intro r1 _ hr1
          refine Finset.sum_eq_zero fun p1 _ ↦ ?_
          simp [hr1]
        · intro h; exact absurd (Finset.mem_univ ri) h
      · simp only [hrij, ↓reduceIte, sub_zero]
        refine Finset.sum_eq_zero fun x _ ↦ ?_
        rcases hx : finProdFinEquiv.symm x with ⟨rx, ix⟩
        have hx1 : x.divNat = rx := by
          have := congrArg Prod.fst hx; simpa [finProdFinEquiv_symm_apply] using this
        have hj1 : j.divNat = rj := by
          have := congrArg Prod.fst hj; simpa [finProdFinEquiv_symm_apply] using this
        simp only [finProdFinEquiv_symm_apply]
        by_cases hrx : rx = rj
        · have hri_rj : rj ≠ ri := Ne.symm hrij
          have hsum0 : (∑ y : Fin (k * n),
              if y.divNat = rj then
                star (if y.divNat = ri then d y.modNat ii else 0) * b y.modNat ix
              else 0) = 0 :=
            Finset.sum_eq_zero fun y _ ↦ by
              by_cases hy : y.divNat = rj
              · simp [hy, hri_rj]
              · simp [hy]
          simp [hrx, hsum0]
        · simp [hrx]
    have hnorm :
        ‖repeatBlockMatrix k (star d * b * d - a)‖ ≤ (k : ℝ) * ‖star d * b * d - a‖ := by
      rw [CStarMatrix.norm_def]
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
      let v_r : Fin k → C⋆ᵐᵒᵈ(A, Fin n → A) := fun r ↦
        (WithCStarModule.equiv A (Fin n → A)).symm fun p : Fin n ↦ v (finProdFinEquiv (r, p))
      have hv_r : ∀ r : Fin k, ‖v_r r‖ ≤ ‖v‖ := by
        intro r
        refine abs_le_of_sq_le_sq' ?_ (norm_nonneg v) |>.2
        rw [WithCStarModule.pi_norm_sq, WithCStarModule.pi_norm_sq]
        refine CStarAlgebra.norm_le_norm_of_le_of_nonneg ?_
          (Finset.sum_nonneg fun _ _ ↦ CStarModule.inner_self_nonneg)
        rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type (γ := A)]
        exact Finset.single_le_sum (fun r' _ ↦
          Finset.sum_nonneg fun _ _ ↦ CStarModule.inner_self_nonneg) (Finset.mem_univ r)
      have happly : ∀ (r : Fin k) (p : Fin n),
          CStarMatrix.toCLM (repeatBlockMatrix k (star d * b * d - a)) v
            (finProdFinEquiv (r, p)) =
            CStarMatrix.toCLM (star d * b * d - a) (v_r r) p := by
        intro r p
        simp only [CStarMatrix.toCLM_apply_eq_sum, repeatBlockMatrix_apply,
          Equiv.symm_apply_apply, WithCStarModule.equiv_symm_pi_apply]
        rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type (γ := A)]
        rw [Finset.sum_eq_single r]
        · refine Finset.sum_congr rfl fun q _ ↦ ?_
          simp only [Equiv.symm_apply_apply, ↓reduceIte, v_r, WithCStarModule.equiv_symm_pi_apply]
        · intro r' _ hr'
          refine Finset.sum_eq_zero fun q _ ↦ ?_
          simp [hr']
        · intro h; exact absurd (Finset.mem_univ r) h
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
      refine abs_le_of_sq_le_sq' ?_ (mul_nonneg (by positivity) (norm_nonneg v)) |>.2
      rw [WithCStarModule.pi_norm_sq]
      rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type (γ := A)]
      simp_rw [happly]
      calc ‖∑ r : Fin k, ∑ p : Fin n,
            inner A (CStarMatrix.toCLM (star d * b * d - a) (v_r r) p)
              (CStarMatrix.toCLM (star d * b * d - a) (v_r r) p)‖
          ≤ ∑ r : Fin k, ‖∑ p : Fin n,
            inner A (CStarMatrix.toCLM (star d * b * d - a) (v_r r) p)
              (CStarMatrix.toCLM (star d * b * d - a) (v_r r) p)‖ := norm_sum_le _ _
        _ = ∑ r : Fin k, ‖CStarMatrix.toCLM (star d * b * d - a) (v_r r)‖ ^ 2 := by
            simp only [← WithCStarModule.pi_norm_sq]
        _ ≤ ∑ r : Fin k, (‖star d * b * d - a‖ * ‖v‖) ^ 2 := by
            refine Finset.sum_le_sum fun r _ ↦ ?_
            have hle : ‖CStarMatrix.toCLM (star d * b * d - a) (v_r r)‖ ≤
                ‖star d * b * d - a‖ * ‖v‖ := by
              calc ‖CStarMatrix.toCLM (star d * b * d - a) (v_r r)‖
                  ≤ ‖CStarMatrix.toCLM (star d * b * d - a)‖ * ‖v_r r‖ :=
                    ContinuousLinearMap.le_opNorm _ _
                _ = ‖star d * b * d - a‖ * ‖v_r r‖ := by rw [← CStarMatrix.norm_def]
                _ ≤ ‖star d * b * d - a‖ * ‖v‖ :=
                    mul_le_mul_of_nonneg_left (hv_r r) (norm_nonneg _)
            exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hle
        _ = (k : ℝ) * (‖star d * b * d - a‖ * ‖v‖) ^ 2 := by simp
        _ ≤ ((k : ℝ) * ‖star d * b * d - a‖ * ‖v‖) ^ 2 := by
            nlinarith [sq_nonneg (‖star d * b * d - a‖ * ‖v‖)]
    rw [hdiff]
    calc ‖repeatBlockMatrix k (star d * b * d - a)‖
        ≤ (k : ℝ) * ‖star d * b * d - a‖ := hnorm
      _ < (k : ℝ) * (ε / (k : ℝ)) := mul_lt_mul_of_pos_left hd (by positivity)
      _ = ε := mul_div_cancel₀ ε (by positivity)

/-- Permutation congruence implies Cuntz subequivalence. -/
theorem cuntzSubequiv_of_perm {M : ℕ}
    {X Y : CStarMatrix (Fin M) (Fin M) A} (hX : 0 ≤ X)
    (σ : Fin M ≃ Fin M) (hXY : ∀ i j : Fin M, Y (σ i) (σ j) = X i j) :
    CStarAlgebra.CuntzSubequiv X Y := by
  intro ε hε
  obtain ⟨e, he⟩ := (CStarAlgebra.CuntzSubequiv.refl hX) ε hε
  let d : CStarMatrix (Fin M) (Fin M) A :=
    CStarMatrix.ofMatrix <| Matrix.of fun i j ↦ e (σ.symm i) j
  refine ⟨d, ?_⟩
  have hmul : star d * Y * d = star e * X * e := by
    ext i j
    simp only [CStarMatrix.mul_apply, CStarMatrix.star_apply, d,
      CStarMatrix.ofMatrix_apply, Matrix.of_apply]
    refine Fintype.sum_equiv σ.symm
      (fun b ↦ (∑ a : Fin M, star (e (σ.symm a) i) * Y a b) * e (σ.symm b) j)
      (fun b ↦ (∑ a : Fin M, star (e a i) * X a b) * e b j) fun b ↦ ?_
    congr 1
    refine Fintype.sum_equiv σ.symm
      (fun a ↦ star (e (σ.symm a) i) * Y a b)
      (fun a ↦ star (e a i) * X a (σ.symm b)) fun a ↦ ?_
    congr 1
    have h := hXY (σ.symm a) (σ.symm b)
    simpa only [Equiv.apply_symm_apply] using h
  rwa [hmul]

private lemma extend_inj_fin {K M : ℕ} (f g : Fin K → Fin M)
    (hf : Function.Injective f) (hg : Function.Injective g) :
    ∃ σ : Fin M ≃ Fin M, ∀ p : Fin K, σ (f p) = g p := by
  classical
  let e_fg : Set.range f ≃ Set.range g :=
    (Equiv.ofInjective f hf).symm.trans (Equiv.ofInjective g hg)
  have hcard : Fintype.card {x : Fin M // x ∉ Set.range f} =
      Fintype.card {y : Fin M // y ∉ Set.range g} := by
    have h1 := Fintype.card_subtype_compl (fun x : Fin M ↦ x ∈ Set.range f)
    have h2 := Fintype.card_subtype_compl (fun y : Fin M ↦ y ∈ Set.range g)
    have hr1 : Fintype.card {x : Fin M // x ∈ Set.range f} = K := by
      rw [← Fintype.card_congr (Equiv.ofInjective f hf), Fintype.card_fin]
    have hr2 : Fintype.card {y : Fin M // y ∈ Set.range g} = K := by
      rw [← Fintype.card_congr (Equiv.ofInjective g hg), Fintype.card_fin]
    omega
  let e_compl : {x : Fin M // x ∉ Set.range f} ≃ {y : Fin M // y ∉ Set.range g} :=
    Fintype.equivOfCardEq hcard
  refine ⟨(Equiv.sumCompl (fun x : Fin M ↦ x ∈ Set.range f)).symm.trans
    ((Equiv.sumCongr e_fg e_compl).trans
      (Equiv.sumCompl (fun y : Fin M ↦ y ∈ Set.range g))), fun p ↦ ?_⟩
  have hp : f p ∈ Set.range f := ⟨p, rfl⟩
  simp [hp, e_fg]

/-- Padding commutes with $k$-fold block repetition up to Cuntz equivalence. -/
theorem padToMatrix_repeatBlockMatrix_cuntzEquiv {n N : ℕ} (hnN : n ≤ N) (k : ℕ)
    {a : CStarMatrix (Fin n) (Fin n) A} (ha : 0 ≤ a) :
    CStarAlgebra.CuntzEquiv
      (padToMatrix (k * N) (repeatBlockMatrix k a))
      (repeatBlockMatrix k (padToMatrix N a)) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · have h1 : padToMatrix (0 * N) (repeatBlockMatrix 0 a) = 0 := by
      ext i; exact absurd i.2 (by simp)
    have h2 : repeatBlockMatrix 0 (padToMatrix N a) = 0 := by
      ext i; exact absurd i.2 (by simp)
    rw [h1, h2]
    exact CStarAlgebra.CuntzEquiv.refl le_rfl
  · let f : Fin (k * n) → Fin (k * N) := fun p ↦
      ⟨p.1, Nat.lt_of_lt_of_le p.2 (Nat.mul_le_mul_left k hnN)⟩
    let g : Fin (k * n) → Fin (k * N) := fun p ↦
      finProdFinEquiv ⟨(finProdFinEquiv.symm p).1,
        ⟨(finProdFinEquiv.symm p).2.1, Nat.lt_of_lt_of_le (finProdFinEquiv.symm p).2.2 hnN⟩⟩
    have hf : Function.Injective f := fun p q hpq ↦
      Fin.ext (congrArg (Fin.val : Fin (k * N) → ℕ) hpq)
    have hg : Function.Injective g := by
      intro p q hpq
      have h1 := finProdFinEquiv.injective hpq
      exact finProdFinEquiv.symm.injective
        (Prod.ext (congrArg (fun x : Fin k × Fin N ↦ x.1) h1)
          (Fin.ext (congrArg (fun x : Fin k × Fin N ↦ (x.2 : ℕ)) h1)))
    obtain ⟨σ, hσ⟩ := extend_inj_fin f g hf hg
    have hentry : ∀ i j : Fin (k * N),
        repeatBlockMatrix k (padToMatrix N a) (σ i) (σ j) =
          padToMatrix (k * N) (repeatBlockMatrix k a) i j := by
      intro i j
      by_cases hi : i.1 < k * n
      · by_cases hj : j.1 < k * n
        · let pi : Fin (k * n) := ⟨i.1, hi⟩
          let pj : Fin (k * n) := ⟨j.1, hj⟩
          have hfi : f pi = i := Fin.ext rfl
          have hfj : f pj = j := Fin.ext rfl
          rw [← hfi, ← hfj, hσ pi, hσ pj]
          simp only [repeatBlockMatrix_apply, g, Equiv.symm_apply_apply, padToMatrix_apply,
            (finProdFinEquiv.symm pi).2.2, (finProdFinEquiv.symm pj).2.2, ↓reduceDIte]
          split_ifs with hrij <;> rfl
        · have hnotg : ∀ q : Fin (k * n), σ j ≠ g q := fun q hq ↦ hj (by
            have hfq : σ j = σ (f q) := hq.trans (hσ q).symm
            have hjq : j = f q := σ.injective hfq
            rw [hjq]; exact q.2)
          have hnot_prod : ¬ ((finProdFinEquiv.symm (σ j)).1 < k ∧
              (finProdFinEquiv.symm (σ j)).2.1 < n) := by
            rintro ⟨_, h2⟩
            let q : Fin (k * n) :=
              finProdFinEquiv ⟨(finProdFinEquiv.symm (σ j)).1,
                ⟨(finProdFinEquiv.symm (σ j)).2.1, h2⟩⟩
            apply hnotg q
            dsimp [g, q]
            rw [Equiv.symm_apply_apply]
            have hpair : finProdFinEquiv.symm (σ j) =
                ((finProdFinEquiv.symm (σ j)).1,
                  ⟨(finProdFinEquiv.symm (σ j)).2.1, Nat.lt_of_lt_of_le h2 hnN⟩) :=
              Prod.ext rfl (Fin.ext rfl)
            exact (Equiv.symm_apply_eq finProdFinEquiv).mp hpair
          have hj2 : ¬ (finProdFinEquiv.symm (σ j)).2.1 < n := fun h2 ↦
            hnot_prod ⟨(finProdFinEquiv.symm (σ j)).1.2, h2⟩
          simp only [padToMatrix_apply, hi, hj, ↓reduceDIte, repeatBlockMatrix_apply]
          split_ifs with hrij <;> rfl
      · have hnotg : ∀ p : Fin (k * n), σ i ≠ g p := fun p hp ↦ hi (by
          have hfp : σ i = σ (f p) := hp.trans (hσ p).symm
          have hip : i = f p := σ.injective hfp
          rw [hip]; exact p.2)
        have hnot_prod : ¬ ((finProdFinEquiv.symm (σ i)).1 < k ∧
            (finProdFinEquiv.symm (σ i)).2.1 < n) := by
          rintro ⟨_, h2⟩
          let p : Fin (k * n) :=
            finProdFinEquiv ⟨(finProdFinEquiv.symm (σ i)).1,
              ⟨(finProdFinEquiv.symm (σ i)).2.1, h2⟩⟩
          apply hnotg p
          dsimp [g, p]
          rw [Equiv.symm_apply_apply]
          have hpair : finProdFinEquiv.symm (σ i) =
              ((finProdFinEquiv.symm (σ i)).1,
                ⟨(finProdFinEquiv.symm (σ i)).2.1, Nat.lt_of_lt_of_le h2 hnN⟩) :=
            Prod.ext rfl (Fin.ext rfl)
          exact (Equiv.symm_apply_eq finProdFinEquiv).mp hpair
        have hi2 : ¬ (finProdFinEquiv.symm (σ i)).2.1 < n := fun h2 ↦
          hnot_prod ⟨(finProdFinEquiv.symm (σ i)).1.2, h2⟩
        simp only [padToMatrix_apply, hi, ↓reduceDIte, repeatBlockMatrix_apply]
        split_ifs with hrij <;> rfl
    refine ⟨cuntzSubequiv_of_perm (padToMatrix_nonneg (Nat.mul_le_mul_left k hnN)
        (repeatBlockMatrix_nonneg k ha)) σ hentry, ?_⟩
    refine cuntzSubequiv_of_perm (repeatBlockMatrix_nonneg k (padToMatrix_nonneg hnN ha))
      σ.symm fun i j ↦ ?_
    have h := hentry (σ.symm i) (σ.symm j)
    simpa only [Equiv.apply_symm_apply] using h.symm

/-- Reindex rows and columns of a `CStarMatrix` along an equivalence `Fin m₁ ≃ Fin m₂`. -/
def reindexMatrix {m₁ m₂ : ℕ} (e : Fin m₁ ≃ Fin m₂)
    (M : CStarMatrix (Fin m₂) (Fin m₂) A) : CStarMatrix (Fin m₁) (Fin m₁) A :=
  CStarMatrix.ofMatrix <| Matrix.of fun i j ↦ M (e i) (e j)

omit [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] in
/-- Entrywise evaluation of `reindexMatrix`. -/
lemma reindexMatrix_apply {m₁ m₂ : ℕ} (e : Fin m₁ ≃ Fin m₂)
    (M : CStarMatrix (Fin m₂) (Fin m₂) A) (i j : Fin m₁) :
    reindexMatrix e M i j = M (e i) (e j) := rfl

/-- `reindexMatrix` preserves positivity. -/
theorem reindexMatrix_nonneg {m₁ m₂ : ℕ} (e : Fin m₁ ≃ Fin m₂)
    {M : CStarMatrix (Fin m₂) (Fin m₂) A} (hM : 0 ≤ M) :
    0 ≤ reindexMatrix e M := by
  rw [CStarMatrix.nonneg_iff_forall_sum_nonneg] at hM ⊢
  intro v
  let w : Fin m₂ → A := fun q ↦ v (e.symm q)
  have hsum : (∑ i : Fin m₁, ∑ j : Fin m₁, star (v i) * reindexMatrix e M i j * v j) =
      ∑ p : Fin m₂, ∑ q : Fin m₂, star (w p) * M p q * w q := by
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [w, reindexMatrix_apply]
  rw [hsum]
  exact hM w

/-- Padding a reindexed matrix into a common ambient size `M` is Cuntz equivalent to padding the
original matrix. -/
theorem padToMatrix_reindexMatrix_cuntzEquiv {m₁ m₂ M : ℕ} (hm₁ : m₁ ≤ M) (hm₂ : m₂ ≤ M)
    (e : Fin m₁ ≃ Fin m₂) {x : CStarMatrix (Fin m₂) (Fin m₂) A} (hx : 0 ≤ x) :
    CStarAlgebra.CuntzEquiv
      (padToMatrix M (reindexMatrix e x))
      (padToMatrix M x) := by
  let f : Fin m₁ → Fin M := fun p ↦ ⟨p.1, Nat.lt_of_lt_of_le p.2 hm₁⟩
  let g : Fin m₁ → Fin M := fun p ↦ ⟨(e p).1, Nat.lt_of_lt_of_le (e p).2 hm₂⟩
  have hf : Function.Injective f := fun p q hpq ↦
    Fin.ext (congrArg (Fin.val : Fin M → ℕ) hpq)
  have hg : Function.Injective g := fun p q hpq ↦
    Equiv.injective e (Fin.ext (congrArg (Fin.val : Fin M → ℕ) hpq))
  obtain ⟨σ, hσ⟩ := extend_inj_fin f g hf hg
  have hentry : ∀ i j : Fin M,
      padToMatrix M x (σ i) (σ j) = padToMatrix M (reindexMatrix e x) i j := by
    intro i j
    by_cases hi : i.1 < m₁
    · by_cases hj : j.1 < m₁
      · let pi : Fin m₁ := ⟨i.1, hi⟩
        let pj : Fin m₁ := ⟨j.1, hj⟩
        have hσi : σ i = g pi := by
          have hfi : f pi = i := Fin.ext rfl
          rw [← hfi]; exact hσ pi
        have hσj : σ j = g pj := by
          have hfj : f pj = j := Fin.ext rfl
          rw [← hfj]; exact hσ pj
        rw [hσi, hσj]
        simp [padToMatrix_apply, g, (e pi).2, (e pj).2, hi, hj, reindexMatrix_apply, pi, pj]
      · have hnotg : ∀ q : Fin m₁, σ j ≠ g q := fun q hq ↦ hj (by
          have hjq : j = f q := σ.injective (hq.trans (hσ q).symm)
          rw [hjq]; exact q.2)
        have hnot2 : ¬ (σ j).1 < m₂ := fun hlt ↦
          hnotg (e.symm ⟨(σ j).1, hlt⟩) (Fin.ext (by simp [g]))
        simp [padToMatrix_apply, hi, hj, hnot2]
    · have hnotg : ∀ p : Fin m₁, σ i ≠ g p := fun p hp ↦ hi (by
        have hip : i = f p := σ.injective (hp.trans (hσ p).symm)
        rw [hip]; exact p.2)
      have hnot2 : ¬ (σ i).1 < m₂ := fun hlt ↦
        hnotg (e.symm ⟨(σ i).1, hlt⟩) (Fin.ext (by simp [g]))
      simp [padToMatrix_apply, hi, hnot2]
  refine ⟨cuntzSubequiv_of_perm (padToMatrix_nonneg hm₁ (reindexMatrix_nonneg e hx)) σ hentry, ?_⟩
  refine cuntzSubequiv_of_perm (padToMatrix_nonneg hm₂ hx) σ.symm fun i j ↦ ?_
  have h := hentry (σ.symm i) (σ.symm j)
  simpa only [Equiv.apply_symm_apply] using h.symm

/-- $(r + s)$-fold repetition is Cuntz equivalent (up to `Nat.add_mul`)
to `blockDiagMatrix` of $r$ and $s$ copies. -/
theorem repeatBlockMatrix_add_cuntzEquiv {n : ℕ} (r s : ℕ)
    {a : CStarMatrix (Fin n) (Fin n) A} (ha : 0 ≤ a) :
    CStarAlgebra.CuntzEquiv
      (repeatBlockMatrix (r + s) a)
      (reindexMatrix (finCongr (Nat.add_mul r s n))
        (blockDiagMatrix (repeatBlockMatrix r a) (repeatBlockMatrix s a))) := by
  let σ' : Fin ((r + s) * n) ≃ Fin ((r + s) * n) := Equiv.refl _
  have hentry : ∀ i j : Fin ((r + s) * n),
      reindexMatrix (finCongr (Nat.add_mul r s n))
        (blockDiagMatrix (repeatBlockMatrix r a) (repeatBlockMatrix s a)) (σ' i) (σ' j) =
        repeatBlockMatrix (r + s) a i j := by
    intro i j
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact Fin.elim0 i
    · simp only [σ', Equiv.refl_apply, reindexMatrix_apply, blockDiagMatrix_apply,
        repeatBlockMatrix_apply, finProdFinEquiv_symm_apply, finCongr_apply,
        Fin.val_cast, Fin.divNat, Fin.modNat]
      have hb1 : i.1 / n < r + s := (Nat.div_lt_iff_lt_mul hn).mpr i.2
      have hb2 : j.1 / n < r + s := (Nat.div_lt_iff_lt_mul hn).mpr j.2
      by_cases hi : i.1 < r * n
      · by_cases hj : j.1 < r * n
        · simp [hi, hj]
        · have hdi : i.1 / n < r := (Nat.div_lt_iff_lt_mul hn).mpr hi
          have hdj : ¬ j.1 / n < r := by
            rw [not_lt]; exact (Nat.le_div_iff_mul_le hn).mpr (Nat.le_of_not_lt hj)
          have hne : (⟨i.1 / n, hb1⟩ : Fin (r + s)) ≠ ⟨j.1 / n, hb2⟩ := fun h ↦
            hdj (by have hv := congrArg Fin.val h; dsimp at hv; rw [← hv]; exact hdi)
          simp [hi, hj, hne]
      · by_cases hj : j.1 < r * n
        · have hdi : ¬ i.1 / n < r := by
            rw [not_lt]; exact (Nat.le_div_iff_mul_le hn).mpr (Nat.le_of_not_lt hi)
          have hdj : j.1 / n < r := (Nat.div_lt_iff_lt_mul hn).mpr hj
          have hne : (⟨i.1 / n, hb1⟩ : Fin (r + s)) ≠ ⟨j.1 / n, hb2⟩ := fun h ↦
            hdi (by have hv := congrArg Fin.val h; dsimp at hv; rw [hv]; exact hdj)
          simp [hi, hj, hne]
        · simp only [hi, hj, ↓reduceDIte]
          have hri : r * n ≤ i.1 := Nat.le_of_not_lt hi
          have hrj : r * n ≤ j.1 := Nat.le_of_not_lt hj
          have hsubi : (i.1 - r * n) / n + r = i.1 / n := by
            have h := Nat.add_mul_div_left (i.1 - r * n) r hn
            rw [mul_comm n r, Nat.sub_add_cancel hri] at h
            exact h.symm
          have hsubj : (j.1 - r * n) / n + r = j.1 / n := by
            have h := Nat.add_mul_div_left (j.1 - r * n) r hn
            rw [mul_comm n r, Nat.sub_add_cancel hrj] at h
            exact h.symm
          have hmodi : (i.1 - r * n) % n = i.1 % n := by
            have h := Nat.add_mul_mod_self_left (i.1 - r * n) n r
            rw [mul_comm n r, Nat.sub_add_cancel hri] at h
            exact h.symm
          have hmodj : (j.1 - r * n) % n = j.1 % n := by
            have h := Nat.add_mul_mod_self_left (j.1 - r * n) n r
            rw [mul_comm n r, Nat.sub_add_cancel hrj] at h
            exact h.symm
          split_ifs with h1 h2 h2'
          · exact congr_arg₂ a (Fin.ext hmodi) (Fin.ext hmodj)
          · exfalso; apply h2
            have h1' := congrArg (Fin.val : Fin s → ℕ) h1; dsimp at h1'
            ext; dsimp; omega
          · exfalso; apply h1
            have h2'' := congrArg (Fin.val : Fin (r + s) → ℕ) h2'; dsimp at h2''
            ext; dsimp; omega
          · rfl
  refine ⟨cuntzSubequiv_of_perm (repeatBlockMatrix_nonneg (r + s) ha) σ' hentry, ?_⟩
  refine cuntzSubequiv_of_perm
      (reindexMatrix_nonneg _ (blockDiagMatrix_nonneg (repeatBlockMatrix_nonneg r ha)
        (repeatBlockMatrix_nonneg s ha))) σ'.symm fun i j ↦ ?_
  have h := hentry (σ'.symm i) (σ'.symm j)
  simpa only [Equiv.apply_symm_apply] using h.symm

/-- $(r \cdot s)$-fold repetition is Cuntz equivalent (up to `Nat.mul_assoc`) to nested
repetition. -/
theorem repeatBlockMatrix_mul_cuntzEquiv {n : ℕ} (r s : ℕ)
    {a : CStarMatrix (Fin n) (Fin n) A} (ha : 0 ≤ a) :
    CStarAlgebra.CuntzEquiv
      (repeatBlockMatrix (r * s) a)
      (reindexMatrix (finCongr (Nat.mul_assoc r s n))
        (repeatBlockMatrix r (repeatBlockMatrix s a))) := by
  let σ : Fin (r * s * n) ≃ Fin (r * (s * n)) :=
    finProdFinEquiv.symm.trans <|
      (Equiv.prodCongr finProdFinEquiv.symm (Equiv.refl (Fin n))).trans <|
      (Equiv.prodAssoc (Fin r) (Fin s) (Fin n)).trans <|
      (Equiv.prodCongr (Equiv.refl (Fin r)) finProdFinEquiv).trans finProdFinEquiv
  let σ' : Fin (r * s * n) ≃ Fin (r * s * n) :=
    σ.trans (finCongr (Nat.mul_assoc r s n).symm)
  have hentry : ∀ i j : Fin (r * s * n),
      reindexMatrix (finCongr (Nat.mul_assoc r s n))
        (repeatBlockMatrix r (repeatBlockMatrix s a)) (σ' i) (σ' j) =
        repeatBlockMatrix (r * s) a i j := by
    intro i j
    have hsi : finProdFinEquiv.symm (finCongr (Nat.mul_assoc r s n) (σ' i)) =
        ((finProdFinEquiv.symm (finProdFinEquiv.symm i).1).1,
         finProdFinEquiv ((finProdFinEquiv.symm (finProdFinEquiv.symm i).1).2,
           (finProdFinEquiv.symm i).2)) := by
      ext <;> simp [σ', σ]
    have hsj : finProdFinEquiv.symm (finCongr (Nat.mul_assoc r s n) (σ' j)) =
        ((finProdFinEquiv.symm (finProdFinEquiv.symm j).1).1,
         finProdFinEquiv ((finProdFinEquiv.symm (finProdFinEquiv.symm j).1).2,
           (finProdFinEquiv.symm j).2)) := by
      ext <;> simp [σ', σ]
    simp only [reindexMatrix_apply, repeatBlockMatrix_apply, hsi, hsj, Equiv.symm_apply_apply]
    by_cases h1 : (finProdFinEquiv.symm (finProdFinEquiv.symm i).1).1 =
        (finProdFinEquiv.symm (finProdFinEquiv.symm j).1).1
    · by_cases h2 : (finProdFinEquiv.symm (finProdFinEquiv.symm i).1).2 =
          (finProdFinEquiv.symm (finProdFinEquiv.symm j).1).2
      · have h12 : (finProdFinEquiv.symm i).1 = (finProdFinEquiv.symm j).1 :=
          finProdFinEquiv.symm.injective (Prod.ext h1 h2)
        simp only [h12, ↓reduceIte]
      · have h12 : (finProdFinEquiv.symm i).1 ≠ (finProdFinEquiv.symm j).1 := fun heq ↦
          h2 (congrArg Prod.snd (congrArg finProdFinEquiv.symm heq))
        simp only [h1, h2, h12, ↓reduceIte]
    · have h12 : (finProdFinEquiv.symm i).1 ≠ (finProdFinEquiv.symm j).1 := fun heq ↦
        h1 (congrArg Prod.fst (congrArg finProdFinEquiv.symm heq))
      simp only [h1, h12, ↓reduceIte]
  refine ⟨cuntzSubequiv_of_perm (repeatBlockMatrix_nonneg (r * s) ha) σ' hentry, ?_⟩
  refine cuntzSubequiv_of_perm
      (reindexMatrix_nonneg _ (repeatBlockMatrix_nonneg r (repeatBlockMatrix_nonneg s ha)))
      σ'.symm fun i j ↦ ?_
  have h := hentry (σ'.symm i) (σ'.symm j)
  simpa only [Equiv.apply_symm_apply] using h.symm

/-- Block flattening $*$-homomorphism $\mathrm{M}_k(\mathrm{M}_n(A)) \to^{\star}
\mathrm{M}_{kn}(A)$. -/
def flattenEquiv (k n : ℕ) :
    CStarMatrix (Fin k) (Fin k) (CStarMatrix (Fin n) (Fin n) A) →⋆ₙₐ[ℂ]
      CStarMatrix (Fin (k * n)) (Fin (k * n)) A where
  toFun M := CStarMatrix.ofMatrix <| Matrix.of fun i j ↦
    M (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1
      (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2
  map_mul' M₁ M₂ := by
    ext i j
    change (M₁ * M₂) (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1
      (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2 =
      ∑ x : Fin (k * n),
        M₁ (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm x).1
          (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm x).2 *
        M₂ (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm j).1
          (finProdFinEquiv.symm x).2 (finProdFinEquiv.symm j).2
    simp only [CStarMatrix.sum_apply, CStarMatrix.mul_apply]
    rw [← Equiv.sum_comp finProdFinEquiv (fun x : Fin (k * n) ↦
      M₁ (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm x).1
        (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm x).2 *
      M₂ (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm j).1
        (finProdFinEquiv.symm x).2 (finProdFinEquiv.symm j).2),
      Fintype.sum_prod_type]
    simp only [Equiv.symm_apply_apply]
  map_add' M₁ M₂ := by ext i j; simp
  map_zero' := by ext i j; simp
  map_smul' z M := by ext i j; simp
  map_star' M := by ext i j; simp [CStarMatrix.star_apply]

omit [PartialOrder A] [StarOrderedRing A] in
/-- Entrywise evaluation of `flattenEquiv`. -/
lemma flattenEquiv_apply (k n : ℕ)
    (M : CStarMatrix (Fin k) (Fin k) (CStarMatrix (Fin n) (Fin n) A))
    (i j : Fin (k * n)) :
    flattenEquiv k n M i j =
      M (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1
        (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2 := rfl

/-- Inverse block-grouping $*$-homomorphism $\mathrm{M}_{kn}(A) \to^{\star}
\mathrm{M}_k(\mathrm{M}_n(A))$. -/
def unflattenEquiv (k n : ℕ) :
    CStarMatrix (Fin (k * n)) (Fin (k * n)) A →⋆ₙₐ[ℂ]
      CStarMatrix (Fin k) (Fin k) (CStarMatrix (Fin n) (Fin n) A) where
  toFun N := CStarMatrix.ofMatrix <| Matrix.of fun r s ↦
    CStarMatrix.ofMatrix <| Matrix.of fun p q ↦
      N (finProdFinEquiv (r, p)) (finProdFinEquiv (s, q))
  map_mul' N₁ N₂ := by
    ext r s p q
    change (N₁ * N₂) (finProdFinEquiv (r, p)) (finProdFinEquiv (s, q)) =
      (∑ j : Fin k,
        (CStarMatrix.ofMatrix <| Matrix.of fun p' q' ↦
          N₁ (finProdFinEquiv (r, p')) (finProdFinEquiv (j, q'))) *
        (CStarMatrix.ofMatrix <| Matrix.of fun p' q' ↦
          N₂ (finProdFinEquiv (j, p')) (finProdFinEquiv (s, q')))) p q
    simp only [CStarMatrix.sum_apply, CStarMatrix.mul_apply, CStarMatrix.ofMatrix_apply,
      Matrix.of_apply]
    rw [← Equiv.sum_comp finProdFinEquiv (fun x : Fin (k * n) ↦
      N₁ (finProdFinEquiv (r, p)) x * N₂ x (finProdFinEquiv (s, q))),
      Fintype.sum_prod_type]
  map_add' N₁ N₂ := by ext r s p q; simp
  map_zero' := by ext r s p q; simp
  map_smul' z N := by ext r s p q; simp
  map_star' N := by ext r s p q; simp [CStarMatrix.star_apply]

omit [PartialOrder A] [StarOrderedRing A] in
/-- Left inverse property of `unflattenEquiv` and `flattenEquiv`. -/
theorem unflattenEquiv_flattenEquiv (k n : ℕ)
    (M : CStarMatrix (Fin k) (Fin k) (CStarMatrix (Fin n) (Fin n) A)) :
    unflattenEquiv k n (flattenEquiv k n M) = M := by
  ext r s p q
  change M (finProdFinEquiv.symm (finProdFinEquiv (r, p))).1
      (finProdFinEquiv.symm (finProdFinEquiv (s, q))).1
      (finProdFinEquiv.symm (finProdFinEquiv (r, p))).2
      (finProdFinEquiv.symm (finProdFinEquiv (s, q))).2 = M r s p q
  simp only [Equiv.symm_apply_apply]

omit [PartialOrder A] [StarOrderedRing A] in
/-- Injectivity of `flattenEquiv`. -/
theorem flattenEquiv_injective (k n : ℕ) :
    Function.Injective (flattenEquiv (A := A) k n) := fun M₁ M₂ h ↦ by
  rw [← unflattenEquiv_flattenEquiv k n M₁, ← unflattenEquiv_flattenEquiv k n M₂, h]

private lemma cstarMatrix_diag_nonneg {n : ℕ}
    {P : CStarMatrix (Fin n) (Fin n) A} (hP : 0 ≤ P) (p₀ : Fin n) :
    0 ≤ P p₀ p₀ := by
  let a : A := P p₀ p₀
  have ha_sa : IsSelfAdjoint a := by
    have hstar : (star P) p₀ p₀ = P p₀ p₀ := by rw [hP.isSelfAdjoint.star_eq]
    rw [CStarMatrix.star_apply] at hstar
    exact hstar
  have h3 : 0 ≤ a * a * a := by
    have hsum := CStarMatrix.nonneg_iff_forall_sum_nonneg.mp hP (fun p ↦ if p = p₀ then a else 0)
    have hcollapse : (∑ p : Fin n, ∑ q : Fin n,
        star (if p = p₀ then a else 0) * P p q * (if q = p₀ then a else 0)) = a * a * a := by
      rw [Finset.sum_eq_single p₀]
      · rw [Finset.sum_eq_single p₀]
        · simp [a, ha_sa.star_eq]
        · intro q _ hq; simp [hq]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro p _ hp; simp [hp]
      · intro h; exact absurd (Finset.mem_univ _) h
    rwa [hcollapse] at hsum
  have hcube : a * a * a = cfcₙ (fun t : ℝ ↦ t * t * t) a := by
    have hid : cfcₙ (fun t : ℝ ↦ t) a = a := cfcₙ_id' ℝ a ha_sa
    have h2 : cfcₙ (fun t : ℝ ↦ t * t) a = a * a := by
      rw [cfcₙ_mul (fun t : ℝ ↦ t) (fun t : ℝ ↦ t) a continuousOn_id rfl continuousOn_id rfl, hid]
    rw [cfcₙ_mul (fun t : ℝ ↦ t * t) (fun t : ℝ ↦ t) a
      (continuousOn_id.mul continuousOn_id) (by simp) continuousOn_id rfl, h2, hid]
  rw [hcube] at h3
  have ha_eq : a = cfcₙ (fun t : ℝ ↦ t) a := (cfcₙ_id' ℝ a ha_sa).symm
  change 0 ≤ a
  rw [ha_eq]
  refine cfcₙ_nonneg fun t ht ↦ ?_
  have ht3_mem : t * t * t ∈ quasispectrum ℝ (cfcₙ (fun s : ℝ ↦ s * s * s) a) := by
    rw [cfcₙ_map_quasispectrum (fun s : ℝ ↦ s * s * s) a
      ((continuousOn_id.mul continuousOn_id).mul continuousOn_id) (by simp)]
    exact ⟨t, ht, rfl⟩
  have ht3_nn : 0 ≤ t * t * t := quasispectrum_nonneg_of_nonneg _ h3 (t * t * t) ht3_mem
  by_cases ht0 : 0 ≤ t
  · exact ht0
  · push Not at ht0
    have hsq : 0 < t * t := mul_self_pos.mpr ht0.ne
    have hneg : t * t * t < 0 := mul_neg_of_pos_of_neg hsq ht0
    linarith

/-- `flattenEquiv` preserves positivity. -/
theorem flattenEquiv_nonneg {k n : ℕ}
    {M : CStarMatrix (Fin k) (Fin k) (CStarMatrix (Fin n) (Fin n) A)} (hM : 0 ≤ M) :
    0 ≤ flattenEquiv k n M := by
  rw [CStarMatrix.nonneg_iff_forall_sum_nonneg] at hM ⊢
  intro v
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · let p₀ : Fin n := ⟨0, hn⟩
    let w : Fin k → CStarMatrix (Fin n) (Fin n) A := fun r ↦
      CStarMatrix.ofMatrix <| Matrix.of fun p q ↦ if q = p₀ then v (finProdFinEquiv (r, p)) else 0
    have hdiag := cstarMatrix_diag_nonneg (hM w) p₀
    have hcollapse :
        (∑ r : Fin k, ∑ s : Fin k, star (w r) * M r s * w s) p₀ p₀ =
          ∑ i : Fin (k * n), ∑ j : Fin (k * n), star (v i) * flattenEquiv k n M i j * v j := by
      change (∑ r : Fin k, ∑ s : Fin k, star (w r) * M r s * w s) p₀ p₀ =
        ∑ i : Fin (k * n), ∑ j : Fin (k * n), star (v i) *
          M (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1
            (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2 * v j
      simp only [CStarMatrix.sum_apply, CStarMatrix.mul_apply, CStarMatrix.star_apply, w,
        CStarMatrix.ofMatrix_apply, Matrix.of_apply, ↓reduceIte, Finset.sum_mul]
      have hlhs :
          (∑ r : Fin k, ∑ s : Fin k, ∑ q : Fin n, ∑ p : Fin n,
            star (v (finProdFinEquiv (r, p))) * M r s p q * v (finProdFinEquiv (s, q))) =
            ∑ r : Fin k, ∑ p : Fin n, ∑ q : Fin n, ∑ s : Fin k,
              star (v (finProdFinEquiv (r, p))) * M r s p q * v (finProdFinEquiv (s, q)) := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        have h1 : (∑ s : Fin k, ∑ q : Fin n, ∑ p : Fin n,
            star (v (finProdFinEquiv (r, p))) * M r s p q * v (finProdFinEquiv (s, q))) =
            ∑ q : Fin n, ∑ p : Fin n, ∑ s : Fin k,
              star (v (finProdFinEquiv (r, p))) * M r s p q * v (finProdFinEquiv (s, q)) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun q _ ↦ Finset.sum_comm
        rw [h1, Finset.sum_comm]
      have hrhs1 :
          (∑ i : Fin (k * n), ∑ j : Fin (k * n), star (v i) *
            M (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1
              (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2 * v j) =
            ∑ r : Fin k, ∑ p : Fin n, ∑ j : Fin (k * n), star (v (finProdFinEquiv (r, p))) *
              M r (finProdFinEquiv.symm j).1 p (finProdFinEquiv.symm j).2 * v j := by
        rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type (γ := A)]
        simp only [Equiv.symm_apply_apply]
      rw [hlhs, hrhs1]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      have hrhs2 :
          (∑ j : Fin (k * n), star (v (finProdFinEquiv (r, p))) *
            M r (finProdFinEquiv.symm j).1 p (finProdFinEquiv.symm j).2 * v j) =
            ∑ s : Fin k, ∑ q' : Fin n, star (v (finProdFinEquiv (r, p))) *
              M r s p q' * v (finProdFinEquiv (s, q')) := by
        rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type (γ := A)]
        simp only [Equiv.symm_apply_apply]
      rw [hrhs2, Finset.sum_comm]
    rwa [hcollapse] at hdiag

/-- `flattenEquiv` preserves Cuntz subequivalence. -/
theorem flattenEquiv_cuntzSubequiv {k n : ℕ}
    {M₁ M₂ : CStarMatrix (Fin k) (Fin k) (CStarMatrix (Fin n) (Fin n) A)}
    (h12 : CStarAlgebra.CuntzSubequiv M₁ M₂) :
    CStarAlgebra.CuntzSubequiv (flattenEquiv k n M₁) (flattenEquiv k n M₂) := by
  intro ε hε
  obtain ⟨d, hd⟩ := h12 ε hε
  refine ⟨flattenEquiv k n d, ?_⟩
  have hsub :
      star (flattenEquiv k n d) * flattenEquiv k n M₂ * flattenEquiv k n d -
        flattenEquiv k n M₁ =
        flattenEquiv k n (star d * M₂ * d - M₁) := by
    simp only [map_sub, map_mul, map_star]
  rw [hsub]
  exact (NonUnitalStarAlgHom.norm_apply_le (flattenEquiv (A := A) k n) _).trans_lt hd

/-- Flattening $k$ copies of a $1 \times 1$ block gives `repeatBlockMatrix k x`
(up to `k * 1 = k`). -/
theorem flattenEquiv_repeatBlockMatrix_ofOne {k n : ℕ}
    {x : CStarMatrix (Fin n) (Fin n) A} (hx : 0 ≤ x) :
    flattenEquiv (k * 1) n (repeatBlockMatrix k (StabilizedPos.ofOne hx).mat) =
      reindexMatrix (finCongr (congrArg (· * n) (Nat.mul_one k))) (repeatBlockMatrix k x) := by
  ext i j
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact absurd i.2 (by simp)
  · let m₁ : CStarMatrix (Fin 1) (Fin 1) (CStarMatrix (Fin n) (Fin n) A) :=
      (StabilizedPos.ofOne hx).mat
    have hm₁ : ∀ p q : Fin 1, m₁ p q = x := StabilizedPos.ofOne_mat_apply hx
    change flattenEquiv (k * 1) n (repeatBlockMatrix k m₁) i j = _
    rw [flattenEquiv_apply, reindexMatrix_apply, repeatBlockMatrix_apply, repeatBlockMatrix_apply]
    by_cases h1 : (finProdFinEquiv.symm i).1 = (finProdFinEquiv.symm j).1
    · have h2 : (finProdFinEquiv.symm (finCongr (congrArg (· * n) (Nat.mul_one k)) i)).1 =
          (finProdFinEquiv.symm (finCongr (congrArg (· * n) (Nat.mul_one k)) j)).1 := by
        simp only [finProdFinEquiv_symm_apply, finCongr_apply, Fin.divNat] at h1 ⊢
        have h1' := congrArg Fin.val h1; dsimp at h1'
        ext; dsimp; omega
      simp only [h1, h2, ↓reduceIte, hm₁]
      rfl
    · have h1_div : (finProdFinEquiv.symm (finProdFinEquiv.symm i).1).1 ≠
          (finProdFinEquiv.symm (finProdFinEquiv.symm j).1).1 := by
        simp only [finProdFinEquiv_symm_apply, Fin.divNat] at h1 ⊢
        intro h; apply h1
        have hv := congrArg Fin.val h; dsimp at hv
        ext; dsimp; omega
      have h2 : (finProdFinEquiv.symm (finCongr (congrArg (· * n) (Nat.mul_one k)) i)).1 ≠
          (finProdFinEquiv.symm (finCongr (congrArg (· * n) (Nat.mul_one k)) j)).1 := by
        simp only [finProdFinEquiv_symm_apply, finCongr_apply, Fin.divNat] at h1 ⊢
        intro h2'; apply h1
        have h2'' := congrArg Fin.val h2'; dsimp at h2''
        ext; dsimp; omega
      simp only [h1_div, h2, ↓reduceIte, CStarMatrix.zero_apply]

/-- Flattening a padded $1 \times 1$ block gives `padToMatrix (N * n) x`. -/
theorem flattenEquiv_padToMatrix_ofOne {N n : ℕ}
    {x : CStarMatrix (Fin n) (Fin n) A} (hx : 0 ≤ x) :
    flattenEquiv N n (padToMatrix N (StabilizedPos.ofOne hx).mat) =
      padToMatrix (N * n) x := by
  ext i j
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact absurd i.2 (by simp)
  · let m₁ : CStarMatrix (Fin 1) (Fin 1) (CStarMatrix (Fin n) (Fin n) A) :=
      (StabilizedPos.ofOne hx).mat
    have hm₁ : ∀ p q : Fin 1, m₁ p q = x := StabilizedPos.ofOne_mat_apply hx
    change flattenEquiv N n (padToMatrix N m₁) i j = _
    rw [flattenEquiv_apply, padToMatrix_apply, padToMatrix_apply]
    simp only [finProdFinEquiv_symm_apply, Fin.divNat, Fin.modNat]
    by_cases hi : i.1 < n
    · by_cases hj : j.1 < n
      · have hdi : i.1 / n < 1 := Nat.div_lt_of_lt_mul (by omega)
        have hdj : j.1 / n < 1 := Nat.div_lt_of_lt_mul (by omega)
        simp only [hi, hj, hdi, hdj, ↓reduceDIte, hm₁]
        exact congr_arg₂ x (Fin.ext (Nat.mod_eq_of_lt hi)) (Fin.ext (Nat.mod_eq_of_lt hj))
      · have hdj : ¬ j.1 / n < 1 := by
          rw [not_lt]; exact (Nat.le_div_iff_mul_le hn).mpr (by simpa using Nat.le_of_not_lt hj)
        simp [hi, hj, hdj]
    · have hdi : ¬ i.1 / n < 1 := by
        rw [not_lt]; exact (Nat.le_div_iff_mul_le hn).mpr (by simpa using Nat.le_of_not_lt hi)
      simp [hi, hdi]

/-- Flattening `blockDiagMatrix M₁ M₂` is Cuntz equivalent to `blockDiagMatrix` of the
flattened blocks (up to `(k₁ + k₂) * n = k₁ * n + k₂ * n`). -/
theorem flattenEquiv_blockDiagMatrix {k₁ k₂ n : ℕ}
    {M₁ : CStarMatrix (Fin k₁) (Fin k₁) (CStarMatrix (Fin n) (Fin n) A)}
    {M₂ : CStarMatrix (Fin k₂) (Fin k₂) (CStarMatrix (Fin n) (Fin n) A)}
    (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) :
    CStarAlgebra.CuntzEquiv
      (flattenEquiv (k₁ + k₂) n (blockDiagMatrix M₁ M₂))
      (reindexMatrix (finCongr (Nat.add_mul k₁ k₂ n))
        (blockDiagMatrix (flattenEquiv k₁ n M₁) (flattenEquiv k₂ n M₂))) := by
  let σ' : Fin ((k₁ + k₂) * n) ≃ Fin ((k₁ + k₂) * n) := Equiv.refl _
  have hentry : ∀ i j : Fin ((k₁ + k₂) * n),
      reindexMatrix (finCongr (Nat.add_mul k₁ k₂ n))
        (blockDiagMatrix (flattenEquiv k₁ n M₁) (flattenEquiv k₂ n M₂)) (σ' i) (σ' j) =
        flattenEquiv (k₁ + k₂) n (blockDiagMatrix M₁ M₂) i j := by
    intro i j
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact absurd i.2 (by simp)
    · change blockDiagMatrix (flattenEquiv k₁ n M₁) (flattenEquiv k₂ n M₂)
          (finCongr (Nat.add_mul k₁ k₂ n) (σ' i))
          (finCongr (Nat.add_mul k₁ k₂ n) (σ' j)) =
        (blockDiagMatrix M₁ M₂) (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1
          (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2
      simp only [σ', Equiv.refl_apply, blockDiagMatrix_apply, finProdFinEquiv_symm_apply,
        finCongr_apply, Fin.val_cast, Fin.divNat, Fin.modNat]
      by_cases hi : i.1 < k₁ * n
      · by_cases hj : j.1 < k₁ * n
        · have hdi : i.1 / n < k₁ := (Nat.div_lt_iff_lt_mul hn).mpr hi
          have hdj : j.1 / n < k₁ := (Nat.div_lt_iff_lt_mul hn).mpr hj
          simp only [hi, hj, hdi, hdj, ↓reduceDIte, flattenEquiv_apply, finProdFinEquiv_symm_apply,
            Fin.divNat, Fin.modNat]
        · have hdi : i.1 / n < k₁ := (Nat.div_lt_iff_lt_mul hn).mpr hi
          have hdj : ¬ j.1 / n < k₁ := by
            rw [not_lt]; exact (Nat.le_div_iff_mul_le hn).mpr (Nat.le_of_not_lt hj)
          simp [hi, hj, hdi, hdj]
      · by_cases hj : j.1 < k₁ * n
        · have hdi : ¬ i.1 / n < k₁ := by
            rw [not_lt]; exact (Nat.le_div_iff_mul_le hn).mpr (Nat.le_of_not_lt hi)
          have hdj : j.1 / n < k₁ := (Nat.div_lt_iff_lt_mul hn).mpr hj
          simp [hi, hj, hdi, hdj]
        · have hdi : ¬ i.1 / n < k₁ := by
            rw [not_lt]; exact (Nat.le_div_iff_mul_le hn).mpr (Nat.le_of_not_lt hi)
          have hdj : ¬ j.1 / n < k₁ := by
            rw [not_lt]; exact (Nat.le_div_iff_mul_le hn).mpr (Nat.le_of_not_lt hj)
          have hri : k₁ * n ≤ i.1 := Nat.le_of_not_lt hi
          have hrj : k₁ * n ≤ j.1 := Nat.le_of_not_lt hj
          have hsubi : (i.1 - k₁ * n) / n + k₁ = i.1 / n := by
            have h := Nat.add_mul_div_left (i.1 - k₁ * n) k₁ hn
            rw [mul_comm n k₁, Nat.sub_add_cancel hri] at h
            exact h.symm
          have hsubj : (j.1 - k₁ * n) / n + k₁ = j.1 / n := by
            have h := Nat.add_mul_div_left (j.1 - k₁ * n) k₁ hn
            rw [mul_comm n k₁, Nat.sub_add_cancel hrj] at h
            exact h.symm
          have hmodi : (i.1 - k₁ * n) % n = i.1 % n := by
            have h := Nat.add_mul_mod_self_left (i.1 - k₁ * n) n k₁
            rw [mul_comm n k₁, Nat.sub_add_cancel hri] at h
            exact h.symm
          have hmodj : (j.1 - k₁ * n) % n = j.1 % n := by
            have h := Nat.add_mul_mod_self_left (j.1 - k₁ * n) n k₁
            rw [mul_comm n k₁, Nat.sub_add_cancel hrj] at h
            exact h.symm
          have hdi2 : i.1 / n - k₁ < k₂ := by
            rw [Nat.sub_lt_iff_lt_add (Nat.le_of_not_lt hdi)]
            have hlt : i.1 < (k₂ + k₁) * n := by
              calc i.1 < (k₁ + k₂) * n := i.2
                _ = (k₂ + k₁) * n := by ring
            exact (Nat.div_lt_iff_lt_mul hn).mpr hlt
          have hdj2 : j.1 / n - k₁ < k₂ := by
            rw [Nat.sub_lt_iff_lt_add (Nat.le_of_not_lt hdj)]
            have hlt : j.1 < (k₂ + k₁) * n := by
              calc j.1 < (k₁ + k₂) * n := j.2
                _ = (k₂ + k₁) * n := by ring
            exact (Nat.div_lt_iff_lt_mul hn).mpr hlt
          simp only [hi, hj, hdi, hdj, ↓reduceDIte, flattenEquiv_apply, finProdFinEquiv_symm_apply,
            Fin.divNat, Fin.modNat]
          have h1 : (⟨(i.1 - k₁ * n) / n, by omega⟩ : Fin k₂) = ⟨i.1 / n - k₁, hdi2⟩ :=
            Fin.ext (by dsimp; omega)
          have h2 : (⟨(j.1 - k₁ * n) / n, by omega⟩ : Fin k₂) = ⟨j.1 / n - k₁, hdj2⟩ :=
            Fin.ext (by dsimp; omega)
          have h3 : (⟨(i.1 - k₁ * n) % n, Nat.mod_lt _ hn⟩ : Fin n) = ⟨i.1 % n, Nat.mod_lt _ hn⟩ :=
            Fin.ext hmodi
          have h4 : (⟨(j.1 - k₁ * n) % n, Nat.mod_lt _ hn⟩ : Fin n) = ⟨j.1 % n, Nat.mod_lt _ hn⟩ :=
            Fin.ext hmodj
          exact congr (congr (congr (congrArg M₂ h1) h2) h3) h4
  refine ⟨cuntzSubequiv_of_perm
      (flattenEquiv_nonneg (blockDiagMatrix_nonneg hM₁ hM₂)) σ' hentry, ?_⟩
  refine cuntzSubequiv_of_perm
      (reindexMatrix_nonneg _
        (blockDiagMatrix_nonneg (flattenEquiv_nonneg hM₁) (flattenEquiv_nonneg hM₂)))
      σ'.symm fun i j ↦ ?_
  have h := hentry (σ'.symm i) (σ'.symm j)
  simpa only [Equiv.apply_symm_apply] using h.symm

omit [PartialOrder A] [StarOrderedRing A] in
/-- Flattening a padded block matrix equals padding the flattened block matrix. -/
theorem flattenEquiv_padToMatrix {k M n : ℕ}
    {x : CStarMatrix (Fin k) (Fin k) (CStarMatrix (Fin n) (Fin n) A)} :
    flattenEquiv M n (padToMatrix M x) = padToMatrix (M * n) (flattenEquiv k n x) := by
  ext i j
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact absurd i.2 (by simp)
  · change (padToMatrix M x) (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1
        (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2 =
      padToMatrix (M * n) (flattenEquiv k n x) i j
    simp only [padToMatrix_apply, flattenEquiv_apply, finProdFinEquiv_symm_apply,
      Fin.divNat, Fin.modNat]
    by_cases hi : i.1 < k * n
    · have hdi : i.1 / n < k := (Nat.div_lt_iff_lt_mul hn).mpr hi
      by_cases hj : j.1 < k * n
      · have hdj : j.1 / n < k := (Nat.div_lt_iff_lt_mul hn).mpr hj
        simp only [hi, hj, hdi, hdj, ↓reduceDIte]
      · have hdj : ¬ j.1 / n < k := by
          rw [not_lt]; exact (Nat.le_div_iff_mul_le hn).mpr (Nat.le_of_not_lt hj)
        simp [hi, hj, hdi, hdj]
    · have hdi : ¬ i.1 / n < k := by
        rw [not_lt]; exact (Nat.le_div_iff_mul_le hn).mpr (Nat.le_of_not_lt hi)
      simp [hi, hdi]

/-- Flattening $k$ copies of a block matrix is Cuntz equivalent (up to `Nat.mul_assoc`)
to `repeatBlockMatrix k` of the flattened block. -/
theorem flattenEquiv_repeatBlockMatrix_cuntzEquiv {k N n : ℕ}
    {x : CStarMatrix (Fin N) (Fin N) (CStarMatrix (Fin n) (Fin n) A)} (hx : 0 ≤ x) :
    CStarAlgebra.CuntzEquiv
      (flattenEquiv (k * N) n (repeatBlockMatrix k x))
      (reindexMatrix (finCongr (Nat.mul_assoc k N n))
        (repeatBlockMatrix k (flattenEquiv N n x))) := by
  let σ : Fin (k * N * n) ≃ Fin (k * (N * n)) :=
    finProdFinEquiv.symm.trans <|
      (Equiv.prodCongr finProdFinEquiv.symm (Equiv.refl (Fin n))).trans <|
      (Equiv.prodAssoc (Fin k) (Fin N) (Fin n)).trans <|
      (Equiv.prodCongr (Equiv.refl (Fin k)) finProdFinEquiv).trans finProdFinEquiv
  let σ' : Fin (k * N * n) ≃ Fin (k * N * n) :=
    σ.trans (finCongr (Nat.mul_assoc k N n).symm)
  have hentry : ∀ i j : Fin (k * N * n),
      reindexMatrix (finCongr (Nat.mul_assoc k N n))
        (repeatBlockMatrix k (flattenEquiv N n x)) (σ' i) (σ' j) =
        flattenEquiv (k * N) n (repeatBlockMatrix k x) i j := by
    intro i j
    have hsi : finProdFinEquiv.symm (finCongr (Nat.mul_assoc k N n) (σ' i)) =
        ((finProdFinEquiv.symm (finProdFinEquiv.symm i).1).1,
         finProdFinEquiv ((finProdFinEquiv.symm (finProdFinEquiv.symm i).1).2,
           (finProdFinEquiv.symm i).2)) := by
      ext <;> simp [σ', σ]
    have hsj : finProdFinEquiv.symm (finCongr (Nat.mul_assoc k N n) (σ' j)) =
        ((finProdFinEquiv.symm (finProdFinEquiv.symm j).1).1,
         finProdFinEquiv ((finProdFinEquiv.symm (finProdFinEquiv.symm j).1).2,
           (finProdFinEquiv.symm j).2)) := by
      ext <;> simp [σ', σ]
    change repeatBlockMatrix k (flattenEquiv N n x)
        (finCongr (Nat.mul_assoc k N n) (σ' i))
        (finCongr (Nat.mul_assoc k N n) (σ' j)) =
      (repeatBlockMatrix k x) (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1
        (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2
    simp only [repeatBlockMatrix_apply, hsi, hsj]
    by_cases h1 : (finProdFinEquiv.symm (finProdFinEquiv.symm i).1).1 =
        (finProdFinEquiv.symm (finProdFinEquiv.symm j).1).1
    · by_cases h2 : (finProdFinEquiv.symm (finProdFinEquiv.symm i).1).2 =
          (finProdFinEquiv.symm (finProdFinEquiv.symm j).1).2
      · have h12 : (finProdFinEquiv.symm i).1 = (finProdFinEquiv.symm j).1 :=
          finProdFinEquiv.symm.injective (Prod.ext h1 h2)
        simp only [h12, ↓reduceIte, flattenEquiv_apply, Equiv.symm_apply_apply]
      · have h12 : (finProdFinEquiv.symm i).1 ≠ (finProdFinEquiv.symm j).1 := fun heq ↦
          h2 (congrArg Prod.snd (congrArg finProdFinEquiv.symm heq))
        simp only [h1, ↓reduceIte, flattenEquiv_apply, Equiv.symm_apply_apply]
    · simp only [h1, ↓reduceIte]; rfl
  refine ⟨cuntzSubequiv_of_perm
      (flattenEquiv_nonneg (repeatBlockMatrix_nonneg k hx)) σ' hentry, ?_⟩
  refine cuntzSubequiv_of_perm
      (reindexMatrix_nonneg _ (repeatBlockMatrix_nonneg k (flattenEquiv_nonneg hx)))
      σ'.symm fun i j ↦ ?_
  have h := hentry (σ'.symm i) (σ'.symm j)
  simpa only [Equiv.apply_symm_apply] using h.symm

end PaddingAndBlocks

section SubalgebraMatrices

variable {E : Type*} [NonUnitalCStarAlgebra E] [PartialOrder E] [StarOrderedRing E]

/-- Entrywise $*$-homomorphism $\mathrm{M}_k(B) \to^{\star} \mathrm{M}_k(E)$ induced by a
$C^*$-subalgebra $B \subseteq E$. -/
def mapMatrixSubalgebraHom (B : NonUnitalStarSubalgebra ℂ E) (k : ℕ) :
    CStarMatrix (Fin k) (Fin k) B →⋆ₙₐ[ℂ] CStarMatrix (Fin k) (Fin k) E where
  toFun M := CStarMatrix.ofMatrix <| Matrix.of fun i j ↦ (M i j : E)
  map_mul' M₁ M₂ := by ext i j; simp [CStarMatrix.mul_apply, B.coe_mul, B.coe_sum]
  map_add' M₁ M₂ := by ext i j; simp [B.coe_add]
  map_zero' := by ext i j; simp
  map_smul' z M := by ext i j; simp [B.coe_smul]
  map_star' M := by ext i j; simp [CStarMatrix.star_apply]

omit [PartialOrder E] [StarOrderedRing E] in
/-- Entrywise evaluation of `mapMatrixSubalgebraHom`. -/
lemma mapMatrixSubalgebraHom_apply (B : NonUnitalStarSubalgebra ℂ E) (k : ℕ)
    (M : CStarMatrix (Fin k) (Fin k) B) (i j : Fin k) :
    mapMatrixSubalgebraHom B k M i j = (M i j : E) := rfl

/-- `mapMatrixSubalgebraHom` preserves positivity. -/
theorem mapMatrixSubalgebraHom_nonneg (B : NonUnitalStarSubalgebra ℂ E)
    [IsClosed (B : Set E)] {k : ℕ}
    {M : CStarMatrix (Fin k) (Fin k) B} (hM : 0 ≤ M) :
    0 ≤ mapMatrixSubalgebraHom B k M := by
  have hs := CFC.sqrt_nonneg M
  have hsq : star (CFC.sqrt M) * CFC.sqrt M = M := by
    rw [hs.isSelfAdjoint.star_eq, CFC.sqrt_mul_sqrt_self M hM]
  rw [← hsq, map_mul, map_star]
  exact star_mul_self_nonneg _

/-- `mapMatrixSubalgebraHom` preserves Cuntz subequivalence. -/
theorem mapMatrixSubalgebraHom_cuntzSubequiv (B : NonUnitalStarSubalgebra ℂ E)
    [IsClosed (B : Set E)] {k : ℕ}
    {M₁ M₂ : CStarMatrix (Fin k) (Fin k) B}
    (h12 : CStarAlgebra.CuntzSubequiv M₁ M₂) :
    CStarAlgebra.CuntzSubequiv (mapMatrixSubalgebraHom B k M₁)
      (mapMatrixSubalgebraHom B k M₂) := by
  intro ε hε
  obtain ⟨d, hd⟩ := h12 ε hε
  refine ⟨mapMatrixSubalgebraHom B k d, ?_⟩
  have hsub :
      star (mapMatrixSubalgebraHom B k d) * mapMatrixSubalgebraHom B k M₂ *
        mapMatrixSubalgebraHom B k d - mapMatrixSubalgebraHom B k M₁ =
        mapMatrixSubalgebraHom B k (star d * M₂ * d - M₁) := by
    simp only [map_sub, map_mul, map_star]
  rw [hsub]
  exact (NonUnitalStarAlgHom.norm_apply_le (mapMatrixSubalgebraHom B k) _).trans_lt hd

omit [PartialOrder E] [StarOrderedRing E] in
/-- `mapMatrixSubalgebraHom` preserves $*$-projections. -/
theorem mapMatrixSubalgebraHom_isStarProjection (B : NonUnitalStarSubalgebra ℂ E) {k : ℕ}
    {P : CStarMatrix (Fin k) (Fin k) B} (hP : IsStarProjection P) :
    IsStarProjection (mapMatrixSubalgebraHom B k P) :=
  ⟨by rw [IsIdempotentElem, ← map_mul, hP.isIdempotentElem.eq],
   by rw [IsSelfAdjoint, ← map_star, hP.isSelfAdjoint.star_eq]⟩

end SubalgebraMatrices

end Papers.arxiv_2310_12548
