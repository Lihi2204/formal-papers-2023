module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Pickard, Can Chen, Cooper Stansbury,
   Amit Surana, Anthony M. Bloch, Indika Rajapakse, "Kronecker Product of Tensors and
   Hypergraphs: Structure and Dynamics", arXiv:2305.03875v4, https://arxiv.org/abs/2305.03875,
   DOI: https://doi.org/10.1137/23m1592547. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_03875.TuckerAndCPD
public import PaperLib.LinearAlgebra.TensorProduct.TensorTrain
public import PaperLib.NumericalAnalysis.LinearAlgebra.TensorTrain

import Mathlib.Data.Fin.Tuple.Basic

/-!
# Tensor Train Decompositions of Tensor Kronecker Products

Formalization of the Tensor Train decomposition (TTD) portions of Sections 2.1.3 and 2.6
(`main.tex`, lines 326–333 and 574–591; Definition 2.12 and
Property 2.18) of Pickard, Chen, Stansbury, Surana, Bloch, and Rajapakse,
*Kronecker Product of Tensors and Hypergraphs: Structure and Dynamics* (`arXiv:2305.03875v4`).

## Main declarations

- **Tensor Train fiber outer-sum & open-boundary bridges**:
  `ttFiberOuterSum`, `ttFiberOuterSum_def`, `ttFiberOuterSum_apply`,
  `ttFiberOuterSum_eq_ttReconstruct`, `ttFiberOuterSum_eq_sum_prefixMat`,
  `ttFiberOuterSum_eq_eval`.
- **Kronecker product of Tensor Train decompositions**:
  `ttCoresKronecker`, `ttCoresKronecker_def`, `ttCoresKronecker_apply`, `ttCoresKronecker_fiber`,
  `ttFiberOuterSum_kronecker`, `ttDecompKronecker`, `ttDecompKronecker_cores`,
  `ttDecompKronecker_prefixMat`, `ttDecompKronecker_eval`, `admitsTTWithRanks_finTensorKronecker`.

## Source correspondence

- Definition 2.12 (`\label{def: TTD}`, `main.tex:326–333`): `ttFiberOuterSum`,
  `ttFiberOuterSum_eq_ttReconstruct`, `ttFiberOuterSum_eq_eval`.
- Property 2.18 (`\label{prop: kron TTD}`, `main.tex:574–591`): `ttCoresKronecker`,
  `ttCoresKronecker_fiber`, `ttFiberOuterSum_kronecker`, `ttDecompKronecker`,
  `ttDecompKronecker_eval`, `admitsTTWithRanks_finTensorKronecker`.
-/

public section

open Matrix TensorTrain
open scoped Finset

namespace Papers.arxiv_2305_03875

/-- Fiber outer-product sum representation of a Tensor Train decomposition. -/
def ttFiberOuterSum {k : ℕ} {n : Fin k → ℕ} {r : Fin (k + 1) → ℕ} {R : Type*} [CommSemiring R]
    (cores : (p : Fin k) → Fin (r p.castSucc) → Fin (n p) → Fin (r p.succ) → R) :
    ((p : Fin k) → Fin (n p)) → R :=
  ∑ j : (q : Fin (k + 1)) → Fin (r q),
    Matrix.outerProd (fun p a ↦ cores p (j p.castSucc) a (j p.succ))

theorem ttFiberOuterSum_def {k : ℕ} {n : Fin k → ℕ} {r : Fin (k + 1) → ℕ} {R : Type*}
    [CommSemiring R] (cores : (p : Fin k) → Fin (r p.castSucc) → Fin (n p) → Fin (r p.succ) → R) :
    ttFiberOuterSum cores = ∑ j : (q : Fin (k + 1)) → Fin (r q),
      Matrix.outerProd (fun p a ↦ cores p (j p.castSucc) a (j p.succ)) := by rfl

@[simp, grind =] theorem ttFiberOuterSum_apply {k : ℕ} {n : Fin k → ℕ} {r : Fin (k + 1) → ℕ}
    {R : Type*} [CommSemiring R]
    (cores : (p : Fin k) → Fin (r p.castSucc) → Fin (n p) → Fin (r p.succ) → R)
    (idx : (p : Fin k) → Fin (n p)) :
    ttFiberOuterSum cores idx = ∑ j : (q : Fin (k + 1)) → Fin (r q),
      ∏ p : Fin k, cores p (j p.castSucc) (idx p) (j p.succ) := by
  simp only [ttFiberOuterSum_def, Finset.sum_apply, Matrix.outerProd_apply]

/-- On `Matrix.TTCore`, `ttFiberOuterSum` agrees identically with `Matrix.ttReconstruct`. -/
theorem ttFiberOuterSum_eq_ttReconstruct {k : ℕ} {n : Fin k → ℕ} {r : Fin (k + 1) → ℕ}
    {R : Type*} [CommSemiring R] (C : Matrix.TTCore R n r) :
    ttFiberOuterSum C.core = Matrix.ttReconstruct C := by
  funext idx; simp only [ttFiberOuterSum_apply, Matrix.ttReconstruct_def]; rfl

/-- `ttFiberOuterSum T.cores idx` equals the sum of all entries of `T.prefixMat k le_rfl idx`. -/
theorem ttFiberOuterSum_eq_sum_prefixMat {k : ℕ} {n : Fin k → ℕ} {r : Fin (k + 1) → ℕ}
    {R : Type*} [CommSemiring R] (T : TensorTrain.TTDecomposition k n r R)
    (idx : (p : Fin k) → Fin (n p)) :
    ttFiberOuterSum T.cores idx =
      ∑ α₀ : Fin (r ⟨0, Nat.zero_lt_succ k⟩), ∑ αₖ : Fin (r ⟨k, Nat.lt_succ_self k⟩),
        T.prefixMat k le_rfl idx α₀ αₖ := by
  have hpref : ∀ (m : ℕ) (hm : m ≤ k) (β : Fin (r ⟨m, Nat.lt_succ_of_le hm⟩)),
      (∑ α₀ : Fin (r ⟨0, Nat.zero_lt_succ k⟩), T.prefixMat m hm idx α₀ β) =
        ∑ j : (q : Fin m) → Fin (r ⟨q.1, by omega⟩),
          ∏ p : Fin m, T.cores ⟨p.1, by omega⟩ (j p) (idx ⟨p.1, by omega⟩)
            (if hp : p.1 + 1 < m then j ⟨p.1 + 1, hp⟩
             else Fin.cast (congr_arg r (Fin.ext (by dsimp; omega))) β) := by
    intro m hm; induction m with
    | zero =>
      intro β; rw [TensorTrain.TTDecomposition.prefixMat_zero]
      rw [Finset.sum_eq_single (f := fun α₀ ↦ (1 : Matrix _ _ R) α₀ β) β
        (fun α _ hne ↦ Matrix.one_apply_ne hne)
        (fun h ↦ False.elim (h (Finset.mem_univ β))), Matrix.one_apply_eq]; simp
    | succ m ih =>
      intro γ; simp only [TensorTrain.TTDecomposition.prefixMat_succ, Matrix.mul_apply,
        TensorTrain.TTDecomposition.slice_apply]
      rw [Finset.sum_comm]; simp_rw [← Finset.sum_mul, ih (Nat.le_of_succ_le hm), Finset.sum_mul]
      let e := Fin.snocEquiv (fun q : Fin (m + 1) ↦ Fin (r ⟨q.1, by omega⟩))
      rw [← Fintype.sum_prod_type', ← e.sum_comp]
      refine Finset.sum_congr rfl fun ⟨β, j⟩ _ ↦ ?_
      rw [Fin.prod_univ_castSucc]; congr 1
      · refine Finset.prod_congr rfl fun p _ ↦ ?_
        have hcast : e (β, j) p.castSucc = j p := by simp [e]
        simp only [Fin.val_castSucc, Nat.succ_lt_succ p.2, ↓reduceDIte, hcast]; congr 1
        by_cases hpm : p.1 + 1 < m
        · simp only [hpm, ↓reduceDIte]; let q : Fin m := ⟨p.1 + 1, hpm⟩
          refine (?_ : e (β, j) q.castSucc = j q).symm
          simp only [e, Fin.snocEquiv_apply, Fin.snoc_castSucc]
        · simp only [hpm, ↓reduceDIte]; apply Fin.ext
          have hlast : (⟨p.1 + 1, Nat.succ_lt_succ p.2⟩ : Fin (m + 1)) = Fin.last m :=
            Fin.ext (by dsimp; omega)
          rw [congr_arg (fun q ↦ (e (β, j) q).1) hlast]; simp [e]
      · have hself : e (β, j) (Fin.last m) = β := by simp [e]
        simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte, hself]; congr 1
  rw [Finset.sum_comm (f := fun α₀ αₖ ↦ T.prefixMat k le_rfl idx α₀ αₖ)]; simp_rw [hpref k le_rfl]
  let e := Fin.snocEquiv (fun q : Fin (k + 1) ↦ Fin (r q))
  rw [ttFiberOuterSum_apply, ← e.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun αₖ _ ↦ Finset.sum_congr rfl fun j _ ↦
    Finset.prod_congr rfl fun p _ ↦ ?_
  have hcast : e (αₖ, j) p.castSucc = j p := by simp [e]
  rw [hcast]; congr 1
  by_cases hps : p.1 + 1 < k
  · simp only [hps, ↓reduceDIte]; let q : Fin k := ⟨p.1 + 1, hps⟩
    exact (by simp only [e, Fin.snocEquiv_apply, Fin.snoc_castSucc] : e (αₖ, j) q.castSucc = j q)
  · simp only [hps, ↓reduceDIte]; apply Fin.ext
    have hlast : p.succ = Fin.last k := Fin.ext (by dsimp; omega)
    rw [congr_arg (fun q ↦ (e (αₖ, j) q).1) hlast]; simp [e]

/-- Under unit boundary ranks `r 0 = 1` and `r (Fin.last k) = 1`, `ttFiberOuterSum T.cores` equals
`TensorTrain.TTDecomposition.eval T`. -/
theorem ttFiberOuterSum_eq_eval {k : ℕ} {n : Fin k → ℕ} {r : Fin (k + 1) → ℕ}
    {R : Type*} [CommSemiring R] [NeZero (r 0)] [NeZero (r (Fin.last k))]
    (T : TensorTrain.TTDecomposition k n r R) (hr0 : r 0 = 1) (hrk : r (Fin.last k) = 1) :
    ttFiberOuterSum T.cores = T.eval := by
  funext idx; rw [ttFiberOuterSum_eq_sum_prefixMat, TensorTrain.TTDecomposition.eval_def]
  have h0eq : (⟨0, Nat.zero_lt_succ k⟩ : Fin (k + 1)) = 0 := Fin.ext (by simp)
  have hkeq : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) = Fin.last k := rfl
  refine (Finset.sum_eq_single (f := fun α₀ ↦ ∑ αₖ, T.prefixMat k le_rfl idx α₀ αₖ)
    ⟨0, NeZero.pos (r 0)⟩ (fun α₀ _ hne ↦ False.elim (hne (Fin.ext (by
      have hlt : α₀.1 < 1 := by simpa [h0eq, hr0] using α₀.2
      dsimp; omega)))) (fun h ↦ False.elim (h (Finset.mem_univ _)))).trans ?_
  exact Finset.sum_eq_single (f := fun αₖ ↦ T.prefixMat k le_rfl idx ⟨0, NeZero.pos (r 0)⟩ αₖ)
    ⟨0, NeZero.pos (r (Fin.last k))⟩ (fun αₖ _ hne ↦ False.elim (hne (Fin.ext (by
      have hlt : αₖ.1 < 1 := by simpa [hkeq, hrk] using αₖ.2
      dsimp; omega)))) (fun h ↦ False.elim (h (Finset.mem_univ _)))

/-- Modewise Kronecker product $\mathsf{B}^{(p)} \otimes \mathsf{C}^{(p)}$ of TT-core families. -/
def ttCoresKronecker {k : ℕ} {n m : Fin k → ℕ} {r s : Fin (k + 1) → ℕ} {R : Type*} [Mul R]
    (cores₁ : (p : Fin k) → Fin (r p.castSucc) → Fin (n p) → Fin (r p.succ) → R)
    (cores₂ : (p : Fin k) → Fin (s p.castSucc) → Fin (m p) → Fin (s p.succ) → R)
    (p : Fin k) (α : Fin (r p.castSucc * s p.castSucc))
    (a : Fin (n p * m p)) (β : Fin (r p.succ * s p.succ)) : R :=
  cores₁ p (finProdFinEquiv.symm α).1 (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm β).1 *
    cores₂ p (finProdFinEquiv.symm α).2 (finProdFinEquiv.symm a).2 (finProdFinEquiv.symm β).2

theorem ttCoresKronecker_def {k : ℕ} {n m : Fin k → ℕ} {r s : Fin (k + 1) → ℕ} {R : Type*} [Mul R]
    (cores₁ : (p : Fin k) → Fin (r p.castSucc) → Fin (n p) → Fin (r p.succ) → R)
    (cores₂ : (p : Fin k) → Fin (s p.castSucc) → Fin (m p) → Fin (s p.succ) → R) :
    ttCoresKronecker cores₁ cores₂ = fun p α a β ↦
      cores₁ p (finProdFinEquiv.symm α).1 (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm β).1 *
        cores₂ p (finProdFinEquiv.symm α).2 (finProdFinEquiv.symm a).2
          (finProdFinEquiv.symm β).2 := by rfl

@[simp, grind =] theorem ttCoresKronecker_apply {k : ℕ} {n m : Fin k → ℕ} {r s : Fin (k + 1) → ℕ}
    {R : Type*} [Mul R]
    (cores₁ : (p : Fin k) → Fin (r p.castSucc) → Fin (n p) → Fin (r p.succ) → R)
    (cores₂ : (p : Fin k) → Fin (s p.castSucc) → Fin (m p) → Fin (s p.succ) → R)
    (p : Fin k) (α : Fin (r p.castSucc * s p.castSucc))
    (a : Fin (n p * m p)) (β : Fin (r p.succ * s p.succ)) :
    ttCoresKronecker cores₁ cores₂ p α a β =
      cores₁ p (finProdFinEquiv.symm α).1 (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm β).1 *
        cores₂ p (finProdFinEquiv.symm α).2 (finProdFinEquiv.symm a).2
          (finProdFinEquiv.symm β).2 := by rfl

/-- Mode-2 fiber of `ttCoresKronecker` equals `Matrix.vecKronecker` of the factor core fibers. -/
theorem ttCoresKronecker_fiber {k : ℕ} {n m : Fin k → ℕ} {r s : Fin (k + 1) → ℕ} {R : Type*}
    [Mul R] (cores₁ : (p : Fin k) → Fin (r p.castSucc) → Fin (n p) → Fin (r p.succ) → R)
    (cores₂ : (p : Fin k) → Fin (s p.castSucc) → Fin (m p) → Fin (s p.succ) → R)
    (p : Fin k) (i₀ : Fin (r p.castSucc)) (j₀ : Fin (s p.castSucc))
    (i₁ : Fin (r p.succ)) (j₁ : Fin (s p.succ)) :
    (fun a ↦ ttCoresKronecker cores₁ cores₂ p
      (finProdFinEquiv (i₀, j₀)) a (finProdFinEquiv (i₁, j₁))) =
      Matrix.vecKronecker (fun a₁ ↦ cores₁ p i₀ a₁ i₁) (fun a₂ ↦ cores₂ p j₀ a₂ j₁) := by
  funext a; simp [ttCoresKronecker_apply, Matrix.vecKronecker_apply]

/-- Tensor Train decomposition of a tensor Kronecker product in fiber outer-sum form. -/
theorem ttFiberOuterSum_kronecker {k : ℕ} {n m : Fin k → ℕ} {r s : Fin (k + 1) → ℕ}
    {R : Type*} [CommSemiring R]
    (cores₁ : (p : Fin k) → Fin (r p.castSucc) → Fin (n p) → Fin (r p.succ) → R)
    (cores₂ : (p : Fin k) → Fin (s p.castSucc) → Fin (m p) → Fin (s p.succ) → R) :
    ttFiberOuterSum (r := fun q ↦ r q * s q) (ttCoresKronecker cores₁ cores₂) =
      finTensorKronecker (ttFiberOuterSum cores₁) (ttFiberOuterSum cores₂) := by
  let e : (((q : Fin (k + 1)) → Fin (r q)) × ((q : Fin (k + 1)) → Fin (s q))) ≃
      ((q : Fin (k + 1)) → Fin (r q * s q)) :=
    (piProdEquiv (fun q ↦ Fin (r q)) (fun q ↦ Fin (s q))).symm.trans
      (Equiv.piCongrRight fun _ ↦ finProdFinEquiv)
  have hbilin : finTensorKronecker (ttFiberOuterSum cores₁) (ttFiberOuterSum cores₂) =
      ∑ i : (q : Fin (k + 1)) → Fin (r q), ∑ j : (q : Fin (k + 1)) → Fin (s q),
        finTensorKronecker (Matrix.outerProd (fun p a₁ ↦ cores₁ p (i p.castSucc) a₁ (i p.succ)))
          (Matrix.outerProd (fun p a₂ ↦ cores₂ p (j p.castSucc) a₂ (j p.succ))) := by
    funext idx
    simp only [finTensorKronecker_apply, ttFiberOuterSum_def, Finset.sum_apply, Finset.sum_mul_sum]
  rw [hbilin, ttFiberOuterSum_def, ← e.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [finTensorKronecker_outerProd]; congr 1; funext p
  have he : ∀ q : Fin (k + 1), e (i, j) q = finProdFinEquiv (i q, j q) := fun _ ↦ by simp [e]
  rw [he p.castSucc, he p.succ, ttCoresKronecker_fiber]

/-- Bundled Kronecker product of two `TensorTrain.TTDecomposition` structures. -/
def ttDecompKronecker {k : ℕ} {n m : Fin k → ℕ} {r s : Fin (k + 1) → ℕ} {R : Type*} [Mul R]
    (T₁ : TensorTrain.TTDecomposition k n r R) (T₂ : TensorTrain.TTDecomposition k m s R) :
    TensorTrain.TTDecomposition k (fun p ↦ n p * m p) (fun q ↦ r q * s q) R :=
  ⟨ttCoresKronecker T₁.cores T₂.cores⟩

@[simp, grind =] theorem ttDecompKronecker_cores {k : ℕ} {n m : Fin k → ℕ} {r s : Fin (k + 1) → ℕ}
    {R : Type*} [Mul R] (T₁ : TensorTrain.TTDecomposition k n r R)
    (T₂ : TensorTrain.TTDecomposition k m s R) :
    (ttDecompKronecker T₁ T₂).cores = ttCoresKronecker T₁.cores T₂.cores := by rfl

private theorem finMatrixKronecker_mul {a₁ b₁ c₁ a₂ b₂ c₂ : ℕ} {R : Type*} [CommSemiring R]
    (A₁ : Matrix (Fin a₁) (Fin b₁) R) (A₂ : Matrix (Fin a₂) (Fin b₂) R)
    (B₁ : Matrix (Fin b₁) (Fin c₁) R) (B₂ : Matrix (Fin b₂) (Fin c₂) R) :
    finMatrixKronecker A₁ A₂ * finMatrixKronecker B₁ B₂ =
      finMatrixKronecker (A₁ * B₁) (A₂ * B₂) := by
  ext α γ; simp only [Matrix.mul_apply, finMatrixKronecker_apply]
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun β₁ _ ↦ Finset.sum_congr rfl fun β₂ _ ↦ ?_
  simp only [Equiv.symm_apply_apply]; ring

/-- Prefix matrix product of `ttDecompKronecker T₁ T₂` splits via `finMatrixKronecker`. -/
theorem ttDecompKronecker_prefixMat {k : ℕ} {n m : Fin k → ℕ} {r s : Fin (k + 1) → ℕ}
    {R : Type*} [CommSemiring R]
    (T₁ : TensorTrain.TTDecomposition k n r R) (T₂ : TensorTrain.TTDecomposition k m s R)
    (l : ℕ) (hl : l ≤ k) (idx : (p : Fin k) → Fin (n p * m p)) :
    (ttDecompKronecker T₁ T₂).prefixMat l hl idx =
      finMatrixKronecker (T₁.prefixMat l hl (fun p ↦ (finProdFinEquiv.symm (idx p)).1))
        (T₂.prefixMat l hl (fun p ↦ (finProdFinEquiv.symm (idx p)).2)) := by
  induction l with
  | zero =>
    ext α β; simp only [TensorTrain.TTDecomposition.prefixMat_zero, finMatrixKronecker_apply]
    by_cases h : α = β
    · subst h; rw [Matrix.one_apply_eq, Matrix.one_apply_eq, Matrix.one_apply_eq, mul_one]
    · rw [Matrix.one_apply_ne h]; have hp := finProdFinEquiv.symm.injective.ne h
      by_cases h1 : (finProdFinEquiv.symm α).1 = (finProdFinEquiv.symm β).1
      · rw [Matrix.one_apply_ne fun h2 ↦ hp (Prod.ext h1 h2), mul_zero]
      · rw [Matrix.one_apply_ne h1, zero_mul]
  | succ l ih =>
    rw [TensorTrain.TTDecomposition.prefixMat_succ, TensorTrain.TTDecomposition.prefixMat_succ,
      TensorTrain.TTDecomposition.prefixMat_succ, ih (Nat.le_of_succ_le hl),
      ← finMatrixKronecker_mul]
    congr 1; ext α β
    simp [TensorTrain.TTDecomposition.slice_apply, ttCoresKronecker_apply, finMatrixKronecker_apply]

/-- Evaluating `ttDecompKronecker T₁ T₂` yields `finTensorKronecker T₁.eval T₂.eval`. -/
@[simp] theorem ttDecompKronecker_eval {k : ℕ} {n m : Fin k → ℕ} {r s : Fin (k + 1) → ℕ}
    {R : Type*} [CommSemiring R]
    [NeZero (r 0)] [NeZero (r (Fin.last k))] [NeZero (s 0)] [NeZero (s (Fin.last k))]
    (T₁ : TensorTrain.TTDecomposition k n r R) (T₂ : TensorTrain.TTDecomposition k m s R) :
    have : NeZero (r 0 * s 0) := ⟨Nat.mul_ne_zero (NeZero.ne _) (NeZero.ne _)⟩
    have : NeZero (r (Fin.last k) * s (Fin.last k)) :=
      ⟨Nat.mul_ne_zero (NeZero.ne _) (NeZero.ne _)⟩
    (ttDecompKronecker T₁ T₂).eval = finTensorKronecker T₁.eval T₂.eval := by
  have : NeZero (r 0 * s 0) := ⟨Nat.mul_ne_zero (NeZero.ne _) (NeZero.ne _)⟩
  have : NeZero (r (Fin.last k) * s (Fin.last k)) :=
    ⟨Nat.mul_ne_zero (NeZero.ne _) (NeZero.ne _)⟩
  funext idx
  rw [TensorTrain.TTDecomposition.eval_def, ttDecompKronecker_prefixMat, finMatrixKronecker_apply,
    finTensorKronecker_apply, TensorTrain.TTDecomposition.eval_def,
    TensorTrain.TTDecomposition.eval_def]
  have hz : ∀ {a b : ℕ} (x : Fin (a * b)), x.1 = 0 →
      (finProdFinEquiv.symm x).1.1 = 0 ∧ (finProdFinEquiv.symm x).2.1 = 0 := by
    intro a b x hx; obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective x
    simp only [Equiv.symm_apply_apply]; rw [val_finProdFinEquiv_eq_mul_add] at hx
    have hj := j.2; exact ⟨by nlinarith, by omega⟩
  exact congr_arg₂ (· * ·)
    (congr_arg₂ _ (Fin.ext (hz _ rfl).1) (Fin.ext (hz _ rfl).1))
    (congr_arg₂ _ (Fin.ext (hz _ rfl).2) (Fin.ext (hz _ rfl).2))

/-- `TensorTrain.AdmitsTTWithRanks` is multiplicative in the TT-rank profile under
`finTensorKronecker`. -/
theorem admitsTTWithRanks_finTensorKronecker {k : ℕ} {n m : Fin k → ℕ}
    {r s : Fin (k + 1) → ℕ} {R : Type*} [CommSemiring R]
    {B : ((p : Fin k) → Fin (n p)) → R} {C : ((p : Fin k) → Fin (m p)) → R}
    (hB : TensorTrain.AdmitsTTWithRanks r B) (hC : TensorTrain.AdmitsTTWithRanks s C) :
    TensorTrain.AdmitsTTWithRanks (fun q ↦ r q * s q) (finTensorKronecker B C) := by
  rw [TensorTrain.admitsTTWithRanks_def] at hB hC
  obtain ⟨hr0, hrk, T₁, hT₁⟩ := hB; obtain ⟨hs0, hsk, T₂, hT₂⟩ := hC
  have : NeZero (r 0) := ⟨by omega⟩; have : NeZero (r (Fin.last k)) := ⟨by omega⟩
  have : NeZero (s 0) := ⟨by omega⟩; have : NeZero (s (Fin.last k)) := ⟨by omega⟩
  have : NeZero (r 0 * s 0) := ⟨by simp [hr0, hs0]⟩
  have : NeZero (r (Fin.last k) * s (Fin.last k)) := ⟨by simp [hrk, hsk]⟩
  rw [TensorTrain.admitsTTWithRanks_iff_eval]
  refine ⟨by simp [hr0, hs0], by simp [hrk, hsk], ttDecompKronecker T₁ T₂, ?_⟩
  have h1 : T₁.eval = B := funext fun i ↦ (T₁.eval_def i).trans (hT₁ i)
  have h2 : T₂.eval = C := funext fun i ↦ (T₂.eval_def i).trans (hT₂ i)
  rw [ttDecompKronecker_eval, h1, h2]

end Papers.arxiv_2305_03875
