module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amine Bahayou, "Bialgebra Structures on
   Flat Lie Algebras and Their Poisson-Lie Groups", arXiv:2310.12966v2,
   https://arxiv.org/abs/2310.12966. Original paper copyright (c) 2023 Amine Bahayou, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The Big Bracket on `⋀(V* ⊕ V)` — Core Algebra and Contractions

This module formalizes the exterior-algebra and odd-derivation core underlying the Big Bracket
construction from Section 3 of Amine Bahayou, *Bialgebra Structures on Flat Lie Algebras and Their
Poisson-Lie Groups* (`arXiv:2310.12966v2`):

* The exterior algebra `BigAlgebra V := ExteriorAlgebra ℝ (Module.Dual ℝ V × V)`, canonical
  inclusions `bigInl` and `bigInr`, homogeneous degree subspaces `bigHomog`, bidegree subspaces
  `bigBideg` (Remark 3.3), parity involution `bigSign`, pairing `bigPair`, odd contraction
  derivations `bigContract`, and scalar projection `bigScalar`.

## Main definitions

* `Papers.arxiv_2310_12966.BigAlgebra`, `bigInl`, `bigInr`, `bigHomog`, `bigBideg`,
  `bigSign`, `bigPair`, `bigContract`, `bigScalar`.

## Main results

* `Papers.arxiv_2310_12966.mul_comm_of_mem_bigHomog`: graded commutativity on homogeneous
  components of `BigAlgebra V`.
* `Papers.arxiv_2310_12966.bigContract_mul`, `Papers.arxiv_2310_12966.bigContract_mem_bigHomog`,
  `Papers.arxiv_2310_12966.bigContract_vec_mem_bigBideg`,
  `Papers.arxiv_2310_12966.bigContract_dual_mem_bigBideg`: odd-derivation and grading laws for
  contractions.
* `Papers.arxiv_2310_12966.bigBideg_split_31_22_13`: direct-sum splitting of the three bidegrees
  `(3, 1)`, `(2, 2)`, and `(1, 3)` used in the Maurer–Cartan decomposition.

## References

* Amine Bahayou, *Bialgebra Structures on Flat Lie Algebras and Their Poisson-Lie Groups*,
  `arXiv:2310.12966v2`, Section 3.
-/

public section

namespace Papers.arxiv_2310_12966

/-! ### The Big Bracket on `⋀(V* ⊕ V)` -/

section BigBracketCore

/-- The exterior algebra `⋀(V* ⊕ V)` carrying the Big Bracket. -/
abbrev BigAlgebra (V : Type*) [AddCommGroup V] [Module ℝ V] :=
  ExteriorAlgebra ℝ (Module.Dual ℝ V × V)

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Canonical inclusion `V* →ₗ ⋀(V* ⊕ V)` sending `α` to `ι (α, 0)`. -/
noncomputable def bigInl : Module.Dual ℝ V →ₗ[ℝ] BigAlgebra V :=
  (ExteriorAlgebra.ι ℝ).comp (LinearMap.inl ℝ (Module.Dual ℝ V) V)

/-- Canonical inclusion `V →ₗ ⋀(V* ⊕ V)` sending `v` to `ι (0, v)`. -/
noncomputable def bigInr : V →ₗ[ℝ] BigAlgebra V :=
  (ExteriorAlgebra.ι ℝ).comp (LinearMap.inr ℝ (Module.Dual ℝ V) V)

@[simp] theorem bigInl_apply (α : Module.Dual ℝ V) :
    bigInl α = ExteriorAlgebra.ι ℝ (α, (0 : V)) := by
  unfold bigInl
  rfl

@[simp] theorem bigInr_apply (v : V) :
    bigInr v = ExteriorAlgebra.ι ℝ ((0 : Module.Dual ℝ V), v) := by
  unfold bigInr
  rfl

/-- The homogeneous subspace of exterior degree `n` in `BigAlgebra V`. -/
noncomputable def bigHomog : ℕ → Submodule ℝ (BigAlgebra V)
  | 0 => Submodule.span ℝ {1}
  | n + 1 =>
    Submodule.span ℝ {a | ∃ (w : Module.Dual ℝ V × V) (b : BigAlgebra V),
      b ∈ bigHomog n ∧ a = ExteriorAlgebra.ι ℝ w * b}

theorem one_mem_bigHomog_zero : (1 : BigAlgebra V) ∈ bigHomog 0 :=
  Submodule.subset_span rfl

theorem algebraMap_mem_bigHomog_zero (c : ℝ) :
    algebraMap ℝ (BigAlgebra V) c ∈ bigHomog 0 := by
  rw [Algebra.algebraMap_eq_smul_one]
  exact Submodule.smul_mem _ c one_mem_bigHomog_zero

theorem ι_mem_bigHomog_one (w : Module.Dual ℝ V × V) :
    ExteriorAlgebra.ι ℝ w ∈ bigHomog 1 :=
  Submodule.subset_span ⟨w, 1, one_mem_bigHomog_zero, (mul_one _).symm⟩

theorem bigInl_mem_bigHomog_one (α : Module.Dual ℝ V) : bigInl α ∈ bigHomog 1 := by
  rw [bigInl_apply]
  exact ι_mem_bigHomog_one (α, 0)

theorem bigInr_mem_bigHomog_one (v : V) : bigInr v ∈ bigHomog 1 := by
  rw [bigInr_apply]
  exact ι_mem_bigHomog_one (0, v)

theorem mul_mem_bigHomog {m n : ℕ} {a b : BigAlgebra V}
    (ha : a ∈ bigHomog m) (hb : b ∈ bigHomog n) : a * b ∈ bigHomog (m + n) := by
  induction m generalizing a with
  | zero =>
    refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
    · rintro _ rfl; simpa using hb
    · simp
    · intro x y _ _ hx hy; rw [add_mul]; exact Submodule.add_mem _ hx hy
    · intro c x _ hx; rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hx
  | succ m ih =>
    refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
    · rintro _ ⟨w, a', ha', rfl⟩
      rw [mul_assoc, Nat.succ_add]
      exact Submodule.subset_span ⟨w, a' * b, ih ha', rfl⟩
    · simp
    · intro x y _ _ hx hy; rw [add_mul]; exact Submodule.add_mem _ hx hy
    · intro c x _ hx; rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hx

/-- The parity involution `bigSign : BigAlgebra V →ₐ[ℝ] BigAlgebra V` sending `ι w ↦ -ι w`. -/
noncomputable def bigSign : BigAlgebra V →ₐ[ℝ] BigAlgebra V :=
  ExteriorAlgebra.lift ℝ
    ⟨-(ExteriorAlgebra.ι ℝ), fun w ↦ by simp⟩

@[simp] theorem bigSign_ι (w : Module.Dual ℝ V × V) :
    bigSign (ExteriorAlgebra.ι ℝ w) = -ExteriorAlgebra.ι ℝ w := by
  simp [bigSign]

theorem bigSign_bigInl (α : Module.Dual ℝ V) :
    bigSign (bigInl α) = -bigInl α := by
  simp [bigInl_apply]

theorem bigSign_bigInr (v : V) :
    bigSign (bigInr v) = -bigInr v := by
  simp [bigInr_apply]

@[simp] theorem bigSign_bigSign (a : BigAlgebra V) : bigSign (bigSign a) = a := by
  induction a using ExteriorAlgebra.induction with
  | algebraMap c => simp
  | ι w => simp
  | mul a b ha hb => simp [ha, hb]
  | add a b ha hb => simp [ha, hb]

theorem bigSign_of_mem_bigHomog {n : ℕ} {a : BigAlgebra V} (ha : a ∈ bigHomog n) :
    bigSign a = ((-1 : ℝ) ^ n) • a := by
  induction n generalizing a with
  | zero =>
    refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
    · rintro _ rfl; simp
    · simp
    · intro x y _ _ hx hy; rw [map_add, hx, hy, smul_add]
    · intro c x _ hx; rw [map_smul, hx, smul_comm]
  | succ n ih =>
    refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
    · rintro _ ⟨w, b, hb, rfl⟩
      rw [map_mul, bigSign_ι, ih hb, pow_succ, neg_mul, mul_smul_comm, ← neg_smul,
        mul_neg, mul_one]
    · simp
    · intro x y _ _ hx hy; rw [map_add, hx, hy, smul_add]
    · intro c x _ hx; rw [map_smul, hx, smul_comm]

theorem bigSign_mem_bigHomog {n : ℕ} {a : BigAlgebra V} (ha : a ∈ bigHomog n) :
    bigSign a ∈ bigHomog n := by
  rw [bigSign_of_mem_bigHomog ha]
  exact Submodule.smul_mem _ _ ha

/-- Anticommutativity of degree-`1` generators in `BigAlgebra V`. -/
theorem ι_mul_add_mul_ι (u w : Module.Dual ℝ V × V) :
    ExteriorAlgebra.ι ℝ u * ExteriorAlgebra.ι ℝ w +
      ExteriorAlgebra.ι ℝ w * ExteriorAlgebra.ι ℝ u = 0 := by
  have h := ExteriorAlgebra.ι_sq_zero (R := ℝ) (u + w)
  rw [map_add, add_mul, mul_add, mul_add, ExteriorAlgebra.ι_sq_zero,
    ExteriorAlgebra.ι_sq_zero, zero_add, add_zero] at h
  exact h

theorem ι_mul_bigSign (w : Module.Dual ℝ V × V) (a : BigAlgebra V) :
    ExteriorAlgebra.ι ℝ w * bigSign a = a * ExteriorAlgebra.ι ℝ w := by
  induction a using ExteriorAlgebra.induction with
  | algebraMap c => simp [Algebra.commutes]
  | ι u =>
    rw [bigSign_ι, mul_neg]
    exact neg_eq_of_add_eq_zero_left (ι_mul_add_mul_ι u w)
  | mul a b ha hb => rw [map_mul, ← mul_assoc, ha, mul_assoc, hb, mul_assoc]
  | add a b ha hb => rw [map_add, mul_add, add_mul, ha, hb]

theorem mul_comm_of_mem_bigHomog {m n : ℕ} {a b : BigAlgebra V}
    (ha : a ∈ bigHomog m) (hb : b ∈ bigHomog n) :
    a * b = ((-1 : ℝ) ^ (m * n)) • (b * a) := by
  induction m generalizing a with
  | zero =>
    refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
    · rintro _ rfl; simp
    · simp
    · intro x y _ _ hx hy; rw [add_mul, mul_add, smul_add, hx, hy]
    · intro c x _ hx; rw [smul_mul_assoc, mul_smul_comm, smul_comm, hx]
  | succ m ih =>
    refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
    · rintro _ ⟨w, a', ha', rfl⟩
      have hw : ExteriorAlgebra.ι ℝ w * b = ((-1 : ℝ) ^ n) • (b * ExteriorAlgebra.ι ℝ w) := by
        have h := ι_mul_bigSign w b
        rw [bigSign_of_mem_bigHomog hb, mul_smul_comm] at h
        have h2 := congrArg (((-1 : ℝ) ^ n) • ·) h
        rw [smul_smul, ← mul_pow] at h2
        simpa using h2
      rw [mul_assoc, ih ha', mul_smul_comm, ← mul_assoc, hw, smul_mul_assoc, smul_smul, mul_assoc,
        ← pow_add, Nat.succ_mul, add_comm]
    · simp
    · intro x y _ _ hx hy; rw [add_mul, mul_add, smul_add, hx, hy]
    · intro c x _ hx; rw [smul_mul_assoc, mul_smul_comm, smul_comm, hx]

/-- The canonical symmetric pairing on `V* × V`: `⟨(α, v), (β, u)⟩ = α(u) + β(v)`. -/
def bigPair (w u : Module.Dual ℝ V × V) : ℝ := w.1 u.2 + u.1 w.2

private noncomputable def bigContractMat (w : Module.Dual ℝ V × V) :
    (Module.Dual ℝ V × V) →ₗ[ℝ] Matrix (Fin 2) (Fin 2) (BigAlgebra V) where
  toFun u := Matrix.of ![![-ExteriorAlgebra.ι ℝ u,
                          algebraMap ℝ (BigAlgebra V) (bigPair w u)],
                        ![0, ExteriorAlgebra.ι ℝ u]]
  map_add' u₁ u₂ := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [bigPair, map_add] <;> abel
  map_smul' c u := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [bigPair, map_smul, Algebra.smul_def, mul_add]

private noncomputable def bigContractHom (w : Module.Dual ℝ V × V) :
    BigAlgebra V →ₐ[ℝ] Matrix (Fin 2) (Fin 2) (BigAlgebra V) :=
  ExteriorAlgebra.lift ℝ
    ⟨bigContractMat w, fun u ↦ by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [bigContractMat, Matrix.mul_apply, Fin.sum_univ_two, Algebra.commutes]⟩

private lemma bigContractHom_10 (w : Module.Dual ℝ V × V) (a : BigAlgebra V) :
    bigContractHom w a 1 0 = 0 := by
  induction a using ExteriorAlgebra.induction with
  | algebraMap c =>
    rw [AlgHom.commutes]; simp [Algebra.algebraMap_eq_smul_one]
  | ι u => simp [bigContractHom, bigContractMat]
  | mul a b ha hb =>
    rw [map_mul, Matrix.mul_apply, Fin.sum_univ_two, ha, hb, zero_mul, mul_zero, add_zero]
  | add a b ha hb => rw [map_add, Matrix.add_apply, ha, hb, add_zero]

private lemma bigContractHom_00 (w : Module.Dual ℝ V × V) (a : BigAlgebra V) :
    bigContractHom w a 0 0 = bigSign a := by
  induction a using ExteriorAlgebra.induction with
  | algebraMap c =>
    rw [AlgHom.commutes]; simp [Algebra.algebraMap_eq_smul_one]
  | ι u => simp [bigContractHom, bigContractMat]
  | mul a b ha hb =>
    rw [map_mul, Matrix.mul_apply, Fin.sum_univ_two, ha, hb, bigContractHom_10,
      mul_zero, add_zero, map_mul]
  | add a b ha hb => rw [map_add, Matrix.add_apply, ha, hb, map_add]

private lemma bigContractHom_11 (w : Module.Dual ℝ V × V) (a : BigAlgebra V) :
    bigContractHom w a 1 1 = a := by
  induction a using ExteriorAlgebra.induction with
  | algebraMap c =>
    rw [AlgHom.commutes]; simp [Algebra.algebraMap_eq_smul_one]
  | ι u => simp [bigContractHom, bigContractMat]
  | mul a b ha hb =>
    rw [map_mul, Matrix.mul_apply, Fin.sum_univ_two, bigContractHom_10, zero_mul, zero_add, ha, hb]
  | add a b ha hb => rw [map_add, Matrix.add_apply, ha, hb]

/-- The odd contraction derivation `bigContract w : BigAlgebra V →ₗ[ℝ] BigAlgebra V`
associated to `w ∈ V* × V`. -/
noncomputable def bigContract (w : Module.Dual ℝ V × V) : BigAlgebra V →ₗ[ℝ] BigAlgebra V where
  toFun a := bigContractHom w a 0 1
  map_add' a b := by simp [map_add]
  map_smul' c a := by simp [map_smul]

@[simp] theorem bigContract_one (w : Module.Dual ℝ V × V) : bigContract w 1 = 0 := by
  change bigContractHom w 1 0 1 = 0
  rw [map_one]
  simp

@[simp] theorem bigContract_algebraMap (w : Module.Dual ℝ V × V) (c : ℝ) :
    bigContract w (algebraMap ℝ (BigAlgebra V) c) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, bigContract_one, smul_zero]

@[simp] theorem bigContract_ι (w u : Module.Dual ℝ V × V) :
    bigContract w (ExteriorAlgebra.ι ℝ u) =
      algebraMap ℝ (BigAlgebra V) (w.1 u.2 + u.1 w.2) := by
  change bigContractHom w (ExteriorAlgebra.ι ℝ u) 0 1 = _
  simp [bigContractHom, bigContractMat, bigPair]

theorem bigContract_bigInl (w : Module.Dual ℝ V × V) (α : Module.Dual ℝ V) :
    bigContract w (bigInl α) = algebraMap ℝ (BigAlgebra V) (α w.2) := by
  simp [bigInl_apply]

theorem bigContract_bigInr (w : Module.Dual ℝ V × V) (v : V) :
    bigContract w (bigInr v) = algebraMap ℝ (BigAlgebra V) (w.1 v) := by
  simp [bigInr_apply]

theorem bigContract_mul (w : Module.Dual ℝ V × V) (a b : BigAlgebra V) :
    bigContract w (a * b) = bigContract w a * b + bigSign a * bigContract w b := by
  change bigContractHom w (a * b) 0 1 =
    bigContractHom w a 0 1 * b + bigSign a * bigContractHom w b 0 1
  rw [map_mul, Matrix.mul_apply, Fin.sum_univ_two, bigContractHom_00, bigContractHom_11, add_comm]

theorem bigContract_add_left (w₁ w₂ : Module.Dual ℝ V × V) (a : BigAlgebra V) :
    bigContract (w₁ + w₂) a = bigContract w₁ a + bigContract w₂ a := by
  induction a using ExteriorAlgebra.induction with
  | algebraMap c => simp
  | ι u => simp [map_add, add_add_add_comm]
  | mul a b ha hb =>
    rw [bigContract_mul, bigContract_mul, bigContract_mul, ha, hb, add_mul, mul_add]
    abel
  | add a b ha hb => simp [map_add, ha, hb]; abel

theorem bigContract_smul_left (c : ℝ) (w : Module.Dual ℝ V × V) (a : BigAlgebra V) :
    bigContract (c • w) a = c • bigContract w a := by
  induction a using ExteriorAlgebra.induction with
  | algebraMap r => simp
  | ι u => simp [Algebra.smul_def, mul_add]
  | mul a b ha hb =>
    rw [bigContract_mul, bigContract_mul, ha, hb, smul_mul_assoc, mul_smul_comm, smul_add]
  | add a b ha hb => simp [map_add, ha, hb, smul_add]

theorem bigContract_sum_left {ι : Type*} (s : Finset ι) (f : ι → Module.Dual ℝ V × V)
    (a : BigAlgebra V) :
    bigContract (∑ i ∈ s, f i) a = ∑ i ∈ s, bigContract (f i) a := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 : bigContract (0 : Module.Dual ℝ V × V) a = 0 := by
      simpa using bigContract_smul_left (0 : ℝ) (0 : Module.Dual ℝ V × V) a
    simpa using h0
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, bigContract_add_left, ih]

theorem bigContract_bigSign (w : Module.Dual ℝ V × V) (a : BigAlgebra V) :
    bigContract w (bigSign a) = -bigSign (bigContract w a) := by
  induction a using ExteriorAlgebra.induction with
  | algebraMap c => simp
  | ι u => simp
  | mul a b ha hb =>
    rw [map_mul, bigContract_mul, bigContract_mul, ha, hb, bigSign_bigSign, map_add, map_mul,
      map_mul, bigSign_bigSign, mul_neg, neg_mul, neg_add]
  | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb, neg_add]

theorem bigContract_of_mem_bigHomog_zero {a : BigAlgebra V} (ha : a ∈ bigHomog 0)
    (w : Module.Dual ℝ V × V) : bigContract w a = 0 := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
  · rintro _ rfl; simp
  · simp
  · intro x y _ _ hx hy; rw [map_add, hx, hy, add_zero]
  · intro c x _ hx; rw [map_smul, hx, smul_zero]

theorem bigContract_mem_bigHomog {n : ℕ} {a : BigAlgebra V} (ha : a ∈ bigHomog (n + 1))
    (w : Module.Dual ℝ V × V) : bigContract w a ∈ bigHomog n := by
  induction n generalizing a with
  | zero =>
    refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
    · rintro _ ⟨u, b, hb, rfl⟩
      rw [bigContract_mul, bigContract_of_mem_bigHomog_zero hb, mul_zero, add_zero, bigContract_ι,
        Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
      exact Submodule.smul_mem _ _ hb
    · simp
    · intro x y _ _ hx hy; rw [map_add]; exact Submodule.add_mem _ hx hy
    · intro c x _ hx; rw [map_smul]; exact Submodule.smul_mem _ c hx
  | succ n ih =>
    refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
    · rintro _ ⟨u, b, hb, rfl⟩
      rw [bigContract_mul, bigContract_ι, bigSign_ι, Algebra.algebraMap_eq_smul_one,
        smul_mul_assoc, one_mul, neg_mul]
      refine Submodule.add_mem _ (Submodule.smul_mem _ _ hb) (Submodule.neg_mem _ ?_)
      exact Submodule.subset_span ⟨u, bigContract w b, ih hb, rfl⟩
    · simp
    · intro x y _ _ hx hy; rw [map_add]; exact Submodule.add_mem _ hx hy
    · intro c x _ hx; rw [map_smul]; exact Submodule.smul_mem _ c hx

/-- Canonical augmentation `BigAlgebra V →ₐ[ℝ] ℝ` sending degree-`1` generators to `0`. -/
noncomputable def bigScalar : BigAlgebra V →ₐ[ℝ] ℝ :=
  ExteriorAlgebra.lift ℝ ⟨0, fun _ ↦ by simp⟩

theorem bigScalar_algebraMap (c : ℝ) :
    bigScalar (algebraMap ℝ (BigAlgebra V) c) = c :=
  AlgHom.commutes bigScalar c

@[simp] theorem bigScalar_ι (w : Module.Dual ℝ V × V) :
    bigScalar (ExteriorAlgebra.ι ℝ w) = 0 := by
  simp [bigScalar]

private noncomputable def bigBidegZero : ℕ → Submodule ℝ (BigAlgebra V)
  | 0 => Submodule.span ℝ {1}
  | q + 1 =>
    Submodule.span ℝ {a | ∃ (v : V) (b : BigAlgebra V),
      b ∈ bigBidegZero q ∧ a = bigInr v * b}

/-- Bidegree subspace `⋀^p V* ⊗ ⋀^q V ⊆ BigAlgebra V` (Remark 3.3). -/
noncomputable def bigBideg : ℕ → ℕ → Submodule ℝ (BigAlgebra V)
  | 0, q => bigBidegZero q
  | p + 1, q =>
    Submodule.span ℝ {a | ∃ (α : Module.Dual ℝ V) (b : BigAlgebra V),
      b ∈ bigBideg p q ∧ a = bigInl α * b}

theorem one_mem_bigBideg : (1 : BigAlgebra V) ∈ bigBideg 0 0 :=
  Submodule.subset_span rfl

theorem bigInl_mul_mem_bigBideg {p q : ℕ} (α : Module.Dual ℝ V) {b : BigAlgebra V}
    (hb : b ∈ bigBideg p q) : bigInl α * b ∈ bigBideg (p + 1) q :=
  Submodule.subset_span ⟨α, b, hb, rfl⟩

theorem bigInr_mul_mem_bigBideg {p q : ℕ} (v : V) {b : BigAlgebra V}
    (hb : b ∈ bigBideg p q) : bigInr v * b ∈ bigBideg p (q + 1) := by
  induction p generalizing b with
  | zero => exact Submodule.subset_span ⟨v, b, hb, rfl⟩
  | succ p ih =>
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hb
    · rintro _ ⟨α, b', hb', rfl⟩
      have hswap : bigInr v * bigInl α = -(bigInl α * bigInr v) := by
        rw [bigInr_apply, bigInl_apply]
        exact eq_neg_of_add_eq_zero_left (ι_mul_add_mul_ι (0, v) (α, 0))
      rw [← mul_assoc, hswap, neg_mul, mul_assoc]
      exact Submodule.neg_mem _ (bigInl_mul_mem_bigBideg α (ih hb'))
    · simp
    · intro x y _ _ hx hy; rw [mul_add]; exact Submodule.add_mem _ hx hy
    · intro c x _ hx; rw [mul_smul_comm]; exact Submodule.smul_mem _ c hx

theorem bigBideg_le_bigHomog (p q : ℕ) :
    (bigBideg p q : Submodule ℝ (BigAlgebra V)) ≤ bigHomog (p + q) := by
  induction p generalizing q with
  | zero =>
    induction q with
    | zero => exact le_rfl
    | succ q ih =>
      rw [bigBideg, bigBidegZero, Submodule.span_le]
      rintro _ ⟨v, b, hb, rfl⟩
      simpa [zero_add, add_comm 1 q] using mul_mem_bigHomog (bigInr_mem_bigHomog_one v) (ih hb)
  | succ p ih =>
    rw [bigBideg, Submodule.span_le]
    rintro _ ⟨α, b, hb, rfl⟩
    rw [Nat.succ_add, bigInl_apply]
    exact Submodule.subset_span ⟨(α, 0), b, ih q hb, rfl⟩

theorem mul_mem_bigBideg {p₁ q₁ p₂ q₂ : ℕ} {a b : BigAlgebra V}
    (ha : a ∈ bigBideg p₁ q₁) (hb : b ∈ bigBideg p₂ q₂) :
    a * b ∈ bigBideg (p₁ + p₂) (q₁ + q₂) := by
  induction p₁ generalizing a with
  | zero =>
    induction q₁ generalizing a with
    | zero =>
      refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
      · rintro _ rfl; simpa using hb
      · simp
      · intro x y _ _ hx hy; rw [add_mul]; exact Submodule.add_mem _ hx hy
      · intro c x _ hx; rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hx
    | succ q₁ ihq =>
      refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
      · rintro _ ⟨v, a', ha', rfl⟩
        rw [mul_assoc, Nat.succ_add]
        exact bigInr_mul_mem_bigBideg v (ihq ha')
      · simp
      · intro x y _ _ hx hy; rw [add_mul]; exact Submodule.add_mem _ hx hy
      · intro c x _ hx; rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hx
  | succ p₁ ihp =>
    refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
    · rintro _ ⟨α, a', ha', rfl⟩
      rw [mul_assoc, Nat.succ_add]
      exact bigInl_mul_mem_bigBideg α (ihp ha')
    · simp
    · intro x y _ _ hx hy; rw [add_mul]; exact Submodule.add_mem _ hx hy
    · intro c x _ hx; rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hx

theorem bigSign_mem_bigBideg {p q : ℕ} {a : BigAlgebra V} (ha : a ∈ bigBideg p q) :
    bigSign a ∈ bigBideg p q := by
  rw [bigSign_of_mem_bigHomog (bigBideg_le_bigHomog p q ha)]
  exact Submodule.smul_mem _ _ ha

theorem bigContract_vec_of_mem_bigBideg_zero {q : ℕ} {a : BigAlgebra V}
    (ha : a ∈ bigBideg 0 q) (v : V) : bigContract ((0 : Module.Dual ℝ V), v) a = 0 := by
  induction q generalizing a with
  | zero => exact bigContract_of_mem_bigHomog_zero ha _
  | succ q ih =>
    refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
    · rintro _ ⟨u, b, hb, rfl⟩
      rw [bigContract_mul, bigContract_bigInr, ih hb]
      simp
    · simp
    · intro x y _ _ hx hy; rw [map_add, hx, hy, add_zero]
    · intro c x _ hx; rw [map_smul, hx, smul_zero]

theorem bigContract_vec_mem_bigBideg {p q : ℕ} {a : BigAlgebra V}
    (ha : a ∈ bigBideg (p + 1) q) (v : V) :
    bigContract ((0 : Module.Dual ℝ V), v) a ∈ bigBideg p q := by
  induction p generalizing a with
  | zero =>
    refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
    · rintro _ ⟨α, b, hb, rfl⟩
      rw [bigContract_mul, bigContract_bigInl, bigContract_vec_of_mem_bigBideg_zero hb,
        mul_zero, add_zero, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
      exact Submodule.smul_mem _ _ hb
    · simp
    · intro x y _ _ hx hy; rw [map_add]; exact Submodule.add_mem _ hx hy
    · intro c x _ hx; rw [map_smul]; exact Submodule.smul_mem _ c hx
  | succ p ih =>
    refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
    · rintro _ ⟨α, b, hb, rfl⟩
      rw [bigContract_mul, bigContract_bigInl, bigSign_bigInl, Algebra.algebraMap_eq_smul_one,
        smul_mul_assoc, one_mul, neg_mul]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ hb)
        (Submodule.neg_mem _ (bigInl_mul_mem_bigBideg α (ih hb)))
    · simp
    · intro x y _ _ hx hy; rw [map_add]; exact Submodule.add_mem _ hx hy
    · intro c x _ hx; rw [map_smul]; exact Submodule.smul_mem _ c hx

theorem bigContract_dual_of_mem_bigBideg_zero {p : ℕ} {a : BigAlgebra V}
    (ha : a ∈ bigBideg p 0) (α : Module.Dual ℝ V) : bigContract (α, (0 : V)) a = 0 := by
  induction p generalizing a with
  | zero => exact bigContract_of_mem_bigHomog_zero ha _
  | succ p ih =>
    refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
    · rintro _ ⟨β, b, hb, rfl⟩
      rw [bigContract_mul, bigContract_bigInl, ih hb]
      simp
    · simp
    · intro x y _ _ hx hy; rw [map_add, hx, hy, add_zero]
    · intro c x _ hx; rw [map_smul, hx, smul_zero]

theorem bigContract_dual_mem_bigBideg {p q : ℕ} {a : BigAlgebra V}
    (ha : a ∈ bigBideg p (q + 1)) (α : Module.Dual ℝ V) :
    bigContract (α, (0 : V)) a ∈ bigBideg p q := by
  induction p generalizing a with
  | zero =>
    induction q generalizing a with
    | zero =>
      refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
      · rintro _ ⟨v, b, hb, rfl⟩
        rw [bigContract_mul, bigContract_bigInr, bigContract_of_mem_bigHomog_zero hb,
          mul_zero, add_zero, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
        exact Submodule.smul_mem _ _ hb
      · simp
      · intro x y _ _ hx hy; rw [map_add]; exact Submodule.add_mem _ hx hy
      · intro c x _ hx; rw [map_smul]; exact Submodule.smul_mem _ c hx
    | succ q ihq =>
      refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
      · rintro _ ⟨v, b, hb, rfl⟩
        rw [bigContract_mul, bigContract_bigInr, bigSign_bigInr, Algebra.algebraMap_eq_smul_one,
          smul_mul_assoc, one_mul, neg_mul]
        exact Submodule.add_mem _ (Submodule.smul_mem _ _ hb)
          (Submodule.neg_mem _ (bigInr_mul_mem_bigBideg v (ihq hb)))
      · simp
      · intro x y _ _ hx hy; rw [map_add]; exact Submodule.add_mem _ hx hy
      · intro c x _ hx; rw [map_smul]; exact Submodule.smul_mem _ c hx
  | succ p ihp =>
    refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
    · rintro _ ⟨β, b, hb, rfl⟩
      rw [bigContract_mul, bigContract_bigInl, bigSign_bigInl]
      simp only [map_zero, zero_mul, zero_add, neg_mul]
      exact Submodule.neg_mem _ (bigInl_mul_mem_bigBideg β (ihp hb))
    · simp
    · intro x y _ _ hx hy; rw [map_add]; exact Submodule.add_mem _ hx hy
    · intro c x _ hx; rw [map_smul]; exact Submodule.smul_mem _ c hx

private noncomputable def bigScale (s t : ℝ) : BigAlgebra V →ₐ[ℝ] BigAlgebra V :=
  ExteriorAlgebra.lift ℝ
    ⟨{ toFun := fun w ↦ s • bigInl w.1 + t • bigInr w.2
       map_add' := fun w₁ w₂ ↦ by simp [map_add, smul_add]; abel
       map_smul' := fun c w ↦ by
         change s • bigInl (c • w.1) + t • bigInr (c • w.2) = c • (s • bigInl w.1 + t • bigInr w.2)
         rw [map_smul, map_smul, smul_add, smul_comm s c, smul_comm t c] },
     fun w ↦ by
       have h1 : bigInl w.1 * bigInl w.1 = 0 := by
         rw [bigInl_apply]; exact ExteriorAlgebra.ι_sq_zero _
       have h2 : bigInr w.2 * bigInr w.2 = 0 := by
         rw [bigInr_apply]; exact ExteriorAlgebra.ι_sq_zero _
       have h12 : bigInl w.1 * bigInr w.2 + bigInr w.2 * bigInl w.1 = 0 := by
         rw [bigInl_apply, bigInr_apply]; exact ι_mul_add_mul_ι (w.1, 0) (0, w.2)
       dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
       rw [add_mul, mul_add, mul_add, smul_mul_assoc, mul_smul_comm, h1, smul_zero, smul_zero,
         zero_add, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm,
         smul_mul_assoc, mul_smul_comm, h2, smul_zero, smul_zero, add_zero, smul_comm t s,
         ← smul_add, ← smul_add, h12, smul_zero, smul_zero]⟩

private lemma bigScale_bigInl (s t : ℝ) (α : Module.Dual ℝ V) :
    bigScale s t (bigInl α) = s • bigInl α := by
  simp [bigScale, bigInl_apply]

private lemma bigScale_bigInr (s t : ℝ) (v : V) :
    bigScale s t (bigInr v) = t • bigInr v := by
  simp [bigScale, bigInr_apply]

private lemma bigScale_of_mem_bigBideg {p q : ℕ} {a : BigAlgebra V} (ha : a ∈ bigBideg p q)
    (s t : ℝ) : bigScale s t a = (s ^ p * t ^ q) • a := by
  induction p generalizing a with
  | zero =>
    induction q generalizing a with
    | zero =>
      refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
      · rintro _ rfl; simp
      · simp
      · intro x y _ _ hx hy; rw [map_add, hx, hy, smul_add]
      · intro c x _ hx; rw [map_smul, hx, smul_comm]
    | succ q ihq =>
      refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
      · rintro _ ⟨v, b, hb, rfl⟩
        rw [map_mul, bigScale_bigInr, ihq hb, smul_mul_assoc, mul_smul_comm, smul_smul,
          pow_zero, one_mul, one_mul, pow_succ, mul_comm]
      · simp
      · intro x y _ _ hx hy; rw [map_add, hx, hy, smul_add]
      · intro c x _ hx; rw [map_smul, hx, smul_comm]
  | succ p ihp =>
    refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
    · rintro _ ⟨α, b, hb, rfl⟩
      rw [map_mul, bigScale_bigInl, ihp hb, smul_mul_assoc, mul_smul_comm, smul_smul,
        pow_succ, mul_assoc, mul_left_comm]
    · simp
    · intro x y _ _ hx hy; rw [map_add, hx, hy, smul_add]
    · intro c x _ hx; rw [map_smul, hx, smul_comm]

/-- Direct-sum splitting of `(3, 1) ⊕ (2, 2) ⊕ (1, 3)` inside `BigAlgebra V`. -/
theorem bigBideg_split_31_22_13 {A B C : BigAlgebra V}
    (hA : A ∈ bigBideg 3 1) (hB : B ∈ bigBideg 2 2) (hC : C ∈ bigBideg 1 3)
    (hsum : A + B + C = 0) : A = 0 ∧ B = 0 ∧ C = 0 := by
  have heval : ∀ s : ℝ, (s ^ 3) • A + (s ^ 2) • B + s • C = 0 := fun s ↦ by
    have h := congrArg (bigScale s 1) hsum
    rw [map_add, map_add, map_zero, bigScale_of_mem_bigBideg hA,
      bigScale_of_mem_bigBideg hB, bigScale_of_mem_bigBideg hC] at h
    simpa using h
  have h1 := heval 1
  have hm1 := heval (-1)
  have h2 := heval 2
  norm_num at h1 hm1 h2
  have hB0 : B = 0 := by
    have hadd : (A + B + C) + (-A + B + -C) = (2 : ℝ) • B := by module
    rw [h1, hm1, add_zero] at hadd
    exact (smul_eq_zero.mp hadd.symm).resolve_left (by norm_num)
  simp only [hB0, smul_zero, add_zero] at h1 h2
  have hA0 : A = 0 := by
    have hsub : ((8 : ℝ) • A + (2 : ℝ) • C) - (2 : ℝ) • (A + C) = (6 : ℝ) • A := by module
    rw [h2, h1, smul_zero, sub_zero] at hsub
    exact (smul_eq_zero.mp hsub.symm).resolve_left (by norm_num)
  rw [hA0, zero_add] at h1
  exact ⟨hA0, hB0, h1⟩

theorem bigHomog_zero : bigHomog (V := V) 0 = Submodule.span ℝ {1} := by rfl

theorem bigHomog_succ (n : ℕ) :
    bigHomog (V := V) (n + 1) =
      Submodule.span ℝ {a | ∃ (w : Module.Dual ℝ V × V) (b : BigAlgebra V),
        b ∈ bigHomog n ∧ a = ExteriorAlgebra.ι ℝ w * b} := by rfl

theorem bigBideg_zero_zero : bigBideg (V := V) 0 0 = Submodule.span ℝ {1} := by rfl

theorem bigBideg_zero_succ (q : ℕ) :
    bigBideg (V := V) 0 (q + 1) =
      Submodule.span ℝ {a | ∃ (v : V) (b : BigAlgebra V),
        b ∈ bigBideg 0 q ∧ a = bigInr v * b} := by rfl

theorem bigBideg_succ (p q : ℕ) :
    bigBideg (V := V) (p + 1) q =
      Submodule.span ℝ {a | ∃ (α : Module.Dual ℝ V) (b : BigAlgebra V),
        b ∈ bigBideg p q ∧ a = bigInl α * b} := by rfl

end BigBracketCore

end Papers.arxiv_2310_12966
