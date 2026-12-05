module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anindya Bijoy Das, Aditya Ramamoorthy,
   David J. Love, Christopher G. Brinton, "Preserving Sparsity and Privacy in
   Straggler-Resilient Distributed Matrix Computations", arXiv:2308.04331 (v1),
   https://arxiv.org/abs/2308.04331. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Data.Rat.Cast.Defs
public import Mathlib.Data.Rat.Floor
public import Mathlib.Logic.Equiv.Fin.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Minimum Weight Lower Bound and Complexity Comparisons

This module formalizes the distributed block-column matrix-vector multiplication model, coding
weight definitions, straggler resilience, the lower bound on homogeneous encoding weight, its
regime characterization, and the sparsity and LCM complexity comparisons from `arXiv:2308.04331v1`.

## Main declarations

* `Papers.«arxiv-2308.04331».blockCol`, `Papers.«arxiv-2308.04331».encodedSubmatrix`,
  `Papers.«arxiv-2308.04331».mulVec_transpose_encodedSubmatrix`: block-column partitioning of an
  input matrix and linear encoding of worker submatrices.
* `Papers.«arxiv-2308.04331».workerSupport`, `Papers.«arxiv-2308.04331».submatrixWorkers`,
  `Papers.«arxiv-2308.04331».HasHomogeneousWeight`, `Papers.«arxiv-2308.04331».HasBoundedWeight`,
  `Papers.«arxiv-2308.04331».IsStragglerResilient`,
  `Papers.«arxiv-2308.04331».isStragglerResilient_of_submatrix_inv`: nonzero participation
  supports, weight predicates, straggler resilience, and decoding from invertible submatrices.
* `Papers.«arxiv-2308.04331».optWeight`, `Papers.«arxiv-2308.04331».min_weight_lower_bound`,
  `Papers.«arxiv-2308.04331».min_weight_lower_bound_of_homogeneous`: the optimal weight function and
  the lower bound $\omega_A \ge \lceil (n - s)(s + 1) / n \rceil$ for resilience to $s = n - k_A$
  stragglers.
* `Papers.«arxiv-2308.04331».optWeight_eq_add_one_of_sq_lt`,
  `Papers.«arxiv-2308.04331».ceil_half_le_optWeight_and_le_of_le_sq`,
  `Papers.«arxiv-2308.04331».ceil_half_le_optWeight_real`: exact evaluation $s + 1$ when
  $k_A > s^2$ and two-sided bounds $\lceil (s + 1) / 2 \rceil \le \hat{\omega}_A \le s$ when
  $s \le k_A \le s^2$.
* `Papers.«arxiv-2308.04331».one_sub_pow_le_mul`,
  `Papers.«arxiv-2308.04331».optWeight_le_min_add_one`,
  `Papers.«arxiv-2308.04331».optWeight_lt_min_add_one_of_sq`,
  `Papers.«arxiv-2308.04331».blockCol_le_lcm`, `Papers.«arxiv-2308.04331».lcm_eq_mul_of_coprime`,
  `Papers.«arxiv-2308.04331».blockCol_lt_lcm_of_pos`: worker nonzero density bound, comparison with
  $\min(s + 1, k_A)$, and LCM block-count comparisons.

## Source correspondence

* `arXiv:2308.04331v1` (`Submission.tex`):
  * Section II (`\label{sec:probform}`, `\label{def:weight}`): `blockCol`, `encodedSubmatrix`,
    `mulVec_transpose_encodedSubmatrix`, `workerSupport`, `submatrixWorkers`,
    `HasHomogeneousWeight`, `HasBoundedWeight`, `IsStragglerResilient`,
    `isStragglerResilient_of_submatrix_inv`.
  * Section III, Proposition 1 (`\label{prop:lowerbound}`): `optWeight`,
    `add_one_le_card_submatrixWorkers_of_isStragglerResilient`, `min_weight_lower_bound`,
    `min_weight_lower_bound_of_homogeneous`.
  * Section III, Corollary 1 (`\label{cor:lowerbounds}`): `optWeight_eq_add_one_of_sq_lt`,
    `ceil_half_le_optWeight_and_le_of_le_sq`, `ceil_half_le_optWeight_real`.
  * Section IV-A1 (`\label{sec:compcomplexity}`): `one_sub_pow_le_mul`,
    `optWeight_le_min_add_one`, `optWeight_lt_min_add_one_of_sq`.
  * Section IV-A2 (`\label{sec:trialtime}`): `blockCol_le_lcm`, `lcm_eq_mul_of_coprime`,
    `blockCol_lt_lcm_of_pos`.

-/

@[expose] public section

open Finset
open scoped Matrix

namespace Papers.arxiv_2308_04331

/-! ### Block-column partition and linear submatrix encoding -/

/-- The `q`-th block-column of `A : Matrix (Fin t) (Fin (k_A * c)) F`, of size `t × c`. -/
def blockCol {F : Type*} {t c k_A : ℕ}
    (A : Matrix (Fin t) (Fin (k_A * c)) F) (q : Fin k_A) : Matrix (Fin t) (Fin c) F :=
  Matrix.of fun i j ↦ A i (finProdFinEquiv (q, j))

/-- Defining equation for `blockCol`. -/
theorem blockCol_def {F : Type*} {t c k_A : ℕ}
    (A : Matrix (Fin t) (Fin (k_A * c)) F) (q : Fin k_A) :
    blockCol A q = Matrix.of fun i j ↦ A i (finProdFinEquiv (q, j)) := rfl

/-- Entrywise evaluation of `blockCol`. -/
@[simp, grind =]
theorem blockCol_apply {F : Type*} {t c k_A : ℕ}
    (A : Matrix (Fin t) (Fin (k_A * c)) F) (q : Fin k_A) (i : Fin t) (j : Fin c) :
    blockCol A q i j = A i (finProdFinEquiv (q, j)) := rfl

/-- The encoded submatrix assigned to worker `w` under encoding matrix `C`. -/
def encodedSubmatrix {F : Type*} [CommSemiring F] {t c k_A n : ℕ}
    (C : Matrix (Fin n) (Fin k_A) F) (A : Matrix (Fin t) (Fin (k_A * c)) F)
    (w : Fin n) : Matrix (Fin t) (Fin c) F :=
  ∑ q : Fin k_A, C w q • blockCol A q

/-- Defining equation for `encodedSubmatrix`. -/
theorem encodedSubmatrix_def {F : Type*} [CommSemiring F] {t c k_A n : ℕ}
    (C : Matrix (Fin n) (Fin k_A) F) (A : Matrix (Fin t) (Fin (k_A * c)) F)
    (w : Fin n) :
    encodedSubmatrix C A w = ∑ q : Fin k_A, C w q • blockCol A q := rfl

/-- Entrywise evaluation of `encodedSubmatrix`. -/
@[simp, grind =]
theorem encodedSubmatrix_apply {F : Type*} [CommSemiring F] {t c k_A n : ℕ}
    (C : Matrix (Fin n) (Fin k_A) F) (A : Matrix (Fin t) (Fin (k_A * c)) F)
    (w : Fin n) (i : Fin t) (j : Fin c) :
    encodedSubmatrix C A w i j = ∑ q : Fin k_A, C w q * A i (finProdFinEquiv (q, j)) := by
  simp [encodedSubmatrix, Matrix.sum_apply]

/-- Coordinatewise formula for the transpose matrix-vector product at worker `w`. -/
@[simp, grind =]
theorem mulVec_transpose_encodedSubmatrix_apply {F : Type*} [CommSemiring F] {t c k_A n : ℕ}
    (C : Matrix (Fin n) (Fin k_A) F) (A : Matrix (Fin t) (Fin (k_A * c)) F)
    (w : Fin n) (x : Fin t → F) (j : Fin c) :
    ((encodedSubmatrix C A w)ᵀ *ᵥ x) j =
      ∑ q : Fin k_A, C w q * ((blockCol A q)ᵀ *ᵥ x) j := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, encodedSubmatrix_apply,
    blockCol_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Linearity of `(encodedSubmatrix C A w)ᵀ *ᵥ x` in the block-column products. -/
theorem mulVec_transpose_encodedSubmatrix {F : Type*} [CommSemiring F] {t c k_A n : ℕ}
    (C : Matrix (Fin n) (Fin k_A) F) (A : Matrix (Fin t) (Fin (k_A * c)) F)
    (w : Fin n) (x : Fin t → F) :
    (encodedSubmatrix C A w)ᵀ *ᵥ x = ∑ q : Fin k_A, C w q • ((blockCol A q)ᵀ *ᵥ x) := by
  ext j
  simp

/-! ### Encoding weights and straggler resilience -/

/-- Set of block-column indices with nonzero coefficient in worker `w`'s encoded submatrix. -/
noncomputable def workerSupport {F : Type*} [Zero F] {k_A n : ℕ}
    (C : Matrix (Fin n) (Fin k_A) F) (w : Fin n) : Finset (Fin k_A) :=
  have := Classical.decPred (fun q ↦ C w q ≠ 0)
  Finset.univ.filter (fun q ↦ C w q ≠ 0)

/-- Defining equation for `workerSupport`. -/
theorem workerSupport_def {F : Type*} [Zero F] {k_A n : ℕ}
    (C : Matrix (Fin n) (Fin k_A) F) (w : Fin n) :
    workerSupport C w =
      @Finset.filter (Fin k_A) (fun q ↦ C w q ≠ 0)
        (Classical.decPred _) Finset.univ := rfl

/-- Membership characterization for `workerSupport`. -/
@[simp, grind =]
theorem mem_workerSupport_iff {F : Type*} [Zero F] {k_A n : ℕ}
    (C : Matrix (Fin n) (Fin k_A) F) (w : Fin n) (q : Fin k_A) :
    q ∈ workerSupport C w ↔ C w q ≠ 0 := by
  simp [workerSupport]

/-- Set of worker nodes in whose encoded submatrix block-column `q` participates. -/
noncomputable def submatrixWorkers {F : Type*} [Zero F] {k_A n : ℕ}
    (C : Matrix (Fin n) (Fin k_A) F) (q : Fin k_A) : Finset (Fin n) :=
  have := Classical.decPred (fun w ↦ C w q ≠ 0)
  Finset.univ.filter (fun w ↦ C w q ≠ 0)

/-- Defining equation for `submatrixWorkers`. -/
theorem submatrixWorkers_def {F : Type*} [Zero F] {k_A n : ℕ}
    (C : Matrix (Fin n) (Fin k_A) F) (q : Fin k_A) :
    submatrixWorkers C q =
      @Finset.filter (Fin n) (fun w ↦ C w q ≠ 0)
        (Classical.decPred _) Finset.univ := rfl

/-- Membership characterization for `submatrixWorkers`. -/
@[simp, grind =]
theorem mem_submatrixWorkers_iff {F : Type*} [Zero F] {k_A n : ℕ}
    (C : Matrix (Fin n) (Fin k_A) F) (q : Fin k_A) (w : Fin n) :
    w ∈ submatrixWorkers C q ↔ C w q ≠ 0 := by
  simp [submatrixWorkers]

/-- Double-counting identity relating total submatrix participation to total worker weight. -/
theorem sum_card_submatrixWorkers_eq_sum_card_workerSupport {F : Type*} [Zero F] {k_A n : ℕ}
    (C : Matrix (Fin n) (Fin k_A) F) :
    ∑ q : Fin k_A, #(submatrixWorkers C q) = ∑ w : Fin n, #(workerSupport C w) := by
  simp only [submatrixWorkers, workerSupport, Finset.card_filter]
  exact Finset.sum_comm

/-- Homogeneous weight predicate: every worker combines exactly `ω_A` block-columns. -/
def HasHomogeneousWeight {F : Type*} [Zero F] {k_A n : ℕ}
    (C : Matrix (Fin n) (Fin k_A) F) (ω_A : ℕ) : Prop :=
  ∀ w : Fin n, #(workerSupport C w) = ω_A

/-- Defining equation for `HasHomogeneousWeight`. -/
theorem hasHomogeneousWeight_def {F : Type*} [Zero F] {k_A n : ℕ}
    (C : Matrix (Fin n) (Fin k_A) F) (ω_A : ℕ) :
    HasHomogeneousWeight C ω_A ↔ ∀ w : Fin n, #(workerSupport C w) = ω_A := Iff.rfl

/-- Characterization of `HasHomogeneousWeight`. -/
@[simp, grind =]
theorem hasHomogeneousWeight_iff {F : Type*} [Zero F] {k_A n : ℕ}
    (C : Matrix (Fin n) (Fin k_A) F) (ω_A : ℕ) :
    HasHomogeneousWeight C ω_A ↔ ∀ w : Fin n, #(workerSupport C w) = ω_A := Iff.rfl

/-- Bounded weight predicate: every worker combines at most `ω_A` block-columns. -/
def HasBoundedWeight {F : Type*} [Zero F] {k_A n : ℕ}
    (C : Matrix (Fin n) (Fin k_A) F) (ω_A : ℕ) : Prop :=
  ∀ w : Fin n, #(workerSupport C w) ≤ ω_A

/-- Defining equation for `HasBoundedWeight`. -/
theorem hasBoundedWeight_def {F : Type*} [Zero F] {k_A n : ℕ}
    (C : Matrix (Fin n) (Fin k_A) F) (ω_A : ℕ) :
    HasBoundedWeight C ω_A ↔ ∀ w : Fin n, #(workerSupport C w) ≤ ω_A := Iff.rfl

/-- Characterization of `HasBoundedWeight`. -/
@[simp, grind =]
theorem hasBoundedWeight_iff {F : Type*} [Zero F] {k_A n : ℕ}
    (C : Matrix (Fin n) (Fin k_A) F) (ω_A : ℕ) :
    HasBoundedWeight C ω_A ↔ ∀ w : Fin n, #(workerSupport C w) ≤ ω_A := Iff.rfl

/-- Homogeneous weight `ω_A` implies bounded weight `ω_A`. -/
theorem HasHomogeneousWeight.hasBoundedWeight {F : Type*} [Zero F] {k_A n : ℕ}
    {C : Matrix (Fin n) (Fin k_A) F} {ω_A : ℕ}
    (h : HasHomogeneousWeight C ω_A) : HasBoundedWeight C ω_A :=
  fun w ↦ (h w).le

/-- Resilience to up to `s` stragglers: for every straggler subset `S` of size at most `s`,
there exists a decoder recovering `Aᵀ *ᵥ x` from the surviving workers' outputs. -/
def IsStragglerResilient (F : Type*) [CommSemiring F] (t c k_A n : ℕ)
    (C : Matrix (Fin n) (Fin k_A) F) (s : ℕ) : Prop :=
  ∀ S : Finset (Fin n), #S ≤ s →
    ∃ dec : ({w : Fin n // w ∉ S} → (Fin c → F)) → (Fin (k_A * c) → F),
      ∀ (A : Matrix (Fin t) (Fin (k_A * c)) F) (x : Fin t → F),
        dec (fun w ↦ (encodedSubmatrix C A w.1)ᵀ *ᵥ x) = Aᵀ *ᵥ x

/-- Defining equation for `IsStragglerResilient`. -/
theorem isStragglerResilient_def (F : Type*) [CommSemiring F] (t c k_A n : ℕ)
    (C : Matrix (Fin n) (Fin k_A) F) (s : ℕ) :
    IsStragglerResilient F t c k_A n C s ↔
      ∀ S : Finset (Fin n), #S ≤ s →
        ∃ dec : ({w : Fin n // w ∉ S} → (Fin c → F)) → (Fin (k_A * c) → F),
          ∀ (A : Matrix (Fin t) (Fin (k_A * c)) F) (x : Fin t → F),
            dec (fun w ↦ (encodedSubmatrix C A w.1)ᵀ *ᵥ x) = Aᵀ *ᵥ x := Iff.rfl

/-- Characterization of `IsStragglerResilient`. -/
@[simp, grind =]
theorem isStragglerResilient_iff (F : Type*) [CommSemiring F] (t c k_A n : ℕ)
    (C : Matrix (Fin n) (Fin k_A) F) (s : ℕ) :
    IsStragglerResilient F t c k_A n C s ↔
      ∀ S : Finset (Fin n), #S ≤ s →
        ∃ dec : ({w : Fin n // w ∉ S} → (Fin c → F)) → (Fin (k_A * c) → F),
          ∀ (A : Matrix (Fin t) (Fin (k_A * c)) F) (x : Fin t → F),
            dec (fun w ↦ (encodedSubmatrix C A w.1)ᵀ *ᵥ x) = Aᵀ *ᵥ x := Iff.rfl

/-- If every `k_A`-row submatrix of `C` admits a left inverse, then `C` is resilient to
`n - k_A` stragglers via an explicit linear decoder. -/
theorem isStragglerResilient_of_submatrix_inv
    {F : Type*} [CommRing F] {t c k_A n : ℕ}
    (hk : k_A ≤ n) (C : Matrix (Fin n) (Fin k_A) F)
    (hinv : ∀ I : Finset (Fin n), #I = k_A →
      ∃ D : Matrix (Fin k_A) I F,
        (D * C.submatrix Subtype.val id : Matrix (Fin k_A) (Fin k_A) F) = 1) :
    IsStragglerResilient F t c k_A n C (n - k_A) := by
  intro S hS
  have hcard : k_A ≤ #(Finset.univ \ S) := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨I, hIU, hIcard⟩ := Finset.exists_subset_card_eq hcard
  obtain ⟨D, hD⟩ := hinv I hIcard
  let ι : I → {w : Fin n // w ∉ S} := fun w ↦ ⟨w.1, (Finset.mem_sdiff.mp (hIU w.2)).2⟩
  refine ⟨fun y idx ↦
    let p := finProdFinEquiv.symm idx
    ∑ w : I, D p.1 w * y (ι w) p.2, fun A x ↦ ?_⟩
  ext idx
  set q := (finProdFinEquiv.symm idx).1
  set j := (finProdFinEquiv.symm idx).2
  have hidx_eq : finProdFinEquiv (q, j) = idx :=
    finProdFinEquiv.apply_symm_apply idx
  simp only [mulVec_transpose_encodedSubmatrix_apply]
  calc
    ∑ w : I, D q w * ∑ q' : Fin k_A, C (ι w).1 q' * ((blockCol A q')ᵀ *ᵥ x) j
      = ∑ w : I, ∑ q' : Fin k_A, (D q w * C w.1 q') * ((blockCol A q')ᵀ *ᵥ x) j := by
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun q' _ ↦ ?_
        ring
    _ = ∑ q' : Fin k_A, (∑ w : I, D q w * C w.1 q') * ((blockCol A q')ᵀ *ᵥ x) j := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q' _ ↦ ?_
        rw [← Finset.sum_mul]
    _ = ∑ q' : Fin k_A, (1 : Matrix (Fin k_A) (Fin k_A) F) q q' *
          ((blockCol A q')ᵀ *ᵥ x) j := by
        refine Finset.sum_congr rfl fun q' _ ↦ ?_
        have hentry : ∑ w : I, D q w * C w.1 q' =
            (D * C.submatrix Subtype.val id : Matrix (Fin k_A) (Fin k_A) F) q q' := by
          simp [Matrix.mul_apply]
        rw [hentry, hD]
    _ = ((blockCol A q)ᵀ *ᵥ x) j := by
        simp [Matrix.one_apply]
    _ = (Aᵀ *ᵥ x) idx := by
        simp [Matrix.mulVec, dotProduct, hidx_eq]

/-! ### Minimum weight of coding -/

/-- Optimal encoding weight $\lceil k_A (s + 1) / (k_A + s) \rceil$ for `k_A` block-columns
and `s` stragglers. -/
def optWeight (k_A s : ℕ) : ℕ :=
  Nat.ceil (((k_A * (s + 1) : ℚ)) / (k_A + s))

/-- Defining equation for `optWeight`. -/
theorem optWeight_def (k_A s : ℕ) :
    optWeight k_A s = Nat.ceil (((k_A * (s + 1) : ℚ)) / (k_A + s)) := rfl

private lemma natCeil_ratCast (q : ℚ) : Nat.ceil (q : ℝ) = Nat.ceil q :=
  le_antisymm (Nat.ceil_le.mpr (by exact_mod_cast (Nat.le_ceil q)))
    (Nat.ceil_le.mpr (by exact_mod_cast (Nat.le_ceil (q : ℝ))))

/-- Integer division formula for `optWeight` when `0 < k_A + s`. -/
theorem optWeight_eq_div {k_A s : ℕ} (hpos : 0 < k_A + s) :
    optWeight k_A s = (k_A * (s + 1) + (k_A + s) - 1) / (k_A + s) := by
  set a := k_A * (s + 1)
  set b := k_A + s
  set m := (a + b - 1) / b
  have hab : (((k_A * (s + 1) : ℚ)) / (k_A + s)) = (a : ℚ) / b := by
    push_cast [a, b]
    rfl
  rw [optWeight_def, hab]
  have hb_pos : (0 : ℚ) < b := by exact_mod_cast hpos
  have h1 : m * b ≤ a + b - 1 := Nat.div_mul_le_self (a + b - 1) b
  have h2 : a + b - 1 < (m + 1) * b := by
    rw [mul_comm]
    exact Nat.lt_mul_div_succ (a + b - 1) hpos
  have ha_le : a ≤ m * b := by
    have : a + b - 1 < m * b + b := by simpa [Nat.add_mul] using h2
    omega
  by_cases hm : m = 0
  · have ha0 : a = 0 := by
      rw [hm, zero_mul] at ha_le
      omega
    simp [hm, ha0]
  · have hlt : ((m - 1 : ℕ) : ℚ) < (a : ℚ) / b := by
      rw [lt_div_iff₀ hb_pos]
      have hm1 : (m - 1) * b < a := by
        have : (m - 1) * b + b = m * b := by
          have hm_pos : 1 ≤ m := Nat.pos_of_ne_zero hm
          calc (m - 1) * b + b = (m - 1 + 1) * b := by ring
            _ = m * b := by rw [Nat.sub_add_cancel hm_pos]
        omega
      exact_mod_cast hm1
    have hle : (a : ℚ) / b ≤ (m : ℚ) := by
      rw [div_le_iff₀ hb_pos]
      exact_mod_cast ha_le
    exact Nat.ceil_eq_iff hm |>.mpr ⟨hlt, hle⟩

/-- Real-valued ceiling formula for `optWeight`. -/
theorem optWeight_eq_natCeil_real (k_A s : ℕ) :
    optWeight k_A s = Nat.ceil (((k_A * (s + 1) : ℝ)) / (k_A + s)) := by
  rw [optWeight_def]
  set q : ℚ := ((k_A * (s + 1) : ℚ)) / (k_A + s)
  have hq : (q : ℝ) = ((k_A * (s + 1) : ℝ)) / (k_A + s) := by
    simp [q]
  rw [← hq, natCeil_ratCast]

/-- For `1 ≤ k_A`, the optimal weight is at least `1`. -/
theorem one_le_optWeight {k_A : ℕ} (hk : 1 ≤ k_A) (s : ℕ) : 1 ≤ optWeight k_A s := by
  rw [optWeight_def, Nat.succ_le_iff, Nat.ceil_pos]
  have hk_pos : (0 : ℚ) < k_A := by exact_mod_cast hk
  positivity

/-- For `1 ≤ k_A`, the optimal weight is at most `k_A`. -/
theorem optWeight_le_left {k_A : ℕ} (hk : 1 ≤ k_A) (s : ℕ) : optWeight k_A s ≤ k_A := by
  rw [optWeight_def, Nat.ceil_le]
  have hk_pos : (0 : ℚ) < k_A := by exact_mod_cast hk
  have hden : (0 : ℚ) < k_A + s := by positivity
  rw [div_le_iff₀ hden]
  have hmul : (k_A : ℚ) * (s + 1) ≤ k_A * (k_A + s) := by
    nlinarith [show (1 : ℚ) ≤ k_A from by exact_mod_cast hk]
  linarith

/-- For `1 ≤ k_A`, the optimal weight is at most `s + 1`. -/
theorem optWeight_le_add_one {k_A : ℕ} (hk : 1 ≤ k_A) (s : ℕ) :
    optWeight k_A s ≤ s + 1 := by
  rw [optWeight_def, Nat.ceil_le]
  have hk_pos : (0 : ℚ) < k_A := by exact_mod_cast hk
  have hden : (0 : ℚ) < k_A + s := by positivity
  rw [div_le_iff₀ hden]
  push_cast
  nlinarith [show (0 : ℚ) ≤ s from Nat.cast_nonneg s]

/-- Monotonicity of `optWeight` in the number of block-columns `k_A` for `1 ≤ k_A`. -/
theorem optWeight_mono_left {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) (hk : 1 ≤ k₁) (s : ℕ) :
    optWeight k₁ s ≤ optWeight k₂ s := by
  rw [optWeight_def, optWeight_def]
  refine Nat.ceil_mono ?_
  have hk1_pos : (0 : ℚ) < k₁ := by exact_mod_cast hk
  have hk2_pos : (0 : ℚ) < k₂ := by exact_mod_cast (le_trans hk h)
  have hd1 : (0 : ℚ) < k₁ + s := by positivity
  have hd2 : (0 : ℚ) < k₂ + s := by positivity
  rw [div_le_div_iff₀ hd1 hd2]
  have hk_le : (k₁ : ℚ) ≤ k₂ := by exact_mod_cast h
  have hs_nonneg : (0 : ℚ) ≤ s := Nat.cast_nonneg s
  nlinarith [mul_nonneg (sub_nonneg.mpr hk_le) hs_nonneg]

/-- In any `s`-straggler-resilient scheme over a nontrivial commutative ring, each block-column
must participate in at least `s + 1` worker nodes. -/
theorem add_one_le_card_submatrixWorkers_of_isStragglerResilient
    {F : Type*} [CommRing F] [Nontrivial F] {t c k_A n s : ℕ}
    (ht : 1 ≤ t) (hc : 1 ≤ c) (hsn : s ≤ n)
    {C : Matrix (Fin n) (Fin k_A) F}
    (hres : IsStragglerResilient F t c k_A n C s) (q : Fin k_A) :
    s + 1 ≤ #(submatrixWorkers C q) := by
  by_contra hnot
  have hle : #(submatrixWorkers C q) ≤ s := Nat.lt_succ_iff.mp (Nat.not_le.mp hnot)
  have huniv : s ≤ Fintype.card (Fin n) := by
    simpa using hsn
  obtain ⟨S, hsub, hScard⟩ :=
    Finset.exists_superset_card_eq hle huniv
  obtain ⟨dec, hdec⟩ := hres S hScard.le
  let i₀ : Fin t := ⟨0, ht⟩
  let j₀ : Fin c := ⟨0, hc⟩
  let col₀ : Fin (k_A * c) := finProdFinEquiv (q, j₀)
  let A₀ : Matrix (Fin t) (Fin (k_A * c)) F := 0
  let A₁ : Matrix (Fin t) (Fin (k_A * c)) F :=
    Matrix.of fun i j ↦ if i = i₀ ∧ j = col₀ then 1 else 0
  let x : Fin t → F := fun i ↦ if i = i₀ then 1 else 0
  have hin : (fun w : {w : Fin n // w ∉ S} ↦ (encodedSubmatrix C A₁ w.1)ᵀ *ᵥ x) =
      (fun w : {w : Fin n // w ∉ S} ↦ (encodedSubmatrix C A₀ w.1)ᵀ *ᵥ x) := by
    ext w j
    have hw_not_mem : w.1 ∉ submatrixWorkers C q := fun hmem ↦ w.2 (hsub hmem)
    have hCwq : C w.1 q = 0 := by
      simpa [mem_submatrixWorkers_iff] using hw_not_mem
    simp only [mulVec_transpose_encodedSubmatrix_apply]
    refine Finset.sum_congr rfl fun q' _ ↦ ?_
    by_cases hqq' : q' = q
    · subst hqq'
      simp [hCwq]
    · have hcol_ne : finProdFinEquiv (q', j) ≠ col₀ := by
        intro heq
        have hpair := finProdFinEquiv.injective heq
        exact hqq' (Prod.ext_iff.mp hpair).1
      have hzero : ((blockCol A₁ q')ᵀ *ᵥ x) j = 0 := by
        simp [Matrix.mulVec, dotProduct, A₁, hcol_ne]
      have hzero0 : ((blockCol A₀ q')ᵀ *ᵥ x) j = 0 := by
        simp [Matrix.mulVec, dotProduct, A₀, blockCol]
      rw [hzero, hzero0]
  have hout : A₁ᵀ *ᵥ x = A₀ᵀ *ᵥ x := by
    rw [← hdec A₁ x, ← hdec A₀ x, hin]
  have hval := congrFun hout col₀
  have h1 : (A₁ᵀ *ᵥ x) col₀ = 1 := by
    simp [Matrix.mulVec, dotProduct, A₁, x]
  have h0 : (A₀ᵀ *ᵥ x) col₀ = 0 := by
    simp [A₀]
  rw [h1, h0] at hval
  exact one_ne_zero hval

/-- Lower bound on the bounded encoding weight of any scheme resilient to `s = n - k_A`
stragglers out of `n` worker nodes. -/
theorem min_weight_lower_bound
    {F : Type*} [CommRing F] [Nontrivial F] {t c k_A n s ω_A : ℕ}
    (ht : 1 ≤ t) (hc : 1 ≤ c) (hk : 1 ≤ k_A) (hsn : s ≤ n) (hk_eq : k_A = n - s)
    {C : Matrix (Fin n) (Fin k_A) F}
    (hres : IsStragglerResilient F t c k_A n C s)
    (hwt : HasBoundedWeight C ω_A) :
    k_A * (s + 1) ≤ n * ω_A ∧
      optWeight (n - s) s ≤ ω_A ∧
      Nat.ceil (((((n - s) * (s + 1) : ℕ) : ℚ)) / n) ≤ ω_A ∧
      Nat.ceil (((((n - s) * (s + 1) : ℕ) : ℝ)) / n) ≤ ω_A := by
  have hmul : k_A * (s + 1) ≤ n * ω_A := by
    calc k_A * (s + 1)
        = ∑ _q : Fin k_A, (s + 1) := by simp
      _ ≤ ∑ q : Fin k_A, #(submatrixWorkers C q) :=
          Finset.sum_le_sum fun q _ ↦
            add_one_le_card_submatrixWorkers_of_isStragglerResilient ht hc hsn hres q
      _ = ∑ w : Fin n, #(workerSupport C w) :=
          sum_card_submatrixWorkers_eq_sum_card_workerSupport C
      _ ≤ ∑ _w : Fin n, ω_A :=
          Finset.sum_le_sum fun w _ ↦ hwt w
      _ = n * ω_A := by simp
  have hn_eq : n - s + s = n := Nat.sub_add_cancel hsn
  have hn_pos : (0 : ℚ) < n := by
    have : 1 ≤ n := by omega
    exact_mod_cast this
  have hrat_le : (((((n - s) * (s + 1) : ℕ) : ℚ)) / n) ≤ ω_A := by
    rw [div_le_iff₀ hn_pos]
    have hmul' : (n - s) * (s + 1) ≤ ω_A * n := by
      rw [mul_comm ω_A n]
      simpa [hk_eq] using hmul
    exact_mod_cast hmul'
  have hopt : optWeight (n - s) s ≤ ω_A := by
    rw [optWeight_def, Nat.ceil_le]
    have hcast : (((n - s : ℕ) : ℚ) * (s + 1)) / ((n - s : ℕ) + s) =
        (((((n - s) * (s + 1) : ℕ) : ℚ)) / n) := by
      have hn_q : ((n - s : ℕ) : ℚ) + s = n := by exact_mod_cast hn_eq
      rw [hn_q]
      push_cast
      rfl
    simpa [hcast] using hrat_le
  have hceil_rat : Nat.ceil (((((n - s) * (s + 1) : ℕ) : ℚ)) / n) ≤ ω_A :=
    Nat.ceil_le.mpr hrat_le
  have hceil_real : Nat.ceil (((((n - s) * (s + 1) : ℕ) : ℝ)) / n) ≤ ω_A := by
    have hopt_real := optWeight_eq_natCeil_real (n - s) s
    have hn_r : ((n - s : ℕ) : ℝ) + s = n := by exact_mod_cast hn_eq
    have hcast_r : (((n - s : ℕ) : ℝ) * (s + 1)) / ((n - s : ℕ) + s) =
        (((((n - s) * (s + 1) : ℕ) : ℝ)) / n) := by
      rw [hn_r]
      push_cast
      rfl
    rw [hcast_r] at hopt_real
    omega
  exact ⟨hmul, hopt, hceil_rat, hceil_real⟩

/-- Lower bound on the homogeneous encoding weight of any scheme resilient to `s = n - k_A`
stragglers out of `n` worker nodes. -/
theorem min_weight_lower_bound_of_homogeneous
    {F : Type*} [CommRing F] [Nontrivial F] {t c k_A n s ω_A : ℕ}
    (ht : 1 ≤ t) (hc : 1 ≤ c) (hk : 1 ≤ k_A) (hsn : s ≤ n) (hk_eq : k_A = n - s)
    {C : Matrix (Fin n) (Fin k_A) F}
    (hres : IsStragglerResilient F t c k_A n C s)
    (hwt : HasHomogeneousWeight C ω_A) :
    k_A * (s + 1) ≤ n * ω_A ∧
      optWeight (n - s) s ≤ ω_A ∧
      Nat.ceil (((((n - s) * (s + 1) : ℕ) : ℚ)) / n) ≤ ω_A ∧
      Nat.ceil (((((n - s) * (s + 1) : ℕ) : ℝ)) / n) ≤ ω_A :=
  min_weight_lower_bound ht hc hk hsn hk_eq hres hwt.hasBoundedWeight

/-! ### Regime bounds for the optimal weight -/

/-- When `k_A > s ^ 2` (with `1 ≤ k_A`), the optimal weight equals `s + 1`. -/
theorem optWeight_eq_add_one_of_sq_lt {k_A s : ℕ} (hk : 1 ≤ k_A) (hsq : s ^ 2 < k_A) :
    optWeight k_A s = s + 1 := by
  refine le_antisymm (optWeight_le_add_one hk s) ?_
  rw [optWeight_def, Nat.succ_le_iff, Nat.lt_ceil]
  have hk_pos : (0 : ℚ) < k_A := by exact_mod_cast hk
  have hden : (0 : ℚ) < k_A + s := by positivity
  rw [lt_div_iff₀ hden]
  have hsq_q : (s : ℚ) ^ 2 < k_A := by exact_mod_cast hsq
  nlinarith

/-- When `s ≤ k_A ≤ s ^ 2` (with `1 ≤ k_A`), the optimal weight satisfies
$\lceil (s + 1) / 2 \rceil \le \hat{\omega}_A \le s$. -/
theorem ceil_half_le_optWeight_and_le_of_le_sq {k_A s : ℕ}
    (hk : 1 ≤ k_A) (hsk : s ≤ k_A) (hsq : k_A ≤ s ^ 2) :
    Nat.ceil (((s + 1 : ℕ) : ℚ) / 2) ≤ optWeight k_A s ∧ optWeight k_A s ≤ s := by
  have hs_pos : 1 ≤ s := by nlinarith
  have hs_q : (0 : ℚ) < s := by exact_mod_cast hs_pos
  have hlow : Nat.ceil (((s + 1 : ℕ) : ℚ) / 2) ≤ optWeight k_A s := by
    have hmono := optWeight_mono_left hsk hs_pos s
    have hss : optWeight s s = Nat.ceil (((s + 1 : ℕ) : ℚ) / 2) := by
      rw [optWeight_def]
      have hdiv : (((s : ℕ) : ℚ) * (s + 1)) / ((s : ℚ) + s) = ((s + 1 : ℕ) : ℚ) / 2 := by
        have hs_ne : (s : ℚ) ≠ 0 := ne_of_gt hs_q
        push_cast
        field_simp
        ring
      rw [hdiv]
    omega
  have hhigh : optWeight k_A s ≤ s := by
    have hmono := optWeight_mono_left hsq hk s
    have hssq : optWeight (s ^ 2) s = s := by
      rw [optWeight_def]
      have hdiv : (((s ^ 2 : ℕ) : ℚ) * (s + 1)) / (((s ^ 2 : ℕ) : ℚ) + s) = s := by
        have hs_ne : (s : ℚ) ≠ 0 := ne_of_gt hs_q
        push_cast
        field_simp
      rw [hdiv, Nat.ceil_natCast]
    omega
  exact ⟨hlow, hhigh⟩

/-- Real-valued ceiling form of the two-sided optimal weight bound for `s ≤ k_A ≤ s ^ 2`. -/
theorem ceil_half_le_optWeight_real {k_A s : ℕ}
    (hk : 1 ≤ k_A) (hsk : s ≤ k_A) (hsq : k_A ≤ s ^ 2) :
    Nat.ceil (((s + 1 : ℕ) : ℝ) / 2) ≤ optWeight k_A s ∧ optWeight k_A s ≤ s := by
  obtain ⟨hlow, hhigh⟩ := ceil_half_le_optWeight_and_le_of_le_sq hk hsk hsq
  have hceil_eq : Nat.ceil (((s + 1 : ℕ) : ℝ) / 2) =
      Nat.ceil (((s + 1 : ℕ) : ℚ) / 2) := by
    set q : ℚ := ((s + 1 : ℕ) : ℚ) / 2
    have hq : (q : ℝ) = ((s + 1 : ℕ) : ℝ) / 2 := by simp [q]
    rw [← hq, natCeil_ratCast]
  exact ⟨hceil_eq ▸ hlow, hhigh⟩

/-! ### Complexity and LCM bounds -/

/-- Bernoulli-type upper bound `1 - (1 - μ) ^ ω ≤ ω * μ` for `0 ≤ μ ≤ 1`. -/
theorem one_sub_pow_le_mul {μ : ℝ} (h0 : 0 ≤ μ) (h1 : μ ≤ 1) :
    ∀ ω : ℕ, 1 - (1 - μ) ^ ω ≤ ω * μ
  | 0 => by simp
  | ω + 1 => by
    have ih := one_sub_pow_le_mul h0 h1 ω
    have hpow : (1 - μ) ^ ω ≤ 1 := pow_le_one₀ (sub_nonneg.mpr h1) (sub_le_self 1 h0)
    have hmul : μ * (1 - μ) ^ ω ≤ μ := by simpa using mul_le_mul_of_nonneg_left hpow h0
    rw [pow_succ, Nat.cast_add, Nat.cast_one]
    linarith

/-- For `1 ≤ k_A`, the optimal weight is at most `min (s + 1) k_A`. -/
theorem optWeight_le_min_add_one {k_A : ℕ} (hk : 1 ≤ k_A) (s : ℕ) :
    optWeight k_A s ≤ min (s + 1) k_A :=
  le_min (optWeight_le_add_one hk s) (optWeight_le_left hk s)

/-- Strict improvement over weight `min (s + 1) k_A` in the regime `2 ≤ s`, `s < k_A ≤ s ^ 2`. -/
theorem optWeight_lt_min_add_one_of_sq {k_A s : ℕ}
    (hs : 2 ≤ s) (hsk : s < k_A) (hsq : k_A ≤ s ^ 2) :
    optWeight k_A s < min (s + 1) k_A := by
  have hs1 : 1 ≤ s := le_trans (by decide : 1 ≤ 2) hs
  have hk : 1 ≤ k_A := le_trans hs1 hsk.le
  have hle : optWeight k_A s ≤ s :=
    (ceil_half_le_optWeight_and_le_of_le_sq hk hsk.le hsq).2
  exact lt_min (by omega) (lt_of_le_of_lt hle hsk)

/-- Block-column count `k_A` is bounded above by `Nat.lcm n k_A` whenever `1 ≤ k_A` and `1 ≤ n`. -/
theorem blockCol_le_lcm {k_A n : ℕ} (hk : 1 ≤ k_A) (hn : 1 ≤ n) :
    k_A ≤ Nat.lcm n k_A :=
  Nat.le_of_dvd (Nat.lcm_pos hn hk) (Nat.dvd_lcm_right n k_A)

/-- When `n` and `k_A` are coprime, `Nat.lcm n k_A = n * k_A`. -/
theorem lcm_eq_mul_of_coprime {n k_A : ℕ} (h : Nat.Coprime n k_A) :
    Nat.lcm n k_A = n * k_A :=
  h.lcm_eq_mul

/-- When `1 ≤ k_A` and `1 ≤ s`, `k_A` is strictly smaller than `Nat.lcm (k_A + s) k_A`. -/
theorem blockCol_lt_lcm_of_pos {k_A s : ℕ} (hk : 1 ≤ k_A) (hs : 1 ≤ s) :
    k_A < Nat.lcm (k_A + s) k_A := by
  have hle : k_A + s ≤ Nat.lcm (k_A + s) k_A :=
    Nat.le_of_dvd (Nat.lcm_pos (by omega) hk) (Nat.dvd_lcm_left (k_A + s) k_A)
  omega

end Papers.arxiv_2308_04331
