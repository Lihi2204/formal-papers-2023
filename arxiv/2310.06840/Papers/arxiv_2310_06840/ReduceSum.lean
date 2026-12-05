module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaewoo Park, Chenghao Quan, Hyungon Moon,
   Jongeun Lee, "Hyperdimensional Computing as a Rescue for Efficient Privacy-Preserving Machine
   Learning-as-a-Service", arXiv:2310.06840, https://arxiv.org/abs/2310.06840. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_06840.HDC
public import Mathlib.Algebra.Order.Floor.Semiring

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Logarithmic Reduce-Sum, Multi-Ciphertext Chunking, and CKKS Straight-Line Programs

This module formalizes:
* The logarithmic CKKS reduce-sum procedure (Fig. 1, `main.tex:264–266, 285`),
* Case 1 (`D ≤ N/2`) and Case 2 (`D > N/2`, `k = ⌈2D/N⌉`) multi-ciphertext hypervector packing
  and the sum-before-reduce-sum optimization (Section IV.B, `main.tex:436–446`), and
* A straight-line CKKS SIMD program semantics proving semantic equivalence, multiplicative
  depth 1 (`main.tex:469`), and exact rotation and addition savings (`main.tex:445`).

## Main definitions

* `cyclicRotate`: cyclic slot rotation of a length-`S` vector.
* `reduceSum`: `r`-step doubling reduce-sum over `2 ^ r` slots (Fig. 1, `main.tex:265`).
* `numCiphertexts`: `⌈D / S⌉ = (D + S - 1) / S`, proved equal to `⌈2D / N⌉` for `N = 2S`.
* `packChunk`: packs a `D`-dimensional hypervector into `numCiphertexts D (2 ^ r)` chunks of
  `2 ^ r` slots with zero padding.
* `naiveChunkedDotProduct` / `heHdcChunkedDotProduct`: naive (reduce-sum per chunk then add)
  vs. HE-HDC (add elementwise chunk products then single reduce-sum) dot products.
* `CkksOp`, `evalCkksProgram`, `naiveChunkedProgram`, `heHdcChunkedProgram`: straight-line
  homomorphic evaluation programs with exact operation counts and multiplicative depth.

## Main results

* `reduceSum_eq_sum`: every slot of `reduceSum v` equals `∑ j, v j` (`main.tex:265`).
* `numCiphertexts_eq_ceil_two_mul_div`: `⌈2D / N⌉ = numCiphertexts D S` for `N = 2S`
  (`main.tex:443`).
* `heHdcChunkedDotProduct_eq_inner` and `heHdcChunkedDotProduct_eq_naive`: both multi-ciphertext
  algorithms compute the exact inner product `⟪h, c⟫` (`main.tex:440–446`).
* `evalLast_heHdcChunkedProgram_eq_inner`, `maxMulDepth_heHdcChunkedProgram`,
  `rotCount_heHdcChunkedProgram`, `rotCount_naiveChunkedProgram`, and
  `rotCount_heHdc_lt_naive`: exact semantic correctness, multiplicative depth `1`, and strict
  rotation reduction from `k * r` to `r` in Case 2 (`main.tex:445, 469`).
-/

public section

namespace Papers.arxiv_2310_06840

/-- Cyclic left rotation of a length-`S` slot vector by `k` positions (`main.tex:285`). -/
def cyclicRotate {S : ℕ} {A : Type*} (k : ℕ) (v : Fin S → A) : Fin S → A :=
  fun i ↦ v ⟨(i.val + k) % S, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩

/-- Coordinate evaluation of `cyclicRotate`. -/
@[simp]
theorem cyclicRotate_apply {S : ℕ} {A : Type*} (k : ℕ) (v : Fin S → A) (i : Fin S) :
    cyclicRotate k v i =
      v ⟨(i.val + k) % S, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩ := by
  rfl

/-- Rotation by `0` is the identity. -/
@[simp]
theorem cyclicRotate_zero {S : ℕ} {A : Type*} (v : Fin S → A) :
    cyclicRotate 0 v = v := by
  funext i
  simp [cyclicRotate, Nat.mod_eq_of_lt i.isLt]

/-- Cyclic rotation is additive. -/
theorem cyclicRotate_add {S : ℕ} {A : Type*} [Add A] (k : ℕ) (u v : Fin S → A) :
    cyclicRotate k (u + v) = cyclicRotate k u + cyclicRotate k v := by
  rfl

/-- Cyclic rotation commutes with scalar multiplication. -/
theorem cyclicRotate_smul {S : ℕ} {R A : Type*} [SMul R A] (k : ℕ) (c : R) (v : Fin S → A) :
    cyclicRotate k (c • v) = c • cyclicRotate k v := by
  rfl

/-- One doubling step of the CKKS reduce-sum algorithm: add `v` to its `2 ^ t`-slot rotation
(Fig. 1, `main.tex:265`). -/
def reduceSumStep {r : ℕ} {A : Type*} [Add A] (t : ℕ) (v : Fin (2 ^ r) → A) :
    Fin (2 ^ r) → A :=
  fun i ↦ v i + cyclicRotate (2 ^ t) v i

/-- First `m` doubling rounds of the CKKS reduce-sum algorithm. -/
def reduceSumAux {r : ℕ} {A : Type*} [Add A] :
    ℕ → (Fin (2 ^ r) → A) → (Fin (2 ^ r) → A)
  | 0, v => v
  | m + 1, v => reduceSumStep m (reduceSumAux m v)

/-- Logarithmic reduce-sum of a `2 ^ r`-slot vector using `r = log₂(2^r)` rotations and `r`
additions (Fig. 1, `main.tex:264–266, 285`). -/
def reduceSum {r : ℕ} {A : Type*} [Add A] (v : Fin (2 ^ r) → A) : Fin (2 ^ r) → A :=
  reduceSumAux r v

/-- Loop invariant for `reduceSumAux`: after `m` rounds, slot `i` holds the sum of the `2 ^ m`
consecutive cyclic entries starting at `i`. -/
theorem reduceSumAux_apply {r : ℕ} {A : Type*} [AddCommMonoid A] :
    ∀ (m : ℕ) (v : Fin (2 ^ r) → A) (i : Fin (2 ^ r)),
      reduceSumAux m v i =
        ∑ j : Fin (2 ^ m), v ⟨(i.val + j.val) % 2 ^ r, Nat.mod_lt _ (by positivity)⟩
  | 0, v, i => by
    simp [reduceSumAux, Nat.mod_eq_of_lt i.isLt]
  | m + 1, v, i => by
    change reduceSumAux m v i +
      reduceSumAux m v ⟨(i.val + 2 ^ m) % 2 ^ r, Nat.mod_lt _ (by positivity)⟩ = _
    rw [reduceSumAux_apply m v i, reduceSumAux_apply m v]
    have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
    let f : Fin (2 ^ (m + 1)) → A :=
      fun j ↦ v ⟨(i.val + j.val) % 2 ^ r, Nat.mod_lt _ (by positivity)⟩
    have hsplit : ∑ j : Fin (2 ^ (m + 1)), f j =
        (∑ j : Fin (2 ^ m), f ⟨j.val, by omega⟩) +
        (∑ j : Fin (2 ^ m), f ⟨2 ^ m + j.val, by omega⟩) := by
      have heq := Fin.sum_univ_add (a := 2 ^ m) (b := 2 ^ m)
        (f := fun k : Fin (2 ^ m + 2 ^ m) ↦ f (k.cast hpow.symm))
      have hlhs : ∑ j : Fin (2 ^ (m + 1)), f j =
          ∑ k : Fin (2 ^ m + 2 ^ m), f (k.cast hpow.symm) := by
        refine Fintype.sum_equiv (finCongr hpow) _ _ fun j ↦ ?_
        rfl
      rw [hlhs, heq]
      rfl
    rw [hsplit]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp [f]
    congr 1
    ext
    simp only [Nat.mod_add_mod, Nat.add_assoc]

/-- **Correctness of logarithmic CKKS reduce-sum** (Fig. 1, `main.tex:264–266, 285`): after
`r = log₂(S)` rotations and additions on a length-`S = 2 ^ r` vector, every slot equals the
total sum `∑ j, v j`. -/
theorem reduceSum_eq_sum {r : ℕ} {A : Type*} [AddCommMonoid A]
    (v : Fin (2 ^ r) → A) (i : Fin (2 ^ r)) :
    reduceSum v i = ∑ j : Fin (2 ^ r), v j := by
  unfold reduceSum
  rw [reduceSumAux_apply]
  have hS : 0 < 2 ^ r := by positivity
  let e : Fin (2 ^ r) ≃ Fin (2 ^ r) :=
    { toFun := fun j ↦ ⟨(i.val + j.val) % 2 ^ r, Nat.mod_lt _ hS⟩
      invFun := fun k ↦ ⟨(k.val + (2 ^ r - i.val)) % 2 ^ r, Nat.mod_lt _ hS⟩
      left_inv := fun j ↦ by
        ext
        dsimp
        have hi : i.val < 2 ^ r := i.isLt
        have hj : j.val < 2 ^ r := j.isLt
        rw [Nat.mod_add_mod]
        have h1 : i.val + j.val + (2 ^ r - i.val) = j.val + 2 ^ r := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
      right_inv := fun k ↦ by
        ext
        dsimp
        have hi : i.val < 2 ^ r := i.isLt
        have hk : k.val < 2 ^ r := k.isLt
        rw [Nat.add_mod_mod]
        have h1 : i.val + (k.val + (2 ^ r - i.val)) = k.val + 2 ^ r := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hk] }
  exact Fintype.sum_equiv e _ v fun _ ↦ rfl

/-- `reduceSum` commutes with vector addition. -/
theorem reduceSum_add {r : ℕ} {A : Type*} [AddCommMonoid A] (u v : Fin (2 ^ r) → A) :
    reduceSum (u + v) = reduceSum u + reduceSum v := by
  funext i
  simp [reduceSum_eq_sum, Finset.sum_add_distrib]

/-- `reduceSum` commutes with finite sums of vectors (`main.tex:445`). -/
theorem reduceSum_sum {r : ℕ} {ι : Type*} {A : Type*} [AddCommMonoid A]
    (s : Finset ι) (f : ι → Fin (2 ^ r) → A) :
    reduceSum (∑ j ∈ s, f j) = ∑ j ∈ s, reduceSum (f j) := by
  funext i
  simp only [reduceSum_eq_sum, Finset.sum_apply]
  exact Finset.sum_comm

/-- `reduceSum` commutes with scalar multiplication. -/
theorem reduceSum_smul {r : ℕ} {R A : Type*} [Semiring R] [AddCommMonoid A] [Module R A]
    (c : R) (v : Fin (2 ^ r) → A) :
    reduceSum (c • v) = c • reduceSum v := by
  funext i
  simp [reduceSum_eq_sum, Finset.smul_sum]

/-- Number of ciphertexts `k = ⌈D / S⌉` needed to pack a `D`-dimensional hypervector into
ciphertexts with `S = N / 2` slots (`main.tex:443`). -/
def numCiphertexts (D S : ℕ) : ℕ :=
  (D + S - 1) / S

/-- Explicit integer-division formula for `numCiphertexts`. -/
theorem numCiphertexts_eq_div (D S : ℕ) : numCiphertexts D S = (D + S - 1) / S := by
  rfl

/-- When `N = 2 * S` with `S > 0`, `numCiphertexts D S` equals `⌈2D / N⌉` (`main.tex:443`). -/
theorem numCiphertexts_eq_ceil_two_mul_div {D S N : ℕ} (hS : 0 < S) (hN : N = 2 * S) :
    Nat.ceil ((2 * (D : ℝ)) / (N : ℝ)) = numCiphertexts D S := by
  subst hN
  unfold numCiphertexts
  have hS_pos : (0 : ℝ) < S := Nat.cast_pos.mpr hS
  have hfrac : (2 * (D : ℝ)) / ((2 * S : ℕ) : ℝ) = (D : ℝ) / (S : ℝ) := by
    push_cast
    rw [mul_div_mul_left _ _ two_ne_zero]
  rw [hfrac]
  rcases Nat.eq_zero_or_pos D with rfl | hD
  · have h0 : (S - 1) / S = 0 := Nat.div_eq_of_lt (by omega)
    simp [h0]
  · refine Nat.ceil_eq_iff (Nat.div_ne_zero_iff.mpr ⟨hS.ne', by omega⟩) |>.mpr ?_
    set k := (D + S - 1) / S
    have hdiv : k * S + (D + S - 1) % S = D + S - 1 := by
      have h := Nat.div_add_mod (D + S - 1) S
      rw [Nat.mul_comm] at h
      exact h
    have hmod := Nat.mod_lt (D + S - 1) hS
    have hmul_le : D ≤ k * S := by omega
    have hlt_mul : (k - 1) * S < D := by
      have hk1 : 1 ≤ k := Nat.div_pos (by omega) hS
      have hmul : (k - 1) * S + S = k * S := by
        conv_rhs => rw [← Nat.sub_add_cancel hk1, Nat.add_mul, one_mul]
      omega
    constructor
    · rw [lt_div_iff₀ hS_pos]
      exact_mod_cast hlt_mul
    · rw [div_le_iff₀ hS_pos]
      exact_mod_cast hmul_le

/-- **Case 1** (`main.tex:438–440`): when `0 < D ≤ S`, a single ciphertext suffices (`k = 1`). -/
theorem numCiphertexts_eq_one_of_le {D S : ℕ} (hD : 0 < D) (hle : D ≤ S) :
    numCiphertexts D S = 1 := by
  unfold numCiphertexts
  have h1 : S ≤ D + S - 1 := by omega
  have h2 : D + S - 1 < S * 2 := by omega
  exact Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul h2)) (Nat.div_pos h1 (by omega))

/-- For `D > 0` and `S > 0`, at least one ciphertext is required. -/
theorem one_le_numCiphertexts {D S : ℕ} (hD : 0 < D) (hS : 0 < S) :
    1 ≤ numCiphertexts D S :=
  Nat.div_pos (by omega) hS

/-- **Case 2** (`main.tex:442–443`): when `S < D` and `S > 0`, at least two ciphertexts are
required (`k ≥ 2`). -/
theorem two_le_numCiphertexts_of_lt {D S : ℕ} (hS : 0 < S) (hlt : S < D) :
    2 ≤ numCiphertexts D S := by
  unfold numCiphertexts
  have h : 2 * S ≤ D + S - 1 := by omega
  exact (Nat.le_div_iff_mul_le hS).mpr h

/-- Total packed slots `numCiphertexts D S * S` cover all `D` coordinates. -/
theorem le_numCiphertexts_mul {D S : ℕ} (hS : 0 < S) :
    D ≤ numCiphertexts D S * S := by
  unfold numCiphertexts
  have hdiv : (D + S - 1) / S * S + (D + S - 1) % S = D + S - 1 := by
    have h := Nat.div_add_mod (D + S - 1) S
    rw [Nat.mul_comm] at h
    exact h
  have hmod := Nat.mod_lt (D + S - 1) hS
  omega

/-- Pack a `D`-dimensional hypervector into the `j`-th length-`(2 ^ r)` slot chunk with zero
padding beyond coordinate `D` (`main.tex:436–445`). -/
def packChunk {D : ℕ} (r : ℕ) (v : Hypervector D)
    (j : Fin (numCiphertexts D (2 ^ r))) (i : Fin (2 ^ r)) : ℝ :=
  if h : j.val * 2 ^ r + i.val < D then v.ofLp ⟨j.val * 2 ^ r + i.val, h⟩ else 0

/-- Total sum over all chunks and slots of the elementwise product of packed chunks equals the
Euclidean inner product `⟪h, c⟫`. -/
theorem sum_packChunk_mul {D : ℕ} (r : ℕ) (h c : Hypervector D) :
    ∑ j : Fin (numCiphertexts D (2 ^ r)), ∑ i : Fin (2 ^ r),
      packChunk r h j i * packChunk r c j i = inner ℝ h c := by
  set k := numCiphertexts D (2 ^ r)
  set S := 2 ^ r
  have hS : 0 < S := by positivity
  have hcov : D ≤ k * S := le_numCiphertexts_mul hS
  have hpair : ∑ j : Fin k, ∑ i : Fin S, packChunk r h j i * packChunk r c j i =
      ∑ idx : Fin (k * S),
        if hlt : idx.val < D then h.ofLp ⟨idx.val, hlt⟩ * c.ofLp ⟨idx.val, hlt⟩ else 0 := by
    rw [← Fintype.sum_prod_type']
    refine Fintype.sum_equiv finProdFinEquiv _ _ fun p ↦ ?_
    have hval : p.1.val * 2 ^ r + p.2.val = (finProdFinEquiv p).val := by
      change p.1.val * S + p.2.val = p.2.val + S * p.1.val
      ring
    dsimp only [packChunk]
    by_cases h1 : p.1.val * 2 ^ r + p.2.val < D
    · have h2 : (finProdFinEquiv p).val < D := hval ▸ h1
      simp only [h1, h2, ↓reduceDIte]
      have hfin : (⟨p.1.val * 2 ^ r + p.2.val, h1⟩ : Fin D) =
          ⟨(finProdFinEquiv p).val, h2⟩ := Fin.ext hval
      rw [hfin]
    · have h2 : ¬ (finProdFinEquiv p).val < D := fun hc ↦ h1 (hval.symm ▸ hc)
      simp only [h1, h2, ↓reduceDIte, mul_zero]
  rw [hpair, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  simp only [star_trivial]
  have hsplit : ∑ idx : Fin (k * S),
      (if hlt : idx.val < D then h.ofLp ⟨idx.val, hlt⟩ * c.ofLp ⟨idx.val, hlt⟩ else 0) =
      ∑ x : Fin D, h.ofLp x * c.ofLp x := by
    let emb : Fin D ↪ Fin (k * S) := Fin.castLEEmb hcov
    have hsum := Finset.sum_subset (s₁ := Finset.univ.map emb) (s₂ := Finset.univ)
      (Finset.subset_univ _) (f := fun idx : Fin (k * S) ↦
        if hlt : idx.val < D then h.ofLp ⟨idx.val, hlt⟩ * c.ofLp ⟨idx.val, hlt⟩ else 0)
    rw [← hsum]
    · rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp [emb, x.isLt]
    · intro idx _ hnotmem
      have hge : ¬ idx.val < D := by
        intro hlt
        apply hnotmem
        rw [Finset.mem_map]
        exact ⟨⟨idx.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
      simp [hge]
  rw [hsplit]
  refine Finset.sum_congr rfl fun x _ ↦ mul_comm _ _

/-- **Case 1 single-ciphertext dot product** (`main.tex:438–440`): for `D ≤ 2 ^ r`, zero-pad
both hypervectors into one `2 ^ r`-slot vector, multiply elementwise, and apply `reduceSum`. -/
def case1DotProduct {D : ℕ} (r : ℕ) (h c : Hypervector D) : Fin (2 ^ r) → ℝ :=
  reduceSum fun i : Fin (2 ^ r) ↦
    (if hi : i.val < D then h.ofLp ⟨i.val, hi⟩ else 0) *
    (if hi : i.val < D then c.ofLp ⟨i.val, hi⟩ else 0)

/-- Correctness of Case 1 single-ciphertext dot product (`main.tex:438–440`): for `D ≤ 2 ^ r`,
every slot of `case1DotProduct r h c` equals `⟪h, c⟫`. -/
theorem case1DotProduct_eq_inner {D : ℕ} {r : ℕ} (hle : D ≤ 2 ^ r)
    (h c : Hypervector D) (i : Fin (2 ^ r)) :
    case1DotProduct r h c i = inner ℝ h c := by
  unfold case1DotProduct
  rw [reduceSum_eq_sum, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  simp only [star_trivial]
  let emb : Fin D ↪ Fin (2 ^ r) := Fin.castLEEmb hle
  have hsum := Finset.sum_subset (s₁ := Finset.univ.map emb) (s₂ := Finset.univ)
    (Finset.subset_univ _) (f := fun j : Fin (2 ^ r) ↦
      (if hj : j.val < D then h.ofLp ⟨j.val, hj⟩ else 0) *
      (if hj : j.val < D then c.ofLp ⟨j.val, hj⟩ else 0))
  rw [← hsum]
  · rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp [emb, x.isLt, mul_comm]
  · intro j _ hnotmem
    have hge : ¬ j.val < D := by
      intro hlt
      apply hnotmem
      rw [Finset.mem_map]
      exact ⟨⟨j.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
    simp [hge]

/-- Naive multi-ciphertext dot product: apply `reduceSum` to each of the `k` chunk products and
then add the `k` resulting ciphertexts (`main.tex:445`). -/
def naiveChunkedDotProduct {D : ℕ} (r : ℕ) (h c : Hypervector D) : Fin (2 ^ r) → ℝ :=
  ∑ j : Fin (numCiphertexts D (2 ^ r)),
    reduceSum (fun i ↦ packChunk r h j i * packChunk r c j i)

/-- HE-HDC optimized multi-ciphertext dot product: add the `k` elementwise chunk products into
one ciphertext first, then apply a single `reduceSum` (`main.tex:445`). -/
def heHdcChunkedDotProduct {D : ℕ} (r : ℕ) (h c : Hypervector D) : Fin (2 ^ r) → ℝ :=
  reduceSum (∑ j : Fin (numCiphertexts D (2 ^ r)),
    fun i ↦ packChunk r h j i * packChunk r c j i)

/-- **Sum-before-reduce-sum equivalence** (`main.tex:445`): HE-HDC's optimized order produces
the exact same slot vector as naive per-ciphertext reduce-sums followed by additions. -/
theorem heHdcChunkedDotProduct_eq_naive {D : ℕ} (r : ℕ) (h c : Hypervector D) :
    heHdcChunkedDotProduct r h c = naiveChunkedDotProduct r h c := by
  exact reduceSum_sum Finset.univ fun j i ↦ packChunk r h j i * packChunk r c j i

/-- **Correctness of HE-HDC multi-ciphertext dot product** (`main.tex:443–446`): for arbitrary
dimension `D` and slot exponent `r`, every slot of `heHdcChunkedDotProduct r h c` equals
`⟪h, c⟫`. -/
theorem heHdcChunkedDotProduct_eq_inner {D : ℕ} (r : ℕ) (h c : Hypervector D)
    (i : Fin (2 ^ r)) :
    heHdcChunkedDotProduct r h c i = inner ℝ h c := by
  rw [heHdcChunkedDotProduct_eq_naive]
  unfold naiveChunkedDotProduct
  rw [Finset.sum_apply]
  simp only [reduceSum_eq_sum]
  exact sum_packChunk_mul r h c

/-! ### CKKS Straight-Line Program Model, Operation Counts, and Multiplicative Depth -/

/-- An elementary CKKS homomorphic instruction in a straight-line program over `k` encrypted
query chunks and `k` plaintext class-hypervector chunks (`main.tex:285, 388, 438–446, 469`):
* `ptMul j`: ciphertext-plaintext multiplication of query chunk `j` with plaintext chunk `j`;
* `add a b`: ciphertext-ciphertext addition of previously computed registers `a` and `b`;
* `rotate s a`: cyclic slot rotation of previously computed register `a` by `s` positions. -/
inductive CkksOp (k : ℕ) : Type
  | ptMul (chunkIdx : Fin k) : CkksOp k
  | add (lhs rhs : ℕ) : CkksOp k
  | rotate (shift : ℕ) (src : ℕ) : CkksOp k
  deriving DecidableEq

/-- A straight-line CKKS SIMD program is a list of elementary homomorphic operations. -/
abbrev CkksProgram (k : ℕ) : Type := List (CkksOp k)

/-- Count of ciphertext-plaintext multiplications in a `CkksProgram`. -/
def ptMulCount {k : ℕ} (prog : CkksProgram k) : ℕ :=
  prog.countP fun op ↦ match op with | .ptMul _ => true | _ => false

/-- Count of ciphertext rotations in a `CkksProgram`. -/
def rotCount {k : ℕ} (prog : CkksProgram k) : ℕ :=
  prog.countP fun op ↦ match op with | .rotate _ _ => true | _ => false

/-- Count of ciphertext additions in a `CkksProgram`. -/
def addCount {k : ℕ} (prog : CkksProgram k) : ℕ :=
  prog.countP fun op ↦ match op with | .add _ _ => true | _ => false

@[simp] theorem ptMulCount_nil {k : ℕ} : ptMulCount ([] : CkksProgram k) = 0 := by rfl
@[simp] theorem rotCount_nil {k : ℕ} : rotCount ([] : CkksProgram k) = 0 := by rfl
@[simp] theorem addCount_nil {k : ℕ} : addCount ([] : CkksProgram k) = 0 := by rfl

theorem ptMulCount_append {k : ℕ} (p₁ p₂ : CkksProgram k) :
    ptMulCount (p₁ ++ p₂) = ptMulCount p₁ + ptMulCount p₂ := by
  exact List.countP_append

theorem rotCount_append {k : ℕ} (p₁ p₂ : CkksProgram k) :
    rotCount (p₁ ++ p₂) = rotCount p₁ + rotCount p₂ := by
  exact List.countP_append

theorem addCount_append {k : ℕ} (p₁ p₂ : CkksProgram k) :
    addCount (p₁ ++ p₂) = addCount p₁ + addCount p₂ := by
  exact List.countP_append

/-- Execute one `CkksOp`, appending the resulting slot vector to the register list. -/
def execCkksOp {r k : ℕ} {A : Type*} [CommSemiring A]
    (qChunks pChunks : Fin k → Fin (2 ^ r) → A)
    (regs : List (Fin (2 ^ r) → A)) (op : CkksOp k) : List (Fin (2 ^ r) → A) :=
  let out : Fin (2 ^ r) → A :=
    match op with
    | .ptMul j => fun i ↦ qChunks j i * pChunks j i
    | .add a b => regs.getD a 0 + regs.getD b 0
    | .rotate s a => cyclicRotate s (regs.getD a 0)
  regs ++ [out]

/-- Execute a `CkksProgram` from initial register state `regs`. -/
def evalCkksFrom {r k : ℕ} {A : Type*} [CommSemiring A]
    (qChunks pChunks : Fin k → Fin (2 ^ r) → A)
    (regs : List (Fin (2 ^ r) → A)) (prog : CkksProgram k) : List (Fin (2 ^ r) → A) :=
  prog.foldl (execCkksOp qChunks pChunks) regs

/-- Final register output of executing `prog` from empty state. -/
def evalCkksLast {r k : ℕ} {A : Type*} [CommSemiring A]
    (qChunks pChunks : Fin k → Fin (2 ^ r) → A) (prog : CkksProgram k) : Fin (2 ^ r) → A :=
  let regs := evalCkksFrom qChunks pChunks [] prog
  regs.getD (regs.length - 1) 0

/-- Multiplicative depth transition for one `CkksOp` (`main.tex:247, 469`):
fresh query chunks have depth `0`, so `ptMul` produces depth `1`; `add` takes `max`; `rotate`
preserves depth. -/
def stepMulDepth {k : ℕ} (depths : List ℕ) (op : CkksOp k) : List ℕ :=
  let d : ℕ :=
    match op with
    | .ptMul _ => 1
    | .add a b => max (depths.getD a 0) (depths.getD b 0)
    | .rotate _ a => depths.getD a 0
  depths ++ [d]

/-- Register multiplicative depths produced by running `prog` from `depths`. -/
def mulDepthsFrom {k : ℕ} (depths : List ℕ) (prog : CkksProgram k) : List ℕ :=
  prog.foldl stepMulDepth depths

/-- Maximum multiplicative depth across all registers of `prog` (`main.tex:247, 469`). -/
def maxMulDepth {k : ℕ} (prog : CkksProgram k) : ℕ :=
  (mulDepthsFrom [] prog).foldl max 0

private theorem evalCkksFrom_append {r k : ℕ} {A : Type*} [CommSemiring A]
    (q p : Fin k → Fin (2 ^ r) → A) (regs : List (Fin (2 ^ r) → A))
    (p₁ p₂ : CkksProgram k) :
    evalCkksFrom q p regs (p₁ ++ p₂) = evalCkksFrom q p (evalCkksFrom q p regs p₁) p₂ :=
  List.foldl_append

private theorem length_evalCkksFrom {r k : ℕ} {A : Type*} [CommSemiring A]
    (q p : Fin k → Fin (2 ^ r) → A) (regs : List (Fin (2 ^ r) → A)) (prog : CkksProgram k) :
    (evalCkksFrom q p regs prog).length = regs.length + prog.length := by
  induction prog generalizing regs with
  | nil => simp [evalCkksFrom]
  | cons op rest ih =>
    simp only [evalCkksFrom, List.foldl_cons] at ih ⊢
    rw [ih]
    simp [execCkksOp]
    omega

private theorem getD_append_left {α : Type*} (l₁ l₂ : List α) (i : ℕ) (d : α)
    (hi : i < l₁.length) :
    (l₁ ++ l₂).getD i d = l₁.getD i d := by
  simp [List.getD, List.getElem?_append_left hi]

private theorem getD_append_singleton_last {α : Type*} (l : List α) (x d : α) :
    (l ++ [x]).getD l.length d = x := by
  simp [List.getD]

private theorem evalCkksFrom_prefix_getD {r k : ℕ} {A : Type*} [CommSemiring A]
    (q p : Fin k → Fin (2 ^ r) → A) (regs : List (Fin (2 ^ r) → A)) (prog : CkksProgram k)
    (i : ℕ) (hi : i < regs.length) :
    (evalCkksFrom q p regs prog).getD i 0 = regs.getD i 0 := by
  induction prog generalizing regs with
  | nil => rfl
  | cons op rest ih =>
    have hi' : i < (execCkksOp q p regs op).length := by
      simp [execCkksOp]
      omega
    change (evalCkksFrom q p (execCkksOp q p regs op) rest).getD i 0 = regs.getD i 0
    rw [ih (execCkksOp q p regs op) hi']
    exact getD_append_left regs _ i 0 hi

/-- Subroutine performing `m` doubling reduce-sum rounds starting from the register at index
`base`, appending `2 * m` instructions (`m` rotations and `m` additions) (Fig. 1,
`main.tex:265`). -/
def reduceSumProgramAux {k : ℕ} (base : ℕ) : ℕ → CkksProgram k
  | 0 => []
  | m + 1 =>
    let cur := base + 2 * m
    reduceSumProgramAux base m ++ [.rotate (2 ^ m) cur, .add cur (cur + 1)]

/-- Logarithmic `r`-round reduce-sum subroutine starting from register `base` (Fig. 1,
`main.tex:265`). -/
def reduceSumProgram {k : ℕ} (base r : ℕ) : CkksProgram k :=
  reduceSumProgramAux base r

theorem length_reduceSumProgramAux {k : ℕ} (base m : ℕ) :
    (reduceSumProgramAux (k := k) base m).length = 2 * m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [reduceSumProgramAux, ih]; omega

theorem ptMulCount_reduceSumProgramAux {k : ℕ} (base m : ℕ) :
    ptMulCount (reduceSumProgramAux (k := k) base m) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [reduceSumProgramAux, ptMulCount_append, ih]
    rfl

theorem rotCount_reduceSumProgramAux {k : ℕ} (base m : ℕ) :
    rotCount (reduceSumProgramAux (k := k) base m) = m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [reduceSumProgramAux, rotCount_append, ih]
    rfl

theorem addCount_reduceSumProgramAux {k : ℕ} (base m : ℕ) :
    addCount (reduceSumProgramAux (k := k) base m) = m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [reduceSumProgramAux, addCount_append, ih]
    rfl

/-- Fig. 1 operation count (`main.tex:265`): `reduceSumProgram base r` uses `0` multiplications,
`r` rotations, and `r` additions. -/
theorem counts_reduceSumProgram {k : ℕ} (base r : ℕ) :
    ptMulCount (reduceSumProgram (k := k) base r) = 0 ∧
      rotCount (reduceSumProgram (k := k) base r) = r ∧
      addCount (reduceSumProgram (k := k) base r) = r := by
  exact ⟨ptMulCount_reduceSumProgramAux base r, rotCount_reduceSumProgramAux base r,
    addCount_reduceSumProgramAux base r⟩

private theorem evalCkksFrom_reduceSumProgramAux {r k : ℕ} {A : Type*} [CommSemiring A]
    (q p : Fin k → Fin (2 ^ r) → A) (regs : List (Fin (2 ^ r) → A)) (hpos : 0 < regs.length) :
    ∀ m : ℕ,
      (evalCkksFrom q p regs (reduceSumProgramAux (regs.length - 1) m)).getD
          (regs.length - 1 + 2 * m) 0 =
        reduceSumAux m (regs.getD (regs.length - 1) 0)
  | 0 => by simp [reduceSumProgramAux, evalCkksFrom, reduceSumAux]
  | m + 1 => by
    set base := regs.length - 1
    set cur := base + 2 * m
    have hlen_m : (evalCkksFrom q p regs (reduceSumProgramAux base m)).length = cur + 1 := by
      rw [length_evalCkksFrom, length_reduceSumProgramAux]
      omega
    have ih := evalCkksFrom_reduceSumProgramAux q p regs hpos m
    rw [reduceSumProgramAux, evalCkksFrom_append]
    set s1 := evalCkksFrom q p regs (reduceSumProgramAux base m)
    have hstep : evalCkksFrom q p s1 [.rotate (2 ^ m) cur, .add cur (cur + 1)] =
        (s1 ++ [cyclicRotate (2 ^ m) (s1.getD cur 0)]) ++
          [(s1 ++ [cyclicRotate (2 ^ m) (s1.getD cur 0)]).getD cur 0 +
           (s1 ++ [cyclicRotate (2 ^ m) (s1.getD cur 0)]).getD (cur + 1) 0] := rfl
    rw [hstep]
    have hidx : base + 2 * (m + 1) = (s1 ++ [cyclicRotate (2 ^ m) (s1.getD cur 0)]).length := by
      simp [s1, hlen_m]; omega
    rw [hidx, getD_append_singleton_last]
    have hcur_lt : cur < s1.length := by omega
    rw [getD_append_left s1 _ cur 0 hcur_lt]
    have hrot_idx : cur + 1 = s1.length := hlen_m.symm
    rw [hrot_idx, getD_append_singleton_last, ih]
    rfl

private def sumChunksProgramAux {k : ℕ} : (m : ℕ) → m ≤ k → CkksProgram k
  | 0, _ => []
  | 1, hm => [.ptMul ⟨0, hm⟩]
  | m + 2, hm =>
    let prev := sumChunksProgramAux (m + 1) (Nat.le_of_succ_le hm)
    prev ++ [.ptMul ⟨m + 1, hm⟩, .add (prev.length - 1) prev.length]

private theorem length_sumChunksProgramAux {k : ℕ} :
    ∀ (m : ℕ) (hm : m ≤ k), 1 ≤ m →
      (sumChunksProgramAux m hm).length = 2 * m - 1
  | 0, _, h1 => by omega
  | 1, _, _ => rfl
  | m + 2, hm, _ => by
    have ih := length_sumChunksProgramAux (m + 1) (Nat.le_of_succ_le hm) (by omega)
    simp [sumChunksProgramAux, ih]
    omega

private theorem counts_sumChunksProgramAux {k : ℕ} :
    ∀ (m : ℕ) (hm : m ≤ k), 1 ≤ m →
      ptMulCount (sumChunksProgramAux m hm) = m ∧
      rotCount (sumChunksProgramAux m hm) = 0 ∧
      addCount (sumChunksProgramAux m hm) = m - 1
  | 0, _, h1 => by omega
  | 1, _, _ => by simp [sumChunksProgramAux, ptMulCount, rotCount, addCount]
  | m + 2, hm, _ => by
    have ⟨hpm, hrt, had⟩ := counts_sumChunksProgramAux (m + 1) (Nat.le_of_succ_le hm) (by omega)
    simp only [sumChunksProgramAux, ptMulCount_append, rotCount_append, addCount_append,
      hpm, hrt, had]
    refine ⟨?_, ?_, ?_⟩
    · simp [ptMulCount]
    · simp [rotCount]
    · simp [addCount]

private theorem evalCkksFrom_sumChunksProgramAux {r k : ℕ} {A : Type*} [CommSemiring A]
    (q p : Fin k → Fin (2 ^ r) → A) :
    ∀ (m : ℕ) (hm : m ≤ k), 1 ≤ m →
      (evalCkksFrom q p [] (sumChunksProgramAux m hm)).getD (2 * m - 2) 0 =
        ∑ j : Fin m, fun i ↦ q ⟨j.val, lt_of_lt_of_le j.isLt hm⟩ i *
          p ⟨j.val, lt_of_lt_of_le j.isLt hm⟩ i
  | 0, _, h1 => by omega
  | 1, hm, _ => by
    simp [sumChunksProgramAux, evalCkksFrom, execCkksOp]
  | m + 2, hm, _ => by
    have hm1 : m + 1 ≤ k := Nat.le_of_succ_le hm
    have ih := evalCkksFrom_sumChunksProgramAux q p (m + 1) hm1 (by omega)
    have hlen_prev : (sumChunksProgramAux (m + 1) hm1).length = 2 * m + 1 := by
      have := length_sumChunksProgramAux (m + 1) hm1 (by omega)
      omega
    rw [sumChunksProgramAux, evalCkksFrom_append]
    set s1 := evalCkksFrom q p [] (sumChunksProgramAux (m + 1) hm1)
    have hs1_len : s1.length = 2 * m + 1 := by
      rw [length_evalCkksFrom, hlen_prev]; simp
    have hstep : evalCkksFrom q p s1
        [.ptMul ⟨m + 1, hm⟩, .add ((sumChunksProgramAux (m + 1) hm1).length - 1)
          (sumChunksProgramAux (m + 1) hm1).length] =
        (s1 ++ [fun i ↦ q ⟨m + 1, hm⟩ i * p ⟨m + 1, hm⟩ i]) ++
          [(s1 ++ [fun i ↦ q ⟨m + 1, hm⟩ i * p ⟨m + 1, hm⟩ i]).getD (2 * m) 0 +
           (s1 ++ [fun i ↦ q ⟨m + 1, hm⟩ i * p ⟨m + 1, hm⟩ i]).getD (2 * m + 1) 0] := by
      simp [evalCkksFrom, execCkksOp, hlen_prev]
    rw [hstep]
    have hidx : 2 * (m + 2) - 2 =
        (s1 ++ [fun i ↦ q ⟨m + 1, hm⟩ i * p ⟨m + 1, hm⟩ i]).length := by
      simp [hs1_len]; omega
    rw [hidx, getD_append_singleton_last]
    have hlt : 2 * m < s1.length := by omega
    rw [getD_append_left s1 _ (2 * m) 0 hlt]
    have hidx2 : 2 * m + 1 = s1.length := hs1_len.symm
    rw [hidx2, getD_append_singleton_last]
    have h2m : 2 * (m + 1) - 2 = 2 * m := by omega
    rw [h2m] at ih
    rw [ih]
    symm
    rw [Fin.sum_univ_castSucc]
    rfl

/-- **HE-HDC optimized CKKS program** for `k ≥ 1` chunks and `2 ^ r` slots (`main.tex:439–445`):
compute all `k` ciphertext-plaintext chunk products, add them into a single ciphertext, and
finish with one `r`-round `reduceSumProgram`. -/
def heHdcChunkedProgram (k r : ℕ) : CkksProgram k :=
  if _hk : 1 ≤ k then
    let sumProg := sumChunksProgramAux k le_rfl
    sumProg ++ reduceSumProgram (sumProg.length - 1) r
  else []

/-- Exact operation counts for `heHdcChunkedProgram` (`main.tex:439–445`): for `k ≥ 1`, it uses
`k` ciphertext-plaintext multiplications, `r` rotations, and `(k - 1) + r` additions. -/
theorem counts_heHdcChunkedProgram {k : ℕ} (hk : 1 ≤ k) (r : ℕ) :
    ptMulCount (heHdcChunkedProgram k r) = k ∧
      rotCount (heHdcChunkedProgram k r) = r ∧
      addCount (heHdcChunkedProgram k r) = (k - 1) + r := by
  simp only [heHdcChunkedProgram, hk, ↓reduceDIte, ptMulCount_append, rotCount_append,
    addCount_append]
  have ⟨hpm, hrt, had⟩ := counts_sumChunksProgramAux k le_rfl hk
  have ⟨hpm', hrt', had'⟩ := counts_reduceSumProgram (k := k)
    ((sumChunksProgramAux k le_rfl).length - 1) r
  omega

/-- Semantic correctness of `heHdcChunkedProgram`: executing the straight-line program computes
`reduceSum (∑ j, qChunks j * pChunks j)`. -/
theorem evalCkksLast_heHdcChunkedProgram {r k : ℕ} (hk : 1 ≤ k) {A : Type*} [CommSemiring A]
    (qChunks pChunks : Fin k → Fin (2 ^ r) → A) :
    evalCkksLast qChunks pChunks (heHdcChunkedProgram k r) =
      reduceSum (∑ j : Fin k, fun i ↦ qChunks j i * pChunks j i) := by
  unfold evalCkksLast
  simp only [heHdcChunkedProgram, hk, ↓reduceDIte]
  set sumProg := sumChunksProgramAux k le_rfl
  have hlen_sum : sumProg.length = 2 * k - 1 := length_sumChunksProgramAux k le_rfl hk
  rw [evalCkksFrom_append]
  set s1 := evalCkksFrom qChunks pChunks [] sumProg
  have hs1_len : s1.length = 2 * k - 1 := by
    rw [length_evalCkksFrom, hlen_sum]; simp
  have hs1_pos : 0 < s1.length := by omega
  have hlen_tot : (evalCkksFrom qChunks pChunks s1
      (reduceSumProgram (sumProg.length - 1) r)).length - 1 =
      s1.length - 1 + 2 * r := by
    rw [length_evalCkksFrom, reduceSumProgram, length_reduceSumProgramAux]
    omega
  rw [hlen_tot, show sumProg.length - 1 = s1.length - 1 by omega]
  unfold reduceSumProgram reduceSum
  rw [evalCkksFrom_reduceSumProgramAux qChunks pChunks s1 hs1_pos r]
  have hbase : s1.getD (s1.length - 1) 0 =
      ∑ j : Fin k, fun i ↦ qChunks j i * pChunks j i := by
    have hidx : s1.length - 1 = 2 * k - 2 := by omega
    rw [hidx]
    exact evalCkksFrom_sumChunksProgramAux qChunks pChunks k le_rfl hk
  rw [hbase]

/-- **End-to-end straight-line program dot-product correctness** (`main.tex:438–446`): executing
`heHdcChunkedProgram` on packed hypervectors computes `⟪h, c⟫` in every slot. -/
theorem evalCkksLast_heHdcChunkedProgram_eq_inner {D : ℕ} (hD : 0 < D) (r : ℕ)
    (h c : Hypervector D) (i : Fin (2 ^ r)) :
    evalCkksLast (packChunk r h) (packChunk r c)
        (heHdcChunkedProgram (numCiphertexts D (2 ^ r)) r) i = inner ℝ h c := by
  have hk : 1 ≤ numCiphertexts D (2 ^ r) := one_le_numCiphertexts hD (by positivity)
  rw [evalCkksLast_heHdcChunkedProgram hk]
  exact heHdcChunkedDotProduct_eq_inner r h c i

private def naiveChunkedProgramAux {k : ℕ} (r : ℕ) : (m : ℕ) → m ≤ k → CkksProgram k
  | 0, _ => []
  | 1, hm =>
    [.ptMul ⟨0, hm⟩] ++ reduceSumProgram 0 r
  | m + 2, hm =>
    let prev := naiveChunkedProgramAux r (m + 1) (Nat.le_of_succ_le hm)
    let curBase := prev.length
    let redProg := reduceSumProgram curBase r
    prev ++ [.ptMul ⟨m + 1, hm⟩] ++ redProg ++ [.add (curBase - 1) (curBase + redProg.length)]

private theorem length_naiveChunkedProgramAux {k : ℕ} (r : ℕ) :
    ∀ (m : ℕ) (hm : m ≤ k), 1 ≤ m →
      (naiveChunkedProgramAux r m hm).length = m * (2 * r + 2) - 1
  | 0, _, h1 => by omega
  | 1, _, _ => by
    simp [naiveChunkedProgramAux, reduceSumProgram, length_reduceSumProgramAux]
  | m + 2, hm, _ => by
    have ih := length_naiveChunkedProgramAux r (m + 1) (Nat.le_of_succ_le hm) (by omega)
    simp only [naiveChunkedProgramAux, List.length_append, List.length_singleton,
      reduceSumProgram, length_reduceSumProgramAux, ih]
    have hge : 1 ≤ (m + 1) * (2 * r + 2) := Nat.mul_pos (by omega) (by omega)
    have hmul : (m + 2) * (2 * r + 2) = (m + 1) * (2 * r + 2) + (2 * r + 2) := by ring
    omega

private theorem counts_naiveChunkedProgramAux {k : ℕ} (r : ℕ) :
    ∀ (m : ℕ) (hm : m ≤ k), 1 ≤ m →
      ptMulCount (naiveChunkedProgramAux r m hm) = m ∧
      rotCount (naiveChunkedProgramAux r m hm) = m * r ∧
      addCount (naiveChunkedProgramAux r m hm) = m * r + (m - 1)
  | 0, _, h1 => by omega
  | 1, _, _ => by
    have ⟨hpm, hrt, had⟩ := counts_reduceSumProgram (k := k) 0 r
    refine ⟨?_, ?_, ?_⟩
    · rw [naiveChunkedProgramAux, ptMulCount_append, hpm]; rfl
    · rw [naiveChunkedProgramAux, rotCount_append, hrt]; simp [rotCount]
    · rw [naiveChunkedProgramAux, addCount_append, had]; simp [addCount]
  | m + 2, hm, _ => by
    have ⟨hpm, hrt, had⟩ := counts_naiveChunkedProgramAux r (m + 1) (Nat.le_of_succ_le hm)
      (by omega)
    have ⟨hpm', hrt', had'⟩ := counts_reduceSumProgram (k := k)
      (naiveChunkedProgramAux r (m + 1) (Nat.le_of_succ_le hm)).length r
    simp only [naiveChunkedProgramAux, ptMulCount_append, rotCount_append, addCount_append,
      hpm, hrt, had, hpm', hrt', had']
    refine ⟨?_, ?_, ?_⟩
    · simp [ptMulCount]
    · simp [rotCount]; ring
    · simp [addCount]; ring

private theorem evalCkksFrom_naiveChunkedProgramAux {r k : ℕ} {A : Type*} [CommSemiring A]
    (q p : Fin k → Fin (2 ^ r) → A) :
    ∀ (m : ℕ) (hm : m ≤ k), 1 ≤ m →
      (evalCkksFrom q p [] (naiveChunkedProgramAux r m hm)).getD
          ((naiveChunkedProgramAux r m hm).length - 1) 0 =
        ∑ j : Fin m, reduceSum (fun i ↦ q ⟨j.val, lt_of_lt_of_le j.isLt hm⟩ i *
          p ⟨j.val, lt_of_lt_of_le j.isLt hm⟩ i)
  | 0, _, h1 => by omega
  | 1, hm, _ => by
    rw [naiveChunkedProgramAux, evalCkksFrom_append]
    set s0 := evalCkksFrom q p [] ([CkksOp.ptMul ⟨0, hm⟩] : CkksProgram k)
    have hs0_len : s0.length = 1 := rfl
    have hlen : (([CkksOp.ptMul ⟨0, hm⟩] : CkksProgram k) ++ reduceSumProgram (k := k) 0 r).length -
        1 = s0.length - 1 + 2 * r := by
      simp [reduceSumProgram, length_reduceSumProgramAux, hs0_len]
    rw [hlen]
    have h0 : (0 : ℕ) = s0.length - 1 := by simp [hs0_len]
    rw [h0]
    unfold reduceSumProgram reduceSum
    rw [evalCkksFrom_reduceSumProgramAux q p s0 (by omega) r]
    simp [s0, evalCkksFrom, execCkksOp]
  | m + 2, hm, _ => by
    have hm1 : m + 1 ≤ k := Nat.le_of_succ_le hm
    have ih := evalCkksFrom_naiveChunkedProgramAux q p (m + 1) hm1 (by omega)
    set prev := naiveChunkedProgramAux r (m + 1) hm1
    have hprev_pos : 0 < prev.length := by
      have hlen := length_naiveChunkedProgramAux r (m + 1) hm1 (by omega)
      have h2 : 2 ≤ (m + 1) * (2 * r + 2) := by
        calc 2 = 1 * 2 := by ring
          _ ≤ (m + 1) * (2 * r + 2) := Nat.mul_le_mul (by omega) (by omega)
      rw [show prev.length = (m + 1) * (2 * r + 2) - 1 from hlen]
      omega
    set curBase := prev.length
    set redProg := reduceSumProgram (k := k) curBase r
    have hred_len : redProg.length = 2 * r := length_reduceSumProgramAux curBase r
    rw [naiveChunkedProgramAux]
    simp only [evalCkksFrom_append]
    set sPrev := evalCkksFrom q p [] prev
    have hsPrev_len : sPrev.length = curBase := by
      rw [length_evalCkksFrom]; simp [curBase]
    set sMul := evalCkksFrom q p sPrev ([CkksOp.ptMul ⟨m + 1, hm⟩] : CkksProgram k)
    have hsMul_len : sMul.length = curBase + 1 := by
      rw [length_evalCkksFrom, hsPrev_len]; simp
    have hsMul_last : sMul.getD curBase 0 =
        fun i ↦ q ⟨m + 1, hm⟩ i * p ⟨m + 1, hm⟩ i := by
      change (sPrev ++ [fun i ↦ q ⟨m + 1, hm⟩ i * p ⟨m + 1, hm⟩ i]).getD curBase 0 = _
      rw [← hsPrev_len, getD_append_singleton_last]
    set sRed := evalCkksFrom q p sMul redProg
    have hsRed_len : sRed.length = curBase + 1 + 2 * r := by
      rw [length_evalCkksFrom, hsMul_len, hred_len]
    have htot_len : (prev ++ [CkksOp.ptMul ⟨m + 1, hm⟩] ++ redProg ++
        [CkksOp.add (curBase - 1) (curBase + redProg.length)]).length - 1 = sRed.length := by
      simp only [List.length_append, List.length_singleton, hred_len, hsRed_len]
      change curBase + 1 + 2 * r + 1 - 1 = curBase + 1 + 2 * r
      omega
    rw [htot_len]
    have hadd_step : evalCkksFrom q p sRed [CkksOp.add (curBase - 1) (curBase + redProg.length)] =
        sRed ++ [sRed.getD (curBase - 1) 0 + sRed.getD (curBase + redProg.length) 0] := rfl
    rw [hadd_step, getD_append_singleton_last]
    have hleft : sRed.getD (curBase - 1) 0 = sPrev.getD (curBase - 1) 0 := by
      have h1 : curBase - 1 < sMul.length := by omega
      have h2 : curBase - 1 < sPrev.length := by omega
      rw [evalCkksFrom_prefix_getD q p sMul redProg (curBase - 1) h1]
      exact evalCkksFrom_prefix_getD q p sPrev ([CkksOp.ptMul ⟨m + 1, hm⟩] : CkksProgram k)
        (curBase - 1) h2
    have hright : sRed.getD (curBase + redProg.length) 0 =
        reduceSum (fun i ↦ q ⟨m + 1, hm⟩ i * p ⟨m + 1, hm⟩ i) := by
      have hbase_eq : curBase = sMul.length - 1 := by omega
      have hidx_eq : curBase + redProg.length = sMul.length - 1 + 2 * r := by omega
      rw [hidx_eq]
      dsimp only [sRed, redProg, reduceSumProgram]
      rw [hbase_eq]
      unfold reduceSum
      rw [evalCkksFrom_reduceSumProgramAux q p sMul (by omega) r, ← hbase_eq, hsMul_last]
    rw [hleft, hright, ih]
    symm
    rw [Fin.sum_univ_castSucc]
    rfl

/-- **Naive multi-ciphertext CKKS program** (`main.tex:445`): apply `reduceSumProgram` to each
of the `k` chunk products separately and then add the `k` reduced ciphertexts. -/
def naiveChunkedProgram (k r : ℕ) : CkksProgram k :=
  if _hk : 1 ≤ k then naiveChunkedProgramAux r k le_rfl else []

/-- Exact operation counts for `naiveChunkedProgram` (`main.tex:445`): `k` multiplications,
`k * r` rotations, and `k * r + (k - 1)` additions. -/
theorem counts_naiveChunkedProgram {k : ℕ} (hk : 1 ≤ k) (r : ℕ) :
    ptMulCount (naiveChunkedProgram k r) = k ∧
      rotCount (naiveChunkedProgram k r) = k * r ∧
      addCount (naiveChunkedProgram k r) = k * r + (k - 1) := by
  simp only [naiveChunkedProgram, hk, ↓reduceDIte]
  exact counts_naiveChunkedProgramAux r k le_rfl hk

/-- Semantic equivalence of the naive and HE-HDC straight-line CKKS programs (`main.tex:445`). -/
theorem evalCkksLast_naiveChunkedProgram_eq_heHdc {r k : ℕ} (hk : 1 ≤ k) {A : Type*}
    [CommSemiring A] (qChunks pChunks : Fin k → Fin (2 ^ r) → A) :
    evalCkksLast qChunks pChunks (naiveChunkedProgram k r) =
      evalCkksLast qChunks pChunks (heHdcChunkedProgram k r) := by
  rw [evalCkksLast_heHdcChunkedProgram hk, reduceSum_sum]
  unfold evalCkksLast
  simp only [naiveChunkedProgram, hk, ↓reduceDIte]
  have hlen : (evalCkksFrom qChunks pChunks [] (naiveChunkedProgramAux r k le_rfl)).length =
      (naiveChunkedProgramAux r k le_rfl).length := by
    rw [length_evalCkksFrom]; simp
  rw [hlen]
  exact evalCkksFrom_naiveChunkedProgramAux qChunks pChunks k le_rfl hk

/-- **Case 2 rotation and addition savings theorem** (`main.tex:445`): when `k ≥ 2` ciphertexts
and `r ≥ 1` (`S = 2 ^ r ≥ 2` slots), HE-HDC's sum-before-reduce-sum program saves exactly
`(k - 1) * r` rotations and `(k - 1) * r` additions compared to reducing each ciphertext before
adding, while performing the same `k` multiplications. -/
theorem case2_rotation_and_addition_savings {k r : ℕ} (hk : 2 ≤ k) (hr : 1 ≤ r) :
    rotCount (heHdcChunkedProgram k r) < rotCount (naiveChunkedProgram k r) ∧
      rotCount (naiveChunkedProgram k r) - rotCount (heHdcChunkedProgram k r) = (k - 1) * r ∧
      addCount (naiveChunkedProgram k r) - addCount (heHdcChunkedProgram k r) = (k - 1) * r ∧
      ptMulCount (heHdcChunkedProgram k r) = ptMulCount (naiveChunkedProgram k r) := by
  have hk1 : 1 ≤ k := by omega
  have ⟨hpmH, hrtH, hadH⟩ := counts_heHdcChunkedProgram hk1 r
  have ⟨hpmN, hrtN, hadN⟩ := counts_naiveChunkedProgram hk1 r
  rw [hpmH, hrtH, hadH, hpmN, hrtN, hadN]
  have hmul : (k - 1) * r + r = k * r := by
    conv_rhs => rw [← Nat.sub_add_cancel hk1, Nat.add_mul, one_mul]
  have hpos : 0 < (k - 1) * r := Nat.mul_pos (by omega) (by omega)
  refine ⟨by omega, by omega, by omega, rfl⟩

private theorem all_le_one_stepMulDepth {k : ℕ} {depths : List ℕ}
    (hall : ∀ d ∈ depths, d ≤ 1) (op : CkksOp k) :
    ∀ d ∈ stepMulDepth depths op, d ≤ 1 := by
  intro d hd
  simp only [stepMulDepth, List.mem_append, List.mem_singleton] at hd
  rcases hd with hmem | rfl
  · exact hall d hmem
  · cases op with
    | ptMul _ => exact le_rfl
    | add a b =>
      have ha : depths.getD a 0 ≤ 1 := by
        simp only [List.getD]
        cases h : depths[a]? with
        | none => simp
        | some v => exact hall v (List.mem_of_getElem? h)
      have hb : depths.getD b 0 ≤ 1 := by
        simp only [List.getD]
        cases h : depths[b]? with
        | none => simp
        | some v => exact hall v (List.mem_of_getElem? h)
      exact max_le ha hb
    | rotate _ a =>
      simp only [List.getD]
      cases h : depths[a]? with
      | none => simp
      | some v => exact hall v (List.mem_of_getElem? h)

private theorem all_le_one_mulDepthsFrom {k : ℕ} (depths : List ℕ) (prog : CkksProgram k)
    (hall : ∀ d ∈ depths, d ≤ 1) :
    ∀ d ∈ mulDepthsFrom depths prog, d ≤ 1 := by
  induction prog generalizing depths with
  | nil => exact hall
  | cons op rest ih =>
    exact ih (stepMulDepth depths op) (all_le_one_stepMulDepth hall op)

private theorem foldl_max_le {l : List ℕ} {init B : ℕ} (hinit : init ≤ B)
    (hl : ∀ x ∈ l, x ≤ B) :
    l.foldl max init ≤ B := by
  induction l generalizing init with
  | nil => exact hinit
  | cons x xs ih =>
    exact ih (max_le hinit (hl x (by simp))) fun y hy ↦ hl y (by simp [hy])

private theorem le_foldl_max_of_mem {l : List ℕ} {init x : ℕ} (hx : x ∈ l) :
    x ≤ l.foldl max init := by
  induction l generalizing init with
  | nil => cases hx
  | cons y ys ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | hmem
    · have hbase : x ≤ max init x := le_max_right init x
      have hmono : ∀ (zs : List ℕ) (a : ℕ), a ≤ zs.foldl max a := by
        intro zs
        induction zs with
        | nil => intro a; exact le_rfl
        | cons z zs' ihz =>
          intro a
          exact le_trans (le_max_left a z) (ihz (max a z))
      exact le_trans hbase (hmono ys (max init x))
    · exact ih hmem

private theorem one_mem_mulDepthsFrom_cons_ptMul {k : ℕ} (j : Fin k) (rest : CkksProgram k) :
    1 ∈ mulDepthsFrom [] (.ptMul j :: rest) := by
  have hmono : ∀ (prog : CkksProgram k) (ds : List ℕ), 1 ∈ ds → 1 ∈ mulDepthsFrom ds prog := by
    intro prog
    induction prog with
    | nil => intro ds h; exact h
    | cons op tail ih =>
      intro ds h
      exact ih (stepMulDepth ds op) (by simp [stepMulDepth, h])
  exact hmono rest [1] (by simp)

private theorem sumChunksProgramAux_starts_with_ptMul {k : ℕ} :
    ∀ (m : ℕ) (hm : m ≤ k) (h1 : 1 ≤ m),
      ∃ rest, sumChunksProgramAux m hm = .ptMul ⟨0, Nat.lt_of_lt_of_le h1 hm⟩ :: rest
  | 0, _, h1 => by omega
  | 1, hm, _ => ⟨[], rfl⟩
  | m + 2, hm, _ => by
    obtain ⟨rest, hrest⟩ := sumChunksProgramAux_starts_with_ptMul (m + 1) (Nat.le_of_succ_le hm)
      (by omega)
    refine ⟨rest ++ [.ptMul ⟨m + 1, hm⟩,
      .add ((sumChunksProgramAux (m + 1) (Nat.le_of_succ_le hm)).length - 1)
        (sumChunksProgramAux (m + 1) (Nat.le_of_succ_le hm)).length], ?_⟩
    simp [sumChunksProgramAux, hrest]

/-- **Multiplicative depth 1** (Section IV.C, `main.tex:469`): for any `k ≥ 1` chunks and any
slot exponent `r`, `heHdcChunkedProgram k r` has maximum multiplicative depth exactly `1`. -/
theorem maxMulDepth_heHdcChunkedProgram {k : ℕ} (hk : 1 ≤ k) (r : ℕ) :
    maxMulDepth (heHdcChunkedProgram k r) = 1 := by
  unfold maxMulDepth
  have hle : (mulDepthsFrom [] (heHdcChunkedProgram k r)).foldl max 0 ≤ 1 :=
    foldl_max_le (Nat.zero_le 1) (all_le_one_mulDepthsFrom [] _ fun _ h ↦ by cases h)
  have hge : 1 ≤ (mulDepthsFrom [] (heHdcChunkedProgram k r)).foldl max 0 := by
    simp only [heHdcChunkedProgram, hk, ↓reduceDIte]
    obtain ⟨rest, hrest⟩ := sumChunksProgramAux_starts_with_ptMul k le_rfl hk
    rw [hrest, List.cons_append]
    exact le_foldl_max_of_mem (one_mem_mulDepthsFrom_cons_ptMul ⟨0, by omega⟩ _)
  exact le_antisymm hle hge

end Papers.arxiv_2310_06840

end
