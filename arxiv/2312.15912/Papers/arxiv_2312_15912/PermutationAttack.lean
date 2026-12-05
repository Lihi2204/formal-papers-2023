module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kirill Yackushenoks, Fedor Ivanov,
   "Cryptoanalysis McEliece-type cryptosystem based on correction of errors and erasures",
   arXiv:2312.15912, https://arxiv.org/abs/2312.15912. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Nat.Choose.Basic
public import Papers.arxiv_2312_15912.SyndromeAttack

import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cryptanalysis when `M = P` is a permutation matrix (Section 3, Attack 2)

This module formalizes the second cryptanalysis in Section 3 (`main.tex:214-320`) of Yackushenoks
and Ivanov (`arXiv:2312.15912`), where the masking matrix `M` is chosen as a permutation matrix
`P`:

1. **Subcode cardinality and kernel vectors** (`main.tex:214-232`):
   splitting `E_pub = E₁ + E₂` with `E₁ = W D (U G + P₁) P` and `E₂ = P₂ P = P*`, proving that the
   codeword summand forms a subcode of `C_pub` of dimension at most `r(D)` (at most `|F|^{r(D)}`
   codewords, `2^{r(D)}` over `ZMod 2`), proving the collision equations, and characterizing
   kernel vectors `e W D = 0` (`e E_pub = e P*`, `wt(e E_pub) = wt(e)`).
2. **Algorithm 1 (`alg:cap`) to restore `P*`** (`main.tex:233-261`):
   formalizing the candidate-set intersection algorithm, proving its soundness invariant and
   exact recovery of `P* = P₂ P` from separating kernel samples, proving automatic rejection of
   every vector with nonzero codeword term `e W D U G ≠ 0`, and proving the loop-count identity
   `2 n · 2^{r(D)} = 2^{r(D) + 1 + log₂ n}`.
3. **Splitting `A₁`, `A₂`, exact rank `rank(A₁) = r(D)`, and quasi-systematic ISD reduction**
   (`main.tex:262-319`):
   proving `A₁ = W D P₁ Hᵀ`, `A₂ = P₂ Hᵀ`, `rank(A₁) = r(D)`, existence of the invertible
   quasi-systematic reduction `Q = [Q₁ | Q₂]` with `A₁ Q₂ = 0`, exact equivalence
   `e(A₁ + A₂) = s ↔ e A_x + e A_y = s₁ ∧ e A_0 = s₂`, uniqueness of weight-`≤ t` solutions
   passing the `s₁` check, and erasure-error separation on coordinates outside `π₂⁻¹(E)`.
4. **MMT probability ratio and independent repetition bound** (`main.tex:313-318`).

## Main definitions

* `Papers.arxiv_2312_15912.KTKSystem.permStar`, `pubErr₁`, `pubErr₂`: the permutation `P* = P₂ P`
  and the decomposition `E_pub = E₁ + E₂`.
* `Papers.arxiv_2312_15912.KTKSystem.attackMat₁`, `attackMat₂`: `A₁ = E₁ H_pubᵀ` and
  `A₂ = E₂ H_pubᵀ`.
* `Papers.arxiv_2312_15912.alg1Init`, `alg1Step`, `alg1Run`: Algorithm 1 (`main.tex:234-259`).
* `Papers.arxiv_2312_15912.mmtSuccessProb`: single-iteration MMT ISD success probability.

## Main results

* `Papers.arxiv_2312_15912.KTKSystem.card_codewordSummandSubcode_le` and
  `card_codewordSummandSubcode_le_two_pow`: `≤ |F|^{r(D)}` (`≤ 2^{r(D)}` over `ZMod 2`).
* `Papers.arxiv_2312_15912.KTKSystem.vecMul_pubErr_of_vecMul_WD_eq_zero`:
  `e W D = 0 → e E_pub = e P*` and `wt(e E_pub) = wt(e)`.
* `Papers.arxiv_2312_15912.KTKSystem.alg1Run_recovers_perm`: exact recovery of `P*`.
* `Papers.arxiv_2312_15912.KTKSystem.rank_attackMat₁_eq`: `rank(A₁) = r(D)`.
* `Papers.arxiv_2312_15912.KTKSystem.exists_quasiSystematic_reduction`: existence of the
  quasi-systematic reduction `Q = [Q₁ | Q₂]` with `A₁ Q₂ = 0` and dimension `k + r(D)` for `A₀`.
* `Papers.arxiv_2312_15912.KTKSystem.quasiSystematic_syndrome_iff`,
  `quasiSystematic_unique_of_weight_le`, and `quasiSystematic_erasure_error_separation`.
* `Papers.arxiv_2312_15912.mmtSuccessProb_ratio`: the MMT probability ratio identity
  (`main.tex:315`).
-/

public section

noncomputable section

open Matrix TauCeti

namespace Papers.arxiv_2312_15912

section LinearAlgebraHelpers

variable {F ι ρ : Type*} [Field F] [Fintype ρ]

/-- The rank of a matrix is at most the number of its columns. -/
private theorem rank_le_card_cols (A : Matrix ι ρ F) :
    A.rank ≤ Fintype.card ρ := by
  have h := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  rw [Module.finrank_fintype_fun_eq_card] at h
  have hr : Module.finrank F (LinearMap.range A.mulVecLin) = A.rank := rfl
  omega

variable [Fintype ι]

/-- The rank of a matrix equals the finrank of the range of `vecMulLinear`. -/
private theorem rank_eq_finrank_range_vecMulLinear (A : Matrix ι ρ F) :
    A.rank = Module.finrank F (LinearMap.range A.vecMulLinear) := by
  rw [← Matrix.finrank_generatedBy, Matrix.generatedBy_def]

/-- Left multiplication by an invertible square matrix preserves matrix rank. -/
private theorem rank_mul_of_isUnit_left [DecidableEq ι] {W : Matrix ι ι F} (hW : IsUnit W)
    (B : Matrix ι ρ F) :
    (W * B).rank = B.rank := by
  rw [rank_eq_finrank_range_vecMulLinear, rank_eq_finrank_range_vecMulLinear]
  have hrange : LinearMap.range (W * B).vecMulLinear = LinearMap.range B.vecMulLinear := by
    ext y
    simp only [LinearMap.mem_range, Matrix.vecMulLinear_apply]
    constructor
    · rintro ⟨v, rfl⟩
      exact ⟨v ᵥ* W, Matrix.vecMul_vecMul v W B⟩
    · rintro ⟨v, rfl⟩
      have hinv : W⁻¹ * W = 1 :=
        Matrix.nonsing_inv_mul W ((Matrix.isUnit_iff_isUnit_det W).mp hW)
      refine ⟨v ᵥ* W⁻¹, ?_⟩
      rw [← Matrix.vecMul_vecMul, Matrix.vecMul_vecMul v W⁻¹ W, hinv, Matrix.vecMul_one]
  rw [hrange]

/-- The cardinality of a submodule of a finite-dimensional space over a finite field `F` is
`|F|^{finrank S}`. -/
private theorem natCard_submodule_eq_pow_finrank [Fintype F] {V : Type*}
    [AddCommGroup V] [Module F V] [Module.Finite F V] (S : Submodule F V) :
    Nat.card S = Fintype.card F ^ Module.finrank F S := by
  let b := Module.finBasis F S
  rw [Nat.card_congr b.equivFun.toEquiv, Nat.card_fun, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Support finset of a vector over a field (`supp(b)` in `main.tex:244`). -/
def vecSupport [DecidableEq F] (v : ι → F) : Finset ι :=
  Finset.univ.filter fun i ↦ v i ≠ 0

/-- Membership in `vecSupport v` is exact nonzeroness. -/
@[simp]
theorem mem_vecSupport_iff [DecidableEq F] {v : ι → F} {i : ι} :
    i ∈ vecSupport v ↔ v i ≠ 0 := by
  simp only [vecSupport, Finset.mem_filter, Finset.mem_univ, true_and]

/-- The cardinality of `vecSupport v` is `hammingNorm v`. -/
theorem card_vecSupport [DecidableEq F] (v : ι → F) :
    (vecSupport v).card = hammingNorm v := by rfl

end LinearAlgebraHelpers

section Algorithm1

variable {F ι : Type*} [Field F] [DecidableEq F] [DecidableEq ι]

/-- Initial candidate table `[z]^n` for Algorithm 1 (`main.tex:239`), where `none` represents the
uninitialized sentinel `z`. -/
def alg1Init : ι → Option (Finset ι) :=
  fun _ ↦ none

/-- Per-coordinate candidate-set refinement in Algorithm 1 (`main.tex:249-253`):
assign `l` on the first hit (`none`), and intersect with `l` whenever more than one candidate
remains (`1 < s.card`). -/
def alg1UpdateCoord (cur : Option (Finset ι)) (l : Finset ι) : Option (Finset ι) :=
  match cur with
  | none => some l
  | some s => if 1 < s.card then some (s ∩ l) else some s

/-- Helper: `alg1UpdateCoord` preserves membership of a target image `y` whenever `y ∈ l`. -/
private theorem alg1UpdateCoord_mem {cur : Option (Finset ι)} {l : Finset ι} {y : ι}
    (hcur : ∀ s, cur = some s → y ∈ s) (hyl : y ∈ l) :
    ∀ s', alg1UpdateCoord cur l = some s' → y ∈ s' := by
  cases cur with
  | none =>
    intro s' hs'
    simp only [alg1UpdateCoord, Option.some.injEq] at hs'
    exact hs' ▸ hyl
  | some s =>
    intro s' hs'
    have hys : y ∈ s := hcur s rfl
    simp only [alg1UpdateCoord] at hs'
    split_ifs at hs'
    · simp only [Option.some.injEq] at hs'
      exact hs' ▸ Finset.mem_inter.mpr ⟨hys, hyl⟩
    · simp only [Option.some.injEq] at hs'
      exact hs' ▸ hys

/-- Helper: `alg1UpdateCoord` produces a `some` set contained in `l` (or already a singleton
containing `y`). -/
private theorem alg1UpdateCoord_eliminates {cur : Option (Finset ι)} {l : Finset ι} {y k : ι}
    (hcur : ∀ s, cur = some s → y ∈ s) (hyl : y ∈ l) (hkl : k ∉ l) (hky : k ≠ y) :
    ∃ s', alg1UpdateCoord cur l = some s' ∧ k ∉ s' := by
  cases cur with
  | none =>
    exact ⟨l, rfl, hkl⟩
  | some s =>
    have hys : y ∈ s := hcur s rfl
    simp only [alg1UpdateCoord]
    split_ifs with hcard
    · refine ⟨s ∩ l, rfl, ?_⟩
      intro hk
      exact hkl (Finset.mem_inter.mp hk).2
    · refine ⟨s, rfl, ?_⟩
      intro hks
      have hsub : ({y, k} : Finset ι) ⊆ s := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact hys
        · exact hks
      have h2 : 2 ≤ s.card := by
        calc 2 = ({y, k} : Finset ι).card := (Finset.card_pair hky.symm).symm
          _ ≤ s.card := Finset.card_le_card hsub
      omega

variable [Fintype ι]

/-- One iteration of Algorithm 1's loop (`main.tex:242-256`) on a sample vector `e`:
if `wt(e E_pub) = t`, refine `table j` with `supp(e E_pub)` for every `j` with `e j ≠ 0`. -/
def alg1Step (E_pub : Matrix ι ι F) (t : ℕ) (table : ι → Option (Finset ι)) (e : ι → F) :
    ι → Option (Finset ι) :=
  let b := e ᵥ* E_pub
  if hammingNorm b = t then
    let l := vecSupport b
    fun j ↦ if e j ≠ 0 then alg1UpdateCoord (table j) l else table j
  else
    table

/-- Execute Algorithm 1 (`main.tex:234-259`) over a list of sample vectors `samples`. -/
def alg1Run (E_pub : Matrix ι ι F) (t : ℕ) (samples : List (ι → F)) : ι → Option (Finset ι) :=
  samples.foldl (alg1Step E_pub t) alg1Init

/-- Exact loop-iteration count identity from `main.tex:261`:
`2 n · 2^r = 2^{r + 1 + log₂ n}` for every real `n > 0` and `r : ℝ`. -/
theorem alg1_while_iterations_identity {n : ℝ} (hn : 0 < n) (r : ℝ) :
    2 * n * (2 : ℝ) ^ r = (2 : ℝ) ^ (r + 1 + Real.logb 2 n) := by
  have h2pos : (0 : ℝ) < 2 := by norm_num
  have h2ne1 : (2 : ℝ) ≠ 1 := by norm_num
  rw [Real.rpow_add h2pos, Real.rpow_add h2pos, Real.rpow_one,
    Real.rpow_logb h2pos h2ne1 hn]
  ring

end Algorithm1

namespace KTKSystem

variable {F ι κ : Type*} [Field F] [DecidableEq F] [Fintype ι] [DecidableEq ι] [Fintype κ]
variable (sys : KTKSystem F ι κ)

/-- The composite permutation `π* = π * π₂` whose permutation matrix is `P* = P₂ * P`
(`main.tex:229`). -/
def permStar (π : Equiv.Perm ι) : Equiv.Perm ι :=
  π * sys.π₂

/-- First summand `E₁ = W D (U G + P₁) P` in the decomposition of `E_pub` (`main.tex:264`). -/
def pubErr₁ (π : Equiv.Perm ι) : Matrix ι ι F :=
  sys.W * sys.diagMat * (sys.U * sys.G + sys.permMat₁) * π.toPEquiv.toMatrix

/-- Second summand `E₂ = P₂ P = P*` in the decomposition of `E_pub` (`main.tex:265`). -/
def pubErr₂ (π : Equiv.Perm ι) : Matrix ι ι F :=
  sys.permMat₂ * π.toPEquiv.toMatrix

/-- The codeword subcode `{e W D U G P | e}` inside `C_pub` (`main.tex:218`). -/
def codewordSummandSubcode (π : Equiv.Perm ι) : LinearCode F ι :=
  (sys.W * sys.diagMat * sys.U * sys.G * π.toPEquiv.toMatrix).generatedBy

/-- First attack syndrome matrix `A₁ = E₁ H_pubᵀ` (`main.tex:276`). -/
def attackMat₁ {ρ : Type*} (H : Matrix ρ ι F) (π : Equiv.Perm ι) : Matrix ι ρ F :=
  sys.pubErr₁ π * (sys.pubParityCheck H)ᵀ

/-- Second attack syndrome matrix `A₂ = E₂ H_pubᵀ` (`main.tex:277`). -/
def attackMat₂ {ρ : Type*} (H : Matrix ρ ι F) (π : Equiv.Perm ι) : Matrix ι ρ F :=
  sys.pubErr₂ π * (sys.pubParityCheck H)ᵀ

/-- `E₂` equals `P₂ * P` (`main.tex:265`). -/
theorem pubErr₂_eq (π : Equiv.Perm ι) :
    sys.pubErr₂ π = sys.permMat₂ * π.toPEquiv.toMatrix := by rfl

/-- `E₂ = P₂ P` equals the permutation matrix of `sys.permStar π`
(`main.tex:229`, `main.tex:265`). -/
theorem pubErr₂_eq_permStar (π : Equiv.Perm ι) :
    sys.pubErr₂ π = (sys.permStar π).toPEquiv.toMatrix := by
  rw [pubErr₂, permStar, sys.permMat₂_eq, permMatrix_mul_permMatrix]

/-- When `M = P`, `E_pub` splits as `E_pub = E₁ + E₂` (`main.tex:263-265`). -/
theorem pubErr_eq_pubErr₁_add_pubErr₂ {π : Equiv.Perm ι} (hM : sys.M = π.toPEquiv.toMatrix) :
    sys.pubErr = sys.pubErr₁ π + sys.pubErr₂ π := by
  rw [sys.pubErr_eq, sys.errorErasureMat_eq, hM, pubErr₁, pubErr₂]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
  abel

/-- Recovering `E₁` from `E_pub` and `E₂ = P*` (`main.tex:262-265`). -/
theorem pubErr₁_eq_pubErr_sub_pubErr₂ {π : Equiv.Perm ι} (hM : sys.M = π.toPEquiv.toMatrix) :
    sys.pubErr₁ π = sys.pubErr - sys.pubErr₂ π := by
  rw [sys.pubErr_eq_pubErr₁_add_pubErr₂ hM, add_sub_cancel_right]

/-- The codeword summand `{e W D U G P}` is a subcode of `C_pub` (`main.tex:218`). -/
theorem codewordSummandSubcode_le_pubCode {π : Equiv.Perm ι}
    (hM : sys.M = π.toPEquiv.toMatrix) :
    sys.codewordSummandSubcode π ≤ sys.pubCode := by
  intro x hx
  rw [codewordSummandSubcode, Matrix.mem_generatedBy_iff] at hx
  obtain ⟨e, rfl⟩ := hx
  rw [sys.mem_pubCode_iff]
  refine ⟨e ᵥ* (sys.W * sys.diagMat * sys.U), ?_⟩
  rw [sys.pubGen_eq, hM, Matrix.vecMul_vecMul]
  simp only [Matrix.mul_assoc]

/-- The codeword summand subcode has dimension at most `r(D)` (`main.tex:218`). -/
theorem finrank_codewordSummandSubcode_le (π : Equiv.Perm ι) :
    Module.finrank F (sys.codewordSummandSubcode π) ≤ sys.erasureRank := by
  rw [codewordSummandSubcode, Matrix.finrank_generatedBy, sys.erasureRank_eq_card,
    ← rank_erasureDiag (F := F), ← sys.diagMat_eq_erasureDiag]
  calc (sys.W * sys.diagMat * sys.U * sys.G * π.toPEquiv.toMatrix).rank
      ≤ (sys.W * sys.diagMat * sys.U * sys.G).rank := Matrix.rank_mul_le_left _ _
    _ ≤ (sys.W * sys.diagMat * sys.U).rank := Matrix.rank_mul_le_left _ _
    _ ≤ (sys.W * sys.diagMat).rank := Matrix.rank_mul_le_left _ _
    _ ≤ sys.diagMat.rank := Matrix.rank_mul_le_right _ _

/-- Over a finite field `F`, the codeword summand subcode has at most `|F|^{r(D)}` codewords
(`main.tex:218`). -/
theorem card_codewordSummandSubcode_le [Fintype F] (π : Equiv.Perm ι) :
    Nat.card (sys.codewordSummandSubcode π) ≤ Fintype.card F ^ sys.erasureRank := by
  rw [natCard_submodule_eq_pow_finrank]
  exact Nat.pow_le_pow_right Fintype.card_pos (sys.finrank_codewordSummandSubcode_le π)

/-- Binary specialization (`main.tex:218`): over `ZMod 2`, the codeword summand subcode has at
most `2^{r(D)}` codewords. -/
theorem card_codewordSummandSubcode_le_two_pow
    (sys2 : KTKSystem (ZMod 2) ι κ) (π : Equiv.Perm ι) :
    Nat.card (sys2.codewordSummandSubcode π) ≤ 2 ^ sys2.erasureRank := by
  simpa only [ZMod.card] using sys2.card_codewordSummandSubcode_le π

/-- The entire first summand `E₁ = W D (U G + P₁) P` generates a subspace of dimension at most
`r(D)` (`main.tex:218`). -/
theorem finrank_pubErr₁_generatedBy_le (π : Equiv.Perm ι) :
    Module.finrank F (sys.pubErr₁ π).generatedBy ≤ sys.erasureRank := by
  rw [Matrix.finrank_generatedBy, pubErr₁, sys.erasureRank_eq_card,
    ← rank_erasureDiag (F := F), ← sys.diagMat_eq_erasureDiag]
  calc (sys.W * sys.diagMat * (sys.U * sys.G + sys.permMat₁) * π.toPEquiv.toMatrix).rank
      ≤ (sys.W * sys.diagMat * (sys.U * sys.G + sys.permMat₁)).rank := Matrix.rank_mul_le_left _ _
    _ ≤ (sys.W * sys.diagMat).rank := Matrix.rank_mul_le_left _ _
    _ ≤ sys.diagMat.rank := Matrix.rank_mul_le_right _ _

/-- Over a finite field `F`, the row space of `E₁` has at most `|F|^{r(D)}` words
(`main.tex:218`). -/
theorem card_pubErr₁_generatedBy_le [Fintype F] (π : Equiv.Perm ι) :
    Nat.card (sys.pubErr₁ π).generatedBy ≤ Fintype.card F ^ sys.erasureRank := by
  rw [natCard_submodule_eq_pow_finrank]
  exact Nat.pow_le_pow_right Fintype.card_pos (sys.finrank_pubErr₁_generatedBy_le π)

/-- Collision equation (`main.tex:220-225`): if two error vectors `e₁, e₂` produce the same
codeword summand, then their difference cancels the codeword term completely. -/
theorem sub_vecMul_pubErr_of_same_codeword {π : Equiv.Perm ι}
    (hM : sys.M = π.toPEquiv.toMatrix) {e₁ e₂ : ι → F}
    (hcoll :
      e₁ ᵥ* (sys.W * sys.diagMat * sys.U * sys.G * π.toPEquiv.toMatrix) =
        e₂ ᵥ* (sys.W * sys.diagMat * sys.U * sys.G * π.toPEquiv.toMatrix)) :
    e₁ ᵥ* sys.pubErr - e₂ ᵥ* sys.pubErr =
      (e₁ - e₂) ᵥ* (sys.W * sys.diagMat * sys.permMat₁ * π.toPEquiv.toMatrix) +
        (e₁ - e₂) ᵥ* sys.pubErr₂ π := by
  have hzero : (e₁ - e₂) ᵥ* (sys.W * sys.diagMat * sys.U * sys.G * π.toPEquiv.toMatrix) = 0 := by
    rw [Matrix.sub_vecMul, hcoll, sub_self]
  rw [← Matrix.sub_vecMul, sys.pubErr_eq, sys.errorErasureMat_eq, hM]
  simp only [Matrix.add_mul, Matrix.vecMul_add, hzero, zero_add]
  rfl

/-- Characteristic-2 collision equation (`main.tex:220-225`) written with `+`. -/
theorem add_vecMul_pubErr_of_same_codeword_charTwo [CharP F 2] {π : Equiv.Perm ι}
    (hM : sys.M = π.toPEquiv.toMatrix) {e₁ e₂ : ι → F}
    (hcoll :
      e₁ ᵥ* (sys.W * sys.diagMat * sys.U * sys.G * π.toPEquiv.toMatrix) =
        e₂ ᵥ* (sys.W * sys.diagMat * sys.U * sys.G * π.toPEquiv.toMatrix)) :
    e₁ ᵥ* sys.pubErr + e₂ ᵥ* sys.pubErr =
      (e₁ + e₂) ᵥ* (sys.W * sys.diagMat * sys.permMat₁ * π.toPEquiv.toMatrix) +
        (e₁ + e₂) ᵥ* sys.pubErr₂ π := by
  have hneg : ∀ x : ι → F, -x = x := fun x ↦ by
    ext i
    exact CharTwo.neg_eq (x i)
  have h1 : e₁ ᵥ* sys.pubErr + e₂ ᵥ* sys.pubErr = e₁ ᵥ* sys.pubErr - e₂ ᵥ* sys.pubErr := by
    rw [sub_eq_add_neg, hneg]
  have h2 : e₁ + e₂ = e₁ - e₂ := by
    rw [sub_eq_add_neg, hneg]
  rw [h1, h2]
  exact sys.sub_vecMul_pubErr_of_same_codeword hM hcoll

/-- Kernel-vector identity (`main.tex:227-231`): when `e W D = 0`, we have `e E_pub = e P*`
where `P* = P₂ P`, preserving Hamming weight `wt(e E_pub) = wt(e)` and mapping supports by
`permStar π`. -/
theorem vecMul_pubErr_of_vecMul_WD_eq_zero {π : Equiv.Perm ι}
    (hM : sys.M = π.toPEquiv.toMatrix) {e : ι → F}
    (hker : e ᵥ* (sys.W * sys.diagMat) = 0) :
    e ᵥ* sys.pubErr = e ᵥ* (sys.permStar π).toPEquiv.toMatrix ∧
      hammingNorm (e ᵥ* sys.pubErr) = hammingNorm e ∧
      vecSupport (e ᵥ* sys.pubErr) = (vecSupport e).map (sys.permStar π).toEmbedding := by
  have hE1 : e ᵥ* sys.pubErr₁ π = 0 := by
    rw [pubErr₁, ← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul, hker, Matrix.zero_vecMul,
      Matrix.zero_vecMul]
  have heq : e ᵥ* sys.pubErr = e ᵥ* (sys.permStar π).toPEquiv.toMatrix := by
    rw [sys.pubErr_eq_pubErr₁_add_pubErr₂ hM, Matrix.vecMul_add, hE1, zero_add,
      sys.pubErr₂_eq_permStar]
  refine ⟨heq, ?_, ?_⟩
  · rw [heq, hammingNorm_vecMul_permMatrix]
  · rw [heq]
    exact support_vecMul_permMatrix e (sys.permStar π)

/-- Dimension of the kernel `{e | e W D = 0}` is `n - r(D)`. -/
theorem finrank_ker_WD :
    Module.finrank F (LinearMap.ker (sys.W * sys.diagMat).vecMulLinear) =
      Fintype.card ι - sys.erasureRank := by
  have h := LinearMap.finrank_range_add_finrank_ker (sys.W * sys.diagMat).vecMulLinear
  have hrank : (sys.W * sys.diagMat).rank = sys.erasureRank := by
    rw [rank_mul_of_isUnit_left sys.hW, sys.diagMat_eq_erasureDiag, rank_erasureDiag,
      ← sys.erasureRank_eq_card]
  rw [Module.finrank_fintype_fun_eq_card, ← rank_eq_finrank_range_vecMulLinear, hrank] at h
  omega

/-- Over a finite field `F`, the kernel `{e | e W D = 0}` has cardinality `|F|^{n - r(D)}`,
a `|F|^{-r(D)}` fraction of `F^n` (`2^{-r(D)}` over `ZMod 2`). -/
theorem card_ker_WD [Fintype F] :
    Nat.card (LinearMap.ker (sys.W * sys.diagMat).vecMulLinear) =
      Fintype.card F ^ (Fintype.card ι - sys.erasureRank) := by
  rw [natCard_submodule_eq_pow_finrank, sys.finrank_ker_WD]

/-- Automatic rejection of nonzero-codeword vectors by Algorithm 1's weight test:
if `r(D) + 2 t + a = d(C)`, `wt(e) ≤ t`, and `e W D U G ≠ 0`, then `wt(e E_pub) ≥ t + a`
(so for `a ≥ 1`, `wt(e E_pub) > t` and Algorithm 1 rejects `e`). -/
theorem hammingNorm_vecMul_pubErr_ge_of_codeword_ne_zero {π : Equiv.Perm ι}
    (hM : sys.M = π.toPEquiv.toMatrix) {t a : ℕ}
    (hparam : sys.erasureRank + 2 * t + a = sys.minDist)
    {e : ι → F} (he : hammingNorm e ≤ t)
    (hcw : e ᵥ* (sys.W * sys.diagMat * sys.U * sys.G) ≠ 0) :
    t + a ≤ hammingNorm (e ᵥ* sys.pubErr) := by
  let c := e ᵥ* (sys.W * sys.diagMat * sys.U * sys.G)
  have hc_mem : c ∈ sys.code := by
    rw [sys.mem_code_iff]
    exact ⟨e ᵥ* (sys.W * sys.diagMat * sys.U), Matrix.vecMul_vecMul _ _ _⟩
  have hd_le : sys.minDist ≤ hammingNorm c := by
    rw [sys.minDist_eq_hammingMinDist]
    exact Set.hammingMinDist_le_hammingNorm sys.code.zero_mem hc_mem hcw
  have hdecomp : e ᵥ* sys.pubErr =
      (c + e ᵥ* (sys.W * sys.diagMat * sys.permMat₁) + e ᵥ* sys.permMat₂) ᵥ*
        π.toPEquiv.toMatrix := by
    rw [sys.pubErr_eq, sys.errorErasureMat_eq, hM, ← Matrix.vecMul_vecMul, Matrix.vecMul_add,
      Matrix.vecMul_add, add_assoc]
  have hwt_eq :
      hammingNorm (e ᵥ* sys.pubErr) =
        hammingNorm (c + e ᵥ* (sys.W * sys.diagMat * sys.permMat₁) + e ᵥ* sys.permMat₂) := by
    rw [hdecomp, hammingNorm_vecMul_permMatrix]
  have hsplit :
      c = (c + e ᵥ* (sys.W * sys.diagMat * sys.permMat₁) + e ᵥ* sys.permMat₂) +
        (-(e ᵥ* (sys.W * sys.diagMat * sys.permMat₁)) + -(e ᵥ* sys.permMat₂)) := by
    abel
  have htri :
      hammingNorm c ≤
        hammingNorm (e ᵥ* sys.pubErr) +
          hammingNorm (e ᵥ* (sys.W * sys.diagMat * sys.permMat₁)) +
          hammingNorm (e ᵥ* sys.permMat₂) := by
    calc hammingNorm c
        ≤ hammingNorm (c + e ᵥ* (sys.W * sys.diagMat * sys.permMat₁) + e ᵥ* sys.permMat₂) +
            hammingNorm (-(e ᵥ* (sys.W * sys.diagMat * sys.permMat₁)) + -(e ᵥ* sys.permMat₂)) := by
          conv_lhs => rw [hsplit]
          exact hammingNorm_add_le_add _ _
      _ ≤ hammingNorm (e ᵥ* sys.pubErr) +
            (hammingNorm (-(e ᵥ* (sys.W * sys.diagMat * sys.permMat₁))) +
              hammingNorm (-(e ᵥ* sys.permMat₂))) := by
          rw [← hwt_eq]
          exact Nat.add_le_add_left (hammingNorm_add_le_add _ _) _
      _ = hammingNorm (e ᵥ* sys.pubErr) +
            hammingNorm (e ᵥ* (sys.W * sys.diagMat * sys.permMat₁)) +
            hammingNorm (e ᵥ* sys.permMat₂) := by
          rw [hammingNorm_neg_eq, hammingNorm_neg_eq, add_assoc]
  have herase := sys.hammingNorm_vecMul_erasureTerm_le e
  have hperm : hammingNorm (e ᵥ* sys.permMat₂) = hammingNorm e := by
    rw [sys.permMat₂_eq, hammingNorm_vecMul_permMatrix]
  omega

/-- Soundness invariant of Algorithm 1 (`main.tex:234-259`):
starting from any sound table, processing a kernel vector `e` (`e W D = 0`) preserves
`permStar π j ∈ S` for every initialized coordinate `j`. -/
private theorem alg1Step_sound {π : Equiv.Perm ι} (hM : sys.M = π.toPEquiv.toMatrix)
    (t : ℕ) {table : ι → Option (Finset ι)}
    (htab : ∀ j s, table j = some s → sys.permStar π j ∈ s)
    {e : ι → F} (hker : e ᵥ* (sys.W * sys.diagMat) = 0) :
    ∀ j s, alg1Step sys.pubErr t table e j = some s → sys.permStar π j ∈ s := by
  obtain ⟨_, _, hsupp⟩ := sys.vecMul_pubErr_of_vecMul_WD_eq_zero hM hker
  intro j s hs
  dsimp only [alg1Step] at hs
  split_ifs at hs with hwt
  · dsimp only at hs
    split_ifs at hs with hej
    · have hmem : sys.permStar π j ∈ vecSupport (e ᵥ* sys.pubErr) := by
        rw [hsupp, Finset.mem_map]
        exact ⟨j, mem_vecSupport_iff.mpr hej, rfl⟩
      exact alg1UpdateCoord_mem (htab j) hmem s hs
    · exact htab j s hs
  · exact htab j s hs

/-- Monotonicity of Algorithm 1's candidate sets once initialized. -/
private theorem alg1Step_subset (t : ℕ) (table : ι → Option (Finset ι)) (e : ι → F)
    {j : ι} {s : Finset ι} (hcur : table j = some s) :
    ∃ s', alg1Step sys.pubErr t table e j = some s' ∧ s' ⊆ s := by
  dsimp only [alg1Step]
  split_ifs with hwt
  · dsimp only
    split_ifs with hej
    · rw [hcur]
      dsimp only [alg1UpdateCoord]
      split_ifs
      · exact ⟨s ∩ vecSupport (e ᵥ* sys.pubErr), rfl, Finset.inter_subset_left⟩
      · exact ⟨s, rfl, Finset.Subset.refl s⟩
    · exact ⟨s, hcur, Finset.Subset.refl s⟩
  · exact ⟨s, hcur, Finset.Subset.refl s⟩

/-- Soundness of Algorithm 1 (`main.tex:234-259`): over any list of kernel samples (`e W D = 0`),
every initialized candidate set contains the true image `permStar π j`. -/
theorem alg1Run_sound {π : Equiv.Perm ι} (hM : sys.M = π.toPEquiv.toMatrix)
    (t : ℕ) (samples : List (ι → F))
    (hker : ∀ e ∈ samples, e ᵥ* (sys.W * sys.diagMat) = 0) :
    ∀ j s, alg1Run sys.pubErr t samples j = some s → sys.permStar π j ∈ s := by
  have hfold : ∀ (ls : List (ι → F)) (init : ι → Option (Finset ι)),
      (∀ e ∈ ls, e ᵥ* (sys.W * sys.diagMat) = 0) →
      (∀ j s, init j = some s → sys.permStar π j ∈ s) →
      ∀ j s, ls.foldl (alg1Step sys.pubErr t) init j = some s → sys.permStar π j ∈ s := by
    intro ls
    induction ls with
    | nil =>
      intro init _ hinit
      exact hinit
    | cons e rest ih =>
      intro init hls hinit
      exact ih (alg1Step sys.pubErr t init e)
        (fun x hx ↦ hls x (List.mem_cons_of_mem e hx))
        (sys.alg1Step_sound hM t hinit (hls e List.mem_cons_self))
  exact hfold samples alg1Init hker (fun _ _ h ↦ by cases h)

/-- Helper: folding `alg1Step` shrinks already-initialized candidate sets monotonically. -/
private theorem alg1Fold_subset (t : ℕ) (ls : List (ι → F)) (init : ι → Option (Finset ι))
    {j : ι} {s : Finset ι} (hcur : init j = some s) :
    ∃ s', ls.foldl (alg1Step sys.pubErr t) init j = some s' ∧ s' ⊆ s := by
  induction ls generalizing init s with
  | nil =>
    exact ⟨s, hcur, Finset.Subset.refl s⟩
  | cons e rest ih =>
    obtain ⟨s₁, hs₁, hsub₁⟩ := sys.alg1Step_subset t init e hcur
    obtain ⟨s₂, hs₂, hsub₂⟩ := ih (alg1Step sys.pubErr t init e) hs₁
    exact ⟨s₂, hs₂, hsub₂.trans hsub₁⟩

/-- Exact recovery theorem for Algorithm 1 (`main.tex:234-259`):
given weight-`t` kernel samples (`e W D = 0 ∧ wt(e) = t`) that cover every coordinate and separate
every pair of distinct coordinates, Algorithm 1 uniquely recovers `permStar π j` (hence
`P* = P₂ P`) at every coordinate `j`. -/
theorem alg1Run_recovers_perm {π : Equiv.Perm ι} (hM : sys.M = π.toPEquiv.toMatrix)
    (t : ℕ) (samples : List (ι → F))
    (hker : ∀ e ∈ samples, e ᵥ* (sys.W * sys.diagMat) = 0 ∧ hammingNorm e = t)
    (hcover : ∀ j : ι, ∃ e ∈ samples, e j ≠ 0)
    (hsep : ∀ j j' : ι, j ≠ j' → ∃ e ∈ samples, e j ≠ 0 ∧ e j' = 0) :
    ∀ j : ι, alg1Run sys.pubErr t samples j = some {sys.permStar π j} := by
  have hsound_step : ∀ (ls : List (ι → F)) (init : ι → Option (Finset ι)),
      (∀ e ∈ ls, e ᵥ* (sys.W * sys.diagMat) = 0) →
      (∀ j s, init j = some s → sys.permStar π j ∈ s) →
      ∀ j s, ls.foldl (alg1Step sys.pubErr t) init j = some s → sys.permStar π j ∈ s := by
    intro ls
    induction ls with
    | nil =>
      intro init _ hinit; exact hinit
    | cons e rest ih =>
      intro init hls hinit
      exact ih _ (fun x hx ↦ hls x (List.mem_cons_of_mem e hx))
        (sys.alg1Step_sound hM t hinit (hls e List.mem_cons_self))
  have hinit_some : ∀ (j : ι), ∃ s, alg1Run sys.pubErr t samples j = some s := by
    intro j
    obtain ⟨e, he_mem, hej⟩ := hcover j
    obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem he_mem
    have hstep : ∃ s₁,
        alg1Step sys.pubErr t (l₁.foldl (alg1Step sys.pubErr t) alg1Init) e j = some s₁ := by
      have ⟨_, hwt_e, _⟩ := sys.vecMul_pubErr_of_vecMul_WD_eq_zero hM (hker e (by simp)).1
      have hwt : hammingNorm (e ᵥ* sys.pubErr) = t := hwt_e.trans (hker e (by simp)).2
      dsimp only [alg1Step]
      simp only [hwt, ↓reduceIte, hej, ne_eq, not_false_eq_true]
      cases (l₁.foldl (alg1Step sys.pubErr t) alg1Init j) with
      | none => exact ⟨_, rfl⟩
      | some s =>
        dsimp only [alg1UpdateCoord]
        split_ifs <;> exact ⟨_, rfl⟩
    obtain ⟨s₁, hs₁⟩ := hstep
    obtain ⟨s₂, hs₂, _⟩ := sys.alg1Fold_subset t l₂ _ hs₁
    refine ⟨s₂, ?_⟩
    simpa only [alg1Run, List.foldl_append, List.foldl_cons] using hs₂
  intro j
  obtain ⟨S, hS⟩ := hinit_some j
  have hmem : sys.permStar π j ∈ S :=
    sys.alg1Run_sound hM t samples (fun e he ↦ (hker e he).1) j S hS
  have hEq : S = {sys.permStar π j} := by
    ext k
    simp only [Finset.mem_singleton]
    constructor
    · intro hkS
      by_contra hne
      let j' := (sys.permStar π).symm k
      have hjj' : j ≠ j' := by
        intro h
        apply hne
        have : sys.permStar π j = sys.permStar π j' := congrArg _ h
        simpa only [j', Equiv.apply_symm_apply] using this.symm
      obtain ⟨e, he_mem, hej, hej'⟩ := hsep j j' hjj'
      obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem he_mem
      have htab₁ : ∀ j₀ s, l₁.foldl (alg1Step sys.pubErr t) alg1Init j₀ = some s →
          sys.permStar π j₀ ∈ s :=
        hsound_step l₁ alg1Init
          (fun x hx ↦ (hker x (List.mem_append_left _ hx)).1)
          (fun _ _ h ↦ by cases h)
      have ⟨_, hwt_e, hsupp_e⟩ :=
        sys.vecMul_pubErr_of_vecMul_WD_eq_zero hM (hker e (by simp)).1
      have hwt : hammingNorm (e ᵥ* sys.pubErr) = t := hwt_e.trans (hker e (by simp)).2
      have hyl : sys.permStar π j ∈ vecSupport (e ᵥ* sys.pubErr) := by
        rw [hsupp_e, Finset.mem_map]
        exact ⟨j, mem_vecSupport_iff.mpr hej, rfl⟩
      have hkl : k ∉ vecSupport (e ᵥ* sys.pubErr) := by
        rw [hsupp_e, Finset.mem_map]
        rintro ⟨i, hi, hik⟩
        have hij' : i = j' := by
          apply (sys.permStar π).injective
          simpa only [j', Equiv.coe_toEmbedding, Equiv.apply_symm_apply] using hik
        exact mem_vecSupport_iff.mp hi (hij' ▸ hej')
      obtain ⟨s₁, hs₁, hks₁⟩ := alg1UpdateCoord_eliminates (htab₁ j) hyl hkl hne
      have hstep_eq :
          alg1Step sys.pubErr t (l₁.foldl (alg1Step sys.pubErr t) alg1Init) e j = some s₁ := by
        dsimp only [alg1Step]
        simp only [hwt, ↓reduceIte, hej, ne_eq, not_false_eq_true]
        exact hs₁
      obtain ⟨s₂, hs₂, hsub₂⟩ := sys.alg1Fold_subset t l₂ _ hstep_eq
      have hS_eq : S = s₂ := by
        have hrun : alg1Run sys.pubErr t (l₁ ++ e :: l₂) j = some s₂ := by
          simpa only [alg1Run, List.foldl_append, List.foldl_cons] using hs₂
        exact Option.some.inj (hS.symm.trans hrun)
      exact hks₁ (hsub₂ (hS_eq ▸ hkS))
    · rintro rfl
      exact hmem
  rw [hS, hEq]

section QuasiSystematicReduction

variable {ρ : Type*} {H : Matrix ρ ι F}

/-- Identity `A₁ = E₁ H_pubᵀ = W D P₁ Hᵀ` (`main.tex:276`). -/
theorem attackMat₁_eq {π : Equiv.Perm ι} (hM : sys.M = π.toPEquiv.toMatrix)
    (hH : sys.code.IsParityCheckMatrix H) :
    sys.attackMat₁ H π = sys.W * sys.diagMat * sys.permMat₁ * Hᵀ := by
  rw [attackMat₁, pubErr₁, sys.pubParityCheck_transpose, ← hM, Matrix.mul_assoc,
    ← Matrix.mul_assoc sys.M, sys.mul_inv_M, Matrix.one_mul, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_assoc (sys.W * sys.diagMat), Matrix.mul_assoc sys.U,
    sys.gen_mul_parityCheck_transpose hH, Matrix.mul_zero, Matrix.mul_zero, zero_add,
    Matrix.mul_assoc]

/-- Identity `A₂ = E₂ H_pubᵀ = P₂ Hᵀ` (`main.tex:277`). -/
theorem attackMat₂_eq {π : Equiv.Perm ι} (hM : sys.M = π.toPEquiv.toMatrix) :
    sys.attackMat₂ H π = sys.permMat₂ * Hᵀ := by
  rw [attackMat₂, pubErr₂, sys.pubParityCheck_transpose, ← hM, Matrix.mul_assoc,
    ← Matrix.mul_assoc sys.M, sys.mul_inv_M, Matrix.one_mul]

/-- The sum `A₁ + A₂` equals `H_*ᵀ = (W D P₁ + P₂) Hᵀ` (`main.tex:280`). -/
theorem attackMat₁_add_attackMat₂ {π : Equiv.Perm ι} (hM : sys.M = π.toPEquiv.toMatrix)
    (hH : sys.code.IsParityCheckMatrix H) :
    sys.attackMat₁ H π + sys.attackMat₂ H π = (sys.attackParityCheck H)ᵀ := by
  rw [sys.attackMat₁_eq hM hH, sys.attackMat₂_eq hM, sys.attackParityCheck_transpose,
    sys.errorErasureMat_eq, Matrix.add_mul]

/-- Syndrome splitting and block-matrix identity (`main.tex:280-290`):
`y H_pubᵀ = e (A₁ + A₂) = e A₁ + e A₂ = [e | e] · [A₁; A₂]`. -/
theorem syndrome_encrypt_split_eq {π : Equiv.Perm ι} (hM : sys.M = π.toPEquiv.toMatrix)
    (hH : sys.code.IsParityCheckMatrix H) (m : κ → F) (e : ι → F) :
    sys.syndrome H (sys.encrypt m e) = e ᵥ* (sys.attackMat₁ H π + sys.attackMat₂ H π) ∧
      sys.syndrome H (sys.encrypt m e) =
        e ᵥ* sys.attackMat₁ H π + e ᵥ* sys.attackMat₂ H π ∧
      sys.syndrome H (sys.encrypt m e) =
        Sum.elim e e ᵥ* Matrix.fromRows (sys.attackMat₁ H π) (sys.attackMat₂ H π) := by
  have h1 : sys.syndrome H (sys.encrypt m e) =
      e ᵥ* (sys.attackMat₁ H π + sys.attackMat₂ H π) := by
    rw [sys.syndrome_encrypt_eq hH m e, sys.attackMat₁_add_attackMat₂ hM hH]
  have h2 : sys.syndrome H (sys.encrypt m e) =
      e ᵥ* sys.attackMat₁ H π + e ᵥ* sys.attackMat₂ H π := by
    rw [h1, Matrix.vecMul_add]
  have h3 : Sum.elim e e ᵥ* Matrix.fromRows (sys.attackMat₁ H π) (sys.attackMat₂ H π) =
      e ᵥ* sys.attackMat₁ H π + e ᵥ* sys.attackMat₂ H π := by
    ext j
    simp only [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr, Pi.add_apply]
  exact ⟨h1, h2, h2.trans h3.symm⟩

/-- Exact rank identity `rank(A₁) = r(D)` (`main.tex:293`), holding unconditionally from
`r(D) < d(C)` because any `< d(C)` columns of the parity-check matrix `H` are linearly
independent. -/
theorem rank_attackMat₁_eq [Fintype ρ] {π : Equiv.Perm ι} (hM : sys.M = π.toPEquiv.toMatrix)
    (hH : sys.code.IsParityCheckMatrix H) :
    (sys.attackMat₁ H π).rank = sys.erasureRank := by
  have hker :
      LinearMap.ker (sys.attackMat₁ H π).vecMulLinear =
        LinearMap.ker (sys.W * sys.diagMat).vecMulLinear := by
    ext v
    simp only [LinearMap.mem_ker, Matrix.vecMulLinear_apply]
    rw [sys.attackMat₁_eq hM hH]
    constructor
    · intro hv
      have hv_code : v ᵥ* (sys.W * sys.diagMat * sys.permMat₁) ∈ sys.code := by
        rw [TauCeti.LinearCode.isParityCheckMatrix_iff_mem.mp hH, ← Matrix.vecMul_transpose,
          Matrix.vecMul_vecMul]
        exact hv
      have hwt : hammingNorm (v ᵥ* (sys.W * sys.diagMat * sys.permMat₁)) < sys.minDist :=
        Nat.lt_of_le_of_lt (sys.hammingNorm_vecMul_erasureTerm_le v) sys.erasureRank_lt_minDist
      have hv0 : v ᵥ* (sys.W * sys.diagMat * sys.permMat₁) = 0 := by
        by_contra hne
        have hd : sys.minDist ≤ hammingNorm (v ᵥ* (sys.W * sys.diagMat * sys.permMat₁)) := by
          rw [sys.minDist_eq_hammingMinDist]
          exact Set.hammingMinDist_le_hammingNorm sys.code.zero_mem hv_code hne
        omega
      rw [← Matrix.vecMul_vecMul, sys.permMat₁_eq] at hv0
      exact vecMul_injective_of_isUnit (isUnit_permMatrix sys.π₁)
        (hv0.trans (Matrix.zero_vecMul _).symm)
    · intro hv
      rw [← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul, hv, Matrix.zero_vecMul,
        Matrix.zero_vecMul]
  have h1 := LinearMap.finrank_range_add_finrank_ker (sys.attackMat₁ H π).vecMulLinear
  have h2 := LinearMap.finrank_range_add_finrank_ker (sys.W * sys.diagMat).vecMulLinear
  have hrank : (sys.W * sys.diagMat).rank = sys.erasureRank := by
    rw [rank_mul_of_isUnit_left sys.hW, sys.diagMat_eq_erasureDiag, rank_erasureDiag,
      ← sys.erasureRank_eq_card]
  rw [← rank_eq_finrank_range_vecMulLinear, hker] at h1
  rw [← rank_eq_finrank_range_vecMulLinear, hrank] at h2
  omega

/-- Existence of the quasi-systematic column reduction (`main.tex:293-312`, Figure 1):
there exists an invertible `(n - k) × (n - k)` column transformation `Q = [Q₁ | Q₂]` with
`r(D)` columns in `Q₁` and `|ρ| - r(D)` columns in `Q₂` such that:
1. `A₁ * Q₂ = 0` (eliminating all erasure contributions from the second syndrome block `s₂`),
2. `rank(A₁ * Q₁) = r(D)`, and
3. whenever `H` has linearly independent rows (`|ρ| = n - k`), `A₀ = A₂ * Q₂` has full column
   rank `|ρ| - r(D) = n - k - r(D)` and the reduced ISD parity-check code `ker(A₀ᵀ)` has
   dimension `k + r(D)`. -/
theorem exists_quasiSystematic_reduction [Fintype ρ] [DecidableEq ρ]
    {π : Equiv.Perm ι} (hM : sys.M = π.toPEquiv.toMatrix)
    (hH : sys.code.IsParityCheckMatrix H) :
    ∃ (Q₁ : Matrix ρ (Fin sys.erasureRank) F)
      (Q₂ : Matrix ρ (Fin (Fintype.card ρ - sys.erasureRank)) F)
      (Qinv : Matrix (Fin sys.erasureRank ⊕ Fin (Fintype.card ρ - sys.erasureRank)) ρ F),
      Matrix.fromCols Q₁ Q₂ * Qinv = 1 ∧
      Qinv * Matrix.fromCols Q₁ Q₂ = 1 ∧
      sys.attackMat₁ H π * Q₂ = 0 ∧
      (sys.attackMat₁ H π * Q₁).rank = sys.erasureRank ∧
      (LinearIndependent F H.row →
        (sys.attackMat₂ H π * Q₂).rank = Fintype.card ρ - sys.erasureRank ∧
        Module.finrank F (sys.attackMat₂ H π * Q₂)ᵀ.checkedBy =
          Fintype.card κ + sys.erasureRank) := by
  let A₁ := sys.attackMat₁ H π
  let r := sys.erasureRank
  let m := Fintype.card ρ - r
  have hrankA₁ : A₁.rank = r := sys.rank_attackMat₁_eq hM hH
  have hrle : r ≤ Fintype.card ρ := by
    rw [← hrankA₁]
    exact rank_le_card_cols A₁
  let K : Submodule F (ρ → F) := LinearMap.ker A₁.mulVecLin
  have hdimK : Module.finrank F K = m := by
    have h := LinearMap.finrank_range_add_finrank_ker A₁.mulVecLin
    rw [Module.finrank_fintype_fun_eq_card] at h
    have hr : Module.finrank F (LinearMap.range A₁.mulVecLin) = r := by
      simpa only [Matrix.rank] using hrankA₁
    rw [hr] at h
    dsimp only [K, m]
    omega
  obtain ⟨L, hKL⟩ := Submodule.exists_isCompl K
  have hLK : IsCompl L K := hKL.symm
  have hdimL : Module.finrank F L = r := by
    have h := Submodule.finrank_add_eq_of_isCompl hLK
    rw [Module.finrank_fintype_fun_eq_card, hdimK] at h
    dsimp only [m] at h
    omega
  let bL : Module.Basis (Fin r) F L := Module.finBasisOfFinrankEq F L hdimL
  let bK : Module.Basis (Fin m) F K := Module.finBasisOfFinrankEq F K hdimK
  let eProd : (Fin r ⊕ Fin m → F) ≃ₗ[F] (L × K) :=
    (LinearEquiv.sumArrowLequivProdArrow (Fin r) (Fin m) F F).trans
      (bL.equivFun.symm.prodCongr bK.equivFun.symm)
  let eQ : (Fin r ⊕ Fin m → F) ≃ₗ[F] (ρ → F) :=
    eProd.trans (Submodule.prodEquivOfIsCompl L K hLK)
  let Q : Matrix ρ (Fin r ⊕ Fin m) F := LinearMap.toMatrix' eQ.toLinearMap
  let Qinv : Matrix (Fin r ⊕ Fin m) ρ F := LinearMap.toMatrix' eQ.symm.toLinearMap
  let Q₁ : Matrix ρ (Fin r) F := Q.submatrix id Sum.inl
  let Q₂ : Matrix ρ (Fin m) F := Q.submatrix id Sum.inr
  have hQ_fromCols : Matrix.fromCols Q₁ Q₂ = Q := by
    ext i (j | j) <;> rfl
  have hQQinv : Q * Qinv = 1 := by
    rw [← LinearMap.toMatrix'_comp, LinearEquiv.comp_coe, LinearEquiv.symm_trans_self,
      LinearEquiv.refl_toLinearMap, LinearMap.toMatrix'_id]
  have hQinvQ : Qinv * Q = 1 := by
    rw [← LinearMap.toMatrix'_comp, LinearEquiv.comp_coe, LinearEquiv.self_trans_symm,
      LinearEquiv.refl_toLinearMap, LinearMap.toMatrix'_id]
  have hQ_mulVec : ∀ z, Q *ᵥ z = eQ z := fun z ↦ by
    have h := congrArg (fun f : (Fin r ⊕ Fin m → F) →ₗ[F] (ρ → F) ↦ f z)
      (Matrix.toLin'_toMatrix' eQ.toLinearMap)
    simpa only [Q, Matrix.toLin'_apply, LinearEquiv.coe_toLinearMap] using h
  have hQ₂_mem_K : ∀ z : Fin m → F, Q₂ *ᵥ z ∈ K := by
    intro z
    have hmul : Q₂ *ᵥ z = Q *ᵥ Sum.elim (0 : Fin r → F) z := by
      ext i
      simp only [Q₂, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq,
        Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, mul_zero,
        Finset.sum_const_zero, zero_add]
    rw [hmul, hQ_mulVec]
    have hcomp : eQ (Sum.elim (0 : Fin r → F) z) = (bK.equivFun.symm z : ρ → F) := by
      change (bL.equivFun.symm (0 : Fin r → F) : ρ → F) + (bK.equivFun.symm z : ρ → F) = _
      rw [map_zero, Submodule.coe_zero, zero_add]
    rw [hcomp]
    exact (bK.equivFun.symm z).2
  have hA₁Q₂ : A₁ * Q₂ = 0 := by
    ext i j
    have hcol := hQ₂_mem_K (Pi.single j 1)
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec] at hcol
    have hi := congrFun hcol i
    simpa only [Matrix.mulVec_single, MulOpposite.op_one, one_smul, Matrix.col_apply,
      Pi.zero_apply, Matrix.zero_apply] using hi
  have hrankA₁Q₁ : (A₁ * Q₁).rank = r := by
    have hrange : LinearMap.range (A₁ * Q₁).mulVecLin = LinearMap.range A₁.mulVecLin := by
      ext y
      simp only [LinearMap.mem_range, Matrix.mulVecLin_apply]
      constructor
      · rintro ⟨z, rfl⟩
        exact ⟨Q₁ *ᵥ z, Matrix.mulVec_mulVec z A₁ Q₁⟩
      · rintro ⟨v, rfl⟩
        let w : Fin r ⊕ Fin m → F := Qinv *ᵥ v
        refine ⟨w ∘ Sum.inl, ?_⟩
        have hv : Q *ᵥ w = v := by
          rw [Matrix.mulVec_mulVec, hQQinv, Matrix.one_mulVec]
        have hsplit : Q *ᵥ w = Q₁ *ᵥ (w ∘ Sum.inl) + Q₂ *ᵥ (w ∘ Sum.inr) := by
          ext i
          simp only [Q₁, Q₂, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq,
            Fintype.sum_sum_type, Function.comp_apply, Pi.add_apply]
        calc (A₁ * Q₁) *ᵥ (w ∘ Sum.inl)
            = A₁ *ᵥ (Q₁ *ᵥ (w ∘ Sum.inl)) := (Matrix.mulVec_mulVec _ _ _).symm
          _ = A₁ *ᵥ (Q₁ *ᵥ (w ∘ Sum.inl)) + (A₁ * Q₂) *ᵥ (w ∘ Sum.inr) := by
              rw [hA₁Q₂, Matrix.zero_mulVec, add_zero]
          _ = A₁ *ᵥ (Q₁ *ᵥ (w ∘ Sum.inl) + Q₂ *ᵥ (w ∘ Sum.inr)) := by
              rw [← Matrix.mulVec_mulVec, Matrix.mulVec_add]
          _ = A₁ *ᵥ v := by rw [← hsplit, hv]
    rw [Matrix.rank, hrange]
    exact hrankA₁
  refine ⟨Q₁, Q₂, Qinv, hQ_fromCols.symm ▸ hQQinv, hQ_fromCols.symm ▸ hQinvQ, hA₁Q₂, hrankA₁Q₁, ?_⟩
  intro hHli
  have hA₂Q₂_inj : Function.Injective (sys.attackMat₂ H π * Q₂).mulVecLin := by
    intro z₁ z₂ hz
    rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, sys.attackMat₂_eq hM,
      Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at hz
    have hP₂_inj : Function.Injective (fun x : ι → F ↦ sys.permMat₂ *ᵥ x) := by
      intro x₁ x₂ hx
      dsimp only at hx
      have hinv : sys.permMat₂⁻¹ * sys.permMat₂ = 1 := by
        rw [sys.permMat₂_eq, permMatrix_inv, permMatrix_mul_permMatrix, mul_inv_cancel]
        exact PEquiv.toMatrix_refl
      calc x₁ = (sys.permMat₂⁻¹ * sys.permMat₂) *ᵥ x₁ := by rw [hinv, Matrix.one_mulVec]
        _ = sys.permMat₂⁻¹ *ᵥ (sys.permMat₂ *ᵥ x₁) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = sys.permMat₂⁻¹ *ᵥ (sys.permMat₂ *ᵥ x₂) := by rw [hx]
        _ = (sys.permMat₂⁻¹ * sys.permMat₂) *ᵥ x₂ := Matrix.mulVec_mulVec _ _ _
        _ = x₂ := by rw [hinv, Matrix.one_mulVec]
    have hHmul : Hᵀ *ᵥ (Q₂ *ᵥ z₁) = Hᵀ *ᵥ (Q₂ *ᵥ z₂) := by
      have hz' : sys.permMat₂ *ᵥ ((Hᵀ * Q₂) *ᵥ z₁) = sys.permMat₂ *ᵥ ((Hᵀ * Q₂) *ᵥ z₂) := by
        simpa only [Matrix.mulVec_mulVec] using hz
      have h1 := hP₂_inj hz'
      simpa only [Matrix.mulVec_mulVec] using h1
    have hH_inj : Function.Injective Hᵀ.mulVecLin := by
      intro u₁ u₂ hu
      have hdiff : (u₁ - u₂) ᵥ* H = 0 := by
        rw [Matrix.sub_vecMul, ← Matrix.mulVec_transpose, ← Matrix.mulVec_transpose]
        exact sub_eq_zero.mpr hu
      have hlin : ∑ i : ρ, (u₁ - u₂) i • H.row i = 0 := by
        ext j
        simpa only [Matrix.vecMul_eq_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          Matrix.row_apply, Pi.zero_apply] using congrFun hdiff j
      exact sub_eq_zero.mp (funext fun i ↦ Fintype.linearIndependent_iff.mp hHli (u₁ - u₂) hlin i)
    have hQ₂_eq : Q₂ *ᵥ z₁ = Q₂ *ᵥ z₂ := hH_inj hHmul
    have hconv : ∀ z : Fin m → F, Q₂ *ᵥ z = Q *ᵥ Sum.elim (0 : Fin r → F) z := fun z ↦ by
      ext i
      simp only [Q₂, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq,
        Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, mul_zero,
        Finset.sum_const_zero, zero_add]
    have hQ_eq : Q *ᵥ Sum.elim (0 : Fin r → F) z₁ = Q *ᵥ Sum.elim (0 : Fin r → F) z₂ := by
      rw [← hconv z₁, ← hconv z₂, hQ₂_eq]
    have hsum : Sum.elim (0 : Fin r → F) z₁ = Sum.elim (0 : Fin r → F) z₂ := by
      calc Sum.elim (0 : Fin r → F) z₁
          = (Qinv * Q) *ᵥ Sum.elim (0 : Fin r → F) z₁ := by rw [hQinvQ, Matrix.one_mulVec]
        _ = Qinv *ᵥ (Q *ᵥ Sum.elim (0 : Fin r → F) z₁) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = Qinv *ᵥ (Q *ᵥ Sum.elim (0 : Fin r → F) z₂) := by rw [hQ_eq]
        _ = (Qinv * Q) *ᵥ Sum.elim (0 : Fin r → F) z₂ := Matrix.mulVec_mulVec _ _ _
        _ = Sum.elim (0 : Fin r → F) z₂ := by rw [hQinvQ, Matrix.one_mulVec]
    exact funext fun j ↦ by simpa only [Sum.elim_inr] using congrFun hsum (Sum.inr j)
  have hrankA₀ : (sys.attackMat₂ H π * Q₂).rank = m := by
    have h := LinearMap.finrank_range_add_finrank_ker (sys.attackMat₂ H π * Q₂).mulVecLin
    rw [LinearMap.ker_eq_bot.mpr hA₂Q₂_inj, finrank_bot, add_zero,
      Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h
    exact h
  refine ⟨hrankA₀, ?_⟩
  rw [Matrix.finrank_checkedBy, Matrix.rank_transpose, hrankA₀]
  have hHrank : H.rank = Fintype.card ρ := by
    rw [Matrix.rank_eq_finrank_span_row, finrank_span_eq_card hHli]
  have hcardρ : Fintype.card ρ = Fintype.card ι - Fintype.card κ := by
    have hchk : Module.finrank F H.checkedBy = Fintype.card ι - H.rank := Matrix.finrank_checkedBy H
    rw [(TauCeti.LinearCode.isParityCheckMatrix_def sys.code H).mp hH, sys.finrank_code,
      hHrank] at hchk
    have hle : H.rank ≤ Fintype.card ι := rank_le_card_cols H
    rw [hHrank] at hle
    omega
  have hk_le : Fintype.card κ ≤ Fintype.card ι := by
    rw [← sys.finrank_code]
    have h := Submodule.finrank_le sys.code
    simpa only [Module.finrank_fintype_fun_eq_card] using h
  dsimp only [m]
  omega

/-- Exact equivalence of the full syndrome equation with the quasi-systematic split
(`main.tex:312`, `main.tex:318`):
for any invertible `Q = [Q₁ | Q₂]` annihilating `A₁` on the right (`A₁ * Q₂ = 0`),
`e (A₁ + A₂) = s ↔ e A_x + e A_y = s₁ ∧ e A₀ = s₂`,
where `A_x = A₁ Q₁`, `A_y = A₂ Q₁`, `A₀ = A₂ Q₂`, `s₁ = s Q₁`, `s₂ = s Q₂`. -/
theorem quasiSystematic_syndrome_iff {σ₁ σ₂ : Type*}
    [Fintype ρ] [DecidableEq ρ] [Fintype σ₁] [Fintype σ₂]
    {π : Equiv.Perm ι} {Q₁ : Matrix ρ σ₁ F} {Q₂ : Matrix ρ σ₂ F}
    {Qinv : Matrix (σ₁ ⊕ σ₂) ρ F}
    (hQinv : Matrix.fromCols Q₁ Q₂ * Qinv = 1)
    (hA₁Q₂ : sys.attackMat₁ H π * Q₂ = 0)
    (e : ι → F) (s : ρ → F) :
    e ᵥ* (sys.attackMat₁ H π + sys.attackMat₂ H π) = s ↔
      e ᵥ* (sys.attackMat₁ H π * Q₁) + e ᵥ* (sys.attackMat₂ H π * Q₁) = s ᵥ* Q₁ ∧
        e ᵥ* (sys.attackMat₂ H π * Q₂) = s ᵥ* Q₂ := by
  let Q := Matrix.fromCols Q₁ Q₂
  have hQ_vec : ∀ u : ρ → F, u ᵥ* Q = Sum.elim (u ᵥ* Q₁) (u ᵥ* Q₂) := fun u ↦ by
    ext (j | j) <;> rfl
  constructor
  · intro heq
    have h1 : (e ᵥ* (sys.attackMat₁ H π + sys.attackMat₂ H π)) ᵥ* Q₁ = s ᵥ* Q₁ :=
      congrArg (· ᵥ* Q₁) heq
    have h2 : (e ᵥ* (sys.attackMat₁ H π + sys.attackMat₂ H π)) ᵥ* Q₂ = s ᵥ* Q₂ :=
      congrArg (· ᵥ* Q₂) heq
    rw [Matrix.vecMul_vecMul, Matrix.add_mul, Matrix.vecMul_add] at h1
    rw [Matrix.vecMul_vecMul, Matrix.add_mul, hA₁Q₂, zero_add] at h2
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    have hmul : (e ᵥ* (sys.attackMat₁ H π + sys.attackMat₂ H π)) ᵥ* Q = s ᵥ* Q := by
      rw [hQ_vec, hQ_vec]
      congr 1
      · rw [Matrix.vecMul_vecMul, Matrix.add_mul, Matrix.vecMul_add]
        exact h1
      · rw [Matrix.vecMul_vecMul, Matrix.add_mul, hA₁Q₂, zero_add]
        exact h2
    calc e ᵥ* (sys.attackMat₁ H π + sys.attackMat₂ H π)
        = (e ᵥ* (sys.attackMat₁ H π + sys.attackMat₂ H π)) ᵥ* (Q * Qinv) := by
          rw [hQinv, Matrix.vecMul_one]
      _ = ((e ᵥ* (sys.attackMat₁ H π + sys.attackMat₂ H π)) ᵥ* Q) ᵥ* Qinv :=
          (Matrix.vecMul_vecMul _ _ _).symm
      _ = (s ᵥ* Q) ᵥ* Qinv := by rw [hmul]
      _ = s ᵥ* (Q * Qinv) := Matrix.vecMul_vecMul _ _ _
      _ = s := by rw [hQinv, Matrix.vecMul_one]

/-- Uniqueness of the recovered error vector passing both `e A₀ = s₂` and the verification check
`e A_x + e A_y = s₁` (`main.tex:312`, `main.tex:318`). -/
theorem quasiSystematic_unique_of_weight_le {σ₁ σ₂ : Type*}
    [Fintype ρ] [DecidableEq ρ] [Fintype σ₁] [Fintype σ₂]
    {π : Equiv.Perm ι} (hM : sys.M = π.toPEquiv.toMatrix)
    (hH : sys.code.IsParityCheckMatrix H)
    {Q₁ : Matrix ρ σ₁ F} {Q₂ : Matrix ρ σ₂ F} {Qinv : Matrix (σ₁ ⊕ σ₂) ρ F}
    (hQinv : Matrix.fromCols Q₁ Q₂ * Qinv = 1)
    (hA₁Q₂ : sys.attackMat₁ H π * Q₂ = 0)
    {t a : ℕ} (hparam : sys.erasureRank + 2 * t + a = sys.minDist) (ha : 1 ≤ a)
    (m : κ → F) {e : ι → F} (he : hammingNorm e ≤ t) :
    let s := sys.syndrome H (sys.encrypt m e)
    ∃! x : ι → F, hammingNorm x ≤ t ∧
      x ᵥ* (sys.attackMat₂ H π * Q₂) = s ᵥ* Q₂ ∧
      x ᵥ* (sys.attackMat₁ H π * Q₁) + x ᵥ* (sys.attackMat₂ H π * Q₁) = s ᵥ* Q₁ := by
  intro s
  have hs_eq : e ᵥ* (sys.attackMat₁ H π + sys.attackMat₂ H π) = s :=
    (sys.syndrome_encrypt_split_eq hM hH m e).1.symm
  have he_sat := (sys.quasiSystematic_syndrome_iff hQinv hA₁Q₂ e s).mp hs_eq
  refine ⟨e, ⟨he, he_sat.2, he_sat.1⟩, ?_⟩
  rintro x ⟨hx, hx2, hx1⟩
  have hx_full : x ᵥ* (sys.attackMat₁ H π + sys.attackMat₂ H π) = s :=
    (sys.quasiSystematic_syndrome_iff hQinv hA₁Q₂ x s).mpr ⟨hx1, hx2⟩
  rw [sys.attackMat₁_add_attackMat₂ hM hH] at hx_full
  have huniq := sys.existsUnique_syndrome_solution_of_encrypt hH hparam ha m he
  exact huniq.unique ⟨hx, hx_full⟩ ⟨he, (sys.syndrome_encrypt_eq hH m e).symm⟩

/-- Erasure-error separation theorem (`main.tex:318`):
for any invertible quasi-systematic reduction `Q = [Q₁ | Q₂]` with `Q₁` of width `r(D)` and
`A₁ * Q₂ = 0`, any two weight-`≤ t` solutions `e₁, e₂` of the reduced ISD equation `e A₀ = s₂`
must agree on every coordinate `j` whose `P₂`-image lies outside the `r(D)` erasure coordinates
`erasureSupport`. -/
theorem quasiSystematic_erasure_error_separation [Fintype ρ]
    {π : Equiv.Perm ι} (hM : sys.M = π.toPEquiv.toMatrix)
    (hH : sys.code.IsParityCheckMatrix H)
    {Q₁ : Matrix ρ (Fin sys.erasureRank) F}
    {Q₂ : Matrix ρ (Fin (Fintype.card ρ - sys.erasureRank)) F}
    {Qinv : Matrix (Fin sys.erasureRank ⊕ Fin (Fintype.card ρ - sys.erasureRank)) ρ F}
    (hinvQ : Qinv * Matrix.fromCols Q₁ Q₂ = 1)
    (hA₁Q₂ : sys.attackMat₁ H π * Q₂ = 0)
    {t a : ℕ} (hparam : sys.erasureRank + 2 * t + a = sys.minDist) (ha : 1 ≤ a)
    {e₁ e₂ : ι → F} (he₁ : hammingNorm e₁ ≤ t) (he₂ : hammingNorm e₂ ≤ t)
    (hA₀ : e₁ ᵥ* (sys.attackMat₂ H π * Q₂) = e₂ ᵥ* (sys.attackMat₂ H π * Q₂))
    {j : ι} (hj : sys.π₂ j ∉ sys.erasureSupport) :
    e₁ j = e₂ j := by
  let A₁ := sys.attackMat₁ H π
  let A₂ := sys.attackMat₂ H π
  let r := sys.erasureRank
  let m := Fintype.card ρ - r
  have hrange_le : LinearMap.range A₁.vecMulLinear ≤ LinearMap.ker Q₂.vecMulLinear := by
    rintro _ ⟨v, rfl⟩
    rw [LinearMap.mem_ker, Matrix.vecMulLinear_apply, Matrix.vecMulLinear_apply,
      Matrix.vecMul_vecMul, hA₁Q₂, Matrix.vecMul_zero]
  have hQ₂_surj : Function.Surjective Q₂.vecMulLinear := by
    intro y
    let z : Fin r ⊕ Fin m → F := Sum.elim 0 y
    refine ⟨z ᵥ* Qinv, ?_⟩
    ext k
    have hmul : (z ᵥ* Qinv) ᵥ* Matrix.fromCols Q₁ Q₂ = z := by
      rw [Matrix.vecMul_vecMul, hinvQ, Matrix.vecMul_one]
    have hk := congrFun hmul (Sum.inr k)
    simpa only [Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct, Matrix.fromCols_apply_inr,
      z, Sum.elim_inr] using hk
  have hdim_ker : Module.finrank F (LinearMap.ker Q₂.vecMulLinear) = r := by
    have h := LinearMap.finrank_range_add_finrank_ker Q₂.vecMulLinear
    rw [LinearMap.range_eq_top.mpr hQ₂_surj, finrank_top,
      Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
      Fintype.card_fin] at h
    have hrle : r ≤ Fintype.card ρ := by
      dsimp only [r]
      rw [← sys.rank_attackMat₁_eq hM hH]
      exact rank_le_card_cols A₁
    omega
  have hdim_range : Module.finrank F (LinearMap.range A₁.vecMulLinear) = r := by
    rw [← rank_eq_finrank_range_vecMulLinear]
    exact sys.rank_attackMat₁_eq hM hH
  have hrange_eq : LinearMap.range A₁.vecMulLinear = LinearMap.ker Q₂.vecMulLinear :=
    Submodule.eq_of_le_of_finrank_eq hrange_le (hdim_range.trans hdim_ker.symm)
  have hmem_ker : (e₁ - e₂) ᵥ* A₂ ∈ LinearMap.ker Q₂.vecMulLinear := by
    rw [LinearMap.mem_ker, Matrix.vecMulLinear_apply, Matrix.vecMul_vecMul, Matrix.sub_vecMul,
      hA₀, sub_self]
  rw [← hrange_eq] at hmem_ker
  obtain ⟨v, hv⟩ := hmem_ker
  rw [Matrix.vecMulLinear_apply] at hv
  have hc_mem :
      (e₁ - e₂) ᵥ* sys.permMat₂ - v ᵥ* (sys.W * sys.diagMat * sys.permMat₁) ∈ sys.code := by
    rw [TauCeti.LinearCode.isParityCheckMatrix_iff_mem.mp hH, ← Matrix.vecMul_transpose,
      Matrix.sub_vecMul, Matrix.vecMul_vecMul, Matrix.vecMul_vecMul,
      ← sys.attackMat₂_eq hM, ← sys.attackMat₁_eq hM hH, hv, sub_self]
  have hwt_diff : hammingNorm ((e₁ - e₂) ᵥ* sys.permMat₂) ≤ 2 * t := by
    rw [sys.permMat₂_eq, hammingNorm_vecMul_permMatrix]
    calc hammingNorm (e₁ - e₂) ≤ hammingNorm e₁ + hammingNorm e₂ := hammingNorm_sub_le_add _ _
      _ ≤ t + t := Nat.add_le_add he₁ he₂
      _ = 2 * t := by omega
  have hwt_c :
      hammingNorm ((e₁ - e₂) ᵥ* sys.permMat₂ - v ᵥ* (sys.W * sys.diagMat * sys.permMat₁)) <
        sys.minDist := by
    have htri :
        hammingNorm ((e₁ - e₂) ᵥ* sys.permMat₂ - v ᵥ* (sys.W * sys.diagMat * sys.permMat₁)) ≤
          hammingNorm ((e₁ - e₂) ᵥ* sys.permMat₂) +
            hammingNorm (v ᵥ* (sys.W * sys.diagMat * sys.permMat₁)) :=
      hammingNorm_sub_le_add _ _
    have herase := sys.hammingNorm_vecMul_erasureTerm_le v
    omega
  have hc_zero : (e₁ - e₂) ᵥ* sys.permMat₂ - v ᵥ* (sys.W * sys.diagMat * sys.permMat₁) = 0 := by
    by_contra hne
    have hd : sys.minDist ≤
        hammingNorm ((e₁ - e₂) ᵥ* sys.permMat₂ - v ᵥ* (sys.W * sys.diagMat * sys.permMat₁)) := by
      rw [sys.minDist_eq_hammingMinDist]
      exact Set.hammingMinDist_le_hammingNorm sys.code.zero_mem hc_mem hne
    omega
  have hcoord := congrFun (sub_eq_zero.mp hc_zero) (sys.π₂ j)
  have hzero_r : (v ᵥ* (sys.W * sys.diagMat * sys.permMat₁)) (sys.π₂ j) = 0 :=
    sys.erasureTerm_eq_zero_of_notMem_erasureSupport v hj
  rw [hzero_r, sys.permMat₂_eq, PEquiv.vecMul_toMatrix_toPEquiv, Function.comp_apply,
    Equiv.symm_apply_apply, Pi.sub_apply] at hcoord
  exact sub_eq_zero.mp hcoord

end QuasiSystematicReduction

end KTKSystem

section MMTProbability

/-- Single-iteration success probability of MMT information-set decoding on a `[n, k]` code with
error weight `w` and MMT parameters `(l, p)` (`main.tex:315`). -/
def mmtSuccessProb (n k w l p : ℕ) : ℝ :=
  ((Nat.choose ((k + l) / 2) (p / 2) : ℝ) ^ 2 * (Nat.choose (n - k - l) (w - p) : ℝ)) /
    (Nat.choose n w : ℝ)

/-- Exact MMT probability ratio comparing the reduced `[n, k + r(D)]` code at weight `w₁` (paper:
`d / 3`) against McEliece `[n, k]` at weight `w₂` (paper: `d / 2`) (`main.tex:315`). -/
theorem mmtSuccessProb_ratio (n k r w₁ w₂ l p : ℕ)
    (hden₁ : (Nat.choose n w₁ : ℝ) ≠ 0)
    (hden₂ : (Nat.choose n w₂ : ℝ) ≠ 0)
    (hnum₂ : (Nat.choose (n - k - l) (w₂ - p) : ℝ) ≠ 0)
    (hmid₂ : (Nat.choose ((k + l) / 2) (p / 2) : ℝ) ≠ 0) :
    mmtSuccessProb n (k + r) w₁ l p / mmtSuccessProb n k w₂ l p =
      ((Nat.choose (n - k - l - r) (w₁ - p) : ℝ) *
          (Nat.choose ((k + l + r) / 2) (p / 2) : ℝ) ^ 2 * (Nat.choose n w₂ : ℝ)) /
        ((Nat.choose (n - k - l) (w₂ - p) : ℝ) *
          (Nat.choose ((k + l) / 2) (p / 2) : ℝ) ^ 2 * (Nat.choose n w₁ : ℝ)) := by
  have hsub : n - (k + r) - l = n - k - l - r := by omega
  have hadd : k + r + l = k + l + r := by omega
  unfold mmtSuccessProb
  rw [hsub, hadd]
  field_simp [hden₁, hden₂, hnum₂, hmid₂]

/-- Independent repetition probability bound (`main.tex:318`): repeating a trial whose single-run
success probability satisfies `p ≥ 60%` (`3 / 5`) twice achieves success probability at least
`84%` (`84 / 100`). -/
theorem repeated_trial_prob_ge_84pct {p : ℝ} (hp : (3 : ℝ) / 5 ≤ p) (hp1 : p ≤ 1) :
    (84 : ℝ) / 100 ≤ 1 - (1 - p) ^ 2 := by
  have h1 : 0 ≤ 1 - p := by linarith
  have h2 : 1 - p ≤ 2 / 5 := by linarith
  nlinarith

end MMTProbability

end Papers.arxiv_2312_15912
