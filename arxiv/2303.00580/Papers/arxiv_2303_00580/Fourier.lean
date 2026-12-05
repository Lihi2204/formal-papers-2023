module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vittorio Zaccaria, "The propagation game:
   on simulatability, correlation matrices, and probing security", arXiv:2303.00580,
   https://arxiv.org/abs/2303.00580. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.BitString
public import Cslib.Probability.PMF
public import CslibFrontier.Foundations.BooleanAnalysis.Fourier
public import CslibFrontier.Foundations.Data.BitString.Sign
public import CslibFrontier.Foundations.Data.BitString.ZModSpace
public import CslibFrontier.Probability.PMF
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Fin
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Fourier Expansion, Correlation Matrices, and Bit-Vector Distributions

This module formalizes Section 2 (`main.tex:191-292`) of Vittorio Zaccaria,
*The propagation game: on simulatability, correlation matrices, and probing security*
(`arXiv:2303.00580`).

We represent bit-vectors in $\mathbb{F}_2^n$ via `Cslib.BitString n` (`Fin n → Bool`, bridged to
`Fin n → ZMod 2` via `Cslib.BitString.toZModSpace`) and reuse `CslibFrontier`'s Boolean Fourier
analysis (`Cslib.BitString.chi`, `Cslib.BitString.fourierCoeff`, `Cslib.BitString.signVal`) and
`PMF` utilities (`Cslib.Probability.PMF`).

## Main definitions

* `Papers.arxiv_2303_00580.parityChar`: parity basis $\chi_\gamma(x) = (-1)^{\gamma^\intercal x}$.
* `Papers.arxiv_2303_00580.pseudoBoolInner`: inner product
  $\langle f \mid g \rangle = 2^{-n} \sum_x f(x) g(x)$.
* `Papers.arxiv_2303_00580.walshFourier`: unnormalized Fourier transform
  $T_g(\gamma) = \sum_x g(x) (-1)^{\gamma^\intercal x}$.
* `Papers.arxiv_2303_00580.walshTransform` and `Papers.arxiv_2303_00580.corrMatrix`:
  the Walsh matrix $\widehat{f}$ and correlation matrix $W_f = 2^{-n} \widehat{f}$.
* `Papers.arxiv_2303_00580.kernelCorrMatrix`: correlation matrix $W_K$ of a probabilistic
  Markov kernel $K : \mathbb{F}_2^n \to \mathrm{PMF}(\mathbb{F}_2^m)$.
* `Papers.arxiv_2303_00580.bernoulliDist`, `Papers.arxiv_2303_00580.indepProdPMF`,
  `Papers.arxiv_2303_00580.exampleQ`, `Papers.arxiv_2303_00580.exampleEncode`:
  Section 2.2–2.3 distributions and the 3-share masking encoding example (`eq:example1`).

## Main results

* `walshFourier_inversion`, `pseudoBoolInner_parityChar`,
  `pseudoBoolInner_eq_scale_dotProduct_walshFourier`: Fourier inversion, parity orthonormality,
  and Plancherel's identity (`main.tex:203-212`).
* `corrMatrix_mul_transpose_eq_one_iff_isBalanced`: $W_f W_f^\intercal = I$ iff $f$ is balanced
  (`main.tex:223`).
* `corrMatrix_orthogonal_iff_isUnit` and `corrMatrix_mem_orthogonalGroup_iff_isUnit`:
  for square $W_f$, orthogonality is equivalent to invertibility (`main.tex:224`).
* `corrMatrix_zmodMulVec_inv`: for invertible $M \in \mathrm{GL}_n(\mathbb{F}_2)$,
  $(W_{x \mapsto Mx})_{i,j} = \delta_{i, (M^{-1})^\intercal j}$ (`main.tex:227`).
* `walshFourier_bernoulliDist`, `walshFourier_uniformBit`, `walshFourier_pureBit`,
  `walshFourier_indepProd`: 1-bit and product distribution transforms (`main.tex:233-255`).
* `corrMatrix_mulVec_walshFourier_pmf` and `kernelCorrMatrix_mulVec_walshFourier`:
  $W_f T_{p_X} = T_{p_Y}$ for deterministic maps and Markov kernels (`main.tex:267`).
* `walshFourier_exampleQ`, `corrMatrix_exampleEncode`, `walshFourier_exampleEncode_Q`,
  `exampleEncode_output_not_indepProd`: Section 2.2.1 and 2.3 examples (`main.tex:257-291`).
-/

public section

namespace Papers.arxiv_2303_00580

open Cslib Cslib.BitString Cslib.Probability.PMF Finset Matrix
open scoped BigOperators Kronecker

/-! ### Bit-vector helpers and splitting equivalences -/

private theorem bitString_add_self {n : ℕ} (x : BitString n) : x + x = 0 := by
  funext i
  exact BooleanRing.add_self (x i)

private theorem bitString_add_eq_zero_iff {n : ℕ} (x y : BitString n) : x + y = 0 ↔ x = y := by
  constructor
  · intro h
    have h1 : x + y + y = 0 + y := congrArg (· + y) h
    rw [add_assoc, bitString_add_self, add_zero, zero_add] at h1
    exact h1
  · rintro rfl
    exact bitString_add_self x

private theorem bitString_add_eq_zero_iff_symm {n : ℕ} (x y : BitString n) :
    x + y = 0 ↔ y = x := by
  rw [bitString_add_eq_zero_iff, eq_comm]

/-- Support of a bit-vector `γ : BitString n` as the `Finset` of `true` coordinates. -/
def bitSupport {n : ℕ} (γ : BitString n) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ γ i = true

@[simp]
theorem mem_bitSupport {n : ℕ} (γ : BitString n) (i : Fin n) :
    i ∈ bitSupport γ ↔ γ i = true := by
  simp [bitSupport]

/-- Equivalence between `BitString n` and subsets of `Fin n`. -/
def bitSupportEquiv (n : ℕ) : BitString n ≃ Finset (Fin n) where
  toFun := bitSupport
  invFun S i := decide (i ∈ S)
  left_inv γ := by
    funext i
    simp [bitSupport]
  right_inv S := by
    ext i
    simp [bitSupport]

@[simp]
theorem bitSupportEquiv_apply {n : ℕ} (γ : BitString n) :
    bitSupportEquiv n γ = bitSupport γ := by
  rfl

/-- Concatenate two bit-vectors `x : BitString n` and `y : BitString m` into `BitString (n + m)`. -/
def bitAppend {n m : ℕ} (x : BitString n) (y : BitString m) : BitString (n + m) :=
  Fin.append x y

@[simp]
theorem bitAppend_castAdd {n m : ℕ} (x : BitString n) (y : BitString m) (i : Fin n) :
    bitAppend x y (Fin.castAdd m i) = x i := by
  simp [bitAppend, Fin.append_left]

@[simp]
theorem bitAppend_natAdd {n m : ℕ} (x : BitString n) (y : BitString m) (j : Fin m) :
    bitAppend x y (Fin.natAdd n j) = y j := by
  simp [bitAppend, Fin.append_right]

theorem bitAppend_apply {n m : ℕ} (x : BitString n) (y : BitString m) (i : Fin (n + m)) :
    bitAppend x y i = if h : i.val < n then x ⟨i.val, h⟩ else y ⟨i.val - n, by omega⟩ := by
  refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i
  · simp [bitAppend_castAdd, a.isLt]
  · simp [bitAppend_natAdd]

/-- Left prefix of a bit-vector in `BitString (n + m)`. -/
def bitLeft {n m : ℕ} (z : BitString (n + m)) : BitString n :=
  fun i ↦ z (Fin.castAdd m i)

theorem bitLeft_apply {n m : ℕ} (z : BitString (n + m)) (i : Fin n) :
    bitLeft z i = z (Fin.castAdd m i) := by
  rfl

/-- Right suffix of a bit-vector in `BitString (n + m)`. -/
def bitRight {n m : ℕ} (z : BitString (n + m)) : BitString m :=
  fun j ↦ z (Fin.natAdd n j)

theorem bitRight_apply {n m : ℕ} (z : BitString (n + m)) (j : Fin m) :
    bitRight z j = z (Fin.natAdd n j) := by
  rfl

/-- Canonical equivalence `BitString (n + m) ≃ BitString n × BitString m`. -/
def bitSplitEquiv (n m : ℕ) : BitString (n + m) ≃ BitString n × BitString m where
  toFun z := (bitLeft z, bitRight z)
  invFun p := bitAppend p.1 p.2
  left_inv z := by
    funext i
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
    · simp [bitAppend, bitLeft, Fin.append_left]
    · simp [bitAppend, bitRight, Fin.append_right]
  right_inv p := by
    rcases p with ⟨x, y⟩
    ext i
    · simp [bitAppend, bitLeft, Fin.append_left]
    · simp [bitAppend, bitRight, Fin.append_right]

@[simp]
theorem bitSplitEquiv_apply {n m : ℕ} (z : BitString (n + m)) :
    bitSplitEquiv n m z = (bitLeft z, bitRight z) := by
  rfl

@[simp]
theorem bitSplitEquiv_symm_apply {n m : ℕ} (x : BitString n) (y : BitString m) :
    (bitSplitEquiv n m).symm (x, y) = bitAppend x y := by
  rfl

@[simp]
theorem bitLeft_bitAppend {n m : ℕ} (x : BitString n) (y : BitString m) :
    bitLeft (bitAppend x y) = x := by
  funext i
  simp [bitLeft, bitAppend, Fin.append_left]

@[simp]
theorem bitRight_bitAppend {n m : ℕ} (x : BitString n) (y : BitString m) :
    bitRight (bitAppend x y) = y := by
  funext j
  simp [bitRight, bitAppend, Fin.append_right]

@[simp]
theorem bitAppend_bitLeft_bitRight {n m : ℕ} (z : BitString (n + m)) :
    bitAppend (bitLeft z) (bitRight z) = z :=
  (bitSplitEquiv n m).left_inv z

theorem dotProduct_bitAppend {n m : ℕ}
    (γ₁ x₁ : BitString n) (γ₂ x₂ : BitString m) :
    bitAppend γ₁ γ₂ ⬝ᵥ bitAppend x₁ x₂ = (γ₁ ⬝ᵥ x₁) + (γ₂ ⬝ᵥ x₂) := by
  simp only [dotProduct, Fin.sum_univ_add, bitAppend, Fin.append_left, Fin.append_right]

theorem dotProduct_bitSplit {n m : ℕ} (γ x : BitString (n + m)) :
    γ ⬝ᵥ x = (bitLeft γ ⬝ᵥ bitLeft x) + (bitRight γ ⬝ᵥ bitRight x) := by
  conv_lhs => rw [← bitAppend_bitLeft_bitRight γ, ← bitAppend_bitLeft_bitRight x]
  exact dotProduct_bitAppend _ _ _ _

/-- Equivalence between `BitString 0` and `Unit`. -/
def bitZeroEquiv : BitString 0 ≃ Unit where
  toFun _ := ()
  invFun _ := Fin.elim0
  left_inv _ := funext fun i ↦ Fin.elim0 i
  right_inv _ := rfl

/-- Equivalence between `BitString 1` and `Bool`. -/
def bitOneEquiv : BitString 1 ≃ Bool where
  toFun x := x 0
  invFun b _ := b
  left_inv x := funext fun i ↦ by fin_cases i; rfl
  right_inv _ := rfl

/-! ### Parity basis, inner product, and Walsh-Fourier transform (§2) -/

/-- Parity character $\chi_\gamma(x) = (-1)^{\gamma^\intercal x}$ on $\mathbb{F}_2^n$
(`main.tex:204`). -/
def parityChar {n : ℕ} (γ x : BitString n) : ℝ :=
  signVal (γ ⬝ᵥ x)

theorem parityChar_eq_neg_one_pow {n : ℕ} (γ x : BitString n) :
    parityChar γ x = (-1 : ℝ) ^ (γ ⬝ᵥ x).toNat :=
  signVal_eq_neg_one_pow (γ ⬝ᵥ x)

theorem parityChar_eq_ite {n : ℕ} (γ x : BitString n) :
    parityChar γ x = if γ ⬝ᵥ x then -1 else 1 := by
  unfold parityChar
  cases γ ⬝ᵥ x <;> simp

theorem parityChar_eq_chi {n : ℕ} (γ x : BitString n) :
    parityChar γ x = Cslib.BitString.chi ℝ (bitSupport γ) x := by
  rw [parityChar, Cslib.BitString.chi_eq_prod_univ]
  have hdot : ∀ (s : Finset (Fin n)),
      signVal (∑ i ∈ s, γ i * x i) =
        ∏ i ∈ s, if i ∈ bitSupport γ then (-1 : ℝ) ^ (x i).toNat else 1 := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simp [Bool.zero_eq_false]
    | cons a s ha ih =>
      rw [Finset.sum_cons, Finset.prod_cons, Bool.add_eq_xor, signVal_xor, ih]
      congr 1
      cases hga : γ a <;> cases hxa : x a <;> simp [bitSupport, hga, Bool.mul_eq_and]
  simpa [dotProduct] using hdot Finset.univ

theorem parityChar_comm {n : ℕ} (γ x : BitString n) :
    parityChar γ x = parityChar x γ := by
  simp only [parityChar, dotProduct_comm]

theorem parityChar_add_left {n : ℕ} (γ₁ γ₂ x : BitString n) :
    parityChar (γ₁ + γ₂) x = parityChar γ₁ x * parityChar γ₂ x := by
  simp only [parityChar, add_dotProduct, Bool.add_eq_xor, signVal_xor]

theorem parityChar_add_right {n : ℕ} (γ x₁ x₂ : BitString n) :
    parityChar γ (x₁ + x₂) = parityChar γ x₁ * parityChar γ x₂ := by
  simp only [parityChar, dotProduct_add, Bool.add_eq_xor, signVal_xor]

@[simp]
theorem parityChar_zero_left {n : ℕ} (x : BitString n) :
    parityChar 0 x = 1 := by
  simp [parityChar, Bool.zero_eq_false]

@[simp]
theorem parityChar_zero_right {n : ℕ} (γ : BitString n) :
    parityChar γ 0 = 1 := by
  simp [parityChar, Bool.zero_eq_false]

theorem parityChar_mul_self {n : ℕ} (γ x : BitString n) :
    parityChar γ x * parityChar γ x = 1 :=
  signVal_mul_self (γ ⬝ᵥ x)

theorem parityChar_bitAppend {n m : ℕ}
    (γ₁ x₁ : BitString n) (γ₂ x₂ : BitString m) :
    parityChar (bitAppend γ₁ γ₂) (bitAppend x₁ x₂) = parityChar γ₁ x₁ * parityChar γ₂ x₂ := by
  simp only [parityChar, dotProduct_bitAppend, Bool.add_eq_xor, signVal_xor]

theorem sum_parityChar {n : ℕ} (γ : BitString n) :
    ∑ x : BitString n, parityChar γ x = if γ = 0 then (2 : ℝ) ^ n else 0 := by
  have h := Cslib.BitString.sum_ite_dotProduct (R := ℝ) γ
  simpa [parityChar_eq_ite] using h

theorem sum_parityChar_left {n : ℕ} (x : BitString n) :
    ∑ γ : BitString n, parityChar γ x = if x = 0 then (2 : ℝ) ^ n else 0 := by
  simp_rw [parityChar_comm _ x]
  exact sum_parityChar x

/-- Normalized inner product $\langle f \mid g \rangle = 2^{-n} \sum_x f(x) g(x)$ on
pseudo-Boolean functions (`main.tex:204`). -/
noncomputable def pseudoBoolInner {n : ℕ} (f g : BitString n → ℝ) : ℝ :=
  (2 : ℝ)⁻¹ ^ n * ∑ x : BitString n, f x * g x

theorem pseudoBoolInner_eq_expect {n : ℕ} (f g : BitString n → ℝ) :
    pseudoBoolInner f g = 𝔼 x : BitString n, f x * g x := by
  rw [pseudoBoolInner, Finset.expect_eq_sum_div_card]
  simp [div_eq_inv_mul]

/-- The parity characters form an orthonormal basis under `pseudoBoolInner` (`main.tex:204`). -/
theorem pseudoBoolInner_parityChar {n : ℕ} (γ δ : BitString n) :
    pseudoBoolInner (parityChar γ) (parityChar δ) = if γ = δ then 1 else 0 := by
  rw [pseudoBoolInner]
  have hsum : ∑ x : BitString n, parityChar γ x * parityChar δ x =
      if γ + δ = 0 then (2 : ℝ) ^ n else 0 := by
    simp_rw [← parityChar_add_left]
    exact sum_parityChar (γ + δ)
  rw [hsum]
  simp only [bitString_add_eq_zero_iff]
  split_ifs
  · rw [← mul_pow]
    norm_num
  · simp

/-- Unnormalized Walsh-Fourier transform
$T_g(\gamma) = \sum_{x \in \mathbb{F}_2^n} g(x) (-1)^{\gamma^\intercal x}$ (`main.tex:207`). -/
def walshFourier {n : ℕ} (g : BitString n → ℝ) (γ : BitString n) : ℝ :=
  ∑ x : BitString n, g x * parityChar γ x

/-- Bridge between Zaccaria's unnormalized $T_g(\gamma)$ and `Cslib.BitString.fourierCoeff`. -/
theorem walshFourier_eq_two_pow_mul_fourierCoeff {n : ℕ}
    (g : BitString n → ℝ) (γ : BitString n) :
    walshFourier g γ = (2 : ℝ) ^ n * Cslib.BitString.fourierCoeff g (bitSupport γ) := by
  rw [Cslib.BitString.fourierCoeff_eq_sum, walshFourier]
  simp_rw [parityChar_eq_chi]
  have hcard : (2 : ℝ) ^ Fintype.card (Fin n) = (2 : ℝ) ^ n := by simp
  rw [hcard, mul_div_cancel₀]
  positivity

/-- Fourier expansion / inversion formula:
$g(x) = 2^{-n} \sum_{\gamma \in \mathbb{F}_2^n} T_g(\gamma) (-1)^{\gamma^\intercal x}$
(`main.tex:205`). -/
theorem walshFourier_inversion {n : ℕ} (g : BitString n → ℝ) (x : BitString n) :
    (2 : ℝ)⁻¹ ^ n * ∑ γ : BitString n, walshFourier g γ * parityChar γ x = g x := by
  simp_rw [walshFourier, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hinner : ∀ y : BitString n,
      ∑ γ : BitString n, g y * parityChar γ y * parityChar γ x =
        if y = x then g y * (2 : ℝ) ^ n else 0 := by
    intro y
    have h1 : ∀ γ : BitString n,
        g y * parityChar γ y * parityChar γ x = g y * parityChar γ (y + x) := by
      intro γ
      rw [mul_assoc, ← parityChar_add_right]
    simp_rw [h1, ← Finset.mul_sum, sum_parityChar_left, bitString_add_eq_zero_iff]
    simp
  simp_rw [hinner]
  rw [Finset.sum_ite_eq' Finset.univ x]
  simp only [Finset.mem_univ, ite_true]
  rw [← mul_assoc, mul_comm ((2 : ℝ)⁻¹ ^ n) (g x), mul_assoc, ← mul_pow]
  norm_num

/-- A pseudo-Boolean function is uniquely determined by its Walsh-Fourier transform. -/
theorem walshFourier_injective {n : ℕ} :
    Function.Injective (walshFourier (n := n)) := by
  intro f g h
  funext x
  rw [← walshFourier_inversion f x, ← walshFourier_inversion g x, h]

/-- The Walsh-Fourier transform as a linear equivalence on $\mathbb{R}^{\mathbb{F}_2^n}$. -/
noncomputable def walshFourierEquiv (n : ℕ) : (BitString n → ℝ) ≃ₗ[ℝ] (BitString n → ℝ) where
  toFun := walshFourier
  map_add' f g := by
    funext γ
    simp [walshFourier, add_mul, Finset.sum_add_distrib]
  map_smul' c f := by
    funext γ
    simp [walshFourier, mul_assoc, ← Finset.mul_sum]
  invFun T x := (2 : ℝ)⁻¹ ^ n * ∑ γ : BitString n, T γ * parityChar γ x
  left_inv f := funext (walshFourier_inversion f)
  right_inv T := by
    funext γ
    simp only [walshFourier]
    have h1 : ∀ x : BitString n,
        (2 : ℝ)⁻¹ ^ n * (∑ δ : BitString n, T δ * parityChar δ x) * parityChar γ x =
          (2 : ℝ)⁻¹ ^ n * ∑ δ : BitString n, T δ * parityChar (δ + γ) x := by
      intro x
      rw [mul_assoc, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun δ _ ↦ ?_
      rw [mul_assoc, ← parityChar_add_left]
    simp_rw [h1, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    have hinner : ∀ δ : BitString n,
        ∑ x : BitString n, T δ * parityChar (δ + γ) x =
          if δ = γ then T δ * (2 : ℝ) ^ n else 0 := by
      intro δ
      rw [← Finset.mul_sum, sum_parityChar]
      simp [bitString_add_eq_zero_iff]
    simp_rw [hinner]
    rw [Finset.sum_ite_eq' Finset.univ γ]
    simp only [Finset.mem_univ, ite_true]
    rw [← mul_assoc, mul_comm ((2 : ℝ)⁻¹ ^ n) (T γ), mul_assoc, ← mul_pow]
    norm_num

/-- Plancherel's identity in terms of normalized Fourier coefficients (`main.tex:212`). -/
theorem pseudoBoolInner_eq_dotProduct_fourierCoeff {n : ℕ}
    (f g : BitString n → ℝ) :
    pseudoBoolInner f g =
      ∑ γ : BitString n,
        Cslib.BitString.fourierCoeff f (bitSupport γ) *
          Cslib.BitString.fourierCoeff g (bitSupport γ) := by
  rw [pseudoBoolInner_eq_expect, Cslib.BitString.expect_mul_eq_sum_fourierCoeff_mul]
  exact (Fintype.sum_equiv (bitSupportEquiv n) _ _ fun _ ↦ rfl).symm

/-- Plancherel's identity for the unnormalized Walsh-Fourier vectors $T_f, T_g$:
$\langle f \mid g \rangle = 2^{-2n} (T_f \cdot T_g)$ (`main.tex:212`). -/
theorem pseudoBoolInner_eq_scale_dotProduct_walshFourier {n : ℕ}
    (f g : BitString n → ℝ) :
    pseudoBoolInner f g =
      (2 : ℝ)⁻¹ ^ (2 * n) * (walshFourier f ⬝ᵥ walshFourier g) := by
  rw [pseudoBoolInner_eq_dotProduct_fourierCoeff]
  simp only [dotProduct, walshFourier_eq_two_pow_mul_fourierCoeff]
  have h2 : (2 : ℝ)⁻¹ ^ (2 * n) * ((2 : ℝ) ^ n * (2 : ℝ) ^ n) = 1 := by
    rw [← pow_add, ← two_mul, ← mul_pow]
    norm_num
  calc
    ∑ γ : BitString n,
        Cslib.BitString.fourierCoeff f (bitSupport γ) *
          Cslib.BitString.fourierCoeff g (bitSupport γ)
      = ∑ γ : BitString n,
          (2 : ℝ)⁻¹ ^ (2 * n) *
            (((2 : ℝ) ^ n * Cslib.BitString.fourierCoeff f (bitSupport γ)) *
              ((2 : ℝ) ^ n * Cslib.BitString.fourierCoeff g (bitSupport γ))) := by
        refine Finset.sum_congr rfl fun γ _ ↦ ?_
        calc
          Cslib.BitString.fourierCoeff f (bitSupport γ) *
              Cslib.BitString.fourierCoeff g (bitSupport γ)
            = 1 * (Cslib.BitString.fourierCoeff f (bitSupport γ) *
                Cslib.BitString.fourierCoeff g (bitSupport γ)) := (one_mul _).symm
          _ = ((2 : ℝ)⁻¹ ^ (2 * n) * ((2 : ℝ) ^ n * (2 : ℝ) ^ n)) *
                (Cslib.BitString.fourierCoeff f (bitSupport γ) *
                  Cslib.BitString.fourierCoeff g (bitSupport γ)) := by rw [h2]
          _ = _ := by ring
    _ = (2 : ℝ)⁻¹ ^ (2 * n) *
          ∑ γ : BitString n,
            ((2 : ℝ) ^ n * Cslib.BitString.fourierCoeff f (bitSupport γ)) *
              ((2 : ℝ) ^ n * Cslib.BitString.fourierCoeff g (bitSupport γ)) := by
        rw [Finset.mul_sum]

/-! ### Walsh transform and correlation matrices (§2.1) -/

/-- Walsh transform matrix $\widehat{f}_{\omega,\alpha} = \sum_x (-1)^{\omega^\intercal f(x) \oplus
\alpha^\intercal x}$ of a vectorial Boolean function $f : \mathbb{F}_2^n \to \mathbb{F}_2^m$
(`main.tex:219`). -/
def walshTransform {n m : ℕ} (f : BitString n → BitString m) :
    Matrix (BitString m) (BitString n) ℝ :=
  Matrix.of fun ω α ↦ ∑ x : BitString n, parityChar ω (f x) * parityChar α x

/-- Correlation matrix $W_f = 2^{-n} \widehat{f}$ (`main.tex:221`). -/
noncomputable def corrMatrix {n m : ℕ} (f : BitString n → BitString m) :
    Matrix (BitString m) (BitString n) ℝ :=
  (2 : ℝ)⁻¹ ^ n • walshTransform f

theorem corrMatrix_apply {n m : ℕ} (f : BitString n → BitString m)
    (ω : BitString m) (α : BitString n) :
    corrMatrix f ω α =
      (2 : ℝ)⁻¹ ^ n * ∑ x : BitString n, parityChar ω (f x) * parityChar α x := by
  rfl

/-- Each row $\omega$ of $W_f$ is the normalized Fourier expansion of
$x \mapsto (-1)^{\omega^\intercal f(x)}$ (`main.tex:221`). -/
theorem corrMatrix_row_eq_fourierCoeff {n m : ℕ} (f : BitString n → BitString m)
    (ω : BitString m) (α : BitString n) :
    corrMatrix f ω α =
      Cslib.BitString.fourierCoeff (fun x ↦ parityChar ω (f x)) (bitSupport α) := by
  rw [corrMatrix_apply, Cslib.BitString.fourierCoeff_eq_sum]
  simp_rw [parityChar_eq_chi]
  simp [div_eq_inv_mul]

/-- The $0$-th row of every correlation matrix is the unit basis vector $\bra{0}$ (`δ_{0, α}`). -/
theorem corrMatrix_zero_row {n m : ℕ} (f : BitString n → BitString m) (α : BitString n) :
    corrMatrix f 0 α = if α = 0 then 1 else 0 := by
  rw [corrMatrix_apply]
  simp only [parityChar_zero_left, one_mul, sum_parityChar]
  split_ifs
  · rw [← mul_pow]
    norm_num
  · simp

/-- The correlation matrix of the identity function is the identity matrix. -/
theorem corrMatrix_id (n : ℕ) :
    corrMatrix (id : BitString n → BitString n) = 1 := by
  ext ω α
  rw [corrMatrix_apply, Matrix.one_apply]
  simp only [id_eq]
  have hsum : ∑ x : BitString n, parityChar ω x * parityChar α x =
      if ω = α then (2 : ℝ) ^ n else 0 := by
    simp_rw [← parityChar_add_left]
    rw [sum_parityChar]
    simp only [bitString_add_eq_zero_iff]
  rw [hsum]
  split_ifs
  · rw [← mul_pow]
    norm_num
  · simp

/-- Functoriality of correlation matrices: $W_{g \circ f} = W_g W_f$. -/
theorem corrMatrix_comp {n m k : ℕ}
    (g : BitString m → BitString k) (f : BitString n → BitString m) :
    corrMatrix (g ∘ f) = corrMatrix g * corrMatrix f := by
  ext ω α
  rw [Matrix.mul_apply, corrMatrix_apply]
  simp_rw [corrMatrix_apply, Function.comp_apply]
  have h1 : ∀ β : BitString m,
      ((2 : ℝ)⁻¹ ^ m * ∑ y : BitString m, parityChar ω (g y) * parityChar β y) *
        ((2 : ℝ)⁻¹ ^ n * ∑ x : BitString n, parityChar β (f x) * parityChar α x) =
      (2 : ℝ)⁻¹ ^ n * ((2 : ℝ)⁻¹ ^ m *
        ∑ x : BitString n, ∑ y : BitString m,
          parityChar ω (g y) * parityChar α x * parityChar β (y + f x)) := by
    intro β
    have hprod :
        (∑ y : BitString m, parityChar ω (g y) * parityChar β y) *
          (∑ x : BitString n, parityChar β (f x) * parityChar α x) =
        ∑ x : BitString n, ∑ y : BitString m,
          parityChar ω (g y) * parityChar α x * parityChar β (y + f x) := by
      rw [Finset.sum_mul_sum, Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
      rw [parityChar_add_right]
      ring
    calc
      ((2 : ℝ)⁻¹ ^ m * ∑ y : BitString m, parityChar ω (g y) * parityChar β y) *
          ((2 : ℝ)⁻¹ ^ n * ∑ x : BitString n, parityChar β (f x) * parityChar α x)
        = (2 : ℝ)⁻¹ ^ n * ((2 : ℝ)⁻¹ ^ m *
            ((∑ y : BitString m, parityChar ω (g y) * parityChar β y) *
              (∑ x : BitString n, parityChar β (f x) * parityChar α x))) := by ring
      _ = _ := by rw [hprod]
  simp_rw [h1, ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_comm]
  have hinner : ∀ y : BitString m,
      ∑ β : BitString m, parityChar ω (g y) * parityChar α x * parityChar β (y + f x) =
        if y = f x then parityChar ω (g y) * parityChar α x * (2 : ℝ) ^ m else 0 := by
    intro y
    rw [← Finset.mul_sum, sum_parityChar_left]
    simp [bitString_add_eq_zero_iff]
  simp_rw [hinner]
  rw [Finset.sum_ite_eq' Finset.univ (f x)]
  simp only [Finset.mem_univ, ite_true]
  rw [← mul_assoc, mul_comm ((2 : ℝ)⁻¹ ^ m), mul_assoc, ← mul_pow]
  norm_num

/-- Tensor product of vectorial Boolean functions via `bitSplitEquiv`. -/
def bitProdMap {n₁ m₁ n₂ m₂ : ℕ}
    (f : BitString n₁ → BitString m₁) (g : BitString n₂ → BitString m₂) :
    BitString (n₁ + n₂) → BitString (m₁ + m₂) :=
  fun z ↦ bitAppend (f (bitLeft z)) (g (bitRight z))

theorem bitProdMap_apply {n₁ m₁ n₂ m₂ : ℕ}
    (f : BitString n₁ → BitString m₁) (g : BitString n₂ → BitString m₂)
    (z : BitString (n₁ + n₂)) :
    bitProdMap f g z = bitAppend (f (bitLeft z)) (g (bitRight z)) := by
  rfl

/-- Correlation matrices turn parallel products of Boolean functions into Kronecker products. -/
theorem corrMatrix_bitProdMap {n₁ m₁ n₂ m₂ : ℕ}
    (f : BitString n₁ → BitString m₁) (g : BitString n₂ → BitString m₂)
    (ω₁ : BitString m₁) (ω₂ : BitString m₂) (α₁ : BitString n₁) (α₂ : BitString n₂) :
    corrMatrix (bitProdMap f g) (bitAppend ω₁ ω₂) (bitAppend α₁ α₂) =
      corrMatrix f ω₁ α₁ * corrMatrix g ω₂ α₂ := by
  rw [corrMatrix_apply, corrMatrix_apply, corrMatrix_apply]
  have hsum :
      ∑ z : BitString (n₁ + n₂),
        parityChar (bitAppend ω₁ ω₂) (bitProdMap f g z) * parityChar (bitAppend α₁ α₂) z =
      (∑ x : BitString n₁, parityChar ω₁ (f x) * parityChar α₁ x) *
        (∑ y : BitString n₂, parityChar ω₂ (g y) * parityChar α₂ y) := by
    rw [Fintype.sum_equiv (bitSplitEquiv n₁ n₂) _ (fun p ↦
        (parityChar ω₁ (f p.1) * parityChar α₁ p.1) *
          (parityChar ω₂ (g p.2) * parityChar α₂ p.2))]
    · rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
    · intro z
      simp only [bitSplitEquiv_apply, bitProdMap]
      conv_lhs =>
        rw [← bitAppend_bitLeft_bitRight z, parityChar_bitAppend, parityChar_bitAppend]
      rw [bitLeft_bitAppend, bitRight_bitAppend]
      ring
  rw [hsum, pow_add]
  ring

/-- Kronecker-matrix form of `corrMatrix_bitProdMap`. -/
theorem reindex_corrMatrix_bitProdMap {n₁ m₁ n₂ m₂ : ℕ}
    (f : BitString n₁ → BitString m₁) (g : BitString n₂ → BitString m₂) :
    Matrix.reindex (bitSplitEquiv m₁ m₂) (bitSplitEquiv n₁ n₂) (corrMatrix (bitProdMap f g)) =
      corrMatrix f ⊗ₖ corrMatrix g := by
  ext ⟨ω₁, ω₂⟩ ⟨α₁, α₂⟩
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, bitSplitEquiv_symm_apply,
    Matrix.kroneckerMap_apply]
  exact corrMatrix_bitProdMap f g ω₁ ω₂ α₁ α₂

/-- Key entry identity: $(W_f W_f^\intercal)_{\omega,\omega'} = (W_f)_{\omega + \omega', 0}$. -/
theorem corrMatrix_mul_transpose_apply {n m : ℕ} (f : BitString n → BitString m)
    (ω ω' : BitString m) :
    (corrMatrix f * (corrMatrix f)ᵀ) ω ω' = corrMatrix f (ω + ω') 0 := by
  rw [Matrix.mul_apply, corrMatrix_apply]
  simp_rw [Matrix.transpose_apply, corrMatrix_apply, parityChar_zero_left, mul_one]
  have h1 : ∀ α : BitString n,
      ((2 : ℝ)⁻¹ ^ n * ∑ x : BitString n, parityChar ω (f x) * parityChar α x) *
        ((2 : ℝ)⁻¹ ^ n * ∑ y : BitString n, parityChar ω' (f y) * parityChar α y) =
      (2 : ℝ)⁻¹ ^ n * ((2 : ℝ)⁻¹ ^ n *
        ∑ x : BitString n, ∑ y : BitString n,
          parityChar ω (f x) * parityChar ω' (f y) * parityChar α (x + y)) := by
    intro α
    have hprod :
        (∑ x : BitString n, parityChar ω (f x) * parityChar α x) *
          (∑ y : BitString n, parityChar ω' (f y) * parityChar α y) =
        ∑ x : BitString n, ∑ y : BitString n,
          parityChar ω (f x) * parityChar ω' (f y) * parityChar α (x + y) := by
      rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
      rw [parityChar_add_right]
      ring
    calc
      ((2 : ℝ)⁻¹ ^ n * ∑ x : BitString n, parityChar ω (f x) * parityChar α x) *
          ((2 : ℝ)⁻¹ ^ n * ∑ y : BitString n, parityChar ω' (f y) * parityChar α y)
        = (2 : ℝ)⁻¹ ^ n * ((2 : ℝ)⁻¹ ^ n *
            ((∑ x : BitString n, parityChar ω (f x) * parityChar α x) *
              (∑ y : BitString n, parityChar ω' (f y) * parityChar α y))) := by ring
      _ = _ := by rw [hprod]
  simp_rw [h1, ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_comm]
  have hinner : ∀ y : BitString n,
      ∑ α : BitString n, parityChar ω (f x) * parityChar ω' (f y) * parityChar α (x + y) =
        if y = x then parityChar ω (f x) * parityChar ω' (f y) * (2 : ℝ) ^ n else 0 := by
    intro y
    rw [← Finset.mul_sum, sum_parityChar_left]
    simp [bitString_add_eq_zero_iff_symm]
  simp_rw [hinner]
  rw [Finset.sum_ite_eq' Finset.univ x]
  simp only [Finset.mem_univ, ite_true, ← parityChar_add_left]
  rw [← mul_assoc, mul_comm ((2 : ℝ)⁻¹ ^ n), mul_assoc, ← mul_pow]
  norm_num

/-- A vectorial Boolean function $f : \mathbb{F}_2^n \to \mathbb{F}_2^m$ is *balanced* if every
output $y \in \mathbb{F}_2^m$ has the same number of preimages. -/
def IsBalanced {n m : ℕ} (f : BitString n → BitString m) : Prop :=
  ∀ y₁ y₂ : BitString m, #{x : BitString n | f x = y₁} = #{x : BitString n | f x = y₂}

/-- A balanced function $f : \mathbb{F}_2^n \to \mathbb{F}_2^m$ has $m \le n$ and every fiber of
cardinality $2^{n-m}$. -/
theorem isBalanced_iff_card_fiber {n m : ℕ} (f : BitString n → BitString m) :
    IsBalanced f ↔ m ≤ n ∧ ∀ y : BitString m, #{x : BitString n | f x = y} = 2 ^ (n - m) := by
  constructor
  · intro hb
    have htot : ∑ y : BitString m, #{x : BitString n | f x = y} = 2 ^ n := by
      have hcard := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (BitString n)))
        (t := (Finset.univ : Finset (BitString m))) (f := f) (fun _ _ ↦ Finset.mem_univ _)
      simpa using hcard.symm
    have hconst : ∀ y : BitString m,
        #{x : BitString n | f x = y} = #{x : BitString n | f x = 0} := fun y ↦ hb y 0
    simp_rw [hconst] at htot
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, smul_eq_mul] at htot
    have hpos : 0 < #{x : BitString n | f x = 0} := by
      by_contra h0
      push Not at h0
      have h0' : #{x : BitString n | f x = 0} = 0 := Nat.le_zero.mp h0
      rw [h0', mul_zero] at htot
      exact (pow_ne_zero n (by decide : (2 : ℕ) ≠ 0)) htot.symm
    have hle : 2 ^ m ≤ 2 ^ n := by
      calc 2 ^ m = 2 ^ m * 1 := (mul_one _).symm
        _ ≤ 2 ^ m * #{x : BitString n | f x = 0} := Nat.mul_le_mul_left _ hpos
        _ = 2 ^ n := htot
    have hmn : m ≤ n := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hle
    refine ⟨hmn, fun y ↦ ?_⟩
    rw [hconst y]
    have hmul : 2 ^ m * #{x : BitString n | f x = 0} = 2 ^ m * 2 ^ (n - m) := by
      rw [htot, ← pow_add, Nat.add_sub_of_le hmn]
    exact Nat.eq_of_mul_eq_mul_left (pow_pos (by decide : 0 < 2) m) hmul
  · rintro ⟨_, hcard⟩ y₁ y₂
    rw [hcard y₁, hcard y₂]

/-- **Orthogonality ↔ Balancedness** (`main.tex:223`):
$W_f W_f^\intercal = I$ if and only if $f$ is balanced. -/
theorem corrMatrix_mul_transpose_eq_one_iff_isBalanced {n m : ℕ}
    (f : BitString n → BitString m) :
    corrMatrix f * (corrMatrix f)ᵀ = 1 ↔ IsBalanced f := by
  have hfiber : ∀ ω : BitString m,
      corrMatrix f ω 0 =
        walshFourier
          (fun y : BitString m ↦ (2 : ℝ)⁻¹ ^ n * (#{x : BitString n | f x = y} : ℝ)) ω := by
    intro ω
    rw [corrMatrix_apply, walshFourier]
    simp_rw [parityChar_zero_left, mul_one]
    have hpart :
        ∑ x : BitString n, parityChar ω (f x) =
          ∑ y : BitString m, (#{x : BitString n | f x = y} : ℝ) * parityChar ω y := by
      have h1 := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (BitString n)))
        (t := (Finset.univ : Finset (BitString m))) (g := f) (fun _ _ ↦ Finset.mem_univ _)
        (f := fun x ↦ parityChar ω (f x))
      rw [← h1]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [Finset.sum_congr rfl (fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2])]
      simp
    rw [hpart, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    ring
  constructor
  · intro horth
    have hvanish : ∀ ω : BitString m,
        walshFourier
          (fun y : BitString m ↦ (2 : ℝ)⁻¹ ^ n * (#{x : BitString n | f x = y} : ℝ)) ω =
          walshFourier (fun _ : BitString m ↦ (2 : ℝ)⁻¹ ^ m) ω := by
      intro ω
      rw [← hfiber ω]
      have h0 := congrFun (congrFun horth ω) 0
      rw [corrMatrix_mul_transpose_apply, add_zero, Matrix.one_apply] at h0
      rw [h0]
      rw [walshFourier, ← Finset.mul_sum, sum_parityChar]
      split_ifs
      · rw [← mul_pow]
        norm_num
      · simp
    have hfun := walshFourier_injective (funext hvanish)
    intro y₁ y₂
    have hy₁ := congrFun hfun y₁
    have hy₂ := congrFun hfun y₂
    have heq : (#{x : BitString n | f x = y₁} : ℝ) = (#{x : BitString n | f x = y₂} : ℝ) := by
      have hpos : (2 : ℝ)⁻¹ ^ n ≠ 0 := by positivity
      exact mul_left_cancel₀ hpos (hy₁.trans hy₂.symm)
    exact_mod_cast heq
  · intro hb
    obtain ⟨hmn, hcard⟩ := (isBalanced_iff_card_fiber f).mp hb
    ext ω ω'
    rw [corrMatrix_mul_transpose_apply, Matrix.one_apply, hfiber]
    have hconst :
        (fun y : BitString m ↦ (2 : ℝ)⁻¹ ^ n * (#{x : BitString n | f x = y} : ℝ)) =
        fun _ ↦ (2 : ℝ)⁻¹ ^ m := by
      funext y
      rw [hcard y, Nat.cast_pow, Nat.cast_ofNat]
      have hn : (2 : ℝ)⁻¹ ^ n = (2 : ℝ)⁻¹ ^ m * (2 : ℝ)⁻¹ ^ (n - m) := by
        rw [← pow_add, Nat.add_sub_of_le hmn]
      rw [hn, mul_assoc, ← mul_pow]
      norm_num
    rw [hconst, walshFourier, ← Finset.mul_sum, sum_parityChar]
    simp only [bitString_add_eq_zero_iff]
    split_ifs
    · rw [← mul_pow]
      norm_num
    · simp

/-- For square maps $f : \mathbb{F}_2^n \to \mathbb{F}_2^n$, balancedness is bijectivity. -/
theorem isBalanced_iff_bijective {n : ℕ} (f : BitString n → BitString n) :
    IsBalanced f ↔ Function.Bijective f := by
  rw [isBalanced_iff_card_fiber]
  constructor
  · rintro ⟨_, hcard⟩
    refine (Fintype.bijective_iff_surjective_and_card f).mpr ⟨fun y ↦ ?_, rfl⟩
    have h1 : #{x : BitString n | f x = y} = 1 := by simpa using hcard y
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < #{x : BitString n | f x = y})
    exact ⟨x, (Finset.mem_filter.mp hx).2⟩
  · intro hbij
    refine ⟨le_rfl, fun y ↦ ?_⟩
    obtain ⟨x₀, hx₀⟩ := hbij.2 y
    have hfilt : Finset.univ.filter (fun x ↦ f x = y) = {x₀} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h ↦ hbij.1 (h.trans hx₀.symm), fun h ↦ h ▸ hx₀⟩
    simp [hfilt]

/-- Pushforward of a real-valued function along `f : BitString n → BitString m`. -/
def pushforwardDist {n m : ℕ} (f : BitString n → BitString m)
    (p : BitString n → ℝ) (y : BitString m) : ℝ :=
  ∑ x : BitString n, if f x = y then p x else 0

/-- **Walsh transform as a map** (`main.tex:267`, general pseudo-Boolean form):
$W_f T_p = T_{f_* p}$. -/
theorem corrMatrix_mulVec_walshFourier {n m : ℕ} (f : BitString n → BitString m)
    (p : BitString n → ℝ) :
    corrMatrix f *ᵥ walshFourier p = walshFourier (pushforwardDist f p) := by
  funext ω
  simp only [Matrix.mulVec, dotProduct, corrMatrix_apply, walshFourier, pushforwardDist]
  have h1 : ∀ α : BitString n,
      ((2 : ℝ)⁻¹ ^ n * ∑ x : BitString n, parityChar ω (f x) * parityChar α x) *
        (∑ x' : BitString n, p x' * parityChar α x') =
      (2 : ℝ)⁻¹ ^ n * ∑ x : BitString n, ∑ x' : BitString n,
        p x' * parityChar ω (f x) * parityChar α (x + x') := by
    intro α
    rw [mul_assoc, Finset.sum_mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun x' _ ↦ ?_
    rw [parityChar_add_right]
    ring
  simp_rw [h1, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner : ∀ x : BitString n,
      ∑ α : BitString n, ∑ x' : BitString n,
        p x' * parityChar ω (f x) * parityChar α (x + x') =
      p x * parityChar ω (f x) * (2 : ℝ) ^ n := by
    intro x
    rw [Finset.sum_comm]
    have h2 : ∀ x' : BitString n,
        ∑ α : BitString n, p x' * parityChar ω (f x) * parityChar α (x + x') =
          if x' = x then p x' * parityChar ω (f x) * (2 : ℝ) ^ n else 0 := by
      intro x'
      rw [← Finset.mul_sum, sum_parityChar_left]
      simp [bitString_add_eq_zero_iff_symm]
    simp_rw [h2]
    rw [Finset.sum_ite_eq' Finset.univ x]
    simp
  simp_rw [hinner]
  rw [← Finset.sum_mul, mul_comm ((2 : ℝ)⁻¹ ^ n), mul_assoc, mul_comm ((2 : ℝ) ^ n),
    ← mul_pow]
  norm_num
  have hrhs :
      ∑ y : BitString m, (∑ x : BitString n, if f x = y then p x else 0) * parityChar ω y =
      ∑ x : BitString n, p x * parityChar ω (f x) := by
    simp_rw [Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_ite_eq Finset.univ (f x)]
    simp
  exact hrhs.symm

/-- Correlation matrices uniquely determine their underlying Boolean functions. -/
theorem corrMatrix_injective {n m : ℕ} :
    Function.Injective (corrMatrix (n := n) (m := m)) := by
  intro f g h
  funext x
  let δx : BitString n → ℝ := fun u ↦ if u = x then 1 else 0
  have hpush : pushforwardDist f δx = pushforwardDist g δx := by
    apply walshFourier_injective
    rw [← corrMatrix_mulVec_walshFourier f δx, ← corrMatrix_mulVec_walshFourier g δx, h]
  have hval := congrFun hpush (f x)
  have hL : pushforwardDist f δx (f x) = 1 := by
    simp only [pushforwardDist, δx]
    rw [Finset.sum_eq_single x]
    · simp
    · intro u _ hux
      simp [hux]
    · intro hx
      exact absurd (Finset.mem_univ x) hx
  have hR : pushforwardDist g δx (f x) = if g x = f x then 1 else 0 := by
    simp only [pushforwardDist, δx]
    rw [Finset.sum_eq_single x]
    · simp
    · intro u _ hux
      simp [hux]
    · intro hx
      exact absurd (Finset.mem_univ x) hx
  rw [hL, hR] at hval
  by_contra hne
  have hne' : g x ≠ f x := fun heq ↦ hne heq.symm
  simp [hne'] at hval

/-- For square $f : \mathbb{F}_2^n \to \mathbb{F}_2^n$, `IsUnit (corrMatrix f)` iff `f` is
bijective. -/
theorem corrMatrix_isUnit_iff_bijective {n : ℕ} (f : BitString n → BitString n) :
    IsUnit (corrMatrix f) ↔ Function.Bijective f := by
  constructor
  · intro hu
    refine (Fintype.bijective_iff_injective_and_card f).mpr ⟨fun x₁ x₂ hfx ↦ ?_, rfl⟩
    let δ₁ : BitString n → ℝ := fun u ↦ if u = x₁ then 1 else 0
    let δ₂ : BitString n → ℝ := fun u ↦ if u = x₂ then 1 else 0
    have hpush : pushforwardDist f δ₁ = pushforwardDist f δ₂ := by
      funext y
      simp only [pushforwardDist, δ₁, δ₂]
      rw [Finset.sum_eq_single x₁ (fun u _ hux ↦ by simp [hux])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      rw [Finset.sum_eq_single x₂ (fun u _ hux ↦ by simp [hux])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp [hfx]
    have hmul : corrMatrix f *ᵥ walshFourier δ₁ = corrMatrix f *ᵥ walshFourier δ₂ := by
      rw [corrMatrix_mulVec_walshFourier, corrMatrix_mulVec_walshFourier, hpush]
    obtain ⟨U, hU⟩ := hu
    have hT : walshFourier δ₁ = walshFourier δ₂ := by
      have := congrArg (U⁻¹.val *ᵥ ·) hmul
      simp only [← hU, Matrix.mulVec_mulVec] at this
      have hinv : U⁻¹.val * U.val = 1 := Units.inv_mul U
      simpa [hinv] using this
    have hδ : δ₁ = δ₂ := walshFourier_injective hT
    have h1 := congrFun hδ x₁
    by_contra hne
    simp [δ₁, δ₂, hne] at h1
  · intro hbij
    have horth : corrMatrix f * (corrMatrix f)ᵀ = 1 :=
      (corrMatrix_mul_transpose_eq_one_iff_isBalanced f).mpr
        ((isBalanced_iff_bijective f).mpr hbij)
    have hdet : (corrMatrix f).det * (corrMatrix f)ᵀ.det = 1 := by
      rw [← Matrix.det_mul, horth, Matrix.det_one]
    exact (Matrix.isUnit_iff_isUnit_det _).mpr
      (isUnit_iff_exists_inv.mpr ⟨(corrMatrix f)ᵀ.det, hdet⟩)

/-- **Orthogonal ↔ Invertible** (`main.tex:224`):
for square correlation matrices $W_f$, $W_f W_f^\intercal = I$ iff $W_f$ is invertible. -/
theorem corrMatrix_orthogonal_iff_isUnit {n : ℕ} (f : BitString n → BitString n) :
    corrMatrix f * (corrMatrix f)ᵀ = 1 ↔ IsUnit (corrMatrix f) := by
  rw [corrMatrix_mul_transpose_eq_one_iff_isBalanced, isBalanced_iff_bijective,
    corrMatrix_isUnit_iff_bijective]

/-- Membership in Mathlib's `Matrix.orthogonalGroup` is also equivalent to invertibility. -/
theorem corrMatrix_mem_orthogonalGroup_iff_isUnit {n : ℕ} (f : BitString n → BitString n) :
    corrMatrix f ∈ Matrix.orthogonalGroup (BitString n) ℝ ↔ IsUnit (corrMatrix f) := by
  rw [Matrix.mem_orthogonalGroup_iff, corrMatrix_orthogonal_iff_isUnit]

/-- Correlation matrix of a linear map $x \mapsto M x$ over `Bool`:
$(W_{x \mapsto Mx})_{\omega, \alpha} = \delta_{M^\intercal \omega, \alpha}$ (`main.tex:227`). -/
theorem corrMatrix_mulVec {n m : ℕ} (M : Matrix (Fin m) (Fin n) Bool)
    (ω : BitString m) (α : BitString n) :
    corrMatrix (fun x ↦ M *ᵥ x) ω α = if Mᵀ *ᵥ ω = α then 1 else 0 := by
  rw [corrMatrix_apply]
  have hdot : ∀ x : BitString n,
      parityChar ω (M *ᵥ x) * parityChar α x = parityChar (Mᵀ *ᵥ ω + α) x := by
    intro x
    rw [parityChar_add_left]
    congr 1
    simp only [parityChar, Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
  simp_rw [hdot, sum_parityChar, bitString_add_eq_zero_iff]
  split_ifs
  · rw [← mul_pow]
    norm_num
  · simp

/-- Apply a `(ZMod 2)`-matrix `M` to a bit-vector via `Cslib.BitString.toZModSpace`. -/
def zmodMulVec {n m : ℕ} (M : Matrix (Fin m) (Fin n) (ZMod 2)) (x : BitString n) : BitString m :=
  (toZModSpace (Fin m)).symm (M *ᵥ toZModSpace (Fin n) x)

/-- **Linear map formula over $\mathbb{F}_2 = \mathrm{ZMod}\, 2$** (`main.tex:227`):
for an invertible $n \times n$ matrix $M$ over $\mathrm{ZMod}\, 2$,
$(W_{x \mapsto Mx})_{i,j} = \delta_{i, (M^{-1})^\intercal j}$. -/
theorem corrMatrix_zmodMulVec_inv {n : ℕ} (M : Matrix (Fin n) (Fin n) (ZMod 2))
    (hM : IsUnit M) (i j : BitString n) :
    corrMatrix (zmodMulVec M) i j =
      if i = zmodMulVec M⁻¹ᵀ j then 1 else 0 := by
  let MB : Matrix (Fin n) (Fin n) Bool := M.map bitEquiv
  have hfun : zmodMulVec M = fun x ↦ MB *ᵥ x := by
    funext x k
    simp only [zmodMulVec, toZModSpace_symm_apply, Matrix.mulVec, dotProduct, MB,
      Matrix.map_apply, map_sum, map_mul, toZModSpace_apply, RingEquiv.apply_symm_apply]
  rw [hfun, corrMatrix_mulVec]
  have hiff : MBᵀ *ᵥ i = j ↔ i = zmodMulVec M⁻¹ᵀ j := by
    have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM
    have hM_mul : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M hdet
    have hM_mul' : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hdet
    have hT_mul : M⁻¹ᵀ * Mᵀ = 1 := by
      rw [← Matrix.transpose_mul, hM_mul', Matrix.transpose_one]
    have hT_mul' : Mᵀ * M⁻¹ᵀ = 1 := by
      rw [← Matrix.transpose_mul, hM_mul, Matrix.transpose_one]
    have hMBT : ∀ v : BitString n,
        toZModSpace (Fin n) (MBᵀ *ᵥ v) = Mᵀ *ᵥ toZModSpace (Fin n) v := by
      intro v
      funext k
      simp only [toZModSpace_apply, Matrix.mulVec, dotProduct, MB, Matrix.transpose_apply,
        Matrix.map_apply, map_sum, map_mul, RingEquiv.symm_apply_apply]
    constructor
    · intro h
      have h1 : Mᵀ *ᵥ toZModSpace (Fin n) i = toZModSpace (Fin n) j := by
        rw [← hMBT i, h]
      have h2 := congrArg (M⁻¹ᵀ *ᵥ ·) h1
      rw [Matrix.mulVec_mulVec, hT_mul, Matrix.one_mulVec] at h2
      have h3 := congrArg (toZModSpace (Fin n)).symm h2
      rw [LinearEquiv.symm_apply_apply] at h3
      exact h3
    · intro h
      apply (toZModSpace (Fin n)).injective
      rw [hMBT, h]
      simp only [zmodMulVec, LinearEquiv.apply_symm_apply, Matrix.mulVec_mulVec, hT_mul',
        Matrix.one_mulVec]
  simp only [hiff]

/-! ### Bit-vector probability distributions (§2.2) and Markov kernels (§2.3) -/

/-- View a `PMF (BitString n)` as a real-valued pseudo-Boolean function. -/
noncomputable def pmfToReal {n : ℕ} (p : PMF (BitString n)) : BitString n → ℝ :=
  fun x ↦ (p x).toReal

theorem pmfToReal_injective {n : ℕ} :
    Function.Injective (pmfToReal (n := n)) := by
  intro p q h
  ext x
  have hx := congrFun h x
  exact (ENNReal.toReal_eq_toReal_iff' (p.apply_ne_top x) (q.apply_ne_top x)).mp hx

theorem walshFourier_pmfToReal_zero {n : ℕ} (p : PMF (BitString n)) :
    walshFourier (pmfToReal p) 0 = 1 := by
  simp [walshFourier, pmfToReal, Cslib.Probability.PMF.sum_toReal]

/-- Real-valued 1-bit Bernoulli($a$) pseudo-Boolean distribution (`main.tex:234`). -/
def bernoulliDist (a : ℝ) : BitString 1 → ℝ :=
  fun x ↦ if x 0 = false then 1 - a else a

/-- Fourier transform of a 1-bit Bernoulli($a$) distribution:
$T_{p_X}(0) = 1$, $T_{p_X}(1) = 1 - 2a$ (`main.tex:235`). -/
theorem walshFourier_bernoulliDist (a : ℝ) (γ : BitString 1) :
    walshFourier (bernoulliDist a) γ = if γ 0 = false then 1 else 1 - 2 * a := by
  rw [walshFourier]
  have hsum :
      ∑ x : BitString 1, bernoulliDist a x * parityChar γ x =
        bernoulliDist a (fun _ ↦ false) * parityChar γ (fun _ ↦ false) +
          bernoulliDist a (fun _ ↦ true) * parityChar γ (fun _ ↦ true) := by
    rw [Fintype.sum_equiv bitOneEquiv _ (fun b ↦
      bernoulliDist a (bitOneEquiv.symm b) * parityChar γ (bitOneEquiv.symm b))
      (fun x ↦ by simp)]
    simp only [Fintype.sum_bool, bitOneEquiv, Equiv.coe_fn_symm_mk]
    ring
  rw [hsum]
  have hγ : γ = fun _ ↦ γ 0 := funext fun i ↦ by fin_cases i; rfl
  rw [hγ]
  cases h : γ 0
  · simp [bernoulliDist, parityChar, dotProduct, Bool.mul_eq_and]
  · simp [bernoulliDist, parityChar, dotProduct, Bool.mul_eq_and]
    ring

/-- 1-bit uniform distribution as `PMF (BitString 1)` (`eq:unif`, `main.tex:241`). -/
noncomputable def uniformBitPMF : PMF (BitString 1) :=
  uniformOfFintype (BitString 1)

theorem pmfToReal_uniformBitPMF :
    pmfToReal uniformBitPMF = bernoulliDist (1 / 2) := by
  funext x
  simp only [pmfToReal, uniformBitPMF, uniformOfFintype_apply, bernoulliDist]
  have hcard : Fintype.card (BitString 1) = 2 := by simp
  rw [hcard]
  cases x 0 <;> norm_num

/-- Fourier transform of a uniformly random bit is $[1, 0]^\intercal$
(`eq:unif`, `main.tex:241`). -/
theorem walshFourier_uniformBit (γ : BitString 1) :
    walshFourier (pmfToReal uniformBitPMF) γ = if γ 0 = false then 1 else 0 := by
  rw [pmfToReal_uniformBitPMF, walshFourier_bernoulliDist]
  cases γ 0 <;> norm_num

/-- Fourier transform of the $n$-bit uniform distribution is $\delta_{\gamma, 0}$. -/
theorem walshFourier_uniform {n : ℕ} (γ : BitString n) :
    walshFourier (pmfToReal (uniformOfFintype (BitString n))) γ =
      if γ = 0 then 1 else 0 := by
  rw [walshFourier]
  have hc : ∀ x : BitString n, pmfToReal (uniformOfFintype (BitString n)) x = (2 : ℝ)⁻¹ ^ n := by
    intro x; simp [pmfToReal, uniformOfFintype_apply, inv_pow]
  simp_rw [hc, ← Finset.mul_sum, sum_parityChar]
  split_ifs
  · rw [← mul_pow]; norm_num
  · simp

/-- Fourier transform of a point-mass distribution `PMF.pure x` is `parityChar γ x`. -/
theorem walshFourier_pure {n : ℕ} (x γ : BitString n) :
    walshFourier (pmfToReal (PMF.pure x)) γ = parityChar γ x := by
  rw [walshFourier, Finset.sum_eq_single x]
  · simp [pmfToReal]
  · intro y _ hy; simp [pmfToReal, hy]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Fourier transform of a fixed deterministic bit $x = s$ is $[1, (-1)^s]^\intercal$
(`main.tex:247`). -/
theorem walshFourier_pureBit (s : Bool) (γ : BitString 1) :
    walshFourier (pmfToReal (PMF.pure (fun _ : Fin 1 ↦ s))) γ =
      if γ 0 = false then 1 else signVal s := by
  rw [walshFourier]
  rw [Finset.sum_eq_single (fun _ : Fin 1 ↦ s)]
  · simp only [pmfToReal, PMF.pure_apply_self, ENNReal.toReal_one, one_mul, parityChar,
      dotProduct, Fin.sum_univ_one]
    cases γ 0 <;> simp [Bool.mul_eq_and]
  · intro x _ hx
    simp [pmfToReal, PMF.pure_apply_of_ne _ _ hx]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Independent product of two pseudo-Boolean functions $p_{X,Y}(x, y) = p_X(x) p_Y(y)$
(`main.tex:250`). -/
def indepProdDist {n m : ℕ} (p : BitString n → ℝ) (q : BitString m → ℝ) :
    BitString (n + m) → ℝ :=
  fun z ↦ p (bitLeft z) * q (bitRight z)

theorem indepProdDist_apply {n m : ℕ} (p : BitString n → ℝ) (q : BitString m → ℝ)
    (z : BitString (n + m)) :
    indepProdDist p q z = p (bitLeft z) * q (bitRight z) := by
  rfl

/-- Independent product of two bit-vector PMFs (`main.tex:250`). -/
noncomputable def indepProdPMF {n m : ℕ} (p : PMF (BitString n)) (q : PMF (BitString m)) :
    PMF (BitString (n + m)) :=
  p.bind fun x ↦ q.map fun y ↦ bitAppend x y

theorem indepProdPMF_eq_bind {n m : ℕ} (p : PMF (BitString n)) (q : PMF (BitString m)) :
    indepProdPMF p q = p.bind fun x ↦ q.map fun y ↦ bitAppend x y := by
  rfl

theorem pmfToReal_indepProdPMF {n m : ℕ}
    (p : PMF (BitString n)) (q : PMF (BitString m)) :
    pmfToReal (indepProdPMF p q) = indepProdDist (pmfToReal p) (pmfToReal q) := by
  funext z
  simp only [pmfToReal, indepProdPMF, indepProdDist, Cslib.Probability.PMF.bind_apply_toReal]
  rw [Finset.sum_eq_single (bitLeft z)]
  · congr 1
    rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single (bitRight z)]
    · simp
    · intro y _ hy
      have hne : z ≠ bitAppend (bitLeft z) y := by
        intro h
        apply hy
        have := congrArg bitRight h
        simpa using this.symm
      simp [hne]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · intro x _ hx
    have hzero : (q.map fun y ↦ bitAppend x y) z = 0 := by
      rw [PMF.map_apply, tsum_fintype]
      refine Finset.sum_eq_zero fun y _ ↦ ?_
      have hne : z ≠ bitAppend x y := by
        intro h
        apply hx
        have := congrArg bitLeft h
        simpa using this.symm
      simp [hne]
    simp [hzero]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- **Product distribution Fourier transform** (`eq:joint`, `main.tex:252`):
$T_{p_X \cdot p_Y}(\gamma, \zeta) = T_{p_X}(\gamma) T_{p_Y}(\zeta)$. -/
theorem walshFourier_indepProd {n m : ℕ}
    (p : BitString n → ℝ) (q : BitString m → ℝ)
    (γ : BitString n) (ζ : BitString m) :
    walshFourier (indepProdDist p q) (bitAppend γ ζ) =
      walshFourier p γ * walshFourier q ζ := by
  rw [walshFourier, walshFourier, walshFourier]
  rw [Fintype.sum_equiv (bitSplitEquiv n m) _ (fun u ↦
      (p u.1 * parityChar γ u.1) * (q u.2 * parityChar ζ u.2))]
  · rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  · intro z
    simp only [indepProdDist, bitSplitEquiv_apply]
    conv_lhs => rw [← bitAppend_bitLeft_bitRight z, parityChar_bitAppend]
    rw [bitLeft_bitAppend, bitRight_bitAppend]
    ring

/-- Explicit Fourier expansion of a joint independent distribution (`eq:joint`, `main.tex:252`). -/
theorem indepProdDist_expansion {n m : ℕ}
    (p : BitString n → ℝ) (q : BitString m → ℝ)
    (x : BitString n) (y : BitString m) :
    indepProdDist p q (bitAppend x y) =
      (2 : ℝ)⁻¹ ^ (n + m) *
        ∑ γ : BitString n, ∑ ζ : BitString m,
          walshFourier p γ * walshFourier q ζ * parityChar γ x * parityChar ζ y := by
  rw [← walshFourier_inversion (indepProdDist p q) (bitAppend x y)]
  congr 1
  rw [Fintype.sum_equiv (bitSplitEquiv n m) _ (fun u ↦
      walshFourier p u.1 * walshFourier q u.2 * parityChar u.1 x * parityChar u.2 y)]
  · rw [Fintype.sum_prod_type]
  · intro ω
    simp only [bitSplitEquiv_apply]
    conv_lhs =>
      rw [← bitAppend_bitLeft_bitRight ω, walshFourier_indepProd, parityChar_bitAppend]
    ring

/-- Pushforward of a `PMF` matches `pushforwardDist` on `pmfToReal`. -/
theorem pmfToReal_map {n m : ℕ} (f : BitString n → BitString m) (p : PMF (BitString n)) :
    pmfToReal (p.map f) = pushforwardDist f (pmfToReal p) := by
  funext y
  simp only [pmfToReal, pushforwardDist, PMF.map_apply, tsum_fintype]
  rw [ENNReal.toReal_sum (fun x _ ↦ by split_ifs <;> simp [p.apply_ne_top])]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases h : y = f x
  · subst h; simp
  · have h' : f x ≠ y := fun heq ↦ h heq.symm
    simp [h, h']

/-- **Walsh transform as a map on `PMF`s** (`main.tex:267`):
for $Y = f(X)$, $W_f T_{p_X} = T_{p_Y}$. -/
theorem corrMatrix_mulVec_walshFourier_pmf {n m : ℕ}
    (f : BitString n → BitString m) (p : PMF (BitString n)) :
    corrMatrix f *ᵥ walshFourier (pmfToReal p) = walshFourier (pmfToReal (p.map f)) := by
  rw [pmfToReal_map, corrMatrix_mulVec_walshFourier]

/-! ### Markov-kernel correlation matrices -/

/-- Correlation matrix $W_K$ of a Markov kernel
$K : \mathbb{F}_2^n \to \mathrm{PMF}(\mathbb{F}_2^m)$, extending deterministic
correlation matrices. -/
noncomputable def kernelCorrMatrix {n m : ℕ} (K : BitString n → PMF (BitString m)) :
    Matrix (BitString m) (BitString n) ℝ :=
  Matrix.of fun ω α ↦
    (2 : ℝ)⁻¹ ^ n * ∑ x : BitString n, walshFourier (pmfToReal (K x)) ω * parityChar α x

theorem kernelCorrMatrix_apply {n m : ℕ} (K : BitString n → PMF (BitString m))
    (ω : BitString m) (α : BitString n) :
    kernelCorrMatrix K ω α =
      (2 : ℝ)⁻¹ ^ n * ∑ x : BitString n, walshFourier (pmfToReal (K x)) ω * parityChar α x := by
  rfl

/-- For deterministic kernels `PMF.pure ∘ f`, `kernelCorrMatrix` reduces to `corrMatrix f`. -/
theorem kernelCorrMatrix_pure {n m : ℕ} (f : BitString n → BitString m) :
    kernelCorrMatrix (fun x ↦ PMF.pure (f x)) = corrMatrix f := by
  ext ω α
  rw [kernelCorrMatrix_apply, corrMatrix_apply]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  congr 1
  rw [walshFourier, Finset.sum_eq_single (f x)]
  · simp [pmfToReal]
  · intro y _ hy
    simp [pmfToReal, PMF.pure_apply_of_ne _ _ hy]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The $0$-th row of every Markov-kernel correlation matrix is $\bra{0}$. -/
theorem kernelCorrMatrix_zero_row {n m : ℕ} (K : BitString n → PMF (BitString m))
    (α : BitString n) :
    kernelCorrMatrix K 0 α = if α = 0 then 1 else 0 := by
  rw [kernelCorrMatrix_apply]
  simp_rw [walshFourier_pmfToReal_zero, one_mul]
  rw [sum_parityChar]
  split_ifs
  · rw [← mul_pow]
    norm_num
  · simp

/-- Action of a Markov-kernel correlation matrix on input distributions:
$W_K T_{p_X} = T_{p_X.\mathrm{bind}\, K}$. -/
theorem kernelCorrMatrix_mulVec_walshFourier {n m : ℕ}
    (K : BitString n → PMF (BitString m)) (p : PMF (BitString n)) :
    kernelCorrMatrix K *ᵥ walshFourier (pmfToReal p) =
      walshFourier (pmfToReal (p.bind K)) := by
  funext ω
  simp only [Matrix.mulVec, dotProduct, kernelCorrMatrix_apply]
  have h1 : ∀ α : BitString n,
      ((2 : ℝ)⁻¹ ^ n * ∑ x : BitString n, walshFourier (pmfToReal (K x)) ω * parityChar α x) *
        (∑ x' : BitString n, pmfToReal p x' * parityChar α x') =
      (2 : ℝ)⁻¹ ^ n * ∑ x : BitString n, ∑ x' : BitString n,
        pmfToReal p x' * walshFourier (pmfToReal (K x)) ω * parityChar α (x + x') := by
    intro α
    rw [mul_assoc, Finset.sum_mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun x' _ ↦ ?_
    rw [parityChar_add_right]
    ring
  simp_rw [walshFourier] at h1 ⊢
  simp_rw [h1, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner : ∀ x : BitString n,
      ∑ α : BitString n, ∑ x' : BitString n,
        pmfToReal p x' * (∑ y : BitString m, pmfToReal (K x) y * parityChar ω y) *
          parityChar α (x + x') =
      pmfToReal p x * (∑ y : BitString m, pmfToReal (K x) y * parityChar ω y) *
        (2 : ℝ) ^ n := by
    intro x
    rw [Finset.sum_comm]
    have h2 : ∀ x' : BitString n,
        ∑ α : BitString n,
          pmfToReal p x' * (∑ y : BitString m, pmfToReal (K x) y * parityChar ω y) *
            parityChar α (x + x') =
        if x' = x then
          pmfToReal p x' * (∑ y : BitString m, pmfToReal (K x) y * parityChar ω y) * (2 : ℝ) ^ n
        else 0 := by
      intro x'
      rw [← Finset.mul_sum, sum_parityChar_left]
      simp [bitString_add_eq_zero_iff_symm]
    simp_rw [h2]
    rw [Finset.sum_ite_eq' Finset.univ x]
    simp
  simp_rw [hinner]
  rw [← Finset.sum_mul, mul_comm ((2 : ℝ)⁻¹ ^ n), mul_assoc, mul_comm ((2 : ℝ) ^ n),
    ← mul_pow]
  norm_num
  have hrhs :
      ∑ y : BitString m, pmfToReal (p.bind K) y * parityChar ω y =
        ∑ x : BitString n,
          pmfToReal p x * ∑ y : BitString m, pmfToReal (K x) y * parityChar ω y := by
    simp only [pmfToReal, Cslib.Probability.PMF.bind_apply_toReal, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    ring
  exact hrhs.symm

/-- Kleisli composition of Markov kernels corresponds to matrix multiplication of correlation
matrices. -/
theorem kernelCorrMatrix_comp {n m k : ℕ}
    (K₂ : BitString m → PMF (BitString k)) (K₁ : BitString n → PMF (BitString m)) :
    kernelCorrMatrix (fun x ↦ (K₁ x).bind K₂) = kernelCorrMatrix K₂ * kernelCorrMatrix K₁ := by
  ext ω α
  rw [Matrix.mul_apply, kernelCorrMatrix_apply]
  have hrow : ∀ x : BitString n,
      walshFourier (pmfToReal ((K₁ x).bind K₂)) ω =
        (kernelCorrMatrix K₂ *ᵥ walshFourier (pmfToReal (K₁ x))) ω := fun x ↦
    (congrFun (kernelCorrMatrix_mulVec_walshFourier K₂ (K₁ x)) ω).symm
  simp_rw [hrow, Matrix.mulVec, dotProduct]
  calc
    (2 : ℝ)⁻¹ ^ n *
        ∑ x : BitString n,
          (∑ β : BitString m, kernelCorrMatrix K₂ ω β * walshFourier (pmfToReal (K₁ x)) β) *
            parityChar α x
      = ∑ β : BitString m,
          kernelCorrMatrix K₂ ω β *
            ((2 : ℝ)⁻¹ ^ n *
              ∑ x : BitString n, walshFourier (pmfToReal (K₁ x)) β * parityChar α x) := by
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun β _ ↦ ?_
        simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        ring
    _ = ∑ β : BitString m, kernelCorrMatrix K₂ ω β * kernelCorrMatrix K₁ β α := rfl

/-- Tensor product of Markov kernels. -/
noncomputable def kernelTensor {n₁ m₁ n₂ m₂ : ℕ}
    (K₁ : BitString n₁ → PMF (BitString m₁))
    (K₂ : BitString n₂ → PMF (BitString m₂)) :
    BitString (n₁ + n₂) → PMF (BitString (m₁ + m₂)) :=
  fun z ↦ indepProdPMF (K₁ (bitLeft z)) (K₂ (bitRight z))

theorem kernelTensor_apply {n₁ m₁ n₂ m₂ : ℕ}
    (K₁ : BitString n₁ → PMF (BitString m₁))
    (K₂ : BitString n₂ → PMF (BitString m₂)) (z : BitString (n₁ + n₂)) :
    kernelTensor K₁ K₂ z = indepProdPMF (K₁ (bitLeft z)) (K₂ (bitRight z)) := by
  rfl

/-- Tensor product of Markov kernels corresponds to the Kronecker product of correlation
matrices. -/
theorem kernelCorrMatrix_tensor {n₁ m₁ n₂ m₂ : ℕ}
    (K₁ : BitString n₁ → PMF (BitString m₁))
    (K₂ : BitString n₂ → PMF (BitString m₂))
    (ω₁ : BitString m₁) (ω₂ : BitString m₂) (α₁ : BitString n₁) (α₂ : BitString n₂) :
    kernelCorrMatrix (kernelTensor K₁ K₂) (bitAppend ω₁ ω₂) (bitAppend α₁ α₂) =
      kernelCorrMatrix K₁ ω₁ α₁ * kernelCorrMatrix K₂ ω₂ α₂ := by
  rw [kernelCorrMatrix_apply, kernelCorrMatrix_apply, kernelCorrMatrix_apply]
  have hsum :
      ∑ z : BitString (n₁ + n₂),
        walshFourier (pmfToReal (kernelTensor K₁ K₂ z)) (bitAppend ω₁ ω₂) *
          parityChar (bitAppend α₁ α₂) z =
      (∑ x : BitString n₁, walshFourier (pmfToReal (K₁ x)) ω₁ * parityChar α₁ x) *
        (∑ y : BitString n₂, walshFourier (pmfToReal (K₂ y)) ω₂ * parityChar α₂ y) := by
    rw [Fintype.sum_equiv (bitSplitEquiv n₁ n₂) _ (fun p ↦
        (walshFourier (pmfToReal (K₁ p.1)) ω₁ * parityChar α₁ p.1) *
          (walshFourier (pmfToReal (K₂ p.2)) ω₂ * parityChar α₂ p.2))]
    · rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
    · intro z
      simp only [kernelTensor, bitSplitEquiv_apply, pmfToReal_indepProdPMF,
        walshFourier_indepProd]
      conv_lhs => rw [← bitAppend_bitLeft_bitRight z, parityChar_bitAppend]
      rw [bitLeft_bitAppend, bitRight_bitAppend]
      ring
  rw [hsum, pow_add]
  ring

/-- Markov-kernel correlation matrices uniquely determine their kernels. -/
theorem kernelCorrMatrix_injective {n m : ℕ} :
    Function.Injective (kernelCorrMatrix (n := n) (m := m)) := by
  intro K₁ K₂ h
  funext x
  apply pmfToReal_injective
  apply walshFourier_injective
  have h1 := kernelCorrMatrix_mulVec_walshFourier K₁ (PMF.pure x)
  have h2 := kernelCorrMatrix_mulVec_walshFourier K₂ (PMF.pure x)
  simp only [PMF.pure_bind] at h1 h2
  rw [← h1, h, h2]

/-! ### Section 2.2.1 and 2.3 examples (`eq:example1`) -/

/-- MSB-first binary indexing of `BitString 3` (`000=0, 001=1, ..., 111=7`), matching
`main.tex:263` and `eq:example1` (`main.tex:278-287`). -/
def msbBit3 (k : Fin 8) : BitString 3 :=
  ![k.val / 4 % 2 = 1, k.val / 2 % 2 = 1, k.val % 2 = 1]

/-- Inverse of `msbBit3`. -/
def bit3ToFin8 (x : BitString 3) : Fin 8 :=
  ⟨4 * (x 0).toNat + 2 * (x 1).toNat + (x 2).toNat, by
    cases x 0 <;> cases x 1 <;> cases x 2 <;> decide⟩

/-- Equivalence `Fin 8 ≃ BitString 3` in MSB-first order. -/
def msbBit3Equiv : Fin 8 ≃ BitString 3 where
  toFun := msbBit3
  invFun := bit3ToFin8
  left_inv k := by
    fin_cases k <;> decide
  right_inv x := by
    have hx : x = ![x 0, x 1, x 2] := by
      funext j
      fin_cases j <;> rfl
    rw [hx]
    generalize x 0 = b0
    generalize x 1 = b1
    generalize x 2 = b2
    funext i
    fin_cases i <;> cases b0 <;> cases b1 <;> cases b2 <;> decide

/-- Example distribution $Q = (X, R_1, R_2)$ with $X = s$ and independent uniform $R_1, R_2$
(`main.tex:259`). -/
noncomputable def exampleQ (s : Bool) : PMF (BitString 3) :=
  indepProdPMF (PMF.pure (fun _ : Fin 1 ↦ s)) (indepProdPMF uniformBitPMF uniformBitPMF)

/-- Fourier transform vector of `exampleQ s` matches `[1, 0, 0, 0, (-1)^s, 0, 0, 0]ᵀ`
(`main.tex:263`). -/
theorem walshFourier_exampleQ (s : Bool) (k : Fin 8) :
    walshFourier (pmfToReal (exampleQ s)) (msbBit3 k) =
      if k = 0 then 1 else if k = 4 then signVal s else 0 := by
  have hsplit : msbBit3 k =
      bitAppend (bitLeft (n := 1) (m := 2) (msbBit3 k))
        (bitAppend (bitLeft (n := 1) (m := 1) (bitRight (n := 1) (m := 2) (msbBit3 k)))
          (bitRight (n := 1) (m := 1) (bitRight (n := 1) (m := 2) (msbBit3 k)))) := by
    simp
  rw [hsplit, exampleQ, pmfToReal_indepProdPMF, walshFourier_indepProd,
    pmfToReal_indepProdPMF, walshFourier_indepProd, walshFourier_pureBit,
    walshFourier_uniformBit, walshFourier_uniformBit]
  fin_cases k <;> simp [msbBit3, bitLeft, bitRight]

/-- 3-share masking encoder $f(x_0, x_1, x_2) = (x_0 \oplus x_1 \oplus x_2, x_1, x_2)$
(`main.tex:269-273`). -/
def exampleEncode (x : BitString 3) : BitString 3 :=
  ![x 0 ^^ x 1 ^^ x 2, x 1, x 2]

theorem exampleEncode_apply (x : BitString 3) :
    exampleEncode x = ![x 0 ^^ x 1 ^^ x 2, x 1, x 2] := by
  rfl

/-- Entry-by-entry verification of the $8 \times 8$ correlation matrix $W_f$ in `eq:example1`
(`main.tex:278-287`). -/
theorem corrMatrix_exampleEncode (i j : Fin 8) :
    corrMatrix exampleEncode (msbBit3 i) (msbBit3 j) =
      if (i.val < 4 ∧ j = i) ∨ (4 ≤ i.val ∧ j.val = 11 - i.val) then 1 else 0 := by
  let M : Matrix (Fin 3) (Fin 3) Bool :=
    Matrix.of fun r c ↦ decide (r = 0 ∨ r = c)
  have hf : exampleEncode = fun x ↦ M *ᵥ x := by
    funext x r
    fin_cases r <;> simp [exampleEncode, M, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Bool.add_eq_xor, Bool.mul_eq_and]
  rw [hf, corrMatrix_mulVec]
  have hiff : Mᵀ *ᵥ msbBit3 i = msbBit3 j ↔
      (i.val < 4 ∧ j = i) ∨ (4 ≤ i.val ∧ j.val = 11 - i.val) := by
    revert i j
    decide
  simp [hiff]

/-- Output Fourier vector $W_f T_{p_Q} = [1, 0, 0, 0, 0, 0, 0, (-1)^s]^\intercal$
(`eq:example1`, `main.tex:287`). -/
theorem walshFourier_exampleEncode_Q (s : Bool) (i : Fin 8) :
    walshFourier (pmfToReal ((exampleQ s).map exampleEncode)) (msbBit3 i) =
      if i = 0 then 1 else if i = 7 then signVal s else 0 := by
  rw [← corrMatrix_mulVec_walshFourier_pmf]
  simp only [Matrix.mulVec, dotProduct]
  rw [Fintype.sum_equiv msbBit3Equiv.symm _
    (fun j ↦ corrMatrix exampleEncode (msbBit3 i) (msbBit3 j) *
      walshFourier (pmfToReal (exampleQ s)) (msbBit3 j))]
  · simp_rw [corrMatrix_exampleEncode, walshFourier_exampleQ]
    fin_cases i <;> simp [Fin.sum_univ_eight]
  · intro x
    have hx : msbBit3 (msbBit3Equiv.symm x) = x := msbBit3Equiv.apply_symm_apply x
    rw [hx]

/-- Footnote 1 (`main.tex:290`): the 3-share masked output distribution of `exampleEncode` is
entangled and cannot be factored as a product of three independent 1-bit distributions. -/
theorem exampleEncode_output_not_indepProd (s : Bool) :
    ¬ ∃ (p₀ p₁ p₂ : PMF (BitString 1)),
      (exampleQ s).map exampleEncode = indepProdPMF p₀ (indepProdPMF p₁ p₂) := by
  rintro ⟨p₀, p₁, p₂, heq⟩
  have hT : ∀ k : Fin 8,
      walshFourier (pmfToReal ((exampleQ s).map exampleEncode)) (msbBit3 k) =
        walshFourier (pmfToReal p₀) (bitLeft (n := 1) (m := 2) (msbBit3 k)) *
          (walshFourier (pmfToReal p₁)
            (bitLeft (n := 1) (m := 1) (bitRight (n := 1) (m := 2) (msbBit3 k))) *
          walshFourier (pmfToReal p₂)
            (bitRight (n := 1) (m := 1) (bitRight (n := 1) (m := 2) (msbBit3 k)))) := by
    intro k
    rw [heq]
    have hsplit : msbBit3 k =
        bitAppend (bitLeft (n := 1) (m := 2) (msbBit3 k))
          (bitAppend (bitLeft (n := 1) (m := 1) (bitRight (n := 1) (m := 2) (msbBit3 k)))
            (bitRight (n := 1) (m := 1) (bitRight (n := 1) (m := 2) (msbBit3 k)))) := by
      simp
    conv_lhs => rw [hsplit]
    rw [pmfToReal_indepProdPMF, walshFourier_indepProd,
      pmfToReal_indepProdPMF, walshFourier_indepProd]
  have h4 := hT 4
  have h7 := hT 7
  rw [walshFourier_exampleEncode_Q] at h4 h7
  have h01 : bitLeft (n := 1) (m := 1) (bitRight (n := 1) (m := 2) (msbBit3 4)) = 0 := by
    funext i; fin_cases i; decide
  have h02 : bitRight (n := 1) (m := 1) (bitRight (n := 1) (m := 2) (msbBit3 4)) = 0 := by
    funext i; fin_cases i; decide
  have hsame : bitLeft (n := 1) (m := 2) (msbBit3 4) = bitLeft (n := 1) (m := 2) (msbBit3 7) := by
    funext i; fin_cases i; decide
  rw [h01, h02, walshFourier_pmfToReal_zero, walshFourier_pmfToReal_zero] at h4
  have hp0 : walshFourier (pmfToReal p₀) (bitLeft (n := 1) (m := 2) (msbBit3 4)) = 0 := by
    simpa using h4.symm
  rw [← hsame, hp0] at h7
  simp only [zero_mul] at h7
  have hne : signVal s ≠ 0 := by cases s <;> norm_num
  exact hne (by simpa using h7)

end Papers.arxiv_2303_00580
