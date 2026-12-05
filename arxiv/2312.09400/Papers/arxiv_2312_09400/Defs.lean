module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamed Hatami, Kaave Hosseini, Shachar
   Lovett, Anthony Ostuni, "Refuting approaches to the log-rank conjecture for XOR functions",
   arXiv:2312.09400, https://arxiv.org/abs/2312.09400. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Communication.Rank
public import CslibFrontier.Computability.DecisionTree.Basic
public import CslibFrontier.Foundations.BooleanAnalysis.Fourier
public import CslibFrontier.Foundations.Data.BitString.ZModSpace
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.ZMod.Defs
public import Mathlib.LinearAlgebra.Matrix.DotProduct
import CslibFrontier.Foundations.Data.BitString.Parity.DotProduct
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core definitions for refuting approaches to the XOR log-rank conjecture

This module defines the basic objects of `arXiv:2312.09400` (*Refuting approaches to the log-rank
conjecture for XOR functions* by Hatami, Hosseini, Lovett, and Ostuni) on the canonical vector
space `ι → ZMod 2` (identifying `𝔽₂ⁿ` with `Fin n → ZMod 2`), bridging directly to
`CslibFrontier.Foundations.BooleanAnalysis.Fourier`,
`CslibFrontier.Foundations.Data.BitString.ZModSpace`,
`CslibFrontier.Computability.Communication.Rank`, and
`CslibFrontier.Computability.DecisionTree.Basic`.

## Main definitions

* `Papers.arxiv_2312_09400.chi`: characters `χ_α(x) = (-1)^⟨x, α⟩` on `ι → ZMod 2`.
* `Papers.arxiv_2312_09400.fourierCoeff`: Fourier coefficients `f̂(α) = 𝔼_x [f(x) χ_α(x)]`.
* `Papers.arxiv_2312_09400.fourierSupport`, `fourierSparsity`: Fourier support `𝒮 = supp(f̂)` and
  its cardinality `|𝒮|`.
* `Papers.arxiv_2312_09400.translateSupport`, `foldingSet`, `foldingSize`: shifted Fourier
  supports `𝒮 + γ`, intersections `(𝒮 + γ₁) ∩ (𝒮 + γ₂)`, and their cardinalities.
* `Papers.arxiv_2312_09400.IsBooleanSign`: predicate that `f : (ι → ZMod 2) → ℝ` takes values in
  `{-1, 1}`.
* `Papers.arxiv_2312_09400.uniformProb`: uniform probability on a finite set.
* `Papers.arxiv_2312_09400.ParityDecisionTree`: parity decision trees (PDTs) on `ι → ZMod 2` and
  their complexity `ParityDecisionTree.complexity`.
* `Papers.arxiv_2312_09400.logRankConjecture` (Conjecture 1.1, `conj:LRC`),
  `xorLogRankConjecture` (Conjecture 1.2, `conj:XORLRC`),
  `polylogFoldingConjecture` (§1.2 greedy folding conjecture), and
  `mandeSanyalConjecture` (Conjecture 1.4, `conj:manydir`).

## Main results

* `Papers.arxiv_2312_09400.fourierCoeff_eq_bitString_fourierCoeff`: exact bridge to
  `Cslib.BitString.fourierCoeff`.
* `Papers.arxiv_2312_09400.sum_fourierCoeff_mul_chi`,
  `Papers.arxiv_2312_09400.fourierCoeff_sum_mul_chi`,
  `Papers.arxiv_2312_09400.fourierSupport_nonempty_of_isBooleanSign`: Fourier expansion,
  uniqueness, and nonemptiness of Fourier support for `±1`-valued functions.
* `Papers.arxiv_2312_09400.foldingSize_eq_card_inter_add`,
  `Papers.arxiv_2312_09400.foldingSize_comp_equiv`: translation invariance and coordinate
  relabeling invariance of Fourier supports and folding sizes.
-/

public section

namespace Papers.arxiv_2312_09400

open Finset Cslib.BitString
open scoped BigOperators

/-! ### Basic `ZMod 2` vector arithmetic -/

/-- Every element of `ZMod 2` is either `0` or `1`. -/
theorem zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- In `ZMod 2`, every element is its own additive inverse (`a + a = 0`). -/
theorem zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> decide

/-- Coordinatewise addition in `ι → ZMod 2` is self-inverse. -/
@[simp]
theorem add_self_zmod2 {ι : Type*} (x : ι → ZMod 2) : x + x = 0 := by
  funext i
  exact zmod2_add_self (x i)

/-- Cancellation `x + y + y = x` in `ι → ZMod 2`. -/
@[simp]
theorem add_add_cancel_right_zmod2 {ι : Type*} (x y : ι → ZMod 2) : x + y + y = x := by
  rw [add_assoc, add_self_zmod2, add_zero]

/-- Cancellation `x + (x + y) = y` in `ι → ZMod 2`. -/
@[simp]
theorem add_add_cancel_left_zmod2 {ι : Type*} (x y : ι → ZMod 2) : x + (x + y) = y := by
  rw [← add_assoc, add_self_zmod2, zero_add]

/-- Subtraction equals addition in `ι → ZMod 2`. -/
theorem sub_eq_add_zmod2 {ι : Type*} (x y : ι → ZMod 2) : x - y = x + y := by
  funext i
  simp only [Pi.sub_apply, Pi.add_apply]
  rcases zmod2_eq_zero_or_one (x i) with hx | hx <;>
    rcases zmod2_eq_zero_or_one (y i) with hy | hy <;>
    rw [hx, hy] <;> decide

/-- Predicate that a real function on `ι → ZMod 2` is Boolean `{-1, 1}`-valued. -/
def IsBooleanSign {ι : Type*} (f : (ι → ZMod 2) → ℝ) : Prop :=
  ∀ x, f x = -1 ∨ f x = 1

/-- Characterization of `IsBooleanSign f`. -/
theorem isBooleanSign_iff {ι : Type*} {f : (ι → ZMod 2) → ℝ} :
    IsBooleanSign f ↔ ∀ x, f x = -1 ∨ f x = 1 := by
  rfl

/-- Relabeling coordinates preserves `IsBooleanSign`. -/
theorem isBooleanSign_comp_equiv {ι κ : Type*} (e : ι ≃ κ) {f : (ι → ZMod 2) → ℝ}
    (hf : IsBooleanSign f) :
    IsBooleanSign (fun x : κ → ZMod 2 => f (x ∘ e)) :=
  fun x => hf (x ∘ e)

/-! ### Characters and Fourier analysis on `𝔽₂^ι` -/

section Characters

variable {ι : Type*} [Fintype ι]

/-- The support of a vector `α : ι → ZMod 2` as a `Finset ι`. -/
def vecSupport (α : ι → ZMod 2) : Finset ι :=
  Finset.univ.filter fun i => α i = 1

/-- Membership in `vecSupport α`. -/
@[simp]
theorem mem_vecSupport {α : ι → ZMod 2} {i : ι} : i ∈ vecSupport α ↔ α i = 1 := by
  simp [vecSupport]

/-- Indicator vector of a `Finset ι` in `ι → ZMod 2`. -/
def finsetToVec [DecidableEq ι] (S : Finset ι) : ι → ZMod 2 :=
  fun i => if i ∈ S then 1 else 0

@[simp]
theorem vecSupport_finsetToVec [DecidableEq ι] (S : Finset ι) :
    vecSupport (finsetToVec S) = S := by
  ext i
  simp [finsetToVec]

@[simp]
theorem finsetToVec_vecSupport [DecidableEq ι] (α : ι → ZMod 2) :
    finsetToVec (vecSupport α) = α := by
  funext i
  rcases zmod2_eq_zero_or_one (α i) with h | h <;> simp [finsetToVec, h]

/-- Equivalence between `ι → ZMod 2` and `Finset ι` sending a vector to its `1`-support. -/
def vecSupportEquiv [DecidableEq ι] : (ι → ZMod 2) ≃ Finset ι where
  toFun := vecSupport
  invFun := finsetToVec
  left_inv := finsetToVec_vecSupport
  right_inv := vecSupport_finsetToVec

/-- The character `χ_α(x) = (-1) ^ ⟨x, α⟩` on `ι → ZMod 2`. -/
def chi (α x : ι → ZMod 2) : ℝ :=
  (-1 : ℝ) ^ (x ⬝ᵥ α).val

/-- Exact bridge between `chi` on `ι → ZMod 2` and `Cslib.BitString.chi` on `ι → Bool`. -/
theorem chi_eq_bitString_chi (α x : ι → ZMod 2) :
    chi α x = Cslib.BitString.chi ℝ (vecSupport α) ((toZModSpace ι).symm x) := by
  have hsupp : vecSupport α =
      Finset.univ.filter fun i => (toZModSpace ι).symm α i = true := by
    ext i
    simp only [mem_vecSupport, toZModSpace_symm_apply]
    rcases zmod2_eq_zero_or_one (α i) with h | h <;> simp [h, bitEquiv]
  rw [hsupp, Cslib.BitString.chi_eq_signVal_parityOn, ← dotProduct_eq_parityOn]
  have hdot : x ⬝ᵥ α =
      bitEquiv.symm ((toZModSpace ι).symm x ⬝ᵥ (toZModSpace ι).symm α) := by
    have h := toZModSpace_dotProduct ((toZModSpace ι).symm x) ((toZModSpace ι).symm α)
    simpa only [LinearEquiv.apply_symm_apply] using h
  rw [chi, hdot]
  cases ((toZModSpace ι).symm x ⬝ᵥ (toZModSpace ι).symm α)
  · simp [bitEquiv_symm_false, signVal]
  · simp [bitEquiv_symm_true, signVal, show (1 : ZMod 2).val = 1 from rfl]

/-- Characters take values `±1` and square to `1`. -/
theorem chi_mul_self (α x : ι → ZMod 2) : chi α x * chi α x = 1 := by
  rw [chi_eq_bitString_chi]
  exact Cslib.BitString.chi_mul_self (vecSupport α) ((toZModSpace ι).symm x)

/-- Every character has absolute value `1`. -/
@[simp]
theorem abs_chi (α x : ι → ZMod 2) : |chi α x| = 1 := by
  rw [chi_eq_bitString_chi]
  exact Cslib.BitString.abs_chi (vecSupport α) ((toZModSpace ι).symm x)

/-- Characters are nonzero. -/
theorem chi_ne_zero (α x : ι → ZMod 2) : chi α x ≠ 0 := by
  intro h
  have h1 := abs_chi α x
  rw [h, abs_zero] at h1
  norm_num at h1

/-- Characters are symmetric in `α` and `x`. -/
theorem chi_comm (α x : ι → ZMod 2) : chi α x = chi x α := by
  simp only [chi, dotProduct_comm]

/-- The trivial character `χ_0` is identically `1`. -/
@[simp]
theorem chi_zero_left (x : ι → ZMod 2) : chi 0 x = 1 := by
  simp [chi]

/-- Every character evaluates to `1` at `0`. -/
@[simp]
theorem chi_zero_right (α : ι → ZMod 2) : chi α 0 = 1 := by
  simp [chi]

/-- Characters are multiplicative in the input: `χ_α(x + y) = χ_α(x) χ_α(y)`. -/
theorem chi_add_right (α x y : ι → ZMod 2) : chi α (x + y) = chi α x * chi α y := by
  rw [chi_eq_bitString_chi, map_add, Cslib.BitString.chi_add, ← chi_eq_bitString_chi,
    ← chi_eq_bitString_chi]

/-- Characters are multiplicative in the frequency: `χ_{α + β}(x) = χ_α(x) χ_β(x)`. -/
theorem chi_add_left (α β x : ι → ZMod 2) : chi (α + β) x = chi α x * chi β x := by
  rw [chi_comm, chi_add_right, chi_comm α, chi_comm β]

/-- The character of a standard basis vector `Pi.single i 1` is `(-1)^(x i).val`. -/
theorem chi_single [DecidableEq ι] (i : ι) (x : ι → ZMod 2) :
    chi (Pi.single i 1) x = (-1 : ℝ) ^ (x i).val := by
  simp [chi]

/-- Characters evaluate to `1` when `x ⬝ᵥ α = 0`. -/
theorem chi_eq_one_of_dotProduct_eq_zero {α x : ι → ZMod 2} (h : x ⬝ᵥ α = 0) :
    chi α x = 1 := by
  simp [chi, h]

/-- Characters evaluate to `-1` when `x ⬝ᵥ α = 1`. -/
theorem chi_eq_neg_one_of_dotProduct_eq_one {α x : ι → ZMod 2} (h : x ⬝ᵥ α = 1) :
    chi α x = -1 := by
  simp [chi, h, show (1 : ZMod 2).val = 1 from rfl]

end Characters

section Fourier

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The Fourier coefficient `f̂(α) = 𝔼_{x ∈ 𝔽₂^ι}[f(x) χ_α(x)]`. -/
noncomputable def fourierCoeff (f : (ι → ZMod 2) → ℝ) (α : ι → ZMod 2) : ℝ :=
  𝔼 x : ι → ZMod 2, f x * chi α x

/-- Exact bridge between `fourierCoeff` on `ι → ZMod 2` and `Cslib.BitString.fourierCoeff`. -/
theorem fourierCoeff_eq_bitString_fourierCoeff
    (f : (ι → ZMod 2) → ℝ) (α : ι → ZMod 2) :
    fourierCoeff f α =
      Cslib.BitString.fourierCoeff (fun b => f (toZModSpace ι b)) (vecSupport α) := by
  rw [fourierCoeff, Cslib.BitString.fourierCoeff]
  refine (Fintype.expect_equiv (toZModSpace ι).toEquiv _ _ fun b => ?_).symm
  simp only [LinearEquiv.coe_toEquiv, chi_eq_bitString_chi, LinearEquiv.symm_apply_apply]

/-- Fourier coefficient as a normalized sum. -/
theorem fourierCoeff_eq_sum (f : (ι → ZMod 2) → ℝ) (α : ι → ZMod 2) :
    fourierCoeff f α = (∑ x : ι → ZMod 2, f x * chi α x) / 2 ^ Fintype.card ι := by
  simp [fourierCoeff, Finset.expect_eq_sum_div_card, ZMod.card]

/-- Fourier coefficients are additive. -/
theorem fourierCoeff_add (f g : (ι → ZMod 2) → ℝ) (α : ι → ZMod 2) :
    fourierCoeff (fun x => f x + g x) α = fourierCoeff f α + fourierCoeff g α := by
  simp only [fourierCoeff, add_mul, Finset.expect_add_distrib]

/-- Fourier coefficients commute with subtraction. -/
theorem fourierCoeff_sub (f g : (ι → ZMod 2) → ℝ) (α : ι → ZMod 2) :
    fourierCoeff (fun x => f x - g x) α = fourierCoeff f α - fourierCoeff g α := by
  simp only [fourierCoeff, sub_mul, Finset.expect_sub_distrib]

/-- Fourier coefficients commute with scaling. -/
theorem fourierCoeff_const_mul (c : ℝ) (f : (ι → ZMod 2) → ℝ) (α : ι → ZMod 2) :
    fourierCoeff (fun x => c * f x) α = c * fourierCoeff f α := by
  simp only [fourierCoeff, mul_assoc, Finset.mul_expect]

/-- Fourier coefficients commute with finite sums. -/
theorem fourierCoeff_sum {κ : Type*} (s : Finset κ) (f : κ → (ι → ZMod 2) → ℝ)
    (α : ι → ZMod 2) :
    fourierCoeff (fun x => ∑ i ∈ s, f i x) α = ∑ i ∈ s, fourierCoeff (f i) α := by
  simp only [fourierCoeff, Finset.sum_mul]
  exact Finset.expect_sum_comm _ _ _

/-- Fourier coefficient of a constant function. -/
theorem fourierCoeff_const (c : ℝ) (α : ι → ZMod 2) :
    fourierCoeff (fun _ => c) α = if α = 0 then c else 0 := by
  rw [fourierCoeff_eq_bitString_fourierCoeff, Cslib.BitString.fourierCoeff_const]
  have h : vecSupport α = ∅ ↔ α = 0 := by
    rw [Finset.eq_empty_iff_forall_notMem]
    constructor
    · intro h0
      funext i
      have hi := h0 i
      simp only [mem_vecSupport] at hi
      rcases zmod2_eq_zero_or_one (α i) with hα | hα
      · exact hα
      · exact absurd hα hi
    · rintro rfl i
      simp
  exact if_congr h rfl rfl

/-- Multiplying by a character `χ_β` shifts Fourier coefficients by `β`. -/
theorem fourierCoeff_mul_chi (f : (ι → ZMod 2) → ℝ) (β α : ι → ZMod 2) :
    fourierCoeff (fun x => f x * chi β x) α = fourierCoeff f (α + β) := by
  simp only [fourierCoeff, mul_assoc, ← chi_add_left, add_comm β α]

/-- Orthonormality of characters: `𝔼_x [χ_α(x) χ_β(x)] = δ_{α, β}`. -/
theorem fourierCoeff_chi (α β : ι → ZMod 2) :
    fourierCoeff (chi α) β = if α = β then 1 else 0 := by
  rw [fourierCoeff_eq_bitString_fourierCoeff]
  have hfun : (fun b : ι → Bool => chi α (toZModSpace ι b)) =
      Cslib.BitString.chi ℝ (vecSupport α) := by
    funext b
    rw [chi_eq_bitString_chi, LinearEquiv.symm_apply_apply]
  rw [hfun, Cslib.BitString.fourierCoeff_chi]
  have hiff : vecSupport α = vecSupport β ↔ α = β :=
    vecSupportEquiv.injective.eq_iff
  by_cases h : α = β
  · simp [h]
  · simp [mt hiff.mp h, h]

/-- **Fourier expansion**: every `f : (ι → ZMod 2) → ℝ` equals `∑ α, f̂(α) χ_α`. -/
theorem sum_fourierCoeff_mul_chi (f : (ι → ZMod 2) → ℝ) (x : ι → ZMod 2) :
    ∑ α : ι → ZMod 2, fourierCoeff f α * chi α x = f x := by
  have h := Cslib.BitString.sum_fourierCoeff_mul_chi
    (fun b => f (toZModSpace ι b)) ((toZModSpace ι).symm x)
  rw [LinearEquiv.apply_symm_apply] at h
  rw [← h]
  refine Fintype.sum_equiv vecSupportEquiv _ _ fun α => ?_
  rw [fourierCoeff_eq_bitString_fourierCoeff, chi_eq_bitString_chi]
  rfl

/-- **Uniqueness of Fourier coefficients**: a linear combination of characters recovers its
weights. -/
theorem fourierCoeff_sum_mul_chi (c : (ι → ZMod 2) → ℝ) (β : ι → ZMod 2) :
    fourierCoeff (fun x => ∑ α : ι → ZMod 2, c α * chi α x) β = c β := by
  rw [fourierCoeff_sum]
  simp only [fourierCoeff_const_mul, fourierCoeff_chi, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- A function is uniquely determined by its Fourier coefficients. -/
theorem fourierCoeff_injective : Function.Injective (fourierCoeff (ι := ι)) := by
  intro f g h
  funext x
  rw [← sum_fourierCoeff_mul_chi f x, ← sum_fourierCoeff_mul_chi g x, h]

/-- **Parseval's identity** on `ι → ZMod 2`. -/
theorem expect_sq_eq_sum_fourierCoeff_sq (f : (ι → ZMod 2) → ℝ) :
    𝔼 x : ι → ZMod 2, f x ^ 2 = ∑ α : ι → ZMod 2, fourierCoeff f α ^ 2 := by
  have h := Cslib.BitString.expect_sq_eq_sum_fourierCoeff_sq (fun b => f (toZModSpace ι b))
  calc 𝔼 x : ι → ZMod 2, f x ^ 2
      = 𝔼 b : ι → Bool, f (toZModSpace ι b) ^ 2 :=
        (Fintype.expect_equiv (toZModSpace ι).toEquiv _ _ fun _ => rfl).symm
    _ = ∑ S : Finset ι,
          Cslib.BitString.fourierCoeff (fun b => f (toZModSpace ι b)) S ^ 2 := h
    _ = ∑ α : ι → ZMod 2, fourierCoeff f α ^ 2 :=
        (Fintype.sum_equiv vecSupportEquiv _ _ fun α => by
          rw [fourierCoeff_eq_bitString_fourierCoeff]; rfl).symm

/-- Parseval's identity for `±1`-valued functions: `∑ α, f̂(α)² = 1`. -/
theorem sum_fourierCoeff_sq_eq_one {f : (ι → ZMod 2) → ℝ} (hf : IsBooleanSign f) :
    ∑ α : ι → ZMod 2, fourierCoeff f α ^ 2 = 1 := by
  rw [← expect_sq_eq_sum_fourierCoeff_sq]
  have hsq : ∀ x, f x ^ 2 = 1 := fun x => by
    rcases hf x with hx | hx <;> rw [hx] <;> norm_num
  simp only [hsq, Finset.expect_const Finset.univ_nonempty]

/-- The Fourier support `𝒮 = supp(f̂) = {α ∈ 𝔽₂^ι : f̂(α) ≠ 0}`. -/
noncomputable def fourierSupport (f : (ι → ZMod 2) → ℝ) : Finset (ι → ZMod 2) :=
  @Finset.filter _ (fun α => fourierCoeff f α ≠ 0) (Classical.decPred _) Finset.univ

/-- Membership in `fourierSupport f`. -/
@[simp]
theorem mem_fourierSupport {f : (ι → ZMod 2) → ℝ} {α : ι → ZMod 2} :
    α ∈ fourierSupport f ↔ fourierCoeff f α ≠ 0 := by
  simp [fourierSupport]

/-- The Fourier sparsity `|supp(f̂)|`. -/
noncomputable def fourierSparsity (f : (ι → ZMod 2) → ℝ) : ℕ :=
  (fourierSupport f).card

/-- `fourierSparsity f` equals `(fourierSupport f).card`. -/
theorem fourierSparsity_eq_card (f : (ι → ZMod 2) → ℝ) :
    fourierSparsity f = (fourierSupport f).card := by
  rfl

/-- Every `±1`-valued Boolean function has nonempty Fourier support. -/
theorem fourierSupport_nonempty_of_isBooleanSign {f : (ι → ZMod 2) → ℝ} (hf : IsBooleanSign f) :
    (fourierSupport f).Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  have hzero : ∀ α, fourierCoeff f α = 0 := fun α => by
    by_contra hne
    have hmem : α ∈ fourierSupport f := mem_fourierSupport.mpr hne
    rw [h] at hmem
    exact Finset.notMem_empty α hmem
  have h1 := sum_fourierCoeff_sq_eq_one hf
  simp [hzero] at h1

/-- Every `±1`-valued Boolean function has positive Fourier sparsity. -/
theorem fourierSparsity_pos_of_isBooleanSign {f : (ι → ZMod 2) → ℝ} (hf : IsBooleanSign f) :
    0 < fourierSparsity f :=
  Finset.card_pos.mpr (fourierSupport_nonempty_of_isBooleanSign hf)

end Fourier

section Folding

variable {ι : Type*} [Fintype ι]

/-- The translated set `S + γ = {s + γ : s ∈ S}` in `ι → ZMod 2`. -/
def translateSupport (S : Finset (ι → ZMod 2)) (γ : ι → ZMod 2) : Finset (ι → ZMod 2) :=
  S.image (· + γ)

/-- Membership in `translateSupport S γ`: since addition in `𝔽₂^ι` is self-inverse,
`x ∈ S + γ ↔ x + γ ∈ S`. -/
@[simp]
theorem mem_translateSupport {S : Finset (ι → ZMod 2)} {γ x : ι → ZMod 2} :
    x ∈ translateSupport S γ ↔ x + γ ∈ S := by
  simp only [translateSupport, Finset.mem_image]
  constructor
  · rintro ⟨s, hs, rfl⟩
    simpa only [add_add_cancel_right_zmod2] using hs
  · intro hx
    exact ⟨x + γ, hx, add_add_cancel_right_zmod2 x γ⟩

/-- The folding intersection `(S + γ₁) ∩ (S + γ₂)`. -/
def foldingSet (S : Finset (ι → ZMod 2)) (γ₁ γ₂ : ι → ZMod 2) : Finset (ι → ZMod 2) :=
  translateSupport S γ₁ ∩ translateSupport S γ₂

/-- The folding size `|(S + γ₁) ∩ (S + γ₂)|`. -/
def foldingSize (S : Finset (ι → ZMod 2)) (γ₁ γ₂ : ι → ZMod 2) : ℕ :=
  (foldingSet S γ₁ γ₂).card

/-- Translation invariance of folding size: `|(S + γ₁) ∩ (S + γ₂)| = |S ∩ (S + (γ₁ + γ₂))|`. -/
theorem foldingSize_eq_card_inter_add (S : Finset (ι → ZMod 2)) (γ₁ γ₂ : ι → ZMod 2) :
    foldingSize S γ₁ γ₂ = (S ∩ translateSupport S (γ₁ + γ₂)).card := by
  refine Finset.card_bij (fun x _ => x + γ₁) ?_ ?_ ?_
  · intro x hx
    simp only [foldingSet, Finset.mem_inter, mem_translateSupport] at hx ⊢
    refine ⟨hx.1, ?_⟩
    have h : x + γ₁ + (γ₁ + γ₂) = x + γ₂ := by
      rw [add_assoc, add_add_cancel_left_zmod2]
    rw [h]
    exact hx.2
  · intro x₁ _ x₂ _ h
    have h' := congrArg (· + γ₁) h
    simpa only [add_add_cancel_right_zmod2] using h'
  · intro y hy
    refine ⟨y + γ₁, ?_, add_add_cancel_right_zmod2 y γ₁⟩
    simp only [Finset.mem_inter, mem_translateSupport, foldingSet] at hy ⊢
    refine ⟨by simpa only [add_add_cancel_right_zmod2] using hy.1, ?_⟩
    rw [add_assoc]
    exact hy.2

/-- Bijective characterization of folding size: `|(S + γ₁) ∩ (S + γ₂)|` equals the number of pairs
`(β₁, β₂) ∈ S × S` with `β₁ + γ₁ = β₂ + γ₂`. -/
theorem foldingSize_eq_card_pairs (S : Finset (ι → ZMod 2)) (γ₁ γ₂ : ι → ZMod 2) :
    foldingSize S γ₁ γ₂ =
      ((S ×ˢ S).filter fun p => p.1 + γ₁ = p.2 + γ₂).card := by
  refine Finset.card_bij (fun z _ => (z + γ₁, z + γ₂)) ?_ ?_ ?_
  · intro z hz
    simp only [foldingSet, Finset.mem_inter, mem_translateSupport] at hz
    simp only [Finset.mem_filter, Finset.mem_product, hz.1, hz.2, and_self,
      add_add_cancel_right_zmod2]
  · intro z₁ _ z₂ _ h
    have h1 : z₁ + γ₁ = z₂ + γ₁ := congrArg Prod.fst h
    have h2 := congrArg (· + γ₁) h1
    simpa only [add_add_cancel_right_zmod2] using h2
  · rintro ⟨β₁, β₂⟩ hβ
    simp only [Finset.mem_filter, Finset.mem_product] at hβ
    refine ⟨β₁ + γ₁, ?_, ?_⟩
    · simp only [foldingSet, Finset.mem_inter, mem_translateSupport]
      refine ⟨by simpa only [add_add_cancel_right_zmod2] using hβ.1.1, ?_⟩
      rw [hβ.2]
      simpa only [add_add_cancel_right_zmod2] using hβ.1.2
    · exact Prod.ext (add_add_cancel_right_zmod2 β₁ γ₁) (by rw [hβ.2, add_add_cancel_right_zmod2])

/-- Relabeling coordinates by an equivalence `e : ι ≃ κ` preserves characters. -/
theorem chi_comp_equiv {κ : Type*} [Fintype κ] (e : ι ≃ κ) (α x : κ → ZMod 2) :
    chi (α ∘ e) (x ∘ e) = chi α x := by
  simp only [chi, dotProduct, Function.comp_apply]
  congr 2
  exact Fintype.sum_equiv e _ _ fun _ => rfl

end Folding

/-! ### Coordinate relabeling invariance -/

section Relabel

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Relabeling coordinates by `e : ι ≃ κ` relabels Fourier coefficients. -/
theorem fourierCoeff_comp_equiv (e : ι ≃ κ) (f : (ι → ZMod 2) → ℝ) (α : κ → ZMod 2) :
    fourierCoeff (fun x : κ → ZMod 2 => f (x ∘ e)) α = fourierCoeff f (α ∘ e) := by
  rw [fourierCoeff, fourierCoeff]
  let eqv : (κ → ZMod 2) ≃ (ι → ZMod 2) := Equiv.arrowCongr e.symm (Equiv.refl (ZMod 2))
  refine Fintype.expect_equiv eqv _ _ fun x => ?_
  have hx : eqv x = x ∘ e := by
    funext i
    simp [eqv]
  rw [hx, chi_comp_equiv e α x]

/-- Relabeling coordinates preserves Fourier sparsity. -/
theorem fourierSparsity_comp_equiv (e : ι ≃ κ) (f : (ι → ZMod 2) → ℝ) :
    fourierSparsity (fun x : κ → ZMod 2 => f (x ∘ e)) = fourierSparsity f := by
  refine Finset.card_bij (fun α _ => α ∘ e) ?_ ?_ ?_
  · intro α hα
    rw [mem_fourierSupport] at hα ⊢
    rwa [fourierCoeff_comp_equiv] at hα
  · intro α₁ _ α₂ _ h
    funext j
    have h' := congrFun h (e.symm j)
    simpa only [Function.comp_apply, Equiv.apply_symm_apply] using h'
  · intro β hβ
    refine ⟨β ∘ e.symm, ?_, by funext i; simp⟩
    rw [mem_fourierSupport, fourierCoeff_comp_equiv]
    simpa only [Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id,
      mem_fourierSupport] using hβ

/-- Relabeling coordinates preserves folding sizes. -/
theorem foldingSize_comp_equiv (e : ι ≃ κ) (f : (ι → ZMod 2) → ℝ) (γ₁ γ₂ : κ → ZMod 2) :
    foldingSize (fourierSupport (fun x : κ → ZMod 2 => f (x ∘ e))) γ₁ γ₂ =
      foldingSize (fourierSupport f) (γ₁ ∘ e) (γ₂ ∘ e) := by
  refine Finset.card_bij (fun z _ => z ∘ e) ?_ ?_ ?_
  · intro z hz
    simp only [foldingSet, Finset.mem_inter, mem_translateSupport, mem_fourierSupport,
      fourierCoeff_comp_equiv] at hz ⊢
    exact hz
  · intro z₁ _ z₂ _ h
    funext j
    have h' := congrFun h (e.symm j)
    simpa only [Function.comp_apply, Equiv.apply_symm_apply] using h'
  · intro w hw
    refine ⟨w ∘ e.symm, ?_, by funext i; simp⟩
    simp only [foldingSet, Finset.mem_inter, mem_translateSupport, mem_fourierSupport,
      fourierCoeff_comp_equiv] at hw ⊢
    have h1 : (w ∘ e.symm + γ₁) ∘ e = w + γ₁ ∘ e := by
      funext i; simp
    have h2 : (w ∘ e.symm + γ₂) ∘ e = w + γ₂ ∘ e := by
      funext i; simp
    rw [h1, h2]
    exact hw

/-- Fourier coefficient of a separable function `(x, y) ↦ g(x) * χ_β(y)` on a sum of coordinate
sets `ι ⊕ κ`. -/
theorem fourierCoeff_sum_mul_chi_inr (g : (ι → ZMod 2) → ℝ) (β : κ → ZMod 2)
    (γ : ι ⊕ κ → ZMod 2) :
    fourierCoeff (fun z : ι ⊕ κ → ZMod 2 => g (z ∘ Sum.inl) * chi β (z ∘ Sum.inr)) γ =
      if γ ∘ Sum.inr = β then fourierCoeff g (γ ∘ Sum.inl) else 0 := by
  rw [fourierCoeff]
  let eqv : (ι ⊕ κ → ZMod 2) ≃ (ι → ZMod 2) × (κ → ZMod 2) :=
    Equiv.sumArrowEquivProdArrow ι κ (ZMod 2)
  have hchi : ∀ z : ι ⊕ κ → ZMod 2,
      chi γ z = chi (γ ∘ Sum.inl) (z ∘ Sum.inl) * chi (γ ∘ Sum.inr) (z ∘ Sum.inr) := by
    intro z
    have hdot : z ⬝ᵥ γ = (z ∘ Sum.inl) ⬝ᵥ (γ ∘ Sum.inl) + (z ∘ Sum.inr) ⬝ᵥ (γ ∘ Sum.inr) := by
      simp [dotProduct, Fintype.sum_sum_type]
    simp only [chi, hdot]
    rcases zmod2_eq_zero_or_one ((z ∘ Sum.inl) ⬝ᵥ (γ ∘ Sum.inl)) with h1 | h1 <;>
      rcases zmod2_eq_zero_or_one ((z ∘ Sum.inr) ⬝ᵥ (γ ∘ Sum.inr)) with h2 | h2 <;>
      simp [h1, h2, show (1 : ZMod 2).val = 1 from rfl, zmod2_add_self]
  have h1 :
      (𝔼 z : ι ⊕ κ → ZMod 2, g (z ∘ Sum.inl) * chi β (z ∘ Sum.inr) * chi γ z) =
        𝔼 p : (ι → ZMod 2) × (κ → ZMod 2),
          (g p.1 * chi (γ ∘ Sum.inl) p.1) * (chi β p.2 * chi (γ ∘ Sum.inr) p.2) := by
    refine Fintype.expect_equiv eqv _ _ fun z => ?_
    rw [hchi z]
    change g (z ∘ Sum.inl) * chi β (z ∘ Sum.inr) *
        (chi (γ ∘ Sum.inl) (z ∘ Sum.inl) * chi (γ ∘ Sum.inr) (z ∘ Sum.inr)) =
      (g (z ∘ Sum.inl) * chi (γ ∘ Sum.inl) (z ∘ Sum.inl)) *
        (chi β (z ∘ Sum.inr) * chi (γ ∘ Sum.inr) (z ∘ Sum.inr))
    ring
  have hprod :
      (𝔼 p : (ι → ZMod 2) × (κ → ZMod 2),
          (g p.1 * chi (γ ∘ Sum.inl) p.1) * (chi β p.2 * chi (γ ∘ Sum.inr) p.2)) =
        (𝔼 x : ι → ZMod 2, g x * chi (γ ∘ Sum.inl) x) *
          (𝔼 y : κ → ZMod 2, chi β y * chi (γ ∘ Sum.inr) y) := by
    simp only [Finset.expect_eq_sum_div_card, Finset.card_univ, Fintype.card_prod, Nat.cast_mul]
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, ← Finset.sum_mul]
    rw [div_mul_div_comm]
  rw [h1, hprod]
  change fourierCoeff g (γ ∘ Sum.inl) * fourierCoeff (chi β) (γ ∘ Sum.inr) = _
  rw [fourierCoeff_chi]
  by_cases h : γ ∘ Sum.inr = β
  · simp [h]
  · simp [h, Ne.symm h]

end Relabel

/-! ### Uniform probability on finite sets -/

/-- The uniform probability of a predicate `P` on a finite set `A`: `|{a ∈ A : P a}| / |A|`. -/
noncomputable def uniformProb {α : Type*} (A : Finset α) (P : α → Prop) : ℝ :=
  ((@Finset.filter _ P (Classical.decPred _) A).card : ℝ) / (A.card : ℝ)

/-- Uniform probability expressed with any `DecidablePred` instance. -/
theorem uniformProb_eq_div {α : Type*} (A : Finset α) (P : α → Prop) [DecidablePred P] :
    uniformProb A P = ((A.filter P).card : ℝ) / (A.card : ℝ) := by
  unfold uniformProb
  have hfilt : @Finset.filter _ P (Classical.decPred _) A = A.filter P := by
    ext a
    simp
  rw [hfilt]

/-- Uniform probability is nonnegative. -/
theorem uniformProb_nonneg {α : Type*} (A : Finset α) (P : α → Prop) :
    0 ≤ uniformProb A P := by
  unfold uniformProb
  positivity

/-- Uniform probability is at most `1`. -/
theorem uniformProb_le_one {α : Type*} (A : Finset α) (P : α → Prop) :
    uniformProb A P ≤ 1 := by
  classical
  rw [uniformProb_eq_div]
  rcases Nat.eq_zero_or_pos A.card with h0 | hpos
  · simp [h0]
  · rw [div_le_one (by exact_mod_cast hpos)]
    exact_mod_cast Finset.card_filter_le A P

/-- Monotonicity of uniform probability with respect to implication. -/
theorem uniformProb_mono {α : Type*} {A : Finset α} {P Q : α → Prop}
    (h : ∀ a ∈ A, P a → Q a) : uniformProb A P ≤ uniformProb A Q := by
  classical
  rw [uniformProb_eq_div, uniformProb_eq_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact_mod_cast Finset.card_le_card (fun a ha => by
    simp only [Finset.mem_filter] at ha ⊢
    exact ⟨ha.1, h a ha.1 ha.2⟩)

/-- Complement law for uniform probability on a nonempty finite set. -/
theorem uniformProb_not {α : Type*} {A : Finset α} (hA : A.Nonempty) (P : α → Prop) :
    uniformProb A (fun a => ¬ P a) = 1 - uniformProb A P := by
  classical
  rw [uniformProb_eq_div, uniformProb_eq_div]
  have hpos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hA)
  have hadd : ((A.filter P).card : ℝ) + ((A.filter (fun a => ¬ P a)).card : ℝ) = (A.card : ℝ) := by
    exact_mod_cast Finset.card_filter_add_card_filter_not (s := A) P
  rw [eq_sub_iff_add_eq, ← add_div, add_comm, hadd, div_self hpos.ne']

/-- Union bound for two events. -/
theorem uniformProb_or_le {α : Type*} (A : Finset α) (P Q : α → Prop) :
    uniformProb A (fun a => P a ∨ Q a) ≤ uniformProb A P + uniformProb A Q := by
  classical
  rw [uniformProb_eq_div, uniformProb_eq_div, uniformProb_eq_div, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have hsub : A.filter (fun a => P a ∨ Q a) ⊆ A.filter P ∪ A.filter Q := by
    intro a ha
    simp only [Finset.mem_filter, Finset.mem_union] at ha ⊢
    rcases ha.2 with hp | hq
    · exact Or.inl ⟨ha.1, hp⟩
    · exact Or.inr ⟨ha.1, hq⟩
  exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

/-- Finite union bound over a `Finset` of indices. -/
theorem uniformProb_exists_le_sum {α β : Type*} (A : Finset α) (I : Finset β)
    (P : β → α → Prop) :
    uniformProb A (fun a => ∃ i ∈ I, P i a) ≤ ∑ i ∈ I, uniformProb A (P i) := by
  classical
  rw [uniformProb_eq_div]
  have hsum : (∑ i ∈ I, uniformProb A (P i)) =
      (∑ i ∈ I, ((A.filter (P i)).card : ℝ)) / (A.card : ℝ) := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => uniformProb_eq_div A (P i)
  rw [hsum]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have hsub : A.filter (fun a => ∃ i ∈ I, P i a) ⊆ I.biUnion (fun i => A.filter (P i)) := by
    intro a ha
    simp only [Finset.mem_filter, Finset.mem_biUnion] at ha ⊢
    obtain ⟨haA, i, hiI, hP⟩ := ha
    exact ⟨i, hiI, haA, hP⟩
  exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le

/-- Uniform probability on `A` equals the `Finset.expect` of the `0/1` indicator. -/
theorem uniformProb_eq_expect {α : Type*} (A : Finset α) (P : α → Prop)
    [DecidablePred P] :
    uniformProb A P = 𝔼 a ∈ A, (if P a then (1 : ℝ) else 0) := by
  rw [uniformProb_eq_div, Finset.expect_eq_sum_div_card]
  congr 1
  simp only [Finset.sum_boole]

/-- Equivalence invariance of uniform probability over `Finset.univ`. -/
theorem uniformProb_univ_equiv {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (P : β → Prop) :
    uniformProb Finset.univ P = uniformProb Finset.univ (fun a => P (e a)) := by
  classical
  rw [uniformProb_eq_div, uniformProb_eq_div, Finset.card_univ, Finset.card_univ,
    Fintype.card_congr e]
  congr 2
  refine (Finset.card_bij (fun a _ => e a) ?_ ?_ ?_).symm
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    exact ha
  · intro a₁ _ a₂ _ h
    exact e.injective h
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
    refine ⟨e.symm b, ?_, e.apply_symm_apply b⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, e.apply_symm_apply]
    exact hb

/-- Fiber bound for uniform probability on a product: if for every `a : α` the slice probability
is at most `p`, then `Pr[P] ≤ p`. -/
theorem uniformProb_prod_le {α β : Type*} [Fintype α] [Fintype β]
    (P : α × β → Prop) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : ∀ a : α, uniformProb (Finset.univ : Finset β) (fun b => P (a, b)) ≤ p) :
    uniformProb (Finset.univ : Finset (α × β)) P ≤ p := by
  classical
  rcases Nat.eq_zero_or_pos (Fintype.card α) with hα | hα
  · rw [uniformProb_eq_div, Finset.card_univ, Fintype.card_prod, hα, zero_mul, Nat.cast_zero,
      div_zero]
    exact hp0
  rcases Nat.eq_zero_or_pos (Fintype.card β) with hβ | hβ
  · rw [uniformProb_eq_div, Finset.card_univ, Fintype.card_prod, hβ, mul_zero, Nat.cast_zero,
      div_zero]
    exact hp0
  have hα_pos : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr hα
  have hβ_pos : (0 : ℝ) < (Fintype.card β : ℝ) := Nat.cast_pos.mpr hβ
  rw [uniformProb_eq_div, Finset.card_univ, Fintype.card_prod, Nat.cast_mul,
    div_le_iff₀ (mul_pos hα_pos hβ_pos)]
  have hcard : ((Finset.univ.filter P).card : ℝ) =
      ∑ a : α, ((Finset.univ.filter fun b : β => P (a, b)).card : ℝ) := by
    have hnat : (Finset.univ.filter P).card =
        ∑ a : α, (Finset.univ.filter fun b : β => P (a, b)).card := by
      simp only [Finset.card_filter]
      exact Fintype.sum_prod_type _
    exact_mod_cast hnat
  rw [hcard]
  have hslice : ∀ a : α,
      ((Finset.univ.filter fun b : β => P (a, b)).card : ℝ) ≤ p * (Fintype.card β : ℝ) := by
    intro a
    have hpa := hp a
    rw [uniformProb_eq_div, Finset.card_univ, div_le_iff₀ hβ_pos] at hpa
    exact hpa
  calc ∑ a : α, ((Finset.univ.filter fun b : β => P (a, b)).card : ℝ)
      ≤ ∑ _a : α, p * (Fintype.card β : ℝ) := Finset.sum_le_sum fun a _ => hslice a
    _ = (Fintype.card α : ℝ) * (p * (Fintype.card β : ℝ)) := by simp
    _ = p * ((Fintype.card α : ℝ) * (Fintype.card β : ℝ)) := by ring

/-- Equivalence-based fiber bound for uniform probability on any finite sample space `Ω`. -/
theorem uniformProb_le_of_equiv_prod {Ω α β : Type*} [Fintype Ω] [Finite α] [Fintype β]
    (e : Ω ≃ α × β) (P : Ω → Prop) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : ∀ a : α, uniformProb (Finset.univ : Finset β) (fun b => P (e.symm (a, b))) ≤ p) :
    uniformProb (Finset.univ : Finset Ω) P ≤ p := by
  have := Fintype.ofFinite α
  rw [uniformProb_univ_equiv e.symm P]
  exact uniformProb_prod_le (fun q => P (e.symm q)) hp0 hp

/-- Coordinate relabeling preserves uniform probabilities over `supp(f̂) × supp(f̂)` for any
property depending only on the folding size. -/
theorem uniformProb_fourierSupport_prod_comp_equiv {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (e : ι ≃ κ) (f : (ι → ZMod 2) → ℝ) (P : ℕ → Prop) :
    let g : (κ → ZMod 2) → ℝ := fun x => f (x ∘ e)
    uniformProb (fourierSupport g ×ˢ fourierSupport g)
        (fun p => P (foldingSize (fourierSupport g) p.1 p.2)) =
      uniformProb (fourierSupport f ×ˢ fourierSupport f)
        (fun p => P (foldingSize (fourierSupport f) p.1 p.2)) := by
  classical
  dsimp only
  let g : (κ → ZMod 2) → ℝ := fun x => f (x ∘ e)
  rw [uniformProb_eq_div, uniformProb_eq_div, Finset.card_product, Finset.card_product]
  have hspar : (fourierSupport g).card = (fourierSupport f).card :=
    fourierSparsity_comp_equiv e f
  rw [hspar]
  congr 2
  refine Finset.card_bij (fun p _ => (p.1 ∘ e, p.2 ∘ e)) ?_ ?_ ?_
  · rintro ⟨γ₁, γ₂⟩ hp
    simp only [Finset.mem_filter, Finset.mem_product, mem_fourierSupport,
      fourierCoeff_comp_equiv, foldingSize_comp_equiv] at hp ⊢
    exact hp
  · rintro ⟨γ₁, γ₂⟩ _ ⟨γ₁', γ₂'⟩ _ heq
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · have h := congrFun (congrArg Prod.fst heq) (e.symm i)
      simpa only [Function.comp_apply, Equiv.apply_symm_apply] using h
    · have h := congrFun (congrArg Prod.snd heq) (e.symm i)
      simpa only [Function.comp_apply, Equiv.apply_symm_apply] using h
  · rintro ⟨β₁, β₂⟩ hβ
    refine ⟨(β₁ ∘ e.symm, β₂ ∘ e.symm), ?_, Prod.ext (by funext i; simp) (by funext i; simp)⟩
    simp only [Finset.mem_filter, Finset.mem_product, mem_fourierSupport,
      fourierCoeff_comp_equiv, foldingSize_comp_equiv, Function.comp_assoc,
      Equiv.symm_comp_self, Function.comp_id] at hβ ⊢
    exact hβ

/-! ### Parity decision trees and conjectures from Section 1 -/

/-- A parity decision tree (PDT) on `ι → ZMod 2` with outputs in `β`: each internal node queries
the parity `x ⬝ᵥ q` of an arbitrary vector `q : ι → ZMod 2` and branches on whether it equals `0`
or `1`. -/
inductive ParityDecisionTree (ι : Type*) (β : Type*) where
  /-- Output `b`. -/
  | leaf (b : β)
  /-- Query parity `x ⬝ᵥ q`, continuing with `ifZero` when `0` and `ifOne` when `1`. -/
  | node (q : ι → ZMod 2) (ifZero ifOne : ParityDecisionTree ι β)

namespace ParityDecisionTree

variable {ι β : Type*}

/-- Evaluate a parity decision tree on `x : ι → ZMod 2`. -/
def eval [Fintype ι] : ParityDecisionTree ι β → (ι → ZMod 2) → β
  | leaf b, _ => b
  | node q t₀ t₁, x => if x ⬝ᵥ q = 0 then t₀.eval x else t₁.eval x

/-- The depth of a parity decision tree. -/
def depth : ParityDecisionTree ι β → ℕ
  | leaf _ => 0
  | node _ t₀ t₁ => max t₀.depth t₁.depth + 1

/-- A parity decision tree computes `f` if it evaluates to `f x` on every input `x`. -/
def Computes [Fintype ι] (t : ParityDecisionTree ι β) (f : (ι → ZMod 2) → β) : Prop :=
  ∀ x, t.eval x = f x

/-- Characterization of `t.Computes f`. -/
theorem computes_iff [Fintype ι] {t : ParityDecisionTree ι β} {f : (ι → ZMod 2) → β} :
    t.Computes f ↔ ∀ x, t.eval x = f x := by
  rfl

@[simp]
theorem eval_leaf [Fintype ι] (b : β) (x : ι → ZMod 2) : (leaf b).eval x = b := by
  rfl

@[simp]
theorem eval_node [Fintype ι] (q : ι → ZMod 2) (t₀ t₁ : ParityDecisionTree ι β)
    (x : ι → ZMod 2) :
    (node q t₀ t₁).eval x = if x ⬝ᵥ q = 0 then t₀.eval x else t₁.eval x := by
  rfl

@[simp]
theorem depth_leaf (b : β) : (leaf b : ParityDecisionTree ι β).depth = 0 := by
  rfl

@[simp]
theorem depth_node (q : ι → ZMod 2) (t₀ t₁ : ParityDecisionTree ι β) :
    (node q t₀ t₁).depth = max t₀.depth t₁.depth + 1 := by
  rfl

/-- Every ordinary `Cslib.DecisionTree` embeds into a `ParityDecisionTree` of the same depth by
querying unit vectors `Pi.single i 1`. -/
def ofDecisionTree [DecidableEq ι] : Cslib.DecisionTree ι β → ParityDecisionTree ι β
  | .leaf b => .leaf b
  | .node i t₀ t₁ => .node (Pi.single i 1) (ofDecisionTree t₀) (ofDecisionTree t₁)

@[simp]
theorem depth_ofDecisionTree [DecidableEq ι] (t : Cslib.DecisionTree ι β) :
    (ofDecisionTree t).depth = t.depth := by
  induction t with
  | leaf _ => rfl
  | node i t₀ t₁ ih₀ ih₁ => simp [ofDecisionTree, ih₀, ih₁]

/-- `ofDecisionTree t` agrees with `t` under `toZModSpace ι`. -/
theorem eval_ofDecisionTree [Fintype ι] [DecidableEq ι] (t : Cslib.DecisionTree ι β)
    (x : ι → ZMod 2) :
    (ofDecisionTree t).eval x = t.eval ((toZModSpace ι).symm x) := by
  induction t with
  | leaf _ => rfl
  | node i t₀ t₁ ih₀ ih₁ =>
    simp only [ofDecisionTree, eval_node, dotProduct_single, mul_one,
      Cslib.DecisionTree.eval_node, toZModSpace_symm_apply, ih₀, ih₁]
    rcases zmod2_eq_zero_or_one (x i) with hx | hx <;> simp [hx, bitEquiv]

/-- Every function on `ι → ZMod 2` is computed by a parity decision tree of depth at most `|ι|`. -/
theorem exists_computes [Fintype ι] (f : (ι → ZMod 2) → β) :
    ∃ t : ParityDecisionTree ι β, t.Computes f ∧ t.depth ≤ Fintype.card ι := by
  classical
  obtain ⟨t, ht, hdepth⟩ :=
    Cslib.DecisionTree.exists_computes (fun b : ι → Bool => f (toZModSpace ι b))
  refine ⟨ofDecisionTree t, fun x => ?_, by simpa using hdepth⟩
  rw [eval_ofDecisionTree, ht]
  exact congrArg f ((toZModSpace ι).apply_symm_apply x)

/-- The parity decision tree complexity `PDT(f)`: minimum depth of a PDT computing `f`. -/
noncomputable def complexity [Fintype ι] (f : (ι → ZMod 2) → β) : ℕ :=
  sInf {d | ∃ t : ParityDecisionTree ι β, t.Computes f ∧ t.depth ≤ d}

/-- Upper bound on `PDT(f)` from any PDT computing `f`. -/
theorem complexity_le_depth [Fintype ι] {f : (ι → ZMod 2) → β} {t : ParityDecisionTree ι β}
    (ht : t.Computes f) : complexity f ≤ t.depth :=
  Nat.sInf_le ⟨t, ht, le_rfl⟩

/-- `PDT(f)` is at most the number of coordinates. -/
theorem complexity_le_card [Fintype ι] (f : (ι → ZMod 2) → β) :
    complexity f ≤ Fintype.card ι := by
  obtain ⟨t, ht, hd⟩ := exists_computes f
  exact (complexity_le_depth ht).trans hd

end ParityDecisionTree

/-- **Conjecture 1.1 (`conj:LRC`)**: the Log-rank conjecture of Lovász and Saks (1993), recalled
directly from `CslibFrontier.Computability.Communication.Rank`. -/
public abbrev logRankConjecture : Prop :=
  Cslib.Communication.LogRankConjecture

/-- **Conjecture 1.2 (`conj:XORLRC`)**: the XOR log-rank conjecture. There exists a constant `c`
such that every Boolean function `f : 𝔽₂ⁿ → {-1, 1}` has parity decision tree complexity at most
`c * (⌊log₂ |supp(f̂)|⌋ + 1) ^ c`. -/
def xorLogRankConjecture : Prop :=
  ∃ c : ℕ, ∀ (n : ℕ) (f : (Fin n → ZMod 2) → ℝ), IsBooleanSign f →
    ParityDecisionTree.complexity f ≤ c * (Nat.log 2 (fourierSparsity f) + 1) ^ c

/-- Characterization of `xorLogRankConjecture`. -/
theorem xorLogRankConjecture_iff :
    xorLogRankConjecture ↔
      ∃ c : ℕ, ∀ (n : ℕ) (f : (Fin n → ZMod 2) → ℝ), IsBooleanSign f →
        ParityDecisionTree.complexity f ≤ c * (Nat.log 2 (fourierSparsity f) + 1) ^ c := by
  rfl

/-- The polylogarithmic-folding greedy conjecture from Section 1.2 & Section 3: there exist
constants `c > 0` and `p : ℕ` such that every nonconstant Boolean function `f : 𝔽₂ⁿ → {-1, 1}`
(with `|𝒮| ≥ 2`) admits distinct `γ₁, γ₂ ∈ 𝔽₂ⁿ` with
`|(𝒮 + γ₁) ∩ (𝒮 + γ₂)| ≥ c * |𝒮| / (log₂ |𝒮| + 1) ^ p`. -/
def polylogFoldingConjecture : Prop :=
  ∃ (c : ℝ) (p : ℕ), 0 < c ∧
    ∀ (n : ℕ) (f : (Fin n → ZMod 2) → ℝ), IsBooleanSign f → 2 ≤ fourierSparsity f →
      ∃ γ₁ γ₂ : Fin n → ZMod 2, γ₁ ≠ γ₂ ∧
        c * (fourierSparsity f : ℝ) / ((Nat.log 2 (fourierSparsity f) + 1 : ℕ) : ℝ) ^ p ≤
          (foldingSize (fourierSupport f) γ₁ γ₂ : ℝ)

/-- Characterization of `polylogFoldingConjecture`. -/
theorem polylogFoldingConjecture_iff :
    polylogFoldingConjecture ↔
      ∃ (c : ℝ) (p : ℕ), 0 < c ∧
        ∀ (n : ℕ) (f : (Fin n → ZMod 2) → ℝ), IsBooleanSign f → 2 ≤ fourierSparsity f →
          ∃ γ₁ γ₂ : Fin n → ZMod 2, γ₁ ≠ γ₂ ∧
            c * (fourierSparsity f : ℝ) / ((Nat.log 2 (fourierSparsity f) + 1 : ℕ) : ℝ) ^ p ≤
              (foldingSize (fourierSupport f) γ₁ γ₂ : ℝ) := by
  rfl

/-- **Conjecture 1.4 (`conj:manydir`, Mande–Sanyal 2020)**: there exist constants
`α, β ∈ (0, 1)` such that for every Boolean function `f : 𝔽₂ⁿ → {-1, 1}`, setting
`𝒮 = supp(f̂)`,
`Pr_{γ₁, γ₂ ∈ 𝒮}[|(𝒮 + γ₁) ∩ (𝒮 + γ₂)| > |𝒮| ^ β] ≥ α`. -/
def mandeSanyalConjecture : Prop :=
  ∃ α β : ℝ, 0 < α ∧ α < 1 ∧ 0 < β ∧ β < 1 ∧
    ∀ (n : ℕ) (f : (Fin n → ZMod 2) → ℝ), IsBooleanSign f →
      let S := fourierSupport f
      α ≤ uniformProb (S ×ˢ S) fun p => ((S.card : ℝ) ^ β) < (foldingSize S p.1 p.2 : ℝ)

/-- Characterization of `mandeSanyalConjecture`. -/
theorem mandeSanyalConjecture_iff :
    mandeSanyalConjecture ↔
      ∃ α β : ℝ, 0 < α ∧ α < 1 ∧ 0 < β ∧ β < 1 ∧
        ∀ (n : ℕ) (f : (Fin n → ZMod 2) → ℝ), IsBooleanSign f →
          let S := fourierSupport f
          α ≤ uniformProb (S ×ˢ S) fun p => ((S.card : ℝ) ^ β) < (foldingSize S p.1 p.2 : ℝ) := by
  rfl

end Papers.arxiv_2312_09400
