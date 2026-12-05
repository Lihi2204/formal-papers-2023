module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eshan Chattopadhyay, Jesse Goodman, Mohit
   Gurumukhani, "Extractors for Polynomial Sources over $\mathbb{F}_2$", arXiv:2309.11019,
   https://arxiv.org/abs/2309.11019. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.FieldTheory.Finite.BinaryField
public import Mathlib.Algebra.Polynomial.Basic
public import Papers.arxiv_2309_11019.Defs
import CslibFrontier.Foundations.BooleanAnalysis.LowDegree.Dimension
import CslibFrontier.Foundations.Data.BitString.Basic
import CslibFrontier.Foundations.Data.MvPolynomial.Degrees
import CslibFrontier.Foundations.Data.MvPolynomial.Substitution
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 5.1: Sidon Sets and Sumset-Free Quadratic Polynomial NOBF Sources

This module formalizes Section 5.1 of arXiv:2309.11019 (`sections/impossibility.tex:13-76`):

## Main results

* `fact_vector_rep_additive_bijection` (`fact:vector-rep-additive-bijection`,
  `sections/impossibility.tex:31`): the coordinate map `φ : 𝔽_{2^t} → 𝔽₂^t` is an additive
  bijection.
* `lem_multilinear_polynomial_weight_degree_counterexample`: counterexample over `𝔽₄`
  (`p(x) = x⁴ + x³`, degree `4`, binary Hamming weight `1`) showing that literal Lemma 5.4
  (`sections/impossibility.tex:38`) requires bounding the Hamming weight of *every* supported
  monomial exponent (as in Kopparty 2010 Lemma 2.3.1), rather than only the leading degree `d`.
* `lem_multilinear_polynomial_weight_degree` (`lem:multilinear-polynomial-weight-degree`,
  repaired): if every supported exponent of `p : (BinaryField t)[X]` has binary Hamming weight at
  most `w` (in particular, any monomial `c * X ^ d` of weight `w`), then `φ(p(φ⁻¹(y)))` has
  multilinear degree at most `w` over `𝔽₂`.
* `claim_2_poly_sidon_set` (`claim:2-poly-sidon-set`, `sections/impossibility.tex:45`): for every
  `t ≥ 1`, there exists a degree-`2` polynomial NOBF source on `2 * t` bits with min-entropy `t`
  uniformly sampling a Sidon set.
* `claim_sidon_no_sumset` (`sections/impossibility.tex:61`) and
  `cor_2_poly_nobf_no_small_sumset` (`sections/impossibility.tex:73`): Sidon sets contain no
  sumset `A + B` with `|A| ≥ 2, |B| ≥ 3`.
-/

public section

namespace Papers.arxiv_2309_11019

open Cslib Cslib.BitString Cslib.BinaryField Cslib.Probability Cslib.Probability.PMF Finset
open Polynomial Module
open scoped BigOperators ENNReal NNReal

/-! ### Section 5.1: Binary Hamming weight, Kopparty's lemma, and cubic Sidon sets -/

/-- Binary Hamming weight (popcount) of a natural number `d`: the number of `1`-bits in the
binary representation of `d`. -/
@[expose] def binaryHammingWeight : ℕ → ℕ
  | 0 => 0
  | n + 1 => (n + 1) % 2 + binaryHammingWeight ((n + 1) / 2)

/-- Binary Hamming weight of `0` is `0`. -/
@[simp] theorem binaryHammingWeight_zero : binaryHammingWeight 0 = 0 := by
  simp [binaryHammingWeight]

/-- Binary Hamming weight of `1` is `1`. -/
@[simp] theorem binaryHammingWeight_one : binaryHammingWeight 1 = 1 := by
  simp [binaryHammingWeight]

/-- Binary Hamming weight of `3` is `2`. -/
theorem binaryHammingWeight_three : binaryHammingWeight 3 = 2 := by
  simp [binaryHammingWeight]

/-- Binary Hamming weight of `4` is `1`. -/
theorem binaryHammingWeight_four : binaryHammingWeight 4 = 1 := by
  simp [binaryHammingWeight]

/-- Doubling preserves binary Hamming weight. -/
theorem binaryHammingWeight_two_mul (m : ℕ) :
    binaryHammingWeight (2 * m) = binaryHammingWeight m := by
  cases m with
  | zero => rfl
  | succ k =>
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, binaryHammingWeight]
    have hmod : (2 * k + 1 + 1) % 2 = 0 := by omega
    have hdiv : (2 * k + 1 + 1) / 2 = k + 1 := by omega
    rw [hmod, hdiv, zero_add]

/-- `binaryHammingWeight (2 * m + 1) = binaryHammingWeight m + 1`. -/
theorem binaryHammingWeight_two_mul_add_one (m : ℕ) :
    binaryHammingWeight (2 * m + 1) = binaryHammingWeight m + 1 := by
  rw [binaryHammingWeight]
  have hmod : (2 * m + 1) % 2 = 1 := by omega
  have hdiv : (2 * m + 1) / 2 = m := by omega
  rw [hmod, hdiv, add_comm]

/-- **Fact 5.3** (`fact:vector-rep-additive-bijection`, `sections/impossibility.tex:31-34`):
for every `t ≥ 1`, the vector-representation map `φ : 𝔽_{2^t} → 𝔽₂^t` is an additive bijection. -/
theorem fact_vector_rep_additive_bijection {t : ℕ} (ht : t ≠ 0) :
    (∀ x y : BinaryField t, equivBits ht (x + y) = equivBits ht x + equivBits ht y) ∧
    Function.Bijective (equivBits ht) :=
  ⟨fun x y ↦ (equivBits ht).map_add x y, (equivBits ht).bijective⟩

/-- Applying a `ZMod 2`-linear map to a tuple of degree-`≤ w` Boolean functions produces
degree-`≤ w` coordinates. -/
private theorem linear_comp_mem_lowDegree {m t w : ℕ}
    {f : BitString m → BinaryField t} {ht : t ≠ 0}
    (hf : ∀ i : Fin t, (fun y ↦ bitEquiv.symm (equivBits ht (f y) i)) ∈
      lowDegree (ZMod 2) (Fin m) w)
    (T : BinaryField t →ₗ[ZMod 2] BinaryField t) (i : Fin t) :
    (fun y ↦ bitEquiv.symm (equivBits ht (T (f y)) i)) ∈ lowDegree (ZMod 2) (Fin m) w := by
  let b := BinaryField.basis ht
  have hcoord (z : BinaryField t) (j : Fin t) :
      bitEquiv.symm (equivBits ht z j) = b.repr z j := by
    rw [BinaryField.equivBits_apply, bitEquiv.symm_apply_apply]
  have hfs : ∀ (s : Finset (Fin t)) (g : Fin t → (Fin t →₀ ZMod 2)),
      (∑ j ∈ s, g j) i = ∑ j ∈ s, g j i := by
    intro s g
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp [Finset.sum_insert ha]
  have hT_expand (y : BitString m) :
      bitEquiv.symm (equivBits ht (T (f y)) i) =
      ∑ j : Fin t, b.repr (T (b j)) i * bitEquiv.symm (equivBits ht (f y) j) := by
    rw [hcoord]
    have hfy : f y = ∑ j : Fin t, b.repr (f y) j • b j := (b.sum_repr (f y)).symm
    conv_lhs => rw [hfy]
    rw [map_sum, map_sum, hfs]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, map_smul, Finsupp.smul_apply, smul_eq_mul, hcoord, mul_comm]
  have hfun : (fun y ↦ bitEquiv.symm (equivBits ht (T (f y)) i)) =
      ∑ j : Fin t, b.repr (T (b j)) i • (fun y ↦ bitEquiv.symm (equivBits ht (f y) j)) := by
    funext y
    rw [hT_expand y, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ by simp [Pi.smul_apply, smul_eq_mul]
  rw [hfun]
  exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (hf j)

/-- Pointwise field product of two `BinaryField t`-valued maps of degrees `≤ w₁` and `≤ w₂` has
coordinatewise multilinear degree `≤ w₁ + w₂`. -/
private theorem mul_field_mem_lowDegree {m t w₁ w₂ : ℕ} {ht : t ≠ 0}
    {f g : BitString m → BinaryField t}
    (hf : ∀ i : Fin t, (fun y ↦ bitEquiv.symm (equivBits ht (f y) i)) ∈
      lowDegree (ZMod 2) (Fin m) w₁)
    (hg : ∀ i : Fin t, (fun y ↦ bitEquiv.symm (equivBits ht (g y) i)) ∈
      lowDegree (ZMod 2) (Fin m) w₂)
    (i : Fin t) :
    (fun y ↦ bitEquiv.symm (equivBits ht (f y * g y) i)) ∈
      lowDegree (ZMod 2) (Fin m) (w₁ + w₂) := by
  let b := BinaryField.basis ht
  have hcoord (z : BinaryField t) (j : Fin t) :
      bitEquiv.symm (equivBits ht z j) = b.repr z j := by
    rw [BinaryField.equivBits_apply, bitEquiv.symm_apply_apply]
  have hfs : ∀ (s : Finset (Fin t)) (g : Fin t → (Fin t →₀ ZMod 2)),
      (∑ j ∈ s, g j) i = ∑ j ∈ s, g j i := by
    intro s g
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp [Finset.sum_insert ha]
  have hexpand (y : BitString m) :
      bitEquiv.symm (equivBits ht (f y * g y) i) =
      ∑ j : Fin t, ∑ l : Fin t,
        b.repr (b j * b l) i *
          (bitEquiv.symm (equivBits ht (f y) j) * bitEquiv.symm (equivBits ht (g y) l)) := by
    rw [hcoord]
    have hfy : f y = ∑ j : Fin t, b.repr (f y) j • b j := (b.sum_repr (f y)).symm
    have hgy : g y = ∑ l : Fin t, b.repr (g y) l • b l := (b.sum_repr (g y)).symm
    conv_lhs => rw [hfy, hgy]
    rw [Finset.sum_mul, map_sum, hfs]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum, map_sum, hfs]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [smul_mul_smul_comm, map_smul, Finsupp.smul_apply, smul_eq_mul, hcoord, hcoord, mul_comm]
  have hfun : (fun y ↦ bitEquiv.symm (equivBits ht (f y * g y) i)) =
      ∑ j : Fin t, ∑ l : Fin t,
        b.repr (b j * b l) i •
          ((fun y ↦ bitEquiv.symm (equivBits ht (f y) j)) *
            (fun y ↦ bitEquiv.symm (equivBits ht (g y) l))) := by
    funext y
    rw [hexpand y, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_apply]
    refine Finset.sum_congr rfl fun l _ ↦ by simp [Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
  rw [hfun]
  exact Submodule.sum_mem _ fun j _ ↦ Submodule.sum_mem _ fun l _ ↦
    Submodule.smul_mem _ _ (mul_mem_lowDegree (hf j) (hg l))

/-- For any exponent `d : ℕ`, the monomial map `y ↦ φ(φ⁻¹(y) ^ d)` has coordinatewise multilinear
degree at most `binaryHammingWeight d`. -/
private theorem pow_mem_lowDegree_weight {t : ℕ} (ht : t ≠ 0) (d : ℕ) :
    ∀ i : Fin t,
      (fun y : BitString t ↦ bitEquiv.symm (equivBits ht (((equivBits ht).symm y) ^ d) i)) ∈
        lowDegree (ZMod 2) (Fin t) (binaryHammingWeight d) := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    rcases Nat.eq_zero_or_pos d with rfl | hd_pos
    · intro i
      simp only [pow_zero, binaryHammingWeight_zero]
      exact const_mem_lowDegree (R := ZMod 2) 0 _
    · -- Frobenius squaring `z ↦ z ^ 2` is `ZMod 2`-linear in `BinaryField t`.
      let frob : BinaryField t →ₗ[ZMod 2] BinaryField t :=
        { toFun := fun z ↦ z ^ 2
          map_add' := fun a b ↦ by
            have h2 : (2 : BinaryField t) = 0 := CharTwo.two_eq_zero
            linear_combination (a * b) * h2
          map_smul' := fun c a ↦ by
            fin_cases c
            · change ((0 : ZMod 2) • a) ^ 2 = (0 : ZMod 2) • a ^ 2
              simp
            · change ((1 : ZMod 2) • a) ^ 2 = (1 : ZMod 2) • a ^ 2
              simp }
      have hhalf_lt : d / 2 < d := Nat.div_lt_self hd_pos (by norm_num)
      have hih := ih (d / 2) hhalf_lt
      have hsq : ∀ i : Fin t,
          (fun y : BitString t ↦
            bitEquiv.symm (equivBits ht ((((equivBits ht).symm y) ^ (d / 2)) ^ 2) i)) ∈
            lowDegree (ZMod 2) (Fin t) (binaryHammingWeight (d / 2)) :=
        fun i ↦ linear_comp_mem_lowDegree hih frob i
      have hmod : d % 2 = 0 ∨ d % 2 = 1 := Nat.mod_two_eq_zero_or_one d
      rcases hmod with h0 | h1
      · have hd_eq : d = 2 * (d / 2) := by omega
        have hw : binaryHammingWeight d = binaryHammingWeight (d / 2) := by
          conv_lhs => rw [hd_eq]
          exact binaryHammingWeight_two_mul (d / 2)
        intro i
        rw [hw]
        have hpow (y : BitString t) : ((equivBits ht).symm y) ^ d =
            (((equivBits ht).symm y) ^ (d / 2)) ^ 2 := by
          conv_lhs => rw [hd_eq, mul_comm, pow_mul]
        simpa only [hpow] using hsq i
      · have hd_eq : d = 2 * (d / 2) + 1 := by omega
        have hw : binaryHammingWeight d = binaryHammingWeight (d / 2) + 1 := by
          conv_lhs => rw [hd_eq]
          exact binaryHammingWeight_two_mul_add_one (d / 2)
        have hid : ∀ j : Fin t,
            (fun y : BitString t ↦ bitEquiv.symm (equivBits ht ((equivBits ht).symm y) j)) ∈
              lowDegree (ZMod 2) (Fin t) 1 := by
          intro j
          have hfun : (fun y : BitString t ↦
                bitEquiv.symm (equivBits ht ((equivBits ht).symm y) j)) =
              fun y ↦ bitVal (ZMod 2) (y j) := by
            funext y
            rw [AddEquiv.apply_symm_apply, bitEquiv_symm_apply]
          rw [hfun]
          exact bitVal_mem_lowDegree j
        intro i
        rw [hw]
        have hpow (y : BitString t) : ((equivBits ht).symm y) ^ d =
            (((equivBits ht).symm y) ^ (d / 2)) ^ 2 * ((equivBits ht).symm y) := by
          conv_lhs => rw [hd_eq, pow_succ, mul_comm 2 (d / 2), pow_mul]
        simpa only [hpow] using mul_field_mem_lowDegree hsq hid i

/-- **Lemma 5.4 (repaired)** (`lem:multilinear-polynomial-weight-degree`,
`sections/impossibility.tex:38-41`, cf. Kopparty 2010 Lemma 2.3.1): if every exponent `k` in the
support of `p : Polynomial (BinaryField t)` has binary Hamming weight at most `w` (in particular,
if `p` is a monomial `c * X ^ d` with `binaryHammingWeight d ≤ w`), then `φ(p(φ⁻¹(y)))` is
represented coordinatewise by multilinear polynomials over `𝔽₂` of degree at most `w`. -/
theorem lem_multilinear_polynomial_weight_degree {t w : ℕ} (ht : t ≠ 0)
    (p : Polynomial (BinaryField t))
    (hp : ∀ k ∈ p.support, binaryHammingWeight k ≤ w) :
    ∃ q : BitString t → BitString t,
      (∀ i : Fin t, (fun y ↦ bitEquiv.symm (q y i)) ∈ lowDegree (ZMod 2) (Fin t) w) ∧
      ∀ x : BinaryField t, equivBits ht (p.eval x) = q (equivBits ht x) := by
  let q : BitString t → BitString t := fun y ↦ equivBits ht (p.eval ((equivBits ht).symm y))
  refine ⟨q, fun i ↦ ?_, fun x ↦ by simp [q]⟩
  have hsum (y : BitString t) :
      bitEquiv.symm (q y i) =
      ∑ k ∈ p.support,
        bitEquiv.symm (equivBits ht (p.coeff k * ((equivBits ht).symm y) ^ k) i) := by
    have heval : p.eval ((equivBits ht).symm y) =
        ∑ k ∈ p.support, p.coeff k * ((equivBits ht).symm y) ^ k := Polynomial.eval_eq_sum
    simp only [q, heval, map_sum, Finset.sum_apply, map_sum]
  have hfun : (fun y ↦ bitEquiv.symm (q y i)) =
      ∑ k ∈ p.support,
        fun y ↦ bitEquiv.symm (equivBits ht (p.coeff k * ((equivBits ht).symm y) ^ k) i) := by
    funext y; rw [hsum y, Finset.sum_apply]
  rw [hfun]
  refine Submodule.sum_mem _ fun k hk ↦ ?_
  have hmon := pow_mem_lowDegree_weight ht k
  have hconst : ∀ j : Fin t,
      (fun _ : BitString t ↦ bitEquiv.symm (equivBits ht (p.coeff k) j)) ∈
        lowDegree (ZMod 2) (Fin t) 0 := fun j ↦ const_mem_lowDegree 0 _
  have hprod := mul_field_mem_lowDegree hconst hmon i
  rw [zero_add] at hprod
  exact lowDegree_mono (hp k hk) hprod

/-- Monomial specialization of Lemma 5.4: for `p(x) = x ^ d`, `φ(x ^ d)` has degree at most
`binaryHammingWeight d`. -/
theorem lem_multilinear_monomial_weight_degree {t d : ℕ} (ht : t ≠ 0) :
    ∃ q : BitString t → BitString t,
      (∀ i : Fin t, (fun y ↦ bitEquiv.symm (q y i)) ∈
        lowDegree (ZMod 2) (Fin t) (binaryHammingWeight d)) ∧
      ∀ x : BinaryField t, equivBits ht (x ^ d) = q (equivBits ht x) := by
  have hp : ∀ k ∈ (Polynomial.X ^ d : Polynomial (BinaryField t)).support,
      binaryHammingWeight k ≤ binaryHammingWeight d := by
    intro k hk
    rw [Polynomial.support_X_pow] at hk
    rw [Finset.mem_singleton.mp hk]
  simpa only [Polynomial.eval_pow, Polynomial.eval_X] using
    lem_multilinear_polynomial_weight_degree ht (Polynomial.X ^ d) hp

/-- **Counterexample to literal Lemma 5.4** (`lem:multilinear-polynomial-weight-degree`,
`sections/impossibility.tex:38-41`): over `𝔽₄ = BinaryField 2`, the polynomial `p(X) = X⁴ + X³`
has degree `d = 4` with binary Hamming weight `w = 1`, yet `φ ∘ p ∘ φ⁻¹` is not represented by
degree-`≤ 1` polynomials over `𝔽₂` (its sum over `𝔽₄` is `1 ≠ 0`, whereas every degree-`≤ 1`
function on `𝔽₂²` sums to `0`). -/
theorem lem_multilinear_polynomial_weight_degree_counterexample :
    ∃ (p : Polynomial (BinaryField 2)),
      p.natDegree = 4 ∧ binaryHammingWeight p.natDegree = 1 ∧
      ¬ ∃ q : BitString 2 → BitString 2,
          (∀ i : Fin 2, (fun y ↦ bitEquiv.symm (q y i)) ∈
            lowDegree (ZMod 2) (Fin 2) (binaryHammingWeight p.natDegree)) ∧
          ∀ x : BinaryField 2,
            equivBits (by norm_num : 2 ≠ 0) (p.eval x) = q (equivBits (by norm_num : 2 ≠ 0) x) := by
  let ht : 2 ≠ 0 := by norm_num
  let p : Polynomial (BinaryField 2) := Polynomial.X ^ 4 + Polynomial.X ^ 3
  have hdeg : p.natDegree = 4 := by
    dsimp only [p]
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · exact Polynomial.natDegree_X_pow 4
    · rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_X_pow]; norm_num
  have hwt : binaryHammingWeight p.natDegree = 1 := by
    rw [hdeg]; exact binaryHammingWeight_four
  refine ⟨p, hdeg, hwt, ?_⟩
  rintro ⟨q, hq_deg, hq_eq⟩
  rw [hwt] at hq_deg
  -- Step 1: Every degree-`≤ 1` function `f : BitString 2 → ZMod 2` sums to `0` over `BitString 2`.
  have hsum_low (f : BitString 2 → ZMod 2) (hf : f ∈ lowDegree (ZMod 2) (Fin 2) 1) :
      ∑ y : BitString 2, f y = 0 := by
    induction hf using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨S, hS, rfl⟩ := hg
      have hcard_lt : #S < 2 := by exact_mod_cast Nat.lt_succ_of_le hS
      obtain ⟨j, hj⟩ : ∃ j : Fin 2, j ∉ S := by
        by_contra hno
        push Not at hno
        have hsub : (Finset.univ : Finset (Fin 2)) ⊆ S := fun j _ ↦ hno j
        have hc := Finset.card_le_card hsub
        rw [Finset.card_univ, Fintype.card_fin] at hc
        omega
      let ej : BitString 2 := Pi.single j true
      have hinv (y : BitString 2) : monomial (ZMod 2) S (y + ej) = monomial (ZMod 2) S y := by
        simp only [monomial_apply]
        congr 1
        refine propext ⟨fun h k hk ↦ ?_, fun h k hk ↦ ?_⟩
        · have hkj : k ≠ j := fun heq ↦ hj (heq ▸ hk)
          simpa [ej, Pi.single_eq_of_ne hkj] using h k hk
        · have hkj : k ≠ j := fun heq ↦ hj (heq ▸ hk)
          simpa [ej, Pi.single_eq_of_ne hkj] using h k hk
      -- Pair `y` with `y + ej` (which is distinct from `y` since `ej j = true`).
      have hpair : ∑ y : BitString 2, monomial (ZMod 2) S y =
          (∑ y ∈ Finset.univ.filter (fun y : BitString 2 ↦ y j = false),
            monomial (ZMod 2) S y) +
          (∑ y ∈ Finset.univ.filter (fun y : BitString 2 ↦ y j = true),
            monomial (ZMod 2) S y) := by
        rw [← Finset.sum_union]
        · congr 1; ext y; simp
        · exact Finset.disjoint_filter.mpr fun y _ h0 h1 ↦ by simp [h0] at h1
      have hbij : ∑ y ∈ Finset.univ.filter (fun y : BitString 2 ↦ y j = true),
            monomial (ZMod 2) S y =
          ∑ y ∈ Finset.univ.filter (fun y : BitString 2 ↦ y j = false),
            monomial (ZMod 2) S y := by
        refine Finset.sum_nbij' (· + ej) (· + ej) ?_ ?_ ?_ ?_ ?_
        · intro y hy
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.add_apply, ej,
            Pi.single_eq_same, Bool.add_eq_xor] at hy ⊢
          simp [hy]
        · intro y hy
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.add_apply, ej,
            Pi.single_eq_same, Bool.add_eq_xor] at hy ⊢
          simp [hy]
        · intro y _; exact BitString.add_cancel_right y ej
        · intro y _; exact BitString.add_cancel_right y ej
        · intro y _; exact (hinv y).symm
      rw [hpair, hbij]
      generalize (∑ y ∈ Finset.univ.filter (fun y : BitString 2 ↦ y j = false),
        monomial (ZMod 2) S y) = s
      fin_cases s <;> decide
    | zero => simp
    | add g₁ g₂ _ _ ih₁ ih₂ => simp [Finset.sum_add_distrib, ih₁, ih₂]
    | smul c g _ ih => simp [← Finset.mul_sum, ih]
  -- Step 2: Therefore `∑ x : BinaryField 2, p.eval x = 0`.
  have hsum_zero : ∑ x : BinaryField 2, p.eval x = 0 := by
    apply (equivBits ht).injective
    rw [map_sum, map_zero]
    funext i
    apply bitEquiv.symm.injective
    rw [Pi.zero_apply, Bool.zero_eq_false, bitEquiv_symm_false, Finset.sum_apply, map_sum]
    have hsum_q : ∑ x : BinaryField 2, bitEquiv.symm (equivBits ht (p.eval x) i) =
        ∑ y : BitString 2, bitEquiv.symm (q y i) := by
      simp_rw [hq_eq]
      exact Fintype.sum_equiv (equivBits ht).toEquiv _ _ fun _ ↦ rfl
    rw [hsum_q]
    exact hsum_low _ (hq_deg i)
  -- Step 3: Yet `∑ x : BinaryField 2, (x^4 + x^3) = 1 ≠ 0` because `|BinaryField 2| = 4`.
  have hcard4 : Fintype.card (BinaryField 2) = 4 := by
    have h1 := Fintype.card_congr (equivBits ht).toEquiv
    rw [BitString.card] at h1
    exact h1
  have hx4 (x : BinaryField 2) : x ^ 4 = x := by
    have := FiniteField.pow_card x
    rwa [hcard4] at this
  have hx3 (x : BinaryField 2) : x ^ 3 = if x = 0 then 0 else 1 := by
    by_cases hx : x = 0
    · subst hx; simp
    · rw [ite_eq_right hx]
      have hcard_sub : Fintype.card (BinaryField 2) - 1 = 3 := by omega
      have := FiniteField.pow_card_sub_one_eq_one x hx
      rwa [hcard_sub] at this
  have hsum_x : ∑ x : BinaryField 2, x = 0 := by
    apply (equivBits ht).injective
    rw [map_sum, map_zero]
    funext i
    have hsum_bits : ∑ x : BinaryField 2, equivBits ht x i = ∑ y : BitString 2, y i :=
      Fintype.sum_equiv (equivBits ht).toEquiv _ _ fun _ ↦ rfl
    rw [Finset.sum_apply, hsum_bits]
    apply bitEquiv.symm.injective
    rw [Pi.zero_apply, Bool.zero_eq_false, bitEquiv_symm_false, map_sum]
    have hbit : (fun y : BitString 2 ↦ bitEquiv.symm (y i)) ∈ lowDegree (ZMod 2) (Fin 2) 1 := by
      have : (fun y : BitString 2 ↦ bitEquiv.symm (y i)) = fun y ↦ bitVal (ZMod 2) (y i) := by
        funext y; exact bitEquiv_symm_apply (y i)
      rw [this]
      exact bitVal_mem_lowDegree i
    exact hsum_low _ hbit
  have hsum_x3 : ∑ x : BinaryField 2, x ^ 3 = 1 := by
    simp_rw [hx3]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : BinaryField 2)), ite_eq_left rfl, zero_add]
    have hones : ∑ x ∈ (Finset.univ : Finset (BinaryField 2)).erase 0,
        (if x = 0 then (0 : BinaryField 2) else 1) =
        ∑ _x ∈ (Finset.univ : Finset (BinaryField 2)).erase 0, (1 : BinaryField 2) :=
      Finset.sum_congr rfl fun x hx ↦ ite_eq_right (Finset.ne_of_mem_erase hx)
    have h3one : (3 : ℕ) • (1 : BinaryField 2) = 1 + 1 + 1 := by
      rw [show (3 : ℕ) = 1 + 1 + 1 from rfl, add_nsmul, add_nsmul, one_nsmul]
    rw [hones, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      hcard4, show 4 - 1 = 3 by norm_num, h3one, CharTwo.add_self_eq_zero, zero_add]
  have hsum_p : ∑ x : BinaryField 2, p.eval x = 1 := by
    have hpt (x : BinaryField 2) : p.eval x = x ^ 4 + x ^ 3 := by simp [p]
    simp_rw [hpt, Finset.sum_add_distrib, hx4, hsum_x, hsum_x3, zero_add]
  exact one_ne_zero (hsum_p.symm.trans hsum_zero)

/-- In any field of characteristic `2`, the graph `{(x, x ^ 3)}` is a Sidon set:
if `a + b = c + d` and `a ^ 3 + b ^ 3 = c ^ 3 + d ^ 3` with `a ≠ b`, then `{a, b} = {c, d}`. -/
private theorem cube_sidon_char_two {F : Type*} [Field F] [CharP F 2]
    {a b c d : F} (hab : a ≠ b) (hsum : a + b = c + d) (hcube : a ^ 3 + b ^ 3 = c ^ 3 + d ^ 3) :
    ({a, b} : Set F) = {c, d} := by
  have hs_ne : a + b ≠ 0 := by
    intro h0
    exact hab (by
      have h1 := congrArg (· + b) h0
      rw [add_assoc, CharTwo.add_self_eq_zero, add_zero, zero_add] at h1
      exact h1)
  have hfactor (u v : F) : u ^ 3 + v ^ 3 = (u + v) * ((u + v) ^ 2 + u * v) := by
    have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
    linear_combination (-2 * u ^ 2 * v - 2 * u * v ^ 2) * h2
  rw [hfactor a b, hfactor c d, ← hsum] at hcube
  have hmul : a * b = c * d := by
    have h1 := mul_left_cancel₀ hs_ne hcube
    have h2 := congrArg ((a + b) ^ 2 + ·) h1
    simp only [← add_assoc, CharTwo.add_self_eq_zero, zero_add] at h2
    exact h2
  have hroot : (c + a) * (c + b) = 0 := by
    have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
    linear_combination c * hsum + hmul + (c ^ 2 + c * d) * h2
  rcases mul_eq_zero.mp hroot with hca | hcb
  · have hac : c = a := by
      have h1 := congrArg (· + a) hca
      rw [add_assoc, CharTwo.add_self_eq_zero, add_zero, zero_add] at h1
      exact h1
    subst hac
    have hbd : b = d := add_left_cancel hsum
    subst hbd
    rfl
  · have hbc : c = b := by
      have h1 := congrArg (· + b) hcb
      rw [add_assoc, CharTwo.add_self_eq_zero, add_zero, zero_add] at h1
      exact h1
    subst hbc
    have had : a = d := by
      rw [add_comm c d] at hsum
      exact add_right_cancel hsum
    subst had
    rw [Set.pair_comm]

/-- **Claim 5.5** (`claim:2-poly-sidon-set`, `sections/impossibility.tex:45-57`):
for every `t ≥ 1` (with `n = 2 * t`), there exists a degree-`2` binary polynomial NOBF source `Y`
on `BitString (2 * t)` with `minEntropy Y = t` that uniformly samples a Sidon set. -/
theorem claim_2_poly_sidon_set {t : ℕ} (ht : 0 < t) :
    ∃ (Y : PMF (BitString (2 * t))) (S : Finset (BitString (2 * t))) (hS : S.Nonempty),
      IsBinaryPolyNOBFSource 2 t Y ∧
      minEntropy Y = (t : ℝ) ∧
      Y = PMF.uniformOfFinset S hS ∧
      IsBinarySidon (S : Set (BitString (2 * t))) := by
  classical
  have ht0 : t ≠ 0 := ht.ne'
  obtain ⟨q, hq_deg, hq_eq⟩ := lem_multilinear_monomial_weight_degree (d := 3) ht0
  rw [binaryHammingWeight_three] at hq_deg
  -- Lift each coordinate of `q` to an `MvPolynomial` of total degree `≤ 2`.
  have hQ_ex : ∀ j : Fin t, ∃ Q : MvPolynomial (Fin t) (ZMod 2),
      Q.totalDegree ≤ 2 ∧
      ∀ y : BitString t, MvPolynomial.eval ((zmod2EquivBitString t).symm y) Q =
        bitEquiv.symm (q y j) := by
    intro j
    have hj := hq_deg j
    rw [lowDegree_eq_map_restrictTotalDegree] at hj
    obtain ⟨Q, hQ_mem, hQ_eq⟩ := hj
    refine ⟨Q, (MvPolynomial.mem_restrictTotalDegree _ _ _).mp hQ_mem, fun y ↦ ?_⟩
    have h1 := congrFun hQ_eq y
    simp only [AlgHom.toLinearMap_apply] at h1
    rw [← h1]
    exact (aeval_bitVal_eq_eval Q y).symm
  choose Q hQ_deg hQ_eval using hQ_ex
  let f : BitString t → BitString (2 * t) := fun y ↦
    Fin.append y (q y) ∘ Fin.cast (two_mul t)
  have hf_inj : Function.Injective f := by
    intro y₁ y₂ h
    funext i
    have hi := congrFun h (Fin.cast (two_mul t).symm (Fin.castAdd t i))
    simpa [f, Fin.append_left] using hi
  let S : Finset (BitString (2 * t)) := Finset.univ.image f
  have hS_ne : S.Nonempty := Finset.univ_nonempty.image f
  let Y : PMF (BitString (2 * t)) := PMF.uniformOfFinset S hS_ne
  -- Step 1: Show `Y` is a binary degree-`2` polynomial NOBF source with `t` good coordinates.
  have hY_nobf : IsBinaryPolyNOBFSource 2 t Y := by
    let G : Finset (Fin (2 * t)) := Finset.univ.image (fun i : Fin t ↦ ⟨i.1, by omega⟩)
    have hG_card : G.card = t := by
      rw [Finset.card_image_of_injective _ (fun a b h ↦ Fin.ext (Fin.mk.inj h)),
        Finset.card_univ, Fintype.card_fin]
    let eG : Fin t ≃ G :=
      { toFun := fun i ↦ ⟨⟨i.1, by omega⟩, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
        invFun := fun g ↦ ⟨g.1.1, by
          obtain ⟨i, -, hi⟩ := Finset.mem_image.mp g.2
          have : g.1.1 = i.1 := by
            have := congrArg Fin.val hi; exact this.symm
          omega⟩
        left_inv := fun i ↦ Fin.ext rfl
        right_inv := fun g ↦ Subtype.ext (Fin.ext rfl) }
    let P : Fin (2 * t) → MvPolynomial G (ZMod 2) := fun idx ↦
      if h : idx ∈ G then MvPolynomial.X ⟨idx, h⟩
      else MvPolynomial.rename eG (Q ⟨idx.1 - t, by
        have hge : t ≤ idx.1 := by
          by_contra hlt
          push Not at hlt
          exact h (Finset.mem_image.mpr ⟨⟨idx.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        omega⟩)
    refine ⟨G, hG_card, P, fun idx hidx ↦ dite_eq_left hidx, fun idx hidx ↦ ?_, ?_⟩
    · simp only [P, hidx, ↓reduceDIte]
      exact (MvPolynomial.totalDegree_rename_le eG _).trans (hQ_deg _)
    · -- Match `Y.map (zmod2EquivBitString (2 * t)).symm` with `(U_{G → ZMod 2}).map eval P`.
      have hY_map : Y = (PMF.uniformOfFintype (BitString t)).map f := by
        ext z
        rw [PMF.map_apply, PMF.uniformOfFinset_apply]
        simp only [S, PMF.uniformOfFintype_apply]
        by_cases hz : z ∈ Finset.univ.image f
        · obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp hz
          rw [ite_eq_left (Finset.mem_image_of_mem f (Finset.mem_univ y)),
            tsum_eq_single y (fun y' hy' ↦ ite_eq_right fun h ↦ hy' (hf_inj h.symm)),
            ite_eq_left rfl, Finset.card_image_of_injective _ hf_inj, Finset.card_univ]
        · rw [ite_eq_right hz, eq_comm, tsum_eq_zero_iff]
          intro y
          exact ite_eq_right fun h ↦
            hz (by rw [h]; exact Finset.mem_image_of_mem f (Finset.mem_univ y))
      let eDom : (BitString t) ≃ (G → ZMod 2) :=
        (zmod2EquivBitString t).symm.toEquiv.trans (Equiv.arrowCongr eG (Equiv.refl (ZMod 2)))
      have hunif : PMF.uniformOfFintype (G → ZMod 2) =
          (PMF.uniformOfFintype (BitString t)).map eDom := by
        rw [PMF.uniformOfFintype_map_equiv]
      rw [hY_map, hunif, PMF.map_comp, PMF.map_comp]
      congr 1
      funext y
      funext idx
      simp only [Function.comp_apply, zmod2EquivBitString_symm_apply, eDom, Equiv.trans_apply]
      by_cases hidx : idx ∈ G
      · simp only [P, hidx, ↓reduceDIte, MvPolynomial.eval_X]
        have hlt : idx.1 < t := by
          obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hidx
          have : idx.1 = i.1 := by have := congrArg Fin.val hi; exact this.symm
          omega
        have hfi : f y idx = y ⟨idx.1, hlt⟩ := by
          simp only [f, Function.comp_apply]
          have hadd : Fin.cast (two_mul t) idx = Fin.castAdd t ⟨idx.1, hlt⟩ := rfl
          rw [hadd, Fin.append_left]
        rw [hfi]
        rfl
      · simp only [P, hidx, ↓reduceDIte, MvPolynomial.eval_rename]
        have hge : t ≤ idx.1 := by
          by_contra hlt
          push Not at hlt
          exact hidx (Finset.mem_image.mpr ⟨⟨idx.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        have hfi : f y idx = q y ⟨idx.1 - t, by omega⟩ := by
          simp only [f, Function.comp_apply]
          have hadd : Fin.cast (two_mul t) idx =
              Fin.natAdd t ⟨idx.1 - t, by omega⟩ := Fin.ext (by simp; omega)
          rw [hadd, Fin.append_right]
        rw [hfi, ← hQ_eval ⟨idx.1 - t, by omega⟩ y]
        congr 1
  -- Step 2: Show `S` is a binary Sidon set.
  have hS_sidon : IsBinarySidon (S : Set (BitString (2 * t))) := by
    intro a ha b hb c hc d hd hab hcd hne hadd
    obtain ⟨ya, -, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨yb, -, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨yc, -, rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨yd, -, rfl⟩ := Finset.mem_image.mp hd
    let xa := (equivBits ht0).symm ya
    let xb := (equivBits ht0).symm yb
    let xc := (equivBits ht0).symm yc
    let xd := (equivBits ht0).symm yd
    have hya : equivBits ht0 xa = ya := (equivBits ht0).apply_symm_apply ya
    have hyb : equivBits ht0 xb = yb := (equivBits ht0).apply_symm_apply yb
    have hyc : equivBits ht0 xc = yc := (equivBits ht0).apply_symm_apply yc
    have hyd : equivBits ht0 xd = yd := (equivBits ht0).apply_symm_apply yd
    have hfst : ya + yb = yc + yd := by
      funext i
      have hi := congrFun hadd (Fin.cast (two_mul t).symm (Fin.castAdd t i))
      simpa [f, Fin.append_left] using hi
    have hsnd : q ya + q yb = q yc + q yd := by
      funext i
      have hi := congrFun hadd (Fin.cast (two_mul t).symm (Fin.natAdd t i))
      simp only [f, Pi.add_apply, Function.comp_apply, Fin.cast_cast, Fin.cast_refl, id_eq,
        Fin.append_right] at hi
      exact hi
    have hx_sum : xa + xb = xc + xd := by
      apply (equivBits ht0).injective
      rw [map_add, map_add, hya, hyb, hyc, hyd, hfst]
    have hx_cube : xa ^ 3 + xb ^ 3 = xc ^ 3 + xd ^ 3 := by
      apply (equivBits ht0).injective
      rw [map_add, map_add, hq_eq xa, hq_eq xb, hq_eq xc, hq_eq xd, hya, hyb, hyc, hyd, hsnd]
    have hx_ne : xa ≠ xb := fun h ↦ hab (by rw [← hya, ← hyb, h])
    have hpair := cube_sidon_char_two hx_ne hx_sum hx_cube
    apply hne
    have hfa : f ya = f (equivBits ht0 xa) := by rw [hya]
    have hfb : f yb = f (equivBits ht0 xb) := by rw [hyb]
    have hfc : f yc = f (equivBits ht0 xc) := by rw [hyc]
    have hfd : f yd = f (equivBits ht0 xd) := by rw [hyd]
    rw [hfa, hfb, hfc, hfd]
    have himg := congrArg (Set.image (f ∘ equivBits ht0)) hpair
    simpa only [Set.image_pair, Function.comp_apply] using himg
  exact ⟨Y, S, hS_ne, hY_nobf, minEntropy_of_isBinaryPolyNOBFSource hY_nobf, rfl, hS_sidon⟩

/-- **Claim 5.6** (`sections/impossibility.tex:61-69`): if `S ⊆ 𝔽₂ⁿ` is a Sidon set, then no
sumset `A + B` with `|A| ≥ 2` and `|B| ≥ 3` is contained in `S`. -/
theorem claim_sidon_no_sumset {n : ℕ} {S : Set (BitString n)} (hS : IsBinarySidon S)
    {A B : Finset (BitString n)} (hA : 2 ≤ A.card) (hB : 3 ≤ B.card) :
    ¬ (∀ a ∈ A, ∀ b ∈ B, a + b ∈ S) := by
  intro hsub
  obtain ⟨a₁, ha₁, a₂, ha₂, ha_ne⟩ := Finset.one_lt_card.mp (by omega : 1 < A.card)
  -- Pick `b₁, b₂ ∈ B` distinct with `b₁ + b₂ ≠ a₁ + a₂`.
  obtain ⟨b₁, hb₁⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
  have hB1 : 2 ≤ (B.erase b₁).card := by rw [Finset.card_erase_of_mem hb₁]; omega
  obtain ⟨b₂, hb₂_er, b₃, hb₃_er, hb23⟩ := Finset.one_lt_card.mp (by omega : 1 < (B.erase b₁).card)
  have hb₂ : b₂ ∈ B := Finset.mem_of_mem_erase hb₂_er
  have hb₃ : b₃ ∈ B := Finset.mem_of_mem_erase hb₃_er
  have hb12 : b₁ ≠ b₂ := (Finset.ne_of_mem_erase hb₂_er).symm
  have hb13 : b₁ ≠ b₃ := (Finset.ne_of_mem_erase hb₃_er).symm
  have hpair : ∃ b' ∈ B, b₁ ≠ b' ∧ a₁ + a₂ ≠ b₁ + b' := by
    by_cases h : a₁ + a₂ = b₁ + b₂
    · refine ⟨b₃, hb₃, hb13, ?_⟩
      intro h'
      exact hb23 (add_left_cancel (h.symm.trans h'))
    · exact ⟨b₂, hb₂, hb12, h⟩
  obtain ⟨b', hb', hb1_ne, hdiff⟩ := hpair
  have h1 : a₁ + b₁ ≠ a₁ + b' := fun h ↦ hb1_ne (add_left_cancel h)
  have h2 : a₂ + b₁ ≠ a₂ + b' := fun h ↦ hb1_ne (add_left_cancel h)
  have hneq_pair : ({a₁ + b₁, a₁ + b'} : Set (BitString n)) ≠ {a₂ + b₁, a₂ + b'} := by
    intro heq
    have hmem : a₁ + b₁ ∈ ({a₂ + b₁, a₂ + b'} : Set (BitString n)) := by
      rw [← heq]; exact Set.mem_insert _ _
    rcases hmem with h_l | h_r
    · exact ha_ne (add_right_cancel h_l)
    · apply hdiff
      have h_eq : a₁ + b₁ = a₂ + b' := h_r
      have h_add := congrArg (· + (a₂ + b₁)) h_eq
      calc a₁ + a₂ = (a₁ + b₁) + (a₂ + b₁) := by
              rw [show (a₁ + b₁) + (a₂ + b₁) = a₁ + a₂ + (b₁ + b₁) by abel,
                BitString.add_self, add_zero]
        _ = (a₂ + b') + (a₂ + b₁) := h_add
        _ = b₁ + b' := by
              rw [show (a₂ + b') + (a₂ + b₁) = (a₂ + a₂) + (b₁ + b') by abel,
                BitString.add_self, zero_add]
  have hsum_eq : (a₁ + b₁) + (a₁ + b') = (a₂ + b₁) + (a₂ + b') := by
    calc (a₁ + b₁) + (a₁ + b') = (a₁ + a₁) + (b₁ + b') := by abel
      _ = b₁ + b' := by rw [BitString.add_self, zero_add]
      _ = (a₂ + a₂) + (b₁ + b') := by rw [BitString.add_self, zero_add]
      _ = (a₂ + b₁) + (a₂ + b') := by abel
  exact hS _ (hsub a₁ ha₁ b₁ hb₁) _ (hsub a₁ ha₁ b' hb') _ (hsub a₂ ha₂ b₁ hb₁)
    _ (hsub a₂ ha₂ b' hb') h1 h2 hneq_pair hsum_eq

/-- **Corollary 5.7** (`sections/impossibility.tex:73-75`): for every `t ≥ 1`, there exists a
degree-`2` polynomial NOBF source `Y` on `2 * t` bits with `minEntropy Y = t` whose support
contains no sumset `A + B` with `|A| ≥ 2` and `|B| ≥ 3`. -/
theorem cor_2_poly_nobf_no_small_sumset {t : ℕ} (ht : 0 < t) :
    ∃ Y : PMF (BitString (2 * t)),
      IsBinaryPolyNOBFSource 2 t Y ∧
      minEntropy Y = (t : ℝ) ∧
      ∀ A B : Finset (BitString (2 * t)), 2 ≤ A.card → 3 ≤ B.card →
        ¬ (∀ a ∈ A, ∀ b ∈ B, a + b ∈ Y.support) := by
  obtain ⟨Y, S, hS, hnobf, hmin, rfl, hsidon⟩ := claim_2_poly_sidon_set ht
  refine ⟨PMF.uniformOfFinset S hS, hnobf, hmin, fun A B hA hB ↦ ?_⟩
  have hsupp : (PMF.uniformOfFinset S hS).support = (S : Set (BitString (2 * t))) := by
    ext x; simp [PMF.mem_support_iff, PMF.uniformOfFinset_apply]
  rw [hsupp]
  exact claim_sidon_no_sumset hsidon hA hB


end Papers.arxiv_2309_11019
