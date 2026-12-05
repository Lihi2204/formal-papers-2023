module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: H. Chaggara, A. Gahami, and N. Ben
   Romdhane, "Some Expansion Formulas for Brenke Polynomial Sets", arXiv:2301.13643,
   https://arxiv.org/abs/2301.13643. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_13643.Defs
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import PaperLib.Analysis.OrthogonalPolynomials.DunklOperator
public import PaperLib.Analysis.SpecialFunctions.GaussHypergeomSum

import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# $XD$-Expansions and Integral Representations of Transfer Operators

Formalization of Sections 2.2 and 2.3 of Chaggara, Gahami, and Ben Romdhane,
*Some Expansion Formulas for Brenke Polynomial Sets* (`arXiv:2301.13643`):

* **Section 2.2 ($XD$-Expansion of $\theta$, Proposition 2.1)**: Pochhammer symbols (`pochhammer`),
  $XD$-expansion coefficients (`xdCoeff`, Eq. 2.12), exponential generating function identity
  (Eq. 2.11), and the polynomial operator identity
  $\theta = \sum_{k=0}^\infty \frac{\phi_k}{k!} X^k D^k$ (Eq. 2.10, `transferPoly_eq_xdExpansion`).
* **Section 2.3.1 (Hypergeometric Transformation)**: Generalized hypergeometric series and
  functions (`genHypergeomCoeff`, `genHypergeomSeries`, `genHypergeom`, Eq. 2.13), the
  multi-variable Euler Beta integral representation for $\theta({}_rF_s)$ (Eq. 2.16,
  `transferSeries_multi_hyp_integral`), and its $XD$-expansion (Eq. 2.18).
* **Section 2.3.2 (Particular Hypergeometric Transformation and Chu–Vandermonde)**: The single-pair
  Beta integral representation (Eq. 2.19, `transferSeries_hypergeom_integral`), Chu–Vandermonde
  summation (Eq. 2.21, `chuVandermonde`), and the reduced $XD$-expansion (Eq. 2.20).
* **Section 2.3.3 (Dunkl Operator on the Real Line)**: Dunkl factorials $\gamma_\mu(n)$
  (`dunklFact`, Eq. 2.24), lowering identification with `Polynomial.dunklOp` (Eq. 2.23), the
  Dunkl exponential `dunklExp` (Eq. 2.29), the integral representation of Proposition 2.4
  (Eq. 2.26), and the Dunkl intertwining operator $V_\mu$ (Eq. 2.30).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

open Complex Finset MeasureTheory Nat Polynomial PowerSeries Set

namespace Papers.arxiv_2301_13643

/-! ### Section 2.2: Pochhammer Symbols and $XD$-Expansion of $\theta$ -/

section XDExpansion

/-- The rising Pochhammer symbol $(a)_n = a(a+1)\cdots(a+n-1)$ evaluated at `a : R`. -/
def pochhammer {R : Type*} [CommRing R] (a : R) (n : ℕ) : R :=
  (ascPochhammer R n).eval a

@[simp] theorem pochhammer_zero {R : Type*} [CommRing R] (a : R) :
    pochhammer a 0 = 1 := by
  simp [pochhammer]

theorem pochhammer_one {R : Type*} [CommRing R] (a : R) :
    pochhammer a 1 = a := by
  simp [pochhammer]

@[simp] theorem pochhammer_succ_right {R : Type*} [CommRing R] (a : R) (n : ℕ) :
    pochhammer a (n + 1) = pochhammer a n * (a + (n : R)) := by
  simp [pochhammer, ascPochhammer_succ_right]

theorem pochhammer_succ_left {R : Type*} [CommRing R] (a : R) (n : ℕ) :
    pochhammer a (n + 1) = a * pochhammer (a + 1) n := by
  simp [pochhammer, ascPochhammer_succ_left]

theorem pochhammer_one_eval {R : Type*} [CommRing R] (n : ℕ) :
    pochhammer (1 : R) n = (n ! : R) := by
  simp [pochhammer, ascPochhammer_eval_one]

theorem pochhammer_ne_zero {K : Type*} [Field K] {a : K}
    (ha : ∀ k : ℕ, a + (k : K) ≠ 0) (n : ℕ) :
    pochhammer a n ≠ 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pochhammer_succ_right]
      exact mul_ne_zero ih (ha n)

theorem pochhammer_neg_nat_eq_descFactorial {R : Type*} [CommRing R] (k m : ℕ) :
    pochhammer (-(k : R)) m = (-1 : R) ^ m * (k.descFactorial m : R) := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [pochhammer_succ_right, ih, Nat.descFactorial_succ, Nat.cast_mul, pow_succ]
      by_cases hmk : m ≤ k
      · rw [Nat.cast_sub hmk]
        ring
      · have h0 : k.descFactorial m = 0 := Nat.descFactorial_of_lt (by omega)
        simp [h0]

@[simp] theorem pochhammer_neg_nat {K : Type*} [Field K] [CharZero K] (k m : ℕ) :
    pochhammer (-(k : K)) m =
      if m ≤ k then (-1 : K) ^ m * (k ! : K) / ((k - m)! : K) else 0 := by
  rw [pochhammer_neg_nat_eq_descFactorial]
  split_ifs with hmk
  · have hfac : ((k - m)! : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hdesc : (k.descFactorial m : K) * ((k - m)! : K) = (k ! : K) := by
      have hnat : k.descFactorial m * (k - m)! = k ! := by
        rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm (m !) (k.choose m)]
        exact Nat.choose_mul_factorial_mul_factorial hmk
      exact_mod_cast hnat
    rw [← hdesc]
    field_simp [hfac]
  · have h0 : k.descFactorial m = 0 := Nat.descFactorial_of_lt (by omega)
    simp [h0]

/-- The $k$-th $XD$-expansion coefficient $\phi_k$ of the transfer operator $\theta$ (Eq. 2.12). -/
def xdCoeff {K : Type*} [Field K] (b₁ b₂ : ℕ → K) (k : ℕ) : K :=
  (-1 : K) ^ k * ∑ m ∈ Finset.range (k + 1),
    (pochhammer (-(k : K)) m / (m ! : K)) * (b₂ m / b₁ m)

/-- Binomial-coefficient form of `xdCoeff`:
$\phi_k = \sum_{m=0}^k (-1)^{k-m} \binom{k}{m} \frac{b_m^{(2)}}{b_m^{(1)}}$. -/
theorem xdCoeff_eq_sum_choose {K : Type*} [Field K] [CharZero K] (b₁ b₂ : ℕ → K) (k : ℕ) :
    xdCoeff b₁ b₂ k = ∑ m ∈ Finset.range (k + 1),
      (-1 : K) ^ (k - m) * (k.choose m : K) * (b₂ m / b₁ m) := by
  unfold xdCoeff
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  simp only [Finset.mem_range] at hm
  have hmk : m ≤ k := by omega
  rw [pochhammer_neg_nat, ite_eq_left_iff.mpr (fun h ↦ absurd hmk h)]
  have hm_ne : (m ! : K) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  have hkm_ne : ((k - m)! : K) ≠ 0 := Nat.cast_ne_zero.mpr (k - m).factorial_ne_zero
  have hchoose : (k.choose m : K) * (m ! : K) * ((k - m)! : K) = (k ! : K) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hmk
  have hsign : (-1 : K) ^ k * (-1 : K) ^ m = (-1 : K) ^ (k - m) := by
    rw [← pow_add]
    have hpar : k + m = (k - m) + 2 * m := by omega
    rw [hpar, pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
  rw [← hchoose]
  calc
    (-1 : K) ^ k * (((-1 : K) ^ m * ((k.choose m : K) * (m ! : K) * ((k - m)! : K)) /
        ((k - m)! : K)) / (m ! : K) * (b₂ m / b₁ m))
      = ((-1 : K) ^ k * (-1 : K) ^ m) * (k.choose m : K) * (b₂ m / b₁ m) := by
          field_simp [hm_ne, hkm_ne]
    _ = (-1 : K) ^ (k - m) * (k.choose m : K) * (b₂ m / b₁ m) := by rw [hsign]

/-- Exponential generating identity $e^{-t} \theta(e^t) = \sum_{k=0}^\infty \frac{\phi_k}{k!} t^k$
(Eq. 2.11). -/
theorem rescale_neg_one_exp_mul_transferSeries_exp {K : Type*} [Field K] [CharZero K]
    (b₁ b₂ : ℕ → K) :
    PowerSeries.rescale (-1 : K) (PowerSeries.exp K) *
        transferSeries b₁ b₂ (PowerSeries.exp K) =
      PowerSeries.mk fun k ↦ xdCoeff b₁ b₂ k / (k ! : K) := by
  ext k
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, ← Finset.sum_flip,
    PowerSeries.coeff_mk, xdCoeff_eq_sum_choose, Finset.sum_div]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  simp only [Finset.mem_range] at hm
  have hmk : m ≤ k := by omega
  simp only [PowerSeries.coeff_rescale, coeff_transferSeries, PowerSeries.coeff_exp,
    map_div₀, map_one, map_natCast, Nat.sub_sub_self hmk]
  have hm_ne : (m ! : K) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  have hkm_ne : ((k - m)! : K) ≠ 0 := Nat.cast_ne_zero.mpr (k - m).factorial_ne_zero
  have hch_ne : (k.choose m : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hmk).ne'
  have hchoose : (k.choose m : K) * (m ! : K) * ((k - m)! : K) = (k ! : K) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hmk
  rw [← hchoose]
  field_simp [hm_ne, hkm_ne, hch_ne]

private lemma transferPolyMap_X_pow_eq_xdExpansion {K : Type*} [Field K] [CharZero K]
    (b₁ b₂ : ℕ → K) (n : ℕ) :
    transferPolyMap b₁ b₂ (Polynomial.X ^ n) =
      ∑ k ∈ Finset.range (n + 1),
        Polynomial.C (xdCoeff b₁ b₂ k / (k ! : K)) * Polynomial.X ^ k *
          (Polynomial.derivative^[k] (Polynomial.X ^ n)) := by
  have hinner :
      ∀ k ∈ Finset.range (n + 1),
        Polynomial.C (xdCoeff b₁ b₂ k / (k ! : K)) * Polynomial.X ^ k *
          (Polynomial.derivative^[k] (Polynomial.X ^ n)) =
        Polynomial.C (xdCoeff b₁ b₂ k * (n.choose k : K)) * Polynomial.X ^ n := by
    intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [Polynomial.iterate_derivative_X_pow_eq_C_mul]
    have hk_ne : (k ! : K) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    have hdesc : (n.descFactorial k : K) = (n.choose k : K) * (k ! : K) := by
      exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose n k).trans (mul_comm _ _)
    calc
      Polynomial.C (xdCoeff b₁ b₂ k / (k ! : K)) * Polynomial.X ^ k *
          (Polynomial.C (n.descFactorial k : K) * Polynomial.X ^ (n - k))
        = (Polynomial.C (xdCoeff b₁ b₂ k / (k ! : K)) * Polynomial.C (n.descFactorial k : K)) *
            (Polynomial.X ^ k * Polynomial.X ^ (n - k)) := by ring
      _ = Polynomial.C (xdCoeff b₁ b₂ k * (n.choose k : K)) * Polynomial.X ^ n := by
          rw [← map_mul, ← pow_add, Nat.add_sub_of_le hkn, hdesc]; congr 2; field_simp [hk_ne]
  rw [Finset.sum_congr rfl hinner, ← Finset.sum_mul, ← map_sum, transferPolyMap_X_pow]
  congr 2
  simp_rw [xdCoeff_eq_sum_choose, Finset.sum_mul]
  rw [Finset.sum_sigma']
  let s := (Finset.range (n + 1)).sigma fun k ↦ Finset.range (k + 1)
  let t := (Finset.range (n + 1)).sigma fun m ↦ Finset.range (n - m + 1)
  have hst :
      ∑ x ∈ s, (-1 : K) ^ (x.1 - x.2) * (x.1.choose x.2 : K) * (b₂ x.2 / b₁ x.2) *
          (n.choose x.1 : K) =
        ∑ y ∈ t, (-1 : K) ^ y.2 * ((y.1 + y.2).choose y.1 : K) * (b₂ y.1 / b₁ y.1) *
          (n.choose (y.1 + y.2) : K) := by
    refine Finset.sum_nbij' (fun x ↦ ⟨x.2, x.1 - x.2⟩) (fun y ↦ ⟨y.1 + y.2, y.1⟩)
      (fun x hx ↦ ?_) (fun y hy ↦ ?_) (fun x hx ↦ ?_) (fun y _ ↦ ?_) (fun x hx ↦ ?_)
    · simp only [s, t, Finset.mem_sigma, Finset.mem_range] at hx ⊢; omega
    · simp only [s, t, Finset.mem_sigma, Finset.mem_range] at hy ⊢; omega
    · rcases x with ⟨k, m⟩
      simp only [s, Finset.mem_sigma, Finset.mem_range] at hx
      exact Sigma.ext (by dsimp; omega) (heq_of_eq rfl)
    · rcases y with ⟨m, j⟩
      exact Sigma.ext rfl (heq_of_eq (Nat.add_sub_cancel_left m j))
    · rcases x with ⟨k, m⟩
      simp only [s, Finset.mem_sigma, Finset.mem_range] at hx
      have h1 : m + (k - m) = k := by omega
      simp [h1]
  have hbij :
      ∑ x ∈ s, (-1 : K) ^ (x.1 - x.2) * (x.1.choose x.2 : K) * (b₂ x.2 / b₁ x.2) *
          (n.choose x.1 : K) =
        ∑ m ∈ Finset.range (n + 1), (b₂ m / b₁ m) * (n.choose m : K) *
          ∑ j ∈ Finset.range (n - m + 1), (-1 : K) ^ j * ((n - m).choose j : K) := by
    rw [hst, Finset.sum_sigma]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    simp only [Finset.mem_range] at hm
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp only [Finset.mem_range] at hj
    have hchoose_id :
        (n.choose (m + j) : K) * ((m + j).choose m : K) =
          (n.choose m : K) * ((n - m).choose j : K) := by
      have hnat : n.choose (m + j) * (m + j).choose m = n.choose m * (n - m).choose j := by
        have h := Nat.choose_mul (n := n) (k := m + j) (s := m) (by omega)
        rwa [Nat.add_sub_cancel_left] at h
      exact_mod_cast hnat
    calc
      (-1 : K) ^ j * ((m + j).choose m : K) * (b₂ m / b₁ m) * (n.choose (m + j) : K)
        = (-1 : K) ^ j * (b₂ m / b₁ m) * ((n.choose (m + j) : K) * ((m + j).choose m : K)) := by
            ring
      _ = (b₂ m / b₁ m) * (n.choose m : K) * ((-1 : K) ^ j * ((n - m).choose j : K)) := by
            rw [hchoose_id]; ring
  rw [hbij, Finset.sum_eq_single n]
  · simp
  · intro m hm hmn
    simp only [Finset.mem_range] at hm
    have halt : (∑ j ∈ Finset.range (n - m + 1), (-1 : K) ^ j * ((n - m).choose j : K)) =
        if n - m = 0 then 1 else 0 := by
      have hz : (∑ j ∈ Finset.range (n - m + 1), ((-1 : ℤ) ^ j * ((n - m).choose j : ℤ))) =
          if n - m = 0 then 1 else 0 := Int.alternating_sum_range_choose
      have hcast := congr_arg (Int.cast : ℤ → K) hz
      push_cast at hcast
      split_ifs at hcast ⊢ <;> simpa using hcast
    rw [halt, ite_eq_right_iff.mpr (fun h ↦ by omega), mul_zero]
  · intro hn; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) hn

/-- Proposition 2.1 (`\label{XDexpansion}`, Eq. 2.10): $XD$-expansion of the transfer operator
$\theta = \sum_{k=0}^\infty \frac{\phi_k}{k!} X^k D^k$ on polynomials. -/
theorem transferPoly_eq_xdExpansion {K : Type*} [Field K] [CharZero K] (b₁ b₂ : ℕ → K) (p : K[X]) :
    transferPolyMap b₁ b₂ p =
      ∑ k ∈ Finset.range (p.natDegree + 1),
        Polynomial.C (xdCoeff b₁ b₂ k / (k ! : K)) * Polynomial.X ^ k *
          (Polynomial.derivative^[k] p) := by
  have hp : p = ∑ n ∈ Finset.range (p.natDegree + 1),
      Polynomial.C (p.coeff n) * Polynomial.X ^ n := by
    simpa only [← Polynomial.C_mul_X_pow_eq_monomial] using Polynomial.as_sum_range p
  have hderiv_sum :
      ∀ k : ℕ,
        (Polynomial.derivative^[k]) p =
          ∑ n ∈ Finset.range (p.natDegree + 1),
            Polynomial.C (p.coeff n) * (Polynomial.derivative^[k] (Polynomial.X ^ n)) := by
    intro k
    induction k with
    | zero => simpa using hp
    | succ k ih =>
        rw [Function.iterate_succ_apply', ih, Polynomial.derivative_sum]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [Polynomial.derivative_C_mul, ← Function.iterate_succ_apply' Polynomial.derivative k]
  calc
    transferPolyMap b₁ b₂ p
      = transferPolyMap b₁ b₂
          (∑ n ∈ Finset.range (p.natDegree + 1), Polynomial.C (p.coeff n) * Polynomial.X ^ n) := by
          nth_rw 1 [hp]
    _ = ∑ n ∈ Finset.range (p.natDegree + 1),
          Polynomial.C (p.coeff n) * transferPolyMap b₁ b₂ (Polynomial.X ^ n) := by
          rw [map_sum]
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          rw [← Polynomial.smul_eq_C_mul, LinearMap.map_smul, Polynomial.smul_eq_C_mul]
    _ = ∑ n ∈ Finset.range (p.natDegree + 1),
          ∑ k ∈ Finset.range (p.natDegree + 1),
            Polynomial.C (xdCoeff b₁ b₂ k / (k ! : K)) * Polynomial.X ^ k *
              (Polynomial.C (p.coeff n) * (Polynomial.derivative^[k] (Polynomial.X ^ n))) := by
          refine Finset.sum_congr rfl fun n hn ↦ ?_
          simp only [Finset.mem_range] at hn
          rw [transferPolyMap_X_pow_eq_xdExpansion, Finset.mul_sum,
            ← Finset.sum_subset (Finset.range_mono (by omega : n + 1 ≤ p.natDegree + 1))]
          · refine Finset.sum_congr rfl fun k _ ↦ by ring
          · intro k hk hkn
            simp only [Finset.mem_range] at hk hkn
            rw [Polynomial.iterate_derivative_X_pow_eq_C_mul,
              Nat.descFactorial_of_lt (by omega : n < k)]
            simp
    _ = ∑ k ∈ Finset.range (p.natDegree + 1),
          Polynomial.C (xdCoeff b₁ b₂ k / (k ! : K)) * Polynomial.X ^ k *
            (Polynomial.derivative^[k] p) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [hderiv_sum k, Finset.mul_sum]

end XDExpansion

/-! ### Section 2.3.1 & 2.3.2: Hypergeometric Transformations and Chu–Vandermonde -/

section HypergeometricTransform

/-- The `k`-th coefficient of the generalized hypergeometric series
${}_rF_s((\alpha_r); (\beta_s); z)$ (Eq. 2.14). -/
def genHypergeomCoeff {K : Type*} [Field K] {r s : ℕ}
    (α : Fin r → K) (β : Fin s → K) (k : ℕ) : K :=
  ((∏ i, pochhammer (α i) k) / (∏ j, pochhammer (β j) k)) / (k ! : K)

@[simp] theorem genHypergeomCoeff_zero {K : Type*} [Field K] {r s : ℕ}
    (α : Fin r → K) (β : Fin s → K) : genHypergeomCoeff α β 0 = 1 := by
  simp [genHypergeomCoeff]

/-- The formal generalized hypergeometric power series ${}_rF_s((\alpha_r); (\beta_s); t)$. -/
def genHypergeomSeries {K : Type*} [Field K] {r s : ℕ}
    (α : Fin r → K) (β : Fin s → K) : PowerSeries K :=
  PowerSeries.mk (genHypergeomCoeff α β)

@[simp] theorem coeff_genHypergeomSeries {K : Type*} [Field K] {r s : ℕ}
    (α : Fin r → K) (β : Fin s → K) (k : ℕ) :
    PowerSeries.coeff k (genHypergeomSeries α β) = genHypergeomCoeff α β k := by
  simp [genHypergeomSeries]

/-- The analytic generalized hypergeometric function ${}_rF_s((\alpha_r); (\beta_s); z)$
(Eq. 2.14). -/
def genHypergeom {r s : ℕ} (α : Fin r → ℂ) (β : Fin s → ℂ) (z : ℂ) : ℂ :=
  ∑' k : ℕ, genHypergeomCoeff α β k * z ^ k

/-- The hypergeometric transfer ratio
$b_n^{(2)} / b_n^{(1)} = \prod_{i=1}^p (\gamma_i)_n / \prod_{i=1}^p (\delta_i)_n$ (Eq. 2.16). -/
def hypTransferSeq {K : Type*} [Field K] {p : ℕ} (γ δ : Fin p → K) (n : ℕ) : K :=
  (∏ i, pochhammer (γ i) n) / (∏ i, pochhammer (δ i) n)

@[simp] theorem hypTransferSeq_zero {K : Type*} [Field K] {p : ℕ} (γ δ : Fin p → K) :
    hypTransferSeq γ δ 0 = 1 := by simp [hypTransferSeq]

/-- Eq. (2.18) coefficient identity:
$\phi_k = (-1)^k \sum_{m=0}^k \frac{(-k)_m (\gamma_1)_m \cdots (\gamma_p)_m}
{m! (\delta_1)_m \cdots (\delta_p)_m}$. -/
theorem xdCoeff_hypTransferSeq {K : Type*} [Field K] {p : ℕ} (γ δ : Fin p → K) (k : ℕ) :
    xdCoeff (fun _ ↦ (1 : K)) (hypTransferSeq γ δ) k =
      (-1 : K) ^ k * ∑ m ∈ Finset.range (k + 1),
        genHypergeomCoeff (Fin.cons (-(k : K)) γ) δ m := by
  unfold xdCoeff hypTransferSeq genHypergeomCoeff; congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [div_one, Fin.prod_univ_succ, Fin.cons_zero]; simp only [Fin.cons_succ]; ring

/-- Eq. (2.18) (`\label{XDexpansionhypergeom}`): $XD$-expansion of the hypergeometric transfer
operator on polynomials. -/
theorem transferPoly_hyp_eq_xdExpansion {K : Type*} [Field K] [CharZero K] {p : ℕ}
    (γ δ : Fin p → K) (P : K[X]) :
    transferPolyMap (fun _ ↦ (1 : K)) (hypTransferSeq γ δ) P =
      ∑ k ∈ Finset.range (P.natDegree + 1),
        Polynomial.C ((-1 : K) ^ k / (k ! : K) *
          ∑ m ∈ Finset.range (k + 1), genHypergeomCoeff (Fin.cons (-(k : K)) γ) δ m) *
          Polynomial.X ^ k * (Polynomial.derivative^[k] P) := by
  rw [transferPoly_eq_xdExpansion]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [xdCoeff_hypTransferSeq, mul_div_right_comm]

/-- Chu–Vandermonde summation formula (Eq. 2.21, `\label{Chu}`):
${}_2F_1(-k, \gamma; \delta; 1) = \frac{(\delta - \gamma)_k}{(\delta)_k}$. -/
theorem chuVandermonde {K : Type*} [Field K] [CharZero K] (γ δ : K)
    (hδ : ∀ m : ℕ, δ + (m : K) ≠ 0) (k : ℕ) :
    ∑ m ∈ Finset.range (k + 1), genHypergeomCoeff ![-(k : K), γ] ![δ] m =
      pochhammer (δ - γ) k / pochhammer δ k := by
  induction k generalizing γ δ with
  | zero => simp
  | succ k ih =>
      have h_coeff : ∀ j : ℕ,
          genHypergeomCoeff ![-(↑(k + 1) : K), γ] ![δ] (j + 1) =
            genHypergeomCoeff ![-(k : K), γ] ![δ] (j + 1) -
              (γ / δ) * genHypergeomCoeff ![-(k : K), γ + 1] ![δ + 1] j := by
        intro j
        unfold genHypergeomCoeff
        simp only [Fin.prod_univ_two, Fin.prod_univ_one, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one]
        have hpoch_neg : pochhammer (-(↑(k + 1) : K)) (j + 1) =
            pochhammer (-(k : K)) (j + 1) - ((j + 1 : ℕ) : K) * pochhammer (-(k : K)) j := by
          rw [pochhammer_succ_left, pochhammer_succ_right, Nat.cast_succ]
          push_cast
          rw [show -((k : K) + 1) + 1 = -(k : K) by ring]
          ring
        rw [hpoch_neg, pochhammer_succ_left γ j, pochhammer_succ_left δ j]
        have hj_ne : ((j + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
        have hjfac_ne : (j ! : K) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
        have hδ0 : δ ≠ 0 := by simpa using hδ 0
        have hδj_ne : pochhammer (δ + 1) j ≠ 0 := by
          refine pochhammer_ne_zero (fun m hm ↦ ?_) j
          have h1 := hδ (m + 1)
          push_cast at h1 hm
          apply h1
          linear_combination hm
        rw [Nat.factorial_succ, Nat.cast_mul]
        field_simp [hj_ne, hjfac_ne, hδ0, hδj_ne]
      rw [Finset.sum_range_succ', genHypergeomCoeff_zero]
      simp_rw [h_coeff, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have htop_zero : genHypergeomCoeff ![-(k : K), γ] ![δ] (k + 1) = 0 := by
        unfold genHypergeomCoeff
        simp [pochhammer_neg_nat]
      have hsum1 :
          1 + ∑ j ∈ Finset.range (k + 1), genHypergeomCoeff ![-(k : K), γ] ![δ] (j + 1) =
            ∑ m ∈ Finset.range (k + 1), genHypergeomCoeff ![-(k : K), γ] ![δ] m := by
        rw [Finset.sum_range_succ _ k, htop_zero, add_zero]
        symm
        rw [Finset.sum_range_succ', genHypergeomCoeff_zero, add_comm]
      have hδ' : ∀ m : ℕ, (δ + 1) + (m : K) ≠ 0 := by
        intro m hm
        have h1 := hδ (m + 1)
        push_cast at h1 hm
        apply h1
        linear_combination hm
      rw [add_comm _ (1 : K), ← add_sub_assoc, hsum1, ih γ δ hδ, ih (γ + 1) (δ + 1) hδ']
      have hsub_eq : (δ + 1) - (γ + 1) = δ - γ := by ring
      rw [hsub_eq, pochhammer_succ_right (δ - γ) k, pochhammer_succ_left δ k]
      have hδk : pochhammer δ k ≠ 0 := pochhammer_ne_zero hδ k
      have hrel : δ * pochhammer (δ + 1) k = pochhammer δ k * (δ + (k : K)) := by
        rw [← pochhammer_succ_left, pochhammer_succ_right]
      calc
        pochhammer (δ - γ) k / pochhammer δ k -
            (γ / δ) * (pochhammer (δ - γ) k / pochhammer (δ + 1) k)
          = pochhammer (δ - γ) k *
              (1 / pochhammer δ k - γ / (δ * pochhammer (δ + 1) k)) := by ring
        _ = pochhammer (δ - γ) k *
              (1 / pochhammer δ k - γ / (pochhammer δ k * (δ + (k : K)))) := by rw [hrel]
        _ = pochhammer (δ - γ) k * (δ - γ + (k : K)) /
              (pochhammer δ k * (δ + (k : K))) := by
            have hdk_ne : δ + (k : K) ≠ 0 := hδ k
            field_simp [hδk, hdk_ne]
            ring
        _ = pochhammer (δ - γ) k * (δ - γ + (k : K)) /
              (δ * pochhammer (δ + 1) k) := by rw [hrel]

/-- Eq. (2.20) (`\label{xd dev hyp geo}`, with repaired denominator $(\delta)_k$):
$XD$-expansion of the single-parameter hypergeometric transfer operator. -/
theorem transferPoly_single_hyp_eq_xdExpansion {K : Type*} [Field K] [CharZero K]
    (γ δ : K) (hδ : ∀ m : ℕ, δ + (m : K) ≠ 0) (p : K[X]) :
    transferPolyMap (fun _ ↦ (1 : K)) (fun n ↦ pochhammer γ n / pochhammer δ n) p =
      ∑ k ∈ Finset.range (p.natDegree + 1),
        Polynomial.C ((-1 : K) ^ k / (k ! : K) *
          (pochhammer (δ - γ) k / pochhammer δ k)) *
          Polynomial.X ^ k * (Polynomial.derivative^[k] p) := by
  have hseq : (fun n ↦ pochhammer γ n / pochhammer δ n) =
      hypTransferSeq ![γ] ![δ] := by
    ext n; simp [hypTransferSeq]
  rw [hseq, transferPoly_hyp_eq_xdExpansion]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hcons : Fin.cons (-(k : K)) ![γ] = ![-(k : K), γ] := by
    ext i; fin_cases i <;> rfl
  rw [hcons, chuVandermonde γ δ hδ k]

private lemma betaIntegral_ne_zero_of_re_pos {u v : ℂ} (hu : 0 < u.re) (hv : 0 < v.re) :
    Complex.betaIntegral u v ≠ 0 := by
  rw [Complex.betaIntegral_eq_Gamma_mul_div u v hu hv]
  have huv : 0 < (u + v).re := by simp; linarith
  exact div_ne_zero
    (mul_ne_zero (Complex.Gamma_ne_zero_of_re_pos hu) (Complex.Gamma_ne_zero_of_re_pos hv))
    (Complex.Gamma_ne_zero_of_re_pos huv)

private lemma gamma_add_nat_div_gamma_of_re_pos {z : ℂ} (hz : 0 < z.re) (n : ℕ) :
    Complex.Gamma (z + (n : ℂ)) / Complex.Gamma z = pochhammer z n :=
  Complex.Gamma_add_nat_div_Gamma_eq z
    (fun _ h ↦ by have := congr_arg Complex.re h; simp at this; linarith)

private lemma betaIntegral_pochhammer_div {γ δ : ℂ} (hγ : 0 < γ.re) (hγδ : γ.re < δ.re)
    (n : ℕ) :
    ∫ t in (0 : ℝ)..1,
      (t : ℂ) ^ (γ - 1) * (1 - (t : ℂ)) ^ (δ - γ - 1) * (t : ℂ) ^ n =
      Complex.betaIntegral γ (δ - γ) * (pochhammer γ n / pochhammer δ n) := by
  have hsub : 0 < (δ - γ).re := by simp; linarith
  have hγn : 0 < (γ + (n : ℂ)).re := by simp; linarith
  have hδ : 0 < δ.re := hγ.trans hγδ
  have hδn : 0 < (δ + (n : ℂ)).re := by simp; linarith
  have hcongr :
      ∫ t in (0 : ℝ)..1,
        (t : ℂ) ^ (γ - 1) * (1 - (t : ℂ)) ^ (δ - γ - 1) * (t : ℂ) ^ n =
      ∫ t in (0 : ℝ)..1,
        (t : ℂ) ^ ((γ + (n : ℂ)) - 1) * ((1 : ℝ) - (t : ℂ)) ^ ((δ - γ) - 1) := by
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
      MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.1.ne'
    rw [← Complex.cpow_natCast (t : ℂ) n]
    calc
      (t : ℂ) ^ (γ - 1) * (1 - (t : ℂ)) ^ (δ - γ - 1) * (t : ℂ) ^ (n : ℂ)
        = ((t : ℂ) ^ (γ - 1) * (t : ℂ) ^ (n : ℂ)) * (1 - (t : ℂ)) ^ (δ - γ - 1) := by ring
      _ = (t : ℂ) ^ ((γ - 1) + (n : ℂ)) * ((1 : ℝ) - (t : ℂ)) ^ ((δ - γ) - 1) := by
          rw [← Complex.cpow_add _ _ ht0]; simp
      _ = (t : ℂ) ^ ((γ + (n : ℂ)) - 1) * ((1 : ℝ) - (t : ℂ)) ^ ((δ - γ) - 1) := by ring_nf
  rw [hcongr, Complex.betaIntegral_scaled (γ + (n : ℂ)) (δ - γ) zero_lt_one]
  simp only [Complex.ofReal_one, Complex.one_cpow, one_mul]
  have hsum_eq : (γ + (n : ℂ)) + (δ - γ) = δ + (n : ℂ) := by ring
  have hsum_eq0 : γ + (δ - γ) = δ := by ring
  rw [Complex.betaIntegral_eq_Gamma_mul_div (γ + (n : ℂ)) (δ - γ) hγn hsub,
    Complex.betaIntegral_eq_Gamma_mul_div γ (δ - γ) hγ hsub, hsum_eq, hsum_eq0]
  have hγ_ne : Complex.Gamma γ ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hγ
  have hδ_ne : Complex.Gamma δ ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hδ
  have hsub_ne : Complex.Gamma (δ - γ) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hsub
  have hδn_ne : Complex.Gamma (δ + (n : ℂ)) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hδn
  have hpochγ := gamma_add_nat_div_gamma_of_re_pos hγ n
  have hpochδ := gamma_add_nat_div_gamma_of_re_pos hδ n
  have hpochδ_ne : pochhammer δ n ≠ 0 := by rw [← hpochδ]; exact div_ne_zero hδn_ne hδ_ne
  rw [← hpochγ, ← hpochδ]
  field_simp [hγ_ne, hδ_ne, hsub_ne, hδn_ne, hpochδ_ne]

private lemma integral_tsum_power_weight {I : Set ℝ} (hI : MeasurableSet I)
    (hI_bdd : ∀ t ∈ I, |t| ≤ 1) {w : ℝ → ℂ} (hw : IntegrableOn w I volume)
    {C : ℂ} (hC : C ≠ 0) {q : ℕ → ℂ}
    (hmom : ∀ n : ℕ, ∫ t in I, (t : ℂ) ^ n * w t = C * q n)
    {a : ℕ → ℂ} {r : ℝ} (ha : Summable fun n ↦ ‖a n‖ * r ^ n)
    {z : ℂ} (hz : ‖z‖ < r) :
    ∑' n : ℕ, a n * q n * z ^ n =
      C⁻¹ * ∫ t in I, (∑' n : ℕ, a n * (z * (t : ℂ)) ^ n) * w t := by
  let F : ℕ → ℝ → ℂ := fun n t ↦ a n * ((z * (t : ℂ)) ^ n * w t)
  have hF_meas : ∀ n : ℕ, AEStronglyMeasurable (F n) (volume.restrict I) := by
    intro n
    have hcont : Continuous (fun t : ℝ ↦ a n * (z * (t : ℂ)) ^ n) := by fun_prop
    refine (hcont.aestronglyMeasurable.mul hw.aestronglyMeasurable).congr ?_
    filter_upwards with t
    simp only [F, Pi.mul_apply]
    ring
  have hF_bound : ∀ (n : ℕ) (t : ℝ), t ∈ I →
      ‖F n t‖ ≤ (‖a n‖ * r ^ n) * ‖w t‖ := by
    intro n t ht
    have hzt : ‖z‖ * |t| ≤ r :=
      (mul_le_mul_of_nonneg_left (hI_bdd t ht) (norm_nonneg z)).trans ((mul_one _).trans_le hz.le)
    simp only [F, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    calc
      ‖a n‖ * ((‖z‖ * |t|) ^ n * ‖w t‖)
        = (‖a n‖ * (‖z‖ * |t|) ^ n) * ‖w t‖ := by ring
      _ ≤ (‖a n‖ * r ^ n) * ‖w t‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hzt n) (norm_nonneg _))
            (norm_nonneg _)
  have hF_int : ∀ n : ℕ, Integrable (F n) (volume.restrict I) := by
    intro n
    refine Integrable.mono' (hw.norm.const_mul (‖a n‖ * r ^ n)) (hF_meas n) ?_
    filter_upwards [ae_restrict_mem hI] with t ht
    exact hF_bound n t ht
  have hF_sum : Summable fun n ↦ ∫ t in I, ‖F n t‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun n ↦ (setIntegral_mono_on (hF_int n).norm (hw.norm.const_mul _) hI
        (hF_bound n)).trans_eq (MeasureTheory.integral_const_mul _ _))
      (ha.mul_right _)
  have htsum_int := MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum
  have hterm : ∀ n : ℕ, ∫ t in I, F n t = C * (a n * q n * z ^ n) := by
    intro n
    have h1 : ∫ t in I, F n t = (a n * z ^ n) * ∫ t in I, (t : ℂ) ^ n * w t := by
      rw [← MeasureTheory.integral_const_mul]
      refine MeasureTheory.setIntegral_congr_fun hI fun t _ ↦ ?_
      simp only [F, mul_pow]; ring
    rw [h1, hmom n]; ring
  simp_rw [hterm, tsum_mul_left] at htsum_int
  have hrhs : ∫ t in I, (∑' n : ℕ, a n * (z * (t : ℂ)) ^ n) * w t =
      ∫ t in I, ∑' n : ℕ, F n t := by
    refine MeasureTheory.setIntegral_congr_fun hI fun t _ ↦ ?_
    simp only [F, ← tsum_mul_right]
    exact tsum_congr fun n ↦ by ring
  rw [hrhs, ← htsum_int, inv_mul_cancel_left₀ hC]

/-- Proposition (`\label{prophyper}`, Eq. 2.19 `\label{nnn}`): Euler Beta integral representation
of the single-pair hypergeometric transfer operator on analytic power series. -/
theorem transferSeries_hypergeom_integral {γ δ : ℂ} (hγ : 0 < γ.re) (hγδ : γ.re < δ.re)
    {a : ℕ → ℂ} {r : ℝ} (_hr : 0 < r) (ha : Summable fun n ↦ ‖a n‖ * r ^ n)
    {z : ℂ} (hz : ‖z‖ < r) :
    ∑' n : ℕ, a n * (pochhammer γ n / pochhammer δ n) * z ^ n =
      (Complex.betaIntegral γ (δ - γ))⁻¹ *
        ∫ t in (0 : ℝ)..1,
          (t : ℂ) ^ (γ - 1) * (1 - (t : ℂ)) ^ (δ - γ - 1) *
            (∑' n : ℕ, a n * (z * (t : ℂ)) ^ n) := by
  have hsub : 0 < (δ - γ).re := by simp; linarith
  let w : ℝ → ℂ := fun t ↦ (t : ℂ) ^ (γ - 1) * (1 - (t : ℂ)) ^ (δ - γ - 1)
  have hmain := integral_tsum_power_weight measurableSet_Ioo
    (fun _ ht ↦ abs_le.mpr ⟨by linarith [ht.1], ht.2.le⟩)
    ((Complex.betaIntegral_convergent hγ hsub).1.mono_set Set.Ioo_subset_Ioc_self)
    (betaIntegral_ne_zero_of_re_pos hγ hsub)
    (fun n ↦ by
      rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le zero_le_one, ← betaIntegral_pochhammer_div hγ hγδ n]
      exact intervalIntegral.integral_congr fun t _ ↦ by ring)
    ha hz
  rw [hmain, intervalIntegral.integral_of_le zero_le_one,
    MeasureTheory.integral_Ioc_eq_integral_Ioo]
  congr 1
  exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ mul_comm _ _

private lemma summable_norm_genHypergeomCoeff_mul {r s : ℕ}
    (α : Fin r → ℂ) (β : Fin s → ℂ) (hr : r ≤ s + 1)
    (hβ : ∀ (j : Fin s) (k : ℕ), pochhammer (β j) k ≠ 0)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    Summable fun k : ℕ ↦ ‖genHypergeomCoeff α β k‖ * ρ ^ k := by
  rcases eq_or_lt_of_le hρ0 with rfl | hρ_pos
  · refine summable_of_ne_finset_zero (s := {0}) fun k hk ↦ ?_
    simp only [Finset.mem_singleton] at hk; simp [hk]
  · let η : ℝ := (1 + ρ⁻¹) / 2
    have hη_gt_one : 1 < η := by
      have h1 : 1 < ρ⁻¹ := (one_lt_inv₀ hρ_pos).mpr hρ1
      dsimp [η]; linarith
    have hηρ_lt_one : η * ρ < 1 := by
      have hne : ρ ≠ 0 := hρ_pos.ne'
      dsimp [η]
      calc
        ((1 + ρ⁻¹) / 2) * ρ = (ρ + 1) / 2 := by field_simp [hne]
        _ < 1 := by linarith
    let d : Fin (s + 1) → ℕ → ℂ :=
      Fin.cons (fun k ↦ (k + 1 : ℂ)) (fun j k ↦ β j + (k : ℂ))
    have hd_prod : ∀ k : ℕ,
        ∏ l : Fin (s + 1), d l k = (k + 1 : ℂ) * ∏ j : Fin s, (β j + (k : ℂ)) := fun k ↦ by
      rw [Fin.prod_univ_succ]; rfl
    have hratio : ∀ k : ℕ,
        genHypergeomCoeff α β (k + 1) =
          genHypergeomCoeff α β k *
            ((∏ i : Fin r, (α i + (k : ℂ))) / (∏ l : Fin (s + 1), d l k)) := by
      intro k
      rw [hd_prod]
      unfold genHypergeomCoeff
      simp only [pochhammer_succ_right, Finset.prod_mul_distrib, Nat.factorial_succ, Nat.cast_mul,
        Nat.cast_succ]
      have hk1_ne : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
      have hkfac_ne : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
      have hβk_ne : (∏ j : Fin s, pochhammer (β j) k) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun j _ ↦ hβ j k
      have hβk1_ne : (∏ j : Fin s, (β j + (k : ℂ))) ≠ 0 := by
        refine Finset.prod_ne_zero_iff.mpr fun j _ h0 ↦ ?_
        have h1 := hβ j (k + 1)
        rw [pochhammer_succ_right, h0, mul_zero] at h1
        exact h1 rfl
      field_simp [hk1_ne, hkfac_ne, hβk_ne, hβk1_ne]
    let θ : ℝ := η ^ ((1 : ℝ) / ((r + 1 : ℕ) : ℝ))
    have hθ_gt_one : 1 < θ := Real.one_lt_rpow hη_gt_one (by positivity)
    have hη0 : 0 ≤ η := by linarith
    have hθ_pow : θ ^ r ≤ η := by
      have h1 : θ ^ (r : ℝ) = η ^ ((r : ℝ) / ((r + 1 : ℕ) : ℝ)) := by
        rw [← Real.rpow_mul hη0]; ring_nf
      have hdiv1 : (r : ℝ) / ((r + 1 : ℕ) : ℝ) ≤ 1 := by
        rw [div_le_one (by positivity)]; exact_mod_cast Nat.le_succ r
      rw [← Real.rpow_natCast, h1]
      exact (Real.rpow_le_rpow_of_exponent_le hη_gt_one.le hdiv1).trans_eq (Real.rpow_one η)
    have hd_lb : ∀ (l : Fin (s + 1)) (k : ℕ), (k : ℝ) - ‖d l 0‖ ≤ ‖d l k‖ := by
      intro l k
      refine Fin.cases ?_ ?_ l
      · have h0 : d 0 0 = 1 := by simp [d]
        have hk1 : d 0 k = ((k + 1 : ℕ) : ℂ) := by
          dsimp [d]; simp only [Fin.cons_zero]; push_cast; rfl
        rw [h0, hk1, norm_one, Complex.norm_natCast]; push_cast; linarith
      · intro j
        have hrel : d j.succ k = d j.succ 0 + (k : ℂ) := by simp [d]
        rw [hrel]
        have htri : ‖(k : ℂ)‖ ≤ ‖d j.succ 0 + (k : ℂ)‖ + ‖d j.succ 0‖ := by
          simpa [sub_eq_add_neg, add_comm] using norm_sub_le (d j.succ 0 + (k : ℂ)) (d j.succ 0)
        simp only [Complex.norm_natCast] at htri; linarith
    let B : ℝ := 2 + (∑ l : Fin (s + 1), ‖d l 0‖) +
      (∑ i : Fin r, ‖α i - d (Fin.castLE hr i) 0‖) / (θ - 1)
    obtain ⟨K₀, hK₀⟩ := exists_nat_ge B
    have hB_le : ∀ {k : ℕ} (hk : K₀ ≤ k) (l : Fin (s + 1)),
        2 + (∑ i : Fin r, ‖α i - d (Fin.castLE hr i) 0‖) / (θ - 1) ≤ ‖d l k‖ := by
      intro k hk l
      have hle : ‖d l 0‖ ≤ ∑ l' : Fin (s + 1), ‖d l' 0‖ :=
        Finset.single_le_sum (f := fun l' : Fin (s + 1) ↦ ‖d l' 0‖)
          (fun l' _ ↦ norm_nonneg _) (Finset.mem_univ l)
      have h1 := hd_lb l k
      have hkB : B ≤ (k : ℝ) := hK₀.trans (Nat.cast_le.mpr hk)
      dsimp [B] at hkB; linarith
    have hdiff_nonneg : 0 ≤ (∑ i : Fin r, ‖α i - d (Fin.castLE hr i) 0‖) / (θ - 1) :=
      div_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (by linarith)
    have hstep : ∀ k ≥ K₀, ‖genHypergeomCoeff α β (k + 1)‖ ≤ η * ‖genHypergeomCoeff α β k‖ := by
      intro k hk
      have hd1 : ∀ l : Fin (s + 1), 1 ≤ ‖d l k‖ := fun l ↦ by
        have := hB_le hk l; linarith
      have hnum : ∀ i : Fin r, ‖α i + (k : ℂ)‖ ≤ θ * ‖d (Fin.castLE hr i) k‖ := by
        intro i
        set l₀ := Fin.castLE hr i
        have hdecomp : α i + (k : ℂ) = d l₀ k + (α i - d l₀ 0) := by
          refine Fin.cases ?_ ?_ l₀
          · simp [d]; ring
          · intro j; simp [d]; ring
        have htri : ‖α i + (k : ℂ)‖ ≤ ‖d l₀ k‖ + ‖α i - d l₀ 0‖ := by
          rw [hdecomp]; exact norm_add_le _ _
        have hsum_le : ‖α i - d l₀ 0‖ ≤ ∑ i' : Fin r, ‖α i' - d (Fin.castLE hr i') 0‖ :=
          Finset.single_le_sum (f := fun i' : Fin r ↦ ‖α i' - d (Fin.castLE hr i') 0‖)
            (fun i' _ ↦ norm_nonneg _) (Finset.mem_univ i)
        have hnum_le : (∑ i' : Fin r, ‖α i' - d (Fin.castLE hr i') 0‖) / (θ - 1) ≤ ‖d l₀ k‖ := by
          have := hB_le hk l₀; linarith
        rw [div_le_iff₀ (by linarith)] at hnum_le
        linarith
      rw [hratio k, norm_mul, norm_div, norm_prod, norm_prod]
      have himg :
          ∏ l ∈ Finset.univ.image (Fin.castLE hr), ‖d l k‖ =
            ∏ i : Fin r, ‖d (Fin.castLE hr i) k‖ :=
        Finset.prod_image (fun a _ b _ h ↦ Fin.castLE_injective hr h)
      have hprod_split :
          ∏ l : Fin (s + 1), ‖d l k‖ =
            (∏ i : Fin r, ‖d (Fin.castLE hr i) k‖) *
              ∏ l ∈ Finset.univ.filter
                (fun l ↦ l ∉ Finset.univ.image (Fin.castLE hr)), ‖d l k‖ := by
        rw [← himg, ← Finset.prod_filter_mul_prod_filter_not Finset.univ
            (fun l ↦ l ∈ Finset.univ.image (Fin.castLE hr)) (fun l ↦ ‖d l k‖)]
        congr 1; refine Finset.prod_congr ?_ (fun _ _ ↦ rfl); ext l; simp
      have hrest_ge_one :
          1 ≤ ∏ l ∈ Finset.univ.filter (fun l ↦ l ∉ Finset.univ.image (Fin.castLE hr)), ‖d l k‖ :=
        Finset.one_le_prod₀ fun l _ ↦ hd1 l
      have hnum_prod :
          ∏ i : Fin r, ‖α i + (k : ℂ)‖ ≤ θ ^ r * ∏ i : Fin r, ‖d (Fin.castLE hr i) k‖ :=
        (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) (fun i _ ↦ hnum i)).trans_eq
          (by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin])
      have hden_pos : 0 < ∏ i : Fin r, ‖d (Fin.castLE hr i) k‖ :=
        Finset.prod_pos fun i _ ↦ by linarith [hd1 (Fin.castLE hr i)]
      have hdiv_le :
          (∏ i : Fin r, ‖α i + (k : ℂ)‖) / (∏ l : Fin (s + 1), ‖d l k‖) ≤ η := by
        rw [hprod_split]
        calc
          (∏ i : Fin r, ‖α i + (k : ℂ)‖) /
              ((∏ i : Fin r, ‖d (Fin.castLE hr i) k‖) *
                ∏ l ∈ Finset.univ.filter (fun l ↦ l ∉ Finset.univ.image (Fin.castLE hr)), ‖d l k‖)
            ≤ (θ ^ r * ∏ i : Fin r, ‖d (Fin.castLE hr i) k‖) /
                ((∏ i : Fin r, ‖d (Fin.castLE hr i) k‖) * 1) :=
                div_le_div₀ (by positivity) hnum_prod (mul_pos hden_pos zero_lt_one)
                  (mul_le_mul_of_nonneg_left hrest_ge_one hden_pos.le)
          _ = θ ^ r := by field_simp [hden_pos.ne']
          _ ≤ η := hθ_pow
      calc
        ‖genHypergeomCoeff α β k‖ *
            ((∏ i : Fin r, ‖α i + (k : ℂ)‖) / (∏ l : Fin (s + 1), ‖d l k‖))
          ≤ ‖genHypergeomCoeff α β k‖ * η := mul_le_mul_of_nonneg_left hdiv_le (norm_nonneg _)
        _ = η * ‖genHypergeomCoeff α β k‖ := mul_comm _ _
    have hgeom_tail : ∀ m : ℕ,
        ‖genHypergeomCoeff α β (K₀ + m)‖ * ρ ^ (K₀ + m) ≤
          (‖genHypergeomCoeff α β K₀‖ * ρ ^ K₀) * (η * ρ) ^ m := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
          rw [← Nat.add_assoc]
          calc
            ‖genHypergeomCoeff α β (K₀ + m + 1)‖ * ρ ^ (K₀ + m + 1)
              ≤ (η * ‖genHypergeomCoeff α β (K₀ + m)‖) * (ρ ^ (K₀ + m) * ρ) := by
                  rw [pow_succ]
                  exact mul_le_mul (hstep (K₀ + m) (by omega))
                    le_rfl (by positivity) (by positivity)
            _ = (η * ρ) * (‖genHypergeomCoeff α β (K₀ + m)‖ * ρ ^ (K₀ + m)) := by ring
            _ ≤ (η * ρ) * ((‖genHypergeomCoeff α β K₀‖ * ρ ^ K₀) * (η * ρ) ^ m) :=
                  mul_le_mul_of_nonneg_left ih (by positivity)
            _ = (‖genHypergeomCoeff α β K₀‖ * ρ ^ K₀) * (η * ρ) ^ (m + 1) := by
                  rw [pow_succ]; ring
    rw [← summable_nat_add_iff K₀]
    simp_rw [Nat.add_comm _ K₀]
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) hgeom_tail ?_
    exact (summable_geometric_of_lt_one (by positivity) hηρ_lt_one).mul_left _

private lemma preimage_piFinSuccAbove_zero_Ioo (p : ℕ) :
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (p + 1) ↦ ℝ) 0).symm ⁻¹'
        (Set.pi Set.univ (fun _ : Fin (p + 1) ↦ Set.Ioo (0 : ℝ) 1)) =
      (Set.Ioo (0 : ℝ) 1) ×ˢ (Set.pi Set.univ (fun _ : Fin p ↦ Set.Ioo (0 : ℝ) 1)) := by
  ext ⟨t, w⟩
  simp only [Set.mem_preimage, Set.mem_prod, Set.mem_pi, Set.mem_univ, forall_true_left,
    MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons]
  refine ⟨fun h ↦ ⟨by simpa using h 0, fun i ↦ by simpa using h i.succ⟩, fun ⟨ht, hw⟩ i ↦ ?_⟩
  refine Fin.cases ?_ (fun j ↦ by simpa using hw j) i
  simpa using ht

private lemma integrableOn_pi_beta_weight :
    ∀ {p : ℕ} (γ δ : Fin p → ℂ),
      (∀ i : Fin p, 0 < (γ i).re) →
      (∀ i : Fin p, (γ i).re < (δ i).re) →
      IntegrableOn
        (fun u : Fin p → ℝ ↦
          ∏ i : Fin p, (u i : ℂ) ^ (γ i - 1) * (1 - (u i : ℂ)) ^ (δ i - γ i - 1))
        (Set.pi Set.univ (fun _ : Fin p ↦ Set.Ioo (0 : ℝ) 1)) volume
  | 0, _, _, _, _ => by
      refine MeasureTheory.integrableOn_const (hs := ?_)
      rw [MeasureTheory.volume_pi, Measure.pi_of_empty]; simp
  | p + 1, γ, δ, hγ, hγδ => by
      let box0 : Set ℝ := Set.Ioo 0 1
      let boxTail : Set (Fin p → ℝ) := Set.pi Set.univ (fun _ : Fin p ↦ Set.Ioo (0 : ℝ) 1)
      let f0 : ℝ → ℂ := fun t ↦ (t : ℂ) ^ (γ 0 - 1) * (1 - (t : ℂ)) ^ (δ 0 - γ 0 - 1)
      let fTail : (Fin p → ℝ) → ℂ := fun w ↦
        ∏ i : Fin p, (w i : ℂ) ^ (γ i.succ - 1) * (1 - (w i : ℂ)) ^ (δ i.succ - γ i.succ - 1)
      have hprod : IntegrableOn (fun q : ℝ × (Fin p → ℝ) ↦ f0 q.1 * fTail q.2)
          (box0 ×ˢ boxTail) (volume.prod volume) := by
        rw [IntegrableOn, ← Measure.prod_restrict]
        exact ((Complex.betaIntegral_convergent (hγ 0) (sub_pos.mpr (hγδ 0))).1.mono_set
          Set.Ioo_subset_Ioc_self).mul_prod
          (integrableOn_pi_beta_weight (Fin.tail γ) (Fin.tail δ)
            (fun i ↦ hγ i.succ) (fun i ↦ hγδ i.succ))
      let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (p + 1) ↦ ℝ) 0).symm
      have hmp : MeasurePreserving e (volume.prod volume) volume :=
        (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (p + 1) ↦ ℝ) 0).symm
      rw [← hmp.integrableOn_comp_preimage e.measurableEmbedding,
        preimage_piFinSuccAbove_zero_Ioo p]
      refine hprod.congr_fun (fun ⟨t, w⟩ _ ↦ ?_) (measurableSet_Ioo.prod
        (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo))
      simp only [Function.comp_apply, e, MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons,
        Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, f0, fTail]

/-- Proposition (`\label{rep intg teta 2}`, Eq. 2.16): Multi-variable Euler Beta integral
representation of the hypergeometric transfer operator on ${}_rF_s((\alpha_r); (\beta_s); z)$. -/
theorem transferSeries_multi_hyp_integral {p r s : ℕ}
    (γ δ : Fin p → ℂ) (hγ : ∀ i : Fin p, 0 < (γ i).re)
    (hγδ : ∀ i : Fin p, (γ i).re < (δ i).re)
    (α : Fin r → ℂ) (β : Fin s → ℂ) (hr : r ≤ s + 1)
    (hβ : ∀ (j : Fin s) (k : ℕ), pochhammer (β j) k ≠ 0)
    {z : ℂ} (hz : ‖z‖ < 1) :
    ∑' k : ℕ, hypTransferSeq γ δ k * genHypergeomCoeff α β k * z ^ k =
      (∏ i : Fin p, (Complex.betaIntegral (γ i) (δ i - γ i))⁻¹) *
        ∫ u in Set.pi Set.univ (fun _ : Fin p ↦ Set.Ioo (0 : ℝ) 1),
          (∏ i : Fin p,
            (u i : ℂ) ^ (γ i - 1) * (1 - (u i : ℂ)) ^ (δ i - γ i - 1)) *
            genHypergeom α β (z * ∏ i : Fin p, (u i : ℂ)) := by
  induction p generalizing z with
  | zero =>
      simp only [hypTransferSeq, Finset.univ_eq_empty, Finset.prod_empty, div_self one_ne_zero,
        one_mul, genHypergeom, mul_one]
      have hpi : Set.pi Set.univ (fun _ : Fin 0 ↦ Set.Ioo (0 : ℝ) 1) = Set.univ := by ext u; simp
      rw [hpi, MeasureTheory.setIntegral_univ, MeasureTheory.volume_pi, Measure.pi_of_empty]
      simp [MeasureTheory.integral_unique]
  | succ p ih =>
      let ρ : ℝ := (‖z‖ + 1) / 2
      have hρ_pos : 0 < ρ := by dsimp [ρ]; linarith [norm_nonneg z]
      have hρ_lt : ρ < 1 := by dsimp [ρ]; linarith
      have hz_lt : ‖z‖ < ρ := by dsimp [ρ]; linarith
      let a : ℕ → ℂ := fun k ↦ hypTransferSeq (Fin.tail γ) (Fin.tail δ) k * genHypergeomCoeff α β k
      have ha_eq :
          a = genHypergeomCoeff (Fin.append (Fin.tail γ) α) (Fin.append (Fin.tail δ) β) := by
        ext k
        simp only [a, hypTransferSeq, genHypergeomCoeff, Fin.prod_univ_add, Fin.append_left,
          Fin.append_right]
        ring
      have hδ_tail_ne : ∀ (j : Fin (p + s)) (k : ℕ),
          pochhammer (Fin.append (Fin.tail δ) β j) k ≠ 0 := by
        intro j k
        refine Fin.addCases (fun i ↦ ?_) (fun j' ↦ by simp only [Fin.append_right]; exact hβ j' k) j
        simp only [Fin.append_left]
        refine pochhammer_ne_zero (fun m hm ↦ ?_) k
        have hre := congr_arg Complex.re hm; dsimp [Fin.tail] at hre
        have := (hγ i.succ).trans (hγδ i.succ); linarith
      have ha_sum : Summable fun k ↦ ‖a k‖ * ρ ^ k := by
        rw [ha_eq]
        exact summable_norm_genHypergeomCoeff_mul _ _ (by omega) hδ_tail_ne hρ_pos.le hρ_lt
      have h1var := transferSeries_hypergeom_integral (hγ 0) (hγδ 0) hρ_pos ha_sum hz_lt
      have hlhs :
          ∑' k : ℕ, hypTransferSeq γ δ k * genHypergeomCoeff α β k * z ^ k =
            ∑' k : ℕ, a k * (pochhammer (γ 0) k / pochhammer (δ 0) k) * z ^ k := by
        refine tsum_congr fun k ↦ ?_
        dsimp [a, hypTransferSeq, Fin.tail]
        rw [Fin.prod_univ_succ (f := fun i ↦ pochhammer (γ i) k),
          Fin.prod_univ_succ (f := fun i ↦ pochhammer (δ i) k)]
        ring
      rw [hlhs, h1var, intervalIntegral.integral_of_le zero_le_one,
        MeasureTheory.integral_Ioc_eq_integral_Ioo]
      let box0 : Set ℝ := Set.Ioo 0 1
      let boxTail : Set (Fin p → ℝ) := Set.pi Set.univ (fun _ : Fin p ↦ Set.Ioo (0 : ℝ) 1)
      let f0 : ℝ → ℂ := fun t ↦ (t : ℂ) ^ (γ 0 - 1) * (1 - (t : ℂ)) ^ (δ 0 - γ 0 - 1)
      let fTail : (Fin p → ℝ) → ℂ := fun w ↦
        ∏ i : Fin p, (w i : ℂ) ^ (γ i.succ - 1) * (1 - (w i : ℂ)) ^ (δ i.succ - γ i.succ - 1)
      let cTail : ℂ := ∏ i : Fin p, (Complex.betaIntegral (γ i.succ) (δ i.succ - γ i.succ))⁻¹
      have hcongr_t :
          ∫ t in box0, f0 t * (∑' k : ℕ, a k * (z * (t : ℂ)) ^ k) =
            cTail * ∫ t in box0, ∫ w in boxTail,
              (f0 t * fTail w) * genHypergeom α β (z * (t : ℂ) * ∏ i : Fin p, (w i : ℂ)) := by
        rw [← MeasureTheory.integral_const_mul]
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
        have hzt_norm : ‖z * (t : ℂ)‖ < 1 := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht.1]
          exact (mul_le_mul_of_nonneg_left ht.2.le (norm_nonneg z)).trans_lt
            ((mul_one _).trans_lt hz)
        have hih := ih (Fin.tail γ) (Fin.tail δ) (fun i ↦ hγ i.succ) (fun i ↦ hγδ i.succ) hzt_norm
        dsimp [a, Fin.tail, fTail, cTail, boxTail] at hih ⊢
        rw [hih]
        have hswap : f0 t * (cTail * ∫ w in boxTail,
            fTail w * genHypergeom α β (z * (t : ℂ) * ∏ i : Fin p, (w i : ℂ))) =
            cTail * (f0 t * ∫ w in boxTail,
              fTail w * genHypergeom α β (z * (t : ℂ) * ∏ i : Fin p, (w i : ℂ))) := by ring
        dsimp [fTail, cTail, boxTail] at hswap
        rw [hswap]; congr 1; rw [← MeasureTheory.integral_const_mul]
        exact MeasureTheory.setIntegral_congr_fun
          (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo) fun w _ ↦ by ring
      have hint_prod :
          IntegrableOn
            (fun q : ℝ × (Fin p → ℝ) ↦
              (f0 q.1 * fTail q.2) * genHypergeom α β (z * (q.1 : ℂ) * ∏ i : Fin p, (q.2 i : ℂ)))
            (box0 ×ˢ boxTail) (volume.prod volume) := by
        have hw_prod : IntegrableOn (fun q : ℝ × (Fin p → ℝ) ↦ f0 q.1 * fTail q.2)
            (box0 ×ˢ boxTail) (volume.prod volume) := by
          rw [IntegrableOn, ← Measure.prod_restrict]
          exact ((Complex.betaIntegral_convergent (hγ 0) (sub_pos.mpr (hγδ 0))).1.mono_set
            Set.Ioo_subset_Ioc_self).mul_prod
            (integrableOn_pi_beta_weight (Fin.tail γ) (Fin.tail δ)
              (fun i ↦ hγ i.succ) (fun i ↦ hγδ i.succ))
        let M : ℝ := ∑' k : ℕ, ‖genHypergeomCoeff α β k‖ * ρ ^ k
        have hM_sum : Summable fun k : ℕ ↦ ‖genHypergeomCoeff α β k‖ * ρ ^ k :=
          summable_norm_genHypergeomCoeff_mul α β hr hβ hρ_pos.le hρ_lt
        have hg_cont : ContinuousOn (fun w : ℂ ↦ genHypergeom α β w) (Metric.closedBall 0 ρ) := by
          refine continuousOn_tsum
            (fun k ↦ (continuous_const.mul (continuous_id.pow k)).continuousOn)
            hM_sum fun k w hw ↦ ?_
          simp only [Metric.mem_closedBall, dist_zero_right] at hw
          rw [norm_mul, norm_pow]; gcongr
        have hbox_meas : MeasurableSet (box0 ×ˢ boxTail) :=
          measurableSet_Ioo.prod (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo)
        have harg_maps : Set.MapsTo
            (fun q : ℝ × (Fin p → ℝ) ↦ z * (q.1 : ℂ) * ∏ i : Fin p, (q.2 i : ℂ))
            (box0 ×ˢ boxTail) (Metric.closedBall 0 ρ) := by
          rintro ⟨t, w⟩ ⟨ht, hw⟩
          simp only [box0, boxTail, Set.mem_Ioo, Set.mem_pi, Set.mem_univ,
            forall_true_left] at ht hw
          simp only [Metric.mem_closedBall, dist_zero_right, norm_mul, norm_prod,
            Complex.norm_real, Real.norm_eq_abs]
          have hprod_le : ∏ i : Fin p, |w i| ≤ 1 :=
            Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _)
              (fun i _ ↦ abs_le.mpr ⟨by linarith [(hw i).1], (hw i).2.le⟩)
          calc
            ‖z‖ * |t| * ∏ i : Fin p, |w i| ≤ ‖z‖ * 1 * 1 := by
              rw [abs_of_pos ht.1]; gcongr; exact ht.2.le
            _ = ‖z‖ := by ring
            _ ≤ ρ := hz_lt.le
        have hg_meas : AEStronglyMeasurable
            (fun q : ℝ × (Fin p → ℝ) ↦ genHypergeom α β (z * (q.1 : ℂ) * ∏ i : Fin p, (q.2 i : ℂ)))
            ((volume.prod volume).restrict (box0 ×ˢ boxTail)) :=
          (hg_cont.comp (by fun_prop : Continuous fun q : ℝ × (Fin p → ℝ) ↦
            z * (q.1 : ℂ) * ∏ i : Fin p, (q.2 i : ℂ)).continuousOn harg_maps).aestronglyMeasurable
            hbox_meas
        refine Integrable.mono' (hw_prod.norm.const_mul M)
          (hw_prod.aestronglyMeasurable.mul hg_meas) ?_
        filter_upwards [ae_restrict_mem hbox_meas] with q hq
        rw [norm_mul, mul_comm M]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        have hmem := harg_maps hq
        simp only [Metric.mem_closedBall, dist_zero_right] at hmem
        have hterm_le : ∀ k : ℕ,
            ‖genHypergeomCoeff α β k * (z * (q.1 : ℂ) * ∏ i : Fin p, (q.2 i : ℂ)) ^ k‖ ≤
              ‖genHypergeomCoeff α β k‖ * ρ ^ k := by
          intro k; rw [norm_mul, norm_pow]; gcongr
        exact (norm_tsum_le_tsum_norm (hM_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
          hterm_le)).trans (Summable.tsum_le_tsum hterm_le
            (hM_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le) hM_sum)
      rw [hcongr_t, ← MeasureTheory.setIntegral_prod _ hint_prod]
      let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (p + 1) ↦ ℝ) 0).symm
      have hmp : MeasurePreserving e (volume.prod volume) volume :=
        (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (p + 1) ↦ ℝ) 0).symm
      have hpre := preimage_piFinSuccAbove_zero_Ioo p
      have he_int :
          ∫ q in box0 ×ˢ boxTail,
              (f0 q.1 * fTail q.2) * genHypergeom α β (z * (q.1 : ℂ) * ∏ i : Fin p, (q.2 i : ℂ)) =
            ∫ u in Set.pi Set.univ (fun _ : Fin (p + 1) ↦ Set.Ioo (0 : ℝ) 1),
              (∏ i : Fin (p + 1),
                (u i : ℂ) ^ (γ i - 1) * (1 - (u i : ℂ)) ^ (δ i - γ i - 1)) *
                genHypergeom α β (z * ∏ i : Fin (p + 1), (u i : ℂ)) := by
        rw [← hpre, ← hmp.setIntegral_preimage_emb e.measurableEmbedding _
          (Set.pi Set.univ (fun _ : Fin (p + 1) ↦ Set.Ioo (0 : ℝ) 1))]
        refine MeasureTheory.setIntegral_congr_fun
          (hpre ▸ measurableSet_Ioo.prod (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo))
          fun ⟨t, w⟩ _ ↦ ?_
        simp only [e, MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons,
          Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, f0, fTail]
        rw [← mul_assoc z]
      change ((γ 0).betaIntegral (δ 0 - γ 0))⁻¹ *
          (cTail * ∫ q in box0 ×ˢ boxTail,
            (f0 q.1 * fTail q.2) * genHypergeom α β (z * (q.1 : ℂ) * ∏ i : Fin p, (q.2 i : ℂ))) = _
      rw [he_int, Fin.prod_univ_succ]
      dsimp [cTail]; ring

end HypergeometricTransform

/-! ### Section 2.3.3: Dunkl Operator on the Real Line and Intertwining Integral -/

section DunklOperator

/-- The Dunkl factorial $\gamma_\mu(n) = \gamma_\mu(2p+\epsilon) =
2^{2p+\epsilon} p! (\mu + 1/2)_{p+\epsilon}$ (Eq. 2.24, `\label{def gamma mu}`). -/
def dunklFact {K : Type*} [Field K] (μ : K) (n : ℕ) : K :=
  (2 : K) ^ n * ((n / 2)! : K) * pochhammer (μ + (2 : K)⁻¹) ((n + 1) / 2)

@[simp] theorem dunklFact_zero {K : Type*} [Field K] (μ : K) : dunklFact μ 0 = 1 := by
  simp [dunklFact]

theorem dunklFact_two_mul {K : Type*} [Field K] (μ : K) (p : ℕ) :
    dunklFact μ (2 * p) = (2 : K) ^ (2 * p) * (p ! : K) * pochhammer (μ + (2 : K)⁻¹) p := by
  unfold dunklFact
  rw [show (2 * p) / 2 = p by omega, show (2 * p + 1) / 2 = p by omega]

theorem dunklFact_two_mul_add_one {K : Type*} [Field K] (μ : K) (p : ℕ) :
    dunklFact μ (2 * p + 1) =
      (2 : K) ^ (2 * p + 1) * (p ! : K) * pochhammer (μ + (2 : K)⁻¹) (p + 1) := by
  unfold dunklFact
  rw [show (2 * p + 1) / 2 = p by omega, show (2 * p + 1 + 1) / 2 = p + 1 by omega]

/-- Recurrence $\gamma_\mu(n+1) = \gamma_{\mu,n+1} \gamma_\mu(n)$ connecting `dunklFact` to
`Polynomial.dunklGamma`. -/
theorem dunklFact_succ_eq_dunklGamma_mul {K : Type*} [Field K] [CharZero K] (μ : K) (n : ℕ) :
    dunklFact μ (n + 1) = Polynomial.dunklGamma μ (n + 1) * dunklFact μ n := by
  rcases Nat.even_or_odd n with ⟨p, rfl⟩ | ⟨p, rfl⟩
  · have h2p : p + p = 2 * p := by omega
    rw [h2p, dunklFact_two_mul_add_one, dunklFact_two_mul,
      Polynomial.dunklGamma_two_mul_add_one, pochhammer_succ_right, pow_succ]
    have h2 : (2 : K) ≠ 0 := two_ne_zero
    field_simp [h2]
    ring
  · have h2p : 2 * p + 1 + 1 = 2 * (p + 1) := by omega
    rw [h2p, dunklFact_two_mul, dunklFact_two_mul_add_one, Polynomial.dunklGamma_two_mul,
      Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ]
    ring

theorem dunklFact_zero_param {K : Type*} [Field K] [CharZero K] (n : ℕ) :
    dunklFact (0 : K) n = (n ! : K) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [dunklFact_succ_eq_dunklGamma_mul, Polynomial.dunklGamma_zero_param, ih,
        Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]

theorem dunklFact_ne_zero {K : Type*} [Field K] [CharZero K] {μ : K}
    (hμ : ∀ k : ℕ, μ + (2 : K)⁻¹ + (k : K) ≠ 0) (n : ℕ) :
    dunklFact μ n ≠ 0 :=
  mul_ne_zero (mul_ne_zero (pow_ne_zero _ two_ne_zero)
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))) (pochhammer_ne_zero hμ _)

/-- Eq. (2.23) (`\label{d_mu on monomial}`): action of the Dunkl operator $\mathcal{D}_\mu$
on monomials $x^{n+1}$. -/
theorem dunklOp_X_pow_succ {K : Type*} [Field K] [CharZero K] {μ : K}
    (hμ : ∀ k : ℕ, μ + (2 : K)⁻¹ + (k : K) ≠ 0) (n : ℕ) :
    Polynomial.dunklOp μ (Polynomial.X ^ (n + 1)) =
      Polynomial.C (dunklFact μ (n + 1) / dunklFact μ n) * Polynomial.X ^ n := by
  rw [dunklFact_succ_eq_dunklGamma_mul, mul_div_cancel_right₀ _ (dunklFact_ne_zero hμ n)]
  ext k
  rw [Polynomial.coeff_dunklOp_eq_dunklGamma, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    Polynomial.coeff_X_pow]
  by_cases hkn : k = n <;> simp [hkn]

/-- Identification of the Dunkl operator $\mathcal{D}_\mu$ with the lowering operator $D_b$
for $b_n = 1 / \gamma_\mu(n)$. -/
theorem loweringOp_dunklFact_eq_dunklOp {K : Type*} [Field K] [CharZero K] {μ : K}
    (hμ : ∀ k : ℕ, μ + (2 : K)⁻¹ + (k : K) ≠ 0) (p : K[X]) :
    loweringOp (fun n ↦ (dunklFact μ n)⁻¹) p = Polynomial.dunklOp μ p := by
  ext k
  rw [coeff_loweringOp, Polynomial.coeff_dunklOp_eq_dunklGamma, dunklFact_succ_eq_dunklGamma_mul]
  have hn : dunklFact μ k ≠ 0 := dunklFact_ne_zero hμ k
  have hγ : Polynomial.dunklGamma μ (k + 1) ≠ 0 := fun h0 ↦ by
    have h1 := dunklFact_ne_zero hμ (k + 1)
    rw [dunklFact_succ_eq_dunklGamma_mul, h0, zero_mul] at h1; exact h1 rfl
  field_simp [hn, hγ]

/-- The formal Dunkl exponential power series
$\exp_\mu(t) = \sum_{n=0}^\infty t^n / \gamma_\mu(n)$. -/
def dunklExpSeries {K : Type*} [Field K] (μ : K) : PowerSeries K :=
  PowerSeries.mk fun n ↦ (dunklFact μ n)⁻¹

@[simp] theorem coeff_dunklExpSeries {K : Type*} [Field K] (μ : K) (n : ℕ) :
    PowerSeries.coeff n (dunklExpSeries μ) = (dunklFact μ n)⁻¹ := by
  simp [dunklExpSeries]

/-- The analytic Dunkl exponential function $\exp_\mu(z) = \sum_{n=0}^\infty z^n / \gamma_\mu(n)$
(Eq. 2.29, `\label{exp mu}`). -/
def dunklExp (μ z : ℂ) : ℂ := ∑' n : ℕ, z ^ n / dunklFact μ n

/-- The transfer operator $\theta$ maps $\exp_{\mu_1}$ to $\exp_{\mu_2}$ (Eq. 2.29). -/
theorem transferSeries_dunklExp {K : Type*} [Field K] [CharZero K] {μ₁ μ₂ : K}
    (hμ₁ : ∀ k : ℕ, μ₁ + (2 : K)⁻¹ + (k : K) ≠ 0) :
    transferSeries (fun n ↦ (dunklFact μ₁ n)⁻¹) (fun n ↦ (dunklFact μ₂ n)⁻¹)
        (dunklExpSeries μ₁) = dunklExpSeries μ₂ := by
  ext n; rw [coeff_transferSeries, coeff_dunklExpSeries, coeff_dunklExpSeries]
  exact div_mul_cancel₀ _ (inv_ne_zero (dunklFact_ne_zero hμ₁ n))

theorem summable_norm_dunklExp_mul {μ : ℂ}
    (hμ : ∀ k : ℕ, μ + (2 : ℂ)⁻¹ + (k : ℂ) ≠ 0) (r : ℝ) :
    Summable fun n : ℕ ↦ ‖(dunklFact μ n)⁻¹‖ * |r| ^ n := by
  obtain ⟨K₀, hK₀⟩ := exists_nat_ge (2 * ‖μ‖ + 2 * |r| + 1)
  have hstep : ∀ n ≥ K₀,
      ‖(dunklFact μ (n + 1))⁻¹‖ * |r| ^ (n + 1) ≤
        (1 / 2 : ℝ) * (‖(dunklFact μ n)⁻¹‖ * |r| ^ n) := by
    intro n hn
    rw [dunklFact_succ_eq_dunklGamma_mul, mul_inv, norm_mul, pow_succ]
    have hn_cast : 2 * ‖μ‖ + 2 * |r| + 1 ≤ (n : ℝ) := hK₀.trans (Nat.cast_le.mpr hn)
    have hγ_lb : 2 * |r| ≤ ‖Polynomial.dunklGamma μ (n + 1)‖ := by
      rcases Nat.even_or_odd (n + 1) with ⟨m, hm⟩ | ⟨m, hm⟩
      · rw [hm, ← two_mul, Polynomial.dunklGamma_two_mul]
        have hm_eq : (2 * m : ℝ) = (n : ℝ) + 1 := by
          have : 2 * m = n + 1 := by omega
          exact_mod_cast this
        simp only [norm_mul, Complex.norm_ofNat, Complex.norm_natCast]
        have : 0 ≤ ‖μ‖ := norm_nonneg μ; linarith
      · rw [hm, Polynomial.dunklGamma_two_mul_add_one]
        have htri : ‖((n : ℂ) + 1)‖ ≤ ‖((2 * (m : ℂ) + 1) + 2 * μ)‖ + ‖2 * μ‖ := by
          have : (2 * (m : ℂ) + 1) = (n : ℂ) + 1 := by exact_mod_cast hm.symm
          rw [this]
          simpa [sub_eq_add_neg, add_comm] using norm_sub_le ((n : ℂ) + 1 + 2 * μ) (2 * μ)
        have hn1 : ‖((n : ℂ) + 1)‖ = (n : ℝ) + 1 := by
          rw [← Nat.cast_succ, Complex.norm_natCast, Nat.cast_succ]
        rw [hn1, norm_mul, Complex.norm_ofNat] at htri; linarith
    have hγ_ne : Polynomial.dunklGamma μ (n + 1) ≠ 0 := by
      intro h0
      have h1 := dunklFact_ne_zero hμ (n + 1)
      rw [dunklFact_succ_eq_dunklGamma_mul, h0, zero_mul] at h1; exact h1 rfl
    have hinv_le : ‖(Polynomial.dunklGamma μ (n + 1))⁻¹‖ * |r| ≤ 1 / 2 := by
      rw [norm_inv]
      rcases eq_or_lt_of_le (abs_nonneg r) with hr0 | hr_pos
      · simp [← hr0]
      · have hpos : 0 < ‖Polynomial.dunklGamma μ (n + 1)‖ := norm_pos_iff.mpr hγ_ne
        rw [inv_mul_eq_div, div_le_div_iff₀ hpos two_pos]; linarith
    calc
      ‖(Polynomial.dunklGamma μ (n + 1))⁻¹‖ * ‖(dunklFact μ n)⁻¹‖ * (|r| ^ n * |r|)
        = (‖(Polynomial.dunklGamma μ (n + 1))⁻¹‖ * |r|) * (‖(dunklFact μ n)⁻¹‖ * |r| ^ n) := by ring
      _ ≤ (1 / 2 : ℝ) * (‖(dunklFact μ n)⁻¹‖ * |r| ^ n) := by gcongr
  have hgeom : ∀ m : ℕ,
      ‖(dunklFact μ (K₀ + m))⁻¹‖ * |r| ^ (K₀ + m) ≤
        (‖(dunklFact μ K₀)⁻¹‖ * |r| ^ K₀) * (1 / 2 : ℝ) ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
        rw [← Nat.add_assoc]
        calc
          ‖(dunklFact μ (K₀ + m + 1))⁻¹‖ * |r| ^ (K₀ + m + 1)
            ≤ (1 / 2 : ℝ) * (‖(dunklFact μ (K₀ + m))⁻¹‖ * |r| ^ (K₀ + m)) :=
                hstep (K₀ + m) (by omega)
          _ ≤ (1 / 2 : ℝ) * ((‖(dunklFact μ K₀)⁻¹‖ * |r| ^ K₀) * (1 / 2 : ℝ) ^ m) := by gcongr
          _ = (‖(dunklFact μ K₀)⁻¹‖ * |r| ^ K₀) * (1 / 2 : ℝ) ^ (m + 1) := by rw [pow_succ]; ring
  rw [← summable_nat_add_iff K₀]
  simp_rw [Nat.add_comm _ K₀]
  exact Summable.of_nonneg_of_le (fun _ ↦ by positivity) hgeom
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _)

private lemma intervalIntegral_complex_comp_sq_mul {f : ℝ → ℂ}
    (hf : IntervalIntegrable f volume 0 1)
    (hf_sq : IntervalIntegrable (fun t : ℝ ↦ f (t ^ 2) * (2 * (t : ℂ))) volume 0 1) :
    ∫ t in (0 : ℝ)..1, f (t ^ 2) * (2 * (t : ℂ)) = ∫ u in (0 : ℝ)..1, f u := by
  have h0 : (0 : ℝ) ^ 2 = 0 := by norm_num
  have h1' : (1 : ℝ) ^ 2 = 1 := by norm_num
  apply Complex.ext
  · have h1 := ContinuousLinearMap.intervalIntegral_comp_comm (μ := volume) Complex.reCLM hf_sq
    have h2 := ContinuousLinearMap.intervalIntegral_comp_comm (μ := volume) Complex.reCLM hf
    dsimp [Complex.reCLM] at h1 h2; rw [← h1, ← h2]
    have hre : (fun t : ℝ ↦ (f (t ^ 2) * (2 * (t : ℂ))).re) =
        fun t : ℝ ↦ (f (t ^ 2)).re * (2 * t) := by ext t; simp [mul_comm]
    rw [hre]
    have hsq := TauCeti.intervalIntegral.integral_comp_sq_mul (le_refl 0) zero_le_one
      (fun u ↦ (f u).re)
    rwa [h0, h1'] at hsq
  · have h1 := ContinuousLinearMap.intervalIntegral_comp_comm (μ := volume) Complex.imCLM hf_sq
    have h2 := ContinuousLinearMap.intervalIntegral_comp_comm (μ := volume) Complex.imCLM hf
    dsimp [Complex.imCLM] at h1 h2; rw [← h1, ← h2]
    have him : (fun t : ℝ ↦ (f (t ^ 2) * (2 * (t : ℂ))).im) =
        fun t : ℝ ↦ (f (t ^ 2)).im * (2 * t) := by ext t; simp [mul_comm]
    rw [him]
    have hsq := TauCeti.intervalIntegral.integral_comp_sq_mul (le_refl 0) zero_le_one
      (fun u ↦ (f u).im)
    rwa [h0, h1'] at hsq

private lemma intervalIntegrable_Ioc_of_le {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℂ}
    (hf : IntegrableOn f (Set.Ioc a b) volume) :
    IntervalIntegrable f volume a b :=
  ⟨hf, by rw [Set.Ioc_eq_empty (not_lt.mpr hab)]; exact integrableOn_empty⟩

private lemma integrableOn_dunkl_weight_01 {μ₁ : ℝ} (hμ₁ : -1 / 2 < μ₁)
    {β : ℂ} (hβ : 0 < β.re) (γ : ℂ) (n : ℕ) :
    IntegrableOn
      (fun t : ℝ ↦
        (t : ℂ) ^ n * ((|t| : ℝ) : ℂ) ^ (2 * (μ₁ : ℂ)) *
          (1 - (t : ℂ)) ^ (β - 1) * (1 + (t : ℂ)) ^ γ)
      (Set.Ioo (0 : ℝ) 1) volume := by
  have hbeta := (Complex.betaIntegral_convergent (u := 2 * (μ₁ : ℂ) + 1) (v := β)
    (by simp; linarith) hβ).1
  have hcont : ContinuousOn
      (fun t : ℝ ↦ (t : ℂ) ^ n * (1 + (t : ℂ)) ^ γ) (Set.Icc 0 1) := by
    refine (continuous_ofReal.pow n).continuousOn.mul
      (ContinuousOn.cpow_const (continuousOn_const.add continuous_ofReal.continuousOn)
        fun t ht ↦ ?_)
    rw [← Complex.ofReal_one, ← Complex.ofReal_add]
    exact Complex.ofReal_mem_slitPlane.mpr (by linarith [ht.1])
  refine ((MeasureTheory.IntegrableOn.mul_continuousOn_of_subset hbeta hcont
    measurableSet_Ioc isCompact_Icc Set.Ioc_subset_Icc_self).mono_set
    Set.Ioo_subset_Ioc_self).congr_fun (fun t ht ↦ ?_) measurableSet_Ioo
  have hsub1 : (2 * (μ₁ : ℂ) + 1) - 1 = 2 * (μ₁ : ℂ) := by ring
  simp only [abs_of_pos ht.1, hsub1]; ring

private lemma dunkl_monomial_beta_integral {μ₁ μ₂ : ℝ} (hμ₁ : -1 / 2 < μ₁) (hμ₁₂ : μ₁ < μ₂)
    (n : ℕ) :
    ∫ t in (-1 : ℝ)..1,
      (t : ℂ) ^ n * ((|t| : ℝ) : ℂ) ^ (2 * (μ₁ : ℂ)) *
        (1 - (t : ℂ)) ^ ((μ₂ : ℂ) - (μ₁ : ℂ) - 1) *
        (1 + (t : ℂ)) ^ ((μ₂ : ℂ) - (μ₁ : ℂ)) =
      Complex.betaIntegral ((μ₁ : ℂ) + 1 / 2) ((μ₂ : ℂ) - (μ₁ : ℂ)) *
        (dunklFact (μ₁ : ℂ) n / dunklFact (μ₂ : ℂ) n) := by
  let α : ℂ := (μ₂ : ℂ) - (μ₁ : ℂ)
  let g : ℝ → ℂ := fun t ↦
    (t : ℂ) ^ n * ((|t| : ℝ) : ℂ) ^ (2 * (μ₁ : ℂ)) * (1 - (t : ℂ)) ^ (α - 1) * (1 + (t : ℂ)) ^ α
  have hpos1 : 0 < ((μ₁ : ℂ) + 1 / 2).re := by simp; linarith
  have hpos2 : 0 < α.re := by simp [α]; linarith
  have hpos3 : 0 < (α + 1).re := by simp [α]; linarith
  have hg_Ioo_01 : IntegrableOn g (Set.Ioo (0 : ℝ) 1) volume :=
    integrableOn_dunkl_weight_01 hμ₁ hpos2 α n
  have hg_neg_Ioo_01 : IntegrableOn (fun t : ℝ ↦ g (-t)) (Set.Ioo (0 : ℝ) 1) volume := by
    have hmul : IntegrableOn
        (fun t : ℝ ↦
          (-1 : ℂ) ^ n * ((t : ℂ) ^ n * ((|t| : ℝ) : ℂ) ^ (2 * (μ₁ : ℂ)) *
            (1 - (t : ℂ)) ^ ((α + 1) - 1) * (1 + (t : ℂ)) ^ (α - 1)))
        (Set.Ioo (0 : ℝ) 1) volume :=
      (integrableOn_dunkl_weight_01 hμ₁ hpos3 (α - 1) n).const_mul ((-1 : ℂ) ^ n)
    refine hmul.congr_fun (fun t ht ↦ ?_) measurableSet_Ioo
    have hsub2 : (α + 1) - 1 = α := by ring
    simp only [g, Complex.ofReal_neg, abs_neg, abs_of_pos ht.1, sub_neg_eq_add,
      ← sub_eq_add_neg, hsub2, neg_pow (t : ℂ) n]; ring
  have hg_int_01 : IntervalIntegrable g volume 0 1 :=
    intervalIntegrable_Ioc_of_le zero_le_one (hg_Ioo_01.congr_set_ae Ioo_ae_eq_Ioc.symm)
  have hg_neg_01 : IntervalIntegrable (fun t : ℝ ↦ g (-t)) volume 0 1 :=
    intervalIntegrable_Ioc_of_le zero_le_one (hg_neg_Ioo_01.congr_set_ae Ioo_ae_eq_Ioc.symm)
  have hg_int_neg : IntervalIntegrable g volume (-1) 0 := by
    have hcomp := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding (s := Set.Ioo 0 1) |>.mpr hg_neg_Ioo_01
    have hpre : Neg.neg ⁻¹' Set.Ioo (0 : ℝ) 1 = Set.Ioo (-1 : ℝ) 0 := by ext t; simp
    rw [hpre] at hcomp
    have hcomp' : IntegrableOn g (Set.Ioo (-1 : ℝ) 0) volume :=
      hcomp.congr_fun (fun _ _ ↦ by simp) measurableSet_Ioo
    exact intervalIntegrable_Ioc_of_le (by norm_num) (hcomp'.congr_set_ae Ioo_ae_eq_Ioc.symm)
  have hcomp_neg : ∫ x in (-1 : ℝ)..0, g x = ∫ t in (0 : ℝ)..1, g (-t) := by
    have h := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := 1) (f := g)
    simp only [neg_zero] at h; exact h.symm
  have hsplit : ∫ t in (-1 : ℝ)..1, g t = ∫ t in (0 : ℝ)..1, (g (-t) + g t) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hg_int_neg hg_int_01, hcomp_neg,
      intervalIntegral.integral_add hg_neg_01 hg_int_01]
  let m : ℕ := (n + 1) / 2
  let f_sq : ℝ → ℂ := fun u ↦ (u : ℂ) ^ ((μ₁ : ℂ) + 1 / 2 + (m : ℂ) - 1) * (1 - (u : ℂ)) ^ (α - 1)
  have hptwise : ∀ t ∈ Set.Ioo (0 : ℝ) 1, g (-t) + g t = f_sq (t ^ 2) * (2 * (t : ℂ)) := by
    intro t ht; dsimp [f_sq]
    have ht0 : 0 < t := ht.1
    have h1mt_pos : 0 < 1 - t := sub_pos.mpr ht.2
    have h1pt_pos : 0 < 1 + t := by linarith
    have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0.ne'
    have h1mt_ne : (1 - (t : ℂ)) ≠ 0 := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub]; exact Complex.ofReal_ne_zero.mpr h1mt_pos.ne'
    have h1pt_ne : (1 + (t : ℂ)) ≠ 0 := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_add]; exact Complex.ofReal_ne_zero.mpr h1pt_pos.ne'
    have h1mt_cpow : (1 - (t : ℂ)) ^ α = (1 - (t : ℂ)) ^ (α - 1) * (1 - (t : ℂ)) := by
      conv_lhs => rw [show α = (α - 1) + 1 by ring, Complex.cpow_add _ _ h1mt_ne, Complex.cpow_one]
    have h1pt_cpow : (1 + (t : ℂ)) ^ α = (1 + (t : ℂ)) ^ (α - 1) * (1 + (t : ℂ)) := by
      conv_lhs => rw [show α = (α - 1) + 1 by ring, Complex.cpow_add _ _ h1pt_ne, Complex.cpow_one]
    have hprod_cpow :
        (1 - (t : ℂ)) ^ (α - 1) * (1 + (t : ℂ)) ^ (α - 1) =
          (1 - ((t ^ 2 : ℝ) : ℂ)) ^ (α - 1) := by
      have h1 : (1 : ℂ) - (t : ℂ) = ((1 - t : ℝ) : ℂ) := by push_cast; rfl
      have h2 : (1 : ℂ) + (t : ℂ) = ((1 + t : ℝ) : ℂ) := by push_cast; rfl
      have h3 : (1 : ℂ) - ((t ^ 2 : ℝ) : ℂ) = ((1 - t ^ 2 : ℝ) : ℂ) := by push_cast; rfl
      rw [h1, h2, h3, ← Complex.mul_cpow_ofReal_nonneg h1mt_pos.le h1pt_pos.le (α - 1),
        ← Complex.ofReal_mul]
      congr 2; ring
    have hsum_gt :
        g (-t) + g t =
          (t : ℂ) ^ n * (t : ℂ) ^ (2 * (μ₁ : ℂ)) * (1 - ((t ^ 2 : ℝ) : ℂ)) ^ (α - 1) *
            ((1 + (-1 : ℂ) ^ n) + (1 - (-1 : ℂ) ^ n) * (t : ℂ)) := by
      simp only [g, Complex.ofReal_neg, abs_neg, abs_of_pos ht0, sub_neg_eq_add,
        ← sub_eq_add_neg, neg_pow (t : ℂ) n, h1mt_cpow, h1pt_cpow, ← hprod_cpow]; ring
    rw [hsum_gt]
    have htsq_ne : ((t ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sq_pos_of_pos ht0).ne'
    have htsq_cpow :
        ((t ^ 2 : ℝ) : ℂ) ^ ((μ₁ : ℂ) + 1 / 2 + (m : ℂ) - 1) =
          (t : ℂ) ^ (2 * ((μ₁ : ℂ) + 1 / 2 + (m : ℂ) - 1)) := by
      rw [Complex.cpow_def_of_ne_zero htsq_ne, Complex.cpow_def_of_ne_zero ht_ne,
        ← Complex.ofReal_log ht0.le, ← Complex.ofReal_log (sq_nonneg t), Real.log_pow]
      push_cast; ring_nf
    rw [htsq_cpow]
    rcases Nat.even_or_odd n with ⟨p, rfl⟩ | ⟨p, rfl⟩
    · have hm_eq : m = p := by dsimp [m]; omega
      have hneg1 : (-1 : ℂ) ^ (p + p) = 1 := by rw [← two_mul, pow_mul, neg_one_sq, one_pow]
      have hpow_cpow : (t : ℂ) ^ (p + p) = (t : ℂ) ^ ((2 * (p : ℂ)) : ℂ) := by
        rw [← Complex.cpow_natCast (t : ℂ) (p + p)]; congr 1; push_cast; ring
      rw [hm_eq, hneg1, hpow_cpow]
      calc
        (t : ℂ) ^ (2 * (p : ℂ)) * (t : ℂ) ^ (2 * (μ₁ : ℂ)) *
            (1 - ((t ^ 2 : ℝ) : ℂ)) ^ (α - 1) * ((1 + 1) + (1 - 1) * (t : ℂ))
          = ((t : ℂ) ^ (2 * (p : ℂ)) * (t : ℂ) ^ (2 * (μ₁ : ℂ))) *
              (1 - ((t ^ 2 : ℝ) : ℂ)) ^ (α - 1) * 2 := by ring
        _ = (t : ℂ) ^ (2 * (p : ℂ) + 2 * (μ₁ : ℂ)) *
              (1 - ((t ^ 2 : ℝ) : ℂ)) ^ (α - 1) * 2 := by rw [← Complex.cpow_add _ _ ht_ne]
        _ = (t : ℂ) ^ (2 * ((μ₁ : ℂ) + 1 / 2 + (p : ℂ) - 1)) *
              (1 - ((t ^ 2 : ℝ) : ℂ)) ^ (α - 1) * (2 * (t : ℂ)) := by
            have hexp : 2 * (p : ℂ) + 2 * (μ₁ : ℂ) =
                2 * ((μ₁ : ℂ) + 1 / 2 + (p : ℂ) - 1) + 1 := by ring
            rw [hexp, Complex.cpow_add _ _ ht_ne, Complex.cpow_one]; ring
    · have hm_eq : m = p + 1 := by dsimp [m]; omega
      have hneg1 : (-1 : ℂ) ^ (2 * p + 1) = -1 := by
        rw [pow_add, pow_mul, neg_one_sq, one_pow, pow_one, one_mul]
      have hpow_cpow : (t : ℂ) ^ (2 * p + 1) = (t : ℂ) ^ ((2 * (p : ℂ) + 1) : ℂ) := by
        rw [← Complex.cpow_natCast (t : ℂ) (2 * p + 1)]; congr 1; push_cast; ring
      rw [hm_eq, hneg1, hpow_cpow]
      calc
        (t : ℂ) ^ (2 * (p : ℂ) + 1) * (t : ℂ) ^ (2 * (μ₁ : ℂ)) *
            (1 - ((t ^ 2 : ℝ) : ℂ)) ^ (α - 1) * ((1 + (-1)) + (1 - (-1)) * (t : ℂ))
          = ((t : ℂ) ^ (2 * (p : ℂ) + 1) * (t : ℂ) ^ (2 * (μ₁ : ℂ))) *
              (1 - ((t ^ 2 : ℝ) : ℂ)) ^ (α - 1) * (2 * (t : ℂ)) := by ring
        _ = (t : ℂ) ^ (2 * ((μ₁ : ℂ) + 1 / 2 + ((p + 1 : ℕ) : ℂ) - 1)) *
              (1 - ((t ^ 2 : ℝ) : ℂ)) ^ (α - 1) * (2 * (t : ℂ)) := by
            rw [← Complex.cpow_add _ _ ht_ne]; congr 3; push_cast; ring
  have hfold :
      ∫ t in (0 : ℝ)..1, (g (-t) + g t) =
        ∫ t in (0 : ℝ)..1, f_sq (t ^ 2) * (2 * (t : ℂ)) := by
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
      MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioo hptwise
  have hre1 : 0 < ((μ₁ : ℂ) + 1 / 2 + (m : ℂ)).re := by simp; linarith
  have hfsq_int : IntervalIntegrable f_sq volume 0 1 := Complex.betaIntegral_convergent hre1 hpos2
  have hfsq2_int : IntervalIntegrable (fun t : ℝ ↦ f_sq (t ^ 2) * (2 * (t : ℂ))) volume 0 1 := by
    refine (hg_neg_01.add hg_int_01).congr_ae ?_
    change ∀ᵐ t ∂volume.restrict (Set.uIoc 0 1), g (-t) + g t = f_sq (t ^ 2) * (2 * (t : ℂ))
    rw [MeasureTheory.ae_restrict_iff' measurableSet_uIoc, Set.uIoc_of_le zero_le_one]
    have hae : ∀ᵐ t ∂volume, t ∈ Set.Ioo (0 : ℝ) 1 ↔ t ∈ Set.Ioc (0 : ℝ) 1 :=
      Filter.EventuallyEqSet.mem_iff Ioo_ae_eq_Ioc
    filter_upwards [hae] with t ht hmem
    exact hptwise t (ht.mpr hmem)
  have hbeta_eq :
      ∫ u in (0 : ℝ)..1, f_sq u =
        Complex.betaIntegral ((μ₁ : ℂ) + 1 / 2) α *
          (dunklFact (μ₁ : ℂ) n / dunklFact (μ₂ : ℂ) n) := by
    dsimp [f_sq]
    have hsc := Complex.betaIntegral_scaled ((μ₁ : ℂ) + 1 / 2 + (m : ℂ)) α zero_lt_one
    simp only [Complex.ofReal_one, Complex.one_cpow, one_mul] at hsc; rw [hsc]
    have hre2 : 0 < ((μ₂ : ℂ) + 1 / 2).re := by simp; linarith
    have hre3 : 0 < ((μ₂ : ℂ) + 1 / 2 + (m : ℂ)).re := by simp; linarith
    have hsum1 : ((μ₁ : ℂ) + 1 / 2 + (m : ℂ)) + α = (μ₂ : ℂ) + 1 / 2 + (m : ℂ) := by dsimp [α]; ring
    have hsum2 : ((μ₁ : ℂ) + 1 / 2) + α = (μ₂ : ℂ) + 1 / 2 := by dsimp [α]; ring
    rw [Complex.betaIntegral_eq_Gamma_mul_div _ _ hre1 hpos2,
      Complex.betaIntegral_eq_Gamma_mul_div _ _ hpos1 hpos2, hsum1, hsum2]
    have hG1 : Complex.Gamma ((μ₁ : ℂ) + 1 / 2) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hpos1
    have hG2 : Complex.Gamma ((μ₂ : ℂ) + 1 / 2) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hre2
    have hGa : Complex.Gamma α ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hpos2
    have hG3 : Complex.Gamma ((μ₂ : ℂ) + 1 / 2 + (m : ℂ)) ≠ 0 :=
      Complex.Gamma_ne_zero_of_re_pos hre3
    have hp1 : Complex.Gamma ((μ₁ : ℂ) + 1 / 2 + (m : ℂ)) / Complex.Gamma ((μ₁ : ℂ) + 1 / 2) =
        pochhammer ((μ₁ : ℂ) + (2 : ℂ)⁻¹) m := by
      simpa [one_div] using gamma_add_nat_div_gamma_of_re_pos hpos1 m
    have hp2 : Complex.Gamma ((μ₂ : ℂ) + 1 / 2 + (m : ℂ)) / Complex.Gamma ((μ₂ : ℂ) + 1 / 2) =
        pochhammer ((μ₂ : ℂ) + (2 : ℂ)⁻¹) m := by
      simpa [one_div] using gamma_add_nat_div_gamma_of_re_pos hre2 m
    have hp2_ne : pochhammer ((μ₂ : ℂ) + (2 : ℂ)⁻¹) m ≠ 0 := by
      rw [← hp2]; exact div_ne_zero hG3 hG2
    have hdunkl_ratio :
        dunklFact (μ₁ : ℂ) n / dunklFact (μ₂ : ℂ) n =
          pochhammer ((μ₁ : ℂ) + (2 : ℂ)⁻¹) m / pochhammer ((μ₂ : ℂ) + (2 : ℂ)⁻¹) m := by
      unfold dunklFact
      have h2n : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero _ two_ne_zero
      have hfac : ((n / 2)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      dsimp [m]; field_simp [h2n, hfac, hp2_ne]
    rw [hdunkl_ratio, ← hp1, ← hp2]
    have h1 : Complex.Gamma ((μ₁ : ℂ) + 1 / 2 + (m : ℂ)) =
        (Complex.Gamma ((μ₁ : ℂ) + 1 / 2 + (m : ℂ)) / Complex.Gamma ((μ₁ : ℂ) + 1 / 2)) *
          Complex.Gamma ((μ₁ : ℂ) + 1 / 2) := (div_mul_cancel₀ _ hG1).symm
    have h2 : Complex.Gamma ((μ₂ : ℂ) + 1 / 2 + (m : ℂ)) =
        (Complex.Gamma ((μ₂ : ℂ) + 1 / 2 + (m : ℂ)) / Complex.Gamma ((μ₂ : ℂ) + 1 / 2)) *
          Complex.Gamma ((μ₂ : ℂ) + 1 / 2) := (div_mul_cancel₀ _ hG2).symm
    conv_lhs => rw [h1, h2]
    set p1 := Complex.Gamma ((μ₁ : ℂ) + 1 / 2 + (m : ℂ)) / Complex.Gamma ((μ₁ : ℂ) + 1 / 2)
    set p2 := Complex.Gamma ((μ₂ : ℂ) + 1 / 2 + (m : ℂ)) / Complex.Gamma ((μ₂ : ℂ) + 1 / 2)
    have hp2_ne' : p2 ≠ 0 := div_ne_zero hG3 hG2
    field_simp [hG1, hG2, hGa, hp2_ne']
  rw [hsplit, hfold, intervalIntegral_complex_comp_sq_mul hfsq_int hfsq2_int, hbeta_eq]

/-- Proposition (`\label{rrr1}`, Eq. 2.26): Integral representation of the Dunkl transfer
operator $\theta(f)(z) = \sum_{n=0}^\infty a_n \frac{\gamma_{\mu_1}(n)}{\gamma_{\mu_2}(n)} z^n$
for $-1/2 < \mu_1 < \mu_2$. -/
theorem transferSeries_dunkl_integral {μ₁ μ₂ : ℝ} (hμ₁ : -1 / 2 < μ₁) (hμ₁₂ : μ₁ < μ₂)
    {a : ℕ → ℂ} {r : ℝ} (_hr : 0 < r) (ha : Summable fun n ↦ ‖a n‖ * r ^ n)
    {z : ℂ} (hz : ‖z‖ < r) :
    ∑' n : ℕ, a n * (dunklFact (μ₁ : ℂ) n / dunklFact (μ₂ : ℂ) n) * z ^ n =
      (Complex.betaIntegral ((μ₁ : ℂ) + 1 / 2) ((μ₂ : ℂ) - (μ₁ : ℂ)))⁻¹ *
        ∫ t in (-1 : ℝ)..1,
          (∑' n : ℕ, a n * (z * (t : ℂ)) ^ n) *
            ((|t| : ℝ) : ℂ) ^ (2 * (μ₁ : ℂ)) *
            (1 - (t : ℂ)) ^ ((μ₂ : ℂ) - (μ₁ : ℂ) - 1) *
            (1 + (t : ℂ)) ^ ((μ₂ : ℂ) - (μ₁ : ℂ)) := by
  let α : ℂ := (μ₂ : ℂ) - (μ₁ : ℂ)
  have hpos1 : 0 < ((μ₁ : ℂ) + 1 / 2).re := by simp; linarith
  have hpos2 : 0 < α.re := by simp [α]; linarith
  have hpos3 : 0 < (α + 1).re := by simp [α]; linarith
  let w : ℝ → ℂ := fun t ↦
    ((|t| : ℝ) : ℂ) ^ (2 * (μ₁ : ℂ)) * (1 - (t : ℂ)) ^ (α - 1) * (1 + (t : ℂ)) ^ α
  have hw_int_01 : IntegrableOn w (Set.Ioo (0 : ℝ) 1) volume :=
    (integrableOn_dunkl_weight_01 hμ₁ hpos2 α 0).congr_fun (fun t _ ↦ by simp [w]) measurableSet_Ioo
  have hw_int_neg : IntegrableOn w (Set.Ioo (-1 : ℝ) 0) volume := by
    have h01 : IntegrableOn (fun t : ℝ ↦ w (-t)) (Set.Ioo 0 1) volume := by
      refine (integrableOn_dunkl_weight_01 hμ₁ hpos3 (α - 1) 0).congr_fun
        (fun t _ ↦ ?_) measurableSet_Ioo
      have hsub2 : (α + 1) - 1 = α := by ring
      simp only [w, Complex.ofReal_neg, abs_neg, sub_neg_eq_add, ← sub_eq_add_neg,
        hsub2, pow_zero, one_mul]; ring
    have hcomp := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding (s := Set.Ioo 0 1) |>.mpr h01
    have hpre : Neg.neg ⁻¹' Set.Ioo (0 : ℝ) 1 = Set.Ioo (-1 : ℝ) 0 := by ext t; simp
    rw [hpre] at hcomp; exact hcomp.congr_fun (fun _ _ ↦ by simp) measurableSet_Ioo
  have hw_int : IntegrableOn w (Set.Ioo (-1 : ℝ) 1) volume := by
    have hunion : Set.Ioo (-1 : ℝ) 1 = (Set.Ioo (-1 : ℝ) 0 ∪ Set.Ioo 0 1) ∪ {0} := by
      ext t; simp only [Set.mem_Ioo, Set.mem_union, Set.mem_singleton_iff]
      refine ⟨fun h ↦ ?_, ?_⟩
      · rcases lt_trichotomy t 0 with hlt | rfl | hgt
        · exact Or.inl (Or.inl ⟨h.1, hlt⟩)
        · exact Or.inr rfl
        · exact Or.inl (Or.inr ⟨hgt, h.2⟩)
      · rintro ((⟨h1, h2⟩ | ⟨h1, h2⟩) | rfl) <;> constructor <;> linarith
    rw [hunion]
    exact (hw_int_neg.union hw_int_01).union (integrableOn_singleton (hx := by simp))
  have hmain := integral_tsum_power_weight measurableSet_Ioo
    (fun _ ht ↦ abs_le.mpr ⟨ht.1.le, ht.2.le⟩) hw_int (betaIntegral_ne_zero_of_re_pos hpos1 hpos2)
    (fun n ↦ by
      rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
      have hm := dunkl_monomial_beta_integral hμ₁ hμ₁₂ n
      dsimp [w, α] at hm ⊢; simp_rw [← mul_assoc]; exact hm)
    ha hz
  rw [hmain, intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    MeasureTheory.integral_Ioc_eq_integral_Ioo]
  dsimp [w, α]; simp_rw [← mul_assoc]

/-- Unnumbered display (`\label{integ exp}`): Integral representation of $\exp_{\mu_2}(z)$
in terms of $\exp_{\mu_1}(z t)$ for $-1/2 < \mu_1 < \mu_2$. -/
theorem dunklExp_integral_rep {μ₁ μ₂ : ℝ} (hμ₁ : -1 / 2 < μ₁) (hμ₁₂ : μ₁ < μ₂) (z : ℂ) :
    dunklExp (μ₂ : ℂ) z =
      (Complex.betaIntegral ((μ₁ : ℂ) + 1 / 2) ((μ₂ : ℂ) - (μ₁ : ℂ)))⁻¹ *
        ∫ t in (-1 : ℝ)..1,
          dunklExp (μ₁ : ℂ) (z * (t : ℂ)) *
            ((|t| : ℝ) : ℂ) ^ (2 * (μ₁ : ℂ)) *
            (1 - (t : ℂ)) ^ ((μ₂ : ℂ) - (μ₁ : ℂ) - 1) *
            (1 + (t : ℂ)) ^ ((μ₂ : ℂ) - (μ₁ : ℂ)) := by
  have hμ₁_ne : ∀ k : ℕ, (μ₁ : ℂ) + (2 : ℂ)⁻¹ + (k : ℂ) ≠ 0 := fun k h ↦ by
    have := congr_arg Complex.re h; simp at this; linarith
  have hsum : Summable fun n : ℕ ↦ ‖(dunklFact (μ₁ : ℂ) n)⁻¹‖ * (‖z‖ + 1) ^ n := by
    have h := summable_norm_dunklExp_mul hμ₁_ne (‖z‖ + 1)
    rwa [abs_of_pos (by positivity : 0 < ‖z‖ + 1)] at h
  have htr := transferSeries_dunkl_integral hμ₁ hμ₁₂ (by positivity : 0 < ‖z‖ + 1) hsum
    (by linarith : ‖z‖ < ‖z‖ + 1)
  have hlhs :
      ∑' n : ℕ, (dunklFact (μ₁ : ℂ) n)⁻¹ *
          (dunklFact (μ₁ : ℂ) n / dunklFact (μ₂ : ℂ) n) * z ^ n =
        dunklExp (μ₂ : ℂ) z := by
    unfold dunklExp; refine tsum_congr fun n ↦ ?_
    have hne : dunklFact (μ₁ : ℂ) n ≠ 0 := dunklFact_ne_zero hμ₁_ne n
    field_simp [hne]
  have hrhs : ∀ t : ℝ,
      (∑' n : ℕ, (dunklFact (μ₁ : ℂ) n)⁻¹ * (z * (t : ℂ)) ^ n) =
        dunklExp (μ₁ : ℂ) (z * (t : ℂ)) := fun t ↦ by
    unfold dunklExp; exact tsum_congr fun n ↦ by ring
  simp_rw [hrhs] at htr; rw [← hlhs, htr]

/-- The one-dimensional Dunkl intertwining operator $V_\mu$ (Eq. 2.30, `\label{reps intg vmu}`):
$V_\mu(f)(z) = \frac{1}{\beta(1/2, \mu)} \int_{-1}^1 f(z t) (1 - t)^{\mu - 1} (1 + t)^\mu \, dt$. -/
def dunklIntertwining (μ : ℂ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  (Complex.betaIntegral (1 / 2) μ)⁻¹ *
    ∫ t in (-1 : ℝ)..1, f (z * (t : ℂ)) * (1 - (t : ℂ)) ^ (μ - 1) * (1 + (t : ℂ)) ^ μ

theorem dunklIntertwining_def (μ : ℂ) (f : ℂ → ℂ) (z : ℂ) :
    dunklIntertwining μ f z =
      (Complex.betaIntegral (1 / 2) μ)⁻¹ *
        ∫ t in (-1 : ℝ)..1, f (z * (t : ℂ)) * (1 - (t : ℂ)) ^ (μ - 1) * (1 + (t : ℂ)) ^ μ := by
  unfold dunklIntertwining; rfl

/-- Specialization of Proposition (`\label{rrr1}`) to $\mu_1 = 0, \mu_2 = \mu > 0$ (Eq. 2.30):
$V_\mu$ acts on analytic functions as the transfer operator
$z^n \mapsto \frac{n!}{\gamma_\mu(n)} z^n$. -/
theorem dunklIntertwining_eq_transfer {μ : ℝ} (hμ : 0 < μ)
    {a : ℕ → ℂ} {r : ℝ} (hr : 0 < r) (ha : Summable fun n ↦ ‖a n‖ * r ^ n)
    {z : ℂ} (hz : ‖z‖ < r) :
    dunklIntertwining (μ : ℂ) (fun w ↦ ∑' n : ℕ, a n * w ^ n) z =
      ∑' n : ℕ, a n * ((n ! : ℂ) / dunklFact (μ : ℂ) n) * z ^ n := by
  have htr := transferSeries_dunkl_integral (μ₁ := 0) (μ₂ := μ) (by norm_num) hμ hr ha hz
  simp only [Complex.ofReal_zero, zero_add, sub_zero, mul_zero, Complex.cpow_zero,
    mul_one] at htr
  simp_rw [dunklFact_zero_param] at htr
  rw [dunklIntertwining_def, htr]

end DunklOperator

end Papers.arxiv_2301_13643
