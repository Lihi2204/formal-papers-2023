module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marina Avitabile, Sandro Mattarei, "The
   Artin-Hasse series and Laguerre polynomials modulo a prime", arXiv:2308.14736,
   https://arxiv.org/abs/2308.14736. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_14736.ArtinHasse
public import Papers.arxiv_2308_14736.StirlingHelpers
public import PaperLib.Analysis.OrthogonalPolynomials.GenLaguerre

import Mathlib.Algebra.Polynomial.Div
import Mathlib.NumberTheory.Wilson

/-!
# Bivariate and Mod-$p$ Generalized Laguerre Polynomials

Formalization (under standard Lean axioms) of the bivariate generalized Laguerre polynomials
`genLaguerreBivarQ`, their $p$-integral mod-$p$ reductions `laguerreModPoly` and
`laguerreModBivar`, their differential equation and truncated exponential specialization
`truncExpMod`, and the main modular multiplication congruence
`L_{p-1}^{(α)}(X) L_{p-1}^{(-α)}(-X) ≡ 1 - α^{p-1} (mod X^p - (α^p - α))` for Marina Avitabile
and Sandro Mattarei, *The Artin-Hasse series and Laguerre polynomials modulo a prime*,
`arXiv:2308.14736`.

## Main declarations

* **Bivariate generalized Laguerre polynomials over `ℚ`**: `genLaguerreBivarQ`,
  `genLaguerreBivarQ_def`, `coeff_genLaguerreBivarQ`, `map_evalRingHom_genLaguerreBivarQ`,
  `map_evalRingHom_zero_genLaguerreBivarQ`, `norm_coeff_genLaguerreBivarQ_padic_le_one`,
  `not_dvd_coeff_genLaguerreBivarQ_den`.
* **Mod-$p$ generalized Laguerre polynomials & ODE**: `laguerreModPoly`, `laguerreModPoly_def`,
  `laguerreModBivar`, `laguerreModBivar_def`, `coeff_laguerreModPoly`,
  `coeff_laguerreModPoly_of_le`, `degree_laguerreModPoly_lt`, `natDegree_laguerreModPoly_lt`,
  `map_laguerreModPoly`, `map_aeval_laguerreModBivar`, `coeff_laguerreModPoly_eq_neg_prod`,
  `coeff_laguerreModPoly_pred`, `prod_Ico_one_prime_add`, `coeff_zero_laguerreModPoly`,
  `eval_zero_laguerreModPoly`, `eval_zero_laguerreModPoly_neg`, `laguerreModPoly_two`,
  `X_mul_derivative_laguerreModPoly_add_mul`, `X_mul_derivative_laguerreModPoly_comp_neg`,
  `coeff_laguerreModBivar_eq_ratMod`.
* **Truncated exponential & Artin–Hasse truncation**: `truncExpMod`, `truncExpMod_def`,
  `coeff_truncExpMod`, `laguerreModPoly_zero`, `coeff_truncExpMod_eq_artinHasseModCoeff`,
  `trunc_artinHasseMod`, `X_pow_dvd_artinHasseMod_sub_truncExpMod`.
* **Modular multiplication congruence**: `X_pow_sub_dvd_laguerreModPoly_mul_comp_neg`,
  `laguerreModPoly_mul_comp_neg_modEq`, `laguerreModBivar_mul_comp_neg_modEq`.

## Source correspondence

* `G_x_.tex` (`arXiv:2308.14736`):
  - Section 1 (Equation (1), line 191) and Section 2 (lines 310–324): bivariate generalized
    Laguerre polynomials over `ℚ`, $p$-integrality and mod-$p$ reduction, and specialization at
    `α = 0` to the truncated exponential `E(X) ≡ E_p(X) (mod X^p)`.
  - Section 3 (Lemma 6, lines 362–369, citing `[Lemma 10]{AviMat:glog}`, and Remark 7, line 433):
    `L_{p-1}^{(α)}(0) = 1 - α^{p-1}`, `L_1^{(α)}(X) = 1 + α + X`, and the congruence mod
    `X^p - (α^p - α)` across all primes `p`.
-/

public section

open scoped BigOperators Nat

namespace Papers.arxiv_2308_14736

open Polynomial

/-! ### Bivariate Generalized Laguerre Polynomials over `ℚ` -/

private lemma coeff_sum_C_mul_X_pow {R : Type*} [Semiring R] (N : ℕ) (c : ℕ → R) (k : ℕ) :
    (∑ j ∈ Finset.range N, C (c j) * X ^ j).coeff k = if k < N then c k else 0 := by
  rw [finsetSum_coeff]; simp_rw [coeff_C_mul_X_pow]
  by_cases hk : k < N
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hk h, Finset.sum_eq_single k]
    · simp
    · intro j _ hjk; simp [hjk.symm]
    · intro hnot; exact absurd (Finset.mem_range.mpr hk) hnot
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk]
    exact Finset.sum_eq_zero fun j hj ↦ by
      simp [show k ≠ j by have := Finset.mem_range.mp hj; omega]

private lemma ascPochhammer_eval_eq_prod_range {S : Type*} [CommSemiring S] (n : ℕ) (a : S) :
    (ascPochhammer S n).eval a = ∏ j ∈ Finset.range n, (a + (j : S)) := by
  induction n with
  | zero => simp
  | succ n ih => rw [ascPochhammer_succ_eval, ih, Finset.prod_range_succ]

private lemma natCast_prime_eq_zero {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R]
    [Algebra (ZMod p) R] : (p : R) = 0 := by
  rw [← map_natCast (algebraMap (ZMod p) R) p, ZMod.natCast_self, map_zero]

/-- The bivariate generalized Laguerre polynomial
$L_n^{(\alpha)}(X) \in \mathbb{Q}[\alpha][X]$. -/
noncomputable def genLaguerreBivarQ (n : ℕ) : Polynomial (Polynomial ℚ) :=
  ∑ k ∈ Finset.range (n + 1),
    C (Ring.choose (X + (n : Polynomial ℚ)) (n - k) * C ((-1 : ℚ) ^ k / (k ! : ℚ))) * X ^ k

/-- Definitional unfolding of `genLaguerreBivarQ`. -/
theorem genLaguerreBivarQ_def (n : ℕ) :
    genLaguerreBivarQ n =
      ∑ k ∈ Finset.range (n + 1),
        C (Ring.choose (X + (n : Polynomial ℚ)) (n - k) * C ((-1 : ℚ) ^ k / (k ! : ℚ))) *
          X ^ k := by rfl

/-- Coefficient formula for `genLaguerreBivarQ`. -/
@[simp, grind =]
theorem coeff_genLaguerreBivarQ (n k : ℕ) :
    (genLaguerreBivarQ n).coeff k =
      if k ≤ n then
        Ring.choose (X + (n : Polynomial ℚ)) (n - k) * C ((-1 : ℚ) ^ k / (k ! : ℚ))
      else 0 := by
  rw [genLaguerreBivarQ_def, coeff_sum_C_mul_X_pow]
  exact ite_congr (propext Nat.lt_succ_iff) (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- Specializing `genLaguerreBivarQ n` at `α : ℚ` yields `Polynomial.genLaguerre ℚ α n`. -/
@[simp]
theorem map_evalRingHom_genLaguerreBivarQ (α : ℚ) (n : ℕ) :
    (genLaguerreBivarQ n).map (evalRingHom α) = genLaguerre ℚ α n := by
  ext k; rw [coeff_map, coeff_genLaguerreBivarQ, coeff_genLaguerre]
  split_ifs with hk
  · rw [map_mul, Ring.map_choose]
    simp only [coe_evalRingHom, eval_add, eval_X, eval_natCast, eval_C]; ring
  · simp

/-- Specializing `genLaguerreBivarQ n` at `α = 0` yields `PaperLib.Polynomial.laguerre n`. -/
theorem map_evalRingHom_zero_genLaguerreBivarQ (n : ℕ) :
    (genLaguerreBivarQ n).map (evalRingHom 0) = PaperLib.Polynomial.laguerre n := by
  rw [map_evalRingHom_genLaguerreBivarQ, genLaguerre_zero_param]; simp

/-! ### Mod-$p$ Generalized Laguerre Polynomials `laguerreModPoly` and `laguerreModBivar` -/

/-- The mod-$p$ degree-$(p-1)$ generalized Laguerre polynomial $L_{p-1}^{(\alpha)}(X) \in R[X]$
over any commutative `ZMod p`-algebra `R`, encoding
$\sum_{k=0}^{p-1} \binom{\alpha - 1}{p - 1 - k} \frac{(-X)^k}{k!}$ (`\eqref{eq:Laguerre}`). -/
noncomputable def laguerreModPoly (p : ℕ) [Fact p.Prime] {R : Type*} [CommRing R]
    [Algebra (ZMod p) R] (α : R) : R[X] :=
  ∑ k ∈ Finset.range p,
    C (algebraMap (ZMod p) R (((p - 1 - k)! : ZMod p)⁻¹) *
        (descPochhammer R (p - 1 - k)).eval (α - 1) *
        algebraMap (ZMod p) R ((-1 : ZMod p) ^ k * (k ! : ZMod p)⁻¹)) * X ^ k

/-- Definitional unfolding of `laguerreModPoly`. -/
theorem laguerreModPoly_def (p : ℕ) [Fact p.Prime] {R : Type*} [CommRing R]
    [Algebra (ZMod p) R] (α : R) :
    laguerreModPoly p α =
      ∑ k ∈ Finset.range p,
        C (algebraMap (ZMod p) R (((p - 1 - k)! : ZMod p)⁻¹) *
            (descPochhammer R (p - 1 - k)).eval (α - 1) *
            algebraMap (ZMod p) R ((-1 : ZMod p) ^ k * (k ! : ZMod p)⁻¹)) * X ^ k := by rfl

/-- The universal bivariate mod-$p$ Laguerre polynomial
$L_{p-1}^{(\alpha)}(X) \in \mathbb{F}_p[\alpha][X]$. -/
noncomputable def laguerreModBivar (p : ℕ) [Fact p.Prime] : (Polynomial (ZMod p))[X] :=
  laguerreModPoly p (X : Polynomial (ZMod p))

/-- Definitional unfolding of `laguerreModBivar`. -/
theorem laguerreModBivar_def (p : ℕ) [Fact p.Prime] :
    laguerreModBivar p = laguerreModPoly p (X : Polynomial (ZMod p)) := by rfl

/-- Coefficient formula for `laguerreModPoly`. -/
@[simp, grind =]
theorem coeff_laguerreModPoly (p : ℕ) [Fact p.Prime] {R : Type*} [CommRing R]
    [Algebra (ZMod p) R] (α : R) (k : ℕ) :
    (laguerreModPoly p α).coeff k =
      if k < p then
        algebraMap (ZMod p) R (((p - 1 - k)! : ZMod p)⁻¹) *
          (descPochhammer R (p - 1 - k)).eval (α - 1) *
          algebraMap (ZMod p) R ((-1 : ZMod p) ^ k * (k ! : ZMod p)⁻¹)
      else 0 := by
  rw [laguerreModPoly_def, coeff_sum_C_mul_X_pow]

/-- Coefficients of `laguerreModPoly p α` vanish in degree `≥ p`. -/
theorem coeff_laguerreModPoly_of_le (p : ℕ) [Fact p.Prime] {R : Type*} [CommRing R]
    [Algebra (ZMod p) R] (α : R) {k : ℕ} (hk : p ≤ k) :
    (laguerreModPoly p α).coeff k = 0 := by
  rw [coeff_laguerreModPoly, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hk)]

/-- The degree of `laguerreModPoly p α` in `WithBot ℕ` is strictly less than `p`. -/
theorem degree_laguerreModPoly_lt (p : ℕ) [Fact p.Prime] {R : Type*} [CommRing R]
    [Algebra (ZMod p) R] (α : R) :
    (laguerreModPoly p α).degree < p := by
  rw [degree_lt_iff_coeff_zero]; exact fun _ hk ↦ coeff_laguerreModPoly_of_le p α hk

/-- The natural degree of `laguerreModPoly p α` is strictly less than `p`. -/
theorem natDegree_laguerreModPoly_lt (p : ℕ) [hp : Fact p.Prime] {R : Type*} [CommRing R]
    [Algebra (ZMod p) R] (α : R) :
    (laguerreModPoly p α).natDegree < p := by
  by_cases h0 : laguerreModPoly p α = 0
  · rw [h0, natDegree_zero]; exact hp.out.pos
  · exact (natDegree_lt_iff_degree_lt h0).mpr (degree_laguerreModPoly_lt p α)

private lemma map_eval_descPochhammer {R S : Type*} [Ring R] [Ring S] (g : R →+* S) (m : ℕ)
    (x : R) : g ((descPochhammer R m).eval x) = (descPochhammer S m).eval (g x) := by
  induction m with
  | zero => simp
  | succ m ih => simp [descPochhammer_succ_eval, ih]

/-- Functoriality of `laguerreModPoly` along any `ZMod p`-algebra homomorphism
`f : R →ₐ[ZMod p] S`. -/
@[simp]
theorem map_laguerreModPoly (p : ℕ) [Fact p.Prime] {R S : Type*} [CommRing R] [CommRing S]
    [Algebra (ZMod p) R] [Algebra (ZMod p) S] (f : R →ₐ[ZMod p] S) (α : R) :
    (laguerreModPoly p α).map (f : R →+* S) = laguerreModPoly p (f α) := by
  ext k; rw [coeff_map, coeff_laguerreModPoly, coeff_laguerreModPoly]
  split_ifs with hk
  · simp only [RingHom.coe_coe, map_mul, AlgHom.commutes]
    congr 2; simpa using map_eval_descPochhammer (f : R →+* S) (p - 1 - k) (α - 1)
  · simp

/-- Evaluating the parameter indeterminate of `laguerreModBivar p` at `α : R` yields
`laguerreModPoly p α`. -/
@[simp]
theorem map_aeval_laguerreModBivar (p : ℕ) [Fact p.Prime] {R : Type*} [CommRing R]
    [Algebra (ZMod p) R] (α : R) :
    (laguerreModBivar p).map ((aeval α : (ZMod p)[X] →ₐ[ZMod p] R) : (ZMod p)[X] →+* R) =
      laguerreModPoly p α := by
  rw [laguerreModBivar_def, map_laguerreModPoly, aeval_X]

private lemma factorial_inv_mul_eq_neg_one_zmod {p : ℕ} [Fact p.Prime] {k : ℕ} (hk : k < p) :
    (((p - 1 - k)! : ZMod p)⁻¹) * ((-1 : ZMod p) ^ k * (k ! : ZMod p)⁻¹) = -1 := by
  rw [mul_left_comm, inv_factorial_sub_pred_mul_inv_factorial_prime p hk, pow_succ, ← mul_assoc,
    ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]

private lemma descPochhammer_eval_sub_one_eq_prod_Ico {p : ℕ} [Fact p.Prime] {R : Type*}
    [CommRing R] [Algebra (ZMod p) R] (α : R) {k : ℕ} (hk : k < p) :
    (descPochhammer R (p - 1 - k)).eval (α - 1) =
      ∏ m ∈ Finset.Ico (k + 1) p, (α + (m : R)) := by
  rw [descPochhammer_eval_eq_prod_range]
  refine Finset.prod_nbij' (fun j ↦ p - 1 - j) (fun m ↦ p - 1 - m)
    (fun j hj ↦ by rw [Finset.mem_range] at hj; rw [Finset.mem_Ico]; omega)
    (fun m hm ↦ by rw [Finset.mem_Ico] at hm; rw [Finset.mem_range]; omega)
    (fun j hj ↦ by rw [Finset.mem_range] at hj; omega)
    (fun m hm ↦ by rw [Finset.mem_Ico] at hm; omega) fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  have hz : ((p - 1 - j : ℕ) : R) + (1 + (j : R)) = 0 := by
    have hcast := congrArg ((↑) : ℕ → R) (show (p - 1 - j) + (1 + j) = p by omega)
    push_cast at hcast; rwa [natCast_prime_eq_zero (p := p)] at hcast
  rw [show ((p - 1 - j : ℕ) : R) = -1 - (j : R) by linear_combination hz]; ring

/-- **Rising-product coefficient formula for `laguerreModPoly`**: for `k < p`,
`[X^k] L_{p-1}^{(α)}(X) = - ∏_{m = k + 1}^{p - 1} (α + m)`. -/
theorem coeff_laguerreModPoly_eq_neg_prod (p : ℕ) [Fact p.Prime] {R : Type*} [CommRing R]
    [Algebra (ZMod p) R] (α : R) {k : ℕ} (hk : k < p) :
    (laguerreModPoly p α).coeff k = -∏ m ∈ Finset.Ico (k + 1) p, (α + (m : R)) := by
  rw [coeff_laguerreModPoly, ite_eq_left_iff.mpr fun h ↦ absurd hk h,
    descPochhammer_eval_sub_one_eq_prod_Ico α hk]
  have h1 :
      algebraMap (ZMod p) R (((p - 1 - k)! : ZMod p)⁻¹) *
        (∏ m ∈ Finset.Ico (k + 1) p, (α + (m : R))) *
        algebraMap (ZMod p) R ((-1 : ZMod p) ^ k * (k ! : ZMod p)⁻¹) =
      algebraMap (ZMod p) R
        ((((p - 1 - k)! : ZMod p)⁻¹) * ((-1 : ZMod p) ^ k * (k ! : ZMod p)⁻¹)) *
        ∏ m ∈ Finset.Ico (k + 1) p, (α + (m : R)) := by simp only [map_mul]; ring
  rw [h1, factorial_inv_mul_eq_neg_one_zmod hk, map_neg, map_one, neg_one_mul]

/-- The leading `(p - 1)`-st coefficient of `laguerreModPoly p α` is `-1`. -/
theorem coeff_laguerreModPoly_pred (p : ℕ) [hp : Fact p.Prime] {R : Type*} [CommRing R]
    [Algebra (ZMod p) R] (α : R) :
    (laguerreModPoly p α).coeff (p - 1) = -1 := by
  rw [coeff_laguerreModPoly_eq_neg_prod p α (Nat.sub_lt hp.out.pos zero_lt_one),
    show p - 1 + 1 = p by have := hp.out.pos; omega, Finset.Ico_self, Finset.prod_empty]

/-- Over any commutative `ZMod p`-algebra `R`, `∏_{m=1}^{p-1} (α + m) = α^{p-1} - 1`. -/
theorem prod_Ico_one_prime_add {p : ℕ} [hp : Fact p.Prime] {R : Type*} [CommRing R]
    [Algebra (ZMod p) R] (α : R) :
    ∏ m ∈ Finset.Ico 1 p, (α + (m : R)) = α ^ (p - 1) - 1 := by
  have h1 : ∏ m ∈ Finset.Ico 1 p, (α + (m : R)) = (ascPochhammer R (p - 1)).eval (α + 1) := by
    rw [ascPochhammer_eval_eq_prod_range]
    refine Finset.prod_nbij' (fun m ↦ m - 1) (fun j ↦ j + 1)
      (fun m hm ↦ by rw [Finset.mem_Ico] at hm; rw [Finset.mem_range]; omega)
      (fun j hj ↦ by rw [Finset.mem_range] at hj; rw [Finset.mem_Ico]; omega)
      (fun m hm ↦ by rw [Finset.mem_Ico] at hm; omega)
      (fun j hj ↦ by rw [Finset.mem_range] at hj; omega) fun m hm ↦ ?_
    rw [Finset.mem_Ico] at hm
    rw [show (m : R) = 1 + ((m - 1 : ℕ) : R) by
      rw [← Nat.cast_one, ← Nat.cast_add, Nat.add_sub_cancel' hm.1]]; ring
  have h2 : (ascPochhammer R (p - 1)).eval (α + 1) =
      aeval α ((ascPochhammer (ZMod p) (p - 1)).comp (X + 1)) := by
    rw [ascPochhammer_eval₂ (algebraMap (ZMod p) R) (p - 1) (α + 1), ← aeval_def,
      ← show aeval α (X + 1 : (ZMod p)[X]) = α + 1 by simp, ← aeval_comp]
  rw [h1, h2, ascPochhammer_pred_prime_comp_X_add_one]; simp

/-- Constant-coefficient formula `[X^0] L_{p-1}^{(α)}(X) = 1 - α ^ (p - 1)`. -/
theorem coeff_zero_laguerreModPoly (p : ℕ) [hp : Fact p.Prime] {R : Type*} [CommRing R]
    [Algebra (ZMod p) R] (α : R) :
    (laguerreModPoly p α).coeff 0 = 1 - α ^ (p - 1) := by
  rw [coeff_laguerreModPoly_eq_neg_prod p α hp.out.pos, zero_add, prod_Ico_one_prime_add]; ring

/-- Constant-term evaluation `L_{p-1}^{(α)}(0) = 1 - α ^ (p - 1)`. -/
@[simp]
theorem eval_zero_laguerreModPoly (p : ℕ) [Fact p.Prime] {R : Type*} [CommRing R]
    [Algebra (ZMod p) R] (α : R) :
    (laguerreModPoly p α).eval 0 = 1 - α ^ (p - 1) := by
  rw [← coeff_zero_eq_eval_zero, coeff_zero_laguerreModPoly]

private lemma neg_eq_self_of_algebra_zmod_two {R : Type*} [CommRing R] [Algebra (ZMod 2) R]
    (x : R) : -x = x := by
  have h2 := natCast_prime_eq_zero (p := 2) (R := R); linear_combination -x * h2

/-- Evenness of the constant term in `α`: `L_{p-1}^{(-α)}(0) = 1 - α ^ (p - 1)`. -/
theorem eval_zero_laguerreModPoly_neg (p : ℕ) [hp : Fact p.Prime] {R : Type*} [CommRing R]
    [Algebra (ZMod p) R] (α : R) :
    (laguerreModPoly p (-α)).eval 0 = 1 - α ^ (p - 1) := by
  rw [eval_zero_laguerreModPoly]
  rcases hp.out.eq_two_or_odd' with rfl | ⟨m, hm⟩
  · rw [neg_eq_self_of_algebra_zmod_two]
  · have hev : Even (p - 1) := ⟨m, by omega⟩; rw [hev.neg_pow]

/-- For `p = 2`, `L_1^{(α)}(X) = 1 + α + X` over any commutative `ZMod 2`-algebra `R`. -/
theorem laguerreModPoly_two {R : Type*} [CommRing R] [Algebra (ZMod 2) R] (α : R) :
    laguerreModPoly 2 α = C (1 + α) + X := by
  ext k; rcases k with _ | _ | k
  · rw [coeff_zero_laguerreModPoly, show 2 - 1 = 1 by rfl, pow_one, sub_eq_add_neg,
      neg_eq_self_of_algebra_zmod_two, coeff_add, coeff_C_zero, coeff_X_zero, add_zero]
  · have h1 := coeff_laguerreModPoly_pred 2 α; simp only [Nat.add_one_sub_one] at h1
    rw [h1, neg_eq_self_of_algebra_zmod_two, coeff_add, coeff_C_succ, coeff_X_one, zero_add]
  · rw [coeff_laguerreModPoly_of_le 2 α (by omega), coeff_add, coeff_C_succ,
      coeff_X_of_ne_one (by omega), add_zero]

/-- **Universal first-order differential equation for `laguerreModPoly`**:
`X * (L_{p-1}^{(α)})' + (C α - X) * L_{p-1}^{(α)} = X ^ p - C (α ^ p - α)`. -/
theorem X_mul_derivative_laguerreModPoly_add_mul (p : ℕ) [hp : Fact p.Prime] {R : Type*}
    [CommRing R] [Algebra (ZMod p) R] (α : R) :
    X * derivative (laguerreModPoly p α) + (C α - X) * laguerreModPoly p α =
      X ^ p - C (α ^ p - α) := by
  ext k; rw [coeff_add, sub_mul, coeff_sub, coeff_C_mul, coeff_sub, coeff_X_pow]
  cases k with
  | zero =>
    rw [coeff_X_mul_zero, coeff_X_mul_zero, zero_add, sub_zero, coeff_C_zero,
      ite_eq_right_iff.mpr fun h ↦ absurd h.symm hp.out.ne_zero, zero_sub,
      coeff_zero_laguerreModPoly]
    calc
      α * (1 - α ^ (p - 1)) = α - α ^ (p - 1 + 1) := by rw [pow_succ']; ring
      _ = -(α ^ p - α) := by rw [Nat.sub_add_cancel hp.out.pos]; ring
  | succ m =>
    rw [coeff_X_mul, coeff_X_mul, coeff_derivative, coeff_C_succ, sub_zero]
    rcases lt_trichotomy (m + 1) p with hlt | hm_eq | hgt
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlt.ne,
        coeff_laguerreModPoly_eq_neg_prod p α hlt,
        coeff_laguerreModPoly_eq_neg_prod p α (Nat.lt_of_succ_lt hlt),
        ← Finset.insert_Ico_add_one_left_eq_Ico hlt, Finset.prod_insert (by simp)]
      push_cast; ring
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hm_eq h,
        coeff_laguerreModPoly_of_le p α hm_eq.symm.le,
        show m = p - 1 by omega, coeff_laguerreModPoly_pred]; ring
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hgt.ne',
        coeff_laguerreModPoly_of_le p α hgt.le,
        coeff_laguerreModPoly_of_le p α (Nat.le_of_lt_succ hgt)]; ring

private lemma neg_one_pow_prime_eq_neg_one {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R]
    [Algebra (ZMod p) R] : (-1 : R) ^ p = -1 := by
  have ha := congrArg (algebraMap (ZMod p) R) (ZMod.pow_card (-1 : ZMod p))
  rwa [map_pow, map_neg, map_one] at ha

/-- **Reflected differential equation for `L_{p-1}^{(-α)}(-X)`**: valid for all primes `p`
(including `p = 2`). -/
theorem X_mul_derivative_laguerreModPoly_comp_neg (p : ℕ) [Fact p.Prime] {R : Type*}
    [CommRing R] [Algebra (ZMod p) R] (α : R) :
    Polynomial.X * Polynomial.derivative ((laguerreModPoly p (-α)).comp (-Polynomial.X)) +
        (Polynomial.X - Polynomial.C α) * (laguerreModPoly p (-α)).comp (-Polynomial.X) =
      (-1 : R[X]) ^ p * (Polynomial.X ^ p - Polynomial.C (α ^ p - α)) := by
  have hde := congrArg (fun f : R[X] ↦ f.comp (-X))
    (X_mul_derivative_laguerreModPoly_add_mul p (-α))
  simp only [add_comp, mul_comp, sub_comp, C_comp, X_comp, pow_comp] at hde
  have hderiv : derivative ((laguerreModPoly p (-α)).comp (-X)) =
      -((derivative (laguerreModPoly p (-α))).comp (-X)) := by
    rw [derivative_comp, derivative_neg, derivative_X]; ring
  have hpow_neg_alpha : (-α) ^ p = -(α ^ p) := by
    rw [neg_eq_neg_one_mul, mul_pow, neg_one_pow_prime_eq_neg_one, neg_one_mul]
  have hpow_neg_X : (-X : R[X]) ^ p = (-1 : R[X]) ^ p * X ^ p := by
    rw [neg_eq_neg_one_mul, mul_pow]
  have hC_neg : C ((-α) ^ p - -α) = (-1 : R[X]) ^ p * C (α ^ p - α) := by
    rw [hpow_neg_alpha, show -(α ^ p) - -α = -(α ^ p - α) by ring, map_neg,
      neg_one_pow_prime_eq_neg_one, neg_one_mul]
  calc
    X * derivative ((laguerreModPoly p (-α)).comp (-X)) +
        (X - C α) * (laguerreModPoly p (-α)).comp (-X)
        = (-X) * (derivative (laguerreModPoly p (-α))).comp (-X) +
            (C (-α) - -X) * (laguerreModPoly p (-α)).comp (-X) := by
          rw [hderiv, map_neg]; ring
    _ = (-X) ^ p - C ((-α) ^ p - -α) := hde
    _ = (-1 : R[X]) ^ p * (X ^ p - C (α ^ p - α)) := by rw [hpow_neg_X, hC_neg, mul_sub]

/-! ### Rational $p$-Integrality and Mod-$p$ Reduction Bridge -/

private lemma descPochhammer_int_smeval_ratPoly (m n : ℕ) :
    (descPochhammer ℤ m).smeval (X + (n : ℚ[X])) =
      ((descPochhammer ℤ m).comp (X + (n : ℤ[X]))).map (Int.castRingHom ℚ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [descPochhammer_succ_right, smeval_mul, ih, smeval_sub, smeval_X, smeval_natCast, pow_zero,
      pow_one, mul_comp, sub_comp, X_comp, natCast_comp, Polynomial.map_mul, Polynomial.map_sub,
      Polynomial.map_add, map_X, Polynomial.map_natCast, Polynomial.map_natCast]; simp

private lemma descPochhammer_eval_zmodPoly (p : ℕ) [hp : Fact p.Prime] (m : ℕ) :
    (descPochhammer ((ZMod p)[X]) m).eval (X - 1) =
      ((descPochhammer ℤ m).comp (X + ((p - 1 : ℕ) : ℤ[X]))).map (Int.castRingHom (ZMod p)) := by
  have hp1 : ((p - 1 : ℕ) : (ZMod p)[X]) = -1 := by
    rw [← C_eq_natCast]
    have hz : ((p - 1 : ℕ) : ZMod p) + (1 : ℕ) = 0 := by
      rw [← Nat.cast_add, Nat.sub_add_cancel hp.out.pos, ZMod.natCast_self]
    rw [Nat.cast_one] at hz; rw [eq_neg_of_add_eq_zero_left hz, map_neg, map_one]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [descPochhammer_succ_right, descPochhammer_succ_right, eval_mul, ih, eval_sub, eval_X,
      eval_natCast, mul_comp, sub_comp, X_comp, natCast_comp, Polynomial.map_mul,
      Polynomial.map_sub, Polynomial.map_add, map_X, Polynomial.map_natCast,
      Polynomial.map_natCast, hp1]; ring

private lemma coeff_genLaguerreBivarQ_pred_eq_map_int {p k : ℕ} (hk : k < p) :
    (genLaguerreBivarQ (p - 1)).coeff k =
      C ((-1 : ℚ) ^ k / (((p - 1 - k)! : ℚ) * (k ! : ℚ))) *
        ((descPochhammer ℤ (p - 1 - k)).comp (X + ((p - 1 : ℕ) : ℤ[X]))).map
          (Int.castRingHom ℚ) := by
  rw [coeff_genLaguerreBivarQ, ite_eq_left_iff.mpr fun h ↦ absurd (by omega : k ≤ p - 1) h]
  have hsmul := (Ring.descPochhammer_eq_factorial_smul_choose
    (X + ((p - 1 : ℕ) : ℚ[X])) (p - 1 - k)).symm
  rw [descPochhammer_int_smeval_ratPoly, ← Nat.cast_smul_eq_nsmul ℚ] at hsmul
  have hne : ((p - 1 - k)! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  set Pq := ((descPochhammer ℤ (p - 1 - k)).comp (X + ((p - 1 : ℕ) : ℤ[X]))).map
    (Int.castRingHom ℚ)
  rw [show Ring.choose (X + ((p - 1 : ℕ) : ℚ[X])) (p - 1 - k) =
      C (((p - 1 - k)! : ℚ)⁻¹) * Pq by rw [← smul_eq_C_mul, ← hsmul, inv_smul_smul₀ hne],
    show C (((p - 1 - k)! : ℚ)⁻¹) * Pq * C ((-1 : ℚ) ^ k / (k ! : ℚ)) =
      (C (((p - 1 - k)! : ℚ)⁻¹) * C ((-1 : ℚ) ^ k / (k ! : ℚ))) * Pq by ring, ← C_mul]
  congr 2; field_simp

/-- Every bivariate coefficient of `genLaguerreBivarQ (p - 1)` has $p$-adic norm at most `1`. -/
theorem norm_coeff_genLaguerreBivarQ_padic_le_one (p : ℕ) [hp : Fact p.Prime] (k j : ℕ) :
    ‖((((genLaguerreBivarQ (p - 1)).coeff k).coeff j : ℚ) : ℚ_[p])‖ ≤ 1 := by
  by_cases hk : k < p
  · rw [coeff_genLaguerreBivarQ_pred_eq_map_int hk, coeff_C_mul, coeff_map, eq_intCast,
      Rat.cast_mul, norm_mul]
    have hden_ndvd : ¬ p ∣ (p - 1 - k)! * k ! := fun hd ↦ (hp.out.dvd_mul.mp hd).elim
      (not_dvd_factorial_of_lt (by omega)) (not_dvd_factorial_of_lt hk)
    have hden_norm : ‖((((p - 1 - k)! * k ! : ℕ) : ℚ_[p]))‖ = 1 :=
      Padic.norm_natCast_eq_one_iff.mpr (hp.out.coprime_iff_not_dvd.mpr hden_ndvd)
    have hsc_norm : ‖(((-1 : ℚ) ^ k / (((p - 1 - k)! : ℚ) * (k ! : ℚ)) : ℚ) : ℚ_[p])‖ = 1 := by
      rw [← Nat.cast_mul, Rat.cast_div, Rat.cast_pow, Rat.cast_neg, Rat.cast_one,
        Rat.cast_natCast, norm_div, norm_pow, norm_neg, norm_one, one_pow, hden_norm, div_one]
    rw [hsc_norm, one_mul, Rat.cast_intCast]; exact Padic.norm_int_le_one _
  · have := hp.out.pos
    rw [coeff_genLaguerreBivarQ, ite_eq_right_iff.mpr (by omega), coeff_zero, Rat.cast_zero,
      norm_zero]; exact zero_le_one

/-- `p` never divides the reduced denominator of any bivariate coefficient of
`genLaguerreBivarQ (p - 1)`. -/
theorem not_dvd_coeff_genLaguerreBivarQ_den (p : ℕ) [Fact p.Prime] (k j : ℕ) :
    ¬ p ∣ (((genLaguerreBivarQ (p - 1)).coeff k).coeff j).den :=
  not_dvd_den_of_padicNorm_le_one (norm_coeff_genLaguerreBivarQ_padic_le_one p k j)

/-- **Rational mod-$p$ reduction bridge**: reducing every bivariate rational coefficient of
`genLaguerreBivarQ (p - 1)` modulo `p` yields `laguerreModBivar p`. -/
theorem coeff_laguerreModBivar_eq_ratMod (p : ℕ) [hp : Fact p.Prime] (k j : ℕ) :
    ((laguerreModBivar p).coeff k).coeff j =
      ((((genLaguerreBivarQ (p - 1)).coeff k).coeff j).num : ZMod p) *
        ((((genLaguerreBivarQ (p - 1)).coeff k).coeff j).den : ZMod p)⁻¹ := by
  have := hp.out.pos; set q : ℚ := ((genLaguerreBivarQ (p - 1)).coeff k).coeff j
  have hq : ‖(q : ℚ_[p])‖ ≤ 1 := norm_coeff_genLaguerreBivarQ_padic_le_one p k j
  rw [← toZMod_lift_ratCast hq]
  by_cases hk : k < p
  · rw [laguerreModBivar_def, coeff_laguerreModPoly, ite_eq_left_iff.mpr fun h ↦ absurd hk h,
      descPochhammer_eval_zmodPoly]
    change (C (((p - 1 - k)! : ZMod p)⁻¹) * _ *
      C ((-1 : ZMod p) ^ k * (k ! : ZMod p)⁻¹)).coeff j = _
    set Pz : ℤ[X] := (descPochhammer ℤ (p - 1 - k)).comp (X + ((p - 1 : ℕ) : ℤ[X]))
    have hlhs : (C (((p - 1 - k)! : ZMod p)⁻¹) * Pz.map (Int.castRingHom (ZMod p)) *
          C ((-1 : ZMod p) ^ k * (k ! : ZMod p)⁻¹)).coeff j =
        (((p - 1 - k)! : ZMod p)⁻¹) * (Pz.coeff j : ZMod p) *
          ((-1 : ZMod p) ^ k * (k ! : ZMod p)⁻¹) := by
      rw [show C (((p - 1 - k)! : ZMod p)⁻¹) * Pz.map (Int.castRingHom (ZMod p)) *
          C ((-1 : ZMod p) ^ k * (k ! : ZMod p)⁻¹) =
        C ((((p - 1 - k)! : ZMod p)⁻¹) * ((-1 : ZMod p) ^ k * (k ! : ZMod p)⁻¹)) *
          Pz.map (Int.castRingHom (ZMod p)) by simp only [C_mul]; ring,
        coeff_C_mul, coeff_map, eq_intCast]; ring
    have hpk_ne : ((p - 1 - k)! : ZMod p) ≠ 0 := factorial_ne_zero_zmod (by omega)
    have hk_ne : (k ! : ZMod p) ≠ 0 := factorial_ne_zero_zmod hk
    have hmul_q : q * (((p - 1 - k)! * k ! : ℕ) : ℚ) = (-1 : ℚ) ^ k * (Pz.coeff j : ℚ) := by
      dsimp only [q]
      rw [coeff_genLaguerreBivarQ_pred_eq_map_int hk, coeff_C_mul, coeff_map, eq_intCast,
        Nat.cast_mul]
      have hd_ne_q : (((p - 1 - k)! : ℚ) * (k ! : ℚ)) ≠ 0 := mul_ne_zero
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      field_simp [hd_ne_q]; rfl
    have hmul_zp : Padic.lift (q : ℚ_[p]) hq * (((p - 1 - k)! * k ! : ℕ) : ℤ_[p]) =
        (-1 : ℤ_[p]) ^ k * (Pz.coeff j : ℤ_[p]) := by
      apply PadicInt.ext; rw [PadicInt.coe_mul, PadicInt.coe_lift, PadicInt.coe_natCast,
        PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_neg, PadicInt.coe_one,
        PadicInt.coe_intCast]; exact_mod_cast hmul_q
    have hmod := congrArg (PadicInt.toZMod : ℤ_[p] →+* ZMod p) hmul_zp
    rw [map_mul, map_natCast, Nat.cast_mul, map_mul, map_pow, map_neg, map_one,
      map_intCast] at hmod
    rw [hlhs]; refine mul_right_cancel₀ (mul_ne_zero hpk_ne hk_ne) ?_
    rw [hmod, show (((p - 1 - k)! : ZMod p)⁻¹) * (Pz.coeff j : ZMod p) *
        ((-1 : ZMod p) ^ k * (k ! : ZMod p)⁻¹) * (((p - 1 - k)! : ZMod p) * (k ! : ZMod p)) =
      ((((p - 1 - k)! : ZMod p)⁻¹) * ((p - 1 - k)! : ZMod p)) *
        (((k ! : ZMod p)⁻¹) * (k ! : ZMod p)) * ((-1 : ZMod p) ^ k * (Pz.coeff j : ZMod p)) by
      ring, inv_mul_cancel₀ hpk_ne, inv_mul_cancel₀ hk_ne, one_mul, one_mul]
  · have hq0 : q = 0 := by
      dsimp only [q]
      rw [coeff_genLaguerreBivarQ, ite_eq_right_iff.mpr (fun h ↦ by omega), coeff_zero]
    rw [laguerreModBivar_def, coeff_laguerreModPoly, ite_eq_right_iff.mpr (fun h ↦ absurd h hk),
      coeff_zero, show Padic.lift (q : ℚ_[p]) hq = 0 by apply PadicInt.ext; simp [hq0], map_zero]

/-! ### Truncated Exponential and Artin–Hasse Truncation -/

/-- The mod-$p$ truncated exponential `E(X) = ∑_{k=0}^{p-1} (k!)⁻¹ X^k ∈ (ZMod p)[X]`. -/
noncomputable def truncExpMod (p : ℕ) [Fact p.Prime] : (ZMod p)[X] :=
  ∑ k ∈ Finset.range p, C ((k ! : ZMod p)⁻¹) * X ^ k

/-- Definitional unfolding of `truncExpMod`. -/
theorem truncExpMod_def (p : ℕ) [Fact p.Prime] :
    truncExpMod p = ∑ k ∈ Finset.range p, C ((k ! : ZMod p)⁻¹) * X ^ k := by rfl

/-- Coefficient formula for `truncExpMod`. -/
@[simp, grind =]
theorem coeff_truncExpMod (p : ℕ) [Fact p.Prime] (k : ℕ) :
    (truncExpMod p).coeff k = if k < p then (k ! : ZMod p)⁻¹ else 0 := by
  rw [truncExpMod_def, coeff_sum_C_mul_X_pow]

/-- Specializing `laguerreModPoly p` at `α = 0 : ZMod p` yields `truncExpMod p`. -/
@[simp]
theorem laguerreModPoly_zero (p : ℕ) [hp : Fact p.Prime] :
    laguerreModPoly p (0 : ZMod p) = truncExpMod p := by
  have hpos := hp.out.pos; ext k
  by_cases hk : k < p
  · rw [coeff_laguerreModPoly_eq_neg_prod p 0 hk, coeff_truncExpMod,
      ite_eq_left_iff.mpr fun h ↦ absurd hk h]
    simp only [zero_add]
    have hsplit : ∏ m ∈ Finset.Ico 1 p, (m : ZMod p) =
        (∏ m ∈ Finset.Ico 1 (k + 1), (m : ZMod p)) * ∏ m ∈ Finset.Ico (k + 1) p, (m : ZMod p) :=
      (Finset.prod_Ico_consecutive _ (by omega) (by omega)).symm
    have hp_eq : Finset.Ico 1 p = Finset.Ico 1 (p - 1 + 1) := by rw [Nat.sub_add_cancel hpos]
    have hwilson : ∏ m ∈ Finset.Ico 1 p, (m : ZMod p) = -1 := by
      rw [hp_eq, ← Nat.cast_prod, Finset.prod_Ico_id_eq_factorial, ZMod.wilsons_lemma]
    rw [hwilson, ← Nat.cast_prod, Finset.prod_Ico_id_eq_factorial] at hsplit
    have hkne : (k ! : ZMod p) ≠ 0 := factorial_ne_zero_zmod hk
    refine mul_left_cancel₀ hkne ?_; rw [mul_inv_cancel₀ hkne]; linear_combination hsplit
  · rw [coeff_laguerreModPoly_of_le p 0 (not_lt.mp hk), coeff_truncExpMod,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hk)]

/-- Below degree `p`, `(truncExpMod p).coeff k = artinHasseModCoeff p k`. -/
theorem coeff_truncExpMod_eq_artinHasseModCoeff {p : ℕ} [Fact p.Prime] {k : ℕ} (hk : k < p) :
    (truncExpMod p).coeff k = artinHasseModCoeff p k := by
  rw [coeff_truncExpMod, ite_eq_left_iff.mpr fun h ↦ absurd hk h, artinHasseModCoeff_of_lt hk]

/-- The degree-`< p` truncation of `artinHasseMod p` equals `truncExpMod p`. -/
@[simp]
theorem trunc_artinHasseMod (p : ℕ) [Fact p.Prime] :
    PowerSeries.trunc p (artinHasseMod p) = truncExpMod p := by
  ext k; rw [PowerSeries.coeff_trunc, coeff_truncExpMod]
  split_ifs with hk
  · rw [← artinHasseModCoeff_def]; exact artinHasseModCoeff_of_lt hk
  · rfl

/-- `artinHasseMod p` is congruent to `truncExpMod p` modulo `X ^ p`. -/
theorem X_pow_dvd_artinHasseMod_sub_truncExpMod (p : ℕ) [Fact p.Prime] :
    (PowerSeries.X : PowerSeries (ZMod p)) ^ p ∣
      artinHasseMod p - (truncExpMod p : PowerSeries (ZMod p)) := by
  rw [PowerSeries.X_pow_dvd_iff]; intro k hk
  rw [map_sub, Polynomial.coeff_coe, coeff_truncExpMod_eq_artinHasseModCoeff hk,
    artinHasseModCoeff_def, sub_self]

/-! ### Modular Multiplication Congruence for `L_{p-1}^{(α)}(X) L_{p-1}^{(-α)}(-X)` -/

private lemma coeff_comp_neg_X {R : Type*} [CommRing R] (h : R[X]) (k : ℕ) :
    (h.comp (-X)).coeff k = (-1 : R) ^ k * h.coeff k := by
  conv_lhs => rw [as_sum_range_C_mul_X_pow h]
  rw [Polynomial.sum_comp]
  have hterm : ∀ j : ℕ,
      (C (h.coeff j) * X ^ j).comp (-X) = C ((-1 : R) ^ j * h.coeff j) * X ^ j := fun j ↦ by
    rw [mul_comp, C_comp, pow_comp, X_comp, neg_eq_neg_one_mul, mul_pow, ← C_1, ← C_neg,
      ← C_pow, ← mul_assoc, ← C_mul]; ring_nf
  simp_rw [hterm, coeff_sum_C_mul_X_pow]
  split_ifs with hk
  · rfl
  · rw [coeff_eq_zero_of_natDegree_lt (not_lt.mp hk), mul_zero]

private lemma coeff_laguerreModPoly_mul_comp_neg_prime (p : ℕ) [hp : Fact p.Prime] {R : Type*}
    [CommRing R] [Algebra (ZMod p) R] (α : R) :
    (laguerreModPoly p α * (laguerreModPoly p (-α)).comp (-X)).coeff p = -α ^ (p - 2) := by
  set f := laguerreModPoly p α; set g := (laguerreModPoly p (-α)).comp (-X)
  have hneg1_pred : (-1 : R) ^ (p - 1) = 1 := by
    have ha := congrArg (algebraMap (ZMod p) R)
      (ZMod.pow_card_sub_one_eq_one (neg_ne_zero.mpr (one_ne_zero : (1 : ZMod p) ≠ 0)))
    rwa [map_pow, map_neg, map_one] at ha
  have hcoeff_prod : (f * g).coeff p =
      ∑ i ∈ Finset.Ico 1 p, ∏ m ∈ (Finset.Ico 1 p).erase i, (α + (m : R)) := by
    rw [coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ f.coeff i * g.coeff j)]
    have hsub : ∑ i ∈ Finset.range (p + 1), f.coeff i * g.coeff (p - i) =
        ∑ i ∈ Finset.Ico 1 p, f.coeff i * g.coeff (p - i) := by
      refine (Finset.sum_subset ?_ ?_).symm
      · intro i hi; rw [Finset.mem_Ico] at hi; rw [Finset.mem_range]; omega
      · intro i hi hnot; rw [Finset.mem_range] at hi; rw [Finset.mem_Ico, not_and_or] at hnot
        rcases hnot with hi0 | hip
        · obtain rfl : i = 0 := by omega
          rw [Nat.sub_zero, coeff_comp_neg_X, coeff_laguerreModPoly_of_le p (-α) le_rfl,
            mul_zero, mul_zero]
        · rw [coeff_laguerreModPoly_of_le p α (by omega), zero_mul]
    rw [hsub]; refine Finset.sum_congr rfl fun i hi ↦ ?_; rw [Finset.mem_Ico] at hi
    have hreidx : ∏ m ∈ Finset.Ico (p - i + 1) p, (-α + (m : R)) =
        (-1 : R) ^ (i - 1) * ∏ n ∈ Finset.Ico 1 i, (α + (n : R)) := by
      have hbij : ∏ m ∈ Finset.Ico (p - i + 1) p, (-α + (m : R)) =
          ∏ n ∈ Finset.Ico 1 i, (-1 : R) * (α + (n : R)) := by
        refine Finset.prod_nbij' (fun m ↦ p - m) (fun n ↦ p - n)
          (fun m hm ↦ by rw [Finset.mem_Ico] at hm ⊢; omega)
          (fun n hn ↦ by rw [Finset.mem_Ico] at hn ⊢; omega)
          (fun m hm ↦ by rw [Finset.mem_Ico] at hm; omega)
          (fun n hn ↦ by rw [Finset.mem_Ico] at hn; omega) fun m hm ↦ ?_
        rw [Finset.mem_Ico] at hm
        have hz : (m : R) + ((p - m : ℕ) : R) = 0 := by
          rw [← Nat.cast_add, show m + (p - m) = p by omega, natCast_prime_eq_zero (p := p)]
        rw [eq_neg_of_add_eq_zero_left hz]; ring
      rw [hbij, Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Ico]
    have hmerge : (∏ n ∈ Finset.Ico 1 i, (α + (n : R))) *
        ∏ m ∈ Finset.Ico (i + 1) p, (α + (m : R)) =
        ∏ m ∈ (Finset.Ico 1 p).erase i, (α + (m : R)) := by
      rw [← Finset.prod_union (Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
        rw [Finset.mem_Ico] at hx1 hx2; omega)]
      refine Finset.prod_congr ?_ fun _ _ ↦ rfl
      ext m; simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_Ico]; omega
    have hsign : (-1 : R) ^ (p - i) * (-1 : R) ^ (i - 1) = 1 := by
      rw [← pow_add, show p - i + (i - 1) = p - 1 by omega, hneg1_pred]
    dsimp only [f, g]
    rw [coeff_laguerreModPoly_eq_neg_prod p α hi.2, coeff_comp_neg_X,
      coeff_laguerreModPoly_eq_neg_prod p (-α) (by omega), hreidx,
      show (-∏ m ∈ Finset.Ico (i + 1) p, (α + (m : R))) *
          ((-1 : R) ^ (p - i) * -((-1 : R) ^ (i - 1) * ∏ n ∈ Finset.Ico 1 i, (α + (n : R)))) =
        ((-1 : R) ^ (p - i) * (-1 : R) ^ (i - 1)) *
          ((∏ n ∈ Finset.Ico 1 i, (α + (n : R))) *
            ∏ m ∈ Finset.Ico (i + 1) p, (α + (m : R))) by ring, hsign, one_mul, hmerge]
  have hpoly : ∏ m ∈ Finset.Ico 1 p, (X + C (m : R)) = X ^ (p - 1) - 1 := by
    have h := prod_Ico_one_prime_add (p := p) (R := R[X]) X; simpa [C_eq_natCast] using h
  have hderiv : (derivative (∏ m ∈ Finset.Ico 1 p, (X + C (m : R)))).eval α =
      ∑ i ∈ Finset.Ico 1 p, ∏ m ∈ (Finset.Ico 1 p).erase i, (α + (m : R)) := by
    rw [derivative_prod_finset]
    simp only [derivative_add, derivative_X, derivative_C, add_zero, mul_one, eval_finsetSum,
      eval_prod, eval_add, eval_X, eval_C]
  have hderiv_rhs : (derivative (X ^ (p - 1) - 1 : R[X])).eval α = -α ^ (p - 2) := by
    have hpred : ((p - 1 : ℕ) : R) = -1 := eq_neg_of_add_eq_zero_left (by
      rw [show ((p - 1 : ℕ) : R) + 1 = ((p - 1 + 1 : ℕ) : R) by push_cast; rfl,
        Nat.sub_add_cancel hp.out.pos, natCast_prime_eq_zero (p := p)])
    rw [derivative_sub, derivative_one, sub_zero, derivative_X_pow, eval_mul, eval_C, eval_pow,
      eval_X, hpred, show p - 1 - 1 = p - 2 by omega, neg_one_mul]
  rw [hcoeff_prod, ← hderiv, hpoly, hderiv_rhs]

/-- **Divisibility form of Lemma `\label{le:S(x)S(-X)}`**: over any commutative `ZMod p`-algebra
`R` and `α : R`, `X^p - (α^p - α)` divides `L_{p-1}^{(α)}(X) L_{p-1}^{(-α)}(-X) - (1 - α^{p-1})`
in `R[X]`. -/
theorem X_pow_sub_dvd_laguerreModPoly_mul_comp_neg (p : ℕ) [hp : Fact p.Prime] {R : Type*}
    [CommRing R] [Algebra (ZMod p) R] (α : R) :
    Polynomial.X ^ p - Polynomial.C (α ^ p - α) ∣
      laguerreModPoly p α * (laguerreModPoly p (-α)).comp (-Polynomial.X) -
        Polynomial.C (1 - α ^ (p - 1)) := by
  rcases subsingleton_or_nontrivial R with hsub | hnontriv
  · rw [Subsingleton.elim (laguerreModPoly p α * (laguerreModPoly p (-α)).comp (-X) -
      C (1 - α ^ (p - 1))) 0]; exact dvd_zero _
  · set f := laguerreModPoly p α; set g := (laguerreModPoly p (-α)).comp (-X)
    set M : R[X] := X ^ p - C (α ^ p - α)
    have hM_monic : M.Monic := monic_X_pow_sub_C (α ^ p - α) hp.out.ne_zero
    have hM_deg : M.degree = p := degree_X_pow_sub_C hp.out.pos (α ^ p - α)
    have hdvd_deriv : M ∣ X * derivative (f * g) := by
      have hid : X * derivative (f * g) =
          (X * derivative f + (C α - X) * f) * g + f * (X * derivative g + (X - C α) * g) := by
        rw [derivative_mul]; ring
      rw [hid, X_mul_derivative_laguerreModPoly_add_mul p α,
        X_mul_derivative_laguerreModPoly_comp_neg p α]
      exact ⟨g + (-1 : R[X]) ^ p * f, by ring⟩
    set r := (f * g) %ₘ M; set q := (f * g) /ₘ M
    have hdiv : r + M * q = f * g := modByMonic_add_div (f * g) M
    have hr_deg : r.degree < p := hM_deg ▸ degree_modByMonic_lt (f * g) hM_monic
    have hM_deriv : derivative M = 0 := by
      rw [derivative_sub, derivative_X_pow, derivative_C, natCast_prime_eq_zero (p := p),
        map_zero, zero_mul, sub_zero]
    have hdvd_Xr : M ∣ X * derivative r := by
      have hderiv := congrArg (fun h : R[X] ↦ X * derivative h) hdiv
      simp only [derivative_add, derivative_mul, hM_deriv, zero_mul, zero_add] at hderiv
      rw [show X * derivative r = X * derivative (f * g) - M * (X * derivative q) by
        rw [derivative_mul]; linear_combination hderiv]
      exact dvd_sub hdvd_deriv (dvd_mul_right M _)
    have hXr_deg : (X * derivative r).degree < M.degree := by
      rw [hM_deg, degree_lt_iff_coeff_zero]; intro k hk; cases k with
      | zero => exact absurd hp.out.pos (Nat.not_lt.mpr hk)
      | succ m =>
        have hr0 : r.coeff (m + 1) = 0 :=
          coeff_eq_zero_of_degree_lt (lt_of_lt_of_le hr_deg (WithBot.coe_le_coe.mpr hk))
        rw [coeff_X_mul, coeff_derivative, hr0, zero_mul]
    have hXr0 : X * derivative r = 0 := by
      rw [← (modByMonic_eq_self_iff hM_monic).mpr hXr_deg]
      exact (modByMonic_eq_zero_iff_dvd hM_monic).mpr hdvd_Xr
    have hr_const : r = C (r.coeff 0) := by
      ext k; cases k with
      | zero => simp
      | succ m =>
        rw [coeff_C_succ]
        by_cases hm : m + 1 < p
        · have hcoeff := congrArg (fun h : R[X] ↦ h.coeff (m + 1)) hXr0
          rw [coeff_X_mul, coeff_derivative, coeff_zero] at hcoeff
          have hnz : ((m + 1 : ℕ) : ZMod p) ≠ 0 := by
            rw [Ne, ZMod.natCast_eq_zero_iff]; exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos m) hm
          have hunit : IsUnit ((m + 1 : ℕ) : R) := by
            rw [← map_natCast (algebraMap (ZMod p) R)]
            exact (IsUnit.mk0 _ hnz).map (algebraMap (ZMod p) R)
          exact hunit.mul_left_eq_zero.mp (by simpa [mul_comm] using hcoeff)
        · exact coeff_eq_zero_of_degree_lt
            (lt_of_lt_of_le hr_deg (WithBot.coe_le_coe.mpr (not_lt.mp hm)))
    have hfg_coeff_large : ∀ m, 2 * p - 1 ≤ m → (f * g).coeff m = 0 := fun m hm ↦ by
      rw [coeff_mul]; refine Finset.sum_eq_zero fun x hx ↦ ?_; rw [Finset.mem_antidiagonal] at hx
      by_cases hx1 : p ≤ x.1
      · rw [coeff_laguerreModPoly_of_le p α hx1, zero_mul]
      · rw [coeff_comp_neg_X, coeff_laguerreModPoly_of_le p (-α) (by omega), mul_zero, mul_zero]
    have hq_coeff_p : q.coeff p = 0 := by
      by_contra hne
      have h2p : ((2 * p : ℕ) : WithBot ℕ) = (p : WithBot ℕ) + (p : WithBot ℕ) := by
        norm_cast; omega
      have hdeg_Mq : ((2 * p : ℕ) : WithBot ℕ) ≤ (M * q).degree := by
        rw [h2p, mul_comm M q, hM_monic.degree_mul, hM_deg]
        exact add_le_add (le_degree_of_ne_zero hne) le_rfl
      have hMq_deg_lt : (M * q).degree < ((2 * p : ℕ) : WithBot ℕ) := by
        rw [degree_lt_iff_coeff_zero]; intro m hm; have hp2 := hp.out.two_le
        rw [show M * q = f * g - C (r.coeff 0) by rw [← hr_const]; exact eq_sub_of_add_eq' hdiv,
          coeff_sub, hfg_coeff_large m (by omega), coeff_C,
          ite_eq_right_iff.mpr (fun h ↦ by omega), sub_zero]
      exact not_lt_of_ge hdeg_Mq hMq_deg_lt
    have hcoeff_zero_eq : (f * g).coeff 0 = r.coeff 0 - (α ^ p - α) * q.coeff 0 := by
      have h0 := congrArg (fun h : R[X] ↦ h.coeff 0) hdiv
      rw [hr_const, coeff_add, coeff_C_zero, mul_comm M q] at h0
      have hqp0 : (q * X ^ p).coeff 0 = 0 := by
        rw [← Nat.sub_add_cancel hp.out.pos, pow_succ, ← mul_assoc, mul_coeff_zero, coeff_X_zero,
          mul_zero]
      simp only [M, mul_sub, coeff_sub, coeff_mul_C, hqp0, zero_sub] at h0; rw [← h0]; ring
    have hcoeff_p_eq : (f * g).coeff p = q.coeff 0 := by
      have hp_eq := congrArg (fun h : R[X] ↦ h.coeff p) hdiv
      rw [hr_const, coeff_add, coeff_C, ite_eq_right_iff.mpr (fun h ↦ absurd h hp.out.ne_zero),
        zero_add, mul_comm M q] at hp_eq
      simp only [M, mul_sub, coeff_sub, coeff_mul_C, coeff_mul_X_pow', le_rfl, ↓reduceIte,
        Nat.sub_self, hq_coeff_p] at hp_eq; rw [← hp_eq]; ring
    have hfg0 : (f * g).coeff 0 = (1 - α ^ (p - 1)) ^ 2 := by
      rw [coeff_zero_eq_eval_zero, eval_mul, eval_zero_laguerreModPoly,
        show g.eval 0 = 1 - α ^ (p - 1) by
          dsimp only [g]
          rw [eval_comp, eval_neg, eval_X, neg_zero, eval_zero_laguerreModPoly_neg], sq]
    have hp2 : 2 ≤ p := hp.out.two_le
    have hpow1 : α ^ p * α ^ (p - 2) = (α ^ (p - 1)) ^ 2 := by
      rw [← pow_add, show p + (p - 2) = (p - 1) + (p - 1) by omega, pow_add, sq]
    have hpow2 : α * α ^ (p - 2) = α ^ (p - 1) := by
      rw [← pow_succ', show p - 2 + 1 = p - 1 by omega]
    have hr0_val : r.coeff 0 = 1 - α ^ (p - 1) := by
      rw [show r.coeff 0 = (f * g).coeff 0 + (α ^ p - α) * (f * g).coeff p by
        rw [hcoeff_zero_eq, hcoeff_p_eq]; ring, hfg0,
        coeff_laguerreModPoly_mul_comp_neg_prime p α,
        show (1 - α ^ (p - 1)) ^ 2 + (α ^ p - α) * -α ^ (p - 2) =
          (1 - α ^ (p - 1)) ^ 2 - (α ^ p * α ^ (p - 2) - α * α ^ (p - 2)) by ring, hpow1, hpow2]
      ring
    refine ⟨q, ?_⟩; rw [← hr0_val, ← hdiv]; conv_lhs => rw [hr_const, coeff_C_zero]
    ring

/-- **Quotient-ring congruence form of Lemma `\label{le:S(x)S(-X)}`**: over any commutative
`ZMod p`-algebra `R` and `α : R`,
`L_{p-1}^{(α)}(X) L_{p-1}^{(-α)}(-X) ≡ 1 - α^{p-1} (mod X^p - (α^p - α))`. -/
theorem laguerreModPoly_mul_comp_neg_modEq (p : ℕ) [Fact p.Prime] {R : Type*} [CommRing R]
    [Algebra (ZMod p) R] (α : R) :
    Ideal.Quotient.mk (Ideal.span {Polynomial.X ^ p - Polynomial.C (α ^ p - α)})
        (laguerreModPoly p α * (laguerreModPoly p (-α)).comp (-Polynomial.X)) =
      Ideal.Quotient.mk (Ideal.span {Polynomial.X ^ p - Polynomial.C (α ^ p - α)})
        (Polynomial.C (1 - α ^ (p - 1))) := by
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
  exact X_pow_sub_dvd_laguerreModPoly_mul_comp_neg p α

/-- **Bivariate polynomial ring specialization of Lemma `\label{le:S(x)S(-X)}`** in
`(ZMod p)[α][X]`. -/
theorem laguerreModBivar_mul_comp_neg_modEq (p : ℕ) [Fact p.Prime] :
    Ideal.Quotient.mk
        (Ideal.span
          {Polynomial.X ^ p - Polynomial.C ((Polynomial.X : (ZMod p)[X]) ^ p - Polynomial.X)})
        (laguerreModBivar p * (laguerreModPoly p (-Polynomial.X)).comp (-Polynomial.X)) =
      Ideal.Quotient.mk
        (Ideal.span
          {Polynomial.X ^ p - Polynomial.C ((Polynomial.X : (ZMod p)[X]) ^ p - Polynomial.X)})
        (Polynomial.C (1 - (Polynomial.X : (ZMod p)[X]) ^ (p - 1))) := by
  rw [laguerreModBivar_def]
  exact laguerreModPoly_mul_comp_neg_modEq p (Polynomial.X : (ZMod p)[X])

end Papers.arxiv_2308_14736
