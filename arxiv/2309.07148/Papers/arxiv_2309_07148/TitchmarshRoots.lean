module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Cao Labora, "An extension of the
   Cartwright-McMullen theorem in fractional calculus for the smooth Stieltjes case",
   arXiv:2309.07148, https://arxiv.org/abs/2309.07148. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_07148.PhragmenPairs

import Mathlib.Algebra.Algebra.Unitization
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Convolution Powers, Real Factorization of $X^m - 1$, and $m$-th Root Uniqueness

Develops the algebraic and convolution-power uniqueness ingredients for Section 2 of Daniel Cao
Labora, *"An extension of the Cartwright-McMullen theorem in fractional calculus for the smooth
Stieltjes case"*, `arXiv:2309.07148v1`:

1. **Convolution powers $u^{*m}$** on $L^1[a, b]$ and operator power identity
   $C_a(g)^{\circ n} = C_a(g^{*n})$ on $L^p[a, b]$ ($1 \le p \le \infty$).
2. **Real factorization of $X^m - 1$** into $(X - 1)$ (or $X^2 - 1$) times irreducible real
   sum-of-squares quadratics $(X - \cos \theta_k)^2 + \sin^2 \theta_k$, lifted homogeneously via
   `Unitization` to $u^{*m} - v^{*m}$ in $L^1[a, b]$.
3. **Convolution $m$-th root uniqueness**: if $v \in L^1[a, b]$ does not vanish a.e. on any
   $[a, a + \delta]$ ($\delta \in (0, b - a]$), then $u^{*m} = v^{*m}$ implies $u = v$ (for odd
   $m$) or $u = v \vee u = -v$ (for even $m$).

## Main declarations

* `Papers.«arxiv-2309.07148».intervalConvPow`,
  `Papers.«arxiv-2309.07148».intervalConvPow_zero`,
  `Papers.«arxiv-2309.07148».intervalConvPow_one`,
  `Papers.«arxiv-2309.07148».intervalConvPow_succ`,
  `Papers.«arxiv-2309.07148».intervalConvCLM_comp_pow`
* `Papers.«arxiv-2309.07148».eq_or_eq_neg_of_intervalConvCLM_one_sq_eq`,
  `Papers.«arxiv-2309.07148».eq_of_intervalConvPow_eq_of_odd`,
  `Papers.«arxiv-2309.07148».eq_or_eq_neg_of_intervalConvPow_eq`

## Source correspondence

* `StieltjesInterpolation.tex` (`arXiv:2309.07148v1`, Section 2):
  Cartwright–McMullen real $m$-th root uniqueness step $u^{*m} = v^{*m} \implies u = \pm v$.
-/

public section

namespace Papers.arxiv_2309_07148

open Complex MeasureTheory Polynomial Set
open scoped ENNReal

/-! ### Convolution Powers in $L^1[a, b]$ -/

section ConvolutionPowers

/-- $m$-fold shifted causal convolution power $u^{*m}$ in $L^1[a, b]$ ($u^{*1} = u$,
$u^{*(n+1)} = u *_a u^{*n}$ for $n \ge 1$, and $u^{*0} = 0$). -/
noncomputable def intervalConvPow (a b : ℝ) (u : Lp ℝ 1 (volume.restrict (Icc a b))) :
    ℕ → Lp ℝ 1 (volume.restrict (Icc a b))
  | 0 => 0
  | 1 => u
  | n + 2 => intervalConvCLM 1 a b u (intervalConvPow a b u (n + 1))

/-- Base value at $m = 0$: `intervalConvPow a b u 0 = 0`. -/
@[simp, grind =] theorem intervalConvPow_zero (a b : ℝ)
    (u : Lp ℝ 1 (volume.restrict (Icc a b))) : intervalConvPow a b u 0 = 0 := by
  rw [intervalConvPow]

/-- Base value at $m = 1$: `intervalConvPow a b u 1 = u`. -/
@[simp, grind =] theorem intervalConvPow_one (a b : ℝ)
    (u : Lp ℝ 1 (volume.restrict (Icc a b))) : intervalConvPow a b u 1 = u := by
  rw [intervalConvPow]

/-- Recursive convolution step for $n \ge 1$: $u^{*(n+1)} = u *_a u^{*n}$. -/
theorem intervalConvPow_succ (a b : ℝ) (u : Lp ℝ 1 (volume.restrict (Icc a b)))
    {n : ℕ} (hn : 1 ≤ n) :
    intervalConvPow a b u (n + 1) = intervalConvCLM 1 a b u (intervalConvPow a b u n) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [intervalConvPow]

/-- Operator power homomorphism $C_a(g)^{\circ n} = C_a(g^{*n})$ on $L^p[a, b]$ for $n \ge 1$. -/
theorem intervalConvCLM_comp_pow (p : ℝ≥0∞) [Fact (1 ≤ p)] (a b : ℝ)
    (g : Lp ℝ 1 (volume.restrict (Icc a b))) {n : ℕ} (hn : 1 ≤ n) :
    (intervalConvCLM p a b g) ^ n = intervalConvCLM p a b (intervalConvPow a b g n) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  induction k with
  | zero => simp [pow_one]
  | succ m ihm =>
    rw [pow_succ', ContinuousLinearMap.mul_def, ihm (Nat.succ_pos m), intervalConvCLM_comp,
      ← intervalConvPow_succ a b g (Nat.succ_pos m)]

end ConvolutionPowers

/-! ### Unitization Ring and Homogeneous Real Factorization of $X^m - 1$ -/

section RealFactorization

noncomputable section

@[ext]
private structure ConvL1Ring (a b : ℝ) where
  val : Lp ℝ 1 (volume.restrict (Icc a b))

private instance (a b : ℝ) : Zero (ConvL1Ring a b) := ⟨⟨0⟩⟩
private instance (a b : ℝ) : Add (ConvL1Ring a b) := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩
private instance (a b : ℝ) : Neg (ConvL1Ring a b) := ⟨fun x ↦ ⟨-x.val⟩⟩
private instance (a b : ℝ) : Sub (ConvL1Ring a b) := ⟨fun x y ↦ ⟨x.val + -y.val⟩⟩
private instance (a b : ℝ) : SMul ℝ (ConvL1Ring a b) := ⟨fun c x ↦ ⟨c • x.val⟩⟩
private instance (a b : ℝ) : Mul (ConvL1Ring a b) := ⟨fun x y ↦ ⟨intervalConvCLM 1 a b x.val y.val⟩⟩

private instance (a b : ℝ) : AddCommGroup (ConvL1Ring a b) where
  add_assoc x y z := ConvL1Ring.ext (add_assoc x.val y.val z.val)
  zero_add x := ConvL1Ring.ext (zero_add x.val)
  add_zero x := ConvL1Ring.ext (add_zero x.val)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel x := ConvL1Ring.ext (neg_add_cancel x.val)
  add_comm x y := ConvL1Ring.ext (add_comm x.val y.val)

private instance (a b : ℝ) : NonUnitalCommRing (ConvL1Ring a b) where
  left_distrib x y z := ConvL1Ring.ext (map_add _ y.val z.val)
  right_distrib x y z := ConvL1Ring.ext (by
    change intervalConvCLM 1 a b (x.val + y.val) z.val =
      intervalConvCLM 1 a b x.val z.val + intervalConvCLM 1 a b y.val z.val
    rw [map_add, add_apply])
  zero_mul x := ConvL1Ring.ext (by
    change intervalConvCLM 1 a b 0 x.val = 0
    rw [map_zero, zero_apply])
  mul_zero x := ConvL1Ring.ext (map_zero _)
  mul_assoc x y z := ConvL1Ring.ext (intervalConvCLM_one_assoc x.val y.val z.val)
  mul_comm x y := ConvL1Ring.ext (intervalConvCLM_one_comm x.val y.val)

private instance (a b : ℝ) : Module ℝ (ConvL1Ring a b) where
  one_smul x := ConvL1Ring.ext (one_smul ℝ x.val)
  mul_smul r s x := ConvL1Ring.ext (mul_smul r s x.val)
  smul_zero r := ConvL1Ring.ext (smul_zero r)
  smul_add r x y := ConvL1Ring.ext (smul_add r x.val y.val)
  add_smul r s x := ConvL1Ring.ext (add_smul r s x.val)
  zero_smul x := ConvL1Ring.ext (zero_smul ℝ x.val)

private instance (a b : ℝ) : IsScalarTower ℝ (ConvL1Ring a b) (ConvL1Ring a b) where
  smul_assoc r x y := ConvL1Ring.ext (by
    change intervalConvCLM 1 a b (r • x.val) y.val = r • intervalConvCLM 1 a b x.val y.val
    rw [map_smul, smul_apply])

private instance (a b : ℝ) : SMulCommClass ℝ (ConvL1Ring a b) (ConvL1Ring a b) where
  smul_comm r _ y := ConvL1Ring.ext (map_smul _ r y.val).symm

end

private lemma unitization_inr_pow_eq {a b : ℝ} (u : Lp ℝ 1 (volume.restrict (Icc a b)))
    {m : ℕ} (hm : 1 ≤ m) :
    (Unitization.inr ⟨u⟩ : Unitization ℝ (ConvL1Ring a b)) ^ m =
      Unitization.inr ⟨intervalConvPow a b u m⟩ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  induction k with
  | zero => simp [pow_one]
  | succ m ihm =>
    rw [pow_succ', ihm (Nat.succ_pos m), ← Unitization.inr_mul,
      intervalConvPow_succ a b u (Nat.succ_pos m)]; rfl

private lemma inr_quad (a b : ℝ) (c s : ℝ) (u v : Lp ℝ 1 (volume.restrict (Icc a b))) :
    (Unitization.inr ⟨u⟩ - c • (Unitization.inr ⟨v⟩ : Unitization ℝ (ConvL1Ring a b))) ^ 2 +
      (s • (Unitization.inr ⟨v⟩ : Unitization ℝ (ConvL1Ring a b))) ^ 2 =
      Unitization.inr ⟨intervalConvCLM 1 a b (u - c • v) (u - c • v) +
        intervalConvCLM 1 a b (s • v) (s • v)⟩ := by
  rw [sq, sq, ← Unitization.inr_smul, ← Unitization.inr_smul, ← Unitization.inr_sub,
    ← Unitization.inr_mul, ← Unitization.inr_mul, ← Unitization.inr_add]
  exact congrArg Unitization.inr (ConvL1Ring.ext (by
    change intervalConvCLM 1 a b (u + -(c • v)) (u + -(c • v)) +
        intervalConvCLM 1 a b (s • v) (s • v) =
      intervalConvCLM 1 a b (u - c • v) (u - c • v) + intervalConvCLM 1 a b (s • v) (s • v)
    rw [sub_eq_add_neg]))

private noncomputable def homogEval {B : Type*} [CommRing B] [Algebra ℝ B]
    (d : ℕ) (P : ℝ[X]) (x y : B) : B :=
  ∑ i ∈ Finset.range (d + 1), P.coeff i • (x ^ i * y ^ (d - i))

private lemma homogEval_add {B : Type*} [CommRing B] [Algebra ℝ B]
    (d : ℕ) (P Q : ℝ[X]) (x y : B) :
    homogEval d (P + Q) x y = homogEval d P x y + homogEval d Q x y := by
  simp only [homogEval, coeff_add, add_smul, Finset.sum_add_distrib]

private lemma homogEval_mul {B : Type*} [CommRing B] [Algebra ℝ B] {d₁ d₂ : ℕ} {P Q : ℝ[X]}
    (hP : P.natDegree ≤ d₁) (hQ : Q.natDegree ≤ d₂) (x y : B) :
    homogEval (d₁ + d₂) (P * Q) x y = homogEval d₁ P x y * homogEval d₂ Q x y := by
  dsimp only [homogEval]
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
  have hterm : ∀ i ∈ Finset.range (d₁ + 1), ∀ j ∈ Finset.range (d₂ + 1),
      (P.coeff i * Q.coeff j) • (x ^ i * y ^ (d₁ - i) * (x ^ j * y ^ (d₂ - j))) =
        (P.coeff i * Q.coeff j) • (x ^ (i + j) * y ^ (d₁ + d₂ - (i + j))) := fun i hi j hj ↦ by
    rw [Finset.mem_range, Nat.lt_succ_iff] at hi hj
    congr 1
    rw [show x ^ i * y ^ (d₁ - i) * (x ^ j * y ^ (d₂ - j)) =
      (x ^ i * x ^ j) * (y ^ (d₁ - i) * y ^ (d₂ - j)) by ring,
      ← pow_add, ← pow_add, show d₁ - i + (d₂ - j) = d₁ + d₂ - (i + j) by omega]
  rw [Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ hterm i hi j hj]
  rw [← Finset.sum_product']
  let S := Finset.range (d₁ + 1) ×ˢ Finset.range (d₂ + 1)
  have hfib : S.sum (fun p ↦ (P.coeff p.1 * Q.coeff p.2) •
      (x ^ (p.1 + p.2) * y ^ (d₁ + d₂ - (p.1 + p.2)))) =
      ∑ k ∈ Finset.range (d₁ + d₂ + 1),
        ∑ p ∈ S with p.1 + p.2 = k,
          (P.coeff p.1 * Q.coeff p.2) • (x ^ k * y ^ (d₁ + d₂ - k)) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : ℕ × ℕ ↦ p.1 + p.2)
      (t := Finset.range (d₁ + d₂ + 1)) (fun p hp ↦ by
        simp only [S, Finset.mem_product, Finset.mem_range] at hp ⊢; omega)]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun p hp ↦ ?_
    rw [Finset.mem_filter] at hp; rw [hp.2]
  rw [hfib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.sum_smul, Polynomial.coeff_mul]
  congr 1
  have heq : (S.filter fun p : ℕ × ℕ ↦ p.1 + p.2 = k) ⊆ Finset.antidiagonal k := by
    intro p hp; rw [Finset.mem_filter] at hp; exact Finset.mem_antidiagonal.mpr hp.2
  refine (Finset.sum_subset heq fun p hp hp_not ↦ ?_).symm
  rw [Finset.mem_antidiagonal] at hp
  have hp_not' : ¬ (p.1 < d₁ + 1 ∧ p.2 < d₂ + 1) := fun hmem ↦
    hp_not (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr hmem.1,
      Finset.mem_range.mpr hmem.2⟩, hp⟩)
  rcases not_and_or.mp hp_not' with h1 | h2
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hP (not_lt.mp h1)), zero_mul]
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hQ (not_lt.mp h2)), mul_zero]

private lemma homogEval_X_pow_sub_one {B : Type*} [CommRing B] [Algebra ℝ B]
    {m : ℕ} (hm : 1 ≤ m) (x y : B) : homogEval m (X ^ m - 1) x y = x ^ m - y ^ m := by
  have hm0 : m ≠ 0 := by omega
  rw [homogEval, ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (Nat.lt_succ_self m))]
  have h0 : 0 ∈ (Finset.range (m + 1)).erase m :=
    Finset.mem_erase.mpr ⟨hm0.symm, Finset.mem_range.mpr (Nat.zero_lt_succ m)⟩
  rw [← Finset.add_sum_erase _ _ h0]
  have hrest : ∑ i ∈ ((Finset.range (m + 1)).erase m).erase 0,
      ((X : ℝ[X]) ^ m - 1).coeff i • (x ^ i * y ^ (m - i)) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      simp only [Finset.mem_erase, Finset.mem_range] at hi
      simp [coeff_X_pow, coeff_one, hi.1, hi.2.1]
  rw [hrest, add_zero]
  simp [coeff_X_pow, coeff_one, hm0, hm0.symm, sub_eq_add_neg, add_comm]

private lemma homogEval_X_sub_C {B : Type*} [CommRing B] [Algebra ℝ B] (c : ℝ) (x y : B) :
    homogEval 1 (X - C c) x y = x - c • y := by
  simp only [homogEval, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  simp [sub_eq_add_neg, add_comm]

private lemma homogEval_X_sub_one {B : Type*} [CommRing B] [Algebra ℝ B] (x y : B) :
    homogEval 1 (X - 1) x y = x - y := by
  simpa using homogEval_X_sub_C (1 : ℝ) x y

private lemma homogEval_X_sq_sub_one {B : Type*} [CommRing B] [Algebra ℝ B] (x y : B) :
    homogEval 2 (X ^ 2 - 1) x y = (x - y) * (x + y) := by
  have hfac : (X ^ 2 - 1 : ℝ[X]) = (X - 1) * (X + 1) := by ring
  have hplus : homogEval 1 (X + 1 : ℝ[X]) x y = x + y := by
    simp [homogEval, Finset.sum_range_succ, coeff_one, coeff_X, add_comm]
  rw [hfac, show (2 : ℕ) = 1 + 1 from rfl,
    homogEval_mul (by compute_degree!) (by compute_degree!) x y, homogEval_X_sub_one, hplus]

private lemma homogEval_quad {B : Type*} [CommRing B] [Algebra ℝ B] (c s : ℝ) (x y : B) :
    homogEval 2 ((X - C c) ^ 2 + C (s ^ 2)) x y = (x - c • y) ^ 2 + (s • y) ^ 2 := by
  rw [homogEval_add, sq, show (2 : ℕ) = 1 + 1 from rfl,
    homogEval_mul (by compute_degree!) (by compute_degree!) x y, homogEval_X_sub_C, ← sq]
  congr 1
  simp only [homogEval, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    coeff_C]
  simp only [show (2 : ℕ) ≠ 0 by omega, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte, zero_smul,
    add_zero, pow_zero, Nat.sub_zero, one_mul, smul_pow]

private noncomputable def rootOfUnity (m k : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * k / m)

private lemma rootOfUnity_pow {m : ℕ} (hm : 1 ≤ m) (k : ℕ) : rootOfUnity m k ^ m = 1 := by
  dsimp only [rootOfUnity]
  rw [← Complex.exp_nat_mul]
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [show (m : ℂ) * (2 * ↑Real.pi * Complex.I * ↑k / ↑m) = ↑k * (2 * ↑Real.pi * Complex.I) by
    field_simp [hm0]]
  simp [Complex.exp_nat_mul]

private lemma rootOfUnity_injOn {m : ℕ} (hm : 1 ≤ m) :
    Set.InjOn (rootOfUnity m) (Finset.range m) := by
  intro k₁ hk₁ k₂ hk₂ heq
  rw [Finset.coe_range, Set.mem_Iio] at hk₁ hk₂
  dsimp only [rootOfUnity] at heq
  rw [Complex.exp_eq_exp_iff_exp_sub_eq_one, Complex.exp_eq_one_iff] at heq
  obtain ⟨n, hn⟩ := heq
  have hpi : (2 : ℂ) * ↑Real.pi * Complex.I ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdiv : ((k₁ : ℂ) - k₂) / m = n := by
    have h1 : (2 * ↑Real.pi * Complex.I) * (((k₁ : ℂ) - k₂) / m) =
        (2 * ↑Real.pi * Complex.I) * n := by
      calc _ = 2 * ↑Real.pi * Complex.I * ↑k₁ / ↑m - 2 * ↑Real.pi * Complex.I * ↑k₂ / ↑m := by ring
        _ = ↑n * (2 * ↑Real.pi * Complex.I) := hn
        _ = (2 * ↑Real.pi * Complex.I) * ↑n := mul_comm _ _
    exact mul_left_cancel₀ hpi h1
  have hcast : ((k₁ : ℤ) - k₂ : ℤ) = n * m := by
    have h2 : ((k₁ : ℂ) - k₂) = (n : ℂ) * m := by rw [← hdiv]; field_simp [hm0]
    exact_mod_cast h2
  have hk₁Z : (k₁ : ℤ) < m := by exact_mod_cast hk₁
  have hk₂Z : (k₂ : ℤ) < m := by exact_mod_cast hk₂
  have hmZ : (1 : ℤ) ≤ m := by exact_mod_cast hm
  have hn0 : n = 0 := by
    by_contra hnz
    rcases lt_or_gt_of_ne hnz with hn_neg | hn_pos
    · have hle : n ≤ -1 := by omega
      have hnm : n * (m : ℤ) ≤ -(m : ℤ) := by nlinarith
      linarith [Nat.cast_nonneg (α := ℤ) k₁, Nat.cast_nonneg (α := ℤ) k₂]
    · have hge : 1 ≤ n := by omega
      have hnm : (m : ℤ) ≤ n * (m : ℤ) := by nlinarith
      linarith [Nat.cast_nonneg (α := ℤ) k₁, Nat.cast_nonneg (α := ℤ) k₂]
  rw [hn0, zero_mul, sub_eq_zero] at hcast
  exact_mod_cast hcast

private lemma C_X_pow_sub_one_eq_prod {m : ℕ} (hm : 1 ≤ m) :
    (X ^ m - 1 : ℂ[X]) = ∏ k ∈ Finset.range m, (X - C (rootOfUnity m k)) := by
  let S := (Finset.range m).image (rootOfUnity m)
  have hS_card : S.card = m :=
    (Finset.card_image_of_injOn (rootOfUnity_injOn hm)).trans (Finset.card_range m)
  have h_roots : (X ^ m - 1 : ℂ[X]).roots = S.val := by
    refine Polynomial.roots_eq_of_natDegree_le_card_of_ne_zero ?_ ?_ ?_
    · intro z hz; rw [Finset.mem_image] at hz; obtain ⟨k, _, rfl⟩ := hz
      simp [rootOfUnity_pow hm k]
    · rw [show (X ^ m - 1 : ℂ[X]) = X ^ m - C 1 by simp, Polynomial.natDegree_X_pow_sub_C,
        hS_card]
    · exact Polynomial.X_pow_sub_C_ne_zero hm 1
  have h_monic : (X ^ m - 1 : ℂ[X]).Monic := by
    simpa only [C_1] using Polynomial.monic_X_pow_sub_C (1 : ℂ) (by omega)
  have h_prod_roots := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq h_monic (by
    rw [h_roots, Finset.card_val, hS_card, show (X ^ m - 1 : ℂ[X]) = X ^ m - C 1 by simp,
      Polynomial.natDegree_X_pow_sub_C])
  rw [← h_prod_roots, h_roots, ← Finset.prod_eq_multiset_prod,
    Finset.prod_image (fun k₁ hk₁ k₂ hk₂ ↦ rootOfUnity_injOn hm hk₁ hk₂)]

private lemma prod_range_two_mul_add_one {M : Type*} [CommMonoid M] (q : ℕ) (f : ℕ → M) :
    ∏ k ∈ Finset.range (2 * q + 1), f k =
      f 0 * ∏ k ∈ Finset.Icc 1 q, (f k * f (2 * q + 1 - k)) := by
  have hico : Finset.Ico 1 (q + 1) = Finset.Icc 1 q := by
    ext z; simp only [Finset.mem_Ico, Finset.mem_Icc]; constructor <;> intro hz <;> omega
  rw [Finset.prod_range_eq_mul_Ico f (Nat.zero_lt_succ _), Finset.prod_mul_distrib]
  congr 1
  have hcon := Finset.prod_Ico_consecutive f (by omega : 1 ≤ q + 1) (by omega : q + 1 ≤ 2 * q + 1)
  rw [← hcon, hico]
  congr 1
  rw [← hico]
  refine Finset.prod_bij (fun k _ ↦ 2 * q + 1 - k)
    (fun k hk ↦ Finset.mem_Ico.mpr ⟨by rw [Finset.mem_Ico] at hk; omega,
      by rw [Finset.mem_Ico] at hk; omega⟩)
    (fun k₁ hk₁ k₂ hk₂ heq ↦ by rw [Finset.mem_Ico] at hk₁ hk₂; omega)
    (fun j hj ↦ ⟨2 * q + 1 - j, Finset.mem_Ico.mpr ⟨by rw [Finset.mem_Ico] at hj; omega,
      by rw [Finset.mem_Ico] at hj; omega⟩, by rw [Finset.mem_Ico] at hj; omega⟩)
    (fun x hx ↦ by rw [Finset.mem_Ico] at hx; congr 1; omega)

private lemma prod_range_two_mul_add_two {M : Type*} [CommMonoid M] (q : ℕ) (f : ℕ → M) :
    ∏ k ∈ Finset.range (2 * q + 2), f k =
      f 0 * f (q + 1) * ∏ k ∈ Finset.Icc 1 q, (f k * f (2 * q + 2 - k)) := by
  have hico : Finset.Ico 1 (q + 1) = Finset.Icc 1 q := by
    ext z; simp only [Finset.mem_Ico, Finset.mem_Icc]; constructor <;> intro hz <;> omega
  rw [Finset.prod_range_eq_mul_Ico f (Nat.zero_lt_succ _), Finset.prod_mul_distrib, mul_assoc]
  congr 1
  have hcon₁ := (Finset.prod_Ico_consecutive f (by omega : 1 ≤ q + 1)
    (by omega : q + 1 ≤ 2 * q + 2)).symm
  have h_split : ∏ k ∈ Finset.Ico (q + 1) (2 * q + 2), f k =
      f (q + 1) * ∏ k ∈ Finset.Ico (q + 2) (2 * q + 2), f k := by
    have hmem : q + 1 ∈ Finset.Ico (q + 1) (2 * q + 2) :=
      Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
    rw [← Finset.mul_prod_erase (Finset.Ico (q + 1) (2 * q + 2)) f hmem]
    congr 1; refine Finset.prod_congr ?_ (fun _ _ ↦ rfl)
    ext x; simp only [Finset.mem_erase, Finset.mem_Ico]
    constructor <;> intro hx <;> omega
  rw [hcon₁, h_split]
  rw [show (∏ i ∈ Finset.Ico 1 (q + 1), f i) *
        (f (q + 1) * ∏ k ∈ Finset.Ico (q + 2) (2 * q + 2), f k) =
      f (q + 1) * ((∏ i ∈ Finset.Ico 1 (q + 1), f i) *
        ∏ k ∈ Finset.Ico (q + 2) (2 * q + 2), f k) by ac_rfl, hico]
  congr 2
  rw [← hico]
  refine Finset.prod_bij (fun k _ ↦ 2 * q + 2 - k)
    (fun k hk ↦ Finset.mem_Ico.mpr ⟨by rw [Finset.mem_Ico] at hk; omega,
      by rw [Finset.mem_Ico] at hk; omega⟩)
    (fun k₁ hk₁ k₂ hk₂ heq ↦ by rw [Finset.mem_Ico] at hk₁ hk₂; omega)
    (fun j hj ↦ ⟨2 * q + 2 - j, Finset.mem_Ico.mpr ⟨by rw [Finset.mem_Ico] at hj; omega,
      by rw [Finset.mem_Ico] at hj; omega⟩, by rw [Finset.mem_Ico] at hj; omega⟩)
    (fun x hx ↦ by rw [Finset.mem_Ico] at hx; congr 1; omega)

private lemma quad_rootOfUnity_pair {m k : ℕ} (hk : k < m) :
    (X - C (rootOfUnity m k)) * (X - C (rootOfUnity m (m - k))) =
      (X - C (Real.cos (2 * Real.pi * k / m) : ℂ)) ^ 2 +
        C ((Real.sin (2 * Real.pi * k / m) : ℂ) ^ 2) := by
  let θ : ℝ := 2 * Real.pi * k / m
  have hpos : rootOfUnity m k = (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
    dsimp only [rootOfUnity, θ]
    rw [show 2 * ↑Real.pi * Complex.I * ↑k / ↑m = (↑(2 * Real.pi * k / m) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  have hneg : rootOfUnity m (m - k) = (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I := by
    dsimp only [rootOfUnity]
    have hm0 : (m : ℝ) ≠ 0 := by
      have : 0 < m := by omega
      positivity
    have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hk_le : k ≤ m := hk.le
    rw [show 2 * ↑Real.pi * Complex.I * ↑(m - k) / ↑m =
        (↑(2 * Real.pi - θ) : ℂ) * Complex.I by
      rw [Nat.cast_sub hk_le]; dsimp only [θ]; push_cast; field_simp [hmC, hm0],
      Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
    norm_cast
    rw [Real.cos_two_pi_sub, Real.sin_two_pi_sub]
    push_cast; ring
  rw [hpos, hneg, C_add, C_sub, C_mul]
  have h_sq : (X - (C (Real.cos θ : ℂ) + C (Real.sin θ : ℂ) * C Complex.I)) *
      (X - (C (Real.cos θ : ℂ) - C (Real.sin θ : ℂ) * C Complex.I)) =
      (X - C (Real.cos θ : ℂ)) ^ 2 - (C (Real.sin θ : ℂ)) ^ 2 * (C Complex.I) ^ 2 := by ring
  rw [h_sq]
  simp only [← C_pow]
  rw [Complex.I_sq, C_neg, C_1]
  ring

private lemma real_X_pow_sub_one_odd (q : ℕ) :
    (X ^ (2 * q + 1) - 1 : ℝ[X]) =
      (X - 1) * ∏ k ∈ Finset.Icc 1 q,
        ((X - C (Real.cos (2 * Real.pi * k / (2 * q + 1)))) ^ 2 +
          C (Real.sin (2 * Real.pi * k / (2 * q + 1)) ^ 2)) := by
  refine Polynomial.map_injective Complex.ofRealHom Complex.ofReal_injective ?_
  simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one,
    Polynomial.map_mul, Polynomial.map_prod, Polynomial.map_add, Polynomial.map_C]
  rw [C_X_pow_sub_one_eq_prod (by omega : 1 ≤ 2 * q + 1), prod_range_two_mul_add_one q]
  congr 1
  · simp [rootOfUnity]
  · refine Finset.prod_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using
      quad_rootOfUnity_pair (m := 2 * q + 1) (k := k) (by omega)

private lemma real_X_pow_sub_one_even (q : ℕ) :
    (X ^ (2 * q + 2) - 1 : ℝ[X]) =
      (X ^ 2 - 1) * ∏ k ∈ Finset.Icc 1 q,
        ((X - C (Real.cos (2 * Real.pi * k / (2 * q + 2)))) ^ 2 +
          C (Real.sin (2 * Real.pi * k / (2 * q + 2)) ^ 2)) := by
  refine Polynomial.map_injective Complex.ofRealHom Complex.ofReal_injective ?_
  simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one,
    Polynomial.map_mul, Polynomial.map_prod, Polynomial.map_add, Polynomial.map_C]
  rw [C_X_pow_sub_one_eq_prod (by omega : 1 ≤ 2 * q + 2), prod_range_two_mul_add_two q]
  have hz0 : rootOfUnity (2 * q + 2) 0 = 1 := by simp [rootOfUnity]
  have hzq : rootOfUnity (2 * q + 2) (q + 1) = -1 := by
    dsimp only [rootOfUnity]
    have hq0 : ((2 * q + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [show 2 * ↑Real.pi * Complex.I * ↑(q + 1) / ↑(2 * q + 2) = ↑Real.pi * Complex.I by
      push_cast; field_simp [hq0]]
    exact Complex.exp_pi_mul_I
  rw [hz0, hzq, C_1, C_neg, C_1]
  have hlin : (X - 1 : ℂ[X]) * (X - -1) = X ^ 2 - 1 := by ring
  rw [hlin]
  congr 1
  refine Finset.prod_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk
  simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using
    quad_rootOfUnity_pair (m := 2 * q + 2) (k := k) (by omega)

end RealFactorization

/-! ### Convolution $m$-th Root Uniqueness on $L^1[a, b]$ -/

section MthRootUniqueness

private lemma intervalConvCLM_one_pow_sub_eq_list_prod {a b : ℝ}
    (u v : Lp ℝ 1 (volume.restrict (Icc a b))) (m : ℕ)
    (L : Lp ℝ 1 (volume.restrict (Icc a b)))
    (factors : List (Lp ℝ 1 (volume.restrict (Icc a b))))
    (h_inr : (Unitization.inr ⟨intervalConvPow a b u m - intervalConvPow a b v m⟩ :
        Unitization ℝ (ConvL1Ring a b)) =
      Unitization.inr ⟨L⟩ * (factors.map fun w ↦ (Unitization.inr ⟨w⟩ :
        Unitization ℝ (ConvL1Ring a b))).prod) :
    intervalConvPow a b u m - intervalConvPow a b v m =
      factors.foldl (fun acc w ↦ intervalConvCLM 1 a b acc w) L := by
  have hfold : ∀ (acc : Lp ℝ 1 (volume.restrict (Icc a b)))
      (ws : List (Lp ℝ 1 (volume.restrict (Icc a b)))),
      (Unitization.inr ⟨acc⟩ : Unitization ℝ (ConvL1Ring a b)) *
        (ws.map fun w ↦ (Unitization.inr ⟨w⟩ : Unitization ℝ (ConvL1Ring a b))).prod =
      Unitization.inr ⟨ws.foldl (fun s w ↦ intervalConvCLM 1 a b s w) acc⟩ := by
    intro acc ws
    induction ws generalizing acc with
    | nil => simp
    | cons w ws ih =>
      simp only [List.map_cons, List.prod_cons, ← mul_assoc, List.foldl_cons]
      rw [← Unitization.inr_mul]
      exact ih (intervalConvCLM 1 a b acc w)
  have heq := Unitization.inr_injective (h_inr.trans (hfold L factors))
  exact congrArg ConvL1Ring.val heq

private lemma intervalConv_foldl_eq_zero_of_forall_pos_not_ae_eq_zero {a b : ℝ} (hab : a < b)
    (L : Lp ℝ 1 (volume.restrict (Icc a b)))
    (factors : List (Lp ℝ 1 (volume.restrict (Icc a b))))
    (h_nz : ∀ w ∈ factors, ∀ δ ∈ Ioc 0 (b - a),
      ¬ ((w : ℝ → ℝ) =ᵐ[volume.restrict (Icc a (a + δ))] 0))
    (hprod : factors.foldl (fun acc w ↦ intervalConvCLM 1 a b acc w) L = 0) :
    L = 0 := by
  induction factors generalizing L with
  | nil => simpa using hprod
  | cons w ws ih =>
    have hL_w : intervalConvCLM 1 a b L w = 0 :=
      ih (intervalConvCLM 1 a b L w) (fun z hz ↦ h_nz z (List.mem_cons_of_mem w hz)) hprod
    rw [intervalConvCLM_one_comm] at hL_w
    exact injective_intervalConvCLM_of_forall_pos_not_ae_eq_zero hab 1
      (h_nz w List.mem_cons_self) (by simpa [map_zero] using hL_w)

/-- If `a < b` and `v ∈ L¹[a, b]` does not vanish a.e. on any `[a, a + δ]` (`δ ∈ (0, b - a]`),
then `u *_a u = v *_a v` implies `u = v ∨ u = -v`. -/
theorem eq_or_eq_neg_of_intervalConvCLM_one_sq_eq {a b : ℝ} (hab : a < b)
    {u v : Lp ℝ 1 (volume.restrict (Icc a b))}
    (hv : ∀ δ ∈ Ioc 0 (b - a), ¬ ((v : ℝ → ℝ) =ᵐ[volume.restrict (Icc a (a + δ))] 0))
    (hsq : intervalConvCLM 1 a b u u = intervalConvCLM 1 a b v v) :
    u = v ∨ u = -v := by
  have hprod : intervalConvCLM 1 a b (u - v) (u + v) = 0 := by
    have heq : intervalConvCLM 1 a b (u - v) (u + v) =
        intervalConvCLM 1 a b u u - intervalConvCLM 1 a b v v := by
      rw [(intervalConvCLM 1 a b).map_sub u v, sub_apply, map_add, map_add,
        intervalConvCLM_one_comm v u]
      abel
    rw [heq, sub_eq_zero]; exact hsq
  obtain ⟨lam, hlam0, mu, hmu0, _, _, h1, h2, hsum⟩ :=
    exists_nonneg_ae_eq_zero_of_intervalConvCLM_eq_zero hab.le hprod
  let δ := min lam mu
  have hδ0 : 0 ≤ δ := le_min hlam0 hmu0
  rcases eq_or_lt_of_le hδ0 with hδ_zero | hδ_pos
  · have h_or : lam = 0 ∨ mu = 0 := by
      have : min lam mu = 0 := hδ_zero.symm
      rcases le_total lam mu with hlm | hml
      · exact Or.inl (by rwa [min_eq_left hlm] at this)
      · exact Or.inr (by rwa [min_eq_right hml] at this)
    rcases h_or with rfl | rfl
    · right; rw [zero_add] at hsum
      have h_sub : Icc a b ⊆ Icc a (a + mu) := Icc_subset_Icc_right (by linarith)
      exact eq_neg_iff_add_eq_zero.mpr (Lp.ext
        (Filter.EventuallyEq.trans (ae_restrict_of_ae_restrict_of_subset h_sub h2)
          (Lp.coeFn_zero ℝ 1 _).symm))
    · left; rw [add_zero] at hsum
      have h_sub : Icc a b ⊆ Icc a (a + lam) := Icc_subset_Icc_right (by linarith)
      exact sub_eq_zero.mp (Lp.ext
        (Filter.EventuallyEq.trans (ae_restrict_of_ae_restrict_of_subset h_sub h1)
          (Lp.coeFn_zero ℝ 1 _).symm))
  · exfalso
    let δ' := min δ (b - a)
    have hδ'0 : 0 < δ' := lt_min hδ_pos (sub_pos.mpr hab)
    have h_v0 : (v : ℝ → ℝ) =ᵐ[volume.restrict (Icc a (a + δ'))] 0 := by
      have hsub1 : Icc a (a + δ') ⊆ Icc a (a + lam) :=
        Icc_subset_Icc_right (by linarith [min_le_left δ (b - a), min_le_left lam mu])
      have hsub2 : Icc a (a + δ') ⊆ Icc a (a + mu) :=
        Icc_subset_Icc_right (by linarith [min_le_left δ (b - a), min_le_right lam mu])
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub1 h1,
        ae_restrict_of_ae_restrict_of_subset hsub2 h2,
        ae_restrict_of_ae_restrict_of_subset
          (Icc_subset_Icc_right (by linarith [min_le_right δ (b - a)])) (Lp.coeFn_sub u v),
        ae_restrict_of_ae_restrict_of_subset
          (Icc_subset_Icc_right (by linarith [min_le_right δ (b - a)])) (Lp.coeFn_add u v)]
        with t ht1 ht2 hsub hadd
      rw [Pi.zero_apply] at ht1 ht2
      have hu_v : (u : ℝ → ℝ) t - (v : ℝ → ℝ) t = 0 := by rw [← Pi.sub_apply, ← hsub, ht1]
      have hu_v2 : (u : ℝ → ℝ) t + (v : ℝ → ℝ) t = 0 := by rw [← Pi.add_apply, ← hadd, ht2]
      change (v : ℝ → ℝ) t = 0; linarith
    exact hv δ' ⟨hδ'0, min_le_right δ (b - a)⟩ h_v0

private lemma quad_factor_forall_pos_not_ae_eq_zero {a b c s : ℝ} (hab : a < b) (hs : s ≠ 0)
    (u v : Lp ℝ 1 (volume.restrict (Icc a b)))
    (hv : ∀ δ ∈ Ioc 0 (b - a), ¬ ((v : ℝ → ℝ) =ᵐ[volume.restrict (Icc a (a + δ))] 0)) :
    let w := intervalConvCLM 1 a b (u - c • v) (u - c • v) +
      intervalConvCLM 1 a b (s • v) (s • v)
    ∀ δ ∈ Ioc 0 (b - a), ¬ ((w : ℝ → ℝ) =ᵐ[volume.restrict (Icc a (a + δ))] 0) := by
  intro w δ hδ hw
  have h2 := (intervalConvCLM_one_self_add_self_eq_zero_ae hδ.1 (by linarith [hδ.2]) hw).2
  have hv_zero : (v : ℝ → ℝ) =ᵐ[volume.restrict (Icc a (a + δ / 2))] 0 := by
    have hsub : Icc a (a + δ / 2) ⊆ Icc a b := Icc_subset_Icc_right (by linarith [hδ.1, hδ.2])
    filter_upwards [h2, ae_restrict_of_ae_restrict_of_subset hsub (Lp.coeFn_smul s v)]
      with t ht1 ht2
    rw [Pi.zero_apply] at ht1 ⊢; rw [Pi.smul_apply, smul_eq_mul] at ht2
    have hmul : s * (v : ℝ → ℝ) t = 0 := ht2.symm.trans ht1
    exact (mul_eq_zero.mp hmul).resolve_left hs
  exact hv (δ / 2) ⟨half_pos hδ.1, by linarith [hδ.1, hδ.2]⟩ hv_zero

private lemma homogEval_list_prod_quad {a b m : ℝ} (q : ℕ) (x y : Unitization ℝ (ConvL1Ring a b)) :
    homogEval (2 * q) (∏ k ∈ Finset.Icc 1 q,
        ((X - C (Real.cos (2 * Real.pi * k / m))) ^ 2 +
          C (Real.sin (2 * Real.pi * k / m) ^ 2))) x y =
      (((List.range q).map (· + 1 : ℕ → ℕ)).map fun k : ℕ ↦
        (x - Real.cos (2 * Real.pi * k / m) • y) ^ 2 +
          (Real.sin (2 * Real.pi * k / m) • y) ^ 2).prod := by
  induction q with
  | zero =>
    simp [homogEval]
  | succ q ih =>
    rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ q + 1),
      show 2 * (q + 1) = 2 * q + 2 from by ring,
      homogEval_mul (P := ∏ k ∈ Finset.Icc 1 q, _)
        (Q := (X - C (Real.cos (2 * Real.pi * (q + 1 : ℕ) / m))) ^ 2 +
          C (Real.sin (2 * Real.pi * (q + 1 : ℕ) / m) ^ 2)) _ _ x y,
      ih, homogEval_quad]
    · rw [List.range_succ, List.map_append, List.map_singleton, List.map_append, List.prod_append,
        List.map_singleton, List.prod_singleton]
    · refine (Polynomial.natDegree_prod_le _ _).trans (le_trans
        (Finset.sum_le_sum fun k _ ↦ by compute_degree!) ?_)
      simp; omega
    · compute_degree!

private lemma eq_or_eq_neg_of_intervalConvPow_eq_aux {a b : ℝ} (hab : a < b) {m : ℕ} (hm : 1 ≤ m)
    {u v : Lp ℝ 1 (volume.restrict (Icc a b))}
    (hv : ∀ δ ∈ Ioc 0 (b - a), ¬ ((v : ℝ → ℝ) =ᵐ[volume.restrict (Icc a (a + δ))] 0))
    (hp : intervalConvPow a b u m = intervalConvPow a b v m) :
    (Odd m → u = v) ∧ (u = v ∨ u = -v) := by
  let x : Unitization ℝ (ConvL1Ring a b) := Unitization.inr ⟨u⟩
  let y : Unitization ℝ (ConvL1Ring a b) := Unitization.inr ⟨v⟩
  have hsub0 : (Unitization.inr ⟨intervalConvPow a b u m - intervalConvPow a b v m⟩ :
      Unitization ℝ (ConvL1Ring a b)) = x ^ m - y ^ m := by
    rw [unitization_inr_pow_eq u hm, unitization_inr_pow_eq v hm, ← Unitization.inr_sub]
    exact congrArg Unitization.inr (ConvL1Ring.ext (sub_eq_add_neg _ _))
  rcases Nat.even_or_odd m with ⟨q, hq⟩ | ⟨q, rfl⟩
  · have hq1 : 1 ≤ q := by omega
    obtain ⟨q', hq'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
    have hm_eq : m = 2 * q' + 2 := by omega
    rw [hm_eq] at hm hp hsub0 ⊢
    have hdeg_L : (X ^ 2 - 1 : ℝ[X]).natDegree ≤ 2 := by compute_degree!
    have hdeg_Q : (∏ k ∈ Finset.Icc 1 q',
        ((X - C (Real.cos (2 * Real.pi * k / (2 * q' + 2)))) ^ 2 +
          C (Real.sin (2 * Real.pi * k / (2 * q' + 2)) ^ 2))).natDegree ≤ 2 * q' := by
      refine (Polynomial.natDegree_prod_le _ _).trans ?_
      calc ∑ k ∈ Finset.Icc 1 q', _ ≤ ∑ _ ∈ Finset.Icc 1 q', 2 :=
            Finset.sum_le_sum fun _ _ ↦ by compute_degree!
        _ = 2 * q' := by simp [Nat.card_Icc]; ring
    have hhom : x ^ (2 * q' + 2) - y ^ (2 * q' + 2) =
        homogEval (2 + 2 * q') (X ^ (2 * q' + 2) - 1) x y := by
      rw [show 2 + 2 * q' = 2 * q' + 2 from by ring]
      exact (homogEval_X_pow_sub_one (by omega : 1 ≤ 2 * q' + 2) x y).symm
    rw [real_X_pow_sub_one_even q', homogEval_mul hdeg_L hdeg_Q x y, homogEval_X_sq_sub_one,
      homogEval_list_prod_quad q' x y] at hhom
    let Q := fun k : ℕ ↦
      intervalConvCLM 1 a b (u - Real.cos (2 * Real.pi * k / (2 * q' + 2)) • v)
        (u - Real.cos (2 * Real.pi * k / (2 * q' + 2)) • v) +
      intervalConvCLM 1 a b (Real.sin (2 * Real.pi * k / (2 * q' + 2)) • v)
        (Real.sin (2 * Real.pi * k / (2 * q' + 2)) • v)
    have hlist_inr : (Unitization.inr ⟨intervalConvPow a b u (2 * q' + 2) -
        intervalConvPow a b v (2 * q' + 2)⟩ : Unitization ℝ (ConvL1Ring a b)) =
        Unitization.inr ⟨intervalConvCLM 1 a b (u - v) (u + v)⟩ *
          (((List.range q').map (· + 1 : ℕ → ℕ)).map Q |>.map fun w ↦
            (Unitization.inr ⟨w⟩ : Unitization ℝ (ConvL1Ring a b))).prod := by
      rw [hsub0, hhom, ← Unitization.inr_sub,
        show (⟨u⟩ - ⟨v⟩ : ConvL1Ring a b) = ⟨u - v⟩ from ConvL1Ring.ext (sub_eq_add_neg _ _).symm,
        ← Unitization.inr_add, ← Unitization.inr_mul]
      congr 1; simp only [List.map_map, Function.comp_def]
      refine congrArg List.prod (List.map_congr_left fun k _ ↦ ?_)
      exact inr_quad a b (Real.cos (2 * Real.pi * (k + 1 : ℕ) / (2 * q' + 2)))
        (Real.sin (2 * Real.pi * (k + 1 : ℕ) / (2 * q' + 2))) u v
    have hfold_eq := intervalConvCLM_one_pow_sub_eq_list_prod u v (2 * q' + 2)
      (intervalConvCLM 1 a b (u - v) (u + v)) (((List.range q').map (· + 1)).map Q) hlist_inr
    rw [hp, sub_self] at hfold_eq
    have hL_zero : intervalConvCLM 1 a b (u - v) (u + v) = 0 :=
      intervalConv_foldl_eq_zero_of_forall_pos_not_ae_eq_zero hab _ _ (fun w hw ↦ by
        rw [List.mem_map] at hw; obtain ⟨k, hk, rfl⟩ := hw
        rw [List.mem_map] at hk; obtain ⟨j, hj, rfl⟩ := hk
        rw [List.mem_range] at hj
        have hsin : Real.sin (2 * Real.pi * (j + 1 : ℕ) / (2 * q' + 2)) ≠ 0 := by
          refine (Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_).ne'
          rw [div_lt_iff₀ (by positivity)]
          have hk_lt : (2 * ((j + 1 : ℕ) : ℝ)) < 2 * q' + 2 := by
            exact_mod_cast (by omega : 2 * (j + 1) < 2 * q' + 2)
          nlinarith [Real.pi_pos]
        exact quad_factor_forall_pos_not_ae_eq_zero hab hsin u v hv) hfold_eq.symm
    have hsq_eq : intervalConvCLM 1 a b u u = intervalConvCLM 1 a b v v := by
      rw [← sub_eq_zero]
      calc intervalConvCLM 1 a b u u - intervalConvCLM 1 a b v v
          = intervalConvCLM 1 a b (u - v) (u + v) := by
            rw [(intervalConvCLM 1 a b).map_sub u v, sub_apply, map_add, map_add,
              intervalConvCLM_one_comm v u]
            abel
        _ = 0 := hL_zero
    have heither := eq_or_eq_neg_of_intervalConvCLM_one_sq_eq hab hv hsq_eq
    exact ⟨fun hodd ↦ False.elim ((Nat.not_even_iff_odd.mpr hodd) ⟨q' + 1, by omega⟩), heither⟩
  · have hdeg_L : (X - 1 : ℝ[X]).natDegree ≤ 1 := by compute_degree!
    have hdeg_Q : (∏ k ∈ Finset.Icc 1 q,
        ((X - C (Real.cos (2 * Real.pi * k / (2 * q + 1)))) ^ 2 +
          C (Real.sin (2 * Real.pi * k / (2 * q + 1)) ^ 2))).natDegree ≤ 2 * q := by
      refine (Polynomial.natDegree_prod_le _ _).trans ?_
      calc ∑ k ∈ Finset.Icc 1 q, _ ≤ ∑ _ ∈ Finset.Icc 1 q, 2 :=
            Finset.sum_le_sum fun _ _ ↦ by compute_degree!
        _ = 2 * q := by simp [Nat.card_Icc]; ring
    have hhom : x ^ (2 * q + 1) - y ^ (2 * q + 1) =
        homogEval (1 + 2 * q) (X ^ (2 * q + 1) - 1) x y := by
      rw [show 1 + 2 * q = 2 * q + 1 from by ring]
      exact (homogEval_X_pow_sub_one (by omega : 1 ≤ 2 * q + 1) x y).symm
    rw [real_X_pow_sub_one_odd q, homogEval_mul hdeg_L hdeg_Q x y, homogEval_X_sub_one,
      homogEval_list_prod_quad q x y] at hhom
    let Q := fun k : ℕ ↦
      intervalConvCLM 1 a b (u - Real.cos (2 * Real.pi * k / (2 * q + 1)) • v)
        (u - Real.cos (2 * Real.pi * k / (2 * q + 1)) • v) +
      intervalConvCLM 1 a b (Real.sin (2 * Real.pi * k / (2 * q + 1)) • v)
        (Real.sin (2 * Real.pi * k / (2 * q + 1)) • v)
    have hlist_inr : (Unitization.inr ⟨intervalConvPow a b u (2 * q + 1) -
        intervalConvPow a b v (2 * q + 1)⟩ : Unitization ℝ (ConvL1Ring a b)) =
        Unitization.inr ⟨u - v⟩ * (((List.range q).map (· + 1 : ℕ → ℕ)).map Q |>.map fun w ↦
          (Unitization.inr ⟨w⟩ : Unitization ℝ (ConvL1Ring a b))).prod := by
      rw [hsub0, hhom, ← Unitization.inr_sub,
        show (⟨u⟩ - ⟨v⟩ : ConvL1Ring a b) = ⟨u - v⟩ from ConvL1Ring.ext (sub_eq_add_neg _ _).symm]
      congr 1; simp only [List.map_map, Function.comp_def]
      refine congrArg List.prod (List.map_congr_left fun k _ ↦ ?_)
      exact inr_quad a b (Real.cos (2 * Real.pi * (k + 1 : ℕ) / (2 * q + 1)))
        (Real.sin (2 * Real.pi * (k + 1 : ℕ) / (2 * q + 1))) u v
    have hfold_eq := intervalConvCLM_one_pow_sub_eq_list_prod u v (2 * q + 1)
      (u - v) (((List.range q).map (· + 1)).map Q) hlist_inr
    rw [hp, sub_self] at hfold_eq
    have hL_zero : u - v = 0 :=
      intervalConv_foldl_eq_zero_of_forall_pos_not_ae_eq_zero hab _ _ (fun w hw ↦ by
        rw [List.mem_map] at hw; obtain ⟨k, hk, rfl⟩ := hw
        rw [List.mem_map] at hk; obtain ⟨j, hj, rfl⟩ := hk
        rw [List.mem_range] at hj
        have hsin : Real.sin (2 * Real.pi * (j + 1 : ℕ) / (2 * q + 1)) ≠ 0 := by
          refine (Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_).ne'
          rw [div_lt_iff₀ (by positivity)]
          have hk_lt : (2 * ((j + 1 : ℕ) : ℝ)) < 2 * q + 1 := by
            exact_mod_cast (by omega : 2 * (j + 1) < 2 * q + 1)
          nlinarith [Real.pi_pos]
        exact quad_factor_forall_pos_not_ae_eq_zero hab hsin u v hv) hfold_eq.symm
    have huv_eq : u = v := sub_eq_zero.mp hL_zero
    exact ⟨fun _ ↦ huv_eq, Or.inl huv_eq⟩

/-- **Odd-order convolution $m$-th root uniqueness**: if `a < b`, `Odd m`, and `v ∈ L¹[a, b]`
does not vanish a.e. on any `[a, a + δ]` (`δ ∈ (0, b - a]`), then `u^{*m} = v^{*m}` implies
`u = v`. -/
theorem eq_of_intervalConvPow_eq_of_odd {a b : ℝ} (hab : a < b) {m : ℕ} (hm : Odd m)
    {u v : Lp ℝ 1 (volume.restrict (Icc a b))}
    (hv : ∀ δ ∈ Ioc 0 (b - a), ¬ ((v : ℝ → ℝ) =ᵐ[volume.restrict (Icc a (a + δ))] 0))
    (hp : intervalConvPow a b u m = intervalConvPow a b v m) : u = v :=
  (eq_or_eq_neg_of_intervalConvPow_eq_aux hab (Nat.pos_of_ne_zero hm.pos.ne') hv hp).1 hm

/-- **Real convolution $m$-th root uniqueness**: if `a < b`, `1 ≤ m`, and `v ∈ L¹[a, b]` does not
vanish a.e. on any `[a, a + δ]` (`δ ∈ (0, b - a]`), then `u^{*m} = v^{*m}` implies
`u = v ∨ u = -v`. -/
theorem eq_or_eq_neg_of_intervalConvPow_eq {a b : ℝ} (hab : a < b) {m : ℕ} (hm : 1 ≤ m)
    {u v : Lp ℝ 1 (volume.restrict (Icc a b))}
    (hv : ∀ δ ∈ Ioc 0 (b - a), ¬ ((v : ℝ → ℝ) =ᵐ[volume.restrict (Icc a (a + δ))] 0))
    (hp : intervalConvPow a b u m = intervalConvPow a b v m) : u = v ∨ u = -v :=
  (eq_or_eq_neg_of_intervalConvPow_eq_aux hab hm hv hp).2

end MthRootUniqueness

end Papers.arxiv_2309_07148
